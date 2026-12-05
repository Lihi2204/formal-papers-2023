module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.TrigProportionalB

/-!
# Section 4, Example 1, Case 2B (Part 2): Cosine-Sine Restricted-$B$ Family ($\theta_{B,1} =
\theta_{B,4} = 0$, $\theta_{A,1} = 0$)

This module formalizes the third family of Case 2B in Example 1 of Section 4
(`\label{SecRepreBothLIExample}`) of Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.04144v1`)
under standard Lean axioms, analyzing four-term trigonometric integral operators `trigFourOp` on
`Lp ℝ p volume` under $\theta_{B,1} = \theta_{B,4} = 0$ and $\theta_{A,1} = 0$
(`\eqref{SystemEqWaveletExTermsFourierArgEqualGivenBFindAa1=0b4=0b3=b2const}`,
`\label{solSystemEqWaveletExFourierGivenBfindAa1=0:item1..15}`). It includes the reduction to the
three-equation scalar system, the repaired 15-item equivalence, operator and commutator
characterizations for all 15 branches, and explicit $L^2(\mathbb{R})$ counterexamples to the
printed item 14 coefficient, the omitted $B = 0$ branch, and the commutator sign in item 15.

## Main declarations

* `Papers.«arxiv-2305.04144».case2BFamily3System`,
  `Papers.«arxiv-2305.04144».case2BFamily3FifteenItems`: the three-equation scalar system and
  repaired 15-branch parameter disjunction.
* `Papers.«arxiv-2305.04144».case2B_family3_system_iff`,
  `Papers.«arxiv-2305.04144».case2B_family3_system_iff_fifteen_repaired`,
  `Papers.«arxiv-2305.04144».case2B_family3_system_iff_fifteen_of_B_ne_zero`: reduction of
  $AB = \delta BA^2$ to `case2BFamily3System` and repaired 15-branch equivalence.
* `Papers.«arxiv-2305.04144».case2B_family3_item1_eq_zero` through
  `Papers.«arxiv-2305.04144».case2B_family3_item15_rel`: operator, commutativity, and commutator
  formulas for all 15 branches.
* `Papers.«arxiv-2305.04144».case2B_family3_counterexample_item14`,
  `Papers.«arxiv-2305.04144».case2B_family3_counterexample_B_zero`,
  `Papers.«arxiv-2305.04144».case2B_family3_counterexample_item15_sign`: genuine-carrier
  $L^2(\mathbb{R})$ counterexamples to the printed discrepancies.

## Source correspondence

* Section 4, Example 1, Case 2B
  (`\eqref{SystemEqWaveletExTermsFourierArgEqualGivenBFindAa1=0b4=0b3=b2const}`,
  `\label{solSystemEqWaveletExFourierGivenBfindAa1=0:item1..15}`): `case2BFamily3System`,
  `case2BFamily3FifteenItems`, `case2B_family3_system_iff`,
  `case2B_family3_system_iff_fifteen_repaired`, `case2B_family3_system_iff_fifteen_of_B_ne_zero`,
  `case2B_family3_item1_eq_zero` through `case2B_family3_item15_rel`,
  `case2B_family3_counterexample_item14`, `case2B_family3_counterexample_B_zero`,
  `case2B_family3_counterexample_item15_sign`.

## Formalization notes

* In Case 2B Family 3 (`arXiv:2305.04144v1`, Section 4, Example 1), item 14 prints
  $\theta_{A,2} = 1/(\delta\sigma_1)$ instead of $\theta_{A,2} = 1/(\delta\sigma_2)$
  (`case2B_family3_counterexample_item14`), the 15-item equivalence omits the trivial
  $\theta_{B,2} = \theta_{B,3} = 0$ ($B = 0$) branch (`case2B_family3_counterexample_B_zero`,
  repaired in `case2B_family3_system_iff_fifteen_repaired`), and item 15 prints
  $+\theta_{A,4}\sigma_2\theta_{B,2}$ instead of $-\theta_{A,4}\sigma_2\theta_{B,2}$ in $(AB - BA)x$
  (`case2B_family3_item15_rel`, `case2B_family3_counterexample_item15_sign`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2305_04144

/-! ### Case 2B, Family 3: $\theta_{B,1} = \theta_{B,4} = 0$ and $\theta_{A,1} = 0$ -/

section Case2BFamily3

private theorem trigFour_comp_eq_zero_of_eqs {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (θA θB : Fin 4 → ℝ)
    (h1 : θA 2 * θB 0 * trigSigma1 α₁ β₁ ω + θA 0 * θB 1 * trigSigma2 α₁ β₁ ω = 0)
    (h2 : θA 3 * θB 0 * trigSigma1 α₁ β₁ ω + θA 1 * θB 1 * trigSigma2 α₁ β₁ ω = 0)
    (h3 : θA 2 * θB 2 * trigSigma1 α₁ β₁ ω + θA 0 * θB 3 * trigSigma2 α₁ β₁ ω = 0)
    (h4 : θA 3 * θB 2 * trigSigma1 α₁ β₁ ω + θA 1 * θB 3 * trigSigma2 α₁ β₁ ω = 0) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0 := by
  simpa using trigFour_quad_rel_of_eqs (p := p) (q := q) hα₁β₁ hα hβ ω hω 0 θA θB
    (by rw [trigFourQuadEqs_def]; exact ⟨by simpa using h1, by simpa using h2,
      by simpa using h3, by simpa using h4⟩)

/-- Three-equation scalar system governing `A ∘L B = δ • (B ∘L (A ∘L A))` when `θB 0 = 0`,
`θB 3 = 0`, and `θA 0 = 0`. -/
def case2BFamily3System (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) : Prop :=
  (θA 1 * θB 1 * σ₂ = δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2) ∧
  (θA 2 * θB 2 * σ₁ = δ * θA 2 ^ 2 * θB 2 * σ₁ ^ 2) ∧
  (θA 3 * θB 2 * σ₁ =
    δ * θA 3 * θA 2 * θB 1 * σ₁ * σ₂ + δ * θA 1 * θA 3 * θB 1 * σ₂ ^ 2)

/-- Definitional unfolding lemma for `case2BFamily3System`. -/
theorem case2BFamily3System_def (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) :
    case2BFamily3System δ σ₁ σ₂ θA θB ↔
      (θA 1 * θB 1 * σ₂ = δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2) ∧
      (θA 2 * θB 2 * σ₁ = δ * θA 2 ^ 2 * θB 2 * σ₁ ^ 2) ∧
      (θA 3 * θB 2 * σ₁ =
        δ * θA 3 * θA 2 * θB 1 * σ₁ * σ₂ + δ * θA 1 * θA 3 * θB 1 * σ₂ ^ 2) :=
  Iff.rfl

/-- Reduction of `A ∘L B = δ • (B ∘L (A ∘L A))` to `case2BFamily3System` when
`θB 0 = 0`, `θB 3 = 0`, and `θA 0 = 0`. -/
theorem case2B_family3_system_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω_ne : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB3 : θB 3 = 0) (hA0 : θA 0 = 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ↔
      case2BFamily3System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB := by
  rw [trigFour_quad_rel_iff (q := q) hα₁β₁ hα hβ hω_ne hω δ θA θB,
    trigFourQuadEqs_def, case2BFamily3System_def]
  simp only [hB0, hB3, hA0, mul_zero, zero_mul, add_zero, zero_add, true_and]

/-- Fifteen-branch parameter disjunction characterizing nonzero-`B` solutions of
`case2BFamily3System` when `θB 0 = 0`, `θB 3 = 0`, and `θA 0 = 0` (with `θA 1 = 1 / (δ * σ₂)` in
the fourteenth branch). -/
def case2BFamily3FifteenItems (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) : Prop :=
  (θB 0 = 0 ∧ θB 3 = 0 ∧ θA 0 = 0 ∧ θA 1 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0) ∨
  (θB 0 = 0 ∧ θB 1 = 0 ∧ θB 3 = 0 ∧ θB 2 ≠ 0 ∧ θA 0 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0 ∧
    θA 1 ≠ 0 ∧ δ = 0) ∨
  (θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θA 0 = 0 ∧ θA 1 = 0 ∧ δ = 0 ∧
    0 < |θA 2| + |θA 3|) ∨
  (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 ≠ θB 1 * (σ₂ / σ₁) ∧
    θA 0 = 0 ∧ θA 1 = 0 ∧ θA 3 = 0 ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) ∨
  (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 = θB 1 * (σ₂ / σ₁) ∧
    θA 0 = 0 ∧ θA 1 = 0 ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) ∨
  (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 ≠ θB 1 * (σ₂ / σ₁) ∧
    θA 0 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ δ ≠ 0) ∨
  (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 = θB 1 * (σ₂ / σ₁) ∧
    θA 0 = 0 ∧ θA 2 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ δ ≠ 0) ∨
  (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 ≠ θB 1 * (2 * σ₂ / σ₁) ∧
    θA 0 = 0 ∧ θA 3 = 0 ∧ δ ≠ 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁)) ∨
  (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 = θB 1 * (2 * σ₂ / σ₁) ∧
    θA 0 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ δ ≠ 0 ∧ θA 2 = 1 / (δ * σ₁)) ∨
  (θB 0 = 0 ∧ θB 1 = 0 ∧ θB 3 = 0 ∧ θB 2 ≠ 0 ∧
    θA 0 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0 ∧ θA 1 ≠ 0 ∧ δ ≠ 0) ∨
  (θB 0 = 0 ∧ θB 1 = 0 ∧ θB 3 = 0 ∧ θB 2 ≠ 0 ∧
    θA 0 = 0 ∧ θA 3 = 0 ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) ∨
  (θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧
    θA 0 = 0 ∧ θA 1 = 0 ∧ θA 3 = 0 ∧ θA 2 ≠ 0 ∧ δ ≠ 0) ∨
  (θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧
    θA 0 = 0 ∧ θA 1 = 0 ∧ θA 2 = 0 ∧ δ ≠ 0) ∨
  (θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧
    θA 0 = 0 ∧ θA 3 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ δ ≠ 0) ∨
  (θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧
    θA 0 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = -(1 / (δ * σ₁)) ∧ δ ≠ 0)

/-- Definitional unfolding lemma for `case2BFamily3FifteenItems`. -/
theorem case2BFamily3FifteenItems_def (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) :
    case2BFamily3FifteenItems δ σ₁ σ₂ θA θB ↔
      (θB 0 = 0 ∧ θB 3 = 0 ∧ θA 0 = 0 ∧ θA 1 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0) ∨
      (θB 0 = 0 ∧ θB 1 = 0 ∧ θB 3 = 0 ∧ θB 2 ≠ 0 ∧ θA 0 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0 ∧
        θA 1 ≠ 0 ∧ δ = 0) ∨
      (θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θA 0 = 0 ∧ θA 1 = 0 ∧ δ = 0 ∧
        0 < |θA 2| + |θA 3|) ∨
      (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 ≠ θB 1 * (σ₂ / σ₁) ∧
        θA 0 = 0 ∧ θA 1 = 0 ∧ θA 3 = 0 ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) ∨
      (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 = θB 1 * (σ₂ / σ₁) ∧
        θA 0 = 0 ∧ θA 1 = 0 ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) ∨
      (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 ≠ θB 1 * (σ₂ / σ₁) ∧
        θA 0 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ δ ≠ 0) ∨
      (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 = θB 1 * (σ₂ / σ₁) ∧
        θA 0 = 0 ∧ θA 2 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ δ ≠ 0) ∨
      (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 ≠ θB 1 * (2 * σ₂ / σ₁) ∧
        θA 0 = 0 ∧ θA 3 = 0 ∧ δ ≠ 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁)) ∨
      (θB 0 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧ θB 2 = θB 1 * (2 * σ₂ / σ₁) ∧
        θA 0 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ δ ≠ 0 ∧ θA 2 = 1 / (δ * σ₁)) ∨
      (θB 0 = 0 ∧ θB 1 = 0 ∧ θB 3 = 0 ∧ θB 2 ≠ 0 ∧
        θA 0 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0 ∧ θA 1 ≠ 0 ∧ δ ≠ 0) ∨
      (θB 0 = 0 ∧ θB 1 = 0 ∧ θB 3 = 0 ∧ θB 2 ≠ 0 ∧
        θA 0 = 0 ∧ θA 3 = 0 ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) ∨
      (θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧
        θA 0 = 0 ∧ θA 1 = 0 ∧ θA 3 = 0 ∧ θA 2 ≠ 0 ∧ δ ≠ 0) ∨
      (θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧
        θA 0 = 0 ∧ θA 1 = 0 ∧ θA 2 = 0 ∧ δ ≠ 0) ∨
      (θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧
        θA 0 = 0 ∧ θA 3 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ δ ≠ 0) ∨
      (θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧
        θA 0 = 0 ∧ θA 1 = 1 / (δ * σ₂) ∧ θA 2 = -(1 / (δ * σ₁)) ∧ δ ≠ 0) :=
  Iff.rfl

/-- Unconditional algebraic equivalence under `θB 0 = 0`, `θB 3 = 0`, `θA 0 = 0`, `σ₁ ≠ 0`, and
`σ₂ ≠ 0`: `case2BFamily3System` holds iff either `θB 1 = 0 ∧ θB 2 = 0` or
`case2BFamily3FifteenItems` holds. -/
theorem case2B_family3_system_iff_fifteen_repaired {δ σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB3 : θB 3 = 0) (hA0 : θA 0 = 0) :
    case2BFamily3System δ σ₁ σ₂ θA θB ↔
      (θB 1 = 0 ∧ θB 2 = 0) ∨ case2BFamily3FifteenItems δ σ₁ σ₂ θA θB := by
  constructor
  · rintro ⟨e1, e2, e3⟩
    by_cases hB1 : θB 1 = 0 <;> by_cases hB2 : θB 2 = 0
    · exact Or.inl ⟨hB1, hB2⟩
    · right
      simp only [hB1, mul_zero, zero_mul, add_zero] at e1 e3
      have hA3 : θA 3 = 0 :=
        (mul_eq_zero.mp (show θA 3 * (θB 2 * σ₁) = 0 by linarith)).resolve_right
          (mul_ne_zero hB2 hσ₁)
      have hA2_fac : θA 2 * (1 - δ * θA 2 * σ₁) = 0 :=
        (mul_eq_zero.mp (show θA 2 * (1 - δ * θA 2 * σ₁) * (θB 2 * σ₁) = 0 by
          linarith)).resolve_right (mul_ne_zero hB2 hσ₁)
      by_cases hδ : δ = 0
      · rw [hδ] at hA2_fac; have hA2 : θA 2 = 0 := by linarith
        by_cases hA1 : θA 1 = 0
        · exact Or.inl ⟨hB0, hB3, hA0, hA1, hA2, hA3⟩
        · exact Or.inr (Or.inl ⟨hB0, hB1, hB3, hB2, hA0, hA2, hA3, hA1, hδ⟩)
      · rcases mul_eq_zero.mp hA2_fac with hA2 | hA2v
        · by_cases hA1 : θA 1 = 0
          · exact Or.inl ⟨hB0, hB3, hA0, hA1, hA2, hA3⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hB0, hB1, hB3, hB2, hA0, hA2, hA3, hA1, hδ⟩)))))))))
        · have hA2_val : θA 2 = 1 / (δ * σ₁) := by field_simp [hδ, hσ₁]; linarith
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hB0, hB1, hB3, hB2, hA0, hA3, hA2_val, hδ⟩))))))))))
    · right
      simp only [hB2, mul_zero, zero_mul] at e2 e3
      have hA1_fac : θA 1 * (1 - δ * θA 1 * σ₂) = 0 :=
        (mul_eq_zero.mp (show θA 1 * (1 - δ * θA 1 * σ₂) * (θB 1 * σ₂) = 0 by
          linarith)).resolve_right (mul_ne_zero hB1 hσ₂)
      by_cases hδ : δ = 0
      · rw [hδ] at hA1_fac; have hA1 : θA 1 = 0 := by linarith
        by_cases hA23 : θA 2 = 0 ∧ θA 3 = 0
        · exact Or.inl ⟨hB0, hB3, hA0, hA1, hA23.1, hA23.2⟩
        · have hpos : 0 < |θA 2| + |θA 3| := by
            by_contra hle
            exact hA23 ⟨abs_eq_zero.mp (by linarith [abs_nonneg (θA 2), abs_nonneg (θA 3)]),
              abs_eq_zero.mp (by linarith [abs_nonneg (θA 2), abs_nonneg (θA 3)])⟩
          exact Or.inr (Or.inr (Or.inl ⟨hB0, hB2, hB3, hB1, hA0, hA1, hδ, hpos⟩))
      · rcases mul_eq_zero.mp hA1_fac with hA1 | hA1v
        · rw [hA1] at e3
          have h23 : θA 3 * θA 2 = 0 :=
            (mul_eq_zero.mp (show (θA 3 * θA 2) * (δ * θB 1 * σ₁ * σ₂) = 0 by
              linarith)).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero hδ hB1) hσ₁) hσ₂)
          rcases mul_eq_zero.mp h23 with hA3 | hA2
          · by_cases hA2 : θA 2 = 0
            · exact Or.inl ⟨hB0, hB3, hA0, hA1, hA2, hA3⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inl ⟨hB0, hB2, hB3, hB1, hA0, hA1, hA3, hA2, hδ⟩)))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inl ⟨hB0, hB2, hB3, hB1, hA0, hA1, hA2, hδ⟩))))))))))))
        · have hA1_val : θA 1 = 1 / (δ * σ₂) := by field_simp [hδ, hσ₂]; linarith
          by_cases hA3 : θA 3 = 0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hB0, hB2, hB3, hB1, hA0, hA3, hA1_val, hδ⟩)))))))))))))
          · rw [hA1_val] at e3
            have hA2_val : θA 2 = -(1 / (δ * σ₁)) := by
              have hc : δ * (1 / (δ * σ₂)) * θA 3 * θB 1 * σ₂ ^ 2 = θA 3 * θB 1 * σ₂ := by
                field_simp [hδ, hσ₂]
              have h' := (mul_eq_zero.mp (show (δ * θA 2 * σ₁ + 1) * (θA 3 * θB 1 * σ₂) = 0 by
                linarith)).resolve_right (mul_ne_zero (mul_ne_zero hA3 hB1) hσ₂)
              field_simp [hδ, hσ₁]; linarith
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hB0, hB2, hB3, hB1, hA0, hA1_val, hA2_val, hδ⟩)))))))))))))
    · right
      have hA1_fac : θA 1 * (1 - δ * θA 1 * σ₂) = 0 :=
        (mul_eq_zero.mp (show θA 1 * (1 - δ * θA 1 * σ₂) * (θB 1 * σ₂) = 0 by
          linarith)).resolve_right (mul_ne_zero hB1 hσ₂)
      have hA2_fac : θA 2 * (1 - δ * θA 2 * σ₁) = 0 :=
        (mul_eq_zero.mp (show θA 2 * (1 - δ * θA 2 * σ₁) * (θB 2 * σ₁) = 0 by
          linarith)).resolve_right (mul_ne_zero hB2 hσ₁)
      rcases mul_eq_zero.mp hA1_fac with hA1 | hA1v <;>
        rcases mul_eq_zero.mp hA2_fac with hA2 | hA2v
      · rw [hA1, hA2] at e3
        have hA3 : θA 3 = 0 :=
          (mul_eq_zero.mp (show θA 3 * (θB 2 * σ₁) = 0 by linarith)).resolve_right
            (mul_ne_zero hB2 hσ₁)
        exact Or.inl ⟨hB0, hB3, hA0, hA1, hA2, hA3⟩
      · have hδ : δ ≠ 0 := by rintro rfl; linarith
        have hA2_val : θA 2 = 1 / (δ * σ₁) := by field_simp [hδ, hσ₁]; linarith
        rw [hA1, hA2_val] at e3
        have h3' : θA 3 * (θB 2 * σ₁ - θB 1 * σ₂) = 0 := by
          have hc : δ * θA 3 * (1 / (δ * σ₁)) * θB 1 * σ₁ * σ₂ = θA 3 * θB 1 * σ₂ := by
            field_simp [hδ, hσ₁]
          linarith
        by_cases hrat : θB 2 = θB 1 * (σ₂ / σ₁)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hB0, hB3, hB1, hrat, hA0, hA1, hA2_val, hδ⟩))))
        · have hA3 : θA 3 = 0 := (mul_eq_zero.mp h3').resolve_right fun hz ↦
            hrat (by field_simp [hσ₁]; linarith)
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hB0, hB3, hB1, hrat, hA0, hA1, hA3, hA2_val, hδ⟩)))
      · have hδ : δ ≠ 0 := by rintro rfl; linarith
        have hA1_val : θA 1 = 1 / (δ * σ₂) := by field_simp [hδ, hσ₂]; linarith
        rw [hA2, hA1_val] at e3
        have h3' : θA 3 * (θB 2 * σ₁ - θB 1 * σ₂) = 0 := by
          have hc : δ * (1 / (δ * σ₂)) * θA 3 * θB 1 * σ₂ ^ 2 = θA 3 * θB 1 * σ₂ := by
            field_simp [hδ, hσ₂]
          linarith
        by_cases hrat : θB 2 = θB 1 * (σ₂ / σ₁)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hB0, hB3, hB1, hrat, hA0, hA2, hA1_val, hδ⟩))))))
        · have hA3 : θA 3 = 0 := (mul_eq_zero.mp h3').resolve_right fun hz ↦
            hrat (by field_simp [hσ₁]; linarith)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hB0, hB3, hB1, hrat, hA0, hA2, hA3, hA1_val, hδ⟩)))))
      · have hδ : δ ≠ 0 := by rintro rfl; linarith
        have hA1_val : θA 1 = 1 / (δ * σ₂) := by field_simp [hδ, hσ₂]; linarith
        have hA2_val : θA 2 = 1 / (δ * σ₁) := by field_simp [hδ, hσ₁]; linarith
        rw [hA1_val, hA2_val] at e3
        have h3' : θA 3 * (θB 2 * σ₁ - 2 * θB 1 * σ₂) = 0 := by
          have hc1 : δ * θA 3 * (1 / (δ * σ₁)) * θB 1 * σ₁ * σ₂ = θA 3 * θB 1 * σ₂ := by
            field_simp [hδ, hσ₁]
          have hc2 : δ * (1 / (δ * σ₂)) * θA 3 * θB 1 * σ₂ ^ 2 = θA 3 * θB 1 * σ₂ := by
            field_simp [hδ, hσ₂]
          linarith
        by_cases hrat : θB 2 = θB 1 * (2 * σ₂ / σ₁)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hB0, hB3, hB1, hrat, hA0, hA1_val, hδ, hA2_val⟩))))))))
        · have hA3 : θA 3 = 0 := (mul_eq_zero.mp h3').resolve_right fun hz ↦
            hrat (by field_simp [hσ₁]; linarith)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hB0, hB3, hB1, hrat, hA0, hA3, hδ, hA1_val, hA2_val⟩)))))))
  · rintro (⟨hB1, hB2⟩ | h15)
    · exact ⟨by rw [hB1]; ring, by rw [hB2]; ring, by rw [hB1, hB2]; ring⟩
    · rcases h15 with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
      · rcases h1 with ⟨_, _, _, hA1, hA2, hA3⟩
        exact ⟨by rw [hA1]; ring, by rw [hA2]; ring, by rw [hA3]; ring⟩
      · rcases h2 with ⟨_, hB1, _, _, _, hA2, hA3, _, _⟩
        exact ⟨by rw [hB1]; ring, by rw [hA2]; ring, by rw [hA3]; ring⟩
      · rcases h3 with ⟨_, hB2, _, _, _, hA1, hδ, _⟩
        exact ⟨by rw [hA1]; ring, by rw [hB2]; ring, by rw [hB2, hδ]; ring⟩
      · rcases h4 with ⟨_, _, _, _, _, hA1, hA3, hA2, hδ⟩
        exact ⟨by rw [hA1]; ring, by rw [hA2]; field_simp [hδ, hσ₁], by rw [hA3]; ring⟩
      · rcases h5 with ⟨_, _, _, hB2, _, hA1, hA2, hδ⟩
        exact ⟨by rw [hA1]; ring, by rw [hA2]; field_simp [hδ, hσ₁],
          by rw [hB2, hA1, hA2]; field_simp [hδ, hσ₁]; ring⟩
      · rcases h6 with ⟨_, _, _, _, _, hA2, hA3, hA1, hδ⟩
        exact ⟨by rw [hA1]; field_simp [hδ, hσ₂], by rw [hA2]; ring, by rw [hA3]; ring⟩
      · rcases h7 with ⟨_, _, _, hB2, _, hA2, hA1, hδ⟩
        exact ⟨by rw [hA1]; field_simp [hδ, hσ₂], by rw [hA2]; ring,
          by rw [hB2, hA2, hA1]; field_simp [hδ, hσ₁, hσ₂]; ring⟩
      · rcases h8 with ⟨_, _, _, _, _, hA3, hδ, hA1, hA2⟩
        exact ⟨by rw [hA1]; field_simp [hδ, hσ₂], by rw [hA2]; field_simp [hδ, hσ₁],
          by rw [hA3]; ring⟩
      · rcases h9 with ⟨_, _, _, hB2, _, hA1, hδ, hA2⟩
        exact ⟨by rw [hA1]; field_simp [hδ, hσ₂], by rw [hA2]; field_simp [hδ, hσ₁],
          by rw [hB2, hA1, hA2]; field_simp [hδ, hσ₁, hσ₂]; ring⟩
      · rcases h10 with ⟨_, hB1, _, _, _, hA2, hA3, _, _⟩
        exact ⟨by rw [hB1]; ring, by rw [hA2]; ring, by rw [hA3]; ring⟩
      · rcases h11 with ⟨_, hB1, _, _, _, hA3, hA2, hδ⟩
        exact ⟨by rw [hB1]; ring, by rw [hA2]; field_simp [hδ, hσ₁], by rw [hA3]; ring⟩
      · rcases h12 with ⟨_, hB2, _, _, _, hA1, hA3, _, _⟩
        exact ⟨by rw [hA1]; ring, by rw [hB2]; ring, by rw [hA3]; ring⟩
      · rcases h13 with ⟨_, hB2, _, _, _, hA1, hA2, _⟩
        exact ⟨by rw [hA1]; ring, by rw [hB2]; ring, by rw [hB2, hA1, hA2]; ring⟩
      · rcases h14 with ⟨_, hB2, _, _, _, hA3, hA1, hδ⟩
        exact ⟨by rw [hA1]; field_simp [hδ, hσ₂], by rw [hB2]; ring, by rw [hA3]; ring⟩
      · rcases h15 with ⟨_, hB2, _, _, _, hA1, hA2, hδ⟩
        exact ⟨by rw [hA1]; field_simp [hδ, hσ₂], by rw [hB2]; ring,
          by rw [hB2, hA1, hA2]; field_simp [hδ, hσ₁, hσ₂]; ring⟩

/-- Nonzero-`B` specialization of `case2B_family3_system_iff_fifteen_repaired`: when
`θB 1 ≠ 0 ∨ θB 2 ≠ 0`, `case2BFamily3System` is equivalent to `case2BFamily3FifteenItems`. -/
theorem case2B_family3_system_iff_fifteen_of_B_ne_zero {δ σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB3 : θB 3 = 0) (hA0 : θA 0 = 0)
    (hBne : θB 1 ≠ 0 ∨ θB 2 ≠ 0) :
    case2BFamily3System δ σ₁ σ₂ θA θB ↔ case2BFamily3FifteenItems δ σ₁ σ₂ θA θB := by
  rw [case2B_family3_system_iff_fifteen_repaired hσ₁ hσ₂ θA θB hB0 hB3 hA0]
  have hnot : ¬ (θB 1 = 0 ∧ θB 2 = 0) := fun h ↦ hBne.elim (fun h1 ↦ h1 h.1) (fun h2 ↦ h2 h.2)
  simp [hnot]

/-- Genuine-carrier counterexample on `Lp ℝ 2 volume` refuting the formula `θA 1 = 1 / (δ * σ₁)`
when `θB 0 = θB 2 = θB 3 = 0`, `θB 1 ≠ 0`, and `θA 0 = θA 3 = 0`: nonzero operators `A, B`
exist satisfying all standing hypotheses and `θA 1 = 1 / (δ * σ₁)`, yet
`A ∘L B ≠ δ • (B ∘L (A ∘L A))`. -/
theorem case2B_family3_counterexample_item14 :
    ∃ (α β ω δ : ℝ) (θA θB : Fin 4 → ℝ),
      α < β ∧ ω ≠ 0 ∧ δ ≠ 0 ∧
      ((∃ k : ℤ, ω / Real.pi * (β - α) = k) ∨ (∃ k : ℤ, ω / Real.pi * (β + α) = k)) ∧
      trigSigma1 α β ω ≠ 0 ∧ trigSigma2 α β ω ≠ 0 ∧
      θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧
      θA 0 = 0 ∧ θA 3 = 0 ∧ θA 1 = 1 / (δ * trigSigma1 α β ω) ∧
      trigFourOp 2 2 α β α β ω θA ≠ 0 ∧ trigFourOp 2 2 α β α β ω θB ≠ 0 ∧
      trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB ≠
        δ • (trigFourOp 2 2 α β α β ω θB ∘L
          (trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θA)) := by
  obtain ⟨hαβ, hω_ne, hω_orth, hσ₁_pos, hσ₂_pos, hσ_ne⟩ := trig_pi_div_four_params
  set σ₁ := trigSigma1 (-1) 1 (Real.pi / 4)
  set σ₂ := trigSigma2 (-1) 1 (Real.pi / 4)
  let θB : Fin 4 → ℝ := ![0, 1, 0, 0]
  let θA : Fin 4 → ℝ := ![0, 1 / σ₁, 0, 0]
  have hσ₁_ne : σ₁ ≠ 0 := hσ₁_pos.ne'
  refine ⟨-1, 1, Real.pi / 4, 1, θA, θB, hαβ, hω_ne, one_ne_zero, hω_orth,
    hσ₁_ne, hσ₂_pos.ne', rfl, rfl, rfl, one_ne_zero, rfl, rfl,
    by change 1 / σ₁ = 1 / (1 * σ₁); ring,
    trigFour_ne_zero_of_coeff_ne_zero hαβ le_rfl le_rfl hω_ne hω_orth θA
      (Or.inr (Or.inl (one_div_ne_zero hσ₁_ne))),
    trigFour_ne_zero_of_coeff_ne_zero hαβ le_rfl le_rfl hω_ne hω_orth θB
      (Or.inr (Or.inl one_ne_zero)),
    fun hrel ↦ ?_⟩
  have hsys := (case2B_family3_system_iff (p := 2) (q := 2) hαβ le_rfl le_rfl hω_ne hω_orth 1
    θA θB rfl rfl rfl).mp hrel
  rw [case2BFamily3System_def] at hsys
  have he1 : 1 / σ₁ * 1 * σ₂ = 1 * (1 / σ₁) ^ 2 * 1 * σ₂ ^ 2 := hsys.1
  have hid : (1 / σ₁ * 1 * σ₂ - 1 * (1 / σ₁) ^ 2 * 1 * σ₂ ^ 2) * σ₁ ^ 2 =
      σ₂ * (σ₁ - σ₂) := by field_simp [hσ₁_ne]
  have hfac : σ₂ * (σ₁ - σ₂) = 0 := by rw [← hid, sub_eq_zero.mpr he1, zero_mul]
  exact hσ_ne (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hσ₂_pos.ne'))

/-- Genuine-carrier counterexample on `Lp ℝ 2 volume` exhibiting the `B = 0, A ≠ 0` solution branch
omitted from `case2BFamily3FifteenItems`: `θB = 0` and `θA = ![0, 1, 0, 0]` satisfy all standing
hypotheses and `A ∘L B = δ • (B ∘L (A ∘L A))`, while `¬ case2BFamily3FifteenItems δ σ₁ σ₂ θA θB`. -/
theorem case2B_family3_counterexample_B_zero :
    ∃ (α β ω δ : ℝ) (θA θB : Fin 4 → ℝ),
      α < β ∧ ω ≠ 0 ∧ δ ≠ 0 ∧
      ((∃ k : ℤ, ω / Real.pi * (β - α) = k) ∨ (∃ k : ℤ, ω / Real.pi * (β + α) = k)) ∧
      trigSigma1 α β ω ≠ 0 ∧ trigSigma2 α β ω ≠ 0 ∧
      θB 0 = 0 ∧ θB 3 = 0 ∧ θA 0 = 0 ∧
      trigFourOp 2 2 α β α β ω θA ≠ 0 ∧ trigFourOp 2 2 α β α β ω θB = 0 ∧
      trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB =
        δ • (trigFourOp 2 2 α β α β ω θB ∘L
          (trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θA)) ∧
      ¬ case2BFamily3FifteenItems δ (trigSigma1 α β ω) (trigSigma2 α β ω) θA θB := by
  obtain ⟨hαβ, hω_ne, hω_orth, hσ₁_pos, hσ₂_pos, _⟩ := trig_pi_div_four_params
  let θB : Fin 4 → ℝ := ![0, 0, 0, 0]
  let θA : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hB0 : trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θB = 0 :=
    trigFour_eq_zero_of_all_zero (-1) 1 (-1) 1 (Real.pi / 4) θB ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨-1, 1, Real.pi / 4, 1, θA, θB, hαβ, hω_ne, one_ne_zero, hω_orth,
    hσ₁_pos.ne', hσ₂_pos.ne', rfl, rfl, rfl,
    trigFour_ne_zero_of_coeff_ne_zero hαβ le_rfl le_rfl hω_ne hω_orth θA
      (Or.inr (Or.inl one_ne_zero)),
    hB0, by simp [hB0], ?_⟩
  rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15)
  · exact one_ne_zero h1.2.2.2.1
  · exact h2.2.2.2.1 rfl
  · exact h3.2.2.2.1 rfl
  · exact h4.2.2.1 rfl
  · exact h5.2.2.1 rfl
  · exact h6.2.2.1 rfl
  · exact h7.2.2.1 rfl
  · exact h8.2.2.1 rfl
  · exact h9.2.2.1 rfl
  · exact h10.2.2.2.1 rfl
  · exact h11.2.2.2.1 rfl
  · exact h12.2.2.2.1 rfl
  · exact h13.2.2.2.1 rfl
  · exact h14.2.2.2.1 rfl
  · exact h15.2.2.2.1 rfl

/-! #### Individual Operator, Commutativity, and Commutator Claims for Family 3 Items 1–15 -/

/-- Vanishing of all four entries of `θA` implies `A = 0`. -/
theorem case2B_family3_item1_eq_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ ω : ℝ) (θA : Fin 4 → ℝ)
    (hA : θA 0 = 0 ∧ θA 1 = 0 ∧ θA 2 = 0 ∧ θA 3 = 0) :
    trigFourOp p q α β α₁ β₁ ω θA = 0 :=
  trigFour_eq_zero_of_all_zero α β α₁ β₁ ω θA hA

/-- When `θB 0 = θB 1 = θB 3 = 0` and `θA 2 = θA 3 = 0`, the composition `A ∘L B` vanishes. -/
theorem case2B_family3_item2_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB1 : θB 1 = 0) (hB3 : θB 3 = 0)
    (hA2 : θA 2 = 0) (hA3 : θA 3 = 0) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0 :=
  trigFour_comp_eq_zero_of_eqs hα₁β₁ hα hβ ω hω θA θB
    (by rw [hB0, hB1]; ring) (by rw [hB0, hB1]; ring)
    (by rw [hA2, hB3]; ring) (by rw [hA3, hB3]; ring)

/-- When `θB 0 = θB 2 = θB 3 = 0` and `θA 0 = θA 1 = 0`, the composition `A ∘L B` vanishes. -/
theorem case2B_family3_item3_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB2 : θB 2 = 0) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 0) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0 :=
  trigFour_comp_eq_zero_of_eqs hα₁β₁ hα hβ ω hω θA θB
    (by rw [hB0, hA0]; ring) (by rw [hB0, hA1]; ring)
    (by rw [hB2, hB3]; ring) (by rw [hB2, hB3]; ring)

/-- When `θB 0 = θB 3 = 0`, `θA 0 = θA 1 = θA 3 = 0`, and `θA 2 = 1 / (δ * σ₁)`, both
`A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A` hold. -/
theorem case2B_family3_item4_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 0) (hA3 : θA 3 = 0)
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      (by rw [trigFourQuadEqs_def]; exact ⟨by rw [hB0, hA0]; ring, by rw [hB0, hB3, hA0, hA1]; ring,
        by rw [hB0, hB3, hA0, hA2, hA3]; field_simp [hδ, hσ₁]; ring, by rw [hB3, hA3]; ring⟩),
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB
      (by rw [hB0, hA0]; ring) (by rw [hB0, hA0]; ring) (by rw [hB3, hA3]; ring)⟩

/-- When `θB 0 = θB 3 = 0`, `θB 2 = θB 1 * (σ₂ / σ₁)`, `θA 0 = θA 1 = 0`, and
`θA 2 = 1 / (δ * σ₁)`, both `A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A` hold for
arbitrary `θA 3`. -/
theorem case2B_family3_item5_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB3 : θB 3 = 0)
    (hB2 : θB 2 = θB 1 * (trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω))
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 0) (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω))
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      (by rw [trigFourQuadEqs_def]; exact ⟨by rw [hB0, hA0]; ring, by rw [hB0, hB3, hA0, hA1]; ring,
        by rw [hB0, hB3, hA0, hA2]; field_simp [hδ, hσ₁]; ring,
        by rw [hB2, hB3, hA0, hA1, hA2]; field_simp [hδ, hσ₁]; ring⟩),
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB
      (by rw [hB0, hA0]; ring) (by rw [hB0, hA0]; ring)
      (by rw [hB2, hB3]; field_simp [hσ₁]; ring)⟩

/-- When `θB 0 = θB 3 = 0`, `θA 0 = θA 2 = θA 3 = 0`, and `θA 1 = 1 / (δ * σ₂)`, both
`A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A` hold. -/
theorem case2B_family3_item6_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA2 : θA 2 = 0) (hA3 : θA 3 = 0)
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω)) (hδ : δ ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      (by rw [trigFourQuadEqs_def]; exact ⟨by rw [hB0, hA0]; ring,
        by rw [hB0, hB3, hA0, hA1]; field_simp [hδ, hσ₂]; ring,
        by rw [hB0, hB3, hA0, hA2]; ring, by rw [hB3, hA3]; ring⟩),
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB
      (by rw [hB0, hA0]; ring) (by rw [hB0, hA0]; ring) (by rw [hB3, hA3]; ring)⟩

/-- When `θB 0 = θB 3 = 0`, `θB 2 = θB 1 * (σ₂ / σ₁)`, `θA 0 = θA 2 = 0`, and
`θA 1 = 1 / (δ * σ₂)`, both `A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A` hold for
arbitrary `θA 3`. -/
theorem case2B_family3_item7_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB3 : θB 3 = 0)
    (hB2 : θB 2 = θB 1 * (trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω))
    (hA0 : θA 0 = 0) (hA2 : θA 2 = 0) (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      (by rw [trigFourQuadEqs_def]; exact ⟨by rw [hB0, hA0]; ring,
        by rw [hB0, hB3, hA0, hA1]; field_simp [hδ, hσ₂]; ring,
        by rw [hB0, hB3, hA0, hA2]; ring,
        by rw [hB2, hB3, hA0, hA2, hA1]; field_simp [hδ, hσ₁, hσ₂]; ring⟩),
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB
      (by rw [hB0, hA0]; ring) (by rw [hB0, hA0]; ring)
      (by rw [hB2, hB3]; field_simp [hσ₁]; ring)⟩

/-- When `θB 3 = 0`, `θA 0 = θA 3 = 0`, `θA 1 = 1 / (δ * σ₂)`, and `θA 2 = 1 / (δ * σ₁)`, both
`A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A` hold. -/
theorem case2B_family3_item8_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB3 : θB 3 = 0) (hA0 : θA 0 = 0) (hA3 : θA 3 = 0)
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω)) (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω))
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  case2B_family2_item6_rel (q := q) hα₁β₁ hα hβ ω hω δ θA θB hB3 hA0 hA1 hA2 hA3 hδ hσ₁ hσ₂

/-- When `θB 0 = θB 3 = 0`, `θB 2 = θB 1 * (2 * σ₂ / σ₁)`, `θA 0 = 0`, `θA 1 = 1 / (δ * σ₂)`, and
`θA 2 = 1 / (δ * σ₁)`, we have `A ∘L B = δ • (B ∘L (A ∘L A))`, the exact commutator formula with
coefficient `θA 3 * σ₂ * θB 1`, and `A ∘L B = B ∘L A ↔ θA 3 = 0 ∨ θB 1 = 0`. -/
theorem case2B_family3_item9_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB3 : θB 3 = 0)
    (hB2 : θB 2 = θB 1 * (2 * trigSigma2 α₁ β₁ ω / trigSigma1 α₁ β₁ ω))
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω))
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (∀ x : Lp ℝ p volume,
      (((trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB -
          trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) x :
          Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ θA 3 * trigSigma2 α₁ β₁ ω * θB 1 * ∫ s in Set.Icc α₁ β₁,
          (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (ω * t) * Real.sin (ω * s) *
            x s ∂volume) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA ↔
        θA 3 = 0 ∨ θB 1 = 0) :=
  case2B_family2_item8_rel (q := q) hα₁β₁ hα hβ ω hω δ θA θB hB0
    (by rw [hB2]; ring) hB3 hA0 hA1 hA2 hδ hσ₁ hσ₂

/-- When `θB 0 = θB 1 = θB 3 = 0` and `θA 0 = θA 2 = θA 3 = 0`, all three products `A ∘L B`,
`δ • (B ∘L (A ∘L A))`, and `B ∘L A` vanish. -/
theorem case2B_family3_item10_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB1 : θB 1 = 0) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA2 : θA 2 = 0) (hA3 : θA 3 = 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0) ∧
    (δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
      (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA)) = 0) ∧
    (trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA = 0) := by
  have hAB := case2B_family3_item2_rel (p := p) (q := q) hα₁β₁ hα hβ ω hω θA θB hB0 hB1 hB3 hA2 hA3
  have hBA : trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA = 0 :=
    trigFour_comp_eq_zero_of_eqs hα₁β₁ hα hβ ω hω θB θA (by rw [hB0, hA0]; ring)
      (by rw [hB3, hB1]; ring) (by rw [hA2, hB0]; ring) (by rw [hB3, hB1]; ring)
  exact ⟨hAB, by rw [← ContinuousLinearMap.comp_assoc, hBA, ContinuousLinearMap.zero_comp,
    smul_zero], hBA⟩

/-- When `θB 0 = θB 1 = θB 3 = 0`, `θA 0 = θA 3 = 0`, and `θA 2 = 1 / (δ * σ₁)`, both
`A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A` hold for arbitrary `θA 1`. -/
theorem case2B_family3_item11_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB1 : θB 1 = 0) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA3 : θA 3 = 0) (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω))
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      (by rw [trigFourQuadEqs_def]; exact ⟨by rw [hB0, hA0]; ring, by rw [hB0, hB1, hB3]; ring,
        by rw [hB0, hB3, hA0, hA2, hA3]; field_simp [hδ, hσ₁]; ring,
        by rw [hB1, hB3, hA3]; ring⟩),
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB
      (by rw [hB0, hA0]; ring) (by rw [hB0, hA0]; ring) (by rw [hB3, hA3]; ring)⟩

/-- When `θB 0 = θB 2 = θB 3 = 0` and `θA 0 = θA 1 = θA 3 = 0`, all three products `A ∘L B`,
`δ • (B ∘L (A ∘L A))`, and `B ∘L A` vanish. -/
theorem case2B_family3_item12_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB2 : θB 2 = 0) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 0) (hA3 : θA 3 = 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0) ∧
    (δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
      (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA)) = 0) ∧
    (trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA = 0) := by
  have hAB := case2B_family3_item3_rel (p := p) (q := q) hα₁β₁ hα hβ ω hω θA θB hB0 hB2 hB3 hA0 hA1
  have hBA : trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA = 0 :=
    trigFour_comp_eq_zero_of_eqs hα₁β₁ hα hβ ω hω θB θA (by rw [hB2, hA0, hB0]; ring)
      (by rw [hB3, hA0, hA1]; ring) (by rw [hB2, hB0]; ring) (by rw [hB3, hA3]; ring)
  exact ⟨hAB, by rw [← ContinuousLinearMap.comp_assoc, hBA, ContinuousLinearMap.zero_comp,
    smul_zero], hBA⟩

/-- When `θB 0 = θB 2 = θB 3 = 0` and `θA 0 = θA 1 = θA 2 = 0`, both `A ∘L B` and
`δ • (B ∘L (A ∘L A))` vanish, `(A ∘L B - B ∘L A) x` has scalar factor `-(θA 3 * σ₂ * θB 1)`, and
`A ∘L B = B ∘L A ↔ θA 3 = 0 ∨ θB 1 = 0`. -/
theorem case2B_family3_item13_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB2 : θB 2 = 0) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 0) (hA2 : θA 2 = 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0) ∧
    (δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
      (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA)) = 0) ∧
    (∀ x : Lp ℝ p volume,
      (((trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB -
          trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) x :
          Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ -(θA 3 * trigSigma2 α₁ β₁ ω * θB 1) * ∫ s in Set.Icc α₁ β₁,
          (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (ω * t) * Real.sin (ω * s) *
            x s ∂volume) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA ↔
        θA 3 = 0 ∨ θB 1 = 0) := by
  have hAB := case2B_family3_item3_rel (p := p) (q := q) hα₁β₁.le hα hβ ω hω θA θB hB0 hB2 hB3
    hA0 hA1
  have hrel := trigFour_quad_rel_of_eqs (p := p) (q := q) hα₁β₁.le hα hβ ω hω δ θA θB
    (by rw [trigFourQuadEqs_def]; exact ⟨by rw [hB0, hA0]; ring, by rw [hB0, hB3, hA0, hA1]; ring,
      by rw [hB0, hB2, hB3]; ring, by rw [hB2, hB3, hA1, hA2]; ring⟩)
  exact ⟨hAB, hrel.symm.trans hAB,
    fun x ↦ trigFour_commutator_cos_sin_term (q := q) hα₁β₁ hα hβ ω hω θA θB
      (-(θA 3 * trigSigma2 α₁ β₁ ω * θB 1))
      (by rw [hB0, hA0]; ring) (by rw [hB0, hA0]; ring) (by rw [hB2, hB3]; ring) x,
    trigFour_commute_iff_A3_or_B1 (q := q) hα₁β₁ hα hβ ω hω hσ₁ θA θB hB0 hB3 hA0 (Or.inl hB2)⟩

/-- When `θB 0 = θB 2 = θB 3 = 0`, `θA 0 = θA 3 = 0`, and `θA 1 = 1 / (δ * σ₂)`, both
`A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A` hold for arbitrary `θA 2`. -/
theorem case2B_family3_item14_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB2 : θB 2 = 0) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA3 : θA 3 = 0) (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hδ : δ ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      (by rw [trigFourQuadEqs_def]; exact ⟨by rw [hB0, hA0]; ring,
        by rw [hB0, hB3, hA0, hA1]; field_simp [hδ, hσ₂]; ring,
        by rw [hB0, hB2, hB3]; ring, by rw [hB2, hB3, hA3]; ring⟩),
    trigFour_commute_of_eqs (q := q) hα₁β₁ hα hβ ω hω θA θB
      (by rw [hB0, hA0]; ring) (by rw [hB0, hA0]; ring) (by rw [hB3, hA3]; ring)⟩

/-- When `θB 0 = θB 2 = θB 3 = 0`, `θA 0 = 0`, `θA 1 = 1 / (δ * σ₂)`, and
`θA 2 = -(1 / (δ * σ₁))`, we have `A ∘L B = δ • (B ∘L (A ∘L A))`, the exact commutator formula
with scalar factor `-(θA 3 * σ₂ * θB 1)`, and `A ∘L B = B ∘L A ↔ θA 3 = 0 ∨ θB 1 = 0`. -/
theorem case2B_family3_item15_rel {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) (hB0 : θB 0 = 0) (hB2 : θB 2 = 0) (hB3 : θB 3 = 0)
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hA2 : θA 2 = -(1 / (δ * trigSigma1 α₁ β₁ ω)))
    (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ∧
    (∀ x : Lp ℝ p volume,
      (((trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB -
          trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) x :
          Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ -(θA 3 * trigSigma2 α₁ β₁ ω * θB 1) * ∫ s in Set.Icc α₁ β₁,
          (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (ω * t) * Real.sin (ω * s) *
            x s ∂volume) ∧
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA ↔
        θA 3 = 0 ∨ θB 1 = 0) :=
  ⟨trigFour_quad_rel_of_eqs hα₁β₁.le hα hβ ω hω δ θA θB
      (by rw [trigFourQuadEqs_def]; exact ⟨by rw [hB0, hA0]; ring,
        by rw [hB0, hB3, hA0, hA1]; field_simp [hδ, hσ₂]; ring,
        by rw [hB0, hB2, hB3]; ring,
        by rw [hB2, hB3, hA0, hA1, hA2]; field_simp [hδ, hσ₁, hσ₂]; ring⟩),
    fun x ↦ trigFour_commutator_cos_sin_term (q := q) hα₁β₁ hα hβ ω hω θA θB
      (-(θA 3 * trigSigma2 α₁ β₁ ω * θB 1))
      (by rw [hB0, hA0]; ring) (by rw [hB0, hA0]; ring) (by rw [hB2, hB3]; ring) x,
    trigFour_commute_iff_A3_or_B1 (q := q) hα₁β₁ hα hβ ω hω hσ₁ θA θB hB0 hB3 hA0 (Or.inl hB2)⟩

/-- Genuine-carrier counterexample on `Lp ℝ 2 volume` refuting the positive scalar factor
`+θA 3 * σ₂ * θB 1` for `(A ∘L B - B ∘L A) x` when `θB 0 = θB 2 = θB 3 = 0`, `θB 1 ≠ 0`,
`θA 0 = 0`, `θA 1 = 1 / (δ * σ₂)`, `θA 2 = -(1 / (δ * σ₁))`, and `θA 3 ≠ 0`. -/
theorem case2B_family3_counterexample_item15_sign :
    ∃ (α β ω δ : ℝ) (θA θB : Fin 4 → ℝ) (x : Lp ℝ 2 (volume : Measure ℝ)),
      α < β ∧ ω ≠ 0 ∧ δ ≠ 0 ∧
      ((∃ k : ℤ, ω / Real.pi * (β - α) = k) ∨ (∃ k : ℤ, ω / Real.pi * (β + α) = k)) ∧
      trigSigma1 α β ω ≠ 0 ∧ trigSigma2 α β ω ≠ 0 ∧
      θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 ∧ θB 1 ≠ 0 ∧
      θA 0 = 0 ∧ θA 1 = 1 / (δ * trigSigma2 α β ω) ∧
      θA 2 = -(1 / (δ * trigSigma1 α β ω)) ∧ θA 3 ≠ 0 ∧
      ¬ ((((trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB -
          trigFourOp 2 2 α β α β ω θB ∘L trigFourOp 2 2 α β α β ω θA) x :
          Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ θA 3 * trigSigma2 α β ω * θB 1 * ∫ s in Set.Icc α β,
          (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (ω * t) * Real.sin (ω * s) *
            x s ∂volume) := by
  obtain ⟨hαβ, hω_ne, hω_orth, hσ₁_pos, hσ₂_pos, _⟩ := trig_pi_div_four_params
  set σ₁ := trigSigma1 (-1) 1 (Real.pi / 4)
  set σ₂ := trigSigma2 (-1) 1 (Real.pi / 4)
  let θB : Fin 4 → ℝ := ![0, 1, 0, 0]
  let θA : Fin 4 → ℝ := ![0, 1 / σ₂, -(1 / σ₁), 1]
  have hsin_cont : Continuous (fun s : ℝ ↦ Real.sin (Real.pi / 4 * s)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hx_mem : MemLp ((Set.Icc (-1 : ℝ) 1).indicator (fun s ↦ Real.sin (Real.pi / 4 * s)))
      2 volume := memLp_indicator_of_continuousOn_Icc hsin_cont.continuousOn 2
  let x : Lp ℝ 2 (volume : Measure ℝ) := hx_mem.toLp _
  refine ⟨-1, 1, Real.pi / 4, 1, θA, θB, x, hαβ, hω_ne, one_ne_zero, hω_orth,
    hσ₁_pos.ne', hσ₂_pos.ne', rfl, rfl, rfl, one_ne_zero, rfl,
    by change 1 / σ₂ = 1 / (1 * σ₂); ring,
    by change -(1 / σ₁) = -(1 / (1 * σ₁)); ring, one_ne_zero, fun hpos ↦ ?_⟩
  have hneg := (case2B_family3_item15_rel (p := 2) (q := 2) hαβ le_rfl le_rfl (Real.pi / 4) hω_orth
    1 θA θB rfl rfl rfl rfl (by change 1 / σ₂ = 1 / (1 * σ₂); ring)
    (by change -(1 / σ₁) = -(1 / (1 * σ₁)); ring) one_ne_zero hσ₁_pos.ne' hσ₂_pos.ne').2.1 x
  have hint_sin : ∫ s in Set.Icc (-1 : ℝ) 1, Real.sin (Real.pi / 4 * s) * x s ∂volume = σ₁ := by
    have hae : (fun s ↦ Real.sin (Real.pi / 4 * s) * x s) =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
        fun s ↦ Real.sin (Real.pi / 4 * s) * Real.sin (Real.pi / 4 * s) := by
      filter_upwards [ae_restrict_of_ae hx_mem.coeFn_toLp, ae_restrict_mem measurableSet_Icc]
        with s hs hsIcc
      rw [hs, Set.indicator_of_mem hsIcc]
    rw [integral_congr_ae hae, ← pairingQ_def, pairingQ_trig_sin_sq hαβ.le (Real.pi / 4)]
  have hA3 : θA 3 = 1 := rfl
  have hB1 : θB 1 = 1 := rfl
  have hzero_cos : (fun t : ℝ ↦ 0 * Real.sin (Real.pi / 4 * t) +
      (2 * σ₁ * σ₂) * Real.cos (Real.pi / 4 * t)) =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] 0 := by
    filter_upwards [ae_restrict_of_ae hneg, ae_restrict_of_ae hpos,
      ae_restrict_mem measurableSet_Icc] with t ht1 ht2 htIcc
    have heq := ht1.symm.trans ht2
    have hind : (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t = 1 :=
      Set.indicator_of_mem htIcc _
    have hint_t : ∫ s in Set.Icc (-1 : ℝ) 1,
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (Real.pi / 4 * t) *
          Real.sin (Real.pi / 4 * s) * x s ∂volume =
        Real.cos (Real.pi / 4 * t) * σ₁ := by
      rw [hind, one_mul]
      have hfn : (fun s ↦ Real.cos (Real.pi / 4 * t) * Real.sin (Real.pi / 4 * s) * x s) =
          fun s ↦ Real.cos (Real.pi / 4 * t) * (Real.sin (Real.pi / 4 * s) * x s) := by
        ext s; ring
      rw [hfn, integral_const_mul, hint_sin]
    rw [hA3, hB1, hint_t] at heq
    simp only [Pi.zero_apply, zero_mul, zero_add]
    linarith
  exact (mul_ne_zero (mul_ne_zero two_ne_zero hσ₁_pos.ne') hσ₂_pos.ne')
    (eq_zero_of_ae_sin_cos_eq_zero_on_Icc hαβ hω_ne hzero_cos).2

end Case2BFamily3

end Papers.arxiv_2305_04144
