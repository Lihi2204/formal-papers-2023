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

public import Papers.arxiv_2305_04144.TrigDeterminant

/-!
# Section 4, Example 1 (Case 2A, Items 1–5): Degenerate, Nilpotent, and Single-Axis Regimes

This module formalizes the shared $\theta_{A,4} = 0$ commutator helpers and Items 1–5 of Section 4,
Example 1, Case 2A (`main.tex`, lines 1656–1824) of Djinja,
Silvestrov, and Tumwesigye (`arXiv:2305.04144v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04144».case2_comm_of_theta4_zero`,
  `Papers.«arxiv-2305.04144».case2_commutator_sin_cos_of_theta4_zero`,
  `Papers.«arxiv-2305.04144».case2_comm_iff_sin_cos_coeff_zero`: reusable $\theta_{A,4} = 0$,
  $\theta_{B,4} = 0$ commutator formulas and commutativity criteria for equal-frequency
  trigonometric operators.
* `Papers.«arxiv-2305.04144».case2_item1_sub1` through
  `Papers.«arxiv-2305.04144».case2_item1_sub4`: classifications when
  $\sigma_1 = 0, \sigma_2 \neq 0$.
* `Papers.«arxiv-2305.04144».case2_item2_sub1`,
  `Papers.«arxiv-2305.04144».case2_item2_no_genuine_interval`,
  `Papers.«arxiv-2305.04144».case2_item2_algebraic_subcases`: degenerate-interval analysis and
  purely algebraic parameter classifications when $\sigma_2 = 0$.
* `Papers.«arxiv-2305.04144».case2_item3_sub1`,
  `Papers.«arxiv-2305.04144».case2_item3_sub2`,
  `Papers.«arxiv-2305.04144».case2_item3_other`: classifications for $\delta = 0, \theta_{A,4} = 0$.
* `Papers.«arxiv-2305.04144».case2_item4_sub1`,
  `Papers.«arxiv-2305.04144».case2_item4_sub2`,
  `Papers.«arxiv-2305.04144».case2_item5_sub1`,
  `Papers.«arxiv-2305.04144».case2_item5_sub2`: classifications when $\theta_{A,2} = 0$ or
  $\theta_{A,3} = 0$ with $\delta \neq 0, \sigma_1 \neq 0, \sigma_2 \neq 0$.

## Source correspondence

* Section 4, Example 1, Case 2A, Item 1 (lines 1656–1703): `case2_item1_sub1`–`case2_item1_sub4`.
* Section 4, Example 1, Case 2A, Item 2 (lines 1704–1752): `case2_item2_sub1`,
  `case2_item2_no_genuine_interval`, `case2_item2_algebraic_subcases`.
* Section 4, Example 1, Case 2A, Item 3 (lines 1753–1776): `case2_item3_sub1`,
  `case2_item3_sub2`, `case2_item3_other`.
* Section 4, Example 1, Case 2A, Item 4 (lines 1777–1803): `case2_item4_sub1`, `case2_item4_sub2`.
* Section 4, Example 1, Case 2A, Item 5 (lines 1804–1824): `case2_item5_sub1`, `case2_item5_sub2`.

## Formalization notes

* In Item 2 (line 1705), $\sigma_2 > 0$ holds automatically on $\alpha_1 < \beta_1$ by
  `trigSigma2_pos`, so $\sigma_2 = 0$ forces $\alpha_1 = \beta_1$ and $\sigma_1 = 0$
  (`case2_item2_no_genuine_interval`), and the printed subcase 2 commutator coefficients
  (lines 1719–1720) carry a flipped sign.
* In Item 3 (lines 1639, 1753), nontrivial solutions at $\delta = 0, \theta_{A,4} = 0$ require
  $\theta_{A,2} = 0 \lor \theta_{A,3} = 0$; when both are nonzero only $\theta_B = 0$ solves the
  system (`case2_item3_other`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

section Case2LinearSubcases

private theorem case2_delta_zero_imp_comp_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁)
    (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (θA θB : Fin 4 → ℝ)
    (hsyst : case2System 0 (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0 := by
  simpa only [zero_smul] using case2System_imp_comp_eq (p := p) (q := q) hα₁β₁ hα hβ ω hω hsyst

/-- Sufficient condition for two equal-frequency trigonometric operators `A, B` with
`θA 3 = 0` and `θB 3 = 0` to commute when their `sin(ω t) cos(ω s)` commutator coefficient
vanishes. -/
theorem case2_comm_of_theta4_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁)
    (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {θA θB : Fin 4 → ℝ} (hA4 : θA 3 = 0) (hB4 : θB 3 = 0)
    (hc1 : θA 2 * θB 0 * trigSigma1 α₁ β₁ ω - θB 2 * θA 0 * trigSigma1 α₁ β₁ ω +
      θA 0 * θB 1 * trigSigma2 α₁ β₁ ω - θB 0 * θA 1 * trigSigma2 α₁ β₁ ω = 0) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA := by
  rw [← sub_eq_zero]; ext x
  filter_upwards [prop2_commutator_eq (q := q) hα₁β₁ hα hβ ω hω θA θB x,
    Lp.coeFn_zero ℝ p volume] with t ht hz
  rw [ht, zero_apply, hz, hc1, hA4, hB4]; simp

/-- Almost-everywhere rank-one `sin(ω t) cos(ω s)` formula for `(A ∘L B - B ∘L A) x` when
`θA 3 = 0` and `θB 3 = 0`. -/
theorem case2_commutator_sin_cos_of_theta4_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁)
    (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {θA θB : Fin 4 → ℝ} (hA4 : θA 3 = 0) (hB4 : θB 3 = 0) (c : ℝ)
    (hc : θA 2 * θB 0 * trigSigma1 α₁ β₁ ω - θB 2 * θA 0 * trigSigma1 α₁ β₁ ω +
      θA 0 * θB 1 * trigSigma2 α₁ β₁ ω - θB 0 * θA 1 * trigSigma2 α₁ β₁ ω = c)
    (x : Lp ℝ p volume) :
    (((trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB -
        trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) x :
        Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ c * ∫ s in Set.Icc α₁ β₁,
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
          Real.sin (ω * t) * Real.cos (ω * s) * x s ∂volume := by
  filter_upwards [prop2_commutator_eq (q := q) hα₁β₁ hα hβ ω hω θA θB x] with t ht
  rw [ht, hc, hA4, hB4]
  simp only [mul_zero, zero_mul, sub_self, add_zero]
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)

/-- Exact commutativity criterion `A ∘L B = B ∘L A ↔ c = 0` when `ω ≠ 0`, `θA 3 = 0`, `θB 3 = 0`,
and `c` is the `sin(ω t) cos(ω s)` commutator coefficient. -/
theorem case2_comm_iff_sin_cos_coeff_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁)
    (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {θA θB : Fin 4 → ℝ} (hA4 : θA 3 = 0) (hB4 : θB 3 = 0) (c : ℝ)
    (hc : θA 2 * θB 0 * trigSigma1 α₁ β₁ ω - θB 2 * θA 0 * trigSigma1 α₁ β₁ ω +
      θA 0 * θB 1 * trigSigma2 α₁ β₁ ω - θB 0 * θA 1 * trigSigma2 α₁ β₁ ω = c) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA) ↔ c = 0 := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  rw [prop2_commute_iff (q := q) hα₁β₁ hα hβ ω hω hσ₁ θA θB, hA4, hB4]
  simp only [mul_zero, zero_mul, sub_self, and_true]
  constructor <;> intro h <;> linarith

private theorem omega_orthog_of_sigma1_zero {α₁ β₁ ω : ℝ} (hα₁β₁ : α₁ < β₁)
    (hσ₁ : trigSigma1 α₁ β₁ ω = 0) :
    (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨ (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k) := by
  have hω0 : ω = 0 := by by_contra hne; exact (trigSigma1_pos hα₁β₁ hne).ne' hσ₁
  exact Or.inl ⟨0, by simp [hω0]⟩

/-! #### Item 1 (`σ₂ ≠ 0, σ₁ = 0`) -/

/-- When `σ₁ = 0, θA 0 = 0, θA 1 = 0, θA 3 = 0`, all `θB` solve `case2System`, and the operators
satisfy `AB = δ BA^2 = BA = 0`. -/
theorem case2_item1_sub1 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ}
    (hσ₁ : trigSigma1 α₁ β₁ ω = 0) (δ : ℝ) {θA : Fin 4 → ℝ}
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 0) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    case2System δ 0 (trigSigma2 α₁ β₁ ω) θA θB ∧
    (let A := trigFourOp p q α β α₁ β₁ ω θA
     let B := trigFourOp p q α β α₁ β₁ ω θB
     A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = 0 ∧ B ∘L A = 0) := by
  have hω := omega_orthog_of_sigma1_zero hα₁β₁ hσ₁
  have hsyst : case2System δ 0 (trigSigma2 α₁ β₁ ω) θA θB := by
    simp [case2System_def, hA0, hA1, hA3]
  have hs0 : case2System 0 (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB := by
    rw [hσ₁]; simp [case2System_def, hA0, hA1, hA3]
  have hsBA : case2System 0 (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θB θA := by
    rw [hσ₁]; simp [case2System_def, hA0, hA1, hA3]
  exact ⟨hsyst, case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hσ₁ ▸ hsyst),
    case2_delta_zero_imp_comp_zero hα₁β₁.le hα hβ ω hω θA θB hs0,
    case2_delta_zero_imp_comp_zero hα₁β₁.le hα hβ ω hω θB θA hsBA⟩

/-- When `σ₁ = 0, δ ≠ 0, θA 1 = 1 / (δ * σ₂), θA 3 = 0`, `case2System` is equivalent to
`θB 3 = 0 ∧ θB 0 = δ * θA 0 * θB 1 * σ₂`, and every solution satisfies `AB = δ BA^2 = BA`. -/
theorem case2_item1_sub2 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ}
    (hσ₁ : trigSigma1 α₁ β₁ ω = 0) {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ}
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω)) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    (case2System δ 0 (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 3 = 0 ∧ θB 0 = δ * θA 0 * θB 1 * trigSigma2 α₁ β₁ ω) ∧
    (θB 3 = 0 ∧ θB 0 = δ * θA 0 * θB 1 * trigSigma2 α₁ β₁ ω →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = B ∘L A) := by
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hω := omega_orthog_of_sigma1_zero hα₁β₁ hσ₁
  have hiff : case2System δ 0 (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 3 = 0 ∧ θB 0 = δ * θA 0 * θB 1 * trigSigma2 α₁ β₁ ω := by
    simp only [case2System_def, hA1, hA3, mul_zero, zero_mul, zero_pow two_ne_zero,
      add_zero, zero_add]
    constructor
    · rintro ⟨he1, _, _, he4⟩
      have hB3 : θB 3 = 0 := (mul_eq_zero.mp (by
        calc 1 / δ * θB 3 = 1 / (δ * trigSigma2 α₁ β₁ ω) * θB 3 * trigSigma2 α₁ β₁ ω := by
              field_simp [hδ, hσ₂]
          _ = 0 := he4)).resolve_left (one_div_ne_zero hδ)
      have hB0 : θB 0 = δ * θA 0 * θB 1 * trigSigma2 α₁ β₁ ω := by
        have h' : θA 0 * θB 1 * trigSigma2 α₁ β₁ ω = 1 / δ * θB 0 := by
          calc θA 0 * θB 1 * trigSigma2 α₁ β₁ ω
              = δ * (1 / (δ * trigSigma2 α₁ β₁ ω)) ^ 2 * θB 0 * trigSigma2 α₁ β₁ ω ^ 2 := he1
            _ = 1 / δ * θB 0 := by field_simp [hδ, hσ₂]
        have := congrArg (· * δ) h'; field_simp [hδ] at this; linarith
      exact ⟨hB3, hB0⟩
    · rintro ⟨hB3, hB0⟩
      exact ⟨by rw [hB0]; field_simp [hδ, hσ₂], by field_simp [hδ, hσ₂],
        by simp [hB3], by simp [hB3]⟩
  refine ⟨hiff, fun hsol ↦ ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hσ₁ ▸ hiff.mpr hsol),
    case2_comm_of_theta4_zero hα₁β₁ hα hβ ω hω hA3 hsol.1
      (by rw [hσ₁, hsol.2, hA1]; field_simp [hδ, hσ₂]; ring)⟩⟩

/-- When `σ₁ = 0, δ = 0, θA 0 = 0, θA 1 = 0, θA 3 = 0`, all `θB` solve `case2System` and satisfy
`AB = 0`. -/
theorem case2_item1_sub3 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ}
    (hσ₁ : trigSigma1 α₁ β₁ ω = 0) {θA : Fin 4 → ℝ}
    (hA0 : θA 0 = 0) (hA1 : θA 1 = 0) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    case2System 0 0 (trigSigma2 α₁ β₁ ω) θA θB ∧
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0 :=
  have h := case2_item1_sub1 (p := p) (q := q) hα₁β₁ hα hβ hσ₁ 0 hA0 hA1 hA3 θB
  ⟨h.1, h.2.2.1⟩

/-- When `σ₁ = 0, δ = 0, (θA 0 ≠ 0 ∨ θA 1 ≠ 0), θA 3 = 0` on `α₁ < β₁`, `case2System 0 0 σ₂ θA θB`
is equivalent to `θB 1 = 0 ∧ θB 3 = 0`, and every solution satisfies `AB = 0`. -/
theorem case2_item1_sub4 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ}
    (hσ₁ : trigSigma1 α₁ β₁ ω = 0) {θA : Fin 4 → ℝ}
    (hA01 : θA 0 ≠ 0 ∨ θA 1 ≠ 0) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    (case2System 0 0 (trigSigma2 α₁ β₁ ω) θA θB ↔ θB 1 = 0 ∧ θB 3 = 0) ∧
    (θB 1 = 0 ∧ θB 3 = 0 →
      trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0) := by
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hω := omega_orthog_of_sigma1_zero hα₁β₁ hσ₁
  have hiff : case2System 0 0 (trigSigma2 α₁ β₁ ω) θA θB ↔ θB 1 = 0 ∧ θB 3 = 0 := by
    simp only [case2System_def, hA3, mul_zero, zero_mul, add_zero, zero_add]
    constructor
    · rintro ⟨he1, he2, he3, he4⟩
      rcases hA01 with h0 | h1
      · exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right hσ₂)).resolve_left h0,
          (mul_eq_zero.mp ((mul_eq_zero.mp he3).resolve_right hσ₂)).resolve_left h0⟩
      · exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp he2).resolve_right hσ₂)).resolve_left h1,
          (mul_eq_zero.mp ((mul_eq_zero.mp he4).resolve_right hσ₂)).resolve_left h1⟩
    · rintro ⟨hB1, hB3⟩; simp [hB1, hB3]
  exact ⟨hiff, fun hsol ↦
    case2_delta_zero_imp_comp_zero hα₁β₁.le hα hβ ω hω θA θB (hσ₁ ▸ hiff.mpr hsol)⟩

/-! #### Item 2 (`σ₂ = 0`) -/

/-- When `α₁ ≤ β₁` and `trigSigma1 = trigSigma2 = 0`, the interval collapses to `α₁ = β₁` and both
trigonometric integral operators vanish. -/
theorem case2_item2_sub1 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (ω : ℝ)
    (hσ₁ : trigSigma1 α₁ β₁ ω = 0) (hσ₂ : trigSigma2 α₁ β₁ ω = 0) (θA θB : Fin 4 → ℝ) :
    α₁ = β₁ ∧
    trigFourOp p q α β α₁ β₁ ω θA = 0 ∧
    trigFourOp p q α β α₁ β₁ ω θB = 0 := by
  have heq : α₁ = β₁ := by linarith [trigSigma1_add_trigSigma2 α₁ β₁ ω]
  have hnull : ∀ θ : Fin 4 → ℝ, trigFourOp p q α β α₁ β₁ ω θ = 0 := fun θ ↦ by
    rw [trigFourOp_def]
    refine sepIntOp_eq_zero_of_ae_kernel_eq_zero _ _ (Filter.Eventually.of_forall fun t ↦ ?_)
    have hIcc : volume (Set.Icc α₁ β₁) = 0 := by rw [heq, Set.Icc_self, Real.volume_singleton]
    rw [Measure.restrict_eq_zero.mpr hIcc]
    simp [Filter.EventuallyEq]
  exact ⟨heq, hnull θA, hnull θB⟩

/-- On any interval `α₁ ≤ β₁`, `trigSigma2 α₁ β₁ ω = 0` forces `α₁ = β₁` and `trigSigma1 = 0`. -/
theorem case2_item2_no_genuine_interval {α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (ω : ℝ)
    (hσ₂ : trigSigma2 α₁ β₁ ω = 0) :
    α₁ = β₁ ∧ trigSigma1 α₁ β₁ ω = 0 := by
  have heq : α₁ = β₁ := le_antisymm hα₁β₁ (le_of_not_gt fun h ↦ (trigSigma2_pos h ω).ne' hσ₂)
  exact ⟨heq, by linarith [trigSigma1_add_trigSigma2 α₁ β₁ ω]⟩

/-- Algebraic `case2System` characterizations when `σ₂ = 0, σ₁ ≠ 0, θA 3 = 0`, including the
commutator-coefficient vanishing condition when `θA 2 = 0`. -/
theorem case2_item2_algebraic_subcases {δ σ₁ : ℝ} (hσ₁ : σ₁ ≠ 0) {θA θB : Fin 4 → ℝ}
    (hA3 : θA 3 = 0) :
    (θA 2 = 0 → case2System δ σ₁ 0 θA θB ∧
      ((θA 2 * θB 0 * σ₁ - θB 2 * θA 0 * σ₁ = 0 ∧ (θB 0 * θA 3 - θA 0 * θB 3) * σ₁ = 0) ↔
        θA 0 = 0 ∨ (θB 2 = 0 ∧ θB 3 = 0))) ∧
    (δ = 0 → θA 2 ≠ 0 →
      (case2System 0 σ₁ 0 θA θB ↔ θB 0 = 0 ∧ θB 2 = 0)) ∧
    (δ ≠ 0 → θA 0 = 0 → θA 2 ≠ 0 → θA 2 ≠ 1 / (δ * σ₁) →
      (case2System δ σ₁ 0 θA θB ↔ θB 0 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0)) ∧
    (δ ≠ 0 → θA 2 = 1 / (δ * σ₁) →
      (case2System δ σ₁ 0 θA θB ↔ θB 3 = 0 ∧ θB 0 = δ * θA 0 * θB 2 * σ₁)) := by
  refine ⟨fun hA2 ↦ ⟨by simp [case2System_def, hA2, hA3], ?_⟩,
    fun _ hA2 ↦ ?_, fun hδ hA0 hA2 hA2' ↦ ?_, fun hδ hA2 ↦ ?_⟩
  · simp only [hA2, hA3, zero_mul, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero, hσ₁, or_false]
    tauto
  · simp only [case2System_def, hA3, mul_zero, zero_mul, add_zero]
    exact ⟨fun ⟨he1, _, he3, _⟩ ↦
      ⟨(mul_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right hσ₁)).resolve_left hA2,
       (mul_eq_zero.mp ((mul_eq_zero.mp he3).resolve_right hσ₁)).resolve_left hA2⟩,
      fun ⟨hB0, hB2⟩ ↦ by simp [hB0, hB2]⟩
  · simp only [case2System_def, hA0, hA3, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero]
    have hfac : θA 2 * σ₁ * (1 - δ * θA 2 * σ₁) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hA2 hσ₁) fun h1 ↦
        hA2' (eq_div_of_mul_eq (mul_ne_zero hδ hσ₁) (by linarith))
    exact ⟨fun ⟨he1, _, he3, he4⟩ ↦
      ⟨(mul_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right hσ₁)).resolve_left hA2,
       (mul_eq_zero.mp (by linear_combination he3 :
          θA 2 * σ₁ * (1 - δ * θA 2 * σ₁) * θB 2 = 0)).resolve_left hfac,
       (mul_eq_zero.mp (by linear_combination -he4 :
          (δ * θA 2 ^ 2 * σ₁ ^ 2) * θB 3 = 0)).resolve_left
         (mul_ne_zero (mul_ne_zero hδ (pow_ne_zero 2 hA2)) (pow_ne_zero 2 hσ₁))⟩,
      fun ⟨hB0, hB2, hB3⟩ ↦ by simp [hB0, hB2, hB3]⟩
  · simp only [case2System_def, hA3, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero]
    constructor
    · rintro ⟨he1, _, _, he4⟩
      have hB3 : θB 3 = 0 := (mul_eq_zero.mp (by
        calc 1 / δ * θB 3 = δ * θA 2 ^ 2 * θB 3 * σ₁ ^ 2 := by rw [hA2]; field_simp [hδ, hσ₁]
          _ = 0 := he4.symm)).resolve_left (one_div_ne_zero hδ)
      have hB0 : θB 0 = δ * θA 0 * θB 2 * σ₁ := by
        have h' : 1 / δ * θB 0 = θA 0 * θB 2 * σ₁ := by
          calc 1 / δ * θB 0 = θA 2 * θB 0 * σ₁ := by rw [hA2]; field_simp [hδ, hσ₁]
            _ = δ * θA 2 * θA 0 * θB 2 * σ₁ ^ 2 := he1
            _ = θA 0 * θB 2 * σ₁ := by rw [hA2]; field_simp [hδ, hσ₁]
        have := congrArg (· * δ) h'; field_simp [hδ] at this; linarith
      exact ⟨hB3, hB0⟩
    · rintro ⟨hB3, hB0⟩
      exact ⟨by rw [hA2, hB0]; field_simp [hδ, hσ₁], by simp [hB3],
        by rw [hA2]; field_simp [hδ, hσ₁], by simp [hB3]⟩

/-! #### Item 3 (`σ₁ ≠ 0, σ₂ ≠ 0, δ = 0, θA 3 = 0`) -/

/-- When `δ = 0, θA 1 = 0, θA 2 ≠ 0, θA 3 = 0` and `ω ≠ 0`, `case2System` is equivalent to
`θB 0 = -(θA 0 * σ₂ * θB 1) / (θA 2 * σ₁) ∧ θB 2 = -(θA 0 * σ₂ * θB 3) / (θA 2 * σ₁)` and
every solution satisfies `AB = 0`. -/
theorem case2_item3_sub1 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {θA : Fin 4 → ℝ} (hA1 : θA 1 = 0) (hA2 : θA 2 ≠ 0) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System 0 σ₁ σ₂ θA θB ↔
      θB 0 = -(θA 0 * σ₂ * θB 1) / (θA 2 * σ₁) ∧
      θB 2 = -(θA 0 * σ₂ * θB 3) / (θA 2 * σ₁)) ∧
    (θB 0 = -(θA 0 * σ₂ * θB 1) / (θA 2 * σ₁) ∧
      θB 2 = -(θA 0 * σ₂ * θB 3) / (θA 2 * σ₁) →
      trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hden : θA 2 * trigSigma1 α₁ β₁ ω ≠ 0 := mul_ne_zero hA2 hσ₁
  have hiff : case2System 0 (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = -(θA 0 * trigSigma2 α₁ β₁ ω * θB 1) / (θA 2 * trigSigma1 α₁ β₁ ω) ∧
      θB 2 = -(θA 0 * trigSigma2 α₁ β₁ ω * θB 3) / (θA 2 * trigSigma1 α₁ β₁ ω) := by
    simp only [case2System_def, hA1, hA3, mul_zero, zero_mul, add_zero]
    exact ⟨fun ⟨he1, _, he3, _⟩ ↦
      ⟨eq_div_of_mul_eq hden (by linarith), eq_div_of_mul_eq hden (by linarith)⟩,
      fun ⟨hB0, hB2⟩ ↦ ⟨by rw [hB0]; field_simp [hA2, hσ₁]; ring, trivial,
        by rw [hB2]; field_simp [hA2, hσ₁]; ring, trivial⟩⟩
  exact ⟨hiff, fun hsol ↦
    case2_delta_zero_imp_comp_zero hα₁β₁.le hα hβ ω hω θA θB (hiff.mpr hsol)⟩

/-- When `δ = 0, θA 2 = 0, (θA 0 ≠ 0 ∨ θA 1 ≠ 0), θA 3 = 0`, `case2System` is equivalent to
`θB 1 = 0 ∧ θB 3 = 0` and every solution satisfies `AB = 0`. -/
theorem case2_item3_sub2 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {θA : Fin 4 → ℝ} (hA2 : θA 2 = 0) (hA01 : θA 0 ≠ 0 ∨ θA 1 ≠ 0) (hA3 : θA 3 = 0)
    (θB : Fin 4 → ℝ) :
    (case2System 0 (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 1 = 0 ∧ θB 3 = 0) ∧
    (θB 1 = 0 ∧ θB 3 = 0 →
      trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB = 0) := by
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hiff : case2System 0 (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 1 = 0 ∧ θB 3 = 0 := by
    simp only [case2System_def, hA2, hA3, mul_zero, zero_mul, add_zero, zero_add]
    exact ⟨fun ⟨he1, he2, he3, he4⟩ ↦ hA01.elim
      (fun h0 ↦ ⟨(mul_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right hσ₂)).resolve_left h0,
        (mul_eq_zero.mp ((mul_eq_zero.mp he3).resolve_right hσ₂)).resolve_left h0⟩)
      (fun h1 ↦ ⟨(mul_eq_zero.mp ((mul_eq_zero.mp he2).resolve_right hσ₂)).resolve_left h1,
        (mul_eq_zero.mp ((mul_eq_zero.mp he4).resolve_right hσ₂)).resolve_left h1⟩),
      fun ⟨hB1, hB3⟩ ↦ by simp [hB1, hB3]⟩
  exact ⟨hiff, fun hsol ↦
    case2_delta_zero_imp_comp_zero hα₁β₁.le hα hβ ω hω θA θB (hiff.mpr hsol)⟩

/-- Complementary `δ = 0, θA 3 = 0` branches: if `θA 1 ≠ 0 ∧ θA 2 ≠ 0` then only `θB = 0` solves
`case2System`, whereas if `θA = 0` then every `θB` solves `case2System`. -/
theorem case2_item3_other {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    {θA : Fin 4 → ℝ} (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    (θA 1 ≠ 0 → θA 2 ≠ 0 → (case2System 0 σ₁ σ₂ θA θB ↔ θB = 0)) ∧
    (θA = 0 → case2System 0 σ₁ σ₂ θA θB) := by
  refine ⟨fun hA1 hA2 ↦ ⟨fun hsyst ↦ ?_, by rintro rfl; simp [case2System_def]⟩,
    fun hA0 ↦ by simp [case2System_def, hA0]⟩
  have hdet : (case2Matrix 0 σ₁ σ₂ θA).det ≠ 0 := by
    rw [case2Matrix_det_theta4_zero 0 σ₁ σ₂ hA3]; simp only [zero_mul, sub_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA2 hσ₁) (mul_ne_zero hA1 hσ₂))
      (mul_ne_zero hA2 hσ₁)) (mul_ne_zero hA1 hσ₂)
  by_contra hne
  exact hdet ((exists_nonzero_case2System_iff_det_eq_zero 0 σ₁ σ₂ θA).mp ⟨θB, hne, hsyst⟩)

/-! #### Item 4 (`θA 1 = 0, θA 3 = 0, θA 2 ≠ 1 / (δ * σ₁), δ ≠ 0, σ₁ ≠ 0, σ₂ ≠ 0`) -/

/-- When `δ ≠ 0, θA 1 = 0, θA 2 ≠ 0, θA 2 ≠ 1 / (δ * σ₁), θA 3 = 0`, `case2System` is equivalent
to `θB 0 = -(θA 0 * σ₂ * θB 1) / (θA 2 * σ₁) ∧ θB 2 = 0 ∧ θB 3 = 0`, and every solution satisfies
`AB = δ BA^2 = BA = 0`. -/
theorem case2_item4_sub1 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ} (hA1 : θA 1 = 0) (hA2 : θA 2 ≠ 0)
    (hA2' : θA 2 ≠ 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System δ σ₁ σ₂ θA θB ↔
      θB 0 = -(θA 0 * σ₂ * θB 1) / (θA 2 * σ₁) ∧ θB 2 = 0 ∧ θB 3 = 0) ∧
    (θB 0 = -(θA 0 * σ₂ * θB 1) / (θA 2 * σ₁) ∧ θB 2 = 0 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = 0 ∧ B ∘L A = 0) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hden : θA 2 * trigSigma1 α₁ β₁ ω ≠ 0 := mul_ne_zero hA2 hσ₁
  have hfac : θA 2 * trigSigma1 α₁ β₁ ω * (1 - δ * θA 2 * trigSigma1 α₁ β₁ ω) ≠ 0 :=
    mul_ne_zero hden fun h1 ↦ hA2' (eq_div_of_mul_eq (mul_ne_zero hδ hσ₁) (by linarith))
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = -(θA 0 * trigSigma2 α₁ β₁ ω * θB 1) / (θA 2 * trigSigma1 α₁ β₁ ω) ∧
      θB 2 = 0 ∧ θB 3 = 0 := by
    simp only [case2System_def, hA1, hA3, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero]
    constructor
    · rintro ⟨he1, _, he3, he4⟩
      have hB3 : θB 3 = 0 := (mul_eq_zero.mp (by linear_combination -he4 :
        (δ * θA 2 ^ 2 * trigSigma1 α₁ β₁ ω ^ 2) * θB 3 = 0)).resolve_left
        (mul_ne_zero (mul_ne_zero hδ (pow_ne_zero 2 hA2)) (pow_ne_zero 2 hσ₁))
      have hB2 : θB 2 = 0 := by
        rw [hB3] at he3
        exact (mul_eq_zero.mp (by linear_combination he3 :
          θA 2 * trigSigma1 α₁ β₁ ω * (1 - δ * θA 2 * trigSigma1 α₁ β₁ ω) * θB 2 = 0)).resolve_left
          hfac
      rw [hB2] at he1; exact ⟨eq_div_of_mul_eq hden (by linarith), hB2, hB3⟩
    · rintro ⟨hB0, hB2, hB3⟩
      exact ⟨by rw [hB0, hB2]; field_simp [hden]; ring, by simp [hB3],
        by simp [hB2, hB3], by simp [hB3]⟩
  refine ⟨hiff, fun ⟨hB0, hB2, hB3⟩ ↦ ?_⟩
  have hAB0 := case2_delta_zero_imp_comp_zero (p := p) (q := q) hα₁β₁.le hα hβ ω hω θA θB (by
    rw [case2System_def, hA1, hA3, hB0, hB2, hB3]
    exact ⟨by field_simp [hden]; ring, by ring, by ring, by ring⟩)
  have hcomm := case2_comm_of_theta4_zero (p := p) (q := q) hα₁β₁ hα hβ ω hω hA3 hB3
    (by rw [hA1, hB2, hB0]; field_simp [hden]; ring)
  exact ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hiff.mpr ⟨hB0, hB2, hB3⟩),
    hAB0, hcomm.symm.trans hAB0⟩

/-- When `θA 0 ≠ 0, θA 1 = 0, θA 2 = 0, θA 3 = 0`, `case2System` is equivalent to
`θB 1 = 0 ∧ θB 3 = 0`, with `AB = δ BA^2 = 0`, commutator coefficient `-(θB 2 * θA 0 * σ₁)`, and
`AB = BA ↔ θA 0 = 0 ∨ θB 2 = 0`. -/
theorem case2_item4_sub2 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) {θA : Fin 4 → ℝ} (hA0 : θA 0 ≠ 0) (hA1 : θA 1 = 0) (hA2 : θA 2 = 0)
    (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System δ σ₁ σ₂ θA θB ↔ θB 1 = 0 ∧ θB 3 = 0) ∧
    (θB 1 = 0 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = 0 ∧
      (∀ x : Lp ℝ p volume,
        (((A ∘L B - B ∘L A) x : Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
          fun t ↦ -(θB 2 * θA 0 * σ₁) * ∫ s in Set.Icc α₁ β₁,
            (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
              Real.sin (ω * t) * Real.cos (ω * s) * x s ∂volume) ∧
      (A ∘L B = B ∘L A ↔ θA 0 = 0 ∨ θB 2 = 0)) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 1 = 0 ∧ θB 3 = 0 := by
    simp only [case2System_def, hA1, hA2, hA3, mul_zero, zero_mul, zero_pow two_ne_zero,
      add_zero, zero_add]
    exact ⟨fun ⟨he1, _, he3, _⟩ ↦
      ⟨(mul_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right hσ₂)).resolve_left hA0,
       (mul_eq_zero.mp ((mul_eq_zero.mp he3).resolve_right hσ₂)).resolve_left hA0⟩,
      fun ⟨hB1, hB3⟩ ↦ by simp [hB1, hB3]⟩
  refine ⟨hiff, fun ⟨hB1, hB3⟩ ↦ ?_⟩
  have hc : θA 2 * θB 0 * trigSigma1 α₁ β₁ ω - θB 2 * θA 0 * trigSigma1 α₁ β₁ ω +
      θA 0 * θB 1 * trigSigma2 α₁ β₁ ω - θB 0 * θA 1 * trigSigma2 α₁ β₁ ω =
      -(θB 2 * θA 0 * trigSigma1 α₁ β₁ ω) := by rw [hA1, hA2, hB1]; ring
  refine ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hiff.mpr ⟨hB1, hB3⟩),
    case2_delta_zero_imp_comp_zero hα₁β₁.le hα hβ ω hω θA θB
      (by simp [case2System_def, hA1, hA2, hA3, hB1, hB3]),
    fun x ↦ case2_commutator_sin_cos_of_theta4_zero hα₁β₁ hα hβ ω hω hA3 hB3 _ hc x, ?_⟩
  rw [case2_comm_iff_sin_cos_coeff_zero hα₁β₁ hα hβ hω0 hω hA3 hB3 _ hc]
  simp only [neg_eq_zero, mul_eq_zero, hσ₁, or_false]; exact or_comm

/-! #### Item 5 (`θA 1 ≠ 0, θA 2 = 0, θA 3 = 0, δ ≠ 0, σ₁ ≠ 0, σ₂ ≠ 0`) -/

/-- When `δ ≠ 0, θA 1 ≠ 0, θA 1 ≠ 1 / (δ * σ₂), θA 2 = 0, θA 3 = 0`, `case2System` is equivalent
to `θB 0 = -(θA 0 * σ₁ * θB 2) / (θA 1 * σ₂) ∧ θB 1 = 0 ∧ θB 3 = 0`, and every solution satisfies
`AB = δ BA^2 = BA = 0`. -/
theorem case2_item5_sub1 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ} (hA1 : θA 1 ≠ 0)
    (hA1' : θA 1 ≠ 1 / (δ * trigSigma2 α₁ β₁ ω)) (hA2 : θA 2 = 0) (hA3 : θA 3 = 0)
    (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System δ σ₁ σ₂ θA θB ↔
      θB 0 = -(θA 0 * σ₁ * θB 2) / (θA 1 * σ₂) ∧ θB 1 = 0 ∧ θB 3 = 0) ∧
    (θB 0 = -(θA 0 * σ₁ * θB 2) / (θA 1 * σ₂) ∧ θB 1 = 0 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = 0 ∧ B ∘L A = 0) := by
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hden : θA 1 * trigSigma2 α₁ β₁ ω ≠ 0 := mul_ne_zero hA1 hσ₂
  have hfac : θA 1 * trigSigma2 α₁ β₁ ω * (1 - δ * θA 1 * trigSigma2 α₁ β₁ ω) ≠ 0 :=
    mul_ne_zero hden fun h1 ↦ hA1' (eq_div_of_mul_eq (mul_ne_zero hδ hσ₂) (by linarith))
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = -(θA 0 * trigSigma1 α₁ β₁ ω * θB 2) / (θA 1 * trigSigma2 α₁ β₁ ω) ∧
      θB 1 = 0 ∧ θB 3 = 0 := by
    simp only [case2System_def, hA2, hA3, mul_zero, zero_mul, zero_pow two_ne_zero,
      add_zero, zero_add]
    constructor
    · rintro ⟨he1, he2, _, he4⟩
      have hB3 : θB 3 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp he4).resolve_right hσ₂)).resolve_left hA1
      have hB1 : θB 1 = 0 := by
        rw [hB3] at he2
        exact (mul_eq_zero.mp (by linear_combination he2 :
          θA 1 * trigSigma2 α₁ β₁ ω * (1 - δ * θA 1 * trigSigma2 α₁ β₁ ω) * θB 1 = 0)).resolve_left
          hfac
      rw [hB1] at he1
      have h0 : θB 0 * (θA 1 * trigSigma2 α₁ β₁ ω) + θA 0 * trigSigma1 α₁ β₁ ω * θB 2 = 0 :=
        (mul_eq_zero.mp (by linear_combination -he1 :
          (δ * (θA 1 * trigSigma2 α₁ β₁ ω)) *
            (θB 0 * (θA 1 * trigSigma2 α₁ β₁ ω) +
              θA 0 * trigSigma1 α₁ β₁ ω * θB 2) = 0)).resolve_left
          (mul_ne_zero hδ hden)
      exact ⟨eq_div_of_mul_eq hden (by linarith), hB1, hB3⟩
    · rintro ⟨hB0, hB1, hB3⟩
      exact ⟨by rw [hB0, hB1]; field_simp [hden]; ring, by simp [hB1, hB3],
        by simp [hB3], by simp [hB3]⟩
  refine ⟨hiff, fun ⟨hB0, hB1, hB3⟩ ↦ ?_⟩
  have hAB0 := case2_delta_zero_imp_comp_zero (p := p) (q := q) hα₁β₁.le hα hβ ω hω θA θB
    (by simp [case2System_def, hA2, hA3, hB1, hB3])
  have hcomm := case2_comm_of_theta4_zero (p := p) (q := q) hα₁β₁ hα hβ ω hω hA3 hB3
    (by rw [hA2, hB1, hB0]; field_simp [hden]; ring)
  exact ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hiff.mpr ⟨hB0, hB1, hB3⟩),
    hAB0, hcomm.symm.trans hAB0⟩

/-- When `δ ≠ 0, θA 1 = 1 / (δ * σ₂), θA 2 = 0, θA 3 = 0`, `case2System` is equivalent to
`θB 0 = δ * θA 0 * (σ₂ * θB 1 - σ₁ * θB 2) ∧ θB 3 = 0`, and every solution satisfies
`AB = δ BA^2 = BA`. -/
theorem case2_item5_sub2 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ} (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hA2 : θA 2 = 0) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System δ σ₁ σ₂ θA θB ↔
      θB 0 = δ * θA 0 * (σ₂ * θB 1 - σ₁ * θB 2) ∧ θB 3 = 0) ∧
    (θB 0 = δ * θA 0 * (σ₂ * θB 1 - σ₁ * θB 2) ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = B ∘L A) := by
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = δ * θA 0 * (trigSigma2 α₁ β₁ ω * θB 1 - trigSigma1 α₁ β₁ ω * θB 2) ∧
      θB 3 = 0 := by
    simp only [case2System_def, hA1, hA2, hA3, mul_zero, zero_mul, zero_pow two_ne_zero,
      add_zero, zero_add]
    constructor
    · rintro ⟨he1, _, _, he4⟩
      have hB3 : θB 3 = 0 := (mul_eq_zero.mp (by
        calc 1 / δ * θB 3 = 1 / (δ * trigSigma2 α₁ β₁ ω) * θB 3 * trigSigma2 α₁ β₁ ω := by
              field_simp [hδ, hσ₂]
          _ = 0 := he4)).resolve_left (one_div_ne_zero hδ)
      have hB0 : θB 0 = δ * θA 0 * (trigSigma2 α₁ β₁ ω * θB 1 - trigSigma1 α₁ β₁ ω * θB 2) := by
        have := congrArg (· * δ) he1; field_simp [hδ, hσ₂] at this; linarith
      exact ⟨hB0, hB3⟩
    · rintro ⟨hB0, hB3⟩
      exact ⟨by rw [hB0]; field_simp [hδ, hσ₂]; ring, by rw [hB3]; field_simp [hδ, hσ₂]; ring,
        by simp [hB3], by simp [hB3]⟩
  refine ⟨hiff, fun ⟨hB0, hB3⟩ ↦
    ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hiff.mpr ⟨hB0, hB3⟩),
      case2_comm_of_theta4_zero hα₁β₁ hα hβ ω hω hA3 hB3
        (by rw [hA1, hA2, hB0]; field_simp [hδ, hσ₂]; ring)⟩⟩

end Case2LinearSubcases

end Papers.arxiv_2305_04144
