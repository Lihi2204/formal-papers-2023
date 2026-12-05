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

import Papers.arxiv_2305_04144.TrigFixedALinear

/-!
# Section 4, Example 1 (Case 2A, Items 6–8): Resonant Fixed-$A$ Regimes and Boundary Families

This module formalizes Items 6–8 and the omitted sign-boundary families of Section 4, Example 1,
Case 2A (`main.tex`, lines 1825–1993) of Djinja, Silvestrov, and
Tumwesigye (`arXiv:2305.04144v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04144».case2_item6_sub1` through
  `Papers.«arxiv-2305.04144».case2_item6_sub7`: resonant regime
  $\theta_{A,3} = 1 / (\delta\sigma_1)$, $\theta_{A,4} = 0$ across all seven parameter subcases.
* `Papers.«arxiv-2305.04144».case2_item6_sub3_boundary`: extra non-commuting solution family at the
  omitted boundary $\theta_{A,1} = 0, \theta_{A,2} = -1 / (\delta\sigma_2),
  \theta_{A,3} = 1 / (\delta\sigma_1), \theta_{A,4} = 0$.
* `Papers.«arxiv-2305.04144».case2_item7`,
  `Papers.«arxiv-2305.04144».case2_item7_boundary`: resonant regime
  $\theta_{A,2} = 1 / (\delta\sigma_2), \theta_{A,4} = 0$ for
  $\theta_{A,3} \neq \pm 1/(\delta\sigma_1)$ and the extra 2-parameter non-commuting boundary
  family at $\theta_{A,3} = -1/(\delta\sigma_1)$.
* `Papers.«arxiv-2305.04144».case2_item8`: quadratic regime
  $\theta_{A,3} = \delta\theta_{A,2}^2\sigma_2^2 / \sigma_1, \theta_{A,4} = 0$.

## Source correspondence

* Section 4, Example 1, Case 2A, Item 6 (lines 1825–1959): `case2_item6_sub1`–`case2_item6_sub7`,
  `case2_item6_sub3_boundary`.
* Section 4, Example 1, Case 2A, Item 7 (lines 1960–1975): `case2_item7`, `case2_item7_boundary`.
* Section 4, Example 1, Case 2A, Item 8 (lines 1976–1993): `case2_item8`.

## Formalization notes

* In Item 6, subcase 3 (line 1885), the exclusion $\theta_{A,2}\sigma_2\delta \neq -1$ is omitted;
  at $\theta_{A,2} = -1/(\delta\sigma_2)$ with $\theta_{A,1} = 0$, $\theta_{B,1}$ remains free and
  yields non-commuting solutions whenever $\theta_{B,1} \neq 0$ (`case2_item6_sub3_boundary`).
* In Item 7 (line 1960), the exclusion $\theta_{A,3} \neq -1/(\delta\sigma_1)$ is omitted; at
  $\theta_{A,3} = -1/(\delta\sigma_1)$, $\theta_{B,4}$ remains free and yields a 2-parameter
  family that fails to commute whenever $\theta_{B,4} \neq 0$ (`case2_item7_boundary`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

section Case2ResonantSubcases

private theorem case2_resonant_commutator_pkg {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁)
    (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} {θA θB : Fin 4 → ℝ}
    (hsyst : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB)
    (hA4 : θA 3 = 0) (hB4 : θB 3 = 0) (c : ℝ)
    (hc : θA 2 * θB 0 * trigSigma1 α₁ β₁ ω - θB 2 * θA 0 * trigSigma1 α₁ β₁ ω +
      θA 0 * θB 1 * trigSigma2 α₁ β₁ ω - θB 0 * θA 1 * trigSigma2 α₁ β₁ ω = c)
    {P : Prop} (hP : c = 0 ↔ P) :
    let A := trigFourOp p q α β α₁ β₁ ω θA; let B := trigFourOp p q α β α₁ β₁ ω θB
    A ∘L B = δ • (B ∘L (A ∘L A)) ∧
    (∀ x : Lp ℝ p volume, (((A ∘L B - B ∘L A) x : Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ c * ∫ s in Set.Icc α₁ β₁,
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
          Real.sin (ω * t) * Real.cos (ω * s) * x s ∂volume) ∧
    (A ∘L B = B ∘L A ↔ P) := by
  refine ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω hsyst,
    fun x ↦ case2_commutator_sin_cos_of_theta4_zero hα₁β₁ hα hβ ω hω hA4 hB4 c hc x, ?_⟩
  exact (case2_comm_iff_sin_cos_coeff_zero hα₁β₁ hα hβ hω0 hω hA4 hB4 c hc).trans hP

/-! #### Item 6 (`θA 2 = 1 / (δ * σ₁), θA 3 = 0, δ ≠ 0, σ₁ ≠ 0, σ₂ ≠ 0`) -/

private theorem case2_item6_eq4 {δ σ₁ σ₂ : ℝ} (hδ : δ ≠ 0) (hσ₁ : σ₁ ≠ 0) {θA θB : Fin 4 → ℝ}
    (hA2 : θA 2 = 1 / (δ * σ₁)) (hA3 : θA 3 = 0)
    (he4 : θA 3 * θB 2 * σ₁ + θA 1 * θB 3 * σ₂ =
      δ * θA 2 ^ 2 * θB 3 * σ₁ ^ 2 + δ * θA 3 * θA 2 * θB 1 * σ₁ * σ₂ +
        δ * θA 3 * θA 0 * θB 3 * σ₁ * σ₂ + δ * θA 1 * θA 3 * θB 1 * σ₂ ^ 2) :
    (θA 1 * σ₂ - 1 / δ) * θB 3 = 0 := by
  rw [hA2, hA3] at he4
  have h1 : δ * (1 / (δ * σ₁)) ^ 2 * θB 3 * σ₁ ^ 2 = 1 / δ * θB 3 := by field_simp [hδ, hσ₁]
  simp only [zero_mul, mul_zero, add_zero, zero_add] at he4
  rw [h1] at he4; linarith

/-- When `θA 2 = 1/(δ σ₁), θA 3 = 0, θA 1 * σ₂ * δ ≠ ±1, θA 0 ≠ 0, θA 1 ≠ 0`, `case2System` is
equivalent to `θB 2 = -(θB 0 * (δ * σ₂ * θA 1 - 1)) / (δ * θA 0 * σ₁) ∧ θB 1 = 0 ∧ θB 3 = 0`,
and every solution satisfies `AB = δ BA^2 = BA`. -/
theorem case2_item6_sub1 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ}
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0)
    (hA1p : θA 1 * trigSigma2 α₁ β₁ ω * δ ≠ 1) (hA1m : θA 1 * trigSigma2 α₁ β₁ ω * δ ≠ -1)
    (hA0 : θA 0 ≠ 0) (hA1 : θA 1 ≠ 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System δ σ₁ σ₂ θA θB ↔
      θB 2 = -(θB 0 * (δ * σ₂ * θA 1 - 1)) / (δ * θA 0 * σ₁) ∧ θB 1 = 0 ∧ θB 3 = 0) ∧
    (θB 2 = -(θB 0 * (δ * σ₂ * θA 1 - 1)) / (δ * θA 0 * σ₁) ∧ θB 1 = 0 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = B ∘L A) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hden : δ * θA 0 * trigSigma1 α₁ β₁ ω ≠ 0 := mul_ne_zero (mul_ne_zero hδ hA0) hσ₁
  have h1m : θA 1 * trigSigma2 α₁ β₁ ω - 1 / δ ≠ 0 := fun h ↦ hA1p (by
    have := congrArg (· * δ) h; field_simp [hδ] at this; linarith)
  have h1p : 1 + δ * θA 1 * trigSigma2 α₁ β₁ ω ≠ 0 := fun h ↦ hA1m (by linarith)
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 2 = -(θB 0 * (δ * trigSigma2 α₁ β₁ ω * θA 1 - 1)) /
        (δ * θA 0 * trigSigma1 α₁ β₁ ω) ∧ θB 1 = 0 ∧ θB 3 = 0 := by
    rw [case2System_def]
    constructor
    · rintro ⟨he1, he2, _, he4⟩
      have hB3 : θB 3 = 0 :=
        (mul_eq_zero.mp (case2_item6_eq4 hδ hσ₁ hA2 hA3 he4)).resolve_left h1m
      have hB1 : θB 1 = 0 := by
        rw [hA2, hA3, hB3] at he2; simp only [zero_mul, mul_zero, add_zero, zero_add] at he2
        exact (mul_eq_zero.mp (by linear_combination he2 :
          θA 1 * trigSigma2 α₁ β₁ ω * (1 - δ * θA 1 * trigSigma2 α₁ β₁ ω) * θB 1 = 0)).resolve_left
          (mul_ne_zero (mul_ne_zero hA1 hσ₂) fun h ↦ hA1p (by linarith))
      rw [hA2, hA3, hB1] at he1; simp only [zero_mul, mul_zero, add_zero] at he1
      have hlin : (1 + δ * θA 1 * trigSigma2 α₁ β₁ ω) *
          (θB 2 * (δ * θA 0 * trigSigma1 α₁ β₁ ω) +
            θB 0 * (δ * trigSigma2 α₁ β₁ ω * θA 1 - 1)) = 0 := by
        have := congrArg (· * δ) he1; field_simp [hδ, hσ₁] at this; linear_combination -this
      exact ⟨eq_div_of_mul_eq hden (by linarith [(mul_eq_zero.mp hlin).resolve_left h1p]),
        hB1, hB3⟩
    · rintro ⟨hB2, hB1, hB3⟩
      rw [hA2, hA3, hB1, hB2, hB3]
      exact ⟨by field_simp [hδ, hσ₁, hA0]; ring, by ring,
        by field_simp [hδ, hσ₁]; ring, by ring⟩
  refine ⟨hiff, fun ⟨hB2, hB1, hB3⟩ ↦
    ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hiff.mpr ⟨hB2, hB1, hB3⟩),
      case2_comm_of_theta4_zero hα₁β₁ hα hβ ω hω hA3 hB3
        (by rw [hA2, hB1, hB2]; field_simp [hδ, hσ₁, hA0]; ring)⟩⟩

/-- When `θA 2 = 1/(δ σ₁), θA 1 = -1/(δ σ₂), θA 3 = 0`, `case2System` is equivalent to
`θB 1 = 0 ∧ θB 3 = 0`, with `AB = δ BA^2`, commutator coefficient
`2 * θB 0 / δ - σ₁ * θA 0 * θB 2`, and `AB = BA ↔ θB 0 = δ / 2 * σ₁ * θA 0 * θB 2`. -/
theorem case2_item6_sub2 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ}
    (hA1 : θA 1 = -(1 / (δ * trigSigma2 α₁ β₁ ω)))
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System δ σ₁ σ₂ θA θB ↔ θB 1 = 0 ∧ θB 3 = 0) ∧
    (θB 1 = 0 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA; let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧
      (∀ x : Lp ℝ p volume, (((A ∘L B - B ∘L A) x : Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ (2 * θB 0 / δ - σ₁ * θA 0 * θB 2) * ∫ s in Set.Icc α₁ β₁,
          (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
            Real.sin (ω * t) * Real.cos (ω * s) * x s ∂volume) ∧
      (A ∘L B = B ∘L A ↔ θB 0 = δ / 2 * σ₁ * θA 0 * θB 2)) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 1 = 0 ∧ θB 3 = 0 := by
    rw [case2System_def]
    constructor
    · rintro ⟨_, he2, _, he4⟩
      have hB3 : θB 3 = 0 := by
        have h4 := case2_item6_eq4 hδ hσ₁ hA2 hA3 he4
        rw [show θA 1 * trigSigma2 α₁ β₁ ω - 1 / δ = -(2 / δ) by
          rw [hA1]; field_simp [hδ, hσ₂]; ring] at h4
        exact (mul_eq_zero.mp h4).resolve_left (neg_ne_zero.mpr (div_ne_zero two_ne_zero hδ))
      have hB1 : θB 1 = 0 := by
        rw [hA1, hA2, hA3, hB3] at he2; simp only [zero_mul, mul_zero, add_zero, zero_add] at he2
        have := congrArg (· * δ) he2; field_simp [hδ, hσ₂] at this; linarith
      exact ⟨hB1, hB3⟩
    · rintro ⟨hB1, hB3⟩
      rw [hA1, hA2, hA3, hB1, hB3]
      exact ⟨by field_simp [hδ, hσ₁, hσ₂]; ring, by ring,
        by field_simp [hδ, hσ₁]; ring, by ring⟩
  refine ⟨hiff, fun ⟨hB1, hB3⟩ ↦ case2_resonant_commutator_pkg hα₁β₁ hα hβ hω0 hω
    (hiff.mpr ⟨hB1, hB3⟩) hA3 hB3 _
    (by rw [hA1, hA2, hB1]; field_simp [hδ, hσ₁, hσ₂]; ring) ?_⟩
  exact ⟨fun h0 ↦ by have := congrArg (· * δ) h0; field_simp [hδ] at this; linarith,
    fun hB0 ↦ by rw [hB0]; field_simp [hδ]; ring⟩

/-- When `θA 2 = 1/(δ σ₁), θA 0 = 0, θA 1 ≠ 0, θA 1 * σ₂ * δ ≠ ±1, θA 3 = 0`, `case2System` is
equivalent to `θB 0 = 0 ∧ θB 1 = 0 ∧ θB 3 = 0`, and every solution satisfies `AB = δ BA^2 = BA`. -/
theorem case2_item6_sub3 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ} (hA0 : θA 0 = 0) (hA1 : θA 1 ≠ 0)
    (hA1p : θA 1 * trigSigma2 α₁ β₁ ω * δ ≠ 1) (hA1m : θA 1 * trigSigma2 α₁ β₁ ω * δ ≠ -1)
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    (case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = 0 ∧ θB 1 = 0 ∧ θB 3 = 0) ∧
    (θB 0 = 0 ∧ θB 1 = 0 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = B ∘L A) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have h1m : θA 1 * trigSigma2 α₁ β₁ ω - 1 / δ ≠ 0 := fun h ↦ hA1p (by
    have := congrArg (· * δ) h; field_simp [hδ] at this; linarith)
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = 0 ∧ θB 1 = 0 ∧ θB 3 = 0 := by
    rw [case2System_def]
    constructor
    · rintro ⟨he1, he2, _, he4⟩
      have hB3 : θB 3 = 0 :=
        (mul_eq_zero.mp (case2_item6_eq4 hδ hσ₁ hA2 hA3 he4)).resolve_left h1m
      have hB1 : θB 1 = 0 := by
        rw [hA0, hA3] at he2; simp only [zero_mul, mul_zero, add_zero, zero_add] at he2
        exact (mul_eq_zero.mp (by linear_combination he2 :
          θA 1 * trigSigma2 α₁ β₁ ω * (1 - δ * θA 1 * trigSigma2 α₁ β₁ ω) * θB 1 = 0)).resolve_left
          (mul_ne_zero (mul_ne_zero hA1 hσ₂) fun h ↦ hA1p (by linarith))
      have hB0 : θB 0 = 0 := by
        rw [hA0, hA2, hA3] at he1; simp only [zero_mul, mul_zero, add_zero] at he1
        have := congrArg (· * δ) he1; field_simp [hδ, hσ₁] at this
        exact (mul_eq_zero.mp (by linear_combination this :
          (1 - δ * θA 1 * trigSigma2 α₁ β₁ ω) * (1 + δ * θA 1 * trigSigma2 α₁ β₁ ω) *
            θB 0 = 0)).resolve_left
          (mul_ne_zero (fun h ↦ hA1p (by linarith)) (fun h ↦ hA1m (by linarith)))
      exact ⟨hB0, hB1, hB3⟩
    · rintro ⟨hB0, hB1, hB3⟩
      rw [hA0, hA2, hA3, hB0, hB1, hB3]
      exact ⟨by ring, by ring, by field_simp [hδ, hσ₁]; ring, by ring⟩
  refine ⟨hiff, fun ⟨hB0, hB1, hB3⟩ ↦
    ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hiff.mpr ⟨hB0, hB1, hB3⟩),
      case2_comm_of_theta4_zero hα₁β₁ hα hβ ω hω hA3 hB3 (by simp [hA0, hB0])⟩⟩

/-- At the boundary `θA 0 = 0, θA 1 = -1/(δ σ₂), θA 2 = 1/(δ σ₁), θA 3 = 0`, the inequality
`θA 1 * σ₂ * δ ≠ 1` holds while `θB 0` remains free (`case2System ↔ θB 1 = 0 ∧ θB 3 = 0`),
producing non-commuting solutions whenever `θB 0 ≠ 0`. -/
theorem case2_item6_sub3_boundary {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ} (hA0 : θA 0 = 0)
    (hA1 : θA 1 = -(1 / (δ * trigSigma2 α₁ β₁ ω)))
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    θA 1 * trigSigma2 α₁ β₁ ω * δ ≠ 1 ∧
    (case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 1 = 0 ∧ θB 3 = 0) ∧
    (θB 1 = 0 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ (A ∘L B = B ∘L A ↔ θB 0 = 0)) := by
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hne1 : θA 1 * trigSigma2 α₁ β₁ ω * δ ≠ 1 := by
    rw [hA1, show -(1 / (δ * trigSigma2 α₁ β₁ ω)) * trigSigma2 α₁ β₁ ω * δ = -1 by
      field_simp [hδ, hσ₂]]; norm_num
  have hsub2 := case2_item6_sub2 (p := p) (q := q) hα₁β₁ hα hβ hω0 hω hδ hA1 hA2 hA3 θB
  exact ⟨hne1, hsub2.1, fun hsol ↦
    let ⟨hrel, _, hcomm⟩ := hsub2.2 hsol
    ⟨hrel, by simpa [hA0] using hcomm⟩⟩

/-- When `θA 2 = 1/(δ σ₁), θA 0 = 0, θA 1 = 0, θA 3 = 0`, `case2System` is equivalent to
`θB 0 = 0 ∧ θB 3 = 0`, and every solution satisfies `AB = δ BA^2 = BA`. -/
theorem case2_item6_sub4 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ} (hA0 : θA 0 = 0) (hA1 : θA 1 = 0)
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    (case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = 0 ∧ θB 3 = 0) ∧
    (θB 0 = 0 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = B ∘L A) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = 0 ∧ θB 3 = 0 := by
    rw [case2System_def]
    constructor
    · rintro ⟨he1, _, _, he4⟩
      have hB3 : θB 3 = 0 := by
        have h4 := case2_item6_eq4 hδ hσ₁ hA2 hA3 he4; rw [hA1, zero_mul, zero_sub] at h4
        exact (mul_eq_zero.mp h4).resolve_left (neg_ne_zero.mpr (one_div_ne_zero hδ))
      have hB0 : θB 0 = 0 := by
        rw [hA0, hA1, hA2, hA3] at he1
        simp only [zero_mul, mul_zero, zero_pow two_ne_zero, add_zero] at he1
        have := congrArg (· * δ) he1; field_simp [hδ, hσ₁] at this; linarith
      exact ⟨hB0, hB3⟩
    · rintro ⟨hB0, hB3⟩
      rw [hA0, hA1, hA2, hA3, hB0, hB3]
      exact ⟨by ring, by ring, by field_simp [hδ, hσ₁]; ring, by ring⟩
  exact ⟨hiff, fun ⟨hB0, hB3⟩ ↦
    ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hiff.mpr ⟨hB0, hB3⟩),
      case2_comm_of_theta4_zero hα₁β₁ hα hβ ω hω hA3 hB3 (by simp [hA0, hB0])⟩⟩

/-- When `θA 2 = 1/(δ σ₁), θA 1 = 0, θA 3 = 0`, `case2System` is equivalent to
`θB 0 = δ * θA 0 * (σ₁ * θB 2 - σ₂ * θB 1) ∧ θB 3 = 0`, and every solution satisfies
`AB = δ BA^2 = BA`. -/
theorem case2_item6_sub5 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ} (hA1 : θA 1 = 0)
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System δ σ₁ σ₂ θA θB ↔
      θB 0 = δ * θA 0 * (σ₁ * θB 2 - σ₂ * θB 1) ∧ θB 3 = 0) ∧
    (θB 0 = δ * θA 0 * (σ₁ * θB 2 - σ₂ * θB 1) ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = B ∘L A) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = δ * θA 0 * (trigSigma1 α₁ β₁ ω * θB 2 - trigSigma2 α₁ β₁ ω * θB 1) ∧
      θB 3 = 0 := by
    rw [case2System_def]
    constructor
    · rintro ⟨he1, _, _, he4⟩
      have hB3 : θB 3 = 0 := by
        have h4 := case2_item6_eq4 hδ hσ₁ hA2 hA3 he4; rw [hA1, zero_mul, zero_sub] at h4
        exact (mul_eq_zero.mp h4).resolve_left (neg_ne_zero.mpr (one_div_ne_zero hδ))
      have hB0 : θB 0 = δ * θA 0 * (trigSigma1 α₁ β₁ ω * θB 2 - trigSigma2 α₁ β₁ ω * θB 1) := by
        rw [hA1, hA2, hA3] at he1
        simp only [zero_mul, mul_zero, zero_pow two_ne_zero, add_zero] at he1
        have := congrArg (· * δ) he1; field_simp [hδ, hσ₁] at this; linarith
      exact ⟨hB0, hB3⟩
    · rintro ⟨hB0, hB3⟩
      rw [hA1, hA2, hA3, hB0, hB3]
      exact ⟨by field_simp [hδ, hσ₁]; ring, by ring, by field_simp [hδ, hσ₁]; ring, by ring⟩
  exact ⟨hiff, fun ⟨hB0, hB3⟩ ↦
    ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hiff.mpr ⟨hB0, hB3⟩),
      case2_comm_of_theta4_zero hα₁β₁ hα hβ ω hω hA3 hB3
        (by rw [hA1, hA2, hB0]; field_simp [hδ, hσ₁]; ring)⟩⟩

/-- When `θA 2 = 1/(δ σ₁), θA 1 = 1/(δ σ₂), θA 0 ≠ 0, θA 3 = 0`, `case2System` is equivalent to
`θB 1 = 2 * σ₁ / σ₂ * θB 2 ∧ θB 3 = 0`, with `AB = δ BA^2`, commutator coefficient
`σ₁ * θA 0 * θB 2`, and `AB = BA ↔ θA 0 = 0 ∨ θB 2 = 0`. -/
theorem case2_item6_sub6 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ} (hA0 : θA 0 ≠ 0)
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System δ σ₁ σ₂ θA θB ↔ θB 1 = 2 * σ₁ / σ₂ * θB 2 ∧ θB 3 = 0) ∧
    (θB 1 = 2 * σ₁ / σ₂ * θB 2 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA; let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧
      (∀ x : Lp ℝ p volume, (((A ∘L B - B ∘L A) x : Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ (σ₁ * θA 0 * θB 2) * ∫ s in Set.Icc α₁ β₁,
          (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
            Real.sin (ω * t) * Real.cos (ω * s) * x s ∂volume) ∧
      (A ∘L B = B ∘L A ↔ θA 0 = 0 ∨ θB 2 = 0)) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 1 = 2 * trigSigma1 α₁ β₁ ω / trigSigma2 α₁ β₁ ω * θB 2 ∧ θB 3 = 0 := by
    rw [case2System_def]
    constructor
    · rintro ⟨he1, _, he3, _⟩
      have hB3 : θB 3 = 0 := by
        rw [hA2, hA3] at he3; simp only [zero_mul, mul_zero, add_zero] at he3
        have := congrArg (· * δ) he3; field_simp [hδ, hσ₁] at this
        have h0 : θA 0 * θB 3 * trigSigma2 α₁ β₁ ω * δ = 0 := by linarith
        exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hδ)).resolve_right
          hσ₂)).resolve_left hA0
      have hB1 : θB 1 = 2 * trigSigma1 α₁ β₁ ω / trigSigma2 α₁ β₁ ω * θB 2 := by
        rw [hA1, hA2, hA3] at he1; simp only [zero_mul, mul_zero, add_zero] at he1
        have := congrArg (· * δ) he1; field_simp [hδ, hσ₁, hσ₂] at this
        have h0 : (δ * θA 0) * (θB 1 * trigSigma2 α₁ β₁ ω - 2 * trigSigma1 α₁ β₁ ω * θB 2) = 0 := by
          linear_combination this
        have h1 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hδ hA0)
        field_simp [hσ₂]; linarith
      exact ⟨hB1, hB3⟩
    · rintro ⟨hB1, hB3⟩
      rw [hA1, hA2, hA3, hB1, hB3]
      exact ⟨by field_simp [hδ, hσ₁, hσ₂]; ring, by field_simp [hδ, hσ₂]; ring,
        by field_simp [hδ, hσ₁]; ring, by ring⟩
  refine ⟨hiff, fun ⟨hB1, hB3⟩ ↦ case2_resonant_commutator_pkg hα₁β₁ hα hβ hω0 hω
    (hiff.mpr ⟨hB1, hB3⟩) hA3 hB3 _
    (by rw [hA1, hA2, hB1]; field_simp [hδ, hσ₁, hσ₂]; ring) ?_⟩
  simp only [mul_eq_zero, hσ₁, false_or]

/-- When `θA 2 = 1/(δ σ₁), θA 1 = 1/(δ σ₂), θA 0 = 0, θA 3 = 0`, all `θB` solve `case2System`
and satisfy `AB = δ BA^2 = BA`. -/
theorem case2_item6_sub7 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ} (hA0 : θA 0 = 0)
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ ω)) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ∧
    (let A := trigFourOp p q α β α₁ β₁ ω θA
     let B := trigFourOp p q α β α₁ β₁ ω θB
     A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = B ∘L A) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hsyst : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB := by
    rw [case2System_def, hA0, hA1, hA2, hA3]
    exact ⟨by field_simp [hδ, hσ₁, hσ₂]; ring, by field_simp [hδ, hσ₂]; ring,
      by field_simp [hδ, hσ₁]; ring, by field_simp [hδ, hσ₁, hσ₂]; ring⟩
  have hcomm : trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L trigFourOp p q α β α₁ β₁ ω θA := by
    rw [prop2_commute_iff (q := q) hα₁β₁ hα hβ ω hω hσ₁ θA θB, hA0, hA1, hA2, hA3]
    exact ⟨by field_simp [hδ, hσ₁, hσ₂]; ring, by ring, by field_simp [hδ, hσ₁, hσ₂]; ring⟩
  exact ⟨hsyst, case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω hsyst, hcomm⟩

/-! #### Item 7 (`θA 1 = 1 / (δ * σ₂), θA 2 ≠ 0, θA 2 ≠ ±1 / (δ * σ₁), θA 3 = 0`) -/

/-- When `θA 1 = 1/(δ σ₂), θA 2 ≠ 0, θA 2 ≠ ±1/(δ σ₁), θA 3 = 0`, `case2System` is equivalent to
`θB 0 = δ * θA 0 * σ₂ / (1 - δ * θA 2 * σ₁) * θB 1 ∧ θB 2 = 0 ∧ θB 3 = 0`, and every solution
satisfies `AB = δ BA^2 = BA`. -/
theorem case2_item7 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ}
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω)) (hA2 : θA 2 ≠ 0)
    (hA2p : θA 2 ≠ 1 / (δ * trigSigma1 α₁ β₁ ω))
    (hA2m : θA 2 ≠ -(1 / (δ * trigSigma1 α₁ β₁ ω))) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System δ σ₁ σ₂ θA θB ↔
      θB 0 = δ * θA 0 * σ₂ / (1 - δ * θA 2 * σ₁) * θB 1 ∧ θB 2 = 0 ∧ θB 3 = 0) ∧
    (θB 0 = δ * θA 0 * σ₂ / (1 - δ * θA 2 * σ₁) * θB 1 ∧ θB 2 = 0 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ A ∘L B = B ∘L A) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have h1m : 1 - δ * θA 2 * trigSigma1 α₁ β₁ ω ≠ 0 := fun h ↦
    hA2p (eq_div_of_mul_eq (mul_ne_zero hδ hσ₁) (by linarith))
  have h1p : 1 + δ * θA 2 * trigSigma1 α₁ β₁ ω ≠ 0 := fun h ↦ hA2m (by
    rw [← neg_div]; exact eq_div_of_mul_eq (mul_ne_zero hδ hσ₁) (by linarith))
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = δ * θA 0 * trigSigma2 α₁ β₁ ω / (1 - δ * θA 2 * trigSigma1 α₁ β₁ ω) * θB 1 ∧
      θB 2 = 0 ∧ θB 3 = 0 := by
    rw [case2System_def]
    constructor
    · rintro ⟨he1, _, he3, he4⟩
      have hB3 : θB 3 = 0 := by
        rw [hA1, hA3] at he4; simp only [zero_mul, mul_zero, add_zero, zero_add] at he4
        have := congrArg (· * δ) he4; field_simp [hδ, hσ₂] at this
        exact (mul_eq_zero.mp (by linear_combination this :
          (1 - δ * θA 2 * trigSigma1 α₁ β₁ ω) * (1 + δ * θA 2 * trigSigma1 α₁ β₁ ω) *
            θB 3 = 0)).resolve_left (mul_ne_zero h1m h1p)
      have hB2 : θB 2 = 0 := by
        rw [hA3, hB3] at he3; simp only [zero_mul, mul_zero, add_zero] at he3
        exact (mul_eq_zero.mp (by linear_combination he3 :
          θA 2 * trigSigma1 α₁ β₁ ω * (1 - δ * θA 2 * trigSigma1 α₁ β₁ ω) * θB 2 = 0)).resolve_left
          (mul_ne_zero (mul_ne_zero hA2 hσ₁) h1m)
      have hB0 : θB 0 = δ * θA 0 * trigSigma2 α₁ β₁ ω /
          (1 - δ * θA 2 * trigSigma1 α₁ β₁ ω) * θB 1 := by
        rw [hA1, hA3, hB2] at he1; simp only [zero_mul, mul_zero, add_zero] at he1
        have := congrArg (· * δ) he1; field_simp [hδ, hσ₂] at this
        have hlin : (1 - δ * θA 2 * trigSigma1 α₁ β₁ ω) * θB 0 =
            δ * θA 0 * trigSigma2 α₁ β₁ ω * θB 1 := by linear_combination -this
        rw [div_mul_eq_mul_div]; exact (eq_div_iff h1m).mpr (by linear_combination hlin)
      exact ⟨hB0, hB2, hB3⟩
    · rintro ⟨hB0, hB2, hB3⟩
      have hmul : (1 - δ * θA 2 * trigSigma1 α₁ β₁ ω) * θB 0 =
          δ * θA 0 * trigSigma2 α₁ β₁ ω * θB 1 := by
        rw [hB0, div_mul_eq_mul_div, mul_div_cancel₀ _ h1m]
      rw [hA1, hA3, hB2, hB3]
      refine ⟨?_, by field_simp [hδ, hσ₂]; ring, by ring, by ring⟩
      have hsq : δ * (1 / (δ * trigSigma2 α₁ β₁ ω)) ^ 2 * θB 0 *
          trigSigma2 α₁ β₁ ω ^ 2 = θB 0 / δ := by field_simp [hδ, hσ₂]
      rw [hsq]
      field_simp [hδ]
      linear_combination -hmul
  refine ⟨hiff, fun ⟨hB0, hB2, hB3⟩ ↦
    ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hiff.mpr ⟨hB0, hB2, hB3⟩),
      case2_comm_of_theta4_zero hα₁β₁ hα hβ ω hω hA3 hB3 ?_⟩⟩
  have hmul : (1 - δ * θA 2 * trigSigma1 α₁ β₁ ω) * θB 0 =
      δ * θA 0 * trigSigma2 α₁ β₁ ω * θB 1 := by
    rw [hB0, div_mul_eq_mul_div, mul_div_cancel₀ _ h1m]
  rw [hA1, hB2]
  have h1 : θB 0 * (1 / (δ * trigSigma2 α₁ β₁ ω)) * trigSigma2 α₁ β₁ ω = θB 0 / δ := by
    field_simp [hδ, hσ₂]
  rw [h1]
  field_simp [hδ]
  linear_combination -hmul

/-- At the boundary `θA 1 = 1/(δ σ₂), θA 2 = -1/(δ σ₁), θA 3 = 0`, the inequalities
`θA 2 ≠ 0` and `θA 2 ≠ 1/(δ σ₁)` hold while `case2System` admits the 2-parameter family
`θB 0 = δ / 2 * θA 0 * σ₂ * θB 1 ∧ θB 2 = δ / 2 * θA 0 * σ₂ * θB 3` with `θB 3` free, failing to
commute whenever `θB 3 ≠ 0`. -/
theorem case2_item7_boundary {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ}
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ ω))
    (hA2 : θA 2 = -(1 / (δ * trigSigma1 α₁ β₁ ω))) (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    θA 2 ≠ 0 ∧ θA 2 ≠ 1 / (δ * σ₁) ∧
    (case2System δ σ₁ σ₂ θA θB ↔
      θB 0 = δ / 2 * θA 0 * σ₂ * θB 1 ∧ θB 2 = δ / 2 * θA 0 * σ₂ * θB 3) ∧
    (θB 0 = δ / 2 * θA 0 * σ₂ * θB 1 ∧ θB 2 = δ / 2 * θA 0 * σ₂ * θB 3 →
      let A := trigFourOp p q α β α₁ β₁ ω θA
      let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧ (A ∘L B = B ∘L A ↔ θB 3 = 0)) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hA2_ne0 : θA 2 ≠ 0 := by
    rw [hA2]; exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero hδ hσ₁))
  have hA2_ne1 : θA 2 ≠ 1 / (δ * trigSigma1 α₁ β₁ ω) := by
    rw [hA2]; intro h
    have := congrArg (· * (δ * trigSigma1 α₁ β₁ ω)) h
    field_simp [hδ, hσ₁] at this; linarith
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 0 = δ / 2 * θA 0 * trigSigma2 α₁ β₁ ω * θB 1 ∧
      θB 2 = δ / 2 * θA 0 * trigSigma2 α₁ β₁ ω * θB 3 := by
    rw [case2System_def, hA1, hA2, hA3]
    constructor
    · rintro ⟨he1, _, he3, _⟩
      have h1 := congrArg (· * δ) he1; field_simp [hδ, hσ₁, hσ₂] at h1
      have h3 := congrArg (· * δ) he3; field_simp [hδ, hσ₁] at h3
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hB0, hB2⟩
      rw [hB0, hB2]
      exact ⟨by field_simp [hδ, hσ₁, hσ₂]; ring, by field_simp [hδ, hσ₁, hσ₂]; ring,
        by field_simp [hδ, hσ₁]; ring, by field_simp [hδ, hσ₁, hσ₂]; ring⟩
  refine ⟨hA2_ne0, hA2_ne1, hiff, fun ⟨hB0, hB2⟩ ↦
    ⟨case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω (hiff.mpr ⟨hB0, hB2⟩), ?_⟩⟩
  rw [prop2_commute_iff (q := q) hα₁β₁ hα hβ ω hω hσ₁ θA θB, hA1, hA2, hA3, hB0, hB2]
  exact ⟨fun ⟨_, _, h3⟩ ↦ by
    have := congrArg (· * δ) h3; field_simp [hδ, hσ₁, hσ₂] at this; linarith,
    fun hB3 ↦ by rw [hB3]; exact ⟨by field_simp [hδ, hσ₁, hσ₂]; ring, by ring, by ring⟩⟩

/-! #### Item 8 (`θA 1 ≠ 0, θA 1^2 ≠ 1 / (δ^2 * σ₂^2), θA 2 = δ * θA 1^2 * σ₂^2 / σ₁, θA 3 = 0`) -/

/-- When `θA 1 ≠ 0, θA 1^2 ≠ 1/(δ^2 σ₂^2), θA 2 = δ θA 1^2 σ₂^2 / σ₁, θA 3 = 0`, `case2System`
is equivalent to `θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0`, with `AB = δ BA^2`, commutator coefficient
`θB 0 * θA 1 * σ₂ * (δ * σ₂ * θA 1 - 1)`, and `AB = BA ↔ θA 1 = 0 ∨ θB 0 = 0`. -/
theorem case2_item8 {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} (hδ : δ ≠ 0) {θA : Fin 4 → ℝ} (hA1 : θA 1 ≠ 0)
    (hA1sq : θA 1 ^ 2 ≠ 1 / (δ ^ 2 * trigSigma2 α₁ β₁ ω ^ 2))
    (hA2 : θA 2 = δ * θA 1 ^ 2 * trigSigma2 α₁ β₁ ω ^ 2 / trigSigma1 α₁ β₁ ω)
    (hA3 : θA 3 = 0) (θB : Fin 4 → ℝ) :
    let σ₁ := trigSigma1 α₁ β₁ ω; let σ₂ := trigSigma2 α₁ β₁ ω
    (case2System δ σ₁ σ₂ θA θB ↔ θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0) ∧
    (θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 →
      let A := trigFourOp p q α β α₁ β₁ ω θA; let B := trigFourOp p q α β α₁ β₁ ω θB
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧
      (∀ x : Lp ℝ p volume, (((A ∘L B - B ∘L A) x : Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
        fun t ↦ (θB 0 * θA 1 * σ₂ * (δ * σ₂ * θA 1 - 1)) * ∫ s in Set.Icc α₁ β₁,
          (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
            Real.sin (ω * t) * Real.cos (ω * s) * x s ∂volume) ∧
      (A ∘L B = B ∘L A ↔ θA 1 = 0 ∨ θB 0 = 0)) := by
  have hσ₁ : trigSigma1 α₁ β₁ ω ≠ 0 := (trigSigma1_pos hα₁β₁ hω0).ne'
  have hσ₂ : trigSigma2 α₁ β₁ ω ≠ 0 := (trigSigma2_pos hα₁β₁ ω).ne'
  have hsq_ne1 : (δ * θA 1 * trigSigma2 α₁ β₁ ω) ^ 2 ≠ 1 := fun hsq ↦ hA1sq (by
    field_simp [hδ, hσ₂]; linear_combination hsq)
  have h1m : 1 - δ * θA 1 * trigSigma2 α₁ β₁ ω ≠ 0 := fun h ↦ hsq_ne1 (by
    rw [show δ * θA 1 * trigSigma2 α₁ β₁ ω = 1 by linarith]; norm_num)
  have hcube_ne1 : (δ * θA 1 * trigSigma2 α₁ β₁ ω) ^ 3 ≠ 1 := fun h3 ↦ by
    rcases mul_eq_zero.mp (by linear_combination h3 :
      (δ * θA 1 * trigSigma2 α₁ β₁ ω - 1) *
        ((δ * θA 1 * trigSigma2 α₁ β₁ ω) ^ 2 + δ * θA 1 * trigSigma2 α₁ β₁ ω + 1) = 0) with h | h
    · exact h1m (by linarith)
    · nlinarith [sq_nonneg (δ * θA 1 * trigSigma2 α₁ β₁ ω + 1 / 2)]
  have hiff : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB ↔
      θB 1 = 0 ∧ θB 2 = 0 ∧ θB 3 = 0 := by
    rw [case2System_def]
    constructor
    · rintro ⟨_, he2, he3, he4⟩
      have hB3 : θB 3 = 0 := by
        rw [hA2, hA3] at he4; simp only [zero_mul, mul_zero, add_zero, zero_add] at he4
        field_simp [hσ₁] at he4
        exact (mul_eq_zero.mp (by linear_combination he4 :
          (1 - (δ * θA 1 * trigSigma2 α₁ β₁ ω) ^ 3) * θB 3 = 0)).resolve_left
          (sub_ne_zero.mpr hcube_ne1.symm)
      have hB1 : θB 1 = 0 := by
        rw [hA3, hB3] at he2; simp only [zero_mul, mul_zero, add_zero, zero_add] at he2
        exact (mul_eq_zero.mp (by linear_combination he2 :
          θA 1 * trigSigma2 α₁ β₁ ω * (1 - δ * θA 1 * trigSigma2 α₁ β₁ ω) * θB 1 = 0)).resolve_left
          (mul_ne_zero (mul_ne_zero hA1 hσ₂) h1m)
      have hB2 : θB 2 = 0 := by
        rw [hA2, hA3, hB3] at he3; simp only [zero_mul, mul_zero, add_zero] at he3
        field_simp [hσ₁] at he3
        exact (mul_eq_zero.mp (by linear_combination he3 :
          (1 - (δ * θA 1 * trigSigma2 α₁ β₁ ω) ^ 2) * θB 2 = 0)).resolve_left
          (sub_ne_zero.mpr hsq_ne1.symm)
      exact ⟨hB1, hB2, hB3⟩
    · rintro ⟨hB1, hB2, hB3⟩
      rw [hA2, hA3, hB1, hB2, hB3]
      exact ⟨by field_simp [hσ₁]; ring, by ring, by ring, by ring⟩
  have hne : δ * trigSigma2 α₁ β₁ ω * θA 1 - 1 ≠ 0 := fun h ↦ h1m (by linarith)
  refine ⟨hiff, fun ⟨hB1, hB2, hB3⟩ ↦ case2_resonant_commutator_pkg hα₁β₁ hα hβ hω0 hω
    (hiff.mpr ⟨hB1, hB2, hB3⟩) hA3 hB3 _
    (by rw [hA2, hB1, hB2]; field_simp [hσ₁]; ring) ?_⟩
  simp only [mul_eq_zero, hσ₂, hne, or_false]; tauto

/-- Concrete `Lp ℝ 2 volume` counterexample at `α = -1, β = 1, ω = π / 4, δ = 1` witnessing the
omitted negative-resonance boundary `θA 1 * σ₂ * δ = -1` in Case 2A, Item 6, subcase 3: nonzero
operators `A, B` satisfy all printed hypotheses of Item 6 subcase 3 and `AB = δ BA^2`, yet
`θB 0 ≠ 0` and `AB ≠ BA`. -/
theorem case2_item6_sub3_counterexample_lp :
    ∃ (α β ω δ : ℝ) (θA θB : Fin 4 → ℝ),
      α < β ∧ ω ≠ 0 ∧ δ ≠ 0 ∧
      ((∃ k : ℤ, ω / Real.pi * (β - α) = k) ∨ (∃ k : ℤ, ω / Real.pi * (β + α) = k)) ∧
      trigSigma1 α β ω ≠ 0 ∧ trigSigma2 α β ω ≠ 0 ∧
      θA 0 = 0 ∧ θA 1 ≠ 0 ∧ θA 1 * trigSigma2 α β ω * δ ≠ 1 ∧
      θA 2 = 1 / (δ * trigSigma1 α β ω) ∧ θA 3 = 0 ∧
      trigFourOp 2 2 α β α β ω θA ≠ 0 ∧ trigFourOp 2 2 α β α β ω θB ≠ 0 ∧
      trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB =
        δ • (trigFourOp 2 2 α β α β ω θB ∘L
          (trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θA)) ∧
      θB 0 ≠ 0 ∧
      trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB ≠
        trigFourOp 2 2 α β α β ω θB ∘L trigFourOp 2 2 α β α β ω θA := by
  have hαβ : (-1 : ℝ) < 1 := by norm_num
  have hω0 : Real.pi / 4 ≠ 0 := by positivity
  have hω : (∃ k : ℤ, Real.pi / 4 / Real.pi * (1 - -1) = k) ∨
      (∃ k : ℤ, Real.pi / 4 / Real.pi * (1 + -1) = k) := Or.inr ⟨0, by simp⟩
  set σ₁ := trigSigma1 (-1) 1 (Real.pi / 4)
  set σ₂ := trigSigma2 (-1) 1 (Real.pi / 4)
  have hσ₁ : σ₁ ≠ 0 := (trigSigma1_pos hαβ hω0).ne'
  have hσ₂ : σ₂ ≠ 0 := (trigSigma2_pos hαβ _).ne'
  let θA : Fin 4 → ℝ := ![0, -(1 / (1 * σ₂)), 1 / (1 * σ₁), 0]
  let θB : Fin 4 → ℝ := ![1, 0, 0, 0]
  obtain ⟨hne1, _, hpkg⟩ := case2_item6_sub3_boundary (p := 2) (q := 2) hαβ le_rfl le_rfl
    hω0 hω one_ne_zero (θA := θA) rfl rfl rfl rfl θB
  obtain ⟨hrel, hcomm_iff⟩ := hpkg ⟨rfl, rfl⟩
  have hnot_comm : trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θA ∘L
      trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θB ≠
      trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θB ∘L
      trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θA :=
    fun hc ↦ one_ne_zero (hcomm_iff.mp hc)
  exact ⟨-1, 1, Real.pi / 4, 1, θA, θB, hαβ, hω0, one_ne_zero, hω, hσ₁, hσ₂, rfl,
    neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero one_ne_zero hσ₂)), hne1, rfl, rfl,
    fun h0 ↦ hnot_comm (by simp [h0]), fun h0 ↦ hnot_comm (by simp [h0]),
    hrel, one_ne_zero, hnot_comm⟩

/-- Concrete `Lp ℝ 2 volume` counterexample at `α = -1, β = 1, ω = π / 4, δ = 1` witnessing the
omitted negative-resonance boundary `θA 2 = -1 / (δ * σ₁)` in Case 2A, Item 7: nonzero operators
`A, B` satisfy all printed hypotheses of Item 7 and `AB = δ BA^2`, yet `θB 3 ≠ 0` and `AB ≠ BA`. -/
theorem case2_item7_counterexample_lp :
    ∃ (α β ω δ : ℝ) (θA θB : Fin 4 → ℝ),
      α < β ∧ ω ≠ 0 ∧ δ ≠ 0 ∧
      ((∃ k : ℤ, ω / Real.pi * (β - α) = k) ∨ (∃ k : ℤ, ω / Real.pi * (β + α) = k)) ∧
      trigSigma1 α β ω ≠ 0 ∧ trigSigma2 α β ω ≠ 0 ∧
      θA 1 = 1 / (δ * trigSigma2 α β ω) ∧ θA 2 ≠ 0 ∧ θA 2 ≠ 1 / (δ * trigSigma1 α β ω) ∧
      θA 3 = 0 ∧
      trigFourOp 2 2 α β α β ω θA ≠ 0 ∧ trigFourOp 2 2 α β α β ω θB ≠ 0 ∧
      trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB =
        δ • (trigFourOp 2 2 α β α β ω θB ∘L
          (trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θA)) ∧
      θB 3 ≠ 0 ∧
      trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB ≠
        trigFourOp 2 2 α β α β ω θB ∘L trigFourOp 2 2 α β α β ω θA := by
  have hαβ : (-1 : ℝ) < 1 := by norm_num
  have hω0 : Real.pi / 4 ≠ 0 := by positivity
  have hω : (∃ k : ℤ, Real.pi / 4 / Real.pi * (1 - -1) = k) ∨
      (∃ k : ℤ, Real.pi / 4 / Real.pi * (1 + -1) = k) := Or.inr ⟨0, by simp⟩
  set σ₁ := trigSigma1 (-1) 1 (Real.pi / 4)
  set σ₂ := trigSigma2 (-1) 1 (Real.pi / 4)
  have hσ₁ : σ₁ ≠ 0 := (trigSigma1_pos hαβ hω0).ne'
  have hσ₂ : σ₂ ≠ 0 := (trigSigma2_pos hαβ _).ne'
  let θA : Fin 4 → ℝ := ![0, 1 / (1 * σ₂), -(1 / (1 * σ₁)), 0]
  let θB : Fin 4 → ℝ := ![0, 0, 0, 1]
  obtain ⟨hA2_ne0, hA2_ne1, _, hpkg⟩ := case2_item7_boundary (p := 2) (q := 2) hαβ le_rfl le_rfl
    hω0 hω one_ne_zero (θA := θA) rfl rfl rfl θB
  obtain ⟨hrel, hcomm_iff⟩ := hpkg ⟨by simp [θA, θB], by simp [θA, θB]⟩
  have hnot_comm : trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θA ∘L
      trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θB ≠
      trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θB ∘L
      trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θA :=
    fun hc ↦ one_ne_zero (hcomm_iff.mp hc)
  exact ⟨-1, 1, Real.pi / 4, 1, θA, θB, hαβ, hω0, one_ne_zero, hω, hσ₁, hσ₂, rfl,
    hA2_ne0, hA2_ne1, rfl,
    fun h0 ↦ hnot_comm (by simp [h0]), fun h0 ↦ hnot_comm (by simp [h0]),
    hrel, one_ne_zero, hnot_comm⟩

end Case2ResonantSubcases

end Papers.arxiv_2305_04144
