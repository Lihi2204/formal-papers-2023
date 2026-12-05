module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pulak Swain and Akshay Kumar Ojha, "Robust Portfolio Optimization under Ambiguous Chance
Constraints", arXiv:2311.04598 (arXiv:2311.04598v1), https://arxiv.org/abs/2311.04598.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.ChanceConstrained.GeneratingApprox
public import Papers.arxiv_2311_04598.QuadraticAndHigherApprox

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Counterexamples for Sections 3 and 4.1 (`arXiv:2311.04598v1`)

Formal Lean counterexamples on genuine `Fin 2 → ℝ` independent product probability spaces
(`Measure.pi`) satisfying all standing assumptions of Pulak Swain and Akshay Kumar Ojha,
*Robust Portfolio Optimization under Ambiguous Chance Constraints* (`arXiv:2311.04598v1`),
disproving the literal unrepaired inequalities in Sections 3 and 4.1 (documented in
`README.md#formalization-notes`):

1. **Section 3 (`\label{eq8}`) — Reversed inequality (`p ≥ ψ⁺` instead of `≤`)**:
   `disprove_literal_eq8` exhibits a product probability measure, generating function `Real.exp`,
   scale `α = 1`, and simplex portfolio where `p(μ, x) = 0 < exp (-2) = ψ⁺(α⁻¹ μ, x)`.
2. **Section 4.1.1 (`\label{eq10g}`, `\label{theorem1}`) — Unconditional linear reduction and
   signed shifts**:
   - `disprove_literal_theorem1_hinge` constructs an independent coordinate measure with
     `E[ζ] = 0 ∈ [0, 0]`, `0 ≤ (shifts j) ⬝ᵥ x`, and `β = 0.9` satisfying literal `(10g)`
     (`0.05 ≤ 0.1`) while failing feasibility (`P {τ ≤ μ(ζ)ᵀ x} = 0.8 < 0.9`).
   - `disprove_literal_theorem1_neg_shift` constructs a product measure where
     `0 ≤ 1 + τ - μ(ζ)ᵀ x` a.e. (`1.1 ≥ 0` on the support) and `(shifts 0) ⬝ᵥ x < 0`, satisfying
     literal `(10g)` (`0.1 ≤ 0.3`) while failing feasibility (`P = 0 < 0.7`).
3. **Section 4.1.2 (`\label{eq12}`, `\label{theorem2}`) — Logarithm cancellation in Bernstein**:
   `disprove_literal_theorem2_eq12` exhibits an independent symmetric product distribution
   (`E[ζ] = 0`, finite global MGF everywhere) satisfying literal `(12)` (`-3 ≤ Real.log 0.1`) yet
   violating the chance constraint (`P {τ ≤ μ(ζ)ᵀ x} = 0.5 < 0.9`).

## Main declarations

- `Papers.«arxiv-2311.04598».disprove_literal_eq8`
- `Papers.«arxiv-2311.04598».disprove_literal_theorem1_hinge`,
  `Papers.«arxiv-2311.04598».disprove_literal_theorem1_neg_shift`
- `Papers.«arxiv-2311.04598».disprove_literal_theorem2_eq12`

## Source correspondence

Anchored to `template.tex` (`arXiv:2311.04598v1`, strictly before
`\end{document}`):
- `\label{eq8}` (l. 318): `disprove_literal_eq8`.
- `\label{eq10g}`, `\label{theorem1}` (ll. 402–419): `disprove_literal_theorem1_hinge`,
  `disprove_literal_theorem1_neg_shift`.
- `\label{eq12}`, `\label{theorem2}` (ll. 474–492): `disprove_literal_theorem2_eq12`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2311_04598

section Helpers

private lemma halfVecTwo_mem_portfolioSimplex :
    (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ portfolioSimplex 2 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  simp [Fin.sum_univ_two]; norm_num

private lemma binaryMeasure_isProbability (p q : ℝ≥0∞) (hpq : p + q = 1) (a b : ℝ) :
    IsProbabilityMeasure (p • Measure.dirac a + q • Measure.dirac b) := by
  constructor
  simp [add_apply, smul_apply, smul_eq_mul, hpq]

private lemma binaryMeasure_lt_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (a : ℝ) :
    (p • Measure.dirac a) Set.univ < ⊤ := by
  simpa [smul_apply] using lt_top_iff_ne_top.mpr hp

private lemma integrable_binaryMeasure (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (a b : ℝ) (f : ℝ → ℝ) :
    Integrable f (p • Measure.dirac a + q • Measure.dirac b) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_smul, zero_add]
    by_cases hq0 : q = 0
    · subst hq0; simp
    · exact (integrable_smul_measure hq0 hq).mpr (integrable_dirac (by simp))
  · by_cases hq0 : q = 0
    · subst hq0
      simp only [zero_smul, add_zero]
      exact (integrable_smul_measure hp0 hp).mpr (integrable_dirac (by simp))
    · have hfa : IsFiniteMeasure (p • Measure.dirac a) := ⟨binaryMeasure_lt_top hp a⟩
      have hfb : IsFiniteMeasure (q • Measure.dirac b) := ⟨binaryMeasure_lt_top hq b⟩
      exact Integrable.add_measure
        ((integrable_smul_measure hp0 hp).mpr (integrable_dirac (by simp)))
        ((integrable_smul_measure hq0 hq).mpr (integrable_dirac (by simp)))

private lemma integral_binaryMeasure (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(p • Measure.dirac a + q • Measure.dirac b) =
      p.toReal * f a + q.toReal * f b := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_smul, zero_add, ENNReal.toReal_zero, zero_mul]
    by_cases hq0 : q = 0
    · subst hq0; simp
    · rw [integral_smul_measure, integral_dirac]; simp
  · by_cases hq0 : q = 0
    · subst hq0
      simp only [zero_smul, add_zero, ENNReal.toReal_zero, zero_mul]
      rw [integral_smul_measure, integral_dirac]; simp
    · have hfa : IsFiniteMeasure (p • Measure.dirac a) := ⟨binaryMeasure_lt_top hp a⟩
      have hfb : IsFiniteMeasure (q • Measure.dirac b) := ⟨binaryMeasure_lt_top hq b⟩
      have ha : Integrable f (p • Measure.dirac a) :=
        (integrable_smul_measure hp0 hp).mpr (integrable_dirac (by simp))
      have hb : Integrable f (q • Measure.dirac b) :=
        (integrable_smul_measure hq0 hq).mpr (integrable_dirac (by simp))
      rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp

private lemma binaryMeasure_real_set (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (a b : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    [Decidable (a ∈ S)] [Decidable (b ∈ S)] :
    (p • Measure.dirac a + q • Measure.dirac b).real S =
      (if a ∈ S then p.toReal else 0) + (if b ∈ S then q.toReal else 0) := by
  have ha_ne : (p • Measure.dirac a) S ≠ ⊤ := by
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top hp (measure_ne_top _ S)
  have hb_ne : (q • Measure.dirac b) S ≠ ⊤ := by
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top hq (measure_ne_top _ S)
  rw [measureReal_def, add_apply, ENNReal.toReal_add ha_ne hb_ne]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [ha, hb]

private lemma pi_coord_integrable {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) (h : Integrable id (ν j)) :
    Integrable (fun ζ : Fin n → ℝ ↦ ζ j) (Measure.pi ν) :=
  (MeasureTheory.measurePreserving_eval ν j).integrable_comp_of_integrable h

private lemma pi_coord_integral {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) :
    ∫ ζ : Fin n → ℝ, ζ j ∂(Measure.pi ν) = ∫ y : ℝ, y ∂(ν j) := by
  have hmap := (MeasureTheory.measurePreserving_eval ν j).map_eq
  have him := integral_map (μ := Measure.pi ν) (φ := fun ζ : Fin n → ℝ ↦ ζ j)
    (f := (id : ℝ → ℝ)) (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id
  rw [hmap] at him
  exact him.symm

private lemma pi_coord_event_real {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.pi ν).real {ζ : Fin n → ℝ | ζ j ∈ S} = (ν j).real S := by
  have hmap := (MeasureTheory.measurePreserving_eval ν j).map_eq
  change (Measure.pi ν).real ((fun ζ : Fin n → ℝ ↦ ζ j) ⁻¹' S) = (ν j).real S
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_pi_apply j) hS]
  change (Measure.map (fun ζ : Fin n → ℝ ↦ ζ j) (Measure.pi ν) S).toReal = ((ν j) S).toReal
  rw [hmap]

private lemma pi_coord_ae_eq_of_dirac {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) (c : ℝ) (hc : ν j = Measure.dirac c) :
    ∀ᵐ ζ : Fin n → ℝ ∂(Measure.pi ν), ζ j = c := by
  have hcomp : (Measure.pi ν).real {ζ : Fin n → ℝ | ζ j ∈ ({c} : Set ℝ)} =
      (ν j).real ({c} : Set ℝ) :=
    pi_coord_event_real ν j (measurableSet_singleton c)
  have h1 : (Measure.pi ν).real {ζ : Fin n → ℝ | ζ j ∈ ({c} : Set ℝ)} = 1 := by
    rw [hcomp, hc]
    simp
  have hm : MeasurableSet {ζ : Fin n → ℝ | ζ j ∈ ({c} : Set ℝ)} :=
    (measurableSet_singleton c).preimage (measurable_pi_apply j)
  have hcompl := measureReal_compl₀ (μ := Measure.pi ν) hm.nullMeasurableSet
  rw [probReal_univ, h1, sub_self] at hcompl
  have h0 : Measure.pi ν {ζ : Fin n → ℝ | ζ j ∈ ({c} : Set ℝ)}ᶜ = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hcompl
  have hset : {a : Fin n → ℝ | ¬a j = c} = {ζ : Fin n → ℝ | ζ j ∈ ({c} : Set ℝ)}ᶜ := by
    ext ζ; simp
  rwa [ae_iff, hset]

end Helpers

/-! ### 1. Disproof of Printed `\label{eq8}` (`p(μ, x) ≥ ψ⁺(α⁻¹ μ, x)`) -/

section Eq8Disproof

/-- Refutation of literal `(\ref{eq8})` (`template.tex` l. 318): taking `γ = Real.exp`,
`α = 1`, `P = Measure.dirac 0`, `μ0 = 0`, `shifts = 0`, `τ = -2`, and `x = ![1 / 2, 1 / 2]`,
we have `p(μ, x) = 0 < exp (-2) = ψ⁺(α⁻¹ μ, x)`. -/
theorem disprove_literal_eq8 :
    ∃ (P : Measure (Fin 2 → ℝ)) (μ0 : Fin 2 → ℝ) (shifts : Fin 2 → Fin 2 → ℝ)
      (τ α : ℝ) (x : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧ x ∈ portfolioSimplex 2 ∧ 0 < α ∧
      Integrable (fun ζ ↦ Real.exp (α⁻¹ * portfolioLoss μ0 shifts τ x ζ)) P ∧
      portfolioViolationProb P μ0 shifts τ x <
        ∫ ζ, Real.exp (α⁻¹ * portfolioLoss μ0 shifts τ x ζ) ∂P := by
  let P : Measure (Fin 2 → ℝ) := Measure.dirac 0
  let μ0 : Fin 2 → ℝ := 0
  let shifts : Fin 2 → Fin 2 → ℝ := 0
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hloss : ∀ ζ, portfolioLoss μ0 shifts (-2) x ζ = -2 := fun ζ ↦ by
    simp [portfolioLoss_eq, μ0, shifts]
  have hp0 : portfolioViolationProb P μ0 shifts (-2) x = 0 := by
    rw [portfolioViolationProb_def]
    have hset : {ζ : Fin 2 → ℝ | portfolioReturnPerturbed μ0 shifts x ζ < -2} = ∅ := by
      ext ζ
      simp [portfolioReturnPerturbed_eq, μ0, shifts]
    simp [hset]
  have hint : Integrable (fun ζ ↦ Real.exp ((1 : ℝ)⁻¹ * portfolioLoss μ0 shifts (-2) x ζ)) P :=
    integrable_dirac (by simp)
  have heval : ∫ ζ, Real.exp ((1 : ℝ)⁻¹ * portfolioLoss μ0 shifts (-2) x ζ) ∂P = Real.exp (-2) := by
    simp [P, hloss]
  refine ⟨P, μ0, shifts, -2, 1, x, inferInstance, halfVecTwo_mem_portfolioSimplex,
    zero_lt_one, hint, ?_⟩
  rw [hp0, heval]
  exact Real.exp_pos (-2)

end Eq8Disproof

/-! ### 2. Disproofs of Literal `\label{eq10g}` / `\label{theorem1}` -/

section Theorem1Disproofs

/-- Refutation of literal `(\ref{eq10g})` / Theorem 1 (`template.tex` ll. 402–419) without the
hinge nonnegativity condition `0 ≤ 1 + τ - μ(ζ)ᵀ x` a.s.:
with independent coordinates `ζ_0 ∼ (1/5) δ_{-2} + (4/5) δ_{1/2}` (`E[ζ_0] = 0`) and
`ζ_1 ∼ δ_0`, `mL = mU = 0`, `shifts = ![![1, 1], 0]`, `x = ![1/2, 1/2]` (so `c = ![1, 0] ≥ 0`),
`τ = -19/20`, `β = 9/10`, literal `(10g)` equals `1 / 20 ≤ 1 / 10 = 1 - β`, yet
`P {ζ | τ ≤ μ(ζ)ᵀ x} = 4 / 5 < 9 / 10 = β`. -/
theorem disprove_literal_theorem1_hinge :
    ∃ (P : Measure (Fin 2 → ℝ)) (μ0 : Fin 2 → ℝ) (shifts : Fin 2 → Fin 2 → ℝ)
      (mL mU : Fin 2 → ℝ) (τ β : ℝ) (x : Fin 2 → ℝ),
      P ∈ firstMomentAmbiguitySet mL mU ∧ x ∈ portfolioSimplex 2 ∧
      0 < β ∧ β < 1 ∧ (∀ j, 0 ≤ (shifts j) ⬝ᵥ x) ∧
      (1 + τ - μ0 ⬝ᵥ x - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j ≤ 1 - β) ∧
      ¬ IsAmbiguousPortfolioFeasible {P} μ0 shifts τ β x := by
  let ν₀ : Measure ℝ := (1 / 5 : ℝ≥0∞) • Measure.dirac (-2) + (4 / 5 : ℝ≥0∞) • Measure.dirac (1 / 2)
  let ν₁ : Measure ℝ := Measure.dirac 0
  let ν : Fin 2 → Measure ℝ := ![ν₀, ν₁]
  have h15 : (1 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h45 : (4 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hsum : (1 / 5 : ℝ≥0∞) + (4 / 5 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 4 = 5 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hν_prob : ∀ j : Fin 2, IsProbabilityMeasure (ν j) :=
    Fin.forall_fin_two.mpr
      ⟨binaryMeasure_isProbability (1 / 5) (4 / 5) hsum (-2) (1 / 2),
        Measure.dirac.isProbabilityMeasure⟩
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let μ0 : Fin 2 → ℝ := 0
  let shifts : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  let mL : Fin 2 → ℝ := 0
  let mU : Fin 2 → ℝ := 0
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hP_fm : P ∈ firstMomentAmbiguitySet mL mU := by
    refine ⟨hP_prob, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have hint : Integrable (fun ζ : Fin 2 → ℝ ↦ ζ 0) P :=
        pi_coord_integrable ν 0 (integrable_binaryMeasure (1 / 5) (4 / 5) h15 h45 (-2) (1 / 2) id)
      have hm : ∫ ζ : Fin 2 → ℝ, ζ 0 ∂P = 0 := by
        rw [pi_coord_integral ν 0]
        change ∫ y : ℝ, id y ∂((1 / 5 : ℝ≥0∞) • Measure.dirac (-2) +
          (4 / 5 : ℝ≥0∞) • Measure.dirac (1 / 2)) = 0
        rw [integral_binaryMeasure (1 / 5) (4 / 5) h15 h45 (-2) (1 / 2) id]
        norm_num
      exact ⟨hint, by simp [mL, hm], by simp [mU, hm]⟩
    · have hint : Integrable (fun ζ : Fin 2 → ℝ ↦ ζ 1) P :=
        pi_coord_integrable ν 1 (integrable_dirac (by simp))
      have hm : ∫ ζ : Fin 2 → ℝ, ζ 1 ∂P = 0 := by
        rw [pi_coord_integral ν 1]
        change ∫ y : ℝ, y ∂(Measure.dirac 0) = 0
        simp
      exact ⟨hint, by simp [mL, hm], by simp [mU, hm]⟩
  have hs0 : (shifts 0) ⬝ᵥ x = 1 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]; norm_num
  have hs1 : (shifts 1) ⬝ᵥ x = 0 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]
  have hc : ∀ j : Fin 2, 0 ≤ (shifts j) ⬝ᵥ x := fun j ↦ by
    fin_cases j <;> simp [hs0, hs1]
  have h10g : 1 + (-19 / 20 : ℝ) - μ0 ⬝ᵥ x - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j ≤
      1 - (9 / 10 : ℝ) := by
    simp [μ0, mL]; norm_num
  have hnot : ¬ IsAmbiguousPortfolioFeasible {P} μ0 shifts (-19 / 20) (9 / 10) x := by
    intro hfeas
    have hsat := (isAmbiguousPortfolioFeasible_iff.mp hfeas).2 P (Set.mem_singleton P)
    have hev : {ζ : Fin 2 → ℝ | (-19 / 20 : ℝ) ≤ portfolioReturnPerturbed μ0 shifts x ζ} =
        {ζ : Fin 2 → ℝ | ζ 0 ∈ Set.Ici (-19 / 20 : ℝ)} := by
      ext ζ
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, portfolioReturnPerturbed_eq, Fin.sum_univ_two,
        hs0, hs1]
      simp [μ0]
    rw [hev, pi_coord_event_real ν 0 measurableSet_Ici] at hsat
    have hval : (ν 0).real (Set.Ici (-19 / 20 : ℝ)) = 4 / 5 := by
      have hν0 : ν 0 = (1 / 5 : ℝ≥0∞) • Measure.dirac (-2) +
          (4 / 5 : ℝ≥0∞) • Measure.dirac (1 / 2) := rfl
      rw [hν0, binaryMeasure_real_set (1 / 5) (4 / 5) h15 h45 (-2) (1 / 2) _ measurableSet_Ici]
      have h0_mem : (-2 : ℝ) ∉ Set.Ici (-19 / 20 : ℝ) := by norm_num
      have h1_mem : (1 / 2 : ℝ) ∈ Set.Ici (-19 / 20 : ℝ) := by norm_num
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0_mem),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1_mem h)]
      norm_num
    linarith
  exact ⟨P, μ0, shifts, mL, mU, -19 / 20, 9 / 10, x,
    hP_fm, halfVecTwo_mem_portfolioSimplex, by norm_num, by norm_num, hc, h10g, hnot⟩

/-- Refutation of literal `(\ref{eq10g})` / Theorem 1 (`template.tex` ll. 402–419) even when
`0 ≤ 1 + τ - μ(ζ)ᵀ x` a.e., if `(shifts 0) ⬝ᵥ x < 0` (using `mL` instead of `mU`). -/
theorem disprove_literal_theorem1_neg_shift :
    ∃ (P : Measure (Fin 2 → ℝ)) (μ0 : Fin 2 → ℝ) (shifts : Fin 2 → Fin 2 → ℝ)
      (mL mU : Fin 2 → ℝ) (τ β : ℝ) (x : Fin 2 → ℝ),
      P ∈ firstMomentAmbiguitySet mL mU ∧ x ∈ portfolioSimplex 2 ∧
      0 < β ∧ β < 1 ∧ (∀ᵐ ζ ∂P, 0 ≤ 1 + portfolioLoss μ0 shifts τ x ζ) ∧
      (1 + τ - μ0 ⬝ᵥ x - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j ≤ 1 - β) ∧
      ¬ IsAmbiguousPortfolioFeasible {P} μ0 shifts τ β x := by
  let ν : Fin 2 → Measure ℝ := ![Measure.dirac (1 / 2), Measure.dirac 0]
  have hν_prob : ∀ j : Fin 2, IsProbabilityMeasure (ν j) := fun j ↦ by
    fin_cases j <;> exact Measure.dirac.isProbabilityMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let μ0 : Fin 2 → ℝ := 0
  let shifts : Fin 2 → Fin 2 → ℝ := ![![-1, -1], ![0, 0]]
  let mL : Fin 2 → ℝ := ![-1 / 2, 0]
  let mU : Fin 2 → ℝ := ![1 / 2, 0]
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hP_fm : P ∈ firstMomentAmbiguitySet mL mU := by
    refine ⟨hP_prob, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have hint := pi_coord_integrable ν 0 (integrable_dirac (by simp))
      have hm : ∫ ζ : Fin 2 → ℝ, ζ 0 ∂P = 1 / 2 := by
        rw [pi_coord_integral ν 0]; simp [ν]
      exact ⟨hint, by simp [mL, hm]; norm_num, by simp [mU, hm]⟩
    · have hint := pi_coord_integrable ν 1 (integrable_dirac (by simp))
      have hm : ∫ ζ : Fin 2 → ℝ, ζ 1 ∂P = 0 := by
        rw [pi_coord_integral ν 1]; simp [ν]
      exact ⟨hint, by simp [mL, hm], by simp [mU, hm]⟩
  have hs0 : (shifts 0) ⬝ᵥ x = -1 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]; norm_num
  have hs1 : (shifts 1) ⬝ᵥ x = 0 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]
  have hae0 : ∀ᵐ ζ : Fin 2 → ℝ ∂P, ζ 0 = 1 / 2 :=
    pi_coord_ae_eq_of_dirac ν 0 (1 / 2) rfl
  have hhinge : ∀ᵐ ζ : Fin 2 → ℝ ∂P, 0 ≤ 1 + portfolioLoss μ0 shifts (-2 / 5) x ζ := by
    filter_upwards [hae0] with ζ hζ0
    have heq : 1 + portfolioLoss μ0 shifts (-2 / 5) x ζ = 3 / 5 + ζ 0 := by
      rw [portfolioLoss_eq, Fin.sum_univ_two, hs0, hs1]
      simp only [μ0, zero_dotProduct, sub_zero, zero_mul, add_zero]
      ring
    rw [heq, hζ0]; norm_num
  have h10g : 1 + (-2 / 5 : ℝ) - μ0 ⬝ᵥ x - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j ≤
      1 - (7 / 10 : ℝ) := by
    rw [Fin.sum_univ_two, hs0, hs1]
    simp [μ0, mL]; norm_num
  have hnot : ¬ IsAmbiguousPortfolioFeasible {P} μ0 shifts (-2 / 5) (7 / 10) x := by
    intro hfeas
    have hsat := (isAmbiguousPortfolioFeasible_iff.mp hfeas).2 P (Set.mem_singleton P)
    have hev : {ζ : Fin 2 → ℝ | (-2 / 5 : ℝ) ≤ portfolioReturnPerturbed μ0 shifts x ζ} =
        {ζ : Fin 2 → ℝ | ζ 0 ∈ Set.Iic (2 / 5 : ℝ)} := by
      ext ζ
      simp only [Set.mem_ofPred_eq, portfolioReturnPerturbed_eq, Fin.sum_univ_two, μ0, hs0, hs1,
        zero_dotProduct, zero_add, neg_one_mul, zero_mul, add_zero, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [hev, pi_coord_event_real ν 0 measurableSet_Iic] at hsat
    have h0 : (ν 0).real (Set.Iic (2 / 5 : ℝ)) = 0 := by
      rw [show ν 0 = Measure.dirac (1 / 2 : ℝ) from rfl,
        measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_notMem (by norm_num : (1 / 2 : ℝ) ∉ Set.Iic (2 / 5 : ℝ))]
      simp
    linarith
  exact ⟨P, μ0, shifts, mL, mU, -2 / 5, 7 / 10, x,
    hP_fm, halfVecTwo_mem_portfolioSimplex, by norm_num, by norm_num, hhinge, h10g, hnot⟩

end Theorem1Disproofs

/-! ### 3. Disproof of Literal `\label{eq12}` / `\label{theorem2}` -/

section Theorem2Disproof

/-- Refutation of literal `(\ref{eq12})` / Theorem 2 (`template.tex` ll. 474–492):
taking `ζ_0 ∼ (1/2) δ_{-10} + (1/2) δ_{10}` and `ζ_1 ∼ δ_0` independently (`P = Measure.pi ν`),
both coordinates have mean `0 ∈ [0, 0]` and finite global MGF everywhere (`M_0(t) = cosh(10 t)`,
`M_1(t) = 1`). For `mL = mU = 0`, `μ0 = 0`, `shifts = ![![1, 1], 0]`, `x = ![1/2, 1/2]`,
`τ = -3`, and `β = 9/10`, literal `(12)` gives `-3 ≤ log (1 / 10)` (true since `e^3 > 10`),
yet `P {ζ | -3 ≤ μ(ζ)ᵀ x} = 1 / 2 < 9 / 10 = β`. -/
theorem disprove_literal_theorem2_eq12 :
    ∃ (P : Measure (Fin 2 → ℝ)) (μ0 : Fin 2 → ℝ) (shifts : Fin 2 → Fin 2 → ℝ)
      (mL mU : Fin 2 → ℝ) (M : Fin 2 → ℝ → ℝ) (τ β : ℝ) (x : Fin 2 → ℝ),
      P ∈ firstMomentAmbiguitySet mL mU ∧ P ∈ mgfAmbiguitySet M ∧
      x ∈ portfolioSimplex 2 ∧ 0 < β ∧ β < 1 ∧ (∀ j, 0 ≤ (shifts j) ⬝ᵥ x) ∧
      (τ - μ0 ⬝ᵥ x - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j ≤ Real.log (1 - β)) ∧
      ¬ IsAmbiguousPortfolioFeasible {P} μ0 shifts τ β x := by
  let ν₀ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-10) + (1 / 2 : ℝ≥0∞) • Measure.dirac 10
  let ν₁ : Measure ℝ := Measure.dirac 0
  let ν : Fin 2 → Measure ℝ := ![ν₀, ν₁]
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hsum : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hν_prob : ∀ j : Fin 2, IsProbabilityMeasure (ν j) :=
    Fin.forall_fin_two.mpr
      ⟨binaryMeasure_isProbability (1 / 2) (1 / 2) hsum (-10) 10,
        Measure.dirac.isProbabilityMeasure⟩
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let μ0 : Fin 2 → ℝ := 0
  let shifts : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  let mL : Fin 2 → ℝ := 0
  let mU : Fin 2 → ℝ := 0
  let M : Fin 2 → ℝ → ℝ := fun j t ↦
    if j = 0 then (Real.exp (-10 * t) + Real.exp (10 * t)) / 2 else 1
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hP_fm : P ∈ firstMomentAmbiguitySet mL mU := by
    refine ⟨hP_prob, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have hint := pi_coord_integrable ν 0
        (integrable_binaryMeasure (1 / 2) (1 / 2) h12 h12 (-10) 10 id)
      have hm : ∫ ζ : Fin 2 → ℝ, ζ 0 ∂P = 0 := by
        rw [pi_coord_integral ν 0]
        change ∫ y : ℝ, id y ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (-10) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac 10) = 0
        rw [integral_binaryMeasure (1 / 2) (1 / 2) h12 h12 (-10) 10 id]
        norm_num
      exact ⟨hint, by simp [mL, hm], by simp [mU, hm]⟩
    · have hint := pi_coord_integrable ν 1 (integrable_dirac (by simp))
      have hm : ∫ ζ : Fin 2 → ℝ, ζ 1 ∂P = 0 := by
        rw [pi_coord_integral ν 1]
        change ∫ y : ℝ, y ∂(Measure.dirac 0) = 0
        simp
      exact ⟨hint, by simp [mL, hm], by simp [mU, hm]⟩
  have hP_mgf : P ∈ mgfAmbiguitySet M := by
    refine ⟨hP_prob, ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id),
      fun j t ↦ ?_⟩
    revert j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine ⟨(MeasureTheory.measurePreserving_eval ν 0).integrable_comp_of_integrable
        (integrable_binaryMeasure (1 / 2) (1 / 2) h12 h12 (-10) 10 fun y ↦ Real.exp (t * y)), ?_⟩
      have hmp0 := MeasureTheory.measurePreserving_eval ν 0
      have hm0 := ProbabilityTheory.mgf_map (X := (id : ℝ → ℝ)) (μ := P)
        (Y := fun ζ : Fin 2 → ℝ ↦ ζ 0) (measurable_pi_apply 0).aemeasurable
        ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable) (t := t)
      rw [hmp0.map_eq] at hm0
      rw [show mgf (fun ζ : Fin 2 → ℝ ↦ ζ 0) P t = mgf (id ∘ fun ζ : Fin 2 → ℝ ↦ ζ 0) P t from rfl,
        ← hm0]
      change ∫ y : ℝ, Real.exp (t * id y) ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (-10) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac 10) ≤ M 0 t
      rw [integral_binaryMeasure (1 / 2) (1 / 2) h12 h12 (-10) 10 fun y ↦ Real.exp (t * id y)]
      simp only [M, ↓reduceIte, id_eq, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      ring_nf; rfl
    · have hint1 : Integrable (fun y : ℝ ↦ Real.exp (t * y)) (ν 1) :=
        integrable_dirac (by simp)
      refine ⟨(MeasureTheory.measurePreserving_eval ν 1).integrable_comp_of_integrable hint1, ?_⟩
      have hmp1 := MeasureTheory.measurePreserving_eval ν 1
      have hm1 := ProbabilityTheory.mgf_map (X := (id : ℝ → ℝ)) (μ := P)
        (Y := fun ζ : Fin 2 → ℝ ↦ ζ 1) (measurable_pi_apply 1).aemeasurable
        ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable) (t := t)
      rw [hmp1.map_eq] at hm1
      rw [show mgf (fun ζ : Fin 2 → ℝ ↦ ζ 1) P t = mgf (id ∘ fun ζ : Fin 2 → ℝ ↦ ζ 1) P t from rfl,
        ← hm1]
      change ∫ y : ℝ, Real.exp (t * id y) ∂(Measure.dirac (0 : ℝ)) ≤ M 1 t
      simp [M]
  have hs0 : (shifts 0) ⬝ᵥ x = 1 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]; norm_num
  have hs1 : (shifts 1) ⬝ᵥ x = 0 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]
  have hc : ∀ j : Fin 2, 0 ≤ (shifts j) ⬝ᵥ x := fun j ↦ by
    fin_cases j <;> simp [hs0, hs1]
  have h12_ineq : (-3 : ℝ) - μ0 ⬝ᵥ x - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j ≤
      Real.log (1 - (9 / 10 : ℝ)) := by
    have hsimp : (-3 : ℝ) - μ0 ⬝ᵥ x - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j = -3 := by
      simp [μ0, mL]
    rw [hsimp, show (1 - (9 / 10 : ℝ)) = 1 / 10 by norm_num]
    have hexp_gt : (10 : ℝ) < Real.exp 3 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by
        have hd9 := Real.exp_one_gt_d9
        linarith
      have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have hlog_lt : Real.log 10 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
    rw [one_div, Real.log_inv]
    linarith
  have hnot : ¬ IsAmbiguousPortfolioFeasible {P} μ0 shifts (-3) (9 / 10) x := by
    intro hfeas
    have hsat := (isAmbiguousPortfolioFeasible_iff.mp hfeas).2 P (Set.mem_singleton P)
    have hev : {ζ : Fin 2 → ℝ | (-3 : ℝ) ≤ portfolioReturnPerturbed μ0 shifts x ζ} =
        {ζ : Fin 2 → ℝ | ζ 0 ∈ Set.Ici (-3 : ℝ)} := by
      ext ζ
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, portfolioReturnPerturbed_eq, Fin.sum_univ_two,
        hs0, hs1]
      simp [μ0]
    rw [hev, pi_coord_event_real ν 0 measurableSet_Ici] at hsat
    have hval : (ν 0).real (Set.Ici (-3 : ℝ)) = 1 / 2 := by
      have hν0 : ν 0 = (1 / 2 : ℝ≥0∞) • Measure.dirac (-10) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac 10 := rfl
      rw [hν0, binaryMeasure_real_set (1 / 2) (1 / 2) h12 h12 (-10) 10 _ measurableSet_Ici]
      have h0_mem : (-10 : ℝ) ∉ Set.Ici (-3 : ℝ) := by norm_num
      have h1_mem : (10 : ℝ) ∈ Set.Ici (-3 : ℝ) := by norm_num
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0_mem),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1_mem h)]
      norm_num
    linarith
  exact ⟨P, μ0, shifts, mL, mU, M, -3, 9 / 10, x,
    hP_fm, hP_mgf, halfVecTwo_mem_portfolioSimplex, by norm_num, by norm_num, hc, h12_ineq, hnot⟩

end Theorem2Disproof

end Papers.arxiv_2311_04598
