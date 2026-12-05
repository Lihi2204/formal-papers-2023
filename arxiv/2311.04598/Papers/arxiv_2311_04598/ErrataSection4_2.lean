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
# Counterexamples for Section 4.2 (`arXiv:2311.04598v1`)

Formal Lean counterexamples on genuine `Fin 2 → ℝ` independent product probability spaces
(`Measure.pi`) satisfying all standing assumptions of Pulak Swain and Akshay Kumar Ojha,
*Robust Portfolio Optimization under Ambiguous Chance Constraints* (`arXiv:2311.04598v1`),
disproving the literal unrepaired inequalities in Section 4.2 (documented in
`README.md#formalization-notes`):

1. **Section 4.2 (`\label{lemma1}`, parts `(i)` and `(ii)`) — Unsigned shifts and negative means**:
   - `disprove_literal_lemma1_i` refutes the lower bound in Lemma 1(i) when a shift weight
     `(shifts 0) ⬝ᵥ x` is negative (`-1 < 1`).
   - `disprove_literal_lemma1_ii_lower` and `disprove_literal_lemma1_ii_upper` refute both bounds in
     Lemma 1(ii) even with `0 ≤ (shifts j) ⬝ᵥ x` when `mL j < 0` (`0 < 4` and `4 > 0`).
2. **Section 4.2 (`\label{eq22a}`, `\label{theorem3}`) — Literal QCQP without `|L| ≤ U`**:
   `disprove_literal_theorem3_eq22a` constructs a `Fin 2 → ℝ` independent product probability
   measure with `0 ≤ 1 + τ - μ0 ⬝ᵥ x`, `0 ≤ (shifts j) ⬝ᵥ x`, `Var[ζ_j] ≤ s_j^2`, and
   `mL j ≤ E[ζ_j] ≤ mU j` (`β = 9/10`) satisfying literal `(22a)` (`1 / 32 ≤ 1 / 10`) while
   failing feasibility (`P {τ ≤ μ(ζ)ᵀ x} = 4 / 5 < 9 / 10`).

## Main declarations

- `Papers.«arxiv-2311.04598».disprove_literal_lemma1_i`,
  `Papers.«arxiv-2311.04598».disprove_literal_lemma1_ii_lower`,
  `Papers.«arxiv-2311.04598».disprove_literal_lemma1_ii_upper`
- `Papers.«arxiv-2311.04598».disprove_literal_theorem3_eq22a`

## Source correspondence

Anchored to `template.tex` (`arXiv:2311.04598v1`, strictly before
`\end{document}`):
- `\label{lemma1}` (ll. 632–641): `disprove_literal_lemma1_i`,
  `disprove_literal_lemma1_ii_lower`, `disprove_literal_lemma1_ii_upper`.
- `\label{eq22a}`, `\label{theorem3}` (ll. 710–730): `disprove_literal_theorem3_eq22a`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2311_04598

section Helpers

private lemma halfVecTwo_mem_portfolioSimplex' :
    (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ portfolioSimplex 2 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  simp [Fin.sum_univ_two]; norm_num

private lemma binaryMeasure_isProbability' (p q : ℝ≥0∞) (hpq : p + q = 1) (a b : ℝ) :
    IsProbabilityMeasure (p • Measure.dirac a + q • Measure.dirac b) := by
  constructor
  simp [add_apply, smul_apply, smul_eq_mul, hpq]

private lemma binaryMeasure_lt_top' {p : ℝ≥0∞} (hp : p ≠ ⊤) (a : ℝ) :
    (p • Measure.dirac a) Set.univ < ⊤ := by
  simpa [smul_apply] using lt_top_iff_ne_top.mpr hp

private lemma integrable_binaryMeasure' (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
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
    · have hfa : IsFiniteMeasure (p • Measure.dirac a) := ⟨binaryMeasure_lt_top' hp a⟩
      have hfb : IsFiniteMeasure (q • Measure.dirac b) := ⟨binaryMeasure_lt_top' hq b⟩
      exact Integrable.add_measure
        ((integrable_smul_measure hp0 hp).mpr (integrable_dirac (by simp)))
        ((integrable_smul_measure hq0 hq).mpr (integrable_dirac (by simp)))

private lemma integral_binaryMeasure' (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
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
    · have hfa : IsFiniteMeasure (p • Measure.dirac a) := ⟨binaryMeasure_lt_top' hp a⟩
      have hfb : IsFiniteMeasure (q • Measure.dirac b) := ⟨binaryMeasure_lt_top' hq b⟩
      have ha : Integrable f (p • Measure.dirac a) :=
        (integrable_smul_measure hp0 hp).mpr (integrable_dirac (by simp))
      have hb : Integrable f (q • Measure.dirac b) :=
        (integrable_smul_measure hq0 hq).mpr (integrable_dirac (by simp))
      rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp

private lemma memLp_binaryMeasure' (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤) (a b : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (p • Measure.dirac a + q • Measure.dirac b) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (integrable_binaryMeasure' p q hp hq a b _)

private lemma variance_binaryMeasure' (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (hpq : p + q = 1) (a b : ℝ) :
    Var[id; (p • Measure.dirac a + q • Measure.dirac b)] =
      (p.toReal * a ^ 2 + q.toReal * b ^ 2) - (p.toReal * a + q.toReal * b) ^ 2 := by
  let ν := p • Measure.dirac a + q • Measure.dirac b
  have : IsProbabilityMeasure ν := binaryMeasure_isProbability' p q hpq a b
  rw [variance_eq_sub (memLp_binaryMeasure' p q hp hq a b)]
  have hsq : ∫ x : ℝ, (id x) ^ 2 ∂ν = p.toReal * a ^ 2 + q.toReal * b ^ 2 :=
    integral_binaryMeasure' p q hp hq a b (fun x ↦ x ^ 2)
  have hm : ∫ x : ℝ, id x ∂ν = p.toReal * a + q.toReal * b :=
    integral_binaryMeasure' p q hp hq a b id
  simp only [Pi.pow_apply] at hsq ⊢
  rw [hsq, hm]

private lemma binaryMeasure_real_set' (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤)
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

private lemma pi_coord_integrable' {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) (h : Integrable id (ν j)) :
    Integrable (fun ζ : Fin n → ℝ ↦ ζ j) (Measure.pi ν) :=
  (MeasureTheory.measurePreserving_eval ν j).integrable_comp_of_integrable h

private lemma pi_coord_integral' {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) :
    ∫ ζ : Fin n → ℝ, ζ j ∂(Measure.pi ν) = ∫ y : ℝ, y ∂(ν j) := by
  have hmap := (MeasureTheory.measurePreserving_eval ν j).map_eq
  have him := integral_map (μ := Measure.pi ν) (φ := fun ζ : Fin n → ℝ ↦ ζ j)
    (f := (id : ℝ → ℝ)) (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id
  rw [hmap] at him
  exact him.symm

private lemma pi_coord_memLp' {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) (h : MemLp (id : ℝ → ℝ) 2 (ν j)) :
    MemLp (fun ζ : Fin n → ℝ ↦ ζ j) 2 (Measure.pi ν) := by
  have hmap := (MeasureTheory.measurePreserving_eval ν j).map_eq
  have hm : AEStronglyMeasurable (id : ℝ → ℝ)
      (Measure.map (fun ζ : Fin n → ℝ ↦ ζ j) (Measure.pi ν)) :=
    aestronglyMeasurable_id
  rw [show (fun ζ : Fin n → ℝ ↦ ζ j) = id ∘ (fun ζ : Fin n → ℝ ↦ ζ j) from rfl,
    ← memLp_map_measure_iff hm (measurable_pi_apply j).aemeasurable, hmap]
  exact h

private lemma pi_coord_variance' {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) :
    Var[fun ζ : Fin n → ℝ ↦ ζ j; Measure.pi ν] = Var[id; ν j] := by
  have hmap := (MeasureTheory.measurePreserving_eval ν j).map_eq
  have hv := ProbabilityTheory.variance_map (X := (id : ℝ → ℝ)) (μ := Measure.pi ν)
    (Y := fun ζ : Fin n → ℝ ↦ ζ j) aemeasurable_id (measurable_pi_apply j).aemeasurable
  rw [hmap] at hv
  exact hv.symm

private lemma pi_coord_event_real' {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.pi ν).real {ζ : Fin n → ℝ | ζ j ∈ S} = (ν j).real S := by
  have hmap := (MeasureTheory.measurePreserving_eval ν j).map_eq
  change (Measure.pi ν).real ((fun ζ : Fin n → ℝ ↦ ζ j) ⁻¹' S) = (ν j).real S
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_pi_apply j) hS]
  change (Measure.map (fun ζ : Fin n → ℝ ↦ ζ j) (Measure.pi ν) S).toReal = ((ν j) S).toReal
  rw [hmap]

private lemma pi_coord_ae_eq_of_dirac' {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) (c : ℝ) (hc : ν j = Measure.dirac c) :
    ∀ᵐ ζ : Fin n → ℝ ∂(Measure.pi ν), ζ j = c := by
  have hcomp : (Measure.pi ν).real {ζ : Fin n → ℝ | ζ j ∈ ({c} : Set ℝ)} =
      (ν j).real ({c} : Set ℝ) :=
    pi_coord_event_real' ν j (measurableSet_singleton c)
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

private lemma pi_coord_memLp_dirac' {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j : Fin n) (c : ℝ) (hc : ν j = Measure.dirac c) :
    MemLp (fun ζ : Fin n → ℝ ↦ ζ j) 2 (Measure.pi ν) := by
  refine pi_coord_memLp' ν j ?_
  rw [hc]
  exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (integrable_dirac (by simp))

private lemma diracPair_mem_meanVarianceAmbiguitySet (a b : ℝ) (mL mU : Fin 2 → ℝ)
    (haL : mL 0 ≤ a) (haU : a ≤ mU 0) (hbL : mL 1 ≤ b) (hbU : b ≤ mU 1) :
    Measure.pi ![Measure.dirac a, Measure.dirac b] ∈ meanVarianceAmbiguitySet mL mU 0 := by
  let ν : Fin 2 → Measure ℝ := ![Measure.dirac a, Measure.dirac b]
  have hν_prob : ∀ j : Fin 2, IsProbabilityMeasure (ν j) := fun j ↦ by
    fin_cases j <;> exact Measure.dirac.isProbabilityMeasure
  refine ⟨inferInstance,
    fun _ _ hij ↦ (ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)).indepFun hij,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · refine ⟨pi_coord_memLp_dirac' ν 0 a rfl, ?_, ?_, ?_⟩
    · have h := pi_coord_integral' ν 0
      change ∫ ζ : Fin 2 → ℝ, ζ 0 ∂(Measure.pi ν) = _ at h
      rw [h]; simpa [ν] using haL
    · have h := pi_coord_integral' ν 0
      change ∫ ζ : Fin 2 → ℝ, ζ 0 ∂(Measure.pi ν) = _ at h
      rw [h]; simpa [ν] using haU
    · have h := pi_coord_variance' ν 0
      change Var[fun ζ : Fin 2 → ℝ ↦ ζ 0; Measure.pi ν] = _ at h
      rw [h]; change Var[id; Measure.dirac a] ≤ _; simp
  · refine ⟨pi_coord_memLp_dirac' ν 1 b rfl, ?_, ?_, ?_⟩
    · have h := pi_coord_integral' ν 1
      change ∫ ζ : Fin 2 → ℝ, ζ 1 ∂(Measure.pi ν) = _ at h
      rw [h]; simpa [ν] using hbL
    · have h := pi_coord_integral' ν 1
      change ∫ ζ : Fin 2 → ℝ, ζ 1 ∂(Measure.pi ν) = _ at h
      rw [h]; simpa [ν] using hbU
    · have h := pi_coord_variance' ν 1
      change Var[fun ζ : Fin 2 → ℝ ↦ ζ 1; Measure.pi ν] = _ at h
      rw [h]; change Var[id; Measure.dirac b] ≤ _; simp

end Helpers

/-! ### 1. Disproofs of Literal `\label{lemma1}` (`i` and `ii`) -/

section Lemma1Disproofs

/-- Refutation of literal Lemma 1(i) (`template.tex` l. 636) when `(shifts 0) ⬝ᵥ x < 0`:
for `P = δ_{(1, 0)}`, `mL = ![-1, 0]`, `mU = ![1, 0]`, `shifts = ![![-1, -1], 0]`,
`x = ![1/2, 1/2]`, we have `E[∑ (shifts j ⬝ᵥ x) ζ_j] = -1 < 1 = ∑ (shifts j ⬝ᵥ x) mL_j`. -/
theorem disprove_literal_lemma1_i :
    ∃ (P : Measure (Fin 2 → ℝ)) (shifts : Fin 2 → Fin 2 → ℝ) (mL mU s : Fin 2 → ℝ) (x : Fin 2 → ℝ),
      P ∈ meanVarianceAmbiguitySet mL mU s ∧ x ∈ portfolioSimplex 2 ∧
      ∫ ζ : Fin 2 → ℝ, (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ∂P <
        ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j := by
  let ν : Fin 2 → Measure ℝ := ![Measure.dirac 1, Measure.dirac 0]
  have hν_prob : ∀ j : Fin 2, IsProbabilityMeasure (ν j) := fun j ↦ by
    fin_cases j <;> exact Measure.dirac.isProbabilityMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν
  let shifts : Fin 2 → Fin 2 → ℝ := ![![-1, -1], ![0, 0]]
  let mL : Fin 2 → ℝ := ![-1, 0]
  let mU : Fin 2 → ℝ := ![1, 0]
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hP_mv : P ∈ meanVarianceAmbiguitySet mL mU 0 :=
    diracPair_mem_meanVarianceAmbiguitySet 1 0 mL mU
      (by simp [mL]) (by simp [mU]) (by simp [mL]) (by simp [mU])
  have hs0 : (shifts 0) ⬝ᵥ x = -1 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]; norm_num
  have hs1 : (shifts 1) ⬝ᵥ x = 0 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]
  have hint_coord : ∀ j : Fin 2, Integrable (fun ζ : Fin 2 → ℝ ↦ ζ j) P :=
    Fin.forall_fin_two.mpr
      ⟨pi_coord_integrable' ν 0 (integrable_dirac (by simp)),
        pi_coord_integrable' ν 1 (integrable_dirac (by simp))⟩
  have hint_eq : ∫ ζ : Fin 2 → ℝ, (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ∂P = -1 := by
    rw [integral_finsetSum _ fun j _ ↦ (hint_coord j).const_mul _]
    simp only [Fin.sum_univ_two, hs0, hs1, zero_mul, add_zero, integral_const_mul]
    have h0 := pi_coord_integral' ν 0
    change ∫ ζ : Fin 2 → ℝ, ζ 0 ∂P = ∫ y : ℝ, y ∂(ν 0) at h0
    rw [h0]
    change (-1 : ℝ) * ∫ y : ℝ, y ∂(Measure.dirac (1 : ℝ)) = -1
    simp
  have hrhs : ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j = 1 := by
    rw [Fin.sum_univ_two, hs0, hs1]
    norm_num [mL]
  refine ⟨P, shifts, mL, mU, 0, x, hP_mv, halfVecTwo_mem_portfolioSimplex', ?_⟩
  rw [hint_eq, hrhs]
  norm_num

/-- Refutation of literal Lemma 1(ii) lower bound (`template.tex` l. 638) even with
`0 ≤ (shifts j) ⬝ᵥ x`: for `P = δ_{(0, 0)}`, `mL = ![-2, 0]`, `mU = ![2, 0]`, `s = 0`,
`shifts = ![![1, 1], 0]`, `x = ![1/2, 1/2]`, `E[Y^2] = 0 < 4 = ∑ c_j^2 s_j^2 + (∑ c_j mL_j)^2`. -/
theorem disprove_literal_lemma1_ii_lower :
    ∃ (P : Measure (Fin 2 → ℝ)) (shifts : Fin 2 → Fin 2 → ℝ) (mL mU s : Fin 2 → ℝ) (x : Fin 2 → ℝ),
      P ∈ meanVarianceAmbiguitySet mL mU s ∧ x ∈ portfolioSimplex 2 ∧
      (∀ j, 0 ≤ (shifts j) ⬝ᵥ x) ∧
      ∫ ζ : Fin 2 → ℝ, (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 ∂P <
        ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 +
          (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j) ^ 2 := by
  let ν : Fin 2 → Measure ℝ := ![Measure.dirac 0, Measure.dirac 0]
  have hν_prob : ∀ j : Fin 2, IsProbabilityMeasure (ν j) := fun j ↦ by
    fin_cases j <;> exact Measure.dirac.isProbabilityMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν
  let shifts : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  let mL : Fin 2 → ℝ := ![-2, 0]
  let mU : Fin 2 → ℝ := ![2, 0]
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hP_mv : P ∈ meanVarianceAmbiguitySet mL mU 0 :=
    diracPair_mem_meanVarianceAmbiguitySet 0 0 mL mU
      (by simp [mL]) (by simp [mU]) (by simp [mL]) (by simp [mU])
  have hs0 : (shifts 0) ⬝ᵥ x = 1 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]; norm_num
  have hs1 : (shifts 1) ⬝ᵥ x = 0 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]
  have hc : ∀ j, 0 ≤ (shifts j) ⬝ᵥ x := fun j ↦ by fin_cases j <;> simp [hs0, hs1]
  have hint0 : ∫ ζ : Fin 2 → ℝ, (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 ∂P = 0 := by
    have heq := ChanceConstrained.integral_sq_sub_weighted_eq
      (fun j ↦ ((mem_meanVarianceAmbiguitySet_iff.mp hP_mv).2.2 j).1)
      (mem_meanVarianceAmbiguitySet_iff.mp hP_mv).2.1 0 fun j ↦ (shifts j) ⬝ᵥ x
    have hlhs : (fun ζ : Fin 2 → ℝ ↦ ((0 : ℝ) - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2) =
        fun ζ ↦ (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 := by
      ext ζ; ring
    have hvar0 : ∀ j : Fin 2, Var[fun ζ : Fin 2 → ℝ ↦ ζ j; P] = 0 := fun j ↦ by
      rw [pi_coord_variance' ν j]; fin_cases j <;> simp [ν]
    have hm0 : ∀ j : Fin 2, ∫ ζ : Fin 2 → ℝ, ζ j ∂P = 0 := fun j ↦ by
      rw [pi_coord_integral' ν j]; fin_cases j <;> simp [ν]
    simp only [hlhs, hvar0, hm0, mul_zero, Finset.sum_const_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at heq
    exact heq
  have hrhs : ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) ^ 2 * (0 : Fin 2 → ℝ) j ^ 2 +
      (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j) ^ 2 = 4 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hs0, hs1]
    norm_num [mL]
  refine ⟨P, shifts, mL, mU, 0, x, hP_mv, halfVecTwo_mem_portfolioSimplex', hc, ?_⟩
  rw [hint0, hrhs]
  norm_num

/-- Refutation of literal Lemma 1(ii) upper bound (`template.tex` l. 638) even with
`0 ≤ (shifts j) ⬝ᵥ x`: for `P = δ_{(-2, 0)}`, `mL = ![-2, 0]`, `mU = ![0, 0]`, `s = 0`,
`shifts = ![![1, 1], 0]`, `x = ![1/2, 1/2]`, `E[Y^2] = 4 > 0 = ∑ c_j^2 s_j^2 + (∑ c_j mU_j)^2`. -/
theorem disprove_literal_lemma1_ii_upper :
    ∃ (P : Measure (Fin 2 → ℝ)) (shifts : Fin 2 → Fin 2 → ℝ) (mL mU s : Fin 2 → ℝ) (x : Fin 2 → ℝ),
      P ∈ meanVarianceAmbiguitySet mL mU s ∧ x ∈ portfolioSimplex 2 ∧
      (∀ j, 0 ≤ (shifts j) ⬝ᵥ x) ∧
      ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 +
          (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mU j) ^ 2 <
        ∫ ζ : Fin 2 → ℝ, (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 ∂P := by
  let ν : Fin 2 → Measure ℝ := ![Measure.dirac (-2), Measure.dirac 0]
  have hν_prob : ∀ j : Fin 2, IsProbabilityMeasure (ν j) := fun j ↦ by
    fin_cases j <;> exact Measure.dirac.isProbabilityMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν
  let shifts : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  let mL : Fin 2 → ℝ := ![-2, 0]
  let mU : Fin 2 → ℝ := ![0, 0]
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hP_mv : P ∈ meanVarianceAmbiguitySet mL mU 0 :=
    diracPair_mem_meanVarianceAmbiguitySet (-2) 0 mL mU
      (by simp [mL]) (by simp [mU]) (by simp [mL]) (by simp [mU])
  have hs0 : (shifts 0) ⬝ᵥ x = 1 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]; norm_num
  have hs1 : (shifts 1) ⬝ᵥ x = 0 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]
  have hc : ∀ j, 0 ≤ (shifts j) ⬝ᵥ x := fun j ↦ by fin_cases j <;> simp [hs0, hs1]
  have hint4 : ∫ ζ : Fin 2 → ℝ, (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 ∂P = 4 := by
    have heq := ChanceConstrained.integral_sq_sub_weighted_eq
      (fun j ↦ ((mem_meanVarianceAmbiguitySet_iff.mp hP_mv).2.2 j).1)
      (mem_meanVarianceAmbiguitySet_iff.mp hP_mv).2.1 0 fun j ↦ (shifts j) ⬝ᵥ x
    have hlhs : (fun ζ : Fin 2 → ℝ ↦ ((0 : ℝ) - ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2) =
        fun ζ ↦ (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 := by
      ext ζ; ring
    have hvar0 : ∀ j : Fin 2, Var[fun ζ : Fin 2 → ℝ ↦ ζ j; P] = 0 := fun j ↦ by
      rw [pi_coord_variance' ν j]; fin_cases j <;> simp [ν]
    have hm0 : ∫ ζ : Fin 2 → ℝ, ζ 0 ∂P = -2 := by rw [pi_coord_integral' ν 0]; simp [ν]
    have hm1 : ∫ ζ : Fin 2 → ℝ, ζ 1 ∂P = 0 := by rw [pi_coord_integral' ν 1]; simp [ν]
    rw [hlhs, Fin.sum_univ_two, Fin.sum_univ_two, hvar0 0, hvar0 1, hm0, hm1, hs0, hs1] at heq
    calc ∫ ζ : Fin 2 → ℝ, (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * ζ j) ^ 2 ∂P
        = 1 ^ 2 * 0 + 0 ^ 2 * 0 + (0 - (1 * -2 + 0 * 0)) ^ 2 := heq
      _ = 4 := by norm_num
  have hlhs0 : ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) ^ 2 * (0 : Fin 2 → ℝ) j ^ 2 +
      (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mU j) ^ 2 = 0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hs0, hs1]
    norm_num [mU]
  refine ⟨P, shifts, mL, mU, 0, x, hP_mv, halfVecTwo_mem_portfolioSimplex', hc, ?_⟩
  rw [hint4, hlhs0]
  norm_num

end Lemma1Disproofs

/-! ### 2. Disproof of Literal `\label{eq22a}` / `\label{theorem3}` -/

section Theorem3Disproof

/-- Refutation of literal `(\ref{eq22a})` / Theorem 3 (`template.tex` ll. 710–730) even when
`0 ≤ 1 + τ - μ0 ⬝ᵥ x` and `0 ≤ (shifts j) ⬝ᵥ x`:
when `mL_j < 0 = mU_j` (`|L| > U`), taking `ζ_0 ∼ (1/5) δ_{-3/4} + (4/5) δ_{-7/16}`
(`E[ζ_0] = -1/2`, `Var[ζ_0] = 1/64`) and `ζ_1 ∼ δ_{-1/2}`, `mL = ![-1/2, -1/2]`, `mU = 0`,
`s = ![1/8, 1/8]`, `shifts = ![![1, 1], ![1, 1]]`, `x = ![1/2, 1/2]` (`c = ![1, 1]`),
`μ0 = ![2, 2]`, `τ = 1`, and `β = 9/10`, we have `1 + τ - μ0 ⬝ᵥ x = 0 ≥ 0`, literal `(22a)` equals
`1 / 32 ≤ 1 / 10 = 1 - β`, yet `P {ζ | τ ≤ μ(ζ)ᵀ x} = 4 / 5 < 9 / 10 = β`. -/
theorem disprove_literal_theorem3_eq22a :
    ∃ (P : Measure (Fin 2 → ℝ)) (μ0 : Fin 2 → ℝ) (shifts : Fin 2 → Fin 2 → ℝ)
      (mL mU s : Fin 2 → ℝ) (τ β : ℝ) (x : Fin 2 → ℝ),
      P ∈ meanVarianceAmbiguitySet mL mU s ∧ x ∈ portfolioSimplex 2 ∧
      0 < β ∧ β < 1 ∧ 0 ≤ 1 + τ - μ0 ⬝ᵥ x ∧ (∀ j, 0 ≤ (shifts j) ⬝ᵥ x) ∧
      ((1 + τ - μ0 ⬝ᵥ x) ^ 2 +
          ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 +
          (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mU j) ^ 2 -
          2 * (1 + τ - μ0 ⬝ᵥ x) * (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j) ≤ 1 - β) ∧
      ¬ IsAmbiguousPortfolioFeasible {P} μ0 shifts τ β x := by
  let ν₀ : Measure ℝ :=
    (1 / 5 : ℝ≥0∞) • Measure.dirac (-3 / 4) + (4 / 5 : ℝ≥0∞) • Measure.dirac (-7 / 16)
  let ν₁ : Measure ℝ := Measure.dirac (-1 / 2)
  let ν : Fin 2 → Measure ℝ := ![ν₀, ν₁]
  have h15 : (1 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h45 : (4 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hsum : (1 / 5 : ℝ≥0∞) + (4 / 5 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 4 = 5 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hν_prob : ∀ j : Fin 2, IsProbabilityMeasure (ν j) :=
    Fin.forall_fin_two.mpr
      ⟨binaryMeasure_isProbability' (1 / 5) (4 / 5) hsum (-3 / 4) (-7 / 16),
        Measure.dirac.isProbabilityMeasure⟩
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let μ0 : Fin 2 → ℝ := ![2, 2]
  let shifts : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 1]]
  let mL : Fin 2 → ℝ := ![-1 / 2, -1 / 2]
  let mU : Fin 2 → ℝ := 0
  let s : Fin 2 → ℝ := ![1 / 8, 1 / 8]
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hP_mv : P ∈ meanVarianceAmbiguitySet mL mU s := by
    refine ⟨hP_prob,
      fun _ _ hij ↦ (ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)).indepFun hij,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · refine ⟨pi_coord_memLp' ν 0 (memLp_binaryMeasure' (1 / 5) (4 / 5) h15 h45 (-3 / 4) (-7 / 16)),
        ?_, ?_, ?_⟩
      · have h := pi_coord_integral' ν 0; change ∫ ζ : Fin 2 → ℝ, ζ 0 ∂P = _ at h
        rw [h]
        change mL 0 ≤ ∫ y : ℝ, id y ∂((1 / 5 : ℝ≥0∞) • Measure.dirac (-3 / 4) +
          (4 / 5 : ℝ≥0∞) • Measure.dirac (-7 / 16))
        rw [integral_binaryMeasure' (1 / 5) (4 / 5) h15 h45 (-3 / 4) (-7 / 16) id]
        norm_num [mL]
      · have h := pi_coord_integral' ν 0; change ∫ ζ : Fin 2 → ℝ, ζ 0 ∂P = _ at h
        rw [h]
        change ∫ y : ℝ, id y ∂((1 / 5 : ℝ≥0∞) • Measure.dirac (-3 / 4) +
          (4 / 5 : ℝ≥0∞) • Measure.dirac (-7 / 16)) ≤ mU 0
        rw [integral_binaryMeasure' (1 / 5) (4 / 5) h15 h45 (-3 / 4) (-7 / 16) id]
        norm_num [mU]
      · have h := pi_coord_variance' ν 0; change Var[fun ζ : Fin 2 → ℝ ↦ ζ 0; P] = _ at h
        rw [h]
        change Var[id; ((1 / 5 : ℝ≥0∞) • Measure.dirac (-3 / 4) +
          (4 / 5 : ℝ≥0∞) • Measure.dirac (-7 / 16))] ≤ _
        rw [variance_binaryMeasure' (1 / 5) (4 / 5) h15 h45 hsum (-3 / 4) (-7 / 16)]
        norm_num [s]
    · refine ⟨pi_coord_memLp_dirac' ν 1 (-1 / 2) rfl, ?_, ?_, ?_⟩
      · have h := pi_coord_integral' ν 1; change ∫ ζ : Fin 2 → ℝ, ζ 1 ∂P = _ at h
        rw [h]; simp [ν, ν₁, mL]
      · have h := pi_coord_integral' ν 1; change ∫ ζ : Fin 2 → ℝ, ζ 1 ∂P = _ at h
        rw [h]; simp [ν, ν₁, mU]; norm_num
      · have h := pi_coord_variance' ν 1; change Var[fun ζ : Fin 2 → ℝ ↦ ζ 1; P] = _ at h
        rw [h]; change Var[id; Measure.dirac (-1 / 2 : ℝ)] ≤ _; norm_num [s]
  have hmu0x : μ0 ⬝ᵥ x = 2 := by simp [dotProduct, Fin.sum_univ_two, μ0, x]; norm_num
  have hs0 : (shifts 0) ⬝ᵥ x = 1 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]; norm_num
  have hs1 : (shifts 1) ⬝ᵥ x = 1 := by simp [dotProduct, Fin.sum_univ_two, shifts, x]; norm_num
  have hc : ∀ j, 0 ≤ (shifts j) ⬝ᵥ x := fun j ↦ by fin_cases j <;> norm_num [hs0, hs1]
  have h22a : (1 + (1 : ℝ) - μ0 ⬝ᵥ x) ^ 2 +
      ∑ j : Fin 2, ((shifts j) ⬝ᵥ x) ^ 2 * s j ^ 2 +
      (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mU j) ^ 2 -
      2 * (1 + (1 : ℝ) - μ0 ⬝ᵥ x) * (∑ j : Fin 2, ((shifts j) ⬝ᵥ x) * mL j) ≤
      1 - (9 / 10 : ℝ) := by
    rw [hmu0x, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hs0, hs1]
    norm_num [mL, mU, s]
  have hnot : ¬ IsAmbiguousPortfolioFeasible {P} μ0 shifts 1 (9 / 10) x := by
    intro hfeas
    have hsat := (isAmbiguousPortfolioFeasible_iff.mp hfeas).2 P (Set.mem_singleton P)
    have hae1 : ∀ᵐ ζ : Fin 2 → ℝ ∂P, ζ 1 = -1 / 2 :=
      pi_coord_ae_eq_of_dirac' ν 1 (-1 / 2) rfl
    have hmeas_sat : P.real {ζ : Fin 2 → ℝ | (1 : ℝ) ≤ portfolioReturnPerturbed μ0 shifts x ζ} =
        P.real {ζ : Fin 2 → ℝ | ζ 0 ∈ Set.Ici (-1 / 2 : ℝ)} := by
      refine measureReal_congr ?_
      filter_upwards [hae1] with ζ hζ1
      simp only [portfolioReturnPerturbed_eq, Fin.sum_univ_two, hmu0x, hs0, hs1, one_mul, hζ1,
        Set.mem_Ici]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hmeas_sat, pi_coord_event_real' ν 0 measurableSet_Ici] at hsat
    have hval : (ν 0).real (Set.Ici (-1 / 2 : ℝ)) = 4 / 5 := by
      have hν0 : ν 0 = (1 / 5 : ℝ≥0∞) • Measure.dirac (-3 / 4) +
          (4 / 5 : ℝ≥0∞) • Measure.dirac (-7 / 16) := rfl
      rw [hν0, binaryMeasure_real_set' (1 / 5) (4 / 5) h15 h45 (-3 / 4) (-7 / 16) _
        measurableSet_Ici]
      have h0_mem : (-3 / 4 : ℝ) ∉ Set.Ici (-1 / 2 : ℝ) := by norm_num
      have h1_mem : (-7 / 16 : ℝ) ∈ Set.Ici (-1 / 2 : ℝ) := by norm_num
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0_mem),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1_mem h)]
      norm_num
    linarith
  exact ⟨P, μ0, shifts, mL, mU, s, 1, 9 / 10, x,
    hP_mv, halfVecTwo_mem_portfolioSimplex', by norm_num, by norm_num,
    by rw [hmu0x]; norm_num, hc, h22a, hnot⟩

end Theorem3Disproof

end Papers.arxiv_2311_04598
