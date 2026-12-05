module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Basarik, Jana Borzová, Lenka
   Halčinová, Jaroslav Šupina, "Conditional aggregation-based Choquet integral on discrete
   space", arXiv:2306.12889, https://arxiv.org/abs/2306.12889. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12889.ChoquetIntegral

/-!
# Problem of Accommodation Options: Decision-Making Case Study

This module formalizes the accommodation-options decision-making problem from Sections 2 and 5 of
`arXiv:2306.12889` under standard Lean axioms.

## Main declarations

- `rawA₁`, `rawA₂`, `rawB₁`, `rawB₂`, `rawC₁`, `rawC₂`, `normMinCriterion`, `normMaxCriterion`,
  `adjustAccommVec`, `a₁`, `a₂`, `b₁`, `b₂`, `c₁`, `c₂`: raw accommodation tables, criterion-wise
  normalization, and adjusted input vectors.
- `fin3Measure`, `muAnthony`, `muBrittany`, `muCharley`, `isCapacity_muAnthony`,
  `isCapacity_muBrittany`, `isCapacity_muCharley`, `shapleyValue_muAnthony_approx`,
  `shapleyValue_muBrittany_approx`, `shapleyValue_muCharley_approx`: the three Shapley-calibrated
  capacities on `Finset (Fin 3)`.
- `stdChoquet_zero`, `stdChoquet_mono`, `stdChoquet_nonneg`, `condChoquet`, `condChoquet_def`,
  `condChoquet_empty`, `isFCA_condChoquet`, `isSetMonotoneFCA_condChoquet`: monotonicity and
  nonnegativity of `stdChoquet`, and the Choquet-based conditional aggregation operator.
- Exact rational evaluations and strict preference inequalities for `stdChoquet` and
  `genChoquet Finset.univ (condChoquet m)` across all option pairs and capacities.

## Source correspondence

Formalizes Section 2 (Table 1 `\label{charaktery}`, Table 2 `\label{options_booking}`) and Section
5 (Table 5 `\label{options_booking_adjust}`, Table 6 `\label{monotone_measure_Shapley}`, Table 7
`\label{results}`) of `arXiv:2306.12889`.

## Formalization Notes

In `arXiv:2306.12889`, `main.tex:1332` prints `μ({i}) = φ_μ(i)`, `ν({i}) = φ_ν(i)`, and
`ξ({i}) = φ_ξ(i)`, whereas the Table 1 singleton weights sum to `1.2`, `1.35`, and `1.4 ≠ 1` while
`∑ i, φ_m(i) = 1`; the Table 6 capacities calibrate `φ_m(i)` to the normalized singleton shares
`m({i}) / ∑ j, m({j})` (`shapleyValue_muAnthony_approx`, `shapleyValue_muBrittany_approx`,
`shapleyValue_muCharley_approx`, with impossibility/counterexample proofs in `Errata.lean`).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2306_12889

/-! ### Raw and Adjusted Accommodation Data -/

section AccommodationData

/-- Min-ratio normalization for minimization criteria (distance and price). -/
noncomputable def normMinCriterion (x₁ x₂ x : ℝ) : ℝ :=
  min x₁ x₂ / x

/-- Definitional unfolding of `normMinCriterion`. -/
theorem normMinCriterion_def (x₁ x₂ x : ℝ) :
    normMinCriterion x₁ x₂ x = min x₁ x₂ / x := rfl

/-- Max-ratio normalization for maximization criteria (reviews). -/
noncomputable def normMaxCriterion (x₁ x₂ x : ℝ) : ℝ :=
  x / max x₁ x₂

/-- Definitional unfolding of `normMaxCriterion`. -/
theorem normMaxCriterion_def (x₁ x₂ x : ℝ) :
    normMaxCriterion x₁ x₂ x = x / max x₁ x₂ := rfl

/-- Criterion-wise normalization of option `r` relative to pair `(r₁, r₂)`. -/
noncomputable def adjustAccommVec (r₁ r₂ r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![normMinCriterion (r₁ 0) (r₂ 0) (r 0),
    normMinCriterion (r₁ 1) (r₂ 1) (r 1),
    normMaxCriterion (r₁ 2) (r₂ 2) (r 2)]

/-- Definitional unfolding of `adjustAccommVec`. -/
theorem adjustAccommVec_def (r₁ r₂ r : Fin 3 → ℝ) :
    adjustAccommVec r₁ r₂ r =
      ![normMinCriterion (r₁ 0) (r₂ 0) (r 0),
        normMinCriterion (r₁ 1) (r₂ 1) (r 1),
        normMaxCriterion (r₁ 2) (r₂ 2) (r 2)] := rfl

/-- Raw option 1 for Anthony (`D = 4`, `P = 100`, `R = 7`). -/
def rawA₁ : Fin 3 → ℝ := ![4, 100, 7]

/-- Raw option 2 for Anthony (`D = 10`, `P = 84`, `R = 8`). -/
def rawA₂ : Fin 3 → ℝ := ![10, 84, 8]

/-- Raw option 1 for Brittany (`D = 7`, `P = 100`, `R = 2`). -/
def rawB₁ : Fin 3 → ℝ := ![7, 100, 2]

/-- Raw option 2 for Brittany (`D = 10`, `P = 80`, `R = 10`). -/
def rawB₂ : Fin 3 → ℝ := ![10, 80, 10]

/-- Raw option 1 for Charley (`D = 3`, `P = 100`, `R = 8`). -/
def rawC₁ : Fin 3 → ℝ := ![3, 100, 8]

/-- Raw option 2 for Charley (`D = 15`, `P = 95`, `R = 10`). -/
def rawC₂ : Fin 3 → ℝ := ![15, 95, 10]

/-- Adjusted option 1 for Anthony (`![1, 0.84, 0.875]`). -/
def a₁ : Fin 3 → ℝ := ![1, 0.84, 0.875]

/-- Adjusted option 2 for Anthony (`![0.4, 1, 1]`). -/
def a₂ : Fin 3 → ℝ := ![0.4, 1, 1]

/-- Adjusted option 1 for Brittany (`![1, 0.8, 0.2]`). -/
def b₁ : Fin 3 → ℝ := ![1, 0.8, 0.2]

/-- Adjusted option 2 for Brittany (`![0.7, 1, 1]`). -/
def b₂ : Fin 3 → ℝ := ![0.7, 1, 1]

/-- Adjusted option 1 for Charley (`![1, 0.95, 0.8]`). -/
def c₁ : Fin 3 → ℝ := ![1, 0.95, 0.8]

/-- Adjusted option 2 for Charley (`![0.2, 1, 1]`). -/
def c₂ : Fin 3 → ℝ := ![0.2, 1, 1]

/-- Normalizing `rawA₁` against `(rawA₁, rawA₂)` yields `a₁`. -/
theorem adjustAccommVec_rawA₁ : adjustAccommVec rawA₁ rawA₂ rawA₁ = a₁ := by
  ext i; fin_cases i <;>
    simp [adjustAccommVec_def, normMinCriterion_def, normMaxCriterion_def, rawA₁, rawA₂, a₁] <;>
    norm_num

/-- Normalizing `rawA₂` against `(rawA₁, rawA₂)` yields `a₂`. -/
theorem adjustAccommVec_rawA₂ : adjustAccommVec rawA₁ rawA₂ rawA₂ = a₂ := by
  ext i; fin_cases i <;>
    simp [adjustAccommVec_def, normMinCriterion_def, normMaxCriterion_def, rawA₁, rawA₂, a₂] <;>
    norm_num

/-- Normalizing `rawB₁` against `(rawB₁, rawB₂)` yields `b₁`. -/
theorem adjustAccommVec_rawB₁ : adjustAccommVec rawB₁ rawB₂ rawB₁ = b₁ := by
  ext i; fin_cases i <;>
    simp [adjustAccommVec_def, normMinCriterion_def, normMaxCriterion_def, rawB₁, rawB₂, b₁] <;>
    norm_num

/-- Normalizing `rawB₂` against `(rawB₁, rawB₂)` yields `b₂`. -/
theorem adjustAccommVec_rawB₂ : adjustAccommVec rawB₁ rawB₂ rawB₂ = b₂ := by
  ext i; fin_cases i <;>
    simp [adjustAccommVec_def, normMinCriterion_def, normMaxCriterion_def, rawB₁, rawB₂, b₂] <;>
    norm_num

/-- Normalizing `rawC₁` against `(rawC₁, rawC₂)` yields `c₁`. -/
theorem adjustAccommVec_rawC₁ : adjustAccommVec rawC₁ rawC₂ rawC₁ = c₁ := by
  ext i; fin_cases i <;>
    simp [adjustAccommVec_def, normMinCriterion_def, normMaxCriterion_def, rawC₁, rawC₂, c₁] <;>
    norm_num

/-- Normalizing `rawC₂` against `(rawC₁, rawC₂)` yields `c₂`. -/
theorem adjustAccommVec_rawC₂ : adjustAccommVec rawC₁ rawC₂ rawC₂ = c₂ := by
  ext i; fin_cases i <;>
    simp [adjustAccommVec_def, normMinCriterion_def, normMaxCriterion_def, rawC₁, rawC₂, c₂] <;>
    norm_num

/-- Coordinatewise nonnegativity of `a₁`. -/
theorem a₁_nonneg (i : Fin 3) : 0 ≤ a₁ i := by fin_cases i <;> norm_num [a₁]

/-- Coordinatewise nonnegativity of `a₂`. -/
theorem a₂_nonneg (i : Fin 3) : 0 ≤ a₂ i := by fin_cases i <;> norm_num [a₂]

/-- Coordinatewise nonnegativity of `b₁`. -/
theorem b₁_nonneg (i : Fin 3) : 0 ≤ b₁ i := by fin_cases i <;> norm_num [b₁]

/-- Coordinatewise nonnegativity of `b₂`. -/
theorem b₂_nonneg (i : Fin 3) : 0 ≤ b₂ i := by fin_cases i <;> norm_num [b₂]

/-- Coordinatewise nonnegativity of `c₁`. -/
theorem c₁_nonneg (i : Fin 3) : 0 ≤ c₁ i := by fin_cases i <;> norm_num [c₁]

/-- Coordinatewise nonnegativity of `c₂`. -/
theorem c₂_nonneg (i : Fin 3) : 0 ≤ c₂ i := by fin_cases i <;> norm_num [c₂]

end AccommodationData

/-! ### Shapley-Calibrated Capacities -/

section CapacitiesAndShapley

/-- Construct a normalized set function on `Finset (Fin 3)` from its six nontrivial subset
values (`{0}`, `{1}`, `{2}`, `{0, 1}`, `{0, 2}`, `{1, 2}`), setting `∅ ↦ 0` and `univ ↦ 1`. -/
def fin3Measure (v0 v1 v2 v01 v02 v12 : ℝ) (S : Finset (Fin 3)) : ℝ :=
  if (0 : Fin 3) ∈ S then
    if (1 : Fin 3) ∈ S then if (2 : Fin 3) ∈ S then 1 else v01
    else if (2 : Fin 3) ∈ S then v02 else v0
  else
    if (1 : Fin 3) ∈ S then if (2 : Fin 3) ∈ S then v12 else v1
    else if (2 : Fin 3) ∈ S then v2 else 0

/-- Definitional unfolding of `fin3Measure`. -/
theorem fin3Measure_def (v0 v1 v2 v01 v02 v12 : ℝ) (S : Finset (Fin 3)) :
    fin3Measure v0 v1 v2 v01 v02 v12 S =
      if (0 : Fin 3) ∈ S then
        if (1 : Fin 3) ∈ S then if (2 : Fin 3) ∈ S then 1 else v01
        else if (2 : Fin 3) ∈ S then v02 else v0
      else
        if (1 : Fin 3) ∈ S then if (2 : Fin 3) ∈ S then v12 else v1
        else if (2 : Fin 3) ∈ S then v2 else 0 := rfl

/-- `fin3Measure` vanishes on `∅`. -/
@[simp, grind =]
theorem fin3Measure_empty (v0 v1 v2 v01 v02 v12 : ℝ) :
    fin3Measure v0 v1 v2 v01 v02 v12 ∅ = 0 := by
  simp [fin3Measure_def]

/-- `fin3Measure` equals `1` on `Finset.univ`. -/
@[simp, grind =]
theorem fin3Measure_univ (v0 v1 v2 v01 v02 v12 : ℝ) :
    fin3Measure v0 v1 v2 v01 v02 v12 Finset.univ = 1 := by
  simp [fin3Measure_def]

private lemma isCapacity_fin3Measure {v0 v1 v2 v01 v02 v12 : ℝ}
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (h0_01 : v0 ≤ v01) (h0_02 : v0 ≤ v02)
    (h1_01 : v1 ≤ v01) (h1_12 : v1 ≤ v12)
    (h2_02 : v2 ≤ v02) (h2_12 : v2 ≤ v12)
    (h01_1 : v01 ≤ 1) (h02_1 : v02 ≤ 1) (h12_1 : v12 ≤ 1) :
    IsCapacity Finset.univ (fin3Measure v0 v1 v2 v01 v02 v12) := by
  have hnonneg : ∀ S : Finset (Fin 3), 0 ≤ fin3Measure v0 v1 v2 v01 v02 v12 S := fun S ↦ by
    rw [fin3Measure_def]
    split_ifs <;> linarith
  refine ⟨⟨fun F _ ↦ hnonneg F, fin3Measure_empty _ _ _ _ _ _, fun E _ F _ hEF ↦ ?_,
    fun _ ↦ by rw [fin3Measure_univ]; exact zero_lt_one⟩, fin3Measure_univ _ _ _ _ _ _⟩
  rw [fin3Measure_def, fin3Measure_def]
  by_cases h0E : (0 : Fin 3) ∈ E <;> by_cases h1E : (1 : Fin 3) ∈ E <;>
    by_cases h2E : (2 : Fin 3) ∈ E
  · have h0F : (0 : Fin 3) ∈ F := hEF h0E
    have h1F : (1 : Fin 3) ∈ F := hEF h1E
    have h2F : (2 : Fin 3) ∈ F := hEF h2E
    simp only [h0E, h1E, h2E, h0F, h1F, h2F, ↓reduceIte, le_rfl]
  · have h0F : (0 : Fin 3) ∈ F := hEF h0E
    have h1F : (1 : Fin 3) ∈ F := hEF h1E
    by_cases h2F : (2 : Fin 3) ∈ F <;>
      simp only [h0E, h1E, h2E, h0F, h1F, h2F, ↓reduceIte] <;> linarith
  · have h0F : (0 : Fin 3) ∈ F := hEF h0E
    have h2F : (2 : Fin 3) ∈ F := hEF h2E
    by_cases h1F : (1 : Fin 3) ∈ F <;>
      simp only [h0E, h1E, h2E, h0F, h1F, h2F, ↓reduceIte] <;> linarith
  · have h0F : (0 : Fin 3) ∈ F := hEF h0E
    by_cases h1F : (1 : Fin 3) ∈ F <;> by_cases h2F : (2 : Fin 3) ∈ F <;>
      simp only [h0E, h1E, h2E, h0F, h1F, h2F, ↓reduceIte] <;> linarith
  · have h1F : (1 : Fin 3) ∈ F := hEF h1E
    have h2F : (2 : Fin 3) ∈ F := hEF h2E
    by_cases h0F : (0 : Fin 3) ∈ F <;>
      simp only [h0E, h1E, h2E, h0F, h1F, h2F, ↓reduceIte] <;> linarith
  · have h1F : (1 : Fin 3) ∈ F := hEF h1E
    by_cases h0F : (0 : Fin 3) ∈ F <;> by_cases h2F : (2 : Fin 3) ∈ F <;>
      simp only [h0E, h1E, h2E, h0F, h1F, h2F, ↓reduceIte] <;> linarith
  · have h2F : (2 : Fin 3) ∈ F := hEF h2E
    by_cases h0F : (0 : Fin 3) ∈ F <;> by_cases h1F : (1 : Fin 3) ∈ F <;>
      simp only [h0E, h1E, h2E, h0F, h1F, h2F, ↓reduceIte] <;> linarith
  · simpa [fin3Measure_def, h0E, h1E, h2E] using hnonneg F

private lemma shapleyValue_fin3Measure (v0 v1 v2 v01 v02 v12 : ℝ) :
    shapleyValue (fin3Measure v0 v1 v2 v01 v02 v12) 0 =
      (2 * v0 + (v01 - v1) + (v02 - v2) + 2 * (1 - v12)) / 6 ∧
    shapleyValue (fin3Measure v0 v1 v2 v01 v02 v12) 1 =
      (2 * v1 + (v01 - v0) + (v12 - v2) + 2 * (1 - v02)) / 6 ∧
    shapleyValue (fin3Measure v0 v1 v2 v01 v02 v12) 2 =
      (2 * v2 + (v02 - v0) + (v12 - v1) + 2 * (1 - v01)) / 6 := by
  have h0 : (Finset.univ.filter fun A : Finset (Fin 3) ↦ (0 : Fin 3) ∉ A) =
      {∅, {1}, {2}, {1, 2}} := by decide
  have h1 : (Finset.univ.filter fun A : Finset (Fin 3) ↦ (1 : Fin 3) ∉ A) =
      {∅, {0}, {2}, {0, 2}} := by decide
  have h2 : (Finset.univ.filter fun A : Finset (Fin 3) ↦ (2 : Fin 3) ∉ A) =
      {∅, {0}, {1}, {0, 1}} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [shapleyValue_def, h0]
    simp only [Fintype.card_fin]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [fin3Measure_def]; ring
  · rw [shapleyValue_def, h1]
    simp only [Fintype.card_fin]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [fin3Measure_def]; ring
  · rw [shapleyValue_def, h2]
    simp only [Fintype.card_fin]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [fin3Measure_def]; ring

/-- Capacity `μ` modeling Anthony (`D: 0.3`, `P: 0.8`, `R: 0.1` and Shapley-calibrated pairs). -/
def muAnthony : Finset (Fin 3) → ℝ :=
  fin3Measure 0.3 0.8 0.1 0.94 0.48 0.81

/-- Definitional unfolding of `muAnthony`. -/
theorem muAnthony_def : muAnthony = fin3Measure 0.3 0.8 0.1 0.94 0.48 0.81 := rfl

/-- Capacity `ν` modeling Brittany (`D: 0.75`, `P: 0.4`, `R: 0.2` and Shapley-calibrated
pairs). -/
def muBrittany : Finset (Fin 3) → ℝ :=
  fin3Measure 0.75 0.4 0.2 0.85 0.76 0.59

/-- Definitional unfolding of `muBrittany`. -/
theorem muBrittany_def : muBrittany = fin3Measure 0.75 0.4 0.2 0.85 0.76 0.59 := rfl

/-- Capacity `ξ` modeling Charley (`D: 0.2`, `P: 0.5`, `R: 0.7` and Shapley-calibrated pairs). -/
def muCharley : Finset (Fin 3) → ℝ :=
  fin3Measure 0.2 0.5 0.7 0.63 0.71 0.84

/-- Definitional unfolding of `muCharley`. -/
theorem muCharley_def : muCharley = fin3Measure 0.2 0.5 0.7 0.63 0.71 0.84 := rfl

/-- `muAnthony` is a normalized capacity on `Finset.univ`. -/
theorem isCapacity_muAnthony : IsCapacity Finset.univ muAnthony := by
  rw [muAnthony_def]
  exact isCapacity_fin3Measure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `muBrittany` is a normalized capacity on `Finset.univ`. -/
theorem isCapacity_muBrittany : IsCapacity Finset.univ muBrittany := by
  rw [muBrittany_def]
  exact isCapacity_fin3Measure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `muCharley` is a normalized capacity on `Finset.univ`. -/
theorem isCapacity_muCharley : IsCapacity Finset.univ muCharley := by
  rw [muCharley_def]
  exact isCapacity_fin3Measure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

/-- Anthony's Shapley values match normalized singleton weights within `1 / 500`. -/
theorem shapleyValue_muAnthony_approx (i : Fin 3) :
    |shapleyValue muAnthony i - muAnthony {i} / ∑ j : Fin 3, muAnthony {j}| ≤ 1 / 500 := by
  have hsh := shapleyValue_fin3Measure 0.3 0.8 0.1 0.94 0.48 0.81
  rw [Fin.sum_univ_three, muAnthony_def]
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [hsh.1]; simp [fin3Measure_def]; norm_num
  · rw [hsh.2.1]; simp [fin3Measure_def]; norm_num
  · rw [hsh.2.2]; simp [fin3Measure_def]; norm_num

/-- Brittany's Shapley values match normalized singleton weights within `1 / 500`. -/
theorem shapleyValue_muBrittany_approx (i : Fin 3) :
    |shapleyValue muBrittany i - muBrittany {i} / ∑ j : Fin 3, muBrittany {j}| ≤ 1 / 500 := by
  have hsh := shapleyValue_fin3Measure 0.75 0.4 0.2 0.85 0.76 0.59
  rw [Fin.sum_univ_three, muBrittany_def]
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [hsh.1]; simp [fin3Measure_def]; norm_num
  · rw [hsh.2.1]; simp [fin3Measure_def]; norm_num
  · rw [hsh.2.2]; simp [fin3Measure_def]; norm_num

/-- Charley's Shapley values match normalized singleton weights within `1 / 500`. -/
theorem shapleyValue_muCharley_approx (i : Fin 3) :
    |shapleyValue muCharley i - muCharley {i} / ∑ j : Fin 3, muCharley {j}| ≤ 1 / 500 := by
  have hsh := shapleyValue_fin3Measure 0.2 0.5 0.7 0.63 0.71 0.84
  rw [Fin.sum_univ_three, muCharley_def]
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [hsh.1]; simp [fin3Measure_def]; norm_num
  · rw [hsh.2.1]; simp [fin3Measure_def]; norm_num
  · rw [hsh.2.2]; simp [fin3Measure_def]; norm_num

end CapacitiesAndShapley

/-! ### Conditional Choquet Aggregation Operator `condChoquet` -/

section CondChoquetOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isMonotoneMeasure_complCollection_univ {m : Finset ι → ℝ}
    (hm : IsMonotoneMeasure Finset.univ m) :
    IsMonotoneMeasure (complCollection Finset.univ) m :=
  ⟨fun F _ ↦ hm.nonneg (Finset.mem_univ F), hm.map_empty,
    fun E _ F _ hEF ↦ hm.mono (Finset.mem_univ E) (Finset.mem_univ F) hEF,
    fun _ ↦ hm.univ_pos (Finset.mem_univ _)⟩

/-- When `m ∅ = 0`, the standard discrete Choquet integral vanishes on the zero vector. -/
theorem stdChoquet_zero {m : Finset ι → ℝ} (hm0 : m ∅ = 0) :
    stdChoquet m (0 : ι → ℝ) = 0 := by
  rw [stdChoquet_eq_lovaszExtension m hm0, lovaszExtension_zero]

/-- Monotonicity of `stdChoquet` on nonnegative score vectors for any monotone measure. -/
theorem stdChoquet_mono {m : Finset ι → ℝ} (hm : IsMonotoneMeasure Finset.univ m)
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, x i ≤ y i) :
    stdChoquet m x ≤ stdChoquet m y := by
  have hCol : IsCollection (Finset.univ : Finset (Finset ι)) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hmc := isMonotoneMeasure_complCollection_univ hm
  rw [← genChoquet_condMax_eq_stdChoquet hm hx, ← genChoquet_condMax_eq_stdChoquet hm hy,
    genChoquet_def, genChoquet_def]
  refine MeasureTheory.setIntegral_mono_on
    (gsf_integrableOn_Ici hCol (isFCA_condMax Finset.univ) hmc hx)
    (gsf_integrableOn_Ici hCol (isFCA_condMax Finset.univ) hmc hy)
    measurableSet_Ici fun α hα ↦ ?_
  rw [gsf_powerset_condMax hm hx hα, gsf_powerset_condMax hm hy hα]
  refine hm.mono (Finset.mem_univ _) (Finset.mem_univ _) fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans_le (hxy i)

/-- Nonnegativity of `stdChoquet` on nonnegative score vectors for any monotone measure. -/
theorem stdChoquet_nonneg {m : Finset ι → ℝ} (hm : IsMonotoneMeasure Finset.univ m)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ stdChoquet m x := by
  calc (0 : ℝ) = stdChoquet m (0 : ι → ℝ) := (stdChoquet_zero hm.map_empty).symm
    _ ≤ stdChoquet m x := stdChoquet_mono hm (fun _ ↦ le_rfl) hx hx

/-- Choquet-based conditional aggregation operator `A^Ch(x | E) = C(x · 1_E, m)`. -/
noncomputable def condChoquet (m : Finset ι → ℝ) (E : Finset ι) (x : ι → ℝ) : ℝ :=
  stdChoquet m (fun i ↦ if i ∈ E then x i else 0)

/-- Definitional unfolding of `condChoquet`. -/
theorem condChoquet_def (m : Finset ι → ℝ) (E : Finset ι) (x : ι → ℝ) :
    condChoquet m E x = stdChoquet m (fun i ↦ if i ∈ E then x i else 0) := rfl

/-- When `m ∅ = 0`, `condChoquet` vanishes on `∅`. -/
theorem condChoquet_empty {m : Finset ι → ℝ} (hm0 : m ∅ = 0) (x : ι → ℝ) :
    condChoquet m ∅ x = 0 := by
  rw [condChoquet_def]
  simp only [Finset.notMem_empty, ↓reduceIte]
  exact stdChoquet_zero hm0

/-- `condChoquet` on `Finset.univ` equals `stdChoquet`. -/
@[simp, grind =]
theorem condChoquet_univ (m : Finset ι → ℝ) (x : ι → ℝ) :
    condChoquet m Finset.univ x = stdChoquet m x := by
  simp [condChoquet_def]

/-- `condChoquet m` is an FCA on every collection `ℰ` whenever `m` is a monotone measure. -/
theorem isFCA_condChoquet (ℰ : Finset (Finset ι)) {m : Finset ι → ℝ}
    (hm : IsMonotoneMeasure Finset.univ m) : IsFCA ℰ (condChoquet m) := by
  refine ⟨fun E _ x hx ↦ ?_, fun E _ _ x y hx hy hxy ↦ ?_, fun E _ _ ↦ ?_,
    fun x _ ↦ condChoquet_empty hm.map_empty x⟩
  · rw [condChoquet_def]
    exact stdChoquet_nonneg hm fun i ↦ by split_ifs <;> [exact hx i; exact le_rfl]
  · rw [condChoquet_def, condChoquet_def]
    exact stdChoquet_mono hm
      (fun i ↦ by split_ifs <;> [exact hx i; exact le_rfl])
      (fun i ↦ by split_ifs <;> [exact hy i; exact le_rfl])
      fun i ↦ by split_ifs with hi <;> [exact hxy i hi; exact le_rfl]
  · rw [condChoquet_def]
    have hzero : (fun i ↦ if i ∈ E then ((E : Set ι)ᶜ.indicator fun _ ↦ (1 : ℝ)) i else 0) =
        (0 : ι → ℝ) := by
      ext i
      by_cases hi : i ∈ E <;> simp [hi]
    rw [hzero, stdChoquet_zero hm.map_empty]

/-- `condChoquet m` is a set-monotone FCA on every collection `ℰ` for any monotone measure. -/
theorem isSetMonotoneFCA_condChoquet (ℰ : Finset (Finset ι)) {m : Finset ι → ℝ}
    (hm : IsMonotoneMeasure Finset.univ m) : IsSetMonotoneFCA ℰ (condChoquet m) := by
  refine ⟨isFCA_condChoquet ℰ hm, fun E _ F _ hEF x hx ↦ ?_⟩
  rw [condChoquet_def, condChoquet_def]
  exact stdChoquet_mono hm
    (fun i ↦ by split_ifs <;> [exact hx i; exact le_rfl])
    (fun i ↦ by split_ifs <;> [exact hx i; exact le_rfl])
    fun i ↦ by
      by_cases hiE : i ∈ E
      · simp [hiE, hEF hiE]
      · by_cases hiF : i ∈ F <;> simp [hiE, hiF, hx i]

end CondChoquetOperator

/-! ### Exact Table 7 Evaluations and Preference Comparisons -/

section TableSevenEvaluations

private lemma stdChoquet_fin3_eq {m : Finset (Fin 3) → ℝ} (hm0 : m ∅ = 0) {x : Fin 3 → ℝ}
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : x a ≤ x b) (h2 : x b ≤ x c) :
    stdChoquet m x = m Finset.univ * x a + m {b, c} * (x b - x a) + m {c} * (x c - x b) := by
  have hinj : Function.Injective ![a, b, c] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm, hac.symm, hbc.symm]
  let σ₀ : Fin 3 ≃ Fin 3 :=
    Equiv.ofBijective ![a, b, c] ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  let iso : Fin 3 ≃o Fin (Fintype.card (Fin 3)) :=
    Fin.castOrderIso (Fintype.card_fin 3).symm
  let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := iso.toEquiv
  let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := e.symm.trans σ₀
  have hσ0 : σ (e 0) = a := by simp [σ, σ₀]
  have hσ1 : σ (e 1) = b := by simp [σ, σ₀]
  have hσ2 : σ (e 2) = c := by simp [σ, σ₀]
  have hmono : Monotone (x ∘ σ) := fun i j hij ↦ by
    have hij' : e.symm i ≤ e.symm j := iso.symm.monotone hij
    have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
    have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
    rw [hi, hj]
    rcases fin3_cases (e.symm i) with hi0 | hi0 | hi0 <;>
      rcases fin3_cases (e.symm j) with hj0 | hj0 | hj0 <;>
      simp only [Function.comp_apply, hi0, hj0, hσ0, hσ1, hσ2]
    · exact le_rfl
    · exact h1
    · exact h1.trans h2
    · exfalso; rw [hi0, hj0] at hij'; exact absurd hij' (by decide)
    · exact le_rfl
    · exact h2
    · exfalso; rw [hi0, hj0] at hij'; exact absurd hij' (by decide)
    · exfalso; rw [hi0, hj0] at hij'; exact absurd hij' (by decide)
    · exact le_rfl
  rw [stdChoquet_eq_sum_of_monotone m hm0 hmono, ← Equiv.sum_comp e, Fin.sum_univ_three]
  have hs0 : (Finset.univ.filter (fun j : Fin (Fintype.card (Fin 3)) ↦ e 0 ≤ j)).image σ =
      Finset.univ := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.symm t, iso.monotone (Fin.zero_le _), σ.apply_symm_apply t⟩
  have hs1 : (Finset.univ.filter (fun j : Fin (Fintype.card (Fin 3)) ↦ e 1 ≤ j)).image σ =
      {b, c} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : (1 : Fin 3) ≤ e.symm j := by
        simpa [e, iso] using iso.symm.monotone hj
      have hje : j = e (e.symm j) := (e.apply_symm_apply j).symm
      rw [hje]
      rcases fin3_cases (e.symm j) with h0 | h1' | h2'
      · exfalso; rw [h0] at hj'; exact absurd hj' (by decide)
      · exact Or.inl (by simp [h1', hσ1])
      · exact Or.inr (by simp [h2', hσ2])
    · rintro (rfl | rfl)
      · exact ⟨e 1, le_rfl, hσ1⟩
      · exact ⟨e 2, iso.monotone (by decide), hσ2⟩
  have hs2 : (Finset.univ.filter (fun j : Fin (Fintype.card (Fin 3)) ↦ e 2 ≤ j)).image σ =
      {c} := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : (2 : Fin 3) ≤ e.symm j := by
        simpa [e, iso] using iso.symm.monotone hj
      have hj2 : e.symm j = 2 := le_antisymm (Fin.le_iff_val_le_val.mpr (by omega)) hj'
      have hje : j = e (e.symm j) := (e.apply_symm_apply j).symm
      rw [hje, hj2, hσ2]
    · rintro rfl
      exact ⟨e 2, le_rfl, hσ2⟩
  have hv0 : (e 0).1 = 0 := rfl
  have hv1 : (e 1).1 = 1 := rfl
  have hv2 : (e 2).1 = 2 := rfl
  have hσ_mk0 : ∀ h, σ ⟨0, h⟩ = a := fun _ ↦ hσ0
  have hσ_mk1 : ∀ h, σ ⟨1, h⟩ = b := fun _ ↦ hσ1
  simp only [hv0, lt_self_iff_false, ↓reduceDIte, sub_zero, hv1, Nat.one_pos, Nat.sub_self,
    hv2, Nat.two_pos, Nat.add_one_sub_one, hs0, hs1, hs2, hσ0, hσ1, hσ2, hσ_mk0, hσ_mk1]

private lemma condChoquet_singleton_fin3 {m : Finset (Fin 3) → ℝ} (hm0 : m ∅ = 0)
    (i : Fin 3) {x : Fin 3 → ℝ} (hx : ∀ t, 0 ≤ x t) :
    condChoquet m {i} x = m {i} * x i := by
  rw [condChoquet_def]
  rcases fin3_cases i with rfl | rfl | rfl
  · have h := stdChoquet_fin3_eq hm0
      (x := fun t ↦ if t ∈ ({0} : Finset (Fin 3)) then x t else 0)
      (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide)
      (by simp) (by simpa using hx 0)
    simpa using h
  · have h := stdChoquet_fin3_eq hm0
      (x := fun t ↦ if t ∈ ({1} : Finset (Fin 3)) then x t else 0)
      (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide)
      (by simp) (by simpa using hx 1)
    simpa using h
  · have h := stdChoquet_fin3_eq hm0
      (x := fun t ↦ if t ∈ ({2} : Finset (Fin 3)) then x t else 0)
      (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      (by simp) (by simpa using hx 2)
    simpa using h

private lemma condChoquet_pair_fin3 {m : Finset (Fin 3) → ℝ} (hm0 : m ∅ = 0)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Fin 3 → ℝ}
    (hx : ∀ t, 0 ≤ x t) :
    condChoquet m {i, j} x =
      if x i ≤ x j then m {i, j} * x i + m {j} * (x j - x i)
      else m {i, j} * x j + m {i} * (x i - x j) := by
  rw [condChoquet_def]
  split_ifs with hle
  · have h := stdChoquet_fin3_eq hm0
      (x := fun t ↦ if t ∈ ({i, j} : Finset (Fin 3)) then x t else 0)
      hik.symm hjk.symm hij
      (by simp [hik.symm, hjk.symm, hx i])
      (by simp [hij, hij.symm, hle])
    simpa [hik.symm, hjk.symm] using h
  · have hlt : x j ≤ x i := (lt_of_not_ge hle).le
    have h := stdChoquet_fin3_eq hm0
      (x := fun t ↦ if t ∈ ({i, j} : Finset (Fin 3)) then x t else 0)
      hjk.symm hik.symm hij.symm
      (by simp [hjk.symm, hik.symm, hx j])
      (by simp [hij, hij.symm, hlt])
    simpa [hik.symm, hjk.symm, Finset.pair_comm i j] using h

private noncomputable def condChoquetFin3Val (m : Finset (Fin 3) → ℝ) (x : Fin 3 → ℝ)
    (vstd : ℝ) (E : Finset (Fin 3)) : ℝ :=
  if (0 : Fin 3) ∈ E then
    if (1 : Fin 3) ∈ E then
      if (2 : Fin 3) ∈ E then vstd
      else if x 0 ≤ x 1 then m {0, 1} * x 0 + m {1} * (x 1 - x 0)
      else m {0, 1} * x 1 + m {0} * (x 0 - x 1)
    else
      if (2 : Fin 3) ∈ E then
        if x 0 ≤ x 2 then m {0, 2} * x 0 + m {2} * (x 2 - x 0)
        else m {0, 2} * x 2 + m {0} * (x 0 - x 2)
      else m {0} * x 0
  else
    if (1 : Fin 3) ∈ E then
      if (2 : Fin 3) ∈ E then
        if x 1 ≤ x 2 then m {1, 2} * x 1 + m {2} * (x 2 - x 1)
        else m {1, 2} * x 2 + m {1} * (x 1 - x 2)
      else m {1} * x 1
    else
      if (2 : Fin 3) ∈ E then m {2} * x 2 else 0

private lemma condChoquet_fin3_eq_val {m : Finset (Fin 3) → ℝ} (hm0 : m ∅ = 0)
    {x : Fin 3 → ℝ} (hx : ∀ t, 0 ≤ x t) {vstd : ℝ} (hvstd : stdChoquet m x = vstd)
    (E : Finset (Fin 3)) :
    condChoquet m E x = condChoquetFin3Val m x vstd E := by
  have hE : ∀ S : Finset (Fin 3), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨
      S = {0, 2} ∨ S = {1, 2} ∨ S = Finset.univ := by decide
  rcases hE E with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [condChoquet_empty hm0]; simp [condChoquetFin3Val]
  · rw [condChoquet_singleton_fin3 hm0 0 hx]; simp [condChoquetFin3Val]
  · rw [condChoquet_singleton_fin3 hm0 1 hx]; simp [condChoquetFin3Val]
  · rw [condChoquet_singleton_fin3 hm0 2 hx]; simp [condChoquetFin3Val]
  · rw [condChoquet_pair_fin3 hm0 (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (by decide) hx]
    simp [condChoquetFin3Val]
  · rw [condChoquet_pair_fin3 hm0 (i := 0) (j := 2) (k := 1) (by decide) (by decide)
      (by decide) hx]
    simp [condChoquetFin3Val]
  · rw [condChoquet_pair_fin3 hm0 (i := 1) (j := 2) (k := 0) (by decide) (by decide)
      (by decide) hx]
    simp [condChoquetFin3Val]
  · rw [condChoquet_univ, hvstd]; simp [condChoquetFin3Val]

private lemma prefixMinReal_zero {κ : ℕ} (g : Fin (κ + 1) → ℝ) :
    prefixMinReal g 0 = g 0 := by
  refine le_antisymm (prefixMinReal_le g le_rfl) ((le_prefixMinReal_iff g).mpr fun k hk ↦ ?_)
  have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hk))
  rw [hk0]

private lemma prefixMinReal_succ {κ : ℕ} (g : Fin (κ + 1) → ℝ) (i : Fin κ) :
    prefixMinReal g i.succ = min (prefixMinReal g i.castSucc) (g i.succ) := by
  refine le_antisymm ?_ ?_
  · exact le_min ((antitone_prefixMinReal g) i.castSucc_le_succ) (prefixMinReal_le g le_rfl)
  · rw [le_prefixMinReal_iff]
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact min_le_right _ _
    · have hle : k ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hlt)
      exact (min_le_left _ _).trans (prefixMinReal_le g hle)

private lemma genChoquet_condChoquet_fin8 {m : Finset (Fin 3) → ℝ}
    (hm : IsMonotoneMeasure Finset.univ m) {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i)
    {vstd : ℝ} (hvstd : stdChoquet m x = vstd)
    (f : Fin 8 → Finset (Fin 3)) (hf : Function.Injective f)
    (hmono : ∀ k : Fin 7,
      condChoquetFin3Val m x vstd (f k.castSucc) ≤ condChoquetFin3Val m x vstd (f k.succ)) :
    genChoquet Finset.univ (condChoquet m) m x =
      let a0 := condChoquetFin3Val m x vstd (f 0)
      let a1 := condChoquetFin3Val m x vstd (f 1)
      let a2 := condChoquetFin3Val m x vstd (f 2)
      let a3 := condChoquetFin3Val m x vstd (f 3)
      let a4 := condChoquetFin3Val m x vstd (f 4)
      let a5 := condChoquetFin3Val m x vstd (f 5)
      let a6 := condChoquetFin3Val m x vstd (f 6)
      let a7 := condChoquetFin3Val m x vstd (f 7)
      let p0 := m (f 0)ᶜ
      let p1 := min p0 (m (f 1)ᶜ)
      let p2 := min p1 (m (f 2)ᶜ)
      let p3 := min p2 (m (f 3)ᶜ)
      let p4 := min p3 (m (f 4)ᶜ)
      let p5 := min p4 (m (f 5)ᶜ)
      let p6 := min p5 (m (f 6)ᶜ)
      p0 * (a1 - a0) + p1 * (a2 - a1) + p2 * (a3 - a2) + p3 * (a4 - a3) +
        p4 * (a5 - a4) + p5 * (a6 - a5) + p6 * (a7 - a6) := by
  let E_ : Fin 8 ≃ {E : Finset (Fin 3) // E ∈ (Finset.univ : Finset (Finset (Fin 3)))} :=
    Equiv.ofBijective (fun k ↦ ⟨f k, Finset.mem_univ _⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h ↦ hf (congrArg Subtype.val h), by decide⟩)
  have hE_ : IsNondecSetEnum Finset.univ (condChoquet m) x E_ :=
    Fin.monotone_iff_le_succ.mpr fun k ↦ by
      dsimp only [E_]
      rw [condChoquet_fin3_eq_val hm.map_empty hx hvstd,
        condChoquet_fin3_eq_val hm.map_empty hx hvstd]
      exact hmono k
  have hcol : IsCollection (Finset.univ : Finset (Finset (Fin 3))) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  rw [genChoquet_eq_sum_prefixMin hcol (isFCA_condChoquet Finset.univ hm)
    (isMonotoneMeasure_complCollection_univ hm) hx hE_]
  let g : Fin 8 → ℝ := fun k ↦ m (f k)ᶜ
  have hp0 : prefixMinReal g 0 = m (f 0)ᶜ := prefixMinReal_zero g
  have hp1 : prefixMinReal g 1 = min (prefixMinReal g 0) (m (f 1)ᶜ) := prefixMinReal_succ g 0
  have hp2 : prefixMinReal g 2 = min (prefixMinReal g 1) (m (f 2)ᶜ) := prefixMinReal_succ g 1
  have hp3 : prefixMinReal g 3 = min (prefixMinReal g 2) (m (f 3)ᶜ) := prefixMinReal_succ g 2
  have hp4 : prefixMinReal g 4 = min (prefixMinReal g 3) (m (f 4)ᶜ) := prefixMinReal_succ g 3
  have hp5 : prefixMinReal g 5 = min (prefixMinReal g 4) (m (f 5)ᶜ) := prefixMinReal_succ g 4
  have hp6 : prefixMinReal g 6 = min (prefixMinReal g 5) (m (f 6)ᶜ) := prefixMinReal_succ g 5
  have hsum7 : ∀ F : Fin 7 → ℝ,
      (∑ i : Fin 7, F i) = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 := fun F ↦ by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change F 0 + (F 1 + (F 2 + (F 3 + (F 4 + (F 5 + F 6))))) =
      F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6
    ring
  rw [hsum7]
  change prefixMinReal g 0 * (condChoquet m (f 1) x - condChoquet m (f 0) x) +
      prefixMinReal g 1 * (condChoquet m (f 2) x - condChoquet m (f 1) x) +
      prefixMinReal g 2 * (condChoquet m (f 3) x - condChoquet m (f 2) x) +
      prefixMinReal g 3 * (condChoquet m (f 4) x - condChoquet m (f 3) x) +
      prefixMinReal g 4 * (condChoquet m (f 5) x - condChoquet m (f 4) x) +
      prefixMinReal g 5 * (condChoquet m (f 6) x - condChoquet m (f 5) x) +
      prefixMinReal g 6 * (condChoquet m (f 7) x - condChoquet m (f 6) x) = _
  rw [hp6, hp5, hp4, hp3, hp2, hp1, hp0]
  simp only [condChoquet_fin3_eq_val hm.map_empty hx hvstd]

/-! #### Standard Choquet Evaluations (Table 7) -/

private lemma stdChoquet_a₁_gen {m : Finset (Fin 3) → ℝ} (hm0 : m ∅ = 0) :
    stdChoquet m a₁ =
      m Finset.univ * 0.84 + m {2, 0} * (0.875 - 0.84) + m {0} * (1 - 0.875) := by
  have h := stdChoquet_fin3_eq hm0 (x := a₁) (a := 1) (b := 2) (c := 0)
    (by decide) (by decide) (by decide) (by norm_num [a₁]) (by norm_num [a₁])
  simpa [a₁] using h

private lemma stdChoquet_a₂_gen {m : Finset (Fin 3) → ℝ} (hm0 : m ∅ = 0) :
    stdChoquet m a₂ =
      m Finset.univ * 0.4 + m {1, 2} * (1 - 0.4) + m {2} * (1 - 1) := by
  have h := stdChoquet_fin3_eq hm0 (x := a₂) (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) (by norm_num [a₂]) (by norm_num [a₂])
  simpa [a₂] using h

private lemma stdChoquet_b₁_gen {m : Finset (Fin 3) → ℝ} (hm0 : m ∅ = 0) :
    stdChoquet m b₁ =
      m Finset.univ * 0.2 + m {1, 0} * (0.8 - 0.2) + m {0} * (1 - 0.8) := by
  have h := stdChoquet_fin3_eq hm0 (x := b₁) (a := 2) (b := 1) (c := 0)
    (by decide) (by decide) (by decide) (by norm_num [b₁]) (by norm_num [b₁])
  simpa [b₁] using h

private lemma stdChoquet_b₂_gen {m : Finset (Fin 3) → ℝ} (hm0 : m ∅ = 0) :
    stdChoquet m b₂ =
      m Finset.univ * 0.7 + m {1, 2} * (1 - 0.7) + m {2} * (1 - 1) := by
  have h := stdChoquet_fin3_eq hm0 (x := b₂) (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) (by norm_num [b₂]) (by norm_num [b₂])
  simpa [b₂] using h

private lemma stdChoquet_c₁_gen {m : Finset (Fin 3) → ℝ} (hm0 : m ∅ = 0) :
    stdChoquet m c₁ =
      m Finset.univ * 0.8 + m {1, 0} * (0.95 - 0.8) + m {0} * (1 - 0.95) := by
  have h := stdChoquet_fin3_eq hm0 (x := c₁) (a := 2) (b := 1) (c := 0)
    (by decide) (by decide) (by decide) (by norm_num [c₁]) (by norm_num [c₁])
  simpa [c₁] using h

private lemma stdChoquet_c₂_gen {m : Finset (Fin 3) → ℝ} (hm0 : m ∅ = 0) :
    stdChoquet m c₂ =
      m Finset.univ * 0.2 + m {1, 2} * (1 - 0.2) + m {2} * (1 - 1) := by
  have h := stdChoquet_fin3_eq hm0 (x := c₂) (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) (by norm_num [c₂]) (by norm_num [c₂])
  simpa [c₂] using h

/-- Standard Choquet value for Anthony on option `a₁` (`0.8943`). -/
theorem stdChoquet_muAnthony_a₁ : stdChoquet muAnthony a₁ = 8943 / 10000 := by
  rw [stdChoquet_a₁_gen isCapacity_muAnthony.1.map_empty, muAnthony_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Anthony on option `a₂` (`0.8860`). -/
theorem stdChoquet_muAnthony_a₂ : stdChoquet muAnthony a₂ = 443 / 500 := by
  rw [stdChoquet_a₂_gen isCapacity_muAnthony.1.map_empty, muAnthony_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Brittany on option `a₁` (`0.96035`). -/
theorem stdChoquet_muBrittany_a₁ : stdChoquet muBrittany a₁ = 19207 / 20000 := by
  rw [stdChoquet_a₁_gen isCapacity_muBrittany.1.map_empty, muBrittany_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Brittany on option `a₂` (`0.7540`). -/
theorem stdChoquet_muBrittany_a₂ : stdChoquet muBrittany a₂ = 377 / 500 := by
  rw [stdChoquet_a₂_gen isCapacity_muBrittany.1.map_empty, muBrittany_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Charley on option `a₁` (`0.88985`). -/
theorem stdChoquet_muCharley_a₁ : stdChoquet muCharley a₁ = 17797 / 20000 := by
  rw [stdChoquet_a₁_gen isCapacity_muCharley.1.map_empty, muCharley_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Charley on option `a₂` (`0.9040`). -/
theorem stdChoquet_muCharley_a₂ : stdChoquet muCharley a₂ = 113 / 125 := by
  rw [stdChoquet_a₂_gen isCapacity_muCharley.1.map_empty, muCharley_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Anthony on option `b₁` (`0.8240`). -/
theorem stdChoquet_muAnthony_b₁ : stdChoquet muAnthony b₁ = 103 / 125 := by
  rw [stdChoquet_b₁_gen isCapacity_muAnthony.1.map_empty, muAnthony_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Anthony on option `b₂` (`0.9430`). -/
theorem stdChoquet_muAnthony_b₂ : stdChoquet muAnthony b₂ = 943 / 1000 := by
  rw [stdChoquet_b₂_gen isCapacity_muAnthony.1.map_empty, muAnthony_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Brittany on option `b₁` (`0.8600`). -/
theorem stdChoquet_muBrittany_b₁ : stdChoquet muBrittany b₁ = 43 / 50 := by
  rw [stdChoquet_b₁_gen isCapacity_muBrittany.1.map_empty, muBrittany_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Brittany on option `b₂` (`0.8770`). -/
theorem stdChoquet_muBrittany_b₂ : stdChoquet muBrittany b₂ = 877 / 1000 := by
  rw [stdChoquet_b₂_gen isCapacity_muBrittany.1.map_empty, muBrittany_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Charley on option `b₁` (`0.6180`). -/
theorem stdChoquet_muCharley_b₁ : stdChoquet muCharley b₁ = 309 / 500 := by
  rw [stdChoquet_b₁_gen isCapacity_muCharley.1.map_empty, muCharley_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Charley on option `b₂` (`0.9520`). -/
theorem stdChoquet_muCharley_b₂ : stdChoquet muCharley b₂ = 119 / 125 := by
  rw [stdChoquet_b₂_gen isCapacity_muCharley.1.map_empty, muCharley_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Anthony on option `c₁` (`0.9560`). -/
theorem stdChoquet_muAnthony_c₁ : stdChoquet muAnthony c₁ = 239 / 250 := by
  rw [stdChoquet_c₁_gen isCapacity_muAnthony.1.map_empty, muAnthony_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Anthony on option `c₂` (`0.8480`). -/
theorem stdChoquet_muAnthony_c₂ : stdChoquet muAnthony c₂ = 106 / 125 := by
  rw [stdChoquet_c₂_gen isCapacity_muAnthony.1.map_empty, muAnthony_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Brittany on option `c₁` (`0.9650`). -/
theorem stdChoquet_muBrittany_c₁ : stdChoquet muBrittany c₁ = 193 / 200 := by
  rw [stdChoquet_c₁_gen isCapacity_muBrittany.1.map_empty, muBrittany_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Brittany on option `c₂` (`0.6720`). -/
theorem stdChoquet_muBrittany_c₂ : stdChoquet muBrittany c₂ = 84 / 125 := by
  rw [stdChoquet_c₂_gen isCapacity_muBrittany.1.map_empty, muBrittany_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Charley on option `c₁` (`0.9045`). -/
theorem stdChoquet_muCharley_c₁ : stdChoquet muCharley c₁ = 1809 / 2000 := by
  rw [stdChoquet_c₁_gen isCapacity_muCharley.1.map_empty, muCharley_def]
  simp [fin3Measure_def]; norm_num

/-- Standard Choquet value for Charley on option `c₂` (`0.8720`). -/
theorem stdChoquet_muCharley_c₂ : stdChoquet muCharley c₂ = 109 / 125 := by
  rw [stdChoquet_c₂_gen isCapacity_muCharley.1.map_empty, muCharley_def]
  simp [fin3Measure_def]; norm_num

/-! #### Generalized Choquet Evaluations with `condChoquet` (Table 7) -/

/-- Generalized Choquet value for Anthony on `a₁` (`643917 / 1000000 ≈ 0.6439`). -/
theorem genChoquet_muAnthony_a₁ :
    genChoquet Finset.univ (condChoquet muAnthony) muAnthony a₁ = 643917 / 1000000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muAnthony.1 a₁_nonneg stdChoquet_muAnthony_a₁
    ![∅, {2}, {0}, {0, 2}, {1}, {1, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, a₁]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, a₁]; norm_num)

/-- Generalized Choquet value for Anthony on `a₂` (`17143 / 25000 ≈ 0.6857`). -/
theorem genChoquet_muAnthony_a₂ :
    genChoquet Finset.univ (condChoquet muAnthony) muAnthony a₂ = 17143 / 25000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muAnthony.1 a₂_nonneg stdChoquet_muAnthony_a₂
    ![∅, {2}, {0}, {0, 2}, {1}, {1, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, a₂]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, a₂]; norm_num)

/-- Generalized Choquet value for Brittany on `a₁` (`1369097 / 2000000 ≈ 0.6845`). -/
theorem genChoquet_muBrittany_a₁ :
    genChoquet Finset.univ (condChoquet muBrittany) muBrittany a₁ = 1369097 / 2000000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muBrittany.1 a₁_nonneg stdChoquet_muBrittany_a₁
    ![∅, {2}, {1}, {1, 2}, {0}, {0, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, a₁]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, a₁]; norm_num)

/-- Generalized Choquet value for Brittany on `a₂` (`1423 / 3125 ≈ 0.4554`). -/
theorem genChoquet_muBrittany_a₂ :
    genChoquet Finset.univ (condChoquet muBrittany) muBrittany a₂ = 1423 / 3125 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muBrittany.1 a₂_nonneg stdChoquet_muBrittany_a₂
    ![∅, {2}, {0}, {1}, {0, 2}, {0, 1}, {1, 2}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, a₂]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, a₂]; norm_num)

/-- Generalized Choquet value for Charley on `a₁` (`1232199 / 2000000 ≈ 0.6161`). -/
theorem genChoquet_muCharley_a₁ :
    genChoquet Finset.univ (condChoquet muCharley) muCharley a₁ = 1232199 / 2000000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muCharley.1 a₁_nonneg stdChoquet_muCharley_a₁
    ![∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, a₁]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, a₁]; norm_num)

/-- Generalized Choquet value for Charley on `a₂` (`2052 / 3125 ≈ 0.6566`). -/
theorem genChoquet_muCharley_a₂ :
    genChoquet Finset.univ (condChoquet muCharley) muCharley a₂ = 2052 / 3125 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muCharley.1 a₂_nonneg stdChoquet_muCharley_a₂
    ![∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, a₂]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, a₂]; norm_num)

/-- Generalized Choquet value for Anthony on `b₁` (`7609 / 12500 ≈ 0.6087`). -/
theorem genChoquet_muAnthony_b₁ :
    genChoquet Finset.univ (condChoquet muAnthony) muAnthony b₁ = 7609 / 12500 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muAnthony.1 b₁_nonneg stdChoquet_muAnthony_b₁
    ![∅, {2}, {0}, {0, 2}, {1}, {1, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, b₁]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, b₁]; norm_num)

/-- Generalized Choquet value for Anthony on `b₂` (`35633 / 50000 ≈ 0.7127`). -/
theorem genChoquet_muAnthony_b₂ :
    genChoquet Finset.univ (condChoquet muAnthony) muAnthony b₂ = 35633 / 50000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muAnthony.1 b₂_nonneg stdChoquet_muAnthony_b₂
    ![∅, {2}, {0}, {0, 2}, {1}, {1, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, b₂]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, b₂]; norm_num)

/-- Generalized Choquet value for Brittany on `b₁` (`31963 / 50000 ≈ 0.6393`). -/
theorem genChoquet_muBrittany_b₁ :
    genChoquet Finset.univ (condChoquet muBrittany) muBrittany b₁ = 31963 / 50000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muBrittany.1 b₁_nonneg stdChoquet_muBrittany_b₁
    ![∅, {2}, {1}, {1, 2}, {0}, {0, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, b₁]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, b₁]; norm_num)

/-- Generalized Choquet value for Brittany on `b₂` (`58613 / 100000 ≈ 0.5861`). -/
theorem genChoquet_muBrittany_b₂ :
    genChoquet Finset.univ (condChoquet muBrittany) muBrittany b₂ = 58613 / 100000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muBrittany.1 b₂_nonneg stdChoquet_muBrittany_b₂
    ![∅, {2}, {1}, {0}, {1, 2}, {0, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, b₂]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, b₂]; norm_num)

/-- Generalized Choquet value for Charley on `b₁` (`17753 / 50000 ≈ 0.3551`). -/
theorem genChoquet_muCharley_b₁ :
    genChoquet Finset.univ (condChoquet muCharley) muCharley b₁ = 17753 / 50000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muCharley.1 b₁_nonneg stdChoquet_muCharley_b₁
    ![∅, {2}, {0}, {0, 2}, {1}, {1, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, b₁]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, b₁]; norm_num)

/-- Generalized Choquet value for Charley on `b₂` (`33831 / 50000 ≈ 0.6766`). -/
theorem genChoquet_muCharley_b₂ :
    genChoquet Finset.univ (condChoquet muCharley) muCharley b₂ = 33831 / 50000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muCharley.1 b₂_nonneg stdChoquet_muCharley_b₂
    ![∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, b₂]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, b₂]; norm_num)

/-- Generalized Choquet value for Anthony on `c₁` (`2209 / 3125 ≈ 0.7069`). -/
theorem genChoquet_muAnthony_c₁ :
    genChoquet Finset.univ (condChoquet muAnthony) muAnthony c₁ = 2209 / 3125 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muAnthony.1 c₁_nonneg stdChoquet_muAnthony_c₁
    ![∅, {2}, {0}, {0, 2}, {1}, {1, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, c₁]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, c₁]; norm_num)

/-- Generalized Choquet value for Anthony on `c₂` (`8317 / 12500 ≈ 0.6654`). -/
theorem genChoquet_muAnthony_c₂ :
    genChoquet Finset.univ (condChoquet muAnthony) muAnthony c₂ = 8317 / 12500 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muAnthony.1 c₂_nonneg stdChoquet_muAnthony_c₂
    ![∅, {0}, {2}, {0, 2}, {1}, {1, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, c₂]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muAnthony_def, fin3Measure_def, c₂]; norm_num)

/-- Generalized Choquet value for Brittany on `c₁` (`34477 / 50000 ≈ 0.6895`). -/
theorem genChoquet_muBrittany_c₁ :
    genChoquet Finset.univ (condChoquet muBrittany) muBrittany c₁ = 34477 / 50000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muBrittany.1 c₁_nonneg stdChoquet_muBrittany_c₁
    ![∅, {2}, {1}, {1, 2}, {0}, {0, 2}, {0, 1}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, c₁]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, c₁]; norm_num)

/-- Generalized Choquet value for Brittany on `c₂` (`17659 / 50000 ≈ 0.3532`). -/
theorem genChoquet_muBrittany_c₂ :
    genChoquet Finset.univ (condChoquet muBrittany) muBrittany c₂ = 17659 / 50000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muBrittany.1 c₂_nonneg stdChoquet_muBrittany_c₂
    ![∅, {0}, {2}, {0, 2}, {1}, {0, 1}, {1, 2}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, c₂]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muBrittany_def, fin3Measure_def, c₂]; norm_num)

/-- Generalized Choquet value for Charley on `c₁` (`62259 / 100000 ≈ 0.6226`). -/
theorem genChoquet_muCharley_c₁ :
    genChoquet Finset.univ (condChoquet muCharley) muCharley c₁ = 62259 / 100000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muCharley.1 c₁_nonneg stdChoquet_muCharley_c₁
    ![∅, {0}, {1}, {2}, {0, 2}, {0, 1}, {1, 2}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, c₁]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, c₁]; norm_num)

/-- Generalized Choquet value for Charley on `c₂` (`16083 / 25000 ≈ 0.6433`). -/
theorem genChoquet_muCharley_c₂ :
    genChoquet Finset.univ (condChoquet muCharley) muCharley c₂ = 16083 / 25000 := by
  rw [genChoquet_condChoquet_fin8 isCapacity_muCharley.1 c₂_nonneg stdChoquet_muCharley_c₂
    ![∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}] (by decide)]
  · simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, c₂]; norm_num
  · intro k; fin_cases k <;>
      (simp [condChoquetFin3Val, muCharley_def, fin3Measure_def, c₂]; norm_num)

/-! #### Strict Preference Inequalities (Table 7) -/

/-- Standard Choquet preference for Anthony on `(a₁, a₂)`: `a₁ ≻ a₂`. -/
theorem stdChoquet_pref_muAnthony_a : stdChoquet muAnthony a₂ < stdChoquet muAnthony a₁ := by
  rw [stdChoquet_muAnthony_a₂, stdChoquet_muAnthony_a₁]; norm_num

/-- Standard Choquet preference for Brittany on `(a₁, a₂)`: `a₁ ≻ a₂`. -/
theorem stdChoquet_pref_muBrittany_a : stdChoquet muBrittany a₂ < stdChoquet muBrittany a₁ := by
  rw [stdChoquet_muBrittany_a₂, stdChoquet_muBrittany_a₁]; norm_num

/-- Standard Choquet preference for Charley on `(a₁, a₂)`: `a₂ ≻ a₁`. -/
theorem stdChoquet_pref_muCharley_a : stdChoquet muCharley a₁ < stdChoquet muCharley a₂ := by
  rw [stdChoquet_muCharley_a₁, stdChoquet_muCharley_a₂]; norm_num

/-- Generalized Choquet preference for Anthony on `(a₁, a₂)`: `a₂ ≻ a₁`. -/
theorem genChoquet_pref_muAnthony_a :
    genChoquet Finset.univ (condChoquet muAnthony) muAnthony a₁ <
      genChoquet Finset.univ (condChoquet muAnthony) muAnthony a₂ := by
  rw [genChoquet_muAnthony_a₁, genChoquet_muAnthony_a₂]; norm_num

/-- Generalized Choquet preference for Brittany on `(a₁, a₂)`: `a₁ ≻ a₂`. -/
theorem genChoquet_pref_muBrittany_a :
    genChoquet Finset.univ (condChoquet muBrittany) muBrittany a₂ <
      genChoquet Finset.univ (condChoquet muBrittany) muBrittany a₁ := by
  rw [genChoquet_muBrittany_a₂, genChoquet_muBrittany_a₁]; norm_num

/-- Generalized Choquet preference for Charley on `(a₁, a₂)`: `a₂ ≻ a₁`. -/
theorem genChoquet_pref_muCharley_a :
    genChoquet Finset.univ (condChoquet muCharley) muCharley a₁ <
      genChoquet Finset.univ (condChoquet muCharley) muCharley a₂ := by
  rw [genChoquet_muCharley_a₁, genChoquet_muCharley_a₂]; norm_num

/-- Standard Choquet preference for Anthony on `(b₁, b₂)`: `b₂ ≻ b₁`. -/
theorem stdChoquet_pref_muAnthony_b : stdChoquet muAnthony b₁ < stdChoquet muAnthony b₂ := by
  rw [stdChoquet_muAnthony_b₁, stdChoquet_muAnthony_b₂]; norm_num

/-- Standard Choquet preference for Brittany on `(b₁, b₂)`: `b₂ ≻ b₁`. -/
theorem stdChoquet_pref_muBrittany_b : stdChoquet muBrittany b₁ < stdChoquet muBrittany b₂ := by
  rw [stdChoquet_muBrittany_b₁, stdChoquet_muBrittany_b₂]; norm_num

/-- Standard Choquet preference for Charley on `(b₁, b₂)`: `b₂ ≻ b₁`. -/
theorem stdChoquet_pref_muCharley_b : stdChoquet muCharley b₁ < stdChoquet muCharley b₂ := by
  rw [stdChoquet_muCharley_b₁, stdChoquet_muCharley_b₂]; norm_num

/-- Generalized Choquet preference for Anthony on `(b₁, b₂)`: `b₂ ≻ b₁`. -/
theorem genChoquet_pref_muAnthony_b :
    genChoquet Finset.univ (condChoquet muAnthony) muAnthony b₁ <
      genChoquet Finset.univ (condChoquet muAnthony) muAnthony b₂ := by
  rw [genChoquet_muAnthony_b₁, genChoquet_muAnthony_b₂]; norm_num

/-- Generalized Choquet preference for Brittany on `(b₁, b₂)`: `b₁ ≻ b₂`. -/
theorem genChoquet_pref_muBrittany_b :
    genChoquet Finset.univ (condChoquet muBrittany) muBrittany b₂ <
      genChoquet Finset.univ (condChoquet muBrittany) muBrittany b₁ := by
  rw [genChoquet_muBrittany_b₂, genChoquet_muBrittany_b₁]; norm_num

/-- Generalized Choquet preference for Charley on `(b₁, b₂)`: `b₂ ≻ b₁`. -/
theorem genChoquet_pref_muCharley_b :
    genChoquet Finset.univ (condChoquet muCharley) muCharley b₁ <
      genChoquet Finset.univ (condChoquet muCharley) muCharley b₂ := by
  rw [genChoquet_muCharley_b₁, genChoquet_muCharley_b₂]; norm_num

/-- Standard Choquet preference for Anthony on `(c₁, c₂)`: `c₁ ≻ c₂`. -/
theorem stdChoquet_pref_muAnthony_c : stdChoquet muAnthony c₂ < stdChoquet muAnthony c₁ := by
  rw [stdChoquet_muAnthony_c₂, stdChoquet_muAnthony_c₁]; norm_num

/-- Standard Choquet preference for Brittany on `(c₁, c₂)`: `c₁ ≻ c₂`. -/
theorem stdChoquet_pref_muBrittany_c : stdChoquet muBrittany c₂ < stdChoquet muBrittany c₁ := by
  rw [stdChoquet_muBrittany_c₂, stdChoquet_muBrittany_c₁]; norm_num

/-- Standard Choquet preference for Charley on `(c₁, c₂)`: `c₁ ≻ c₂`. -/
theorem stdChoquet_pref_muCharley_c : stdChoquet muCharley c₂ < stdChoquet muCharley c₁ := by
  rw [stdChoquet_muCharley_c₂, stdChoquet_muCharley_c₁]; norm_num

/-- Generalized Choquet preference for Anthony on `(c₁, c₂)`: `c₁ ≻ c₂`. -/
theorem genChoquet_pref_muAnthony_c :
    genChoquet Finset.univ (condChoquet muAnthony) muAnthony c₂ <
      genChoquet Finset.univ (condChoquet muAnthony) muAnthony c₁ := by
  rw [genChoquet_muAnthony_c₂, genChoquet_muAnthony_c₁]; norm_num

/-- Generalized Choquet preference for Brittany on `(c₁, c₂)`: `c₁ ≻ c₂`. -/
theorem genChoquet_pref_muBrittany_c :
    genChoquet Finset.univ (condChoquet muBrittany) muBrittany c₂ <
      genChoquet Finset.univ (condChoquet muBrittany) muBrittany c₁ := by
  rw [genChoquet_muBrittany_c₂, genChoquet_muBrittany_c₁]; norm_num

/-- Generalized Choquet preference for Charley on `(c₁, c₂)`: `c₂ ≻ c₁`. -/
theorem genChoquet_pref_muCharley_c :
    genChoquet Finset.univ (condChoquet muCharley) muCharley c₁ <
      genChoquet Finset.univ (condChoquet muCharley) muCharley c₂ := by
  rw [genChoquet_muCharley_c₁, genChoquet_muCharley_c₂]; norm_num

end TableSevenEvaluations

end Papers.arxiv_2306_12889
