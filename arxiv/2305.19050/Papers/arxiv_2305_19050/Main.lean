module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "Improved
   upper bound on the Frank number of $3$-edge-connected graphs", arXiv:2305.19050 (v1),
   https://arxiv.org/abs/2305.19050, DOI: https://doi.org/10.1016/j.ejc.2023.103913. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19050.Defs
public import Papers.arxiv_2305_19050.Flows
public import Papers.arxiv_2305_19050.Superposition
public import Papers.arxiv_2305_19050.Discussion

import Mathlib.Tactic.FinCases

/-!
# Main Theorem: Every $3$-Edge-Connected Graph Has Frank Number at Most $5$

This module completes the formalization of János Barát and Zoltán L. Blázsik, *"Improved upper
bound on the Frank number of $3$-edge-connected graphs"* (`arXiv:2305.19050v1`), under standard
Lean axioms.

## Source correspondence
- Lines 224–225 (`signsO2`..`signsO5`, `weightsO2`..`weightsO5`, `orientationO2`..`orientationO5`,
  `flowValO2`..`flowValO5`, `isAllPositiveKFlow_O2`..`isAllPositiveKFlow_O5`): construction of the
  four remaining all-positive flows `(O_2, f_2)`, `(O_3, f_3)` (`10`-flows) and `(O_4, f_4)`,
  `(O_5, f_5)` (`8`-flows), and their identification with `baratBlazsikSigns` and
  `baratBlazsikWeights`.
- Lines 226–256 (`\label{tab:remain}`, `table2_row2`..`table2_row12`, `table2_row11_footnote1`,
  `table2_complete`, `fiveOrientations`, `fiveFlowVals`, `fiveFlowCaps`,
  `forall_exists_fiveFlowVals_eq_one`, `isFrankFamily_fiveOrientations`): verification of all
  remaining rows of Table 2, Footnote 1's `2 + 3 > 4` orientation reversal on Row 11, and
  value-`1` covering of all edges across `(O_1, f_1)`..`(O_5, f_5)`.
- Lines 89–91, 161–258 (`\label{fotetel}`, `frankNumber_le_five`), and lines 266–268 (Remark 3.2,
  `exists_five_allPositiveKFlows_covering_one`, `exists_partition_five_isDeletable`): proof of
  Theorem 1.3 via Jaeger's `8`-flow theorem, Tutte's Abelian-group flow invariance, Eulerian
  coordinate orientations, and Lemma 2.1, together with the stronger value-`1` arc covering.
- Non-vacuity witnesses (`petersenGraph_frankNumber_bounds`, `completeGraph_four_summary`,
  `concrete_frankNumber_witnesses`): concrete bounds and exact values on
  `SimpleGraph.petersenGraph`, `K_4`, `K_5`, and `C_4`.
-/

public section

namespace Papers.arxiv_2305_19050

open Finset Set TauCeti TauCeti.DoubledQuiver

universe u

/-! ### 1. The Four Remaining Orientations `(O_2, f_2)` .. `(O_5, f_5)` -/

section RemainingOrientations

variable {V : Type u}

private theorem superposeDartVal_fin3_ne_zero {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    {ε w : Fin 3 → ℤ}
    (hcheck : ∀ s0 s1 s2 : ℤ,
      (s0 = -1 ∨ s0 = 0 ∨ s0 = 1) →
      (s1 = -1 ∨ s1 = 0 ∨ s1 = 1) →
      (s2 = -1 ∨ s2 = 0 ∨ s2 = 1) →
      (s0 ≠ 0 ∨ s1 ≠ 0 ∨ s2 ≠ 0) →
      ε 0 * w 0 * s0 + ε 1 * w 1 * s1 + ε 2 * w 2 * s2 ≠ 0)
    (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    superposeDartVal G φ o ε w d ≠ 0 := by
  rw [superposeDartVal_fin3]
  have hne : coordDartSign G φ o 0 d ≠ 0 ∨ coordDartSign G φ o 1 d ≠ 0 ∨
      coordDartSign G φ o 2 d ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : φ ⟨d.edge, d.edge_mem⟩ 0 = 0 := coordDartSign_eq_zero_iff.mp h.1
    have h1 : φ ⟨d.edge, d.edge_mem⟩ 1 = 0 := coordDartSign_eq_zero_iff.mp h.2.1
    have h2 : φ ⟨d.edge, d.edge_mem⟩ 2 = 0 := coordDartSign_eq_zero_iff.mp h.2.2
    exact hφ ⟨d.edge, d.edge_mem⟩ (funext fun i ↦ by fin_cases i <;> assumption)
  exact hcheck _ _ _ (coordDartSign_cases G φ o 0 d) (coordDartSign_cases G φ o 1 d)
    (coordDartSign_cases G φ o 2 d) hne

private theorem abs_superposeDartVal_fin3_le {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2} {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    (ε w : Fin 3 → ℤ) (d : G.Dart) :
    |superposeDartVal G φ o ε w d| ≤ |ε 0 * w 0| + |ε 1 * w 1| + |ε 2 * w 2| := by
  rw [superposeDartVal_fin3]
  have hb : ∀ i : Fin 3, |ε i * w i * coordDartSign G φ o i d| ≤ |ε i * w i| := fun i ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_coordDartSign_le_one G φ o i d)
  have h1 := abs_add_le (ε 0 * w 0 * coordDartSign G φ o 0 d +
    ε 1 * w 1 * coordDartSign G φ o 1 d) (ε 2 * w 2 * coordDartSign G φ o 2 d)
  have h2 := abs_add_le (ε 0 * w 0 * coordDartSign G φ o 0 d)
    (ε 1 * w 1 * coordDartSign G φ o 1 d)
  linarith [hb 0, hb 1, hb 2, h1, h2]

/-- Coordinate signs `+(1, 1, 1)` for `(O_2, f_2)`. -/
def signsO2 : Fin 3 → ℤ := ![1, 1, 1]
theorem signsO2_def : signsO2 = ![1, 1, 1] := by rfl
@[simp, grind =] theorem signsO2_apply (i : Fin 3) : signsO2 i = 1 := by fin_cases i <;> rfl
theorem signsO2_eq_baratBlazsikSigns : signsO2 = baratBlazsikSigns 1 := by
  ext i; fin_cases i <;> simp

/-- Coordinate weights `(4, 2, 3)` for `(O_2, f_2)`. -/
def weightsO2 : Fin 3 → ℤ := ![4, 2, 3]
theorem weightsO2_def : weightsO2 = ![4, 2, 3] := by rfl
@[simp, grind =] theorem weightsO2_apply (i : Fin 3) :
    weightsO2 i = (![4, 2, 3] : Fin 3 → ℤ) i := by rfl
theorem weightsO2_eq_baratBlazsikWeights :
    weightsO2 = fun i ↦ (baratBlazsikWeights 1 i : ℤ) := by ext i; fin_cases i <;> simp

/-- Coordinate signs `(1, 1, -1)` for `(O_3, f_3)`. -/
def signsO3 : Fin 3 → ℤ := ![1, 1, -1]
theorem signsO3_def : signsO3 = ![1, 1, -1] := by rfl
@[simp, grind =] theorem signsO3_apply (i : Fin 3) :
    signsO3 i = (![1, 1, -1] : Fin 3 → ℤ) i := by rfl
theorem signsO3_eq_baratBlazsikSigns : signsO3 = baratBlazsikSigns 2 := by
  ext i; fin_cases i <;> simp

/-- Coordinate weights `(4, 2, 3)` for `(O_3, f_3)`. -/
def weightsO3 : Fin 3 → ℤ := ![4, 2, 3]
theorem weightsO3_def : weightsO3 = ![4, 2, 3] := by rfl
@[simp, grind =] theorem weightsO3_apply (i : Fin 3) :
    weightsO3 i = (![4, 2, 3] : Fin 3 → ℤ) i := by rfl
theorem weightsO3_eq_baratBlazsikWeights :
    weightsO3 = fun i ↦ (baratBlazsikWeights 2 i : ℤ) := by ext i; fin_cases i <;> simp

/-- Coordinate signs `(1, -1, 1)` for `(O_4, f_4)`. -/
def signsO4 : Fin 3 → ℤ := ![1, -1, 1]
theorem signsO4_def : signsO4 = ![1, -1, 1] := by rfl
@[simp, grind =] theorem signsO4_apply (i : Fin 3) :
    signsO4 i = (![1, -1, 1] : Fin 3 → ℤ) i := by rfl
theorem signsO4_eq_baratBlazsikSigns : signsO4 = baratBlazsikSigns 3 := by
  ext i; fin_cases i <;> simp

/-- Coordinate weights `(2, 1, 4)` for `(O_4, f_4)`. -/
def weightsO4 : Fin 3 → ℤ := ![2, 1, 4]
theorem weightsO4_def : weightsO4 = ![2, 1, 4] := by rfl
@[simp, grind =] theorem weightsO4_apply (i : Fin 3) :
    weightsO4 i = (![2, 1, 4] : Fin 3 → ℤ) i := by rfl
theorem weightsO4_eq_baratBlazsikWeights :
    weightsO4 = fun i ↦ (baratBlazsikWeights 3 i : ℤ) := by ext i; fin_cases i <;> simp

/-- Coordinate signs `(1, -1, 1)` for `(O_5, f_5)`. -/
def signsO5 : Fin 3 → ℤ := ![1, -1, 1]
theorem signsO5_def : signsO5 = ![1, -1, 1] := by rfl
@[simp, grind =] theorem signsO5_apply (i : Fin 3) :
    signsO5 i = (![1, -1, 1] : Fin 3 → ℤ) i := by rfl
theorem signsO5_eq_baratBlazsikSigns : signsO5 = baratBlazsikSigns 4 := by
  ext i; fin_cases i <;> simp

/-- Coordinate weights `(2, 4, 1)` for `(O_5, f_5)`. -/
def weightsO5 : Fin 3 → ℤ := ![2, 4, 1]
theorem weightsO5_def : weightsO5 = ![2, 4, 1] := by rfl
@[simp, grind =] theorem weightsO5_apply (i : Fin 3) :
    weightsO5 i = (![2, 4, 1] : Fin 3 → ℤ) i := by rfl
theorem weightsO5_eq_baratBlazsikWeights :
    weightsO5 = fun i ↦ (baratBlazsikWeights 4 i : ℤ) := by ext i; fin_cases i <;> simp

theorem superposeDartVal_O2_eq (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (d : G.Dart) :
    superposeDartVal G φ o signsO2 weightsO2 d = 4 * coordDartSign G φ o 0 d +
      2 * coordDartSign G φ o 1 d + 3 * coordDartSign G φ o 2 d := by
  rw [superposeDartVal_fin3]; simp

theorem superposeDartVal_O3_eq (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (d : G.Dart) :
    superposeDartVal G φ o signsO3 weightsO3 d = 4 * coordDartSign G φ o 0 d +
      2 * coordDartSign G φ o 1 d - 3 * coordDartSign G φ o 2 d := by
  rw [superposeDartVal_fin3]; simp; ring

theorem superposeDartVal_O4_eq (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (d : G.Dart) :
    superposeDartVal G φ o signsO4 weightsO4 d =
      2 * coordDartSign G φ o 0 d - coordDartSign G φ o 1 d + 4 * coordDartSign G φ o 2 d := by
  rw [superposeDartVal_fin3]; simp; ring

theorem superposeDartVal_O5_eq (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (d : G.Dart) :
    superposeDartVal G φ o signsO5 weightsO5 d =
      2 * coordDartSign G φ o 0 d - 4 * coordDartSign G φ o 1 d + coordDartSign G φ o 2 d := by
  rw [superposeDartVal_fin3]; simp; ring

private theorem superposeFlowVal_fin3_le_of_bound {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2} {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    {ε w : Fin 3 → ℤ} {M : ℤ} (hM : |ε 0 * w 0| + |ε 1 * w 1| + |ε 2 * w 2| ≤ M)
    (e : G.edgeSet) : superposeFlowVal G φ o ε w e ≤ M := by
  obtain ⟨d, hd⟩ := exists_dart_edge_eq G e
  rw [superposeFlowVal_eq_abs_of_dart_edge G φ o ε w hd]
  exact (abs_superposeDartVal_fin3_le ε w d).trans hM

theorem superposeDartVal_O2_ne_zero (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    superposeDartVal G φ o signsO2 weightsO2 d ≠ 0 := by
  refine superposeDartVal_fin3_ne_zero ?_ hφ d
  rintro s0 s1 s2 (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;> simp at hne ⊢
theorem superposeDartVal_O3_ne_zero (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    superposeDartVal G φ o signsO3 weightsO3 d ≠ 0 := by
  refine superposeDartVal_fin3_ne_zero ?_ hφ d
  rintro s0 s1 s2 (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;> simp at hne ⊢
theorem superposeDartVal_O4_ne_zero (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    superposeDartVal G φ o signsO4 weightsO4 d ≠ 0 := by
  refine superposeDartVal_fin3_ne_zero ?_ hφ d
  rintro s0 s1 s2 (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;> simp at hne ⊢
theorem superposeDartVal_O5_ne_zero (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    superposeDartVal G φ o signsO5 weightsO5 d ≠ 0 := by
  refine superposeDartVal_fin3_ne_zero ?_ hφ d
  rintro s0 s1 s2 (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;> simp at hne ⊢

theorem superposeFlowVal_O2_le_nine (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO2 weightsO2 e ≤ 9 :=
  superposeFlowVal_fin3_le_of_bound (by simp) e
theorem superposeFlowVal_O2_lt_ten (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO2 weightsO2 e < (10 : ℕ) :=
  lt_of_le_of_lt (superposeFlowVal_O2_le_nine G φ o e) (by norm_num)
theorem superposeFlowVal_O3_le_nine (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO3 weightsO3 e ≤ 9 :=
  superposeFlowVal_fin3_le_of_bound (by simp) e
theorem superposeFlowVal_O3_lt_ten (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO3 weightsO3 e < (10 : ℕ) :=
  lt_of_le_of_lt (superposeFlowVal_O3_le_nine G φ o e) (by norm_num)
theorem superposeFlowVal_O4_le_seven (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO4 weightsO4 e ≤ 7 :=
  superposeFlowVal_fin3_le_of_bound (by simp) e
theorem superposeFlowVal_O4_lt_eight (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO4 weightsO4 e < (8 : ℕ) :=
  lt_of_le_of_lt (superposeFlowVal_O4_le_seven G φ o e) (by norm_num)
theorem superposeFlowVal_O5_le_seven (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO5 weightsO5 e ≤ 7 :=
  superposeFlowVal_fin3_le_of_bound (by simp) e
theorem superposeFlowVal_O5_lt_eight (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO5 weightsO5 e < (8 : ℕ) :=
  lt_of_le_of_lt (superposeFlowVal_O5_le_seven G φ o e) (by norm_num)

/-- Second orientation `O_2` with signs `(1, 1, 1)` and weights `(4, 2, 3)`. -/
noncomputable def orientationO2 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    Orientation G :=
  superposeOrientation G φ o signsO2 weightsO2 (superposeDartVal_O2_ne_zero G φ o hφ)
theorem orientationO2_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    (orientationO2 G φ o hφ : Set G.Dart) =
      {d : G.Dart | 0 < superposeDartVal G φ o signsO2 weightsO2 d} :=
  superposeOrientation_def G φ o signsO2 weightsO2 (superposeDartVal_O2_ne_zero G φ o hφ)
@[simp, grind =] theorem mem_orientationO2_iff (G : SimpleGraph V)
    (φ : G.edgeSet → Fin 3 → ZMod 2) (o : (i : Fin 3) → Orientation (coordSubgraph G φ i))
    (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    d ∈ orientationO2 G φ o hφ ↔ 0 < superposeDartVal G φ o signsO2 weightsO2 d :=
  mem_superposeOrientation_iff G φ o signsO2 weightsO2 (superposeDartVal_O2_ne_zero G φ o hφ) d

/-- Second flow valuation `f_2` with signs `(1, 1, 1)` and weights `(4, 2, 3)`. -/
noncomputable def flowValO2 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) : G.edgeSet → ℤ :=
  superposeFlowVal G φ o signsO2 weightsO2
theorem flowValO2_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) :
    flowValO2 G φ o = superposeFlowVal G φ o signsO2 weightsO2 := by rfl
@[simp, grind =] theorem flowValO2_apply (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    flowValO2 G φ o e = superposeFlowVal G φ o signsO2 weightsO2 e := by rfl
/-- `(O_2, f_2)` is an all-positive nowhere-zero `10`-flow on `G`. -/
theorem isAllPositiveKFlow_O2 [Finite V] {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2} {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    (ho : ∀ i, IsEulerianCoordOrientation G φ i (o i)) (hφ : ∀ e, φ e ≠ 0) :
    IsAllPositiveKFlow G 10 (orientationO2 G φ o hφ) (flowValO2 G φ o) :=
  isAllPositiveKFlow_superpose ho (superposeDartVal_O2_ne_zero G φ o hφ)
    (superposeFlowVal_O2_lt_ten G φ o)

/-- Third orientation `O_3` with signs `(1, 1, -1)` and weights `(4, 2, 3)`. -/
noncomputable def orientationO3 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    Orientation G :=
  superposeOrientation G φ o signsO3 weightsO3 (superposeDartVal_O3_ne_zero G φ o hφ)
theorem orientationO3_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    (orientationO3 G φ o hφ : Set G.Dart) =
      {d : G.Dart | 0 < superposeDartVal G φ o signsO3 weightsO3 d} :=
  superposeOrientation_def G φ o signsO3 weightsO3 (superposeDartVal_O3_ne_zero G φ o hφ)
@[simp, grind =] theorem mem_orientationO3_iff (G : SimpleGraph V)
    (φ : G.edgeSet → Fin 3 → ZMod 2) (o : (i : Fin 3) → Orientation (coordSubgraph G φ i))
    (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    d ∈ orientationO3 G φ o hφ ↔ 0 < superposeDartVal G φ o signsO3 weightsO3 d :=
  mem_superposeOrientation_iff G φ o signsO3 weightsO3 (superposeDartVal_O3_ne_zero G φ o hφ) d

/-- Third flow valuation `f_3` with signs `(1, 1, -1)` and weights `(4, 2, 3)`. -/
noncomputable def flowValO3 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) : G.edgeSet → ℤ :=
  superposeFlowVal G φ o signsO3 weightsO3
theorem flowValO3_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) :
    flowValO3 G φ o = superposeFlowVal G φ o signsO3 weightsO3 := by rfl
@[simp, grind =] theorem flowValO3_apply (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    flowValO3 G φ o e = superposeFlowVal G φ o signsO3 weightsO3 e := by rfl
/-- `(O_3, f_3)` is an all-positive nowhere-zero `10`-flow on `G`. -/
theorem isAllPositiveKFlow_O3 [Finite V] {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2} {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    (ho : ∀ i, IsEulerianCoordOrientation G φ i (o i)) (hφ : ∀ e, φ e ≠ 0) :
    IsAllPositiveKFlow G 10 (orientationO3 G φ o hφ) (flowValO3 G φ o) :=
  isAllPositiveKFlow_superpose ho (superposeDartVal_O3_ne_zero G φ o hφ)
    (superposeFlowVal_O3_lt_ten G φ o)

/-- Fourth orientation `O_4` with signs `(1, -1, 1)` and weights `(2, 1, 4)`. -/
noncomputable def orientationO4 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    Orientation G :=
  superposeOrientation G φ o signsO4 weightsO4 (superposeDartVal_O4_ne_zero G φ o hφ)
theorem orientationO4_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    (orientationO4 G φ o hφ : Set G.Dart) =
      {d : G.Dart | 0 < superposeDartVal G φ o signsO4 weightsO4 d} :=
  superposeOrientation_def G φ o signsO4 weightsO4 (superposeDartVal_O4_ne_zero G φ o hφ)
@[simp, grind =] theorem mem_orientationO4_iff (G : SimpleGraph V)
    (φ : G.edgeSet → Fin 3 → ZMod 2) (o : (i : Fin 3) → Orientation (coordSubgraph G φ i))
    (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    d ∈ orientationO4 G φ o hφ ↔ 0 < superposeDartVal G φ o signsO4 weightsO4 d :=
  mem_superposeOrientation_iff G φ o signsO4 weightsO4 (superposeDartVal_O4_ne_zero G φ o hφ) d

/-- Fourth flow valuation `f_4` with signs `(1, -1, 1)` and weights `(2, 1, 4)`. -/
noncomputable def flowValO4 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) : G.edgeSet → ℤ :=
  superposeFlowVal G φ o signsO4 weightsO4
theorem flowValO4_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) :
    flowValO4 G φ o = superposeFlowVal G φ o signsO4 weightsO4 := by rfl
@[simp, grind =] theorem flowValO4_apply (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    flowValO4 G φ o e = superposeFlowVal G φ o signsO4 weightsO4 e := by rfl
/-- `(O_4, f_4)` is an all-positive nowhere-zero `8`-flow on `G`. -/
theorem isAllPositiveKFlow_O4 [Finite V] {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2} {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    (ho : ∀ i, IsEulerianCoordOrientation G φ i (o i)) (hφ : ∀ e, φ e ≠ 0) :
    IsAllPositiveKFlow G 8 (orientationO4 G φ o hφ) (flowValO4 G φ o) :=
  isAllPositiveKFlow_superpose ho (superposeDartVal_O4_ne_zero G φ o hφ)
    (superposeFlowVal_O4_lt_eight G φ o)

/-- Fifth orientation `O_5` with signs `(1, -1, 1)` and weights `(2, 4, 1)`. -/
noncomputable def orientationO5 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    Orientation G :=
  superposeOrientation G φ o signsO5 weightsO5 (superposeDartVal_O5_ne_zero G φ o hφ)
theorem orientationO5_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    (orientationO5 G φ o hφ : Set G.Dart) =
      {d : G.Dart | 0 < superposeDartVal G φ o signsO5 weightsO5 d} :=
  superposeOrientation_def G φ o signsO5 weightsO5 (superposeDartVal_O5_ne_zero G φ o hφ)
@[simp, grind =] theorem mem_orientationO5_iff (G : SimpleGraph V)
    (φ : G.edgeSet → Fin 3 → ZMod 2) (o : (i : Fin 3) → Orientation (coordSubgraph G φ i))
    (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    d ∈ orientationO5 G φ o hφ ↔ 0 < superposeDartVal G φ o signsO5 weightsO5 d :=
  mem_superposeOrientation_iff G φ o signsO5 weightsO5 (superposeDartVal_O5_ne_zero G φ o hφ) d

/-- Fifth flow valuation `f_5` with signs `(1, -1, 1)` and weights `(2, 4, 1)`. -/
noncomputable def flowValO5 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) : G.edgeSet → ℤ :=
  superposeFlowVal G φ o signsO5 weightsO5
theorem flowValO5_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) :
    flowValO5 G φ o = superposeFlowVal G φ o signsO5 weightsO5 := by rfl
@[simp, grind =] theorem flowValO5_apply (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    flowValO5 G φ o e = superposeFlowVal G φ o signsO5 weightsO5 e := by rfl
/-- `(O_5, f_5)` is an all-positive nowhere-zero `8`-flow on `G`. -/
theorem isAllPositiveKFlow_O5 [Finite V] {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2} {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    (ho : ∀ i, IsEulerianCoordOrientation G φ i (o i)) (hφ : ∀ e, φ e ≠ 0) :
    IsAllPositiveKFlow G 8 (orientationO5 G φ o hφ) (flowValO5 G φ o) :=
  isAllPositiveKFlow_superpose ho (superposeDartVal_O5_ne_zero G φ o hφ)
    (superposeFlowVal_O5_lt_eight G φ o)

end RemainingOrientations

/-! ### 2. Table 2 (`\label{tab:remain}`) and `5`-Orientation Covering -/

section Table2AndCovering

variable {V : Type u}

private theorem flowVal_eq_one_of_eval {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    (ε w : Fin 3 → ℤ) {e : G.edgeSet} {k : Fin 3} (hk : φ e k ≠ 0)
    (heval : ∀ d : G.Dart, d.edge = e.1 → coordDartSign G φ o k d = 1 →
      superposeDartVal G φ o ε w d = 1 ∨ superposeDartVal G φ o ε w d = -1) :
    superposeFlowVal G φ o ε w e = 1 := by
  obtain ⟨d, hd, hdk⟩ := exists_dart_edge_eq_and_coordDartSign_eq_one (o := o) hk
  exact superposeFlowVal_eq_one_of_dartVal_eq_one_or_neg_one hd (heval d hd hdk)

private theorem sign_eq_zero_of_coord {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    {e : G.edgeSet} {i : Fin 3} {d : G.Dart} (hd : d.edge = e.1) (hz : φ e i = 0) :
    coordDartSign G φ o i d = 0 :=
  coordDartSign_eq_zero_of_eq_zero (by
    have heq : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e := Subtype.ext hd
    rwa [heq])

theorem table2_row2 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} {e : G.edgeSet}
    (h : φ e = ![0, 1, 0]) : flowValO4 G φ o e = 1 := by
  rw [flowValO4_apply]
  refine flowVal_eq_one_of_eval signsO4 weightsO4 (k := 1) (by rw [h]; decide) fun d hd hs1 ↦ ?_
  right
  rw [superposeDartVal_O4_eq, hs1, sign_eq_zero_of_coord hd (by rw [h]; rfl),
    sign_eq_zero_of_coord hd (by rw [h]; rfl)]
  norm_num

theorem table2_row3 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} {e : G.edgeSet}
    (h : φ e = ![0, 0, 1]) : flowValO5 G φ o e = 1 := by
  rw [flowValO5_apply]
  refine flowVal_eq_one_of_eval signsO5 weightsO5 (k := 2) (by rw [h]; decide) fun d hd hs2 ↦ ?_
  left
  rw [superposeDartVal_O5_eq, hs2, sign_eq_zero_of_coord hd (by rw [h]; rfl),
    sign_eq_zero_of_coord hd (by rw [h]; rfl)]
  norm_num

theorem table2_row4 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} {e : G.edgeSet}
    (h : φ e = ![1, 1, 0]) (ha : CoordsAgree G φ o 0 1 e) : flowValO4 G φ o e = 1 := by
  rw [flowValO4_apply]
  refine flowVal_eq_one_of_eval signsO4 weightsO4 (k := 1) (by rw [h]; decide) fun d hd hs1 ↦ ?_
  left
  have hs0 := (coordsAgree_iff G φ o 0 1 e).mp ha d hd
  rw [superposeDartVal_O4_eq, hs0, hs1, sign_eq_zero_of_coord hd (by rw [h]; rfl)]
  norm_num

theorem table2_row6 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} {e : G.edgeSet}
    (h : φ e = ![1, 0, 1]) (ha : CoordsAgree G φ o 0 2 e) : flowValO3 G φ o e = 1 := by
  rw [flowValO3_apply]
  refine flowVal_eq_one_of_eval signsO3 weightsO3 (k := 2) (by rw [h]; decide) fun d hd hs2 ↦ ?_
  left
  have hs0 := (coordsAgree_iff G φ o 0 2 e).mp ha d hd
  rw [superposeDartVal_O3_eq, hs0, hs2, sign_eq_zero_of_coord hd (by rw [h]; rfl)]
  norm_num

theorem table2_row7 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} {e : G.edgeSet}
    (h : φ e = ![1, 0, 1]) (ha : ¬ CoordsAgree G φ o 0 2 e) : flowValO2 G φ o e = 1 := by
  rw [flowValO2_apply]
  refine flowVal_eq_one_of_eval signsO2 weightsO2 (k := 2) (by rw [h]; decide) fun d hd hs2 ↦ ?_
  right
  have hs0 :=
    coordDartSign_eq_neg_of_not_coordsAgree hd (by rw [h]; decide) (by rw [h]; decide) ha
  rw [superposeDartVal_O2_eq, hs0, hs2, sign_eq_zero_of_coord hd (by rw [h]; rfl)]
  norm_num

theorem table2_row8 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} {e : G.edgeSet}
    (h : φ e = ![0, 1, 1]) (ha : CoordsAgree G φ o 1 2 e) : flowValO3 G φ o e = 1 := by
  rw [flowValO3_apply]
  refine flowVal_eq_one_of_eval signsO3 weightsO3 (k := 2) (by rw [h]; decide) fun d hd hs2 ↦ ?_
  right
  have hs1 := (coordsAgree_iff G φ o 1 2 e).mp ha d hd
  rw [superposeDartVal_O3_eq, hs1, hs2, sign_eq_zero_of_coord hd (by rw [h]; rfl)]
  norm_num

theorem table2_row9 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} {e : G.edgeSet}
    (h : φ e = ![0, 1, 1]) (ha : ¬ CoordsAgree G φ o 1 2 e) : flowValO2 G φ o e = 1 := by
  rw [flowValO2_apply]
  refine flowVal_eq_one_of_eval signsO2 weightsO2 (k := 2) (by rw [h]; decide) fun d hd hs2 ↦ ?_
  left
  have hs1 :=
    coordDartSign_eq_neg_of_not_coordsAgree hd (by rw [h]; decide) (by rw [h]; decide) ha
  rw [superposeDartVal_O2_eq, hs1, hs2, sign_eq_zero_of_coord hd (by rw [h]; rfl)]
  norm_num

theorem table2_row10 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} {e : G.edgeSet}
    (h : φ e = ![1, 1, 1]) (h02 : CoordsAgree G φ o 0 2 e) (h12 : CoordsAgree G φ o 1 2 e) :
    flowValO5 G φ o e = 1 := by
  rw [flowValO5_apply]
  refine flowVal_eq_one_of_eval signsO5 weightsO5 (k := 2) (by rw [h]; decide) fun d hd hs2 ↦ ?_
  right
  have hs0 := (coordsAgree_iff G φ o 0 2 e).mp h02 d hd
  have hs1 := (coordsAgree_iff G φ o 1 2 e).mp h12 d hd
  rw [superposeDartVal_O5_eq, hs0, hs1, hs2]
  norm_num

/-- Footnote 1 (`2 + 3 > 4`) orientation agreement and value `1` in `(O_2, f_2)` for Row 11. -/
theorem table2_row11_footnote1 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![1, 1, 1])
    (h02 : ¬ CoordsAgree G φ o 0 2 e) (h12 : CoordsAgree G φ o 1 2 e) :
    AgreesWithCoord G φ o (orientationO2 G φ o hφ) 1 e ∧ flowValO2 G φ o e = 1 := by
  have hk : φ e 1 ≠ 0 := by rw [h]; decide
  obtain ⟨d, hd, hd1⟩ := exists_dart_edge_eq_and_coordDartSign_eq_one (o := o) hk
  have hedge : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e := Subtype.ext hd
  have hφd : φ ⟨d.edge, d.edge_mem⟩ = ![1, 1, 1] := by rw [hedge, h]
  have hs12 : coordDartSign G φ o 1 d = coordDartSign G φ o 2 d :=
    (coordsAgree_iff G φ o 1 2 e).mp h12 d hd
  have hs02 : coordDartSign G φ o 0 d = -coordDartSign G φ o 2 d :=
    coordDartSign_eq_neg_of_not_coordsAgree hd (by rw [h]; decide) (by rw [h]; decide) h02
  have hs10 : coordDartSign G φ o 1 d = -coordDartSign G φ o 0 d := by rw [hs12, hs02, neg_neg]
  obtain ⟨hpos, hflow⟩ := footnote1_pos_of_coordDartSign_eq_one hφd hs12 hs10 hd1
  have hmem : d ∈ orientationO2 G φ o hφ := by
    rw [mem_orientationO2_iff, signsO2_def, weightsO2_def]
    exact hpos
  refine ⟨agreesWithCoord_of_dart_mem hd hd1 hmem, ?_⟩
  rw [flowValO2_apply, signsO2_def, weightsO2_def]
  rwa [hedge] at hflow

theorem table2_row11 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} {e : G.edgeSet}
    (h : φ e = ![1, 1, 1]) (h02 : ¬ CoordsAgree G φ o 0 2 e) (h12 : CoordsAgree G φ o 1 2 e) :
    flowValO2 G φ o e = 1 := by
  rw [flowValO2_apply]
  refine flowVal_eq_one_of_eval signsO2 weightsO2 (k := 1) (by rw [h]; decide) fun d hd hs1 ↦ ?_
  left
  have hs0 :=
    coordDartSign_eq_neg_of_not_coordsAgree hd (by rw [h]; decide) (by rw [h]; decide) h02
  have hs12 := (coordsAgree_iff G φ o 1 2 e).mp h12 d hd
  rw [superposeDartVal_O2_eq, hs0, ← hs12, hs1]
  norm_num

theorem table2_row12 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} {e : G.edgeSet}
    (h : φ e = ![1, 1, 1]) (h02 : CoordsAgree G φ o 0 2 e) (h12 : ¬ CoordsAgree G φ o 1 2 e) :
    flowValO3 G φ o e = 1 := by
  rw [flowValO3_apply]
  refine flowVal_eq_one_of_eval signsO3 weightsO3 (k := 2) (by rw [h]; decide) fun d hd hs2 ↦ ?_
  right
  have hs0 := (coordsAgree_iff G φ o 0 2 e).mp h02 d hd
  have hs1 :=
    coordDartSign_eq_neg_of_not_coordsAgree hd (by rw [h]; decide) (by rw [h]; decide) h12
  rw [superposeDartVal_O3_eq, hs0, hs1, hs2]
  norm_num

/-- **Complete Table 2 (`\label{tab:remain}`)**: every edge not receiving value `1` in
`(O_1, f_1)` falls into one of the `10` remaining rows and receives value `1` in
`(O_2, f_2)`..`(O_5, f_5)` (including Footnote 1's orientation alignment on Row 11). -/
theorem table2_complete {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (hnot1 : flowValO1 G φ o e ≠ 1) :
    let O₂ := orientationO2 G φ o hφ
    let f₂ := flowValO2 G φ o
    let f₃ := flowValO3 G φ o
    let f₄ := flowValO4 G φ o
    let f₅ := flowValO5 G φ o
    (φ e = ![0, 1, 0] ∧ f₄ e = 1) ∨
    (φ e = ![0, 0, 1] ∧ f₅ e = 1) ∨
    (φ e = ![1, 1, 0] ∧ CoordsAgree G φ o 0 1 e ∧ f₄ e = 1) ∨
    (φ e = ![1, 0, 1] ∧ CoordsAgree G φ o 0 2 e ∧ f₃ e = 1) ∨
    (φ e = ![1, 0, 1] ∧ ¬ CoordsAgree G φ o 0 2 e ∧ f₂ e = 1) ∨
    (φ e = ![0, 1, 1] ∧ CoordsAgree G φ o 1 2 e ∧ f₃ e = 1) ∨
    (φ e = ![0, 1, 1] ∧ ¬ CoordsAgree G φ o 1 2 e ∧ f₂ e = 1) ∨
    (φ e = ![1, 1, 1] ∧ CoordsAgree G φ o 0 2 e ∧ CoordsAgree G φ o 1 2 e ∧ f₅ e = 1) ∨
    (φ e = ![1, 1, 1] ∧ ¬ CoordsAgree G φ o 0 2 e ∧ CoordsAgree G φ o 1 2 e ∧
      AgreesWithCoord G φ o O₂ 1 e ∧ f₂ e = 1) ∨
    (φ e = ![1, 1, 1] ∧ CoordsAgree G φ o 0 2 e ∧ ¬ CoordsAgree G φ o 1 2 e ∧ f₃ e = 1) := by
  rcases table1_exhaustion G φ o e (hφ e) with
    h | h | h | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ |
    ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩
  · exact absurd (table1_row1 (o := o) hφ h).2 hnot1
  · exact Or.inl ⟨h, table2_row2 h⟩
  · exact Or.inr (Or.inl ⟨h, table2_row3 h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, ha, table2_row4 h ha⟩))
  · exact absurd (table1_row5 (o := o) hφ h ha).2 hnot1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ha, table2_row6 h ha⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ha, table2_row7 h ha⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ha, table2_row8 h ha⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ha, table2_row9 h ha⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h, h02, h12, table2_row10 h h02 h12⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h, h02, h12, table2_row11_footnote1 hφ h h02 h12⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨h, h02, h12, table2_row12 h h02 h12⟩))))))))
  · exact absurd (table1_row13 (o := o) hφ h h02 h12).2 hnot1

/-- Flow bounds `![8, 10, 10, 8, 8]` for `(O_1, f_1)`..`(O_5, f_5)`. -/
def fiveFlowCaps : Fin 5 → ℕ := ![8, 10, 10, 8, 8]
theorem fiveFlowCaps_def : fiveFlowCaps = ![8, 10, 10, 8, 8] := by rfl
@[simp, grind =] theorem fiveFlowCaps_apply (j : Fin 5) :
    fiveFlowCaps j = (![8, 10, 10, 8, 8] : Fin 5 → ℕ) j := by rfl

/-- The five superposed orientations `(O_1, O_2, O_3, O_4, O_5)` of `G`. -/
noncomputable def fiveOrientations (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    Fin 5 → Orientation G :=
  ![orientationO1 G φ o hφ, orientationO2 G φ o hφ, orientationO3 G φ o hφ,
    orientationO4 G φ o hφ, orientationO5 G φ o hφ]
theorem fiveOrientations_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    fiveOrientations G φ o hφ =
      ![orientationO1 G φ o hφ, orientationO2 G φ o hφ, orientationO3 G φ o hφ,
        orientationO4 G φ o hφ, orientationO5 G φ o hφ] := by rfl
@[simp, grind =] theorem fiveOrientations_apply (G : SimpleGraph V)
    (φ : G.edgeSet → Fin 3 → ZMod 2) (o : (i : Fin 3) → Orientation (coordSubgraph G φ i))
    (hφ : ∀ e, φ e ≠ 0) (j : Fin 5) :
    fiveOrientations G φ o hφ j =
      (![orientationO1 G φ o hφ, orientationO2 G φ o hφ, orientationO3 G φ o hφ,
        orientationO4 G φ o hφ, orientationO5 G φ o hφ] : Fin 5 → Orientation G) j := by rfl

/-- The five superposed flow valuations `(f_1, f_2, f_3, f_4, f_5)` on `G.edgeSet`. -/
noncomputable def fiveFlowVals (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) : Fin 5 → G.edgeSet → ℤ :=
  ![flowValO1 G φ o, flowValO2 G φ o, flowValO3 G φ o, flowValO4 G φ o, flowValO5 G φ o]
theorem fiveFlowVals_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) :
    fiveFlowVals G φ o =
      ![flowValO1 G φ o, flowValO2 G φ o, flowValO3 G φ o,
        flowValO4 G φ o, flowValO5 G φ o] := by rfl
@[simp, grind =] theorem fiveFlowVals_apply (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (j : Fin 5) :
    fiveFlowVals G φ o j =
      (![flowValO1 G φ o, flowValO2 G φ o, flowValO3 G φ o, flowValO4 G φ o,
        flowValO5 G φ o] : Fin 5 → G.edgeSet → ℤ) j := by rfl

/-- Every edge with `φ e ≠ 0` receives flow value `1` in at least one of
`(O_1, f_1)`..`(O_5, f_5)`. -/
theorem forall_exists_fiveFlowVals_eq_one (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    ∀ e : G.edgeSet, ∃ j : Fin 5, fiveFlowVals G φ o j e = 1 := by
  intro e
  rcases table1_exhaustion G φ o e (hφ e) with
    h | h | h | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ |
    ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩
  · exact ⟨0, by simpa using (table1_row1 (o := o) hφ h).2⟩
  · exact ⟨3, by simpa using table2_row2 (o := o) h⟩
  · exact ⟨4, by simpa using table2_row3 (o := o) h⟩
  · exact ⟨3, by simpa using table2_row4 (o := o) h ha⟩
  · exact ⟨0, by simpa using (table1_row5 (o := o) hφ h ha).2⟩
  · exact ⟨2, by simpa using table2_row6 (o := o) h ha⟩
  · exact ⟨1, by simpa using table2_row7 (o := o) h ha⟩
  · exact ⟨2, by simpa using table2_row8 (o := o) h ha⟩
  · exact ⟨1, by simpa using table2_row9 (o := o) h ha⟩
  · exact ⟨4, by simpa using table2_row10 (o := o) h h02 h12⟩
  · exact ⟨1, by simpa using table2_row11 (o := o) h h02 h12⟩
  · exact ⟨2, by simpa using table2_row12 (o := o) h h02 h12⟩
  · exact ⟨0, by simpa using (table1_row13 (o := o) hφ h h02 h12).2⟩

/-- The five superposed orientations `(O_1, ..., O_5)` form a Frank family on any finite
`3`-edge-connected simple graph. -/
theorem isFrankFamily_fiveOrientations [Finite V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 3) {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    (ho : ∀ i, IsEulerianCoordOrientation G φ i (o i)) (hφ : ∀ e, φ e ≠ 0) :
    IsFrankFamily G (fiveOrientations G φ o hφ) := by
  refine isFrankFamily_of_forall_exists_isAllPositiveKFlow_eq_one (by decide : 1 ≤ 5) hG
    (fiveOrientations G φ o hφ) fiveFlowCaps (fiveFlowVals G φ o) (fun j ↦ ?_)
    (forall_exists_fiveFlowVals_eq_one G φ o hφ)
  fin_cases j
  · exact isAllPositiveKFlow_O1 ho hφ
  · exact isAllPositiveKFlow_O2 ho hφ
  · exact isAllPositiveKFlow_O3 ho hφ
  · exact isAllPositiveKFlow_O4 ho hφ
  · exact isAllPositiveKFlow_O5 ho hφ

end Table2AndCovering

/-! ### 3. Main Theorem (`\label{fotetel}`) and Remark 3.2 -/

section MainTheorem

variable {V : Type u}

/-- **Remark 3.2 (stronger value-`1` flow covering)**: every finite `3`-edge-connected simple
graph admits five all-positive nowhere-zero `k_j`-flows `(O_j, f_j)` with capacities
`(8, 10, 10, 8, 8)` forming a Frank family and covering every edge with value `1`. -/
theorem exists_five_allPositiveKFlows_covering_one [Finite V] (G : SimpleGraph V)
    (hG : G.IsEdgeConnected 3) :
    ∃ (O : Fin 5 → Orientation G) (f : Fin 5 → G.edgeSet → ℤ),
      (∀ j, IsAllPositiveKFlow G (![8, 10, 10, 8, 8] j) (O j) (f j)) ∧
      IsFrankFamily G O ∧ ∀ e, ∃ j, f j e = 1 := by
  have h2 : G.IsEdgeConnected 2 := fun u v ↦ (hG u v).anti (by norm_num)
  obtain ⟨_, φ, hφ⟩ := exists_isNowhereZeroGroupFlow_fin_three_zmod2_of_isEdgeConnected_two G h2
  have hφ_nz : ∀ e, φ e ≠ 0 :=
    ((isNowhereZeroGroupFlow_iff_isGroupFlow_and_ne_zero G (Fin 3 → ZMod 2) _ φ).mp hφ).2
  obtain ⟨o, ho⟩ := exists_eulerian_coordOrientations hφ
  refine ⟨fiveOrientations G φ o hφ_nz, fiveFlowVals G φ o, fun j ↦ ?_,
    isFrankFamily_fiveOrientations hG ho hφ_nz, forall_exists_fiveFlowVals_eq_one G φ o hφ_nz⟩
  fin_cases j
  · exact isAllPositiveKFlow_O1 ho hφ_nz
  · exact isAllPositiveKFlow_O2 ho hφ_nz
  · exact isAllPositiveKFlow_O3 ho hφ_nz
  · exact isAllPositiveKFlow_O4 ho hφ_nz
  · exact isAllPositiveKFlow_O5 ho hφ_nz

/-- **Theorem 1.3 (`\label{fotetel}`)**: for every finite `3`-edge-connected simple graph `G`,
the Frank number satisfies `frankNumber G ≤ 5`. -/
theorem frankNumber_le_five [Finite V] (G : SimpleGraph V) (hG : G.IsEdgeConnected 3) :
    frankNumber G ≤ 5 := by
  obtain ⟨O, _, _, hfrank, _⟩ := exists_five_allPositiveKFlows_covering_one G hG
  exact HasFrankFamily.frankNumber_le ((hasFrankFamily_iff G 5).mpr ⟨O, hfrank⟩)

/-- Every finite `3`-edge-connected simple graph admits a partition of `G.edgeSet` into `5`
pairwise disjoint sets `X : Fin 5 → Set (Sym2 V)` and `5` strongly connected orientations
`O : Fin 5 → Orientation G` such that every `e ∈ X j` is deletable in `O j` (in particular,
`(G.deleteEdges {e}).IsEdgeConnected 2`). -/
theorem exists_partition_five_isDeletable [Finite V] (G : SimpleGraph V)
    (hG : G.IsEdgeConnected 3) :
    ∃ (O : Fin 5 → Orientation G) (X : Fin 5 → Set (Sym2 V)),
      (∀ j, IsStronglyConnectedOrientation G (O j)) ∧
      (Pairwise fun i j ↦ Disjoint (X i) (X j)) ∧ (⋃ j, X j) = G.edgeSet ∧
      ∀ j, ∀ e ∈ X j, IsDeletable G (O j) e ∧ (G.deleteEdges {e}).IsEdgeConnected 2 := by
  classical
  obtain ⟨O, f, hf, hfrank, hcov⟩ := exists_five_allPositiveKFlows_covering_one G hG
  let X : Fin 5 → Set (Sym2 V) := fun j ↦
    {e : Sym2 V | ∃ he : e ∈ G.edgeSet, (hcov ⟨e, he⟩).choose = j}
  refine ⟨O, X, ((isFrankFamily_iff G O).mp hfrank).2.1, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro e ⟨he1, rfl⟩ ⟨he2, rfl⟩
    exact hij rfl
  · ext e
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, X]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨(hcov ⟨e, he⟩).choose, he, rfl⟩⟩
  · rintro j e ⟨he, rfl⟩
    have hdel : IsDeletable G (O (hcov ⟨e, he⟩).choose) e :=
      (hf _).isDeletable_of_eq_one hG (hcov ⟨e, he⟩).choose_spec
    exact ⟨hdel, isEdgeConnected_two_of_isStronglyConnectedOrientation
      ((isDeletable_iff G _ e).mp hdel)⟩

end MainTheorem

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness outside Theorem 2.2: the Petersen graph is `3`-edge-connected, has no
nowhere-zero `4`-flow, and satisfies `2 ≤ frankNumber petersenGraph ≤ 5`. -/
theorem petersenGraph_frankNumber_bounds :
    SimpleGraph.petersenGraph.edgeConnectivity = 3 ∧
      2 ≤ frankNumber SimpleGraph.petersenGraph ∧
      frankNumber SimpleGraph.petersenGraph ≤ 5 ∧
      ¬ ∃ (O : Orientation SimpleGraph.petersenGraph)
          (v : SimpleGraph.petersenGraph.edgeSet → ℤ),
        IsNowhereZeroKFlow SimpleGraph.petersenGraph 4 O v := by
  have heq := SimpleGraph.edgeConnectivity_petersenGraph
  obtain ⟨h3, -, h2⟩ := two_le_frankNumber_of_edgeConnectivity_eq_three heq
  have h5 : frankNumber SimpleGraph.petersenGraph ≤ 5 :=
    frankNumber_le_five SimpleGraph.petersenGraph h3
  have hnot4 : ¬ ∃ (O : Orientation SimpleGraph.petersenGraph)
      (v : SimpleGraph.petersenGraph.edgeSet → ℤ),
      IsNowhereZeroKFlow SimpleGraph.petersenGraph 4 O v := by
    rw [exists_isNowhereZeroKFlow_iff SimpleGraph.petersenGraph 4]
    exact SimpleGraph.not_exists_isIntKFlow_four_petersenGraph
  exact ⟨heq, h2, h5, hnot4⟩

/-- Concrete witness on `K_4`: `κ'(K_4) = 3` and `frankNumber K_4 = 2 ≤ 5`. -/
theorem completeGraph_four_summary :
    (⊤ : SimpleGraph (Fin 4)).edgeConnectivity = 3 ∧
      frankNumber (⊤ : SimpleGraph (Fin 4)) = 2 ∧
      frankNumber (⊤ : SimpleGraph (Fin 4)) ≤ 5 := by
  have heq := two_le_frankNumber_completeGraph_four.1
  have h2 : frankNumber (⊤ : SimpleGraph (Fin 4)) = 2 := frankNumber_completeGraph_four
  exact ⟨heq, h2, by rw [h2]; norm_num⟩

/-- Combined non-vacuity summary across `K_5`, `C_4`, `K_4`, and the Petersen graph. -/
theorem concrete_frankNumber_witnesses :
    frankNumber (⊤ : SimpleGraph (Fin 5)) = 1 ∧
      frankNumber (SimpleGraph.cycleGraph 4) = ⊤ ∧
      frankNumber (⊤ : SimpleGraph (Fin 4)) = 2 ∧
      2 ≤ frankNumber SimpleGraph.petersenGraph ∧
      frankNumber SimpleGraph.petersenGraph ≤ 5 :=
  ⟨frankNumber_completeGraph_five, frankNumber_cycleGraph_four,
    completeGraph_four_summary.2.1, petersenGraph_frankNumber_bounds.2.1,
    petersenGraph_frankNumber_bounds.2.2.1⟩

end Witnesses

end Papers.arxiv_2305_19050
