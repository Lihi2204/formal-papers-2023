module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Rotenberg, Wasim Huleihel, Ofer
   Shayevitz, "Planted Bipartite Graph Detection", arXiv:2302.03658,
   https://arxiv.org/abs/2302.03658, DOI: https://doi.org/10.1109/tit.2024.3382228. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03658.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Detection Criterion, Union Graph Model, and Edge-Indicator Independence

This module complements `Papers.arxiv_2302_03658.Defs` (`arXiv:2302.03658`, all declarations
inside `namespace Papers.arxiv_2302_03658`) with:

1. **Strong detection and impossibility**: `AchievesStrongDetection`, `AchievesStrongDetectionDet`,
   `StrongDetectionImpossible`, and the impossibility transfer
   `strongDetectionImpossible_of_eventually_half_lt_optimalTestRisk`.
2. **Planted biclique bipartiteness and union representation**:
   `plantedBipartiteGraph_isBipartiteWith`, `plantedBipartiteGraph_isBipartite`,
   `plantedBipartiteMaskProb`, and the independent-union equivalence
   `fixedPlantedBipartiteMeasure_eq_map_sup` showing that sampling from
   `fixedPlantedBipartiteMeasure V R L p q` coincides with taking the edge union `G₁ ⊔ G₂` of an
   independent Erdős–Rényi base graph `G₁ ~ G(V, q)` and a masked planted biclique
   `G₂ ~ K_{R,L}^{p'}` with `p' = (p - q) / (1 - q)`.
3. **Edge-indicator independence**: `edgeIndicator`,
   `iIndepFun_edgeIndicator_inhomogeneousRandomMeasure`,
   `integral_edgeIndicator_inhomogeneousRandomMeasure`, and
   `iIndepFun_edgeIndicator_binomialRandomMeasure` for multiplicative Chernoff bounds on scan,
   count, and degree statistics.

## Main declarations

- `AchievesStrongDetection`, `AchievesStrongDetectionDet`,
  `AchievesStrongDetectionDet.achievesStrongDetection`, `StrongDetectionImpossible`,
  `StrongDetectionImpossible.not_achievesStrongDetection`,
  `strongDetectionImpossible_of_eventually_half_lt_optimalTestRisk`.
- `plantedBipartiteGraph_isBipartiteWith`, `plantedBipartiteGraph_isBipartite`,
  `plantedBipartiteMaskProb`, `plantedBipartiteMaskProb_def`, `plantedBipartiteMaskProb_of_mem`,
  `plantedBipartiteMaskProb_of_notMem`, `fixedPlantedBipartiteMeasure_eq_map_sup`,
  `fixedPlantedBipartiteMeasure_eq_map_sup_div`.
- `edgeIndicator`, `edgeIndicator_def`, `edgeIndicator_mem_Icc`, `measurable_edgeIndicator`,
  `integral_edgeIndicator_inhomogeneousRandomMeasure`,
  `iIndepFun_edgeIndicator_inhomogeneousRandomMeasure`,
  `iIndepFun_edgeIndicator_binomialRandomMeasure`.

## Source correspondence

`main.tex`:
- Section 2, independent union construction $\tilde{\s{G}} \cup \s{K}^{p'}_{\calR,\calL}$
  (lines 320): `plantedBipartiteMaskProb`, `fixedPlantedBipartiteMeasure_eq_map_sup`,
  `fixedPlantedBipartiteMeasure_eq_map_sup_div`.
- Section 2, Definition 2 (lines 329–331): `AchievesStrongDetection`, `AchievesStrongDetectionDet`,
  `StrongDetectionImpossible`, `StrongDetectionImpossible.not_achievesStrongDetection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_03658

open scoped Finset BigOperators
open SimpleGraph MeasureTheory ProbabilityTheory

/-! ### 1. Strong Detection and Impossibility -/

section StrongDetection

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A sequence of randomized tests `ψ n : Ω n → [0, 1]` achieves strong detection between `μ n`
and `ν n` if every `ψ n ω ∈ [0, 1]` and its `Type I + Type II` risk tends to `0` as `n → ∞`. -/
def AchievesStrongDetection (μ ν : ∀ n, Measure (Ω n)) (ψ : ∀ n, Ω n → ℝ) : Prop :=
  (∀ n ω, ψ n ω ∈ Set.Icc (0 : ℝ) 1) ∧
    Filter.Tendsto (fun n ↦ randTestRisk (μ n) (ν n) (ψ n)) Filter.atTop (nhds 0)

/-- Definitional expansion of `AchievesStrongDetection`. -/
theorem achievesStrongDetection_def (μ ν : ∀ n, Measure (Ω n)) (ψ : ∀ n, Ω n → ℝ) :
    AchievesStrongDetection μ ν ψ =
      ((∀ n ω, ψ n ω ∈ Set.Icc (0 : ℝ) 1) ∧
        Filter.Tendsto (fun n ↦ randTestRisk (μ n) (ν n) (ψ n)) Filter.atTop (nhds 0)) := by
  rfl

/-- Equivalence characterization of `AchievesStrongDetection`. -/
@[simp, grind =]
theorem achievesStrongDetection_iff {μ ν : ∀ n, Measure (Ω n)} {ψ : ∀ n, Ω n → ℝ} :
    AchievesStrongDetection μ ν ψ ↔
      (∀ n ω, ψ n ω ∈ Set.Icc (0 : ℝ) 1) ∧
        Filter.Tendsto (fun n ↦ randTestRisk (μ n) (ν n) (ψ n)) Filter.atTop (nhds 0) := by
  exact Iff.rfl

/-- A sequence of deterministic tests `φ n : Ω n → Bool` achieves strong detection between `μ n`
and `ν n` if its `Type I + Type II` risk tends to `0` as `n → ∞`. -/
def AchievesStrongDetectionDet (μ ν : ∀ n, Measure (Ω n)) (φ : ∀ n, Ω n → Bool) : Prop :=
  Filter.Tendsto (fun n ↦ testRisk (μ n) (ν n) (φ n)) Filter.atTop (nhds 0)

/-- Definitional expansion of `AchievesStrongDetectionDet`. -/
theorem achievesStrongDetectionDet_def (μ ν : ∀ n, Measure (Ω n)) (φ : ∀ n, Ω n → Bool) :
    AchievesStrongDetectionDet μ ν φ =
      Filter.Tendsto (fun n ↦ testRisk (μ n) (ν n) (φ n)) Filter.atTop (nhds 0) := by
  rfl

/-- Equivalence characterization of `AchievesStrongDetectionDet`. -/
@[simp, grind =]
theorem achievesStrongDetectionDet_iff {μ ν : ∀ n, Measure (Ω n)} {φ : ∀ n, Ω n → Bool} :
    AchievesStrongDetectionDet μ ν φ ↔
      Filter.Tendsto (fun n ↦ testRisk (μ n) (ν n) (φ n)) Filter.atTop (nhds 0) := by
  exact Iff.rfl

private lemma randTestRisk_ite_eq_testRisk {α : Type*} [MeasurableSpace α]
    [Finite α] [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (φ : α → Bool) :
    randTestRisk μ ν (fun ω ↦ if φ ω = true then 1 else 0) = testRisk μ ν φ := by
  classical
  cases nonempty_fintype α
  rw [randTestRisk_def, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite, testRisk_eq_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  cases h : φ ω <;> simp [smul_eq_mul]

/-- Any deterministic strong detector yields a randomized strong detector with identical risk. -/
theorem AchievesStrongDetectionDet.achievesStrongDetection [∀ n, Finite (Ω n)]
    [∀ n, MeasurableSingletonClass (Ω n)] {μ ν : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (μ n)] [∀ n, IsFiniteMeasure (ν n)]
    {φ : ∀ n, Ω n → Bool} (h : AchievesStrongDetectionDet μ ν φ) :
    AchievesStrongDetection μ ν (fun n ω ↦ if φ n ω = true then 1 else 0) := by
  refine ⟨fun n ω ↦ ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [achievesStrongDetectionDet_iff] at h
    simpa only [randTestRisk_ite_eq_testRisk] using h

/-- Strong detection is impossible between `μ` and `ν` if for every sequence of randomized tests
`ψ n : Ω n → [0, 1]`, `0 < liminf_{n → ∞} R_n(ψ_n)`. -/
def StrongDetectionImpossible (μ ν : ∀ n, Measure (Ω n)) : Prop :=
  ∀ ψ : ∀ n, Ω n → ℝ, (∀ n ω, ψ n ω ∈ Set.Icc (0 : ℝ) 1) →
    0 < Filter.liminf (fun n ↦ randTestRisk (μ n) (ν n) (ψ n)) Filter.atTop

/-- Definitional expansion of `StrongDetectionImpossible`. -/
theorem strongDetectionImpossible_def (μ ν : ∀ n, Measure (Ω n)) :
    StrongDetectionImpossible μ ν =
      (∀ ψ : ∀ n, Ω n → ℝ, (∀ n ω, ψ n ω ∈ Set.Icc (0 : ℝ) 1) →
        0 < Filter.liminf (fun n ↦ randTestRisk (μ n) (ν n) (ψ n)) Filter.atTop) := by
  rfl

/-- Equivalence characterization of `StrongDetectionImpossible`. -/
@[simp, grind =]
theorem strongDetectionImpossible_iff {μ ν : ∀ n, Measure (Ω n)} :
    StrongDetectionImpossible μ ν ↔
      ∀ ψ : ∀ n, Ω n → ℝ, (∀ n ω, ψ n ω ∈ Set.Icc (0 : ℝ) 1) →
        0 < Filter.liminf (fun n ↦ randTestRisk (μ n) (ν n) (ψ n)) Filter.atTop := by
  exact Iff.rfl

private lemma randTestRisk_le_two [∀ n, Finite (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    {μ ν : ∀ n, Measure (Ω n)} (hμ : ∀ᶠ n in Filter.atTop, IsProbabilityMeasure (μ n))
    (hν : ∀ᶠ n in Filter.atTop, IsProbabilityMeasure (ν n))
    {ψ : ∀ n, Ω n → ℝ} (hψ : ∀ n ω, ψ n ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ n in Filter.atTop, randTestRisk (μ n) (ν n) (ψ n) ≤ 2 := by
  filter_upwards [hμ, hν] with n _ _
  cases nonempty_fintype (Ω n)
  rw [randTestRisk_def]
  have h1 : ∫ ω, ψ n ω ∂(μ n) ≤ ∫ _, (1 : ℝ) ∂(μ n) :=
    integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ (hψ n ω).2
  have h2 : ∫ ω, (1 - ψ n ω) ∂(ν n) ≤ ∫ _, (1 : ℝ) ∂(ν n) :=
    integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ by linarith [(hψ n ω).1]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
    ENNReal.toReal_one] at h1 h2
  linarith

/-- If strong detection is impossible, no randomized test achieves strong detection. -/
theorem StrongDetectionImpossible.not_achievesStrongDetection
    {μ ν : ∀ n, Measure (Ω n)}
    (hImp : StrongDetectionImpossible μ ν) {ψ : ∀ n, Ω n → ℝ} :
    ¬ AchievesStrongDetection μ ν ψ := by
  rintro ⟨hψ01, hTend⟩
  have hlim : Filter.liminf (fun n ↦ randTestRisk (μ n) (ν n) (ψ n)) Filter.atTop = 0 :=
    hTend.liminf_eq
  have hpos := hImp ψ hψ01
  linarith

/-- Eventual strict half-risk lower bound `1 / 2 < optimalTestRisk (μ n) (ν n)` implies
impossibility of strong detection. -/
theorem strongDetectionImpossible_of_eventually_half_lt_optimalTestRisk
    [∀ n, Finite (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    {μ ν : ∀ n, Measure (Ω n)} (hμ : ∀ᶠ n in Filter.atTop, IsProbabilityMeasure (μ n))
    (hν : ∀ᶠ n in Filter.atTop, IsProbabilityMeasure (ν n))
    (hHalf : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < optimalTestRisk (μ n) (ν n)) :
    StrongDetectionImpossible μ ν := by
  intro ψ hψ01
  have hLe2 := randTestRisk_le_two hμ hν hψ01
  have hCobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n ↦ randTestRisk (μ n) (ν n) (ψ n)) :=
    Filter.IsCoboundedUnder.of_frequently_le (a := 2) hLe2.frequently
  have hEvGe : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) ≤ randTestRisk (μ n) (ν n) (ψ n) := by
    filter_upwards [hμ, hν, hHalf] with n _ _ hn
    exact hn.le.trans (optimalTestRisk_le_randTestRisk (μ n) (ν n) (hψ01 n))
  have hLim : (1 / 2 : ℝ) ≤ Filter.liminf (fun n ↦ randTestRisk (μ n) (ν n) (ψ n)) Filter.atTop :=
    Filter.le_liminf_of_le hCobdd hEvGe
  linarith

end StrongDetection

/-! ### 2. Planted Biclique Bipartiteness and Union Model Equivalence -/

section UnionModel

variable {V : Type*}

/-- When `R` and `L` are disjoint, `plantedBipartiteGraph R L` is bipartite with vertex parts
`(R : Set V)` and `(L : Set V)`. -/
theorem plantedBipartiteGraph_isBipartiteWith {R L : Finset V} (hDisj : Disjoint R L) :
    (plantedBipartiteGraph R L).IsBipartiteWith (R : Set V) (L : Set V) where
  disjoint := Finset.disjoint_coe.mpr hDisj
  mem_of_adj {u v} huv := by
    rw [plantedBipartiteGraph_adj] at huv
    exact huv.2

/-- When `R` and `L` are disjoint, `plantedBipartiteGraph R L` is a bipartite simple graph. -/
theorem plantedBipartiteGraph_isBipartite {R L : Finset V} (hDisj : Disjoint R L) :
    (plantedBipartiteGraph R L).IsBipartite :=
  isBipartite_iff_exists_isBipartiteWith.mpr ⟨_, _, plantedBipartiteGraph_isBipartiteWith hDisj⟩

/-- Edge-probability mask assigning `p'` on edges of `plantedBipartiteGraph R L` and `0` elsewhere.
-/
noncomputable def plantedBipartiteMaskProb (R L : Finset V) (p' : unitInterval)
    (e : Sym2 V) : unitInterval :=
  let _ := Classical.propDecidable (e ∈ (plantedBipartiteGraph R L).edgeSet)
  if e ∈ (plantedBipartiteGraph R L).edgeSet then p' else 0

/-- Definitional expansion of `plantedBipartiteMaskProb`. -/
theorem plantedBipartiteMaskProb_def (R L : Finset V) (p' : unitInterval) (e : Sym2 V)
    [Decidable (e ∈ (plantedBipartiteGraph R L).edgeSet)] :
    plantedBipartiteMaskProb R L p' e =
      if e ∈ (plantedBipartiteGraph R L).edgeSet then p' else 0 := by
  classical
  unfold plantedBipartiteMaskProb
  by_cases he : e ∈ (plantedBipartiteGraph R L).edgeSet <;> simp [he]

/-- Inside `plantedBipartiteGraph R L`, `plantedBipartiteMaskProb` equals `p'`. -/
@[simp]
theorem plantedBipartiteMaskProb_of_mem (R L : Finset V) (p' : unitInterval) {e : Sym2 V}
    (he : e ∈ (plantedBipartiteGraph R L).edgeSet) :
    plantedBipartiteMaskProb R L p' e = p' := by
  classical
  simp [plantedBipartiteMaskProb_def, he]

/-- Outside `plantedBipartiteGraph R L`, `plantedBipartiteMaskProb` equals `0`. -/
@[simp]
theorem plantedBipartiteMaskProb_of_notMem (R L : Finset V) (p' : unitInterval) {e : Sym2 V}
    (he : e ∉ (plantedBipartiteGraph R L).edgeSet) :
    plantedBipartiteMaskProb R L p' e = 0 := by
  classical
  simp [plantedBipartiteMaskProb_def, he]

private lemma union_edge_weight_prod [Fintype V] [DecidableEq V]
    (q r : Sym2 V → unitInterval) (p : Sym2 V → unitInterval)
    (hp : ∀ e, (p e : ℝ) = (r e : ℝ) + (q e : ℝ) * (1 - (r e : ℝ)))
    (H : SimpleGraph V) :
    (∑ G₁ : SimpleGraph V, ∑ G₂ : SimpleGraph V,
      @ite ℝ (G₁ ⊔ G₂ = H) (Classical.propDecidable _)
        (inhomogeneousWeight q G₁ * inhomogeneousWeight r G₂) 0) =
      inhomogeneousWeight p H := by
  classical
  have hSplit : ∀ G₁ G₂ : SimpleGraph V,
      (if G₁ ⊔ G₂ = H then inhomogeneousWeight q G₁ * inhomogeneousWeight r G₂ else 0) =
      ∏ e ∈ nonDiagSym2Finset V,
        (if e ∈ H.edgeSet then
          if e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet then
            (if e ∈ G₁.edgeSet then (q e : ℝ) else 1 - (q e : ℝ)) *
            (if e ∈ G₂.edgeSet then (r e : ℝ) else 1 - (r e : ℝ))
          else 0
        else
          if e ∉ G₁.edgeSet ∧ e ∉ G₂.edgeSet then
            (1 - (q e : ℝ)) * (1 - (r e : ℝ))
          else 0) := by
    intro G₁ G₂
    by_cases hEq : G₁ ⊔ G₂ = H
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hEq h), inhomogeneousWeight_def,
        inhomogeneousWeight_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have he_sup : e ∈ H.edgeSet ↔ e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet := by
        rw [← hEq, edgeSet_sup, Set.mem_union]
      by_cases hH : e ∈ H.edgeSet
      · simp [hH, he_sup.mp hH]
      · have hnot : e ∉ G₁.edgeSet ∧ e ∉ G₂.edgeSet := by
          simpa [he_sup] using hH
        simp [hH, hnot.1, hnot.2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hEq)]
      have hEx : ∃ e ∈ nonDiagSym2Finset V,
          (e ∈ H.edgeSet ∧ ¬ (e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet)) ∨
          (e ∉ H.edgeSet ∧ (e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet)) := by
        by_contra hAll
        push Not at hAll
        apply hEq
        ext u v
        by_cases huv : u = v
        · subst huv; simp
        · have hnd : s(u, v) ∈ nonDiagSym2Finset V :=
            mem_nonDiagSym2Finset_iff.mpr (by simpa using huv)
          have hSpec := hAll s(u, v) hnd
          simp only [← mem_edgeSet, edgeSet_sup, Set.mem_union]
          by_cases hH : s(u, v) ∈ H.edgeSet
          · have hor := hSpec.1 hH
            exact iff_of_true hor hH
          · have hand := hSpec.2 hH
            exact iff_of_false (fun h ↦ h.elim hand.1 hand.2) hH
      rcases hEx with ⟨e, he, ⟨hH, hnot⟩ | ⟨hH, hor⟩⟩
      · exact (Finset.prod_eq_zero he (by simp [hH, hnot])).symm
      · have hnot : ¬ (e ∉ G₁.edgeSet ∧ e ∉ G₂.edgeSet) := by tauto
        exact (Finset.prod_eq_zero he (by simp [hH, hnot])).symm
  have hSplit' : ∀ G₁ G₂ : SimpleGraph V,
      @ite ℝ (G₁ ⊔ G₂ = H) (Classical.propDecidable _)
        (inhomogeneousWeight q G₁ * inhomogeneousWeight r G₂) 0 =
      ∏ e ∈ nonDiagSym2Finset V,
        (if e ∈ H.edgeSet then
          if e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet then
            (if e ∈ G₁.edgeSet then (q e : ℝ) else 1 - (q e : ℝ)) *
            (if e ∈ G₂.edgeSet then (r e : ℝ) else 1 - (r e : ℝ))
          else 0
        else
          if e ∉ G₁.edgeSet ∧ e ∉ G₂.edgeSet then
            (1 - (q e : ℝ)) * (1 - (r e : ℝ))
          else 0) := by
    intro G₁ G₂
    convert hSplit G₁ G₂
  simp_rw [hSplit']
  let F : Sym2 V → Bool → Bool → ℝ := fun e b₁ b₂ ↦
    if e ∈ H.edgeSet then
      if b₁ = true ∨ b₂ = true then
        (if b₁ = true then (q e : ℝ) else 1 - (q e : ℝ)) *
        (if b₂ = true then (r e : ℝ) else 1 - (r e : ℝ))
      else 0
    else
      if b₁ = false ∧ b₂ = false then (1 - (q e : ℝ)) * (1 - (r e : ℝ)) else 0
  have hRewr : ∀ G₁ G₂ : SimpleGraph V,
      (∏ e ∈ nonDiagSym2Finset V,
        (if e ∈ H.edgeSet then
          if e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet then
            (if e ∈ G₁.edgeSet then (q e : ℝ) else 1 - (q e : ℝ)) *
            (if e ∈ G₂.edgeSet then (r e : ℝ) else 1 - (r e : ℝ))
          else 0
        else
          if e ∉ G₁.edgeSet ∧ e ∉ G₂.edgeSet then
            (1 - (q e : ℝ)) * (1 - (r e : ℝ))
          else 0)) =
      ∏ e ∈ nonDiagSym2Finset V,
        F e (decide (e ∈ G₁.edgeSet)) (decide (e ∈ G₂.edgeSet)) := fun G₁ G₂ ↦ by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp [F]
  simp_rw [hRewr]
  let toFun : SimpleGraph V → (NonDiagPair V → Bool) := fun G e ↦ decide (e.1 ∈ G.edgeSet)
  let equiv : SimpleGraph V ≃ (NonDiagPair V → Bool) :=
    { toFun := toFun
      invFun := fun f ↦ fromEdgeSet {e | ∃ hnd : ¬ e.IsDiag, f ⟨e, hnd⟩ = true}
      left_inv := fun G ↦ by
        ext u v
        simp only [toFun, fromEdgeSet_adj, Set.mem_ofPred_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨_, hmem⟩, _⟩; exact hmem
        · intro huv
          have hne : u ≠ v := G.ne_of_adj huv
          exact ⟨⟨by simpa using hne, huv⟩, hne⟩
      right_inv := fun f ↦ by
        ext ⟨e, hnd⟩
        induction e using Sym2.ind with | _ u v =>
        simp only [toFun, mem_edgeSet, fromEdgeSet_adj, Set.mem_ofPred_eq]
        by_cases hfv : f ⟨s(u, v), hnd⟩ = true
        · have huv : u ≠ v := by simpa using hnd
          simp [hfv, huv]
        · simp [hfv] }
  have hProdND : ∀ (G₁ G₂ : SimpleGraph V),
      (∏ e ∈ nonDiagSym2Finset V, F e (decide (e ∈ G₁.edgeSet)) (decide (e ∈ G₂.edgeSet))) =
      ∏ e : NonDiagPair V,
        F e.1 (decide (e.1 ∈ G₁.edgeSet)) (decide (e.1 ∈ G₂.edgeSet)) := by
    intro G₁ G₂
    refine Finset.prod_bij (fun e he ↦ ⟨e, mem_nonDiagSym2Finset_iff.mp he⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro ⟨e, he⟩ _; exact ⟨e, mem_nonDiagSym2Finset_iff.mpr he, rfl⟩
    · intro _ _; rfl
  simp_rw [hProdND]
  have hDouble :
      (∑ G₁ : SimpleGraph V, ∑ G₂ : SimpleGraph V,
        ∏ e : NonDiagPair V,
          F e.1 (decide (e.1 ∈ G₁.edgeSet)) (decide (e.1 ∈ G₂.edgeSet))) =
      ∑ f : NonDiagPair V → Bool × Bool, ∏ e : NonDiagPair V, F e.1 (f e).1 (f e).2 := by
    have h1 :
        (∑ G₁ : SimpleGraph V, ∑ G₂ : SimpleGraph V,
          ∏ e : NonDiagPair V,
            F e.1 (decide (e.1 ∈ G₁.edgeSet)) (decide (e.1 ∈ G₂.edgeSet))) =
        ∑ f₁ : NonDiagPair V → Bool, ∑ G₂ : SimpleGraph V,
          ∏ e : NonDiagPair V, F e.1 (f₁ e) (decide (e.1 ∈ G₂.edgeSet)) :=
      Fintype.sum_equiv equiv _ _ fun _ ↦ rfl
    have hInner : ∀ f₁ : NonDiagPair V → Bool,
        (∑ G₂ : SimpleGraph V, ∏ e : NonDiagPair V,
          F e.1 (f₁ e) (decide (e.1 ∈ G₂.edgeSet))) =
        ∑ f₂ : NonDiagPair V → Bool, ∏ e : NonDiagPair V, F e.1 (f₁ e) (f₂ e) :=
      fun f₁ ↦ Fintype.sum_equiv equiv _ _ fun _ ↦ rfl
    rw [h1]
    simp_rw [hInner]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun (p : (NonDiagPair V → Bool) × (NonDiagPair V → Bool)) e ↦ (p.1 e, p.2 e)
        invFun := fun f ↦ (fun e ↦ (f e).1, fun e ↦ (f e).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
  rw [hDouble, ← Fintype.prod_sum (fun (e : NonDiagPair V) (x : Bool × Bool) ↦ F e.1 x.1 x.2),
    inhomogeneousWeight_def]
  refine Finset.prod_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_
  · intro ⟨e, he⟩ _; exact mem_nonDiagSym2Finset_iff.mpr he
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro e he; exact ⟨⟨e, mem_nonDiagSym2Finset_iff.mp he⟩, Finset.mem_univ _, rfl⟩
  · intro ⟨e, he⟩ _
    have hsum : (∑ x : Bool × Bool, F e x.1 x.2) =
        F e true true + F e true false + F e false true + F e false false := by
      simp [Fintype.sum_prod_type]
      ring
    rw [hsum]
    by_cases hH : e ∈ H.edgeSet
    · simp only [hH, ↓reduceIte, F, or_true, true_or, Bool.false_eq_true, or_self]
      have hpe := hp e
      linarith
    · simp only [hH, ↓reduceIte, F, Bool.true_eq_false, false_and, true_and, and_false]
      have hpe := hp e
      linarith

/-- Independent-union characterization of `fixedPlantedBipartiteMeasure`: sampling `G₁ ~ G(V, q)`
and `G₂ ~ K_{R,L}^{p'}` independently and taking their edge union `G₁ ⊔ G₂` yields
`fixedPlantedBipartiteMeasure V R L p q` whenever `p = p' + q * (1 - p')`. -/
theorem fixedPlantedBipartiteMeasure_eq_map_sup [Fintype V] (R L : Finset V)
    (p' q p : unitInterval) (hp : (p : ℝ) = (p' : ℝ) + (q : ℝ) * (1 - (p' : ℝ))) :
    ((binomialRandomMeasure V q).prod
      (inhomogeneousRandomMeasure V (plantedBipartiteMaskProb R L p'))).map
        (fun GH ↦ GH.1 ⊔ GH.2) =
      fixedPlantedBipartiteMeasure V R L p q := by
  classical
  ext A _
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hmSup : Measurable (fun GH : SimpleGraph V × SimpleGraph V ↦ GH.1 ⊔ GH.2) :=
    measurable_of_finite _
  rw [Measure.map_apply hmSup hmA]
  have hsumA : ∀ (μ : Measure (SimpleGraph V)),
      μ A = ∑ H ∈ (Set.toFinite A).toFinset, μ {H} := fun μ ↦ by
    have hfin := Set.toFinite A
    conv_lhs => rw [← hfin.coe_toFinset]
    exact (sum_measure_singleton (μ := μ) (s := hfin.toFinset)).symm
  have hsumPre :
      ((binomialRandomMeasure V q).prod
        (inhomogeneousRandomMeasure V (plantedBipartiteMaskProb R L p')))
          ((fun GH ↦ GH.1 ⊔ GH.2) ⁻¹' A) =
      ∑ H ∈ (Set.toFinite A).toFinset,
        ((binomialRandomMeasure V q).prod
          (inhomogeneousRandomMeasure V (plantedBipartiteMaskProb R L p')))
            {GH | GH.1 ⊔ GH.2 = H} := by
    have hfin := Set.toFinite A
    have hPreEq : (fun GH : SimpleGraph V × SimpleGraph V ↦ GH.1 ⊔ GH.2) ⁻¹' A =
        ⋃ H ∈ hfin.toFinset, {GH | GH.1 ⊔ GH.2 = H} := by
      ext GH; simp
    rw [hPreEq, measure_biUnion_finset]
    · intro x _ y _ hxy
      rw [Function.onFun, Set.disjoint_left]
      intro GH h1 h2
      exact hxy (h1.symm.trans h2)
    · intro H _; exact (Set.toFinite _).measurableSet
  rw [hsumPre, hsumA]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hProdMeas :
      ((binomialRandomMeasure V q).prod
        (inhomogeneousRandomMeasure V (plantedBipartiteMaskProb R L p')))
          {GH | GH.1 ⊔ GH.2 = H} =
      ENNReal.ofReal (∑ G₁ : SimpleGraph V, ∑ G₂ : SimpleGraph V,
        if G₁ ⊔ G₂ = H then
          inhomogeneousWeight (fun _ ↦ q) G₁ *
            inhomogeneousWeight (plantedBipartiteMaskProb R L p') G₂
        else 0) := by
    have hSetEq : {GH : SimpleGraph V × SimpleGraph V | GH.1 ⊔ GH.2 = H} =
        ((Finset.univ : Finset (SimpleGraph V × SimpleGraph V)).filter
          (fun GH ↦ GH.1 ⊔ GH.2 = H) : Set (SimpleGraph V × SimpleGraph V)) := by
      ext GH; simp
    rw [hSetEq, ← sum_measure_singleton]
    have hEach : ∀ GH : SimpleGraph V × SimpleGraph V,
        ((binomialRandomMeasure V q).prod
          (inhomogeneousRandomMeasure V (plantedBipartiteMaskProb R L p'))) {GH} =
        ENNReal.ofReal (inhomogeneousWeight (fun _ ↦ q) GH.1 *
          inhomogeneousWeight (plantedBipartiteMaskProb R L p') GH.2) := fun ⟨G₁, G₂⟩ ↦ by
      rw [show ({(G₁, G₂)} : Set (SimpleGraph V × SimpleGraph V)) = {G₁} ×ˢ {G₂} from
          Set.singleton_prod_singleton.symm,
        Measure.prod_prod, ← inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure,
        inhomogeneousRandomMeasure_singleton, inhomogeneousRandomMeasure_singleton,
        ENNReal.ofReal_mul (inhomogeneousWeight_nonneg _ _)]
    rw [Finset.sum_filter]
    have hIte : ∀ GH : SimpleGraph V × SimpleGraph V,
        (if GH.1 ⊔ GH.2 = H then
          ((binomialRandomMeasure V q).prod
            (inhomogeneousRandomMeasure V (plantedBipartiteMaskProb R L p'))) {GH} else 0) =
        ENNReal.ofReal (if GH.1 ⊔ GH.2 = H then
          inhomogeneousWeight (fun _ ↦ q) GH.1 *
            inhomogeneousWeight (plantedBipartiteMaskProb R L p') GH.2 else 0) := fun GH ↦ by
      split_ifs <;> simp [hEach GH]
    simp_rw [hIte]
    rw [← ENNReal.ofReal_sum_of_nonneg fun GH _ ↦ by
      split_ifs
      · exact mul_nonneg (inhomogeneousWeight_nonneg _ _) (inhomogeneousWeight_nonneg _ _)
      · exact le_rfl]
    congr 1
    exact Fintype.sum_prod_type _
  rw [hProdMeas, union_edge_weight_prod (fun _ ↦ q) (plantedBipartiteMaskProb R L p')
      (plantedBipartiteEdgeProb R L p q) _ H,
    ← fixedPlantedBipartiteMeasure_real_singleton,
    ofReal_measureReal (measure_ne_top _ _)]
  intro e
  by_cases he : e ∈ (plantedBipartiteGraph R L).edgeSet
  · simp [he, hp]
  · simp only [plantedBipartiteEdgeProb_of_notMem _ _ _ _ he,
      plantedBipartiteMaskProb_of_notMem _ _ _ he, Set.Icc.coe_zero, zero_add, sub_zero, mul_one]

/-- Specialization of `fixedPlantedBipartiteMeasure_eq_map_sup` for `q ≤ p`, `q < 1`, and
`p' = (p - q) / (1 - q)`. -/
theorem fixedPlantedBipartiteMeasure_eq_map_sup_div [Fintype V] (R L : Finset V)
    {p q : unitInterval} (hqp : (q : ℝ) ≤ (p : ℝ)) (hq1 : (q : ℝ) < 1) :
    ((binomialRandomMeasure V q).prod
      (inhomogeneousRandomMeasure V
        (plantedBipartiteMaskProb R L
          ⟨((p : ℝ) - (q : ℝ)) / (1 - (q : ℝ)),
            div_nonneg (sub_nonneg.mpr hqp) (sub_nonneg.mpr q.2.2),
            (div_le_one (sub_pos.mpr hq1)).mpr (by linarith [p.2.2])⟩))).map
        (fun GH ↦ GH.1 ⊔ GH.2) =
      fixedPlantedBipartiteMeasure V R L p q := by
  refine fixedPlantedBipartiteMeasure_eq_map_sup R L _ q p ?_
  have h1q : 1 - (q : ℝ) ≠ 0 := (sub_pos.mpr hq1).ne'
  field_simp [h1q]
  ring

end UnionModel

/-! ### 3. Edge-Indicator Independence under Inhomogeneous Random Graphs -/

section EdgeIndependence

variable {V : Type*}

/-- Real `{0, 1}`-valued indicator of whether a non-diagonal pair `e : NonDiagPair V` is an edge
of `G : SimpleGraph V`. -/
noncomputable def edgeIndicator (e : NonDiagPair V) (G : SimpleGraph V) : ℝ :=
  @ite ℝ (e.1 ∈ G.edgeSet) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `edgeIndicator`. -/
theorem edgeIndicator_def (e : NonDiagPair V) (G : SimpleGraph V) :
    edgeIndicator e G = @ite ℝ (e.1 ∈ G.edgeSet) (Classical.propDecidable _) 1 0 := by
  rfl

/-- `edgeIndicator e G` always lies in `[0, 1]`. -/
theorem edgeIndicator_mem_Icc (e : NonDiagPair V) (G : SimpleGraph V) :
    edgeIndicator e G ∈ Set.Icc (0 : ℝ) 1 := by
  rw [edgeIndicator_def]
  split_ifs <;> norm_num

/-- `edgeIndicator e` is measurable on `SimpleGraph V`. -/
theorem measurable_edgeIndicator [Finite V] (e : NonDiagPair V) :
    Measurable (edgeIndicator e) :=
  measurable_of_finite _

/-- Expected value of `edgeIndicator e` under `inhomogeneousRandomMeasure V p` equals `(p e.1 : ℝ)`.
-/
theorem integral_edgeIndicator_inhomogeneousRandomMeasure [Fintype V]
    (p : Sym2 V → unitInterval) (e : NonDiagPair V) :
    ∫ G, edgeIndicator e G ∂(inhomogeneousRandomMeasure V p) = (p e.1 : ℝ) := by
  classical
  have hFun : edgeIndicator e =
      {G : SimpleGraph V | e.1 ∈ G.edgeSet}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext G
    rw [edgeIndicator_def, Set.indicator_apply]
    by_cases h : e.1 ∈ G.edgeSet <;> simp [h]
  rw [hFun, integral_indicator ((Set.toFinite _).measurableSet), setIntegral_const, smul_eq_mul,
    mul_one]
  exact inhomogeneousRandomMeasure_real_edge_mem p e.2

private lemma sum_powerset_prod_mul_eq_prod_add {α : Type*} [DecidableEq α] (S : Finset α)
    (a b : α → ENNReal) :
    ∑ T ∈ S.powerset, (∏ x ∈ T, a x) * (∏ x ∈ S \ T, b x) = ∏ x ∈ S, (a x + b x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hL : ∑ T ∈ s.powerset,
            (∏ y ∈ T, a y) * (∏ y ∈ insert x s \ T, b y) =
            b x * ∑ T ∈ s.powerset, (∏ y ∈ T, a y) * (∏ y ∈ s \ T, b y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hxT : x ∉ T := fun hx ↦ hxs (Finset.mem_powerset.mp hT hx)
          have hDiff : insert x s \ T = insert x (s \ T) := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hny⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hy, hny⟩
            · rintro (rfl | ⟨hy, hny⟩)
              · exact ⟨Or.inl rfl, hxT⟩
              · exact ⟨Or.inr hy, hny⟩
          have hnx : x ∉ s \ T := fun h ↦ hxs (Finset.mem_sdiff.mp h).1
          rw [hDiff, Finset.prod_insert hnx]
          ring
        have hR : ∑ T ∈ s.powerset,
            (∏ y ∈ insert x T, a y) * (∏ y ∈ insert x s \ insert x T, b y) =
            a x * ∑ T ∈ s.powerset, (∏ y ∈ T, a y) * (∏ y ∈ s \ T, b y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hxT : x ∉ T := fun hx ↦ hxs (Finset.mem_powerset.mp hT hx)
          have hDiff : insert x s \ insert x T = s \ T := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hny⟩
              · exact absurd rfl (not_or.mp hny).1
              · exact ⟨hy, (not_or.mp hny).2⟩
            · rintro ⟨hy, hny⟩
              refine ⟨Or.inr hy, ?_⟩
              rintro (rfl | hyT)
              · exact hxs hy
              · exact hny hyT
          rw [hDiff, Finset.prod_insert hxT]
          ring
        rw [hL, hR, ih, Finset.prod_insert hxs]
        ring
      · intro T₁ hT₁ T₂ hT₂ hEq
        have hx1 : x ∉ T₁ := fun hx ↦ hxs (Finset.mem_powerset.mp hT₁ hx)
        have hx2 : x ∉ T₂ := fun hx ↦ hxs (Finset.mem_powerset.mp hT₂ hx)
        exact Finset.erase_insert hx1 ▸ Finset.erase_insert hx2 ▸ congrArg (fun t ↦ t.erase x) hEq
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact hxs (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x T'))

/-- Edge indicators `(fun e : NonDiagPair V ↦ edgeIndicator e)` are mutually independent under
`inhomogeneousRandomMeasure V p`. -/
theorem iIndepFun_edgeIndicator_inhomogeneousRandomMeasure [Fintype V]
    (p : Sym2 V → unitInterval) :
    ProbabilityTheory.iIndepFun (fun e : NonDiagPair V ↦ edgeIndicator e)
      (inhomogeneousRandomMeasure V p) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  set μ := inhomogeneousRandomMeasure V p
  have hEach : ∀ e : NonDiagPair V,
      μ (edgeIndicator e ⁻¹' sets e) =
        (if (1 : ℝ) ∈ sets e then ENNReal.ofReal (p e.1 : ℝ) else 0) +
        (if (0 : ℝ) ∈ sets e then ENNReal.ofReal (1 - (p e.1 : ℝ)) else 0) := fun e ↦ by
    have hPre : edgeIndicator e ⁻¹' sets e =
        (if (1 : ℝ) ∈ sets e then {G : SimpleGraph V | e.1 ∈ G.edgeSet} else ∅) ∪
        (if (0 : ℝ) ∈ sets e then {G : SimpleGraph V | e.1 ∉ G.edgeSet} else ∅) := by
      ext G
      rw [Set.mem_preimage, Set.mem_union, edgeIndicator_def]
      by_cases heG : e.1 ∈ G.edgeSet <;> by_cases h1 : (1 : ℝ) ∈ sets e <;>
        by_cases h0 : (0 : ℝ) ∈ sets e <;> simp [heG, h1, h0]
    have hDisj : Disjoint
        (if (1 : ℝ) ∈ sets e then {G : SimpleGraph V | e.1 ∈ G.edgeSet} else ∅)
        (if (0 : ℝ) ∈ sets e then {G : SimpleGraph V | e.1 ∉ G.edgeSet} else ∅) := by
      rw [Set.disjoint_left]
      intro G h1 h0
      split_ifs at h1 h0 <;> simp_all
    rw [hPre, measure_union hDisj ((Set.toFinite _).measurableSet)]
    have hMem1 : μ {G : SimpleGraph V | e.1 ∈ G.edgeSet} = ENNReal.ofReal (p e.1 : ℝ) :=
      inhomogeneousRandomMeasure_edge_mem p e.2
    have hMem0 : μ {G : SimpleGraph V | e.1 ∉ G.edgeSet} = ENNReal.ofReal (1 - (p e.1 : ℝ)) := by
      have hComp : {G : SimpleGraph V | e.1 ∉ G.edgeSet} =
          ({G : SimpleGraph V | e.1 ∈ G.edgeSet})ᶜ := by ext G; simp
      rw [hComp, measure_compl ((Set.toFinite _).measurableSet) (measure_ne_top _ _),
        measure_univ, hMem1, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (p e.1).2.1]
    by_cases h1 : (1 : ℝ) ∈ sets e <;> by_cases h0 : (0 : ℝ) ∈ sets e <;>
      simp [h1, h0, hMem1, hMem0]
  have hInter : ⋂ e ∈ S, edgeIndicator e ⁻¹' sets e =
      ⋃ T ∈ S.powerset.filter (fun T ↦ (∀ e ∈ T, (1 : ℝ) ∈ sets e) ∧
        (∀ e ∈ S \ T, (0 : ℝ) ∈ sets e)),
        {G : SimpleGraph V | (∀ e ∈ T, e.1 ∈ G.edgeSet) ∧ (∀ e ∈ S \ T, e.1 ∉ G.edgeSet)} := by
    ext G
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_powerset, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hG
      refine ⟨S.filter (fun e ↦ e.1 ∈ G.edgeSet), ⟨Finset.filter_subset _ _, ?_, ?_⟩, ?_, ?_⟩
      · intro e he
        have heS := (Finset.mem_filter.mp he).1
        have heG := (Finset.mem_filter.mp he).2
        simpa [edgeIndicator_def, heG] using hG e heS
      · intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heS, heNot⟩
        have heG : e.1 ∉ G.edgeSet := fun hmem ↦ heNot (Finset.mem_filter.mpr ⟨heS, hmem⟩)
        simpa [edgeIndicator_def, heG] using hG e heS
      · intro e he; exact (Finset.mem_filter.mp he).2
      · intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heS, heNot⟩
        exact fun hmem ↦ heNot (Finset.mem_filter.mpr ⟨heS, hmem⟩)
    · rintro ⟨T, ⟨_, h1, h0⟩, hIn, hOut⟩ e heS
      by_cases heT : e ∈ T
      · simpa [edgeIndicator_def, hIn e heT] using h1 e heT
      · have heST : e ∈ S \ T := Finset.mem_sdiff.mpr ⟨heS, heT⟩
        simpa [edgeIndicator_def, hOut e heST] using h0 e heST
  rw [hInter, measure_biUnion_finset]
  · simp_rw [hEach]
    rw [Finset.sum_filter]
    have hTerm : ∀ T ∈ S.powerset,
        (if (∀ e ∈ T, (1 : ℝ) ∈ sets e) ∧ (∀ e ∈ S \ T, (0 : ℝ) ∈ sets e) then
          μ {G : SimpleGraph V | (∀ e ∈ T, e.1 ∈ G.edgeSet) ∧
            (∀ e ∈ S \ T, e.1 ∉ G.edgeSet)} else 0) =
        (∏ e ∈ T, if (1 : ℝ) ∈ sets e then ENNReal.ofReal (p e.1 : ℝ) else 0) *
        (∏ e ∈ S \ T, if (0 : ℝ) ∈ sets e then ENNReal.ofReal (1 - (p e.1 : ℝ)) else 0) := by
      intro T _
      split_ifs with hCond
      · have hCyl := inhomogeneousRandomMeasure_cylinder (V := V) p
          (A := T.map ⟨Subtype.val, Subtype.val_injective⟩)
          (B := (S \ T).map ⟨Subtype.val, Subtype.val_injective⟩)
          (by intro e he; rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩; exact e'.2)
          (by intro e he; rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩; exact e'.2)
          (by
            rw [Finset.disjoint_left]
            intro e he1 he2
            rcases Finset.mem_map.mp he1 with ⟨a, ha, rfl⟩
            rcases Finset.mem_map.mp he2 with ⟨b, hb, hEq⟩
            have hab : a = b := Subtype.ext hEq.symm
            exact (Finset.mem_sdiff.mp (hab ▸ hb)).2 ha)
        have hSetCyl :
            {G : SimpleGraph V | (∀ e ∈ T, e.1 ∈ G.edgeSet) ∧
              (∀ e ∈ S \ T, e.1 ∉ G.edgeSet)} =
            {G : SimpleGraph V |
              (∀ e ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, e ∈ G.edgeSet) ∧
              (∀ e ∈ (S \ T).map ⟨Subtype.val, Subtype.val_injective⟩, e ∉ G.edgeSet)} := by
          ext G
          simp only [Set.mem_ofPred_eq]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩,
            fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩⟩
          · rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩; exact h1 a ha
          · rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩; exact h2 a ha
          · exact h1 e.1 (Finset.mem_map_of_mem _ he)
          · exact h2 e.1 (Finset.mem_map_of_mem _ he)
        rw [hSetCyl, hCyl,
          ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ (p _).2.1),
          ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (p _).2.1),
          ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ sub_nonneg.mpr (p _).2.2),
          Finset.prod_map, Finset.prod_map]
        congr 1
        · exact Finset.prod_congr rfl fun e he ↦ by simp [hCond.1 e he]
        · exact Finset.prod_congr rfl fun e he ↦ by simp [hCond.2 e he]
      · simp only [not_and] at hCond
        by_cases h1 : ∀ e ∈ T, (1 : ℝ) ∈ sets e
        · have hnot0All : ¬ ∀ e ∈ S \ T, (0 : ℝ) ∈ sets e := hCond h1
          push Not at hnot0All
          rcases hnot0All with ⟨e₀, he₀, hnot0⟩
          rw [Finset.prod_eq_zero he₀ (by simp [hnot0]), mul_zero]
        · push Not at h1
          rcases h1 with ⟨e₀, he₀, hnot1⟩
          rw [Finset.prod_eq_zero he₀ (by simp [hnot1]), zero_mul]
    rw [Finset.sum_congr rfl hTerm, sum_powerset_prod_mul_eq_prod_add]
  · intro T₁ hT₁ T₂ hT₂ hne
    have hT₁S : T₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
    have hT₂S : T₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
    rw [Function.onFun, Set.disjoint_left]
    intro G ⟨h1in, h1out⟩ ⟨h2in, h2out⟩
    apply hne
    ext e
    constructor
    · intro he1
      by_contra he2
      exact h2out e (Finset.mem_sdiff.mpr ⟨hT₁S he1, he2⟩) (h1in e he1)
    · intro he2
      by_contra he1
      exact h1out e (Finset.mem_sdiff.mpr ⟨hT₂S he2, he1⟩) (h2in e he2)
  · intro T _; exact (Set.toFinite _).measurableSet

/-- Edge indicators `(fun e : NonDiagPair V ↦ edgeIndicator e)` are mutually independent under
`binomialRandomMeasure V q`. -/
theorem iIndepFun_edgeIndicator_binomialRandomMeasure [Finite V]
    (q : unitInterval) :
    ProbabilityTheory.iIndepFun (fun e : NonDiagPair V ↦ edgeIndicator e)
      (binomialRandomMeasure V q) := by
  let _ := Fintype.ofFinite V
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure]
  exact iIndepFun_edgeIndicator_inhomogeneousRandomMeasure (fun _ ↦ q)

/-- Expected value of `edgeIndicator e` under `binomialRandomMeasure V q` equals `(q : ℝ)`. -/
theorem integral_edgeIndicator_binomialRandomMeasure [Finite V]
    (q : unitInterval) (e : NonDiagPair V) :
    ∫ G, edgeIndicator e G ∂(binomialRandomMeasure V q) = (q : ℝ) := by
  let _ := Fintype.ofFinite V
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure]
  exact integral_edgeIndicator_inhomogeneousRandomMeasure (fun _ ↦ q) e

end EdgeIndependence

end Papers.arxiv_2302_03658
