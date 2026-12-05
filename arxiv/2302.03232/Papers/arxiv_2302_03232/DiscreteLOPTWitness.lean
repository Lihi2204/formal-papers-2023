module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Bai, Ivan Medri, Rocio Diaz Martin,
   Rana Muhammad Shahroz Khan, Soheil Kolouri, "Linear Optimal Partial Transport Embedding",
   arXiv:2302.03232 (v5), https://arxiv.org/abs/2302.03232. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03232.DiscreteLOPT

/-!
# Concrete 2D Non-Vacuity Witness for Discrete LOPT Discrepancy

This module provides a concrete two-dimensional non-vacuity witness for the discrete LOPT
discrepancy (`\label{pro: lopt dist barycentric}`, `arxiv.tex:L502-508`) of Y. Bai, I. Medri,
R. Diaz Martin, R. M. S. Khan, and S. Kolouri, *Linear Optimal Partial Transport Embedding*,
`arXiv:2302.03232v5` (`arxiv.tex`), proved under standard Lean axioms:

* `exists_discreteLOPT_witness`: discrete 2D measures with mutually singular created masses at
  `(10, 0)` and `(0, 10)` and active `2 * lam = 2` truncation satisfying
  `loptDiscrepancy 1 eᵢ eⱼ = 6` and `loptDiscrepancy 1 ehatᵢ ehatⱼ = 4`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03232

open MeasureTheory Set
open scoped ENNReal

private def w1Pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

private theorem w1Pt2_sub_norm_sq (a b c d : ℝ) :
    ‖w1Pt2 a b - w1Pt2 c d‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [w1Pt2, Fin.sum_univ_two]

private def w1X₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun n ↦ if n = 0 then w1Pt2 0 0 else w1Pt2 3 0

private def w1P₀ : Fin 2 → ℝ := fun _ ↦ 2

private def w1Xᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun m ↦ if m = 0 then w1Pt2 0 1 else w1Pt2 10 0

private def w1Pᵢ : Fin 2 → ℝ := fun _ ↦ 1

private def w1Γᵢ : Fin 2 → Fin 2 → ℝ := fun n m ↦ if n = 0 ∧ m = 0 then 1 else 0

private def w1Xⱼ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun m ↦
  if m = 0 then w1Pt2 0 (-1) else if m = 1 then w1Pt2 3 1 else w1Pt2 0 10

private def w1Pⱼ : Fin 3 → ℝ := fun m ↦ if m = 0 then 2 else 1

private def w1Γⱼ : Fin 2 → Fin 3 → ℝ := fun n m ↦
  if n = 0 ∧ m = 0 then 2 else if n = 1 ∧ m = 1 then 1 else 0

private theorem w1_inj_x₀ : Function.Injective w1X₀ := by
  intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
  all_goals exact False.elim (by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    norm_num [w1X₀, w1Pt2] at h0)

private theorem w1_hγᵢ : IsDiscreteSubCoupling w1P₀ w1Pᵢ w1Γᵢ :=
  isDiscreteSubCoupling_iff.mpr ⟨fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [w1Γᵢ],
    fun n ↦ by fin_cases n <;> norm_num [w1Γᵢ, w1P₀, Fin.sum_univ_two],
    fun m ↦ by fin_cases m <;> norm_num [w1Γᵢ, w1Pᵢ, Fin.sum_univ_two]⟩

private theorem w1_hγⱼ : IsDiscreteSubCoupling w1P₀ w1Pⱼ w1Γⱼ :=
  isDiscreteSubCoupling_iff.mpr ⟨fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [w1Γⱼ],
    fun n ↦ by fin_cases n <;> norm_num [w1Γⱼ, w1P₀, Fin.sum_univ_three],
    fun m ↦ by fin_cases m <;> norm_num [w1Γⱼ, w1Pⱼ, Fin.sum_univ_two]⟩

private theorem w1_distSq_i (n m : Fin 2) :
    ‖w1X₀ n - w1Xᵢ m‖ ^ 2 =
      if n = 0 then (if m = 0 then 1 else 100) else (if m = 0 then 10 else 49) := by
  fin_cases n <;> fin_cases m <;> simp [w1X₀, w1Xᵢ, w1Pt2_sub_norm_sq] <;> norm_num

private theorem w1_distSq_j (n : Fin 2) (m : Fin 3) :
    ‖w1X₀ n - w1Xⱼ m‖ ^ 2 =
      if n = 0 then (if m = 0 then 1 else if m = 1 then 10 else 100)
      else (if m = 0 then 10 else if m = 1 then 1 else 109) := by
  fin_cases n <;> fin_cases m <;> simp [w1X₀, w1Xⱼ, w1Pt2_sub_norm_sq] <;> norm_num

private theorem w1_hoptᵢ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1)
    (MeasureTheory.discreteCouplingMeasure w1X₀ w1Xᵢ w1Γᵢ)
    (MeasureTheory.finiteProbMeasure w1X₀ w1P₀) (MeasureTheory.finiteProbMeasure w1Xᵢ w1Pᵢ) := by
  rw [isOptimalSubCoupling_discreteCouplingMeasure_iff zero_le_one w1X₀ w1P₀ w1Xᵢ w1Pᵢ w1_hγᵢ]
  intro γ hγ
  have h00 : γ 0 0 ≤ 1 := by
    have hc := hγ.col_sum_le 0; rw [Fin.sum_univ_two] at hc; norm_num [w1Pᵢ] at hc
    linarith [hγ.nonneg 1 0]
  rw [discreteOPTPlanCost_of_nonneg 1 w1X₀ w1_hγᵢ.left_nonneg w1Xᵢ w1_hγᵢ.right_nonneg
      w1_hγᵢ.nonneg,
    discreteOPTPlanCost_of_nonneg 1 w1X₀ w1_hγᵢ.left_nonneg w1Xᵢ w1_hγᵢ.right_nonneg hγ.nonneg]
  simp_rw [w1_distSq_i]
  simp only [Fin.sum_univ_two, Fin.isValue, w1Γᵢ, w1P₀, w1Pᵢ, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, and_false, and_true]
  nlinarith [h00, hγ.nonneg 0 1, hγ.nonneg 1 0, hγ.nonneg 1 1]

private theorem w1_hoptⱼ : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1)
    (MeasureTheory.discreteCouplingMeasure w1X₀ w1Xⱼ w1Γⱼ)
    (MeasureTheory.finiteProbMeasure w1X₀ w1P₀) (MeasureTheory.finiteProbMeasure w1Xⱼ w1Pⱼ) := by
  rw [isOptimalSubCoupling_discreteCouplingMeasure_iff zero_le_one w1X₀ w1P₀ w1Xⱼ w1Pⱼ w1_hγⱼ]
  intro γ hγ
  have h00 : γ 0 0 ≤ 2 := by
    have hc := hγ.col_sum_le 0; rw [Fin.sum_univ_two] at hc; norm_num [w1Pⱼ] at hc
    linarith [hγ.nonneg 1 0]
  have h11 : γ 1 1 ≤ 1 := by
    have hc := hγ.col_sum_le 1; rw [Fin.sum_univ_two] at hc; norm_num [w1Pⱼ] at hc
    linarith [hγ.nonneg 0 1]
  rw [discreteOPTPlanCost_of_nonneg 1 w1X₀ w1_hγⱼ.left_nonneg w1Xⱼ w1_hγⱼ.right_nonneg
      w1_hγⱼ.nonneg,
    discreteOPTPlanCost_of_nonneg 1 w1X₀ w1_hγⱼ.left_nonneg w1Xⱼ w1_hγⱼ.right_nonneg hγ.nonneg]
  simp_rw [w1_distSq_j]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, w1Γⱼ, w1P₀, w1Pⱼ,
    ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    and_false, and_true]
  linarith [h00, h11, hγ.nonneg 0 1, hγ.nonneg 0 2, hγ.nonneg 1 0, hγ.nonneg 1 2]

private theorem w1_hqi0 : optBarycentricWeight w1Γᵢ 0 = 1 := by
  rw [optBarycentricWeight_apply, Fin.sum_univ_two]; norm_num [w1Γᵢ]

private theorem w1_hqi1 : optBarycentricWeight w1Γᵢ 1 = 0 := by
  rw [optBarycentricWeight_apply, Fin.sum_univ_two]; norm_num [w1Γᵢ]

private theorem w1_hqj0 : optBarycentricWeight w1Γⱼ 0 = 2 := by
  rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [w1Γⱼ]

private theorem w1_hqj1 : optBarycentricWeight w1Γⱼ 1 = 1 := by
  rw [optBarycentricWeight_apply, Fin.sum_univ_three]; norm_num [w1Γⱼ]

private theorem w1_hi0 : optBarycentricPoint w1X₀ w1Xᵢ w1Γᵢ 0 = w1Pt2 0 1 := by
  rw [optBarycentricPoint_of_pos _ _ _ (by linarith [w1_hqi0])]
  simp [w1_hqi0, Fin.sum_univ_two, w1Γᵢ, w1Xᵢ]

private theorem w1_hj0 : optBarycentricPoint w1X₀ w1Xⱼ w1Γⱼ 0 = w1Pt2 0 (-1) := by
  rw [optBarycentricPoint_of_pos _ _ _ (by linarith [w1_hqj0])]
  simp [w1_hqj0, Fin.sum_univ_three, w1Γⱼ, w1Xⱼ]

private theorem w1_hj1 : optBarycentricPoint w1X₀ w1Xⱼ w1Γⱼ 1 = w1Pt2 3 1 := by
  rw [optBarycentricPoint_of_pos _ _ _ (by linarith [w1_hqj1])]
  simp [w1_hqj1, Fin.sum_univ_three, w1Γⱼ, w1Xⱼ]

private theorem w1_hindᵢ :
    IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure w1X₀ w1Xᵢ w1Γᵢ)
      (discretePointMap w1X₀ (optBarycentricPoint w1X₀ w1Xᵢ w1Γᵢ)) := by
  refine isPlanInducedByMap_iff.mpr ⟨measurable_discretePointMap _ _, ?_⟩
  rw [fst_discreteCouplingMeasure_eq_optBarycentricWeight w1X₀ w1Xᵢ w1_hγᵢ.nonneg,
    ← discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan w1X₀ _ (optBarycentricWeight w1Γᵢ)
      (measurable_discretePointMap _ _) (discretePointMap_apply_of_injective w1_inj_x₀ _),
    MeasureTheory.discreteCouplingMeasure_def, MeasureTheory.discreteCouplingMeasure_def]
  simp only [Fin.sum_univ_two, Fin.isValue, discreteDiagPlan_self,
    discreteDiagPlan_of_ne _ (by decide : (0 : Fin 2) ≠ 1),
    discreteDiagPlan_of_ne _ (by decide : (1 : Fin 2) ≠ 0),
    w1_hqi0, w1_hqi1, w1_hi0, w1Γᵢ, w1X₀, w1Xᵢ]
  norm_num

private theorem w1_hindⱼ :
    IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure w1X₀ w1Xⱼ w1Γⱼ)
      (discretePointMap w1X₀ (optBarycentricPoint w1X₀ w1Xⱼ w1Γⱼ)) := by
  refine isPlanInducedByMap_iff.mpr ⟨measurable_discretePointMap _ _, ?_⟩
  rw [fst_discreteCouplingMeasure_eq_optBarycentricWeight w1X₀ w1Xⱼ w1_hγⱼ.nonneg,
    ← discreteCouplingMeasure_discreteDiagPlan_eq_graphPlan w1X₀ _ (optBarycentricWeight w1Γⱼ)
      (measurable_discretePointMap _ _) (discretePointMap_apply_of_injective w1_inj_x₀ _),
    MeasureTheory.discreteCouplingMeasure_def, MeasureTheory.discreteCouplingMeasure_def]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, discreteDiagPlan_self,
    discreteDiagPlan_of_ne _ (by decide : (0 : Fin 2) ≠ 1),
    discreteDiagPlan_of_ne _ (by decide : (1 : Fin 2) ≠ 0),
    w1_hqj0, w1_hqj1, w1_hj0, w1_hj1, w1Γⱼ, w1X₀, w1Xⱼ]
  norm_num

private theorem w1_hcre_i :
    (MeasureTheory.finiteProbMeasure w1Xᵢ w1Pᵢ -
      (MeasureTheory.discreteCouplingMeasure w1X₀ w1Xᵢ w1Γᵢ).snd) =
    Measure.dirac (w1Pt2 10 0) := by
  have hsndᵢ := optBarycentricMeasure_eq_snd_of_graphPlan w1_inj_x₀ w1Xᵢ w1_hγᵢ.nonneg w1_hindᵢ
  have : IsFiniteMeasure (optBarycentricMeasure w1X₀ w1Xᵢ w1Γᵢ) := by
    rw [optBarycentricMeasure_def]; infer_instance
  rw [← hsndᵢ]; ext s hs
  rw [Measure.sub_apply hs
      (hsndᵢ ▸ (isSubCoupling_discreteCouplingMeasure w1X₀ w1Xᵢ w1_hγᵢ).snd_le),
    optBarycentricMeasure_def, Measure.dirac_apply' _ hs]
  simp only [MeasureTheory.finiteProbMeasure_apply _ _ hs, Fin.sum_univ_two, Fin.isValue,
    w1Xᵢ, w1Pᵢ, w1_hqi0, w1_hqi1, w1_hi0, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_mul,
    zero_mul, add_zero, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  rw [add_comm, ENNReal.add_sub_cancel_right]
  by_cases h : w1Pt2 0 1 ∈ s <;> simp [h]

private theorem w1_hcre_j :
    (MeasureTheory.finiteProbMeasure w1Xⱼ w1Pⱼ -
      (MeasureTheory.discreteCouplingMeasure w1X₀ w1Xⱼ w1Γⱼ).snd) =
    Measure.dirac (w1Pt2 0 10) := by
  have hsndⱼ := optBarycentricMeasure_eq_snd_of_graphPlan w1_inj_x₀ w1Xⱼ w1_hγⱼ.nonneg w1_hindⱼ
  have : IsFiniteMeasure (optBarycentricMeasure w1X₀ w1Xⱼ w1Γⱼ) := by
    rw [optBarycentricMeasure_def]; infer_instance
  rw [← hsndⱼ]; ext s hs
  rw [Measure.sub_apply hs
      (hsndⱼ ▸ (isSubCoupling_discreteCouplingMeasure w1X₀ w1Xⱼ w1_hγⱼ).snd_le),
    optBarycentricMeasure_def, Measure.dirac_apply' _ hs]
  simp only [MeasureTheory.finiteProbMeasure_apply _ _ hs, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.isValue, w1Xⱼ, w1Pⱼ, w1_hqj0, w1_hqj1, w1_hj0, w1_hj1, ↓reduceIte,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ENNReal.ofReal_one, one_mul]
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
  refine ENNReal.add_sub_cancel_left (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) ?_, ?_⟩)
  · by_cases h : w1Pt2 0 (-1) ∈ s <;> simp [h]
  · by_cases h : w1Pt2 3 1 ∈ s <;> simp [h]

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`lam = 1`, `N₀ = 2`, `Nᵢ = 2`,
`Nⱼ = 3`) with injective reference points, mutually singular created masses at `(10, 0)` and
`(0, 10)`, active `2 * lam = 2` truncation (`‖uᵢ 0 - uⱼ 0‖² = 4 > 2`),
`loptDiscrepancy 1 eᵢ eⱼ = 6`, and `loptDiscrepancy 1 ehatᵢ ehatⱼ = 4`. -/
theorem exists_discreteLOPT_witness :
    ∃ (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (p₀ : Fin 2 → ℝ)
      (xᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (pᵢ : Fin 2 → ℝ) (γᵢ : Fin 2 → Fin 2 → ℝ)
      (xⱼ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (pⱼ : Fin 3 → ℝ) (γⱼ : Fin 2 → Fin 3 → ℝ)
      (Tᵢ Tⱼ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      Function.Injective x₀ ∧
      IsDiscreteSubCoupling p₀ pᵢ γᵢ ∧ IsDiscreteSubCoupling p₀ pⱼ γⱼ ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1)
        (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ)
        (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xᵢ pᵢ) ∧
      MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal 1)
        (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ)
        (MeasureTheory.finiteProbMeasure x₀ p₀) (MeasureTheory.finiteProbMeasure xⱼ pⱼ) ∧
      IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ ∧
      IsPlanInducedByMap (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ ∧
      let μᵢ := MeasureTheory.finiteProbMeasure xᵢ pᵢ
      let μⱼ := MeasureTheory.finiteProbMeasure xⱼ pⱼ
      let eᵢ := loptEmbeddingOfPlan μᵢ (MeasureTheory.discreteCouplingMeasure x₀ xᵢ γᵢ) Tᵢ
      let eⱼ := loptEmbeddingOfPlan μⱼ (MeasureTheory.discreteCouplingMeasure x₀ xⱼ γⱼ) Tⱼ
      let ehatᵢ := discreteBarycentricLOPTEmbedding x₀ xᵢ γᵢ
      let ehatⱼ := discreteBarycentricLOPTEmbedding x₀ xⱼ γⱼ
      eᵢ.createdMass ⟂ₘ eⱼ.createdMass ∧
      loptDiscrepancy 1 eᵢ eⱼ = 6 ∧
      loptDiscrepancy 1 ehatᵢ ehatⱼ = 4 ∧
      μᵢ.real Set.univ - (optBarycentricMeasure x₀ xᵢ γᵢ).real Set.univ +
        (μⱼ.real Set.univ - (optBarycentricMeasure x₀ xⱼ γⱼ).real Set.univ) = 2 := by
  let Tᵢ := discretePointMap w1X₀ (optBarycentricPoint w1X₀ w1Xᵢ w1Γᵢ)
  let Tⱼ := discretePointMap w1X₀ (optBarycentricPoint w1X₀ w1Xⱼ w1Γⱼ)
  refine ⟨w1X₀, w1P₀, w1Xᵢ, w1Pᵢ, w1Γᵢ, w1Xⱼ, w1Pⱼ, w1Γⱼ, Tᵢ, Tⱼ,
    w1_inj_x₀, w1_hγᵢ, w1_hγⱼ, w1_hoptᵢ, w1_hoptⱼ, w1_hindᵢ, w1_hindⱼ, ?_⟩
  have hne_cre : w1Pt2 10 0 ≠ w1Pt2 0 10 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [w1Pt2] at h0
  have hsing : (loptEmbeddingOfPlan (MeasureTheory.finiteProbMeasure w1Xᵢ w1Pᵢ)
      (MeasureTheory.discreteCouplingMeasure w1X₀ w1Xᵢ w1Γᵢ) Tᵢ).createdMass ⟂ₘ
      (loptEmbeddingOfPlan (MeasureTheory.finiteProbMeasure w1Xⱼ w1Pⱼ)
      (MeasureTheory.discreteCouplingMeasure w1X₀ w1Xⱼ w1Γⱼ) Tⱼ).createdMass := by
    rw [loptEmbeddingOfPlan_createdMass, loptEmbeddingOfPlan_createdMass, w1_hcre_i, w1_hcre_j]
    exact ⟨{w1Pt2 10 0}ᶜ, (measurableSet_singleton _).compl, by simp, by simp [hne_cre]⟩
  have hhat_eq : loptDiscrepancy 1 (discreteBarycentricLOPTEmbedding w1X₀ w1Xᵢ w1Γᵢ)
      (discreteBarycentricLOPTEmbedding w1X₀ w1Xⱼ w1Γⱼ) = 4 := by
    rw [loptDiscrepancy_barycentric_eq_discreteBarycentricLOPT 1 w1_inj_x₀ w1Xᵢ w1_hγᵢ.nonneg
        w1Xⱼ w1_hγⱼ.nonneg,
      discreteBarycentricLOPT_apply, discreteTruncNormSq_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, discreteLOPTVelocity_apply, w1_hqi0,
      w1_hqi1, w1_hqj0, w1_hqj1, w1_hi0, w1_hj0, w1X₀, sub_sub_sub_cancel_right,
      min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), mul_zero, add_zero]
    rw [w1Pt2_sub_norm_sq]; norm_num
  have hCij : (MeasureTheory.finiteProbMeasure w1Xᵢ w1Pᵢ).real Set.univ -
      (optBarycentricMeasure w1X₀ w1Xᵢ w1Γᵢ).real Set.univ +
      ((MeasureTheory.finiteProbMeasure w1Xⱼ w1Pⱼ).real Set.univ -
      (optBarycentricMeasure w1X₀ w1Xⱼ w1Γⱼ).real Set.univ) = 2 := by
    rw [optBarycentricMeasure_real_univ w1X₀ w1Xᵢ w1_hγᵢ.nonneg,
      optBarycentricMeasure_real_univ w1X₀ w1Xⱼ w1_hγⱼ.nonneg]
    simp only [MeasureTheory.measureReal_def, MeasureTheory.finiteProbMeasure_apply _ _
        MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one, Fin.sum_univ_two,
      Fin.sum_univ_three, Fin.isValue, w1_hqi0, w1_hqi1, w1_hqj0, w1_hqj1, w1Pᵢ, w1Pⱼ, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ENNReal.ofReal_one]
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]; norm_num
  have htot := loptDiscrepancy_eq_barycentric_add_mass_diff 1 w1_inj_x₀ w1Xᵢ w1_hγᵢ w1Xⱼ w1_hγⱼ
    w1_hindᵢ w1_hindⱼ
  dsimp only; rw [hhat_eq, hCij] at htot; exact ⟨hsing, by linarith, hhat_eq, hCij⟩

end Papers.arxiv_2302_03232
