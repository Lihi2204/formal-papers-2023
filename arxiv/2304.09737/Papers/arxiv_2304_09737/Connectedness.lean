module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan Root and Mark Kon, "The Topology of Negatively Associated Distributions",
arXiv:2304.09737 (Probab. Math. Statist. Vol. 44, 2024, pp. 157-178),
https://arxiv.org/abs/2304.09737. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_09737.Basic
public import Papers.arxiv_2304_09737.BooleanCube
public import PaperLib.MeasureTheory.Measure.TotalVariationTopology
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Path Connectedness of Negatively Correlated and Negatively Associated Distributions

Formalization of Section 2.3.5 and Theorem 3 of Root and Kon, *The Topology of Negatively
Associated Distributions* (`arXiv:2304.09737v1`): path connectedness in the weak topology of the
spaces of negatively correlated and negatively associated probability distributions on `ℝ^n` and on
the Boolean cube `{0, 1}^n` (`Fin n → Bool`).

On `ℝ^n`, the radial dilation family `scaleLawReal μ t` (the law of `x ↦ t • x` for `t ∈ [0, 1]`)
contracts any probability measure `μ` continuously in the weak topology to the Dirac mass at `0`
while preserving both negative association and negative correlation. On `{0, 1}^n`, independent
coordinatewise Bernoulli(`t`) thinning `thinBool μ t` (the law of `i ↦ X i && U i` with
`U ~ bernProdBool n t` independent of `X ~ μ` for `t ∈ [0, 1]`) contracts `μ` continuously in the
weak topology to the Dirac mass at the all-`false` vertex while preserving both negative
association and negative correlation.

## Main declarations

* `Papers.arxiv_2304_09737.scaleLawReal`, `Papers.arxiv_2304_09737.scaleLawReal_one`,
  `Papers.arxiv_2304_09737.scaleLawReal_zero`,
  `Papers.arxiv_2304_09737.continuous_scaleLawReal`,
  `Papers.arxiv_2304_09737.scaleLawReal_mem_negAssociatedSetReal`,
  `Papers.arxiv_2304_09737.scaleLawReal_mem_negCorrelatedSetReal`.
* `Papers.arxiv_2304_09737.isPathConnected_negAssociatedSetReal`,
  `Papers.arxiv_2304_09737.isPathConnected_negCorrelatedSetReal`.
* `Papers.arxiv_2304_09737.bernProdBool`, `Papers.arxiv_2304_09737.bernProdBool_toMassVector`,
  `Papers.arxiv_2304_09737.bernProdBool_mem_negAssociatedSetBool`,
  `Papers.arxiv_2304_09737.bernProdBool_mem_negCorrelatedSetBool`.
* `Papers.arxiv_2304_09737.thinBool`, `Papers.arxiv_2304_09737.thinBool_one`,
  `Papers.arxiv_2304_09737.thinBool_zero`, `Papers.arxiv_2304_09737.continuous_thinBool`,
  `Papers.arxiv_2304_09737.thinBool_mem_negAssociatedSetBool`,
  `Papers.arxiv_2304_09737.thinBool_mem_negCorrelatedSetBool`.
* `Papers.arxiv_2304_09737.isPathConnected_negAssociatedSetBool`,
  `Papers.arxiv_2304_09737.isPathConnected_negCorrelatedSetBool`,
  `Papers.arxiv_2304_09737.theorem_weak_pathConnected`.

## Source correspondence

* Theorem 3 in `arXiv:2304.09737v1`, Section 2.3.5:
  `isPathConnected_negCorrelatedSetReal`, `isPathConnected_negAssociatedSetReal`,
  `isPathConnected_negCorrelatedSetBool`, `isPathConnected_negAssociatedSetBool`, and
  `theorem_weak_pathConnected`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_09737

open ProbabilityTheory

/-! ### 1. Path connectedness and Dirac helpers -/

private lemma isPathConnected_of_contraction {X : Type*} [TopologicalSpace X] {F : Set X}
    {x₀ : X} (hx₀ : x₀ ∈ F)
    (hγ : ∀ ⦃y : X⦄, y ∈ F → ∃ γ : ℝ → X,
      Continuous γ ∧ γ 0 = x₀ ∧ γ 1 = y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ F) :
    IsPathConnected F := by
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  rcases hγ hy with ⟨γ, hcont, h0, h1, hmem⟩
  exact ⟨⟨⟨fun t : unitInterval ↦ γ t, hcont.comp continuous_subtype_val⟩,
    by simpa using h0, by simpa using h1⟩,
    fun t ↦ hmem t ⟨unitInterval.nonneg t, unitInterval.le_one t⟩⟩

private lemma isNegAssociated_dirac {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableEq (α i)] (c : ∀ i, α i) :
    IsNegAssociated (fun i (x : ∀ i, α i) ↦ x i) (Measure.dirac c) := by
  refine (isNegAssociated_const (P := Measure.dirac c) c).congr fun i ↦ ?_
  rw [Filter.EventuallyEq, ae_dirac_iff (measurableSet_eq_fun measurable_const
    (measurable_pi_apply i))]

/-! ### 2. Radial scaling and path connectedness on `ℝ^n` -/

private def diracZeroReal (n : ℕ) : ProbabilityMeasure (Fin n → ℝ) :=
  ⟨Measure.dirac 0, inferInstance⟩

/-- Radial scaling pushforward `μ_t` of `μ` on `ℝ^n` by `x ↦ t • x`, satisfying
`μ_t(A) = μ(A / t)` for `t > 0` and `μ_0 = δ_0`. -/
def scaleLawReal {n : ℕ} (μ : ProbabilityMeasure (Fin n → ℝ)) (t : ℝ) :
    ProbabilityMeasure (Fin n → ℝ) :=
  μ.map fun x i ↦ t * x i

theorem scaleLawReal_def {n : ℕ} (μ : ProbabilityMeasure (Fin n → ℝ)) (t : ℝ) :
    scaleLawReal μ t = μ.map fun x i ↦ t * x i := by rfl

/-- At `t = 1`, radial scaling recovers `μ`. -/
@[simp]
theorem scaleLawReal_one {n : ℕ} (μ : ProbabilityMeasure (Fin n → ℝ)) :
    scaleLawReal μ 1 = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [scaleLawReal_def, ProbabilityMeasure.toMeasure_map]
  have h1 : (fun x : Fin n → ℝ ↦ fun i ↦ (1 : ℝ) * x i) = id := by ext x i; simp
  rw [h1, Measure.map_id]

/-- At `t = 0`, radial scaling collapses `μ` to the Dirac mass at the origin `0 : Fin n → ℝ`. -/
@[simp]
theorem scaleLawReal_zero {n : ℕ} (μ : ProbabilityMeasure (Fin n → ℝ)) :
    scaleLawReal μ 0 = ⟨Measure.dirac 0, inferInstance⟩ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [scaleLawReal_def, ProbabilityMeasure.toMeasure_map]
  have h0 : (fun (x : Fin n → ℝ) (i : Fin n) ↦ (0 : ℝ) * x i) = fun _ ↦ (0 : Fin n → ℝ) := by
    ext x i; simp
  rw [h0, Measure.map_const, measure_univ, one_smul]
  rfl

/-- The Dirac mass at `0 : Fin n → ℝ` is negatively associated. -/
theorem diracZeroReal_mem_negAssociatedSetReal (n : ℕ) :
    (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure (Fin n → ℝ)) ∈
      negAssociatedSetReal n := by
  change diracZeroReal n ∈ negAssociatedSetReal n
  rw [mem_negAssociatedSetReal_iff]
  exact isNegAssociated_dirac (fun _ : Fin n ↦ (0 : ℝ))

/-- The Dirac mass at `0 : Fin n → ℝ` is negatively correlated. -/
theorem diracZeroReal_mem_negCorrelatedSetReal (n : ℕ) :
    (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure (Fin n → ℝ)) ∈
      negCorrelatedSetReal n := by
  change diracZeroReal n ∈ negCorrelatedSetReal n
  rw [mem_negCorrelatedSetReal_iff, isNegCorrelated_iff]
  change (∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ x i) (Measure.dirac 0)) ∧
    ∀ ⦃i j : Fin n⦄, i ≠ j →
      Integrable (fun x : Fin n → ℝ ↦ x i * x j) (Measure.dirac 0) ∧
      ∫ x : Fin n → ℝ, x i * x j ∂Measure.dirac 0 ≤
        (∫ x : Fin n → ℝ, x i ∂Measure.dirac 0) * (∫ x : Fin n → ℝ, x j ∂Measure.dirac 0)
  refine ⟨fun i ↦ integrable_dirac (by simp), fun i j _ ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
  simp [integral_dirac]

/-- The radial scaling curve `t ↦ scaleLawReal μ t` is continuous in the weak topology on
`ProbabilityMeasure (Fin n → ℝ)`. -/
theorem continuous_scaleLawReal {n : ℕ} (μ : ProbabilityMeasure (Fin n → ℝ)) :
    Continuous (scaleLawReal μ) := by
  have hcont : Continuous (Function.uncurry fun (t : ℝ) (x : Fin n → ℝ) (i : Fin n) ↦ t * x i) :=
    continuous_pi fun i ↦ continuous_fst.mul ((continuous_apply i).comp continuous_snd)
  exact (ProbabilityMeasure.continuous_map_of_continuous_uncurry hcont).comp
    (continuous_id.prodMk continuous_const)

/-- Radial scaling by any `t ≥ 0` preserves negative association on `ℝ^n`. -/
theorem scaleLawReal_mem_negAssociatedSetReal {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ negAssociatedSetReal n)
    {t : ℝ} (ht : 0 ≤ t) :
    scaleLawReal μ t ∈ negAssociatedSetReal n := by
  rw [mem_negAssociatedSetReal_iff] at hμ ⊢
  have hmul : IsNegAssociated (fun i (x : Fin n → ℝ) ↦ t * x i) (μ : Measure (Fin n → ℝ)) :=
    hμ.const_mul_of_nonneg (fun _ ↦ ht)
  have hφ_meas : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ t * x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  refine hmul.of_map_eq (fun i ↦ (measurable_const.mul (measurable_pi_apply i)).aemeasurable)
    (fun i ↦ (measurable_pi_apply i).aemeasurable) fun S ↦ ?_
  have hS_meas : Measurable (fun (y : Fin n → ℝ) (i : S) ↦ y i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [scaleLawReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_map hS_meas hφ_meas]
  rfl

/-- Radial scaling by any `t ≥ 0` preserves negative correlation on `ℝ^n`. -/
theorem scaleLawReal_mem_negCorrelatedSetReal {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ negCorrelatedSetReal n)
    {t : ℝ} (_ht : 0 ≤ t) :
    scaleLawReal μ t ∈ negCorrelatedSetReal n := by
  rw [mem_negCorrelatedSetReal_iff, isNegCorrelated_iff] at hμ ⊢
  have hφ_meas : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ t * x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hcoord : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℝ ↦ y i) (scaleLawReal μ t : Measure (Fin n → ℝ)) ∧
        ∫ y : Fin n → ℝ, y i ∂(scaleLawReal μ t : Measure (Fin n → ℝ)) =
          t * ∫ x : Fin n → ℝ, x i ∂(μ : Measure (Fin n → ℝ)) := by
    intro i
    rw [scaleLawReal_def, ProbabilityMeasure.toMeasure_map]
    have hi : Integrable (fun x : Fin n → ℝ ↦ x i) (μ : Measure (Fin n → ℝ)) := hμ.1 i
    refine ⟨(integrable_map_measure (measurable_pi_apply i).aestronglyMeasurable
      hφ_meas.aemeasurable).mpr (hi.const_mul t), ?_⟩
    rw [integral_map hφ_meas.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    exact integral_const_mul t fun (x : Fin n → ℝ) ↦ x i
  refine ⟨fun i ↦ (hcoord i).1, fun i j hij ↦ ?_⟩
  have hprod_meas : Measurable (fun y : Fin n → ℝ ↦ y i * y j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  have hij_int : Integrable (fun x : Fin n → ℝ ↦ x i * x j) (μ : Measure (Fin n → ℝ)) :=
    (hμ.2 hij).1
  have hmul : (fun x : Fin n → ℝ ↦ (t * x i) * (t * x j)) = fun x ↦ t ^ 2 * (x i * x j) := by
    ext x; ring
  have hint_prod : Integrable (fun x : Fin n → ℝ ↦ (t * x i) * (t * x j))
      (μ : Measure (Fin n → ℝ)) := by rw [hmul]; exact hij_int.const_mul (t ^ 2)
  rw [scaleLawReal_def, ProbabilityMeasure.toMeasure_map]
  refine ⟨(integrable_map_measure hprod_meas.aestronglyMeasurable
    hφ_meas.aemeasurable).mpr hint_prod, ?_⟩
  rw [integral_map hφ_meas.aemeasurable hprod_meas.aestronglyMeasurable, hmul, integral_const_mul,
    ← ProbabilityMeasure.toMeasure_map, ← scaleLawReal_def, (hcoord i).2, (hcoord j).2]
  calc t ^ 2 * ∫ x : Fin n → ℝ, x i * x j ∂(μ : Measure (Fin n → ℝ))
      ≤ t ^ 2 * ((∫ x : Fin n → ℝ, x i ∂(μ : Measure (Fin n → ℝ))) *
          (∫ x : Fin n → ℝ, x j ∂(μ : Measure (Fin n → ℝ)))) :=
        mul_le_mul_of_nonneg_left (hμ.2 hij).2 (sq_nonneg t)
    _ = (t * ∫ x : Fin n → ℝ, x i ∂(μ : Measure (Fin n → ℝ))) *
          (t * ∫ x : Fin n → ℝ, x j ∂(μ : Measure (Fin n → ℝ))) := by ring

/-- Theorem 3 (part 2): the space of negatively associated distributions on `ℝ^n` is path
connected in the weak topology. -/
theorem isPathConnected_negAssociatedSetReal (n : ℕ) :
    IsPathConnected (negAssociatedSetReal n) :=
  isPathConnected_of_contraction (diracZeroReal_mem_negAssociatedSetReal n) fun μ hμ ↦
    ⟨scaleLawReal μ, continuous_scaleLawReal μ, scaleLawReal_zero μ, scaleLawReal_one μ,
      fun _ ht ↦ scaleLawReal_mem_negAssociatedSetReal hμ ht.1⟩

/-- Theorem 3 (part 1): the space of negatively correlated distributions on `ℝ^n` is path
connected in the weak topology. -/
theorem isPathConnected_negCorrelatedSetReal (n : ℕ) :
    IsPathConnected (negCorrelatedSetReal n) :=
  isPathConnected_of_contraction (diracZeroReal_mem_negCorrelatedSetReal n) fun μ hμ ↦
    ⟨scaleLawReal μ, continuous_scaleLawReal μ, scaleLawReal_zero μ, scaleLawReal_one μ,
      fun _ ht ↦ scaleLawReal_mem_negCorrelatedSetReal hμ ht.1⟩

/-! ### 3. Independent Bernoulli thinning and path connectedness on `{0, 1}^n` -/

private def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)
private lemma clampUnit_nonneg (t : ℝ) : 0 ≤ clampUnit t := le_max_left 0 _
private lemma clampUnit_le_one (t : ℝ) : clampUnit t ≤ 1 := max_le zero_le_one (min_le_left 1 t)
private lemma one_sub_clampUnit_nonneg (t : ℝ) : 0 ≤ 1 - clampUnit t :=
  sub_nonneg.mpr (clampUnit_le_one t)

/-- One-dimensional Bernoulli measure on `Bool` with parameter `max 0 (min 1 t)`. -/
def bernBoolMeasure (t : ℝ) : Measure Bool :=
  ENNReal.ofReal (max 0 (min 1 t)) • Measure.dirac true +
    ENNReal.ofReal (1 - max 0 (min 1 t)) • Measure.dirac false

instance instIsProbabilityMeasureBernBoolMeasure (t : ℝ) :
    IsProbabilityMeasure (bernBoolMeasure t) where
  measure_univ := by
    simp only [bernBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    change ENNReal.ofReal (clampUnit t) + ENNReal.ofReal (1 - clampUnit t) = 1
    rw [← ENNReal.ofReal_add (clampUnit_nonneg t) (one_sub_clampUnit_nonneg t),
      add_sub_cancel, ENNReal.ofReal_one]

private def diracBool {n : ℕ} (u₀ : Fin n → Bool) : ProbabilityMeasure (Fin n → Bool) :=
  ⟨Measure.dirac u₀, inferInstance⟩

/-- Product Bernoulli(`max 0 (min 1 t)`) probability measure on `Fin n → Bool`. -/
def bernProdBool (n : ℕ) (t : ℝ) : ProbabilityMeasure (Fin n → Bool) :=
  ⟨Measure.pi fun _ : Fin n ↦ bernBoolMeasure t, inferInstance⟩

theorem bernProdBool_def (n : ℕ) (t : ℝ) :
    bernProdBool n t = ⟨Measure.pi fun _ : Fin n ↦ bernBoolMeasure t, inferInstance⟩ := by rfl

private lemma toMeasure_bernProdBool (n : ℕ) (t : ℝ) :
    (bernProdBool n t : Measure (Fin n → Bool)) = Measure.pi fun _ : Fin n ↦ bernBoolMeasure t :=
  rfl

private lemma bernBoolMeasure_singleton_true (t : ℝ) :
    (bernBoolMeasure t {true}).toReal = clampUnit t := by
  simp only [bernBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_singleton, Pi.one_apply,
    Pi.single_apply, Bool.false_eq_true, reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
  exact ENNReal.toReal_ofReal (clampUnit_nonneg t)

private lemma bernBoolMeasure_singleton_false (t : ℝ) :
    (bernBoolMeasure t {false}).toReal = 1 - clampUnit t := by
  simp only [bernBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_singleton, Pi.one_apply,
    Pi.single_apply, Bool.true_eq_false, reduceIte, smul_eq_mul, mul_one, mul_zero, zero_add]
  exact ENNReal.toReal_ofReal (one_sub_clampUnit_nonneg t)

/-- Explicit point-mass formula for `bernProdBool n t` on `Fin n → Bool`. -/
theorem bernProdBool_toMassVector (n : ℕ) (t : ℝ) (u : Fin n → Bool) :
    (bernProdBool n t).toMassVector u =
      ∏ i : Fin n, if u i then max 0 (min 1 t) else 1 - max 0 (min 1 t) := by
  rw [ProbabilityMeasure.toMassVector_apply, Measure.real_def, toMeasure_bernProdBool]
  have hsing : ({u} : Set (Fin n → Bool)) = Set.pi Set.univ fun i ↦ {u i} := by
    ext v; simp [funext_iff]
  rw [hsing, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hui : u i
  · simp [bernBoolMeasure_singleton_false, clampUnit]
  · simp [bernBoolMeasure_singleton_true, clampUnit]

private lemma diracBool_toMassVector {n : ℕ} (u₀ u : Fin n → Bool) :
    (diracBool u₀).toMassVector u = if u = u₀ then 1 else 0 := by
  rw [ProbabilityMeasure.toMassVector_apply, Measure.real_def]
  by_cases hu : u = u₀
  · subst hu; simp [diracBool]
  · simp [diracBool, hu, Measure.dirac_apply' _ (measurableSet_singleton u),
      Set.indicator_of_notMem, Ne.symm hu]

private lemma bernProdBool_eq_dirac_const (n : ℕ) (b : Bool) (t : ℝ)
    (ht : ∀ c : Bool, (if c then max 0 (min 1 t) else 1 - max 0 (min 1 t)) =
      if c = b then 1 else 0) :
    bernProdBool n t = diracBool (fun _ ↦ b) := by
  apply ProbabilityMeasure.toMassVector_injective
  ext u
  rw [bernProdBool_toMassVector, diracBool_toMassVector]
  by_cases hu : u = fun _ ↦ b
  · subst hu; simp [ht]
  · have hex : ∃ i : Fin n, u i ≠ b := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    rcases hex with ⟨i, hi⟩
    simp only [hu, reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ht, hi])

/-- At `t = 1`, `bernProdBool n 1` is the Dirac mass at the all-`true` configuration. -/
@[simp]
theorem bernProdBool_one (n : ℕ) :
    bernProdBool n 1 = ⟨Measure.dirac (fun _ ↦ true), inferInstance⟩ :=
  bernProdBool_eq_dirac_const n true 1 fun c ↦ by cases c <;> norm_num

/-- At `t = 0`, `bernProdBool n 0` is the Dirac mass at the all-`false` configuration. -/
@[simp]
theorem bernProdBool_zero (n : ℕ) :
    bernProdBool n 0 = ⟨Measure.dirac (fun _ ↦ false), inferInstance⟩ :=
  bernProdBool_eq_dirac_const n false 0 fun c ↦ by cases c <;> norm_num

/-- The product Bernoulli law `bernProdBool n t` is negatively associated. -/
theorem bernProdBool_mem_negAssociatedSetBool (n : ℕ) (t : ℝ) :
    bernProdBool n t ∈ negAssociatedSetBool n := by
  rw [mem_negAssociatedSetBool_iff, toMeasure_bernProdBool]
  exact (iIndepFun_pi fun _ ↦ aemeasurable_id).isNegAssociated fun i ↦
    (measurable_pi_apply i).aemeasurable

/-- The product Bernoulli law `bernProdBool n t` is negatively correlated. -/
theorem bernProdBool_mem_negCorrelatedSetBool (n : ℕ) (t : ℝ) :
    bernProdBool n t ∈ negCorrelatedSetBool n :=
  negAssociatedSetBool_subset_negCorrelatedSetBool n (bernProdBool_mem_negAssociatedSetBool n t)

/-- Independent Bernoulli(`t`) coordinatewise thinning of `μ` on `{0, 1}^n`: for `X ~ μ` and
independent `U ~ bernProdBool n t`, `thinBool μ t` is the law of `i ↦ X i && U i`. -/
def thinBool {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (t : ℝ) :
    ProbabilityMeasure (Fin n → Bool) :=
  (ProbabilityMeasure.prod μ (bernProdBool n t)).map fun p i ↦ p.1 i && p.2 i

theorem thinBool_def {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (t : ℝ) :
    thinBool μ t =
      (ProbabilityMeasure.prod μ (bernProdBool n t)).map fun p i ↦ p.1 i && p.2 i := by rfl

private lemma toMassVector_map_prod {n : ℕ} (μ ν : ProbabilityMeasure (Fin n → Bool))
    (φ : (Fin n → Bool) × (Fin n → Bool) → Fin n → Bool) (z : Fin n → Bool) :
    ((ProbabilityMeasure.prod μ ν).map φ).toMassVector z =
      ∑ x : Fin n → Bool, ∑ u : Fin n → Bool,
        if φ (x, u) = z then μ.toMassVector x * ν.toMassVector u else 0 := by
  rw [ProbabilityMeasure.toMassVector_apply, Measure.real_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]
  have hpre : φ ⁻¹' {z} =
      ⋃ p ∈ Finset.univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ φ p = z), {p} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun h ↦ ⟨p, h, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact hq⟩
  rw [hpre, measure_biUnion_finset (fun p _ q _ hpq ↦ Set.disjoint_singleton.mpr hpq)
    (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum]
  · simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hp : φ (x, u) = z
    · have hsing : ({(x, u)} : Set ((Fin n → Bool) × (Fin n → Bool))) = {x} ×ˢ {u} := by
        ext q; simp [Prod.ext_iff]
      simp only [hp, reduceIte]
      rw [hsing, ProbabilityMeasure.toMeasure_prod, Measure.prod_prod, ENNReal.toReal_mul,
        ProbabilityMeasure.toMassVector_apply, ProbabilityMeasure.toMassVector_apply,
        Measure.real_def, Measure.real_def]
    · simp only [hp, reduceIte]
  · intro _ _; exact measure_ne_top _ _

/-- Explicit simplex-coordinate formula for `thinBool μ t` on `Fin n → Bool`. -/
theorem thinBool_toMassVector {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (t : ℝ)
    (z : Fin n → Bool) :
    (thinBool μ t).toMassVector z =
      ∑ x : Fin n → Bool, ∑ u : Fin n → Bool,
        if (fun i ↦ x i && u i) = z then
          μ.toMassVector x * (bernProdBool n t).toMassVector u
        else 0 :=
  toMassVector_map_prod μ (bernProdBool n t) (fun p i ↦ p.1 i && p.2 i) z

private lemma thinBool_toMassVector_of_bernProdBool_eq_dirac {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → Bool)) (t : ℝ) (u₀ z : Fin n → Bool)
    (hb : bernProdBool n t = diracBool u₀) :
    (thinBool μ t).toMassVector z =
      ∑ x : Fin n → Bool, if (fun i ↦ x i && u₀ i) = z then μ.toMassVector x else 0 := by
  rw [thinBool_toMassVector, hb]
  simp_rw [diracBool_toMassVector, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsum : ∀ u : Fin n → Bool,
      (if (fun i ↦ x i && u i) = z then if u = u₀ then μ.toMassVector x else 0 else 0) =
        if u = u₀ then (if (fun i ↦ x i && u₀ i) = z then μ.toMassVector x else 0) else 0 := by
    intro u; by_cases hu : u = u₀ <;> simp [hu]
  simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]

/-- At `t = 1`, Bernoulli thinning leaves `μ` unchanged. -/
@[simp]
theorem thinBool_one {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) :
    thinBool μ 1 = μ := by
  apply ProbabilityMeasure.toMassVector_injective
  ext z
  rw [thinBool_toMassVector_of_bernProdBool_eq_dirac μ 1 (fun _ ↦ true) z (bernProdBool_one n)]
  simp only [Bool.and_true, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]

/-- At `t = 0`, Bernoulli thinning collapses `μ` to the Dirac mass at `fun _ ↦ false`. -/
@[simp]
theorem thinBool_zero {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) :
    thinBool μ 0 = ⟨Measure.dirac (fun _ ↦ false), inferInstance⟩ := by
  change thinBool μ 0 = diracBool (fun _ ↦ false)
  apply ProbabilityMeasure.toMassVector_injective
  ext z
  rw [thinBool_toMassVector_of_bernProdBool_eq_dirac μ 0 (fun _ ↦ false) z (bernProdBool_zero n),
    diracBool_toMassVector]
  by_cases hz : z = (fun _ ↦ false)
  · subst hz; simp only [Bool.and_false, reduceIte]; exact ProbabilityMeasure.sum_toMassVector μ
  · simp only [Bool.and_false, hz, Ne.symm hz, reduceIte, Finset.sum_const_zero]

/-- The Dirac mass at `fun _ ↦ false` on `Fin n → Bool` is negatively associated. -/
theorem diracFalseBool_mem_negAssociatedSetBool (n : ℕ) :
    (⟨Measure.dirac (fun _ ↦ false), inferInstance⟩ : ProbabilityMeasure (Fin n → Bool)) ∈
      negAssociatedSetBool n := by
  change diracBool (fun _ ↦ false) ∈ negAssociatedSetBool n
  rw [mem_negAssociatedSetBool_iff]
  exact isNegAssociated_dirac (fun _ : Fin n ↦ false)

/-- The Dirac mass at `fun _ ↦ false` on `Fin n → Bool` is negatively correlated. -/
theorem diracFalseBool_mem_negCorrelatedSetBool (n : ℕ) :
    (⟨Measure.dirac (fun _ ↦ false), inferInstance⟩ : ProbabilityMeasure (Fin n → Bool)) ∈
      negCorrelatedSetBool n :=
  negAssociatedSetBool_subset_negCorrelatedSetBool n (diracFalseBool_mem_negAssociatedSetBool n)

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The Bernoulli thinning curve `t ↦ thinBool μ t` is continuous in the weak topology on
`ProbabilityMeasure (Fin n → Bool)`. -/
theorem continuous_thinBool {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) :
    Continuous (thinBool μ) := by
  rw [ProbabilityMeasure.isEmbedding_toMassVector.continuous_iff]
  refine continuous_pi fun z ↦ ?_
  dsimp only [Function.comp_def]
  have hform : (fun t : ℝ ↦ (thinBool μ t).toMassVector z) =
      fun t : ℝ ↦ ∑ x : Fin n → Bool, ∑ u : Fin n → Bool,
        if (fun i ↦ x i && u i) = z then
          μ.toMassVector x *
            ∏ i : Fin n, if u i then max 0 (min 1 t) else 1 - max 0 (min 1 t)
        else 0 := by
    ext t; rw [thinBool_toMassVector]; simp only [bernProdBool_toMassVector]
  rw [hform]
  refine continuous_sum_finset _ _ fun x _ ↦ continuous_sum_finset _ _ fun u _ ↦ ?_
  by_cases hxu : (fun i ↦ x i && u i) = z
  · simp only [hxu, reduceIte]
    refine continuous_const.mul (continuous_prod_finset _ _ fun i _ ↦ ?_)
    cases hui : u i <;> simp only [Bool.false_eq_true, reduceIte] <;> fun_prop
  · simp only [hxu, reduceIte]; fun_prop

/-- Independent Bernoulli thinning preserves negative association on `Fin n → Bool`. -/
theorem thinBool_mem_negAssociatedSetBool {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} (hμ : μ ∈ negAssociatedSetBool n) (t : ℝ) :
    thinBool μ t ∈ negAssociatedSetBool n := by
  rw [mem_negAssociatedSetBool_iff] at hμ ⊢
  have hbern : IsNegAssociated (fun i (u : Fin n → Bool) ↦ u i)
      (bernProdBool n t : Measure (Fin n → Bool)) :=
    mem_negAssociatedSetBool_iff.mp (bernProdBool_mem_negAssociatedSetBool n t)
  have hprod := hμ.prod hbern (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (fun i ↦ (measurable_pi_apply i).aemeasurable)
  rw [← ProbabilityMeasure.toMeasure_prod] at hprod
  let S : Fin n → Finset (Fin n ⊕ Fin n) := fun i ↦ {Sum.inl i, Sum.inr i}
  have hS : Pairwise (Disjoint on S) := fun i j hij ↦ by simp [S, Finset.disjoint_left, hij]
  let h : ∀ k : Fin n, ((s : S k) → Sum.elim (fun _ ↦ Bool) (fun _ ↦ Bool) s.1) → Bool :=
    fun k v ↦ v ⟨Sum.inl k, by simp [S]⟩ && v ⟨Sum.inr k, by simp [S]⟩
  have hh_mono : ∀ k : Fin n, Monotone (h k) := by
    intro k v₁ v₂ hv
    have h1 := hv ⟨Sum.inl k, by simp [S]⟩
    have h2 := hv ⟨Sum.inr k, by simp [S]⟩
    dsimp [h]
    cases ha : v₁ ⟨Sum.inl k, by simp [S]⟩ <;> cases hb : v₂ ⟨Sum.inl k, by simp [S]⟩ <;>
      cases hc : v₁ ⟨Sum.inr k, by simp [S]⟩ <;> cases hd : v₂ ⟨Sum.inr k, by simp [S]⟩ <;>
      simp_all
  have hfin : ∀ k : Fin n, Finite ((s : S k) → Sum.elim (fun _ ↦ Bool) (fun _ ↦ Bool) s.1) := by
    intro k
    have : ∀ s : S k, Finite (Sum.elim (fun _ ↦ Bool) (fun _ ↦ Bool) s.1) := by
      rintro ⟨_ | _, _⟩ <;> exact Bool.instFinite
    exact Pi.finite
  have hsing : ∀ k : Fin n,
      MeasurableSingletonClass ((s : S k) → Sum.elim (fun _ ↦ Bool) (fun _ ↦ Bool) s.1) := by
    intro k
    have h1 : ∀ s : S k,
        MeasurableSingletonClass (Sum.elim (fun _ ↦ Bool) (fun _ ↦ Bool) s.1) := by
      rintro ⟨_ | _, _⟩ <;> exact Bool.instMeasurableSingletonClass
    exact @Pi.instMeasurableSingletonClass _ _ _ inferInstance h1
  have hh_meas : ∀ k : Fin n, Measurable (h k) := fun k ↦
    @measurable_of_finite _ _ _ _ (hfin k) (hsing k) (h k)
  have hcomp : IsNegAssociated
      (fun k (p : (Fin n → Bool) × (Fin n → Bool)) ↦ p.1 k && p.2 k)
      (ProbabilityMeasure.prod μ (bernProdBool n t) :
        Measure ((Fin n → Bool) × (Fin n → Bool))) :=
    hprod.comp_disjoint_monotone hS h hh_mono hh_meas
  refine hcomp.of_map_eq (fun _ ↦ (measurable_of_finite _).aemeasurable)
    (fun i ↦ (measurable_pi_apply i).aemeasurable) fun T ↦ ?_
  rw [thinBool_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  rfl

private lemma marginalOneBool_bernProdBool (n : ℕ) (t : ℝ) (i : Fin n) :
    marginalOneBool (bernProdBool n t) i = clampUnit t := by
  rw [marginalOneBool_def, Measure.real_def, toMeasure_bernProdBool]
  have hset : ({u : Fin n → Bool | u i = true} : Set (Fin n → Bool)) =
      Set.pi Set.univ fun k ↦ if k = i then {true} else Set.univ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun hi k ↦ ?_, fun h ↦ by simpa using h i⟩
    split_ifs with hki
    · subst hki; exact hi
    · exact Set.mem_univ _
  rw [hset, Measure.pi_pi, ENNReal.toReal_prod]
  have hterm : ∀ k : Fin n,
      (bernBoolMeasure t (if k = i then {true} else Set.univ)).toReal =
        if k = i then clampUnit t else 1 := fun k ↦ by
    split_ifs with hki
    · exact bernBoolMeasure_singleton_true t
    · rw [measure_univ, ENNReal.toReal_one]
  rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, reduceIte]

private lemma marginalTwoBool_bernProdBool (n : ℕ) (t : ℝ) {i j : Fin n} (hij : i ≠ j) :
    marginalTwoBool (bernProdBool n t) i j = clampUnit t * clampUnit t := by
  rw [marginalTwoBool_def, Measure.real_def, toMeasure_bernProdBool]
  have hset : ({u : Fin n → Bool | u i = true ∧ u j = true} : Set (Fin n → Bool)) =
      Set.pi Set.univ fun k ↦ if k = i ∨ k = j then {true} else Set.univ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨?_, fun h ↦ ⟨by simpa using h i, by simpa using h j⟩⟩
    rintro ⟨hi, hj⟩ k
    split_ifs with h
    · rcases h with rfl | rfl <;> simp [hi, hj]
    · trivial
  rw [hset, Measure.pi_pi, ENNReal.toReal_prod]
  have hterm : ∀ k : Fin n,
      (bernBoolMeasure t (if k = i ∨ k = j then {true} else Set.univ)).toReal =
        (if k = i then clampUnit t else 1) * (if k = j then clampUnit t else 1) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp only [true_or, reduceIte, mul_one, hij]
      exact bernBoolMeasure_singleton_true t
    · by_cases hkj : k = j
      · subst hkj
        simp only [or_true, reduceIte, hki, one_mul]
        exact bernBoolMeasure_singleton_true t
      · simp only [hki, hkj, or_self, reduceIte, mul_one]
        rw [measure_univ, ENNReal.toReal_one]
  rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.prod_ite_eq']
  simp only [Finset.mem_univ, reduceIte]

private lemma sum_filter_thinBool_toMassVector {n : ℕ}
    (μ : ProbabilityMeasure (Fin n → Bool)) (t : ℝ)
    (P : (Fin n → Bool) → Bool)
    (hP : ∀ x u : Fin n → Bool, P (fun i ↦ x i && u i) = (P x && P u)) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ P z = true),
        (thinBool μ t).toMassVector z) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ P x = true), μ.toMassVector x) *
        (∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool ↦ P u = true),
          (bernProdBool n t).toMassVector u) := by
  let w (x u : Fin n → Bool) : ℝ := μ.toMassVector x * (bernProdBool n t).toMassVector u
  simp_rw [thinBool_toMassVector, Finset.sum_filter]
  have hinner (x u : Fin n → Bool) :
      (∑ z : Fin n → Bool, if P z = true then
        if (fun k ↦ x k && u k) = z then w x u else 0 else 0) =
        if P x = true ∧ P u = true then w x u else 0 := by
    have hrew : ∀ z : Fin n → Bool,
        (if P z = true then if (fun k ↦ x k && u k) = z then w x u else 0 else 0) =
          if z = (fun k ↦ x k && u k) then
            if P (fun k ↦ x k && u k) = true then w x u else 0
          else 0 := by
      intro z; by_cases hzeq : z = (fun k ↦ x k && u k)
      · subst hzeq; simp
      · simp [hzeq, Ne.symm hzeq]
    simp_rw [hrew, Finset.sum_ite_eq']
    simp [hP x u, Bool.and_eq_true]
  calc ∑ z : Fin n → Bool,
        (if P z = true then ∑ x : Fin n → Bool, ∑ u : Fin n → Bool,
          if (fun k ↦ x k && u k) = z then w x u else 0 else 0)
      = ∑ x : Fin n → Bool, ∑ u : Fin n → Bool, ∑ z : Fin n → Bool,
          (if P z = true then if (fun k ↦ x k && u k) = z then w x u else 0 else 0) := by
        trans ∑ z : Fin n → Bool, ∑ x : Fin n → Bool, ∑ u : Fin n → Bool,
            (if P z = true then if (fun k ↦ x k && u k) = z then w x u else 0 else 0)
        · exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ x : Fin n → Bool, ∑ u : Fin n → Bool,
          if P x = true ∧ P u = true then w x u else 0 :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ hinner x u
    _ = (∑ x : Fin n → Bool, if P x = true then μ.toMassVector x else 0) *
          (∑ u : Fin n → Bool, if P u = true then (bernProdBool n t).toMassVector u else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hx : P x = true <;> by_cases hu : P u = true <;> simp [w, hx, hu]

/-- One-dimensional marginals of `thinBool μ t` scale by `max 0 (min 1 t)`. -/
theorem marginalOneBool_thinBool {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (t : ℝ)
    (i : Fin n) :
    marginalOneBool (thinBool μ t) i = max 0 (min 1 t) * marginalOneBool μ i := by
  rw [marginalOneBool_eq_sum_toMassVector,
    sum_filter_thinBool_toMassVector μ t (fun z ↦ z i) (fun _ _ ↦ rfl),
    ← marginalOneBool_eq_sum_toMassVector, ← marginalOneBool_eq_sum_toMassVector,
    marginalOneBool_bernProdBool, clampUnit, mul_comm]

/-- Pairwise marginals of `thinBool μ t` for distinct coordinates `i ≠ j` scale by
`(max 0 (min 1 t)) ^ 2`. -/
theorem marginalTwoBool_thinBool {n : ℕ} (μ : ProbabilityMeasure (Fin n → Bool)) (t : ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    marginalTwoBool (thinBool μ t) i j = (max 0 (min 1 t)) ^ 2 * marginalTwoBool μ i j := by
  have hP : ∀ x u : Fin n → Bool,
      ((fun k ↦ x k && u k) i && (fun k ↦ x k && u k) j) =
        ((x i && x j) && (u i && u j)) := by
    intro x u; dsimp only
    cases x i <;> cases x j <;> cases u i <;> cases u j <;> rfl
  have hrew : ∀ ν : ProbabilityMeasure (Fin n → Bool),
      marginalTwoBool ν i j =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool ↦ (z i && z j) = true),
          ν.toMassVector z := by
    intro ν; rw [marginalTwoBool_eq_sum_toMassVector]; simp only [Bool.and_eq_true]
  rw [hrew (thinBool μ t), sum_filter_thinBool_toMassVector μ t (fun z ↦ z i && z j) hP,
    ← hrew μ, ← hrew (bernProdBool n t), marginalTwoBool_bernProdBool n t hij, clampUnit]
  ring

/-- Independent Bernoulli thinning preserves negative correlation on `Fin n → Bool`. -/
theorem thinBool_mem_negCorrelatedSetBool {n : ℕ}
    {μ : ProbabilityMeasure (Fin n → Bool)} (hμ : μ ∈ negCorrelatedSetBool n) (t : ℝ) :
    thinBool μ t ∈ negCorrelatedSetBool n := by
  rw [mem_negCorrelatedSetBool_iff_marginal] at hμ ⊢
  intro i j hij
  rw [marginalTwoBool_thinBool μ t hij, marginalOneBool_thinBool μ t i,
    marginalOneBool_thinBool μ t j]
  calc (max 0 (min 1 t)) ^ 2 * marginalTwoBool μ i j
      ≤ (max 0 (min 1 t)) ^ 2 * (marginalOneBool μ i * marginalOneBool μ j) :=
        mul_le_mul_of_nonneg_left (hμ i j hij) (sq_nonneg _)
    _ = (max 0 (min 1 t) * marginalOneBool μ i) * (max 0 (min 1 t) * marginalOneBool μ j) := by
        ring

/-- Theorem 3 (part 4): the space of negatively associated distributions on the Boolean cube
`{0, 1}^n` (`Fin n → Bool`) is path connected in the weak topology. -/
theorem isPathConnected_negAssociatedSetBool (n : ℕ) :
    IsPathConnected (negAssociatedSetBool n) :=
  isPathConnected_of_contraction (diracFalseBool_mem_negAssociatedSetBool n) fun μ hμ ↦
    ⟨thinBool μ, continuous_thinBool μ, thinBool_zero μ, thinBool_one μ,
      fun _ _ ↦ thinBool_mem_negAssociatedSetBool hμ _⟩

/-- Theorem 3 (part 3): the space of negatively correlated distributions on the Boolean cube
`{0, 1}^n` (`Fin n → Bool`) is path connected in the weak topology. -/
theorem isPathConnected_negCorrelatedSetBool (n : ℕ) :
    IsPathConnected (negCorrelatedSetBool n) :=
  isPathConnected_of_contraction (diracFalseBool_mem_negCorrelatedSetBool n) fun μ hμ ↦
    ⟨thinBool μ, continuous_thinBool μ, thinBool_zero μ, thinBool_one μ,
      fun _ _ ↦ thinBool_mem_negCorrelatedSetBool hμ _⟩

/-! ### 4. Combined Theorem 3 -/

/-- Theorem 3 of Root and Kon (`arXiv:2304.09737v1`): the spaces of negatively correlated and
negatively associated distributions on `ℝ^n` and on the Boolean cube `{0, 1}^n` (`Fin n → Bool`)
are all path connected in the weak topology. -/
theorem theorem_weak_pathConnected (n : ℕ) :
    IsPathConnected (negCorrelatedSetReal n) ∧
    IsPathConnected (negAssociatedSetReal n) ∧
    IsPathConnected (negCorrelatedSetBool n) ∧
    IsPathConnected (negAssociatedSetBool n) :=
  ⟨isPathConnected_negCorrelatedSetReal n,
   isPathConnected_negAssociatedSetReal n,
   isPathConnected_negCorrelatedSetBool n,
   isPathConnected_negAssociatedSetBool n⟩

end Papers.arxiv_2304_09737
