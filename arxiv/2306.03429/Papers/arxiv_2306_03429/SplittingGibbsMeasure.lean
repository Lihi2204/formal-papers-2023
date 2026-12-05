module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2306_03429.HardCoreModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-!
# Splitting Gibbs Measures, DLR Equations, and Alternating Boundary Fields

This module constructs Splitting Gibbs Measures (SGMs) for the two-state Hard-Core model on
`HalfTree` via the Ionescu–Tulcea trajectory measure over tree levels, proves cylinder-measure
uniqueness and injectivity in the boundary field, verifies the DLR specification equation
(Definitions 1 and 2), and formalizes alternating `(m, r)` boundary fields.

## Main declarations

* `Papers.arxiv_2306_03429.splittingGibbsMeasure`,
  `Papers.arxiv_2306_03429.splittingGibbsMeasure_cylinder`,
  `Papers.arxiv_2306_03429.splittingGibbsMeasure_unique`,
  `Papers.arxiv_2306_03429.splittingGibbsMeasure_injective`: Ionescu–Tulcea projective-limit
  Splitting Gibbs Measure, uniqueness, and injectivity in the boundary field.
* `Papers.arxiv_2306_03429.hcSpecPartition`, `Papers.arxiv_2306_03429.hcSpecKernel`,
  `Papers.arxiv_2306_03429.IsHCGibbsMeasure`,
  `Papers.arxiv_2306_03429.splittingGibbsMeasure_dlr`,
  `Papers.arxiv_2306_03429.splittingGibbsMeasure_isHCGibbsMeasure`: finite-volume Hard-Core
  specification and DLR equation.
* `Papers.arxiv_2306_03429.IsTranslationInvariantField`,
  `Papers.arxiv_2306_03429.IsTranslationInvariantMeasure`,
  `Papers.arxiv_2306_03429.altColor`, `Papers.arxiv_2306_03429.altColor_zero_zero`,
  `Papers.arxiv_2306_03429.altField`, `Papers.arxiv_2306_03429.isBoundaryField_altField`,
  `Papers.arxiv_2306_03429.isTranslationInvariantField_altField_iff`,
  `Papers.arxiv_2306_03429.altField_injective`: alternating `(m, r)` boundary fields and their
  non-translation-invariance criterion.

## Source correspondence

Formalizes Section 1 (Definition 1, Definition 2) and Section 2 (eq. `\label{e4}`, alternating
boundary conditions) of `arXiv:2306.03429v1` (`HC-2-AGM.tex`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_03429

/-! ### Projective Limit Splitting Gibbs Measure via Ionescu–Tulcea -/

/-- One-step transition weight from `halfSphere k n` config `τ` to `halfSphere k (n + 1)` `ω`. -/
noncomputable def halfTransWeight (k n : ℕ) (lam : ℝ) (z : HalfTree k → ℝ)
    (τ : halfSphere k n → Bool) (ω : halfSphere k (n + 1) → Bool) : ℝ :=
  ∏ x : halfSphere k n,
    if τ x then
      if ∀ i : Fin k, ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ = false then 1 else 0
    else
      ∏ i : Fin k,
        (if ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ then lam * z (i :: x.1) else 1) /
          (1 + lam * z (i :: x.1))

/-- Definitional expansion of `halfTransWeight`. -/
theorem halfTransWeight_def (k n : ℕ) (lam : ℝ) (z : HalfTree k → ℝ)
    (τ : halfSphere k n → Bool) (ω : halfSphere k (n + 1) → Bool) :
    halfTransWeight k n lam z τ ω =
      ∏ x : halfSphere k n,
        if τ x then
          if ∀ i : Fin k, ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ = false then 1 else 0
        else
          ∏ i : Fin k,
            (if ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ then lam * z (i :: x.1) else 1) /
              (1 + lam * z (i :: x.1)) := by
  rfl

private lemma halfTransWeight_nonneg {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z)
    (τ : halfSphere k n → Bool) (ω : halfSphere k (n + 1) → Bool) :
    0 ≤ halfTransWeight k n lam z τ ω := by
  have ⟨hz_pos, _⟩ := (isBoundaryField_iff k lam z).1 hz
  refine Finset.prod_nonneg fun x _ ↦ ?_
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · refine Finset.prod_nonneg fun i _ ↦ div_nonneg ?_ ?_
    · split_ifs
      · exact (mul_pos hlam (hz_pos _)).le
      · exact zero_le_one
    · linarith [mul_pos hlam (hz_pos (i :: x.1))]

private lemma sum_halfTransWeight_eq_one {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) (τ : halfSphere k n → Bool) :
    ∑ ω : halfSphere k (n + 1) → Bool, halfTransWeight k n lam z τ ω = 1 := by
  have ⟨hz_pos, _⟩ := (isBoundaryField_iff k lam z).1 hz
  rw [← (sphereConfigEquiv k n).sum_comp]
  simp_rw [halfTransWeight, sphereConfigEquiv_apply]
  rw [← Fintype.prod_sum (fun (x : halfSphere k n) (g : Fin k → Bool) ↦
    if τ x = true then if ∀ i : Fin k, g i = false then 1 else 0
    else ∏ i : Fin k, (if g i = true then lam * z (i :: x.1) else 1) / (1 + lam * z (i :: x.1)))]
  refine Finset.prod_eq_one fun x _ ↦ ?_
  cases hτ : τ x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) ↦
      (if b = true then lam * z (i :: x.1) else 1) / (1 + lam * z (i :: x.1)))]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hpos : 0 < 1 + lam * z (i :: x.1) := by linarith [mul_pos hlam (hz_pos (i :: x.1))]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← add_div, add_comm, div_self hpos.ne']
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single (fun _ : Fin k ↦ false)]
    · simp
    · intro g _ hne
      have hnot : ¬ (∀ i : Fin k, g i = false) := fun hall ↦ hne (funext hall)
      simp only [hnot, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma halfMuWeight_extendConfig_eq_mul_trans {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z)
    (σ : halfBall k n → Bool) (ω : halfSphere k (n + 1) → Bool) :
    halfMuWeight k (n + 1) lam z (extendConfig σ ω) =
      halfMuWeight k n lam z σ *
        halfTransWeight k n lam z
          (fun x ↦ σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩) ω := by
  have ⟨hz_pos, hz_eq⟩ := (isBoundaryField_iff k lam z).1 hz
  rw [halfMuWeight_def, halfMuWeight_def, halfPartitionFn_succ hz, div_mul_eq_mul_div,
    div_eq_div_iff
      (mul_ne_zero (halfPartitionFn_pos hlam hz).ne'
        (Finset.prod_pos fun x _ ↦ inv_pos.2 (hz_pos x)).ne')
      (halfPartitionFn_pos hlam hz).ne']
  suffices h : halfConfigWeight k (n + 1) lam z (extendConfig σ ω) =
      halfConfigWeight k n lam z σ * (∏ x ∈ halfSphere k n, (z x)⁻¹) *
        halfTransWeight k n lam z (fun x ↦ σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩) ω by
    rw [h]; ring
  by_cases hσ : IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ
  · simp only [halfConfigWeight_def, hσ, ↓reduceIte, isAdmissibleOn_extendConfig]
    rw [mul_assoc, mul_assoc]
    have hprod_eq :
        (∏ x : halfSphere k n,
            if σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ then z x.1 else 1) *
          ((∏ x ∈ halfSphere k n, (z x)⁻¹) *
            halfTransWeight k n lam z
              (fun x ↦ σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩) ω) =
          ∏ x : halfSphere k n,
            if (σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true →
                ∀ i : Fin k, ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ = false) then
              ∏ i : Fin k,
                if ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ then lam * z (i :: x.1) else 1
            else 0 := by
      rw [← Finset.prod_coe_sort (halfSphere k n), halfTransWeight,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      cases hσx : σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, false_implies]
        have hzx := hz_eq x.1
        rw [prod_halfSucc_eq_fin, Finset.prod_inv_distrib] at hzx
        rw [hzx, inv_inv, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hpos : 0 < 1 + lam * z (i :: x.1) := by linarith [mul_pos hlam (hz_pos (i :: x.1))]
        exact mul_div_cancel₀ _ hpos.ne'
      · simp only [↓reduceIte, true_implies]
        rw [← mul_assoc, mul_inv_cancel₀ (hz_pos x.1).ne', one_mul]
        split_ifs with hall
        · exact (Finset.prod_eq_one fun i _ ↦ by simp [hall i]).symm
        · rfl
    rw [hprod_eq]
    by_cases hcond : ∀ x : halfSphere k n,
        σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true →
          ∀ i : Fin k, ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ = false
    · simp only [eq_true hcond, true_and, ↓reduceIte, occupiedCount_extendConfig,
        pow_add, pow_occupiedCount_eq_prod, mul_assoc]
      congr 1
      have htail : (∏ x : halfSphere k (n + 1),
          if extendConfig σ ω ⟨x.1, halfSphere_subset_halfBall k (n + 1) x.2⟩ then z x.1 else 1) =
          ∏ x : halfSphere k (n + 1), if ω x then z x.1 else 1 :=
        Finset.prod_congr rfl fun x _ ↦ by rw [extendConfig_of_mem_halfSphere]
      rw [htail, prod_halfSphere_succ, prod_halfSphere_succ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp only [eq_true (hcond x), ↓reduceIte, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ <;> simp
    · have hnot : ¬ (True ∧ ∀ x : halfSphere k n,
          σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true →
            ∀ i : Fin k, ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ = false) := fun h ↦ hcond h.2
      simp only [hnot, ↓reduceIte]
      push Not at hcond
      rcases hcond with ⟨x₀, hσx₀, i₀, hωi₀⟩
      have hzero : (∏ x : halfSphere k n,
          if (σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true →
              ∀ i : Fin k, ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ = false) then
            ∏ i : Fin k,
              if ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ then lam * z (i :: x.1) else 1
          else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
        have hnotx : ¬ (σ ⟨x₀.1, halfSphere_subset_halfBall k n x₀.2⟩ = true →
            ∀ i : Fin k, ω ⟨i :: x₀.1, mem_halfSphere_cons x₀.2 i⟩ = false) :=
          fun h ↦ hωi₀ (h hσx₀ i₀)
        simp only [hnotx, ↓reduceIte]
      rw [hzero, mul_zero]
  · have hnot : ¬ IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ ω) :=
      fun hadm ↦ hσ ((isAdmissibleOn_extendConfig σ ω).1 hadm).1
    simp only [halfConfigWeight_def, hσ, hnot, ↓reduceIte, zero_mul]

/-- Discrete measure on `Y` assigning mass `ENNReal.ofReal (w y)` to each point `y`. -/
noncomputable def finWeightMeasure {Y : Type*} [MeasurableSpace Y] (w : Y → ℝ) : Measure Y :=
  Measure.sum fun y : Y ↦ ENNReal.ofReal (w y) • Measure.dirac y

/-- Definitional expansion of `finWeightMeasure`. -/
theorem finWeightMeasure_def {Y : Type*} [MeasurableSpace Y] (w : Y → ℝ) :
    finWeightMeasure w = Measure.sum fun y : Y ↦ ENNReal.ofReal (w y) • Measure.dirac y := by
  rfl

private lemma finWeightMeasure_singleton {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (w : Y → ℝ) (y₀ : Y) :
    finWeightMeasure w {y₀} = ENNReal.ofReal (w y₀) := by
  classical
  rw [finWeightMeasure, Measure.sum_apply _ (measurableSet_singleton y₀), tsum_eq_single y₀]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton y₀)]
  · intro y hne; simp [Measure.dirac_apply' _ (measurableSet_singleton y₀), Ne.symm hne]

private lemma finWeightMeasure_univ {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hsum : ∑ y : Y, w y = 1) :
    finWeightMeasure w Set.univ = 1 := by
  rw [finWeightMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hw y), hsum, ENNReal.ofReal_one]

/-- Restriction of a `halfSphere k 0` configuration to `halfBall k 0`. -/
def ballZeroToSphereZero (k : ℕ) (σ : halfSphere k 0 → Bool) : halfBall k 0 → Bool :=
  fun x ↦ σ ⟨x.1, by simpa using x.2⟩

/-- Equivalence between configurations on `halfSphere k 0` and on `halfBall k 0`. -/
def ballZeroEquivSphereZero (k : ℕ) : (halfSphere k 0 → Bool) ≃ (halfBall k 0 → Bool) where
  toFun := ballZeroToSphereZero k
  invFun σ x := σ ⟨x.1, by simpa using x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `ballZeroEquivSphereZero`. -/
theorem ballZeroEquivSphereZero_apply (k : ℕ) (σ : halfSphere k 0 → Bool) :
    ballZeroEquivSphereZero k σ = ballZeroToSphereZero k σ := by
  rfl

/-- Initial probability measure on `halfSphere k 0 → Bool` for the Ionescu–Tulcea tree measure. -/
noncomputable def halfInitMeasure (k : ℕ) (lam : ℝ) (z : HalfTree k → ℝ) :
    Measure (halfSphere k 0 → Bool) :=
  finWeightMeasure fun σ ↦ halfMuWeight k 0 lam z (ballZeroEquivSphereZero k σ)

/-- Probability measure instance for `halfInitMeasure`. -/
lemma isProbabilityMeasure_halfInitMeasure {k : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) :
    IsProbabilityMeasure (halfInitMeasure k lam z) :=
  ⟨finWeightMeasure_univ _ (fun σ ↦ halfMuWeight_nonneg hlam hz _)
    (by rw [(ballZeroEquivSphereZero k).sum_comp]; exact sum_halfMuWeight hlam hz)⟩

/-- One-step Markov kernel extending level-`n` configurations to sphere `halfSphere k (n + 1)`. -/
noncomputable def halfTransKernel (k : ℕ) (lam : ℝ) (z : HalfTree k → ℝ) (n : ℕ) :
    Kernel (∀ i : Finset.Iic n, halfSphere k i → Bool) (halfSphere k (n + 1) → Bool) :=
  Kernel.ofFunOfCountable fun hist ↦
    finWeightMeasure (halfTransWeight k n lam z (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩))

/-- Markov kernel instance for `halfTransKernel`. -/
lemma isMarkovKernel_halfTransKernel {k : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) (n : ℕ) :
    IsMarkovKernel (halfTransKernel k lam z n) :=
  ⟨fun hist ↦ ⟨finWeightMeasure_univ _
    (halfTransWeight_nonneg hlam hz (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩))
    (sum_halfTransWeight_eq_one hlam hz (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩))⟩⟩

/-- Measurable equivalence identifying configurations on `HalfTree k` with sequences of
configurations on the spheres `halfSphere k n` for `n : ℕ`. -/
def halfTreeLevelEquiv (k : ℕ) :
    (∀ n : ℕ, halfSphere k n → Bool) ≃ᵐ (HalfTree k → Bool) where
  toFun f x := f x.length ⟨x, (mem_halfSphere k x.length x).2 rfl⟩
  invFun σ n x := σ x.1
  left_inv f := by
    ext n ⟨x, hx⟩
    have hlen : x.length = n := (mem_halfSphere k n x).1 hx
    subst hlen; rfl
  right_inv _ := rfl
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro x
    exact (measurable_pi_apply (⟨x, (mem_halfSphere k x.length x).2 rfl⟩ :
      halfSphere k x.length)).comp (measurable_pi_apply x.length)
  measurable_invFun := by
    rw [measurable_pi_iff]; intro n; rw [measurable_pi_iff]; intro x
    exact measurable_pi_apply x.1

/-- Evaluation of `halfTreeLevelEquiv`. -/
@[simp, grind =]
theorem halfTreeLevelEquiv_apply {k : ℕ} (f : ∀ n : ℕ, halfSphere k n → Bool) (x : HalfTree k) :
    halfTreeLevelEquiv k f x = f x.length ⟨x, (mem_halfSphere k x.length x).2 rfl⟩ := by
  rfl

/-- Evaluation of `(halfTreeLevelEquiv k).symm`. -/
@[simp, grind =]
theorem halfTreeLevelEquiv_symm_apply {k : ℕ} (σ : HalfTree k → Bool) (n : ℕ)
    (x : halfSphere k n) :
    (halfTreeLevelEquiv k).symm σ n x = σ x.1 := by
  rfl

/-- The Splitting Gibbs Measure (SGM) on `HalfTree k → Bool` associated with activity `lam > 0`
and boundary field `z`, constructed via the Ionescu–Tulcea trajectory measure over levels. -/
noncomputable def splittingGibbsMeasure (k : ℕ) (lam : ℝ) (z : HalfTree k → ℝ)
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) : Measure (HalfTree k → Bool) :=
  have : ∀ n, IsMarkovKernel (halfTransKernel k lam z n) :=
    isMarkovKernel_halfTransKernel hlam hz
  (@Kernel.trajMeasure (fun n ↦ halfSphere k n → Bool) _
    (halfInitMeasure k lam z) (halfTransKernel k lam z)).map (halfTreeLevelEquiv k)

/-- Definitional expansion of `splittingGibbsMeasure`. -/
theorem splittingGibbsMeasure_def (k : ℕ) (lam : ℝ) (z : HalfTree k → ℝ)
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) :
    splittingGibbsMeasure k lam z hlam hz =
      @Measure.map _ _ _ _ (halfTreeLevelEquiv k)
        (@Kernel.trajMeasure (fun n ↦ halfSphere k n → Bool) _
          (halfInitMeasure k lam z) (halfTransKernel k lam z)
          (isMarkovKernel_halfTransKernel hlam hz)) := by
  rfl

/-- Every Splitting Gibbs Measure is a probability measure on `HalfTree k → Bool`. -/
instance instIsProbabilityMeasureSplittingGibbsMeasure {k : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) :
    IsProbabilityMeasure (splittingGibbsMeasure k lam z hlam hz) := by
  have : IsProbabilityMeasure (halfInitMeasure k lam z) :=
    isProbabilityMeasure_halfInitMeasure hlam hz
  have : ∀ n, IsMarkovKernel (halfTransKernel k lam z n) :=
    isMarkovKernel_halfTransKernel hlam hz
  rw [splittingGibbsMeasure]
  infer_instance

private def ballLevelsEquiv (k n : ℕ) :
    (∀ i : Finset.Iic n, halfSphere k i → Bool) ≃ (halfBall k n → Bool) where
  toFun hist x :=
    hist ⟨x.1.length, Finset.mem_Iic.2 ((mem_halfBall k n x.1).1 x.2)⟩
      ⟨x.1, (mem_halfSphere k x.1.length x.1).2 rfl⟩
  invFun σ i x := σ ⟨x.1, (mem_halfBall k n x.1).2
    (((mem_halfSphere k i.1 x.1).1 x.2).le.trans (Finset.mem_Iic.1 i.2))⟩
  left_inv hist := by
    ext ⟨i, hi⟩ ⟨x, hx⟩
    have hlen : x.length = i := (mem_halfSphere k i x).1 hx
    subst hlen; rfl
  right_inv _ := rfl

private lemma ballLevelsEquiv_succ_eq_extendConfig {k n : ℕ}
    (hist : ∀ i : Finset.Iic (n + 1), halfSphere k i → Bool) :
    ballLevelsEquiv k (n + 1) hist =
      extendConfig (ballLevelsEquiv k n
          (Preorder.frestrictLe₂ (π := fun i ↦ halfSphere k i → Bool) (Nat.le_succ n) hist))
        (hist ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩) := by
  ext ⟨x, hx'⟩
  by_cases hx : x ∈ halfBall k n
  · rw [extendConfig_of_mem_halfBall _ _ hx]; rfl
  · have hx_sph : x ∈ halfSphere k (n + 1) :=
      (Finset.mem_union.1 (hx' : x ∈ halfBall k n ∪ halfSphere k (n + 1))).resolve_left hx
    rw [extendConfig_of_mem_halfSphere _ _ hx_sph]
    dsimp [ballLevelsEquiv]
    have hlen : x.length = n + 1 := (mem_halfSphere k (n + 1) x).1 hx_sph
    have hdep : ∀ (m : ℕ) (hm : m ∈ Finset.Iic (n + 1)) (hxm : x ∈ halfSphere k m), m = n + 1 →
        hist ⟨m, hm⟩ ⟨x, hxm⟩ = hist ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩ ⟨x, hx_sph⟩ := by
      rintro _ hm hxm rfl; rfl
    exact hdep _ _ _ hlen

private lemma trajMeasure_frestrictLe_singleton {k : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z)
    (hmarkov : ∀ m, IsMarkovKernel (halfTransKernel k lam z m)) (n : ℕ)
    (hist : ∀ i : Finset.Iic n, halfSphere k i → Bool) :
    ((@Kernel.trajMeasure (fun m ↦ halfSphere k m → Bool) _
        (halfInitMeasure k lam z) (halfTransKernel k lam z) hmarkov).map
        (Preorder.frestrictLe (π := fun m ↦ halfSphere k m → Bool) n)) {hist} =
      ENNReal.ofReal (halfMuWeight k n lam z (ballLevelsEquiv k n hist)) := by
  have hprob : IsProbabilityMeasure (halfInitMeasure k lam z) :=
    isProbabilityMeasure_halfInitMeasure hlam hz
  let μ_traj := @Kernel.trajMeasure (fun m ↦ halfSphere k m → Bool) _
    (halfInitMeasure k lam z) (halfTransKernel k lam z) hmarkov
  induction n with
  | zero =>
    have hmap0 : μ_traj.map (Preorder.frestrictLe (π := fun m ↦ halfSphere k m → Bool) 0) =
        (halfInitMeasure k lam z).map (MeasurableEquiv.piUnique _).symm := by
      dsimp only [μ_traj, Kernel.trajMeasure]
      rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    change (μ_traj.map (Preorder.frestrictLe (π := fun m ↦ halfSphere k m → Bool) 0)) {hist} = _
    rw [hmap0, Measure.map_apply (MeasurableEquiv.piUnique _).symm.measurable
      (measurableSet_singleton hist)]
    have hpre : ((MeasurableEquiv.piUnique _).symm ⁻¹' {hist}) = {hist default} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [MeasurableEquiv.symm_apply_eq, MeasurableEquiv.piUnique_apply]
    have hdef0 : (default : Finset.Iic 0) = ⟨0, Finset.mem_Iic.2 le_rfl⟩ :=
      Subtype.ext (Nat.le_zero.1 (Finset.mem_Iic.1 (default : Finset.Iic 0).2))
    rw [hpre, halfInitMeasure, finWeightMeasure_singleton]
    congr 2; ext ⟨x, hx⟩
    have hx0 : x = [] := by simpa using hx
    subst hx0
    have hdep : ∀ (i : Finset.Iic 0) (hi : [] ∈ halfSphere k i.1),
        i = ⟨0, Finset.mem_Iic.2 le_rfl⟩ →
        hist i ⟨[], hi⟩ = hist ⟨0, Finset.mem_Iic.2 le_rfl⟩ ⟨[], by simp⟩ := by
      rintro i hi rfl; rfl
    exact hdep default _ hdef0
  | succ n ih =>
    let hist_n : ∀ i : Finset.Iic n, halfSphere k i → Bool :=
      Preorder.frestrictLe₂ (π := fun m ↦ halfSphere k m → Bool) (Nat.le_succ n) hist
    let ω : halfSphere k (n + 1) → Bool := hist ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩
    have hset : Preorder.frestrictLe (π := fun m ↦ halfSphere k m → Bool) (n + 1) ⁻¹' {hist} =
        (fun x : ∀ m, halfSphere k m → Bool ↦
          (Preorder.frestrictLe (π := fun m ↦ halfSphere k m → Bool) n x, x (n + 1))) ⁻¹'
            ({hist_n} ×ˢ {ω}) := by
      ext f; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
      constructor
      · intro h
        refine ⟨?_, congrFun h ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩⟩
        ext ⟨i, hi⟩ x
        exact congrFun (congrFun h ⟨i, Finset.mem_Iic.2
          (Nat.le_succ_of_le (Finset.mem_Iic.1 hi))⟩) x
      · rintro ⟨h1, h2⟩; ext ⟨i, hi⟩ x
        rcases Nat.of_le_succ (Finset.mem_Iic.1 hi) with hle | rfl
        · exact congrFun (congrFun h1 ⟨i, Finset.mem_Iic.2 hle⟩) x
        · exact congrFun h2 x
    change (μ_traj.map (Preorder.frestrictLe (π := fun m ↦ halfSphere k m → Bool) (n + 1)))
        {hist} = _
    rw [Measure.map_apply (Preorder.measurable_frestrictLe (n + 1)) (measurableSet_singleton hist),
      hset, ← Measure.map_apply
        ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
        ((measurableSet_singleton hist_n).prod (measurableSet_singleton ω))]
    dsimp only [μ_traj]
    rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun m ↦ halfSphere k m → Bool)
        (μ₀ := halfInitMeasure k lam z) (κ := halfTransKernel k lam z) (a := n),
      Measure.compProd_apply_prod (measurableSet_singleton hist_n) (measurableSet_singleton ω),
      lintegral_singleton, ih hist_n]
    have hker : halfTransKernel k lam z n hist_n {ω} =
        ENNReal.ofReal (halfTransWeight k n lam z
          (hist_n ⟨n, Finset.mem_Iic.2 le_rfl⟩) ω) := finWeightMeasure_singleton _ ω
    rw [hker, mul_comm, ← ENNReal.ofReal_mul (halfMuWeight_nonneg hlam hz _),
      ballLevelsEquiv_succ_eq_extendConfig hist, halfMuWeight_extendConfig_eq_mul_trans hlam hz]
    have htop :
        (fun x : halfSphere k n ↦
          ballLevelsEquiv k n hist_n ⟨x.1, halfSphere_subset_halfBall k n x.2⟩) =
          hist_n ⟨n, Finset.mem_Iic.2 le_rfl⟩ := by
      ext ⟨x, hx⟩; dsimp [ballLevelsEquiv]
      have hlen : x.length = n := (mem_halfSphere k n x).1 hx
      subst hlen; rfl
    rw [htop]

private lemma isAdmissibleOn_const_false (k n : ℕ) :
    IsAdmissibleOn (halfTreeGraph k) (halfBall k n) (fun _ ↦ false) :=
  (isAdmissibleOn_iff _ _ _).2 fun _ _ _ h ↦ by simp at h

private lemma measurableSet_ballCylinder {k n : ℕ} (σ_n : halfBall k n → Bool) :
    MeasurableSet {σ : HalfTree k → Bool | ∀ x : halfBall k n, σ x.1 = σ_n x} := by
  have : {σ : HalfTree k → Bool | ∀ x : halfBall k n, σ x.1 = σ_n x} =
      ⋂ x : halfBall k n, (fun σ : HalfTree k → Bool ↦ σ x.1) ⁻¹' {σ_n x} := by
    ext σ; simp
  rw [this]
  exact MeasurableSet.iInter fun x ↦ (measurable_pi_apply x.1) (measurableSet_singleton (σ_n x))

/-- Cylinder probabilities of `splittingGibbsMeasure` on every finite ball `halfBall k n`
coincide with the finite-volume weights `halfMuWeight k n lam z`. -/
theorem splittingGibbsMeasure_cylinder {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) (σ_n : halfBall k n → Bool) :
    splittingGibbsMeasure k lam z hlam hz {σ | ∀ x : halfBall k n, σ x.1 = σ_n x} =
      ENNReal.ofReal (halfMuWeight k n lam z σ_n) := by
  have hmarkov : ∀ m, IsMarkovKernel (halfTransKernel k lam z m) :=
    isMarkovKernel_halfTransKernel hlam hz
  let hist := (ballLevelsEquiv k n).symm σ_n
  rw [splittingGibbsMeasure,
    Measure.map_apply (halfTreeLevelEquiv k).measurable (measurableSet_ballCylinder σ_n)]
  have hpre : halfTreeLevelEquiv k ⁻¹' {σ | ∀ x : halfBall k n, σ x.1 = σ_n x} =
      Preorder.frestrictLe (π := fun m ↦ halfSphere k m → Bool) n ⁻¹' {hist} := by
    ext f; simp only [Set.mem_preimage, Set.mem_ofPred_eq, halfTreeLevelEquiv_apply]
    constructor
    · intro h
      refine Set.mem_singleton_iff.2 ?_
      ext ⟨i, hi⟩ ⟨x, hx⟩
      have hx_ball : x ∈ halfBall k n :=
        (mem_halfBall k n x).2 (((mem_halfSphere k i x).1 hx).le.trans (Finset.mem_Iic.1 hi))
      have hx_len : x.length = i := (mem_halfSphere k i x).1 hx
      have h1 := h ⟨x, hx_ball⟩
      subst hx_len; exact h1
    · intro h x
      have h' := Set.mem_singleton_iff.1 h
      have hlen : x.1.length ≤ n := (mem_halfBall k n x.1).1 x.2
      exact congrFun (congrFun h' ⟨x.1.length, Finset.mem_Iic.2 hlen⟩)
        ⟨x.1, (mem_halfSphere k x.1.length x.1).2 rfl⟩
  rw [hpre, ← Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton hist)]
  have hres := trajMeasure_frestrictLe_singleton hlam hz hmarkov n hist
  simpa [hist] using hres

/-- Uniqueness of the Splitting Gibbs Measure: any probability measure on `HalfTree k → Bool`
whose ball-cylinder probabilities equal `ENNReal.ofReal (halfMuWeight k n lam z σ_n)` equals
`splittingGibbsMeasure k lam z hlam hz`. -/
theorem splittingGibbsMeasure_unique {k : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z)
    {μ : Measure (HalfTree k → Bool)} [IsProbabilityMeasure μ]
    (hμ : ∀ (n : ℕ) (σ_n : halfBall k n → Bool),
      μ {σ | ∀ x : halfBall k n, σ x.1 = σ_n x} =
        ENNReal.ofReal (halfMuWeight k n lam z σ_n)) :
    μ = splittingGibbsMeasure k lam z hlam hz := by
  classical
  let C : Set (Set (HalfTree k → Bool)) :=
    squareCylinders (fun _ : HalfTree k ↦ {s : Set Bool | MeasurableSet s})
  refine ext_of_generate_finite C generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      (by simp)) ?_ (by simp)
  rintro S ⟨s, t, _, rfl⟩
  let n : ℕ := s.sup List.length
  have hs_sub : ∀ x ∈ s, x ∈ halfBall k n :=
    fun x hx ↦ (mem_halfBall k n x).2 (Finset.le_sup (f := List.length) hx)
  let A : Finset (halfBall k n → Bool) :=
    Finset.univ.filter fun σ_n : halfBall k n → Bool ↦
      ∀ x : halfBall k n, x.1 ∈ s → σ_n x ∈ t x.1
  have hS_eq : (s : Set (HalfTree k)).pi t =
      ⋃ σ_n ∈ A, {σ : HalfTree k → Bool | ∀ x : halfBall k n, σ x.1 = σ_n x} := by
    ext σ
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq, A,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨fun x ↦ σ x.1, fun x hx ↦ h x.1 hx, fun _ ↦ rfl⟩
    · rintro ⟨σ_n, hσ_n, heq⟩ x hx
      rw [heq ⟨x, hs_sub x hx⟩]
      exact hσ_n ⟨x, hs_sub x hx⟩ hx
  have hdisj : Set.PairwiseDisjoint (A : Set (halfBall k n → Bool))
      (fun σ_n ↦ {σ : HalfTree k → Bool | ∀ x : halfBall k n, σ x.1 = σ_n x}) := by
    intro σ₁ _ σ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro σ h1 h2
    exact hne (funext fun x ↦ (h1 x).symm.trans (h2 x))
  rw [hS_eq, measure_biUnion_finset hdisj (fun σ_n _ ↦ measurableSet_ballCylinder σ_n),
    measure_biUnion_finset hdisj (fun σ_n _ ↦ measurableSet_ballCylinder σ_n)]
  refine Finset.sum_congr rfl fun σ_n _ ↦ ?_
  rw [hμ n σ_n, splittingGibbsMeasure_cylinder hlam hz σ_n]

/-- Distinct boundary fields yield distinct Splitting Gibbs Measures. -/
theorem splittingGibbsMeasure_injective {k : ℕ} {lam : ℝ} {z₁ z₂ : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz₁ : IsBoundaryField k lam z₁) (hz₂ : IsBoundaryField k lam z₂)
    (heq : splittingGibbsMeasure k lam z₁ hlam hz₁ = splittingGibbsMeasure k lam z₂ hlam hz₂) :
    z₁ = z₂ := by
  ext x
  let n := x.length
  have hx_sph : x ∈ halfSphere k n := (mem_halfSphere k n x).2 rfl
  let σ₀ : halfBall k n → Bool := fun _ ↦ false
  let σ_x : halfBall k n → Bool := fun y ↦ decide (y.1 = x)
  have h0_weight : ∀ z : HalfTree k → ℝ, halfConfigWeight k n lam z σ₀ = 1 := fun z ↦ by
    rw [halfConfigWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (isAdmissibleOn_const_false k n) h]
    have hocc : occupiedCount σ₀ = 0 := by simp [occupiedCount_def, σ₀]
    rw [hocc, pow_zero, one_mul]; simp [σ₀]
  have hx_weight : ∀ z : HalfTree k → ℝ, halfConfigWeight k n lam z σ_x = lam * z x := fun z ↦ by
    have hadm : IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ_x := by
      rw [isAdmissibleOn_iff]; rintro u v huv ⟨hu, hv⟩
      have hu' : u.1 = x := by simpa [σ_x] using hu
      have hv' : v.1 = x := by simpa [σ_x] using hv
      rw [hu', hv'] at huv; exact (halfTreeGraph k).loopless.irrefl x huv
    simp only [halfConfigWeight_def, hadm, ↓reduceIte]
    have hocc : occupiedCount σ_x = 1 := by
      rw [occupiedCount_def]
      have hfilt : (Finset.univ.filter fun y : halfBall k n ↦ σ_x y = true) =
          {⟨x, halfSphere_subset_halfBall k n hx_sph⟩} := by
        ext y; simp [σ_x, Subtype.ext_iff]
      rw [hfilt, Finset.card_singleton]
    have hprod : (∏ y : halfSphere k n,
        if σ_x ⟨y.1, halfSphere_subset_halfBall k n y.2⟩ then z y.1 else 1) = z x := by
      rw [Finset.prod_eq_single ⟨x, hx_sph⟩]
      · simp [σ_x]
      · intro y _ hne
        have hneq : y.1 ≠ x := fun h ↦ hne (Subtype.ext h)
        simp [σ_x, hneq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hocc, pow_one, hprod]
  have hcyl0 := congrArg
    (fun μ : Measure (HalfTree k → Bool) ↦ μ {σ | ∀ y : halfBall k n, σ y.1 = σ₀ y}) heq
  have hcylx := congrArg
    (fun μ : Measure (HalfTree k → Bool) ↦ μ {σ | ∀ y : halfBall k n, σ y.1 = σ_x y}) heq
  rw [splittingGibbsMeasure_cylinder, splittingGibbsMeasure_cylinder] at hcyl0 hcylx
  have hm0 : halfMuWeight k n lam z₁ σ₀ = halfMuWeight k n lam z₂ σ₀ :=
    (ENNReal.ofReal_eq_ofReal_iff (halfMuWeight_nonneg hlam hz₁ σ₀)
      (halfMuWeight_nonneg hlam hz₂ σ₀)).1 hcyl0
  have hmx : halfMuWeight k n lam z₁ σ_x = halfMuWeight k n lam z₂ σ_x :=
    (ENNReal.ofReal_eq_ofReal_iff (halfMuWeight_nonneg hlam hz₁ σ_x)
      (halfMuWeight_nonneg hlam hz₂ σ_x)).1 hcylx
  rw [halfMuWeight_def, halfMuWeight_def, h0_weight, h0_weight] at hm0
  rw [halfMuWeight_def, halfMuWeight_def, hx_weight, hx_weight] at hmx
  rw [eq_of_one_div_eq_one_div hm0] at hmx
  have hmul : lam * z₁ x = lam * z₂ x :=
    mul_right_cancel₀ (inv_ne_zero (halfPartitionFn_pos hlam hz₂).ne') (by
      simpa [div_eq_mul_inv] using hmx)
  exact mul_left_cancel₀ hlam.ne' hmul

/-! ### Hard-Core Specification and DLR Equation (Definition 1) -/

/-- Specification normalizing factor `Z_n(λ; ω_{W_{n+1}})` for the two-state Hard-Core model
on `halfBall k n` with boundary condition `ω` on `halfSphere k (n + 1)`. -/
def hcSpecPartition (k n : ℕ) (lam : ℝ) (ω : halfSphere k (n + 1) → Bool) : ℝ :=
  ∑ σ : halfBall k n → Bool,
    if IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ ω) then
      lam ^ occupiedCount σ
    else 0

/-- Definitional expansion of `hcSpecPartition`. -/
theorem hcSpecPartition_def (k n : ℕ) (lam : ℝ) (ω : halfSphere k (n + 1) → Bool) :
    hcSpecPartition k n lam ω =
      ∑ σ : halfBall k n → Bool,
        if IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ ω) then
          lam ^ occupiedCount σ
        else 0 := by
  rfl

/-- The specification normalizing factor `Z_n(λ; ω_{W_{n+1}})` is strictly positive
(in fact `≥ 1`) for every `0 ≤ lam` and every boundary configuration `ω`. -/
theorem hcSpecPartition_pos {k n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (ω : halfSphere k (n + 1) → Bool) :
    0 < hcSpecPartition k n lam ω := by
  let σ₀ : halfBall k n → Bool := fun _ ↦ false
  have hadm : IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ₀ ω) := by
    rw [isAdmissibleOn_extendConfig]
    exact ⟨isAdmissibleOn_const_false k n, fun _ h ↦ by simp [σ₀] at h⟩
  have hterm : (if IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ₀ ω) then
      lam ^ occupiedCount σ₀ else 0) = 1 := by
    simp only [hadm, ↓reduceIte]
    have hocc : occupiedCount σ₀ = 0 := by simp [occupiedCount_def, σ₀]
    rw [hocc, pow_zero]
  have hle : (1 : ℝ) ≤ hcSpecPartition k n lam ω := by
    rw [← hterm, hcSpecPartition_def]
    refine Finset.single_le_sum (f := fun σ : halfBall k n → Bool ↦
      if IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ ω) then
        lam ^ occupiedCount σ
      else 0) (fun σ _ ↦ ?_) (Finset.mem_univ σ₀)
    split_ifs
    · exact pow_nonneg hlam _
    · exact le_rfl
  linarith

/-- Specification probability kernel `P_n(σ_n | ω_{W_{n+1}})` for the two-state Hard-Core model
on `halfBall k n` given boundary configuration `ω` on `halfSphere k (n + 1)`. -/
noncomputable def hcSpecKernel (k n : ℕ) (lam : ℝ) (σ : halfBall k n → Bool)
    (ω : halfSphere k (n + 1) → Bool) : ℝ :=
  (if IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ ω) then
    lam ^ occupiedCount σ
  else 0) / hcSpecPartition k n lam ω

/-- Definitional expansion of `hcSpecKernel`. -/
theorem hcSpecKernel_def (k n : ℕ) (lam : ℝ) (σ : halfBall k n → Bool)
    (ω : halfSphere k (n + 1) → Bool) :
    hcSpecKernel k n lam σ ω =
      (if IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ ω) then
        lam ^ occupiedCount σ
      else 0) / hcSpecPartition k n lam ω := by
  rfl

/-- Every Splitting Gibbs Measure satisfies the Hard-Core DLR equation: for all `n` and
`σ_n : halfBall k n → Bool`, the cylinder probability equals the integral of the specification
kernel `hcSpecKernel k n lam σ_n` over the boundary configuration on `halfSphere k (n + 1)`. -/
theorem splittingGibbsMeasure_dlr {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) (σ_n : halfBall k n → Bool) :
    (splittingGibbsMeasure k lam z hlam hz).real
        {σ | ∀ x : halfBall k n, σ x.1 = σ_n x} =
      ∫ ω, hcSpecKernel k n lam σ_n (fun y ↦ ω y.1)
        ∂splittingGibbsMeasure k lam z hlam hz := by
  let μ := splittingGibbsMeasure k lam z hlam hz
  let g : (HalfTree k → Bool) → (halfSphere k (n + 1) → Bool) := fun ω y ↦ ω y.1
  have hmeas_g : ∀ c : halfSphere k (n + 1) → Bool, MeasurableSet (g ⁻¹' {c}) := by
    intro c
    have : g ⁻¹' {c} = ⋂ y : halfSphere k (n + 1),
        (fun ω : HalfTree k → Bool ↦ ω y.1) ⁻¹' {c y} := by ext ω; simp [g, funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun y ↦ (measurable_pi_apply y.1) (measurableSet_singleton (c y))
  have hdecomp : (fun ω : HalfTree k → Bool ↦ hcSpecKernel k n lam σ_n (g ω)) =
      fun ω ↦ ∑ c : halfSphere k (n + 1) → Bool,
        (g ⁻¹' {c}).indicator (fun _ ↦ hcSpecKernel k n lam σ_n c) ω := by
    ext ω
    rw [Finset.sum_eq_single (g ω)]
    · simp
    · intro c _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hint : ∫ ω, hcSpecKernel k n lam σ_n (g ω) ∂μ =
      ∑ c : halfSphere k (n + 1) → Bool, μ.real (g ⁻¹' {c}) * hcSpecKernel k n lam σ_n c := by
    rw [hdecomp, integral_finsetSum _ fun c _ ↦ (integrable_const _).indicator (hmeas_g c)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_indicator_const _ (hmeas_g c), smul_eq_mul]
  have hbd_prob : ∀ c : halfSphere k (n + 1) → Bool,
      μ.real (g ⁻¹' {c}) =
        ∑ τ : halfBall k n → Bool, halfMuWeight k (n + 1) lam z (extendConfig τ c) := by
    intro c
    have hunion : g ⁻¹' {c} =
        ⋃ τ ∈ (Finset.univ : Finset (halfBall k n → Bool)),
          {σ : HalfTree k → Bool | ∀ x : halfBall k (n + 1), σ x.1 = extendConfig τ c x} := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
        exists_true_left, Set.mem_ofPred_eq, g]
      constructor
      · intro h
        refine ⟨fun x ↦ σ x.1, fun x ↦ ?_⟩
        by_cases hx : x.1 ∈ halfBall k n
        · simp [extendConfig_def, hx]
        · have hx' : x.1 ∈ halfSphere k (n + 1) :=
            (Finset.mem_union.1 (x.2 : x.1 ∈ halfBall k n ∪ halfSphere k (n + 1))).resolve_left hx
          simp [extendConfig_def, hx, congrFun h ⟨x.1, hx'⟩]
      · rintro ⟨τ, hτ⟩; ext y; simpa using hτ ⟨y.1, halfSphere_subset_halfBall k (n + 1) y.2⟩
    have hdisj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (halfBall k n → Bool))
        (fun τ : halfBall k n → Bool ↦
          {σ : HalfTree k → Bool | ∀ x : halfBall k (n + 1), σ x.1 = extendConfig τ c x}) := by
      intro τ₁ _ τ₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro σ h1 h2
      refine hne (funext fun x ↦ ?_)
      have h1' := h1 ⟨x.1, halfBall_subset_succ k n x.2⟩
      have h2' := h2 ⟨x.1, halfBall_subset_succ k n x.2⟩
      rw [extendConfig_of_mem_halfBall τ₁ c x.2] at h1'
      rw [extendConfig_of_mem_halfBall τ₂ c x.2] at h2'
      exact h1'.symm.trans h2'
    have hmeas_eq : μ (g ⁻¹' {c}) =
        ∑ τ : halfBall k n → Bool,
          ENNReal.ofReal (halfMuWeight k (n + 1) lam z (extendConfig τ c)) := by
      rw [hunion, measure_biUnion_finset hdisj (fun τ _ ↦ measurableSet_ballCylinder _)]
      exact Finset.sum_congr rfl fun τ _ ↦ splittingGibbsMeasure_cylinder hlam hz (extendConfig τ c)
    rw [Measure.real, hmeas_eq,
      ← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ halfMuWeight_nonneg hlam hz _),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun τ _ ↦ halfMuWeight_nonneg hlam hz _)]
  have hfactor : ∀ (τ : halfBall k n → Bool) (c : halfSphere k (n + 1) → Bool),
      halfMuWeight k (n + 1) lam z (extendConfig τ c) =
        (if IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig τ c) then
          lam ^ occupiedCount τ else 0) *
        ((lam ^ occupiedCount c * ∏ y : halfSphere k (n + 1), if c y then z y.1 else 1) /
          halfPartitionFn k (n + 1) lam z) := by
    intro τ c; rw [halfMuWeight_def, halfConfigWeight_def]
    split_ifs
    · rw [occupiedCount_extendConfig, pow_add]
      have htail : (∏ x : halfSphere k (n + 1),
          if extendConfig τ c ⟨x.1, halfSphere_subset_halfBall k (n + 1) x.2⟩ then z x.1 else 1) =
          ∏ y : halfSphere k (n + 1), if c y then z y.1 else 1 :=
        Finset.prod_congr rfl fun x _ ↦ by rw [extendConfig_of_mem_halfSphere]
      rw [htail]; ring
    · simp
  rw [hint]
  have hterm : ∀ c : halfSphere k (n + 1) → Bool,
      μ.real (g ⁻¹' {c}) * hcSpecKernel k n lam σ_n c =
        halfMuWeight k (n + 1) lam z (extendConfig σ_n c) := by
    intro c; rw [hbd_prob c]
    simp_rw [hfactor _ c]
    rw [← Finset.sum_mul, ← hcSpecPartition_def, hcSpecKernel_def]
    have hZne : hcSpecPartition k n lam c ≠ 0 := (hcSpecPartition_pos hlam.le c).ne'
    field_simp [hZne]
  simp_rw [hterm, sum_halfMuWeight_extendConfig hz σ_n]
  rw [Measure.real, splittingGibbsMeasure_cylinder hlam hz σ_n,
    ENNReal.toReal_ofReal (halfMuWeight_nonneg hlam hz σ_n)]

/-! ### Alternating `(m, r)` Boundary Fields -/

/-- A boundary field `z : HalfTree k → ℝ` is translation-invariant if it is constant on all
vertices of `HalfTree k`. -/
def IsTranslationInvariantField {k : ℕ} (z : HalfTree k → ℝ) : Prop :=
  ∃ c : ℝ, ∀ x : HalfTree k, z x = c

/-- Unfolding characterization of `IsTranslationInvariantField`. -/
@[simp, grind =]
theorem isTranslationInvariantField_iff {k : ℕ} (z : HalfTree k → ℝ) :
    IsTranslationInvariantField z ↔ ∃ c : ℝ, ∀ x : HalfTree k, z x = c :=
  Iff.rfl

/-- Boolean coloring of `HalfTree k` defining an alternating `(m, r)` boundary field:
vertices colored `true` (`h`) have `m` children of color `true` and `k - m` children of color
`false`, while vertices colored `false` (`l`) have `r` children of color `false` and `k - r`
children of color `true`. -/
def altColor (k m r : ℕ) (rootIsH : Bool) : HalfTree k → Bool
  | [] => rootIsH
  | i :: x =>
    if altColor k m r rootIsH x then decide (i.1 < m)
    else decide (r ≤ i.1)

/-- Root evaluation of `altColor`. -/
@[simp, grind =]
theorem altColor_nil (k m r : ℕ) (rootIsH : Bool) :
    altColor k m r rootIsH [] = rootIsH := by
  rfl

/-- Step evaluation of `altColor` on a child `i :: x`. -/
@[simp, grind =]
theorem altColor_cons (k m r : ℕ) (rootIsH : Bool) (i : Fin k) (x : HalfTree k) :
    altColor k m r rootIsH (i :: x) =
      if altColor k m r rootIsH x then decide (i.1 < m) else decide (r ≤ i.1) := by
  rfl

/-- At `m = r = 0`, `altColor k 0 0 true x` is `true` on even levels and `false` on odd levels. -/
theorem altColor_zero_zero (k : ℕ) (x : HalfTree k) :
    altColor k 0 0 true x = decide (x.length % 2 = 0) := by
  induction x with
  | nil => rfl
  | cons i t ih =>
    rw [altColor_cons, ih, List.length_cons]
    by_cases he : t.length % 2 = 0
    · have ho : (t.length + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have ho : (t.length + 1) % 2 = 0 := by omega
      simp [he, ho]

/-- The alternating `(m, r)` boundary field taking values `h` on `true`-colored vertices and `l`
on `false`-colored vertices. -/
def altField (k m r : ℕ) (rootIsH : Bool) (h l : ℝ) (x : HalfTree k) : ℝ :=
  if altColor k m r rootIsH x then h else l

/-- Definitional expansion of `altField`. -/
theorem altField_def (k m r : ℕ) (rootIsH : Bool) (h l : ℝ) (x : HalfTree k) :
    altField k m r rootIsH h l x = if altColor k m r rootIsH x then h else l := by
  rfl

/-- Root evaluation of `altField`. -/
@[simp, grind =]
theorem altField_nil (k m r : ℕ) (rootIsH : Bool) (h l : ℝ) :
    altField k m r rootIsH h l [] = if rootIsH then h else l := by
  rfl

private lemma card_fin_filter_lt {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ i.1 < m).card = m := by
  have h : (Finset.univ.filter fun i : Fin k ↦ i.1 < m) = Finset.univ.image (Fin.castLE hm) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [h, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]

private lemma card_fin_filter_le {k r : ℕ} (hr : r ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ r ≤ i.1).card = k - r := by
  have hcompl : (Finset.univ.filter fun i : Fin k ↦ r ≤ i.1) =
      (Finset.univ.filter fun i : Fin k ↦ i.1 < r)ᶜ := by ext i; simp [not_lt]
  rw [hcompl, Finset.card_compl, card_fin_filter_lt hr, Fintype.card_fin]

private lemma prod_fin_ite_lt {k m : ℕ} (hm : m ≤ k) (a b : ℝ) :
    (∏ i : Fin k, if i.1 < m then a else b) = a ^ m * b ^ (k - m) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, card_fin_filter_lt hm]
  have hge : (Finset.univ.filter fun i : Fin k ↦ ¬ i.1 < m) =
      Finset.univ.filter fun i : Fin k ↦ m ≤ i.1 := by ext i; simp [not_lt]
  rw [hge, card_fin_filter_le hm]

/-- Any positive solution `(h, l)` to the alternating `(m, r)` fixed-point system defines a
Hard-Core boundary field `altField k m r b h l` on `HalfTree k`. -/
theorem isBoundaryField_altField {k m r : ℕ} {b : Bool} {lam h l : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hh : 0 < h) (hl : 0 < l)
    (heq_h : h = (1 + lam * h)⁻¹ ^ m * (1 + lam * l)⁻¹ ^ (k - m))
    (heq_l : l = (1 + lam * l)⁻¹ ^ r * (1 + lam * h)⁻¹ ^ (k - r)) :
    IsBoundaryField k lam (altField k m r b h l) := by
  rw [isBoundaryField_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [altField_def]; split_ifs <;> assumption
  · rw [prod_halfSucc_eq_fin]
    cases hx : altColor k m r b x
    · simp only [altField_def, altColor_cons, hx, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq]
      have hflip : ∀ i : Fin k,
          (1 + lam * if r ≤ i.1 then h else l)⁻¹ =
            if i.1 < r then (1 + lam * l)⁻¹ else (1 + lam * h)⁻¹ := fun i ↦ by
        split_ifs <;> first | rfl | omega
      simp_rw [hflip]; rw [prod_fin_ite_lt hr, ← heq_l]
    · simp only [altField_def, altColor_cons, hx, ↓reduceIte, decide_eq_true_eq]
      have hite : ∀ i : Fin k,
          (1 + lam * if i.1 < m then h else l)⁻¹ =
            if i.1 < m then (1 + lam * h)⁻¹ else (1 + lam * l)⁻¹ := fun i ↦ by
        split_ifs <;> rfl
      simp_rw [hite]; rw [prod_fin_ite_lt hm, ← heq_h]

/-- For `m < k`, the alternating `(m, r)` boundary field rooted at `h` is translation-invariant
if and only if `h = l`. -/
theorem isTranslationInvariantField_altField_iff {k m r : ℕ} (hm : m < k) (h l : ℝ) :
    IsTranslationInvariantField (altField k m r true h l) ↔ h = l := by
  constructor
  · rintro ⟨c, hc⟩
    exact (by simpa [altField_def] using hc [] : h = c).trans
      (by simpa [altField_def] using hc [⟨m, hm⟩] : l = c).symm
  · rintro rfl; exact ⟨h, fun x ↦ by simp [altField_def]⟩

/-- For `m < k`, the parameters `(h, l)` are uniquely determined by the alternating `(m, r)`
boundary field `altField k m r true h l`. -/
theorem altField_injective {k m r : ℕ} (hm : m < k) {h₁ l₁ h₂ l₂ : ℝ}
    (heq : altField k m r true h₁ l₁ = altField k m r true h₂ l₂) :
    h₁ = h₂ ∧ l₁ = l₂ :=
  ⟨by simpa [altField_def] using congrFun heq [],
   by simpa [altField_def] using congrFun heq [⟨m, hm⟩]⟩

/-- A probability measure `μ` on `HalfTree k → Bool` is a Hard-Core Gibbs measure at activity
`lam` if for every `n` and `σ_n : halfBall k n → Bool`, the cylinder probability equals the
integral of the specification kernel `hcSpecKernel k n lam σ_n`. -/
def IsHCGibbsMeasure (k : ℕ) (lam : ℝ) (μ : Measure (HalfTree k → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (n : ℕ) (σ_n : halfBall k n → Bool),
      μ.real {σ | ∀ x : halfBall k n, σ x.1 = σ_n x} =
        ∫ ω, hcSpecKernel k n lam σ_n (fun y ↦ ω y.1) ∂μ

/-- Unfolding characterization of `IsHCGibbsMeasure`. -/
theorem isHCGibbsMeasure_iff (k : ℕ) (lam : ℝ) (μ : Measure (HalfTree k → Bool)) :
    IsHCGibbsMeasure k lam μ ↔
      IsProbabilityMeasure μ ∧
        ∀ (n : ℕ) (σ_n : halfBall k n → Bool),
          μ.real {σ | ∀ x : halfBall k n, σ x.1 = σ_n x} =
            ∫ ω, hcSpecKernel k n lam σ_n (fun y ↦ ω y.1) ∂μ :=
  Iff.rfl

/-- Every Splitting Gibbs Measure satisfies the Hard-Core DLR specification `IsHCGibbsMeasure`. -/
theorem splittingGibbsMeasure_isHCGibbsMeasure {k : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) :
    IsHCGibbsMeasure k lam (splittingGibbsMeasure k lam z hlam hz) :=
  ⟨instIsProbabilityMeasureSplittingGibbsMeasure hlam hz,
    fun _ σ_n ↦ splittingGibbsMeasure_dlr hlam hz σ_n⟩

/-- A Splitting Gibbs Measure is translation-invariant if it arises from a constant boundary
field. -/
@[expose] def IsTranslationInvariantMeasure {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure (HalfTree k → Bool)) : Prop :=
  ∃ z : HalfTree k → ℝ, ∃ hz : IsBoundaryField k lam z,
    IsTranslationInvariantField z ∧ μ = splittingGibbsMeasure k lam z hlam hz

/-- Unfolding characterization of `IsTranslationInvariantMeasure`. -/
theorem isTranslationInvariantMeasure_iff {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure (HalfTree k → Bool)) :
    IsTranslationInvariantMeasure hlam μ ↔
      ∃ z : HalfTree k → ℝ, ∃ hz : IsBoundaryField k lam z,
        IsTranslationInvariantField z ∧ μ = splittingGibbsMeasure k lam z hlam hz :=
  Iff.rfl

/-- A Splitting Gibbs Measure corresponding to an alternating `(m, r)` boundary field
`altField k m r true h l` is translation-invariant iff `h = l` (for `m < k`). -/
theorem isTranslationInvariantMeasure_altField_iff {k m r : ℕ} (hm : m < k) {lam h l : ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam (altField k m r true h l)) :
    IsTranslationInvariantMeasure hlam
        (splittingGibbsMeasure k lam (altField k m r true h l) hlam hz) ↔ h = l := by
  constructor
  · rintro ⟨z', hz', hti, heq⟩
    have hzeq : altField k m r true h l = z' := splittingGibbsMeasure_injective hlam hz hz' heq
    rw [← isTranslationInvariantField_altField_iff (r := r) hm h l, hzeq]
    exact hti
  · intro heq
    exact ⟨altField k m r true h l, hz,
      (isTranslationInvariantField_altField_iff (r := r) hm h l).mpr heq, rfl⟩

end Papers.arxiv_2306_03429
