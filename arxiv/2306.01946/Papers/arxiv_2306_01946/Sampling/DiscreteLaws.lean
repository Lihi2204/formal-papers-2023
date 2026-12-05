/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2306_01946.Sampling.Defs
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Discrete Isotropic Sampling Distributions and Non-Unit-Direction Counterexample

Formalization of the discrete sampling laws from Section 3 (Example following
`\label{ass:distribution}`, `ip_article.tex:299–316`), Section 3.2, and
the separation counterexample for `arXiv:2306.01946v2`:

1. **Rademacher vectors (`rademacherVecMeasure`)**: i.i.d. `±1` coordinates satisfy
   `IsIsotropicSampling (rademacherVecMeasure d) d` and `IsUnitDirectionIsotropic`.
2. **Weighted and uniform coordinate vectors (`weightedCoordVecMeasure`, `coordVecMeasure`)**:
   scaled coordinate vectors `√d • e_k` satisfy
   `unitDirSecondMomentMatrix (weightedCoordVecMeasure p) = diagonal (fun k ↦ (p k).toReal)`,
   and for uniform weights (`d ≥ 1`) satisfy `IsIsotropicSampling (coordVecMeasure d) d` and
   `IsUnitDirectionIsotropic (coordVecMeasure d)`.
3. **Six-point separation counterexample (`nonUnitIsotropicMeasure`)**: satisfies
   `IsIsotropicSampling nonUnitIsotropicMeasure 3` with a.s. nonzero support, yet
   `unitDirSecondMomentMatrix nonUnitIsotropicMeasure 0 0 = 1 / 3 ≠ 1 / 2`, refuting
   `IsUnitDirectionIsotropic`.

## Main declarations

- `Papers.arxiv_2306_01946.rademacherVecMeasure`,
  `Papers.arxiv_2306_01946.rademacherVecMeasure_def`,
  `Papers.arxiv_2306_01946.ae_coord_eq_neg_one_or_one_rademacherVecMeasure`,
  `Papers.arxiv_2306_01946.ae_norm_sq_rademacherVecMeasure`,
  `Papers.arxiv_2306_01946.integrable_of_aestronglyMeasurable_rademacherVecMeasure`,
  `Papers.arxiv_2306_01946.isIsotropicSampling_rademacherVecMeasure`,
  `Papers.arxiv_2306_01946.isUnitDirectionIsotropic_rademacherVecMeasure`.
- `Papers.arxiv_2306_01946.weightedCoordVecMeasure`,
  `Papers.arxiv_2306_01946.weightedCoordVecMeasure_def`,
  `Papers.arxiv_2306_01946.coordVecMeasure`,
  `Papers.arxiv_2306_01946.coordVecMeasure_def`,
  `Papers.arxiv_2306_01946.integrable_weightedCoordVecMeasure`,
  `Papers.arxiv_2306_01946.integral_weightedCoordVecMeasure`,
  `Papers.arxiv_2306_01946.integral_coordVecMeasure`,
  `Papers.arxiv_2306_01946.ae_norm_sq_weightedCoordVecMeasure`,
  `Papers.arxiv_2306_01946.unitDirSecondMomentMatrix_weightedCoordVecMeasure`,
  `Papers.arxiv_2306_01946.isIsotropicSampling_coordVecMeasure`,
  `Papers.arxiv_2306_01946.isUnitDirectionIsotropic_coordVecMeasure`.
- `Papers.arxiv_2306_01946.nonUnitWeights`, `Papers.arxiv_2306_01946.sum_nonUnitWeights`,
  `Papers.arxiv_2306_01946.nonUnitPoint`, `Papers.arxiv_2306_01946.nonUnitIsotropicMeasure`,
  `Papers.arxiv_2306_01946.nonUnitIsotropicMeasure_def`,
  `Papers.arxiv_2306_01946.ae_ne_zero_nonUnitIsotropicMeasure`,
  `Papers.arxiv_2306_01946.isIsotropicSampling_nonUnitIsotropicMeasure`,
  `Papers.arxiv_2306_01946.unitDirSecondMomentMatrix_nonUnitIsotropicMeasure_zero_zero`,
  `Papers.arxiv_2306_01946.not_isUnitDirectionIsotropic_nonUnitIsotropicMeasure`.

## Source correspondence

- `ip_article.tex`:
  - Section 3, Example following `\label{ass:distribution}` (`ip_article.tex:299–316`):
    `rademacherVecMeasure`, `isIsotropicSampling_rademacherVecMeasure`,
    `coordVecMeasure`, `isIsotropicSampling_coordVecMeasure`.
  - Section 3.2 (`\label{prop:expectation-M-AMA}`,
    weighted coordinate sampling): `isUnitDirectionIsotropic_rademacherVecMeasure`,
    `weightedCoordVecMeasure`, `isUnitDirectionIsotropic_coordVecMeasure`,
    `nonUnitIsotropicMeasure`, `not_isUnitDirectionIsotropic_nonUnitIsotropicMeasure`.

## Formalization Notes

In `ip_article.tex` (proof of `\label{prop:expectation-M-AMA}`,
line 790), it is claimed that every isotropic random vector satisfies
`E[x x^T / ‖x‖²] = d⁻¹ I_d`. As refuted by `nonUnitIsotropicMeasure`
(`isIsotropicSampling_nonUnitIsotropicMeasure` vs.
`not_isUnitDirectionIsotropic_nonUnitIsotropicMeasure`), second-order isotropy (even with
fourth-order isotropy `IsIsotropicSampling μ 3` on `ℝ²` and nonzero support) does not imply
`IsUnitDirectionIsotropic μ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix Metric ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

private lemma memLp_four_of_ae_norm_sq_eq {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hnorm : ∀ᵐ x ∂μ, ‖x‖ ^ 2 = (d : ℝ)) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 4 μ := by
  refine MemLp.of_bound aestronglyMeasurable_id (Real.sqrt d) ?_
  filter_upwards [hnorm] with x hx
  rw [id_eq, ← Real.sqrt_sq (norm_nonneg x), hx]

section RademacherSampling

/-- The Rademacher random vector distribution on `ℝ^d` whose coordinates are i.i.d. uniform on
`{-1, 1}`. -/
def rademacherVecMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ rademacherMeasure).map (WithLp.toLp 2)

/-- Definitional expansion of `rademacherVecMeasure`. -/
theorem rademacherVecMeasure_def (d : ℕ) :
    rademacherVecMeasure d =
      (Measure.pi fun _ : Fin d ↦ rademacherMeasure).map (WithLp.toLp 2) := by rfl

/-- The Rademacher vector distribution `rademacherVecMeasure d` is a probability measure. -/
instance isProbabilityMeasure_rademacherVecMeasure (d : ℕ) :
    IsProbabilityMeasure (rademacherVecMeasure d) := by
  rw [rademacherVecMeasure_def]
  have htoLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff htoLp.aemeasurable).mpr inferInstance

/-- Almost surely under `rademacherVecMeasure d`, every coordinate equals `-1` or `1`. -/
theorem ae_coord_eq_neg_one_or_one_rademacherVecMeasure (d : ℕ) :
    ∀ᵐ x ∂rademacherVecMeasure d, ∀ i : Fin d, x i = -1 ∨ x i = 1 := by
  rw [rademacherVecMeasure_def]
  have hpi : ∀ᵐ y : Fin d → ℝ ∂Measure.pi fun _ : Fin d ↦ rademacherMeasure,
      ∀ i : Fin d, y i = -1 ∨ y i = 1 := by
    rw [ae_all_iff]
    intro i
    have hmap : (Measure.pi fun _ : Fin d ↦ rademacherMeasure).map (fun y : Fin d → ℝ ↦ y i) =
        rademacherMeasure :=
      (measurePreserving_eval (fun _ : Fin d ↦ rademacherMeasure) i).map_eq
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap] with y hy
    exact hy.symm
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i = -1 ∨ x i = 1} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i = -1 ∨ x i = 1} =
        ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i = -1} ∪
          {x : EuclideanSpace ℝ (Fin d) | x i = 1} := by
      ext x
      simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_eq_fun (by fun_prop) measurable_const).union
        (measurableSet_eq_fun (by fun_prop) measurable_const)
  have htoLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
  refine (ae_map_iff htoLp.aemeasurable hset).2 ?_
  filter_upwards [hpi] with y hy
  exact hy

/-- Almost surely under `rademacherVecMeasure d`, `‖x‖² = d`. -/
theorem ae_norm_sq_rademacherVecMeasure (d : ℕ) :
    ∀ᵐ x ∂rademacherVecMeasure d, ‖x‖ ^ 2 = (d : ℝ) := by
  filter_upwards [ae_coord_eq_neg_one_or_one_rademacherVecMeasure d] with x hx
  rw [EuclideanSpace.norm_sq_eq]
  have h1 (i : Fin d) : (x i) ^ 2 = 1 := by
    rcases hx i with hi | hi <;> simp [hi]
  simp [Real.norm_eq_abs, h1]

/-- Every a.e. strongly measurable map out of `rademacherVecMeasure d` is integrable, because
`rademacherVecMeasure d` concentrates on the finite set `{±1}^d`. -/
theorem integrable_of_aestronglyMeasurable_rademacherVecMeasure {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : AEStronglyMeasurable f (rademacherVecMeasure d)) :
    Integrable f (rademacherVecMeasure d) := by
  classical
  let pt : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ WithLp.toLp 2 fun i ↦ if s i then (1 : ℝ) else -1
  let T : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image pt
  refine Integrable.of_bound hf (∑ y ∈ T, ‖f y‖) ?_
  filter_upwards [ae_coord_eq_neg_one_or_one_rademacherVecMeasure d] with x hx
  have hxT : x ∈ T := by
    refine Finset.mem_image.mpr ⟨fun i ↦ decide (x i = 1), Finset.mem_univ _, ?_⟩
    ext i
    simp only [pt, decide_eq_true_eq]
    rcases hx i with hi | hi
    · rw [hi]
      norm_num
    · simp [hi]
  exact Finset.single_le_sum (fun y _ ↦ norm_nonneg (f y)) hxT

private lemma secondMoment_rademacherVecMeasure {d : ℕ} (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j ∂rademacherVecMeasure d =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rw [rademacherVecMeasure_def]
  have htoLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
  rw [integral_map htoLp.aemeasurable (by fun_prop)]
  by_cases hij : i = j
  · subst hij
    have hmap : (Measure.pi fun _ : Fin d ↦ rademacherMeasure).map (fun y : Fin d → ℝ ↦ y i) =
        rademacherMeasure :=
      (measurePreserving_eval (fun _ : Fin d ↦ rademacherMeasure) i).map_eq
    have hcomp : ∫ y : Fin d → ℝ, y i * y i ∂(Measure.pi fun _ : Fin d ↦ rademacherMeasure) =
        ∫ t : ℝ, t ^ 2 ∂((Measure.pi fun _ : Fin d ↦ rademacherMeasure).map
          (fun y : Fin d → ℝ ↦ y i)) := by
      rw [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
      simp only [sq]
    rw [hcomp, hmap, integral_pow_rademacherMeasure 2]
    simp
  · classical
    let f : Fin d → ℝ → ℝ := fun k t ↦ if k = i then t else if k = j then t else 1
    have hpt (y : Fin d → ℝ) : y i * y j = ∏ k : Fin d, f k (y k) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (y k)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ f k (y k))
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have h1 : Finset.prod ((Finset.univ.erase i).erase j) (fun k ↦ f k (y k)) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          simp [f, hki, hkj]
      simp [f, Ne.symm hij, h1]
    simp_rw [hpt, integral_fintype_prod_eq_prod f]
    have hi0 : ∫ t : ℝ, f i t ∂rademacherMeasure = 0 := by simp [f]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0]
    simp [hij]

/-- The Rademacher vector distribution `rademacherVecMeasure d` satisfies
`IsIsotropicSampling _ d`. -/
instance isIsotropicSampling_rademacherVecMeasure (d : ℕ) :
    IsIsotropicSampling (rademacherVecMeasure d) d where
  memLp_four := memLp_four_of_ae_norm_sq_eq (ae_norm_sq_rademacherVecMeasure d)
  secondMomentMatrix_id := by
    ext i j
    exact secondMoment_rademacherVecMeasure i j
  fourthMoment_eq i j := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * ‖x‖ ^ 2) =ᵐ[
        rademacherVecMeasure d] fun x ↦ (d : ℝ) * (x i * x j) := by
      filter_upwards [ae_norm_sq_rademacherVecMeasure d] with x hx
      rw [hx, mul_comm]
    rw [integral_congr_ae hcongr, integral_const_mul, secondMoment_rademacherVecMeasure]

/-- The Rademacher vector distribution `rademacherVecMeasure d` is unit-direction isotropic. -/
instance isUnitDirectionIsotropic_rademacherVecMeasure (d : ℕ) :
    IsUnitDirectionIsotropic (rademacherVecMeasure d) where
  unitDirSecondMomentMatrix_eq := by
    ext i j
    have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖x‖ ^ 2) =ᵐ[
        rademacherVecMeasure d] fun x ↦ (d : ℝ)⁻¹ * (x i * x j) := by
      filter_upwards [ae_norm_sq_rademacherVecMeasure d] with x hx
      rw [hx, div_eq_inv_mul]
    rw [unitDirSecondMomentMatrix_apply, integral_congr_ae hcongr, integral_const_mul,
      secondMoment_rademacherVecMeasure, Matrix.smul_apply, smul_eq_mul]

end RademacherSampling

section CoordinateSampling

private lemma integrable_map_pmf_of_finite {n d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (p : PMF (Fin n)) (φ : Fin n → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → E) :
    Integrable f (p.toMeasure.map φ) := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image φ
  let f' : EuclideanSpace ℝ (Fin d) → E :=
    fun x ↦ ∑ y ∈ S, Set.indicator {y} (fun _ ↦ f y) x
  have hf'_sm : StronglyMeasurable f' := by
    have heq :
        f' = ∑ y ∈ S,
          Set.indicator ({y} : Set (EuclideanSpace ℝ (Fin d))) (fun _ ↦ f y) := by
      ext x
      simp [f']
    rw [heq]
    exact Finset.stronglyMeasurable_sum S fun y _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton y)
  have hf'_eq : f =ᵐ[p.toMeasure.map φ] f' := by
    have hsupp : ∀ᵐ x ∂p.toMeasure.map φ, x ∈ (S : Set (EuclideanSpace ℝ (Fin d))) := by
      refine (ae_map_iff Measurable.of_discrete.aemeasurable S.finite_toSet.measurableSet).2 ?_
      exact Eventually.of_forall fun k ↦ Finset.mem_image_of_mem φ (Finset.mem_univ k)
    filter_upwards [hsupp] with x hx
    simp only [f']
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      exact Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (Ne.symm hyx)) _
    · intro hxS
      exact absurd hx hxS
  refine (Integrable.of_bound hf'_sm.aestronglyMeasurable (∑ y ∈ S, ‖f y‖)
    (Eventually.of_forall fun x ↦ ?_)).congr hf'_eq.symm
  calc
    ‖f' x‖ ≤ ∑ y ∈ S, ‖Set.indicator {y} (fun _ ↦ f y) x‖ := norm_sum_le _ _
    _ ≤ ∑ y ∈ S, ‖f y‖ := Finset.sum_le_sum fun y _ ↦ by
      by_cases hxy : x = y <;> simp [hxy]

/-- Weighted random coordinate vector distribution on `ℝ^d`: selects coordinate `k : Fin d`
with probability `p k` and outputs `√d • e_k`. -/
def weightedCoordVecMeasure {d : ℕ} (p : PMF (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  p.toMeasure.map fun k ↦ Real.sqrt d • EuclideanSpace.single k (1 : ℝ)

/-- Definitional expansion of `weightedCoordVecMeasure`. -/
theorem weightedCoordVecMeasure_def {d : ℕ} (p : PMF (Fin d)) :
    weightedCoordVecMeasure p =
      p.toMeasure.map fun k ↦ Real.sqrt d • EuclideanSpace.single k (1 : ℝ) := by rfl

/-- Every weighted coordinate vector measure `weightedCoordVecMeasure p` is a probability
measure. -/
instance isProbabilityMeasure_weightedCoordVecMeasure {d : ℕ} (p : PMF (Fin d)) :
    IsProbabilityMeasure (weightedCoordVecMeasure p) := by
  rw [weightedCoordVecMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Uniform random coordinate vector distribution on `ℝ^d`: selects `k : Fin d` uniformly at
random and outputs `√d • e_k`. -/
def coordVecMeasure (d : ℕ) [NeZero d] : Measure (EuclideanSpace ℝ (Fin d)) :=
  weightedCoordVecMeasure
    (PMF.ofFintype (fun _ : Fin d ↦ (d : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne d))
        (ENNReal.natCast_ne_top d)))

/-- Definitional expansion of `coordVecMeasure`. -/
theorem coordVecMeasure_def (d : ℕ) [NeZero d] :
    coordVecMeasure d =
      weightedCoordVecMeasure
        (PMF.ofFintype (fun _ : Fin d ↦ (d : ℝ≥0∞)⁻¹) (by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne d))
            (ENNReal.natCast_ne_top d))) := by rfl

/-- In positive dimension, `coordVecMeasure d` is a probability measure. -/
instance isProbabilityMeasure_coordVecMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (coordVecMeasure d) := by
  rw [coordVecMeasure_def]
  infer_instance

/-- Every function into a normed group is integrable against `weightedCoordVecMeasure p`, since
the measure is finitely supported. -/
theorem integrable_weightedCoordVecMeasure {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (p : PMF (Fin d)) (f : EuclideanSpace ℝ (Fin d) → E) :
    Integrable f (weightedCoordVecMeasure p) := by
  rw [weightedCoordVecMeasure_def]
  exact integrable_map_pmf_of_finite p _ f

/-- Expectation of any Banach-space-valued function against `weightedCoordVecMeasure p`. -/
theorem integral_weightedCoordVecMeasure {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : PMF (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, f x ∂weightedCoordVecMeasure p =
      ∑ k : Fin d, (p k).toReal • f (Real.sqrt d • EuclideanSpace.single k (1 : ℝ)) := by
  have hf := integrable_weightedCoordVecMeasure p f
  rw [weightedCoordVecMeasure_def,
    integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable,
    PMF.integral_eq_sum]

/-- Expectation of any Banach-space-valued function against `coordVecMeasure d`. -/
theorem integral_coordVecMeasure {d : ℕ} [NeZero d] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, f x ∂coordVecMeasure d =
      ∑ k : Fin d, (d : ℝ)⁻¹ • f (Real.sqrt d • EuclideanSpace.single k (1 : ℝ)) := by
  rw [coordVecMeasure_def, integral_weightedCoordVecMeasure]
  simp

/-- Almost surely under `weightedCoordVecMeasure p`, `‖x‖² = d`. -/
theorem ae_norm_sq_weightedCoordVecMeasure {d : ℕ} (p : PMF (Fin d)) :
    ∀ᵐ x ∂weightedCoordVecMeasure p, ‖x‖ ^ 2 = (d : ℝ) := by
  rw [weightedCoordVecMeasure_def]
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ^ 2 = (d : ℝ)} :=
    (isClosed_eq (continuous_norm.pow 2) continuous_const).measurableSet
  refine (ae_map_iff Measurable.of_discrete.aemeasurable hset).2 (Eventually.of_forall fun k ↦ ?_)
  simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), PiLp.norm_single,
    Real.sq_sqrt (Nat.cast_nonneg d)]

/-- The unit-direction second-moment matrix of `weightedCoordVecMeasure p` is diagonal with
entries `(p k).toReal`. -/
theorem unitDirSecondMomentMatrix_weightedCoordVecMeasure {d : ℕ} (p : PMF (Fin d)) :
    unitDirSecondMomentMatrix (weightedCoordVecMeasure p) =
      Matrix.diagonal fun k ↦ (p k).toReal := by
  classical
  obtain ⟨k₀, _⟩ := p.support_nonempty
  have hd_pos : 0 < d := Fin.pos k₀
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  ext i j
  rw [unitDirSecondMomentMatrix_apply, integral_weightedCoordVecMeasure]
  simp only [smul_eq_mul, PiLp.smul_apply, PiLp.single_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), PiLp.norm_single, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, norm_one, Real.sq_sqrt (Nat.cast_nonneg d)]
      rw [← sq, Real.sq_sqrt (Nat.cast_nonneg d), div_self hd_ne, mul_one]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : i = k
    · have hkj : j ≠ k := fun h ↦ hij (hki.trans h.symm)
      simp [hki, hkj]
    · simp [hki]

private lemma secondMoment_coordVecMeasure {d : ℕ} [NeZero d] (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j ∂coordVecMeasure d =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  classical
  rw [coordVecMeasure_def, integral_weightedCoordVecMeasure]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    PiLp.smul_apply, PiLp.single_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
      rw [show (d : ℝ)⁻¹ * (Real.sqrt d * Real.sqrt d) = (d : ℝ)⁻¹ * (Real.sqrt d) ^ 2 by ring,
        Real.sq_sqrt (Nat.cast_nonneg d), inv_mul_cancel₀ hd_ne]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : i = k
    · have hkj : j ≠ k := fun h ↦ hij (hki.trans h.symm)
      simp [hki, hkj]
    · simp [hki]

/-- In positive dimension, the uniform random coordinate vector measure `coordVecMeasure d`
satisfies `IsIsotropicSampling _ d`. -/
instance isIsotropicSampling_coordVecMeasure (d : ℕ) [NeZero d] :
    IsIsotropicSampling (coordVecMeasure d) d where
  memLp_four := by
    rw [coordVecMeasure_def]
    exact memLp_four_of_ae_norm_sq_eq (ae_norm_sq_weightedCoordVecMeasure _)
  secondMomentMatrix_id := by
    ext i j
    exact secondMoment_coordVecMeasure i j
  fourthMoment_eq i j := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * ‖x‖ ^ 2) =ᵐ[coordVecMeasure d]
        fun x ↦ (d : ℝ) * (x i * x j) := by
      have hae : ∀ᵐ x ∂coordVecMeasure d, ‖x‖ ^ 2 = (d : ℝ) := by
        rw [coordVecMeasure_def]
        exact ae_norm_sq_weightedCoordVecMeasure _
      filter_upwards [hae] with x hx
      rw [hx, mul_comm]
    rw [integral_congr_ae hcongr, integral_const_mul, secondMoment_coordVecMeasure]

/-- In positive dimension, the uniform random coordinate vector measure `coordVecMeasure d` is
unit-direction isotropic. -/
instance isUnitDirectionIsotropic_coordVecMeasure (d : ℕ) [NeZero d] :
    IsUnitDirectionIsotropic (coordVecMeasure d) where
  unitDirSecondMomentMatrix_eq := by
    rw [coordVecMeasure_def, unitDirSecondMomentMatrix_weightedCoordVecMeasure]
    ext i j
    by_cases hij : i = j <;> simp [hij]

end CoordinateSampling

section NonUnitCounterexample

/-- Weights on `Fin 6` for the counterexample `nonUnitIsotropicMeasure`. -/
def nonUnitWeights : Fin 6 → ℝ≥0 :=
  ![1 / 6, 1 / 6, 3 / 10, 3 / 10, 1 / 30, 1 / 30]

/-- The six weights in `nonUnitWeights` sum to `1`. -/
theorem sum_nonUnitWeights : ∑ k : Fin 6, (nonUnitWeights k : ℝ≥0∞) = 1 := by
  have hcast : ∑ k : Fin 6, (nonUnitWeights k : ℝ≥0∞) =
      ((∑ k : Fin 6, nonUnitWeights k : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rfl
  rw [hcast]
  norm_cast
  rw [← NNReal.coe_inj]
  push_cast
  simp [nonUnitWeights, Fin.sum_univ_six]
  norm_num

/-- Support points in `ℝ²` for the counterexample `nonUnitIsotropicMeasure`. -/
def nonUnitPoint (k : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 <| match k with
    | 0 => ![Real.sqrt 3, 0]
    | 1 => ![-Real.sqrt 3, 0]
    | 2 => ![0, 1]
    | 3 => ![0, -1]
    | 4 => ![0, Real.sqrt 6]
    | 5 => ![0, -Real.sqrt 6]

/-- Concrete six-point probability measure on `ℝ²` supported on nonzero vectors
`(±√3, 0)` (each w.p. `1/6`), `(0, ±1)` (each w.p. `3/10`), and `(0, ±√6)` (each w.p. `1/30`).
It satisfies `IsIsotropicSampling nonUnitIsotropicMeasure 3`, yet
`unitDirSecondMomentMatrix nonUnitIsotropicMeasure 0 0 = 1 / 3 ≠ 1 / 2`. -/
def nonUnitIsotropicMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (PMF.ofFintype (fun k ↦ (nonUnitWeights k : ℝ≥0∞)) sum_nonUnitWeights).toMeasure.map nonUnitPoint

/-- Definitional expansion of `nonUnitIsotropicMeasure`. -/
theorem nonUnitIsotropicMeasure_def :
    nonUnitIsotropicMeasure =
      (PMF.ofFintype (fun k ↦ (nonUnitWeights k : ℝ≥0∞)) sum_nonUnitWeights).toMeasure.map
        nonUnitPoint := by rfl

/-- The six-point counterexample `nonUnitIsotropicMeasure` is a probability measure. -/
instance isProbabilityMeasure_nonUnitIsotropicMeasure :
    IsProbabilityMeasure nonUnitIsotropicMeasure := by
  rw [nonUnitIsotropicMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Every support point of `nonUnitIsotropicMeasure` is nonzero almost surely. -/
theorem ae_ne_zero_nonUnitIsotropicMeasure :
    ∀ᵐ x ∂nonUnitIsotropicMeasure, x ≠ 0 := by
  rw [nonUnitIsotropicMeasure_def]
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x ≠ 0} :=
    isOpen_ne.measurableSet
  refine (ae_map_iff Measurable.of_discrete.aemeasurable hset).2
    (Eventually.of_forall fun k ↦ ?_)
  fin_cases k <;> intro h
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [nonUnitPoint] at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [nonUnitPoint] at h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [nonUnitPoint] at h1
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [nonUnitPoint] at h1
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [nonUnitPoint] at h1
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [nonUnitPoint] at h1

private lemma integral_nonUnitIsotropicMeasure (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂nonUnitIsotropicMeasure =
      ∑ k : Fin 6, (nonUnitWeights k : ℝ) * f (nonUnitPoint k) := by
  have hf : Integrable f nonUnitIsotropicMeasure := by
    rw [nonUnitIsotropicMeasure_def]
    exact integrable_map_pmf_of_finite _ _ f
  rw [nonUnitIsotropicMeasure_def,
    integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp

private lemma norm_sq_nonUnitPoint (k : Fin 6) :
    ‖nonUnitPoint k‖ ^ 2 = match k with
      | 0 => 3
      | 1 => 3
      | 2 => 1
      | 3 => 1
      | 4 => 6
      | 5 => 6 := by
  fin_cases k <;> simp [nonUnitPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- `nonUnitIsotropicMeasure` satisfies `IsIsotropicSampling nonUnitIsotropicMeasure 3`. -/
instance isIsotropicSampling_nonUnitIsotropicMeasure :
    IsIsotropicSampling nonUnitIsotropicMeasure 3 where
  memLp_four := by
    have hnorm : ∀ᵐ x ∂nonUnitIsotropicMeasure, ‖x‖ ≤ Real.sqrt 6 := by
      rw [nonUnitIsotropicMeasure_def, ae_map_iff Measurable.of_discrete.aemeasurable
        (isClosed_le continuous_norm continuous_const).measurableSet]
      refine Eventually.of_forall fun k ↦ ?_
      change ‖nonUnitPoint k‖ ≤ Real.sqrt 6
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_nonUnitPoint]
      fin_cases k <;> exact Real.sqrt_le_sqrt (by norm_num)
    refine MemLp.of_bound aestronglyMeasurable_id (Real.sqrt 6) ?_
    filter_upwards [hnorm] with x hx
    simpa only [id_eq] using hx
  secondMomentMatrix_id := by
    ext i j
    rw [secondMomentMatrix_apply, integral_nonUnitIsotropicMeasure]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_six, nonUnitWeights, nonUnitPoint] <;>
      norm_num
  fourthMoment_eq i j := by
    rw [integral_nonUnitIsotropicMeasure]
    simp_rw [norm_sq_nonUnitPoint]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_six, nonUnitWeights, nonUnitPoint] <;>
      norm_num

/-- The `(0, 0)` entry of the unit-direction second-moment matrix of `nonUnitIsotropicMeasure`
equals `1 / 3` (not `1 / 2`). -/
theorem unitDirSecondMomentMatrix_nonUnitIsotropicMeasure_zero_zero :
    unitDirSecondMomentMatrix nonUnitIsotropicMeasure 0 0 = 1 / 3 := by
  rw [unitDirSecondMomentMatrix_apply, integral_nonUnitIsotropicMeasure]
  simp_rw [norm_sq_nonUnitPoint]
  simp [Fin.sum_univ_six, nonUnitWeights, nonUnitPoint]
  norm_num

/-- `nonUnitIsotropicMeasure` is isotropic (`IsIsotropicSampling nonUnitIsotropicMeasure 3`) yet
fails `IsUnitDirectionIsotropic`. -/
theorem not_isUnitDirectionIsotropic_nonUnitIsotropicMeasure :
    ¬ IsUnitDirectionIsotropic nonUnitIsotropicMeasure := by
  intro h
  have h00 := congrFun (congrFun h.unitDirSecondMomentMatrix_eq 0) 0
  rw [unitDirSecondMomentMatrix_nonUnitIsotropicMeasure_zero_zero] at h00
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Nat.cast_ofNat] at h00
  norm_num at h00

end NonUnitCounterexample

end Papers.arxiv_2306_01946

end

end
