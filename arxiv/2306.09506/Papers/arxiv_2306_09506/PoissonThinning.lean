module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich,
   Maximilian Katzmann, Janosch Ruff, Ziena Zeif, "On the Giant Component of Geometric
   Inhomogeneous Random Graphs", arXiv:2306.09506, https://arxiv.org/abs/2306.09506. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09506.Defs

import CslibFrontier.Probability.Chernoff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Poisson Thinning, Pareto Weights, Box Volumes, and Concentration (`arXiv:2306.09506`)

This module establishes the probabilistic and geometric toolkit used throughout the proofs in
Bläsius, Friedrich, Katzmann, Ruff, and Zeif, *On the Giant Component of Geometric Inhomogeneous
Random Graphs* (`arXiv:2306.09506`), Section 2 (`sec:preliminaries`) and Section 3
(`sec:existence`).

## Main definitions

* `Papers.arxiv_2306_09506.splitPointList`: partition a `PointList X` by a measurable labeling
  map `c : X → ι` into a tuple of ordered sublists.
* `Papers.arxiv_2306_09506.mapPointList`: map every point in a `PointList X` through `f : X → Y`.
* `Papers.arxiv_2306_09506.condProbOr`: conditional probability measure on a set `A`, defaulting
  to the ambient probability measure `Q` when `Q A = 0`.

## Main results

* `Papers.arxiv_2306_09506.map_splitPointList_poissonListLaw`: exact Poisson thinning on
  `PointList X` — splitting a `poissonListLaw r Q` configuration by `c : X → ι` yields independent
  `poissonListLaw (r * Q(c⁻¹{j})) (condProbOr Q (c⁻¹{j}))` sublists.
* `Papers.arxiv_2306_09506.map_filterPointList_poissonListLaw`: binary restriction of a Poisson
  point list to a measurable set `A`.
* `Papers.arxiv_2306_09506.map_mapPointList_poissonListLaw`: pushforward of `poissonListLaw`.
* `Papers.arxiv_2306_09506.weightMeasure_Ici` and `Papers.arxiv_2306_09506.weightMeasure_Ico`:
  exact Pareto tail and interval probabilities, including "Lowest Weights Dominate" (Section 2).
* `Papers.arxiv_2306_09506.boxUniform_cell_toSet`, `Papers.arxiv_2306_09506.boxUniform_ball_ge`,
  and `Papers.arxiv_2306_09506.map_rescale_condProbOr_boxUniform`: hypercube cell volumes,
  uniform $L_\infty$-ball volume lower bounds without boundary loss, and affine cell rescaling.
* `Papers.arxiv_2306_09506.poissonMeasure_real_pos`,
  `Papers.arxiv_2306_09506.poissonMeasure_real_ge_two_mul`, and
  `Papers.arxiv_2306_09506.poissonMeasure_real_le_half`: exact non-emptiness probability,
  exponential upper tail, and Chebyshev lower tail for `poissonMeasure`.
* `Papers.arxiv_2306_09506.iIndepFun_bool_chernoff_lower`: multiplicative Chernoff lower tail
  for independent Boolean events, directly reusing `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_09506

/-! ### Point-list operations and measurability -/

/-- Apply `f : X → Y` pointwise to every element of a `PointList X`. -/
@[expose] def mapPointList {X Y : Type*} (f : X → Y) (pts : PointList X) : PointList Y :=
  ⟨pts.1, f ∘ pts.2⟩

/-- `mapPointList f` is measurable when `f` is measurable. -/
@[fun_prop]
theorem measurable_mapPointList {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) : Measurable (mapPointList f) := by
  refine measurable_from_pointList fun k ↦ ?_
  exact (measurable_sigmaMk_pointList k).comp
    (Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i))

/-- `filterPointList P` is measurable whenever `{x | P x}` is measurable. -/
@[fun_prop]
theorem measurable_filterPointList {X : Type*} [MeasurableSpace X] {P : X → Prop}
    (hP : MeasurableSet {x : X | P x}) : Measurable (filterPointList P) := by
  classical
  refine measurable_from_pointList fun k ↦ ?_
  intro s hs
  have hpart : (fun x : Fin k → X ↦ filterPointList P ⟨k, x⟩) ⁻¹' s =
      ⋃ I : Finset (Fin k),
        {x : Fin k → X | (Finset.univ.filter fun i : Fin k ↦ P (x i)) = I} ∩
          {x : Fin k → X |
            (⟨I.card, fun j ↦ x ((I.orderIsoOfFin rfl) j).1⟩ : PointList X) ∈ s} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      let I : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ P (x i)
      refine ⟨I, rfl, ?_⟩
      rwa [← filterPointList_eq_of_mem_iff (pts := (⟨k, x⟩ : PointList X)) P
        (fun i ↦ by simp [I])]
    · rintro ⟨I, hI, hx⟩
      rwa [filterPointList_eq_of_mem_iff (pts := (⟨k, x⟩ : PointList X)) (I := I) P
        (fun i ↦ by rw [← hI]; simp)]
  rw [hpart]
  refine MeasurableSet.iUnion fun I ↦ MeasurableSet.inter ?_ ?_
  · have hIeq : {x : Fin k → X | (Finset.univ.filter fun i : Fin k ↦ P (x i)) = I} =
        ⋂ i : Fin k, if i ∈ I then {x : Fin k → X | P (x i)} else {x : Fin k → X | ¬P (x i)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iInter]
      refine forall_congr' fun i ↦ ?_
      by_cases hi : i ∈ I <;> simp [hi]
    rw [hIeq]
    refine MeasurableSet.iInter fun i ↦ ?_
    split_ifs
    · exact measurable_pi_apply i hP
    · exact (measurable_pi_apply i hP).compl
  · have hmap : Measurable fun x : Fin k → X ↦
        (⟨I.card, fun j ↦ x ((I.orderIsoOfFin rfl) j).1⟩ : PointList X) :=
      (measurable_sigmaMk_pointList I.card).comp
        (Measurable.of_eval fun j ↦ measurable_pi_apply ((I.orderIsoOfFin rfl) j).1)
    exact hmap hs

/-- Split a `PointList X` according to a partition map `c : X → ι` into ordered sublists. -/
noncomputable def splitPointList {X ι : Type*} (c : X → ι) (pts : PointList X) :
    ι → PointList X :=
  fun j ↦ filterPointList (fun x ↦ c x = j) pts

/-- Coordinate characterization of `splitPointList`. -/
theorem splitPointList_apply {X ι : Type*} (c : X → ι) (pts : PointList X) (j : ι) :
    splitPointList c pts j = filterPointList (fun x ↦ c x = j) pts := by
  rfl

/-- `splitPointList c` is measurable when `c` is measurable into a space with measurable
singletons. -/
@[fun_prop]
theorem measurable_splitPointList {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {c : X → ι} (hc : Measurable c) :
    Measurable (splitPointList c) :=
  Measurable.of_eval fun j ↦ measurable_filterPointList (hc (measurableSet_singleton j))

/-- Conditional probability measure `Q[· | A]`, defaulting to `Q` when `Q A = 0`. -/
noncomputable def condProbOr {X : Type*} [MeasurableSpace X] (Q : Measure X) (A : Set X) :
    Measure X :=
  if Q A = 0 then Q else cond Q A

/-- `condProbOr Q A` is always a probability measure whenever `Q` is a probability measure. -/
instance isProbabilityMeasure_condProbOr {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (A : Set X) :
    IsProbabilityMeasure (condProbOr Q A) := by
  unfold condProbOr
  split_ifs with h
  · infer_instance
  · exact cond_isProbabilityMeasure h

/-- Scaling `condProbOr Q A` by `Q A` always recovers `Q.restrict A`. -/
theorem smul_condProbOr_eq_restrict {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (A : Set X) :
    Q A • condProbOr Q A = Q.restrict A := by
  unfold condProbOr
  split_ifs with h
  · rw [h, zero_smul, Measure.restrict_eq_zero.mpr h]
  · rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top Q A), one_smul]

/-- Pushing forward `poissonListLaw r Q` by `mapPointList f` pushes forward the point law `Q`. -/
theorem map_mapPointList_poissonListLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] {f : X → Y} (hf : Measurable f) :
    (poissonListLaw r Q).map (mapPointList f) = poissonListLaw r (Q.map f) := by
  ext s hs
  rw [Measure.map_apply (measurable_mapPointList hf) hs,
    poissonListLaw_apply r Q (measurable_mapPointList hf hs),
    poissonListLaw_apply r (Q.map f) hs]
  refine tsum_congr fun k ↦ ?_
  congr 1
  have hpi : (Measure.pi fun _ : Fin k ↦ Q).map (fun x : Fin k → X ↦ f ∘ x) =
      Measure.pi fun _ : Fin k ↦ Q.map f :=
    Measure.pi_map_pi (fun _ : Fin k ↦ hf.aemeasurable)
  have hcomp : Measurable fun x : Fin k → X ↦ f ∘ x :=
    Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hslice : MeasurableSet {y : Fin k → Y | (⟨k, y⟩ : PointList Y) ∈ s} :=
    (measurableSet_pointList_iff.mp hs) k
  rw [← hpi, Measure.map_apply hcomp hslice]
  rfl

/-- The length `Sigma.fst` of a `poissonListLaw r Q` sample has law `poissonMeasure r`. -/
theorem map_fst_poissonListLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] :
    (poissonListLaw r Q).map Sigma.fst = poissonMeasure r := by
  classical
  ext s hs
  have hfst : Measurable (Sigma.fst : PointList X → ℕ) :=
    measurable_from_pointList fun _ ↦ measurable_const
  rw [Measure.map_apply hfst hs, poissonListLaw_apply r Q (hfst hs)]
  have hslice (k : ℕ) :
      (Measure.pi fun _ : Fin k ↦ Q) {x : Fin k → X | (⟨k, x⟩ : PointList X) ∈ Sigma.fst ⁻¹' s} =
        if k ∈ s then 1 else 0 := by
    by_cases hk : k ∈ s <;> simp [hk]
  simp_rw [hslice]
  have hsum : (∑' k : ℕ, poissonMeasure r {k} * (if k ∈ s then 1 else 0)) =
      ∑' k : ℕ, s.indicator (fun m ↦ poissonMeasure r {m}) k := by
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ s <;> simp [hk]
  rw [hsum]
  have hunion : s = ⋃ k : ℕ, if k ∈ s then ({k} : Set ℕ) else ∅ := by
    ext k; simp
  conv_rhs => rw [hunion]
  rw [measure_iUnion]
  · refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ s <;> simp [hk]
  · intro i j hij
    change Disjoint (if i ∈ s then ({i} : Set ℕ) else ∅) (if j ∈ s then ({j} : Set ℕ) else ∅)
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simpa [hi, hj] using Set.disjoint_singleton.mpr hij
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · intro k
    by_cases hk : k ∈ s <;> simp

/-! ### Exact Poisson thinning on `PointList` -/

/-- Dependent helper for `orderIsoOfFin` round-trip across equal finsets. -/
private theorem orderIsoOfFin_symm_heq {α : Type*} [LinearOrder α]
    {s t : Finset α} (hst : s = t) (a : Fin s.card) (ht : ((s.orderIsoOfFin rfl a).1) ∈ t) :
    ((t.orderIsoOfFin rfl).symm ⟨(s.orderIsoOfFin rfl a).1, ht⟩ : Fin t.card) ≍ a := by
  subst hst
  refine heq_of_eq ?_
  exact (s.orderIsoOfFin rfl).symm_apply_apply a

/-- Helper equivalence regrouping `Fin N` by the fibers of a labeling `ℓ : Fin N → ι`. -/
private noncomputable def fiberEquiv {ι : Type*} [DecidableEq ι] {N : ℕ} (ℓ : Fin N → ι) :
    (Σ j : ι, Fin (Finset.univ.filter fun i : Fin N ↦ ℓ i = j).card) ≃ Fin N where
  toFun p := ((Finset.univ.filter fun i : Fin N ↦ ℓ i = p.1).orderIsoOfFin rfl p.2).1
  invFun i :=
    ⟨ℓ i, ((Finset.univ.filter fun a : Fin N ↦ ℓ a = ℓ i).orderIsoOfFin rfl).symm
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩⟩
  left_inv p := by
    rcases p with ⟨j, a⟩
    let s := Finset.univ.filter fun i : Fin N ↦ ℓ i = j
    have ha : ℓ ((s.orderIsoOfFin rfl a).1) = j :=
      (Finset.mem_filter.mp (s.orderIsoOfFin rfl a).2).2
    refine Sigma.ext ha ?_
    exact orderIsoOfFin_symm_heq (by rw [ha]) a _
  right_inv i := by
    let s := Finset.univ.filter fun a : Fin N ↦ ℓ a = ℓ i
    change ((s.orderIsoOfFin rfl) ((s.orderIsoOfFin rfl).symm
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)).1 = i
    simp

/-- Product of `Q.restrict A` equals `(Q A)^m • Measure.pi (condProbOr Q A)`. -/
private theorem pi_restrict_eq_pow_smul {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (A : Set X) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ Q.restrict A) =
      (Q A) ^ m • (Measure.pi fun _ : Fin m ↦ condProbOr Q A) := by
  refine Measure.pi_eq (μ := fun _ : Fin m ↦ Q.restrict A)
    (μ' := (Q A) ^ m • Measure.pi fun _ : Fin m ↦ condProbOr Q A) fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  have h1 : ∀ i : Fin m, (Q.restrict A) (s i) = Q A * condProbOr Q A (s i) := fun i ↦ by
    rw [← smul_condProbOr_eq_restrict Q A, smul_apply, smul_eq_mul]
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Restricting a product measure `Measure.pi (fun _ : Fin m ↦ Q)` to a cube
`Set.univ.pi (fun _ ↦ A)` gives `Measure.pi (fun _ : Fin m ↦ Q.restrict A)`. -/
private theorem pi_restrict_univ_pi {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (A : Set X) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ Q).restrict (Set.univ.pi fun _ : Fin m ↦ A) =
      Measure.pi fun _ : Fin m ↦ Q.restrict A := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_apply (hs i)]

/-- Currying a finite product measure over a sigma type preserves the product measure. -/
private theorem measurePreserving_piCurry_const {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (Q : Measure X) [IsProbabilityMeasure Q] (k : ι → ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (j : ι) (_ : Fin (k j)) ↦ X))
      (Measure.pi fun _ : Σ j : ι, Fin (k j) ↦ Q)
      (Measure.pi fun j : ι ↦ Measure.pi fun _ : Fin (k j) ↦ Q) := by
  let e2 := MeasurableEquiv.piCurry (fun (j : ι) (_ : Fin (k j)) ↦ X)
  have hsymm : MeasurePreserving e2.symm
      (Measure.pi fun j : ι ↦ Measure.pi fun _ : Fin (k j) ↦ Q)
      (Measure.pi fun _ : Σ j : ι, Fin (k j) ↦ Q) := by
    refine ⟨e2.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [MeasurableEquiv.map_apply]
    have hpre : e2.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j : ι ↦ Set.univ.pi fun a : Fin (k j) ↦ s ⟨j, a⟩ := by
      ext g
      simp [e2, MeasurableEquiv.piCurry, Sigma.forall, Sigma.uncurry]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p : Σ j : ι, Fin (k j) ↦ Q (s p))).symm
  exact hsymm.symm

/-- For a fixed label vector `ℓ : Fin N → ι`, compute the measure of tuples `x : Fin N → X`
having labels `ℓ` and falling into target sublist events `E j`. -/
private theorem pi_measure_fixed_labels {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (Q : Measure X) [IsProbabilityMeasure Q] {c : X → ι} (hc : Measurable c)
    (E : ι → Set (PointList X)) (hE : ∀ j, MeasurableSet (E j))
    (N : ℕ) (ℓ : Fin N → ι) :
    (Measure.pi fun _ : Fin N ↦ Q)
        {x : Fin N → X | (∀ i : Fin N, c (x i) = ℓ i) ∧ ∀ j : ι,
          filterPointList (fun a ↦ c a = j) ⟨N, x⟩ ∈ E j} =
      ∏ j : ι, (Q (c ⁻¹' {j})) ^ (Finset.univ.filter fun i : Fin N ↦ ℓ i = j).card *
        (Measure.pi fun _ : Fin (Finset.univ.filter fun i : Fin N ↦ ℓ i = j).card ↦
            condProbOr Q (c ⁻¹' {j}))
          {y | (⟨_, y⟩ : PointList X) ∈ E j} := by
  classical
  let k : ι → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin N ↦ ℓ i = j).card
  let e1 : (Fin N → X) ≃ᵐ ((Σ j : ι, Fin (k j)) → X) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ X) (fiberEquiv ℓ)).symm
  let e2 : ((Σ j : ι, Fin (k j)) → X) ≃ᵐ ((j : ι) → Fin (k j) → X) :=
    MeasurableEquiv.piCurry (fun (j : ι) (_ : Fin (k j)) ↦ X)
  let e : (Fin N → X) ≃ᵐ ((j : ι) → Fin (k j) → X) := e1.trans e2
  have he_apply (x : Fin N → X) (j : ι) (a : Fin (k j)) :
      e x j a = x (fiberEquiv ℓ ⟨j, a⟩) := by
    change (e1 x) ⟨j, a⟩ = x (fiberEquiv ℓ ⟨j, a⟩)
    exact Equiv.piCongrLeft_symm_apply (fun _ : Fin N ↦ X) (fiberEquiv ℓ) x ⟨j, a⟩
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin N ↦ Q)
      (Measure.pi fun j : ι ↦ Measure.pi fun _ : Fin (k j) ↦ Q) :=
    (measurePreserving_piCurry_const Q k).comp
      (measurePreserving_piCongrLeft (fun _ : Fin N ↦ Q) (fiberEquiv ℓ)).symm
  let B (j : ι) : Set (Fin (k j) → X) :=
    {y : Fin (k j) → X | (∀ a : Fin (k j), y a ∈ c ⁻¹' {j}) ∧ (⟨k j, y⟩ : PointList X) ∈ E j}
  have hB_meas (j : ι) : MeasurableSet (B j) := by
    have hBeq : B j = (⋂ a : Fin (k j), (fun y : Fin (k j) → X ↦ y a) ⁻¹' (c ⁻¹' {j})) ∩
        {y : Fin (k j) → X | (⟨k j, y⟩ : PointList X) ∈ E j} := by
      ext y; simp [B]
    rw [hBeq]
    exact (MeasurableSet.iInter fun a ↦
        (measurable_pi_apply a) (hc (measurableSet_singleton j))).inter
      ((measurableSet_pointList_iff.mp (hE j)) (k j))
  have hfilt_eq (x : Fin N → X) (hlab : ∀ i : Fin N, c (x i) = ℓ i) (j : ι) :
      filterPointList (fun a ↦ c a = j) ⟨N, x⟩ = ⟨k j, e x j⟩ := by
    rw [filterPointList_eq_of_mem_iff (pts := (⟨N, x⟩ : PointList X)) (fun a ↦ c a = j)
      (I := Finset.univ.filter fun i : Fin N ↦ ℓ i = j) (fun i ↦ by simp [hlab i])]
    refine Sigma.ext rfl (heq_of_eq (funext fun a ↦ ?_))
    exact (he_apply x j a).symm
  have hpre : {x : Fin N → X | (∀ i : Fin N, c (x i) = ℓ i) ∧ ∀ j : ι,
        filterPointList (fun a ↦ c a = j) ⟨N, x⟩ ∈ E j} =
      e ⁻¹' Set.univ.pi B := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, B, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hlab, hmem⟩ j
      refine ⟨fun a ↦ ?_, ?_⟩
      · rw [he_apply x j a, hlab]
        exact (Finset.mem_filter.mp
          ((Finset.univ.filter fun i : Fin N ↦ ℓ i = j).orderIsoOfFin rfl a).2).2
      · rw [← hfilt_eq x hlab j]
        exact hmem j
    · intro h
      have hlab : ∀ i : Fin N, c (x i) = ℓ i := by
        intro i
        let p := (fiberEquiv ℓ).symm i
        have hp : fiberEquiv ℓ p = i := (fiberEquiv ℓ).apply_symm_apply i
        have h1 := (h p.1).1 p.2
        rw [he_apply x p.1 p.2, hp] at h1
        exact h1
      refine ⟨hlab, fun j ↦ ?_⟩
      rw [hfilt_eq x hlab j]
      exact (h j).2
  rw [hpre, he_mp.measure_preimage (MeasurableSet.univ_pi hB_meas).nullMeasurableSet,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hBsplit : B j =
      {y : Fin (k j) → X | (⟨k j, y⟩ : PointList X) ∈ E j} ∩
        Set.univ.pi (fun _ : Fin (k j) ↦ c ⁻¹' {j}) := by
    ext y
    simp [B, and_comm]
  rw [hBsplit, ← Measure.restrict_apply ((measurableSet_pointList_iff.mp (hE j)) (k j)),
    pi_restrict_univ_pi Q (c ⁻¹' {j}) (k j),
    pi_restrict_eq_pow_smul Q (c ⁻¹' {j}) (k j), smul_apply, smul_eq_mul]

/-- Factoring a product of `ENNReal` series over `Fin n → ℕ`. -/
private theorem ennreal_tsum_prod_fin : ∀ (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞),
    (∑' k : Fin n → ℕ, ∏ j : Fin n, f j (k j)) = ∏ j : Fin n, ∑' m : ℕ, f j m
  | 0, f => by
    have hu : Unique (Fin 0 → ℕ) := inferInstance
    rw [tsum_fintype]
    simp
  | n + 1, f => by
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    rw [← e.tsum_eq]
    have hprod (p : ℕ × (Fin n → ℕ)) :
        (∏ j : Fin (n + 1), f j (e p j)) = f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hprod]
    rw [tsum_prod', Fin.prod_univ_succ]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ennreal_tsum_prod_fin n (fun j m ↦ f j.succ m)]

/-- Summing a product of `ENNReal` series over `ι → ℕ` factors across coordinates. -/
private theorem ennreal_tsum_prod_pi {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ≥0∞) :
    (∑' k : ι → ℕ, ∏ j : ι, f j (k j)) = ∏ j : ι, ∑' m : ℕ, f j m := by
  let e := Fintype.equivFin ι
  let eFun : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e.symm
  rw [← eFun.tsum_eq]
  have hprod (k : Fin (Fintype.card ι) → ℕ) :
      (∏ j : ι, f j (eFun k j)) = ∏ a : Fin (Fintype.card ι), f (e.symm a) (k a) := by
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [eFun]
  simp_rw [hprod]
  rw [ennreal_tsum_prod_fin, ← e.symm.prod_comp]

/-- **Master Poisson Thinning Theorem on `PointList X`**: splitting a `poissonListLaw r Q`
configuration by a measurable map `c : X → ι` yields independent Poisson point lists with rates
`r * (Q (c ⁻¹' {j})).toNNReal` and conditional point laws `condProbOr Q (c ⁻¹' {j})`. -/
theorem map_splitPointList_poissonListLaw {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] {c : X → ι} (hc : Measurable c) :
    (poissonListLaw r Q).map (splitPointList c) =
      Measure.pi fun j : ι ↦
        poissonListLaw (r * (Q (c ⁻¹' {j})).toNNReal) (condProbOr Q (c ⁻¹' {j})) := by
  classical
  have hmap_prob : IsProbabilityMeasure (Q.map c) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  obtain ⟨p, hp⟩ := (Q.map c).exists_categoricalMeasure_eq
  have hp_w (j : ι) : (p.weights j : ℝ≥0∞) = Q (c ⁻¹' {j}) := by
    have h1 := congrArg (fun μ : Measure ι ↦ μ {j}) hp
    simpa only [TauCeti.Probability.categoricalMeasure_singleton,
      Measure.map_apply hc (measurableSet_singleton j)] using h1
  have hp_nn (j : ι) : p.weights j = (Q (c ⁻¹' {j})).toNNReal := by
    rw [← hp_w j, ENNReal.toNNReal_coe]
  refine (Measure.pi_eq fun E hE ↦ ?_).symm
  rw [Measure.map_apply (measurable_splitPointList hc) (MeasurableSet.univ_pi hE),
    poissonListLaw_apply r Q ((measurable_splitPointList hc) (MeasurableSet.univ_pi hE))]
  have hslice (N : ℕ) :
      (Measure.pi fun _ : Fin N ↦ Q)
          {x : Fin N → X | ⟨N, x⟩ ∈ splitPointList c ⁻¹' Set.univ.pi E} =
        ∑' k : ι → ℕ,
          TauCeti.Probability.multinomialMeasure N p {k} *
            ∏ j : ι, (Measure.pi fun _ : Fin (k j) ↦ condProbOr Q (c ⁻¹' {j}))
              {y | (⟨k j, y⟩ : PointList X) ∈ E j} := by
    have hdisj_union : {x : Fin N → X | ⟨N, x⟩ ∈ splitPointList c ⁻¹' Set.univ.pi E} =
        ⋃ ℓ : Fin N → ι,
          {x : Fin N → X | (∀ i : Fin N, c (x i) = ℓ i) ∧ ∀ j : ι,
            filterPointList (fun a ↦ c a = j) ⟨N, x⟩ ∈ E j} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, splitPointList,
        Set.mem_iUnion]
      constructor
      · intro hx
        exact ⟨fun i ↦ c (x i), fun _ ↦ rfl, hx⟩
      · rintro ⟨ℓ, _, hx⟩
        exact hx
    have hmeas_ℓ (ℓ : Fin N → ι) :
        MeasurableSet {x : Fin N → X | (∀ i : Fin N, c (x i) = ℓ i) ∧ ∀ j : ι,
          filterPointList (fun a ↦ c a = j) ⟨N, x⟩ ∈ E j} := by
      have heq : {x : Fin N → X | (∀ i : Fin N, c (x i) = ℓ i) ∧ ∀ j : ι,
            filterPointList (fun a ↦ c a = j) ⟨N, x⟩ ∈ E j} =
          (⋂ i : Fin N, (fun x : Fin N → X ↦ x i) ⁻¹' (c ⁻¹' {ℓ i})) ∩
            ⋂ j : ι, (fun x : Fin N → X ↦ filterPointList (fun a ↦ c a = j) ⟨N, x⟩) ⁻¹' E j := by
        ext x; simp
      rw [heq]
      exact (MeasurableSet.iInter fun i ↦
          (measurable_pi_apply i) (hc (measurableSet_singleton (ℓ i)))).inter
        (MeasurableSet.iInter fun j ↦
          ((measurable_filterPointList (hc (measurableSet_singleton j))).comp
            (measurable_sigmaMk_pointList N)) (hE j))
    have hdisj_ℓ : Pairwise fun ℓ₁ ℓ₂ : Fin N → ι ↦
        Disjoint
          {x : Fin N → X | (∀ i : Fin N, c (x i) = ℓ₁ i) ∧ ∀ j : ι,
            filterPointList (fun a ↦ c a = j) ⟨N, x⟩ ∈ E j}
          {x : Fin N → X | (∀ i : Fin N, c (x i) = ℓ₂ i) ∧ ∀ j : ι,
            filterPointList (fun a ↦ c a = j) ⟨N, x⟩ ∈ E j} := by
      intro ℓ₁ ℓ₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      funext i
      exact (hx₁.1 i).symm.trans (hx₂.1 i)
    rw [hdisj_union, measure_iUnion hdisj_ℓ hmeas_ℓ, tsum_fintype]
    simp_rw [pi_measure_fixed_labels Q hc E hE N, Finset.prod_mul_distrib]
    let counts (ℓ : Fin N → ι) : ι → ℕ :=
      fun j ↦ (Finset.univ.filter fun i : Fin N ↦ ℓ i = j).card
    let F (k : ι → ℕ) : ℝ≥0∞ :=
      ∏ j : ι, (Measure.pi fun _ : Fin (k j) ↦ condProbOr Q (c ⁻¹' {j}))
        {y | (⟨k j, y⟩ : PointList X) ∈ E j}
    have hmult (k : ι → ℕ) :
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N → ι ↦ counts ℓ = k),
            ∏ j : ι, (Q (c ⁻¹' {j})) ^ (counts ℓ j)) =
          TauCeti.Probability.multinomialMeasure N p {k} := by
      have hcat := congrArg (fun μ : Measure (ι → ℕ) ↦ μ {k})
        (TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin N) p)
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
        Fintype.card_fin] at hcat
      rw [← hcat]
      have hpre_k : (fun (ℓ : Fin N → ι) (j : ι) ↦ (Finset.univ.filter fun i ↦ ℓ i = j).card) ⁻¹'
          {k} = ↑(Finset.univ.filter fun ℓ : Fin N → ι ↦ counts ℓ = k) := by
        ext ℓ; simp [counts]
      rw [hpre_k, ← sum_measure_singleton]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Measure.pi_singleton]
      simp_rw [TauCeti.Probability.categoricalMeasure_singleton, hp_w]
      have hfiber : (∏ i : Fin N, Q (c ⁻¹' {ℓ i})) =
          ∏ j : ι, (Q (c ⁻¹' {j})) ^ (counts ℓ j) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := ℓ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hconst : (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ ℓ i = j), Q (c ⁻¹' {ℓ i})) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin N ↦ ℓ i = j), Q (c ⁻¹' {j}) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
        rw [hconst, Finset.prod_const]
      exact hfiber.symm
    let S : Finset (ι → ℕ) := Finset.univ.image counts
    have hgroup :
        (∑ ℓ : Fin N → ι, (∏ j : ι, (Q (c ⁻¹' {j})) ^ (counts ℓ j)) * F (counts ℓ)) =
          ∑ k ∈ S, TauCeti.Probability.multinomialMeasure N p {k} * F k := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := counts) (t := S)
        (fun ℓ _ ↦ Finset.mem_image_of_mem counts (Finset.mem_univ ℓ))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfactor :
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N → ι ↦ counts ℓ = k),
              (∏ j : ι, (Q (c ⁻¹' {j})) ^ (counts ℓ j)) * F (counts ℓ)) =
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N → ι ↦ counts ℓ = k),
              ∏ j : ι, (Q (c ⁻¹' {j})) ^ (counts ℓ j)) * F k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [(Finset.mem_filter.mp hℓ).2]
      rw [hfactor, hmult k]
    rw [hgroup]
    refine (tsum_eq_sum fun k hk ↦ ?_).symm
    have hzero : TauCeti.Probability.multinomialMeasure N p {k} = 0 := by
      rw [← hmult k]
      have hemp : Finset.univ.filter (fun ℓ : Fin N → ι ↦ counts ℓ = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ℓ _ heq
        exact hk (Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ ℓ, heq⟩)
      rw [hemp, Finset.sum_empty]
    simp [hzero]
  simp_rw [hslice, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  have hbind (k : ι → ℕ) :
      (∑' N : ℕ, poissonMeasure r {N} *
          (TauCeti.Probability.multinomialMeasure N p {k} *
            ∏ j : ι, (Measure.pi fun _ : Fin (k j) ↦ condProbOr Q (c ⁻¹' {j}))
              {y | (⟨k j, y⟩ : PointList X) ∈ E j})) =
        ∏ j : ι, poissonMeasure (r * p.weights j) {k j} *
          (Measure.pi fun _ : Fin (k j) ↦ condProbOr Q (c ⁻¹' {j}))
            {y | (⟨k j, y⟩ : PointList X) ∈ E j} := by
    simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
    have hbm := congrArg (fun μ : Measure (ι → ℕ) ↦ μ {k})
      (TauCeti.Probability.bind_poissonMeasure_multinomialMeasure r p)
    rw [Measure.bind_apply (measurableSet_singleton k) (.of_discrete), lintegral_countable',
      Measure.pi_singleton] at hbm
    have hbm' : (∑' N : ℕ, poissonMeasure r {N} *
        TauCeti.Probability.multinomialMeasure N p {k}) =
        ∏ j : ι, poissonMeasure (r * p.weights j) {k j} := by
      simpa only [mul_comm] using hbm
    rw [hbm', ← Finset.prod_mul_distrib]
  simp_rw [hbind]
  rw [ennreal_tsum_prod_pi (fun j m ↦ poissonMeasure (r * p.weights j) {m} *
    (Measure.pi fun _ : Fin m ↦ condProbOr Q (c ⁻¹' {j})) {y | (⟨m, y⟩ : PointList X) ∈ E j})]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [poissonListLaw_apply (r * (Q (c ⁻¹' {j})).toNNReal) (condProbOr Q (c ⁻¹' {j})) (hE j),
    hp_nn j]

/-- Binary Poisson thinning: filtering a `poissonListLaw r Q` sample to a measurable set `A`
yields `poissonListLaw (r * (Q A).toNNReal) (condProbOr Q A)`. -/
theorem map_filterPointList_poissonListLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] {A : Set X} (hA : MeasurableSet A) :
    (poissonListLaw r Q).map (filterPointList (fun x ↦ x ∈ A)) =
      poissonListLaw (r * (Q A).toNNReal) (condProbOr Q A) := by
  classical
  let c : X → Bool := fun x ↦ decide (x ∈ A)
  have hc : Measurable c := by
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · have : c ⁻¹' {false} = Aᶜ := by ext x; simp [c]
      rw [this]; exact hA.compl
    · have : c ⁻¹' {true} = A := by ext x; simp [c]
      rw [this]; exact hA
  have hpre_true : c ⁻¹' {true} = A := by ext x; simp [c]
  have hproj := congrArg (fun μ : Measure (Bool → PointList X) ↦ μ.map (fun f ↦ f true))
    (map_splitPointList_poissonListLaw r Q hc)
  rw [Measure.map_map (measurable_pi_apply true) (measurable_splitPointList hc),
    (measurePreserving_eval _ true).map_eq, hpre_true] at hproj
  rw [← hproj]
  congr 1
  funext pts
  change filterPointList (fun x ↦ x ∈ A) pts = filterPointList (fun x ↦ c x = true) pts
  exact filterPointList_congr fun i ↦ by simp [c]

/-! ### Pareto weight measure formulas (Section 2, "Lowest Weights Dominate") -/

/-- Exact tail probability of the Pareto$(1, \tau - 1)$ weight distribution:
$\Pr[w_v \ge w] = w^{-(\tau - 1)}$ for $w \ge 1$ and $\tau > 1$. -/
theorem weightMeasure_Ici {τ w : ℝ} (hτ : 1 < τ) (hw : 1 ≤ w) :
    weightMeasure τ (Set.Ici w) = ENNReal.ofReal (w ^ (-(τ - 1))) := by
  have hr : 0 < τ - 1 := sub_pos.mpr hτ
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
  rw [weightMeasure_eq_paretoMeasure, ProbabilityTheory.paretoMeasure,
    withDensity_apply _ measurableSet_Ici]
  have hcongr : ∫⁻ x in Set.Ici w, ProbabilityTheory.paretoPDF 1 (τ - 1) x =
      ∫⁻ x in Set.Ici w, ENNReal.ofReal ((τ - 1) * x ^ (-τ)) := by
    refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
    rw [ProbabilityTheory.paretoPDF_of_le (hw.trans hx), Real.one_rpow, mul_one,
      show -(τ - 1 + 1) = -τ by ring]
  rw [hcongr]
  have hint : IntegrableOn (fun x : ℝ ↦ (τ - 1) * x ^ (-τ)) (Set.Ioi w) volume := by
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) hw0).const_mul (τ - 1)
  have hnn : ∀ᵐ x ∂volume.restrict (Set.Ici w), 0 ≤ (τ - 1) * x ^ (-τ) := by
    rw [ae_restrict_iff' measurableSet_Ici]
    exact ae_of_all _ fun x hx ↦ by positivity [lt_of_lt_of_le hw0 hx]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hint) hnn]
  congr 1
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hw0]
  have hne : -τ + 1 ≠ 0 := by linarith
  have hsub : -τ + 1 = -(τ - 1) := by ring
  rw [hsub]
  field_simp

/-- Real-valued tail probability $\Pr[w_v \ge w] = w^{-(\tau - 1)}$ for $w \ge 1$. -/
theorem weightMeasure_real_Ici {τ w : ℝ} (hτ : 1 < τ) (hw : 1 ≤ w) :
    (weightMeasure τ).real (Set.Ici w) = w ^ (-(τ - 1)) := by
  rw [measureReal_def, weightMeasure_Ici hτ hw, ENNReal.toReal_ofReal (by positivity)]

/-- Exact interval probability $\Pr[w_v \in [w_1, w_2)] = w_1^{-(\tau - 1)} - w_2^{-(\tau - 1)}$
for $1 \le w_1 \le w_2$. -/
theorem weightMeasure_Ico {τ w₁ w₂ : ℝ} (hτ : 1 < τ) (hw₁ : 1 ≤ w₁) (hw : w₁ ≤ w₂) :
    weightMeasure τ (Set.Ico w₁ w₂) = ENNReal.ofReal (w₁ ^ (-(τ - 1)) - w₂ ^ (-(τ - 1))) := by
  let _ := isProbabilityMeasure_weightMeasure hτ
  have hw2pos : 0 < w₂ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hw₁) hw
  have hdisj : Disjoint (Set.Ico w₁ w₂) (Set.Ici w₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2 h1.2
  have hunion : Set.Ico w₁ w₂ ∪ Set.Ici w₂ = Set.Ici w₁ := Set.Ico_union_Ici_eq_Ici hw
  have hadd := measure_union hdisj measurableSet_Ici (μ := weightMeasure τ)
  rw [hunion, weightMeasure_Ici hτ hw₁, weightMeasure_Ici hτ (hw₁.trans hw)] at hadd
  have hfin : ENNReal.ofReal (w₂ ^ (-(τ - 1))) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_sub _ (Real.rpow_nonneg hw2pos.le _), hadd,
    ENNReal.add_sub_cancel_right hfin]

/-- Real-valued interval probability for `weightMeasure τ`. -/
theorem weightMeasure_real_Ico {τ w₁ w₂ : ℝ} (hτ : 1 < τ) (hw₁ : 1 ≤ w₁) (hw : w₁ ≤ w₂) :
    (weightMeasure τ).real (Set.Ico w₁ w₂) = w₁ ^ (-(τ - 1)) - w₂ ^ (-(τ - 1)) := by
  have hle : w₂ ^ (-(τ - 1)) ≤ w₁ ^ (-(τ - 1)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hw (by linarith)
  rw [measureReal_def, weightMeasure_Ico hτ hw₁ hw, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

/-- **Lowest Weights Dominate** (Section 2): if $w_2 \ge c \cdot w_1$ with $c > 1$, then
$\Pr[w_v \in [w_1, w_2)] \ge w_1^{-(\tau - 1)} (1 - c^{-(\tau - 1)})$. -/
theorem lowest_weights_dominate {τ w₁ w₂ c : ℝ} (hτ : 1 < τ) (hw₁ : 1 ≤ w₁) (hc : 1 < c)
    (hw₂ : c * w₁ ≤ w₂) :
    w₁ ^ (-(τ - 1)) * (1 - c ^ (-(τ - 1))) ≤ (weightMeasure τ).real (Set.Ico w₁ w₂) := by
  have hw1pos : 0 < w₁ := lt_of_lt_of_le zero_lt_one hw₁
  have hcpos : 0 < c := lt_trans zero_lt_one hc
  have hw12 : w₁ ≤ w₂ := by nlinarith
  rw [weightMeasure_real_Ico hτ hw₁ hw12]
  have h1 : w₂ ^ (-(τ - 1)) ≤ (c * w₁) ^ (-(τ - 1)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hcpos hw1pos) hw₂ (by linarith)
  rw [Real.mul_rpow hcpos.le hw1pos.le] at h1
  linarith

/-- Under `weightMeasure τ`, weights are almost surely at least `1`. -/
theorem weightMeasure_ae_ge_one {τ : ℝ} (hτ : 1 < τ) :
    ∀ᵐ w ∂weightMeasure τ, 1 ≤ w := by
  let _ := isProbabilityMeasure_weightMeasure hτ
  rw [ae_iff]
  have hcompl : {w : ℝ | ¬(1 ≤ w)} = (Set.Ici (1 : ℝ))ᶜ := by ext w; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Ici, weightMeasure_Ici hτ le_rfl]
  simp

/-! ### Box uniform volumes, balls, and affine cell rescaling -/

/-- The `boxUniform d` measure of a closed cell `C.toSet` is `C.width ^ d`. -/
theorem boxUniform_cell_toSet {d : ℕ} (C : Cell d) :
    boxUniform d C.toSet = ENNReal.ofReal (C.width ^ d) := by
  rw [boxUniform_eq_pi, C.toSet_eq_pi, Measure.pi_pi]
  have hcoord (i : Fin d) :
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (C.corner i) (C.corner i + C.width)) =
        ENNReal.ofReal C.width := by
    rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (C.corner_nonneg i) (C.corner_add_le_one i)),
      Real.volume_Icc, add_sub_cancel_left]
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow C.width_pos.le]

/-- The `boxUniform d` measure of a half-open cell `C.toHalfOpenSet` is `C.width ^ d`. -/
theorem boxUniform_cell_toHalfOpenSet {d : ℕ} (C : Cell d) :
    boxUniform d C.toHalfOpenSet = ENNReal.ofReal (C.width ^ d) := by
  rw [boxUniform_eq_pi, C.toHalfOpenSet_eq_pi, Measure.pi_pi]
  have hcoord (i : Fin d) :
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ico (C.corner i) (C.corner i + C.width)) =
        ENNReal.ofReal C.width := by
    have hsub : Set.Ico (C.corner i) (C.corner i + C.width) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Ico_subset_Icc_self.trans
        (Set.Icc_subset_Icc (C.corner_nonneg i) (C.corner_add_le_one i))
    rw [Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub,
      Real.volume_Ico, add_sub_cancel_left]
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow C.width_pos.le]

/-- A closed cell and its half-open interior differ by a `boxUniform`-null boundary. -/
theorem boxUniform_cell_diff_zero {d : ℕ} (C : Cell d) :
    boxUniform d (C.toSet \ C.toHalfOpenSet) = 0 := by
  rw [measure_sdiff C.toHalfOpenSet_subset_toSet C.measurableSet_toHalfOpenSet.nullMeasurableSet
    (measure_ne_top _ _), boxUniform_cell_toSet, boxUniform_cell_toHalfOpenSet, tsub_self]

/-- For any point `x ∈ [0, 1]^d` and radius `0 ≤ r ≤ 1`, the $L_\infty$ closed ball around `x`
has `boxUniform d`-measure at least `r ^ d` (without boundary loss). -/
theorem boxUniform_ball_ge {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitBox d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r ^ d) ≤ boxUniform d {y : Fin d → ℝ | dist x y ≤ r} := by
  have hsub : Set.univ.pi (fun i : Fin d ↦ Set.Icc (max 0 (x i - r)) (min 1 (x i + r))) ⊆
      {y : Fin d → ℝ | dist x y ≤ r} := by
    intro y hy
    rw [Set.mem_ofPred_eq, dist_pi_le_iff hr0]
    intro i
    have hyi := hy i (Set.mem_univ i)
    rw [Real.dist_eq, abs_le]
    have hlo : x i - r ≤ y i := (le_max_right 0 (x i - r)).trans hyi.1
    have hhi : y i ≤ x i + r := hyi.2.trans (min_le_right 1 (x i + r))
    constructor <;> linarith
  refine le_trans ?_ (measure_mono hsub)
  have hpow : ENNReal.ofReal (r ^ d) = ∏ _i : Fin d, ENNReal.ofReal r := by
    simp [ENNReal.ofReal_pow hr0]
  rw [boxUniform_eq_pi, Measure.pi_pi, hpow]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have hxi := mem_unitBox_iff.mp hx i
  have hsubI : Set.Icc (max 0 (x i - r)) (min 1 (x i + r)) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsubI, Real.volume_Icc]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hxr : r ≤ x i
  · have h1 : max 0 (x i - r) = x i - r := max_eq_right (by linarith)
    have h2 : x i ≤ min 1 (x i + r) := le_min hxi.2 (by linarith)
    linarith
  · have h1 : max 0 (x i - r) = 0 := max_eq_left (by linarith)
    have h2 : r ≤ min 1 (x i + r) := le_min hr1 (by linarith)
    linarith

/-- Under `boxUniform d`, points lie in `unitBox d` almost surely. -/
theorem boxUniform_ae_mem_unitBox (d : ℕ) : ∀ᵐ x ∂boxUniform d, x ∈ unitBox d := by
  rw [ae_iff]
  have hmeas : boxUniform d (unitBox d) = 1 := by
    rw [boxUniform_eq_pi, unitBox_eq_pi, Measure.pi_pi]
    simp
  change boxUniform d (unitBox d)ᶜ = 0
  rw [prob_compl_eq_one_sub (measurableSet_unitBox d), hmeas, tsub_self]

/-- Conditioning `boxUniform d` on a cell `C` and pushing forward by `C.rescale` recovers
`boxUniform d`. -/
theorem map_rescale_condProbOr_boxUniform {d : ℕ} (C : Cell d) :
    (condProbOr (boxUniform d) C.toSet).map C.rescale = boxUniform d := by
  have hpos : boxUniform d C.toSet ≠ 0 := by
    rw [boxUniform_cell_toSet]
    exact (ENNReal.ofReal_pos.mpr (pow_pos C.width_pos d)).ne'
  rw [condProbOr, ite_eq_right hpos, ProbabilityTheory.cond]
  have hw : 0 < C.width := C.width_pos
  rw [boxUniform_eq_pi]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply C.measurable_rescale (MeasurableSet.univ_pi hs), smul_apply, smul_eq_mul,
    Measure.restrict_apply (C.measurable_rescale (MeasurableSet.univ_pi hs))]
  have hpre : C.rescale ⁻¹' Set.univ.pi s ∩ C.toSet =
      Set.univ.pi fun i : Fin d ↦
        (fun t : ℝ ↦ (t - C.corner i) / C.width) ⁻¹' (s i ∩ Set.Icc 0 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi, C.rescale_apply,
      C.mem_toSet_iff, Set.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, ?_, ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ ?_⟩⟩
    · exact div_nonneg (sub_nonneg.mpr (h2 i).1) hw.le
    · exact (div_le_one hw).mpr (sub_le_iff_le_add'.mpr (h2 i).2)
    · have h2 := (h i).2
      exact ⟨sub_nonneg.mp ((div_nonneg_iff.mp h2.1).resolve_right
          (fun hc ↦ not_lt.mpr hc.2 hw) |>.1),
        sub_le_iff_le_add'.mp ((div_le_one hw).mp h2.2)⟩
  rw [hpre, Measure.pi_pi]
  have hcoord (i : Fin d) :
      (volume.restrict (Set.Icc (0 : ℝ) 1))
          ((fun t : ℝ ↦ (t - C.corner i) / C.width) ⁻¹' (s i ∩ Set.Icc 0 1)) =
        ENNReal.ofReal C.width * (volume.restrict (Set.Icc (0 : ℝ) 1)) (s i) := by
    have hmeas_i : MeasurableSet (s i ∩ Set.Icc 0 1) := (hs i).inter measurableSet_Icc
    have hsub : (fun t : ℝ ↦ (t - C.corner i) / C.width) ⁻¹' (s i ∩ Set.Icc 0 1) ⊆
        Set.Icc (0 : ℝ) 1 := by
      intro t ht
      have ht1 : 0 ≤ (t - C.corner i) / C.width := ht.2.1
      have ht2 : (t - C.corner i) / C.width ≤ 1 := ht.2.2
      have hlo : C.corner i ≤ t :=
        sub_nonneg.mp ((div_nonneg_iff.mp ht1).resolve_right (fun hc ↦ not_lt.mpr hc.2 hw) |>.1)
      have hhi : t ≤ C.corner i + C.width := sub_le_iff_le_add'.mp ((div_le_one hw).mp ht2)
      exact ⟨(C.corner_nonneg i).trans hlo, hhi.trans (C.corner_add_le_one i)⟩
    have hm_pre :
        MeasurableSet ((fun t : ℝ ↦ (t - C.corner i) / C.width) ⁻¹' (s i ∩ Set.Icc 0 1)) :=
      ((measurable_id.sub measurable_const).div_const C.width) hmeas_i
    rw [Measure.restrict_apply hm_pre, Set.inter_eq_left.mpr hsub, Measure.restrict_apply (hs i)]
    have hpre_eq : (fun t : ℝ ↦ (t - C.corner i) / C.width) ⁻¹' (s i ∩ Set.Icc 0 1) =
        (fun t : ℝ ↦ t + -C.corner i) ⁻¹'
          ((fun u : ℝ ↦ u * C.width⁻¹) ⁻¹' (s i ∩ Set.Icc 0 1)) := by
      ext t
      simp [sub_eq_add_neg, div_eq_mul_inv]
    rw [hpre_eq, measure_preimage_add_right, Real.volume_preimage_mul_right (inv_ne_zero hw.ne'),
      inv_inv, abs_of_pos hw]
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hw.le]
  rw [← boxUniform_eq_pi, boxUniform_cell_toSet, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hw d)).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- Conditioning `vertexLaw d τ` on `C.toSet ×ˢ univ` and rescaling positions via `C.rescale`
recovers `vertexLaw d τ`. -/
theorem map_rescale_condProbOr_vertexLaw {d : ℕ} {τ : ℝ} (hτ : 1 < τ) (C : Cell d) :
    (condProbOr (vertexLaw d τ) (C.toSet ×ˢ Set.univ)).map
        (fun v : VertexState d ↦ (C.rescale v.1, v.2)) =
      vertexLaw d τ := by
  let _ := isProbabilityMeasure_weightMeasure hτ
  let _ := isProbabilityMeasure_vertexLaw d hτ
  have hposC : boxUniform d C.toSet ≠ 0 := by
    rw [boxUniform_cell_toSet]
    exact (ENNReal.ofReal_pos.mpr (pow_pos C.width_pos d)).ne'
  have hmass : vertexLaw d τ (C.toSet ×ˢ Set.univ) = boxUniform d C.toSet := by
    rw [vertexLaw_eq_prod, Measure.prod_prod, measure_univ, mul_one]
  have hcond : condProbOr (vertexLaw d τ) (C.toSet ×ˢ Set.univ) =
      (condProbOr (boxUniform d) C.toSet).prod (weightMeasure τ) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [condProbOr, hmass, ite_eq_right hposC, condProbOr, ite_eq_right hposC,
      ProbabilityTheory.cond, ProbabilityTheory.cond, hmass, vertexLaw_eq_prod,
      smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hs.prod ht), Measure.restrict_apply hs,
      Set.prod_inter_prod, Set.inter_univ, Measure.prod_prod, mul_assoc]
  rw [hcond, vertexLaw_eq_prod]
  have hmp : ((condProbOr (boxUniform d) C.toSet).prod (weightMeasure τ)).map
      (Prod.map C.rescale id) =
      ((condProbOr (boxUniform d) C.toSet).map C.rescale).prod ((weightMeasure τ).map id) :=
    (Measure.map_prod_map _ _ C.measurable_rescale measurable_id).symm
  simpa only [Prod.map_def, id_eq, map_rescale_condProbOr_boxUniform, Measure.map_id] using hmp

/-! ### Poisson concentration bounds -/

/-- Exact probability that a Poisson($r$) variable is positive: `1 - exp (-r)`. -/
theorem poissonMeasure_real_pos (r : ℝ≥0) :
    Po(r).real {k : ℕ | 0 < k} = 1 - Real.exp (-(r : ℝ)) :=
  TauCeti.Probability.poissonMeasure_real_tail_zero r

/-- Exponential upper tail for a Poisson($r$) random variable:
$\Pr[\mathrm{Po}(r) \ge 2r] \le \exp(-(2 \log 2 - 1) r)$. -/
theorem poissonMeasure_real_ge_two_mul (r : ℝ≥0) :
    Po(r).real {k : ℕ | 2 * (r : ℝ) ≤ (k : ℝ)} ≤
      Real.exp (-(2 * Real.log 2 - 1) * (r : ℝ)) := by
  have hsum_exp : HasSum (fun k : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) *
      (2 : ℝ) ^ k) (Real.exp (r : ℝ)) := by
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (2 * (r : ℝ))).mul_left (Real.exp (-(r : ℝ)))
    convert h1 using 1
    · funext k
      rw [mul_pow, ← mul_div_assoc, mul_comm ((2 : ℝ) ^ k)]
      ring
    · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring
  have hset : Po(r).real {k : ℕ | 2 * (r : ℝ) ≤ (k : ℝ)} * (2 : ℝ) ^ (2 * (r : ℝ)) ≤
      Real.exp (r : ℝ) := by
    have hterm : ∀ k : ℕ,
        (if 2 * (r : ℝ) ≤ (k : ℝ) then Po(r).real {k} * (2 : ℝ) ^ (2 * (r : ℝ)) else 0) ≤
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) * (2 : ℝ) ^ k := by
      intro k
      split_ifs with hk
      · rw [poissonMeasure_real_singleton]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpow : (2 : ℝ) ^ (k : ℝ) = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
        rw [← hpow]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      · positivity
    have hsum_s : HasSum (fun k : ℕ ↦ if 2 * (r : ℝ) ≤ (k : ℝ) then Po(r).real {k} else 0)
        (Po(r).real {k : ℕ | 2 * (r : ℝ) ≤ (k : ℝ)}) := by
      have hind : (fun k : ℕ ↦ if 2 * (r : ℝ) ≤ (k : ℝ) then Po(r).real {k} else 0) =
          fun k : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) *
            ({k : ℕ | 2 * (r : ℝ) ≤ (k : ℝ)}.indicator (1 : ℕ → ℝ) k) := by
        funext k
        by_cases hk : 2 * (r : ℝ) ≤ (k : ℝ)
        · simp [hk, poissonMeasure_real_singleton]
        · simp [hk]
      rw [hind]
      have hint : Integrable ({k : ℕ | 2 * (r : ℝ) ≤ (k : ℝ)}.indicator (1 : ℕ → ℝ)) Po(r) :=
        (integrable_const (1 : ℝ)).indicator .of_discrete
      have hhas := hasSum_integral_poissonMeasure hint
      simpa only [smul_eq_mul, integral_indicator_one .of_discrete] using hhas
    have hmul := hsum_s.mul_right ((2 : ℝ) ^ (2 * (r : ℝ)))
    have hmul' : HasSum (fun k : ℕ ↦
        if 2 * (r : ℝ) ≤ (k : ℝ) then Po(r).real {k} * (2 : ℝ) ^ (2 * (r : ℝ)) else 0)
        (Po(r).real {k : ℕ | 2 * (r : ℝ) ≤ (k : ℝ)} * (2 : ℝ) ^ (2 * (r : ℝ))) := by
      convert hmul using 1
      funext k
      split_ifs <;> ring
    exact hasSum_le hterm hmul' hsum_exp
  have h2pos : 0 < (2 : ℝ) ^ (2 * (r : ℝ)) := by positivity
  rw [← le_div_iff₀ h2pos] at hset
  refine hset.trans_eq ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub]
  congr 1
  ring

/-- Chebyshev lower tail for a Poisson($r$) random variable: for `0 < r`,
$\Pr[\mathrm{Po}(r) \le r / 2] \le 4 / r$. -/
theorem poissonMeasure_real_le_half {r : ℝ≥0} (hr : 0 < (r : ℝ)) :
    Po(r).real {k : ℕ | (k : ℝ) ≤ (r : ℝ) / 2} ≤ 4 / (r : ℝ) := by
  have hvar : HasSum (fun k : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) *
      ((k : ℝ) - (r : ℝ)) ^ 2) (r : ℝ) := by
    have h0 : HasSum (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) 1 :=
      hasSum_one_poissonMeasure r
    have h1 : HasSum (fun k : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) * (k : ℝ))
        (r : ℝ) := by
      have hshift' : HasSum (fun k : ℕ ↦
          Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / (k + 1).factorial * ((k + 1 : ℕ) : ℝ))
          (r : ℝ) := by
        convert h0.mul_right (r : ℝ) using 1
        · funext k
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hk1]
        · ring
      rw [← hasSum_nat_add_iff' 1]
      simpa only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero] using hshift'
    have h2 : HasSum (fun k : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) *
        ((k : ℝ) * ((k : ℝ) - 1))) ((r : ℝ) ^ 2) := by
      have hshift2 : HasSum (fun k : ℕ ↦
          Real.exp (-(r : ℝ)) * (r : ℝ) ^ (k + 2) / (k + 2).factorial *
            (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))) ((r : ℝ) ^ 2) := by
        convert h0.mul_right ((r : ℝ) ^ 2) using 1
        · funext k
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
          have h1' : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2' : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsub : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hsub]
          field_simp [h1', h2']
          ring
        · ring
      rw [← hasSum_nat_add_iff' 2]
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        zero_mul, sub_self, mul_zero, add_zero, sub_zero] using hshift2
    have hcomb := (h2.add (h1.mul_right (1 - 2 * (r : ℝ)))).add (h0.mul_right ((r : ℝ) ^ 2))
    convert hcomb using 1
    · funext k; ring
    · ring
  have hsum_s : HasSum (fun k : ℕ ↦ if (k : ℝ) ≤ (r : ℝ) / 2 then Po(r).real {k} else 0)
      (Po(r).real {k : ℕ | (k : ℝ) ≤ (r : ℝ) / 2}) := by
    have hind : (fun k : ℕ ↦ if (k : ℝ) ≤ (r : ℝ) / 2 then Po(r).real {k} else 0) =
        fun k : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) *
          ({k : ℕ | (k : ℝ) ≤ (r : ℝ) / 2}.indicator (1 : ℕ → ℝ) k) := by
      funext k
      by_cases hk : (k : ℝ) ≤ (r : ℝ) / 2
      · simp [hk, poissonMeasure_real_singleton]
      · simp [hk]
    rw [hind]
    have hint : Integrable ({k : ℕ | (k : ℝ) ≤ (r : ℝ) / 2}.indicator (1 : ℕ → ℝ)) Po(r) :=
      (integrable_const (1 : ℝ)).indicator .of_discrete
    simpa only [smul_eq_mul, integral_indicator_one .of_discrete] using
      hasSum_integral_poissonMeasure hint
  have hmul : HasSum (fun k : ℕ ↦
      if (k : ℝ) ≤ (r : ℝ) / 2 then Po(r).real {k} * ((r : ℝ) / 2) ^ 2 else 0)
      (Po(r).real {k : ℕ | (k : ℝ) ≤ (r : ℝ) / 2} * ((r : ℝ) / 2) ^ 2) := by
    convert hsum_s.mul_right (((r : ℝ) / 2) ^ 2) using 1
    funext k
    split_ifs <;> ring
  have hle : Po(r).real {k : ℕ | (k : ℝ) ≤ (r : ℝ) / 2} * ((r : ℝ) / 2) ^ 2 ≤ (r : ℝ) := by
    refine hasSum_le (fun k ↦ ?_) hmul hvar
    split_ifs with hk
    · rw [poissonMeasure_real_singleton]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : (r : ℝ) / 2 ≤ (r : ℝ) - (k : ℝ) := by linarith
      nlinarith
    · positivity
  have hr2 : 0 < ((r : ℝ) / 2) ^ 2 := by positivity
  rw [← le_div_iff₀ hr2] at hle
  refine hle.trans_eq ?_
  field_simp [hr.ne']
  norm_num

/-! ### Multiplicative Chernoff lower tail via `CslibFrontier.Probability.Chernoff` -/

/-- Multiplicative Chernoff lower-tail bound for independent Boolean events on a probability space
`(Ω, P)`, bridging directly to `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` (Mitzenmacher & Upfal,
Theorem 4.4). -/
theorem iIndepFun_bool_chernoff_lower {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → Bool} (hX_meas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    {p δ : ℝ} (hp : ∀ i, p ≤ P.real {ω | X i ω = true}) (hδ : 0 ≤ δ) :
    P.real {ω | ((Finset.univ.filter fun i : ι ↦ X i ω = true).card : ℝ) ≤
        (1 - δ) * ((Fintype.card ι : ℝ) * p)} ≤
      Real.exp (-(δ ^ 2 * ((Fintype.card ι : ℝ) * p) / 2)) := by
  classical
  let pmfX (i : ι) : PMF Bool :=
    PMF.ofFintype (fun b : Bool ↦ P (X i ⁻¹' {b})) (by
      have hcompl : (X i ⁻¹' {true}) ∪ (X i ⁻¹' {false}) = Set.univ := by
        ext ω; cases X i ω <;> simp
      have hdisj : Disjoint (X i ⁻¹' {true}) (X i ⁻¹' {false}) := by
        rw [Set.disjoint_left]; intro ω h1 h2
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
        rw [h1] at h2; cases h2
      rw [Fintype.sum_bool, ← measure_union hdisj (hX_meas i (measurableSet_singleton false)),
        hcompl, measure_univ])
  have htoMeas (i : ι) : (pmfX i).toMeasure = P.map (X i) := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      Measure.map_apply (hX_meas i) (measurableSet_singleton b)]
    rfl
  have hlaw : HasLaw (fun ω i ↦ X i ω) (Cslib.Probability.PMF.pi pmfX).toMeasure P := by
    rw [Cslib.Probability.PMF.toMeasure_pi]
    refine hind.hasLaw_pi fun i ↦ ?_
    exact ⟨(hX_meas i).aemeasurable, (htoMeas i).symm⟩
  let score : ∀ _i : ι, Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hscore : ∀ i b, b ∈ (pmfX i).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hmean : (Fintype.card ι : ℝ) * p ≤ ∑ i : ι, ∑ b : Bool, (pmfX i b).toReal * score i b := by
    have hcoord (i : ι) :
        ∑ b : Bool, (pmfX i b).toReal * score i b = P.real {ω | X i ω = true} := by
      simp [score, pmfX, measureReal_def, Set.preimage]
    simp_rw [hcoord]
    calc
      (Fintype.card ι : ℝ) * p = ∑ _i : ι, p := by simp [Finset.sum_const]
      _ ≤ ∑ i : ι, P.real {ω | X i ω = true} := Finset.sum_le_sum fun i _ ↦ hp i
  have hchernoff := Cslib.Probability.PMF.pi_sum_le_one_sub_mul pmfX score hscore hmean hδ
  have hmeas_E : MeasurableSet
      {outcome : ι → Bool |
        ∑ i : ι, score i (outcome i) ≤ (1 - δ) * ((Fintype.card ι : ℝ) * p)} :=
    .of_discrete
  have hev_eq : {ω : Ω | ((Finset.univ.filter fun i : ι ↦ X i ω = true).card : ℝ) ≤
        (1 - δ) * ((Fintype.card ι : ℝ) * p)} =
      (fun ω i ↦ X i ω) ⁻¹'
        {outcome : ι → Bool |
          ∑ i : ι, score i (outcome i) ≤ (1 - δ) * ((Fintype.card ι : ℝ) * p)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, score, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hev_eq, measureReal_def, ← Measure.map_apply (Measurable.of_eval hX_meas) hmeas_E,
    hlaw.map_eq, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmeas_E]
  exact hchernoff

end Papers.arxiv_2306_09506
