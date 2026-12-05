module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, Dominik Kwietniak, Jian Li,
   Habibeh Pourmand, "On the properties of the mean orbital pseudo-metric", arXiv:2303.11487v1,
   https://arxiv.org/abs/2303.11487v1, DOI: https://doi.org/10.1016/j.jde.2022.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Minimal.Equicontinuous.Witnesses
public import PaperLib.Dynamics.Topological.Recurrence
public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import Papers.arxiv_2303_11487.ErgodicAverages
public import Papers.arxiv_2303_11487.OrbitClosureEquicontinuity
public import Papers.arxiv_2303_11487.ShiftBlockConstruction

import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Nine-Way Characterization of Mean Orbital Continuity and Mean Equicontinuity

Formalizes the main theorems of Section 4 of Cai, Kwietniak, Li, and Pourmand on compact metric
Borel dynamical systems $(X, T)$ under standard Lean axioms:

1. **Theorem 4.4** (`meanOrbitalContinuous_tfae`,
   `birkhoffAverage_limit_eq_integral_of_isMeanOrbitalContinuous`): the nine-way equivalence
   characterizing $\bar{E}$-continuity via hyperspace continuity of $\hat{\omega}_T$, uniform
   equicontinuity of empirical occupation measures, orbit-closure unique ergodicity with continuous
   generic measures, continuous ergodic or invariant generic-point assignments, and pointwise,
   Banach (uniform-in-offset), and uniform convergence of Birkhoff averages, together with the
   integral formula $f^*(x) = \int_X f \, \mathrm{d}\mu(x)$ and compactness/closedness of the
   ergodic measure locus.
2. **Remark 4.7** (`Isometry.isMeanOrbitalContinuous`, `Isometry.isMinimalSubset_orbitClosure`,
   `Isometry.isUniquelyErgodic_iff_exists_dense_orbit`,
   `Isometry.forall_ergodic_isGenericPoint_orbitClosure_uniquelyErgodic_minimal`,
   `TopologicalGroup.leftRotation_isMeanOrbitalContinuous_and_isUniquelyErgodic_iff_dense_orbit`):
   $\bar{E}$-continuity of isometries, minimality of their orbit closures, equivalence between
   unique ergodicity and existence of a dense orbit, closedness of ergodic measures, and
   specialization to left rotations on compact first-countable Hausdorff topological groups via
   Birkhoff--Kakutani left-invariant metrization.
3. **Theorem 4.8** (`meanEquicontinuous_tfae`): the four-way equivalence between mean
   equicontinuity of $(X, T)$, $\bar{E}$-continuity of $(X \times X, T \times T)$, orbit-closure
   unique ergodicity with continuous generic measures on $X \times X$, and Weyl mean
   equicontinuity.
4. **Theorem 4.12** (`isMeanOrbitalContinuous_iff_isMeanOrbitalNEquicontinuous`): equivalence
   between $\bar{E}$-continuity and $\{\bar{E}_n\}$-equicontinuity.
5. **Intended-domain witnesses**: irrational rotations on `UnitAddCircle` (jointly mean
   equicontinuous, strictly ergodic, and minimal), the identity map on `UnitAddCircle` (mean
   equicontinuous yet not uniquely ergodic), and the binary full shift `fullShiftMap` (not
   $\bar{E}$-continuous).

## Main declarations

* `Papers.arxiv_2303_11487.eq_integral_of_tendstoBanachAverage_of_isGenericPoint`,
  `Papers.arxiv_2303_11487.eq_integral_of_tendstoUniformly_of_isGenericPoint`,
  `Papers.arxiv_2303_11487.meanOrbitalContinuous_tfae`,
  `Papers.arxiv_2303_11487.birkhoffAverage_limit_eq_integral_of_isMeanOrbitalContinuous`,
  `Papers.arxiv_2303_11487.isCompact_setOf_ergodic_of_isMeanOrbitalContinuous`,
  `Papers.arxiv_2303_11487.isClosed_setOf_ergodic_of_isMeanOrbitalContinuous`.
* `Papers.arxiv_2303_11487.Isometry.isMeanOrbitalContinuous`,
  `Papers.arxiv_2303_11487.Isometry.isMeanEquicontinuous`,
  `Papers.arxiv_2303_11487.Isometry.isWeylMeanEquicontinuous`,
  `Papers.arxiv_2303_11487.Isometry.isMeanOrbitalNEquicontinuous`,
  `Papers.arxiv_2303_11487.Isometry.isMinimalSubset_orbitClosure`,
  `Papers.arxiv_2303_11487.Isometry.isUniquelyErgodic_iff_forall_dense_orbit`,
  `Papers.arxiv_2303_11487.Isometry.isUniquelyErgodic_iff_exists_dense_orbit`,
  `Isometry.forall_ergodic_isGenericPoint_orbitClosure_uniquelyErgodic_minimal`,
  `TopologicalGroup.exists_leftInvariant_metricSpace_toTopologicalSpace`,
  `TopologicalGroup.leftRotation_isMeanOrbitalContinuous_and_isUniquelyErgodic_iff_dense_orbit`,
  `TopologicalGroup.leftRotation_isUniquelyErgodic_iff_exists_dense_orbit`.
* `Papers.arxiv_2303_11487.orbitBesicovitchDist_prodMap_le`,
  `Papers.arxiv_2303_11487.IsMeanEquicontinuous.prodMap`,
  `Papers.arxiv_2303_11487.weylDist_le_of_tendstoBanachAverage`,
  `Papers.arxiv_2303_11487.meanEquicontinuous_tfae`,
  `Papers.arxiv_2303_11487.isMeanEquicontinuous_iff_isMeanOrbitalContinuous_prodMap`,
  `Papers.arxiv_2303_11487.isMeanEquicontinuous_iff_isWeylMeanEquicontinuous`.
* `Papers.arxiv_2303_11487.isMeanOrbitalContinuous_iff_isMeanOrbitalNEquicontinuous`.
* `Papers.arxiv_2303_11487.isometry_circleRot`,
  `Papers.arxiv_2303_11487.irrational_circleRot_witness`,
  `Papers.arxiv_2303_11487.id_unitAddCircle_meanEquicontinuous_not_isUniquelyErgodic`,
  `Papers.arxiv_2303_11487.not_isMeanOrbitalContinuous_fullShiftMap`.

## Source correspondence

* `main.tex` (`arXiv:2303.11487v1`, Section 4):
  * `\label{thm-Fbar-continuous}` (`\label{Fbar-equi-1}`--`\label{Fbar-equi-7}`):
    `Papers.arxiv_2303_11487.meanOrbitalContinuous_tfae`,
    `Papers.arxiv_2303_11487.birkhoffAverage_limit_eq_integral_of_isMeanOrbitalContinuous`.
  * `\label{rem:rotations}`:
    `Papers.arxiv_2303_11487.Isometry.isMeanOrbitalContinuous`,
    `Papers.arxiv_2303_11487.Isometry.isMinimalSubset_orbitClosure`,
    `Papers.arxiv_2303_11487.Isometry.isUniquelyErgodic_iff_exists_dense_orbit`,
    `Isometry.forall_ergodic_isGenericPoint_orbitClosure_uniquelyErgodic_minimal`,
    `TopologicalGroup.leftRotation_isMeanOrbitalContinuous_and_isUniquelyErgodic_iff_dense_orbit`.
  * `\label{thm:mean-eq}` (`\label{mean-1}`--`\label{mean-3}`):
    `Papers.arxiv_2303_11487.meanEquicontinuous_tfae`,
    `Papers.arxiv_2303_11487.isMeanEquicontinuous_iff_isMeanOrbitalContinuous_prodMap`,
    `Papers.arxiv_2303_11487.isMeanEquicontinuous_iff_isWeylMeanEquicontinuous`.
  * `\label{thm:fn-equi}`:
    `Papers.arxiv_2303_11487.isMeanOrbitalContinuous_iff_isMeanOrbitalNEquicontinuous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11487

open Dynamics Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Topology ENNReal

/-! ### 1. Nine-Way Characterization of Mean Orbital Continuity (Theorem 4.4) -/

section Theorem44

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Uniqueness of the Banach ergodic average limit at a generic point: if `x` is generic for `μ`
and the Banach averages of `f : C(X, ℝ)` along the orbit of `x` converge to `c`, then
`c = ∫ z, f z ∂μ`. -/
theorem eq_integral_of_tendstoBanachAverage_of_isGenericPoint
    {T : X → X} {x : X} {μ : ProbabilityMeasure X} (hx : IsGenericPoint T x μ)
    {f : C(X, ℝ)} {c : ℝ} (hlim : TendstoBanachAverage T f x c) :
    c = ∫ z, f z ∂(μ : Measure X) :=
  eq_integral_of_tendsto_birkhoffAverage_of_isGenericPoint hx
    (tendsto_birkhoffAverage_of_tendstoBanachAverage hlim)

/-- Uniqueness of the uniform Birkhoff-average limit at a generic point: if `x` is generic for `μ`
and `birkhoffAverage ℝ T f n` converges uniformly on `X` to `fStar`, then
`fStar x = ∫ z, f z ∂μ`. -/
theorem eq_integral_of_tendstoUniformly_of_isGenericPoint
    {T : X → X} {x : X} {μ : ProbabilityMeasure X} (hx : IsGenericPoint T x μ)
    {f fStar : C(X, ℝ)}
    (hunif : TendstoUniformly (fun (n : ℕ) (z : X) ↦ birkhoffAverage ℝ T f n z) fStar atTop) :
    fStar x = ∫ z, f z ∂(μ : Measure X) :=
  eq_integral_of_tendsto_birkhoffAverage_of_isGenericPoint hx (hunif.tendsto_at x)

/-- **Theorem 4.4**: nine-way characterization of
$\bar{E}$-continuity (`IsMeanOrbitalContinuous T`) for a continuous map `T : X → X` on a compact
metric Borel space. -/
theorem meanOrbitalContinuous_tfae {T : X → X} (hT : Continuous T) :
    List.TFAE
      [ IsMeanOrbitalContinuous T,
        Continuous (distributionMeasuresCompacts T),
        UniformEquicontinuous (fun (n : ℕ) (x : X) ↦
          LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) n)),
        (∀ x : X, IsUniquelyErgodic (isClosedInvariant_forwardOrbitClosure hT x).restrict) ∧
          ∃ μ : X → ProbabilityMeasure X,
            Continuous μ ∧ ∀ x : X, Ergodic T (μ x : Measure X) ∧ IsGenericPoint T x (μ x),
        ∃ μ : X → ProbabilityMeasure X,
          Continuous μ ∧ ∀ x : X, Ergodic T (μ x : Measure X) ∧ IsGenericPoint T x (μ x),
        ∃ μ : X → ProbabilityMeasure X,
          Continuous μ ∧
            ∀ x : X,
              MeasurePreserving T (μ x : Measure X) (μ x : Measure X) ∧
                IsGenericPoint T x (μ x),
        ∀ f : C(X, ℝ), ∃ fStar : C(X, ℝ),
          ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (fStar x)),
        ∀ f : C(X, ℝ), ∃ fStar : C(X, ℝ), ∀ x : X, TendstoBanachAverage T f x (fStar x),
        ∀ f : C(X, ℝ), ∃ fStar : C(X, ℝ),
          TendstoUniformly (fun (n : ℕ) (x : X) ↦ birkhoffAverage ℝ T f n x) fStar atTop ] := by
  have h6 := isMeanOrbitalContinuous_measure_tfae hT
  tfae_have 1 ↔ 2 := h6.out 1 2
  tfae_have 2 ↔ 3 := h6.out 2 3
  tfae_have 3 ↔ 4 := h6.out 3 4
  tfae_have 4 ↔ 5 := h6.out 4 5
  tfae_have 5 ↔ 6 := h6.out 5 6
  tfae_have 6 → 1 := (h6.out 6 1).mp
  tfae_have 3 → 9 := fun h3 f ↦ by
    obtain ⟨μ, hμ_cont, hμ_erg⟩ := (h6.out 3 5).mp h3
    obtain ⟨fStar, _, hunif⟩ := forall_exists_tendstoUniformly_birkhoffAverage_of_equicontinuous
      h3 hμ_cont (fun x ↦ (hμ_erg x).2) f
    exact ⟨fStar, hunif⟩
  tfae_have 9 → 8 := forall_exists_tendstoBanachAverage_of_tendstoUniformly
  tfae_have 8 → 7 := forall_exists_tendsto_birkhoffAverage_of_tendstoBanachAverage
  tfae_have 7 → 6 := fun h7 ↦ by
    obtain ⟨μ, hmp, hgen, hcont⟩ :=
      exists_continuous_isGenericPoint_of_forall_tendsto_birkhoffAverage hT h7
    exact ⟨μ, hcont, fun x ↦ ⟨hmp x, hgen x⟩⟩
  tfae_finish

/-- Integral representation of Birkhoff-average limits for $\bar{E}$-continuous systems: if `T` is
$\bar{E}$-continuous, there is a continuous ergodic generic-point assignment `μ` such that every
continuous pointwise limit `fStar` of Birkhoff averages satisfies `fStar x = ∫ z, f z ∂(μ x)`. -/
theorem birkhoffAverage_limit_eq_integral_of_isMeanOrbitalContinuous
    {T : X → X} (hT : Continuous T) (hcont : IsMeanOrbitalContinuous T) :
    ∃ μ : X → ProbabilityMeasure X,
      Continuous μ ∧
      (∀ x : X, Ergodic T (μ x : Measure X) ∧ IsGenericPoint T x (μ x)) ∧
      ∀ (f fStar : C(X, ℝ)),
        (∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (fStar x))) →
          ∀ x : X, fStar x = ∫ z, f z ∂(μ x : Measure X) := by
  obtain ⟨μ, hμ_cont, hμ⟩ := ((isMeanOrbitalContinuous_measure_tfae hT).out 1 5).mp hcont
  exact ⟨μ, hμ_cont, hμ, fun _ _ hfStar x ↦
    eq_integral_of_tendsto_birkhoffAverage_of_isGenericPoint (hμ x).2 (hfStar x)⟩

/-- For any $\bar{E}$-continuous map `T : X → X` on a compact metric Borel space, the set of
ergodic probability measures `{ν : ProbabilityMeasure X | Ergodic T (ν : Measure X)}` is compact
in the weak* topology. -/
theorem isCompact_setOf_ergodic_of_isMeanOrbitalContinuous
    {T : X → X} (hT : Continuous T) (hcont : IsMeanOrbitalContinuous T) :
    IsCompact {ν : ProbabilityMeasure X | Ergodic T (ν : Measure X)} := by
  obtain ⟨μ, hμ_cont, hμ⟩ := ((isMeanOrbitalContinuous_measure_tfae hT).out 1 5).mp hcont
  have hrange : {ν : ProbabilityMeasure X | Ergodic T (ν : Measure X)} = Set.range μ := by
    ext ν
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun hν ↦ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := (ae_isGenericPoint_of_ergodic hν).exists
      exact ⟨x, isGenericPoint_unique (hμ x).2 hx⟩
    · rintro ⟨x, rfl⟩
      exact (hμ x).1
  rw [hrange]
  exact isCompact_range hμ_cont

/-- For any $\bar{E}$-continuous map `T : X → X` on a compact metric Borel space, the set of
ergodic probability measures `{ν : ProbabilityMeasure X | Ergodic T (ν : Measure X)}` is closed
in `ProbabilityMeasure X`. -/
theorem isClosed_setOf_ergodic_of_isMeanOrbitalContinuous
    {T : X → X} (hT : Continuous T) (hcont : IsMeanOrbitalContinuous T) :
    IsClosed {ν : ProbabilityMeasure X | Ergodic T (ν : Measure X)} :=
  (isCompact_setOf_ergodic_of_isMeanOrbitalContinuous hT hcont).isClosed

end Theorem44

/-! ### 2. Isometries and Compact Group Rotations (Remark 4.7) -/

section Remark47

private lemma isometry_iterate {X : Type*} [PseudoEMetricSpace X] {T : X → X}
    (hiso : Isometry T) : ∀ k : ℕ, Isometry T^[k]
  | 0 => isometry_id
  | k + 1 => by
    rw [Function.iterate_succ]
    exact (isometry_iterate hiso k).comp hiso

private lemma isometry_surjective_of_compactSpace {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {f : Y → Y} (hf : Isometry f) : Function.Surjective f := by
  intro y₀
  by_contra hnot
  push Not at hnot
  have hclosed : IsClosed (Set.range f) := (isCompact_range hf.continuous).isClosed
  have hnot_mem : y₀ ∉ Set.range f := by rintro ⟨y, hy⟩; exact hnot y hy
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.isOpen_iff.mp hclosed.isOpen_compl y₀ hnot_mem
  have hr_le : ∀ y : Y, r ≤ dist y₀ (f y) := fun y ↦ by
    by_contra! hlt
    exact hr_ball (Metric.mem_ball.mpr (by rwa [dist_comm])) ⟨y, rfl⟩
  let u : ℕ → Y := fun k ↦ f^[k] y₀
  obtain ⟨z, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq u
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq r hr_pos
  have hlt : dist (u (φ N)) (u (φ (N + 1))) < r := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hstep_lt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  let m : ℕ := φ (N + 1) - φ N
  have hm_pos : 1 ≤ m := by omega
  have hsplit : u (φ (N + 1)) = f^[φ N] (f^[m] y₀) := by
    dsimp only [u]
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hstep_lt.le]
  have hdist_eq : dist (u (φ N)) (u (φ (N + 1))) = dist y₀ (f^[m] y₀) := by
    rw [hsplit]
    exact (isometry_iterate hf (φ N)).dist_eq y₀ (f^[m] y₀)
  have hmem_range : f^[m] y₀ ∈ Set.range f := by
    refine ⟨f^[m - 1] y₀, ?_⟩
    rw [← Function.iterate_succ_apply' f (m - 1) y₀]
    exact congrArg (fun k ↦ f^[k] y₀) (Nat.sub_add_cancel hm_pos)
  obtain ⟨w, hw⟩ := hmem_range
  have hge : r ≤ dist y₀ (f^[m] y₀) := by rw [← hw]; exact hr_le w
  linarith

/-- On any pseudometric space, every isometry satisfies `meanOrbitalDistN T n x y ≤ dist x y`. -/
theorem Isometry.meanOrbitalDistN_le_dist {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hiso : Isometry T) (n : ℕ) (x y : X) :
    meanOrbitalDistN T n x y ≤ dist x y := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dist_nonneg]
  · refine (meanOrbitalDistN_le_perm T n x y 1).trans_eq ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 : ∀ k : Fin n, ((1 : Equiv.Perm (Fin n)) k).1 = k.1 := fun _ ↦ rfl
    have hsum : ∑ k : Fin n, dist (T^[k.1] x) (T^[((1 : Equiv.Perm (Fin n)) k).1] y) =
        (n : ℝ) * dist x y := by
      simp only [h1]
      have hconst : ∑ k : Fin n, dist (T^[k.1] x) (T^[k.1] y) = ∑ _k : Fin n, dist x y :=
        Finset.sum_congr rfl fun k _ ↦ (isometry_iterate hiso k.1).dist_eq x y
      rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, inv_mul_cancel_left₀ hn_ne]

/-- On any pseudometric space, every isometry satisfies `meanOrbitalDist T x y ≤ dist x y`. -/
theorem Isometry.meanOrbitalDist_le_dist {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hiso : Isometry T) (x y : X) :
    meanOrbitalDist T x y ≤ dist x y := by
  rw [meanOrbitalDist_def]
  exact limsup_le_of_le (isCoboundedUnder_meanOrbitalDistN T x y)
    (Filter.Eventually.of_forall fun n ↦ Isometry.meanOrbitalDistN_le_dist hiso n x y)

/-- On any pseudometric space, every isometry satisfies `orbitBesicovitchDist T x y ≤ dist x y`. -/
theorem Isometry.orbitBesicovitchDist_le_dist {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hiso : Isometry T) (x y : X) :
    orbitBesicovitchDist T x y ≤ dist x y := by
  rw [orbitBesicovitchDist_def, besicovitchDist_def]
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] x) (T^[j] y)) / (n : ℝ)) :=
    isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun n ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg n))
  refine limsup_le_of_le hcob (Filter.Eventually.of_forall fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dist_nonneg]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : ∑ j ∈ Finset.range n, dist (T^[j] x) (T^[j] y) = (n : ℝ) * dist x y := by
      rw [Finset.sum_congr rfl fun j _ ↦ (isometry_iterate hiso j).dist_eq x y,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum, mul_div_cancel_left₀ _ hn_pos.ne']

/-- On any pseudometric space, every isometry satisfies `weylDist T x y ≤ dist x y`. -/
theorem Isometry.weylDist_le_dist {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hiso : Isometry T) (x y : X) :
    weylDist T x y ≤ dist x y := by
  rw [weylDist_def]
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun L : ℕ ↦ sSup (Set.range fun m : ℕ ↦
      (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m (m + L), dist (T^[k] x) (T^[k] y))) :=
    isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun L ↦
      Real.sSup_nonneg <| by rintro _ ⟨m, rfl⟩; positivity)
  refine limsup_le_of_le hcob (Filter.Eventually.of_forall fun L ↦ ?_)
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨m, rfl⟩
  dsimp only
  rcases eq_or_ne L 0 with rfl | hL
  · simp [dist_nonneg]
  · have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
    have hsum : ∑ k ∈ Finset.Ico m (m + L), dist (T^[k] x) (T^[k] y) = (L : ℝ) * dist x y := by
      rw [Finset.sum_congr rfl fun k _ ↦ (isometry_iterate hiso k).dist_eq x y,
        Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul]
    rw [hsum, inv_mul_cancel_left₀ hL_ne]

/-- Every isometry on a pseudometric space is $\bar{E}$-continuous. -/
theorem Isometry.isMeanOrbitalContinuous {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hiso : Isometry T) : IsMeanOrbitalContinuous T := by
  rw [isMeanOrbitalContinuous_iff]
  exact fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦ (Isometry.meanOrbitalDist_le_dist hiso x y).trans_lt hxy⟩

/-- Every isometry on a pseudometric space is mean equicontinuous. -/
theorem Isometry.isMeanEquicontinuous {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hiso : Isometry T) : IsMeanEquicontinuous T := by
  rw [isMeanEquicontinuous_iff]
  exact fun ε hε ↦
    ⟨ε, hε, fun x y hxy ↦ (Isometry.orbitBesicovitchDist_le_dist hiso x y).trans_lt hxy⟩

/-- Every isometry on a pseudometric space is Weyl mean equicontinuous. -/
theorem Isometry.isWeylMeanEquicontinuous {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hiso : Isometry T) : IsWeylMeanEquicontinuous T := by
  rw [isWeylMeanEquicontinuous_iff]
  exact fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦ (Isometry.weylDist_le_dist hiso x y).trans_lt hxy⟩

/-- Every isometry on a pseudometric space is $\{\bar{E}_n\}$-equicontinuous. -/
theorem Isometry.isMeanOrbitalNEquicontinuous {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hiso : Isometry T) : IsMeanOrbitalNEquicontinuous T := by
  rw [isMeanOrbitalNEquicontinuous_iff]
  exact fun ε hε ↦
    ⟨ε, hε, fun x y hxy n ↦ (Isometry.meanOrbitalDistN_le_dist hiso n x y).trans_lt hxy⟩

/-- **Remark 4.7**: for any isometry `T : X → X` on a compact metric space, every forward-orbit
closure `forwardOrbitClosure T x` is a minimal closed forward-invariant subset for `T`. -/
theorem Isometry.isMinimalSubset_orbitClosure {X : Type*} [MetricSpace X] [CompactSpace X]
    {T : X → X} (hiso : Isometry T) (x : X) :
    Dynamics.IsMinimalSubset T (forwardOrbitClosure T x) := by
  have hT : Continuous T := hiso.continuous
  have hcl_orb : IsClosed (forwardOrbitClosure T x) := isClosed_forwardOrbitClosure T x
  rw [Dynamics.isMinimalSubset_iff]
  refine ⟨⟨x, mem_forwardOrbitClosure_self T x⟩, hcl_orb, mapsTo_forwardOrbitClosure hT x, ?_⟩
  intro K hKsub hKne hKcl hKinv
  refine Set.Subset.antisymm hKsub ?_
  rw [forwardOrbitClosure_def, hKcl.closure_subset_iff]
  have hxK : x ∈ K := by
    let e : X ≃ X := Equiv.ofBijective T ⟨hiso.injective, isometry_surjective_of_compactSpace hiso⟩
    have he_apply : ∀ z : X, e z = T z := fun _ ↦ rfl
    have he_symm_T : ∀ z : X, e.symm (T z) = z := fun z ↦ e.symm_apply_apply z
    have he_symm_iso : Isometry e.symm := Isometry.of_dist_eq fun u v ↦ by
      have h1 : T (e.symm u) = u := e.apply_symm_apply u
      have h2 : T (e.symm v) = v := e.apply_symm_apply v
      rw [← hiso.dist_eq (e.symm u) (e.symm v), h1, h2]
    have hK_symm : ∀ z ∈ K, e.symm z ∈ K := fun z hz ↦ by
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKcl.isCompact
      let TK : K → K := Set.MapsTo.restrict T K K hKinv
      have hTK_iso : Isometry TK := Isometry.of_dist_eq fun a b ↦ hiso.dist_eq a.1 b.1
      obtain ⟨w, hw⟩ := isometry_surjective_of_compactSpace hTK_iso ⟨z, hz⟩
      have hw_val : T w.1 = z := congrArg Subtype.val hw
      have hsymm_eq : e.symm z = w.1 := by
        rw [← hw_val, ← he_apply, e.symm_apply_apply]
      rw [hsymm_eq]
      exact w.2
    have hsymm_iter_T : ∀ n : ℕ, (e.symm)^[n] (T^[n] x) = x := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', he_symm_T, ih]
    have hsymm_iter_K : ∀ (n : ℕ) (z : X), z ∈ K → (e.symm)^[n] z ∈ K := fun n z hz ↦ by
      induction n with
      | zero => exact hz
      | succ n ih => rw [Function.iterate_succ_apply']; exact hK_symm _ ih
    obtain ⟨y, hyK⟩ := hKne
    have hy_clos : y ∈ closure (forwardOrbit T x) := by
      have hy_orb : y ∈ forwardOrbitClosure T x := hKsub hyK
      rwa [forwardOrbitClosure_def] at hy_orb
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hy_clos
    have hmem : ∀ k : ℕ, ∃ n : ℕ, T^[n] x = u k := fun k ↦ mem_forwardOrbit_iff.mp (hu_mem k)
    choose n hn using hmem
    let v : ℕ → X := fun k ↦ (e.symm)^[n k] y
    have hv_mem : ∀ k : ℕ, v k ∈ K := fun k ↦ hsymm_iter_K (n k) y hyK
    have hv_lim : Tendsto v atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine (tendsto_iff_dist_tendsto_zero.mp hu_lim).congr fun k ↦ ?_
      dsimp only [v]
      calc
        dist (u k) y = dist (T^[n k] x) y := by rw [hn k]
        _ = dist ((e.symm)^[n k] (T^[n k] x)) ((e.symm)^[n k] y) :=
          ((isometry_iterate he_symm_iso (n k)).dist_eq _ _).symm
        _ = dist x ((e.symm)^[n k] y) := by rw [hsymm_iter_T (n k)]
        _ = dist ((e.symm)^[n k] y) x := dist_comm _ _
    exact hKcl.mem_of_tendsto hv_lim (Filter.Eventually.of_forall hv_mem)
  have horb_K : ∀ n : ℕ, T^[n] x ∈ K := fun n ↦ by
    induction n with
    | zero => exact hxK
    | succ n ih => rw [Function.iterate_succ_apply']; exact hKinv ih
  intro z hz
  obtain ⟨n, rfl⟩ := mem_forwardOrbit_iff.mp hz
  exact horb_K n

/-- **Remark 4.7**: an isometry `T : X → X` on a nonempty compact metric Borel space is uniquely
ergodic if and only if every forward orbit of `T` is dense in `X`. -/
theorem Isometry.isUniquelyErgodic_iff_forall_dense_orbit
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {T : X → X} (hiso : Isometry T) :
    IsUniquelyErgodic T ↔ ∀ x : X, Dense (forwardOrbit T x) := by
  refine ⟨fun hUE x ↦ ?_, fun hdense ↦ ?_⟩
  · have horb_eq : forwardOrbitClosure T x = hUE.uniqueErgodicMeasure.support :=
      hUE.eq_support_of_isMinimalSubset hiso.continuous
        (Isometry.isMinimalSubset_orbitClosure hiso x)
    have huniv : forwardOrbitClosure T x = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      have hy_supp : y ∈ hUE.uniqueErgodicMeasure.support :=
        (hUE.eq_support_of_isMinimalSubset hiso.continuous
          (Isometry.isMinimalSubset_orbitClosure hiso y)) ▸ mem_forwardOrbitClosure_self T y
      rwa [horb_eq]
    rwa [dense_iff_closure_eq, ← forwardOrbitClosure_def]
  · exact isUniquelyErgodic_of_isMeanOrbitalContinuous_of_dense_orbit
      hiso.continuous (Isometry.isMeanOrbitalContinuous hiso) ⟨Classical.arbitrary X, hdense _⟩

/-- **Remark 4.7**: an isometry `T : X → X` on a compact metric Borel space is uniquely ergodic if
and only if it admits a dense forward orbit. -/
theorem Isometry.isUniquelyErgodic_iff_exists_dense_orbit
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hiso : Isometry T) :
    IsUniquelyErgodic T ↔ ∃ x : X, Dense (forwardOrbit T x) :=
  ⟨fun hUE ↦
      have : Nonempty X := hUE.nonempty
      ⟨Classical.arbitrary X,
        (Isometry.isUniquelyErgodic_iff_forall_dense_orbit hiso).mp hUE _⟩,
    fun hdense ↦ isUniquelyErgodic_of_isMeanOrbitalContinuous_of_dense_orbit
      hiso.continuous (Isometry.isMeanOrbitalContinuous hiso) hdense⟩

/-- **Remark 4.7**: for every isometry `T : X → X` on a compact metric Borel space, every point is
generic for an ergodic measure, every orbit closure is uniquely ergodic and minimal, and the set of
ergodic probability measures is compact and closed in `ProbabilityMeasure X`. -/
theorem Isometry.forall_ergodic_isGenericPoint_orbitClosure_uniquelyErgodic_minimal
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hiso : Isometry T) :
    (∀ x : X,
        IsUniquelyErgodic (isClosedInvariant_forwardOrbitClosure hiso.continuous x).restrict) ∧
      (∃ μ : X → ProbabilityMeasure X,
        Continuous μ ∧ ∀ x : X, Ergodic T (μ x : Measure X) ∧ IsGenericPoint T x (μ x)) ∧
      (∀ x : X, Dynamics.IsMinimalSubset T (forwardOrbitClosure T x)) ∧
      IsCompact {ν : ProbabilityMeasure X | Ergodic T (ν : Measure X)} ∧
      IsClosed {ν : ProbabilityMeasure X | Ergodic T (ν : Measure X)} := by
  have hcont := Isometry.isMeanOrbitalContinuous hiso
  obtain ⟨hUE_orb, μ, hμ_cont, hμ⟩ :=
    ((isMeanOrbitalContinuous_measure_tfae hiso.continuous).out 1 4).mp hcont
  exact ⟨hUE_orb, ⟨μ, hμ_cont, hμ⟩, Isometry.isMinimalSubset_orbitClosure hiso,
    isCompact_setOf_ergodic_of_isMeanOrbitalContinuous hiso.continuous hcont,
    isClosed_setOf_ergodic_of_isMeanOrbitalContinuous hiso.continuous hcont⟩

/-- Every first-countable `T0Space` topological group `(G, t)` admits a left-invariant
`MetricSpace` whose induced topology equals `t`. -/
theorem TopologicalGroup.exists_leftInvariant_metricSpace_toTopologicalSpace
    {G : Type*} [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] [T0Space G] :
    ∃ m : MetricSpace G,
      m.toUniformSpace.toTopologicalSpace = t ∧
        _root_.TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist) := by
  obtain ⟨m, hm_unif, hm_inv⟩ := _root_.TopologicalGroup.exists_leftInvariant_metricSpace (G := G)
  exact ⟨m, congrArg (fun u : UniformSpace G ↦ u.toTopologicalSpace) hm_unif, hm_inv⟩

/-- **Remark 4.7**: every compact first-countable Hausdorff topological group `G` admits a
compatible left-invariant metric under which every left rotation `(g * ·)` is an isometry, is
$\bar{E}$-continuous, and is uniquely ergodic if and only if it has a dense forward orbit. -/
theorem TopologicalGroup.leftRotation_isMeanOrbitalContinuous_and_isUniquelyErgodic_iff_dense_orbit
    {G : Type*} [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G]
    [hc : CompactSpace G] [T2Space G] [FirstCountableTopology G]
    [MeasurableSpace G] [hb : BorelSpace G] :
    ∃ m : MetricSpace G,
      m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ g : G,
        @Isometry G G m.toPseudoEMetricSpace m.toPseudoEMetricSpace (g * ·) ∧
        @IsMeanOrbitalContinuous G m.toPseudoMetricSpace (g * ·) ∧
        (IsUniquelyErgodic (g * ·) ↔ ∃ x : G, Dense (forwardOrbit (g * ·) x)) := by
  obtain ⟨m, htop, hm_inv⟩ :=
    TopologicalGroup.exists_leftInvariant_metricSpace_toTopologicalSpace (G := G)
  refine ⟨m, htop, fun g ↦ ?_⟩
  have hiso : @Isometry G G m.toPseudoEMetricSpace m.toPseudoEMetricSpace (g * ·) := by
    let _ : MetricSpace G := m
    exact Isometry.of_dist_eq fun x y ↦ hm_inv x y g
  have hcont : @IsMeanOrbitalContinuous G m.toPseudoMetricSpace (g * ·) :=
    @Isometry.isMeanOrbitalContinuous G m.toPseudoMetricSpace (g * ·) hiso
  have hue : IsUniquelyErgodic (g * ·) ↔ ∃ x : G, @Dense G t (forwardOrbit (g * ·) x) := by
    have h := @Isometry.isUniquelyErgodic_iff_exists_dense_orbit G m
      (htop ▸ hc) ‹MeasurableSpace G› (htop ▸ hb) (g * ·) hiso
    rw [← htop]
    exact h
  exact ⟨hiso, hcont, hue⟩

/-- **Remark 4.7**: on a compact first-countable Hausdorff topological group `G`, a left rotation
`(g * ·)` is uniquely ergodic if and only if it has a dense forward orbit. -/
theorem TopologicalGroup.leftRotation_isUniquelyErgodic_iff_exists_dense_orbit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [FirstCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (g : G) :
    IsUniquelyErgodic (g * ·) ↔ ∃ x : G, Dense (forwardOrbit (g * ·) x) :=
  ((TopologicalGroup.leftRotation_isMeanOrbitalContinuous_and_isUniquelyErgodic_iff_dense_orbit
    ).choose_spec.2 g).2.2

end Remark47

/-! ### 3. Mean Equicontinuity and Weyl Mean Equicontinuity (Theorem 4.8) -/

section Theorem48

private lemma prodMap_iterate_apply {α : Type*} (T : α → α) :
    ∀ (k : ℕ) (p : α × α), (Prod.map T T)^[k] p = (T^[k] p.1, T^[k] p.2)
  | 0, _ => rfl
  | k + 1, p => by
    rw [Function.iterate_succ_apply', prodMap_iterate_apply T k p,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    rfl

/-- Subadditivity of `orbitBesicovitchDist` under Cartesian product `Prod.map T T` on a bounded
pseudometric space. -/
theorem orbitBesicovitchDist_prodMap_le {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (T : X → X) (p q : X × X) :
    orbitBesicovitchDist (Prod.map T T) p q ≤
      orbitBesicovitchDist T p.1 q.1 + orbitBesicovitchDist T p.2 q.2 := by
  rw [orbitBesicovitchDist_def, orbitBesicovitchDist_def, orbitBesicovitchDist_def,
    besicovitchDist_def, besicovitchDist_def, besicovitchDist_def]
  let u₁ : ℕ → ℝ := fun n ↦ (∑ j ∈ Finset.range n, dist (T^[j] p.1) (T^[j] q.1)) / (n : ℝ)
  let u₂ : ℕ → ℝ := fun n ↦ (∑ j ∈ Finset.range n, dist (T^[j] p.2) (T^[j] q.2)) / (n : ℝ)
  let u : ℕ → ℝ := fun n ↦
    (∑ j ∈ Finset.range n, dist ((Prod.map T T)^[j] p) ((Prod.map T T)^[j] q)) / (n : ℝ)
  have hbdd_diam : ∀ (a b : X), IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] a) (T^[j] b)) / (n : ℝ)) := fun a b ↦
    isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Metric.diam_nonneg]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
        exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ ↦
          Metric.dist_le_diam_of_mem hbdd (mem_univ _) (mem_univ _)) hn_pos.le).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hn_pos.ne'])⟩
  have hcob_u : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun n ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg n))
  have hcob_u₂ : IsCoboundedUnder (· ≤ ·) atTop u₂ :=
    isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun n ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg n))
  have hbdd_ge_u₁ : IsBoundedUnder (· ≥ ·) atTop u₁ :=
    isBoundedUnder_of ⟨0, fun n ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg n)⟩
  have hle_pt : ∀ n : ℕ, u n ≤ u₁ n + u₂ n := fun n ↦ by
    dsimp only [u, u₁, u₂]
    rw [← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg n)
    rw [prodMap_iterate_apply, prodMap_iterate_apply, Prod.dist_eq]
    exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  exact (limsup_le_limsup (Filter.Eventually.of_forall hle_pt) hcob_u
    (isBoundedUnder_le_add (hbdd_diam p.1 q.1) (hbdd_diam p.2 q.2))).trans
    (limsup_add_le hbdd_ge_u₁ (hbdd_diam p.1 q.1) hcob_u₂ (hbdd_diam p.2 q.2))

/-- If `(X, T)` is mean equicontinuous on a bounded pseudometric space, then the product system
`(X × X, Prod.map T T)` is also mean equicontinuous. -/
theorem IsMeanEquicontinuous.prodMap {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {T : X → X} (h : IsMeanEquicontinuous T) :
    IsMeanEquicontinuous (Prod.map T T) := by
  rw [isMeanEquicontinuous_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_imp⟩ := h (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun p q hpq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hpq
  calc
    orbitBesicovitchDist (Prod.map T T) p q
        ≤ orbitBesicovitchDist T p.1 q.1 + orbitBesicovitchDist T p.2 q.2 :=
          orbitBesicovitchDist_prodMap_le T p q
    _ < ε / 2 + ε / 2 := add_lt_add (hδ_imp p.1 q.1 hpq.1) (hδ_imp p.2 q.2 hpq.2)
    _ = ε := add_halves ε

/-- Upper bound on `weylDist T x y` from Banach ergodic average convergence of the distance
observable on `X × X`. -/
theorem weylDist_le_of_tendstoBanachAverage {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {T : X → X} {x y : X} {c : ℝ}
    (h : TendstoBanachAverage (Prod.map T T) (fun p : X × X ↦ dist p.1 p.2) (x, y) c) :
    weylDist T x y ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε ↦ (weylDist_lt_iff.mpr ?_).le
  obtain ⟨L₀, _, hL₀⟩ := tendstoBanachAverage_iff.mp h (ε / 2) (half_pos hε)
  refine ⟨c + ε / 2, by linarith, L₀, fun m n hmn ↦ ?_⟩
  have h1 := (abs_lt.mp (hL₀ m n hmn)).2
  have hsum :
      ∑ k ∈ Finset.Ico m n, dist ((Prod.map T T)^[k] (x, y)).1 ((Prod.map T T)^[k] (x, y)).2 =
        ∑ k ∈ Finset.Ico m n, dist (T^[k] x) (T^[k] y) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [prodMap_iterate_apply]
  rw [hsum] at h1
  linarith

section CompactMeanEq

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Theorem 4.8**: four-way equivalence between mean equicontinuity of
`(X, T)`, $\bar{E}$-continuity of `(X × X, Prod.map T T)`, orbit-closure unique ergodicity with
continuous generic measures on `X × X`, and Weyl mean equicontinuity. -/
theorem meanEquicontinuous_tfae {T : X → X} (hT : Continuous T) :
    List.TFAE
      [ IsMeanEquicontinuous T,
        IsMeanOrbitalContinuous (Prod.map T T),
        (∀ p : X × X,
          IsUniquelyErgodic (isClosedInvariant_forwardOrbitClosure (hT.prodMap hT) p).restrict) ∧
          ∃ μ : X × X → ProbabilityMeasure (X × X),
            Continuous μ ∧ ∀ p : X × X, IsGenericPoint (Prod.map T T) p (μ p),
        IsWeylMeanEquicontinuous T ] := by
  tfae_have 1 → 2 := fun h ↦ h.prodMap.isMeanOrbitalContinuous
  tfae_have 2 → 3 := fun h2 ↦ by
    obtain ⟨hUE, μ, hμ_cont, hμ⟩ :=
      ((meanOrbitalContinuous_tfae (hT.prodMap hT)).out 1 4).mp h2
    exact ⟨hUE, μ, hμ_cont, fun p ↦ (hμ p).2⟩
  tfae_have 3 → 2 := fun ⟨_, μ, hμ_cont, hμ_gen⟩ ↦
    isMeanOrbitalContinuous_of_exists_continuous_isGenericPoint hμ_cont hμ_gen
  tfae_have 2 → 4 := fun h2 ↦ by
    let d_cont : C(X × X, ℝ) := ⟨fun p : X × X ↦ dist p.1 p.2, continuous_dist⟩
    have h8 : ∀ f : C(X × X, ℝ), ∃ fStar : C(X × X, ℝ),
        ∀ p : X × X, TendstoBanachAverage (Prod.map T T) f p (fStar p) :=
      ((meanOrbitalContinuous_tfae (hT.prodMap hT)).out 1 8).mp h2
    obtain ⟨fStar, hfStar⟩ := h8 d_cont
    have hdiag : ∀ x : X, fStar (x, x) = 0 := fun x ↦ by
      have h0 : TendstoBanachAverage (Prod.map T T) d_cont (x, x) 0 := by
        rw [tendstoBanachAverage_iff]
        refine fun ε hε ↦ ⟨1, le_rfl, fun m n _ ↦ ?_⟩
        have hzero : ∑ k ∈ Finset.Ico m n, d_cont ((Prod.map T T)^[k] (x, x)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            dsimp only [d_cont, ContinuousMap.coe_mk]
            rw [prodMap_iterate_apply, dist_self]
        rw [hzero, mul_zero, zero_sub, neg_zero, abs_zero]
        exact hε
      exact (hfStar (x, x)).unique h0
    have huc : UniformContinuous fStar :=
      CompactSpace.uniformContinuous_of_continuous fStar.continuous
    rw [isWeylMeanEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_imp⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
    have hp_dist : dist (x, y) (x, x) < δ := by
      rw [Prod.dist_eq, dist_self, dist_comm, max_eq_right dist_nonneg]
      exact hxy
    have hf_lt : fStar (x, y) < ε := by
      have h1 := hδ_imp hp_dist
      rw [hdiag x, Real.dist_eq, sub_zero] at h1
      exact (le_abs_self _).trans_lt h1
    exact (weylDist_le_of_tendstoBanachAverage (hfStar (x, y))).trans_lt hf_lt
  tfae_have 4 → 1 := IsWeylMeanEquicontinuous.isMeanEquicontinuous
  tfae_finish

/-- Equivalence between mean equicontinuity of `(X, T)` and $\bar{E}$-continuity of the product
system `(X × X, Prod.map T T)`. -/
theorem isMeanEquicontinuous_iff_isMeanOrbitalContinuous_prodMap
    {T : X → X} (hT : Continuous T) :
    IsMeanEquicontinuous T ↔ IsMeanOrbitalContinuous (Prod.map T T) :=
  (meanEquicontinuous_tfae hT).out 1 2

/-- Equivalence between mean equicontinuity and Weyl mean equicontinuity on compact metric Borel
spaces. -/
theorem isMeanEquicontinuous_iff_isWeylMeanEquicontinuous
    {T : X → X} (hT : Continuous T) :
    IsMeanEquicontinuous T ↔ IsWeylMeanEquicontinuous T :=
  (meanEquicontinuous_tfae hT).out 1 4

end CompactMeanEq

end Theorem48

/-! ### 4. Equivalence of $\bar{E}$-Continuity and $\{\bar{E}_n\}$-Equicontinuity (Theorem 4.12) -/

section Theorem412

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Theorem 4.12**: a continuous dynamical system `(X, T)` on a compact
metric Borel space is $\bar{E}$-continuous if and only if it is $\{\bar{E}_n\}$-equicontinuous. -/
theorem isMeanOrbitalContinuous_iff_isMeanOrbitalNEquicontinuous
    {T : X → X} (hT : Continuous T) :
    IsMeanOrbitalContinuous T ↔ IsMeanOrbitalNEquicontinuous T := by
  refine ⟨fun hcont ↦ ?_, IsMeanOrbitalNEquicontinuous.isMeanOrbitalContinuous⟩
  have hequi : UniformEquicontinuous (fun (n : ℕ) (x : X) ↦
      LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) n)) :=
    ((meanOrbitalContinuous_tfae hT).out 1 3).mp hcont
  rw [isMeanOrbitalNEquicontinuous_iff]
  intro ε hε
  obtain ⟨η, hη, hη_imp⟩ := exists_meanOrbitalDistN_succ_lt_of_levyProkhorovDist_lt T hε
  obtain ⟨δ, hδ, hδ_imp⟩ := uniformEquicontinuous_occupationProbMeasure_iff.mp hequi η hη
  refine ⟨δ, hδ, fun x y hxy n ↦ ?_⟩
  cases n with
  | zero => simpa only [meanOrbitalDistN_zero] using hε
  | succ k => exact hη_imp x y k (hδ_imp x y hxy k)

end Theorem412

/-! ### 5. Non-Degenerate Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- Every circle rotation `Dynamics.circleRotHomeomorph a` on `UnitAddCircle` is an isometry. -/
theorem isometry_circleRot (a : UnitAddCircle) :
    Isometry (Dynamics.circleRotHomeomorph a) :=
  Isometry.of_dist_eq fun x y ↦ by
    simp only [Dynamics.circleRotHomeomorph_apply, dist_add_right]

/-- Every circle rotation on `UnitAddCircle` is $\bar{E}$-continuous. -/
theorem isMeanOrbitalContinuous_circleRot (a : UnitAddCircle) :
    IsMeanOrbitalContinuous (Dynamics.circleRotHomeomorph a) :=
  Isometry.isMeanOrbitalContinuous (isometry_circleRot a)

/-- Every circle rotation on `UnitAddCircle` is mean equicontinuous. -/
theorem isMeanEquicontinuous_circleRot (a : UnitAddCircle) :
    IsMeanEquicontinuous (Dynamics.circleRotHomeomorph a) :=
  Isometry.isMeanEquicontinuous (isometry_circleRot a)

/-- Every circle rotation on `UnitAddCircle` is Weyl mean equicontinuous. -/
theorem isWeylMeanEquicontinuous_circleRot (a : UnitAddCircle) :
    IsWeylMeanEquicontinuous (Dynamics.circleRotHomeomorph a) :=
  Isometry.isWeylMeanEquicontinuous (isometry_circleRot a)

/-- Every circle rotation on `UnitAddCircle` is $\{\bar{E}_n\}$-equicontinuous. -/
theorem isMeanOrbitalNEquicontinuous_circleRot (a : UnitAddCircle) :
    IsMeanOrbitalNEquicontinuous (Dynamics.circleRotHomeomorph a) :=
  Isometry.isMeanOrbitalNEquicontinuous (isometry_circleRot a)

/-- **Joint positive intended-domain witness**: for any irrational `α : ℝ`, the circle rotation
`Dynamics.circleRotHomeomorph (α : UnitAddCircle)` on `UnitAddCircle` simultaneously satisfies all
four equicontinuity notions, unique ergodicity, minimality of `Set.univ`, and everywhere-dense
forward orbits. -/
theorem irrational_circleRot_witness {α : ℝ} (hα : Irrational α) :
    let R := Dynamics.circleRotHomeomorph (α : UnitAddCircle)
    IsMeanOrbitalContinuous R ∧
      IsMeanEquicontinuous R ∧
      IsWeylMeanEquicontinuous R ∧
      IsMeanOrbitalNEquicontinuous R ∧
      IsUniquelyErgodic R ∧
      Dynamics.IsMinimalSubset R Set.univ ∧
      ∀ x : UnitAddCircle, Dense (forwardOrbit R x) := by
  let a : UnitAddCircle := (α : UnitAddCircle)
  let R := Dynamics.circleRotHomeomorph a
  have hfun : (R : UnitAddCircle → UnitAddCircle) = (a + ·) :=
    funext fun x ↦ add_comm x a
  have hord : addOrderOf a = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact hα
  have hstrict : MeasureTheory.IsStrictlyErgodic R := by
    rw [hfun]
    exact AddCircle.isStrictlyErgodic_add_left_iff.mpr hord
  have hmin : Dynamics.IsMinimalSubset R Set.univ := hstrict.isMinimalSubset_univ
  have hdense : ∀ x : UnitAddCircle, Dense (forwardOrbit R x) := by
    intro x
    rw [forwardOrbit_def]
    exact ((Dynamics.isMinimalSubset_univ_iff hstrict.continuous).mp hmin).2 x
  exact ⟨isMeanOrbitalContinuous_circleRot a,
    isMeanEquicontinuous_circleRot a,
    isWeylMeanEquicontinuous_circleRot a,
    isMeanOrbitalNEquicontinuous_circleRot a,
    hstrict.isUniquelyErgodic,
    hmin,
    hdense⟩

/-- **Separation witness (mean equicontinuity vs. unique ergodicity)**: the identity map
`id : UnitAddCircle → UnitAddCircle` on the nontrivial compact connected metric space
`UnitAddCircle` is $\bar{E}$-continuous and mean equicontinuous, yet not uniquely ergodic. -/
theorem id_unitAddCircle_meanEquicontinuous_not_isUniquelyErgodic :
    IsMeanOrbitalContinuous (id : UnitAddCircle → UnitAddCircle) ∧
      IsMeanEquicontinuous (id : UnitAddCircle → UnitAddCircle) ∧
      ¬ IsUniquelyErgodic (id : UnitAddCircle → UnitAddCircle) := by
  have hiso : Isometry (id : UnitAddCircle → UnitAddCircle) := isometry_id
  refine ⟨Isometry.isMeanOrbitalContinuous hiso, Isometry.isMeanEquicontinuous hiso, fun hUE ↦ ?_⟩
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne UnitAddCircle
  have heq : (Measure.dirac x₀ : Measure UnitAddCircle) = Measure.dirac x₁ :=
    hUE.measure_eq (MeasurePreserving.id _) Measure.dirac.isProbabilityMeasure
      (MeasurePreserving.id _) Measure.dirac.isProbabilityMeasure
  have hval := congrArg (fun μ : Measure UnitAddCircle ↦ μ {x₀}) heq
  simp [Measure.dirac_apply', hne] at hval

/-- **Negative separation witness**: the one-sided binary full shift `fullShiftMap` on
`ℕ → Bool` (equipped with `PiNat.metricSpace`) is not $\bar{E}$-continuous. -/
theorem not_isMeanOrbitalContinuous_fullShiftMap :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    ¬ IsMeanOrbitalContinuous fullShiftMap := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  dsimp only
  intro hcont
  obtain ⟨δ, hδ, hδ_imp⟩ := isMeanOrbitalContinuous_iff.mp hcont 1 zero_lt_one
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
  let x₀ : ℕ → Bool := fun _ ↦ false
  let y : ℕ → Bool := fun k ↦ decide (M ≤ k)
  have hdist_lt : dist x₀ y < δ := by
    have hcyl : y ∈ PiNat.cylinder x₀ M :=
      PiNat.mem_cylinder_iff.mpr fun i hi ↦ decide_eq_false (by omega)
    rw [dist_comm]
    exact (PiNat.mem_cylinder_iff_dist_le.mp hcyl).trans_lt hM
  have hge_one : 1 ≤ meanOrbitalDist fullShiftMap x₀ y := by
    let u : ℕ → ℝ := fun n ↦ 1 - (M : ℝ) / (n : ℝ)
    have hu_lim : Tendsto u atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (M : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [u] using tendsto_const_nhds.sub hdiv
    have hev_le : ∀ᶠ n : ℕ in atTop, u n ≤ meanOrbitalDistN fullShiftMap n x₀ y := by
      refine eventually_atTop.mpr ⟨M + 1, fun n hn ↦ ?_⟩
      obtain ⟨σ, hσ⟩ := exists_perm_meanOrbitalDistN_eq fullShiftMap (by omega : 1 ≤ n) x₀ y
      rw [hσ]
      have hsymb := sum_dist_fullShift_perm_ge_abs_sum_sub n x₀ y σ
      have hx_sum : (∑ k ∈ Finset.range n, if x₀ k then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [x₀]
      have hy_sum : (∑ k ∈ Finset.range n, if y k then (1 : ℝ) else 0) = (n : ℝ) - (M : ℝ) := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : M ≤ n)]
        have hlo : (∑ k ∈ Finset.range M, if y k then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hk_lt : k < M := Finset.mem_range.mp hk
            simp [y, decide_eq_false (by omega : ¬ M ≤ k)]
        have hhi : (∑ k ∈ Finset.Ico M n, if y k then (1 : ℝ) else 0) = (n : ℝ) - (M : ℝ) := by
          have hconst : ∑ k ∈ Finset.Ico M n, (if y k then (1 : ℝ) else 0) =
              ∑ _k ∈ Finset.Ico M n, (1 : ℝ) :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hk_ge : M ≤ k := (Finset.mem_Ico.mp hk).1
              simp [y, hk_ge]
          rw [hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
            Nat.cast_sub (by omega : M ≤ n)]
        rw [hlo, hhi, zero_add]
      rw [hx_sum, hy_sum, zero_sub, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega : M ≤ n)))] at hsymb
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      calc
        u n = (n : ℝ)⁻¹ * ((n : ℝ) - (M : ℝ)) := by
          dsimp only [u]; field_simp [hn_pos.ne']
        _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n,
            dist (fullShiftMap^[k.1] x₀) (fullShiftMap^[(σ k).1] y) :=
          mul_le_mul_of_nonneg_left hsymb (inv_nonneg.mpr hn_pos.le)
    rw [← hu_lim.limsup_eq, meanOrbitalDist_def]
    exact limsup_le_limsup hev_le hu_lim.isCoboundedUnder_le
      (isBoundedUnder_meanOrbitalDistN fullShiftMap x₀ y)
  linarith [hδ_imp x₀ y hdist_lt]

/-- `fullShiftMap` on `ℕ → Bool` is not mean equicontinuous. -/
theorem not_isMeanEquicontinuous_fullShiftMap :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    ¬ IsMeanEquicontinuous fullShiftMap := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  dsimp only
  exact fun h ↦ not_isMeanOrbitalContinuous_fullShiftMap h.isMeanOrbitalContinuous

/-- `fullShiftMap` on `ℕ → Bool` is not Weyl mean equicontinuous. -/
theorem not_isWeylMeanEquicontinuous_fullShiftMap :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    ¬ IsWeylMeanEquicontinuous fullShiftMap := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  dsimp only
  exact fun h ↦ not_isMeanEquicontinuous_fullShiftMap h.isMeanEquicontinuous

/-- `fullShiftMap` on `ℕ → Bool` is not $\{\bar{E}_n\}$-equicontinuous. -/
theorem not_isMeanOrbitalNEquicontinuous_fullShiftMap :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    ¬ IsMeanOrbitalNEquicontinuous fullShiftMap := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  dsimp only
  exact fun h ↦ not_isMeanOrbitalContinuous_fullShiftMap h.isMeanOrbitalContinuous

end IntendedDomainWitnesses

end Papers.arxiv_2303_11487

end
