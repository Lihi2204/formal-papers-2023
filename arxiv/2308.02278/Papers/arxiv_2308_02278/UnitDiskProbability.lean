module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyu Lei, Jiayu Zhang, and Yinyu Ye,
   "Blessing of High-Order Dimensionality: from Non-Convex to Convex Optimization for Sensor
   Network Localization", arXiv:2308.02278v1 (v1), https://arxiv.org/abs/2308.02278v1. Original
   paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2308_02278.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unit-Disk Sensor Network Localization Probability and High-Probability Non-Convexity

Probabilistic analysis of the unit-disk sensor network localization (SNL) model in
`EuclideanSpace ℝ (Fin d)`, proving that both the `(b, c)` SNL loss function and its direct
first-order dimension augmentation are non-convex with probability tending to `1` as the number of
sensors grows.

## Main declarations

* **Unit-disk probability measures**: `Papers.arxiv_2308_02278.unitDiskUniformMeasure`,
  `Papers.arxiv_2308_02278.unitDiskUniformMeasure_def`,
  `Papers.arxiv_2308_02278.unitDiskSensorMeasure`,
  `Papers.arxiv_2308_02278.unitDiskSensorMeasure_def`,
  `Papers.arxiv_2308_02278.isProbabilityMeasure_unitDiskUniformMeasure`,
  `Papers.arxiv_2308_02278.isProbabilityMeasure_unitDiskSensorMeasure`.
* **Uniform annulus probability lower bound**:
  `Papers.arxiv_2308_02278.exists_annulus_prob_lower_bound`.
* **Binomial tail and asymptotic decay bounds**:
  `Papers.arxiv_2308_02278.one_sub_pow_mul_pow_le_of_le_mul`,
  `Papers.arxiv_2308_02278.one_sub_pow_mul_pow_le`,
  `Papers.arxiv_2308_02278.sum_choose_mul_one_sub_pow_mul_pow_lt`,
  `Papers.arxiv_2308_02278.tendsto_unitDisk_error_bound_zero`.
* **High-probability non-convexity and completeness**:
  `Papers.arxiv_2308_02278.exists_prob_not_convexOn_unitDiskProblem_gt`,
  `Papers.arxiv_2308_02278.unitDiskGraph_complete_of_diam_le`,
  `Papers.arxiv_2308_02278.openUnitSquare2D`, `Papers.arxiv_2308_02278.openUnitSquare2D_def`,
  `Papers.arxiv_2308_02278.mem_openUnitSquare2D_iff`,
  `Papers.arxiv_2308_02278.isOpen_openUnitSquare2D`,
  `Papers.arxiv_2308_02278.isConnected_openUnitSquare2D`,
  `Papers.arxiv_2308_02278.diam_openUnitSquare2D_le`,
  `Papers.arxiv_2308_02278.isBounded_openUnitSquare2D`,
  `Papers.arxiv_2308_02278.complete_and_not_convexOn_openUnitSquare2D`,
  `Papers.arxiv_2308_02278.exists_prob_not_convexOn_augmentDim_unitDiskProblem_gt`,
  `Papers.arxiv_2308_02278.exists_prob_not_convexOn_augmentedLoss_unitDiskProblem_gt`,
  `Papers.arxiv_2308_02278.exists_prob_not_convexOn_openUnitSquare2D_gt`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2308.02278v1`):

* Section 2 (lines 299–304): `unitDiskUniformMeasure`, `unitDiskSensorMeasure`,
  `isProbabilityMeasure_unitDiskUniformMeasure`, `isProbabilityMeasure_unitDiskSensorMeasure`.
* Section 3.2 (`\label{main_theorem}`, lines 462–466): `exists_annulus_prob_lower_bound`.
* Section 3.2 (`\label{lemma_by_derivation}`, lines 507–540): `one_sub_pow_mul_pow_le_of_le_mul`,
  `one_sub_pow_mul_pow_le`.
* Section 3.2 (`\label{sum_of_probability}`, lines 483–559):
  `sum_choose_mul_one_sub_pow_mul_pow_lt`, `tendsto_unitDisk_error_bound_zero`.
* Section 3.2 (`\label{main_theorem}`, lines 449–576):
  `exists_prob_not_convexOn_unitDiskProblem_gt`.
* Section 3.2 (lines 577–580): `unitDiskGraph_complete_of_diam_le`,
  `openUnitSquare2D`, `isOpen_openUnitSquare2D`, `isConnected_openUnitSquare2D`,
  `diam_openUnitSquare2D_le`, `isBounded_openUnitSquare2D`,
  `complete_and_not_convexOn_openUnitSquare2D`.
* Section 3.3 (`\label{main_theorem_high_dimensional}`, lines 674–683):
  `exists_prob_not_convexOn_augmentDim_unitDiskProblem_gt`,
  `exists_prob_not_convexOn_augmentedLoss_unitDiskProblem_gt`,
  `exists_prob_not_convexOn_openUnitSquare2D_gt`.
-/

@[expose] public section

namespace Papers.arxiv_2308_02278

/-- Uniform probability measure on a region `U` in `EuclideanSpace ℝ (Fin d)`, defined by
conditioning Lebesgue volume on `U`. -/
noncomputable def unitDiskUniformMeasure {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.cond MeasureTheory.volume U

/-- Definitional unfolding of `Papers.arxiv_2308_02278.unitDiskUniformMeasure`. -/
theorem unitDiskUniformMeasure_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) :
    unitDiskUniformMeasure U = ProbabilityTheory.cond MeasureTheory.volume U :=
  rfl

/-- Product probability measure on `n` independent sensors drawn uniformly from `U`. -/
noncomputable def unitDiskSensorMeasure {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    MeasureTheory.Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.Measure.pi fun _ : Fin n ↦ unitDiskUniformMeasure U

/-- Definitional unfolding of `Papers.arxiv_2308_02278.unitDiskSensorMeasure`. -/
theorem unitDiskSensorMeasure_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    unitDiskSensorMeasure U n =
      MeasureTheory.Measure.pi fun _ : Fin n ↦ unitDiskUniformMeasure U :=
  rfl

/-- On a nonempty, open, bounded region `U`, `unitDiskUniformMeasure U` is a probability
measure. -/
theorem isProbabilityMeasure_unitDiskUniformMeasure {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) :
    MeasureTheory.IsProbabilityMeasure (unitDiskUniformMeasure U) := by
  rw [unitDiskUniformMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (hU_open.measure_ne_zero MeasureTheory.volume hU_ne) hU_bdd.measure_lt_top.ne

/-- On a nonempty, open, bounded region `U`, `unitDiskSensorMeasure U n` is a probability
measure for every `n`. -/
theorem isProbabilityMeasure_unitDiskSensorMeasure {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (unitDiskSensorMeasure U n) := by
  have hprob : MeasureTheory.IsProbabilityMeasure (unitDiskUniformMeasure U) :=
    isProbabilityMeasure_unitDiskUniformMeasure hU_ne hU_open hU_bdd
  rw [unitDiskSensorMeasure_def]
  infer_instance

/-! ### Uniform annulus probability lower bound -/

private theorem unitDiskUniformMeasure_real_pos_of_open_subset {d : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hV_open : IsOpen V) (hV_ne : V.Nonempty) (hVU : V ⊆ U) :
    0 < (unitDiskUniformMeasure U).real V := by
  have hU_ne : U.Nonempty := hV_ne.mono hVU
  have hprob : MeasureTheory.IsProbabilityMeasure (unitDiskUniformMeasure U) :=
    isProbabilityMeasure_unitDiskUniformMeasure hU_ne hU_open hU_bdd
  have hne : (unitDiskUniformMeasure U) V ≠ 0 := by
    rw [unitDiskUniformMeasure_def, ProbabilityTheory.cond_apply hU_open.measurableSet,
      Set.inter_eq_self_of_subset_right hVU]
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr hU_bdd.measure_lt_top.ne) ?_
    exact hV_open.measure_ne_zero MeasureTheory.volume hV_ne
  exact lt_of_le_of_ne MeasureTheory.measureReal_nonneg
    ((MeasureTheory.measureReal_ne_zero_iff (MeasureTheory.measure_ne_top _ V)).mpr hne).symm

private theorem exists_two_points_pos_dist {d : ℕ} (hd : 0 < d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_ne : U.Nonempty) (hU_open : IsOpen U) :
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, 0 < ‖u₁ - u₂‖ := by
  rcases hU_ne with ⟨u₁, hu₁⟩
  rcases Metric.isOpen_iff.mp hU_open u₁ hu₁ with ⟨δ, hδ, hball⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  let u₂ : EuclideanSpace ℝ (Fin d) := u₁ + (δ / 2) • e₀
  have hdist : ‖u₁ - u₂‖ = δ / 2 := by
    have hsub : u₁ - u₂ = -((δ / 2) • e₀) := by simp [u₂]
    rw [hsub, norm_neg, norm_smul, he₀, Real.norm_of_nonneg (by positivity), mul_one]
  have hu₂ : u₂ ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, hdist]
    linarith
  exact ⟨u₁, hu₁, u₂, hu₂, by linarith⟩

/-- On any connected, open, bounded region `U` in `EuclideanSpace ℝ (Fin d)` (`d > 0`) and for any
communication radius `r > 0`, there exist `ε ∈ (0, 1)` and a uniform probability lower bound
`p_r ∈ (0, 1)` depending solely on `U` and `r` such that every `x ∈ U` sees another uniform random
point of `U` inside the closed annulus `[ε * r, r]` with probability at least `p_r`. -/
theorem exists_annulus_prob_lower_bound {d : ℕ} (hd : 0 < d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_conn : IsConnected U) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {r : ℝ} (hr : 0 < r) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ p_r ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ U,
      p_r ≤ (unitDiskUniformMeasure U).real {y | ‖x - y‖ ∈ Set.Icc (ε * r) r} := by
  rcases exists_two_points_pos_dist hd hU_conn.nonempty hU_open with ⟨u₁, hu₁, u₂, hu₂, hℓ_pos⟩
  set ℓ : ℝ := ‖u₁ - u₂‖
  set ε : ℝ := min (1 / 2) (ℓ / (4 * r))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hℓ_pos (by positivity))
  have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεr_pos : 0 < ε * r := mul_pos hε_pos hr
  have hεr_le_quarter : ε * r ≤ ℓ / 4 := by
    have hle : ε ≤ ℓ / (4 * r) := min_le_right _ _
    calc
      ε * r ≤ ℓ / (4 * r) * r := mul_le_mul_of_nonneg_right hle hr.le
      _ = ℓ / 4 := by field_simp [hr.ne']
  have hεr_lt_r : ε * r < r := by nlinarith
  have hpointwise : ∀ x : closure U, ∃ η > 0, ∃ q > 0,
      ∀ x' ∈ Metric.ball (x : EuclideanSpace ℝ (Fin d)) η,
        q ≤ (unitDiskUniformMeasure U).real {y | ‖x' - y‖ ∈ Set.Icc (ε * r) r} := by
    rintro ⟨x, hx⟩
    have hfar : ∃ z ∈ U, ε * r < ‖x - z‖ := by
      by_contra! hle
      have h1 : ‖x - u₁‖ ≤ ε * r := hle u₁ hu₁
      have h2 : ‖x - u₂‖ ≤ ε * r := hle u₂ hu₂
      have htri : ℓ ≤ ‖x - u₁‖ + ‖x - u₂‖ := by
        calc
          ℓ = ‖(u₁ - x) + (x - u₂)‖ := by simp [ℓ]
          _ ≤ ‖u₁ - x‖ + ‖x - u₂‖ := norm_add_le _ _
          _ = ‖x - u₁‖ + ‖x - u₂‖ := by rw [norm_sub_rev]
      linarith
    rcases hfar with ⟨z, hzU, hz_gt⟩
    rcases Metric.mem_closure_iff.mp hx (ε * r) hεr_pos with ⟨w, hwU, hw_lt⟩
    rw [dist_eq_norm] at hw_lt
    set target : ℝ := min ((ε * r + r) / 2) ((ε * r + ‖x - z‖) / 2)
    have htarget_gt_εr : ε * r < target := lt_min (by linarith) (by linarith)
    have htarget_lt_r : target < r := (min_le_left _ _).trans_lt (by linarith)
    have htarget_le_z : target ≤ ‖x - z‖ := (min_le_right _ _).trans (by linarith)
    have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖) U :=
      (continuous_const.sub continuous_id).norm.continuousOn
    have himg_conn : IsConnected ((fun y ↦ ‖x - y‖) '' U) := hU_conn.image _ hcont
    have hw_le_target : ‖x - w‖ ≤ target := hw_lt.le.trans htarget_gt_εr.le
    have hmem_img : target ∈ (fun y ↦ ‖x - y‖) '' U :=
      himg_conn.Icc_subset ⟨w, hwU, rfl⟩ ⟨z, hzU, rfl⟩ ⟨hw_le_target, htarget_le_z⟩
    rcases hmem_img with ⟨yx, hyxU, hyx_eq⟩
    dsimp only at hyx_eq
    rcases Metric.isOpen_iff.mp hU_open yx hyxU with ⟨δy, hδy_pos, hball_yx⟩
    set η : ℝ := min (δy / 2) (min ((target - ε * r) / 3) ((r - target) / 3))
    have hη_pos : 0 < η :=
      lt_min (by positivity) (lt_min (by linarith) (by linarith))
    have hη_le_δy : η ≤ δy := (min_le_left _ _).trans (by linarith)
    have hball_sub_U : Metric.ball yx η ⊆ U :=
      (Metric.ball_subset_ball hη_le_δy).trans hball_yx
    have hq_pos : 0 < (unitDiskUniformMeasure U).real (Metric.ball yx η) :=
      unitDiskUniformMeasure_real_pos_of_open_subset hU_open hU_bdd Metric.isOpen_ball
        (Metric.nonempty_ball.mpr hη_pos) hball_sub_U
    refine ⟨η, hη_pos, (unitDiskUniformMeasure U).real (Metric.ball yx η), hq_pos, ?_⟩
    intro x' hx'
    have hprob : MeasureTheory.IsProbabilityMeasure (unitDiskUniformMeasure U) :=
      isProbabilityMeasure_unitDiskUniformMeasure hU_conn.nonempty hU_open hU_bdd
    refine MeasureTheory.measureReal_mono (fun y hy ↦ ?_)
    rw [Metric.mem_ball, dist_eq_norm] at hx' hy
    have hη1 : η ≤ (target - ε * r) / 3 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hη2 : η ≤ (r - target) / 3 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have htri_up : ‖x' - y‖ ≤ ‖x' - x‖ + ‖x - yx‖ + ‖yx - y‖ := by
      calc
        ‖x' - y‖ = ‖(x' - x) + (x - yx) + (yx - y)‖ := by abel_nf
        _ ≤ ‖(x' - x) + (x - yx)‖ + ‖yx - y‖ := norm_add_le _ _
        _ ≤ ‖x' - x‖ + ‖x - yx‖ + ‖yx - y‖ := by gcongr; exact norm_add_le _ _
    have htri_lo : ‖x - yx‖ ≤ ‖x - x'‖ + ‖x' - y‖ + ‖y - yx‖ := by
      calc
        ‖x - yx‖ = ‖(x - x') + (x' - y) + (y - yx)‖ := by abel_nf
        _ ≤ ‖(x - x') + (x' - y)‖ + ‖y - yx‖ := norm_add_le _ _
        _ ≤ ‖x - x'‖ + ‖x' - y‖ + ‖y - yx‖ := by gcongr; exact norm_add_le _ _
    have hyx_symm : ‖yx - y‖ < η := by rwa [norm_sub_rev]
    have hxx'_symm : ‖x - x'‖ < η := by rwa [norm_sub_rev]
    exact ⟨by linarith, by linarith⟩
  choose η hη_pos q hq_pos hball_bound using hpointwise
  have hK : IsCompact (closure U) := hU_bdd.isCompact_closure
  rcases hK.elim_nhds_subcover' (fun x hx ↦ Metric.ball x (η ⟨x, hx⟩))
    (fun x hx ↦ Metric.ball_mem_nhds x (hη_pos ⟨x, hx⟩)) with ⟨t, hcover⟩
  have ht_ne : t.Nonempty := by
    rcases hU_conn.nonempty with ⟨x₀, hx₀⟩
    have hmem := hcover (subset_closure hx₀)
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  set q_min : ℝ := t.inf' ht_ne q
  have hq_min_pos : 0 < q_min := (Finset.lt_inf'_iff ht_ne).mpr fun i _ ↦ hq_pos i
  set p_r : ℝ := min (1 / 2) q_min
  have hp_r_pos : 0 < p_r := lt_min (by norm_num) hq_min_pos
  have hp_r_lt_one : p_r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨ε, ⟨hε_pos, hε_lt_one⟩, p_r, ⟨hp_r_pos, hp_r_lt_one⟩, fun x hxU ↦ ?_⟩
  have hmem := hcover (subset_closure hxU)
  rw [Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨i, hit, hxi⟩
  calc
    p_r ≤ q_min := min_le_right _ _
    _ ≤ q i := Finset.inf'_le q hit
    _ ≤ (unitDiskUniformMeasure U).real {y | ‖x - y‖ ∈ Set.Icc (ε * r) r} := hball_bound i x hxi

/-! ### Binomial tail and asymptotic decay bounds -/

/-- Monotonicity of the binomial probability kernel `(1 - p)^(M - k) * p^k` beyond the mode:
if `k ≤ M`, `(k : ℝ) ≤ (M : ℝ) * p_r`, `0 ≤ p_r`, and `p ∈ [p_r, 1]`, then
`(1 - p) ^ (M - k) * p ^ k ≤ (1 - p_r) ^ (M - k) * p_r ^ k`. -/
theorem one_sub_pow_mul_pow_le_of_le_mul {M k : ℕ} {p_r p : ℝ} (hkM : k ≤ M)
    (hk_mode : (k : ℝ) ≤ (M : ℝ) * p_r) (hp_r : 0 ≤ p_r) (hp : p ∈ Set.Icc p_r 1) :
    (1 - p) ^ (M - k) * p ^ k ≤ (1 - p_r) ^ (M - k) * p_r ^ k := by
  let f : ℝ → ℝ := fun x ↦ (1 - x) ^ (M - k) * x ^ k
  let f' : ℝ → ℝ := fun x ↦
    -((M - k : ℕ) : ℝ) * (1 - x) ^ (M - k - 1) * x ^ k +
      (1 - x) ^ (M - k) * ((k : ℝ) * x ^ (k - 1))
  have hderiv : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      have h0 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      rw [zero_sub] at h0
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (M - k))
        (-((M - k : ℕ) : ℝ) * (1 - x) ^ (M - k - 1)) x := by
      have hp := HasDerivAt.pow hsub (M - k)
      rw [mul_neg, mul_one, ← neg_mul] at hp
      exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * x ^ (k - 1)) x := by
      have hp := HasDerivAt.pow (hasDerivAt_id' x) k
      rw [mul_one] at hp
      exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hm := h1.mul h2
    have hfeq : f' x = -((M - k : ℕ) : ℝ) * (1 - x) ^ (M - k - 1) * x ^ k +
        (1 - x) ^ (M - k) * ((k : ℝ) * x ^ (k - 1)) := rfl
    rw [hfeq]
    exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcont : ContinuousOn f (Set.Icc p_r 1) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt).continuousOn
  have hanti : AntitoneOn f (Set.Icc p_r 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc p_r 1) hcont
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rcases hx with ⟨hx_gt, hx_lt⟩
    have hx_pos : 0 < x := hp_r.trans_lt hx_gt
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt
    rcases eq_or_lt_of_le hkM with rfl | hk_lt_M
    · rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk_pos
      · subst h0
        simp [f']
      · exfalso
        have hk_pos_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        nlinarith
    · rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk_pos
      · subst h0
        have hM_pos : (0 : ℝ) ≤ ((M : ℕ) : ℝ) := Nat.cast_nonneg M
        have hpow_nn : 0 ≤ (1 - x) ^ (M - 1) := pow_nonneg h1x_pos.le _
        have hf'_eq : f' x = -((M : ℝ) * (1 - x) ^ (M - 1)) := by
          simp [f', neg_mul]
        rw [hf'_eq]
        linarith [mul_nonneg hM_pos hpow_nn]
      · have hsub1 : M - k - 1 + 1 = M - k := Nat.sub_add_cancel (Nat.sub_pos_of_lt hk_lt_M)
        have hsub2 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
        have hf'_eq : f' x = (1 - x) ^ (M - k - 1) * x ^ (k - 1) * ((k : ℝ) - (M : ℝ) * x) := by
          have hpow1 : (1 - x) ^ (M - k) = (1 - x) ^ (M - k - 1) * (1 - x) := by
            rw [← pow_succ, hsub1]
          have hpow2 : x ^ k = x ^ (k - 1) * x := by
            rw [← pow_succ, hsub2]
          have hcast : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hkM
          simp only [f', hpow1, hpow2, hcast]
          ring
        rw [hf'_eq]
        have hfac_nn : 0 ≤ (1 - x) ^ (M - k - 1) * x ^ (k - 1) :=
          mul_nonneg (pow_nonneg h1x_pos.le _) (pow_nonneg hx_pos.le _)
        have hlin_np : (k : ℝ) - (M : ℝ) * x ≤ 0 := by
          have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          have hMx : (M : ℝ) * p_r ≤ (M : ℝ) * x := mul_le_mul_of_nonneg_left hx_gt.le hM_nn
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hfac_nn hlin_np
  exact hanti ⟨le_rfl, hp.1.trans hp.2⟩ hp hp.1

/-- For `1 ≤ n`, `k < Nat.sqrt n`, `((Nat.sqrt n : ℝ) - 1) ≤ (n - 1 : ℝ) * p_r`, `0 ≤ p_r`, and
`p ∈ [p_r, 1]`, the binomial term `(1 - p) ^ (n - 1 - k) * p ^ k` is bounded above by its value at
`p_r`. -/
theorem one_sub_pow_mul_pow_le {n k : ℕ} {p_r p : ℝ} (hn : 1 ≤ n) (hk : k < Nat.sqrt n)
    (hmode : (Nat.sqrt n : ℝ) - 1 ≤ ((n - 1 : ℕ) : ℝ) * p_r) (hp_r : 0 ≤ p_r)
    (hp : p ∈ Set.Icc p_r 1) :
    (1 - p) ^ (n - 1 - k) * p ^ k ≤ (1 - p_r) ^ (n - 1 - k) * p_r ^ k := by
  have hv_le_n : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  have hk_le : k ≤ n - 1 := by omega
  have hk_le_v : (k : ℝ) ≤ (Nat.sqrt n : ℝ) - 1 := by
    have hk1 : k + 1 ≤ Nat.sqrt n := hk
    have hk1' : (k : ℝ) + 1 ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hk1
    linarith
  exact one_sub_pow_mul_pow_le_of_le_mul hk_le (hk_le_v.trans hmode) hp_r hp

/-- Deterministic upper bound on the lower binomial tail up to `Nat.sqrt n - 1` when `4 ≤ n` and
`p_r ∈ (0, 1)`. -/
theorem sum_choose_mul_one_sub_pow_mul_pow_lt {n : ℕ} (hn : 4 ≤ n) {p_r : ℝ}
    (hp_r : p_r ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ k ∈ Finset.range (Nat.sqrt n),
        (Nat.choose (n - 1) k : ℝ) * (1 - p_r) ^ (n - 1 - k) * p_r ^ k <
      (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
        (1 - p_r) ^ (n - Nat.sqrt n) := by
  set v : ℕ := Nat.sqrt n
  have hv_ge_two : 2 ≤ v := by
    rw [← Nat.sqrt_eq 2]
    exact Nat.sqrt_le_sqrt hn
  have hv_sq : v * v ≤ n := Nat.sqrt_le n
  have hv_half : v - 1 ≤ (n - 1) / 2 := by
    rcases eq_or_lt_of_le hv_ge_two with hv2 | hv3
    · omega
    · have h3v : 3 * v ≤ v * v := Nat.mul_le_mul_right v hv3
      omega
  have h1p_pos : 0 < 1 - p_r := sub_pos.mpr hp_r.2
  have h1p_lt_one : 1 - p_r < 1 := sub_lt_self 1 hp_r.1
  have hsub_eq : n - 1 - (v - 1) = n - v := by omega
  have hchoose_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ (n - 1) / 2 →
      Nat.choose (n - 1) a ≤ Nat.choose (n - 1) b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0
      exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)).trans
          (Nat.choose_le_succ_of_lt_half_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self b) hb))
  have hterm_le : ∀ k ∈ Finset.range v,
      (Nat.choose (n - 1) k : ℝ) * (1 - p_r) ^ (n - 1 - k) * p_r ^ k ≤
        (Nat.choose (n - 1) (v - 1) : ℝ) * (1 - p_r) ^ (n - v) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le_v1 : k ≤ v - 1 := by omega
    have hchoose_le : Nat.choose (n - 1) k ≤ Nat.choose (n - 1) (v - 1) :=
      hchoose_mono hk_le_v1 hv_half
    have hpow_p : p_r ^ k ≤ 1 := pow_le_one₀ hp_r.1.le hp_r.2.le
    have hpow_1p : (1 - p_r) ^ (n - 1 - k) ≤ (1 - p_r) ^ (n - v) :=
      pow_le_pow_of_le_one h1p_pos.le h1p_lt_one.le (by omega)
    calc
      (Nat.choose (n - 1) k : ℝ) * (1 - p_r) ^ (n - 1 - k) * p_r ^ k
          ≤ (Nat.choose (n - 1) k : ℝ) * (1 - p_r) ^ (n - 1 - k) * 1 := by
            gcongr
      _ = (Nat.choose (n - 1) k : ℝ) * (1 - p_r) ^ (n - 1 - k) := mul_one _
      _ ≤ (Nat.choose (n - 1) (v - 1) : ℝ) * (1 - p_r) ^ (n - v) := by
            gcongr
  have hstrict_zero : ∃ k ∈ Finset.range v,
      (Nat.choose (n - 1) k : ℝ) * (1 - p_r) ^ (n - 1 - k) * p_r ^ k <
        (Nat.choose (n - 1) (v - 1) : ℝ) * (1 - p_r) ^ (n - v) := by
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
    have hpow_lt : (1 - p_r) ^ (n - 1) < (1 - p_r) ^ (n - v) :=
      pow_lt_pow_right_of_lt_one₀ h1p_pos h1p_lt_one (by omega)
    have hchoose_ge_one : (1 : ℝ) ≤ (Nat.choose (n - 1) (v - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : v - 1 ≤ n - 1)
    calc
      (1 - p_r) ^ (n - 1) < 1 * (1 - p_r) ^ (n - v) := by simpa using hpow_lt
      _ ≤ (Nat.choose (n - 1) (v - 1) : ℝ) * (1 - p_r) ^ (n - v) := by gcongr
  have hsum_lt : ∑ k ∈ Finset.range v,
      (Nat.choose (n - 1) k : ℝ) * (1 - p_r) ^ (n - 1 - k) * p_r ^ k <
      ∑ _k ∈ Finset.range v, (Nat.choose (n - 1) (v - 1) : ℝ) * (1 - p_r) ^ (n - v) :=
    Finset.sum_lt_sum hterm_le hstrict_zero
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] using hsum_lt

/-- As `n → ∞`, the error bound
`n * Nat.sqrt n * Nat.choose (n - 1) (Nat.sqrt n - 1) * (1 - p_r) ^ (n - Nat.sqrt n)` converges
to `0` for every `p_r ∈ (0, 1]`. -/
theorem tendsto_unitDisk_error_bound_zero {p_r : ℝ} (hp_r : p_r ∈ Set.Ioc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
          (1 - p_r) ^ (n - Nat.sqrt n))
      Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hp_r.2 with rfl | hp_lt_one
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hv_lt_n : Nat.sqrt n < n := by
      have hv_sq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      rcases le_or_gt (Nat.sqrt n) 1 with hv1 | hv2
      · omega
      · have h2 : 2 * Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_right _ hv2
        omega
    have hsub_ne : n - Nat.sqrt n ≠ 0 := Nat.sub_ne_zero_of_lt hv_lt_n
    simp [sub_self, zero_pow hsub_ne]
  · have h1p_pos : 0 < 1 - p_r := sub_pos.mpr hp_lt_one
    have hlog_lt : Real.log (1 - p_r) < 0 := Real.log_neg h1p_pos (sub_lt_self 1 hp_r.1)
    set c : ℝ := -Real.log (1 - p_r) / 2
    have hc_pos : 0 < c := by
      have : 0 < -Real.log (1 - p_r) := neg_pos.mpr hlog_lt
      positivity
    have hlog_littleO :
        Filter.Tendsto (fun x : ℝ ↦ Real.log x / (x ^ (1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hlog_nat :
        Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((n : ℝ) ^ (1 / 2 : ℝ)))
          Filter.atTop (nhds 0) :=
      hlog_littleO.comp tendsto_natCast_atTop_atTop
    have hev_log : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log (n : ℝ) / ((n : ℝ) ^ (1 / 2 : ℝ)) < c / 2 :=
      hlog_nat.eventually (gt_mem_nhds (by positivity))
    have hexp_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ) * Real.exp (-(c / 2) * (n : ℝ))))
          Filter.atTop (nhds 0) := by
      have hcomp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (c / 2) (by positivity)).comp
        tendsto_natCast_atTop_atTop
      exact hcomp.congr fun n ↦ by simp [Function.comp_apply, neg_mul]
    refine squeeze_zero' ?_ ?_ hexp_tendsto
    · filter_upwards with n
      have h1p_nn : 0 ≤ 1 - p_r := h1p_pos.le
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 4, hev_log] with n hn4 hlog_n
      set v : ℕ := Nat.sqrt n
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hv_le_sqrt : (v : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg v) (Nat.cast_nonneg n), sq]
        exact_mod_cast Nat.sqrt_le n
      have hv_ge_two : 2 ≤ v := by
        rw [← Nat.sqrt_eq 2]
        exact Nat.sqrt_le_sqrt hn4
      have hv_le_half : (v : ℝ) ≤ (n : ℝ) / 2 := by
        have hv2 : 2 * v ≤ n := by
          have hmul : 2 * v ≤ v * v := Nat.mul_le_mul_right v hv_ge_two
          exact hmul.trans (Nat.sqrt_le n)
        have hv2R : (2 : ℝ) * (v : ℝ) ≤ (n : ℝ) := by exact_mod_cast hv2
        linarith
      have hsub_ge_half : (n : ℝ) / 2 ≤ ((n - v : ℕ) : ℝ) := by
        have hv_le_n : v ≤ n := Nat.sqrt_le_self n
        rw [Nat.cast_sub hv_le_n]
        linarith
      have hchoose_le : (Nat.choose (n - 1) (v - 1) : ℝ) ≤ (n : ℝ) ^ (v - 1) := by
        have hc1 : Nat.choose (n - 1) (v - 1) ≤ (n - 1) ^ (v - 1) := Nat.choose_le_pow _ _
        have hc2 : (n - 1) ^ (v - 1) ≤ n ^ (v - 1) := Nat.pow_le_pow_left (Nat.sub_le n 1) _
        exact_mod_cast hc1.trans hc2
      have hpow_n_le : (n : ℝ) ^ (v - 1) ≤ Real.exp ((v : ℝ) * Real.log (n : ℝ)) := by
        have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge_one
        calc
          (n : ℝ) ^ (v - 1) = Real.exp (((v - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
          _ ≤ Real.exp ((v : ℝ) * Real.log (n : ℝ)) := by
            apply Real.exp_le_exp.mpr
            refine mul_le_mul_of_nonneg_right ?_ hlog_nn
            exact_mod_cast Nat.sub_le v 1
      have hpow_1p_le : (1 - p_r) ^ (n - v) ≤ Real.exp (-c * (n : ℝ)) := by
        calc
          (1 - p_r) ^ (n - v)
              = Real.exp (((n - v : ℕ) : ℝ) * Real.log (1 - p_r)) := by
                rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1p_pos, mul_comm]
          _ ≤ Real.exp (((n : ℝ) / 2) * Real.log (1 - p_r)) := by
                apply Real.exp_le_exp.mpr
                exact mul_le_mul_of_nonpos_right hsub_ge_half hlog_lt.le
          _ = Real.exp (-c * (n : ℝ)) := by
                congr 1
                simp [c]
                ring
      have hv_log_le : (v : ℝ) * Real.log (n : ℝ) ≤ (c / 2) * (n : ℝ) := by
        have hsqrt_eq : (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (n : ℝ) :=
          (Real.sqrt_eq_rpow (n : ℝ)).symm
        rw [hsqrt_eq] at hlog_n
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hlog_lt' : Real.log (n : ℝ) < (c / 2) * Real.sqrt (n : ℝ) :=
          (div_lt_iff₀ hsqrt_pos).mp hlog_n
        have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge_one
        calc
          (v : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hv_le_sqrt hlog_nn
          _ ≤ Real.sqrt (n : ℝ) * ((c / 2) * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_lt'.le hsqrt_pos.le
          _ = (c / 2) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ = (c / 2) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      have hnv_le : (n : ℝ) * (v : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
        have hv_le_n : (v : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le_self n
        calc
          (n : ℝ) * (v : ℝ) ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hv_le_n hn_pos.le
          _ = (n : ℝ) ^ (2 : ℕ) := (sq (n : ℝ)).symm
          _ = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (n : ℝ) 2).symm
      calc
        (n : ℝ) * (v : ℝ) * (Nat.choose (n - 1) (v - 1) : ℝ) * (1 - p_r) ^ (n - v)
            ≤ (n : ℝ) ^ (2 : ℝ) * Real.exp ((v : ℝ) * Real.log (n : ℝ)) *
                Real.exp (-c * (n : ℝ)) := by
              have hexp1 : (Nat.choose (n - 1) (v - 1) : ℝ) ≤
                  Real.exp ((v : ℝ) * Real.log (n : ℝ)) := hchoose_le.trans hpow_n_le
              gcongr
        _ = (n : ℝ) ^ (2 : ℝ) * Real.exp ((v : ℝ) * Real.log (n : ℝ) + -c * (n : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]
        _ ≤ (n : ℝ) ^ (2 : ℝ) * Real.exp (-(c / 2) * (n : ℝ)) := by
              gcongr
              linarith

/-! ### High-probability non-convexity of unit-disk SNL loss -/

private noncomputable def annulusNeighbors {d n : ℕ} (ε r : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ j ≠ i ∧ ‖s i - s j‖ ∈ Set.Icc (ε * r) r)
    (Classical.decPred _) Finset.univ

private theorem mem_annulusNeighbors_iff {d n : ℕ} (ε r : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    j ∈ annulusNeighbors ε r s i ↔ j ≠ i ∧ ‖s i - s j‖ ∈ Set.Icc (ε * r) r := by
  simp [annulusNeighbors]

private def annulusEvent {d n : ℕ} (ε r : ℝ) (i : Fin n) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {s | Nat.sqrt n ≤ (annulusNeighbors ε r s i).card}

private theorem measurableSet_annulusPair {d n : ℕ} (ε r : ℝ) (i j : Fin n) :
    MeasurableSet {s : Fin n → EuclideanSpace ℝ (Fin d) | ‖s i - s j‖ ∈ Set.Icc (ε * r) r} := by
  have hcont : Continuous (fun s : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖s i - s j‖) :=
    ((continuous_apply i).sub (continuous_apply j)).norm
  exact isClosed_Icc.measurableSet.preimage hcont.measurable

private theorem measurableSet_annulusExact {d n : ℕ} (ε r : ℝ) (i : Fin n)
    (T : Finset {j : Fin n // j ≠ i}) :
    MeasurableSet
      {s : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ j : {j : Fin n // j ≠ i},
          j ∈ T ↔ ‖s i - s j.1‖ ∈ Set.Icc (ε * r) r} := by
  classical
  have heq : {s : Fin n → EuclideanSpace ℝ (Fin d) |
      ∀ j : {j : Fin n // j ≠ i}, j ∈ T ↔ ‖s i - s j.1‖ ∈ Set.Icc (ε * r) r} =
      ⋂ j : {j : Fin n // j ≠ i},
        if j ∈ T then {s | ‖s i - s j.1‖ ∈ Set.Icc (ε * r) r}
        else {s | ‖s i - s j.1‖ ∈ Set.Icc (ε * r) r}ᶜ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j ∈ T <;> simp [hj]
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases hj : j ∈ T
  · simp only [hj, ↓reduceIte]
    exact measurableSet_annulusPair ε r i j.1
  · simp only [hj, ↓reduceIte]
    exact (measurableSet_annulusPair ε r i j.1).compl

private theorem annulusEvent_compl_eq_biUnion {d n : ℕ} (ε r : ℝ) (i : Fin n) :
    (annulusEvent (d := d) ε r i)ᶜ =
      ⋃ k ∈ Finset.range (Nat.sqrt n),
        ⋃ T ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}).powersetCard k,
          {s : Fin n → EuclideanSpace ℝ (Fin d) |
            ∀ j : {j : Fin n // j ≠ i}, j ∈ T ↔ ‖s i - s j.1‖ ∈ Set.Icc (ε * r) r} := by
  classical
  ext s
  simp only [annulusEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion,
    Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · intro hlt
    let T : Finset {j : Fin n // j ≠ i} :=
      Finset.univ.filter fun j ↦ ‖s i - s j.1‖ ∈ Set.Icc (ε * r) r
    have hcard_eq : T.card = (annulusNeighbors ε r s i).card := by
      refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
      · intro j hj
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact (mem_annulusNeighbors_iff ε r s i j.1).mpr ⟨j.2, hj⟩
      · intro j₁ _ j₂ _ h
        exact Subtype.ext h
      · intro j hj
        rw [mem_annulusNeighbors_iff] at hj
        exact ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
    refine ⟨T.card, hcard_eq ▸ hlt, T, rfl, fun j ↦ ?_⟩
    simp [T]
  · rintro ⟨k, hk, T, rfl, hT⟩
    have hcard_eq : T.card = (annulusNeighbors ε r s i).card := by
      refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
      · intro j hj
        exact (mem_annulusNeighbors_iff ε r s i j.1).mpr ⟨j.2, (hT j).mp hj⟩
      · intro j₁ _ j₂ _ h
        exact Subtype.ext h
      · intro j hj
        rw [mem_annulusNeighbors_iff] at hj
        exact ⟨⟨j, hj.1⟩, (hT ⟨j, hj.1⟩).mpr hj.2, rfl⟩
    exact hcard_eq ▸ hk

private theorem measurableSet_annulusEvent_compl {d n : ℕ} (ε r : ℝ) (i : Fin n) :
    MeasurableSet (annulusEvent (d := d) ε r i)ᶜ := by
  rw [annulusEvent_compl_eq_biUnion]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
  exact Finset.measurableSet_biUnion _ fun T _ ↦ measurableSet_annulusExact ε r i T

private theorem prob_annulusExact_le {d n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {ε r p_r : ℝ} (hp_r : p_r ∈ Set.Ioo (0 : ℝ) 1)
    (hann : ∀ x ∈ U, p_r ≤ (unitDiskUniformMeasure U).real {y | ‖x - y‖ ∈ Set.Icc (ε * r) r})
    (hmode : (Nat.sqrt n : ℝ) - 1 ≤ ((n - 1 : ℕ) : ℝ) * p_r)
    (i : Fin n) {k : ℕ} (hk : k < Nat.sqrt n)
    (T : Finset {j : Fin n // j ≠ i}) (hT : T.card = k) :
    (unitDiskSensorMeasure U n).real
        {s | ∀ j : {j : Fin n // j ≠ i}, j ∈ T ↔ ‖s i - s j.1‖ ∈ Set.Icc (ε * r) r} ≤
      (1 - p_r) ^ (n - 1 - k) * p_r ^ k := by
  classical
  set μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) := unitDiskUniformMeasure U
  have hprob_μ : MeasureTheory.IsProbabilityMeasure μ :=
    isProbabilityMeasure_unitDiskUniformMeasure hU_ne hU_open hU_bdd
  have hprob_pi : MeasureTheory.IsProbabilityMeasure (unitDiskSensorMeasure U n) :=
    isProbabilityMeasure_unitDiskSensorMeasure hU_ne hU_open hU_bdd n
  let p : Fin n → Prop := fun j ↦ j = i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) p
  have hmp_raw := MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ μ) p
  have hpi_eq : unitDiskSensorMeasure U n = MeasureTheory.Measure.pi (fun _ : Fin n ↦ μ) :=
    unitDiskSensorMeasure_def U n
  set E : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {s | ∀ j : {j : Fin n // j ≠ i}, j ∈ T ↔ ‖s i - s j.1‖ ∈ Set.Icc (ε * r) r}
  have hEm : MeasurableSet E := measurableSet_annulusExact ε r i T
  set E' : Set (((j : Subtype p) → EuclideanSpace ℝ (Fin d)) ×
      ((j : {j : Fin n // ¬ p j}) → EuclideanSpace ℝ (Fin d))) := e.symm ⁻¹' E
  have hE'm : MeasurableSet E' := e.symm.measurable hEm
  let μ₁ : MeasureTheory.Measure ((j : Subtype p) → EuclideanSpace ℝ (Fin d)) :=
    @MeasureTheory.Measure.pi (Subtype p) _ (Subtype.fintype p) _ fun _ ↦ μ
  have hprob_μ₁ : MeasureTheory.IsProbabilityMeasure μ₁ :=
    @MeasureTheory.Measure.pi.instIsProbabilityMeasure (Subtype p) _ (Subtype.fintype p) _ _ _
  rw [MeasureTheory.measureReal_def, hpi_eq]
  have hmeas_eq : (MeasureTheory.Measure.pi fun _ : Fin n ↦ μ) E =
      (μ₁.prod (MeasureTheory.Measure.pi fun _ : {j : Fin n // ¬ p j} ↦ μ)) E' := by
    rw [← hmp_raw.measure_preimage hE'm.nullMeasurableSet]
    congr 1
    ext s
    simp [E', e]
  rw [hmeas_eq, MeasureTheory.Measure.prod_apply hE'm]
  set c : ℝ := (1 - p_r) ^ (n - 1 - k) * p_r ^ k
  have hc_nn : 0 ≤ c := by
    have h1p : 0 ≤ 1 - p_r := (sub_pos.mpr hp_r.2).le
    have hp0 : 0 ≤ p_r := hp_r.1.le
    positivity
  have hae_U : ∀ᵐ f : (j : Subtype p) → EuclideanSpace ℝ (Fin d) ∂μ₁, f ⟨i, rfl⟩ ∈ U := by
    have hmp_eval : MeasureTheory.MeasurePreserving
        (Function.eval (⟨i, rfl⟩ : Subtype p)) μ₁ μ :=
      @MeasureTheory.measurePreserving_eval (Subtype p) _ (Subtype.fintype p) _
        (fun _ ↦ μ) _ ⟨i, rfl⟩
    have hU_ae : ∀ᵐ x ∂μ, x ∈ U := by
      rw [show μ = ProbabilityTheory.cond MeasureTheory.volume U from unitDiskUniformMeasure_def U]
      exact ProbabilityTheory.ae_cond_mem hU_open.measurableSet
    exact hmp_eval.quasiMeasurePreserving.ae hU_ae
  have hslice_le : ∀ᵐ f : (j : Subtype p) → EuclideanSpace ℝ (Fin d) ∂μ₁,
      (MeasureTheory.Measure.pi fun _ : {j : Fin n // ¬ p j} ↦ μ) (Prod.mk f ⁻¹' E') ≤
        ENNReal.ofReal c := by
    filter_upwards [hae_U] with f hfU
    set x : EuclideanSpace ℝ (Fin d) := f ⟨i, rfl⟩
    set Sx : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖x - y‖ ∈ Set.Icc (ε * r) r}
    have hSx_m : MeasurableSet Sx :=
      isClosed_Icc.measurableSet.preimage ((continuous_const.sub continuous_id).norm.measurable)
    have hpre_eq : Prod.mk f ⁻¹' E' =
        Set.univ.pi fun j : {j : Fin n // ¬ p j} ↦ if ⟨j.1, j.2⟩ ∈ T then Sx else Sxᶜ := by
      ext g
      simp only [E', E, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
      have hei : e.symm (f, g) i = x := by
        change (Equiv.piEquivPiSubtypeProd p fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)).symm
          (f, g) i = x
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, p, x]
      refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
      · have hj := h ⟨j.1, j.2⟩
        have hej : e.symm (f, g) j.1 = g j := by
          change (if hpj : p j.1 then f ⟨j.1, hpj⟩ else g ⟨j.1, hpj⟩) = g j
          exact dite_eq_right j.2
        rw [hei, hej] at hj
        by_cases hmem : (⟨j.1, j.2⟩ : {j : Fin n // j ≠ i}) ∈ T
        · simp only [hmem, ↓reduceIte, Sx, Set.mem_ofPred_eq]
          exact hj.mp hmem
        · simp only [hmem, ↓reduceIte, Sx, Set.mem_compl_iff, Set.mem_ofPred_eq]
          exact fun hxs ↦ hmem (hj.mpr hxs)
      · have hj := h ⟨j.1, j.2⟩
        have hej : e.symm (f, g) j.1 = g ⟨j.1, j.2⟩ := by
          change (if hpj : p j.1 then f ⟨j.1, hpj⟩ else g ⟨j.1, hpj⟩) = g ⟨j.1, j.2⟩
          exact dite_eq_right j.2
        rw [hei, hej]
        by_cases hmem : j ∈ T
        · simp only [hmem, ↓reduceIte, Sx, Set.mem_ofPred_eq] at hj
          exact ⟨fun _ ↦ hj, fun _ ↦ hmem⟩
        · simp only [hmem, ↓reduceIte, Sx, Set.mem_compl_iff, Set.mem_ofPred_eq] at hj
          exact ⟨fun ht ↦ False.elim (hmem ht), fun hxs ↦ False.elim (hj hxs)⟩
    rw [hpre_eq, MeasureTheory.Measure.pi_pi]
    have hprod_eq : (∏ j : {j : Fin n // ¬ p j}, μ (if ⟨j.1, j.2⟩ ∈ T then Sx else Sxᶜ)) =
        μ Sx ^ k * μ Sxᶜ ^ (n - 1 - k) := by
      have hsame : (∏ j : {j : Fin n // ¬ p j}, μ (if ⟨j.1, j.2⟩ ∈ T then Sx else Sxᶜ)) =
          ∏ j : {j : Fin n // j ≠ i}, (if j ∈ T then μ Sx else μ Sxᶜ) :=
        Fintype.prod_equiv (Equiv.refl {j : Fin n // j ≠ i}) _ _ fun j ↦ by
          change μ (if j ∈ T then Sx else Sxᶜ) = if j ∈ T then μ Sx else μ Sxᶜ
          split_ifs <;> rfl
      rw [hsame]
      change (∏ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}),
          (if j ∈ T then μ Sx else μ Sxᶜ)) = _
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sdiff_eq_filter, Finset.prod_const, Finset.prod_const, hT]
      have hcard_univ : (Finset.univ : Finset {j : Fin n // j ≠ i}).card = n - 1 := by
        simp [Fintype.card_subtype_compl]
      have hcard_sdiff : (Finset.univ \ T).card = n - 1 - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), hcard_univ, hT]
      rw [hcard_sdiff]
    rw [hprod_eq]
    set qx : ℝ := μ.real Sx
    have hqx_ge : p_r ≤ qx := hann x hfU
    have hqx_le : qx ≤ 1 := by
      calc
        qx ≤ μ.real Set.univ := MeasureTheory.measureReal_mono (Set.subset_univ Sx)
        _ = 1 := MeasureTheory.probReal_univ
    have hcompl_real : μ.real Sxᶜ = 1 - qx := MeasureTheory.probReal_compl_eq_one_sub hSx_m
    have hμSx : μ Sx = ENNReal.ofReal qx := (MeasureTheory.ofReal_measureReal).symm
    have hμSxc : μ Sxᶜ = ENNReal.ofReal (1 - qx) := by
      rw [← hcompl_real, MeasureTheory.ofReal_measureReal]
    have h1qx_nn : 0 ≤ 1 - qx := sub_nonneg.mpr hqx_le
    have hqx_nn : 0 ≤ qx := hp_r.1.le.trans hqx_ge
    rw [hμSx, hμSxc, ← ENNReal.ofReal_pow hqx_nn, ← ENNReal.ofReal_pow h1qx_nn,
      ← ENNReal.ofReal_mul (pow_nonneg hqx_nn k), mul_comm (qx ^ k)]
    exact ENNReal.ofReal_le_ofReal
      (one_sub_pow_mul_pow_le hn hk hmode hp_r.1.le ⟨hqx_ge, hqx_le⟩)
  have hlint_le :
      ∫⁻ f, (MeasureTheory.Measure.pi fun _ : {j : Fin n // ¬ p j} ↦ μ) (Prod.mk f ⁻¹' E')
        ∂μ₁ ≤ ENNReal.ofReal c := by
    calc
      ∫⁻ f, (MeasureTheory.Measure.pi fun _ : {j : Fin n // ¬ p j} ↦ μ) (Prod.mk f ⁻¹' E') ∂μ₁
          ≤ ∫⁻ _f, ENNReal.ofReal c ∂μ₁ := MeasureTheory.lintegral_mono_ae hslice_le
      _ = ENNReal.ofReal c := by simp
  exact ENNReal.toReal_le_of_le_ofReal hc_nn hlint_le

private theorem prob_annulusEvent_compl_lt {d n : ℕ} (hn : 4 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {ε r p_r : ℝ} (hp_r : p_r ∈ Set.Ioo (0 : ℝ) 1)
    (hann : ∀ x ∈ U, p_r ≤ (unitDiskUniformMeasure U).real {y | ‖x - y‖ ∈ Set.Icc (ε * r) r})
    (hmode : (Nat.sqrt n : ℝ) - 1 ≤ ((n - 1 : ℕ) : ℝ) * p_r) (i : Fin n) :
    (unitDiskSensorMeasure U n).real (annulusEvent ε r i)ᶜ <
      (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
        (1 - p_r) ^ (n - Nat.sqrt n) := by
  classical
  have hprob_pi : MeasureTheory.IsProbabilityMeasure (unitDiskSensorMeasure U n) :=
    isProbabilityMeasure_unitDiskSensorMeasure hU_ne hU_open hU_bdd n
  have hcard_univ : (Finset.univ : Finset {j : Fin n // j ≠ i}).card = n - 1 := by
    simp [Fintype.card_subtype_compl]
  calc
    (unitDiskSensorMeasure U n).real (annulusEvent ε r i)ᶜ
        ≤ ∑ k ∈ Finset.range (Nat.sqrt n),
            (unitDiskSensorMeasure U n).real
              (⋃ T ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}).powersetCard k,
                {s | ∀ j : {j : Fin n // j ≠ i}, j ∈ T ↔ ‖s i - s j.1‖ ∈ Set.Icc (ε * r) r}) := by
          rw [annulusEvent_compl_eq_biUnion]
          exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (Nat.sqrt n),
          ∑ T ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}).powersetCard k,
            (unitDiskSensorMeasure U n).real
              {s | ∀ j : {j : Fin n // j ≠ i}, j ∈ T ↔ ‖s i - s j.1‖ ∈ Set.Icc (ε * r) r} := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (Nat.sqrt n),
          ∑ _T ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}).powersetCard k,
            (1 - p_r) ^ (n - 1 - k) * p_r ^ k := by
          refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun T hT ↦ ?_
          exact prob_annulusExact_le (by omega) hU_ne hU_open hU_bdd hp_r hann hmode i
            (Finset.mem_range.mp hk) T (Finset.mem_powersetCard.mp hT).2
    _ = ∑ k ∈ Finset.range (Nat.sqrt n),
          (Nat.choose (n - 1) k : ℝ) * (1 - p_r) ^ (n - 1 - k) * p_r ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_const, Finset.card_powersetCard, hcard_univ, nsmul_eq_mul, mul_assoc]
    _ < (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
          (1 - p_r) ^ (n - Nat.sqrt n) :=
          sum_choose_mul_one_sub_pow_mul_pow_lt hn hp_r

private theorem two_mul_sum_sensorDist_ge_of_annulusEvents {n m d : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d))
    {ε r b c : ℝ} (hε : 0 < ε) (hr : 0 < r) (hb : 0 < b) (hc : 0 < c)
    (hA : ∀ i : Fin n, s ∈ annulusEvent ε r i) :
    (n : ℝ) * (Nat.sqrt n : ℝ) * (ε * r) ^ (b * c) ≤
      2 * ∑ e ∈ sensorEdges (unitDiskGraph r a s),
        (unitDiskFramework r a s).toSnlProblem.sensorDist e ^ (b * c) := by
  classical
  have hbc : 0 < b * c := mul_pos hb hc
  have hεr_pos : 0 < ε * r := mul_pos hε hr
  set S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 ≠ p.1 ∧ ‖s p.1 - s p.2‖ ∈ Set.Icc (ε * r) r
  have hcard_S : n * Nat.sqrt n ≤ S.card := by
    have hbij : S.card = ∑ i : Fin n, (annulusNeighbors ε r s i).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [mem_annulusNeighbors_iff]
        rcases hp with ⟨⟨hne, hann_p⟩, rfl⟩
        exact ⟨hne, hann_p⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro j hj
        rw [mem_annulusNeighbors_iff] at hj
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩,
          rfl⟩
    rw [hbij]
    calc
      n * Nat.sqrt n = ∑ _i : Fin n, Nat.sqrt n := by simp
      _ ≤ ∑ i : Fin n, (annulusNeighbors ε r s i).card :=
        Finset.sum_le_sum fun i _ ↦ hA i
  have hmaps : (S : Set (Fin n × Fin n)).MapsTo (fun p ↦ s(p.1, p.2))
      (sensorEdges (unitDiskGraph r a s)) := by
    intro p hp
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_coe, mem_sensorEdges_unitDiskGraph]
    exact ⟨hp.1.symm, hp.2.2⟩
  have hfiber_le : ∀ e ∈ sensorEdges (unitDiskGraph r a s),
      (S.filter fun p ↦ s(p.1, p.2) = e).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      have hsub : (S.filter fun p ↦ s(p.1, p.2) = s(u, v)) ⊆ {(u, v), (v, u)} := by
        intro ⟨x, y⟩ hp
        simp only [Finset.mem_filter, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact hp.2
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsum_pair_le :
      (S.card : ℝ) * (ε * r) ^ (b * c) ≤
        2 * ∑ e ∈ sensorEdges (unitDiskGraph r a s),
          (unitDiskFramework r a s).toSnlProblem.sensorDist e ^ (b * c) := by
    have hsplit : (S.card : ℝ) * (ε * r) ^ (b * c) =
        ∑ e ∈ sensorEdges (unitDiskGraph r a s),
          ((S.filter fun p ↦ s(p.1, p.2) = e).card : ℝ) * (ε * r) ^ (b * c) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rcases Nat.eq_zero_or_pos (S.filter fun p ↦ s(p.1, p.2) = e).card with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]
      have hnn : 0 ≤ (unitDiskFramework r a s).toSnlProblem.sensorDist e :=
        (unitDiskFramework r a s).toSnlProblem.sensorDist_nonneg e he
      positivity
    · rcases Finset.card_pos.mp hpos with ⟨⟨x, y⟩, hxy⟩
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hxy
      have hdist_eq : (unitDiskFramework r a s).toSnlProblem.sensorDist e = ‖s x - s y‖ := by
        rw [← hxy.2, SnlFramework.toSnlProblem_sensorDist, unitDiskFramework_sensorPos, sym2Dist_mk]
      have hdist_ge : (ε * r) ^ (b * c) ≤
          (unitDiskFramework r a s).toSnlProblem.sensorDist e ^ (b * c) := by
        rw [hdist_eq]
        exact Real.rpow_le_rpow hεr_pos.le hxy.1.2.1 hbc.le
      have hcard2 : ((S.filter fun p ↦ s(p.1, p.2) = e).card : ℝ) ≤ 2 := by
        exact_mod_cast hfiber_le e he
      calc
        ((S.filter fun p ↦ s(p.1, p.2) = e).card : ℝ) * (ε * r) ^ (b * c)
            ≤ 2 * (ε * r) ^ (b * c) := by gcongr
        _ ≤ 2 * (unitDiskFramework r a s).toSnlProblem.sensorDist e ^ (b * c) := by gcongr
  have hn_cast : (n : ℝ) * (Nat.sqrt n : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_S
  calc
    (n : ℝ) * (Nat.sqrt n : ℝ) * (ε * r) ^ (b * c)
        ≤ (S.card : ℝ) * (ε * r) ^ (b * c) := by gcongr
    _ ≤ 2 * ∑ e ∈ sensorEdges (unitDiskGraph r a s),
          (unitDiskFramework r a s).toSnlProblem.sensorDist e ^ (b * c) := hsum_pair_le

private theorem sum_anchorLoss_le_of_norm_le {n m d : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d))
    {r b c B : ℝ} (hB : 0 ≤ B) (hb : 0 < b) (hc : 0 < c)
    (ha : ∀ i : Fin m, ‖a i‖ ≤ B) (hs : ∀ j : Fin n, ‖s j‖ ≤ B) :
    ∑ e ∈ anchorEdges (unitDiskGraph r a s),
      |‖(unitDiskFramework r a s).anchorPos e.1 + (unitDiskFramework r a s).sensorPos e.2‖ ^ b -
        (unitDiskFramework r a s).toSnlProblem.anchorDist e ^ b| ^ c ≤
      (m : ℝ) * (n : ℝ) * (2 * B) ^ (b * c) := by
  have h2B_nn : 0 ≤ 2 * B := by positivity
  have hterm_le : ∀ e ∈ anchorEdges (unitDiskGraph r a s),
      |‖(unitDiskFramework r a s).anchorPos e.1 + (unitDiskFramework r a s).sensorPos e.2‖ ^ b -
        (unitDiskFramework r a s).toSnlProblem.anchorDist e ^ b| ^ c ≤
        (2 * B) ^ (b * c) := by
    intro e _
    simp only [unitDiskFramework_anchorPos, unitDiskFramework_sensorPos,
      SnlFramework.toSnlProblem_anchorDist]
    have hsum_le : ‖a e.1 + s e.2‖ ≤ 2 * B := by
      calc
        ‖a e.1 + s e.2‖ ≤ ‖a e.1‖ + ‖s e.2‖ := norm_add_le _ _
        _ ≤ B + B := add_le_add (ha e.1) (hs e.2)
        _ = 2 * B := by ring
    have hdiff_le : ‖a e.1 - s e.2‖ ≤ 2 * B := by
      calc
        ‖a e.1 - s e.2‖ ≤ ‖a e.1‖ + ‖s e.2‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (ha e.1) (hs e.2)
        _ = 2 * B := by ring
    have hu : ‖a e.1 + s e.2‖ ^ b ≤ (2 * B) ^ b :=
      Real.rpow_le_rpow (norm_nonneg _) hsum_le hb.le
    have hv : ‖a e.1 - s e.2‖ ^ b ≤ (2 * B) ^ b :=
      Real.rpow_le_rpow (norm_nonneg _) hdiff_le hb.le
    have hu_nn : 0 ≤ ‖a e.1 + s e.2‖ ^ b := Real.rpow_nonneg (norm_nonneg _) b
    have hv_nn : 0 ≤ ‖a e.1 - s e.2‖ ^ b := Real.rpow_nonneg (norm_nonneg _) b
    have habs_le : |‖a e.1 + s e.2‖ ^ b - ‖a e.1 - s e.2‖ ^ b| ≤ (2 * B) ^ b :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |‖a e.1 + s e.2‖ ^ b - ‖a e.1 - s e.2‖ ^ b| ^ c
          ≤ ((2 * B) ^ b) ^ c := Real.rpow_le_rpow (abs_nonneg _) habs_le hc.le
      _ = (2 * B) ^ (b * c) := (Real.rpow_mul h2B_nn b c).symm
  calc
    ∑ e ∈ anchorEdges (unitDiskGraph r a s),
        |‖(unitDiskFramework r a s).anchorPos e.1 + (unitDiskFramework r a s).sensorPos e.2‖ ^ b -
          (unitDiskFramework r a s).toSnlProblem.anchorDist e ^ b| ^ c
        ≤ ∑ _e ∈ anchorEdges (unitDiskGraph r a s), (2 * B) ^ (b * c) :=
          Finset.sum_le_sum hterm_le
    _ = ((anchorEdges (unitDiskGraph r a s)).card : ℝ) * (2 * B) ^ (b * c) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m * n : ℕ) : ℝ) * (2 * B) ^ (b * c) := by
          have hcard : (anchorEdges (unitDiskGraph r a s)).card ≤ m * n := by
            calc
              (anchorEdges (unitDiskGraph r a s)).card
                  ≤ (Finset.univ : Finset (Fin m × Fin n)).card :=
                Finset.card_le_card (Finset.subset_univ _)
              _ = m * n := by simp
          have hcardR : ((anchorEdges (unitDiskGraph r a s)).card : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
            exact_mod_cast hcard
          gcongr
    _ = (m : ℝ) * (n : ℝ) * (2 * B) ^ (b * c) := by rw [Nat.cast_mul]

/-- For any connected, open, bounded region `U` in `EuclideanSpace ℝ (Fin d)` (`d > 0`) and
communication radius `r > 0`, there exists a constant probability `p_r > 0` depending solely on `U`
and `r` such that for any anchors `a`, positive exponents `b, c > 0`, and target probability
`p₀ < 1`, all sufficiently large sensor counts `n` make the `(b, c)` loss of `unitDiskProblem r a s`
non-convex with probability strictly exceeding
`1 - n * v * C(n - 1, v - 1) * (1 - p_r) ^ (n - v) > p₀` (`v = Nat.sqrt n`). -/
theorem exists_prob_not_convexOn_unitDiskProblem_gt {d : ℕ} (hd : 0 < d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_conn : IsConnected U) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {r : ℝ} (hr : 0 < r) :
    ∃ p_r > 0, ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) {b c : ℝ},
      0 < b → 0 < c → ∀ {p₀ : ℝ}, p₀ < 1 →
      ∃ N : ℕ, ∀ n > N,
        let v := Nat.sqrt n
        let bound := 1 - (n : ℝ) * (v : ℝ) * (Nat.choose (n - 1) (v - 1) : ℝ) *
          (1 - p_r) ^ (n - v)
        p₀ < bound ∧
          bound < (unitDiskSensorMeasure U n).real
            {s | ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} := by
  rcases exists_annulus_prob_lower_bound hd hU_conn hU_open hU_bdd hr with
    ⟨ε, ⟨hε_pos, hε_lt_one⟩, p_r, ⟨hp_r_pos, hp_r_lt_one⟩, hann⟩
  refine ⟨p_r, hp_r_pos, ?_⟩
  intro m a b c hb hc p₀ hp₀
  rcases hU_bdd.exists_pos_norm_le with ⟨BU, hBU_pos, hBU⟩
  rcases (Set.finite_range a).isBounded.exists_pos_norm_le with ⟨Ba, _hBa_pos, hBa⟩
  set B : ℝ := max BU Ba
  have hB_pos : 0 < B := lt_of_lt_of_le hBU_pos (le_max_left _ _)
  have ha_le : ∀ i : Fin m, ‖a i‖ ≤ B :=
    fun i ↦ (hBa (a i) (Set.mem_range_self i)).trans (le_max_right _ _)
  have hs_le : ∀ x ∈ U, ‖x‖ ≤ B :=
    fun x hx ↦ (hBU x hx).trans (le_max_left _ _)
  have hbc : 0 < b * c := mul_pos hb hc
  have hεr_bc_pos : 0 < (ε * r) ^ (b * c) := Real.rpow_pos_of_pos (mul_pos hε_pos hr) _
  have hev_err : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
        (1 - p_r) ^ (n - Nat.sqrt n) < 1 - p₀ :=
    (tendsto_unitDisk_error_bound_zero ⟨hp_r_pos, hp_r_lt_one.le⟩).eventually
      (gt_mem_nhds (sub_pos.mpr hp₀))
  have hev_mode : ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.sqrt n : ℝ) - 1 ≤ ((n - 1 : ℕ) : ℝ) * p_r := by
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / p_r)
    filter_upwards [Filter.eventually_ge_atTop (max 4 (M₁ * M₁))] with n hn
    have hn4 : 4 ≤ n := (le_max_left 4 (M₁ * M₁)).trans hn
    have hnM : M₁ * M₁ ≤ n := (le_max_right 4 (M₁ * M₁)).trans hn
    have hv_ge_M₁ : M₁ ≤ Nat.sqrt n := by
      rw [← Nat.sqrt_eq M₁]
      exact Nat.sqrt_le_sqrt hnM
    have hM₁_gt : 1 / p_r < (Nat.sqrt n : ℝ) :=
      hM₁.trans_le (by exact_mod_cast hv_ge_M₁)
    have h1_lt_vpr : 1 < (Nat.sqrt n : ℝ) * p_r := (div_lt_iff₀ hp_r_pos).mp hM₁_gt
    have hv_sq : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sqrt_le n
    have hn1 : 1 ≤ n := by omega
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn1]
    rw [hn_sub]
    have hp_le_one : p_r ≤ 1 := hp_r_lt_one.le
    nlinarith
  have hev_dom : ∀ᶠ n : ℕ in Filter.atTop,
      (m : ℝ) * (2 * B) ^ (b * c) < (Nat.sqrt n : ℝ) * (ε * r) ^ (b * c) := by
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((m : ℝ) * (2 * B) ^ (b * c) / (ε * r) ^ (b * c))
    filter_upwards [Filter.eventually_ge_atTop (M₂ * M₂)] with n hn
    have hv_ge_M₂ : M₂ ≤ Nat.sqrt n := by
      rw [← Nat.sqrt_eq M₂]
      exact Nat.sqrt_le_sqrt hn
    have hlt : (m : ℝ) * (2 * B) ^ (b * c) / (ε * r) ^ (b * c) < (Nat.sqrt n : ℝ) :=
      hM₂.trans_le (by exact_mod_cast hv_ge_M₂)
    exact (div_lt_iff₀ hεr_bc_pos).mp hlt
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      4 ≤ n ∧
        (n : ℝ) * (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
          (1 - p_r) ^ (n - Nat.sqrt n) < 1 - p₀ ∧
        (Nat.sqrt n : ℝ) - 1 ≤ ((n - 1 : ℕ) : ℝ) * p_r ∧
        (m : ℝ) * (2 * B) ^ (b * c) < (Nat.sqrt n : ℝ) * (ε * r) ^ (b * c) :=
    (Filter.eventually_ge_atTop 4).and (hev_err.and (hev_mode.and hev_dom))
  rcases Filter.eventually_atTop.mp hev_all with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn.le with ⟨hn4, herr, hmode, hdom⟩
  dsimp only
  refine ⟨by linarith, ?_⟩
  have hprob_pi : MeasureTheory.IsProbabilityMeasure (unitDiskSensorMeasure U n) :=
    isProbabilityMeasure_unitDiskSensorMeasure hU_conn.nonempty hU_open hU_bdd n
  set A_all : Set (Fin n → EuclideanSpace ℝ (Fin d)) := ⋂ i : Fin n, annulusEvent ε r i
  have hA_compl_eq : A_allᶜ = ⋃ i : Fin n, (annulusEvent ε r i)ᶜ := Set.compl_iInter _
  have hA_compl_m : MeasurableSet A_allᶜ := by
    rw [hA_compl_eq]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_annulusEvent_compl ε r i
  have hA_m : MeasurableSet A_all := compl_compl A_all ▸ hA_compl_m.compl
  have hnonempty_fin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hunion_lt : (unitDiskSensorMeasure U n).real A_allᶜ <
      (n : ℝ) * (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
        (1 - p_r) ^ (n - Nat.sqrt n) := by
    calc
      (unitDiskSensorMeasure U n).real A_allᶜ
          ≤ ∑ i : Fin n, (unitDiskSensorMeasure U n).real (annulusEvent ε r i)ᶜ := by
            rw [hA_compl_eq]
            exact MeasureTheory.measureReal_iUnion_fintype_le _
      _ < ∑ _i : Fin n, (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
            (1 - p_r) ^ (n - Nat.sqrt n) := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
            exact prob_annulusEvent_compl_lt hn4 hU_conn.nonempty hU_open hU_bdd
              ⟨hp_r_pos, hp_r_lt_one⟩ hann hmode i
      _ = (n : ℝ) * (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
            (1 - p_r) ^ (n - Nat.sqrt n) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hA_prob_gt :
      1 - (n : ℝ) * (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
        (1 - p_r) ^ (n - Nat.sqrt n) < (unitDiskSensorMeasure U n).real A_all := by
    have hcompl : (unitDiskSensorMeasure U n).real A_allᶜ =
        1 - (unitDiskSensorMeasure U n).real A_all :=
      MeasureTheory.probReal_compl_eq_one_sub hA_m
    linarith
  have hprob_μ : MeasureTheory.IsProbabilityMeasure (unitDiskUniformMeasure U) :=
    isProbabilityMeasure_unitDiskUniformMeasure hU_conn.nonempty hU_open hU_bdd
  have hae_U_all : ∀ᵐ s ∂(unitDiskSensorMeasure U n), ∀ j : Fin n, s j ∈ U := by
    rw [MeasureTheory.ae_all_iff]
    intro j
    have hmp_eval : MeasureTheory.MeasurePreserving
        (Function.eval j) (unitDiskSensorMeasure U n) (unitDiskUniformMeasure U) := by
      rw [unitDiskSensorMeasure_def]
      exact MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ unitDiskUniformMeasure U) j
    have hU_ae : ∀ᵐ x ∂(unitDiskUniformMeasure U), x ∈ U := by
      rw [unitDiskUniformMeasure_def]
      exact ProbabilityTheory.ae_cond_mem hU_open.measurableSet
    exact hmp_eval.quasiMeasurePreserving.ae hU_ae
  set U_all : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {s | ∀ j : Fin n, s j ∈ U}
  have hcongr : (unitDiskSensorMeasure U n).real (A_all ∩ U_all) =
      (unitDiskSensorMeasure U n).real A_all := by
    apply MeasureTheory.measureReal_congr
    filter_upwards [hae_U_all] with s hsU
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsU⟩⟩
  have hsub_nc : A_all ∩ U_all ⊆
      {s | ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} := by
    rintro s ⟨hsA, hsU⟩
    rw [Set.mem_iInter] at hsA
    have hloss_eq : (unitDiskProblem r a s).snlLoss b c = (unitDiskFramework r a s).loss b c := by
      ext x
      rw [unitDiskProblem_def, SnlFramework.loss_def]
    rw [Set.mem_ofPred_eq, hloss_eq]
    refine not_convexOn_loss_of_two_mul_sum_sensorDist_gt (unitDiskFramework r a s) hb hc ?_
    have hanc_le := sum_anchorLoss_le_of_norm_le (r := r) a s hB_pos.le hb hc ha_le
      (fun j ↦ hs_le (s j) (hsU j))
    have hsen_ge := two_mul_sum_sensorDist_ge_of_annulusEvents a s hε_pos hr hb hc hsA
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hstrict_mid :
        (m : ℝ) * (n : ℝ) * (2 * B) ^ (b * c) <
          (n : ℝ) * (Nat.sqrt n : ℝ) * (ε * r) ^ (b * c) := by
      calc
        (m : ℝ) * (n : ℝ) * (2 * B) ^ (b * c)
            = (n : ℝ) * ((m : ℝ) * (2 * B) ^ (b * c)) := by ring
        _ < (n : ℝ) * ((Nat.sqrt n : ℝ) * (ε * r) ^ (b * c)) :=
            mul_lt_mul_of_pos_left hdom hn_pos
        _ = (n : ℝ) * (Nat.sqrt n : ℝ) * (ε * r) ^ (b * c) := by ring
    exact hanc_le.trans_lt (hstrict_mid.trans_le hsen_ge)
  calc
    1 - (n : ℝ) * (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
        (1 - p_r) ^ (n - Nat.sqrt n)
        < (unitDiskSensorMeasure U n).real A_all := hA_prob_gt
    _ = (unitDiskSensorMeasure U n).real (A_all ∩ U_all) := hcongr.symm
    _ ≤ (unitDiskSensorMeasure U n).real
          {s | ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} :=
        MeasureTheory.measureReal_mono hsub_nc

/-! ### Complete unit-disk graphs and planar open unit square -/

/-- Whenever all sensors `s j` and anchors `a i` lie in a bounded set `U` of diameter at most `r`,
the unit-disk graph `unitDiskGraph r a s` contains every sensor-sensor edge (`i ≠ j`) and every
anchor-sensor edge. -/
theorem unitDiskGraph_complete_of_diam_le {n m d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_bdd : Bornology.IsBounded U) {r : ℝ}
    (hdiam : Metric.diam U ≤ r) {a : Fin m → EuclideanSpace ℝ (Fin d)} (ha : ∀ i, a i ∈ U)
    {s : Fin n → EuclideanSpace ℝ (Fin d)} (hs : ∀ j, s j ∈ U) :
    (∀ i j : Fin n, i ≠ j → (unitDiskGraph r a s).Adj (Sum.inl i) (Sum.inl j)) ∧
      (∀ (i : Fin m) (j : Fin n), (unitDiskGraph r a s).Adj (Sum.inr i) (Sum.inl j)) := by
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · rw [unitDiskGraph_adj_inl_inl]
    refine ⟨hij, ?_⟩
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hU_bdd (hs i) (hs j)).trans hdiam
  · rw [unitDiskGraph_adj_inr_inl, ← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hU_bdd (ha i) (hs j)).trans hdiam

/-- The open unit square `(0, 1)²` in `EuclideanSpace ℝ (Fin 2)`. -/
def openUnitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ k : Fin 2, x k ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional unfolding of `Papers.arxiv_2308_02278.openUnitSquare2D`. -/
theorem openUnitSquare2D_def :
    openUnitSquare2D = {x : EuclideanSpace ℝ (Fin 2) | ∀ k : Fin 2, x k ∈ Set.Ioo (0 : ℝ) 1} :=
  rfl

@[simp, grind =]
theorem mem_openUnitSquare2D_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ openUnitSquare2D ↔ ∀ k : Fin 2, x k ∈ Set.Ioo (0 : ℝ) 1 :=
  Iff.rfl

/-- `openUnitSquare2D` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openUnitSquare2D : IsOpen openUnitSquare2D := by
  have heq : openUnitSquare2D = ⋂ k : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) ⁻¹'
      Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp [openUnitSquare2D]
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ k)

/-- `openUnitSquare2D` is a connected subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isConnected_openUnitSquare2D : IsConnected openUnitSquare2D := by
  have hne : openUnitSquare2D.Nonempty := by
    refine ⟨vec2 (1 / 2) (1 / 2), fun k ↦ ?_⟩
    fin_cases k <;> simp <;> norm_num
  have hconv : Convex ℝ openUnitSquare2D := by
    intro x hx y hy u v hu hv huv k
    simp only [mem_openUnitSquare2D_iff, Set.mem_Ioo] at hx hy ⊢
    have hcoord : (u • x + v • y) k = u * x k + v * y k := by simp
    rw [hcoord]
    rcases hx k with ⟨hx0, hx1⟩
    rcases hy k with ⟨hy0, hy1⟩
    constructor
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp only [zero_mul, zero_add] at huv ⊢
        subst huv
        simpa using hy0
      · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hx0) (mul_nonneg hv hy0.le)
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp only [zero_mul, zero_add] at huv ⊢
        subst huv
        simpa using hy1
      · have h1 : u * x k < u * 1 := mul_lt_mul_of_pos_left hx1 hu_pos
        have h2 : v * y k ≤ v * 1 := mul_le_mul_of_nonneg_left hy1.le hv
        linarith
  exact ⟨hne, hconv.isPreconnected⟩

/-- `openUnitSquare2D` is bounded, with Euclidean diameter at most `Real.sqrt 2`. -/
theorem diam_openUnitSquare2D_le :
    Bornology.IsBounded openUnitSquare2D ∧ Metric.diam openUnitSquare2D ≤ Real.sqrt 2 := by
  have hdist_le : ∀ x ∈ openUnitSquare2D, ∀ y ∈ openUnitSquare2D, dist x y ≤ Real.sqrt 2 := by
    intro x hx y hy
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hcoord : ∀ k : Fin 2, (x k - y k) ^ 2 ≤ 1 := by
      intro k
      rcases hx k with ⟨hx0, hx1⟩
      rcases hy k with ⟨hy0, hy1⟩
      nlinarith
    have h0 := hcoord 0
    have h1 := hcoord 1
    simp only [PiLp.sub_apply]
    have hn0 : ‖x 0 - y 0‖ ^ 2 = (x 0 - y 0) ^ 2 := by simp
    have hn1 : ‖x 1 - y 1‖ ^ 2 = (x 1 - y 1) ^ 2 := by simp
    linarith
  have hbdd : Bornology.IsBounded openUnitSquare2D :=
    Metric.isBounded_iff.mpr ⟨Real.sqrt 2, hdist_le⟩
  exact ⟨hbdd, Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) hdist_le⟩

/-- `openUnitSquare2D` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_openUnitSquare2D : Bornology.IsBounded openUnitSquare2D :=
  diam_openUnitSquare2D_le.1

/-- On `openUnitSquare2D`, whenever `Real.sqrt 2 < r` and the anchors lie in `openUnitSquare2D`,
almost every random sensor configuration generates a complete sensor-anchor unit-disk graph, yet the
`(b, c)` SNL loss is still non-convex with probability arbitrarily close to `1` as `n → ∞`. -/
theorem complete_and_not_convexOn_openUnitSquare2D {r : ℝ} (hr : Real.sqrt 2 < r) :
    ∃ p_r > 0, ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 2)),
      (∀ i, a i ∈ openUnitSquare2D) → ∀ {b c : ℝ}, 0 < b → 0 < c → ∀ {p₀ : ℝ}, p₀ < 1 →
      ∃ N : ℕ, ∀ n > N,
        let v := Nat.sqrt n
        let bound := 1 - (n : ℝ) * (v : ℝ) * (Nat.choose (n - 1) (v - 1) : ℝ) *
          (1 - p_r) ^ (n - v)
        p₀ < bound ∧
          bound < (unitDiskSensorMeasure openUnitSquare2D n).real
            {s | ((∀ i j : Fin n, i ≠ j → (unitDiskGraph r a s).Adj (Sum.inl i) (Sum.inl j)) ∧
              (∀ (i : Fin m) (j : Fin n), (unitDiskGraph r a s).Adj (Sum.inr i) (Sum.inl j))) ∧
              ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} := by
  have hr_pos : 0 < r := (Real.sqrt_pos.mpr (by norm_num)).trans hr
  rcases diam_openUnitSquare2D_le with ⟨hbdd, hdiam⟩
  rcases exists_prob_not_convexOn_unitDiskProblem_gt (by decide : 0 < 2)
    isConnected_openUnitSquare2D isOpen_openUnitSquare2D hbdd hr_pos with ⟨p_r, hp_r, hmain⟩
  refine ⟨p_r, hp_r, fun {m} a ha {b c} hb hc {p₀} hp₀ ↦ ?_⟩
  rcases hmain a hb hc hp₀ with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hp₀_lt, hbound_lt⟩
  refine ⟨hp₀_lt, ?_⟩
  have hprob_μ : MeasureTheory.IsProbabilityMeasure
      (unitDiskUniformMeasure openUnitSquare2D) :=
    isProbabilityMeasure_unitDiskUniformMeasure isConnected_openUnitSquare2D.nonempty
      isOpen_openUnitSquare2D hbdd
  have hprob_pi : MeasureTheory.IsProbabilityMeasure
      (unitDiskSensorMeasure openUnitSquare2D n) :=
    isProbabilityMeasure_unitDiskSensorMeasure isConnected_openUnitSquare2D.nonempty
      isOpen_openUnitSquare2D hbdd n
  have hae_sq : ∀ᵐ s ∂(unitDiskSensorMeasure openUnitSquare2D n),
      ∀ j : Fin n, s j ∈ openUnitSquare2D := by
    rw [MeasureTheory.ae_all_iff]
    intro j
    have hmp_eval : MeasureTheory.MeasurePreserving
        (Function.eval j) (unitDiskSensorMeasure openUnitSquare2D n)
        (unitDiskUniformMeasure openUnitSquare2D) := by
      rw [unitDiskSensorMeasure_def]
      exact MeasureTheory.measurePreserving_eval _ j
    have hU_ae : ∀ᵐ x ∂(unitDiskUniformMeasure openUnitSquare2D), x ∈ openUnitSquare2D := by
      rw [unitDiskUniformMeasure_def]
      exact ProbabilityTheory.ae_cond_mem isOpen_openUnitSquare2D.measurableSet
    exact hmp_eval.quasiMeasurePreserving.ae hU_ae
  have hcongr :
      (unitDiskSensorMeasure openUnitSquare2D n).real
        {s | (∀ j, s j ∈ openUnitSquare2D) ∧
          ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} =
      (unitDiskSensorMeasure openUnitSquare2D n).real
        {s | ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} := by
    apply MeasureTheory.measureReal_congr
    filter_upwards [hae_sq] with s hs
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs, h⟩⟩
  have hsub :
      {s : Fin n → EuclideanSpace ℝ (Fin 2) | (∀ j, s j ∈ openUnitSquare2D) ∧
        ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} ⊆
      {s | ((∀ i j : Fin n, i ≠ j → (unitDiskGraph r a s).Adj (Sum.inl i) (Sum.inl j)) ∧
        (∀ (i : Fin m) (j : Fin n), (unitDiskGraph r a s).Adj (Sum.inr i) (Sum.inl j))) ∧
        ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} := by
    rintro s ⟨hs, hnc⟩
    exact ⟨unitDiskGraph_complete_of_diam_le hbdd (hdiam.trans hr.le) ha hs, hnc⟩
  calc
    1 - (n : ℝ) * (Nat.sqrt n : ℝ) * (Nat.choose (n - 1) (Nat.sqrt n - 1) : ℝ) *
        (1 - p_r) ^ (n - Nat.sqrt n)
        < (unitDiskSensorMeasure openUnitSquare2D n).real
            {s | ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} := hbound_lt
    _ = (unitDiskSensorMeasure openUnitSquare2D n).real
          {s | (∀ j, s j ∈ openUnitSquare2D) ∧
            ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} := hcongr.symm
    _ ≤ (unitDiskSensorMeasure openUnitSquare2D n).real
          {s | ((∀ i j : Fin n, i ≠ j → (unitDiskGraph r a s).Adj (Sum.inl i) (Sum.inl j)) ∧
            (∀ (i : Fin m) (j : Fin n), (unitDiskGraph r a s).Adj (Sum.inr i) (Sum.inl j))) ∧
            ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} :=
        MeasureTheory.measureReal_mono hsub

/-! ### High-probability non-convexity of direct dimension augmentation -/

/-- Direct dimension augmentation from `d` to any `d' ≥ d` fails to convexify the unit-disk SNL
loss: there exists `p_r > 0` depending solely on `U` and `r` such that for any anchors `a`,
exponents `b, c > 0`, target probability `p₀ < 1`, and `n > N` (with `N` independent of `d'`), the
augmented loss `((unitDiskProblem r a s).augmentDim hd').snlLoss b c` is non-convex with probability
strictly above `1 - n * v * C(n - 1, v - 1) * (1 - p_r) ^ (n - v) > p₀`. -/
theorem exists_prob_not_convexOn_augmentDim_unitDiskProblem_gt {d : ℕ} (hd : 0 < d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_conn : IsConnected U) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {r : ℝ} (hr : 0 < r) :
    ∃ p_r > 0, ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) {b c : ℝ},
      0 < b → 0 < c → ∀ {p₀ : ℝ}, p₀ < 1 →
      ∃ N : ℕ, ∀ n > N, ∀ {d' : ℕ} (hd' : d ≤ d'),
        let v := Nat.sqrt n
        let bound := 1 - (n : ℝ) * (v : ℝ) * (Nat.choose (n - 1) (v - 1) : ℝ) *
          (1 - p_r) ^ (n - v)
        p₀ < bound ∧
          bound < (unitDiskSensorMeasure U n).real
            {s | ¬ ConvexOn ℝ Set.univ (((unitDiskProblem r a s).augmentDim hd').snlLoss b c)} := by
  rcases exists_prob_not_convexOn_unitDiskProblem_gt hd hU_conn hU_open hU_bdd hr with
    ⟨p_r, hp_r, hmain⟩
  refine ⟨p_r, hp_r, fun {m} a {b c} hb hc {p₀} hp₀ ↦ ?_⟩
  rcases hmain a hb hc hp₀ with ⟨N, hN⟩
  refine ⟨N, fun n hn {d'} hd' ↦ ?_⟩
  rcases hN n hn with ⟨hp₀_lt, hbound_lt⟩
  have hprob_pi : MeasureTheory.IsProbabilityMeasure (unitDiskSensorMeasure U n) :=
    isProbabilityMeasure_unitDiskSensorMeasure hU_conn.nonempty hU_open hU_bdd n
  refine ⟨hp₀_lt, hbound_lt.trans_le (MeasureTheory.measureReal_mono fun s hs ↦ ?_)⟩
  exact (unitDiskProblem r a s).not_convexOn_augmentDim_of_not_convexOn hd' hs

/-- High-probability non-convexity of the `(d + n)`-dimensional directly augmented loss
`(unitDiskProblem r a s).augmentedLoss b c` on any connected, open, bounded region `U` in
`EuclideanSpace ℝ (Fin d)` (`d > 0`), with the same constant `p_r > 0` and probability lower bound
`1 - n * v * C(n - 1, v - 1) * (1 - p_r) ^ (n - v)`. -/
theorem exists_prob_not_convexOn_augmentedLoss_unitDiskProblem_gt {d : ℕ} (hd : 0 < d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_conn : IsConnected U) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {r : ℝ} (hr : 0 < r) :
    ∃ p_r > 0, ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) {b c : ℝ},
      0 < b → 0 < c → ∀ {p₀ : ℝ}, p₀ < 1 →
      ∃ N : ℕ, ∀ n > N,
        let v := Nat.sqrt n
        let bound := 1 - (n : ℝ) * (v : ℝ) * (Nat.choose (n - 1) (v - 1) : ℝ) *
          (1 - p_r) ^ (n - v)
        p₀ < bound ∧
          bound < (unitDiskSensorMeasure U n).real
            {s | ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).augmentedLoss b c)} := by
  rcases exists_prob_not_convexOn_unitDiskProblem_gt hd hU_conn hU_open hU_bdd hr with
    ⟨p_r, hp_r, hmain⟩
  refine ⟨p_r, hp_r, fun {m} a {b c} hb hc {p₀} hp₀ ↦ ?_⟩
  rcases hmain a hb hc hp₀ with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hp₀_lt, hbound_lt⟩
  have hprob_pi : MeasureTheory.IsProbabilityMeasure (unitDiskSensorMeasure U n) :=
    isProbabilityMeasure_unitDiskSensorMeasure hU_conn.nonempty hU_open hU_bdd n
  refine ⟨hp₀_lt, hbound_lt.trans_le (MeasureTheory.measureReal_mono fun s hs ↦ ?_)⟩
  exact (unitDiskProblem r a s).not_convexOn_augmentedLoss_of_not_convexOn hs

/-- Unconditional specialization of both low-dimensional and directly dimension-augmented unit-disk
non-convexity to the planar open unit square `openUnitSquare2D` for any radius `r > 0`. -/
theorem exists_prob_not_convexOn_openUnitSquare2D_gt {r : ℝ} (hr : 0 < r) :
    ∃ p_r > 0, ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 2)) {b c : ℝ},
      0 < b → 0 < c → ∀ {p₀ : ℝ}, p₀ < 1 →
      ∃ N : ℕ, ∀ n > N,
        let v := Nat.sqrt n
        let bound := 1 - (n : ℝ) * (v : ℝ) * (Nat.choose (n - 1) (v - 1) : ℝ) *
          (1 - p_r) ^ (n - v)
        p₀ < bound ∧
          bound < (unitDiskSensorMeasure openUnitSquare2D n).real
            {s | ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).snlLoss b c)} ∧
          bound < (unitDiskSensorMeasure openUnitSquare2D n).real
            {s | ¬ ConvexOn ℝ Set.univ ((unitDiskProblem r a s).augmentedLoss b c)} := by
  rcases exists_prob_not_convexOn_unitDiskProblem_gt (by decide : 0 < 2)
    isConnected_openUnitSquare2D isOpen_openUnitSquare2D isBounded_openUnitSquare2D hr with
    ⟨p_r, hp_r, hmain⟩
  refine ⟨p_r, hp_r, fun {m} a {b c} hb hc {p₀} hp₀ ↦ ?_⟩
  rcases hmain a hb hc hp₀ with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hp₀_lt, hbound_lt⟩
  have hprob_pi : MeasureTheory.IsProbabilityMeasure
      (unitDiskSensorMeasure openUnitSquare2D n) :=
    isProbabilityMeasure_unitDiskSensorMeasure isConnected_openUnitSquare2D.nonempty
      isOpen_openUnitSquare2D isBounded_openUnitSquare2D n
  refine ⟨hp₀_lt, hbound_lt, hbound_lt.trans_le (MeasureTheory.measureReal_mono fun s hs ↦ ?_)⟩
  exact (unitDiskProblem r a s).not_convexOn_augmentedLoss_of_not_convexOn hs

end Papers.arxiv_2308_02278
