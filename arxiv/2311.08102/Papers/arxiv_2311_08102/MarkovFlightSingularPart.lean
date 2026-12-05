module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Series
   representations for the characteristic function of the multidimensional Markov random
   flight", arXiv:2311.08102 (v1), https://arxiv.org/abs/2311.08102, DOI:
   https://doi.org/10.1007/s10955-024-03290-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_08102/README.md.
-/

public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Papers.arxiv_2311_08102.MarkovFlightProcess
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Boundary Sphere Probabilities and Singular Surface Component of the Markov Random Flight

Ball confinement, boundary sphere and interior ball probabilities, singular `(m - 1)`-dimensional
Hausdorff surface component, Gamma-function surface-area normalization, and mutual singularity with
respect to Lebesgue measure for A. D. Kolesnik (`arXiv:2311.08102v1`).

## Main declarations

* `markovRandomFlightLaw_compl_closedBall`, `markovRandomFlightLaw_restrict_closedBall`,
  `norm_markovRandomFlight_lt_of_switch`, `ae_markovRandomFlight_mem_sphere_iff`,
  `measure_markovRandomFlight_mem_sphere`, `markovRandomFlightLaw_sphere`,
  `markovRandomFlightLaw_frontier_closedBall`, `measure_one_le_markovFlightPoissonCount`,
  `measure_markovRandomFlight_mem_ball`, `markovRandomFlightLaw_ball`,
  `markovRandomFlightLaw_interior_closedBall`.
* `markovFlightSingularPart`, `markovFlightSingularPart_univ`,
  `map_linearIsometryEquiv_markovFlightSingularPart`,
  `markovFlightSingularPart_eq_smul_map_uniformSphereMeasure`,
  `hausdorff_sphere_and_markovFlightSingularPart`,
  `markovFlightSingularPart_eq_gamma_smul_hausdorff`,
  `mutuallySingular_markovFlightSingularPart_volume`.

## Source correspondence

* `main.tex` (`arXiv:2311.08102v1`), Section 2, lines 118–167
  (`\label{3.1.2}`–`\label{3.1.7}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2311_08102

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Real InnerProductSpace

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Sph (m : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1
private abbrev unifSph (m : ℕ) := uniformSphereMeasure (Euc m)
private abbrev sampMeas (m : ℕ) (lam : ℝ) := markovFlightSampleMeasure m lam

/-! ### 1. Ball confinement, boundary sphere, and interior ball probabilities -/

private lemma nontrivial_euc {m : ℕ} (hm : 1 ≤ m) : Nontrivial (Euc m) :=
  ⟨EuclideanSpace.single ⟨0, hm⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun v : Euc m ↦ v ⟨0, hm⟩) h⟩
private lemma finrank_euc (m : ℕ) : Module.finrank ℝ (Euc m) = m := finrank_euclideanSpace_fin
private lemma norm_sph {m : ℕ} (u : Sph m) : ‖(u : Euc m)‖ = 1 := mem_sphere_zero_iff_norm.mp u.prop
@[fun_prop] private lemma meas_interarrival {m : ℕ} (k : ℕ) :
    Measurable (fun ω : MarkovFlightSampleSpace m ↦ markovFlightInterarrival ω k) :=
  measurable_markovFlightInterarrival k
private lemma mlt {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f := by fun_prop)
    (hg : Measurable g := by fun_prop) : MeasurableSet {x | f x < g x} := measurableSet_lt hf hg
private lemma measure_prod_null_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ.prod ν) s = 0 ↔ ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' s) = 0 := Measure.measure_prod_null hs
private lemma measure_prod_null_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {s : Set (α × β)}
    (hs : MeasurableSet s) : (μ.prod ν) s = 0 ↔ ∀ᵐ y ∂ν, μ ((fun x ↦ (x, y)) ⁻¹' s) = 0 := by
  rw [← (Measure.measurePreserving_swap (μ := ν) (ν := μ)).map_eq,
    Measure.map_apply measurable_swap hs, measure_prod_null_left (measurable_swap hs)]; rfl
private lemma zero_shift_preimage_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam)
    {E : Set (ℝ × (Sph m × MarkovFlightSampleSpace m))} (hE : MeasurableSet E) :
    sampMeas m lam ((fun ω ↦ (ω.1 0, (ω.2 0, markovFlightShift ω))) ⁻¹' E) = 0 ↔
      ∀ᵐ u ∂expMeasure lam, ∀ᵐ ω' ∂sampMeas m lam, unifSph m {v | (u, (v, ω')) ∈ E} = 0 := by
  have := isProbabilityMeasure_expMeasure hlam; have := nontrivial_euc hm
  have := isProbabilityMeasure_markovFlightSampleMeasure hm hlam
  rw [← Measure.map_apply (by fun_prop) hE, map_zero_shift_markovFlightSampleMeasure hm hlam,
    measure_prod_null_left hE]
  exact eventually_congr (Eventually.of_forall fun _ ↦
    measure_prod_null_right (hE.preimage measurable_prodMk_left))
private lemma volume_toSphere_eq_smul_unifSph {m : ℕ} (hm : 1 ≤ m) :
    (volume : Measure (Euc m)).toSphere =
      ENNReal.ofReal (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) • unifSph m := by
  have := nontrivial_euc hm; let c₀ : ℝ := 2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)
  have hc₀ : 0 < c₀ := div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (by positivity))
  rw [unifSph, uniformSphereMeasure_def, show (volume : Measure (Euc m)).toSphere univ =
      ENNReal.ofReal c₀ by simpa [c₀, finrank_euc] using toSphere_volume_apply_univ (E := Euc m),
    smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc₀).ne' ENNReal.ofReal_ne_top,
    one_smul]
private lemma unifSph_singleton {m : ℕ} (hm : 2 ≤ m) (v : Sph m) : unifSph m {v} = 0 := by
  let f : Sph m → ℝ := fun u ↦ ⟪(v : Euc m), (u : Euc m)⟫_ℝ ^ 2
  have hsub : ({v} : Set (Sph m)) ⊆ f ⁻¹' {1} := by
    rintro u rfl; change ⟪(u : Euc m), (u : Euc m)⟫_ℝ ^ 2 = 1
    rw [real_inner_self_eq_norm_sq, norm_sph]; norm_num
  have hmap := map_sq_inner_uniformSphereMeasure (E := Euc m) (by simpa [finrank_euc] using hm) v.1
  rw [norm_sph v, one_pow] at hmap; simp only [one_mul] at hmap
  have h1 : ((unifSph m).map f) {1} = 0 := by
    change ((unifSph m).map (fun u : Sph m ↦ ⟪(v : Euc m), u.1⟫_ℝ ^ 2)) {1} = 0
    rw [unifSph, hmap, Measure.map_id', betaMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous _ _ (by simp)
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 1)] at h1
  exact measure_mono_null hsub h1
private lemma flight_eq_min_pos {m : ℕ} (c : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {ω : MarkovFlightSampleSpace m} (h0 : 0 < ω.1 0) : markovRandomFlight m c t ω =
      (c * min t (ω.1 0)) • (ω.2 0 : Euc m) +
        markovRandomFlight m c (t - min t (ω.1 0)) (markovFlightShift ω) := by
  have htau : markovFlightInterarrival ω 0 = ω.1 0 :=
    (markovFlightInterarrival_def ω 0).trans (max_eq_left h0.le)
  by_cases hle : ω.1 0 ≤ t
  · rw [min_eq_right hle, ← htau, markovRandomFlight_of_interarrival_le c (htau ▸ hle)]
  · rw [min_eq_left (not_le.mp hle).le, sub_self, markovRandomFlight_zero, add_zero,
      markovRandomFlight_of_lt_interarrival c ht (htau ▸ (not_le.mp hle).le)]

/-- Vanishing probability outside `Metric.closedBall 0 (c * t)` (`0 ≤ c`, `0 ≤ t`). -/
theorem markovRandomFlightLaw_compl_closedBall {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (lam : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : markovRandomFlightLaw m c lam t (Metric.closedBall 0 (c * t))ᶜ = 0 := by
  have hpre : markovRandomFlight m c t ⁻¹' (Metric.closedBall 0 (c * t))ᶜ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hω (markovRandomFlight_mem_closedBall hc ht ω)
  rw [markovRandomFlightLaw_def, Measure.map_apply (measurable_markovRandomFlight m c t)
    Metric.isClosed_closedBall.measurableSet.compl, hpre, measure_empty]

/-- Restricting `markovRandomFlightLaw` to `Metric.closedBall 0 (c * t)` leaves it unchanged. -/
theorem markovRandomFlightLaw_restrict_closedBall {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (lam : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : (markovRandomFlightLaw m c lam t).restrict (Metric.closedBall 0 (c * t)) =
      markovRandomFlightLaw m c lam t :=
  Measure.restrict_eq_self_of_ae_mem <| ae_iff.mpr <|
    markovRandomFlightLaw_compl_closedBall hc lam ht

/-- Strict interior confinement `‖markovRandomFlight m c t ω‖ < c * t` whenever a direction switch
to a distinct unit vector occurs in `(0, t)` (`0 < c`, `0 < t`). -/
theorem norm_markovRandomFlight_lt_of_switch {m : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {ω : MarkovFlightSampleSpace m} (h0 : 0 < ω.1 0) (hlt : ω.1 0 < t) (h1 : 0 < ω.1 1)
    (hne : ω.2 1 ≠ ω.2 0) : ‖markovRandomFlight m c t ω‖ < c * t := by
  let d₁ : ℝ := min (t - ω.1 0) (ω.1 1); have hd₁ : 0 < d₁ := lt_min (sub_pos.mpr hlt) h1
  have hdecomp : markovRandomFlight m c t ω =
      ((c * ω.1 0) • (ω.2 0 : Euc m) + (c * d₁) • (ω.2 1 : Euc m)) +
        markovRandomFlight m c (t - ω.1 0 - d₁) (markovFlightShift (markovFlightShift ω)) := by
    rw [flight_eq_min_pos c ht.le h0, min_eq_right hlt.le,
      flight_eq_min_pos c (sub_nonneg.mpr hlt.le) (by simpa [markovFlightShift_fst] using h1),
      markovFlightShift_fst, markovFlightShift_snd, add_assoc]
  have hinner : ⟪(ω.2 0 : Euc m), (ω.2 1 : Euc m)⟫_ℝ < 1 := by
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne.symm)))
    rw [norm_sub_sq_real, norm_sph, norm_sph] at hsq; linarith
  have hpair : ‖(c * ω.1 0) • (ω.2 0 : Euc m) + (c * d₁) • (ω.2 1 : Euc m)‖ < c * (ω.1 0 + d₁) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_; rw [norm_add_sq_real]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sph, norm_sph, mul_one,
      mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have : 0 < 2 * (c * ω.1 0) * (c * d₁) := by positivity
    nlinarith
  have hrem := norm_markovRandomFlight_le (m := m) hc.le
    (sub_nonneg.mpr (min_le_left (t - ω.1 0) (ω.1 1))) (markovFlightShift (markovFlightShift ω))
  rw [hdecomp]; linarith [norm_add_le ((c * ω.1 0) • (ω.2 0 : Euc m) + (c * d₁) • (ω.2 1 : Euc m))
    (markovRandomFlight m c (t - ω.1 0 - d₁) (markovFlightShift (markovFlightShift ω)))]

private lemma ae_interarrival_zero_ne {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∀ᵐ ω ∂sampMeas m lam, ω.1 0 ≠ t := by
  let E : Set (ℝ × (Sph m × MarkovFlightSampleSpace m)) := {p | p.1 = t}
  have hE : MeasurableSet E := (isClosed_eq continuous_fst continuous_const).measurableSet
  rw [ae_iff, show {ω : MarkovFlightSampleSpace m | ¬ω.1 0 ≠ t} =
      (fun ω ↦ (ω.1 0, (ω.2 0, markovFlightShift ω))) ⁻¹' E by ext ω; simp [E],
    zero_shift_preimage_eq_zero_iff hm hlam hE]
  filter_upwards [ae_iff.mpr (by simp : expMeasure lam {u | ¬u ≠ t} = 0)] with u hu
    using Eventually.of_forall fun _ ↦ by simp [E, hu]

/-- Almost-sure equivalence of `{markovRandomFlight m c t ω ∈ Metric.sphere 0 (c * t)}` with
`{markovFlightPoissonCount t ω = 0}` and of `{markovRandomFlight m c t ω ∈ Metric.ball 0 (c * t)}`
with `{1 ≤ markovFlightPoissonCount t ω}` (`2 ≤ m`, `0 < c`, `0 < lam`, `0 < t`). -/
theorem ae_markovRandomFlight_mem_sphere_iff {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) : ∀ᵐ ω ∂markovFlightSampleMeasure m lam,
      (markovRandomFlight m c t ω ∈ Metric.sphere 0 (c * t) ↔ markovFlightPoissonCount t ω = 0) ∧
      (markovRandomFlight m c t ω ∈ Metric.ball 0 (c * t) ↔ 1 ≤ markovFlightPoissonCount t ω) := by
  have hm1 : 1 ≤ m := by omega
  let Ed : Set (ℝ × (Sph m × MarkovFlightSampleSpace m)) :=
    (fun p ↦ (p.2.1, p.2.2.2 0)) ⁻¹' diagonal (Sph m)
  have hne_dir : ∀ᵐ ω ∂sampMeas m lam, ω.2 1 ≠ ω.2 0 := by
    rw [ae_iff, show {ω : MarkovFlightSampleSpace m | ¬ω.2 1 ≠ ω.2 0} =
        (fun ω ↦ (ω.1 0, (ω.2 0, markovFlightShift ω))) ⁻¹' Ed by
      ext ω; simp [Ed, mem_diagonal_iff, markovFlightShift_snd, eq_comm],
      zero_shift_preimage_eq_zero_iff hm1 hlam (isClosed_diagonal.measurableSet.preimage
        (by fun_prop))]
    exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun ω' ↦ by
      simpa [Ed, mem_diagonal_iff] using unifSph_singleton hm (ω'.2 0)
  filter_upwards [ae_all_pos_markovFlightSampleMeasure hm1 hlam,
    ae_markovFlightPoissonCount_eq_zero_iff hm1 hlam ht.le,
    ae_interarrival_zero_ne hm1 hlam t, hne_dir] with ω hpos ⟨_, hzero_iff⟩ hne_t hdir
  rcases lt_trichotomy t (ω.1 0) with hlt | heq | hgt
  · have hnorm : ‖markovRandomFlight m c t ω‖ = c * t := by
      rw [flight_eq_min_pos c ht.le (hpos 0), min_eq_left hlt.le, sub_self, markovRandomFlight_zero,
        add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hc ht), norm_sph, mul_one]
    simp [Metric.mem_ball, dist_zero_right, hnorm, hzero_iff.mpr hlt]
  · exact absurd heq.symm hne_t
  · have hN1 : 1 ≤ markovFlightPoissonCount t ω :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ not_lt.mpr hgt.le (hzero_iff.mp h0)
    have hnorm_lt := norm_markovRandomFlight_lt_of_switch hc ht (hpos 0) hgt (hpos 1) hdir
    exact ⟨⟨fun hs ↦ absurd (mem_sphere_zero_iff_norm.mp hs) hnorm_lt.ne, fun _ ↦ by omega⟩,
      ⟨fun _ ↦ hN1, fun _ ↦ mem_ball_zero_iff.mpr hnorm_lt⟩⟩

/-- Sample-space probability `exp (-lam * t)` that `markovRandomFlight m c t` lies on the sphere. -/
theorem measure_markovRandomFlight_mem_sphere {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) :
    (markovFlightSampleMeasure m lam) {ω | markovRandomFlight m c t ω ∈ Metric.sphere 0 (c * t)} =
      ENNReal.ofReal (Real.exp (-lam * t)) := by
  have hae : ({ω | markovRandomFlight m c t ω ∈ Metric.sphere 0 (c * t)} : Set _) =ᵐ[
      sampMeas m lam] {ω | markovFlightPoissonCount t ω = 0} := by
    filter_upwards [ae_markovRandomFlight_mem_sphere_iff hm hc hlam ht] with _ hω using hω.1
  rw [measure_congr hae, measure_markovFlightPoissonCount_eq_zero (by omega) hlam ht.le]

/-- Boundary sphere probability `(markovRandomFlightLaw m c lam t) (Metric.sphere 0 (c * t))`. -/
theorem markovRandomFlightLaw_sphere {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) : markovRandomFlightLaw m c lam t (Metric.sphere 0 (c * t)) =
      ENNReal.ofReal (Real.exp (-lam * t)) := by
  rw [markovRandomFlightLaw_def, Measure.map_apply (measurable_markovRandomFlight m c t)
    Metric.isClosed_sphere.measurableSet]; exact measure_markovRandomFlight_mem_sphere hm hc hlam ht

/-- Frontier probability `exp (-lam * t)` on `frontier (Metric.closedBall 0 (c * t))`. -/
theorem markovRandomFlightLaw_frontier_closedBall {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) :
    markovRandomFlightLaw m c lam t (frontier (Metric.closedBall 0 (c * t))) =
      ENNReal.ofReal (Real.exp (-lam * t)) := by
  have := nontrivial_euc (m := m) (by omega)
  rw [frontier_closedBall' (0 : Euc m) (c * t), markovRandomFlightLaw_sphere hm hc hlam ht]

/-- Probability `1 - exp (-lam * t)` of at least one Poisson switching event in `(0, t]`. -/
theorem measure_one_le_markovFlightPoissonCount {m : ℕ} (hm : 1 ≤ m) {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 ≤ t) : (markovFlightSampleMeasure m lam) {ω | 1 ≤ markovFlightPoissonCount t ω} =
      ENNReal.ofReal (1 - Real.exp (-lam * t)) := by
  have := isProbabilityMeasure_markovFlightSampleMeasure hm hlam
  have hae : ({ω | 1 ≤ markovFlightPoissonCount t ω} : Set _) =ᵐ[sampMeas m lam]
      ({ω | t < markovFlightInterarrival ω 0})ᶜ := by
    filter_upwards [ae_markovFlightPoissonCount_eq_zero_iff hm hlam ht] with ω ⟨hpos, hiff⟩
    simp only [mem_compl_iff, mem_ofPred_eq, markovFlightInterarrival_def, max_eq_left hpos.le,
      Nat.one_le_iff_ne_zero, not_iff_not]; exact hiff
  rw [measure_congr hae, measure_compl mlt (measure_ne_top _ _), measure_univ,
    measure_markovFlightInterarrival_zero_gt hm hlam ht, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]

/-- Open-ball sample-space probability `1 - exp (-lam * t)` for `markovRandomFlight m c t`. -/
theorem measure_markovRandomFlight_mem_ball {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) :
    (markovFlightSampleMeasure m lam) {ω | markovRandomFlight m c t ω ∈ Metric.ball 0 (c * t)} =
      ENNReal.ofReal (1 - Real.exp (-lam * t)) := by
  have hae : ({ω | markovRandomFlight m c t ω ∈ Metric.ball 0 (c * t)} : Set _) =ᵐ[sampMeas m lam]
      {ω | 1 ≤ markovFlightPoissonCount t ω} := by
    filter_upwards [ae_markovRandomFlight_mem_sphere_iff hm hc hlam ht] with _ hω using hω.2
  rw [measure_congr hae, measure_one_le_markovFlightPoissonCount (by omega) hlam ht.le]

/-- Open-ball probability `(markovRandomFlightLaw m c lam t) (Metric.ball 0 (c * t))`. -/
theorem markovRandomFlightLaw_ball {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) : markovRandomFlightLaw m c lam t (Metric.ball 0 (c * t)) =
      ENNReal.ofReal (1 - Real.exp (-lam * t)) := by
  rw [markovRandomFlightLaw_def, Measure.map_apply (measurable_markovRandomFlight m c t)
    Metric.isOpen_ball.measurableSet]; exact measure_markovRandomFlight_mem_ball hm hc hlam ht

/-- Interior probability `1 - exp (-lam * t)` on `interior (Metric.closedBall 0 (c * t))`. -/
theorem markovRandomFlightLaw_interior_closedBall {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) :
    markovRandomFlightLaw m c lam t (interior (Metric.closedBall 0 (c * t))) =
      ENNReal.ofReal (1 - Real.exp (-lam * t)) := by
  have := nontrivial_euc (m := m) (by omega)
  rw [interior_closedBall' (0 : Euc m) (c * t), markovRandomFlightLaw_ball hm hc hlam ht]

/-! ### 2. Singular component and `(m - 1)`-dimensional Hausdorff surface density -/

private lemma map_isometry_restrict_law {m : ℕ} (c lam t : ℝ) {S : Set (Euc m)}
    (hS : MeasurableSet S) (U : Euc m ≃ₗᵢ[ℝ] Euc m) (hpre : U ⁻¹' S = S) :
    ((markovRandomFlightLaw m c lam t).restrict S).map U =
      (markovRandomFlightLaw m c lam t).restrict S := by
  ext A hA; rw [Measure.map_apply U.continuous.measurable hA,
    Measure.restrict_apply (U.continuous.measurable hA), ← hpre, ← preimage_inter,
    ← Measure.map_apply U.continuous.measurable (hA.inter hS),
    map_linearIsometryEquiv_markovRandomFlightLaw, Measure.restrict_apply hA, hpre]

/-- Singular component `(markovRandomFlightLaw m c lam t).restrict (Metric.sphere 0 (c * t))`. -/
def markovFlightSingularPart (m : ℕ) (c lam t : ℝ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  (markovRandomFlightLaw m c lam t).restrict (Metric.sphere 0 (c * t))

/-- Definitional unfolding of `markovFlightSingularPart`. -/
theorem markovFlightSingularPart_def (m : ℕ) (c lam t : ℝ) : markovFlightSingularPart m c lam t =
    (markovRandomFlightLaw m c lam t).restrict (Metric.sphere 0 (c * t)) := by rfl

/-- Total mass `markovFlightSingularPart m c lam t univ = exp (-lam * t)`. -/
theorem markovFlightSingularPart_univ {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) :
    markovFlightSingularPart m c lam t univ = ENNReal.ofReal (Real.exp (-lam * t)) := by
  rw [markovFlightSingularPart_def, Measure.restrict_apply_univ,
    markovRandomFlightLaw_sphere hm hc hlam ht]

/-- Orthogonal invariance of `markovFlightSingularPart` under any linear isometric equivalence. -/
theorem map_linearIsometryEquiv_markovFlightSingularPart {m : ℕ} (c lam t : ℝ)
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (markovFlightSingularPart m c lam t).map U = markovFlightSingularPart m c lam t :=
  map_isometry_restrict_law c lam t Metric.isClosed_sphere.measurableSet U (by ext x; simp)

/-- Exact representation of `markovFlightSingularPart m c lam t` as `exp (-lam * t)` times the
radius-`(c * t)` pushforward of `uniformSphereMeasure` (`2 ≤ m`, `0 < c`, `0 < lam`, `0 < t`). -/
theorem markovFlightSingularPart_eq_smul_map_uniformSphereMeasure {m : ℕ} (hm : 2 ≤ m)
    {c lam t : ℝ} (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t) : markovFlightSingularPart m c lam t =
      ENNReal.ofReal (Real.exp (-lam * t)) •
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).map
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
            (c * t) • (u : EuclideanSpace ℝ (Fin m))) := by
  have hm1 : 1 ≤ m := by omega
  have := isProbabilityMeasure_expMeasure hlam; have := nontrivial_euc hm1
  have := isProbabilityMeasure_markovFlightSampleMeasure hm1 hlam
  let scale : Sph m → Euc m := fun u ↦ (c * t) • (u : Euc m)
  have hscale : Measurable scale := by dsimp only [scale]; fun_prop
  ext A hA
  have hae : markovRandomFlight m c t ⁻¹' (A ∩ Metric.sphere 0 (c * t)) =ᵐ[sampMeas m lam]
      (fun ω ↦ (ω.1 0, (ω.2 0, markovFlightShift ω))) ⁻¹' (Ioi t ×ˢ ((scale ⁻¹' A) ×ˢ univ)) := by
    filter_upwards [ae_all_pos_markovFlightSampleMeasure hm1 hlam,
      ae_markovFlightPoissonCount_eq_zero_iff hm1 hlam ht.le,
      ae_markovRandomFlight_mem_sphere_iff hm hc hlam ht]
      with ω hpos ⟨_, hzero_iff⟩ ⟨hsph_iff, _⟩
    have hX (hlt : t < ω.1 0) : markovRandomFlight m c t ω = scale (ω.2 0) := by
      rw [flight_eq_min_pos c ht.le (hpos 0), min_eq_left hlt.le, sub_self, markovRandomFlight_zero,
        add_zero]
    simp only [mem_preimage, mem_inter_iff, hsph_iff, hzero_iff, mem_prod, mem_Ioi, mem_univ,
      and_true]
    exact ⟨fun ⟨hXA, hlt⟩ ↦ ⟨hlt, hX hlt ▸ hXA⟩, fun ⟨hlt, huA⟩ ↦ ⟨(hX hlt).symm ▸ huA, hlt⟩⟩
  rw [markovFlightSingularPart_def, Measure.restrict_apply hA, markovRandomFlightLaw_def,
    Measure.map_apply (measurable_markovRandomFlight m c t)
      (hA.inter Metric.isClosed_sphere.measurableSet), measure_congr hae,
    ← Measure.map_apply (by fun_prop) (measurableSet_Ioi.prod ((hscale hA).prod .univ)),
    map_zero_shift_markovFlightSampleMeasure hm1 hlam, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, measure_Ioi_expMeasure hlam t, smul_apply, smul_eq_mul,
    Measure.map_apply hscale hA]; simp [ht.le, neg_mul]

/-- Surface measure `(μHE[m - 1]) (Metric.sphere 0 (c * t))` and surface-area normalization of
`markovFlightSingularPart m c lam t` (`2 ≤ m`, `0 < c`, `0 < lam`, `0 < t`). -/
theorem hausdorff_sphere_and_markovFlightSingularPart {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t) :
    (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m))) (Metric.sphere 0 (c * t)) =
      ENNReal.ofReal (2 * Real.pi ^ ((m : ℝ) / 2) * (c * t) ^ (m - 1) /
        Real.Gamma ((m : ℝ) / 2)) ∧
    markovFlightSingularPart m c lam t =
      (ENNReal.ofReal (Real.exp (-lam * t)) /
        (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m))) (Metric.sphere 0 (c * t))) •
          (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m))).restrict (Metric.sphere 0 (c * t)) := by
  have hm1 : 1 ≤ m := by omega
  have := nontrivial_euc hm1; have hr : 0 < c * t := mul_pos hc ht
  let A : ℝ := 2 * Real.pi ^ ((m : ℝ) / 2) * (c * t) ^ (m - 1) / Real.Gamma ((m : ℝ) / 2)
  have hA_pos : 0 < A := div_pos (mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _))
    (pow_pos hr _)) (Real.Gamma_pos_of_pos (by positivity))
  have hscale : Measurable (fun u : Sph m ↦ (c * t) • (u : Euc m)) := by fun_prop
  have h1 : (μHE[m - 1] : Measure (Euc m)).restrict (Metric.sphere 0 1) =
      (volume : Measure (Euc m)).toSphere.map (↑) := by
    simpa [finrank_euc] using euclideanHausdorffMeasure_restrict_sphere (E := Euc m)
  have hH : (μHE[m - 1] : Measure (Euc m)).restrict (Metric.sphere 0 (c * t)) =
      ENNReal.ofReal A • (unifSph m).map (fun u : Sph m ↦ (c * t) • (u : Euc m)) := by
    rw [euclideanHausdorffMeasure_restrict_sphere_eq_smul_map (m - 1) (0 : Euc m) hr, h1,
      Measure.map_map (by fun_prop) continuous_subtype_val.measurable,
      show ((fun u : Euc m ↦ (0 : Euc m) + (c * t) • u) ∘ Subtype.val) =
        fun u : Sph m ↦ (c * t) • (u : Euc m) from funext fun _ ↦ zero_add _,
      volume_toSphere_eq_smul_unifSph hm1, Measure.map_smul, smul_smul, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    · congr 2; dsimp only [A]; ring
    · exact hscale.aemeasurable
  have hsurf : (μHE[m - 1] : Measure (Euc m)) (Metric.sphere 0 (c * t)) = ENNReal.ofReal A := by
    simpa [A, Measure.restrict_apply_univ, smul_apply, Measure.map_apply hscale .univ] using
      congrArg (fun ν : Measure (Euc m) ↦ ν univ) hH
  refine ⟨hsurf, ?_⟩; rw [hsurf, hH, markovFlightSingularPart_eq_smul_map_uniformSphereMeasure hm
    hc hlam ht, smul_smul, div_eq_mul_inv, mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA_pos).ne' ENNReal.ofReal_ne_top, mul_one]

/-- Explicit Gamma-function `(m - 1)`-dimensional Hausdorff surface density formula for
`markovFlightSingularPart m c lam t` (`2 ≤ m`, `0 < c`, `0 < lam`, `0 < t`). -/
theorem markovFlightSingularPart_eq_gamma_smul_hausdorff {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t) : markovFlightSingularPart m c lam t =
      ENNReal.ofReal (Real.exp (-lam * t) * Real.Gamma ((m : ℝ) / 2) /
        (2 * Real.pi ^ ((m : ℝ) / 2) * (c * t) ^ (m - 1))) •
        (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m))).restrict (Metric.sphere 0 (c * t)) := by
  obtain ⟨hsurf, hdiv⟩ := hausdorff_sphere_and_markovFlightSingularPart hm hc hlam ht
  have hden : 0 < 2 * Real.pi ^ ((m : ℝ) / 2) * (c * t) ^ (m - 1) :=
    mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _)) (pow_pos (mul_pos hc ht) _)
  have hgam : 0 < Real.Gamma ((m : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [hdiv, hsurf, ← ENNReal.ofReal_div_of_pos (div_pos hden hgam)]
  congr 2; field_simp [hden.ne', hgam.ne']

/-- Mutual singularity of `markovFlightSingularPart m c lam t` with respect to Lebesgue `volume`. -/
theorem mutuallySingular_markovFlightSingularPart_volume {m : ℕ} (hm : 1 ≤ m) (c lam t : ℝ) :
    (markovFlightSingularPart m c lam t).MutuallySingular volume := by
  have := nontrivial_euc hm
  refine ⟨(Metric.sphere (0 : Euc m) (c * t))ᶜ, Metric.isClosed_sphere.measurableSet.compl, ?_, ?_⟩
  · rw [markovFlightSingularPart_def,
      Measure.restrict_apply Metric.isClosed_sphere.measurableSet.compl, compl_inter_self,
      measure_empty]
  · rw [compl_compl]; exact Measure.addHaar_sphere volume (0 : Euc m) (c * t)

end Papers.arxiv_2311_08102
end
