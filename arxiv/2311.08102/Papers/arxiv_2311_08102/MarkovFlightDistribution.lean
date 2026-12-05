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

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Papers.arxiv_2311_08102.MarkovFlightSingularPart

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Interior Absolutely Continuous Component and Lebesgue Decomposition of the Markov Random Flight

Interior open-ball component, polar factorization, Lebesgue absolute continuity, mutual equivalence
on the open ball, strictly positive Radon–Nikodym density, and canonical Lebesgue decomposition of
`markovRandomFlightLaw` for A. D. Kolesnik (`arXiv:2311.08102v1`).

## Main declarations

* `markovFlightAbsContPart`, `markovRandomFlightLaw_eq_add`, `markovFlightAbsContPart_univ`,
  `map_linearIsometryEquiv_markovFlightAbsContPart`, `markovRandomFlightLaw_singleton_zero`,
  `absolutelyContinuous_map_norm_markovFlightAbsContPart`,
  `absolutelyContinuous_markovFlightAbsContPart`.
* `volume_restrict_ball_absolutelyContinuous_markovFlightAbsContPart`,
  `markovFlightAbsContPart_eq_withDensity_rnDeriv`, `ae_rnDeriv_markovFlightAbsContPart_pos`,
  `exists_pos_density_markovFlightAbsContPart`, `singularPart_markovRandomFlightLaw`,
  `withDensity_rnDeriv_markovRandomFlightLaw`, `rnDeriv_markovRandomFlightLaw_ae_eq`.

## Source correspondence

* `main.tex` (`arXiv:2311.08102v1`), Section 2, lines 154–186
  (`\label{3.1.6}`–`\label{3.1.8}`).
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

/-! ### 1. Interior component, polar factorization, and Lebesgue absolute continuity -/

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
private lemma exists_mem_of_measure_ne_zero_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {p : α → Prop} (hs : μ s ≠ 0) (hp : ∀ᵐ x ∂μ, p x) : ∃ x ∈ s, p x := by
  by_contra! h; exact hs (measure_mono_null (fun x hx ↦ h x hx) (ae_iff.mp hp))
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
private lemma ae_interarrival_zero_ne {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∀ᵐ ω ∂sampMeas m lam, ω.1 0 ≠ t := by
  let E : Set (ℝ × (Sph m × MarkovFlightSampleSpace m)) := {p | p.1 = t}
  have hE : MeasurableSet E := (isClosed_eq continuous_fst continuous_const).measurableSet
  rw [ae_iff, show {ω : MarkovFlightSampleSpace m | ¬ω.1 0 ≠ t} =
      (fun ω ↦ (ω.1 0, (ω.2 0, markovFlightShift ω))) ⁻¹' E by ext ω; simp [E],
    zero_shift_preimage_eq_zero_iff hm hlam hE]
  filter_upwards [ae_iff.mpr (by simp : expMeasure lam {u | ¬u ≠ t} = 0)] with u hu
    using Eventually.of_forall fun _ ↦ by simp [E, hu]

/-- Interior component `(markovRandomFlightLaw m c lam t).restrict (Metric.ball 0 (c * t))`. -/
def markovFlightAbsContPart (m : ℕ) (c lam t : ℝ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  (markovRandomFlightLaw m c lam t).restrict (Metric.ball 0 (c * t))

/-- Definitional unfolding of `markovFlightAbsContPart`. -/
theorem markovFlightAbsContPart_def (m : ℕ) (c lam t : ℝ) : markovFlightAbsContPart m c lam t =
    (markovRandomFlightLaw m c lam t).restrict (Metric.ball 0 (c * t)) := by rfl

private lemma isFiniteMeasure_absContPart {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) : IsFiniteMeasure (markovFlightAbsContPart m c lam t) := by
  have := isProbabilityMeasure_markovRandomFlightLaw hm c hlam t
  rw [markovFlightAbsContPart_def]; infer_instance

/-- Exact decomposition `markovRandomFlightLaw = markovFlightSingularPart + markovFlightAbsContPart`
(`0 ≤ c`, `0 ≤ t`). -/
theorem markovRandomFlightLaw_eq_add {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    markovRandomFlightLaw m c lam t =
      markovFlightSingularPart m c lam t + markovFlightAbsContPart m c lam t := by
  have hdisj : Disjoint (Metric.sphere (0 : Euc m) (c * t)) (Metric.ball 0 (c * t)) :=
    disjoint_left.mpr fun _ hs hb ↦ (mem_ball_zero_iff.mp hb).ne (mem_sphere_zero_iff_norm.mp hs)
  have hunion : Metric.sphere (0 : Euc m) (c * t) ∪ Metric.ball 0 (c * t) =
      Metric.closedBall 0 (c * t) := Set.ext fun _ ↦ by
    simp [Metric.mem_closedBall, le_iff_eq_or_lt, eq_comm]
  rw [markovFlightSingularPart_def, markovFlightAbsContPart_def,
    ← Measure.restrict_union hdisj Metric.isOpen_ball.measurableSet, hunion,
    markovRandomFlightLaw_restrict_closedBall hc lam ht]

/-- Total mass `markovFlightAbsContPart m c lam t univ = 1 - exp (-lam * t)`. -/
theorem markovFlightAbsContPart_univ {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) :
    markovFlightAbsContPart m c lam t univ = ENNReal.ofReal (1 - Real.exp (-lam * t)) := by
  rw [markovFlightAbsContPart_def, Measure.restrict_apply_univ,
    markovRandomFlightLaw_ball hm hc hlam ht]

/-- Orthogonal invariance of `markovFlightAbsContPart` under any linear isometric equivalence. -/
theorem map_linearIsometryEquiv_markovFlightAbsContPart {m : ℕ} (c lam t : ℝ)
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (markovFlightAbsContPart m c lam t).map U = markovFlightAbsContPart m c lam t := by
  have hpre : U ⁻¹' Metric.ball (0 : Euc m) (c * t) = Metric.ball 0 (c * t) := by ext x; simp
  ext A hA
  rw [markovFlightAbsContPart_def, Measure.map_apply U.continuous.measurable hA,
    Measure.restrict_apply (U.continuous.measurable hA), ← hpre, ← preimage_inter,
    ← Measure.map_apply U.continuous.measurable (hA.inter Metric.isOpen_ball.measurableSet),
    map_linearIsometryEquiv_markovRandomFlightLaw, Measure.restrict_apply hA, hpre]

private lemma polar_factorization_of_ortho_invariant {m : ℕ} (hm : 1 ≤ m) (ν : Measure (Euc m))
    [IsFiniteMeasure ν] (hO : ∀ U : Euc m ≃ₗᵢ[ℝ] Euc m, ν.map U = ν) :
    ν = ((unifSph m).prod (ν.map (‖·‖))).map (fun p : Sph m × ℝ ↦ p.2 • (p.1 : Euc m)) := by
  have := nontrivial_euc hm
  let σ := unifSph m; let Ξ : Sph m × Euc m → Euc m := fun q ↦ ‖q.2‖ • q.1.1
  have hΞ : Measurable Ξ := by dsimp only [Ξ]; fun_prop
  have hprod : ((σ.prod (ν.map (‖·‖))).map fun p : Sph m × ℝ ↦ p.2 • p.1.1) =
      (σ.prod ν).map Ξ := by
    have hid : σ.map id = σ := Measure.map_id
    conv_lhs => rw [← hid, Measure.map_prod_map _ _ measurable_id continuous_norm.measurable]
    rw [Measure.map_map (by fun_prop) (measurable_id.prodMap continuous_norm.measurable)]; rfl
  have hcharU (U : Euc m ≃ₗᵢ[ℝ] Euc m) (β : Euc m) : charFun ν (U β) = charFun ν β := by
    conv_lhs => rw [← hO U]
    rw [charFun_apply, charFun_apply,
      integral_map U.continuous.measurable.aemeasurable (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [U.inner_map_map])
  have hsym (x α : Euc m) : ∫ u : Sph m, Complex.exp (⟪‖x‖ • u.1, α⟫_ℝ * Complex.I) ∂σ =
      ∫ u : Sph m, Complex.exp (⟪x, ‖α‖ • u.1⟫_ℝ * Complex.I) ∂σ := by
    have hn : ‖‖α‖ • x‖ = ‖‖x‖ • α‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), mul_comm]
    let U : Euc m ≃ₗᵢ[ℝ] Euc m := Submodule.reflection (ℝ ∙ (‖α‖ • x - ‖x‖ • α))ᗮ
    have hU : U (‖α‖ • x) = ‖x‖ • α := Submodule.reflection_sub hn
    have hmapU : σ.map (Subtype.map U fun v hv ↦ by simpa using hv) = σ :=
      LinearIsometryEquiv.map_uniformSphereMeasure U
    conv_lhs => rw [← hmapU]
    rw [integral_map (U.continuous.measurable.subtype_map _).aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦
      congrArg (fun r : ℝ ↦ Complex.exp (↑r * Complex.I)) ?_)
    change ⟪‖x‖ • U u.1, α⟫_ℝ = ⟪x, ‖α‖ • u.1⟫_ℝ
    rw [inner_smul_left, RCLike.conj_to_real, ← inner_smul_right, ← hU, U.inner_map_map,
      inner_smul_right, real_inner_comm, inner_smul_right]
  have hint (f : Sph m × Euc m → ℝ) (hf : Measurable f) :
      Integrable (fun q ↦ Complex.exp (↑(f q) * Complex.I)) (σ.prod ν) :=
    Integrable.of_bound (by fun_prop) 1
      (Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [hprod]; refine Measure.ext_of_charFun (funext fun α ↦ ?_); symm
  calc charFun ((σ.prod ν).map Ξ) α
      = ∫ x : Euc m, (∫ u : Sph m, Complex.exp (⟪x, ‖α‖ • u.1⟫_ℝ * Complex.I) ∂σ) ∂ν := by
          rw [charFun_apply, integral_map hΞ.aemeasurable (by fun_prop),
            integral_prod_symm _ (hint _ (by dsimp only [Ξ]; fun_prop))]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ hsym x α)
    _ = ∫ u : Sph m, charFun ν (‖α‖ • u.1) ∂σ := by
          have hi2 := hint (fun q ↦ ⟪q.2, ‖α‖ • q.1.1⟫_ℝ) (by fun_prop)
          rw [← integral_prod_symm _ hi2, integral_prod _ hi2]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
            dsimp only; exact (charFun_apply _).symm)
    _ = charFun ν α := by
          have hrad (u : Sph m) : charFun ν (‖α‖ • u.1) = charFun ν α := by
            have hn : ‖α‖ = ‖‖α‖ • (u : Euc m)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg α), norm_sph, mul_one]
            rw [← Submodule.reflection_sub hn, hcharU]
          simp [hrad]

@[fun_prop]
private lemma measurable_uncurry_markovRandomFlight (m : ℕ) (c : ℝ) :
    Measurable (fun p : ℝ × MarkovFlightSampleSpace m ↦ markovRandomFlight m c p.1 p.2) := by
  refine measurable_of_tendsto_metrizable (f := fun N (p : ℝ × MarkovFlightSampleSpace m) ↦
    ∑ j ∈ Finset.range N, (c * markovFlightSegmentDuration p.1 p.2 j) • (p.2.2 j : Euc m))
    (fun N ↦ Finset.measurable_fun_sum _ fun j _ ↦ by
      have hd : Measurable (fun p : ℝ × MarkovFlightSampleSpace m ↦
          markovFlightSegmentDuration p.1 p.2 j) := by
        simp only [markovFlightSegmentDuration_def]; fun_prop
      exact (measurable_const.mul hd).smul (by fun_prop)) (tendsto_pi_nhds.mpr fun p ↦ ?_)
  rw [markovRandomFlight_def]; refine (Summable.of_norm ?_).hasSum.tendsto_sum_nat
  have hn : (fun j ↦ ‖(c * markovFlightSegmentDuration p.1 p.2 j) • (p.2.2 j : Euc m)‖) =
      fun j ↦ |c| * markovFlightSegmentDuration p.1 p.2 j := funext fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (markovFlightSegmentDuration_nonneg p.1 p.2 j), norm_sph, mul_one]
  rw [hn]; exact (summable_markovFlightSegmentDuration p.1 p.2).mul_left |c|

/-- Absence of an atom at the origin: `(markovRandomFlightLaw m c lam t) {0} = 0`. -/
theorem markovRandomFlightLaw_singleton_zero {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) : markovRandomFlightLaw m c lam t {0} = 0 := by
  have hm1 : 1 ≤ m := by omega
  let Φ : ℝ × (Sph m × MarkovFlightSampleSpace m) → Euc m := fun p ↦
    (c * min t p.1) • (p.2.1 : Euc m) + markovRandomFlight m c (t - min t p.1) p.2.2
  let E₀ : Set (ℝ × (Sph m × MarkovFlightSampleSpace m)) := {p | 0 < p.1 ∧ Φ p = 0}
  have hE₀ : MeasurableSet E₀ := MeasurableSet.inter mlt
    ((by dsimp only [Φ]; fun_prop : Measurable Φ) (measurableSet_singleton 0))
  have hae : markovRandomFlight m c t ⁻¹' ({0} : Set (Euc m)) =ᵐ[sampMeas m lam]
      (fun ω ↦ (ω.1 0, (ω.2 0, markovFlightShift ω))) ⁻¹' E₀ := by
    filter_upwards [ae_all_pos_markovFlightSampleMeasure hm1 hlam] with ω hpos
    simp [E₀, Φ, hpos 0, flight_eq_min_pos c ht.le (hpos 0)]
  rw [markovRandomFlightLaw_def,
    Measure.map_apply (measurable_markovRandomFlight m c t) (measurableSet_singleton 0),
    measure_congr hae, zero_shift_preimage_eq_zero_iff hm1 hlam hE₀]
  refine Eventually.of_forall fun u ↦ Eventually.of_forall fun ω' ↦ ?_
  by_cases hu : 0 < u
  · let S : Set (Sph m) := {v | (u, (v, ω')) ∈ E₀}
    rcases S.eq_empty_or_nonempty with hS | ⟨v₀, hv₀⟩
    · change unifSph m S = 0; rw [hS, measure_empty]
    · refine measure_mono_null (t := {v₀}) (fun v hv ↦ ?_) (unifSph_singleton hm v₀)
      have heq := (eq_neg_of_add_eq_zero_left hv.2).trans (eq_neg_of_add_eq_zero_left hv₀.2).symm
      exact mem_singleton_iff.mpr
        (Subtype.ext (smul_right_injective (Euc m) (mul_pos hc (lt_min ht hu)).ne' heq))
  · simp [E₀, hu]

private lemma map_norm_sq_smul_add_unifSph {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r)
    {y : Euc m} (hy : y ≠ 0) : (unifSph m).map (fun v : Sph m ↦ ‖r • (v : Euc m) + y‖ ^ 2) =
      volume.withDensity (affineDensity ((r - ‖y‖) ^ 2) (4 * r * ‖y‖)
        (fun x ↦ ENNReal.ofReal (betaPDFReal (((m : ℝ) - 1) / 2) (((m : ℝ) - 1) / 2) x))) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hfn : (fun v : Sph m ↦ ‖r • (v : Euc m) + y‖ ^ 2) =
      (fun z : ℝ ↦ (r ^ 2 + ‖y‖ ^ 2) + 2 * r * z) ∘ fun v : Sph m ↦ ⟪y, (v : Euc m)⟫_ℝ :=
    funext fun v ↦ by
      dsimp only [Function.comp_apply]; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, norm_sph, mul_one, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      ring
  have hinner := map_inner_uniformSphereMeasure (E := Euc m) (by simpa [finrank_euc] using hm) y
  simp only [finrank_euc] at hinner
  rw [unifSph, hfn, ← Measure.map_map (by fun_prop) (by fun_prop), hinner,
    Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun z : ℝ ↦ (r ^ 2 + ‖y‖ ^ 2) + 2 * r * z) ∘ fun x : ℝ ↦ ‖y‖ * (-1 + 2 * x)) =
      fun x : ℝ ↦ (r - ‖y‖) ^ 2 + (4 * r * ‖y‖) * x from
        funext fun _ ↦ by dsimp only [Function.comp_apply]; ring,
    betaMeasure_eq_withDensity_ofReal, map_affine_withDensity_volume _ (by positivity)]

private lemma map_norm_absContPart_apply {m : ℕ} (c lam t : ℝ) {R : Set ℝ} (hR : MeasurableSet R) :
    ((markovFlightAbsContPart m c lam t).map (‖·‖)) R = sampMeas m lam
      (markovRandomFlight m c t ⁻¹' ((‖·‖) ⁻¹' R ∩ Metric.ball 0 (c * t))) := by
  rw [Measure.map_apply continuous_norm.measurable hR, markovFlightAbsContPart_def,
    Measure.restrict_apply (continuous_norm.measurable hR), markovRandomFlightLaw_def,
    Measure.map_apply (measurable_markovRandomFlight m c t)
      ((continuous_norm.measurable hR).inter Metric.isOpen_ball.measurableSet)]

/-- Radial absolute continuity `((markovFlightAbsContPart m c lam t).map (‖·‖)) ≪ volume`. -/
theorem absolutelyContinuous_map_norm_markovFlightAbsContPart {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t) :
    ((markovFlightAbsContPart m c lam t).map (‖·‖)).AbsolutelyContinuous volume := by
  have hm1 : 1 ≤ m := by omega
  refine Measure.AbsolutelyContinuous.mk fun R hR_meas hR_vol ↦ ?_
  let S : Set ℝ := (Real.sqrt ⁻¹' R) ∩ Ioi 0 ∪ {0}
  have hS_meas : MeasurableSet S :=
    ((Real.continuous_sqrt.measurable hR_meas).inter measurableSet_Ioi).union
      (measurableSet_singleton 0)
  have hS_vol : volume S = 0 := by
    have himg : volume ((fun r : ℝ ↦ r ^ 2) '' R) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (by fun_prop) hR_vol
    have hsub : (Real.sqrt ⁻¹' R) ∩ Ioi 0 ⊆ (fun r : ℝ ↦ r ^ 2) '' R := fun x ⟨hxR, hx0⟩ ↦
      ⟨Real.sqrt x, hxR, Real.sq_sqrt hx0.le⟩
    exact measure_union_null (measure_mono_null hsub himg) (by simp)
  have hnorm_mem (w : Euc m) (hw : ‖w‖ ∈ R) : ‖w‖ ^ 2 ∈ S := by
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · exact Or.inr (by simp [← hw0])
    · exact Or.inl ⟨by simpa [Real.sqrt_sq (norm_nonneg w)] using hw, sq_pos_of_pos hw_pos⟩
  let Φ : ℝ × (Sph m × MarkovFlightSampleSpace m) → Euc m := fun p ↦
    (c * p.1) • (p.2.1 : Euc m) + markovRandomFlight m c (t - p.1) p.2.2
  let E₁ : Set (ℝ × (Sph m × MarkovFlightSampleSpace m)) :=
    {p | (0 < p.1 ∧ p.1 < t) ∧ ‖Φ p‖ ^ 2 ∈ S}
  have hE₁ : MeasurableSet E₁ := (MeasurableSet.inter mlt mlt).inter
    (((continuous_norm.pow 2).measurable.comp (by dsimp only [Φ]; fun_prop)) hS_meas)
  have hae_sub : (markovRandomFlight m c t ⁻¹' ((‖·‖) ⁻¹' R ∩ Metric.ball 0 (c * t)) : Set _) ≤ᵐ[
      sampMeas m lam] (fun ω ↦ (ω.1 0, (ω.2 0, markovFlightShift ω))) ⁻¹' E₁ := by
    filter_upwards [ae_all_pos_markovFlightSampleMeasure hm1 hlam,
      ae_markovFlightPoissonCount_eq_zero_iff hm1 hlam ht.le,
      ae_interarrival_zero_ne hm1 hlam t, ae_markovRandomFlight_mem_sphere_iff hm hc hlam ht]
      with ω hpos ⟨_, hzero_iff⟩ hne_t ⟨_, hball_iff⟩ ⟨hwR, hwB⟩
    have hlt_t : ω.1 0 < t := lt_of_le_of_ne (not_lt.mp fun hgt ↦
      Nat.ne_of_gt (hball_iff.mp hwB) (hzero_iff.mpr hgt)) hne_t
    have hX : markovRandomFlight m c t ω = Φ (ω.1 0, (ω.2 0, markovFlightShift ω)) := by
      rw [flight_eq_min_pos c ht.le (hpos 0), min_eq_right hlt_t.le]
    exact ⟨⟨hpos 0, hlt_t⟩, hX ▸ hnorm_mem _ hwR⟩
  rw [map_norm_absContPart_apply c lam t hR_meas]
  refine nonpos_iff_eq_zero.mp ((measure_mono_ae hae_sub).trans_eq ?_)
  rw [zero_shift_preimage_eq_zero_iff hm1 hlam hE₁]; refine Eventually.of_forall fun u ↦ ?_
  by_cases hu : 0 < u ∧ u < t
  · have h0 := markovRandomFlightLaw_singleton_zero hm hc hlam (sub_pos.mpr hu.2)
    rw [markovRandomFlightLaw_def, Measure.map_apply (measurable_markovRandomFlight m c (t - u))
      (measurableSet_singleton 0)] at h0
    have hae_y : ∀ᵐ ω' ∂sampMeas m lam, markovRandomFlight m c (t - u) ω' ≠ 0 :=
      ae_iff.mpr (by simpa [sampMeas, preimage, Classical.not_not] using h0)
    filter_upwards [hae_y] with ω' hy
    rw [show {v : Sph m | (u, (v, ω')) ∈ E₁} =
        (fun v : Sph m ↦ ‖(c * u) • (v : Euc m) + markovRandomFlight m c (t - u) ω'‖ ^ 2) ⁻¹' S
      by ext v; simp [E₁, Φ, hu], ← Measure.map_apply (by fun_prop) hS_meas,
      map_norm_sq_smul_add_unifSph hm (mul_pos hc hu.1) hy]
    exact withDensity_absolutelyContinuous _ _ hS_vol
  · exact Eventually.of_forall fun _ ↦ by simp [E₁, hu]

/-- Lebesgue absolute continuity of `markovFlightAbsContPart m c lam t` against `volume`. -/
theorem absolutelyContinuous_markovFlightAbsContPart {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t) :
    (markovFlightAbsContPart m c lam t).AbsolutelyContinuous volume := by
  have hm1 : 1 ≤ m := by omega
  have := nontrivial_euc hm1; have := isFiniteMeasure_absContPart hm1 c hlam t
  let μ_ac := markovFlightAbsContPart m c lam t; let ρ := μ_ac.map (‖·‖)
  have hpol := polar_factorization_of_ortho_invariant hm1 μ_ac
    (map_linearIsometryEquiv_markovFlightAbsContPart c lam t)
  have hρ_pos : ∀ᵐ r : ℝ ∂ρ, 0 < r := by
    rw [ae_iff, show {r : ℝ | ¬0 < r} = Iic 0 by ext r; simp]; dsimp only [ρ, μ_ac]
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic,
      show (‖·‖ : Euc m → ℝ) ⁻¹' Iic 0 = {0} by ext x; simp, markovFlightAbsContPart_def]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self {0}).trans_eq
      (markovRandomFlightLaw_singleton_zero hm hc hlam ht))
  have hρ_ac := absolutelyContinuous_map_norm_markovFlightAbsContPart hm hc hlam ht
  refine Measure.AbsolutelyContinuous.mk fun A hA_meas hA_vol ↦ ?_
  have hae_sph : ∀ᵐ θ : Sph m ∂unifSph m, ∀ᵐ r : ℝ ∂volume, 0 < r → r • (θ : Euc m) ∉ A := by
    have hto := Measure.ae_toSphere_ae_Ioi_of_ae (volume : Measure (Euc m))
      (ae_iff.mpr (by simpa [Classical.not_not] using hA_vol) : ∀ᵐ x ∂volume, x ∉ A)
    rw [unifSph, uniformSphereMeasure_def]
    exact (Measure.AbsolutelyContinuous.rfl.smul_left _).ae_le hto
  let Ψ : Sph m × ℝ → Euc m := fun p ↦ p.2 • (p.1 : Euc m)
  have hΨ : Measurable Ψ := by dsimp only [Ψ]; fun_prop
  change μ_ac A = 0; rw [hpol, Measure.map_apply hΨ hA_meas, measure_prod_null_left (hΨ hA_meas)]
  filter_upwards [hae_sph] with θ hθ
  have hρ_θ : ∀ᵐ r : ℝ ∂ρ, r • (θ : Euc m) ∉ A := by
    filter_upwards [hρ_pos, hρ_ac.ae_le hθ] with r hr himp using himp hr
  rw [show Prod.mk θ ⁻¹' (Ψ ⁻¹' A) = {r : ℝ | ¬r • (θ : Euc m) ∉ A} by ext r; simp [Ψ]]
  exact ae_iff.mp hρ_θ

/-! ### 2. Strictly positive Radon–Nikodym density and canonical Lebesgue decomposition -/

private lemma expMeasure_Ioo_ne_zero {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) (hab : a < b) :
    (expMeasure lam) (Ioo a b) ≠ 0 := by
  intro h0
  have hIoc : (expMeasure lam) (Ioc a b) = 0 := by
    rw [← Ioo_union_right hab, measure_union_null h0 (measure_singleton (μ := expMeasure lam) b)]
  have hadd : (expMeasure lam) (Ioc a b ∪ Ioi b) =
      (expMeasure lam) (Ioc a b) + (expMeasure lam) (Ioi b) :=
    measure_union Ioc_disjoint_Ioi_same measurableSet_Ioi
  rw [Ioc_union_Ioi_eq_Ioi hab.le, hIoc, zero_add, measure_Ioi_expMeasure hlam a,
    measure_Ioi_expMeasure hlam b] at hadd; simp only [ha, ha.trans hab.le, ↓reduceIte] at hadd
  exact (Real.exp_lt_exp.mpr (by nlinarith : -(lam * b) < -(lam * a))).ne
    ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) (Real.exp_nonneg _)).mp hadd.symm)

private lemma volume_restrict_Ioo_ac_map_norm {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t) :
    (volume.restrict (Ioo (0 : ℝ) (c * t))).AbsolutelyContinuous
      ((markovFlightAbsContPart m c lam t).map (‖·‖)) := by
  have hm1 : 1 ≤ m := by omega
  have := isProbabilityMeasure_expMeasure hlam; let a_beta : ℝ := ((m : ℝ) - 1) / 2
  have ha_pos : 0 < a_beta := div_pos (sub_pos.mpr (Nat.one_lt_cast.mpr hm)) zero_lt_two
  refine Measure.AbsolutelyContinuous.mk fun B hB_meas hB_rho ↦ ?_
  let B₀ : Set ℝ := B ∩ Ioo 0 (c * t); let S₂ : Set ℝ := Real.sqrt ⁻¹' B₀
  have hB₀_meas : MeasurableSet B₀ := hB_meas.inter measurableSet_Ioo
  have hS₂_meas : MeasurableSet S₂ := Real.continuous_sqrt.measurable hB₀_meas
  have hP_B₀ : sampMeas m lam {ω | ‖markovRandomFlight m c t ω‖ ∈ B₀} = 0 := by
    have hB₀_rho := measure_mono_null (s := B₀) inter_subset_left hB_rho
    rw [map_norm_absContPart_apply c lam t hB₀_meas,
      show markovRandomFlight m c t ⁻¹' ((‖·‖) ⁻¹' B₀ ∩ Metric.ball 0 (c * t)) =
        {ω | ‖markovRandomFlight m c t ω‖ ∈ B₀} by
        ext ω; simp only [mem_preimage, mem_inter_iff, Metric.mem_ball, dist_zero_right,
          mem_ofPred_eq, and_iff_left_iff_imp]; exact fun h ↦ h.2.2] at hB₀_rho
    exact hB₀_rho
  let Φ : ℝ × (Sph m × MarkovFlightSampleSpace m) → Euc m := fun p ↦
    (c * p.1) • (p.2.1 : Euc m) + (c * (t - p.1)) • (p.2.2.2 0 : Euc m)
  let E₂ : Set (ℝ × (Sph m × MarkovFlightSampleSpace m)) :=
    {p | (0 < p.1 ∧ p.1 < t) ∧ t - p.1 < markovFlightInterarrival p.2.2 0 ∧ ‖Φ p‖ ^ 2 ∈ S₂}
  have hE₂ : MeasurableSet E₂ := (MeasurableSet.inter mlt mlt).inter (MeasurableSet.inter mlt
    (((continuous_norm.pow 2).measurable.comp (by dsimp only [Φ]; fun_prop)) hS₂_meas))
  have hE₂_pre : sampMeas m lam ((fun ω ↦ (ω.1 0, (ω.2 0, markovFlightShift ω))) ⁻¹' E₂) = 0 := by
    refine measure_mono_null (fun ω ⟨⟨hu0, hut⟩, htau1, hsq⟩ ↦ ?_) hP_B₀
    have hX : markovRandomFlight m c t ω = Φ (ω.1 0, (ω.2 0, markovFlightShift ω)) := by
      rw [flight_eq_min_pos c ht.le hu0, min_eq_right hut.le,
        markovRandomFlight_of_lt_interarrival c (sub_nonneg.mpr hut.le) htau1.le]
    change ‖markovRandomFlight m c t ω‖ ∈ B₀; rw [hX, ← Real.sqrt_sq (norm_nonneg _)]; exact hsq
  let βf : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (betaPDFReal a_beta a_beta x)
  have hae_K : ∀ᵐ u ∂expMeasure lam, 0 < u ∧ u < t → (volume.withDensity
      (affineDensity ((c * (2 * u - t)) ^ 2) (4 * (c * u) * (c * (t - u))) βf)) S₂ = 0 := by
    filter_upwards [(zero_shift_preimage_eq_zero_iff hm1 hlam hE₂).mp hE₂_pre]
      with u hae_ω ⟨hu0, hut⟩
    have hPG : sampMeas m lam {ω' | t - u < markovFlightInterarrival ω' 0} ≠ 0 := by
      rw [sampMeas, measure_markovFlightInterarrival_zero_gt hm1 hlam (sub_nonneg.mpr hut.le)]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    obtain ⟨ω', hω'G, hω'0⟩ := exists_mem_of_measure_ne_zero_of_ae hPG hae_ω
    have hy_norm : ‖(c * (t - u)) • (ω'.2 0 : Euc m)‖ = c * (t - u) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hc (sub_pos.mpr hut)), norm_sph, mul_one]
    rw [show {v : Sph m | (u, (v, ω')) ∈ E₂} =
        (fun v : Sph m ↦ ‖(c * u) • (v : Euc m) + (c * (t - u)) • (ω'.2 0 : Euc m)‖ ^ 2) ⁻¹' S₂
      by ext v; simp [E₂, Φ, hu0, hut, show t - u < markovFlightInterarrival ω' 0 from hω'G],
      ← Measure.map_apply (by fun_prop) hS₂_meas, map_norm_sq_smul_add_unifSph hm (mul_pos hc hu0)
        (norm_pos_iff.mp (hy_norm.symm ▸ mul_pos hc (sub_pos.mpr hut))), hy_norm,
      show (c * u - c * (t - u)) ^ 2 = (c * (2 * u - t)) ^ 2 by ring] at hω'0
    exact hω'0
  let Q : Set (ℝ × ℝ) :=
    {q | (0 < q.1 ∧ q.1 < t) ∧ q.2 ∈ S₂ ∧ (c * (2 * q.1 - t)) ^ 2 < q.2 ∧ q.2 < (c * t) ^ 2}
  have hQ : MeasurableSet Q := (MeasurableSet.inter mlt mlt).inter
    ((hS₂_meas.preimage measurable_snd).inter (MeasurableSet.inter mlt mlt))
  have hQ_zero : ((expMeasure lam).prod volume) Q = 0 := by
    rw [measure_prod_null_left hQ]; filter_upwards [hae_K] with u huK
    by_cases hu : 0 < u ∧ u < t
    · let A_u : ℝ := (c * (2 * u - t)) ^ 2; let B_u : ℝ := 4 * (c * u) * (c * (t - u))
      have hBu : 0 < B_u := mul_pos (mul_pos (by norm_num) (mul_pos hc hu.1))
        (mul_pos hc (sub_pos.mpr hu.2))
      have hAB : A_u + B_u = (c * t) ^ 2 := by dsimp only [A_u, B_u]; ring
      let J : Set ℝ := Prod.mk u ⁻¹' Q
      have hJ : MeasurableSet J := hQ.preimage measurable_prodMk_left
      have hJ0 : ∫⁻ s in J, affineDensity A_u B_u βf s ∂volume = 0 := by
        rw [← withDensity_apply _ hJ]; exact measure_mono_null (fun _ hs ↦ hs.2.1) (huK hu)
      have hmd := measurable_affineDensity
        (ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a_beta a_beta)) A_u B_u
      have hnotJ : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ J := by
        filter_upwards [(ae_restrict_iff' hJ).mp ((lintegral_eq_zero_iff hmd).mp hJ0)]
          with s hs hmem
        have hz := hs hmem; rw [affineDensity_apply] at hz
        have hx0 : 0 < (s - A_u) / B_u := div_pos (sub_pos.mpr hmem.2.2.1) hBu
        have hx1 : (s - A_u) / B_u < 1 := (div_lt_one hBu).mpr (by linarith [hAB.symm ▸ hmem.2.2.2])
        exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr hBu.ne'))).ne'
          (ENNReal.ofReal_pos.mpr (betaPDFReal_pos hx0 hx1 ha_pos ha_pos)).ne').ne' hz
      change volume J = 0; simpa [Classical.not_not] using ae_iff.mp hnotJ
    · rw [show Prod.mk u ⁻¹' Q = ∅ from eq_empty_iff_forall_notMem.mpr fun _ hq ↦ hu hq.1,
        measure_empty]
  let J₀ : Set ℝ := S₂ ∩ Ioo 0 ((c * t) ^ 2)
  have hS₂_Ioo : volume J₀ = 0 := by
    have hnot : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ J₀ := by
      filter_upwards [(measure_prod_null_right hQ).mp hQ_zero] with s hsQ ⟨hsS, hs0, hs1⟩
      let δ : ℝ := min (t / 4) (Real.sqrt s / (2 * c))
      have hδ0 : 0 < δ := lt_min (div_pos ht (by norm_num))
        (div_pos (Real.sqrt_pos.mpr hs0) (mul_pos zero_lt_two hc))
      have hδ1 := min_le_left (t / 4) (Real.sqrt s / (2 * c))
      have hδ2 := (le_div_iff₀ (mul_pos zero_lt_two hc)).mp
        (min_le_right (t / 4) (Real.sqrt s / (2 * c)))
      have hsub : Ioo (t / 2 - δ) (t / 2) ⊆ (fun u ↦ (u, s)) ⁻¹' Q := fun u ⟨hu1, hu2⟩ ↦ by
        refine ⟨⟨by linarith, by linarith⟩, hsS, ?_, hs1⟩
        have h1 : 0 ≤ c * (t - 2 * u) := mul_nonneg hc.le (by linarith)
        have h2 : c * (t - 2 * u) < Real.sqrt s := by nlinarith
        calc (c * (2 * u - t)) ^ 2 = (c * (t - 2 * u)) ^ 2 := by ring
          _ < (Real.sqrt s) ^ 2 := pow_lt_pow_left₀ h2 h1 (by norm_num)
          _ = s := Real.sq_sqrt hs0.le
      exact expMeasure_Ioo_ne_zero hlam (by linarith) (sub_lt_self _ hδ0)
        (measure_mono_null hsub hsQ)
    change volume J₀ = 0; simpa [Classical.not_not] using ae_iff.mp hnot
  have hdiff : DifferentiableOn ℝ Real.sqrt J₀ := fun _ hs ↦
    (Real.hasDerivAt_sqrt hs.2.1.ne').differentiableAt.differentiableWithinAt
  have himg := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hS₂_Ioo
  have hsub_B₀ : B₀ ⊆ Real.sqrt '' J₀ := fun r hr ↦
    ⟨r ^ 2, ⟨by simpa [S₂, Real.sqrt_sq hr.2.1.le] using hr, sq_pos_of_pos hr.2.1,
      pow_lt_pow_left₀ hr.2.2 hr.2.1.le (by norm_num)⟩, Real.sqrt_sq hr.2.1.le⟩
  rw [Measure.restrict_apply hB_meas]; exact measure_mono_null hsub_B₀ himg

/-- Mutual equivalence on `Metric.ball 0 (c * t)`: Lebesgue `volume` restricted to the open ball is
absolutely continuous with respect to `markovFlightAbsContPart m c lam t`. -/
theorem volume_restrict_ball_absolutelyContinuous_markovFlightAbsContPart {m : ℕ} (hm : 2 ≤ m)
    {c lam t : ℝ} (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t) :
    ((volume : Measure (EuclideanSpace ℝ (Fin m))).restrict
      (Metric.ball 0 (c * t))).AbsolutelyContinuous (markovFlightAbsContPart m c lam t) := by
  have hm1 : 1 ≤ m := by omega
  have := nontrivial_euc hm1; have := isFiniteMeasure_absContPart hm1 c hlam t
  let μ_ac := markovFlightAbsContPart m c lam t
  have hpol := polar_factorization_of_ortho_invariant hm1 μ_ac
    (map_linearIsometryEquiv_markovFlightAbsContPart c lam t)
  refine Measure.AbsolutelyContinuous.mk fun Z hZ_meas hZ_ac ↦ ?_
  let Z₀ : Set (Euc m) := Z ∩ Metric.ball 0 (c * t)
  have hZ₀_meas : MeasurableSet Z₀ := hZ_meas.inter Metric.isOpen_ball.measurableSet
  let Ψ : Sph m × ℝ → Euc m := fun p ↦ p.2 • (p.1 : Euc m)
  have hΨ : Measurable Ψ := by dsimp only [Ψ]; fun_prop
  have hZ₀_ac : μ_ac Z₀ = 0 := measure_mono_null inter_subset_left hZ_ac
  rw [hpol, Measure.map_apply hΨ hZ₀_meas, measure_prod_null_left (hΨ hZ₀_meas)] at hZ₀_ac
  rw [Measure.restrict_apply hZ_meas]
  refine Measure.addHaar_eq_zero_of_ae_ray_notMem volume hZ₀_meas ?_
  rw [volume_toSphere_eq_smul_unifSph hm1]
  refine (Measure.AbsolutelyContinuous.rfl.smul_left _).ae_le ?_
  filter_upwards [hZ₀_ac] with θ hθ
  have hIoo := volume_restrict_Ioo_ac_map_norm hm hc hlam ht hθ
  rw [Measure.restrict_apply ((hΨ hZ₀_meas).preimage measurable_prodMk_left)] at hIoo
  have hsub_r : {r : ℝ | 0 < r ∧ r • (θ : Euc m) ∈ Z₀} ⊆
      Prod.mk θ ⁻¹' (Ψ ⁻¹' Z₀) ∩ Ioo 0 (c * t) := fun r ⟨hr0, hrZ⟩ ↦
    ⟨hrZ, hr0, by simpa [norm_smul, abs_of_pos hr0, norm_sph] using mem_ball_zero_iff.mp hrZ.2⟩
  exact measure_mono_null hsub_r hIoo

/-- Radon–Nikodym representation of `markovFlightAbsContPart` against Lebesgue `volume`. -/
theorem markovFlightAbsContPart_eq_withDensity_rnDeriv {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (ht : 0 < t) : markovFlightAbsContPart m c lam t =
      volume.withDensity ((markovFlightAbsContPart m c lam t).rnDeriv volume) := by
  have := isFiniteMeasure_absContPart (m := m) (by omega) c hlam t
  exact (Measure.withDensity_rnDeriv_eq _ _
    (absolutelyContinuous_markovFlightAbsContPart hm hc hlam ht)).symm

/-- Almost-everywhere strict positivity of the Radon–Nikodym derivative of `markovFlightAbsContPart`
on `Metric.ball 0 (c * t)` (`2 ≤ m`, `0 < c`, `0 < lam`, `0 < t`). -/
theorem ae_rnDeriv_markovFlightAbsContPart_pos {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).restrict (Metric.ball 0 (c * t)),
      0 < (markovFlightAbsContPart m c lam t).rnDeriv volume x := by
  let μ_ac := markovFlightAbsContPart m c lam t
  let Z : Set (Euc m) := {x | ¬0 < μ_ac.rnDeriv volume x}
  have hZ : MeasurableSet Z :=
    (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)).compl
  have hZ_ac : μ_ac Z = 0 := by
    dsimp only [μ_ac]; rw [markovFlightAbsContPart_eq_withDensity_rnDeriv hm hc hlam ht,
      withDensity_apply _ hZ]
    exact (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mpr <|
      (ae_restrict_iff' hZ).mpr <|
        Eventually.of_forall fun _ hx ↦ nonpos_iff_eq_zero.mp (not_lt.mp hx)
  rw [ae_iff]
  exact volume_restrict_ball_absolutelyContinuous_markovFlightAbsContPart hm hc hlam ht hZ_ac

/-- Existence of a measurable density `f` strictly positive on `Metric.ball 0 (c * t)` representing
`markovFlightAbsContPart` via the Heaviside cutoff `if ‖x‖ < c * t then f x else 0`. -/
theorem exists_pos_density_markovFlightAbsContPart {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) : ∃ f : EuclideanSpace ℝ (Fin m) → ℝ, Measurable f ∧
      (∀ x ∈ Metric.ball 0 (c * t), 0 < f x) ∧ markovFlightAbsContPart m c lam t =
        volume.withDensity (fun x ↦ ENNReal.ofReal (if ‖x‖ < c * t then f x else 0)) := by
  have := isFiniteMeasure_absContPart (m := m) (by omega) c hlam t
  let μ_ac := markovFlightAbsContPart m c lam t; let rn := μ_ac.rnDeriv volume
  let f : Euc m → ℝ := fun x ↦ if 0 < (rn x).toReal then (rn x).toReal else 1
  have hf_meas : Measurable f := Measurable.ite mlt
    (Measure.measurable_rnDeriv _ _).ennreal_toReal measurable_const
  refine ⟨f, hf_meas, fun _ _ ↦ ?_, ?_⟩
  · dsimp only [f]; split_ifs with h
    · exact h
    · exact zero_lt_one
  rw [markovFlightAbsContPart_eq_withDensity_rnDeriv hm hc hlam ht]; refine withDensity_congr_ae ?_
  have hae_pos := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp
    (ae_rnDeriv_markovFlightAbsContPart_pos hm hc hlam ht)
  have h0 : ∫⁻ x in (Metric.ball (0 : Euc m) (c * t))ᶜ, rn x ∂volume = 0 := by
    dsimp only [rn, μ_ac]
    rw [← withDensity_apply _ Metric.isOpen_ball.measurableSet.compl,
      ← markovFlightAbsContPart_eq_withDensity_rnDeriv hm hc hlam ht, markovFlightAbsContPart_def,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl, compl_inter_self,
      measure_empty]
  have hae_compl := (ae_restrict_iff' Metric.isOpen_ball.measurableSet.compl).mp
    ((lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp h0)
  filter_upwards [hae_pos, hae_compl, Measure.rnDeriv_ne_top μ_ac volume] with x hpos hcompl htop
  change rn x = ENNReal.ofReal (if ‖x‖ < c * t then f x else 0)
  by_cases hx : ‖x‖ < c * t
  · have htr : 0 < (rn x).toReal := ENNReal.toReal_pos (hpos (mem_ball_zero_iff.mpr hx)).ne' htop
    simp only [hx, ↓reduceIte, f, htr]; exact (ENNReal.ofReal_toReal htop).symm
  · simp only [hx, ↓reduceIte, ENNReal.ofReal_zero]
    exact hcompl fun hb ↦ hx (mem_ball_zero_iff.mp hb)

private lemma law_eq_singular_add_withDensity {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) : markovRandomFlightLaw m c lam t =
      markovFlightSingularPart m c lam t +
        volume.withDensity ((markovFlightAbsContPart m c lam t).rnDeriv volume) := by
  rw [← markovFlightAbsContPart_eq_withDensity_rnDeriv hm hc hlam ht,
    markovRandomFlightLaw_eq_add hc.le lam ht.le]

/-- Identification of `(markovRandomFlightLaw m c lam t).singularPart volume` with
`markovFlightSingularPart m c lam t` (`2 ≤ m`, `0 < c`, `0 < lam`, `0 < t`). -/
theorem singularPart_markovRandomFlightLaw {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) : (markovRandomFlightLaw m c lam t).singularPart volume =
      markovFlightSingularPart m c lam t :=
  (Measure.eq_singularPart (Measure.measurable_rnDeriv _ _)
    (mutuallySingular_markovFlightSingularPart_volume (by omega) c lam t)
    (law_eq_singular_add_withDensity hm hc hlam ht)).symm

/-- Identification of `volume.withDensity ((markovRandomFlightLaw m c lam t).rnDeriv volume)` with
`markovFlightAbsContPart m c lam t` (`2 ≤ m`, `0 < c`, `0 < lam`, `0 < t`). -/
theorem withDensity_rnDeriv_markovRandomFlightLaw {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) :
    volume.withDensity ((markovRandomFlightLaw m c lam t).rnDeriv volume) =
      markovFlightAbsContPart m c lam t := by
  symm; rw [markovFlightAbsContPart_eq_withDensity_rnDeriv hm hc hlam ht]
  exact Measure.eq_withDensity_rnDeriv (Measure.measurable_rnDeriv _ _)
    (mutuallySingular_markovFlightSingularPart_volume (by omega) c lam t)
    (law_eq_singular_add_withDensity hm hc hlam ht)

/-- Almost-everywhere agreement of `(markovRandomFlightLaw m c lam t).rnDeriv volume` and
`(markovFlightAbsContPart m c lam t).rnDeriv volume` (`2 ≤ m`, `0 < c`, `0 < lam`, `0 < t`). -/
theorem rnDeriv_markovRandomFlightLaw_ae_eq {m : ℕ} (hm : 2 ≤ m) {c lam t : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (ht : 0 < t) : (markovRandomFlightLaw m c lam t).rnDeriv volume =ᵐ[volume]
      (markovFlightAbsContPart m c lam t).rnDeriv volume :=
  (Measure.eq_rnDeriv (Measure.measurable_rnDeriv _ _)
    (mutuallySingular_markovFlightSingularPart_volume (by omega) c lam t)
    (law_eq_singular_add_withDensity hm hc hlam ht)).symm

end Papers.arxiv_2311_08102
end
