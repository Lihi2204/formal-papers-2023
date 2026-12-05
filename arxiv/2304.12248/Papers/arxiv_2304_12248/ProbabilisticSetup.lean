module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, and János Tóth, "MAC, a novel stochastic
optimization method", arXiv:2304.12248 (v1), https://arxiv.org/abs/2304.12248v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_12248/README.md. -/

public import Papers.arxiv_2304_12248.Defs
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw

/-!
# Probabilistic Setup and Pathwise Convergence of the MAC Algorithm

This module establishes the measure-theoretic support, strong law of large numbers hitting-density
estimates, compact unique-minimizer sublevel gaps, step-1 concentration, and deterministic pathwise
cumulative uniform-in-step convergence for the Mean And Covariance (MAC) stochastic optimization
algorithm (`arXiv:2304.12248v1`).

## Main declarations

- `ae_forall_mem_macBall_of_hasLaw`: almost-sure containment of a countable i.i.d. sample sequence
  in `macBall d T`.
- `ae_slln_hit_ball`, `ae_frequently_hit_ball_of_iIndepFun`, `ae_forall_pos_exists_lower_density`,
  `ae_forall_pos_exists_lower_density_fin`: SLLN empirical hitting-frequency convergence and
  simultaneous positive lower asymptotic density on all open balls around a support point.
- `exists_sublevel_gap_of_unique_min`, `exists_sublevel_gap_of_affine_unique_min`: quantitative
  sublevel gaps away from a unique compact minimizer.
- `tendsto_mac_stepOne_of_path`: deterministic pathwise convergence of step-1 iterates `macMean`
  and `macCovSqrt` along `(atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)`.
- `eventually_mac_cumulative_uniform_of_path`, `tendsto_mac_cumulative_of_path`: uniform-in-step
  invariant containment in `D` and pathwise convergence of cumulative MAC iterates `(u_k, U_k)`
  along `(atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)`.

## Source correspondence

- Section 2.2 (Theorem `\ref{thm:convbounded}`, Eq. `\ref{eq:finsupprt}`, Eq. `\ref{eq:expconv}`,
  Eq. `\ref{eq:varconv}`) of `arXiv:2304.12248v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2304_12248

section SupportAndSLLN

private lemma measureReal_ball_pos_of_mem_support {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) {ε : ℝ} (hε : 0 < ε) :
    0 < ν.real (Metric.ball x ε) := by
  have hpos : 0 < ν (Metric.ball x ε) :=
    (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hε)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top ν _)

/-- If `ν (macBall d T) = 1` and each `ξ i` has law `ν` under `P`, then `P`-almost surely
`ξ i ω ∈ macBall d T` holds simultaneously for all `i : ι` (`[Countable ι]`). -/
theorem ae_forall_mem_macBall_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Countable ι] {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] {T : ℝ}
    (hν_ball : ν (macBall d T) = 1) (ξ : ι → Ω → EuclideanSpace ℝ (Fin d))
    (hξ_law : ∀ i, HasLaw (ξ i) ν P) :
    ∀ᵐ ω ∂P, ∀ i : ι, ξ i ω ∈ macBall d T := by
  have hmeas : MeasurableSet (macBall d T) := (isCompact_macBall d T).isClosed.measurableSet
  have hcompl_nu : ν (macBall d T)ᶜ = 0 := by
    rw [measure_compl hmeas (measure_ne_top ν _), measure_univ, hν_ball, tsub_self]
  refine ae_all_iff.mpr fun i ↦ ?_
  rw [ae_iff]
  have heq : {ω : Ω | ¬ ξ i ω ∈ macBall d T} = {ω : Ω | ξ i ω ∉ macBall d T} := rfl
  rw [heq, (hξ_law i).measure_eq hmeas.compl]
  exact hcompl_nu

/-- Strong law of large numbers for the ball-hitting indicator
`(Metric.ball x₀ ε).indicator 1 ∘ ξ i` of an i.i.d. sequence `ξ`. -/
theorem ae_slln_hit_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) ν P) (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ i ∈ Finset.range M,
        (Metric.ball x₀ ε).indicator (fun _ ↦ (1 : ℝ)) (ξ i ω))
      atTop (𝓝 (ν.real (Metric.ball x₀ ε))) := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := (Metric.ball x₀ ε).indicator (fun _ ↦ (1 : ℝ))
  have hF_meas : Measurable F := measurable_const.indicator Metric.isOpen_ball.measurableSet
  let X : ℕ → Ω → ℝ := fun i ω ↦ F (ξ i ω)
  have hX_int : Integrable (X 0) P := by
    refine Integrable.of_bound
      (hF_meas.comp_aemeasurable (hξ_law 0).aemeasurable).aestronglyMeasurable 1 ?_
    refine ae_of_all P fun ω ↦ ?_
    by_cases hmem : ξ 0 ω ∈ Metric.ball x₀ ε <;> simp [X, F, hmem]
  have hX_indep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j) :=
    fun _ _ hij ↦ (hξ_indep.comp (fun _ ↦ F) (fun _ ↦ hF_meas)).indepFun hij
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P :=
    fun i ↦ ((hξ_law i).identDistrib (hξ_law 0)).comp hF_meas
  have hX_mean : P[X 0] = ν.real (Metric.ball x₀ ε) := by
    change P[F ∘ ξ 0] = ν.real (Metric.ball x₀ ε)
    rw [(hξ_law 0).integral_comp hF_meas.aestronglyMeasurable]
    have hF1 : F = (Metric.ball x₀ ε).indicator 1 := rfl
    rw [hF1]
    exact integral_indicator_one Metric.isOpen_ball.measurableSet
  filter_upwards [ProbabilityTheory.strong_law_ae X hX_int hX_indep hX_ident] with ω hω
  simpa [X, F, smul_eq_mul, hX_mean] using hω

/-- For any open ball `Metric.ball x₀ ε` (`ε > 0`) centered at `x₀ ∈ ν.support`, the empirical
hitting frequency converges almost surely to `ν.real (Metric.ball x₀ ε) > 0`, giving a positive
asymptotic lower density. -/
theorem ae_frequently_hit_ball_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ i, HasLaw (ξ i) ν P)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ ν.support) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ M : ℕ in atTop,
      δ * (M : ℝ) ≤
        ((@Finset.filter _ (fun i ↦ ξ i ω ∈ Metric.ball x₀ ε) (Classical.decPred _)
          (Finset.range M)).card : ℝ) := by
  have hpos : 0 < ν.real (Metric.ball x₀ ε) :=
    measureReal_ball_pos_of_mem_support hx₀ hε
  filter_upwards [ae_slln_hit_ball ξ hξ_indep hξ_law x₀ ε] with ω hω
  refine ⟨ν.real (Metric.ball x₀ ε) / 2, half_pos hpos, ?_⟩
  have hev_lt : ∀ᶠ M : ℕ in atTop, ν.real (Metric.ball x₀ ε) / 2 <
      (M : ℝ)⁻¹ * ∑ i ∈ Finset.range M,
        (Metric.ball x₀ ε).indicator (fun _ ↦ (1 : ℝ)) (ξ i ω) :=
    (tendsto_order.1 hω).1 _ (half_lt_self hpos)
  filter_upwards [hev_lt, eventually_ge_atTop 1] with M hM hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM1)
  have hsum : ∑ i ∈ Finset.range M,
      (Metric.ball x₀ ε).indicator (fun _ ↦ (1 : ℝ)) (ξ i ω) =
      ((@Finset.filter _ (fun i ↦ ξ i ω ∈ Metric.ball x₀ ε) (Classical.decPred _)
        (Finset.range M)).card : ℝ) := by
    rw [@Finset.card_filter _ _ (Classical.decPred _), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : ξ i ω ∈ Metric.ball x₀ ε <;> simp [hmem]
  rw [hsum] at hM
  have hmul := mul_le_mul_of_nonneg_right hM.le hM_pos.le
  rwa [mul_right_comm, inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul

/-- Simultaneous countable-radii hitting lemma: `P`-almost surely, for every `ε > 0`, the sample
path `ξ · ω` hits `Metric.ball x₀ ε` with strictly positive lower asymptotic density. -/
theorem ae_forall_pos_exists_lower_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ i, HasLaw (ξ i) ν P)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ ν.support) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ M : ℕ in atTop,
      δ * (M : ℝ) ≤
        ((@Finset.filter _ (fun i ↦ ξ i ω ∈ Metric.ball x₀ ε) (Classical.decPred _)
          (Finset.range M)).card : ℝ) := by
  let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hcount : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ M : ℕ in atTop,
      δ * (M : ℝ) ≤
        ((@Finset.filter _ (fun i ↦ ξ i ω ∈ Metric.ball x₀ (r k)) (Classical.decPred _)
          (Finset.range M)).card : ℝ) :=
    ae_all_iff.mpr fun k ↦
      ae_frequently_hit_ball_of_iIndepFun ξ hξ_indep hξ_law hx₀ (by positivity)
  filter_upwards [hcount] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ, hδ_pos, hδ_ev⟩ := hω k
  refine ⟨δ, hδ_pos, hδ_ev.mono fun M hM ↦ hM.trans ?_⟩
  refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, Metric.ball_subset_ball hk.le hi.2⟩

private lemma card_filter_fin_eq_card_filter_range (M : ℕ) (p : ℕ → Prop)
    (d₁ : DecidablePred fun i : Fin M ↦ p i.1) (d₂ : DecidablePred p) :
    (@Finset.filter (Fin M) (fun i ↦ p i.1) d₁ Finset.univ).card =
      (@Finset.filter ℕ p d₂ (Finset.range M)).card := by
  have himg : (@Finset.filter (Fin M) (fun i ↦ p i.1) d₁ Finset.univ).image Fin.val =
      @Finset.filter ℕ p d₂ (Finset.range M) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨⟨i, hiM⟩, hi, h⟩ ↦ h ▸ ⟨hiM, hi⟩, fun ⟨hn, hp⟩ ↦ ⟨⟨n, hn⟩, hp, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ Fin.val_injective]

/-- `Fin`-indexed version of `ae_forall_pos_exists_lower_density`. -/
theorem ae_forall_pos_exists_lower_density_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ i, HasLaw (ξ i) ν P)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ ν.support) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ M : ℕ in atTop,
      δ * (M : ℝ) ≤
        ((@Finset.filter (Fin M) (fun i ↦ ξ i.1 ω ∈ Metric.ball x₀ ε) (Classical.decPred _)
          Finset.univ).card : ℝ) := by
  filter_upwards [ae_forall_pos_exists_lower_density ξ hξ_indep hξ_law hx₀] with ω hω ε hε
  obtain ⟨δ, hδ_pos, hδ_ev⟩ := hω ε hε
  refine ⟨δ, hδ_pos, hδ_ev.mono fun M hM ↦ ?_⟩
  rw [card_filter_fin_eq_card_filter_range M (fun i ↦ ξ i ω ∈ Metric.ball x₀ ε)
    (Classical.decPred _) (Classical.decPred _)]
  exact hM

end SupportAndSLLN

/-! ### Sublevel gaps and step-1 pathwise concentration -/

section SublevelGapAndStepOne

private lemma exists_sublevel_gap_aux {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : Continuous φ) {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : ContinuousOn Q (φ '' K))
    {xBar : EuclideanSpace ℝ (Fin d)} (hmin : macGlobalMins K (fun x ↦ Q (φ x)) = {xBar})
    {r : ℝ} (hr : 0 < r) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ x ∈ K, r ≤ ‖φ x - φ xBar‖ → Q (φ xBar) + Δ ≤ Q (φ x) := by
  have hxBar_mem : xBar ∈ macGlobalMins K (fun x ↦ Q (φ x)) := by
    rw [hmin]; exact Set.mem_singleton xBar
  rw [mem_macGlobalMins_iff] at hxBar_mem
  let K' : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ K | r ≤ ‖φ x - φ xBar‖}
  have hK'_comp : IsCompact K' :=
    hK.inter_right (isClosed_le continuous_const ((hφ.sub continuous_const).norm))
  by_cases hne : K'.Nonempty
  · have hQφ : ContinuousOn (fun x ↦ Q (φ x)) K' :=
      (hQ.comp hφ.continuousOn (Set.mapsTo_image φ K)).mono fun _ hx ↦ hx.1
    obtain ⟨x₀, hx₀, hx₀_min⟩ := hK'_comp.exists_isMinOn hne hQφ
    have hx₀_ne : x₀ ≠ xBar := fun hEq ↦ by
      have hfar := hx₀.2
      rw [hEq, sub_self, norm_zero] at hfar
      linarith
    have hlt : Q (φ xBar) < Q (φ x₀) := by
      by_contra hle
      push Not at hle
      have hx₀_min_all : x₀ ∈ macGlobalMins K (fun x ↦ Q (φ x)) :=
        mem_macGlobalMins_iff.mpr ⟨hx₀.1, fun y hy ↦ hle.trans (hxBar_mem.2 y hy)⟩
      rw [hmin, Set.mem_singleton_iff] at hx₀_min_all
      exact hx₀_ne hx₀_min_all
    exact ⟨Q (φ x₀) - Q (φ xBar), sub_pos.mpr hlt, fun x hxK hfar ↦ by
      have hle : Q (φ x₀) ≤ Q (φ x) := hx₀_min ⟨hxK, hfar⟩
      linarith⟩
  · exact ⟨1, zero_lt_one, fun x hxK hfar ↦ False.elim (hne ⟨x, hxK, hfar⟩)⟩

/-- If `Q` is continuous on a compact set `K` with unique global minimizer `xStar`, then outside
any open ball `Metric.ball xStar r` (`r > 0`) the objective `Q` exceeds `Q xStar` by a strictly
positive margin `Δ > 0`. -/
theorem exists_sublevel_gap_of_unique_min {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : ContinuousOn Q K)
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : macGlobalMins K Q = {xStar})
    {r : ℝ} (hr : 0 < r) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ y ∈ K, r ≤ ‖y - xStar‖ → Q xStar + Δ ≤ Q y := by
  have hQid : ContinuousOn Q (id '' K) := by simpa only [Set.image_id] using hQ
  exact exists_sublevel_gap_aux hK continuous_id hQid hmin hr

/-- Affine-image version of `exists_sublevel_gap_of_unique_min` on `macBall d T`. -/
theorem exists_sublevel_gap_of_affine_unique_min {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ : ContinuousOn Q ((fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T))
    {xBar : EuclideanSpace ℝ (Fin d)}
    (hmin : macGlobalMins (macBall d T)
      (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar})
    {r : ℝ} (hr : 0 < r) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ x ∈ macBall d T,
      r ≤ ‖(u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) -
        (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)‖ →
      Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar) + Δ ≤
        Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) := by
  have hcomp : IsCompact (macBall d T) := by
    rw [macBall_eq_closedBall d hT]
    exact isCompact_closedBall 0 (Real.sqrt T)
  have hφ : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) :=
    continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) U₀).continuous
  exact exists_sublevel_gap_aux hcomp hφ hQ hmin hr

private lemma mac_stepOne_sample_eq {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β) (N : ℕ) (g : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    macSamplePoints Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ 1 i =
      u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ i) := by
  rw [macSamplePoints_succ, macAlpha_zero_step hsched N]
  simp [macMean_zero, macCovSqrt_zero]

private lemma tendsto_const_mul_exp_neg_linear {c a M b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun g : ℝ ↦ c * Real.exp (-((g * a - M) * b))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun g : ℝ ↦ (g * a - M) * b) atTop atTop :=
    ((tendsto_id.atTop_mul_const ha).atTop_add tendsto_const_nhds).atTop_mul_const hb
  have hexp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  simpa only [Function.comp_def, mul_zero] using hexp.const_mul c

private lemma mac_step_concentration {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    {α : ℕ → ℕ} {γ : ℕ → ℝ} {u₀ : EuclideanSpace ℝ (Fin d)}
    {U₀ : Matrix (Fin d) (Fin d) ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin d)}
    (m : ℕ) [NeZero (α (m + 1))] (xStar : EuclideanSpace ℝ (Fin d))
    {r R q₀ q₁ : ℝ} (hγ : 0 ≤ γ (m + 1)) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hball : ∀ i : Fin (α (m + 1)),
      ‖macSamplePoints Q α γ u₀ U₀ ξ (m + 1) i - xStar‖ ≤ R)
    {u : Finset (Fin (α (m + 1)))} (hu : u.Nonempty)
    (hlow : ∀ j ∈ u, Q (macSamplePoints Q α γ u₀ U₀ ξ (m + 1) j) ≤ q₀)
    (hhigh : ∀ i : Fin (α (m + 1)),
      r ≤ ‖macSamplePoints Q α γ u₀ U₀ ξ (m + 1) i - xStar‖ →
        q₁ ≤ Q (macSamplePoints Q α γ u₀ U₀ ξ (m + 1) i)) :
    ‖macMean Q α γ u₀ U₀ ξ (m + 1) - xStar‖ ≤
        r + ((α (m + 1) : ℝ) / (u.card : ℝ)) * Real.exp (-(γ (m + 1) * (q₁ - q₀))) * R ∧
      ‖macCovSqrt Q α γ u₀ U₀ ξ (m + 1)‖ ^ 2 ≤
        r ^ 2 + ((α (m + 1) : ℝ) / (u.card : ℝ)) * Real.exp (-(γ (m + 1) * (q₁ - q₀))) *
          R ^ 2 := by
  let pts : Fin (α (m + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ macSamplePoints Q α γ u₀ U₀ ξ (m + 1) i
  refine ⟨?_, ?_⟩
  · rw [macMean_succ]
    exact WeightedCovariance.norm_softminPoint_sub_le Q xStar hγ hr hR pts hball hu hlow hhigh
  · rw [macCovSqrt_succ]
    exact WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt_le Q xStar hγ hr hR pts hball
      hu hlow hhigh

/-- Deterministic pathwise convergence of the step-1 MAC mean `macMean ... 1` and covariance
square root `macCovSqrt ... 1` along `(atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)`. -/
theorem tendsto_mac_stepOne_of_path {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1))
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ : ContinuousOn Q ((fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T))
    {xBar : EuclideanSpace ℝ (Fin d)}
    (hmin : macGlobalMins (macBall d T)
      (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar})
    {ξ : ℕ → EuclideanSpace ℝ (Fin d)} (hball : ∀ i : ℕ, ξ i ∈ macBall d T)
    (hhit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ M : ℕ in atTop,
      δ * (M : ℝ) ≤
        ((@Finset.filter _ (fun i ↦ ξ i ∈ Metric.ball xBar ε) (Classical.decPred _)
          (Finset.range M)).card : ℝ)) :
    Tendsto
        (fun p : ℕ × ℝ ↦ macMean Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ ξ 1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℝ ↦ macCovSqrt Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ ξ 1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x
  let xStar : EuclideanSpace ℝ (Fin d) := φ xBar
  have hxBar_mem : xBar ∈ macBall d T := by
    have hmem : xBar ∈ macGlobalMins (macBall d T) (fun x ↦ Q (φ x)) := by
      rw [hmin]; exact Set.mem_singleton xBar
    exact (mem_macGlobalMins_iff.mp hmem).1
  have hxBar_norm : ‖xBar‖ ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (mem_macBall_iff.mp hxBar_mem)
  let R : ℝ := 2 * ‖U₀‖ * Real.sqrt T
  have hR_nonneg : 0 ≤ R := by positivity
  have hφ_bound : ∀ i : ℕ, ‖φ (ξ i) - xStar‖ ≤ R := fun i ↦ by
    have hsub : φ (ξ i) - xStar = Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ i - xBar) := by
      simp only [φ, xStar, map_sub]; abel
    have hξ_norm : ‖ξ i‖ ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (mem_macBall_iff.mp (hball i))
    rw [hsub]
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ i - xBar)‖
        ≤ ‖U₀‖ * ‖ξ i - xBar‖ := WeightedCovariance.norm_toEuclideanCLM_le_frobenius U₀ _
      _ ≤ ‖U₀‖ * (‖ξ i‖ + ‖xBar‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg U₀)
      _ ≤ ‖U₀‖ * (Real.sqrt T + Real.sqrt T) :=
            mul_le_mul_of_nonneg_left (add_le_add hξ_norm hxBar_norm) (norm_nonneg U₀)
      _ = R := by simp only [R]; ring
  have hQφ_cont : ContinuousOn (fun x ↦ Q (φ x)) (macBall d T) :=
    hQ.comp (continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) U₀).continuous).continuousOn
      (Set.mapsTo_image φ (macBall d T))
  have hboth : ∀ η : ℝ, 0 < η →
      ∀ᶠ p : ℕ × ℝ in (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ),
        ‖macMean Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ ξ 1 - xStar‖ < η ∧
          ‖macCovSqrt Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ ξ 1‖ < η := by
    intro η hη
    let r : ℝ := η / 3
    have hr_pos : 0 < r := by positivity
    obtain ⟨Δ, hΔ_pos, hΔ⟩ := exists_sublevel_gap_of_affine_unique_min hT hQ hmin hr_pos
    obtain ⟨ε, hε_pos, hε⟩ :=
      Metric.continuousWithinAt_iff.mp (hQφ_cont xBar hxBar_mem) (Δ / 2) (half_pos hΔ_pos)
    obtain ⟨δ, hδ_pos, hδ_ev⟩ := hhit ε hε_pos
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hδ_ev
    have hγ1_pos : (0 : ℝ) < (γ 1 (β 1) : ℝ) := Nat.cast_pos.mpr hγ1
    have htail_lim : Tendsto
        (fun g : ℝ ↦ (1 / δ) * Real.exp (-((g * (Δ / 2) - 0) * (γ 1 (β 1) : ℝ)))) atTop
        (𝓝 0) :=
      tendsto_const_mul_exp_neg_linear (half_pos hΔ_pos) hγ1_pos
    have h1 : ∀ᶠ g : ℝ in atTop,
        (1 / δ) * Real.exp (-((g * (Δ / 2) - 0) * (γ 1 (β 1) : ℝ))) * R < η / 3 :=
      (tendsto_order.1 (by simpa only [zero_mul] using htail_lim.mul_const R)).2 _ (by positivity)
    have h2 : ∀ᶠ g : ℝ in atTop,
        (1 / δ) * Real.exp (-((g * (Δ / 2) - 0) * (γ 1 (β 1) : ℝ))) * R ^ 2 < η ^ 2 / 2 :=
      (tendsto_order.1 (by simpa only [zero_mul] using htail_lim.mul_const (R ^ 2))).2 _
        (by positivity)
    obtain ⟨g₀, hg₀⟩ := eventually_atTop.mp (h1.and (h2.and (eventually_ge_atTop (0 : ℝ))))
    refine eventually_of_mem
      (Filter.prod_mem_prod (Ici_mem_atTop (max 1 M₀)) (Ici_mem_atTop g₀)) ?_
    rintro ⟨N, g⟩ ⟨hN, hg⟩
    have hN1 : 1 ≤ N := (le_max_left 1 M₀).trans hN
    have hα_pos : 0 < macAlpha α β N 1 :=
      macAlpha_pos hsched (Nat.succ_le_iff.mp hN1) hα1 le_rfl
    have : NeZero (macAlpha α β N 1) := ⟨hα_pos.ne'⟩
    have hM_ge : M₀ ≤ macAlpha α β N 1 := by
      rw [macAlpha_apply]
      exact ((le_max_right 1 M₀).trans hN).trans (Nat.le_mul_of_pos_right N hα1)
    have hg_prop := hg₀ g hg
    have hγ_nonneg : 0 ≤ macGamma γ β g 1 := by
      rw [macGamma_apply]; exact mul_nonneg hg_prop.2.2 (Nat.cast_nonneg _)
    let u : Finset (Fin (macAlpha α β N 1)) :=
      @Finset.filter _ (fun i ↦ ξ i.1 ∈ Metric.ball xBar ε) (Classical.decPred _) Finset.univ
    have hu_card_ge : δ * (macAlpha α β N 1 : ℝ) ≤ (u.card : ℝ) := by
      have hcard_eq := card_filter_fin_eq_card_filter_range (macAlpha α β N 1)
        (fun i ↦ ξ i ∈ Metric.ball xBar ε) (Classical.decPred _) (Classical.decPred _)
      change δ * (macAlpha α β N 1 : ℝ) ≤ _
      rw [hcard_eq]
      exact hM₀ (macAlpha α β N 1) hM_ge
    have hu_card_pos : (0 : ℝ) < (u.card : ℝ) :=
      lt_of_lt_of_le (mul_pos hδ_pos (Nat.cast_pos.mpr hα_pos)) hu_card_ge
    have hu_ne : u.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hu_card_pos)
    have hratio : (macAlpha α β N 1 : ℝ) / (u.card : ℝ) ≤ 1 / δ := by
      rw [div_le_div_iff₀ hu_card_pos hδ_pos, one_mul]
      simpa only [mul_comm] using hu_card_ge
    have hconc := mac_step_concentration Q 0 xStar hγ_nonneg hr_pos.le hR_nonneg
      (fun i ↦ by rw [mac_stepOne_sample_eq Q hsched N g u₀ U₀ ξ i.1]; exact hφ_bound i.1)
      hu_ne
      (fun j hj ↦ by
        rw [mac_stepOne_sample_eq Q hsched N g u₀ U₀ ξ j.1]
        have hj_ball : ξ j.1 ∈ Metric.ball xBar ε :=
          (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ j).mp hj |>.2
        have hdist := hε (hball j.1) (by simpa only [Metric.mem_ball] using hj_ball)
        have hle : Q (φ (ξ j.1)) - Q (φ xBar) ≤ Δ / 2 :=
          (le_abs_self _).trans (by simpa only [Real.dist_eq] using hdist.le)
        change Q (φ (ξ j.1)) ≤ Q xStar + Δ / 2
        dsimp only [xStar]
        linarith)
      (fun i hi ↦ by
        rw [mac_stepOne_sample_eq Q hsched N g u₀ U₀ ξ i.1] at hi ⊢
        exact hΔ (ξ i.1) (hball i.1) hi)
    have hexp_eq :
        Real.exp (-(macGamma γ β g 1 * ((Q xStar + Δ) - (Q xStar + Δ / 2)))) =
          Real.exp (-((g * (Δ / 2) - 0) * (γ 1 (β 1) : ℝ))) := by
      rw [macGamma_apply]; congr 2; ring
    have hmean_lt :
        ‖macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ 1 - xStar‖ < η := by
      have hle : ‖macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ 1 - xStar‖ ≤
          r + (1 / δ) * Real.exp (-((g * (Δ / 2) - 0) * (γ 1 (β 1) : ℝ))) * R := by
        refine hconc.1.trans ?_
        rw [hexp_eq]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le) hR_nonneg)
      have ht1 := hg_prop.1
      dsimp only [r] at hle
      linarith
    have hcov_lt :
        ‖macCovSqrt Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ 1‖ < η := by
      have hle : ‖macCovSqrt Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ 1‖ ^ 2 ≤
          r ^ 2 + (1 / δ) * Real.exp (-((g * (Δ / 2) - 0) * (γ 1 (β 1) : ℝ))) * R ^ 2 := by
        refine hconc.2.trans ?_
        rw [hexp_eq]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le) (sq_nonneg R))
      have ht2 := hg_prop.2.1
      have hr_sq : r ^ 2 < η ^ 2 / 2 := by dsimp only [r]; nlinarith [sq_pos_of_pos hη]
      have hsq_lt : ‖macCovSqrt Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ 1‖ ^ 2 < η ^ 2 := by
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hη.le hsq_lt
    exact ⟨hmean_lt, hcov_lt⟩
  refine ⟨Metric.tendsto_nhds.mpr fun η hη ↦ ?_, Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
  · filter_upwards [hboth η hη] with p hp; simpa only [dist_eq_norm] using hp.1
  · filter_upwards [hboth η hη] with p hp; simpa only [dist_zero_right] using hp.2

end SublevelGapAndStepOne

/-! ### Deterministic pathwise cumulative MAC uniform-in-`n` convergence -/

section CumulativeConvergence

/-- Uniform-in-step (`k ≥ 1`) invariant containment and quantitative `η`-ball convergence for the
cumulative MAC algorithm along a deterministic hitting path `ξ`. -/
theorem eventually_mac_cumulative_uniform_of_path {d : ℕ} {T : ℝ}
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1))
    (hsched_rate : ∃ C > 0, ∃ M ≥ 0, ∀ n : ℕ,
      (α n (β n) : ℝ) ≤ C * Real.exp (M * (γ n (β n) : ℝ)))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : ContinuousOn Q D)
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ}
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)}
    (hint : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar ∈ interior D)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar})
    {ξ : ℕ → EuclideanSpace ℝ (Fin d)} (hball : ∀ i : ℕ, ξ i ∈ macBall d T)
    (hhit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ M : ℕ in atTop,
      δ * (M : ℝ) ≤
        ((@Finset.filter _ (fun i ↦ ξ i ∈ Metric.ball xBar ε) (Classical.decPred _)
          (Finset.range M)).card : ℝ))
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∃ g₀ : ℝ, 1 ≤ N₀ ∧ 0 ≤ g₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ g : ℝ, g₀ ≤ g → ∀ k : ℕ, 1 ≤ k →
        (∀ i : ℕ, i < macAlpha α β N k →
          macSamplePoints Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ k i ∈ D) ∧
        macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ k ∈ D ∧
        ‖macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ k -
          (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)‖ < η ∧
        ‖macCovSqrt Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ k‖ < η := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x
  let xStar : EuclideanSpace ℝ (Fin d) := φ xBar
  have hD_nhds : D ∈ 𝓝 xStar := mem_interior_iff_mem_nhds.mp hint
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hD_nhds
  obtain ⟨R_D, hR_D⟩ := hD_comp.isBounded.subset_closedBall xStar
  let R : ℝ := max R_D 1
  have hR_nonneg : 0 ≤ R := zero_le_one.trans (le_max_right R_D 1)
  have hD_bound : ∀ y ∈ D, ‖y - xStar‖ ≤ R := fun y hy ↦ by
    have hdy : dist y xStar ≤ R_D := hR_D hy
    rw [dist_eq_norm] at hdy
    exact hdy.trans (le_max_left R_D 1)
  let T₁ : ℝ := max T 1
  have hsqrtT₁_one : 1 ≤ Real.sqrt T₁ := Real.one_le_sqrt.mpr (le_max_right T 1)
  have hsqrtT₁_pos : 0 < Real.sqrt T₁ := zero_lt_one.trans_le hsqrtT₁_one
  have hξ_norm : ∀ i : ℕ, ‖ξ i‖ ≤ Real.sqrt T₁ := fun i ↦
    Real.le_sqrt_of_sq_le ((mem_macBall_iff.mp (hball i)).trans (le_max_left T 1))
  let r : ℝ := min (η / 3) (ρ₀ / (4 * Real.sqrt T₁))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_eta : r ≤ η / 3 := min_le_left _ _
  have hr_rho : r ≤ ρ₀ / (4 * Real.sqrt T₁) := min_le_right _ _
  have hr_rho4 : r ≤ ρ₀ / 4 := by
    refine hr_rho.trans (div_le_div_of_nonneg_left hρ₀_pos.le (by norm_num) ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrtT₁_one (by norm_num : (0 : ℝ) ≤ 4)
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := exists_sublevel_gap_of_unique_min hD_comp hQ hmin hr_pos
  have hQφ_at : ContinuousAt (fun x ↦ Q (φ x)) xBar :=
    ContinuousAt.comp (g := Q) (f := φ) (hQ.continuousAt hD_nhds)
      (continuousAt_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) U₀).continuous.continuousAt)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hQφ_at (Δ / 2) (half_pos hΔ_pos)
  obtain ⟨δ, hδ_pos, hδ_ev⟩ := hhit ε hε_pos
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hδ_ev
  obtain ⟨C, hC_pos, M, _, hrate⟩ := hsched_rate
  let tail1Bound : ℝ := min (η / 3) (ρ₀ / 4)
  let tail2Bound : ℝ := min (η ^ 2 / 2) ((ρ₀ / (2 * Real.sqrt T₁)) ^ 2 / 2)
  have ht1_pos : 0 < tail1Bound := lt_min (by positivity) (by positivity)
  have ht2_pos : 0 < tail2Bound := lt_min (by positivity) (by positivity)
  let c₀ : ℝ := C / (δ * (α 1 (β 1) : ℝ))
  have hα1_pos : (0 : ℝ) < (α 1 (β 1) : ℝ) := Nat.cast_pos.mpr hα1
  have hγ1_pos : (0 : ℝ) < (γ 1 (β 1) : ℝ) := Nat.cast_pos.mpr hγ1
  have hc₀_pos : 0 < c₀ := div_pos hC_pos (mul_pos hδ_pos hα1_pos)
  have hdecay_lim : Tendsto
      (fun g : ℝ ↦ c₀ * Real.exp (-((g * (Δ / 2) - M) * (γ 1 (β 1) : ℝ)))) atTop (𝓝 0) :=
    tendsto_const_mul_exp_neg_linear (half_pos hΔ_pos) hγ1_pos
  have ha : ∀ᶠ g : ℝ in atTop, M ≤ g * (Δ / 2) :=
    (tendsto_atTop.mp (tendsto_id.atTop_mul_const (half_pos hΔ_pos))) M
  have hc : ∀ᶠ g : ℝ in atTop,
      c₀ * Real.exp (-((g * (Δ / 2) - M) * (γ 1 (β 1) : ℝ))) * R ≤ tail1Bound :=
    (tendsto_order.1 (by simpa only [zero_mul] using hdecay_lim.mul_const R)).2 _ ht1_pos |>.mono
      fun _ h ↦ h.le
  have hd : ∀ᶠ g : ℝ in atTop,
      c₀ * Real.exp (-((g * (Δ / 2) - M) * (γ 1 (β 1) : ℝ))) * R ^ 2 ≤ tail2Bound :=
    (tendsto_order.1 (by simpa only [zero_mul] using hdecay_lim.mul_const (R ^ 2))).2 _
      ht2_pos |>.mono fun _ h ↦ h.le
  obtain ⟨g₀, hg₀⟩ := eventually_atTop.mp (ha.and ((eventually_ge_atTop (0 : ℝ)).and (hc.and hd)))
  refine ⟨max 1 m₀, max 0 g₀, le_max_left 1 m₀, le_max_left 0 g₀, fun N hN g hg k hk ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 m₀).trans hN
  have hg_prop := hg₀ g ((le_max_right 0 g₀).trans hg)
  have hM1_ge : m₀ ≤ macAlpha α β N 1 := by
    rw [macAlpha_apply]
    exact ((le_max_right 1 m₀).trans hN).trans (Nat.le_mul_of_pos_right N hα1)
  let u₁ : Finset (Fin (macAlpha α β N 1)) :=
    @Finset.filter _ (fun i ↦ ξ i.1 ∈ Metric.ball xBar ε) (Classical.decPred _) Finset.univ
  have hu₁_card : δ * (macAlpha α β N 1 : ℝ) ≤ (u₁.card : ℝ) := by
    have hcard_eq := card_filter_fin_eq_card_filter_range (macAlpha α β N 1)
      (fun i ↦ ξ i ∈ Metric.ball xBar ε) (Classical.decPred _) (Classical.decPred _)
    change δ * (macAlpha α β N 1 : ℝ) ≤ _
    rw [hcard_eq]
    exact hm₀ (macAlpha α β N 1) hM1_ge
  have hconc_step : ∀ m : ℕ,
      (∀ i : ℕ, i < macAlpha α β N (m + 1) →
        macSamplePoints Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1) i ∈ D) →
      macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1) ∈ D ∧
        ‖macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1) - xStar‖ ≤
          r + tail1Bound ∧
        ‖macCovSqrt Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1)‖ ^ 2 ≤
          r ^ 2 + tail2Bound := by
    intro m hm_in
    have hm1_ge : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hα_pos : 0 < macAlpha α β N (m + 1) :=
      macAlpha_pos hsched (Nat.succ_le_iff.mp hN1) hα1 hm1_ge
    have : NeZero (macAlpha α β N (m + 1)) := ⟨hα_pos.ne'⟩
    have hmean_D : macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1) ∈ D :=
      macMean_mem_convex_of_samplePoints Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ m hD_conv
        fun i ↦ hm_in i.1 i.isLt
    have hα_le : macAlpha α β N 1 ≤ macAlpha α β N (m + 1) := macAlpha_mono hsched N hm1_ge
    let u : Finset (Fin (macAlpha α β N (m + 1))) := u₁.map (Fin.castLEEmb hα_le)
    have hu_card_ge : δ * ((N : ℝ) * (α 1 (β 1) : ℝ)) ≤ (u.card : ℝ) := by
      rw [Finset.card_map]
      simpa only [macAlpha_apply, Nat.cast_mul] using hu₁_card
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN1)
    have hu_ne : u.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
      (lt_of_lt_of_le (mul_pos hδ_pos (mul_pos hN_pos hα1_pos)) hu_card_ge))
    have hγ_nonneg : 0 ≤ macGamma γ β g (m + 1) := by
      rw [macGamma_apply]; exact mul_nonneg hg_prop.2.1 (Nat.cast_nonneg _)
    have hconc := mac_step_concentration Q m xStar hγ_nonneg hr_pos.le hR_nonneg
      (fun i ↦ hD_bound _ (hm_in i.1 i.isLt)) hu_ne
      (fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        have hpersist : macSamplePoints Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1)
            (Fin.castLEEmb hα_le i : Fin (macAlpha α β N (m + 1))).1 = φ (ξ i.1) := by
          simp only [Fin.castLEEmb, Function.Embedding.coeFn_mk, Fin.val_castLE]
          rw [macSamplePoints_eq_of_le Q (macAlpha_mono hsched N) (macGamma γ β g) u₀ U₀ ξ
            hm1_ge i.isLt, mac_stepOne_sample_eq Q hsched N g u₀ U₀ ξ i.1]
        rw [hpersist]
        have hi_ball : ξ i.1 ∈ Metric.ball xBar ε :=
          (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i).mp hi |>.2
        have hdist := hε (by simpa only [Metric.mem_ball] using hi_ball)
        have hle : Q (φ (ξ i.1)) - Q (φ xBar) ≤ Δ / 2 :=
          (le_abs_self _).trans (by simpa only [Real.dist_eq] using hdist.le)
        change Q (φ (ξ i.1)) ≤ Q xStar + Δ / 2
        dsimp only [xStar]
        linarith)
      (fun i hi ↦ hΔ _ (hm_in i.1 i.isLt) hi)
    have hweight_le :
        (macAlpha α β N (m + 1) : ℝ) / (u.card : ℝ) *
            Real.exp (-(macGamma γ β g (m + 1) * ((Q xStar + Δ) - (Q xStar + Δ / 2)))) ≤
          c₀ * Real.exp (-((g * (Δ / 2) - M) * (γ 1 (β 1) : ℝ))) := by
      have hcast : (macAlpha α β N (m + 1) : ℝ) =
          (N : ℝ) * (α (m + 1) (β (m + 1)) : ℝ) := by rw [macAlpha_apply, Nat.cast_mul]
      have hratio_exp : (macAlpha α β N (m + 1) : ℝ) / (u.card : ℝ) ≤
          c₀ * Real.exp (M * (γ (m + 1) (β (m + 1)) : ℝ)) := by
        rw [hcast]
        calc
          ((N : ℝ) * (α (m + 1) (β (m + 1)) : ℝ)) / (u.card : ℝ)
            ≤ ((N : ℝ) * (α (m + 1) (β (m + 1)) : ℝ)) / (δ * ((N : ℝ) * (α 1 (β 1) : ℝ))) :=
                div_le_div_of_nonneg_left (by positivity)
                  (mul_pos hδ_pos (mul_pos hN_pos hα1_pos)) hu_card_ge
          _ = (α (m + 1) (β (m + 1)) : ℝ) / (δ * (α 1 (β 1) : ℝ)) := by
                field_simp [hN_pos.ne']
          _ ≤ (C * Real.exp (M * (γ (m + 1) (β (m + 1)) : ℝ))) / (δ * (α 1 (β 1) : ℝ)) :=
                div_le_div_of_nonneg_right (hrate (m + 1)) (mul_pos hδ_pos hα1_pos).le
          _ = c₀ * Real.exp (M * (γ (m + 1) (β (m + 1)) : ℝ)) := by
                simp only [c₀, mul_div_right_comm]
      have hγ_mono : (γ 1 (β 1) : ℝ) ≤ (γ (m + 1) (β (m + 1)) : ℝ) := by
        exact_mod_cast hsched.gamma_spec.mono hm1_ge (hsched.beta_mono hm1_ge)
      have hexp_comb :
          Real.exp (M * (γ (m + 1) (β (m + 1)) : ℝ)) *
              Real.exp (-(macGamma γ β g (m + 1) * ((Q xStar + Δ) - (Q xStar + Δ / 2)))) ≤
            Real.exp (-((g * (Δ / 2) - M) * (γ 1 (β 1) : ℝ))) := by
        rw [macGamma_apply, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hlin : M * (γ (m + 1) (β (m + 1)) : ℝ) +
            -(g * (γ (m + 1) (β (m + 1)) : ℝ) * ((Q xStar + Δ) - (Q xStar + Δ / 2))) =
            -((g * (Δ / 2) - M) * (γ (m + 1) (β (m + 1)) : ℝ)) := by ring
        rw [hlin]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hγ_mono (sub_nonneg.mpr hg_prop.1))
      calc
        (macAlpha α β N (m + 1) : ℝ) / (u.card : ℝ) *
            Real.exp (-(macGamma γ β g (m + 1) * ((Q xStar + Δ) - (Q xStar + Δ / 2))))
          ≤ c₀ * Real.exp (M * (γ (m + 1) (β (m + 1)) : ℝ)) *
              Real.exp (-(macGamma γ β g (m + 1) * ((Q xStar + Δ) - (Q xStar + Δ / 2)))) :=
              mul_le_mul_of_nonneg_right hratio_exp (Real.exp_pos _).le
        _ = c₀ * (Real.exp (M * (γ (m + 1) (β (m + 1)) : ℝ)) *
              Real.exp (-(macGamma γ β g (m + 1) * ((Q xStar + Δ) - (Q xStar + Δ / 2))))) :=
              mul_assoc _ _ _
        _ ≤ c₀ * Real.exp (-((g * (Δ / 2) - M) * (γ 1 (β 1) : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_comb hc₀_pos.le
    refine ⟨hmean_D, hconc.1.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right hweight_le hR_nonneg).trans hg_prop.2.2.1)), ?_⟩
    exact hconc.2.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right hweight_le (sq_nonneg R)).trans hg_prop.2.2.2))
  have hind : ∀ m : ℕ,
      (∀ i : ℕ, i < macAlpha α β N (m + 1) →
        macSamplePoints Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1) i ∈ D) ∧
      macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1) ∈ D ∧
      ‖macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1) - xStar‖ ≤
        r + tail1Bound ∧
      ‖macCovSqrt Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1)‖ ^ 2 ≤
        r ^ 2 + tail2Bound := by
    intro m
    induction m with
    | zero =>
        have hm0_in : ∀ i : ℕ, i < macAlpha α β N 1 →
            macSamplePoints Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ 1 i ∈ D := by
          intro i _
          rw [mac_stepOne_sample_eq Q hsched N g u₀ U₀ ξ i]
          exact himg ⟨ξ i, hball i, rfl⟩
        exact ⟨hm0_in, hconc_step 0 hm0_in⟩
    | succ m ih =>
        have hmean_rho :
            ‖macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1) - xStar‖ ≤ ρ₀ / 2 :=
          ih.2.2.1.trans (by have ht1 : tail1Bound ≤ ρ₀ / 4 := min_le_right _ _; linarith)
        have hcov_sq_rho :
            ‖macCovSqrt Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1)‖ ^ 2 ≤
              (ρ₀ / (2 * Real.sqrt T₁)) ^ 2 := by
          have hr_sq : r ^ 2 ≤ (ρ₀ / (2 * Real.sqrt T₁)) ^ 2 / 4 := by
            have heq : (ρ₀ / (4 * Real.sqrt T₁)) ^ 2 = (ρ₀ / (2 * Real.sqrt T₁)) ^ 2 / 4 := by
              ring
            rw [← heq]
            exact sq_le_sq' (by linarith [hr_pos, hr_rho]) hr_rho
          have ht2 : tail2Bound ≤ (ρ₀ / (2 * Real.sqrt T₁)) ^ 2 / 2 := min_le_right _ _
          exact ih.2.2.2.trans (by linarith)
        have hcov_rho :
            ‖macCovSqrt Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1)‖ ≤
              ρ₀ / (2 * Real.sqrt T₁) :=
          le_of_sq_le_sq hcov_sq_rho (by positivity)
        have hm_succ_in : ∀ i : ℕ, i < macAlpha α β N (m + 2) →
            macSamplePoints Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 2) i ∈ D := by
          intro i _
          rw [macSamplePoints_succ]
          split_ifs with hilt
          · exact ih.1 i hilt
          · apply hρ₀_sub
            rw [Metric.mem_closedBall, dist_eq_norm]
            set u_m := macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1)
            set U_m := macCovSqrt Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1)
            have hdecomp :
                (u_m + Matrix.toEuclideanCLM (𝕜 := ℝ) U_m (ξ i)) - xStar =
                (u_m - xStar) + Matrix.toEuclideanCLM (𝕜 := ℝ) U_m (ξ i) := by abel
            rw [hdecomp]
            calc
              ‖(u_m - xStar) + Matrix.toEuclideanCLM (𝕜 := ℝ) U_m (ξ i)‖
                ≤ ‖u_m - xStar‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U_m (ξ i)‖ :=
                    norm_add_le _ _
              _ ≤ ‖u_m - xStar‖ + ‖U_m‖ * ‖ξ i‖ :=
                    add_le_add le_rfl (WeightedCovariance.norm_toEuclideanCLM_le_frobenius U_m _)
              _ ≤ ρ₀ / 2 + (ρ₀ / (2 * Real.sqrt T₁)) * Real.sqrt T₁ :=
                    add_le_add hmean_rho
                      (mul_le_mul hcov_rho (hξ_norm i) (norm_nonneg _) (by positivity))
              _ = ρ₀ := by field_simp [hsqrtT₁_pos.ne']; ring
        exact ⟨hm_succ_in, hconc_step (m + 1) hm_succ_in⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm := hind m
  have hmean_lt : ‖macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1) - xStar‖ < η := by
    have ht1 : tail1Bound ≤ η / 3 := min_le_left _ _
    have hsum : r + tail1Bound < η := by linarith
    exact lt_of_le_of_lt hm.2.2.1 hsum
  have hcov_lt : ‖macCovSqrt Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ ξ (m + 1)‖ < η := by
    have hr_sq : r ^ 2 ≤ η ^ 2 / 9 := by
      have heq : (η / 3) ^ 2 = η ^ 2 / 9 := by ring
      rw [← heq]
      exact sq_le_sq' (by linarith [hr_pos, hr_eta]) hr_eta
    have ht2 : tail2Bound ≤ η ^ 2 / 2 := min_le_left _ _
    have hsum_sq : r ^ 2 + tail2Bound < η ^ 2 := by nlinarith [sq_pos_of_pos hη]
    exact lt_of_pow_lt_pow_left₀ 2 hη.le (lt_of_le_of_lt hm.2.2.2 hsum_sq)
  exact ⟨hm.1, hm.2.1, hmean_lt, hcov_lt⟩

/-- Deterministic pathwise convergence and invariant domain containment of the cumulative MAC
algorithm: along `(atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)`, `macMean`
converges to the unique global minimizer `u₀ + U₀ xBar`, `macCovSqrt` converges to `0`, and for
all sufficiently large `(N, g)` every sample point `macSamplePoints ... k i` (`k ≥ 1`,
`i < macAlpha α β N k`) and empirical mean `macMean ... k` remains inside `D`. -/
theorem tendsto_mac_cumulative_of_path {d : ℕ} {T : ℝ}
    {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ} (hsched : IsMACSchedule α γ β)
    (hα1 : 0 < α 1 (β 1)) (hγ1 : 0 < γ 1 (β 1))
    (hsched_rate : ∃ C > 0, ∃ M ≥ 0, ∀ n : ℕ,
      (α n (β n) : ℝ) ≤ C * Real.exp (M * (γ n (β n) : ℝ)))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_comp : IsCompact D) (hD_conv : Convex ℝ D)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : ContinuousOn Q D)
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ}
    (himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall d T ⊆ D)
    {xBar : EuclideanSpace ℝ (Fin d)}
    (hint : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar ∈ interior D)
    (hmin : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar})
    {ξ : ℕ → EuclideanSpace ℝ (Fin d)} (hball : ∀ i : ℕ, ξ i ∈ macBall d T)
    (hhit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ M : ℕ in atTop,
      δ * (M : ℝ) ≤
        ((@Finset.filter _ (fun i ↦ ξ i ∈ Metric.ball xBar ε) (Classical.decPred _)
          (Finset.range M)).card : ℝ)) :
    Tendsto
        (fun p : ℕ × ℕ × ℝ ↦ macMean Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ξ p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
        (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦ macCovSqrt Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ξ p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) ∧
      ∀ᶠ p : ℕ × ℝ in (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ), ∀ k : ℕ, 1 ≤ k →
        (∀ i : ℕ, i < macAlpha α β p.1 k →
          macSamplePoints Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ ξ k i ∈ D) ∧
        macMean Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ ξ k ∈ D := by
  have htend : ∀ η : ℝ, 0 < η →
      ∀ᶠ p : ℕ × ℕ × ℝ in (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ),
        ‖macMean Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ξ p.1 -
            (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar)‖ < η ∧
          ‖macCovSqrt Q (macAlpha α β p.2.1) (macGamma γ β p.2.2) u₀ U₀ ξ p.1‖ < η := by
    intro η hη
    obtain ⟨N₀, g₀, _, _, hbound⟩ := eventually_mac_cumulative_uniform_of_path hsched hα1 hγ1
      hsched_rate hD_comp hD_conv hQ himg hint hmin hball hhit hη
    refine eventually_of_mem
      (Filter.prod_mem_prod (Ici_mem_atTop 1)
        (Filter.prod_mem_prod (Ici_mem_atTop N₀) (Ici_mem_atTop g₀))) ?_
    rintro ⟨k, N, g⟩ ⟨hk, hN, hg⟩
    have hres := hbound N hN g hg k hk
    exact ⟨hres.2.2.1, hres.2.2.2⟩
  refine ⟨Metric.tendsto_nhds.mpr fun η hη ↦ ?_, Metric.tendsto_nhds.mpr fun η hη ↦ ?_, ?_⟩
  · filter_upwards [htend η hη] with p hp; simpa only [dist_eq_norm] using hp.1
  · filter_upwards [htend η hη] with p hp; simpa only [dist_zero_right] using hp.2
  · obtain ⟨N₀, g₀, _, _, hbound⟩ := eventually_mac_cumulative_uniform_of_path hsched hα1 hγ1
      hsched_rate hD_comp hD_conv hQ himg hint hmin hball hhit zero_lt_one
    refine eventually_of_mem (Filter.prod_mem_prod (Ici_mem_atTop N₀) (Ici_mem_atTop g₀)) ?_
    rintro ⟨N, g⟩ ⟨hN, hg⟩ k hk
    have hres := hbound N hN g hg k hk
    exact ⟨hres.1, hres.2.1⟩

end CumulativeConvergence

end Papers.arxiv_2304_12248
