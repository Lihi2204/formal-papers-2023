module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Allen, Edward Bryden, "Exploring a
   modification of dp convergence", arXiv:2311.13450 (v4), https://arxiv.org/abs/2311.13450, DOI:
   https://doi.org/10.1016/j.na.2024.113598. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13450.Defs
public import Papers.arxiv_2311_13450.Properties
public import Papers.arxiv_2311_13450.LimInfEstimate
public import Papers.arxiv_2311_13450.LimSupEstimate
public import TauCeti.Geometry.Manifold.Orientation.Basic

import PaperLib.Geometry.Riemannian.FlatTorus
import Mathlib.Analysis.MeanInequalities
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Main Uniform Convergence Theorem (Theorem 1.3) and Non-Vacuity Witness

This module formalizes Theorem 1.3 (`thm:Main Theorem`) from Brian Allen and Edward Bryden,
*Exploring a modification of `d_p` convergence* (`arXiv:2311.13450v4`,
`d_pFinal_v4.tex`, Section 1 and Section 3), together with
the exponent-comparison bridge from Remark 3.4 (`d_pFinal_v4.tex`, Section 3) and an
unconditional non-degenerate witness on the oriented flat `3`-torus `UnitAddTorus (Fin 3)`:

* `tendstoUniformly_modifiedDpDist`: uniform convergence `d^D_{p, g_j, g_0} → d^D_{p, g_0, g_0}` on
  `M × M` for any `D > 0`, `n ≥ 3`, and `p > 5n / 2` (hence in particular for `p > 3n`).
* `mainTheorem`: exact statement of Theorem 1.3 (`thm:Main Theorem`), producing `D̄(g₀) > 0` such
  that for every `D ≥ D̄`, `d^D_{p, g_j, g_0} → d^D_{p, g_0, g_0}` uniformly on `M × M`.
* `mainTheorem_tendstoUniformly_dpDist`: Morrey-threshold form `d^D_{p, g_j, g_0} → d_{p, g_0}`
  uniformly on `M × M` for `D ≥ D̄`, using `d^D_{p, g_0, g_0} = d_{p, g_0}`.
* `nonvacuity_witness_flatTorus3`: unconditional joint-hypothesis witness on the compact,
  connected, boundaryless, oriented `3`-manifold `UnitAddTorus (Fin 3)` with a strictly varying
  sequence of metrics `(1 + 1 / (j + 1)) • flatMetric 3`.
-/

public section

namespace Papers.arxiv_2311_13450

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Pointwise Topology

noncomputable section

/-! ### Section 1: Inverse-Metric Norm and Exponent Bridges (Remark 3.4) -/

section ExponentBridges

private lemma invMetricNorm_le_invMetricDiffNorm_add
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g₀.invMetricNorm g x ≤ g₀.invMetricDiffNorm g g₀ x + Real.sqrt (Module.finrank ℝ E) := by
  set n := Module.finrank ℝ E
  let u : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ (g₀.relativeEigenvalues g x i)⁻¹ ^ 2
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hu : ‖u‖ = g₀.invMetricNorm g x := by
    rw [EuclideanSpace.norm_eq, g₀.invMetricNorm_eq_sqrt_sum_inv_rpow_four g x]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u, Real.norm_eq_abs, sq_abs]; ring
  have huv : ‖u - v‖ = g₀.invMetricDiffNorm g g₀ x := by
    rw [EuclideanSpace.norm_eq, g₀.invMetricDiffNorm_self_eq g x]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u, v, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ = Real.sqrt n := by
    rw [EuclideanSpace.norm_eq]
    simp [v, n]
  have htri : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u - v) v
  rwa [hu, huv, hv] at htri

private lemma memLp_of_continuous_compact' {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {q : ℝ≥0∞} {f : X → ℝ} (hf : Continuous f) : MemLp f q μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x ↦ hC x (mem_univ x))

private lemma integral_rpow_le_holder_finite' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {m q : ℝ} (hm : 0 < m) (hmq : m ≤ q) {f : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_lp : MemLp f (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ f x ^ m) μ ∧
      (∫ x, f x ^ m ∂μ) ≤
        (∫ x, f x ^ q ∂μ) ^ (m / q) * (μ.real Set.univ) ^ (1 - m / q) := by
  have hq : 0 < q := hm.trans_le hmq
  have hf_m : MemLp f (ENNReal.ofReal m) μ :=
    hf_lp.mono_exponent (ENNReal.ofReal_le_ofReal hmq)
  have hint_m : Integrable (fun x ↦ f x ^ m) μ := by
    have h := hf_m.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hm.le] at h
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hf_nn x)])
  refine ⟨hint_m, ?_⟩
  rcases eq_or_lt_of_le hmq with rfl | hlt
  · simp [div_self hm.ne']
  have hconj : Real.HolderConjugate (q / m) (q / (q - m)) := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_div hm).mpr hlt, ?_⟩
    have hqm : q - m ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hq.ne', hm.ne', hqm]; ring
  have hint_q : Integrable (fun x ↦ f x ^ q) μ := by
    have h := hf_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq.le] at h
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hf_nn x)])
  have hmem_p : MemLp (fun x ↦ f x ^ m) (ENNReal.ofReal (q / m)) μ := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr (div_pos hq hm)).ne' ENNReal.ofReal_ne_top
      hint_m.aestronglyMeasurable, ENNReal.toReal_ofReal (div_pos hq hm).le]
    have heq : (fun x ↦ ‖f x ^ m‖ₑ ^ (q / m)) = fun x ↦ ‖f x ^ q‖ₑ := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hf_nn x) m),
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (hf_nn x) q),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf_nn x) m) (div_pos hq hm).le,
        ← Real.rpow_mul (hf_nn x), mul_div_cancel₀ _ hm.ne']
    rw [heq]
    exact hint_q.hasFiniteIntegral
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf_nn x) m)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hmem_p (memLp_const 1)
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul] at hhold
  have hrpow_f : (fun x ↦ (f x ^ m) ^ (q / m)) = fun x ↦ f x ^ q := funext fun x ↦ by
    rw [← Real.rpow_mul (hf_nn x), mul_div_cancel₀ _ hm.ne']
  rw [hrpow_f, one_div_div, one_div_div, show (q - m) / q = 1 - m / q by
    field_simp [hq.ne']] at hhold
  exact hhold

private lemma add_rpow_le_two_rpow' {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  have h1 : (a + b) ^ r ≤ (2 * max a b) ^ r :=
    Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hr
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]

private lemma tendsto_invMetricDiffNorm_bridge
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 3 ≤ Module.finrank ℝ E) (hp : 5 * (Module.finrank ℝ E : ℝ) / 2 < p)
    (hinv : Tendsto (fun j ↦ ∫ x,
        (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
          ∂g₀.volume) atTop (𝓝 0)) :
    Tendsto
      (fun j ↦ (∫ x, (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ (p / (2 * (p - 1))) ∂g₀.volume) ^
        ((p - 1) / p))
      atTop (𝓝 0) := by
  have : CompactSpace (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.compactSpace
  let _ : IsFiniteMeasure g₀.volume := by
    rw [Bundle.ContMDiffRiemannianMetric.volume_def]; exact Measure.isFiniteMeasure_map _ _
  set n : ℕ := Module.finrank ℝ E
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set r₁ : ℝ := p / (2 * (p - 1))
  set q₀ : ℝ := (n : ℝ) * (p - 1) / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_le1 : r₁ ≤ 1 := by
    dsimp only [r₁]; rw [div_le_one (by positivity)]; linarith
  have hq₀_gt1 : 1 < q₀ := by
    dsimp only [q₀]; nlinarith
  have hr₁_le_q₀ : r₁ ≤ q₀ := hr₁_le1.trans hq₀_gt1.le
  have hint_r₁ : Tendsto (fun j ↦ ∫ x, (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ r₁ ∂g₀.volume)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun j ↦
        (∫ x, (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ q₀ ∂g₀.volume) ^ (r₁ / q₀) *
          (g₀.volume.real Set.univ) ^ (1 - r₁ / q₀)) atTop (𝓝 0) := by
      have h1 := hinv.rpow_const (p := r₁ / q₀) (Or.inr (by positivity))
      rw [Real.zero_rpow (div_pos hr₁_pos (zero_lt_one.trans hq₀_gt1)).ne'] at h1
      simpa only [zero_mul] using h1.mul_const ((g₀.volume.real Set.univ) ^ (1 - r₁ / q₀))
    refine squeeze_zero (fun j ↦ integral_nonneg fun x ↦
        Real.rpow_nonneg (g₀.invMetricDiffNorm_nonneg _ _ x) r₁) (fun j ↦ ?_) hlim
    exact (integral_rpow_le_holder_finite' (μ := g₀.volume) hr₁_pos hr₁_le_q₀
      (g₀.invMetricDiffNorm_nonneg (gSeq j) g₀)
      (memLp_of_continuous_compact' (g₀.continuous_invMetricDiffNorm (gSeq j) g₀))).2
  have hpow := hint_r₁.rpow_const (p := (p - 1) / p) (Or.inr (by positivity))
  rwa [Real.zero_rpow (div_pos hp1 hp0).ne'] at hpow

private lemma exists_bound_invMetricNorm_bridge
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 3 ≤ Module.finrank ℝ E) (hp : 5 * (Module.finrank ℝ E : ℝ) / 2 < p)
    (hinv : Tendsto (fun j ↦ ∫ x,
        (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
          ∂g₀.volume) atTop (𝓝 0)) :
    ∃ C₁ : ℝ, ∀ j, (∫ x, (g₀.invMetricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) *
      (5 * (Module.finrank ℝ E : ℝ) / 12) / (p - 5 * (Module.finrank ℝ E : ℝ) / 12)) ∂g₀.volume) ^
      ((p - 5 * (Module.finrank ℝ E : ℝ) / 12) / (2 * p)) ≤ C₁ := by
  have : CompactSpace (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.compactSpace
  let _ : IsFiniteMeasure g₀.volume := by
    rw [Bundle.ContMDiffRiemannianMetric.volume_def]; exact Measure.isFiniteMeasure_map _ _
  set n : ℕ := Module.finrank ℝ E
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < p := by linarith
  have hden : 0 < p - 5 * (n : ℝ) / 12 := by linarith
  set r₂ : ℝ := (n : ℝ) * (5 * (n : ℝ) / 12) / (p - 5 * (n : ℝ) / 12)
  set q₀ : ℝ := (n : ℝ) * (p - 1) / 2
  have hr₂_pos : 0 < r₂ := by positivity
  have hr₂_lt_n : r₂ < (n : ℝ) := by
    dsimp only [r₂]; rw [div_lt_iff₀ hden]; nlinarith
  have hq₀_gt_n : (n : ℝ) < q₀ := by
    dsimp only [q₀]; nlinarith
  have hr₂_le_q₀ : r₂ ≤ q₀ := (hr₂_lt_n.trans hq₀_gt_n).le
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_range_of_tendsto _ hinv).bddAbove
  set M₁ : ℝ := max M₀ 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right M₀ 0
  set K_imd : ℝ := M₁ ^ (r₂ / q₀) * (g₀.volume.real Set.univ) ^ (1 - r₂ / q₀)
  set K_int : ℝ := 2 ^ r₂ * (K_imd + (Real.sqrt n) ^ r₂ * g₀.volume.real Set.univ)
  have hK_int_nn : 0 ≤ K_int := by positivity
  refine ⟨K_int ^ ((p - 5 * (n : ℝ) / 12) / (2 * p)), fun j ↦ ?_⟩
  have hq₀_pos : 0 < q₀ := by dsimp only [q₀]; nlinarith
  have himd_le : ∫ x, (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ r₂ ∂g₀.volume ≤ K_imd := by
    have h1 := (integral_rpow_le_holder_finite' (μ := g₀.volume) hr₂_pos hr₂_le_q₀
      (g₀.invMetricDiffNorm_nonneg (gSeq j) g₀)
      (memLp_of_continuous_compact' (g₀.continuous_invMetricDiffNorm (gSeq j) g₀))).2
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (integral_nonneg fun x ↦ Real.rpow_nonneg (g₀.invMetricDiffNorm_nonneg _ _ x) q₀)
      ((hM₀ ⟨j, rfl⟩).trans (le_max_left M₀ 0)) (div_pos hr₂_pos hq₀_pos).le)
      (Real.rpow_nonneg measureReal_nonneg _))
  have himn_le : ∫ x, (g₀.invMetricNorm (gSeq j) x) ^ r₂ ∂g₀.volume ≤ K_int := by
    have hi_lhs : Integrable (fun x ↦ (g₀.invMetricNorm (gSeq j) x) ^ r₂) g₀.volume :=
      ((g₀.continuous_invMetricNorm (gSeq j)).rpow_const
        fun _ ↦ Or.inr hr₂_pos.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_imd : Integrable (fun x ↦ (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ r₂) g₀.volume :=
      ((g₀.continuous_invMetricDiffNorm (gSeq j) g₀).rpow_const
        fun _ ↦ Or.inr hr₂_pos.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_rhs : Integrable
        (fun x ↦ 2 ^ r₂ * ((g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ r₂ + (Real.sqrt n) ^ r₂))
        g₀.volume :=
      (hi_imd.add (integrable_const _)).const_mul (2 ^ r₂)
    have hmono := integral_mono hi_lhs hi_rhs fun x ↦
      (Real.rpow_le_rpow (g₀.invMetricNorm_nonneg _ x)
        (invMetricNorm_le_invMetricDiffNorm_add g₀ (gSeq j) x) hr₂_pos.le).trans
        (add_rpow_le_two_rpow' (g₀.invMetricDiffNorm_nonneg _ _ x) (Real.sqrt_nonneg n) hr₂_pos.le)
    rw [integral_const_mul, integral_add hi_imd (integrable_const _), integral_const,
      smul_eq_mul, mul_comm (g₀.volume.real Set.univ)] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact Real.rpow_le_rpow
    (integral_nonneg fun x ↦ Real.rpow_nonneg (g₀.invMetricNorm_nonneg _ x) r₂)
    himn_le (by positivity)

end ExponentBridges

/-! ### Section 2: Main Uniform Convergence Theorems (Theorem 1.3) -/

section MainTheorems

/-- **Uniform convergence of `d^D_{p, g_j, g_0}` to `d^D_{p, g_0, g_0}` for any `D > 0`**:
on a compact, connected, boundaryless `T₃` manifold `M^n` (`n ≥ 3`), if `p > 5n / 2` (in
particular if `p > 3n`), `∫_M |g_j|_{g_0}^{n/2} dV_{g_0} ≤ C`, and
`∫_M |g_j⁻¹ - g_0⁻¹|_{g_0}^{n(p-1)/2} dV_{g_0} → 0`, then for every `D > 0`,
`d^D_{p, g_j, g_0} → d^D_{p, g_0, g_0}` uniformly on `M × M`. -/
theorem tendstoUniformly_modifiedDpDist
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {k : ℕ∞ω}
    [TopologicalSpace M] [CompactSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p D C : ℝ} (hn : 3 ≤ Module.finrank ℝ E) (hp : 5 * (Module.finrank ℝ E : ℝ) / 2 < p)
    (hD : 0 < D)
    (hmetBd : ∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C)
    (hinvConv : Tendsto (fun j ↦ ∫ x,
        (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
          ∂g₀.volume) atTop (𝓝 0)) :
    TendstoUniformly
      (fun j (q : M × M) ↦ modifiedDpDist (gSeq j) g₀ p D q.1 q.2)
      (fun q : M × M ↦ modifiedDpDist g₀ g₀ p D q.1 q.2) atTop := by
  have hn_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  have hp_gt_n : (Module.finrank ℝ E : ℝ) < p := by
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  obtain ⟨C₁, hinvBd⟩ := exists_bound_invMetricNorm_bridge g₀ gSeq hn hp hinvConv
  have hinv_bridge := tendsto_invMetricDiffNorm_bridge g₀ gSeq hn hp hinvConv
  have hpt : ∀ x₁ x₂ : M, Tendsto (fun j ↦ modifiedDpDist (gSeq j) g₀ p D x₁ x₂)
      atTop (𝓝 (modifiedDpDist g₀ g₀ p D x₁ x₂)) := fun x₁ x₂ ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlow := limInfEst_eventually g₀ gSeq hn_pos hp_gt_n hD hinvConv hmetBd x₁ x₂ (half_pos hε)
    have hup :=
      limSupEst_eventually g₀ gSeq hn hp hD hinvBd hmetBd hinv_bridge x₁ x₂ (half_pos hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlow.and hup)
    refine ⟨N, fun j hj ↦ ?_⟩
    obtain ⟨hl, hu⟩ := hN j hj
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let F : ℕ → M × M → ℝ := fun j q ↦ modifiedDpDist (gSeq j) g₀ p D q.1 q.2
  let G : M × M → ℝ := fun q ↦ modifiedDpDist g₀ g₀ p D q.1 q.2
  by_contra hnot
  rw [Metric.tendstoUniformly_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨ψ, hψ, hψ_not⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨φ, d, hφ, _, _, _, _, _, _, hunif⟩ :=
    exists_subseq_tendstoUniformly_modifiedDpDist g₀ hn_pos hp_gt_n hD (fun m ↦ gSeq (ψ m))
  have hd_eq : d = G := funext fun q ↦
    tendsto_nhds_unique (hunif.tendsto_at q) ((hpt q.1 q.2).comp (hψ.comp hφ).tendsto_atTop)
  rw [hd_eq, Metric.tendstoUniformly_iff] at hunif
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hunif ε hε)
  obtain ⟨q, hq⟩ := hψ_not (φ M₀)
  exact (not_lt.mpr hq) (by simpa only [F, G, dist_comm] using hM₀ M₀ le_rfl q)

/-- **Main uniform convergence theorem (`thm:Main Theorem`, Allen–Bryden)**:
let `M^n` be a compact, connected, boundaryless `T₃` manifold (`n ≥ 3`), `g₀` a background
Riemannian metric, and `p > 3n`. Then there exists a threshold `D̄ = D̄(g₀, p) > 0` (the Morrey
constant of `(M, g₀, p)`) such that for every `D ≥ D̄` and every sequence `g_j` of Riemannian
metrics satisfying
`∫_M |g_j|_{g_0}^{n/2} dV_{g_0} ≤ C` and `∫_M |g_j⁻¹ - g_0⁻¹|_{g_0}^{n(p-1)/2} dV_{g_0} → 0`,
the modified `d_p` distances `d^D_{p, g_j, g_0}` converge uniformly on `M × M` to
`d^D_{p, g_0, g_0}`. -/
theorem mainTheorem
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {k : ℕ∞ω}
    [TopologicalSpace M] [CompactSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 3 ≤ Module.finrank ℝ E)
    (hp : 3 * (Module.finrank ℝ E : ℝ) < p) :
    ∃ Dbar : ℝ, 0 < Dbar ∧
      ∀ {D C : ℝ}, Dbar ≤ D →
      ∀ (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)),
      (∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C) →
      Tendsto (fun j ↦ ∫ x,
          (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
            ∂g₀.volume) atTop (𝓝 0) →
      TendstoUniformly
        (fun j (q : M × M) ↦ modifiedDpDist (gSeq j) g₀ p D q.1 q.2)
        (fun q : M × M ↦ modifiedDpDist g₀ g₀ p D q.1 q.2) atTop := by
  have hn_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  have hp_gt_n : (Module.finrank ℝ E : ℝ) < p := by
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  have hp_gt_5n2 : 5 * (Module.finrank ℝ E : ℝ) / 2 < p := by
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  obtain ⟨Dbar, hDbar_pos, _⟩ :=
    exists_morrey_threshold_modifiedDpDist_eq_dpDist g₀ g₀ hn_pos hp_gt_n
  refine ⟨Dbar, hDbar_pos, fun {D C} hD gSeq hmetBd hinvConv ↦ ?_⟩
  exact tendstoUniformly_modifiedDpDist g₀ gSeq hn hp_gt_5n2 (hDbar_pos.trans_le hD) hmetBd hinvConv

/-- **Main uniform convergence theorem (`thm:Main Theorem`, `d_{p, g_0}` limit form)**:
under the hypotheses of `mainTheorem`, for `D ≥ D̄` one has `d^D_{p, g_0, g_0} = d_{p, g_0}`, so
`d^D_{p, g_j, g_0}` converges uniformly on `M × M` to the unmodified distance `d_{p, g_0}`. -/
theorem mainTheorem_tendstoUniformly_dpDist
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {k : ℕ∞ω}
    [TopologicalSpace M] [CompactSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 3 ≤ Module.finrank ℝ E)
    (hp : 3 * (Module.finrank ℝ E : ℝ) < p) :
    ∃ Dbar : ℝ, 0 < Dbar ∧
      ∀ {D C : ℝ}, Dbar ≤ D →
      ∀ (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)),
      (∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C) →
      Tendsto (fun j ↦ ∫ x,
          (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ ((Module.finrank ℝ E : ℝ) * (p - 1) / 2)
            ∂g₀.volume) atTop (𝓝 0) →
      TendstoUniformly
        (fun j (q : M × M) ↦ modifiedDpDist (gSeq j) g₀ p D q.1 q.2)
        (fun q : M × M ↦ g₀.dpDist p q.1 q.2) atTop := by
  have hn_pos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hn
  have hp_gt_n : (Module.finrank ℝ E : ℝ) < p := by
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  have hp_gt_5n2 : 5 * (Module.finrank ℝ E : ℝ) / 2 < p := by
    have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    linarith
  obtain ⟨Dbar, hDbar_pos, hDbar⟩ :=
    exists_morrey_threshold_modifiedDpDist_eq_dpDist g₀ g₀ hn_pos hp_gt_n
  refine ⟨Dbar, hDbar_pos, fun {D C} hD gSeq hmetBd hinvConv ↦ ?_⟩
  have hunif :=
    tendstoUniformly_modifiedDpDist g₀ gSeq hn hp_gt_5n2 (hDbar_pos.trans_le hD) hmetBd hinvConv
  simpa only [hDbar hD] using hunif

end MainTheorems

/-! ### Section 3: Unconditional Non-Vacuity Witness on the Oriented Flat `3`-Torus -/

section NonVacuityWitness

private lemma flatMetric3_volume_eq_haar' :
    (UnitAddTorus.flatMetric 3).volume = (volume : Measure (UnitAddTorus (Fin 3))) := by
  let I3 := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
  let _ : RiemannianBundle (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x) :=
    UnitAddTorus.flatRiemannianBundle 3
  let _ : IsContMDiffRiemannianBundle I3 ∞ (Fin 3 → ℝ)
      (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x) :=
    UnitAddTorus.flatIsContMDiffRiemannianBundle 3
  let _ : IsContinuousRiemannianBundle (Fin 3 → ℝ)
      (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x) :=
    UnitAddTorus.flatIsContinuousRiemannianBundle 3
  have hrb : ({ g := (UnitAddTorus.flatMetric 3).toRiemannianMetric } :
      RiemannianBundle (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x)) =
      UnitAddTorus.flatRiemannianBundle 3 := by
    cases hB : UnitAddTorus.flatRiemannianBundle 3 with
    | mk gB =>
      congr 1
      have hinner : (UnitAddTorus.flatMetric 3).toRiemannianMetric.inner = gB.inner := by
        funext x; ext v w
        have h1 : (UnitAddTorus.flatMetric 3).inner x v w =
            (UnitAddTorus.flatRiemannianBundle 3).g.inner x v w := by
          change (UnitAddTorus.flatMetric 3).inner x (v : Fin 3 → ℝ) (w : Fin 3 → ℝ) =
            inner ℝ (v : TangentSpace I3 x) w
          exact (UnitAddTorus.flatMetric_inner x v w).trans
            (UnitAddTorus.inner_flatTorus x v w).symm
        rw [hB] at h1; exact h1
      cases h₁ : (UnitAddTorus.flatMetric 3).toRiemannianMetric
      cases gB
      rw [h₁] at hinner
      dsimp only at hinner
      subst hinner
      rfl
  have hcongr : ∀ (rb₁ rb₂ : RiemannianBundle (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x)),
      rb₁ = rb₂ →
      ∀ (h₁ : let _ := rb₁; IsContinuousRiemannianBundle (Fin 3 → ℝ)
          (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x))
        (h₂ : let _ := rb₂; IsContinuousRiemannianBundle (Fin 3 → ℝ)
          (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x)),
        (let _ := rb₁; let _ := h₁; TauCeti.riemannianVolume I3 (UnitAddTorus (Fin 3))) =
        (let _ := rb₂; let _ := h₂; TauCeti.riemannianVolume I3 (UnitAddTorus (Fin 3))) := by
    rintro rb _ rfl h₁ h₂; congr 1
  rw [(UnitAddTorus.flatMetric 3).volume_eq_riemannianVolume]
  exact (hcongr _ _ hrb _ _).trans (UnitAddTorus.riemannianVolume_flatMetric_eq_volume (n := 3))

private lemma flatMetric3_volume_univ' :
    (UnitAddTorus.flatMetric 3).volume Set.univ = 1 := by
  rw [flatMetric3_volume_eq_haar']
  let _ : RiemannianBundle
      (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) x) :=
    UnitAddTorus.flatRiemannianBundle 3
  let _ : IsContinuousRiemannianBundle (Fin 3 → ℝ)
      (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) x) :=
    UnitAddTorus.flatIsContinuousRiemannianBundle 3
  rw [← UnitAddTorus.riemannianVolume_flatMetric_eq_volume (n := 3)]
  exact UnitAddTorus.riemannianVolume_flatMetric_univ (n := 3)

private lemma orientable_flatTorus3 :
    TauCeti.Orientable (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 3)) := by
  let I3 := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
  let N := (UnitAddCircle × UnitAddCircle) × UnitAddCircle
  let IN := (𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)
  have _ : TauCeti.Orientable IN N := inferInstance
  obtain ⟨oN⟩ := (inferInstance : TauCeti.Orientable IN N).nonempty_orientation
  let Φ : UnitAddTorus (Fin 3) → N := fun x ↦ ((x 0, x 1), x 2)
  let Ψ : N → UnitAddTorus (Fin 3) := fun p ↦ ![p.1.1, p.1.2, p.2]
  have hΦ : ContMDiff I3 IN 1 Φ :=
    ((contMDiff_apply (i := (0 : Fin 3))).prodMk (contMDiff_apply (i := (1 : Fin 3)))).prodMk
      (contMDiff_apply (i := (2 : Fin 3)))
  have hΨ : ContMDiff IN I3 1 Ψ := by
    rw [contMDiff_pi_iff]
    intro i; fin_cases i
    · exact contMDiff_fst.comp contMDiff_fst
    · exact contMDiff_snd.comp contMDiff_fst
    · exact contMDiff_snd
  have hΦ_inv : ∀ x : UnitAddTorus (Fin 3), (mfderiv I3 IN Φ x).IsInvertible := fun x ↦ by
    have hcomp : (mfderiv IN I3 Ψ (Φ x)).comp (mfderiv I3 IN Φ x) =
        ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
      have hid : Ψ ∘ Φ = id := funext fun z ↦ by ext i; fin_cases i <;> rfl
      have h1 := ((hΨ.mdifferentiable one_ne_zero (Φ x)).hasMFDerivAt.comp x
        (hΦ.mdifferentiable one_ne_zero x).hasMFDerivAt).mfderiv
      change mfderiv I3 I3 (Ψ ∘ Φ) x = _ at h1
      rw [hid, mfderiv_id] at h1
      exact h1.symm
    have hcomp' : (mfderiv I3 IN Φ x).comp (mfderiv IN I3 Ψ (Φ x)) =
        ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ) := by
      have hid : Φ ∘ Ψ = id := funext fun p ↦ by rcases p with ⟨⟨a, b⟩, c⟩; rfl
      have h1 := ((hΦ.mdifferentiable one_ne_zero (Ψ (Φ x))).hasMFDerivAt.comp (Φ x)
        (hΨ.mdifferentiable one_ne_zero (Φ x)).hasMFDerivAt).mfderiv
      change mfderiv IN IN (Φ ∘ Ψ) (Φ x) = _ at h1
      rw [hid, mfderiv_id] at h1
      have hΨΦ : Ψ (Φ x) = x := by ext i; fin_cases i <;> rfl
      rw [hΨΦ] at h1
      exact h1.symm
    let e : TangentSpace I3 x ≃L[ℝ] TangentSpace IN (Φ x) :=
      { toLinearMap := (mfderiv I3 IN Φ x).toLinearMap
        invFun := mfderiv IN I3 Ψ (Φ x)
        left_inv := fun v ↦ DFunLike.congr_fun hcomp v
        right_inv := fun w ↦ DFunLike.congr_fun hcomp' w
        continuous_toFun := (mfderiv I3 IN Φ x).continuous
        continuous_invFun := (mfderiv IN I3 Ψ (Φ x)).continuous }
    exact ⟨e, rfl⟩
  exact ⟨⟨(oN.pullback hΦ hΦ_inv (by simp)).reindex (finCongr (by simp))⟩⟩

/-- **Unconditional non-vacuity witness**: on the compact, connected, boundaryless, oriented
smooth `3`-manifold `M = UnitAddTorus (Fin 3)` with background metric
`g₀ = UnitAddTorus.flatMetric 3`, the strictly varying sequence of metrics
`gSeq j = (1 + 1 / (j + 1)) • g₀` simultaneously:
1. certifies orientability of `M` (`TauCeti.Orientable I3 M`),
2. lies in `ManifoldClass g₀ 3 3 V₁ V₂ D_diam` for concrete finite parameters,
3. satisfies all hypotheses of `mainTheorem` at `p = 10 > 3 * 3`, and
4. converges uniformly in `modifiedDpDist (gSeq j) g₀ 10 D` to `g₀.dpDist 10` for all `D ≥ D̄`. -/
theorem nonvacuity_witness_flatTorus3 :
    let M := UnitAddTorus (Fin 3)
    let I3 := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
    let g₀ := UnitAddTorus.flatMetric 3
    let gSeq : ℕ → ContMDiffRiemannianMetric I3 ∞ (Fin 3 → ℝ) (fun x : M ↦ TangentSpace I3 x) :=
      fun j ↦ g₀.rescale (fun _ ↦ 1 + 1 / ((j : ℝ) + 1)) contMDiff_const (fun _ ↦ by positivity)
    TauCeti.Orientable I3 M ∧
    (∃ V₁ V₂ D_diam : ℝ, 0 < V₁ ∧ 0 < V₂ ∧ 0 < D_diam ∧
      ∀ j : ℕ, gSeq j ∈ ManifoldClass g₀ 3 3 V₁ V₂ D_diam) ∧
    (∃ Dbar : ℝ, 0 < Dbar ∧ ∀ {D : ℝ}, Dbar ≤ D →
      TendstoUniformly
        (fun j (q : M × M) ↦ modifiedDpDist (gSeq j) g₀ 10 D q.1 q.2)
        (fun q : M × M ↦ g₀.dpDist 10 q.1 q.2) atTop) := by
  let M := UnitAddTorus (Fin 3)
  let I3 := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
  let g₀ := UnitAddTorus.flatMetric 3
  let c : ℕ → ℝ := fun j ↦ 1 + 1 / ((j : ℝ) + 1)
  have hc_pos : ∀ j, 0 < c j := fun j ↦ by dsimp only [c]; positivity
  have hc_ge1 : ∀ j, 1 ≤ c j := fun j ↦ by
    dsimp only [c]; linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
  have hc_le2 : ∀ j, c j ≤ 2 := fun j ↦ by
    dsimp only [c]
    have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  let gSeq : ℕ → ContMDiffRiemannianMetric I3 ∞ (Fin 3 → ℝ) (fun x : M ↦ TangentSpace I3 x) :=
    fun j ↦ g₀.rescale (fun _ ↦ c j) contMDiff_const (fun _ ↦ hc_pos j)
  have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hvol_real : g₀.volume.real Set.univ = 1 := by
    rw [Measure.real, flatMetric3_volume_univ', ENNReal.toReal_one]
  refine ⟨orientable_flatTorus3, ?_, ?_⟩
  · obtain ⟨Diam0, _, hDiam0⟩ := g₀.exists_toReal_edist_le_of_compactSpace
    let D₀ : ℝ := max Diam0 1
    have hD₀_pos : 0 < D₀ := lt_of_lt_of_le zero_lt_one (le_max_right Diam0 1)
    refine ⟨2 * Real.sqrt 3, Real.sqrt 3, Real.sqrt 2 * D₀, by positivity, by positivity,
      by positivity, fun j ↦ ?_⟩
    rw [mem_manifoldClass_iff]
    have hpt₁ : ∀ x : M, (g₀.metricNorm (gSeq j) x) ^ ((3 : ℝ) / 2) =
        (c j * Real.sqrt 3) ^ ((3 : ℝ) / 2) := fun x ↦ by
      dsimp only [gSeq, g₀]
      rw [Bundle.ContMDiffRiemannianMetric.metricNorm_rescale_const _ (hc_pos j) x, hrank,
        Nat.cast_ofNat]
    have hpt₂ : ∀ x : M, (g₀.invMetricNorm (gSeq j) x) ^ ((3 : ℝ) / 2) =
        ((c j)⁻¹ * Real.sqrt 3) ^ ((3 : ℝ) / 2) := fun x ↦ by
      dsimp only [gSeq, g₀]
      rw [Bundle.ContMDiffRiemannianMetric.invMetricNorm_rescale_const _ (hc_pos j) x, hrank,
        Nat.cast_ofNat]
    refine ⟨(integrable_const (μ := g₀.volume) ((c j * Real.sqrt 3) ^ ((3 : ℝ) / 2))).congr
        (Eventually.of_forall fun x ↦ (hpt₁ x).symm), ?_,
      (integrable_const (μ := g₀.volume) (((c j)⁻¹ * Real.sqrt 3) ^ ((3 : ℝ) / 2))).congr
        (Eventually.of_forall fun x ↦ (hpt₂ x).symm), ?_, ?_⟩
    · rw [integral_congr_ae (Eventually.of_forall hpt₁), integral_const, smul_eq_mul, hvol_real,
        one_mul, ← Real.rpow_mul (by positivity : 0 ≤ c j * Real.sqrt 3),
        show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (hc_le2 j) (Real.sqrt_nonneg 3)
    · rw [integral_congr_ae (Eventually.of_forall hpt₂), integral_const, smul_eq_mul, hvol_real,
        one_mul, ← Real.rpow_mul (by positivity : 0 ≤ (c j)⁻¹ * Real.sqrt 3),
        show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num, Real.rpow_one]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg 3) (inv_le_one_of_one_le₀ (hc_ge1 j))
    · intro x y
      have hsc : gSeq j = g₀.rescale (fun _ ↦ (Real.sqrt (c j)) ^ 2) contMDiff_const
          (fun _ ↦ sq_pos_of_pos (Real.sqrt_pos.mpr (hc_pos j))) := by
        ext z u v; dsimp only [gSeq, g₀]
        rw [Bundle.ContMDiffRiemannianMetric.rescale_inner,
          Bundle.ContMDiffRiemannianMetric.rescale_inner, Real.sq_sqrt (hc_pos j).le]
      have htop : g₀.edist x y ≠ ⊤ := ne_of_lt <|
        g₀.edist_lt_top_iff_mem_connectedComponent.mpr
          (by rw [PreconnectedSpace.connectedComponent_eq_univ x]; exact Set.mem_univ y)
      change (gSeq j).edist x y ≤ ENNReal.ofReal (Real.sqrt 2 * D₀)
      rw [hsc, g₀.edist_rescale_const_sq (Real.sqrt_pos.mpr (hc_pos j)) x y,
        ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul (Real.sqrt_le_sqrt (hc_le2 j))
        ((hDiam0 x y htop.lt_top).trans (le_max_left Diam0 1))
        ENNReal.toReal_nonneg (Real.sqrt_nonneg 2))
  · have hn3 : 3 ≤ Module.finrank ℝ (Fin 3 → ℝ) := by rw [hrank]
    have hp10 : 3 * (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) < (10 : ℝ) := by
      rw [hrank]; norm_num
    obtain ⟨Dbar, hDbar_pos, hDbar⟩ :=
      mainTheorem_tendstoUniformly_dpDist (I := I3) g₀ (p := 10) hn3 hp10
    refine ⟨Dbar, hDbar_pos, fun {D} hD ↦ ?_⟩
    refine hDbar hD gSeq (C := (2 * Real.sqrt 3) ^ ((3 : ℝ) / 2)) (fun j ↦ ?_) ?_
    · have hpt : ∀ x : M, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ (Fin 3 → ℝ) : ℝ) / 2) =
          (c j * Real.sqrt 3) ^ ((3 : ℝ) / 2) := fun x ↦ by
        dsimp only [gSeq, g₀]
        rw [Bundle.ContMDiffRiemannianMetric.metricNorm_rescale_const _ (hc_pos j) x, hrank,
          Nat.cast_ofNat]
      rw [integral_congr_ae (Eventually.of_forall hpt), integral_const, smul_eq_mul, hvol_real,
        one_mul]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (hc_le2 j) (Real.sqrt_nonneg 3)) (by positivity)
    · have hc_tend : Tendsto c atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      have hinv_tend : Tendsto (fun j ↦ (Real.sqrt 3 * |(c j)⁻¹ - 1|) ^ ((27 : ℝ) / 2))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun j ↦ Real.sqrt 3 * |(c j)⁻¹ - 1|) atTop (𝓝 0) := by
          simpa only [inv_one, sub_self, abs_zero, mul_zero] using
            ((hc_tend.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.const_mul
              (Real.sqrt 3)
        simpa only [Real.zero_rpow (by norm_num : (27 : ℝ) / 2 ≠ 0)] using
          h1.rpow_const (p := (27 : ℝ) / 2) (Or.inr (by positivity))
      refine hinv_tend.congr fun j ↦ ?_
      have himd : ∀ x : M, g₀.invMetricDiffNorm (gSeq j) g₀ x = Real.sqrt 3 * |(c j)⁻¹ - 1| := by
        intro x
        dsimp only [gSeq, g₀]
        rw [Bundle.ContMDiffRiemannianMetric.invMetricDiffNorm_self_eq]
        have hev : ∀ i : Fin (Module.finrank ℝ (Fin 3 → ℝ)),
            (((UnitAddTorus.flatMetric 3).relativeEigenvalues
              ((UnitAddTorus.flatMetric 3).rescale (fun _ ↦ c j) contMDiff_const
                (fun _ ↦ hc_pos j)) x i)⁻¹ ^ 2 - 1) ^ 2 = ((c j)⁻¹ - 1) ^ 2 := fun i ↦ by
          rw [Bundle.ContMDiffRiemannianMetric.relativeEigenvalues_rescale_const _ (hc_pos j) x i,
            inv_pow, Real.sq_sqrt (hc_pos j).le]
        simp_rw [hev, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hrank, Nat.cast_ofNat]
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
      have hexp : (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) * ((10 : ℝ) - 1) / 2 = (27 : ℝ) / 2 := by
        rw [hrank]; norm_num
      have hpt : ∀ x : M, (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^
          ((Module.finrank ℝ (Fin 3 → ℝ) : ℝ) * ((10 : ℝ) - 1) / 2) =
          (Real.sqrt 3 * |(c j)⁻¹ - 1|) ^ ((27 : ℝ) / 2) := fun x ↦ by
        rw [himd x, hexp]
      rw [integral_congr_ae (Eventually.of_forall hpt), integral_const, smul_eq_mul, hvol_real,
        one_mul]

end NonVacuityWitness

end

end Papers.arxiv_2311_13450
