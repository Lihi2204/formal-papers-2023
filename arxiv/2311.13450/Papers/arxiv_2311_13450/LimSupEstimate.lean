module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Allen, Edward Bryden, "Exploring a
   modification of dp convergence", arXiv:2311.13450 (v3), https://arxiv.org/abs/2311.13450, DOI:
   https://doi.org/10.1016/j.na.2024.113598. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13450.Defs

import PaperLib.Geometry.Riemannian.ManifoldMorreyCompactness
import PaperLib.Geometry.Riemannian.ManifoldSobolevMorrey
import PaperLib.Geometry.Riemannian.SphereSobolev.Space
import PaperLib.Geometry.Riemannian.UpperGradientChart
import PaperLib.Geometry.Riemannian.UpperGradientLift
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Pointwise Upper-Bound Estimate (`limsup`) for Modified `d_p` Distance (Theorem 3.3)

Formalizes Theorem 3.3 (`thm:pointwiseBelow`, `d_pFinal_v4.tex`,
Section 3) of Brian Allen and Edward Bryden, *Exploring a modification of `d_p` convergence*
(`arXiv:2311.13450v3`), for `C^k` Riemannian metrics (`k : ℕ∞ω`) on a compact connected
boundaryless `T₃` manifold `M` (`n ≥ 3`, `p > 5n / 2`, `η = 5n / 12`, `D > 0`):

* `limSupEst_eventually`: eventual `ε`-form of Theorem 3.3.
* `limSupEst`: `limsup` form in `ℝ≥0∞`. All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_13450

open Bundle Filter Manifold MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Pointwise

noncomputable section

/-! ### Section 1: Measure-Theoretic and Spectral Convergence Helpers -/

section MeasureSpectralHelpers

private lemma memLp_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {q : ℝ≥0∞} {f : X → ℝ} (hf : Continuous f) : MemLp f q μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x ↦ hC x (mem_univ x))

private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_mul_indicator {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {A : Set X} (hf : Integrable f μ) (hA : MeasurableSet A) :
    Integrable (fun x ↦ f x * A.indicator (fun _ ↦ (1 : ℝ)) x) μ :=
  (hf.indicator hA).congr (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])

private lemma add_rpow_le_two_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  have h1 : (a + b) ^ r ≤ (2 * max a b) ^ r :=
    Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hr
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]

private lemma holder_nonneg_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 1 < a) (hb : b = a / (a - 1)) {f g : X → ℝ} (hf_c : Continuous f)
    (hg_c : Continuous g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤ (∫ x, (f x) ^ a ∂μ) ^ (1 / a) * (∫ x, (g x) ^ b ∂μ) ^ (1 / b) := by
  have hconj : a.HolderConjugate b := by
    rw [hb]; exact Real.holderConjugate_iff.mpr ⟨ha, by field_simp [(sub_pos.mpr ha).ne']; ring⟩
  exact integral_mul_le_Lp_mul_Lq_of_nonneg hconj (Eventually.of_forall hf_nn)
    (Eventually.of_forall hg_nn) (memLp_of_continuous_compact hf_c)
    (memLp_of_continuous_compact hg_c)

private lemma tendsto_integral_zero_of_inMeasure_of_rpow_bound
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → X → ℝ} (hf_c : ∀ j, Continuous (f j))
    (hf_nn : ∀ j x, 0 ≤ f j x) (hmeas : ∀ δ > 0, Tendsto (fun j ↦ μ {x | δ < f j x}) atTop (𝓝 0))
    {q B : ℝ} (hq : 1 < q) (hB : ∀ j, ∫ x, (f j x) ^ q ∂μ ≤ B) :
    Tendsto (fun j ↦ ∫ x, f j x ∂μ) atTop (𝓝 0) := by
  set q' : ℝ := q / (q - 1)
  have hconj : q.HolderConjugate q' :=
    Real.holderConjugate_iff.mpr ⟨hq, by dsimp only [q']; field_simp [(sub_pos.mpr hq).ne']; ring⟩
  have hq'0 : 0 < q' := zero_lt_one.trans hconj.symm.lt
  rw [Metric.tendsto_atTop]; intro ε hε
  let V : ℝ := μ.real univ; let δ : ℝ := ε / (2 * (V + 1))
  have hδV : δ * V < ε / 2 := by
    have hV1 : V + 1 ≠ 0 := by positivity
    have : δ * (V + 1) = ε / 2 := by dsimp only [δ]; field_simp [hV1]
    nlinarith [show (0 : ℝ) < δ by positivity]
  set M₀ : ℝ := (max B 0) ^ (1 / q) + 1
  have hreal : Tendsto (fun j ↦ μ.real {x | δ < f j x}) atTop (𝓝 0) := by
    simp_rw [measureReal_def]; simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hmeas δ (by positivity))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (show Tendsto
      (fun j ↦ M₀ * (μ.real {x | δ < f j x}) ^ (1 / q')) atTop (𝓝 0) by
    simpa only [one_div, Real.zero_rpow (inv_ne_zero hq'0.ne'), mul_zero] using
      (hreal.rpow_const (p := 1 / q') (Or.inr (by positivity))).const_mul M₀)) (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hf_nn j))]
  let A : Set X := {x | δ < f j x}
  have hA_m : MeasurableSet A := (isOpen_lt continuous_const (hf_c j)).measurableSet
  have hfi : Integrable (f j) μ := integrable_of_continuous_compact (hf_c j)
  have hprod_i := integrable_mul_indicator hfi hA_m
  have hsplit : ∫ x, f j x ∂μ ≤ δ * V + ∫ x, f j x * A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
    (integral_mono hfi ((integrable_const δ).add hprod_i) fun x ↦ by
      dsimp only [Pi.add_apply]; by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, mul_one]; linarith [show (0 : ℝ) < δ by positivity]
      · rw [indicator_of_notMem hx, mul_zero, add_zero]; exact not_lt.mp hx).trans_eq
      (by simp_rw [Pi.add_apply]; rw [integral_add (integrable_const δ) hprod_i, integral_const,
        smul_eq_mul, mul_comm])
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (Eventually.of_forall (hf_nn j))
    (Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (memLp_of_continuous_compact (μ := μ) (hf_c j))
    ((memLp_const (1 : ℝ)).indicator hA_m.nullMeasurableSet)
  rw [show ∫ x, (A.indicator (fun _ : X ↦ (1 : ℝ)) x) ^ q' ∂μ = μ.real A from by
    rw [show (fun x : X ↦ (A.indicator (fun _ ↦ (1 : ℝ)) x) ^ q') = A.indicator (fun _ ↦ 1) from
        funext fun x ↦ by by_cases hx : x ∈ A <;> simp [hx, Real.zero_rpow hq'0.ne'],
      integral_indicator hA_m, setIntegral_const, smul_eq_mul, mul_one]] at hhol
  have hf_bd : (∫ x, (f j x) ^ q ∂μ) ^ (1 / q) ≤ M₀ :=
    (Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn j x) q)
      ((hB j).trans (le_max_left B 0)) (by positivity : (0 : ℝ) ≤ 1 / q)).trans (by linarith)
  have hsmall := hN j hj; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  linarith [hhol.trans (mul_le_mul_of_nonneg_right hf_bd (Real.rpow_nonneg measureReal_nonneg _))]

private lemma isFiniteMeasure_metricVolume {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {k : ℕ∞ω} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [MeasurableSpace M]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) :
    IsFiniteMeasure g₀.volume := by
  have : CompactSpace (WithMetric g₀) := (WithMetric.homeomorph g₀).symm.compactSpace
  rw [Bundle.ContMDiffRiemannianMetric.volume_def]; exact Measure.isFiniteMeasure_map _ _

private lemma spectral_inMeasure_and_lp_consequences {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {k : ℕ∞ω} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p C₂ : ℝ} (hn : 3 ≤ Module.finrank ℝ E) (hp : 5 * (Module.finrank ℝ E : ℝ) / 2 < p)
    (hmetBd : ∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C₂)
    (hinvConv : Tendsto
      (fun j ↦ (∫ x, (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ (p / (2 * (p - 1))) ∂g₀.volume) ^
        ((p - 1) / p))
      atTop (𝓝 0)) :
    let n : ℕ := Module.finrank ℝ E; let η : ℝ := 5 * (n : ℝ) / 12; let η' : ℝ := η / (η - 1)
    Tendsto (fun j ↦ ∫ x, (g₀.metricDiffNorm (gSeq j) g₀ x) ^ (p / (2 * (p - 1))) ∂g₀.volume)
        atTop (𝓝 0) ∧
      Tendsto (fun j ↦ ∫ x, |g₀.volumeRatio (gSeq j) x - 1| ^ (η' / p) ∂g₀.volume) atTop (𝓝 0) := by
  let μ₀ := g₀.volume; have _ : IsFiniteMeasure μ₀ := isFiniteMeasure_metricVolume g₀
  set n : ℕ := Module.finrank ℝ E; have hn_pos : 0 < n := by omega
  have hnR : (3 : ℝ) ≤ n := (by exact_mod_cast hn); have hnR_pos : (0 : ℝ) < n := by linarith
  have hp0 : 0 < p := (by linarith); have hp1 : 0 < p - 1 := by linarith
  set r : ℝ := p / (2 * (p - 1)); have hr_pos : 0 < r := by positivity
  set η : ℝ := 5 * (n : ℝ) / 12; have hη_gt1 : 1 < η := by dsimp only [η]; linarith
  set η' : ℝ := η / (η - 1); have hη'_pos : 0 < η' := div_pos (by linarith) (sub_pos.mpr hη_gt1)
  have hη'_lt_p : η' < p := by
    dsimp only [η', η]; rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 5 * (n : ℝ) / 12 - 1)]; nlinarith
  let imd j x := g₀.invMetricDiffNorm (gSeq j) g₀ x; let md j x := g₀.metricDiffNorm (gSeq j) g₀ x
  let mn j x := g₀.metricNorm (gSeq j) x; let P j x := g₀.volumeRatio (gSeq j) x
  let lam j x i := g₀.relativeEigenvalues (gSeq j) x i
  have hi_met j : Integrable (fun x ↦ (mn j x) ^ ((n : ℝ) / 2)) μ₀ :=
    integrable_of_continuous_compact ((g₀.continuous_metricNorm (gSeq j)).rpow_const fun _ ↦
      Or.inr (by positivity))
  have hinv_int : Tendsto (fun j ↦ ∫ x, (imd j x) ^ r ∂μ₀) atTop (𝓝 0) := by
    have h1 := hinvConv.rpow_const (p := p / (p - 1)) (Or.inr (by positivity))
    rw [Real.zero_rpow (div_pos hp0 hp1).ne'] at h1
    exact h1.congr fun j ↦ by
      rw [← Real.rpow_mul (integral_nonneg fun x ↦
          Real.rpow_nonneg (g₀.invMetricDiffNorm_nonneg _ _ x) r),
        show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]
  have hinv_meas : ∀ δ > 0, Tendsto (fun j ↦ μ₀ {x | δ < imd j x}) atTop (𝓝 0) := fun δ hδ ↦ by
    have hδr : 0 < δ ^ r := Real.rpow_pos_of_pos hδ r
    have hreal : Tendsto (fun j ↦ μ₀.real {x | δ < imd j x}) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun j ↦ ?_)
        (by simpa only [mul_zero] using hinv_int.const_mul (δ ^ r)⁻¹)
      have hint_j : Integrable (fun x ↦ (imd j x) ^ r) μ₀ := integrable_of_continuous_compact
        ((g₀.continuous_invMetricDiffNorm (gSeq j) g₀).rpow_const fun _ ↦ Or.inr hr_pos.le)
      have hmark : δ ^ r * μ₀.real {x | δ < imd j x} ≤ ∫ x, (imd j x) ^ r ∂μ₀ := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        exact (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_j.integrableOn
          (isOpen_lt continuous_const (g₀.continuous_invMetricDiffNorm (gSeq j) g₀)).measurableSet
          fun _ hx ↦ Real.rpow_le_rpow hδ.le hx.le hr_pos.le).trans
          (setIntegral_le_integral hint_j (Eventually.of_forall fun x ↦
            Real.rpow_nonneg (g₀.invMetricDiffNorm_nonneg _ _ x) r))
      have := mul_le_mul_of_nonneg_left hmark (inv_nonneg.mpr hδr.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hδr.ne', one_mul] at this
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hreal; rw [ENNReal.ofReal_zero] at hof
    exact hof.congr fun j ↦ ENNReal.ofReal_toReal (measure_ne_top μ₀ _)
  have hfrom_inv : ∀ {f : ℕ → M → ℝ},
      (∀ δ > 0, ∃ ε₀ > 0, ∀ j x, imd j x ≤ ε₀ → f j x ≤ δ) →
      ∀ δ > 0, Tendsto (fun j ↦ μ₀ {x | δ < f j x}) atTop (𝓝 0) := fun h δ hδ ↦ by
    obtain ⟨ε₀, hε₀, hle⟩ := h δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hinv_meas ε₀ hε₀)
      (fun _ ↦ bot_le) fun j ↦ measure_mono fun x hx ↦ ?_
    by_contra hnot; simp only [mem_ofPred_eq, not_lt] at hnot
    exact not_le_of_gt hx (hle j x hnot)
  have hlam_close : ∀ (j : ℕ) (x : M) {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ 1 / 2 → imd j x ≤ ε₀ →
      ∀ i : Fin n, |(lam j x i) ^ 2 - 1| ≤ 2 * ε₀ ∧ |lam j x i - 1| ≤ 2 * ε₀ :=
    fun j x {ε₀} hε₀ hε_half hle i ↦ by
      have hlam_pos : 0 < lam j x i := g₀.relativeEigenvalues_pos (gSeq j) x i
      have hinv_le : |(lam j x i)⁻¹ ^ 2 - 1| ≤ ε₀ :=
        (show |(lam j x i)⁻¹ ^ 2 - 1| ≤ imd j x by
          dsimp only [imd]; rw [g₀.invMetricDiffNorm_self_eq (gSeq j) x, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k ↦ ((lam j x k)⁻¹ ^ 2 - 1) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))).trans hle
      have hsq_hi : (lam j x i) ^ 2 ≤ 2 := by
        have hinv_lo : 1 / 2 ≤ (lam j x i)⁻¹ ^ 2 := by linarith [(abs_sub_le_iff.mp hinv_le).2]
        have hprod : (lam j x i) ^ 2 * (lam j x i)⁻¹ ^ 2 = 1 := by field_simp [hlam_pos.ne']
        nlinarith [sq_nonneg (lam j x i)]
      have hsq_diff : |(lam j x i) ^ 2 - 1| ≤ 2 * ε₀ := by
        rw [show (lam j x i) ^ 2 - 1 = (lam j x i) ^ 2 * (1 - (lam j x i)⁻¹ ^ 2) by
            field_simp [hlam_pos.ne'], abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm]
        exact mul_le_mul hsq_hi hinv_le (abs_nonneg _) (by positivity)
      have hfac : |(lam j x i) ^ 2 - 1| = |lam j x i - 1| * (lam j x i + 1) := by
        rw [show (lam j x i) ^ 2 - 1 = (lam j x i - 1) * (lam j x i + 1) by ring, abs_mul,
          abs_of_pos (show 0 < lam j x i + 1 by linarith)]
      exact ⟨hsq_diff, by nlinarith [abs_nonneg (lam j x i - 1)]⟩
  have hmetDiff_conv : Tendsto (fun j ↦ ∫ x, (md j x) ^ r ∂μ₀) atTop (𝓝 0) := by
    have hmetDiff_meas := hfrom_inv (f := fun j x ↦ (md j x) ^ r) fun δ hδ ↦ by
      let δ₁ : ℝ := δ ^ (1 / r); let ε₀ : ℝ := min (1 / 2) (δ₁ / (2 * Real.sqrt n + 1))
      have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
      refine ⟨ε₀, hε₀_pos, fun j x hle ↦ ?_⟩
      have h1 : md j x ≤ 2 * Real.sqrt n * ε₀ := by
        dsimp only [md]; rw [g₀.metricDiffNorm_self_eq (gSeq j) x]
        have hsum : ∑ i : Fin n, ((lam j x i) ^ 2 - 1) ^ 2 ≤ (n : ℝ) * (2 * ε₀) ^ 2 :=
          (Finset.sum_le_sum (g := fun _ : Fin n ↦ (2 * ε₀) ^ 2) fun i _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hlam_close j x hε₀_pos (min_le_left _ _) hle i).1 2).trans_eq (by simp [n])
        exact (Real.sqrt_le_sqrt hsum).trans_eq
          (by rw [Real.sqrt_mul hnR_pos.le, Real.sqrt_sq (by positivity)]; ring)
      have h2 : 2 * Real.sqrt n * ε₀ ≤ δ₁ := by
        have := (le_div_iff₀ (by positivity)).mp (min_le_right (1 / 2) (δ₁ / (2 * Real.sqrt n + 1)))
        nlinarith [hε₀_pos]
      exact (Real.rpow_le_rpow (g₀.metricDiffNorm_nonneg _ _ x) (h1.trans h2) hr_pos.le).trans_eq
        (by dsimp only [δ₁]; rw [one_div, Real.rpow_inv_rpow hδ.le hr_pos.ne'])
    set q : ℝ := (n : ℝ) / (2 * r)
    have hq_gt1 : 1 < q := by
      dsimp only [q, r]; rw [one_lt_div (by positivity),
        show 2 * (p / (2 * (p - 1))) = p / (p - 1) by field_simp [hp1.ne'], div_lt_iff₀ hp1]
      nlinarith
    have hrq : r * q = (n : ℝ) / 2 := by dsimp only [q]; field_simp [hr_pos.ne']
    refine tendsto_integral_zero_of_inMeasure_of_rpow_bound
      (fun j ↦ (g₀.continuous_metricDiffNorm (gSeq j) g₀).rpow_const fun _ ↦ Or.inr hr_pos.le)
      (fun j x ↦ Real.rpow_nonneg (g₀.metricDiffNorm_nonneg _ _ x) r) hmetDiff_meas hq_gt1
      (B := (2 * Real.sqrt 2) ^ ((n : ℝ) / 2) *
        (C₂ + (Real.sqrt n) ^ ((n : ℝ) / 2) * μ₀.real univ)) fun j ↦ ?_
    have hpt : ∀ x : M, ((md j x) ^ r) ^ q ≤ (2 * Real.sqrt 2) ^ ((n : ℝ) / 2) *
        ((mn j x) ^ ((n : ℝ) / 2) + (Real.sqrt n) ^ ((n : ℝ) / 2)) := fun x ↦ by
      rw [← Real.rpow_mul (g₀.metricDiffNorm_nonneg _ _ x), hrq]
      have hdiff_le : md j x ≤ Real.sqrt 2 * (mn j x + Real.sqrt n) := by
        dsimp only [md, mn]
        rw [g₀.metricDiffNorm_self_eq (gSeq j) x, g₀.metricNorm_eq_sqrt_sum_rpow_four (gSeq j) x]
        have hsum : ∑ i : Fin n, ((lam j x i) ^ 2 - 1) ^ 2 ≤
            2 * ((∑ i : Fin n, (lam j x i) ^ 4) + (n : ℝ)) :=
          (Finset.sum_le_sum fun i _ ↦ (by nlinarith [sq_nonneg ((lam j x i) ^ 2 + 1)] :
            ((lam j x i) ^ 2 - 1) ^ 2 ≤ 2 * ((lam j x i) ^ 4 + 1))).trans_eq
            (by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp [n])
        have hsq_add : Real.sqrt ((∑ i : Fin n, (lam j x i) ^ 4) + n) ≤
            Real.sqrt (∑ i : Fin n, (lam j x i) ^ 4) + Real.sqrt n := Real.sqrt_le_iff.mpr
          ⟨by positivity, by
            have hnn1 : 0 ≤ ∑ i : Fin n, (lam j x i) ^ 4 :=
              Finset.sum_nonneg fun _ _ ↦ by positivity
            nlinarith [Real.sq_sqrt hnn1, Real.sq_sqrt hnR_pos.le,
              Real.sqrt_nonneg (∑ i : Fin n, (lam j x i) ^ 4), Real.sqrt_nonneg n]⟩
        exact (Real.sqrt_le_sqrt hsum).trans <| (Real.sqrt_mul (by norm_num) _).trans_le
          (mul_le_mul_of_nonneg_left hsq_add (Real.sqrt_nonneg _))
      have h1 := Real.rpow_le_rpow (g₀.metricDiffNorm_nonneg _ _ x) hdiff_le
        (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
      rw [Real.mul_rpow (Real.sqrt_nonneg _)
        (add_nonneg (g₀.metricNorm_nonneg (gSeq j) x) (Real.sqrt_nonneg _))] at h1
      refine (h1.trans (mul_le_mul_of_nonneg_left (add_rpow_le_two_rpow
        (g₀.metricNorm_nonneg (gSeq j) x) (Real.sqrt_nonneg _) (by positivity))
        (by positivity))).trans_eq ?_
      rw [← mul_assoc, mul_comm ((Real.sqrt 2) ^ _),
        ← Real.mul_rpow (by norm_num) (Real.sqrt_nonneg 2)]
    have hi_rhs : Integrable (fun x ↦ (2 * Real.sqrt 2) ^ ((n : ℝ) / 2) *
        ((mn j x) ^ ((n : ℝ) / 2) + (Real.sqrt n) ^ ((n : ℝ) / 2))) μ₀ :=
      ((hi_met j).add (integrable_const _)).const_mul _
    refine ((integral_mono (integrable_of_continuous_compact
      (((g₀.continuous_metricDiffNorm (gSeq j) g₀).rpow_const fun _ ↦ Or.inr hr_pos.le)
        |>.rpow_const fun _ ↦ Or.inr (by positivity))) hi_rhs hpt).trans_eq
      (by rw [integral_const_mul, integral_add (hi_met j) (integrable_const _), integral_const,
        smul_eq_mul, mul_comm (μ₀.real univ)])).trans ?_
    gcongr; exact hmetBd j
  have hP_conv : Tendsto (fun j ↦ ∫ x, |P j x - 1| ^ (η' / p) ∂μ₀) atTop (𝓝 0) := by
    have hP_meas := hfrom_inv (f := fun j x ↦ |P j x - 1| ^ (η' / p)) fun δ hδ ↦ by
      have hα_pos : 0 < η' / p := div_pos hη'_pos hp0; let δ₁ : ℝ := δ ^ (p / η')
      have hcont_pow : ContinuousAt (fun t : ℝ ↦ max ((1 + t) ^ n - 1) (1 - (1 - t) ^ n)) 0 :=
        ((((continuous_const.add continuous_id).pow n).sub continuous_const).max
          (continuous_const.sub ((continuous_const.sub continuous_id).pow n))).continuousAt
      obtain ⟨t₀, ht₀_pos, ht₀⟩ := Metric.continuousAt_iff.mp hcont_pow δ₁ (by positivity)
      let t := min (1 / 2) (t₀ / 2); have ht_pos : 0 < t := lt_min (by norm_num) (half_pos ht₀_pos)
      have ht_bd : max ((1 + t) ^ n - 1) (1 - (1 - t) ^ n) < δ₁ := by
        have h1 := ht₀ (show dist t 0 < t₀ by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self ht₀_pos))
        simpa only [add_zero, sub_zero, one_pow, sub_self, max_self, Real.dist_eq] using
          (le_abs_self _).trans_lt h1
      let ε₀ := min (1 / 2) (t / 2); have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (half_pos ht_pos)
      refine ⟨ε₀, hε₀_pos, fun j x hle ↦ ?_⟩
      have h3 : 2 * ε₀ ≤ t := by linarith [min_le_right (1 / 2 : ℝ) (t / 2)]
      have hprod_le : P j x ≤ (1 + t) ^ n := by
        dsimp only [P]; rw [g₀.volumeRatio_eq_prod_relativeEigenvalues (gSeq j) x]
        exact (Finset.prod_le_prod₀ (g := fun _ : Fin n ↦ 1 + t)
          (fun i _ ↦ (g₀.relativeEigenvalues_pos _ x i).le) fun i _ ↦ by
            linarith [(abs_sub_le_iff.mp (hlam_close j x hε₀_pos (min_le_left _ _) hle i).2).1]
          ).trans_eq (by simp [n])
      have hprod_ge : (1 - t) ^ n ≤ P j x := by
        dsimp only [P]; rw [g₀.volumeRatio_eq_prod_relativeEigenvalues (gSeq j) x]
        exact (by simp [n] : (1 - t) ^ n = ∏ _i : Fin n, (1 - t)).trans_le
          (Finset.prod_le_prod₀ (fun _ _ ↦ by linarith [min_le_left (1 / 2 : ℝ) (t₀ / 2)])
            fun i _ ↦ by linarith [(abs_sub_le_iff.mp
              (hlam_close j x hε₀_pos (min_le_left _ _) hle i).2).2])
      have habs_lt : |P j x - 1| ≤ δ₁ := abs_sub_le_iff.mpr
        ⟨by linarith [le_max_left ((1 + t) ^ n - 1) (1 - (1 - t) ^ n)],
          by linarith [le_max_right ((1 + t) ^ n - 1) (1 - (1 - t) ^ n)]⟩
      exact (Real.rpow_le_rpow (abs_nonneg _) habs_lt hα_pos.le).trans_eq (by
        dsimp only [δ₁]; rw [← Real.rpow_mul hδ.le,
          show p / η' * (η' / p) = 1 by field_simp [hp0.ne', hη'_pos.ne'], Real.rpow_one])
    refine tendsto_integral_zero_of_inMeasure_of_rpow_bound
      (fun j ↦ (((g₀.continuous_volumeRatio (gSeq j)).sub continuous_const).abs).rpow_const
        fun _ ↦ Or.inr (div_nonneg hη'_pos.le hp0.le))
      (fun j x ↦ Real.rpow_nonneg (abs_nonneg _) _) hP_meas ((one_lt_div hη'_pos).mpr hη'_lt_p)
      (B := (n : ℝ) ^ (-(n : ℝ) / 4) * C₂ + μ₀.real univ) fun j ↦ ?_
    rw [show (fun x ↦ (|P j x - 1| ^ (η' / p)) ^ (p / η')) = fun x ↦ |P j x - 1| from funext
      fun _ ↦ by rw [← Real.rpow_mul (abs_nonneg _),
        show η' / p * (p / η') = 1 by field_simp [hp0.ne', hη'_pos.ne'], Real.rpow_one]]
    have hi_rhs : Integrable (fun x ↦ (n : ℝ) ^ (-(n : ℝ) / 4) * (mn j x) ^ ((n : ℝ) / 2) + 1) μ₀ :=
      ((hi_met j).const_mul _).add (integrable_const _)
    refine ((integral_mono (integrable_of_continuous_compact
      (((g₀.continuous_volumeRatio (gSeq j)).sub continuous_const).abs)) hi_rhs fun x ↦ by
        have h1 := g₀.volumeRatio_le_rpow_metricNorm (gSeq j) hn_pos x
        have h2 := g₀.volumeRatio_nonneg (gSeq j) x
        have h3 : |P j x - 1| ≤ P j x + 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        dsimp only [P, mn, Pi.sub_apply] at h3 ⊢; linarith).trans_eq (by
          rw [integral_add ((hi_met j).const_mul _) (integrable_const _), integral_const_mul,
            integral_const, smul_eq_mul, mul_one])).trans ?_
    gcongr; exact hmetBd j
  exact ⟨hmetDiff_conv, hP_conv⟩

end MeasureSpectralHelpers

/-! ### Section 2: Sobolev Exponent Upgrade (`W^{1,η} ∩ {‖∇u‖ ∈ L^p} ⊆ W^{1,p}`) -/

section SobolevUpgrade

open TauCeti.Manifold RiemannianManifold

private lemma lintegral_image_continuousLinearEquiv_eq {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [MeasureSpace F₁] [BorelSpace F₁] [(volume : Measure F₁).IsAddHaarMeasure]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [MeasureSpace F₂] [BorelSpace F₂] [(volume : Measure F₂).IsAddHaarMeasure] (L : F₁ ≃L[ℝ] F₂) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ {A : Set F₁}, MeasurableSet A →
      ∀ f : F₂ → ℝ≥0∞, ∫⁻ y in L '' A, f y ∂volume = c * ∫⁻ z in A, f (L z) ∂volume := by
  have hme : MeasurableEmbedding L := L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have : (Measure.map L volume).IsAddLeftInvariant := ⟨fun a ↦ by
    change Measure.map (a + ·) (Measure.map L volume) = Measure.map L volume
    rw [Measure.map_map (measurable_const_add a) L.continuous.measurable,
      show ((a + ·) ∘ (L : F₁ → F₂)) = (L : F₁ → F₂) ∘ (L.symm a + ·) from
        funext fun z ↦ by simp [map_add],
      ← Measure.map_map L.continuous.measurable (measurable_const_add (L.symm a)),
      MeasureTheory.map_add_left_eq_self]⟩
  have : IsFiniteMeasureOnCompacts (Measure.map L volume) := ⟨fun K hK ↦ by
    rw [Measure.map_apply L.continuous.measurable hK.measurableSet,
      show L ⁻¹' K = L.symm '' K from Set.ext fun z ↦
        ⟨fun hz ↦ ⟨L z, hz, L.symm_apply_apply z⟩, fun ⟨_, hy, h⟩ ↦ by simpa [← h] using hy⟩]
    exact (hK.image L.symm.continuous).measure_lt_top⟩
  have : (Measure.map L volume).IsOpenPosMeasure := ⟨fun U hU ⟨y, hy⟩ ↦ by
    rw [Measure.map_apply L.continuous.measurable hU.measurableSet]
    exact Measure.IsOpenPosMeasure.open_pos _ (hU.preimage L.continuous)
      ⟨L.symm y, by simpa using hy⟩⟩
  have : (Measure.map L volume).IsAddHaarMeasure := ⟨⟩
  let c : ℝ≥0∞ := (Measure.addHaarScalarFactor volume (Measure.map L volume) : ℝ≥0∞)
  have hmap : (volume : Measure F₂) = c • Measure.map L volume := by
    simpa [c] using Measure.isAddLeftInvariant_eq_smul volume (Measure.map L volume)
  refine ⟨c, ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
    ENNReal.coe_ne_top, fun {A} hA f ↦ ?_⟩
  rw [← lintegral_indicator (hme.measurableSet_image.mpr hA)]
  nth_rw 1 [hmap]; rw [lintegral_smul_measure, hme.lintegral_map]; congr 1
  rw [← lintegral_indicator hA]; refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ A
  · simp [indicator_of_mem hz, indicator_of_mem (mem_image_of_mem L hz)]
  · simp [indicator_of_notMem hz,
      indicator_of_notMem (show L z ∉ L '' A from fun ⟨_, hw, h⟩ ↦ hz (L.injective h ▸ hw))]

private lemma lintegral_rpow_enorm_le_of_lp_norm_le {α E' : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E'] {μ : Measure α} {p c : ℝ} (hp0 : 0 < p) (hc : 0 ≤ c)
    (f : Lp E' (ENNReal.ofReal p) μ) (hf : ‖f‖ ≤ c ^ (1 / p)) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal c := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hnorm := Lp.norm_def f; have hfin := Lp.eLpNorm_lt_top f
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp0.le] at hnorm
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp0.le] at hfin
  have h1 : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ).toReal ^ (1 / p) ≤ c ^ (1 / p) := by
    rw [ENNReal.toReal_rpow]; exact hnorm ▸ hf
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) h1 hp0.le
  rw [one_div, Real.rpow_inv_rpow ENNReal.toReal_nonneg hp0.ne',
    Real.rpow_inv_rpow hc hp0.ne'] at h2
  rw [← ENNReal.ofReal_toReal hfin.ne]; exact ENNReal.ofReal_le_ofReal h2

private lemma integrable_and_tendsto_rpow_of_lintegral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℝ} (hp0 : 0 < p) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {f : ℕ → X → ℝ} (hf_nn : ∀ k x, 0 ≤ f k x) (hf_aesm : ∀ k, AEStronglyMeasurable (f k) μ)
    (hbd : ∀ k, ∫⁻ x, ENNReal.ofReal (f k x) ^ p ∂μ ≤ C * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k)) :
    (∀ k, Integrable (fun x ↦ (f k x) ^ p) μ) ∧
      Tendsto (fun k ↦ ∫ x, (f k x) ^ p ∂μ) atTop (𝓝 0) := by
  have hmeas : ∀ k, AEStronglyMeasurable (fun x ↦ (f k x) ^ p) μ := fun k ↦
    (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable (hf_aesm k)
  have heq : ∀ k, (fun x ↦ ENNReal.ofReal ((f k x) ^ p)) = fun x ↦ ENNReal.ofReal (f k x) ^ p :=
    fun k ↦ funext fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (hf_nn k x) hp0.le).symm
  refine ⟨fun k ↦ ⟨hmeas k, ?_⟩, squeeze_zero
    (fun k ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn k x) p) (fun k ↦ ?_) (by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C.toReal)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)))⟩
  · rw [HasFiniteIntegral, show (fun x ↦ ‖(f k x) ^ p‖ₑ) = fun x ↦ ENNReal.ofReal (f k x) ^ p from
      funext fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn k x) p),
        ENNReal.ofReal_rpow_of_nonneg (hf_nn k x) hp0.le]]
    exact (hbd k).trans_lt (ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top)
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf_nn k x) p) (hmeas k), heq k]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hbd k)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])

private lemma single_chart_hasWeakMGradientLp_upgrade_inner
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    {N : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) 1 N] [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, F) x)]
    [IsContinuousRiemannianBundle F (fun x : N ↦ TangentSpace 𝓘(ℝ, F) x)]
    {η p : ℝ} (hη : 1 < η) (hηp : η ≤ p) {u : N → ℝ} (hu_cont : Continuous u)
    {g : (x : N) → TangentSpace 𝓘(ℝ, F) x} (hWη : HasWeakMGradientLp 𝓘(ℝ, F) η u g)
    (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (riemannianVolume 𝓘(ℝ, F) N))
    (α : N) {z₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))} {r : ℝ} (hr : 0 < r)
    (hball : closure (ball z₀ (2 * r)) ⊆ chartEuclidTarget (I := 𝓘(ℝ, F)) α)
    {χ : N → ℝ} (hχ_c1 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) 1 χ)
    (hχ_supp : tsupport χ ⊆ chartEuclidParam (I := 𝓘(ℝ, F)) α '' closedBall z₀ (3 * r / 4)) :
    HasWeakMGradientLp 𝓘(ℝ, F) p (fun x ↦ χ x * u x)
      (fun x ↦ χ x • g x + u x • mgradient 𝓘(ℝ, F) χ x) := by
  let I' := 𝓘(ℝ, F); let dV := riemannianVolume I' N; let φ := extChartAt I' α
  let L := chartEuclidEquiv F; let P := chartEuclidParam (I := I') α
  let rep := chartGradientRep (I := I') α; let mgr (f : N → ℝ) := mgradient I' f
  have hp1 : 1 < p := lt_of_lt_of_le hη hηp; have hp0 : 0 < p := zero_lt_one.trans hp1
  have _ : Fact (1 ≤ ENNReal.ofReal η) := ⟨by simpa using ENNReal.ofReal_le_ofReal hη.le⟩
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
  let B34 := closedBall z₀ (3 * r / 4); let S : Set F := L.symm '' B34
  let Ω : Opens F := ⟨L.symm '' ball z₀ r, L.symm.isOpenMap _ isOpen_ball⟩
  have hS_cpt : IsCompact S := (isCompact_closedBall _ _).image L.symm.continuous
  have hS_m : MeasurableSet S := hS_cpt.isClosed.measurableSet
  have hS_sub : S ⊆ (Ω : Set F) := image_mono (closedBall_subset_ball (by linarith))
  have h2r_cpt : IsCompact (closure (ball z₀ (2 * r))) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have h2r_t : ball z₀ (2 * r) ⊆ chartEuclidTarget (I := I') α := subset_closure.trans hball
  have hcb_cpt := (isCompact_closedBall z₀ r).image L.symm.continuous
  have hΩ_cl : closure (Ω : Set F) ⊆ L.symm '' closedBall z₀ r :=
    closure_minimal (image_mono ball_subset_closedBall) hcb_cpt.isClosed
  have hΩ_cpt : IsCompact (closure (Ω : Set F)) := hcb_cpt.of_isClosed_subset isClosed_closure hΩ_cl
  have hmem_t {z} (hz : z ∈ ball z₀ (2 * r)) : L.symm z ∈ φ.target := by
    have ht := h2r_t hz; rwa [chartEuclidTarget_def, mem_preimage] at ht
  have hΩ_sub : closure (Ω : Set F) ⊆ φ.target := hΩ_cl.trans fun _ ⟨z, hz, h⟩ ↦
    h ▸ hmem_t (closedBall_subset_ball (by linarith) hz)
  obtain ⟨Uη, hUη_v, hUη_g⟩ := hWη.exists_w1p_pullback (I := I') hη α Ω hΩ_cpt hΩ_sub
  obtain ⟨m_ρ, hm_ρ, M_ρ, _, C_v, _, C_inv, _, hρ_bd, hfwd_bd, hinv_bd⟩ :=
    exists_chartEuclidParam_bounds (I := I') α h2r_cpt hball
  obtain ⟨cL, hcL0, hcL_top, hL_int⟩ := lintegral_image_continuousLinearEquiv_eq L.symm
  have hmfderiv_eq : ∀ y ∈ (Ω : Set F), ∀ w : F,
      mfderiv 𝓘(ℝ, F) I' φ.symm y w = chartEuclidDeriv (I := I') α (L y) (L w) := fun y hy w ↦ by
    have hd1 : HasMFDerivAt 𝓘(ℝ, F) I' φ.symm (L.symm (L y)) (mfderiv 𝓘(ℝ, F) I' φ.symm y) := by
      rw [L.symm_apply_apply]
      exact (((contMDiffOn_extChartAt_symm α).contMDiffAt ((isOpen_extChartAt_target α).mem_nhds
        (hΩ_sub (subset_closure hy)))).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have hcomp := hd1.comp (L y) L.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    rw [show (φ.symm ∘ L.symm) = P from funext fun z ↦ (chartEuclidParam_def (I := I') α z).symm]
      at hcomp
    have hmf := DFunLike.congr_fun hcomp.mfderiv (L w)
    change _ = (mfderiv 𝓘(ℝ, F) I' φ.symm y) (L.symm (L w)) at hmf
    rw [L.symm_apply_apply] at hmf; rw [chartEuclidDeriv_def]; exact hmf.symm
  have hnorm_pt : ∀ {x₁ x₂ : N}, x₁ = x₂ → ∀ u : F,
      @norm (TangentSpace I' x₁) _ u = @norm (TangentSpace I' x₂) _ u := by rintro x _ rfl u; rfl
  have hsq_le : ∀ {x c : ℝ}, 0 ≤ x → 0 ≤ c → x ^ 2 ≤ c * x → x ≤ c := fun {x c} hx hc h ↦ by
    by_cases h0 : x = 0; · rw [h0]; exact hc
    · nlinarith [lt_of_le_of_ne hx (Ne.symm h0)]
  set Cg := C_v * ‖L.toContinuousLinearMap‖; set Cgi := ‖L.symm.toContinuousLinearMap‖ * C_inv
  have hrep_le : ∀ y ∈ (Ω : Set F), ∀ v : TangentSpace I' (φ.symm y), ‖rep y v‖ ≤ Cg * ‖v‖ := by
    rintro _ ⟨z, hz, rfl⟩ v; set ξ := rep (L.symm z) v
    have hCv_nn : 0 ≤ C_v := by
      have := hfwd_bd z (subset_closure (ball_subset_ball (by linarith) hz)) 0; linarith
    have hfwd_z : @norm (TangentSpace I' (φ.symm (L.symm z))) _
        (chartEuclidDeriv (I := I') α z (L ξ)) ≤ C_v * ‖L ξ‖ :=
      (hnorm_pt (chartEuclidParam_def (I := I') α z).symm _).trans_le
        (hfwd_bd z (subset_closure (ball_subset_ball (by linarith) hz)) (L ξ))
    refine hsq_le (norm_nonneg ξ) (by positivity) (calc
      ‖ξ‖ ^ 2 = inner ℝ ξ ξ := (real_inner_self_eq_norm_sq ξ).symm
      _ = inner ℝ v (chartEuclidDeriv (I := I') α z (L ξ)) := by
          rw [inner_chartGradientRep, hmfderiv_eq _ ⟨z, hz, rfl⟩, L.apply_symm_apply]
      _ ≤ ‖v‖ * @norm (TangentSpace I' (φ.symm (L.symm z))) _ _ :=
          real_inner_le_norm (F := TangentSpace I' (φ.symm (L.symm z))) v _
      _ ≤ ‖v‖ * (C_v * (‖L.toContinuousLinearMap‖ * ‖ξ‖)) := mul_le_mul_of_nonneg_left
          (hfwd_z.trans (mul_le_mul_of_nonneg_left (L.toContinuousLinearMap.le_opNorm ξ) hCv_nn))
          (norm_nonneg v)
      _ = (Cg * ‖v‖) * ‖ξ‖ := by ring)
  have hv_le_rep : ∀ y ∈ (Ω : Set F), ∀ v : TangentSpace I' (φ.symm y), ‖v‖ ≤ Cgi * ‖rep y v‖ := by
    rintro _ ⟨z, hz, rfl⟩ v; let w : F := L.symm (chartEuclidDerivInv (I := I') α z v)
    have hdw : mfderiv 𝓘(ℝ, F) I' φ.symm (L.symm z) w = v := by
      rw [hmfderiv_eq _ ⟨z, hz, rfl⟩ w, L.apply_symm_apply, L.apply_symm_apply]
      exact chartEuclidDeriv_chartEuclidDerivInv (I := I') α
        (h2r_t (ball_subset_ball (by linarith) hz)) v
    have hinv_z : ‖chartEuclidDerivInv (I := I') α z v‖ ≤ C_inv * ‖v‖ :=
      (hinv_bd z (subset_closure (ball_subset_ball (by linarith) hz)) v).trans_eq
        (congrArg (C_inv * ·) (hnorm_pt (chartEuclidParam_def (I := I') α z) v))
    refine hsq_le (norm_nonneg v) (by positivity) (calc
      ‖v‖ ^ 2 = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
      _ = inner ℝ (rep (L.symm z) v) w := by rw [← hdw, inner_chartGradientRep]
      _ ≤ ‖rep (L.symm z) v‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ ‖rep (L.symm z) v‖ * (‖L.symm.toContinuousLinearMap‖ * (C_inv * ‖v‖)) :=
          mul_le_mul_of_nonneg_left ((L.symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hinv_z (norm_nonneg _))) (norm_nonneg _)
      _ = (Cgi * ‖rep (L.symm z) v‖) * ‖v‖ := by ring)
  have _ : IsFiniteMeasure ((volume : Measure F).restrict (Ω : Set F)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hΩ_cpt.measure_lt_top⟩
  have hu_loc_lp : MemLp (fun y ↦ u (φ.symm y)) (ENNReal.ofReal p)
      ((volume : Measure F).restrict (Ω : Set F)) := by
    have hcont : ContinuousOn (fun y ↦ u (φ.symm y)) (closure (Ω : Set F)) :=
      hu_cont.comp_continuousOn ((contMDiffOn_extChartAt_symm (n := 1) α).continuousOn.mono hΩ_sub)
    obtain ⟨Cu, hCu⟩ := hΩ_cpt.exists_bound_of_continuousOn hcont
    exact MemLp.of_bound ((hcont.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
      Cu ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ hCu y (subset_closure hy))
  have hG_loc_lp : MemLp (fun y ↦ rep y (g (φ.symm y))) (ENNReal.ofReal p)
      ((volume : Measure F).restrict (Ω : Set F)) := by
    have hG_aesm := (Lp.aestronglyMeasurable (W1p.gradient Uη)).congr hUη_g
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hG_aesm, ENNReal.toReal_ofReal hp0.le]
    have hg_fin : ∫⁻ x, ‖g x‖ₑ ^ p ∂dV < ⊤ := by
      have h1 := memLp_iff.mp hg_lp
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hg_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h1
      simpa only [eNorm_norm] using h1
    have hle1 : ∫⁻ y in (Ω : Set F), ‖rep y (g (φ.symm y))‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal Cg ^ p * ∫⁻ y in (Ω : Set F), ‖g (φ.symm y)‖ₑ ^ p ∂volume := by
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono_ae ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ ?_)
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hrep_le y hy _)) hp0.le
    have hle2 : ∫⁻ y in (Ω : Set F), ‖g (φ.symm y)‖ₑ ^ p ∂volume ≤
        cL * (ENNReal.ofReal m_ρ⁻¹ * ∫⁻ x, ‖g x‖ₑ ^ p ∂dV) := by
      change ∫⁻ y in L.symm '' ball z₀ r, ‖g (φ.symm y)‖ₑ ^ p ∂volume ≤ _
      rw [hL_int isOpen_ball.measurableSet]
      refine mul_le_mul_right ((lintegral_mono_set (ball_subset_ball (by linarith))).trans <|
        (lintegral_congr fun z ↦ by rw [chartEuclidParam_def (I := I') α z]).le.trans
          (setLIntegral_chartEuclidParam_le (I := I') α isOpen_ball.measurableSet h2r_t hm_ρ
            (fun z hz ↦ (hρ_bd z (subset_closure hz)).1) (fun x ↦ ‖g x‖ₑ ^ p))) cL
    exact (hle1.trans (mul_le_mul_right hle2 _)).trans_lt (by finiteness)
  let Up : W1p (volume : Measure F) Ω (ENNReal.ofReal p) := W1p.mk (hu_loc_lp.toLp _)
    (hG_loc_lp.toLp _) (((W1p.hasWeakFDerivOn Uη).congr_ae
      (hUη_v.trans hu_loc_lp.coeFn_toLp.symm)).congr_ae_deriv
      ((hUη_g.trans hG_loc_lp.coeFn_toLp.symm).mono fun _ h ↦ by dsimp only; rw [h]))
  obtain ⟨W, hWv, hWg⟩ :=
    W1p.exists_top_value_gradient_ae_eq_on_of_isCompact ENNReal.ofReal_ne_top Up hS_cpt hS_sub
  have hW_val_S : ∀ᵐ y ∂((volume : Measure F).restrict S), W1p.value W y = u (φ.symm y) := by
    filter_upwards [(ae_restrict_iff' hS_m).mpr hWv,
      ae_restrict_of_ae_restrict_of_subset hS_sub hu_loc_lp.coeFn_toLp] with _ h1 h2
    rw [h1, W1p.value_mk]; exact h2
  have hW_grad_S : ∀ᵐ y ∂((volume : Measure F).restrict S),
      W1p.gradient W y = rep y (g (φ.symm y)) := by
    filter_upwards [(ae_restrict_iff' hS_m).mpr hWg,
      ae_restrict_of_ae_restrict_of_subset hS_sub hG_loc_lp.coeFn_toLp] with _ h1 h2
    rw [h1, W1p.gradient_mk]; exact h2
  have hex_tf (k : ℕ) : ∃ tf : TestFunction (⊤ : Opens F) ℝ ⊤,
      ‖W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) tf - W‖ < ((2 : ℝ)⁻¹ ^ k) ^ (1 / p) := by
    obtain ⟨tf, htf⟩ := Metric.denseRange_iff.mp
      (W1p.denseRange_ofTestFunctionₗ_top (E := F) (mu := volume) (p := ENNReal.ofReal p)
        ENNReal.ofReal_ne_top) W (((2 : ℝ)⁻¹ ^ k) ^ (1 / p)) (by positivity)
    exact ⟨tf, by rwa [dist_comm, dist_eq_norm] at htf⟩
  choose tfSeq htf_dist using hex_tf
  have hlift (k : ℕ) : ∃ ψ : N → ℝ, ContMDiff I' 𝓘(ℝ) 1 ψ ∧
      ∀ y ∈ L.symm '' ball z₀ (7 * r / 8), ψ (φ.symm y) = (tfSeq k : F → ℝ) y := by
    let b : ContDiffBump z₀ := ⟨7 * r / 8, 15 * r / 16, by linarith, by linarith⟩
    let w : F → ℝ := fun y ↦ b (L y) * (tfSeq k : F → ℝ) y
    have hts_w : tsupport w ⊆ L.symm '' closedBall z₀ (15 * r / 16) :=
      closure_minimal (fun y hy ↦ ⟨L y, by
        have h := subset_tsupport b (Function.mem_support.mpr (left_ne_zero_of_mul
          (Function.mem_support.mp hy)))
        rwa [b.tsupport_eq] at h, L.symm_apply_apply y⟩)
        ((isCompact_closedBall _ _).image L.symm.continuous).isClosed
    obtain ⟨ψ, hψ_c1, _, _, hψ_eq⟩ := exists_contMDiff_comp_extChartAt_symm_eq (I := I')
      (((b.contDiff (n := (1 : ℕ∞))).comp L.contDiff).mul ((tfSeq k).contDiff.of_le (by simp)))
      (((isCompact_closedBall _ _).image L.symm.continuous).of_isClosed_subset
        (isClosed_tsupport w) hts_w)
      (hts_w.trans fun _ ⟨z, hz, h⟩ ↦ h ▸ hmem_t (closedBall_subset_ball (by linarith) hz))
    refine ⟨ψ, hψ_c1, fun y ⟨z, hz, hzy⟩ ↦ ?_⟩
    rw [hψ_eq y (hzy ▸ hmem_t (ball_subset_ball (by linarith) hz))]
    simp [← hzy, b.one_of_mem_closedBall (ball_subset_closedBall hz)]
  choose ψSeq hψ_c1 hψ_eq using hlift
  have hS_nb : S ⊆ L.symm '' ball z₀ (7 * r / 8) :=
    image_mono (closedBall_subset_ball (by linarith))
  have hψ_grad : ∀ (k : ℕ) {y : F}, y ∈ S →
      rep y (mgr (ψSeq k) (φ.symm y)) = ∇ (tfSeq k : F → ℝ) y := fun k y hy ↦ by
    dsimp only [rep, mgr, φ]
    rw [chartGradientRep_mgradient_eq_gradient α (hψ_c1 k) (hΩ_sub (subset_closure (hS_sub hy)))]
    unfold _root_.gradient; congr 1; exact EventuallyEq.fderiv_eq (eventually_of_mem
      ((L.symm.isOpenMap _ isOpen_ball).mem_nhds (hS_nb hy)) fun y' hy' ↦ hψ_eq k y' hy')
  let uSeq (k : ℕ) (x : N) : ℝ := χ x * ψSeq k x
  let G (x : N) : TangentSpace I' x := χ x • g x + u x • mgr χ x
  have huSeq_c1 (k : ℕ) : ContMDiff I' 𝓘(ℝ) 1 (uSeq k) := hχ_c1.mul (hψ_c1 k)
  obtain ⟨Cχ0, hCχ0⟩ := isCompact_univ.exists_bound_of_continuousOn hχ_c1.continuous.continuousOn
  obtain ⟨Cχ1, hCχ1⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_norm_mgradient hχ_c1).continuousOn
  let Mχ0 : ℝ := max Cχ0 0; let Mχ1 : ℝ := max Cχ1 0
  have hχ_bd (x : N) : |χ x| ≤ Mχ0 :=
    (by simpa [Real.norm_eq_abs] using hCχ0 x (mem_univ x) : |χ x| ≤ Cχ0).trans (le_max_left _ _)
  have hgradχ_bd (x : N) : ‖mgr χ x‖ ≤ Mχ1 :=
    (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hCχ1 x (mem_univ x) :
      ‖mgr χ x‖ ≤ Cχ1).trans (le_max_left _ _)
  let PK : Set N := φ.symm '' S
  have hPK_eq : PK = P '' B34 := Set.ext fun _ ↦ by
    simp only [PK, S, B34, L, φ, P, mem_image, exists_exists_and_eq_and, chartEuclidParam_def]
  have hpush_S : ∀ (f : N → ℝ≥0∞), (∀ x, x ∉ PK → f x = 0) →
      ∫⁻ x, f x ∂dV ≤ ENNReal.ofReal M_ρ * cL⁻¹ * ∫⁻ y in S, f (φ.symm y) ∂volume := fun f h0 ↦ by
    have hPK_m : MeasurableSet PK := hPK_eq ▸ ((isCompact_closedBall _ _).image_of_continuousOn
      ((contMDiffOn_chartEuclidParam (I := I') α).continuousOn.mono
        fun z hz ↦ h2r_t (closedBall_subset_ball (by linarith) hz))).isClosed.measurableSet
    rw [show ∫⁻ x, f x ∂dV = ∫⁻ x in PK, f x ∂dV from by
        rw [← lintegral_indicator hPK_m]
        exact lintegral_congr fun x ↦ by by_cases hx : x ∈ PK <;> simp [hx, h0],
      hPK_eq, setLIntegral_chartEuclidParam_eq (I := I') α isClosed_closedBall.measurableSet
        (fun z hz ↦ h2r_t (closedBall_subset_ball (by linarith) hz)) f,
      show ∫⁻ y in S, f (φ.symm y) ∂volume = cL * ∫⁻ z in B34, f (P z) ∂volume from by
        simpa only [P, chartEuclidParam_def] using
          hL_int isClosed_closedBall.measurableSet (fun y ↦ f (φ.symm y)),
      mul_assoc, ← mul_assoc cL⁻¹, ENNReal.inv_mul_cancel hcL0 hcL_top, one_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae ((ae_restrict_mem isClosed_closedBall.measurableSet).mono fun z hz ↦
      mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (hρ_bd z (subset_closure (closedBall_subset_ball (by linarith) hz))).2) _)
  let Tk (k : ℕ) := W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) (tfSeq k); let Dk k := Tk k - W
  have hval_S (k : ℕ) : ∫⁻ y in S, ‖(tfSeq k : F → ℝ) y - u (φ.symm y)‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    have hv1 : (W1p.value (Dk k) : F → ℝ) =ᵐ[volume] (W1p.value (Tk k) : F → ℝ) - W1p.value W := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using W1p.value_sub_ae (Tk k) W
    refine ((lintegral_congr_ae (by
      filter_upwards [hW_val_S, ae_restrict_of_ae hv1, ae_restrict_of_ae
        (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := ENNReal.ofReal p) (tfSeq k))]
        with y hy h1 h2
      rw [h1, Pi.sub_apply, h2, hy])).le.trans (lintegral_mono_set fun _ _ ↦ trivial)).trans
        (lintegral_rpow_enorm_le_of_lp_norm_le hp0 (by positivity) (W1p.value (Dk k))
          ((W1p.norm_value_le _).trans (htf_dist k).le))
  have hgrad_S (k : ℕ) : ∫⁻ y in S, ‖∇ (tfSeq k : F → ℝ) y - rep y (g (φ.symm y))‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    have hcoe : ⇑(W1p.gradient (Tk k) - W1p.gradient W) =ᵐ[volume]
        ⇑(W1p.gradient (Tk k)) - ⇑(W1p.gradient W) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_sub _ (W1p.gradient W)
    refine ((lintegral_congr_ae (by
      filter_upwards [hW_grad_S, ae_restrict_of_ae hcoe, ae_restrict_of_ae
        (W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := ENNReal.ofReal p) (tfSeq k))]
        with y hy h1 h2
      rw [show W1p.gradient (Dk k) = _ from W1p.gradient_sub _ W, h1, Pi.sub_apply, h2, hy]
      )).le.trans (lintegral_mono_set fun _ _ ↦ trivial)).trans
        (lintegral_rpow_enorm_le_of_lp_norm_le hp0 (by positivity) (W1p.gradient (Dk k))
          ((W1p.norm_gradient_le _).trans (htf_dist k).le))
  let C_val : ℝ≥0∞ := ENNReal.ofReal M_ρ * cL⁻¹ * ENNReal.ofReal Mχ0 ^ p
  let C_gr : ℝ≥0∞ := ENNReal.ofReal M_ρ * cL⁻¹ * (2 : ℝ≥0∞) ^ p *
    (ENNReal.ofReal (Mχ0 * Cgi) ^ p + ENNReal.ofReal Mχ1 ^ p)
  have hval_err (k : ℕ) : ∫⁻ x, ENNReal.ofReal |uSeq k x - χ x * u x| ^ p ∂dV ≤
      C_val * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    refine (hpush_S _ fun x hx ↦ by
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hx (hPK_eq ▸ hχ_supp ht)
      simp [uSeq, hχ0, ENNReal.zero_rpow_of_pos hp0]).trans ?_
    have hle : ∫⁻ y in S, ENNReal.ofReal |uSeq k (φ.symm y) - χ (φ.symm y) * u (φ.symm y)| ^ p
          ∂volume ≤
        ENNReal.ofReal Mχ0 ^ p * ∫⁻ y in S, ‖(tfSeq k : F → ℝ) y - u (φ.symm y)‖ₑ ^ p ∂volume := by
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono_ae ((ae_restrict_mem hS_m).mono fun y hy ↦ ?_)
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; dsimp only [uSeq]
      rw [hψ_eq k y (hS_nb hy), ← mul_sub, ← ofReal_norm, Real.norm_eq_abs,
        ← ENNReal.ofReal_mul (le_max_right Cχ0 0), abs_mul]
      exact ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hχ_bd _) (abs_nonneg _))) hp0.le
    exact (mul_le_mul_right (hle.trans (mul_le_mul_right (hval_S k) _)) _).trans_eq
      (by dsimp only [C_val]; ring)
  have hgrad_err (k : ℕ) : ∫⁻ x, ENNReal.ofReal ‖mgr (uSeq k) x - G x‖ ^ p ∂dV ≤
      C_gr * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    refine (hpush_S _ fun x hx ↦ by
      have hnt : x ∉ tsupport χ := fun ht ↦ hx (hPK_eq ▸ hχ_supp ht)
      have hχ_ev : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
      have hmg0 : ∀ {H : N → ℝ}, H =ᶠ[𝓝 x] 0 → mgr H x = 0 := fun {H} hH ↦
        ext_inner_right ℝ fun w ↦ by
          rw [inner_mgradient, inner_zero_left]
          have hd : mfderiv I' 𝓘(ℝ) H x = 0 := by
            rw [hH.mfderiv_eq]; exact mfderiv_const (I := I') (I' := 𝓘(ℝ)) (c := (0 : ℝ))
          exact congrFun (congrArg DFunLike.coe hd) w
      dsimp only [G]
      rw [hmg0 (hχ_ev.mono fun y hy ↦ by simp [uSeq, hy]), hmg0 hχ_ev,
        image_eq_zero_of_notMem_tsupport hnt, zero_smul, smul_zero, add_zero, sub_zero, norm_zero,
        ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0]).trans ?_
    have hpt_S : ∀ y ∈ S, ENNReal.ofReal ‖mgr (uSeq k) (φ.symm y) - G (φ.symm y)‖ ^ p ≤
        (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal (Mχ0 * Cgi) ^ p *
          ‖∇ (tfSeq k : F → ℝ) y - rep y (g (φ.symm y))‖ₑ ^ p +
          ENNReal.ofReal Mχ1 ^ p * ‖(tfSeq k : F → ℝ) y - u (φ.symm y)‖ₑ ^ p) := fun y hy ↦ by
      have hdiff_eq : mgr (uSeq k) (φ.symm y) - G (φ.symm y) =
          χ (φ.symm y) • (mgr (ψSeq k) (φ.symm y) - g (φ.symm y)) +
            (ψSeq k (φ.symm y) - u (φ.symm y)) • mgr χ (φ.symm y) := by
        change mgradient I' (χ * ψSeq k) (φ.symm y) - _ = _
        rw [congrFun (mgradient_mul (hχ_c1.mdifferentiable one_ne_zero)
          ((hψ_c1 k).mdifferentiable one_ne_zero)) (φ.symm y), smul_sub, sub_smul]
        dsimp only [G, mgr]; abel
      rw [hdiff_eq, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      have h1 : ‖χ (φ.symm y) • (mgr (ψSeq k) (φ.symm y) - g (φ.symm y)) +
            (ψSeq k (φ.symm y) - u (φ.symm y)) • mgr χ (φ.symm y)‖ ≤
          Mχ0 * Cgi * ‖∇ (tfSeq k : F → ℝ) y - rep y (g (φ.symm y))‖ +
            Mχ1 * ‖(tfSeq k : F → ℝ) y - u (φ.symm y)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have hrep := hv_le_rep y (hS_sub hy) (mgr (ψSeq k) (φ.symm y) - g (φ.symm y))
          dsimp only [rep] at hrep
          rw [chartGradientRep_sub, show chartGradientRep α y (mgr (ψSeq k) (φ.symm y)) =
            ∇ (tfSeq k : F → ℝ) y from hψ_grad k hy] at hrep
          rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul (hχ_bd _) hrep (norm_nonneg _) (le_max_right Cχ0 0)
        · rw [hψ_eq k y (hS_nb hy), norm_smul, Real.norm_eq_abs, mul_comm Mχ1]
          exact mul_le_mul_of_nonneg_left (hgradχ_bd _) (abs_nonneg _)
      refine (ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le).trans
        (add_rpow_le_two_rpow (by positivity) (by positivity) hp0.le))).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le, ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (le_max_right Cχ1 0),
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ofReal_norm, ofReal_norm]
    have hgrad_aesm_S : AEMeasurable (fun y ↦ ENNReal.ofReal (Mχ0 * Cgi) ^ p *
        ‖∇ (tfSeq k : F → ℝ) y - rep y (g (φ.symm y))‖ₑ ^ p) ((volume : Measure F).restrict S) :=
      ((((((InnerProductSpace.toDual ℝ F).symm.continuous.comp
        ((tfSeq k).contDiff.continuous_fderiv (by simp))).aestronglyMeasurable).sub
        (hG_loc_lp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hS_sub le_rfl))).eNorm
          |>.pow_const p).const_mul _)
    have hS_int : ∫⁻ y in S, ENNReal.ofReal ‖mgr (uSeq k) (φ.symm y) - G (φ.symm y)‖ ^ p ∂volume ≤
        (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal (Mχ0 * Cgi) ^ p + ENNReal.ofReal Mχ1 ^ p) *
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
      refine (lintegral_mono_ae ((ae_restrict_mem hS_m).mono hpt_S)).trans ?_
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left' hgrad_aesm_S,
        lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
      exact (mul_le_mul_right (add_le_add (mul_le_mul_right (hgrad_S k) _)
        (mul_le_mul_right (hval_S k) _)) _).trans_eq (by ring)
    exact (mul_le_mul_right hS_int _).trans_eq (by dsimp only [C_gr]; ring)
  have hWχ_η := hWη.mul_contMDiff hη hχ_c1
  obtain ⟨Cu, hCu⟩ := isCompact_univ.exists_bound_of_continuousOn hu_cont.continuousOn
  have hgrad_lp : MemLp (fun x ↦ ‖G x‖) (ENNReal.ofReal p) dV :=
    ((hg_lp.const_mul Mχ0).add (memLp_const ((max Cu 0) * Mχ1))).mono'
      ((hasWeakMGradientLp_iff ..).mp hWχ_η).2.1.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hCu x (mem_univ x) :
            |u x| ≤ Cu).trans (le_max_left _ _)) (hgradχ_bd x) (norm_nonneg _) (le_max_right _ _))
  obtain ⟨hvi, hvt⟩ := integrable_and_tendsto_rpow_of_lintegral_le hp0 (by finiteness)
    (fun k x ↦ abs_nonneg _) (fun k ↦ ((huSeq_c1 k).continuous.sub
      (hχ_c1.continuous.mul hu_cont)).abs.aestronglyMeasurable) hval_err
  obtain ⟨hgi, hgt⟩ := integrable_and_tendsto_rpow_of_lintegral_le hp0 (by finiteness)
    (fun k x ↦ norm_nonneg _) (fun k ↦ ((hasWeakMGradientLp_iff ..).mp (hasWeakMGradientLp_sub hη
      (hasWeakMGradientLp_of_contMDiff (zero_lt_one.trans hη) (huSeq_c1 k)) hWχ_η)).2.1
        |>.aestronglyMeasurable) hgrad_err
  rw [hasWeakMGradientLp_iff]
  exact ⟨memLp_of_continuous_compact (hχ_c1.continuous.mul hu_cont), hgrad_lp,
    uSeq, huSeq_c1, hvi, hgi, hvt, hgt⟩

private lemma hasWeakMGradientLp_upgrade_exponent
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {η p : ℝ} (hη : 1 < η) (hηp : η ≤ p) {u : M → ℝ} (hu_cont : Continuous u)
    {g : (x : M) → TangentSpace I x} (hWη : HasWeakMGradientLp I η u g)
    (hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (riemannianVolume I M)) :
    HasWeakMGradientLp I p u g := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, hΦ_c1, hΦs_c1, hΦ_inner, hΦs_inner, hmp, hmps, -, -,
    hT2⟩ := exists_euclideanModel_isometry (I := I) (M := M)
  have _ : T2Space N := hT2 inferInstance
  let u' : N → ℝ := u ∘ Φ.symm; let g' := pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ g
  have hWη' := hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F))
    Φ hΦ_c1 hΦs_c1 hΦs_inner hmps hWη
  have hg'_lp : MemLp (fun y ↦ ‖g' y‖) (ENNReal.ofReal p) (riemannianVolume 𝓘(ℝ, F) N) := by
    rw [show (fun y ↦ ‖g' y‖) = (fun x ↦ ‖g x‖) ∘ Φ.symm from funext fun y ↦
      norm_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦs_inner g y]
    exact hg_lp.comp_measurePreserving hmps
  obtain ⟨K, α, z₀, r, χ, hr_pos, hball, hχ_c1, _, hχ_sum, hχ_supp⟩ :=
    exists_c1_chartBall_partitionOfUnity (I := 𝓘(ℝ, F)) (M := N)
  have hsum := hasWeakMGradientLp_sum (lt_of_lt_of_le hη hηp) Finset.univ fun j _ ↦
    single_chart_hasWeakMGradientLp_upgrade_inner hη hηp (hu_cont.comp Φ.symm.continuous) hWη'
      hg'_lp (α j) (hr_pos j) (hball j) (hχ_c1 j) (hχ_supp j)
  have hsum_grad_χ : ∀ y : N, ∑ j : Fin K, mgradient 𝓘(ℝ, F) (χ j) y = 0 := fun y ↦
    ext_inner_right ℝ fun w ↦ by
      rw [sum_inner, inner_zero_left]; simp_rw [inner_mgradient, mvfderiv_apply_eq_mfderiv_apply]
      let df j : TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ := mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (χ j) y
      have hhd := HasMFDerivAt.sum (t := Finset.univ) (f := fun j : Fin K ↦ χ j) (f' := df)
        fun j _ ↦ ((hχ_c1 j).mdifferentiable one_ne_zero y).hasMFDerivAt
      rw [show (∑ j : Fin K, χ j) = fun _ ↦ (1 : ℝ) from
        funext fun z ↦ by rw [Finset.sum_apply, hχ_sum z]] at hhd
      have hmf := hhd.mfderiv; rw [mfderiv_const] at hmf
      have h2 : (ContinuousLinearMap.apply ℝ ℝ w) (∑ j : Fin K, df j) = 0 :=
        DFunLike.congr_fun hmf.symm w
      rwa [map_sum] at h2
  rw [show (fun y : N ↦ ∑ j : Fin K, χ j y * u' y) = u' from
      funext fun y ↦ by rw [← Finset.sum_mul, hχ_sum y, one_mul],
    show (fun y : N ↦ ∑ j : Fin K, (χ j y • g' y + u' y • mgradient 𝓘(ℝ, F) (χ j) y)) = g' from
      funext fun y ↦ by rw [Finset.sum_add_distrib, ← Finset.sum_smul, hχ_sum y, one_smul,
        ← Finset.smul_sum, hsum_grad_χ y, smul_zero, add_zero]] at hsum
  have hback := hasWeakMGradientLp_pullTangent (I₁ := I) (I₂ := 𝓘(ℝ, F))
    Φ hΦ_c1 hΦs_c1 hΦ_inner hmp hsum
  rwa [pushTangent_symm_pushTangent Φ hΦ_c1 hΦs_c1 g,
    show u' ∘ Φ = u from funext fun _ ↦ by simp [u']] at hback

end SobolevUpgrade

/-! ### Section 3: Main Theorem — Theorem 3.3 (`thm:pointwiseBelow`) -/

section MainTheorem

open TauCeti.Manifold RiemannianManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {k : ℕ∞ω}
  [TopologicalSpace M] [CompactSpace M] [T3Space M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]

private lemma ae_nonpos_of_forall_setIntegral_nonpos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    (hset : ∀ A : Set X, MeasurableSet A → ∫ x in A, f x ∂μ ≤ 0) : ∀ᵐ x ∂μ, f x ≤ 0 := by
  let fm := hf.aestronglyMeasurable.mk f; have hfae : f =ᵐ[μ] fm := hf.aestronglyMeasurable.ae_eq_mk
  let A := {x | 0 < fm x}
  have hA : MeasurableSet A :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable (measurableSet_Ioi (a := (0 : ℝ)))
  have hnn : ∀ᵐ x ∂μ.restrict A, 0 ≤ fm x := (ae_restrict_mem hA).mono fun _ hx ↦ le_of_lt hx
  have haeA := (integral_eq_zero_iff_of_nonneg_ae hnn (hf.congr hfae).integrableOn).mp
    (le_antisymm ((integral_congr_ae (hfae.symm.filter_mono (ae_mono Measure.restrict_le_self))).le
      |>.trans (hset A hA)) (integral_nonneg_of_ae hnn))
  have hA0 : μ A = 0 := by
    have hfalse : ∀ᵐ x ∂μ.restrict A, False := by
      filter_upwards [ae_restrict_mem hA, haeA] with _ h1 h2; exact (ne_of_gt h1) h2
    rw [ae_iff] at hfalse; simpa [Measure.restrict_apply_univ] using hfalse
  filter_upwards [hfae, compl_mem_ae_iff.mpr hA0] with _ hx hnotA; rw [hx]; exact not_lt.mp hnotA

omit [I.Boundaryless] [T3Space M] [ConnectedSpace M] in
private lemma uniform_grad_eta_bound
    (g₀ g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p C₁ C₂ : ℝ} (hn : 3 ≤ Module.finrank ℝ E) (hp : 5 * (Module.finrank ℝ E : ℝ) / 2 < p)
    (hinvBd : (∫ x, (g₀.invMetricNorm g x) ^ ((Module.finrank ℝ E : ℝ) *
      (5 * (Module.finrank ℝ E : ℝ) / 12) / (p - 5 * (Module.finrank ℝ E : ℝ) / 12)) ∂g₀.volume) ^
      ((p - 5 * (Module.finrank ℝ E : ℝ) / 12) / (2 * p)) ≤ C₁)
    (hmetBd : ∫ x, (g₀.metricNorm g x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C₂)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hE : ∫ z, (g.cotangentNorm z (mvfderiv I φ z)) ^ p ∂g.volume ≤ 1) :
    let n : ℕ := Module.finrank ℝ E; let η : ℝ := 5 * (n : ℝ) / 12; let s : ℝ := p * η / (p - η)
    ∫ x, (g₀.cotangentNorm x (mvfderiv I φ x)) ^ η ∂g₀.volume ≤ max C₁ 0 *
      ((max C₂ 0) ^ (2 * s / (n : ℝ)) *
        (g₀.volume.real univ) ^ (1 - 2 * s / (n : ℝ))) ^ ((p - η) / (2 * p)) := by
  let μ₀ := g₀.volume; have _ : IsFiniteMeasure μ₀ := isFiniteMeasure_metricVolume g₀
  set n : ℕ := Module.finrank ℝ E; have hn_pos : 0 < n := by omega
  have hnR : (3 : ℝ) ≤ n := (by exact_mod_cast hn); have hnR_pos : (0 : ℝ) < n := by linarith
  set η : ℝ := 5 * (n : ℝ) / 12; have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη_lt_p : η < p := by dsimp only [η]; linarith
  have hp0 : 0 < p := (by linarith); have hpmη : 0 < p - η := sub_pos.mpr hη_lt_p
  set s : ℝ := p * η / (p - η); have hs_pos : 0 < s := by positivity
  have hs_lt : s < (n : ℝ) / 2 := by
    dsimp only [s, η]; rw [div_lt_iff₀ (by linarith : (0 : ℝ) < p - 5 * (n : ℝ) / 12)]; nlinarith
  set P := g₀.volumeRatio g; set mn := g₀.metricNorm g; set imn := g₀.invMetricNorm g
  set a : M → ℝ := fun x ↦ g.cotangentNorm x (mvfderiv I φ x)
  set b : M → ℝ := fun x ↦ g₀.cotangentNorm x (mvfderiv I φ x)
  have hP_pos := g₀.volumeRatio_pos g; have hmn_nn := g₀.metricNorm_nonneg g
  have himn_nn := g₀.invMetricNorm_nonneg g
  have ha_nn x : 0 ≤ a x := g.cotangentNorm_nonneg x _
  have hb_nn x : 0 ≤ b x := g₀.cotangentNorm_nonneg x _
  have hE_vol0 : ∫ x, (a x) ^ p * P x ∂μ₀ ≤ 1 := by
    have hch := g₀.integral_volume_eq_integral_volumeRatio_smul g (fun x ↦ (a x) ^ p)
    simp only [smul_eq_mul] at hch; rw [hch] at hE
    exact (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)).le.trans hE
  have hf1_c : Continuous (fun x ↦ (a x) ^ η * (P x) ^ (η / p)) :=
    ((g.continuous_cotangentNorm_mvfderiv hφ).rpow_const fun _ ↦ Or.inr hη0.le).mul
      ((g₀.continuous_volumeRatio g).rpow_const fun _ ↦ Or.inr (by positivity))
  have hf2_c : Continuous (fun x ↦ (P x) ^ (-(η / p)) * (mn x) ^ (η / 2)) :=
    ((g₀.continuous_volumeRatio g).rpow_const fun x ↦ Or.inl (hP_pos x).ne').mul
      ((g₀.continuous_metricNorm g).rpow_const fun _ ↦ Or.inr (by positivity))
  have hstep1 : ∫ x, (b x) ^ η ∂μ₀ ≤ (∫ x, ((a x) ^ η * (P x) ^ (η / p)) ^ (p / η) ∂μ₀) ^ (η / p) *
      (∫ x, ((P x) ^ (-(η / p)) * (mn x) ^ (η / 2)) ^ (p / (p - η)) ∂μ₀) ^ ((p - η) / p) := by
    have hmono := integral_mono (integrable_of_continuous_compact (μ := μ₀)
        ((g₀.continuous_cotangentNorm_mvfderiv hφ).rpow_const fun _ ↦ Or.inr hη0.le))
        (integrable_of_continuous_compact (μ := μ₀) (hf1_c.mul hf2_c)) fun x ↦ by
      have hpow := Real.rpow_le_rpow (sq_nonneg (b x))
        (g₀.cotangentNorm_sq_le_metricNorm_mul g x (mvfderiv I φ x))
        (by positivity : (0 : ℝ) ≤ η / 2)
      rw [← Real.rpow_natCast (b x) 2, ← Real.rpow_mul (hb_nn x), Nat.cast_ofNat,
        mul_div_cancel₀ _ two_ne_zero, Real.mul_rpow (hmn_nn x) (sq_nonneg (a x)),
        ← Real.rpow_natCast (a x) 2, ← Real.rpow_mul (ha_nn x), Nat.cast_ofNat,
        mul_div_cancel₀ _ two_ne_zero] at hpow
      have hPmul : (P x) ^ (η / p) * (P x) ^ (-(η / p)) = 1 := by
        rw [← Real.rpow_add (hP_pos x), add_neg_cancel, Real.rpow_zero]
      calc (b x) ^ η ≤ (mn x) ^ (η / 2) * (a x) ^ η := hpow
        _ = ((a x) ^ η * (mn x) ^ (η / 2)) * ((P x) ^ (η / p) * (P x) ^ (-(η / p))) := by
            rw [hPmul]; ring
        _ = _ := by dsimp only [Pi.mul_apply]; ring
    have hhol := holder_nonneg_of_continuous (μ := μ₀) (a := p / η) (b := p / (p - η))
      ((one_lt_div hη0).mpr hη_lt_p) (by field_simp [hη0.ne', hpmη.ne']) hf1_c hf2_c
      (fun x ↦ mul_nonneg (Real.rpow_nonneg (ha_nn x) _) (Real.rpow_nonneg (hP_pos x).le _))
      (fun x ↦ mul_nonneg (Real.rpow_nonneg (hP_pos x).le _) (Real.rpow_nonneg (hmn_nn x) _))
    rw [one_div_div, one_div_div] at hhol; exact hmono.trans hhol
  have hfac1 : (∫ x, ((a x) ^ η * (P x) ^ (η / p)) ^ (p / η) ∂μ₀) ^ (η / p) ≤ 1 := by
    rw [show (fun x ↦ ((a x) ^ η * (P x) ^ (η / p)) ^ (p / η)) = fun x ↦ (a x) ^ p * P x from
      funext fun x ↦ by
        rw [Real.mul_rpow (Real.rpow_nonneg (ha_nn x) _) (Real.rpow_nonneg (hP_pos x).le _),
          ← Real.rpow_mul (ha_nn x), ← Real.rpow_mul (hP_pos x).le,
          show η * (p / η) = p by field_simp [hη0.ne'],
          show η / p * (p / η) = 1 by field_simp [hη0.ne', hp0.ne'], Real.rpow_one]]
    exact (Real.rpow_le_rpow (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (ha_nn x) p)
      (hP_pos x).le) hE_vol0 (by positivity)).trans_eq (Real.one_rpow _)
  have hcs_int : ∫ x, ((P x) ^ (-(η / p)) * (mn x) ^ (η / 2)) ^ (p / (p - η)) ∂μ₀ ≤
      (∫ x, (imn x) ^ ((n : ℝ) * η / (p - η)) ∂μ₀) ^ ((1 : ℝ) / 2) *
        (∫ x, (mn x) ^ s ∂μ₀) ^ ((1 : ℝ) / 2) := by
    have hq1_c : Continuous (fun x ↦ (imn x) ^ ((n : ℝ) * η / (2 * (p - η)))) :=
      (g₀.continuous_invMetricNorm g).rpow_const fun _ ↦ Or.inr (by positivity)
    have hq2_c : Continuous (fun x ↦ (mn x) ^ (s / 2)) :=
      (g₀.continuous_metricNorm g).rpow_const fun _ ↦ Or.inr (by positivity)
    have hmono := integral_mono (integrable_of_continuous_compact (μ := μ₀)
        (hf2_c.rpow_const (p := p / (p - η)) fun _ ↦ Or.inr (by positivity)))
        (integrable_of_continuous_compact (μ := μ₀) (hq1_c.mul hq2_c)) fun x ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg (hP_pos x).le _) (Real.rpow_nonneg (hmn_nn x) _),
        ← Real.rpow_mul (hP_pos x).le, ← Real.rpow_mul (hmn_nn x),
        show -(η / p) * (p / (p - η)) = -(η / (p - η)) by field_simp [hp0.ne', hpmη.ne'],
        show η / 2 * (p / (p - η)) = s / 2 by dsimp only [s]; field_simp [hpmη.ne'],
        Real.rpow_neg (hP_pos x).le, ← Real.inv_rpow (hP_pos x).le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hmn_nn x) _)
      have hPinv : (P x)⁻¹ ≤ (imn x) ^ ((n : ℝ) / 2) :=
        (g₀.inv_volumeRatio_le_rpow_invMetricNorm g hn_pos x).trans (mul_le_of_le_one_left
          (Real.rpow_nonneg (himn_nn x) _)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
      exact (Real.rpow_le_rpow (inv_nonneg.mpr (hP_pos x).le) hPinv (by positivity)).trans_eq
        (by rw [← Real.rpow_mul (himn_nn x)]; congr 1; field_simp [hpmη.ne'])
    have hhol := holder_nonneg_of_continuous (μ := μ₀) (a := 2) (b := 2) (by norm_num) (by norm_num)
      hq1_c hq2_c (fun x ↦ Real.rpow_nonneg (himn_nn x) _) (fun x ↦ Real.rpow_nonneg (hmn_nn x) _)
    rw [show (fun x ↦ ((imn x) ^ ((n : ℝ) * η / (2 * (p - η)))) ^ (2 : ℝ)) =
        fun x ↦ (imn x) ^ ((n : ℝ) * η / (p - η)) from funext fun x ↦ by
          rw [← Real.rpow_mul (himn_nn x)]; congr 1; field_simp [hpmη.ne'],
      show (fun x ↦ ((mn x) ^ (s / 2)) ^ (2 : ℝ)) = fun x ↦ (mn x) ^ s from funext fun x ↦ by
        rw [← Real.rpow_mul (hmn_nn x)]; congr 1; ring] at hhol
    exact hmono.trans hhol
  have hmet_s : ∫ x, (mn x) ^ s ∂μ₀ ≤
      (max C₂ 0) ^ (2 * s / (n : ℝ)) * (μ₀.real univ) ^ (1 - 2 * s / (n : ℝ)) := by
    set t : ℝ := ((n : ℝ) / 2) / s
    have hhol := holder_nonneg_of_continuous (μ := μ₀) (a := t) (b := t / (t - 1))
      ((one_lt_div hs_pos).mpr hs_lt) rfl
      ((g₀.continuous_metricNorm g).rpow_const fun _ ↦ Or.inr hs_pos.le) continuous_const
      (fun x ↦ Real.rpow_nonneg (hmn_nn x) s) (fun _ ↦ zero_le_one)
    simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul] at hhol
    rw [show (fun x ↦ ((mn x) ^ s) ^ t) = fun x ↦ (mn x) ^ ((n : ℝ) / 2) from funext fun x ↦ by
        rw [← Real.rpow_mul (hmn_nn x)]; congr 1; dsimp only [t]; field_simp [hs_pos.ne'],
      show 1 / t = 2 * s / (n : ℝ) by dsimp only [t]; field_simp [hs_pos.ne', hnR_pos.ne'],
      show 1 / (t / (t - 1)) = 1 - 2 * s / (n : ℝ) by
        dsimp only [t]; field_simp [hs_pos.ne', hnR_pos.ne', (sub_pos.mpr hs_lt).ne']] at hhol
    exact hhol.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (integral_nonneg fun x ↦ Real.rpow_nonneg (hmn_nn x) _) (hmetBd.trans (le_max_left C₂ 0))
      (by positivity)) (Real.rpow_nonneg measureReal_nonneg _))
  have hfac2 : (∫ x, ((P x) ^ (-(η / p)) * (mn x) ^ (η / 2)) ^ (p / (p - η)) ∂μ₀) ^ ((p - η) / p) ≤
      max C₁ 0 * ((max C₂ 0) ^ (2 * s / (n : ℝ)) *
        (μ₀.real univ) ^ (1 - 2 * s / (n : ℝ))) ^ ((p - η) / (2 * p)) := by
    have himn_i : 0 ≤ ∫ x, (imn x) ^ ((n : ℝ) * η / (p - η)) ∂μ₀ :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (himn_nn x) _
    have hmn_i : 0 ≤ ∫ x, (mn x) ^ s ∂μ₀ := integral_nonneg fun x ↦ Real.rpow_nonneg (hmn_nn x) _
    have h1 := Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (mul_nonneg
      (Real.rpow_nonneg (hP_pos x).le _) (Real.rpow_nonneg (hmn_nn x) _)) _) hcs_int
      (by positivity : (0 : ℝ) ≤ (p - η) / p)
    rw [Real.mul_rpow (Real.rpow_nonneg himn_i _) (Real.rpow_nonneg hmn_i _),
      ← Real.rpow_mul himn_i, ← Real.rpow_mul hmn_i,
      show (1 : ℝ) / 2 * ((p - η) / p) = (p - η) / (2 * p) by ring] at h1
    exact h1.trans (mul_le_mul (hinvBd.trans (le_max_left C₁ 0))
      (Real.rpow_le_rpow hmn_i hmet_s (by positivity))
      (Real.rpow_nonneg hmn_i _) (le_max_right C₁ 0))
  exact hstep1.trans ((mul_le_mul hfac1 hfac2 (Real.rpow_nonneg (integral_nonneg fun x ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hP_pos x).le _)
      (Real.rpow_nonneg (hmn_nn x) _)) _) _) zero_le_one).trans_eq (one_mul _))

/-- **Pointwise `limsup` estimate (`thm:pointwiseBelow`, eventual `ε`-form)**: under the metric
`L^{n/2}` bound, inverse-metric `L^{nη/(p-η)}` bound (`η = 5n / 12`), and inverse-metric
`L^{p/(2(p-1))}` convergence `|g_j⁻¹ - g₀⁻¹|_{g₀} → 0` for `n ≥ 3`, `p > 5n / 2`, and `D > 0`, for
every pair of points `x₁, x₂ : M` and every `ε > 0` we eventually have
`modifiedDpDist (gSeq j) g₀ p D x₁ x₂ ≤ modifiedDpDist g₀ g₀ p D x₁ x₂ + ε`. -/
theorem limSupEst_eventually
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p D C₁ C₂ : ℝ} (hn : 3 ≤ Module.finrank ℝ E) (hp : 5 * (Module.finrank ℝ E : ℝ) / 2 < p)
    (hD : 0 < D) (hinvBd : ∀ j, (∫ x, (g₀.invMetricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) *
      (5 * (Module.finrank ℝ E : ℝ) / 12) / (p - 5 * (Module.finrank ℝ E : ℝ) / 12)) ∂g₀.volume) ^
      ((p - 5 * (Module.finrank ℝ E : ℝ) / 12) / (2 * p)) ≤ C₁)
    (hmetBd : ∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C₂)
    (hinvConv : Tendsto
      (fun j ↦ (∫ x, (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^ (p / (2 * (p - 1))) ∂g₀.volume) ^
        ((p - 1) / p))
      atTop (𝓝 0))
    (x₁ x₂ : M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, modifiedDpDist (gSeq j) g₀ p D x₁ x₂ ≤ modifiedDpDist g₀ g₀ p D x₁ x₂ + ε := by
  let μ₀ := g₀.volume; let d₀ := modifiedDpDist g₀ g₀ p D x₁ x₂
  have _ : IsFiniteMeasure μ₀ := isFiniteMeasure_metricVolume g₀
  set n : ℕ := Module.finrank ℝ E; have hn_pos : 0 < n := by omega
  have hnR : (3 : ℝ) ≤ n := (by exact_mod_cast hn); have hp_gt_n : (n : ℝ) < p := by linarith
  have hp1 : 1 < p := (by linarith); have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  set η : ℝ := 5 * (n : ℝ) / 12; have hη_gt1 : 1 < η := by dsimp only [η]; linarith
  have hη0 : 0 < η := (by linarith); have hη_lt_p : η < p := by dsimp only [η]; linarith
  set η' : ℝ := η / (η - 1); have hη'_pos : 0 < η' := div_pos hη0 (sub_pos.mpr hη_gt1)
  set α : ℝ := (p - (n : ℝ)) / p; have hα_pos : 0 < α := div_pos (sub_pos.mpr hp_gt_n) hp0
  by_contra hnot
  obtain ⟨ψ₀, hψ₀, hgt⟩ := extraction_of_frequently_atTop (by simpa only [not_eventually, not_le]
    using hnot : ∃ᶠ j in atTop, d₀ + ε < modifiedDpDist (gSeq j) g₀ p D x₁ x₂)
  have hex_φ : ∀ j : ℕ, ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ ∧ φ x₁ = 0 ∧
      (∫ z, ((gSeq (ψ₀ j)).cotangentNorm z (mvfderiv I φ z)) ^ p ∂(gSeq (ψ₀ j)).volume) ≤ 1 ∧
      holderSeminorm g₀ p φ ≤ ENNReal.ofReal D ∧ d₀ + ε / 2 < |φ x₁ - φ x₂| := fun j ↦ by
    have hlt : modifiedDpDist (gSeq (ψ₀ j)) g₀ p D x₁ x₂ - ε / 2 <
        modifiedDpDist (gSeq (ψ₀ j)) g₀ p D x₁ x₂ := by linarith
    rw [modifiedDpDist_eq_sSup_contMDiff_one (gSeq (ψ₀ j)) g₀ hn_pos hp_gt_n hD x₁ x₂] at hlt
    have hne : {r : ℝ | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) 1 f ∧
        (∫ z, ((gSeq (ψ₀ j)).cotangentNorm z (mvfderiv I f z)) ^ p ∂(gSeq (ψ₀ j)).volume) ≤ 1 ∧
        holderSeminorm g₀ p f ≤ ENNReal.ofReal D ∧ r = |f x₁ - f x₂|}.Nonempty :=
      ⟨0, fun _ ↦ 0, contMDiff_const, by
        simp_rw [show ∀ z : M, mvfderiv I (fun _ : M ↦ (0 : ℝ)) z = 0 from fun z ↦ by
            ext v; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl,
          (gSeq (ψ₀ j)).cotangentNorm_zero, Real.zero_rpow hp0.ne', integral_zero]
        exact zero_le_one, by simp, by simp⟩
    obtain ⟨_, ⟨f, hf_c1, hf_E, hf_H, rfl⟩, hr_lt⟩ := exists_lt_of_lt_csSup hne hlt
    have hmv : ∀ z, mvfderiv I (fun z ↦ f z - f x₁) z = mvfderiv I f z := fun z ↦ by
      let dfz : TangentSpace I z →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) f z
      have hf1 : HasMFDerivAt I 𝓘(ℝ) f z dfz := (hf_c1.mdifferentiable one_ne_zero z).hasMFDerivAt
      have hc1 : HasMFDerivAt I 𝓘(ℝ) (fun _ : M ↦ f x₁) z (0 : TangentSpace I z →L[ℝ] ℝ) :=
        hasMFDerivAt_const (f x₁) z
      have hhd := hf1.sub hc1; rw [sub_zero] at hhd
      ext v; rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      exact DFunLike.congr_fun hhd.mfderiv v
    refine ⟨fun z ↦ f z - f x₁, hf_c1.sub contMDiff_const, sub_self _,
      by simpa only [hmv] using hf_E,
      by rw [holderSeminorm_def] at hf_H ⊢; simpa only [sub_sub_sub_cancel_right] using hf_H, ?_⟩
    rw [← modifiedDpDist_eq_sSup_contMDiff_one (gSeq (ψ₀ j)) g₀ hn_pos hp_gt_n hD x₁ x₂] at hr_lt
    simp only [sub_sub_sub_cancel_right]; linarith [hgt j, hr_lt]
  choose φSeq hφ_c1 hφ_x1 hφ_E hφ_H hφ_lb using hex_φ
  have hcont_d : Continuous fun q : M × M ↦ (g₀.edist q.1 q.2).toReal :=
    continuousOn_univ.mp <| g₀.continuousOn_toReal_edist.mono fun q _ ↦
      g₀.edist_lt_top_iff_mem_connectedComponent.mpr
        (by rw [PreconnectedSpace.connectedComponent_eq_univ q.1]; trivial)
  obtain ⟨Diam0, hDiam0⟩ := (isCompact_univ.prod isCompact_univ |>.image hcont_d).bddAbove
  let Diam : ℝ := max Diam0 1; let K₀ : ℝ := D * Diam ^ α
  have hφ_pt_H : ∀ j x y, |φSeq j x - φSeq j y| ≤ D * (g₀.edist x y).toReal ^ α := fun j ↦
    (holderSeminorm_le_ofReal_iff g₀ hn_pos hp_gt_n hD.le (φSeq j)).mp (hφ_H j)
  have hφ_unif_bd : ∀ j x, |φSeq j x| ≤ K₀ := fun j x ↦ by
    have h1 := hφ_pt_H j x x₁; rw [hφ_x1 j, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg
      ((hDiam0 ⟨(x, x₁), ⟨mem_univ _, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)) hα_pos.le) hD.le)
  let φBcf : ℕ → BoundedContinuousFunction M ℝ := fun j ↦
    BoundedContinuousFunction.mkOfBound ⟨φSeq j, (hφ_c1 j).continuous⟩ (2 * K₀) fun x y ↦ by
      rw [Real.dist_eq]
      exact (abs_sub_le (φSeq j x) 0 (φSeq j y)).trans
        (by rw [sub_zero, zero_sub, abs_neg]; linarith [hφ_unif_bd j x, hφ_unif_bd j y])
  have hequi : Equicontinuous
      (fun f : (range φBcf : Set (BoundedContinuousFunction M ℝ)) ↦ (f.1 : M → ℝ)) := by
    intro x₀; rw [Metric.equicontinuousAt_iff_right]; intro δ hδ
    have ht0 : Tendsto (fun x : M ↦ D * (g₀.edist x x₀).toReal ^ α) (𝓝 x₀) (𝓝 0) := by
      have hc : Continuous (fun x : M ↦ D * (g₀.edist x x₀).toReal ^ α) :=
        continuous_const.mul ((hcont_d.comp (continuous_id.prodMk continuous_const)).rpow_const
          fun _ ↦ Or.inr hα_pos.le)
      simpa only [g₀.edist_self, ENNReal.toReal_zero, Real.zero_rpow hα_pos.ne', mul_zero] using
        (hc.continuousAt (x := x₀)).tendsto
    filter_upwards [ht0.eventually (gt_mem_nhds hδ)] with x hx f
    obtain ⟨j, hj⟩ := f.2; rw [← hj, Real.dist_eq, abs_sub_comm]; exact (hφ_pt_H j x x₀).trans_lt hx
  obtain ⟨φInf_bcf, _, ψ₁, hψ₁, hφ_tend_bcf⟩ :=
    (BoundedContinuousFunction.arzela_ascoli (Icc (-K₀) K₀) isCompact_Icc (range φBcf)
      (fun _ x ⟨j, hj⟩ ↦ by rw [← hj]; exact abs_le.mp (hφ_unif_bd j x)) hequi).isSeqCompact
      (fun j ↦ subset_closure (mem_range_self j))
  let φInf : M → ℝ := φInf_bcf; have hφInf_cont : Continuous φInf := φInf_bcf.continuous
  have hφ_unif_conv : TendstoUniformly (fun j ↦ φSeq (ψ₁ j)) φInf atTop := by
    rw [Metric.tendstoUniformly_iff]; intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tend_bcf δ hδ
    exact eventually_atTop.mpr ⟨N, fun j hj x ↦ by
      rw [dist_comm]; exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN j hj)⟩
  have hφ_pt_conv := hφ_unif_conv.tendsto_at
  have hφInf_H : holderSeminorm g₀ p φInf ≤ ENNReal.ofReal D :=
    (holderSeminorm_le_ofReal_iff g₀ hn_pos hp_gt_n hD.le φInf).mpr fun a b ↦
      le_of_tendsto (((hφ_pt_conv a).sub (hφ_pt_conv b)).abs)
        (Eventually.of_forall fun j ↦ hφ_pt_H (ψ₁ j) a b)
  have hφInf_lb : d₀ + ε / 2 ≤ |φInf x₁ - φInf x₂| :=
    ge_of_tendsto (((hφ_pt_conv x₁).sub (hφ_pt_conv x₂)).abs)
      (Eventually.of_forall fun j ↦ (hφ_lb (ψ₁ j)).le)
  let eW := (WithMetric.homeomorph g₀).symm
  have _ : CompactSpace (WithMetric g₀) := eW.compactSpace
  have _ : ConnectedSpace (WithMetric g₀) := eW.surjective.connectedSpace eW.continuous
  have _ : T2Space (WithMetric g₀) := eW.t2Space; let dVw := riemannianVolume I (WithMetric g₀)
  let uSeq_w j : WithMetric g₀ → ℝ := φSeq (ψ₁ j) ∘ WithMetric.ofWithMetric
  let gSeq_w j := mgradient I (uSeq_w j)
  have huSeq_w_c1 j : ContMDiff I 𝓘(ℝ) 1 (uSeq_w j) :=
    (hφ_c1 (ψ₁ j)).comp (WithMetric.contMDiff_ofWithMetric (k := 1))
  have hb_eq_gw (j : ℕ) (x : WithMetric g₀) :
      g₀.cotangentNorm x.ofWithMetric (mvfderiv I (φSeq (ψ₁ j)) x.ofWithMetric) = ‖gSeq_w j x‖ := by
    dsimp only [gSeq_w, uSeq_w]
    rw [g₀.cotangentNorm_mvfderiv_eq_norm_mgradient _ x.ofWithMetric,
      WithMetric.toWithMetric_ofWithMetric]
  set s_exp : ℝ := p * η / (p - η)
  let C_unif : ℝ := max (K₀ ^ η * μ₀.real univ) (max C₁ 0 * ((max C₂ 0) ^ (2 * s_exp / (n : ℝ)) *
    (μ₀.real univ) ^ (1 - 2 * s_exp / (n : ℝ))) ^ ((p - η) / (2 * p)))
  have hC_u_w (j : ℕ) : ∫ x : WithMetric g₀, |uSeq_w j x| ^ η ∂dVw ≤ C_unif := by
    dsimp only [uSeq_w, dVw, Function.comp_apply]
    rw [← g₀.integral_volume (fun x : M ↦ |φSeq (ψ₁ j) x| ^ η)]
    exact ((integral_mono (integrable_of_continuous_compact (μ := μ₀)
      ((hφ_c1 (ψ₁ j)).continuous.abs.rpow_const fun _ ↦ Or.inr hη0.le))
      (integrable_const (K₀ ^ η)) fun x ↦
        Real.rpow_le_rpow (abs_nonneg _) (hφ_unif_bd (ψ₁ j) x) hη0.le).trans_eq
      (by rw [integral_const, smul_eq_mul, mul_comm])).trans (le_max_left _ _)
  have hC_g_w (j : ℕ) : ∫ x : WithMetric g₀, ‖gSeq_w j x‖ ^ η ∂dVw ≤ C_unif := by
    rw [show ∫ x : WithMetric g₀, ‖gSeq_w j x‖ ^ η ∂dVw =
        ∫ x : M, (g₀.cotangentNorm x (mvfderiv I (φSeq (ψ₁ j)) x)) ^ η ∂μ₀ from by
      rw [g₀.integral_volume]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hb_eq_gw j x])]
    exact (uniform_grad_eta_bound g₀ (gSeq (ψ₀ (ψ₁ j))) hn hp (hinvBd (ψ₀ (ψ₁ j)))
      (hmetBd (ψ₀ (ψ₁ j))) (hφ_c1 (ψ₁ j)) (hφ_E (ψ₁ j))).trans (le_max_right _ _)
  obtain ⟨ψ₂, u_lim_w, gradInf, Φ_w, hψ₂, hW_lim, hconv_u_w, hΦ_w_lp, _, hweak_Φ_w, hdom_w⟩ :=
    exists_subseq_weak_gradNorm_of_hasWeakMGradientLp (I := I) (M := WithMetric g₀) hη_gt1
      (fun j ↦ hasWeakMGradientLp_of_contMDiff hη0 (huSeq_w_c1 j)) hC_u_w hC_g_w
  have hu_lim_ae : u_lim_w =ᵐ[dVw] φInf ∘ WithMetric.ofWithMetric := by
    have hconv_inf : Tendsto (fun j ↦ ∫ x : WithMetric g₀,
        |uSeq_w (ψ₂ j) x - φInf x.ofWithMetric| ^ η ∂dVw) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      set Vw : ℝ := dVw.real univ; let r₀ : ℝ := (δ / (Vw + 1)) ^ (1 / η)
      obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hφ_unif_conv r₀
        (Real.rpow_pos_of_pos (by positivity) _)).exists_forall_of_atTop
      refine ⟨N, fun j hj ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
      have hle : ∫ x : WithMetric g₀, |uSeq_w (ψ₂ j) x - φInf x.ofWithMetric| ^ η ∂dVw ≤
          r₀ ^ η * Vw := (integral_mono (integrable_of_continuous_compact
          (((huSeq_w_c1 (ψ₂ j)).continuous.sub
            (hφInf_cont.comp WithMetric.continuous_ofWithMetric)).abs.rpow_const
            fun _ ↦ Or.inr hη0.le))
          (integrable_const (r₀ ^ η)) fun x ↦ by
            have hd := hN (ψ₂ j) (hj.trans (hψ₂.id_le j)) x.ofWithMetric
            rw [Real.dist_eq, abs_sub_comm] at hd
            exact Real.rpow_le_rpow (abs_nonneg _) hd.le hη0.le).trans_eq
          (by rw [integral_const, smul_eq_mul, mul_comm])
      rw [show r₀ ^ η = δ / (Vw + 1) by
        dsimp only [r₀]; rw [one_div, Real.rpow_inv_rpow (by positivity) hη0.ne']] at hle
      exact hle.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith)
    obtain ⟨ρ₁, hρ₁, hae1⟩ := exists_subseq_tendsto_ae_zero_of_tendsto_integral
      (fun j x ↦ Real.rpow_nonneg (abs_nonneg (uSeq_w (ψ₂ j) x - u_lim_w x)) η) (fun j ↦ by
        have hmem := (((hasWeakMGradientLp_iff ..).mp (hasWeakMGradientLp_of_contMDiff hη0
          (huSeq_w_c1 (ψ₂ j)))).1).sub (((hasWeakMGradientLp_iff ..).mp hW_lim).1)
        simpa only [ENNReal.toReal_ofReal hη0.le, Real.norm_eq_abs, Pi.sub_apply] using
          hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hη0).ne' ENNReal.ofReal_ne_top)
      hconv_u_w
    obtain ⟨ρ₂, hρ₂, hae2⟩ := exists_subseq_tendsto_ae_zero_of_tendsto_integral
      (fun j x ↦ Real.rpow_nonneg (abs_nonneg (uSeq_w (ψ₂ (ρ₁ j)) x - φInf x.ofWithMetric)) η)
      (fun j ↦ integrable_of_continuous_compact (((huSeq_w_c1 (ψ₂ (ρ₁ j))).continuous.sub
        (hφInf_cont.comp WithMetric.continuous_ofWithMetric)).abs.rpow_const fun _ ↦ Or.inr hη0.le))
      (hconv_inf.comp hρ₁.tendsto_atTop)
    filter_upwards [hae1, hae2] with x hx1 hx2
    exact tendsto_nhds_unique
      (tendsto_iff_norm_sub_tendsto_zero.mpr <| tendsto_zero_of_rpow_tendsto_zero hη0
        (fun _ ↦ norm_nonneg _)
        (by simpa only [Real.norm_eq_abs, Function.comp_def] using hx1.comp hρ₂.tendsto_atTop))
      (tendsto_iff_norm_sub_tendsto_zero.mpr <| tendsto_zero_of_rpow_tendsto_zero hη0
        (fun _ ↦ norm_nonneg _) (by simpa only [Real.norm_eq_abs, Function.comp_apply] using hx2))
  have hW_φInf_η := hasWeakMGradientLp_congr_ae_general hη_gt1 hW_lim hu_lim_ae EventuallyEq.rfl
  let idx2 (j : ℕ) : ℕ := ψ₁ (ψ₂ j)
  let hSeq (j : ℕ) (x : M) : ℝ :=
    (gSeq (ψ₀ (idx2 j))).cotangentNorm x (mvfderiv I (φSeq (idx2 j)) x) *
      (g₀.volumeRatio (gSeq (ψ₀ (idx2 j))) x) ^ (1 / p)
  have hhSeq_c (j : ℕ) : Continuous (hSeq j) :=
    ((gSeq _).continuous_cotangentNorm_mvfderiv (hφ_c1 (idx2 j))).mul
      ((g₀.continuous_volumeRatio _).rpow_const fun _ ↦ Or.inr (by positivity))
  have hhSeq_nn (j : ℕ) (x : M) : 0 ≤ hSeq j x :=
    mul_nonneg ((gSeq _).cotangentNorm_nonneg x _) (Real.rpow_nonneg (g₀.volumeRatio_nonneg _ x) _)
  have hhSeq_int (j : ℕ) : ∫ x, (hSeq j x) ^ p ∂μ₀ ≤ 1 := by
    rw [show (fun x ↦ (hSeq j x) ^ p) = fun x ↦ g₀.volumeRatio (gSeq (ψ₀ (idx2 j))) x *
        ((gSeq (ψ₀ (idx2 j))).cotangentNorm x (mvfderiv I (φSeq (idx2 j)) x)) ^ p from
      funext fun x ↦ by
        dsimp only [hSeq]
        rw [Real.mul_rpow ((gSeq _).cotangentNorm_nonneg x _)
            (Real.rpow_nonneg (g₀.volumeRatio_nonneg _ x) _),
          ← Real.rpow_mul (g₀.volumeRatio_nonneg _ x), one_div_mul_cancel hp0.ne',
          Real.rpow_one, mul_comm]]
    have hch := g₀.integral_volume_eq_integral_volumeRatio_smul (gSeq (ψ₀ (idx2 j)))
      (fun x ↦ ((gSeq (ψ₀ (idx2 j))).cotangentNorm x (mvfderiv I (φSeq (idx2 j)) x)) ^ p)
    simp only [smul_eq_mul] at hch; rw [← hch]; exact hφ_E (idx2 j)
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp1.le⟩
  let hLp (j : ℕ) : Lp ℝ (ENNReal.ofReal p) μ₀ :=
    (memLp_of_continuous_compact (q := ENNReal.ofReal p) (hhSeq_c j)).toLp (hSeq j)
  have hhLp_bd (j : ℕ) : ‖hLp j‖ ≤ 1 := by
    have h1 : ‖hLp j‖ ^ p ≤ 1 := by
      rw [lp_norm_rpow_eq_integral hp0 (hLp j)]
      refine (integral_congr_ae ((memLp_of_continuous_compact (q := ENNReal.ofReal p)
        (hhSeq_c j)).coeFn_toLp.mono fun x hx ↦ ?_)).le.trans (hhSeq_int j)
      change ‖(hLp j) x‖ ^ p = (hSeq j x) ^ p
      dsimp only [hLp]; rw [hx, Real.norm_of_nonneg (hhSeq_nn j x)]
    rw [← Real.rpow_rpow_inv (norm_nonneg (hLp j)) hp0.ne']
    exact (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans_eq (Real.one_rpow _)
  obtain ⟨_, ⟨ψInf_Lp, hψInf_mem, rfl⟩, ψ₃, hψ₃, hψ_weak⟩ :=
    (isSeqCompact_toWeakSpace_of_isCompact <| isCompact_toWeakSpace_closedBall
      (Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) (μ := μ₀) (p := ENNReal.ofReal p)
        (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1)
        ENNReal.ofReal_ne_top) 0 1) (x := fun j ↦ toWeakSpace ℝ _ (hLp j))
      (fun j ↦ ⟨hLp j, mem_closedBall_zero_iff.mpr (hhLp_bd j), rfl⟩)
  let ψInf : M → ℝ := (ψInf_Lp : M → ℝ)
  have hψInf_int_le1 : ∫ x, |ψInf x| ^ p ∂μ₀ ≤ 1 := by
    have h1 := lp_norm_rpow_eq_integral hp0 ψInf_Lp
    simp_rw [Real.norm_eq_abs] at h1; rw [← h1]
    exact (Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_zero_iff.mp hψInf_mem) hp0.le).trans_eq
      (Real.one_rpow p)
  set p' : ℝ := p / (p - 1)
  have hp'_gt1 : 1 < p' := by dsimp only [p']; rw [one_lt_div hpm1]; linarith
  have hp'_pos : 0 < p' := by linarith
  have _ : Fact (1 ≤ ENNReal.ofReal p') := ⟨by simpa using ENNReal.ofReal_le_ofReal hp'_gt1.le⟩
  have hpConjE : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') :=
    ENNReal.holderConjugate_iff.mpr <| by
      rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hp'_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hp'_pos.le),
        show p⁻¹ + p'⁻¹ = 1 by dsimp only [p']; field_simp [hp0.ne', hpm1.ne']; ring,
        ENNReal.ofReal_one]
  have _ : (ENNReal.ofReal p').HolderConjugate (ENNReal.ofReal p) := hpConjE.symm
  have hweak_ψ : ∀ χ : M → ℝ, MemLp χ (ENNReal.ofReal p') μ₀ →
      Tendsto (fun j ↦ ∫ x, hSeq (ψ₃ j) x * χ x ∂μ₀) atTop (𝓝 (∫ x, ψInf x * χ x ∂μ₀)) :=
    fun χ hχ ↦ by
      let Λ := Lp.toDual ℝ μ₀ (ENNReal.ofReal p') (ENNReal.ofReal p) (hχ.toLp χ)
      refine ((tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hψ_weak Λ).congr fun j ↦ ?_).trans ?_
      · rw [show Λ (hLp (ψ₃ j)) = ∫ x, (hχ.toLp χ) x * (hLp (ψ₃ j)) x ∂μ₀ from Lp.toDual_apply _ _]
        refine integral_congr_ae ?_
        filter_upwards [hχ.coeFn_toLp,
          (memLp_of_continuous_compact (q := ENNReal.ofReal p) (hhSeq_c (ψ₃ j))).coeFn_toLp]
          with x h1x h2x
        dsimp only [hLp] at h2x ⊢; rw [h1x, h2x, mul_comm]
      · rw [show Λ ψInf_Lp = ∫ x, (hχ.toLp χ) x * ψInf x ∂μ₀ from Lp.toDual_apply _ _,
          integral_congr_ae (hχ.coeFn_toLp.mono fun x hx ↦ by rw [hx, mul_comm])]
  let ΦInf : M → ℝ := fun x ↦ Φ_w (WithMetric.toWithMetric g₀ x)
  have hmp_of : MeasurePreserving (WithMetric.ofWithMetric : WithMetric g₀ → M) dVw μ₀ :=
    ⟨WithMetric.continuous_ofWithMetric.measurable,
      (Bundle.ContMDiffRiemannianMetric.volume_def g₀).symm⟩
  have hmp_to : MeasurePreserving (WithMetric.toWithMetric g₀) μ₀ dVw :=
    ⟨WithMetric.continuous_toWithMetric.measurable, by
      dsimp only [μ₀]; rw [Bundle.ContMDiffRiemannianMetric.volume_def g₀,
        Measure.map_map WithMetric.continuous_toWithMetric.measurable
          WithMetric.continuous_ofWithMetric.measurable, show (WithMetric.toWithMetric g₀ ∘
            WithMetric.ofWithMetric : WithMetric g₀ → WithMetric g₀) = id from
          funext (WithMetric.toWithMetric_ofWithMetric g₀), Measure.map_id]⟩
  have hΦInf_int : Integrable ΦInf μ₀ := (hΦ_w_lp.comp_measurePreserving hmp_to).integrable
    (by simpa using ENNReal.ofReal_le_ofReal hη_gt1.le)
  have hψInf_int : Integrable ψInf μ₀ := (Lp.memLp ψInf_Lp).integrable
    (by simpa using ENNReal.ofReal_le_ofReal hp1.le)
  let σ j := ψ₀ (ψ₁ (ψ₂ (ψ₃ j))); let idx3 j := ψ₁ (ψ₂ (ψ₃ j))
  obtain ⟨hmetDiff_conv, hP_conv⟩ := spectral_inMeasure_and_lp_consequences g₀ (fun j ↦ gSeq (σ j))
    hn hp (fun j ↦ hmetBd (σ j)) (hinvConv.comp (hψ₀.comp (hψ₁.comp (hψ₂.comp hψ₃))).tendsto_atTop)
  let bSeq j x := g₀.cotangentNorm x (mvfderiv I (φSeq (idx3 j)) x)
  let aSeq j x := (gSeq (σ j)).cotangentNorm x (mvfderiv I (φSeq (idx3 j)) x)
  let PSeq j x := g₀.volumeRatio (gSeq (σ j)) x
  have hbc j : Continuous (bSeq j) := g₀.continuous_cotangentNorm_mvfderiv (hφ_c1 (idx3 j))
  have hPc j : Continuous (PSeq j) := g₀.continuous_volumeRatio _
  have hweak_Φ (χ : M → ℝ) (hχ : MemLp χ (ENNReal.ofReal η') μ₀) :
      Tendsto (fun j ↦ ∫ x, bSeq j x * χ x ∂μ₀) atTop (𝓝 (∫ x, ΦInf x * χ x ∂μ₀)) := by
    have hw := (hweak_Φ_w (χ ∘ WithMetric.ofWithMetric) (hχ.comp_measurePreserving hmp_of)).comp
      hψ₃.tendsto_atTop
    rw [show ∫ x : WithMetric g₀, Φ_w x * (χ ∘ WithMetric.ofWithMetric) x ∂dVw =
        ∫ x : M, ΦInf x * χ x ∂μ₀ from by rw [g₀.integral_volume]; rfl] at hw
    exact hw.congr fun j ↦ by
      dsimp only [Function.comp_apply]; rw [g₀.integral_volume]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [bSeq, idx3, Function.comp_apply]; rw [hb_eq_gw (ψ₂ (ψ₃ j)) x])
  have hset_zero (A : Set M) (hA : MeasurableSet A) : ∫ x in A, (ΦInf x - ψInf x) ∂μ₀ = 0 := by
    let χ : M → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have hχ_bd : ∀ x, |χ x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ A <;> simp [χ, hx]
    let fA j x := (ΦInf x - bSeq j x) * χ x
    let fB j x := bSeq j x * (1 - (PSeq j x) ^ (1 / p)) * χ x
    let fC j x := (bSeq j x - aSeq j x) * (PSeq j x) ^ (1 / p) * χ x
    let fD j x := (hSeq (ψ₃ j) x - ψInf x) * χ x
    rw [← integral_indicator hA, show ∫ x, A.indicator (fun x ↦ ΦInf x - ψInf x) x ∂μ₀ =
        ∫ x, (ΦInf x - ψInf x) * χ x ∂μ₀ from integral_congr_ae (Eventually.of_forall fun x ↦
          by by_cases hx : x ∈ A <;> simp [χ, hx])]
    have hweak_abs : ∀ {u : M → ℝ} {v : ℕ → M → ℝ}, Integrable u μ₀ → (∀ j, Integrable (v j) μ₀) →
        Tendsto (fun j ↦ ∫ x, v j x * χ x ∂μ₀) atTop (𝓝 (∫ x, u x * χ x ∂μ₀)) →
        Tendsto (fun j ↦ |∫ x, (v j x - u x) * χ x ∂μ₀|) atTop (𝓝 0) := fun {u v} hu hv ht ↦ by
      have h1 := (ht.sub (tendsto_const_nhds (x := ∫ x, u x * χ x ∂μ₀))).abs
      rw [sub_self, abs_zero] at h1; refine h1.congr fun j ↦ congrArg abs ?_
      rw [← integral_sub (integrable_mul_indicator (hv j) hA) (integrable_mul_indicator hu hA)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hTermA : Tendsto (fun j ↦ |∫ x, fA j x ∂μ₀|) atTop (𝓝 0) := by
      refine (hweak_abs hΦInf_int (fun j ↦ integrable_of_continuous_compact (hbc j))
        (hweak_Φ χ ((memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet))).congr fun j ↦ ?_
      rw [show (fun x ↦ (bSeq j x - ΦInf x) * χ x) = fun x ↦ -(fA j x) from
        funext fun _ ↦ by dsimp only [fA]; ring, integral_neg, abs_neg]
    have hTermB : Tendsto (fun j ↦ |∫ x, fB j x ∂μ₀|) atTop (𝓝 0) := by
      let Mb : ℝ := (max C_unif 0) ^ (1 / η)
      refine squeeze_zero (fun _ ↦ abs_nonneg _)
        (g := fun j ↦ Mb * (∫ x, |PSeq j x - 1| ^ (η' / p) ∂μ₀) ^ (1 / η')) (fun j ↦ ?_) (by
          simpa only [one_div, Real.zero_rpow (inv_ne_zero hη'_pos.ne'), mul_zero] using
            (hP_conv.rpow_const (p := 1 / η') (Or.inr (by positivity))).const_mul Mb)
      have h1 : |∫ x, fB j x ∂μ₀| ≤ ∫ x, bSeq j x * |PSeq j x - 1| ^ (1 / p) ∂μ₀ :=
        le_trans (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fB j)) <|
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_of_continuous_compact ((hbc j).mul
              (((hPc j).sub continuous_const).abs.rpow_const fun _ ↦ Or.inr (by positivity))))
            (Eventually.of_forall fun x ↦ by
              dsimp only [fB]; have hb_nn : 0 ≤ bSeq j x := g₀.cotangentNorm_nonneg x _
              have hsnow : |(PSeq j x) ^ (1 / p) - 1| ≤ |PSeq j x - 1| ^ (1 / p) := by
                have h2 := abs_rpow_sub_abs_rpow_le (a := PSeq j x) (b := 1) (t := 1 / p)
                  (by positivity) (div_le_one_of_le₀ hp1.le hp0.le)
                rwa [abs_of_nonneg (g₀.volumeRatio_nonneg _ x), abs_one, Real.one_rpow] at h2
              rw [abs_mul, abs_mul, abs_of_nonneg hb_nn, abs_sub_comm 1]
              exact ((mul_le_mul_of_nonneg_left (hχ_bd x) (by positivity)).trans_eq
                (mul_one _)).trans (mul_le_mul_of_nonneg_left hsnow hb_nn))
      have hhol := holder_nonneg_of_continuous (μ := μ₀) (a := η) (b := η') hη_gt1 rfl (hbc j)
        (((hPc j).sub (continuous_const (y := (1 : ℝ)))).abs.rpow_const (p := 1 / p)
          fun _ ↦ Or.inr (by positivity))
        (fun x ↦ g₀.cotangentNorm_nonneg x _) (fun _ ↦ by positivity)
      simp only [Pi.sub_apply] at hhol
      rw [show (fun x ↦ (|PSeq j x - 1| ^ (1 / p)) ^ η') = fun x ↦ |PSeq j x - 1| ^ (η' / p) from
        funext fun x ↦ by rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_eq_div]] at hhol
      have hb_int_le : ∫ x, (bSeq j x) ^ η ∂μ₀ ≤ max C_unif 0 := by
        rw [show ∫ x : M, (bSeq j x) ^ η ∂μ₀ = ∫ x : WithMetric g₀, ‖gSeq_w (ψ₂ (ψ₃ j)) x‖ ^ η ∂dVw
          from by rw [g₀.integral_volume]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only [bSeq, idx3]; rw [hb_eq_gw (ψ₂ (ψ₃ j)) x])]
        exact (hC_g_w (ψ₂ (ψ₃ j))).trans (le_max_left _ _)
      exact (h1.trans hhol).trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
        (integral_nonneg fun x ↦ Real.rpow_nonneg (g₀.cotangentNorm_nonneg x _) _) hb_int_le
        (by positivity)) (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _))
    have hTermC : Tendsto (fun j ↦ |∫ x, fC j x ∂μ₀|) atTop (𝓝 0) := by
      let md j x := g₀.metricDiffNorm (gSeq (σ j)) g₀ x
      refine squeeze_zero (fun _ ↦ abs_nonneg _)
        (g := fun j ↦ (∫ x, (md j x) ^ (p / (2 * (p - 1))) ∂μ₀) ^ (1 / p')) (fun j ↦ ?_)
        (by simpa only [one_div, Real.zero_rpow (inv_ne_zero hp'_pos.ne')] using
          hmetDiff_conv.rpow_const (p := 1 / p') (Or.inr (by positivity)))
      have hmd_c : Continuous (fun x ↦ (md j x) ^ ((1 : ℝ) / 2)) :=
        (g₀.continuous_metricDiffNorm (gSeq (σ j)) g₀).rpow_const fun _ ↦ Or.inr (by positivity)
      have h1 : |∫ x, fC j x ∂μ₀| ≤ ∫ x, (md j x) ^ ((1 : ℝ) / 2) * hSeq (ψ₃ j) x ∂μ₀ :=
        le_trans (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fC j)) <|
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_of_continuous_compact (hmd_c.mul (hhSeq_c (ψ₃ j))))
            (Eventually.of_forall fun x ↦ by
              dsimp only [fC]; have ha_nn : 0 ≤ aSeq j x := (gSeq _).cotangentNorm_nonneg x _
              have hb_nn : 0 ≤ bSeq j x := g₀.cotangentNorm_nonneg x _
              have hP_nn : 0 ≤ (PSeq j x) ^ (1 / p) :=
                Real.rpow_nonneg (g₀.volumeRatio_nonneg _ x) _
              have hsnow := abs_rpow_sub_abs_rpow_le (a := (aSeq j x) ^ 2) (b := (bSeq j x) ^ 2)
                (t := 1 / 2) (by norm_num) (by norm_num)
              rw [abs_of_nonneg (sq_nonneg (aSeq j x)), abs_of_nonneg (sq_nonneg (bSeq j x)),
                ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq ha_nn, Real.sqrt_sq hb_nn,
                abs_sub_comm] at hsnow
              have hr := Real.rpow_le_rpow (abs_nonneg _) (g₀.abs_cotangentNorm_sq_sub_le
                (gSeq (σ j)) x (mvfderiv I (φSeq (idx3 j)) x)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rw [Real.mul_rpow (g₀.metricDiffNorm_nonneg _ _ x) (sq_nonneg _),
                ← Real.sqrt_eq_rpow ((aSeq j x) ^ 2), Real.sqrt_sq ha_nn] at hr
              rw [abs_mul, abs_mul, abs_of_nonneg hP_nn]
              exact (((mul_le_mul_of_nonneg_left (hχ_bd x) (by positivity)).trans_eq
                (mul_one _)).trans (mul_le_mul_of_nonneg_right (hsnow.trans hr) hP_nn)).trans_eq
                (by dsimp only [md, hSeq, idx2, σ, idx3, aSeq, PSeq]; ring))
      have hhol := holder_nonneg_of_continuous (μ := μ₀) (a := p') (b := p) hp'_gt1
        (by have : p' - 1 = 1 / (p - 1) := by dsimp only [p']; field_simp [hpm1.ne']; ring
            rw [this]; dsimp only [p']; field_simp [hpm1.ne'])
        hmd_c (hhSeq_c (ψ₃ j)) (fun x ↦ Real.rpow_nonneg (g₀.metricDiffNorm_nonneg _ _ x) _)
        (hhSeq_nn (ψ₃ j))
      rw [show (fun x ↦ ((md j x) ^ ((1 : ℝ) / 2)) ^ p') = fun x ↦ (md j x) ^ (p / (2 * (p - 1)))
        from funext fun x ↦ by rw [← Real.rpow_mul (g₀.metricDiffNorm_nonneg _ _ x)]; congr 1
                               dsimp only [p']; field_simp [hpm1.ne']] at hhol
      exact (h1.trans hhol).trans ((mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
        (integral_nonneg fun x ↦ Real.rpow_nonneg (hhSeq_nn (ψ₃ j) x) p) (hhSeq_int (ψ₃ j))
        (by positivity)).trans_eq (Real.one_rpow _)) (Real.rpow_nonneg (integral_nonneg fun x ↦
          Real.rpow_nonneg (g₀.metricDiffNorm_nonneg _ _ x) _) _)).trans_eq (mul_one _))
    have hTermD : Tendsto (fun j ↦ |∫ x, fD j x ∂μ₀|) atTop (𝓝 0) :=
      hweak_abs hψInf_int (fun j ↦ integrable_of_continuous_compact (hhSeq_c (ψ₃ j)))
        (hweak_ψ χ ((memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet))
    have hsum_tend := ((hTermA.add hTermB).add hTermC).add hTermD
    simp only [add_zero] at hsum_tend
    have hle_sum : ∀ j, |∫ x, (ΦInf x - ψInf x) * χ x ∂μ₀| ≤
        |∫ x, fA j x ∂μ₀| + |∫ x, fB j x ∂μ₀| + |∫ x, fC j x ∂μ₀| + |∫ x, fD j x ∂μ₀| := fun j ↦ by
      have hPc1p : Continuous (fun x ↦ (PSeq j x) ^ (1 / p)) :=
        (hPc j).rpow_const (p := 1 / p) fun _ ↦ Or.inr (by positivity)
      have hiA : Integrable (fA j) μ₀ := integrable_mul_indicator
        (hΦInf_int.sub (integrable_of_continuous_compact (hbc j))) hA
      have hiB : Integrable (fB j) μ₀ := integrable_mul_indicator (integrable_of_continuous_compact
        ((hbc j).mul ((continuous_const (y := (1 : ℝ))).sub hPc1p))) hA
      have hiC : Integrable (fC j) μ₀ := integrable_mul_indicator (integrable_of_continuous_compact
        (((hbc j).sub ((gSeq (σ j)).continuous_cotangentNorm_mvfderiv (hφ_c1 (idx3 j)))).mul hPc1p))
        hA
      have hiD : Integrable (fD j) μ₀ := integrable_mul_indicator
        ((integrable_of_continuous_compact (hhSeq_c (ψ₃ j))).sub hψInf_int) hA
      have hiAB : Integrable (fun x ↦ fA j x + fB j x) μ₀ := hiA.add hiB
      have hiABC : Integrable (fun x ↦ fA j x + fB j x + fC j x) μ₀ := hiAB.add hiC
      set IA := ∫ x, fA j x ∂μ₀; set IB := ∫ x, fB j x ∂μ₀
      set IC := ∫ x, fC j x ∂μ₀; set ID := ∫ x, fD j x ∂μ₀
      rw [show ∫ x, (ΦInf x - ψInf x) * χ x ∂μ₀ = IA + IB + IC + ID from by
        rw [← integral_add hiA hiB, ← integral_add hiAB hiC, ← integral_add hiABC hiD]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only [fA, fB, fC, fD, hSeq, idx2, σ, idx3, aSeq, PSeq]; ring)]
      linarith [abs_add_le (IA + IB + IC) ID, abs_add_le (IA + IB) IC, abs_add_le IA IB]
    exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hsum_tend (Eventually.of_forall hle_sum))
      (abs_nonneg _))
  have hΦ_eq_ψ : ΦInf =ᵐ[μ₀] ψInf := by
    have hle := ae_nonpos_of_forall_setIntegral_nonpos (hΦInf_int.sub hψInf_int)
      fun A hA ↦ (hset_zero A hA).le
    have hge := ae_nonpos_of_forall_setIntegral_nonpos (hψInf_int.sub hΦInf_int) fun A hA ↦ by
      dsimp only [Pi.sub_apply]
      rw [show ∫ x in A, (ψInf x - ΦInf x) ∂μ₀ = -(∫ x in A, (ΦInf x - ψInf x) ∂μ₀) from by
        rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring),
        hset_zero A hA, neg_zero]
    filter_upwards [hle, hge] with _ h1 h2; dsimp only [Pi.sub_apply] at h1 h2; linarith
  have hgrad_le_ψ : ∀ᵐ x ∂dVw, ‖gradInf x‖ ≤ |ψInf x.ofWithMetric| := by
    filter_upwards [hdom_w, hmp_of.quasiMeasurePreserving.ae hΦ_eq_ψ] with x hx1 hx2
    change Φ_w (WithMetric.toWithMetric g₀ x.ofWithMetric) = ψInf x.ofWithMetric at hx2
    rw [WithMetric.toWithMetric_ofWithMetric] at hx2; exact hx1.trans (hx2 ▸ le_abs_self _)
  have hW_φInf_p : HasWeakMGradientLp I p (φInf ∘ WithMetric.ofWithMetric) gradInf :=
    hasWeakMGradientLp_upgrade_exponent (I := I) (M := WithMetric g₀) hη_gt1 hη_lt_p.le
      (hφInf_cont.comp WithMetric.continuous_ofWithMetric) hW_φInf_η
      (((Lp.memLp ψInf_Lp).norm.comp_measurePreserving hmp_of).mono'
        ((hasWeakMGradientLp_iff ..).mp hW_φInf_η).2.1.aestronglyMeasurable
        (hgrad_le_ψ.mono fun _ hx ↦ by
          simpa only [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, Function.comp_apply]
            using hx))
  have hE_φInf : ∫ x : WithMetric g₀, ‖gradInf x‖ ^ p ∂dVw ≤ 1 := by
    have hψ_pow_int : Integrable (fun x : WithMetric g₀ ↦ |ψInf x.ofWithMetric| ^ p) dVw := by
      simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, Function.comp_def] using
        ((Lp.memLp ψInf_Lp).comp_measurePreserving hmp_of).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    exact ((integral_mono_ae (hW_φInf_p.integrable_norm_rpow hp0) hψ_pow_int
      (hgrad_le_ψ.mono fun _ hx ↦ Real.rpow_le_rpow (norm_nonneg _) hx hp0.le)).trans_eq
      (g₀.integral_volume (fun x : M ↦ |ψInf x| ^ p)).symm).trans hψInf_int_le1
  linarith [abs_sub_le_modifiedDpDist g₀ g₀ hn_pos hp_gt_n hD.le
    ((isAdmissibleModifiedDp_iff g₀ g₀ p D φInf).mpr
      ⟨(hasWeakGradEnergyLe_iff g₀ p φInf).mpr ⟨hφInf_cont, gradInf, hW_φInf_p, hE_φInf⟩, hφInf_H⟩)
    x₁ x₂]

/-- **Pointwise `limsup` estimate (`thm:pointwiseBelow`, `limsup` form)**: under the metric
`L^{n/2}` bound, inverse-metric `L^{nη/(p-η)}` bound (`η = 5n / 12`), and inverse-metric
`L^{p/(2(p-1))}` convergence `|g_j⁻¹ - g₀⁻¹|_{g₀} → 0` (`n ≥ 3`, `p > 5n / 2`, `D > 0`), for all
`x₁, x₂ : M`, `limsup_{j → ∞} d^D_{p, g_j, g₀}(x₁, x₂) ≤ d^D_{p, g₀, g₀}(x₁, x₂)`. -/
theorem limSupEst
    (g₀ : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (gSeq : ℕ → ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p D C₁ C₂ : ℝ} (hn : 3 ≤ Module.finrank ℝ E) (hp : 5 * (Module.finrank ℝ E : ℝ) / 2 < p)
    (hD : 0 < D) (hinvBd : ∀ j, (∫ x, (g₀.invMetricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) *
      (5 * (Module.finrank ℝ E : ℝ) / 12) / (p - 5 * (Module.finrank ℝ E : ℝ) / 12)) ∂g₀.volume) ^
      ((p - 5 * (Module.finrank ℝ E : ℝ) / 12) / (2 * p)) ≤ C₁)
    (hmetBd : ∀ j, ∫ x, (g₀.metricNorm (gSeq j) x) ^ ((Module.finrank ℝ E : ℝ) / 2) ∂g₀.volume ≤ C₂)
    (hinvConv : Tendsto (fun j ↦ (∫ x, (g₀.invMetricDiffNorm (gSeq j) g₀ x) ^
      (p / (2 * (p - 1))) ∂g₀.volume) ^ ((p - 1) / p)) atTop (𝓝 0)) (x₁ x₂ : M) :
    limsup (fun j ↦ ENNReal.ofReal (modifiedDpDist (gSeq j) g₀ p D x₁ x₂)) atTop ≤
      ENNReal.ofReal (modifiedDpDist g₀ g₀ p D x₁ x₂) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεR : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have hle := limsup_le_of_le (by isBoundedDefault)
    ((limSupEst_eventually g₀ gSeq hn hp hD hinvBd hmetBd hinvConv x₁ x₂ hεR).mono
      fun _ hj ↦ ENNReal.ofReal_le_ofReal hj)
  rwa [ENNReal.ofReal_add (modifiedDpDist_nonneg g₀ g₀ p D x₁ x₂) hεR.le,
    ENNReal.ofReal_coe_nnreal] at hle

end MainTheorem
end
end Papers.arxiv_2311_13450
