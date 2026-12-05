/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Baptista, Gabriel Coutinho, Vitor
   Marques, "Unexpected Averages of Mixing Matrices", arXiv:2308.16378 (v1),
   https://arxiv.org/abs/2308.16378. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.AverageMixing
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2: Average Mixing Matrices Under General Densities

Formalization of Section 2 of *Unexpected Averages of Mixing Matrices* (`arXiv:2308.16378v1`)
under standard Lean axioms.

## Source correspondence

- `\ref{propsExpecPSF}` (expectation of `h(R)` via Lebesgue PDF):
  `propsExpecPSF`.
- `\ref{def:amm}`, `\ref{def:uniform}`, and Dirac distributions:
  `avgMixingMatrixRV`, `avgMixingMatrixRV_def`, `avgMixingMatrixRV_apply`,
  `avgMixingMatrixRV_apply_pdf`, `AdmitsUniformAvgMixingRV`, `admitsUniformAvgMixingRV_iff`,
  `dirac_properties_and_avgMixingMatrix`.
- `\ref{SubSecProbFormAvg}` (convergence of `[0, T]` uniform average to `M̂`):
  `uniformAvgMixingApprox`, `uniformAvgMixingApprox_def`, `uniformAvgMixingApprox_apply_eq_pdf`,
  `tendsto_uniformAvgMixingApprox`.
- `\ref{PropDefinAvgMixMat}` (spectral cosine formula for `M̂_R`):
  `propDefinAvgMixMat`, `propDefinAvgMixMat_rv`.
- `\ref{theoPropertAvgMix}` (symmetry, doubly stochasticity, Loewner bounds, eigenvalues, trace):
  `theoPropertAvgMix_symm`, `theoPropertAvgMix_doublyStochastic`, `theoPropertAvgMix_loewner`,
  `theoPropertAvgMix_eigenvalues`, `theoPropertAvgMix_trace`.
-/

open scoped BigOperators Matrix
open MeasureTheory

@[expose] public section

namespace Papers.arxiv_2308_16378

/-! ### Expectation via Probability Density Function -/

/-- Density expectation formula: if the law of `R` has Lebesgue probability density function
`fR ≥ 0`, then `E[h(R)] = ∫ x, h x * fR x`. -/
theorem propsExpecPSF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {R : Ω → ℝ} (hR : Measurable R) {fR : ℝ → ℝ} (hf_meas : Measurable fR)
    (hf_nonneg : ∀ x, 0 ≤ fR x)
    (hpdf : P.map R = volume.withDensity (fun x ↦ ENNReal.ofReal (fR x)))
    {h : ℝ → ℝ} (hh : Measurable h) :
    (∫ ω, h (R ω) ∂P) = ∫ x, h x * fR x := by
  have hmap :
      (∫ ω, h (R ω) ∂P) =
        ∫ x, h x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (fR x)) := by
    rw [← integral_map hR.aemeasurable hh.aestronglyMeasurable, hpdf]
  rw [hmap]
  let g : ℝ → NNReal := fun x ↦ Real.toNNReal (fR x)
  have hg_meas : Measurable g := hf_meas.real_toNNReal
  have heq : (fun x ↦ ENNReal.ofReal (fR x)) = fun x ↦ (g x : ENNReal) := rfl
  rw [heq, integral_withDensity_eq_integral_smul hg_meas]
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
  simp [g, NNReal.smul_def, Real.coe_toNNReal _ (hf_nonneg x), mul_comm]

/-! ### Average Mixing Matrices, Uniformity, and Dirac Laws -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Average mixing matrix of a graph `G` under a real random variable `R` on a measure space
`(Ω, P)`, defined as `G.avgMixingMatrix (P.map R)`. -/
noncomputable def avgMixingMatrixRV (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : Ω → ℝ) : Matrix V V ℝ :=
  G.avgMixingMatrix (P.map R)

/-- Definitional expansion of `avgMixingMatrixRV`. -/
theorem avgMixingMatrixRV_def (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : Ω → ℝ) :
    avgMixingMatrixRV G P R = G.avgMixingMatrix (P.map R) := rfl

/-- Entrywise expectation form `E[M(R)_{u,v}]` of `avgMixingMatrixRV`. -/
theorem avgMixingMatrixRV_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {R : Ω → ℝ} (hR : Measurable R) (u v : V) :
    avgMixingMatrixRV G P R u v = ∫ ω, G.mixingMatrix (R ω) u v ∂P := by
  rw [avgMixingMatrixRV_def, G.avgMixingMatrix_apply,
    integral_map hR.aemeasurable (G.continuous_mixingMatrix_apply u v).aestronglyMeasurable]

/-- Density form `∫ t, M(t)_{u,v} * f_R(t) dt` of `avgMixingMatrixRV`. -/
theorem avgMixingMatrixRV_apply_pdf (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {R : Ω → ℝ} (hR : Measurable R) {fR : ℝ → ℝ} (hf_meas : Measurable fR)
    (hf_nonneg : ∀ t, 0 ≤ fR t)
    (hpdf : P.map R = volume.withDensity (fun t ↦ ENNReal.ofReal (fR t))) (u v : V) :
    avgMixingMatrixRV G P R u v = ∫ t, G.mixingMatrix t u v * fR t := by
  rw [avgMixingMatrixRV_apply G P hR u v,
    propsExpecPSF P hR hf_meas hf_nonneg hpdf (G.continuous_mixingMatrix_apply u v).measurable]

/-- `G` admits uniform average mixing under random variable `R` on `(Ω, P)` when
`M̂_R = (1 / |V|) • J`. -/
def AdmitsUniformAvgMixingRV (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : Ω → ℝ) : Prop :=
  G.HasUniformAvgMixingWith (P.map R)

/-- Matrix-equation characterization of `AdmitsUniformAvgMixingRV`. -/
theorem admitsUniformAvgMixingRV_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (R : Ω → ℝ) :
    AdmitsUniformAvgMixingRV G P R ↔
      avgMixingMatrixRV G P R = (1 / (Fintype.card V : ℝ)) • Matrix.of (fun _ _ ↦ 1) := by
  rw [AdmitsUniformAvgMixingRV, avgMixingMatrixRV_def, G.hasUniformAvgMixingWith_def]
  refine ⟨fun h ↦ ?_, fun h u v ↦ ?_⟩
  · ext u v
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, one_div]
    exact h u v
  · have huv := congrArg (fun M : Matrix V V ℝ ↦ M u v) h
    simpa [Matrix.smul_apply, smul_eq_mul] using huv

/-- The Dirac point mass `Measure.dirac a` vanishes away from `a`, has total mass `1`, and yields
`M̂_{δ_a} = M(a)`. -/
theorem dirac_properties_and_avgMixingMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    (∀ t ≠ a, (Measure.dirac a) {t} = 0) ∧
      Measure.dirac a Set.univ = 1 ∧
      G.avgMixingMatrix (Measure.dirac a) = G.mixingMatrix a :=
  ⟨fun t ht ↦ by simp [Measure.dirac_apply' a (measurableSet_singleton t), ht],
    by simp,
    G.avgMixingMatrix_dirac a⟩

/-! ### Uniform-on-[0, T] Formulation of the Standard Average Mixing Matrix -/

/-- Time-averaged mixing matrix `(1 / T) • ∫ t in [0, T], M(t)` over `[0, T]`. -/
noncomputable def uniformAvgMixingApprox (G : SimpleGraph V) [DecidableRel G.Adj] (T : ℝ) :
    Matrix V V ℝ :=
  (1 / T) • G.avgMixingMatrix (Measure.restrict volume (Set.Icc (0 : ℝ) T))

/-- Definitional expansion of `uniformAvgMixingApprox`. -/
theorem uniformAvgMixingApprox_def (G : SimpleGraph V) [DecidableRel G.Adj] (T : ℝ) :
    uniformAvgMixingApprox G T =
      (1 / T) • G.avgMixingMatrix (Measure.restrict volume (Set.Icc (0 : ℝ) T)) := rfl

/-- Density-integral representation `∫ t, M(t)_{u,v} * ((1 / T) I_{[0, T]}(t)) dt` of
`uniformAvgMixingApprox`. -/
theorem uniformAvgMixingApprox_apply_eq_pdf (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : ℝ) (u v : V) :
    uniformAvgMixingApprox G T u v =
      ∫ t : ℝ, G.mixingMatrix t u v *
        ((1 / T) * Set.indicator (Set.Icc (0 : ℝ) T) (fun _ ↦ (1 : ℝ)) t) := by
  have hfin : IsFiniteMeasure (Measure.restrict volume (Set.Icc (0 : ℝ) T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  rw [uniformAvgMixingApprox_def, Matrix.smul_apply, smul_eq_mul, G.avgMixingMatrix_apply,
    ← integral_const_mul, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all volume fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc (0 : ℝ) T
  · simp only [Set.indicator_of_mem ht, mul_one]
    ring
  · simp [ht]

private lemma intervalIntegrable_finset_sum_real {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_real {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b :=
      intervalIntegrable_finset_sum_real s f a b fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_inv_mul_intervalIntegral_cos_ne {δ : ℝ} (hδ : δ ≠ 0) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, Real.cos (δ * t))
      Filter.atTop (nhds 0) := by
  have hformula :
      (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, Real.cos (δ * t)) =
      fun T : ℝ ↦ Real.sin (δ * T) / (δ * T) := by
    ext T
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x ↦ Real.sin (δ * x) / δ) (Real.cos (δ * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ ↦ δ * x) δ x := by
        simpa using (hasDerivAt_id x).const_mul δ
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (δ * x)) (Real.cos (δ * x) * δ) x :=
        (Real.hasDerivAt_sin (δ * x)).comp x h1
      have h3 : HasDerivAt (fun x : ℝ ↦ Real.sin (δ * x) / δ) ((Real.cos (δ * x) * δ) / δ) x :=
        h2.div_const δ
      rwa [mul_div_cancel_right₀ _ hδ] at h3
    have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 T)
    have hint : (∫ t in (0 : ℝ)..T, Real.cos (δ * t)) = Real.sin (δ * T) / δ := by
      simpa using hint0
    rw [hint]
    ring
  rw [hformula, Metric.tendsto_atTop]
  intro ε hε
  refine ⟨2 / (ε * |δ|), fun T hT ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_mul]
  have hδpos : 0 < |δ| := abs_pos.mpr hδ
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hbound : 0 < |δ| * |T| := mul_pos hδpos (abs_pos.mpr (ne_of_gt hTpos))
  calc |Real.sin (δ * T)| / (|δ| * |T|)
      ≤ 1 / (|δ| * |T|) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (le_of_lt hbound)
    _ = 1 / (|δ| * T) := by rw [abs_of_pos hTpos]
    _ ≤ 1 / (|δ| * (2 / (ε * |δ|))) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- As `T → ∞`, the time-averaged mixing matrix `(1 / T) ∫₀ᵀ M(t) dt` converges entrywise to the
standard average mixing matrix `G.stdAvgMixingMatrix`. -/
theorem tendsto_uniformAvgMixingApprox (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Filter.Tendsto (fun T : ℝ ↦ uniformAvgMixingApprox G T u v)
      Filter.atTop (nhds (G.stdAvgMixingMatrix u v)) := by
  let P : Finset (ℝ × ℝ) :=
    (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter (fun p ↦ p.2 < p.1)
  have hev : ∀ᶠ T : ℝ in Filter.atTop,
      uniformAvgMixingApprox G T u v =
        G.stdAvgMixingMatrix u v +
          2 * ∑ p ∈ P,
            (G.spectralProj p.1 u v * G.spectralProj p.2 u v) *
              ((1 / T) * ∫ t in (0 : ℝ)..T, Real.cos ((p.1 - p.2) * t)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hT0 : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT
    have hT_nonneg : 0 ≤ T := le_of_lt hT0
    have hint_cos (p : ℝ × ℝ) : IntervalIntegrable
        (fun t : ℝ ↦
          (G.spectralProj p.1 u v * G.spectralProj p.2 u v) * Real.cos ((p.1 - p.2) * t))
        volume 0 T :=
      ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id')).const_mul _).intervalIntegrable 0 T
    have havg :
        G.avgMixingMatrix (Measure.restrict volume (Set.Icc (0 : ℝ) T)) u v =
          T * G.stdAvgMixingMatrix u v +
            2 * ∑ p ∈ P,
              (G.spectralProj p.1 u v * G.spectralProj p.2 u v) *
                ∫ t in (0 : ℝ)..T, Real.cos ((p.1 - p.2) * t) := by
      rw [G.avgMixingMatrix_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le hT_nonneg]
      simp_rw [G.mixingMatrix_eq_sum_cos _ u v]
      have hsum_int := intervalIntegrable_finset_sum_real P
        (fun p t ↦ (G.spectralProj p.1 u v * G.spectralProj p.2 u v) *
          Real.cos ((p.1 - p.2) * t)) 0 T fun p _ ↦ hint_cos p
      rw [intervalIntegral.integral_add intervalIntegrable_const (hsum_int.const_mul 2)]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      congr 1
      rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum_real P _ 0 T
        fun p _ ↦ hint_cos p]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact intervalIntegral.integral_const_mul _ _
    simp only [uniformAvgMixingApprox_def, Matrix.smul_apply, smul_eq_mul, havg, mul_add,
      Finset.mul_sum]
    rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hT0), one_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hlim_sum :
      Filter.Tendsto
        (fun T : ℝ ↦
          2 * ∑ p ∈ P,
            (G.spectralProj p.1 u v * G.spectralProj p.2 u v) *
              ((1 / T) * ∫ t in (0 : ℝ)..T, Real.cos ((p.1 - p.2) * t)))
        Filter.atTop (nhds 0) := by
    have hterm :
        Filter.Tendsto
          (fun T : ℝ ↦ ∑ p ∈ P,
            (G.spectralProj p.1 u v * G.spectralProj p.2 u v) *
              ((1 / T) * ∫ t in (0 : ℝ)..T, Real.cos ((p.1 - p.2) * t)))
          Filter.atTop (nhds 0) := by
      refine tendsto_finset_sum_zero P _ fun p hp ↦ ?_
      have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Finset.mem_filter.mp hp).2)
      simpa using (tendsto_inv_mul_intervalIntegral_cos_ne hne).const_mul
        (G.spectralProj p.1 u v * G.spectralProj p.2 u v)
    simpa using hterm.const_mul (2 : ℝ)
  have hlim :
      Filter.Tendsto
        (fun T : ℝ ↦ G.stdAvgMixingMatrix u v +
          2 * ∑ p ∈ P,
            (G.spectralProj p.1 u v * G.spectralProj p.2 u v) *
              ((1 / T) * ∫ t in (0 : ℝ)..T, Real.cos ((p.1 - p.2) * t)))
        Filter.atTop (nhds (G.stdAvgMixingMatrix u v)) := by
    simpa using hlim_sum.const_add (G.stdAvgMixingMatrix u v)
  exact hlim.congr' (hev.mono fun T hT ↦ hT.symm)

/-! ### Spectral Cosine Formula for `M̂_R` -/

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_ordered_pairs_eq_grid {S : Finset ℝ} (f : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, f x y = f y x) :
    ∑ x ∈ S, ∑ y ∈ S, f x y =
      (∑ x ∈ S, f x x) +
        2 * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.2 < p.1), f p.1 p.2 := by
  rw [← Finset.sum_product']
  have hsplit : S ×ˢ S =
      ((S ×ˢ S).filter (fun p ↦ p.1 = p.2)) ∪
        ((S ×ˢ S).filter (fun p ↦ p.2 < p.1)) ∪
        ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    rcases lt_trichotomy x y with h | rfl | h <;> tauto
  have hd1 : Disjoint ((S ×ˢ S).filter (fun p ↦ p.1 = p.2))
      ((S ×ˢ S).filter (fun p ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; linarith
  have hd2 : Disjoint
      (((S ×ˢ S).filter (fun p ↦ p.1 = p.2)) ∪ ((S ×ˢ S).filter (fun p ↦ p.2 < p.1)))
      ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [h2.2]
  have hdiag : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 = p.2), f p.1 p.2 = ∑ x ∈ S, f x x := by
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        ext
        · exact h
        · exact (Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2))
      (fun x hx ↦ ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2])
  have hswap : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 < p.2), f p.1 p.2 =
      ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.2 < p.1), f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        obtain ⟨hp', hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp'
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ by
        obtain ⟨hp', hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp'
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt⟩, rfl⟩)
      (fun p _ ↦ hsym p.1 p.2)
  conv_lhs => rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, hdiag, hswap]
  ring

/-- Spectral cosine formula `M̂_μ = M̂ + 2 ∑_{s < r} (E_r ∘ E_s) E[cos((θ_r - θ_s) t)]`. -/
theorem propDefinAvgMixMat (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v : V) :
    G.avgMixingMatrix μ u v =
      G.stdAvgMixingMatrix u v +
        2 * ∑ p ∈ (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter
            (fun p ↦ p.2 < p.1),
          (G.spectralProj p.1 u v * G.spectralProj p.2 u v) *
            ∫ t, Real.cos ((p.1 - p.2) * t) ∂μ := by
  rw [G.avgMixingMatrix_apply]
  have hint_cos (a b : ℝ) :
      Integrable (fun t : ℝ ↦
        (G.spectralProj a u v * G.spectralProj b u v) * Real.cos ((a - b) * t)) μ :=
    (Integrable.of_bound (by fun_prop) 1
      (ae_of_all μ fun t ↦ Real.abs_cos_le_one _)).const_mul _
  let P := (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter (fun p ↦ p.2 < p.1)
  have hint_sum : Integrable
      (fun t : ℝ ↦ ∑ p ∈ P, (G.spectralProj p.1 u v * G.spectralProj p.2 u v) *
        Real.cos ((p.1 - p.2) * t)) μ :=
    integrable_finset_sum_real P _ fun p _ ↦ hint_cos p.1 p.2
  simp_rw [G.mixingMatrix_eq_sum_cos _ u v]
  rw [integral_add (integrable_const _) (hint_sum.const_mul 2),
    integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul,
    integral_const_mul, integral_finset_sum_eq P _ fun p _ ↦ hint_cos p.1 p.2]
  simp_rw [integral_const_mul]
  dsimp only [P]

/-- Random-variable version of the spectral cosine formula:
`M̂_R = M̂ + 2 ∑_{s < r} (E_r ∘ E_s) E[cos((θ_r - θ_s) R)]`. -/
theorem propDefinAvgMixMat_rv (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {R : Ω → ℝ} (hR : Measurable R) (u v : V) :
    avgMixingMatrixRV G P R u v =
      G.stdAvgMixingMatrix u v +
        2 * ∑ p ∈ (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter
            (fun p ↦ p.2 < p.1),
          (G.spectralProj p.1 u v * G.spectralProj p.2 u v) *
            ∫ ω, Real.cos ((p.1 - p.2) * R ω) ∂P := by
  have hPmap : IsProbabilityMeasure (P.map R) :=
    ⟨by rw [Measure.map_apply hR MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [avgMixingMatrixRV_def, propDefinAvgMixMat G (P.map R) u v]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcont : Continuous fun t : ℝ ↦ Real.cos ((p.1 - p.2) * t) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  rw [integral_map hR.aemeasurable hcont.aestronglyMeasurable]

/-! ### Algebraic, Doubly Stochastic, Loewner, Spectral, and Trace Properties -/

omit [Fintype V] [DecidableEq V] in
private lemma posSemidef_finset_sum {V' ι : Type*} (s : Finset ι)
    (f : ι → Matrix V' V' ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma one_eq_sum_hadamard_spectralProj (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 : Matrix V V ℝ) =
      G.stdAvgMixingMatrix +
        (2 : ℝ) • ∑ p ∈ (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter
            (fun p ↦ p.2 < p.1),
          (G.spectralProj p.1).hadamard (G.spectralProj p.2) := by
  have hsum1 : ∑ θ ∈ G.spectrumMultiset.toFinset, G.spectralProj θ = 1 := by
    rw [G.spectrumMultiset_def]
    exact G.sum_spectralProj_eq_one
  have h1 : (1 : Matrix V V ℝ) =
      (∑ θ ∈ G.spectrumMultiset.toFinset, G.spectralProj θ).hadamard
        (∑ θ ∈ G.spectrumMultiset.toFinset, G.spectralProj θ) := by
    rw [hsum1]
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  ext u v
  have h1uv := congrArg (fun M : Matrix V V ℝ ↦ M u v) h1
  simp only [Matrix.hadamard_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum] at h1uv
  rw [h1uv, Finset.sum_comm,
    sum_ordered_pairs_eq_grid (S := G.spectrumMultiset.toFinset)
      (fun x y ↦ G.spectralProj x u v * G.spectralProj y u v) (fun x y ↦ mul_comm _ _)]
  simp only [SimpleGraph.stdAvgMixingMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.hadamard_apply, smul_eq_mul, Finset.mul_sum]

/-- `M̂_μ` is symmetric. -/
theorem theoPropertAvgMix_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) :
    (G.avgMixingMatrix μ).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, G.avgMixingMatrix_apply]
  congr 1 with t
  exact congrArg (fun M : Matrix V V ℝ ↦ M u v) (G.mixingMatrix_isSymm t).eq

/-- `M̂_μ` is doubly stochastic (entrywise nonnegative, with every row sum and every column sum
equal to `1`). -/
theorem theoPropertAvgMix_doublyStochastic (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ u v, 0 ≤ G.avgMixingMatrix μ u v) ∧
      (∀ u, ∑ v, G.avgMixingMatrix μ u v = 1) ∧
      (∀ v, ∑ u, G.avgMixingMatrix μ u v = 1) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [G.avgMixingMatrix_apply]
    exact integral_nonneg fun t ↦ G.mixingMatrix_nonneg t u v
  · simp_rw [G.avgMixingMatrix_apply]
    rw [← integral_finset_sum_eq Finset.univ _ fun v _ ↦ G.integrable_mixingMatrix_apply μ u v]
    simp_rw [G.sum_mixingMatrix_row _ u]
    simp
  · simp_rw [G.avgMixingMatrix_apply]
    rw [← integral_finset_sum_eq Finset.univ _ fun u _ ↦ G.integrable_mixingMatrix_apply μ u v]
    simp_rw [G.sum_mixingMatrix_col _ v]
    simp

/-- Loewner positive-semidefinite bounds `I ⪰ M̂_μ ⪰ 2 M̂ - I`. -/
theorem theoPropertAvgMix_loewner (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((1 : Matrix V V ℝ) - G.avgMixingMatrix μ).PosSemidef ∧
      (G.avgMixingMatrix μ - ((2 : ℝ) • G.stdAvgMixingMatrix - 1)).PosSemidef := by
  let P := (G.spectrumMultiset.toFinset ×ˢ G.spectrumMultiset.toFinset).filter (fun p ↦ p.2 < p.1)
  have hupper_decom : (1 : Matrix V V ℝ) - G.avgMixingMatrix μ =
      ∑ p ∈ P, (2 * (1 - ∫ t, Real.cos ((p.1 - p.2) * t) ∂μ)) •
        ((G.spectralProj p.1).hadamard (G.spectralProj p.2)) := by
    ext u v
    have h1 := congrArg (fun M : Matrix V V ℝ ↦ M u v) (one_eq_sum_hadamard_spectralProj G)
    have h2 := propDefinAvgMixMat G μ u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.hadamard_apply, smul_eq_mul, Finset.mul_sum] at h1 ⊢
    rw [h1, h2]
    have hrest :
        (∑ i ∈ P, (2 : ℝ) * (G.spectralProj i.1 u v * G.spectralProj i.2 u v)) -
          (2 : ℝ) * ∑ p ∈ P,
            G.spectralProj p.1 u v * G.spectralProj p.2 u v *
              ∫ t, Real.cos ((p.1 - p.2) * t) ∂μ =
          ∑ p ∈ P, 2 * (1 - ∫ t, Real.cos ((p.1 - p.2) * t) ∂μ) *
            (G.spectralProj p.1 u v * G.spectralProj p.2 u v) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  have hlower_decom : G.avgMixingMatrix μ - ((2 : ℝ) • G.stdAvgMixingMatrix - 1) =
      ∑ p ∈ P, (2 * (1 + ∫ t, Real.cos ((p.1 - p.2) * t) ∂μ)) •
        ((G.spectralProj p.1).hadamard (G.spectralProj p.2)) := by
    ext u v
    have h1 := congrArg (fun M : Matrix V V ℝ ↦ M u v) (one_eq_sum_hadamard_spectralProj G)
    have h2 := propDefinAvgMixMat G μ u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.hadamard_apply, smul_eq_mul, Finset.mul_sum] at h1 ⊢
    rw [h1, h2]
    have hrest :
        ((2 : ℝ) * ∑ p ∈ P,
            G.spectralProj p.1 u v * G.spectralProj p.2 u v *
              ∫ t, Real.cos ((p.1 - p.2) * t) ∂μ +
          ∑ i ∈ P, (2 : ℝ) * (G.spectralProj i.1 u v * G.spectralProj i.2 u v)) =
          ∑ p ∈ P, 2 * (1 + ∫ t, Real.cos ((p.1 - p.2) * t) ∂μ) *
            (G.spectralProj p.1 u v * G.spectralProj p.2 u v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  refine ⟨?_, ?_⟩
  · rw [hupper_decom]
    refine posSemidef_finset_sum P _ fun p _ ↦
      (G.hadamard_spectralProj_posSemidef p.1 p.2).smul ?_
    have hle : ∫ t : ℝ, Real.cos ((p.1 - p.2) * t) ∂μ ≤ 1 := by
      calc ∫ t : ℝ, Real.cos ((p.1 - p.2) * t) ∂μ
          ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ :=
            integral_mono (Integrable.of_bound (by fun_prop) 1 (ae_of_all μ fun _ ↦
              Real.abs_cos_le_one _)) (integrable_const 1) fun t ↦ Real.cos_le_one _
        _ = 1 := by simp
    linarith
  · rw [hlower_decom]
    refine posSemidef_finset_sum P _ fun p _ ↦
      (G.hadamard_spectralProj_posSemidef p.1 p.2).smul ?_
    have hge : (-1 : ℝ) ≤ ∫ t : ℝ, Real.cos ((p.1 - p.2) * t) ∂μ := by
      calc (-1 : ℝ) = ∫ _ : ℝ, (-1 : ℝ) ∂μ := by simp
        _ ≤ ∫ t : ℝ, Real.cos ((p.1 - p.2) * t) ∂μ :=
            integral_mono (integrable_const (-1))
              (Integrable.of_bound (by fun_prop) 1 (ae_of_all μ fun _ ↦
                Real.abs_cos_le_one _))
              fun t ↦ Real.neg_one_le_cos _
    linarith

/-- Every real eigenvalue of `M̂_μ` lies in `[-1, 1]`. -/
theorem theoPropertAvgMix_eigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : V) :
    Matrix.IsHermitian.eigenvalues (theoPropertAvgMix_symm G μ) i ∈ Set.Icc (-1 : ℝ) 1 := by
  let hA : (G.avgMixingMatrix μ).IsHermitian := theoPropertAvgMix_symm G μ
  let v : V → ℝ := hA.eigenvectorBasis i
  have hvnorm : star v ⬝ᵥ v = 1 := by
    have hinner := hA.eigenvectorBasis.orthonormal.1 i
    have h2 : ∑ x : V, v x * v x = 1 := by
      have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hinner, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [v, Real.norm_eq_abs, abs_mul_self, sq] using hsq
    simpa [dotProduct] using h2
  have hAv : G.avgMixingMatrix μ *ᵥ v = hA.eigenvalues i • v := by
    simpa [v] using hA.mulVec_eigenvectorBasis i
  have hquad : star v ⬝ᵥ G.avgMixingMatrix μ *ᵥ v = hA.eigenvalues i := by
    rw [hAv, dotProduct_smul, hvnorm, smul_eq_mul, mul_one]
  obtain ⟨hloew_up, hloew_lo⟩ := theoPropertAvgMix_loewner G μ
  have hupper := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hloew_up).2 v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hvnorm, hquad] at hupper
  have hlower := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hloew_lo).2 v
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul, hvnorm, hquad] at hlower
  have hstd : 0 ≤ star v ⬝ᵥ G.stdAvgMixingMatrix *ᵥ v :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp G.stdAvgMixingMatrix_posSemidef).2 v
  change hA.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1
  exact ⟨by linarith, by linarith⟩

/-- Trace lower bound `tr(M̂_μ) ≥ 2 tr(M̂) - |V|`. -/
theorem theoPropertAvgMix_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    2 * G.stdAvgMixingMatrix.trace - (Fintype.card V : ℝ) ≤ (G.avgMixingMatrix μ).trace := by
  have hpos := (theoPropertAvgMix_loewner G μ).2.trace_nonneg
  have htr : (G.avgMixingMatrix μ - ((2 : ℝ) • G.stdAvgMixingMatrix - 1)).trace =
      (G.avgMixingMatrix μ).trace - (2 * G.stdAvgMixingMatrix.trace - (Fintype.card V : ℝ)) := by
    simp [Matrix.trace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  linarith

end Papers.arxiv_2308_16378
