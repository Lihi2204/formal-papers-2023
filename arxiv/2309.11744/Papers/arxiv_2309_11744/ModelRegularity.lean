module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.Model

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Mean-Field Model Regularity, Feller Continuity, and Coupled Lipschitz Bounds

This module establishes the analytical regularity consequences of `LipschitzRegularity`
(Assumption 2 of Bayraktar and Kara, `arXiv:2309.11744`, SICON 2024,
DOI `10.1137/23m1603649`) for the finite- and infinite-population mean-field control models:

1. **Uniform bounds and cost regularity**: `abs_stageCost_le`, `abs_finiteStageCost_le`,
   `continuous_c`, `exists_abs_c_le`, `exists_abs_stageCost_le`, `exists_abs_finiteStageCost_le`,
   `abs_stageCost_sub_le`, `continuous_stageCost`, `measurable_stageCost`,
   `continuous_finiteStageCost`, `measurable_finiteStageCost`.
2. **Kernel Lipschitz and Feller continuity**: `dist_infMeasureFlow_le`,
   `abs_integral_finiteTransitionKernel_sub_le`, `continuous_integral_finiteTransitionKernel`,
   `abs_integral_infTransitionKernel_sub_le`, `continuous_integral_infTransitionKernel`.
3. **Coupled one-step $2 K_c$ / $2 K_f$ bounds**:
   `finite_coupled_cost_and_transition_bound` and `inf_coupled_cost_and_transition_bound`.

## Main declarations

- `Papers.arxiv_2309_11744.abs_stageCost_le`,
  `Papers.arxiv_2309_11744.abs_finiteStageCost_le`,
  `Papers.arxiv_2309_11744.exists_abs_stageCost_le`,
  `Papers.arxiv_2309_11744.exists_abs_finiteStageCost_le`,
  `Papers.arxiv_2309_11744.continuous_stageCost`,
  `Papers.arxiv_2309_11744.continuous_finiteStageCost`.
- `Papers.arxiv_2309_11744.dist_infMeasureFlow_le`,
  `Papers.arxiv_2309_11744.continuous_integral_finiteTransitionKernel`,
  `Papers.arxiv_2309_11744.continuous_integral_infTransitionKernel`.
- `Papers.arxiv_2309_11744.finite_coupled_cost_and_transition_bound`,
  `Papers.arxiv_2309_11744.inf_coupled_cost_and_transition_bound`.

## Source correspondence

- Section 2.3: `continuous_finiteStageCost`,
  `continuous_integral_finiteTransitionKernel`, `finite_coupled_cost_and_transition_bound`.
- Section 3.2: `dist_infMeasureFlow_le`, `continuous_stageCost`,
  `continuous_integral_infTransitionKernel`, `inf_coupled_cost_and_transition_bound`.

## Formalization Notes

None for the regularity and coupled Lipschitz bounds in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private theorem isProbabilityMeasure_of_coe {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) : IsProbabilityMeasure (μ : Measure α) :=
  inferInstance

private theorem integrable_comp_of_continuous_compact {Ω Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m] {g : Ω → Y}
    (hg : Measurable g) {φ : Y → ℝ} (hφ : Continuous φ) :
    Integrable (fun ω ↦ φ (g ω)) m := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · have : IsEmpty Ω := ⟨fun ω ↦ hY.false (g ω)⟩
    exact (IsProbabilityMeasure.ne_zero m (Measure.eq_zero_of_isEmpty m)).elim
  · obtain ⟨y_max, -, hy_max⟩ := isCompact_univ.exists_isMaxOn ⟨y₀, Set.mem_univ _⟩
      hφ.abs.continuousOn
    exact Integrable.of_bound (hφ.measurable.comp hg).aestronglyMeasurable |φ y_max|
      (ae_of_all _ fun ω ↦ hy_max (Set.mem_univ _))

private theorem abs_integral_sub_le_const {Ω Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m] {g₁ g₂ : Ω → Y}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) {φ : Y → ℝ} (hφ : Continuous φ)
    {C : ℝ} (hC : ∀ ω, |φ (g₁ ω) - φ (g₂ ω)| ≤ C) :
    |∫ ω, φ (g₁ ω) ∂m - ∫ ω, φ (g₂ ω) ∂m| ≤ C := by
  have h1 := integrable_comp_of_continuous_compact (m := m) hg₁ hφ
  have h2 := integrable_comp_of_continuous_compact (m := m) hg₂ hφ
  rw [← integral_sub h1 h2]
  calc |∫ ω, (φ (g₁ ω) - φ (g₂ ω)) ∂m|
      ≤ ∫ ω, |φ (g₁ ω) - φ (g₂ ω)| ∂m := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, C ∂m := integral_mono (h1.sub h2).abs (integrable_const C) hC
    _ = C := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private theorem continuous_of_lip {Y : Type*} [PseudoMetricSpace Y] {φ : Y → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hφ : ∀ y₁ y₂, |φ y₁ - φ y₂| ≤ L * dist y₁ y₂) : Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := (⟨L, hL⟩ : ℝ≥0)) fun a b ↦ by
    rw [Real.dist_eq]; exact hφ a b).continuous

private def empSubtypeMap (N : ℕ) [NeZero N] {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : (Fin N → X) → ↥(empiricalSimplex N 1 X) :=
  fun x' ↦ ⟨empiricalMeasureToWassersteinSpace 1 x',
    empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x'⟩

private theorem measurable_empSubtypeMap (N : ℕ) [NeZero N] {X : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (empSubtypeMap N (X := X)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  exact (measurable_empiricalMeasureToWassersteinSpace 1).subtype_mk

private theorem measurable_infFlowMap {X U W W₀ : Type*} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace W] [MeasurableSpace W₀]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (μ : TauCeti.WassersteinSpace 1 X) (w₀ : W₀) :
    Measurable (fun q : (U × X) × W ↦ f q.1.2 q.1.1 μ q.2 w₀) :=
  hf.comp ((measurable_fst.snd.prodMk
    (measurable_fst.fst.prodMk (measurable_const (a := μ)))).prodMk
    (measurable_snd.prodMk (measurable_const (a := w₀))))

private theorem abs_integral_sub_integral_le_of_lipschitz {Y : Type*}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [StandardBorelSpace Y] {φ : Y → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ y₁ y₂, |φ y₁ - φ y₂| ≤ L * dist y₁ y₂) (μ ν : TauCeti.WassersteinSpace 1 Y) :
    |∫ y, φ y ∂((μ : ProbabilityMeasure Y) : Measure Y) -
        ∫ y, φ y ∂((ν : ProbabilityMeasure Y) : Measure Y)| ≤ L * dist μ ν := by
  let mμ : Measure Y := ((μ : ProbabilityMeasure Y) : Measure Y)
  let mν : Measure Y := ((ν : ProbabilityMeasure Y) : Measure Y)
  have : IsProbabilityMeasure mμ := isProbabilityMeasure_of_coe _
  have : IsProbabilityMeasure mν := isProbabilityMeasure_of_coe _
  have hLip_φ : LipschitzWith (⟨L, hL⟩ : ℝ≥0) φ :=
    LipschitzWith.of_dist_le_mul (K := (⟨L, hL⟩ : ℝ≥0)) fun y₁ y₂ ↦ by
      rw [Real.dist_eq]; exact hφ y₁ y₂
  have hInt_μ : Integrable φ mμ := μ.hasFiniteMoment.integrable_of_lipschitzWith hLip_φ
  have hInt_ν : Integrable φ mν := ν.hasFiniteMoment.integrable_of_lipschitzWith hLip_φ
  rcases hL.eq_or_lt with rfl | hLpos
  · have hconst : ∀ y₁ y₂ : Y, φ y₁ = φ y₂ := fun y₁ y₂ ↦
      sub_eq_zero.1 (abs_nonpos_iff.1 (by simpa using hφ y₁ y₂))
    obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure mμ
    have h1 : ∫ y, φ y ∂mμ = φ y₀ := by
      rw [integral_congr_ae (ae_of_all _ fun y ↦ hconst y y₀), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have h2 : ∫ y, φ y ∂mν = φ y₀ := by
      rw [integral_congr_ae (ae_of_all _ fun y ↦ hconst y y₀), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    rw [h1, h2, sub_self, abs_zero, zero_mul]
  · have hkr : ∀ ψ : Y → ℝ, (∀ y₁ y₂, |ψ y₁ - ψ y₂| ≤ L * dist y₁ y₂) →
        Integrable ψ mμ → Integrable ψ mν →
        ∫ y, ψ y ∂mμ - ∫ y, ψ y ∂mν ≤ L * dist μ ν := fun ψ hψ hψμ hψν ↦ by
      have hψ₁ : LipschitzWith 1 (fun y ↦ L⁻¹ * ψ y) := by
        refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
        rw [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hLpos)]
        calc L⁻¹ * |ψ y₁ - ψ y₂| ≤ L⁻¹ * (L * dist y₁ y₂) :=
              mul_le_mul_of_nonneg_left (hψ y₁ y₂) (inv_nonneg.2 hL)
          _ = dist y₁ y₂ := inv_mul_cancel_left₀ hLpos.ne' _
      have hed := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        hψ₁ (hψμ.const_mul L⁻¹) (hψν.const_mul L⁻¹)
      have hreal : ENNReal.ofReal (L⁻¹ * (∫ y, ψ y ∂mμ - ∫ y, ψ y ∂mν)) ≤ edist μ ν := by
        simpa [integral_const_mul, mul_sub] using hed
      have hfin : edist μ ν ≠ ∞ := by
        rw [TauCeti.WassersteinSpace.edist_def]
        exact TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
      have htoReal : L⁻¹ * (∫ y, ψ y ∂mμ - ∫ y, ψ y ∂mν) ≤ dist μ ν := by
        rw [dist_edist]; exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hreal
      calc ∫ y, ψ y ∂mμ - ∫ y, ψ y ∂mν
          = L * (L⁻¹ * (∫ y, ψ y ∂mμ - ∫ y, ψ y ∂mν)) := by field_simp [hLpos.ne']
        _ ≤ L * dist μ ν := mul_le_mul_of_nonneg_left htoReal hL
    refine abs_le.2 ⟨?_, hkr φ hφ hInt_μ hInt_ν⟩
    have hneg : ∫ y, (-φ) y ∂mμ - ∫ y, (-φ) y ∂mν ≤ L * dist μ ν :=
      hkr (-φ) (fun y₁ y₂ ↦ by
        calc |-φ y₁ - -φ y₂| = |φ y₂ - φ y₁| := by rw [neg_sub_neg, abs_sub_comm]
          _ ≤ L * dist y₂ y₁ := hφ y₂ y₁
          _ = L * dist y₁ y₂ := by rw [dist_comm]) hInt_μ.neg hInt_ν.neg
    simp only [Pi.neg_apply, integral_neg] at hneg
    linarith

/-- Any uniform bound on `|c|` transfers to `|stageCost c μ Θ|`. -/
theorem abs_stageCost_le {X U : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace U]
    [MeasurableSpace U] {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Ck : ℝ}
    (hCk : ∀ x u μ, |c x u μ| ≤ Ck)
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X)) :
    |stageCost c μ Θ| ≤ Ck := by
  let mΘ : Measure (U × X) := ((Θ : ProbabilityMeasure (U × X)) : Measure (U × X))
  have : IsProbabilityMeasure mΘ := isProbabilityMeasure_of_coe _
  rw [stageCost_apply]
  calc |∫ z : U × X, c z.2 z.1 μ ∂mΘ|
      ≤ ∫ z : U × X, |c z.2 z.1 μ| ∂mΘ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : U × X, Ck ∂mΘ := by
        by_cases hm : Integrable (fun z : U × X ↦ |c z.2 z.1 μ|) mΘ
        · exact integral_mono hm (integrable_const Ck) fun z ↦ hCk z.2 z.1 μ
        · rw [integral_undef hm, integral_const, probReal_univ, smul_eq_mul, one_mul]
          obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure mΘ
          exact (abs_nonneg _).trans (hCk z₀.2 z₀.1 μ)
    _ = Ck := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Any uniform bound on `|c|` transfers to `|finiteStageCost N c μ Θ|`. -/
theorem abs_finiteStageCost_le {N : ℕ} [NeZero N] {X U : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MetricSpace U]
    [MeasurableSpace U] [BorelSpace U] {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Ck : ℝ}
    (hCk : ∀ x u μ, |c x u μ| ≤ Ck)
    (μ : ↥(empiricalSimplex N 1 X)) (Θ : ↥(empiricalSimplex N 1 (U × X))) :
    |finiteStageCost N c μ Θ| ≤ Ck := by
  rw [finiteStageCost_apply]
  exact abs_stageCost_le hCk μ.1 Θ.1

section CompactReg

variable {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}

/-- Joint continuity of the stage cost $c$ on $X \times U \times \mathcal{P}_1(X)$ under
`LipschitzRegularity`. -/
theorem continuous_c (hLip : LipschitzRegularity f c Kf Kc) :
    Continuous (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2) := by
  refine continuous_of_lip (L := 3 * Kc) (by linarith [hLip.Kc_nonneg]) fun q q' ↦ ?_
  have hx : dist q.1 q'.1 ≤ dist q q' := le_max_left _ _
  have hu : dist q.2.1 q'.2.1 ≤ dist q q' := (le_max_left _ _).trans (le_max_right _ _)
  have hμ : dist q.2.2 q'.2.2 ≤ dist q q' := (le_max_right _ _).trans (le_max_right _ _)
  calc |c q.1 q.2.1 q.2.2 - c q'.1 q'.2.1 q'.2.2|
      ≤ Kc * (dist q.1 q'.1 + dist q.2.1 q'.2.1 + dist q.2.2 q'.2.2) :=
        hLip.c_lipschitz q.1 q'.1 q.2.1 q'.2.1 q.2.2 q'.2.2
    _ ≤ Kc * (dist q q' + dist q q' + dist q q') :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx hu) hμ) hLip.Kc_nonneg
    _ = 3 * Kc * dist q q' := by ring

/-- Joint Borel measurability of `c` under `LipschitzRegularity`. -/
theorem measurable_c (hLip : LipschitzRegularity f c Kf Kc) :
    Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : PolishSpace (TauCeti.WassersteinSpace 1 X) := polishSpace_wassersteinSpace_one
  have : BorelSpace (X × U × TauCeti.WassersteinSpace 1 X) := inferInstance
  exact (continuous_c hLip).measurable

/-- Uniform boundedness of `c` on the compact space $X \times U \times \mathcal{P}_1(X)$. -/
theorem exists_abs_c_le (hLip : LipschitzRegularity f c Kf Kc) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ x u μ, |c x u μ| ≤ Ck := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, le_rfl, fun x _ _ ↦ (hX.false x).elim⟩
  rcases isEmpty_or_nonempty U with hU | ⟨⟨u₀⟩⟩
  · exact ⟨0, le_rfl, fun _ u _ ↦ (hU.false u).elim⟩
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  let μ₀ : TauCeti.WassersteinSpace 1 X :=
    TauCeti.WassersteinSpace.mk ⟨Measure.dirac x₀, inferInstance⟩
      (TauCeti.hasFiniteMoment_dirac 1 x₀)
  obtain ⟨q₀, -, hq₀⟩ := isCompact_univ.exists_isMaxOn ⟨(x₀, u₀, μ₀), Set.mem_univ _⟩
    (continuous_c hLip).abs.continuousOn
  exact ⟨|c q₀.1 q₀.2.1 q₀.2.2|, abs_nonneg _, fun x u μ ↦ hq₀ (Set.mem_univ (x, u, μ))⟩

/-- Uniform bound on `stageCost` under `LipschitzRegularity`. -/
theorem exists_abs_stageCost_le (hLip : LipschitzRegularity f c Kf Kc) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ μ Θ, |stageCost c μ Θ| ≤ Ck := by
  obtain ⟨Ck, hCk0, hCk⟩ := exists_abs_c_le hLip
  exact ⟨Ck, hCk0, fun μ Θ ↦ abs_stageCost_le hCk μ Θ⟩

/-- Uniform bound on `finiteStageCost` under `LipschitzRegularity`. -/
theorem exists_abs_finiteStageCost_le (N : ℕ) [NeZero N] (hLip : LipschitzRegularity f c Kf Kc) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (μ : ↥(empiricalSimplex N 1 X))
      (Θ : ↥(empiricalSimplex N 1 (U × X))), |finiteStageCost N c μ Θ| ≤ Ck := by
  obtain ⟨Ck, hCk0, hCk⟩ := exists_abs_c_le hLip
  exact ⟨Ck, hCk0, fun μ Θ ↦ abs_finiteStageCost_le hCk μ Θ⟩

/-- Joint Lipschitz bound for `stageCost c` in `(μ, Θ)` under `LipschitzRegularity`:
$|k(\mu, \Theta) - k(\mu', \Theta')| \le K_c W_1(\mu, \mu') + 2 K_c W_1(\Theta, \Theta')$. -/
theorem abs_stageCost_sub_le (hLip : LipschitzRegularity f c Kf Kc)
    (μ μ' : TauCeti.WassersteinSpace 1 X) (Θ Θ' : TauCeti.WassersteinSpace 1 (U × X)) :
    |stageCost c μ Θ - stageCost c μ' Θ'| ≤ Kc * dist μ μ' + 2 * Kc * dist Θ Θ' := by
  have : BorelSpace (U × X) := inferInstance
  have : PolishSpace (U × X) := inferInstance
  have : StandardBorelSpace (U × X) := standardBorel_of_polish
  let mΘ : Measure (U × X) := ((Θ : ProbabilityMeasure (U × X)) : Measure (U × X))
  have : IsProbabilityMeasure mΘ := isProbabilityMeasure_of_coe _
  obtain ⟨Ck, _, hCk⟩ := exists_abs_c_le hLip
  have hc_int : ∀ ν, Integrable (fun z : U × X ↦ c z.2 z.1 ν) mΘ := fun ν ↦
    Integrable.of_bound
      (((continuous_c hLip).comp (continuous_snd.prodMk
        (continuous_fst.prodMk continuous_const))).measurable.aestronglyMeasurable)
      Ck (ae_of_all _ fun z ↦ hCk z.2 z.1 ν)
  have hμ_diff : |stageCost c μ Θ - stageCost c μ' Θ| ≤ Kc * dist μ μ' := by
    rw [stageCost_apply, stageCost_apply, ← integral_sub (hc_int μ) (hc_int μ')]
    calc |∫ z : U × X, (c z.2 z.1 μ - c z.2 z.1 μ') ∂mΘ|
        ≤ ∫ z : U × X, |c z.2 z.1 μ - c z.2 z.1 μ'| ∂mΘ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : U × X, Kc * dist μ μ' ∂mΘ :=
          integral_mono ((hc_int μ).sub (hc_int μ')).abs (integrable_const _) fun z ↦ by
            simpa [dist_self] using hLip.c_lipschitz z.2 z.2 z.1 z.1 μ μ'
      _ = Kc * dist μ μ' := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hΘ_diff : |stageCost c μ' Θ - stageCost c μ' Θ'| ≤ (2 * Kc) * dist Θ Θ' := by
    rw [stageCost_apply, stageCost_apply]
    refine abs_integral_sub_integral_le_of_lipschitz (mul_nonneg zero_le_two hLip.Kc_nonneg)
      (fun z₁ z₂ ↦ ?_) Θ Θ'
    calc |c z₁.2 z₁.1 μ' - c z₂.2 z₂.1 μ'|
        ≤ Kc * (dist z₁.2 z₂.2 + dist z₁.1 z₂.1 + dist μ' μ') :=
          hLip.c_lipschitz z₁.2 z₂.2 z₁.1 z₂.1 μ' μ'
      _ ≤ Kc * (dist z₁ z₂ + dist z₁ z₂ + 0) := by
          rw [dist_self]
          exact mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (le_max_right _ _) (le_max_left _ _)) le_rfl) hLip.Kc_nonneg
      _ = (2 * Kc) * dist z₁ z₂ := by ring
  calc |stageCost c μ Θ - stageCost c μ' Θ'|
      = |(stageCost c μ Θ - stageCost c μ' Θ) + (stageCost c μ' Θ - stageCost c μ' Θ')| := by
        ring_nf
    _ ≤ |stageCost c μ Θ - stageCost c μ' Θ| + |stageCost c μ' Θ - stageCost c μ' Θ'| :=
        abs_add_le _ _
    _ ≤ Kc * dist μ μ' + 2 * Kc * dist Θ Θ' := add_le_add hμ_diff hΘ_diff

/-- Continuity of `stageCost c` on `P₁(X) × P₁(U × X)` under `LipschitzRegularity`. -/
@[fun_prop]
theorem continuous_stageCost (hLip : LipschitzRegularity f c Kf Kc) :
    Continuous (fun p : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X) ↦
      stageCost c p.1 p.2) := by
  refine continuous_of_lip (L := 3 * Kc) (by linarith [hLip.Kc_nonneg]) fun p p' ↦ ?_
  calc |stageCost c p.1 p.2 - stageCost c p'.1 p'.2|
      ≤ Kc * dist p.1 p'.1 + 2 * Kc * dist p.2 p'.2 :=
        abs_stageCost_sub_le hLip p.1 p'.1 p.2 p'.2
    _ ≤ Kc * dist p p' + 2 * Kc * dist p p' :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hLip.Kc_nonneg)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [hLip.Kc_nonneg]))
    _ = 3 * Kc * dist p p' := by ring

/-- Borel measurability of `stageCost c` under `LipschitzRegularity`. -/
@[fun_prop]
theorem measurable_stageCost (hLip : LipschitzRegularity f c Kf Kc) :
    Measurable (fun p : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X) ↦
      stageCost c p.1 p.2) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : PolishSpace (TauCeti.WassersteinSpace 1 X) := polishSpace_wassersteinSpace_one
  have : PolishSpace (TauCeti.WassersteinSpace 1 (U × X)) := polishSpace_wassersteinSpace_one
  exact (continuous_stageCost hLip).measurable

/-- Continuity of `finiteStageCost N c` under `LipschitzRegularity`. -/
@[fun_prop]
theorem continuous_finiteStageCost (N : ℕ) [NeZero N] (hLip : LipschitzRegularity f c Kf Kc) :
    Continuous (fun p : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)) ↦
      finiteStageCost N c p.1 p.2) := by
  have h_eq : (fun p : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)) ↦
      finiteStageCost N c p.1 p.2) =
      (fun q : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X) ↦
        stageCost c q.1 q.2) ∘
      (fun p : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)) ↦
        (p.1.1, p.2.1)) := by
    funext p; rw [Function.comp_apply, finiteStageCost_apply]
  rw [h_eq]
  exact (continuous_stageCost hLip).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- Borel measurability of `finiteStageCost N c` under `LipschitzRegularity`. -/
@[fun_prop]
theorem measurable_finiteStageCost (N : ℕ) [NeZero N] (hLip : LipschitzRegularity f c Kf Kc) :
    Measurable (fun p : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)) ↦
      finiteStageCost N c p.1 p.2) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : PolishSpace (↥(empiricalSimplex N 1 X)) := polishSpace_empiricalSimplex_one N
  have : PolishSpace (↥(empiricalSimplex N 1 (U × X))) := polishSpace_empiricalSimplex_one N
  have : BorelSpace (↥(empiricalSimplex N 1 X)) := Subtype.borelSpace _
  have : BorelSpace (↥(empiricalSimplex N 1 (U × X))) := Subtype.borelSpace _
  exact (continuous_finiteStageCost N hLip).measurable

private theorem dist_empirical_vectorNextState_le {N : ℕ} [NeZero N]
    (hLip : LipschitzRegularity f c Kf Kc)
    (x x' : Fin N → X) (u u' : Fin N → U) (w : Fin N → W) (w₀ : W₀) :
    dist (empiricalMeasureToWassersteinSpace 1 (vectorNextState f x u w w₀))
        (empiricalMeasureToWassersteinSpace 1 (vectorNextState f x' u' w w₀)) ≤
      Kf * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (x' i) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, dist (u i) (u' i) +
        dist (empiricalMeasureToWassersteinSpace 1 x)
          (empiricalMeasureToWassersteinSpace 1 x')) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have hle : dist (empiricalMeasureToWassersteinSpace 1 (vectorNextState f x u w w₀))
      (empiricalMeasureToWassersteinSpace 1 (vectorNextState f x' u' w w₀)) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        dist (vectorNextState f x u w w₀ i) (vectorNextState f x' u' w w₀ i) := by
    rw [dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm]
    exact (ciInf_le (Finite.bddBelow_range _) (1 : Equiv.Perm (Fin N))).trans_eq rfl
  refine hle.trans ?_
  calc (N : ℝ)⁻¹ * ∑ i : Fin N,
          dist (vectorNextState f x u w w₀ i) (vectorNextState f x' u' w w₀ i)
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, Kf * (dist (x i) (x' i) + dist (u i) (u' i) +
          dist (empiricalMeasureToWassersteinSpace 1 x)
            (empiricalMeasureToWassersteinSpace 1 x')) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        simp only [vectorNextState_apply]
        exact hLip.f_lipschitz _ _ _ _ _ _ (w i) w₀
    _ = Kf * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (x' i) +
          (N : ℝ)⁻¹ * ∑ i : Fin N, dist (u i) (u' i) +
          dist (empiricalMeasureToWassersteinSpace 1 x)
            (empiricalMeasureToWassersteinSpace 1 x')) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
        field_simp [hN]

private theorem exists_optimal_empirical_nextState_le {N : ℕ} [NeZero N]
    (hLip : LipschitzRegularity f c Kf Kc) (Θ Θ' : ↥(empiricalSimplex N 1 (U × X))) :
    ∃ (x x' : Fin N → X) (u u' : Fin N → U),
      empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i)) = Θ.1 ∧
      empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u' i, x' i)) = Θ'.1 ∧
      ∀ nw : (Fin N → W) × W₀,
        dist (empSubtypeMap N (vectorNextState f x u nw.1 nw.2))
          (empSubtypeMap N (vectorNextState f x' u' nw.1 nw.2)) ≤
          3 * Kf * dist Θ.1 Θ'.1 := by
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  have : BorelSpace (U × X) := inferInstance
  have : PolishSpace (U × X) := inferInstance
  have : StandardBorelSpace (U × X) := standardBorel_of_polish
  obtain ⟨z, hz⟩ := mem_empiricalSimplex_iff.1 Θ.2
  obtain ⟨z', hz'⟩ := mem_empiricalSimplex_iff.1 Θ'.2
  let σ := optimalW1EmpiricalPerm z z'
  have hcost : (N : ℝ)⁻¹ * ∑ i : Fin N, dist (z i) (z' (σ i)) = dist Θ.1 Θ'.1 := by
    rw [← hz, ← hz']; exact optimalW1EmpiricalPerm_dist_eq z z'
  let x : Fin N → X := fun i ↦ (z i).2
  let x' : Fin N → X := fun i ↦ (z' (σ i)).2
  let u : Fin N → U := fun i ↦ (z i).1
  let u' : Fin N → U := fun i ↦ (z' (σ i)).1
  have hx' : empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u' i, x' i)) = Θ'.1 := by
    have hfun : (fun i ↦ (u' i, x' i)) = z' ∘ σ := funext fun _ ↦ rfl
    apply TauCeti.WassersteinSpace.ext
    rw [coe_empiricalMeasureToWassersteinSpace, hfun,
      TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ z',
      ← coe_empiricalMeasureToWassersteinSpace, hz']
  have hdx : (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (x' i) ≤ dist Θ.1 Θ'.1 := by
    rw [← hcost]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_right _ _) (by positivity)
  have hdu : (N : ℝ)⁻¹ * ∑ i : Fin N, dist (u i) (u' i) ≤ dist Θ.1 Θ'.1 := by
    rw [← hcost]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_left _ _) (by positivity)
  have h_emp : dist (empiricalMeasureToWassersteinSpace 1 x)
      (empiricalMeasureToWassersteinSpace 1 x') ≤ dist Θ.1 Θ'.1 := by
    rw [dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm]
    exact (ciInf_le (Finite.bddBelow_range _) (1 : Equiv.Perm (Fin N))).trans hdx
  refine ⟨x, x', u, u', hz, hx', fun nw ↦ ?_⟩
  refine (dist_empirical_vectorNextState_le hLip x x' u u' nw.1 nw.2).trans ?_
  calc Kf * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (x' i) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, dist (u i) (u' i) +
        dist (empiricalMeasureToWassersteinSpace 1 x)
          (empiricalMeasureToWassersteinSpace 1 x'))
      ≤ Kf * (3 * dist Θ.1 Θ'.1) := mul_le_mul_of_nonneg_left (by linarith) hLip.Kf_nonneg
    _ = 3 * Kf * dist Θ.1 Θ'.1 := by ring

variable [MeasurableSpace W] [MeasurableSpace W₀]

private theorem abs_integral_finiteTransitionKernel_sub_le_of_bound {N : ℕ} [NeZero N]
    (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {p p' : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X))}
    {x x' : Fin N → X} {u u' : Fin N → U}
    (hx : empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i)) = p.2.1)
    (hx' : empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u' i, x' i)) = p'.2.1)
    {φ : ↥(empiricalSimplex N 1 X) → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ nw : (Fin N → W) × W₀,
      |φ (empSubtypeMap N (vectorNextState f x u nw.1 nw.2)) -
        φ (empSubtypeMap N (vectorNextState f x' u' nw.1 nw.2))| ≤ C) :
    |∫ μ₁, φ μ₁ ∂finiteTransitionKernel Pw P0 f hf p -
        ∫ μ₁, φ μ₁ ∂finiteTransitionKernel Pw P0 f hf p'| ≤ C := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : BorelSpace (↥(empiricalSimplex N 1 X)) := Subtype.borelSpace _
  have : CompactSpace (↥(empiricalSimplex N 1 X)) := compactSpace_empiricalSimplex N
  rw [integral_finiteTransitionKernel_eq Pw P0 f hf p.1 p.2 hx hφ.measurable,
    integral_finiteTransitionKernel_eq Pw P0 f hf p'.1 p'.2 hx' hφ.measurable]
  exact abs_integral_sub_le_const
    ((measurable_empSubtypeMap N).comp (measurable_vectorNextState_noise hf x u))
    ((measurable_empSubtypeMap N).comp (measurable_vectorNextState_noise hf x' u')) hφ hC

private theorem dist_infMeasureFlow_le_of_coupling
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (hLip : LipschitzRegularity f c Kf Kc) (Pw : Measure W) [IsProbabilityMeasure Pw]
    {μ μ' : TauCeti.WassersteinSpace 1 X} {Θ Θ' : TauCeti.WassersteinSpace 1 (U × X)}
    {ζ : Measure ((U × X) × (U × X))}
    (hζ : TauCeti.IsCoupling ζ ((Θ : ProbabilityMeasure (U × X)) : Measure (U × X))
      ((Θ' : ProbabilityMeasure (U × X)) : Measure (U × X))) (w₀ : W₀) :
    dist (infMeasureFlow Pw f hf μ Θ w₀) (infMeasureFlow Pw f hf μ' Θ' w₀) ≤
      Kf * ((∫ p : (U × X) × (U × X), dist p.1.2 p.2.2 + dist p.1.1 p.2.1 ∂ζ) + dist μ μ') := by
  have : IsProbabilityMeasure ζ := hζ.isProbabilityMeasure
  let h : ((U × X) × (U × X)) × W → X × X := fun q ↦
    (f q.1.1.2 q.1.1.1 μ q.2 w₀, f q.1.2.2 q.1.2.1 μ' q.2 w₀)
  have hh_meas : Measurable h :=
    ((measurable_infFlowMap hf μ w₀).comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).prodMk
      ((measurable_infFlowMap hf μ' w₀).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hγ_coup : TauCeti.IsCoupling ((ζ.prod Pw).map h) (infMeasureFlowMeasure Pw f μ Θ w₀)
      (infMeasureFlowMeasure Pw f μ' Θ' w₀) := by
    have hmap_fst : (ζ.prod Pw).map (Prod.map Prod.fst id) =
        ((Θ : ProbabilityMeasure (U × X)) : Measure (U × X)).prod Pw := by
      rw [← Measure.map_prod_map ζ Pw measurable_fst measurable_id, Measure.map_id]
      exact congrArg (·.prod Pw) hζ.fst_eq
    have hmap_snd : (ζ.prod Pw).map (Prod.map Prod.snd id) =
        ((Θ' : ProbabilityMeasure (U × X)) : Measure (U × X)).prod Pw := by
      rw [← Measure.map_prod_map ζ Pw measurable_snd measurable_id, Measure.map_id]
      exact congrArg (·.prod Pw) hζ.snd_eq
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hh_meas]
      change (ζ.prod Pw).map ((fun q : (U × X) × W ↦ f q.1.2 q.1.1 μ q.2 w₀) ∘
          Prod.map Prod.fst id) = _
      rw [← Measure.map_map (measurable_infFlowMap hf μ w₀)
        (measurable_fst.prodMap measurable_id), hmap_fst, infMeasureFlowMeasure_def]
    · rw [Measure.snd, Measure.map_map measurable_snd hh_meas]
      change (ζ.prod Pw).map ((fun q : (U × X) × W ↦ f q.1.2 q.1.1 μ' q.2 w₀) ∘
          Prod.map Prod.snd id) = _
      rw [← Measure.map_map (measurable_infFlowMap hf μ' w₀)
        (measurable_snd.prodMap measurable_id), hmap_snd, infMeasureFlowMeasure_def]
  have hed : edist (infMeasureFlow Pw f hf μ Θ w₀) (infMeasureFlow Pw f hf μ' Θ' w₀) ≤
      ENNReal.ofReal (Kf * ((∫ p : (U × X) × (U × X), dist p.1.2 p.2.2 + dist p.1.1 p.2.1 ∂ζ) +
        dist μ μ')) := by
    rw [TauCeti.WassersteinSpace.edist_def, infMeasureFlow_def, infMeasureFlow_def]
    refine (TauCeti.wassersteinEDist_le hγ_coup 1).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    simp_rw [eNorm_eq_self]
    rw [lintegral_map measurable_edist hh_meas]
    have hint_ζ : Integrable
        (fun p : (U × X) × (U × X) ↦ dist p.1.2 p.2.2 + dist p.1.1 p.2.1) ζ := by
      have : PolishSpace (U × X) := inferInstance
      have : CompactSpace ((U × X) × (U × X)) := inferInstance
      exact integrable_comp_of_continuous_compact measurable_id
        (((continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd)).add
          ((continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd)))
    have h_bound : ∫⁻ q : ((U × X) × (U × X)) × W, edist (h q).1 (h q).2 ∂(ζ.prod Pw) ≤
        ∫⁻ q : ((U × X) × (U × X)) × W,
          ENNReal.ofReal (Kf * (dist q.1.1.2 q.1.2.2 + dist q.1.1.1 q.1.2.1 + dist μ μ'))
          ∂(ζ.prod Pw) := lintegral_mono fun q ↦ by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hLip.f_lipschitz _ _ _ _ _ _ q.2 w₀)
    refine h_bound.trans_eq ?_
    have hint_sum : Integrable (fun q : ((U × X) × (U × X)) × W ↦
        dist q.1.1.2 q.1.2.2 + dist q.1.1.1 q.1.2.1 + dist μ μ') (ζ.prod Pw) :=
      (hint_ζ.comp_fst Pw).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_sum.const_mul Kf)
      (ae_of_all _ fun _ ↦ mul_nonneg hLip.Kf_nonneg (by positivity))]
    congr 1
    rw [integral_const_mul, integral_prod _ hint_sum]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_add hint_ζ (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [dist_edist]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hLip.Kf_nonneg (add_nonneg (integral_nonneg fun _ ↦ by positivity) dist_nonneg))
    hed

/-- Uniform $W_1$-Lipschitz continuity of `infMeasureFlow` in $(\mu, \Theta)$ uniformly in $w^0$:
$W_1(F(\mu, \Theta, w^0), F(\mu', \Theta', w^0)) \le K_f (2 W_1(\Theta, \Theta') + W_1(\mu, \mu'))$.
-/
theorem dist_infMeasureFlow_le
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (hLip : LipschitzRegularity f c Kf Kc) (Pw : Measure W) [IsProbabilityMeasure Pw]
    (μ μ' : TauCeti.WassersteinSpace 1 X) (Θ Θ' : TauCeti.WassersteinSpace 1 (U × X)) (w₀ : W₀) :
    dist (infMeasureFlow Pw f hf μ Θ w₀) (infMeasureFlow Pw f hf μ' Θ' w₀) ≤
      Kf * (2 * dist Θ Θ' + dist μ μ') := by
  have : PolishSpace (U × X) := inferInstance
  have : BorelSpace (U × X) := inferInstance
  let mΘ : Measure (U × X) := ((Θ : ProbabilityMeasure (U × X)) : Measure (U × X))
  let mΘ' : Measure (U × X) := ((Θ' : ProbabilityMeasure (U × X)) : Measure (U × X))
  have : IsProbabilityMeasure mΘ := isProbabilityMeasure_of_coe _
  have : IsProbabilityMeasure mΘ' := isProbabilityMeasure_of_coe _
  obtain ⟨ζ, hζ_opt⟩ := TauCeti.exists_isOptimalCoupling_edist mΘ mΘ'
  have : IsProbabilityMeasure ζ := hζ_opt.toIsCoupling.isProbabilityMeasure
  have hlint_ζ : ∫⁻ p : (U × X) × (U × X), edist p.1 p.2 ∂ζ = edist Θ Θ' := by
    rw [hζ_opt.lintegral_eq, ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
      ← TauCeti.WassersteinSpace.edist_def]
  have hfin : edist Θ Θ' ≠ ∞ := by
    rw [TauCeti.WassersteinSpace.edist_def]
    exact TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist Θ Θ'
  have hint_dist : Integrable (fun p : (U × X) × (U × X) ↦ dist p.1 p.2) ζ := by
    refine ⟨measurable_dist.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal dist_nonneg, ← edist_dist]
    simpa [hlint_ζ] using hfin.lt_top
  have hboch : (∫ p : (U × X) × (U × X), dist p.1 p.2 ∂ζ) = dist Θ Θ' := by
    have hof : ENNReal.ofReal (∫ p : (U × X) × (U × X), dist p.1 p.2 ∂ζ) =
        ENNReal.ofReal (dist Θ Θ') := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_dist (ae_of_all _ fun _ ↦ dist_nonneg),
        lintegral_congr fun p ↦ (edist_dist _ _).symm, hlint_ζ, edist_dist]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ dist_nonneg) dist_nonneg).1 hof
  refine (dist_infMeasureFlow_le_of_coupling hf hLip Pw hζ_opt.toIsCoupling w₀).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hLip.Kf_nonneg
  have h2 : Integrable (fun p : (U × X) × (U × X) ↦ dist p.1.2 p.2.2 + dist p.1.1 p.2.1) ζ :=
    integrable_comp_of_continuous_compact measurable_id
      (((continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd)).add
        ((continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd)))
  calc ∫ p : (U × X) × (U × X), dist p.1.2 p.2.2 + dist p.1.1 p.2.1 ∂ζ
      ≤ ∫ p : (U × X) × (U × X), 2 * dist p.1 p.2 ∂ζ :=
        integral_mono h2 (hint_dist.const_mul 2) fun p ↦ by
          have h1 : dist p.1.2 p.2.2 ≤ dist p.1 p.2 := le_max_right _ _
          have h3 : dist p.1.1 p.2.1 ≤ dist p.1 p.2 := le_max_left _ _
          linarith
    _ = 2 * dist Θ Θ' := by rw [integral_const_mul, hboch]

omit [CompactSpace U] [BorelSpace U] in
private theorem abs_integral_infTransitionKernel_sub_le_of_bound
    (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {p p' : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X)}
    {φ : TauCeti.WassersteinSpace 1 X → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ w₀, |φ (infMeasureFlow Pw f hf p.1 p.2 w₀) -
      φ (infMeasureFlow Pw f hf p'.1 p'.2 w₀)| ≤ C) :
    |∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf p -
        ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf p'| ≤ C := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  rw [integral_infTransitionKernel_eq Pw P0 f hf p.1 p.2 hφ.measurable,
    integral_infTransitionKernel_eq Pw P0 f hf p'.1 p'.2 hφ.measurable]
  exact abs_integral_sub_le_const (measurable_infMeasureFlow_apply Pw hf p.1 p.2)
    (measurable_infMeasureFlow_apply Pw hf p'.1 p'.2) hφ hC

section KernelReg

variable (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))

/-- Lipschitz regularity of the finite-population Bellman integral
$p \mapsto \int \varphi(\mu_1)\,\eta^N(d\mu_1 \mid p)$ under `LipschitzRegularity`. -/
theorem abs_integral_finiteTransitionKernel_sub_le {N : ℕ} [NeZero N]
    (hLip : LipschitzRegularity f c Kf Kc)
    {φ : ↥(empiricalSimplex N 1 X) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ ν₁ ν₂, |φ ν₁ - φ ν₂| ≤ L * dist ν₁ ν₂)
    (p p' : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X))) :
    |∫ μ₁, φ μ₁ ∂finiteTransitionKernel Pw P0 f hf p -
        ∫ μ₁, φ μ₁ ∂finiteTransitionKernel Pw P0 f hf p'| ≤
      (L * (3 * Kf)) * dist p.2.1 p'.2.1 := by
  obtain ⟨x, x', u, u', hx, hx', hstep⟩ := exists_optimal_empirical_nextState_le hLip p.2 p'.2
  refine abs_integral_finiteTransitionKernel_sub_le_of_bound Pw P0 hf hx hx'
    (continuous_of_lip hL hφ) fun nw ↦ ?_
  calc |φ (empSubtypeMap N (vectorNextState f x u nw.1 nw.2)) -
          φ (empSubtypeMap N (vectorNextState f x' u' nw.1 nw.2))|
      ≤ L * dist (empSubtypeMap N (vectorNextState f x u nw.1 nw.2))
          (empSubtypeMap N (vectorNextState f x' u' nw.1 nw.2)) := hφ _ _
    _ ≤ L * (3 * Kf * dist p.2.1 p'.2.1) := mul_le_mul_of_nonneg_left (hstep nw) hL
    _ = (L * (3 * Kf)) * dist p.2.1 p'.2.1 := by ring

/-- **Feller continuity** of `finiteTransitionKernel` ($\eta^N$): for any continuous function
$\varphi : \mathcal{P}_N(X) \to \mathbb{R}$, $p \mapsto \int \varphi(\mu_1)\,
\eta^N(d\mu_1 \mid p)$ is continuous under `LipschitzRegularity`. -/
@[fun_prop]
theorem continuous_integral_finiteTransitionKernel {N : ℕ} [NeZero N]
    (hLip : LipschitzRegularity f c Kf Kc)
    {φ : ↥(empiricalSimplex N 1 X) → ℝ} (hφ : Continuous φ) :
    Continuous (fun p : ↥(empiricalSimplex N 1 X) × ↥(empiricalSimplex N 1 (U × X)) ↦
      ∫ μ₁, φ μ₁ ∂finiteTransitionKernel Pw P0 f hf p) := by
  have : CompactSpace (↥(empiricalSimplex N 1 X)) := compactSpace_empiricalSimplex N
  have huc := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hφ)
  rw [Metric.continuous_iff]
  intro p ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / 2) (by positivity)
  have hden : 0 < 3 * Kf + 1 := by linarith [hLip.Kf_nonneg]
  refine ⟨δ / (3 * Kf + 1), div_pos hδ hden, fun p' hp' ↦ ?_⟩
  obtain ⟨x', x, u', u, hx', hx, hstep⟩ := exists_optimal_empirical_nextState_le hLip p'.2 p.2
  refine (abs_integral_finiteTransitionKernel_sub_le_of_bound Pw P0 hf hx' hx hφ fun nw ↦
    (hδ_spec ((hstep nw).trans_lt ?_)).le).trans_lt (half_lt_self hε)
  have hdist_p : dist p'.2.1 p.2.1 < δ / (3 * Kf + 1) := lt_of_le_of_lt (le_max_right _ _) hp'
  calc 3 * Kf * dist p'.2.1 p.2.1
      ≤ (3 * Kf + 1) * dist p'.2.1 p.2.1 := by nlinarith [dist_nonneg (x := p'.2.1) (y := p.2.1)]
    _ < (3 * Kf + 1) * (δ / (3 * Kf + 1)) := mul_lt_mul_of_pos_left hdist_p hden
    _ = δ := by field_simp [hden.ne']

/-- Lipschitz regularity of the infinite-population Bellman integral
$p \mapsto \int \varphi(\mu_1)\,\eta^\infty(d\mu_1 \mid p)$ under `LipschitzRegularity`. -/
theorem abs_integral_infTransitionKernel_sub_le
    (hLip : LipschitzRegularity f c Kf Kc)
    {φ : TauCeti.WassersteinSpace 1 X → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ ν₁ ν₂, |φ ν₁ - φ ν₂| ≤ L * dist ν₁ ν₂)
    (p p' : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X)) :
    |∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf p -
        ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf p'| ≤
      L * Kf * (2 * dist p.2 p'.2 + dist p.1 p'.1) := by
  refine abs_integral_infTransitionKernel_sub_le_of_bound Pw P0 hf
    (continuous_of_lip hL hφ) fun w₀ ↦ ?_
  calc |φ (infMeasureFlow Pw f hf p.1 p.2 w₀) - φ (infMeasureFlow Pw f hf p'.1 p'.2 w₀)|
      ≤ L * dist (infMeasureFlow Pw f hf p.1 p.2 w₀) (infMeasureFlow Pw f hf p'.1 p'.2 w₀) :=
        hφ _ _
    _ ≤ L * (Kf * (2 * dist p.2 p'.2 + dist p.1 p'.1)) :=
        mul_le_mul_of_nonneg_left (dist_infMeasureFlow_le hf hLip Pw p.1 p'.1 p.2 p'.2 w₀) hL
    _ = L * Kf * (2 * dist p.2 p'.2 + dist p.1 p'.1) := by ring

/-- **Feller continuity** of `infTransitionKernel` ($\eta^\infty$): for any continuous function
$\varphi : \mathcal{P}_1(X) \to \mathbb{R}$, $p \mapsto \int \varphi(\mu_1)\,
\eta^\infty(d\mu_1 \mid p)$ is continuous under `LipschitzRegularity`. -/
@[fun_prop]
theorem continuous_integral_infTransitionKernel
    (hLip : LipschitzRegularity f c Kf Kc)
    {φ : TauCeti.WassersteinSpace 1 X → ℝ} (hφ : Continuous φ) :
    Continuous (fun p : TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X) ↦
      ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf p) := by
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have huc := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hφ)
  rw [Metric.continuous_iff]
  intro p ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / 2) (by positivity)
  have hden : 0 < 3 * Kf + 1 := by linarith [hLip.Kf_nonneg]
  refine ⟨δ / (3 * Kf + 1), div_pos hδ hden, fun p' hp' ↦ ?_⟩
  refine (abs_integral_infTransitionKernel_sub_le_of_bound Pw P0 hf hφ fun w₀ ↦
    (hδ_spec ((dist_infMeasureFlow_le hf hLip Pw p'.1 p.1 p'.2 p.2 w₀).trans_lt ?_)).le).trans_lt
    (half_lt_self hε)
  have hsum : 2 * dist p'.2 p.2 + dist p'.1 p.1 ≤ 3 * dist p' p := by
    have h1 : dist p'.1 p.1 ≤ dist p' p := le_max_left _ _
    have h2 : dist p'.2 p.2 ≤ dist p' p := le_max_right _ _
    linarith
  calc Kf * (2 * dist p'.2 p.2 + dist p'.1 p.1)
      ≤ 3 * Kf * dist p' p := by nlinarith [hLip.Kf_nonneg]
    _ ≤ (3 * Kf + 1) * dist p' p := by nlinarith [dist_nonneg (x := p') (y := p)]
    _ < (3 * Kf + 1) * (δ / (3 * Kf + 1)) := mul_lt_mul_of_pos_left hp' hden
    _ = δ := by field_simp [hden.ne']

/-- **Finite-population coupled one-step Lipschitz bound**: given $\Theta \in U_N(\mu)$ and
$\mu' \in \mathcal{P}_N(X)$, there exists $\Theta' \in U_N(\mu')$ satisfying the `2 * Kc`
stage-cost bound and the `L * (2 * Kf)` transition bound for every `L`-Lipschitz $\varphi$. -/
theorem finite_coupled_cost_and_transition_bound {N : ℕ} [NeZero N]
    (hLip : LipschitzRegularity f c Kf Kc)
    (μ μ' : ↥(empiricalSimplex N 1 X)) {Θ : ↥(empiricalSimplex N 1 (U × X))}
    (hΘ : Θ ∈ finiteAdmissibleActions N μ) :
    ∃ Θ' ∈ finiteAdmissibleActions N μ',
      |finiteStageCost N c μ Θ - finiteStageCost N c μ' Θ'| ≤ 2 * Kc * dist μ.1 μ'.1 ∧
      ∀ (φ : ↥(empiricalSimplex N 1 X) → ℝ) {L : ℝ}, 0 ≤ L →
        (∀ ν₁ ν₂, |φ ν₁ - φ ν₂| ≤ L * dist ν₁ ν₂) →
        |∫ μ₁, φ μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ, Θ) -
            ∫ μ₁, φ μ₁ ∂finiteTransitionKernel Pw P0 f hf (μ', Θ')| ≤
          (L * (2 * Kf)) * dist μ.1 μ'.1 := by
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  obtain ⟨x, x', u, hx, hx', hΘ_eq, hcost, hΘ'_mem, _⟩ :=
    exists_finiteAdmissible_dist_le μ μ' hΘ
  let Θ' : ↥(empiricalSimplex N 1 (U × X)) :=
    ⟨empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x' i)),
      empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩
  refine ⟨Θ', hΘ'_mem, ?_, ?_⟩
  · have hc1 : finiteStageCost N c μ Θ = (N : ℝ)⁻¹ * ∑ i : Fin N, c (x i) (u i) μ.1 := by
      have hsub : Θ = ⟨empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i)),
          empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩ := Subtype.ext hΘ_eq.symm
      rw [hsub, finiteStageCost_empiricalMeasure]
    have hc2 : finiteStageCost N c μ' Θ' = (N : ℝ)⁻¹ * ∑ i : Fin N, c (x' i) (u i) μ'.1 :=
      finiteStageCost_empiricalMeasure c μ' u x'
    rw [hc1, hc2, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, c (x i) (u i) μ.1 - ∑ i : Fin N, c (x' i) (u i) μ'.1|
        = (N : ℝ)⁻¹ * |∑ i : Fin N, (c (x i) (u i) μ.1 - c (x' i) (u i) μ'.1)| := by
          rw [Finset.sum_sub_distrib]
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |c (x i) (u i) μ.1 - c (x' i) (u i) μ'.1| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (Kc * (dist (x i) (x' i) + dist μ.1 μ'.1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            simpa [dist_self, add_zero] using hLip.c_lipschitz (x i) (x' i) (u i) (u i) μ.1 μ'.1)
            (by positivity)
      _ = Kc * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (x' i) + dist μ.1 μ'.1) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
          have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
          field_simp [hN]
      _ = 2 * Kc * dist μ.1 μ'.1 := by rw [hcost]; ring
  · intro φ L hL hφ
    refine abs_integral_finiteTransitionKernel_sub_le_of_bound Pw P0 hf hΘ_eq rfl
      (continuous_of_lip hL hφ) fun nw ↦ ?_
    have hstep : dist (empSubtypeMap N (vectorNextState f x u nw.1 nw.2))
        (empSubtypeMap N (vectorNextState f x' u nw.1 nw.2)) ≤ 2 * Kf * dist μ.1 μ'.1 := by
      refine (dist_empirical_vectorNextState_le hLip x x' u u nw.1 nw.2).trans ?_
      simp only [dist_self, Finset.sum_const_zero, mul_zero, add_zero, hx, hx', hcost]
      ring_nf; rfl
    calc |φ (empSubtypeMap N (vectorNextState f x u nw.1 nw.2)) -
            φ (empSubtypeMap N (vectorNextState f x' u nw.1 nw.2))|
        ≤ L * dist (empSubtypeMap N (vectorNextState f x u nw.1 nw.2))
            (empSubtypeMap N (vectorNextState f x' u nw.1 nw.2)) := hφ _ _
      _ ≤ L * (2 * Kf * dist μ.1 μ'.1) := mul_le_mul_of_nonneg_left hstep hL
      _ = (L * (2 * Kf)) * dist μ.1 μ'.1 := by ring

/-- **Infinite-population coupled one-step Lipschitz bound**: given $\Theta \in U(\mu)$ and
$\mu' \in \mathcal{P}_1(X)$, there exists $\Theta' \in U(\mu')$ satisfying the `2 * Kc`
stage-cost bound and the `L * (2 * Kf)` transition bound for every `L`-Lipschitz $\varphi$. -/
theorem inf_coupled_cost_and_transition_bound
    (hLip : LipschitzRegularity f c Kf Kc)
    (μ μ' : TauCeti.WassersteinSpace 1 X) {Θ : TauCeti.WassersteinSpace 1 (U × X)}
    (hΘ : Θ ∈ infAdmissibleActions μ) :
    ∃ Θ' ∈ infAdmissibleActions μ',
      |stageCost c μ Θ - stageCost c μ' Θ'| ≤ 2 * Kc * dist μ μ' ∧
      ∀ (φ : TauCeti.WassersteinSpace 1 X → ℝ) {L : ℝ}, 0 ≤ L →
        (∀ ν₁ ν₂, |φ ν₁ - φ ν₂| ≤ L * dist ν₁ ν₂) →
        |∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ) -
            ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (μ', Θ')| ≤
          (L * (2 * Kf)) * dist μ μ' := by
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  obtain ⟨Λ, Θ', hΛ_prob, hΛ_12, hΘ'_coe, -, hboch, hΘ'_mem, _⟩ :=
    exists_infAdmissible_coupling_lift μ μ' hΘ
  let f12 : U × X × X → U × X := fun p ↦ (p.1, p.2.1)
  let f13 : U × X × X → U × X := fun p ↦ (p.1, p.2.2)
  have hf12 : Measurable f12 := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hf13 : Measurable f13 := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hint_dist : Integrable (fun p : U × X × X ↦ dist p.2.1 p.2.2) Λ :=
    integrable_comp_of_continuous_compact measurable_id
      ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))
  refine ⟨Θ', hΘ'_mem, ?_, ?_⟩
  · have hcont_c : ∀ ν, Continuous (fun z : U × X ↦ c z.2 z.1 ν) := fun ν ↦
      (continuous_c hLip).comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
    have hc_int : ∀ ν (g : U × X × X → U × X), Measurable g →
        Integrable (fun p : U × X × X ↦ c (g p).2 (g p).1 ν) Λ := fun ν g hg ↦
      integrable_comp_of_continuous_compact hg (hcont_c ν)
    have hs1 : stageCost c μ Θ = ∫ p : U × X × X, c p.2.1 p.1 μ ∂Λ := by
      rw [stageCost_apply, ← hΛ_12, integral_map hf12.aemeasurable
        ((hcont_c μ).measurable.aestronglyMeasurable)]
    have hs2 : stageCost c μ' Θ' = ∫ p : U × X × X, c p.2.2 p.1 μ' ∂Λ := by
      rw [stageCost_apply, ← hΘ'_coe, integral_map hf13.aemeasurable
        ((hcont_c μ').measurable.aestronglyMeasurable)]
    have hint1 : Integrable (fun p : U × X × X ↦ c p.2.1 p.1 μ) Λ := hc_int μ f12 hf12
    have hint2 : Integrable (fun p : U × X × X ↦ c p.2.2 p.1 μ') Λ := hc_int μ' f13 hf13
    rw [hs1, hs2, ← integral_sub hint1 hint2]
    calc |∫ p : U × X × X, (c p.2.1 p.1 μ - c p.2.2 p.1 μ') ∂Λ|
        ≤ ∫ p : U × X × X, |c p.2.1 p.1 μ - c p.2.2 p.1 μ'| ∂Λ := abs_integral_le_integral_abs
      _ ≤ ∫ p : U × X × X, Kc * (dist p.2.1 p.2.2 + dist μ μ') ∂Λ :=
          integral_mono (hint1.sub hint2).abs ((hint_dist.add (integrable_const _)).const_mul Kc)
            fun p ↦ by simpa [dist_self, add_zero] using hLip.c_lipschitz p.2.1 p.2.2 p.1 p.1 μ μ'
      _ = Kc * ((∫ p : U × X × X, dist p.2.1 p.2.2 ∂Λ) + dist μ μ') := by
          rw [integral_const_mul, integral_add hint_dist (integrable_const _), integral_const,
            probReal_univ, smul_eq_mul, one_mul]
      _ = 2 * Kc * dist μ μ' := by rw [hboch]; ring
  · intro φ L hL hφ
    let ζ : Measure ((U × X) × (U × X)) := Λ.map (fun p ↦ (f12 p, f13 p))
    have hζ_meas : Measurable (fun p : U × X × X ↦ (f12 p, f13 p)) := hf12.prodMk hf13
    have hζ : TauCeti.IsCoupling ζ ((Θ : ProbabilityMeasure (U × X)) : Measure (U × X))
        ((Θ' : ProbabilityMeasure (U × X)) : Measure (U × X)) :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst hζ_meas]; exact hΛ_12,
       by rw [Measure.snd, Measure.map_map measurable_snd hζ_meas]; exact hΘ'_coe⟩
    have hdist_flow : ∀ w₀ : W₀,
        dist (infMeasureFlow Pw f hf μ Θ w₀) (infMeasureFlow Pw f hf μ' Θ' w₀) ≤
          2 * Kf * dist μ μ' := fun w₀ ↦ by
      have hcont_sum : Continuous
          (fun q : (U × X) × (U × X) ↦ dist q.1.2 q.2.2 + dist q.1.1 q.2.1) :=
        ((continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd)).add
          ((continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd))
      have h_int_eq : (∫ q : (U × X) × (U × X), dist q.1.2 q.2.2 + dist q.1.1 q.2.1 ∂ζ) =
          dist μ μ' := by
        dsimp only [ζ]
        rw [integral_map hζ_meas.aemeasurable hcont_sum.measurable.aestronglyMeasurable]
        have hcongr : (fun p : U × X × X ↦
            dist (f12 p).2 (f13 p).2 + dist (f12 p).1 (f13 p).1) =
            fun p : U × X × X ↦ dist p.2.1 p.2.2 := by
          funext p; simp [f12, f13, dist_self]
        rw [hcongr, hboch]
      refine (dist_infMeasureFlow_le_of_coupling hf hLip Pw hζ w₀).trans ?_
      rw [h_int_eq]; ring_nf; rfl
    refine abs_integral_infTransitionKernel_sub_le_of_bound Pw P0 hf
      (continuous_of_lip hL hφ) fun w₀ ↦ ?_
    calc |φ (infMeasureFlow Pw f hf μ Θ w₀) - φ (infMeasureFlow Pw f hf μ' Θ' w₀)|
        ≤ L * dist (infMeasureFlow Pw f hf μ Θ w₀) (infMeasureFlow Pw f hf μ' Θ' w₀) := hφ _ _
      _ ≤ L * (2 * Kf * dist μ μ') := mul_le_mul_of_nonneg_left (hdist_flow w₀) hL
      _ = (L * (2 * Kf)) * dist μ μ' := by ring

end KernelReg

end CompactReg

end Papers.arxiv_2309_11744
