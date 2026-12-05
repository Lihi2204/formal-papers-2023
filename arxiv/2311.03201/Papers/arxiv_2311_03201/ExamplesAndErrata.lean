module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhang, "Spatial Process Approximations:
   Assessing Their Necessity", arXiv:2311.03201 (v1), https://arxiv.org/abs/2311.03201. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03201.PseudoKriging
public import Papers.arxiv_2311_03201.VoronoiDecay

/-!
# Concrete Spatial Process Instances, Joint Non-Vacuity, and Erratum Counterexample

This module constructs an explicit, non-degenerate second-order centered spatial process on the
unit interval $D = [0, 1] \subset \mathbb{R}^1$ and uses it to establish:

1. **Joint intended-domain non-vacuity (`bridgeUnitProcess`, `midpointGrid1D`,
   `bridgeUnitProcess_voronoiRegularity`, `bridgeUnitProcess_sampleCovMatrix_posDef`)**:
   instantiates `CenteredSpatialProcess` with the rescaled Brownian-bridge covariance
   $K(x, y) = \min(t(x), t(y)) - t(x) t(y)$ where $t(x) = (1 + x_0)/3 \in [1/3, 2/3]$, proves
   that every sample covariance matrix $V_n$ on distinct sites is strictly positive definite, and
   verifies `VoronoiRegularity` for the uniform midpoint grid $s_{n,i} = (2i+1)/(2(n+1))$ with
   $\gamma = 2$, showing that all hypotheses of Theorem 1 (`eigenvalue_tail_decay_main`) and
   Corollary 1 (`condition_number_tendsto_atTop`) are jointly satisfied.
2. **Counterexample to strict inequality in Theorem 2
   (`theorem2_strict_inequality_counterexample`)**:
   on `bridgeUnitProcess` with $n = 2$ sampling sites $s_0 = 0, s_1 = 1$, $k = 1 \in [1, n)$, and
   the interior prediction location $s_{\mathrm{pred}} = 1/2 \in D \setminus \{s_0, s_1\}$, proves
   that $V_2$ is strictly positive definite, $\boldsymbol{\alpha}(1/2) = (1/2, 1/2)$ solves the
   exact Kriging equations, and
   $$E|Y(1/2) - \tilde{Y}(1/2)|^2 - E|Y(1/2) - \hat{Y}(1/2)|^2 = 0,$$
   directly refuting the strict inequality $0 < E|Y(s) - \tilde{Y}(s)|^2 - E|Y(s) - \hat{Y}(s)|^2$
   stated in Theorem 2 (`\label{Thm-Pseudo}`, `JRSSB.tex`, line 146).

## Main declarations

* `bridgeUnitProcess`: concrete `CenteredSpatialProcess` on $D = [0, 1]$ with continuous
  rescaled Brownian-bridge covariance $K(x, y) = \min(t(x), t(y)) - t(x) t(y)$.
* `bridgeUnitProcess_sampleCovMatrix_posDef`: strict positive definiteness of $V_n$ on distinct
  sampling locations.
* `midpointGrid1D`, `bridgeUnitProcess_voronoiRegularity`: quasi-uniform midpoint design
  satisfying `VoronoiRegularity`.
* `theorem2_strict_inequality_counterexample`: compiling counterexample showing equality
  $E|Y(s) - \tilde{Y}(s)|^2 - E|Y(s) - \hat{Y}(s)|^2 = 0$ at $s = 1/2 \in D \setminus \{s_0, s_1\}$.

## Source correspondence

* Formalized version: `arXiv:2311.03201v1` (`JRSSB.tex`).
* Section 2, Theorem 1 & Corollary 1 (`\label{main}`, `\label{eqn:cond-number}`):
  `bridgeUnitProcess`, `bridgeUnitProcess_voronoiRegularity`,
  `bridgeUnitProcess_sampleCovMatrix_posDef`.
* Section 3, Theorem 2 (`\label{Thm-Pseudo}`, line 146):
  `theorem2_strict_inequality_counterexample`.

-/

public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2311_03201

/-- Unit interval $[0, 1]$ embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def unitDomain1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}

private def coord0Homeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun x := x.ofLp 0
  invFun t := WithLp.toLp 2 fun _ : Fin 1 ↦ t
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, PiLp.sub_apply,
      Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  continuous_invFun := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun t₁ t₂ ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm, EuclideanSpace.norm_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _),
      Real.dist_eq]
    rfl

private lemma isCompact_unitDomain1D : IsCompact unitDomain1D := by
  have heq : unitDomain1D = coord0Homeomorph ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    rfl
  rw [heq]
  exact coord0Homeomorph.isCompact_preimage.mpr isCompact_Icc

private lemma volume_box1D (a b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc a b} = ENNReal.ofReal (b - a) := by
  let S : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc a b
  have hmp := PiLp.volume_preserving_ofLp (Fin 1)
  have hpre : (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' S =
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc a b} := by
    ext x
    change (∀ i ∈ Set.univ, x.ofLp i ∈ Set.Icc a b) ↔ x.ofLp 0 ∈ Set.Icc a b
    simp only [Set.mem_univ, forall_true_left]
    exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  have hmeas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
  dsimp only [S]
  rw [volume_pi_pi, Finset.univ_unique, Finset.prod_singleton, Real.volume_Icc]

private lemma volume_unitDomain1D : volume unitDomain1D = 1 := by
  simpa [unitDomain1D] using volume_box1D 0 1

/-- Lebesgue measure restricted to $[0, 1] \subset \mathbb{R}$ as a probability space. -/
noncomputable def unitIntervalProbMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureUnitInterval :
    IsProbabilityMeasure unitIntervalProbMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalProbMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private noncomputable def shiftCoord (x : unitDomain1D) : ℝ :=
  (1 + x.1.ofLp 0) / 3

private lemma shiftCoord_mem_Icc (x : unitDomain1D) :
    shiftCoord x ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  have hx0 : 0 ≤ x.1.ofLp 0 := x.2.1
  have hx1 : x.1.ofLp 0 ≤ 1 := x.2.2
  dsimp only [shiftCoord]
  constructor <;> linarith

private lemma shiftCoord_lipschitz (x y : unitDomain1D) :
    |shiftCoord x - shiftCoord y| ≤ dist x y / 3 := by
  have h0 : |x.1.ofLp 0 - y.1.ofLp 0| ≤ dist x y := by
    have h1 := PiLp.norm_apply_le (x.1 - y.1) 0
    simpa only [Subtype.dist_eq, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using h1
  dsimp only [shiftCoord]
  have heq : (1 + x.1.ofLp 0) / 3 - (1 + y.1.ofLp 0) / 3 =
      (x.1.ofLp 0 - y.1.ofLp 0) / 3 := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact div_le_div_of_nonneg_right h0 (by norm_num)

private noncomputable def rawBridgeField (x : unitDomain1D) (ω : ℝ) : ℝ :=
  (Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω - shiftCoord x

private lemma memLp_rawBridgeField (x : unitDomain1D) :
    MemLp (rawBridgeField x) 2 unitIntervalProbMeasure := by
  have hmeas : AEStronglyMeasurable (rawBridgeField x) unitIntervalProbMeasure :=
    ((measurable_const.indicator measurableSet_Iic).sub measurable_const).aestronglyMeasurable
  refine MemLp.of_bound hmeas 2 (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [rawBridgeField]
  have ht := shiftCoord_mem_Icc x
  by_cases hω : ω ≤ shiftCoord x
  · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · rw [Set.indicator_of_notMem hω, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]

private lemma integral_rawBridgeField (x : unitDomain1D) :
    ∫ ω : ℝ, rawBridgeField x ω ∂unitIntervalProbMeasure = 0 := by
  have ht := shiftCoord_mem_Icc x
  have h1 : Integrable (fun ω : ℝ ↦ (Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω)
      unitIntervalProbMeasure :=
    (integrableOn_const (by rw [Real.volume_Icc]; norm_num)).indicator measurableSet_Iic
  have h2 : Integrable (fun _ : ℝ ↦ shiftCoord x) unitIntervalProbMeasure :=
    integrable_const _
  change ∫ ω : ℝ, ((Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω - shiftCoord x)
    ∂unitIntervalProbMeasure = 0
  rw [integral_sub h1 h2, integral_indicator measurableSet_Iic, setIntegral_const,
    integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul]
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic (shiftCoord x) = Set.Icc (0 : ℝ) (shiftCoord x) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun ⟨⟨h0, _⟩, hle⟩ ↦ ⟨h0, hle⟩, fun ⟨h0, hle⟩ ↦ ⟨⟨h0, by linarith [ht.2]⟩, hle⟩⟩
  rw [unitIntervalProbMeasure, Measure.real, Measure.restrict_apply measurableSet_Iic,
    Set.inter_comm, hinter, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [ht.1])]
  ring

private lemma integral_mul_rawBridgeField (x y : unitDomain1D) :
    ∫ ω : ℝ, rawBridgeField x ω * rawBridgeField y ω ∂unitIntervalProbMeasure =
      min (shiftCoord x) (shiftCoord y) - shiftCoord x * shiftCoord y := by
  have htx := shiftCoord_mem_Icc x
  have hty := shiftCoord_mem_Icc y
  have hprod_ind : ∀ ω : ℝ,
      (Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω *
        (Set.Iic (shiftCoord y)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω =
      (Set.Iic (min (shiftCoord x) (shiftCoord y))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases h1 : ω ≤ shiftCoord x <;> by_cases h2 : ω ≤ shiftCoord y
    · have hm : ω ≤ min (shiftCoord x) (shiftCoord y) := le_min h1 h2
      simp [Set.indicator_of_mem, h1, h2, hm]
    · have hm : ¬ ω ≤ min (shiftCoord x) (shiftCoord y) := fun h ↦ h2 (h.trans (min_le_right _ _))
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, hm]
    · have hm : ¬ ω ≤ min (shiftCoord x) (shiftCoord y) := fun h ↦ h1 (h.trans (min_le_left _ _))
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, hm]
    · have hm : ¬ ω ≤ min (shiftCoord x) (shiftCoord y) := fun h ↦ h1 (h.trans (min_le_left _ _))
      simp [Set.indicator_of_notMem, h1, h2, hm]
  have hexp : (fun ω : ℝ ↦ rawBridgeField x ω * rawBridgeField y ω) =
      fun ω : ℝ ↦
        ((Set.Iic (min (shiftCoord x) (shiftCoord y))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω -
          shiftCoord y * (Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω) -
        (shiftCoord x * (Set.Iic (shiftCoord y)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω -
          shiftCoord x * shiftCoord y) := by
    ext ω
    dsimp only [rawBridgeField]
    have hmul : ((Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω - shiftCoord x) *
        ((Set.Iic (shiftCoord y)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω - shiftCoord y) =
        (Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω *
          (Set.Iic (shiftCoord y)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω -
        shiftCoord y * (Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω -
        shiftCoord x * (Set.Iic (shiftCoord y)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω +
        shiftCoord x * shiftCoord y := by ring
    rw [hmul, hprod_ind]
    ring
  have hint_ind (c : ℝ) :
      Integrable (fun ω : ℝ ↦ (Set.Iic c).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω)
        unitIntervalProbMeasure :=
    (integrableOn_const (by rw [Real.volume_Icc]; norm_num)).indicator measurableSet_Iic
  have hval_ind (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
      ∫ ω : ℝ, (Set.Iic c).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω ∂unitIntervalProbMeasure = c := by
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
    have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic c = Set.Icc (0 : ℝ) c := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h0, _⟩, hle⟩ ↦ ⟨h0, hle⟩, fun ⟨h0, hle⟩ ↦ ⟨⟨h0, by linarith⟩, hle⟩⟩
    rw [unitIntervalProbMeasure, Measure.real, Measure.restrict_apply measurableSet_Iic,
      Set.inter_comm, hinter, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hsub1 : ∫ ω : ℝ,
      (((Set.Iic (min (shiftCoord x) (shiftCoord y))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω -
          shiftCoord y * (Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω) -
        (shiftCoord x * (Set.Iic (shiftCoord y)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω -
          shiftCoord x * shiftCoord y)) ∂unitIntervalProbMeasure =
      (∫ ω : ℝ,
        ((Set.Iic (min (shiftCoord x) (shiftCoord y))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω -
          shiftCoord y * (Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω)
        ∂unitIntervalProbMeasure) -
      (∫ ω : ℝ,
        (shiftCoord x * (Set.Iic (shiftCoord y)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω -
          shiftCoord x * shiftCoord y) ∂unitIntervalProbMeasure) :=
    integral_sub ((hint_ind _).sub ((hint_ind _).const_mul _))
      (((hint_ind _).const_mul _).sub (integrable_const _))
  have hsub2 : ∫ ω : ℝ,
      ((Set.Iic (min (shiftCoord x) (shiftCoord y))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω -
        shiftCoord y * (Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω)
      ∂unitIntervalProbMeasure =
      (∫ ω : ℝ, (Set.Iic (min (shiftCoord x) (shiftCoord y))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω
        ∂unitIntervalProbMeasure) -
      (∫ ω : ℝ, shiftCoord y * (Set.Iic (shiftCoord x)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω
        ∂unitIntervalProbMeasure) :=
    integral_sub (hint_ind _) ((hint_ind _).const_mul _)
  have hsub3 : ∫ ω : ℝ,
      (shiftCoord x * (Set.Iic (shiftCoord y)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω -
        shiftCoord x * shiftCoord y) ∂unitIntervalProbMeasure =
      (∫ ω : ℝ, shiftCoord x * (Set.Iic (shiftCoord y)).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω
        ∂unitIntervalProbMeasure) -
      (∫ _ : ℝ, shiftCoord x * shiftCoord y ∂unitIntervalProbMeasure) :=
    integral_sub ((hint_ind _).const_mul _) (integrable_const _)
  rw [hexp, hsub1, hsub2, hsub3,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    hval_ind (min (shiftCoord x) (shiftCoord y))
      (le_min (by linarith [htx.1]) (by linarith [hty.1]))
      (min_le_of_left_le (by linarith [htx.2])),
    hval_ind (shiftCoord x) (by linarith [htx.1]) (by linarith [htx.2]),
    hval_ind (shiftCoord y) (by linarith [hty.1]) (by linarith [hty.2])]
  ring

/-- Concrete second-order centered spatial process on $D = [0, 1]$ with continuous rescaled
Brownian-bridge covariance $K(x, y) = \min(t(x), t(y)) - t(x)t(y)$, $t(x) = (1 + x_0)/3$. -/
noncomputable def bridgeUnitProcess : CenteredSpatialProcess 1 ℝ unitIntervalProbMeasure where
  domain := unitDomain1D
  isCompact_domain := isCompact_unitDomain1D
  volume_real_domain_pos := by
    simp [Measure.real, volume_unitDomain1D]
  field x := by
    classical
    exact if hx : x ∈ unitDomain1D then
      (memLp_rawBridgeField ⟨x, hx⟩).toLp (rawBridgeField ⟨x, hx⟩)
    else 0
  mean_zero x hx := by
    simp only [hx, ↓reduceDIte]
    rw [integral_congr_ae (memLp_rawBridgeField ⟨x, hx⟩).coeFn_toLp,
      integral_rawBridgeField ⟨x, hx⟩]
  covKernel :=
    ⟨fun p : unitDomain1D × unitDomain1D ↦
        min (shiftCoord p.1) (shiftCoord p.2) - shiftCoord p.1 * shiftCoord p.2,
      by
        have hcont_t : Continuous shiftCoord := by
          have h0 : Continuous fun x : unitDomain1D ↦ x.1.ofLp 0 :=
            coord0Homeomorph.continuous.comp continuous_subtype_val
          exact (continuous_const.add h0).div_const 3
        exact ((hcont_t.comp continuous_fst).min (hcont_t.comp continuous_snd)).sub
          ((hcont_t.comp continuous_fst).mul (hcont_t.comp continuous_snd))⟩
  inner_field_eq x y := by
    have hx := x.2
    have hy := y.2
    dsimp only [ContinuousMap.coe_mk]
    simp only [hx, hy, ↓reduceDIte]
    rw [L2.inner_def]
    have hae : ∀ᵐ ω ∂unitIntervalProbMeasure,
        ⟪((memLp_rawBridgeField x).toLp (rawBridgeField x)) ω,
          ((memLp_rawBridgeField y).toLp (rawBridgeField y)) ω⟫_ℝ =
        rawBridgeField x ω * rawBridgeField y ω := by
      filter_upwards [(memLp_rawBridgeField x).coeFn_toLp,
        (memLp_rawBridgeField y).coeFn_toLp] with ω hx' hy'
      rw [hx', hy', RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae, integral_mul_rawBridgeField]
  diag_pos x := by
    dsimp only [ContinuousMap.coe_mk]
    rw [min_self]
    have ht := shiftCoord_mem_Icc x
    nlinarith [ht.1, ht.2]

private lemma bridgeUnitProcess_field_apply (x : bridgeUnitProcess.domain) :
    bridgeUnitProcess.field x = (memLp_rawBridgeField x).toLp (rawBridgeField x) := by
  have hx : (x : EuclideanSpace ℝ (Fin 1)) ∈ unitDomain1D := x.2
  change (by classical exact if hx' : (x : EuclideanSpace ℝ (Fin 1)) ∈ unitDomain1D then
    (memLp_rawBridgeField ⟨x, hx'⟩).toLp (rawBridgeField ⟨x, hx'⟩) else 0) = _
  split_ifs
  rfl

private lemma bridgeUnitProcess_covKernel_apply (x y : bridgeUnitProcess.domain) :
    bridgeUnitProcess.covKernel (x, y) =
      min (shiftCoord x) (shiftCoord y) - shiftCoord x * shiftCoord y := rfl

/-- Every finite sample covariance matrix $V_n$ of `bridgeUnitProcess` on distinct locations is
strictly positive definite. -/
theorem bridgeUnitProcess_sampleCovMatrix_posDef {n : ℕ} {s : Fin n → bridgeUnitProcess.domain}
    (hinj : Function.Injective s) :
    (bridgeUnitProcess.sampleCovMatrix s).PosDef := by
  classical
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨bridgeUnitProcess.isHermitian_sampleCovMatrix s, fun v hv ↦ ?_⟩
  have hquad : star v ⬝ᵥ (bridgeUnitProcess.sampleCovMatrix s *ᵥ v) =
      ‖∑ i : Fin n, v i • bridgeUnitProcess.field (s i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [star_trivial, dotProduct, Matrix.mulVec,
      CenteredSpatialProcess.sampleCovMatrix_apply, inner_sum, inner_smul_left,
      inner_smul_right, conj_trivial, bridgeUnitProcess.inner_field_eq,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  have hnorm_nn : 0 ≤ ‖∑ i : Fin n, v i • bridgeUnitProcess.field (s i)‖ := norm_nonneg _
  by_contra hle
  push Not at hle
  have hnorm0 : ‖∑ i : Fin n, v i • bridgeUnitProcess.field (s i)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  rw [norm_eq_zero] at hnorm0
  have hae : ∀ᵐ ω ∂unitIntervalProbMeasure,
      ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0 := by
    have h0_ae : ((∑ i : Fin n, v i • bridgeUnitProcess.field (s i) :
        Lp ℝ 2 unitIntervalProbMeasure) : ℝ → ℝ) =ᵐ[unitIntervalProbMeasure] 0 :=
      hnorm0 ▸ Lp.coeFn_zero ℝ 2 unitIntervalProbMeasure
    have hlin : ((∑ i : Fin n, v i • bridgeUnitProcess.field (s i) :
        Lp ℝ 2 unitIntervalProbMeasure) : ℝ → ℝ) =ᵐ[unitIntervalProbMeasure]
        fun ω ↦ ∑ i : Fin n, v i * rawBridgeField (s i) ω := by
      have hsum_fn : ∀ (S : Finset (Fin n)),
          ((∑ i ∈ S, v i • bridgeUnitProcess.field (s i) :
            Lp ℝ 2 unitIntervalProbMeasure) : ℝ → ℝ) =ᵐ[unitIntervalProbMeasure]
          fun ω ↦ ∑ i ∈ S, v i * rawBridgeField (s i) ω := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalProbMeasure] with ω hω
          simp
        | @insert a S' ha ih =>
          simp only [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (v a • bridgeUnitProcess.field (s a))
              (∑ i ∈ S', v i • bridgeUnitProcess.field (s i)),
            Lp.coeFn_smul (v a) (bridgeUnitProcess.field (s a)),
            (memLp_rawBridgeField (s a)).coeFn_toLp, ih] with ω hadd hsmul hraw hih
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
            bridgeUnitProcess_field_apply, hraw, hih]
      exact hsum_fn Finset.univ
    filter_upwards [h0_ae, hlin] with ω h0 h1
    rw [← h1, h0, Pi.zero_apply]
  let f : Fin n → ℝ := fun i ↦ shiftCoord (s i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f, shiftCoord] at hij
    have hcoord : (s i).1.ofLp 0 = (s j).1.ofLp 0 := by linarith
    refine hinj (Subtype.ext (PiLp.ext fun k ↦ ?_))
    fin_cases k
    exact hcoord
  let σ : Fin n ≃ Fin n := Tuple.sort f
  have hσ_strict : StrictMono (f ∘ σ) := (Tuple.monotone_sort f).strictMono_of_injective
    (hf_inj.comp σ.injective)
  have hv_zero : ∀ r : Fin n, v (σ r) = 0 := by
    intro r
    let a : ℝ := if hr : r.1 = 0 then 0 else f (σ ⟨r.1 - 1, by omega⟩)
    let b : ℝ := f (σ r)
    let c : ℝ := if hr : r.1 + 1 = n then 1 else f (σ ⟨r.1 + 1, by omega⟩)
    have ha_lt_b : a < b := by
      dsimp only [a, b]
      split_ifs with hr
      · linarith [(shiftCoord_mem_Icc (s (σ r))).1]
      · exact hσ_strict (Fin.mk_lt_mk.mpr (by omega))
    have hb_lt_c : b < c := by
      dsimp only [b, c]
      split_ifs with hr
      · linarith [(shiftCoord_mem_Icc (s (σ r))).2]
      · exact hσ_strict (Fin.mk_lt_mk.mpr (by omega))
    have ha_ge0 : 0 ≤ a := by
      dsimp only [a]
      split_ifs with hr
      · exact le_rfl
      · linarith [(shiftCoord_mem_Icc (s (σ ⟨r.1 - 1, by omega⟩))).1]
    have hc_le1 : c ≤ 1 := by
      dsimp only [c]
      split_ifs with hr
      · exact le_rfl
      · linarith [(shiftCoord_mem_Icc (s (σ ⟨r.1 + 1, by omega⟩))).2]
    have hex_left : ∃ ω₁ ∈ Set.Ioo a b, ∑ i : Fin n, v i * rawBridgeField (s i) ω₁ = 0 := by
      have hpos : 0 < volume (Set.Ioo a b) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt_b)
      have hsub : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 := fun ω hω ↦
        ⟨ha_ge0.trans hω.1.le, hω.2.le.trans (hb_lt_c.le.trans hc_le1)⟩
      have hnull_compl : volume ({ω | ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0}ᶜ ∩
          Set.Ioo a b) = 0 := by
        have hae' : ∀ᵐ ω ∂volume.restrict (Set.Icc (0 : ℝ) 1),
            ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0 := hae
        rw [ae_restrict_iff' measurableSet_Icc] at hae'
        have hsub' : {ω | ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0}ᶜ ∩ Set.Ioo a b ⊆
            {ω | ¬ (ω ∈ Set.Icc (0 : ℝ) 1 → ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0)} :=
          fun ω ⟨h1, h2⟩ himp ↦ h1 (himp (hsub h2))
        exact measure_mono_null hsub' hae'
      have hnonempty :
          (Set.Ioo a b ∩ {ω | ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have heq : Set.Ioo a b = {ω | ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0}ᶜ ∩
            Set.Ioo a b := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
          constructor
          · intro hω
            refine ⟨fun h0 ↦ ?_, hω⟩
            have hmem : ω ∈ Set.Ioo a b ∩ {ω | ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0} := by
              rw [Set.mem_inter_iff, Set.mem_ofPred_eq]
              exact ⟨hω, h0⟩
            rw [hempty] at hmem
            exact hmem
          · exact fun h ↦ h.2
        rw [heq, hnull_compl] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨ω₁, hω₁, h0⟩ := hnonempty
      exact ⟨ω₁, hω₁, h0⟩
    have hex_right : ∃ ω₂ ∈ Set.Ioo b c, ∑ i : Fin n, v i * rawBridgeField (s i) ω₂ = 0 := by
      have hpos : 0 < volume (Set.Ioo b c) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hb_lt_c)
      have hsub : Set.Ioo b c ⊆ Set.Icc (0 : ℝ) 1 := fun ω hω ↦
        ⟨ha_ge0.trans (ha_lt_b.le.trans hω.1.le), hω.2.le.trans hc_le1⟩
      have hnull_compl : volume ({ω | ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0}ᶜ ∩
          Set.Ioo b c) = 0 := by
        have hae' : ∀ᵐ ω ∂volume.restrict (Set.Icc (0 : ℝ) 1),
            ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0 := hae
        rw [ae_restrict_iff' measurableSet_Icc] at hae'
        have hsub' : {ω | ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0}ᶜ ∩ Set.Ioo b c ⊆
            {ω | ¬ (ω ∈ Set.Icc (0 : ℝ) 1 → ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0)} :=
          fun ω ⟨h1, h2⟩ himp ↦ h1 (himp (hsub h2))
        exact measure_mono_null hsub' hae'
      have hnonempty :
          (Set.Ioo b c ∩ {ω | ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have heq : Set.Ioo b c = {ω | ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0}ᶜ ∩
            Set.Ioo b c := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
          constructor
          · intro hω
            refine ⟨fun h0 ↦ ?_, hω⟩
            have hmem : ω ∈ Set.Ioo b c ∩ {ω | ∑ i : Fin n, v i * rawBridgeField (s i) ω = 0} := by
              rw [Set.mem_inter_iff, Set.mem_ofPred_eq]
              exact ⟨hω, h0⟩
            rw [hempty] at hmem
            exact hmem
          · exact fun h ↦ h.2
        rw [heq, hnull_compl] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨ω₂, hω₂, h0⟩ := hnonempty
      exact ⟨ω₂, hω₂, h0⟩
    obtain ⟨ω₁, hω₁, hsum1⟩ := hex_left
    obtain ⟨ω₂, hω₂, hsum2⟩ := hex_right
    rw [← σ.sum_comp] at hsum1 hsum2
    have hdiff : ∑ u : Fin n, v (σ u) * (rawBridgeField (s (σ u)) ω₁ -
        rawBridgeField (s (σ u)) ω₂) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hsum1, hsum2, sub_zero]
    rw [Finset.sum_eq_single r] at hdiff
    · have h1_mem : ω₁ ≤ f (σ r) := hω₁.2.le
      have h2_not : ¬ ω₂ ≤ f (σ r) := not_le.mpr hω₂.1
      have hraw_diff : rawBridgeField (s (σ r)) ω₁ - rawBridgeField (s (σ r)) ω₂ = 1 := by
        dsimp only [rawBridgeField]
        change (Set.Iic (f (σ r))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω₁ - f (σ r) -
          ((Set.Iic (f (σ r))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω₂ - f (σ r)) = 1
        rw [Set.indicator_of_mem h1_mem, Set.indicator_of_notMem h2_not]
        ring
      rw [hraw_diff, mul_one] at hdiff
      exact hdiff
    · intro u _ hur
      have hne : u.1 ≠ r.1 := fun h ↦ hur (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle_a : f (σ u) ≤ a := by
          dsimp only [a]
          split_ifs with hr0
          · omega
          · refine (Tuple.monotone_sort f) ?_
            simp only [Fin.le_def]
            omega
        have h1_not : ¬ ω₁ ≤ f (σ u) := not_le.mpr (lt_of_le_of_lt hle_a hω₁.1)
        have h2_not : ¬ ω₂ ≤ f (σ u) := not_le.mpr (lt_of_le_of_lt (hle_a.trans ha_lt_b.le) hω₂.1)
        have hraw_eq : rawBridgeField (s (σ u)) ω₁ = rawBridgeField (s (σ u)) ω₂ := by
          dsimp only [rawBridgeField]
          change (Set.Iic (f (σ u))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω₁ - f (σ u) =
            (Set.Iic (f (σ u))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω₂ - f (σ u)
          rw [Set.indicator_of_notMem h1_not, Set.indicator_of_notMem h2_not]
        rw [hraw_eq, sub_self, mul_zero]
      · have hge_c : c ≤ f (σ u) := by
          dsimp only [c]
          split_ifs with hrn
          · omega
          · refine (Tuple.monotone_sort f) ?_
            simp only [Fin.le_def]
            omega
        have h1_mem : ω₁ ≤ f (σ u) := hω₁.2.le.trans (hb_lt_c.le.trans hge_c)
        have h2_mem : ω₂ ≤ f (σ u) := hω₂.2.le.trans hge_c
        have hraw_eq : rawBridgeField (s (σ u)) ω₁ = rawBridgeField (s (σ u)) ω₂ := by
          dsimp only [rawBridgeField]
          change (Set.Iic (f (σ u))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω₁ - f (σ u) =
            (Set.Iic (f (σ u))).indicator (fun _ : ℝ ↦ (1 : ℝ)) ω₂ - f (σ u)
          rw [Set.indicator_of_mem h1_mem, Set.indicator_of_mem h2_mem]
        rw [hraw_eq, sub_self, mul_zero]
    · intro hr_not
      exact (hr_not (Finset.mem_univ r)).elim
  apply hv
  ext i
  simpa using hv_zero (σ.symm i)

/-- Uniform midpoint design $s_{n,i} = (2i+1)/(2(n+1))$ in $D = [0, 1]$. -/
noncomputable def midpointGrid1D (n : ℕ) (i : Fin (n + 1)) : bridgeUnitProcess.domain :=
  ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ (2 * (i.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ)), by
    change (2 * (i.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1
    rw [Set.mem_Icc]
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    have hi : (i.1 : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast i.2
    linarith⟩

private lemma voronoiCell_midpointGrid1D (n : ℕ) (i : Fin (n + 1)) :
    bridgeUnitProcess.voronoiCell (midpointGrid1D n) i =
      {x : bridgeUnitProcess.domain |
        (i.1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ x.1.ofLp 0 ∧
          x.1.ofLp 0 ≤ ((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)} := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hi_lt : i.1 < n + 1 := i.2
  have hdist (x : bridgeUnitProcess.domain) (j : Fin (n + 1)) :
      dist x (midpointGrid1D n j) =
        |x.1.ofLp 0 - (2 * (j.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))| := by
    rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _), PiLp.sub_apply]
    rfl
  ext x
  simp only [CenteredSpatialProcess.mem_voronoiCell, Set.mem_ofPred_eq, hdist]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · by_cases hi0 : i.1 = 0
      · rw [hi0, Nat.cast_zero, zero_div]
        exact x.2.1
      · have hlt_sub : i.1 - 1 < n + 1 := by omega
        have hle := hall ⟨i.1 - 1, hlt_sub⟩
        have hip : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
          simp [Nat.cast_sub (m := 1) (n := i.1) (by omega)]
        rw [hip] at hle
        have hsq_le : (x.1.ofLp 0 - (2 * (i.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 ≤
            (x.1.ofLp 0 - (2 * ((i.1 : ℝ) - 1) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
          sq_le_sq.mpr hle
        have hdiff_sq :
            (x.1.ofLp 0 - (2 * ((i.1 : ℝ) - 1) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 -
              (x.1.ofLp 0 - (2 * (i.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 =
              (2 / ((n + 1 : ℕ) : ℝ)) * (x.1.ofLp 0 - (i.1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          field_simp
          ring
        have hpos_f : 0 < 2 / ((n + 1 : ℕ) : ℝ) := by positivity
        nlinarith
    · by_cases hin : i.1 = n
      · have h1 : ((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 := by
          rw [hin, div_self hn.ne']
        rw [h1]
        exact x.2.2
      · have hle := hall ⟨i.1 + 1, by omega⟩
        have hip : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by simp [Nat.cast_add]
        rw [hip] at hle ⊢
        have hsq_le : (x.1.ofLp 0 - (2 * (i.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 ≤
            (x.1.ofLp 0 - (2 * ((i.1 : ℝ) + 1) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
          sq_le_sq.mpr hle
        have hdiff_sq :
            (x.1.ofLp 0 - (2 * ((i.1 : ℝ) + 1) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 -
              (x.1.ofLp 0 - (2 * (i.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 =
              (2 / ((n + 1 : ℕ) : ℝ)) *
                (((i.1 : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) - x.1.ofLp 0) := by
          field_simp
          ring
        have hpos_f : 0 < 2 / ((n + 1 : ℕ) : ℝ) := by positivity
        nlinarith
  · rintro ⟨hlow, hhigh⟩ j
    have hlow' : (i.1 : ℝ) ≤ x.1.ofLp 0 * ((n + 1 : ℕ) : ℝ) := (div_le_iff₀ hn).mp hlow
    have hhigh' : x.1.ofLp 0 * ((n + 1 : ℕ) : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := (le_div_iff₀ hn).mp hhigh
    have hip : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by simp [Nat.cast_add]
    rw [hip] at hhigh'
    have hsq_le : (x.1.ofLp 0 - (2 * (i.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 ≤
        (x.1.ofLp 0 - (2 * (j.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 := by
      have hid : (x.1.ofLp 0 - (2 * (j.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 -
          (x.1.ofLp 0 - (2 * (i.1 : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 =
          ((i.1 : ℝ) - (j.1 : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 2 *
            (2 * (x.1.ofLp 0 * ((n + 1 : ℕ) : ℝ)) - ((i.1 : ℝ) + (j.1 : ℝ) + 1)) := by
        field_simp
        ring
      have hsign : 0 ≤ ((i.1 : ℝ) - (j.1 : ℝ)) *
          (2 * (x.1.ofLp 0 * ((n + 1 : ℕ) : ℝ)) - ((i.1 : ℝ) + (j.1 : ℝ) + 1)) := by
        rcases le_total i.1 j.1 with hij | hji
        · have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
          by_cases heq : i.1 = j.1
          · simp [heq]
          · have hij_lt : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by
              exact_mod_cast (by omega : i.1 + 1 ≤ j.1)
            nlinarith
        · have hji' : (j.1 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hji
          by_cases heq : i.1 = j.1
          · simp [heq]
          · have hji_lt : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by
              exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
            nlinarith
      have hpos_sq : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hn
      have hdiv_nn : 0 ≤ ((i.1 : ℝ) - (j.1 : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 2 *
          (2 * (x.1.ofLp 0 * ((n + 1 : ℕ) : ℝ)) - ((i.1 : ℝ) + (j.1 : ℝ) + 1)) := by
        rw [div_mul_eq_mul_div]
        exact div_nonneg hsign hpos_sq.le
      linarith
    exact sq_le_sq.mp hsq_le

private lemma cell_volume_midpointGrid1D (n : ℕ) (i : Fin (n + 1)) :
    bridgeUnitProcess.domainMeasure.real
      (bridgeUnitProcess.voronoiCell (midpointGrid1D n) i) = 1 / ((n + 1 : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Measure.real, bridgeUnitProcess.domainMeasure_def,
    bridgeUnitProcess.measurableEmbedding_domainVal.comap_apply, voronoiCell_midpointGrid1D]
  have himg : Subtype.val ''
      {x : bridgeUnitProcess.domain |
        (i.1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ x.1.ofLp 0 ∧
          x.1.ofLp 0 ≤ ((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)} =
      {z : EuclideanSpace ℝ (Fin 1) |
        z.ofLp 0 ∈ Set.Icc ((i.1 : ℝ) / ((n + 1 : ℕ) : ℝ))
          (((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))} := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, Set.mem_Icc]
    have hi_ge : 0 ≤ (i.1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    have hi_le : ((i.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hn]
      exact_mod_cast i.2
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨hi_ge.trans h1, h2.trans hi_le⟩, h1⟩, h2⟩
  have hip : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by simp [Nat.cast_add]
  rw [himg, volume_box1D, ENNReal.toReal_ofReal (by rw [hip]; ring_nf; positivity), hip]
  ring

/-- The uniform midpoint grid on $D = [0, 1]$ satisfies `VoronoiRegularity` with $\gamma = 2$. -/
noncomputable def bridgeUnitProcess_voronoiRegularity :
    bridgeUnitProcess.VoronoiRegularity midpointGrid1D where
  injective n i j hij := by
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h0 := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hij)) 0
    simp only [midpointGrid1D, WithLp.ofLp_toLp] at h0
    have h1 : (2 * (i.1 : ℝ) + 1) = (2 * (j.1 : ℝ) + 1) :=
      (div_left_inj₀ (by positivity : (2 * ((n + 1 : ℕ) : ℝ)) ≠ 0)).mp h0
    exact Fin.ext (by exact_mod_cast (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
  tendsto_deltaMax := by
    have hdiam_le (n : ℕ) (i : Fin (n + 1)) :
        Metric.diam (bridgeUnitProcess.voronoiCell (midpointGrid1D n) i) ≤
          1 / ((n + 1 : ℕ) : ℝ) := by
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
      rw [voronoiCell_midpointGrid1D] at hx hy
      rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _), PiLp.sub_apply, abs_le]
      have hip : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by simp [Nat.cast_add]
      rw [hip] at hx hy
      have hdiv : ((i.1 : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) - (i.1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
          1 / ((n + 1 : ℕ) : ℝ) := by ring
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ le_trans Metric.diam_nonneg
        (Finset.le_sup'
          (fun i : Fin (n + 1) ↦ Metric.diam (bridgeUnitProcess.voronoiCell (midpointGrid1D n) i))
          (Finset.mem_univ ⟨0, Nat.succ_pos n⟩)))
      (fun n ↦ ?_)
    rw [Finset.sup'_le_iff]
    intro i _
    exact (hdiam_le n i).trans_eq (by push_cast; ring)
  gamma := 2
  gamma_pos := by norm_num
  cell_volume_pos n i := by
    rw [cell_volume_midpointGrid1D]
    positivity
  volume_ratio_lt n := by
    simp_rw [cell_volume_midpointGrid1D]
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun _ : Fin (n + 1) ↦
        1 / ((n + 1 : ℕ) : ℝ)) = 1 / ((n + 1 : ℕ) : ℝ) := by
      refine le_antisymm ?_
        (Finset.le_sup' (fun _ : Fin (n + 1) ↦ 1 / ((n + 1 : ℕ) : ℝ))
          (Finset.mem_univ ⟨0, Nat.succ_pos n⟩))
      rw [Finset.sup'_le_iff]
      intro _ _
      exact le_rfl
    have hinf : (Finset.univ.inf' Finset.univ_nonempty fun _ : Fin (n + 1) ↦
        1 / ((n + 1 : ℕ) : ℝ)) = 1 / ((n + 1 : ℕ) : ℝ) := by
      refine le_antisymm
        (Finset.inf'_le (fun _ : Fin (n + 1) ↦ 1 / ((n + 1 : ℕ) : ℝ))
          (Finset.mem_univ ⟨0, Nat.succ_pos n⟩)) ?_
      rw [Finset.le_inf'_iff]
      intro _ _
      exact le_rfl
    rw [hsup, hinf, div_self (by positivity)]
    norm_num

/-- Joint non-vacuity of Theorem 1 (`eigenvalue_tail_decay_main`) and Corollary 1
(`condition_number_tendsto_atTop`) on `bridgeUnitProcess` with `midpointGrid1D`. -/
theorem bridgeUnitProcess_nonvacuous_main_and_cond :
    Tendsto
      (fun n ↦
        bridgeUnitProcess.sampleEigenvalues (midpointGrid1D n) 0 /
          bridgeUnitProcess.sampleEigenvalues (midpointGrid1D n) ⟨n / 2, by omega⟩)
      atTop atTop := by
  have hhalf_top : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    refine Filter.eventually_atTop.mpr ⟨2 * b, fun n hn ↦ by omega⟩
  refine bridgeUnitProcess.condition_number_tendsto_atTop bridgeUnitProcess_voronoiRegularity
    (fun n ↦ by omega) hhalf_top (Filter.Eventually.of_forall fun n ↦ ?_)
  have hposdef : (bridgeUnitProcess.sampleCovMatrix (midpointGrid1D n)).PosDef :=
    bridgeUnitProcess_sampleCovMatrix_posDef (bridgeUnitProcess_voronoiRegularity.injective n)
  let idx : Fin (n + 1) := ⟨n / 2, by omega⟩
  let u : EuclideanSpace ℝ (Fin (n + 1)) :=
    bridgeUnitProcess.sampleEigenvector (midpointGrid1D n) idx
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [bridgeUnitProcess.sampleEigenvector_def]
    exact (bridgeUnitProcess.sampleEigenvectorBasis (midpointGrid1D n)).orthonormal.1 idx
  have hu_ne : u.ofLp ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by
      ext k
      exact congrFun h0 k
    rw [hu0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hquad_pos :
      0 < star u.ofLp ⬝ᵥ (bridgeUnitProcess.sampleCovMatrix (midpointGrid1D n) *ᵥ u.ofLp) :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hposdef).2 hu_ne
  have hquad_eig :
      star u.ofLp ⬝ᵥ (bridgeUnitProcess.sampleCovMatrix (midpointGrid1D n) *ᵥ u.ofLp) =
        bridgeUnitProcess.sampleEigenvalues (midpointGrid1D n) idx := by
    have hev : (bridgeUnitProcess.sampleCovMatrix (midpointGrid1D n)).toEuclideanLin u =
        bridgeUnitProcess.sampleEigenvalues (midpointGrid1D n) idx • u :=
      bridgeUnitProcess.toEuclideanLin_sampleCovMatrix_eigenvector (midpointGrid1D n) idx
    have hinner : ⟪u, (bridgeUnitProcess.sampleCovMatrix (midpointGrid1D n)).toEuclideanLin u⟫_ℝ =
        star u.ofLp ⬝ᵥ (bridgeUnitProcess.sampleCovMatrix (midpointGrid1D n) *ᵥ u.ofLp) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((bridgeUnitProcess.sampleCovMatrix (midpointGrid1D n) *ᵥ u.ofLp) i) * u.ofLp i =
        star (u.ofLp i) * (bridgeUnitProcess.sampleCovMatrix (midpointGrid1D n) *ᵥ u.ofLp) i
      rw [star_trivial, mul_comm]
    rw [← hinner, hev, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  linarith

/-- **Counterexample to Strict Inequality in Theorem 2** (`\label{Thm-Pseudo}`, `JRSSB.tex`,
line 146): on `bridgeUnitProcess` with $n = 2$ sampling sites $s_0 = 0, s_1 = 1$, truncation rank
$k = 1$, and the interior prediction site $s_{\mathrm{pred}} = 1/2 \in D \setminus \{s_0, s_1\}$,
the sample covariance matrix $V_2$ is strictly positive definite, $\boldsymbol{\alpha} = (1/2, 1/2)$
solves the exact Kriging equations, and the pseudo-Kriging and exact Kriging MSEs
coincide:
$$E|Y(1/2) - \tilde{Y}(1/2)|^2 - E|Y(1/2) - \hat{Y}(1/2)|^2 = 0.$$ -/
theorem theorem2_strict_inequality_counterexample :
    ∃ (s : Fin 2 → bridgeUnitProcess.domain) (s_pred : bridgeUnitProcess.domain)
      (α : EuclideanSpace ℝ (Fin 2)),
      Function.Injective s ∧
      s_pred ∉ Set.range s ∧
      (bridgeUnitProcess.sampleCovMatrix s).PosDef ∧
      bridgeUnitProcess.isKrigingCoeff s s_pred α ∧
      ‖bridgeUnitProcess.field s_pred - bridgeUnitProcess.pseudoKrigingPredictor s 1 s_pred‖ ^ 2 -
        ‖bridgeUnitProcess.field s_pred - bridgeUnitProcess.krigingPredictor s α‖ ^ 2 = 0 := by
  let pt (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : bridgeUnitProcess.domain :=
    ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ c, by
      dsimp only [bridgeUnitProcess, unitDomain1D]
      exact ⟨hc0, hc1⟩⟩
  let s₀ : bridgeUnitProcess.domain := pt 0 (by norm_num) (by norm_num)
  let s₁ : bridgeUnitProcess.domain := pt 1 (by norm_num) (by norm_num)
  let s : Fin 2 → bridgeUnitProcess.domain := ![s₀, s₁]
  let s_pred : bridgeUnitProcess.domain := pt (1 / 2) (by norm_num) (by norm_num)
  let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hinj : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | {
      have h0 := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hij)) 0
      dsimp only [s, s₀, s₁, pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
      norm_num at h0
    }
  have hnot_mem : s_pred ∉ Set.range s := by
    rintro ⟨i, hi⟩
    fin_cases i <;> {
      have h0 := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hi)) 0
      dsimp only [s, s₀, s₁, s_pred, pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
      norm_num at h0
    }
  have hposdef : (bridgeUnitProcess.sampleCovMatrix s).PosDef :=
    bridgeUnitProcess_sampleCovMatrix_posDef hinj
  have hcov_vals :
      bridgeUnitProcess.covKernel (s₀, s₀) = 2 / 9 ∧
      bridgeUnitProcess.covKernel (s₀, s₁) = 1 / 9 ∧
      bridgeUnitProcess.covKernel (s₁, s₀) = 1 / 9 ∧
      bridgeUnitProcess.covKernel (s₁, s₁) = 2 / 9 ∧
      bridgeUnitProcess.covKernel (s_pred, s₀) = 1 / 6 ∧
      bridgeUnitProcess.covKernel (s_pred, s₁) = 1 / 6 := by
    simp only [bridgeUnitProcess_covKernel_apply, shiftCoord, s₀, s₁, s_pred, pt]
    norm_num
  have hα : bridgeUnitProcess.isKrigingCoeff s s_pred α := by
    ext i
    change ((bridgeUnitProcess.sampleCovMatrix s) *ᵥ α.ofLp) i =
      bridgeUnitProcess.covKernel (s_pred, s i)
    simp only [Matrix.mulVec, dotProduct, CenteredSpatialProcess.sampleCovMatrix_apply,
      Fin.sum_univ_two]
    fin_cases i
    · simp only [s, α, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hcov_vals.1, hcov_vals.2.1, hcov_vals.2.2.2.2.1]
    · simp only [s, α, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hcov_vals.2.2.1, hcov_vals.2.2.2.1, hcov_vals.2.2.2.2.2]
  have hkrig_eq : bridgeUnitProcess.krigingPredictor s α =
      bridgeUnitProcess.pseudoKrigingPredictor s 1 s_pred := by
    rw [bridgeUnitProcess.krigingPredictor_eq_predictiveProcess hα,
      bridgeUnitProcess.predictiveProcess_def, bridgeUnitProcess.pseudoKrigingPredictor_def]
    have hmem_pseudo : (bridgeUnitProcess.sampleSubspace s).starProjection
        (bridgeUnitProcess.field s_pred) ∈ bridgeUnitProcess.pseudoKrigingSubspace s 1 := by
      rw [← bridgeUnitProcess.predictiveProcess_def,
        ← bridgeUnitProcess.krigingPredictor_eq_predictiveProcess hα,
        bridgeUnitProcess.krigingPredictor_def, Fin.sum_univ_two]
      have hlin_comb : α.ofLp 0 • bridgeUnitProcess.field (s 0) +
          α.ofLp 1 • bridgeUnitProcess.field (s 1) =
          (1 / 2 : ℝ) • (bridgeUnitProcess.field (s 0) + bridgeUnitProcess.field (s 1)) := by
        dsimp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]
        module
      rw [hlin_comb]
      refine Submodule.smul_mem _ _ ?_
      let b := bridgeUnitProcess.sampleEigenvectorBasis s
      have heig_v : (bridgeUnitProcess.sampleCovMatrix s).toEuclideanLin
          (WithLp.toLp 2 ![1, 1]) =
          (1 / 3 : ℝ) • (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) := by
        ext i
        change ((bridgeUnitProcess.sampleCovMatrix s) *ᵥ ![1, 1]) i = _
        simp only [Matrix.mulVec, dotProduct, CenteredSpatialProcess.sampleCovMatrix_apply,
          Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul]
        fin_cases i
        · simp only [s, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith [hcov_vals.1, hcov_vals.2.1]
        · simp only [s, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith [hcov_vals.2.2.1, hcov_vals.2.2.2.1]
      have horth1 : ⟪b 1, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
        have htrace : bridgeUnitProcess.sampleEigenvalues s 0 +
            bridgeUnitProcess.sampleEigenvalues s 1 = 4 / 9 := by
          have ht := bridgeUnitProcess.sum_sampleEigenvalues_eq_trace s
          rw [Fin.sum_univ_two] at ht
          rw [ht, Fin.sum_univ_two]
          simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith [hcov_vals.1, hcov_vals.2.2.2.1]
        have hge_third : (1 / 3 : ℝ) ≤ bridgeUnitProcess.sampleEigenvalues s 0 := by
          have h1 : ⟪(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)),
              (bridgeUnitProcess.sampleCovMatrix s).toEuclideanLin
                (WithLp.toLp 2 ![1, 1])⟫_ℝ = 2 / 3 := by
            rw [heig_v, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
            simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
            norm_num
          have h2 : ⟪(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)),
              (bridgeUnitProcess.sampleCovMatrix s).toEuclideanLin
                (WithLp.toLp 2 ![1, 1])⟫_ℝ ≤
              bridgeUnitProcess.sampleEigenvalues s 0 *
                ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
            have hexp := b.sum_repr (WithLp.toLp 2 ![1, 1])
            nth_rw 1 [← hexp]
            rw [sum_inner, Fin.sum_univ_two]
            simp only [inner_smul_left, conj_trivial]
            have heig_b (r : Fin 2) :
                ⟪b r, (bridgeUnitProcess.sampleCovMatrix s).toEuclideanLin
                  (WithLp.toLp 2 ![1, 1])⟫_ℝ =
                  bridgeUnitProcess.sampleEigenvalues s r *
                    ⟪b r, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ := by
              nth_rw 1 [← hexp]
              rw [map_sum, inner_sum, Fin.sum_univ_two]
              have hev0 : (bridgeUnitProcess.sampleCovMatrix s).toEuclideanLin (b 0) =
                  bridgeUnitProcess.sampleEigenvalues s 0 • b 0 := by
                dsimp only [b]
                rw [← bridgeUnitProcess.sampleEigenvector_def s 0]
                exact bridgeUnitProcess.toEuclideanLin_sampleCovMatrix_eigenvector s 0
              have hev1 : (bridgeUnitProcess.sampleCovMatrix s).toEuclideanLin (b 1) =
                  bridgeUnitProcess.sampleEigenvalues s 1 • b 1 := by
                dsimp only [b]
                rw [← bridgeUnitProcess.sampleEigenvector_def s 1]
                exact bridgeUnitProcess.toEuclideanLin_sampleCovMatrix_eigenvector s 1
              simp only [map_smul, hev0, hev1, inner_smul_right, b.repr_apply_apply]
              fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one]
              · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0,
                  b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)]
                ring
              · rw [b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0), real_inner_self_eq_norm_sq,
                  b.orthonormal.1 1]
                ring
            rw [heig_b 0, heig_b 1, b.repr_apply_apply, b.repr_apply_apply]
            have hp := b.toHilbertBasis.tsum_inner_mul_inner (WithLp.toLp 2 ![1, 1])
              (WithLp.toLp 2 ![1, 1])
            rw [tsum_fintype, Fin.sum_univ_two, real_inner_self_eq_norm_sq] at hp
            simp only [OrthonormalBasis.coe_toHilbertBasis] at hp
            have hc0' : ⟪(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)), b 0⟫_ℝ =
                ⟪b 0, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ :=
              real_inner_comm _ _
            have hc1' : ⟪(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)), b 1⟫_ℝ =
                ⟪b 1, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ :=
              real_inner_comm _ _
            rw [hc0', hc1'] at hp
            have hant := bridgeUnitProcess.sampleEigenvalues_antitone s (Fin.zero_le 1)
            nlinarith [sq_nonneg ⟪b 0, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ,
              sq_nonneg ⟪b 1, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ]
          have hnorm_v : ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
            rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
            simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
            norm_num
          nlinarith
        have hlam1_ne : bridgeUnitProcess.sampleEigenvalues s 1 ≠ 1 / 3 := by linarith
        have hsymm : ⟪b 1, (bridgeUnitProcess.sampleCovMatrix s).toEuclideanLin
            (WithLp.toLp 2 ![1, 1])⟫_ℝ =
            ⟪(bridgeUnitProcess.sampleCovMatrix s).toEuclideanLin (b 1),
              WithLp.toLp 2 ![1, 1]⟫_ℝ := by
          simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
          change ((bridgeUnitProcess.sampleCovMatrix s *ᵥ ![1, 1]) 0) * (b 1).ofLp 0 +
              ((bridgeUnitProcess.sampleCovMatrix s *ᵥ ![1, 1]) 1) * (b 1).ofLp 1 =
            (![1, 1] 0) * ((bridgeUnitProcess.sampleCovMatrix s *ᵥ (b 1).ofLp) 0) +
              (![1, 1] 1) * ((bridgeUnitProcess.sampleCovMatrix s *ᵥ (b 1).ofLp) 1)
          simp only [Matrix.mulVec, dotProduct, CenteredSpatialProcess.sampleCovMatrix_apply,
            Fin.sum_univ_two, s, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hcov_vals.2.1, hcov_vals.2.2.1]
          ring
        have hev_b1 : (bridgeUnitProcess.sampleCovMatrix s).toEuclideanLin (b 1) =
            bridgeUnitProcess.sampleEigenvalues s 1 • b 1 := by
          dsimp only [b]
          rw [← bridgeUnitProcess.sampleEigenvector_def s 1]
          exact bridgeUnitProcess.toEuclideanLin_sampleCovMatrix_eigenvector s 1
        rw [heig_v, hev_b1, inner_smul_right, inner_smul_left, conj_trivial] at hsymm
        have hdiff_mul : (1 / 3 - bridgeUnitProcess.sampleEigenvalues s 1) *
            ⟪b 1, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by linarith
        exact (mul_eq_zero.mp hdiff_mul).resolve_left (sub_ne_zero.mpr (Ne.symm hlam1_ne))
      have hfield_sum : bridgeUnitProcess.field (s 0) + bridgeUnitProcess.field (s 1) =
          ⟪b 0, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ •
            bridgeUnitProcess.principalComponent s 0 := by
        have h0 := bridgeUnitProcess.sample_eq_sum_principalComponent s 0
        have h1 := bridgeUnitProcess.sample_eq_sum_principalComponent s 1
        rw [Fin.sum_univ_two] at h0 h1
        rw [h0, h1, bridgeUnitProcess.principalComponent_def]
        have hc0 : (b 0).ofLp 0 + (b 0).ofLp 1 =
            ⟪b 0, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hc1 : (b 1).ofLp 0 + (b 1).ofLp 1 = 0 := by
          have h := horth1
          rw [PiLp.inner_apply, Fin.sum_univ_two] at h
          simp only [RCLike.inner_apply, conj_trivial,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h
          linarith
        calc ((b 0).ofLp 0 • bridgeUnitProcess.principalComponent s 0 +
              (b 1).ofLp 0 • bridgeUnitProcess.principalComponent s 1) +
            ((b 0).ofLp 1 • bridgeUnitProcess.principalComponent s 0 +
              (b 1).ofLp 1 • bridgeUnitProcess.principalComponent s 1)
            = ((b 0).ofLp 0 + (b 0).ofLp 1) • bridgeUnitProcess.principalComponent s 0 +
              ((b 1).ofLp 0 + (b 1).ofLp 1) • bridgeUnitProcess.principalComponent s 1 := by
              module
          _ = ⟪b 0, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ •
              bridgeUnitProcess.principalComponent s 0 := by
              rw [hc0, hc1, zero_smul, add_zero]
      rw [hfield_sum]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
    have horth_pseudo : bridgeUnitProcess.field s_pred -
        (bridgeUnitProcess.sampleSubspace s).starProjection
          (bridgeUnitProcess.field s_pred) ∈
        (bridgeUnitProcess.pseudoKrigingSubspace s 1)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw_sn : w ∈ bridgeUnitProcess.sampleSubspace s :=
        bridgeUnitProcess.pseudoKrigingSubspace_le_sampleSubspace s 1 hw
      have horth := Submodule.inner_right_of_mem_orthogonal
        ((bridgeUnitProcess.sampleSubspace s).sub_starProjection_mem_orthogonal
          (bridgeUnitProcess.field s_pred))
        (Submodule.le_orthogonal_orthogonal (K := bridgeUnitProcess.sampleSubspace s) hw_sn)
      rwa [real_inner_comm]
    have hsub : (bridgeUnitProcess.sampleSubspace s).starProjection
        (bridgeUnitProcess.field s_pred) -
        (bridgeUnitProcess.pseudoKrigingSubspace s 1).starProjection
          (bridgeUnitProcess.field s_pred) ∈
        bridgeUnitProcess.pseudoKrigingSubspace s 1 ⊓
          (bridgeUnitProcess.pseudoKrigingSubspace s 1)ᗮ := by
      refine ⟨Submodule.sub_mem _ hmem_pseudo
        ((bridgeUnitProcess.pseudoKrigingSubspace s 1).starProjection_apply_mem _), ?_⟩
      have hdiff : (bridgeUnitProcess.sampleSubspace s).starProjection
          (bridgeUnitProcess.field s_pred) -
          (bridgeUnitProcess.pseudoKrigingSubspace s 1).starProjection
            (bridgeUnitProcess.field s_pred) =
          (bridgeUnitProcess.field s_pred -
            (bridgeUnitProcess.pseudoKrigingSubspace s 1).starProjection
              (bridgeUnitProcess.field s_pred)) -
          (bridgeUnitProcess.field s_pred -
            (bridgeUnitProcess.sampleSubspace s).starProjection
              (bridgeUnitProcess.field s_pred)) := by abel
      rw [hdiff]
      exact Submodule.sub_mem _
        ((bridgeUnitProcess.pseudoKrigingSubspace s 1).sub_starProjection_mem_orthogonal _)
        horth_pseudo
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub
    exact hsub
  refine ⟨s, s_pred, α, hinj, hnot_mem, hposdef, hα, ?_⟩
  rw [hkrig_eq, sub_self]

end Papers.arxiv_2311_03201
