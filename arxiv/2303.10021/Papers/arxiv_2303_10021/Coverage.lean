module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengying Lou, Baha Eddine Youcef Belmekki, and Mohamed-Slim Alouini, "Coverage Analysis of
Hybrid RF/THz Networks With Best Relay Selection", arXiv:2303.10021 (v1),
https://arxiv.org/abs/2303.10021. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_10021.SelectionMecke

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Coverage Probability of the Hybrid Relay Selection Protocol (Theorem 1)

This module proves Theorem 1 of the paper (`\label{theorem}`, Eqs. (21)--(22)) in both the
whole-plane ($\mathbb{R}^2$) and finite-disc ($\mathcal{C}(x_D, R_C)$) stochastic-geometry models:
combining mutual exclusivity of the RF-selected and THz-selected coverage events
(`disjoint_hrsRFCoveredOn_hrsTHzCoveredOn`), the bivariate Mecke formulas
(`hrsRFCoveredOn_ennreal_eq` and `hrsTHzCoveredOn_ennreal_eq`), and polar-coordinate
integration, it derives the exact closed-form coverage probability
$P^C = P_{\mathrm{RF}}^C + P_{\mathrm{THz}}^C$.

## Main declarations

- `Papers.«arxiv-2303.10021».hrsRFCovered_real_eq_wholePlane`,
  `Papers.«arxiv-2303.10021».hrsTHzCovered_real_eq_wholePlane`: RF-selected and THz-selected
  branch probabilities on $\mathbb{R}^2$.
- `Papers.«arxiv-2303.10021».hrsCoverageEvent_real_eq_wholePlane`: **Theorem 1 (whole-plane
  model)**, equating the marked Poisson point-process HRS coverage probability on $\mathbb{R}^2$
  to `hrsCoverageWholePlane net`.
- `Papers.«arxiv-2303.10021».hrsRFCovered_real_eq_disc`,
  `Papers.«arxiv-2303.10021».hrsTHzCovered_real_eq_disc`: RF-selected and THz-selected branch
  probabilities on $\mathcal{C}(x_D, R_C)$.
- `Papers.«arxiv-2303.10021».hrsCoverageEvent_real_eq_disc`: **Theorem 1 (finite-disc model)**,
  equating the marked Poisson point-process HRS coverage probability on $\mathcal{C}(x_D, R_C)$ to
  `hrsCoverageDisc net`.

## Source correspondence

- `main.tex` (`arXiv:2303.10021v1`), Section II (`\label{section2}`)
  and Section III (`\label{theorem}`, Eqs. (21)--(22)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2303_10021

/-! ### Local regularity and polar-coordinate integration helpers -/

private lemma continuousOn_rfLinkSuccessProbCov (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (rfLinkSuccessProb net) (Ioi 0) := by
  have hβ : 0 < net.rf.beta :=
    (RFParams.positive_iff net.rf).mp ((HybridRelayNetwork.positive_iff net).mp hpos).1 |>.2.2.2.1
  rw [funext (rfLinkSuccessProb_def net)]
  refine Real.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
  refine ContinuousOn.div_const ?_ _
  refine ContinuousOn.mul ?_ continuousOn_const
  exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ.le)

private lemma continuousOn_thzLinkSuccessProbCov (net : HybridRelayNetwork) (hpos : net.Positive) :
    ContinuousOn (thzLinkSuccessProb net) (Ioi 0) := by
  have hα : 0 < net.thz.alpha :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.1
  rw [funext (thzLinkSuccessProb_def net)]
  refine (Real.continuous_regularizedUpperGamma net.thz.mu).continuousOn.comp ?_ (mapsTo_univ _ _)
  refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (half_pos hα).le)
  refine ((continuousOn_const.mul (continuousOn_id.pow 2)).mul continuousOn_const).div ?_ ?_
  · exact continuousOn_const.mul
      (Real.continuous_exp.continuousOn.comp (continuousOn_const.mul continuousOn_id)
        (mapsTo_univ _ _))
  · intro ρ _
    rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨_, hthz, _, _, _⟩
    rcases (THzParams.positive_iff net.thz).mp hthz with ⟨heps, hgain, _, _, _, _, _, _, _⟩
    have hgam : 0 < net.thz.gamma := net.thz.gamma_pos hthz
    positivity

private lemma continuous_rfThinnedDensityCov (net : HybridRelayNetwork) (hpos : net.Positive) :
    Continuous (rfThinnedDensity net) := by
  have hβ : 0 < net.rf.beta :=
    (RFParams.positive_iff net.rf).mp ((HybridRelayNetwork.positive_iff net).mp hpos).1 |>.2.2.2.1
  rw [funext (rfThinnedDensity_def net)]
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  exact (continuous_const.mul
    ((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hβ.le)).div_const _

private lemma continuous_thzThinnedDensityCov (net : HybridRelayNetwork) (hpos : net.Positive) :
    Continuous (thzThinnedDensity net) := by
  have hα : 0 < net.thz.alpha :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.1
  rw [funext (thzThinnedDensity_def net)]
  refine continuous_const.mul ((Real.continuous_regularizedUpperGamma net.thz.mu).comp ?_)
  refine continuous_const.mul (Continuous.rpow_const ?_ fun _ ↦ Or.inr (half_pos hα).le)
  refine ((continuous_const.mul ((continuous_id.dist continuous_const).pow 2)).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.dist continuous_const)))).mul
    continuous_const |>.div_const _

private lemma rfThinnedDensity_nonnegCov (net : HybridRelayNetwork) (hpos : net.Positive)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rfThinnedDensity net x := by
  have hd : 0 ≤ net.rf.density :=
    (RFParams.positive_iff net.rf).mp ((HybridRelayNetwork.positive_iff net).mp hpos).1
      |>.2.2.2.2.2.2
  rw [rfThinnedDensity_def]
  exact mul_nonneg hd (Real.exp_nonneg _)

private lemma thzThinnedDensity_nonnegCov (net : HybridRelayNetwork) (hpos : net.Positive)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ thzThinnedDensity net x := by
  have hd : 0 ≤ net.thz.density :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.2.2.2.2
  rw [thzThinnedDensity_def]
  exact mul_nonneg hd (Real.regularizedUpperGamma_nonneg _ _)

private def euclideanTwoEquivCov : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_euclideanTwoEquivCov :
    MeasurePreserving euclideanTwoEquivCov volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma euclideanTwoEquivCov_polarCoord_symm (ρ θ : ℝ) :
    euclideanTwoEquivCov (polarCoord.symm (ρ, θ)) = polarPoint ρ θ := by
  ext i
  fin_cases i
  · change ρ * Real.cos θ = (polarPoint ρ θ) 0
    rw [polarPoint_def]; rfl
  · change ρ * Real.sin θ = (polarPoint ρ θ) 1
    rw [polarPoint_def]; rfl

private lemma continuous_polarPointCov : Continuous fun p : ℝ × ℝ ↦ polarPoint p.1 p.2 := by
  have hcomp : (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 * Real.cos p.2
        else p.1 * Real.sin p.2) := by
    ext p i; fin_cases i <;> rw [polarPoint_def] <;> rfl
  rw [hcomp]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

private lemma intervalIntegral_polar_periodicCov (g : ℝ → ℝ)
    (hg_per : Function.Periodic g (2 * π)) :
    ∫ θ in Ioo (-π) π, g θ = ∫ θ in (0 : ℝ)..(2 * π), g θ := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hπ : ∫ θ in (-π)..π, g θ = ∫ θ in (-π)..((-π) + 2 * π), g θ := by
    rw [show (-π : ℝ) + 2 * π = π by ring]
  rw [hπ, hg_per.intervalIntegral_add_eq (-π) 0, zero_add]

private lemma polar_lintegral_withDensity_univ {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi 0)) (hg_nn : ∀ r, 0 < r → 0 ≤ g r)
    (hg_int : IntegrableOn (fun ρ ↦ (∫ θ in (0 : ℝ)..(2 * π), f (polarPoint ρ θ) * ρ) * g ρ)
      (Ioi 0)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (f x) * ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
          (fun x ↦ ENNReal.ofReal (g ‖x‖)) x =
      ENNReal.ofReal
        (∫ ρ in Ioi (0 : ℝ), (∫ θ in (0 : ℝ)..(2 * π), f (polarPoint ρ θ) * ρ) * g ρ) := by
  rw [← measurePreserving_euclideanTwoEquivCov.lintegral_comp_emb
    euclideanTwoEquivCov.measurableEmbedding, ← lintegral_comp_polarCoord_symm]
  have hpt (p : ℝ × ℝ) : euclideanTwoEquivCov (polarCoord.symm p) = polarPoint p.1 p.2 :=
    euclideanTwoEquivCov_polarCoord_symm p.1 p.2
  simp_rw [hpt]
  let T : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-π) π
  have hT_meas : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioo
  have heq : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        (ENNReal.ofReal (f (polarPoint p.1 p.2)) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (g ‖x‖)) (polarPoint p.1 p.2)))
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f (polarPoint p.1 p.2) * p.1 * g p.1))
      polarCoord.target := by
    rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
    have hnorm : ‖polarPoint ρ θ‖ = ρ := by
      rw [norm_polarPoint, abs_of_pos hρ]
    have hmem : polarPoint ρ θ ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖} := by
      change 0 < ‖polarPoint ρ θ‖
      rw [hnorm]
      exact hρ
    dsimp only
    rw [indicator_of_mem hmem, hnorm, smul_eq_mul, ← ENNReal.ofReal_mul (hf_nn _),
      ← ENNReal.ofReal_mul hρ.le]
    congr 1
    ring
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet heq, polarCoord_target]
  have hcont_int : ContinuousOn (fun p : ℝ × ℝ ↦ f (polarPoint p.1 p.2) * p.1 * g p.1) T :=
    (((hf_cont.comp continuous_polarPointCov).mul continuous_fst).continuousOn).mul
      (hg_cont.comp continuousOn_fst fun p hp ↦ hp.1)
  have hmeas_int : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f (polarPoint p.1 p.2) * p.1 * g p.1))
      (volume.restrict T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hcont_int.aemeasurable hT_meas)
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas_int]
  have hinner : ∀ᵐ ρ ∂volume.restrict (Ioi (0 : ℝ)),
      (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (f (polarPoint ρ θ) * ρ * g ρ)) =
        ENNReal.ofReal ((∫ θ in (0 : ℝ)..(2 * π), f (polarPoint ρ θ) * ρ) * g ρ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ_pos : 0 < ρ := hρ
    have hcontθ : Continuous fun θ : ℝ ↦ f (polarPoint ρ θ) * ρ * g ρ :=
      ((hf_cont.comp (continuous_polarPointCov.comp
        (continuous_const.prodMk continuous_id))).mul continuous_const).mul continuous_const
    have hintθ : IntegrableOn (fun θ : ℝ ↦ f (polarPoint ρ θ) * ρ * g ρ) (Ioo (-π) π) :=
      hcontθ.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    have hnnθ : ∀ᵐ θ ∂volume.restrict (Ioo (-π) π), 0 ≤ f (polarPoint ρ θ) * ρ * g ρ :=
      Eventually.of_forall fun θ ↦ mul_nonneg (mul_nonneg (hf_nn _) hρ_pos.le) (hg_nn ρ hρ_pos)
    rw [← ofReal_integral_eq_lintegral_ofReal hintθ hnnθ]
    congr 1
    rw [intervalIntegral_polar_periodicCov _ fun θ ↦ ?_]
    · rw [intervalIntegral.integral_mul_const]
    · have hpp : polarPoint ρ (θ + 2 * π) = polarPoint ρ θ := by
        rw [polarPoint_def, polarPoint_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [hpp]
  rw [lintegral_congr_ae hinner]
  have hnn_outer : ∀ᵐ ρ ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ (∫ θ in (0 : ℝ)..(2 * π), f (polarPoint ρ θ) * ρ) * g ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ_pos : 0 < ρ := hρ
    refine mul_nonneg ?_ (hg_nn ρ hρ_pos)
    exact intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦
      mul_nonneg (hf_nn _) hρ_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hnn_outer]

private lemma polar_lintegral_withDensity_closedBall {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi 0)) (hg_nn : ∀ r, 0 < r → 0 ≤ g r)
    (hg_int : IntegrableOn (fun ρ ↦ (∫ θ in (0 : ℝ)..(2 * π), f (polarPoint ρ θ) * ρ) * g ρ)
      (Ioi 0))
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        ENNReal.ofReal (f x) * ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
          (fun x ↦ ENNReal.ofReal (g ‖x‖)) x =
      ENNReal.ofReal
        (∫ ρ in (0 : ℝ)..R, (∫ θ in (0 : ℝ)..(2 * π), f (polarPoint ρ θ) * ρ) * g ρ) := by
  rw [← lintegral_indicator measurableSet_closedBall,
    ← measurePreserving_euclideanTwoEquivCov.lintegral_comp_emb
      euclideanTwoEquivCov.measurableEmbedding, ← lintegral_comp_polarCoord_symm]
  have hpt (p : ℝ × ℝ) : euclideanTwoEquivCov (polarCoord.symm p) = polarPoint p.1 p.2 :=
    euclideanTwoEquivCov_polarCoord_symm p.1 p.2
  simp_rw [hpt]
  let T : Set (ℝ × ℝ) := Ioc (0 : ℝ) R ×ˢ Ioo (-π) π
  have hT_meas : MeasurableSet T := measurableSet_Ioc.prod measurableSet_Ioo
  have heq : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
          (fun x ↦ ENNReal.ofReal (f x) *
            ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
              (fun x ↦ ENNReal.ofReal (g ‖x‖)) x) (polarPoint p.1 p.2))
      (T.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal (f (polarPoint p.1 p.2) * p.1 * g p.1))
      polarCoord.target := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    have hnorm : ‖polarPoint ρ θ‖ = ρ := by
      rw [norm_polarPoint, abs_of_pos hρ]
    have hmem_pos : polarPoint ρ θ ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖} := by
      change 0 < ‖polarPoint ρ θ‖
      rw [hnorm]
      exact hρ
    have hmem_ball :
        polarPoint ρ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ↔ ρ ≤ R := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]
    dsimp only
    by_cases hρR : ρ ≤ R
    · have hpT : (ρ, θ) ∈ T := ⟨⟨hρ, hρR⟩, hθ⟩
      rw [indicator_of_mem (hmem_ball.mpr hρR), indicator_of_mem hmem_pos, indicator_of_mem hpT,
        hnorm, smul_eq_mul, ← ENNReal.ofReal_mul (hf_nn _), ← ENNReal.ofReal_mul hρ.le]
      congr 1
      ring
    · have hpT : (ρ, θ) ∉ T := fun h ↦ hρR h.1.2
      rw [indicator_of_notMem (mt hmem_ball.mp hρR), indicator_of_notMem hpT, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet heq,
    setLIntegral_indicator hT_meas, polarCoord_target,
    inter_eq_left.mpr (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl)]
  have hcont_int : ContinuousOn (fun p : ℝ × ℝ ↦ f (polarPoint p.1 p.2) * p.1 * g p.1) T :=
    (((hf_cont.comp continuous_polarPointCov).mul continuous_fst).continuousOn).mul
      (hg_cont.comp continuousOn_fst fun p hp ↦ hp.1.1)
  have hmeas_int : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f (polarPoint p.1 p.2) * p.1 * g p.1))
      (volume.restrict T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hcont_int.aemeasurable hT_meas)
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas_int]
  have hinner : ∀ᵐ ρ ∂volume.restrict (Ioc (0 : ℝ) R),
      (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (f (polarPoint ρ θ) * ρ * g ρ)) =
        ENNReal.ofReal ((∫ θ in (0 : ℝ)..(2 * π), f (polarPoint ρ θ) * ρ) * g ρ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    have hρ_pos : 0 < ρ := hρ.1
    have hcontθ : Continuous fun θ : ℝ ↦ f (polarPoint ρ θ) * ρ * g ρ :=
      ((hf_cont.comp (continuous_polarPointCov.comp
        (continuous_const.prodMk continuous_id))).mul continuous_const).mul continuous_const
    have hintθ : IntegrableOn (fun θ : ℝ ↦ f (polarPoint ρ θ) * ρ * g ρ) (Ioo (-π) π) :=
      hcontθ.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    have hnnθ : ∀ᵐ θ ∂volume.restrict (Ioo (-π) π), 0 ≤ f (polarPoint ρ θ) * ρ * g ρ :=
      Eventually.of_forall fun θ ↦ mul_nonneg (mul_nonneg (hf_nn _) hρ_pos.le) (hg_nn ρ hρ_pos)
    rw [← ofReal_integral_eq_lintegral_ofReal hintθ hnnθ]
    congr 1
    rw [intervalIntegral_polar_periodicCov _ fun θ ↦ ?_]
    · rw [intervalIntegral.integral_mul_const]
    · have hpp : polarPoint ρ (θ + 2 * π) = polarPoint ρ θ := by
        rw [polarPoint_def, polarPoint_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [hpp]
  rw [lintegral_congr_ae hinner, intervalIntegral.integral_of_le hR.le]
  have hnn_outer : ∀ᵐ ρ ∂volume.restrict (Ioc (0 : ℝ) R),
      0 ≤ (∫ θ in (0 : ℝ)..(2 * π), f (polarPoint ρ θ) * ρ) * g ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    have hρ_pos : 0 < ρ := hρ.1
    refine mul_nonneg ?_ (hg_nn ρ hρ_pos)
    exact intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦
      mul_nonneg (hf_nn _) hρ_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set Ioc_subset_Ioi_self) hnn_outer]

private lemma expNeg_ofReal_eq_ofReal_exp_neg_cov {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  have h1 : ENNReal.ofReal x = (x.toNNReal : ℝ≥0∞) := rfl
  rw [h1, ENNReal.expNeg_coe]
  simp [Real.coe_toNNReal x hx]
  rfl

private lemma rfMeanCount_nonneg_cov (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ rfMeanCount net r := by
  rw [rfMeanCount_def]
  refine intervalIntegral.integral_nonneg hr fun ρ hρ ↦ ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_
  rw [← rfThinnedDensity_polarPoint]
  exact mul_nonneg (rfThinnedDensity_nonnegCov net hpos _) hρ.1

private lemma thzMeanCount_nonneg_cov (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ thzMeanCount net r := by
  rw [thzMeanCount_def]
  refine intervalIntegral.integral_nonneg hr fun ρ hρ ↦ ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_
  rw [← thzThinnedDensity_polarPoint]
  exact mul_nonneg (thzThinnedDensity_nonnegCov net hpos _) hρ.1

private lemma rf_polar_kernel_eq (net : HybridRelayNetwork) (h : ℝ → ℝ) :
    (fun ρ ↦ (∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensity net (polarPoint ρ θ) * ρ) *
      (rfLinkSuccessProb net ρ * rfDistCCDF net ρ * h ρ)) =
    fun ρ ↦ rfDistPDF net ρ * rfLinkSuccessProb net ρ * h ρ := by
  ext ρ
  simp_rw [rfThinnedDensity_polarPoint]
  rw [intervalIntegral.integral_mul_const, rfDistPDF_def]
  ring

private lemma thz_polar_kernel_eq (net : HybridRelayNetwork) (h : ℝ → ℝ) :
    (fun ρ ↦ (∫ θ in (0 : ℝ)..(2 * π), thzThinnedDensity net (polarPoint ρ θ) * ρ) *
      (thzLinkSuccessProb net ρ * thzDistCCDF net ρ * h ρ)) =
    fun ρ ↦ thzDistPDF net ρ * h ρ * thzLinkSuccessProb net ρ := by
  ext ρ
  simp_rw [thzThinnedDensity_polarPoint]
  rw [intervalIntegral.integral_mul_const, thzDistPDF_def]
  ring

/-! ### Theorem 1: Whole-plane and finite-disc HRS coverage probability -/

/-- Whole-plane probability of the RF-selected HRS coverage branch. -/
theorem hrsRFCovered_real_eq_wholePlane {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {mRF mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net Set.univ))
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net Set.univ))
    (hind : IndepFun mRF mTHz P) :
    P.real {ω | hrsRFCoveredOn net Set.univ
        (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} =
      ∫ ρ in Ioi (0 : ℝ), rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ := by
  obtain ⟨_, heq⟩ := hrsRFCoveredOn_ennreal_eq hpos MeasurableSet.univ hmRF hmTHz hind
  let g : ℝ → ℝ := fun ρ ↦ rfLinkSuccessProb net ρ * rfDistCCDF net ρ * rfAssocProb net ρ
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((continuousOn_rfLinkSuccessProbCov net hpos).mul
      (continuous_rfDistCCDF net hpos).continuousOn).mul (continuousOn_rfAssocProb net hpos)
  have hg_nn : ∀ r, 0 < r → 0 ≤ g r := fun r _ ↦
    mul_nonneg (mul_nonneg (rfLinkSuccessProb_nonneg net r) (rfDistCCDF_pos net r).le)
      (rfAssocProb_nonneg net hpos r)
  have hg_int : IntegrableOn
      (fun ρ ↦ (∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensity net (polarPoint ρ θ) * ρ) * g ρ)
      (Ioi 0) := by
    rw [rf_polar_kernel_eq]
    exact integrableOn_rfCoverageBranch_Ioi net hpos
  have hcongr : (∫⁻ x in Set.univ,
        ENNReal.ofReal (rfThinnedDensity net x) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (rfLinkSuccessProb net ‖x‖) *
              ENNReal.expNeg (rfThinnedIntensityOn net Set.univ (Metric.closedBall 0 ‖x‖)) *
              P {ω | ENNReal.ofReal (rR2T net ‖x‖) <
                nearestRelayDist (reliableLocations (thzReliableMarked net (mTHz ω)))}) x) =
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (rfThinnedDensity net x) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (g ‖x‖)) x := by
    rw [Measure.restrict_univ]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < ‖x‖
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        rfThinnedIntensityOn_univ_closedBall net hpos hx.le,
        expNeg_ofReal_eq_ofReal_exp_neg_cov (rfMeanCount_nonneg_cov net hpos hx.le),
        ← rfDistCCDF_def,
        thzNearestDist_ennreal_ccdf_wholePlane hpos hmTHz (rR2T_pos net hpos hx).le,
        ← rfAssocProb_eq_thzDistCCDF net hpos ‖x‖,
        ← ENNReal.ofReal_mul (rfLinkSuccessProb_nonneg net ‖x‖),
        ← ENNReal.ofReal_mul (mul_nonneg (rfLinkSuccessProb_nonneg net ‖x‖)
          (rfDistCCDF_pos net ‖x‖).le)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hnn_int : 0 ≤ ∫ ρ in Ioi (0 : ℝ),
      rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProb net ρ := by
    refine setIntegral_nonneg measurableSet_Ioi fun ρ hρ ↦ ?_
    exact mul_nonneg (mul_nonneg (rfDistPDF_nonneg net hpos hρ.le)
      (rfLinkSuccessProb_nonneg net ρ)) (rfAssocProb_nonneg net hpos ρ)
  rw [Measure.real_def, heq, hcongr,
    polar_lintegral_withDensity_univ (continuous_rfThinnedDensityCov net hpos)
      (rfThinnedDensity_nonnegCov net hpos) hg_cont hg_nn hg_int,
    rf_polar_kernel_eq, ENNReal.toReal_ofReal hnn_int]

/-- Whole-plane probability of the THz-selected HRS coverage branch. -/
theorem hrsTHzCovered_real_eq_wholePlane {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {mRF mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net Set.univ))
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net Set.univ))
    (hind : IndepFun mRF mTHz P) :
    P.real {ω | hrsTHzCoveredOn net Set.univ
        (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} =
      ∫ ρ in Ioi (0 : ℝ), thzDistPDF net ρ * thzAssocProb net ρ * thzLinkSuccessProb net ρ := by
  obtain ⟨_, heq⟩ := hrsTHzCoveredOn_ennreal_eq hpos MeasurableSet.univ hmRF hmTHz hind
  let g : ℝ → ℝ := fun ρ ↦ thzLinkSuccessProb net ρ * thzDistCCDF net ρ * thzAssocProb net ρ
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((continuousOn_thzLinkSuccessProbCov net hpos).mul
      (continuous_thzDistCCDF net hpos).continuousOn).mul (continuousOn_thzAssocProb net hpos)
  have hg_nn : ∀ r, 0 < r → 0 ≤ g r := fun r _ ↦
    mul_nonneg (mul_nonneg (thzLinkSuccessProb_nonneg net r) (thzDistCCDF_pos net r).le)
      (thzAssocProb_nonneg net hpos r)
  have hg_int : IntegrableOn
      (fun ρ ↦ (∫ θ in (0 : ℝ)..(2 * π), thzThinnedDensity net (polarPoint ρ θ) * ρ) * g ρ)
      (Ioi 0) := by
    rw [thz_polar_kernel_eq]
    exact integrableOn_thzCoverageBranch_Ioi net hpos
  have hcongr : (∫⁻ x in Set.univ,
        ENNReal.ofReal (thzThinnedDensity net x) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (thzLinkSuccessProb net ‖x‖) *
              ENNReal.expNeg (thzThinnedIntensityOn net Set.univ (Metric.closedBall 0 ‖x‖)) *
              P {ω | ENNReal.ofReal (rT2R net ‖x‖) <
                nearestRelayDist (reliableLocations (rfReliableMarked net (mRF ω)))}) x) =
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (thzThinnedDensity net x) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (g ‖x‖)) x := by
    rw [Measure.restrict_univ]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < ‖x‖
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        thzThinnedIntensityOn_univ_closedBall net hpos hx.le,
        expNeg_ofReal_eq_ofReal_exp_neg_cov (thzMeanCount_nonneg_cov net hpos hx.le),
        ← thzDistCCDF_def,
        rfNearestDist_ennreal_ccdf_wholePlane hpos hmRF (rT2R_pos net hpos hx).le,
        ← thzAssocProb_eq_rfDistCCDF net hpos ‖x‖,
        ← ENNReal.ofReal_mul (thzLinkSuccessProb_nonneg net ‖x‖),
        ← ENNReal.ofReal_mul (mul_nonneg (thzLinkSuccessProb_nonneg net ‖x‖)
          (thzDistCCDF_pos net ‖x‖).le)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hnn_int : 0 ≤ ∫ ρ in Ioi (0 : ℝ),
      thzDistPDF net ρ * thzAssocProb net ρ * thzLinkSuccessProb net ρ := by
    refine setIntegral_nonneg measurableSet_Ioi fun ρ hρ ↦ ?_
    exact mul_nonneg (mul_nonneg (thzDistPDF_nonneg net hpos hρ.le)
      (thzAssocProb_nonneg net hpos ρ)) (thzLinkSuccessProb_nonneg net ρ)
  rw [Measure.real_def, heq, hcongr,
    polar_lintegral_withDensity_univ (continuous_thzThinnedDensityCov net hpos)
      (thzThinnedDensity_nonnegCov net hpos) hg_cont hg_nn hg_int,
    thz_polar_kernel_eq, ENNReal.toReal_ofReal hnn_int]

/-- **Theorem 1 (whole-plane model, Eq. (21))**: for independent marked RF and THz Poisson point
processes on $\mathbb{R}^2$, the HRS coverage probability equals `hrsCoverageWholePlane net`. -/
theorem hrsCoverageEvent_real_eq_wholePlane {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {mRF mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net Set.univ))
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net Set.univ))
    (hind : IndepFun mRF mTHz P) :
    P.real {ω | hrsCoverageEvent net
        (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} =
      hrsCoverageWholePlane net := by
  let ERF : Set Ω := {ω | hrsRFCoveredOn net Set.univ
    (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))}
  let ETHz : Set Ω := {ω | hrsTHzCoveredOn net Set.univ
    (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))}
  have hunion : {ω | hrsCoverageEvent net
      (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} = ERF ∪ ETHz := by
    ext ω
    simp only [ERF, ETHz, mem_ofPred_eq, mem_union, hrsCoverageEvent_def, hrsCoverageEventOn_def]
  have hdisj : Disjoint ERF ETHz := Set.disjoint_left.mpr fun ω h1 h2 ↦
    disjoint_hrsRFCoveredOn_hrsTHzCoveredOn net hpos Set.univ _ _ ⟨h1, h2⟩
  obtain ⟨hnmTHz, _⟩ := hrsTHzCoveredOn_ennreal_eq hpos MeasurableSet.univ hmRF hmTHz hind
  rw [hunion, Measure.real_def, measure_union₀ hnmTHz hdisj.aedisjoint,
    ENNReal.toReal_add (measure_ne_top P ERF) (measure_ne_top P ETHz),
    ← Measure.real_def, ← Measure.real_def,
    hrsRFCovered_real_eq_wholePlane hpos hmRF hmTHz hind,
    hrsTHzCovered_real_eq_wholePlane hpos hmRF hmTHz hind,
    hrsCoverageWholePlane_def]

/-- Finite-disc probability of the RF-selected HRS coverage branch on $\mathcal{C}(x_D, R_C)$. -/
theorem hrsRFCovered_real_eq_disc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {mRF mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    (hind : IndepFun mRF mTHz P) :
    P.real {ω | hrsRFCoveredOn net Set.univ
        (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} =
      ∫ ρ in (0 : ℝ)..net.rC,
        rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProbDisc net ρ := by
  have hrC : 0 < net.rC := (HybridRelayNetwork.positive_iff net).mp hpos |>.2.2.2.1
  obtain ⟨_, heq⟩ := hrsRFCoveredOn_ennreal_eq hpos measurableSet_closedBall hmRF hmTHz hind
  let g : ℝ → ℝ := fun ρ ↦ rfLinkSuccessProb net ρ * rfDistCCDF net ρ * rfAssocProbDisc net ρ
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((continuousOn_rfLinkSuccessProbCov net hpos).mul
      (continuous_rfDistCCDF net hpos).continuousOn).mul (continuousOn_rfAssocProbDisc net hpos)
  have hg_nn : ∀ r, 0 < r → 0 ≤ g r := fun r _ ↦
    mul_nonneg (mul_nonneg (rfLinkSuccessProb_nonneg net r) (rfDistCCDF_pos net r).le)
      (rfAssocProbDisc_nonneg net hpos r)
  have hg_int : IntegrableOn
      (fun ρ ↦ (∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensity net (polarPoint ρ θ) * ρ) * g ρ)
      (Ioi 0) := by
    rw [rf_polar_kernel_eq]
    exact integrableOn_rfCoverageDiscBranch_Ioi net hpos
  have hcongr : (∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) net.rC,
        ENNReal.ofReal (rfThinnedDensity net x) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (rfLinkSuccessProb net ‖x‖) *
              ENNReal.expNeg (rfThinnedIntensityOn net (Metric.closedBall 0 net.rC)
                (Metric.closedBall 0 ‖x‖)) *
              P {ω | ENNReal.ofReal (rR2T net ‖x‖) <
                nearestRelayDist (reliableLocations (thzReliableMarked net (mTHz ω)))}) x) =
      ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) net.rC,
        ENNReal.ofReal (rfThinnedDensity net x) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (g ‖x‖)) x := by
    refine setLIntegral_congr_fun measurableSet_closedBall fun x hxBall ↦ ?_
    have hle : ‖x‖ ≤ net.rC := by simpa [Metric.mem_closedBall, dist_zero_right] using hxBall
    by_cases hx : 0 < ‖x‖
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        rfThinnedIntensityOn_disc_closedBall net hpos hx.le, min_eq_left hle,
        expNeg_ofReal_eq_ofReal_exp_neg_cov (rfMeanCount_nonneg_cov net hpos hx.le),
        ← rfDistCCDF_def,
        thzNearestDist_ennreal_ccdf_disc hpos hmTHz (rR2T_pos net hpos hx).le,
        ← rfAssocProbDisc_eq_thzDistCCDF net hpos ‖x‖,
        ← ENNReal.ofReal_mul (rfLinkSuccessProb_nonneg net ‖x‖),
        ← ENNReal.ofReal_mul (mul_nonneg (rfLinkSuccessProb_nonneg net ‖x‖)
          (rfDistCCDF_pos net ‖x‖).le)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hnn_int : 0 ≤ ∫ ρ in (0 : ℝ)..net.rC,
      rfDistPDF net ρ * rfLinkSuccessProb net ρ * rfAssocProbDisc net ρ := by
    refine intervalIntegral.integral_nonneg hrC.le fun ρ hρ ↦ ?_
    exact mul_nonneg (mul_nonneg (rfDistPDF_nonneg net hpos hρ.1)
      (rfLinkSuccessProb_nonneg net ρ)) (rfAssocProbDisc_nonneg net hpos ρ)
  rw [Measure.real_def, heq, hcongr,
    polar_lintegral_withDensity_closedBall (continuous_rfThinnedDensityCov net hpos)
      (rfThinnedDensity_nonnegCov net hpos) hg_cont hg_nn hg_int hrC,
    rf_polar_kernel_eq, ENNReal.toReal_ofReal hnn_int]

/-- Finite-disc probability of the THz-selected HRS coverage branch on $\mathcal{C}(x_D, R_C)$. -/
theorem hrsTHzCovered_real_eq_disc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {mRF mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    (hind : IndepFun mRF mTHz P) :
    P.real {ω | hrsTHzCoveredOn net Set.univ
        (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} =
      ∫ ρ in (0 : ℝ)..net.rC,
        thzDistPDF net ρ * thzAssocProbDisc net ρ * thzLinkSuccessProb net ρ := by
  have hrC : 0 < net.rC := (HybridRelayNetwork.positive_iff net).mp hpos |>.2.2.2.1
  obtain ⟨_, heq⟩ := hrsTHzCoveredOn_ennreal_eq hpos measurableSet_closedBall hmRF hmTHz hind
  let g : ℝ → ℝ := fun ρ ↦ thzLinkSuccessProb net ρ * thzDistCCDF net ρ * thzAssocProbDisc net ρ
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((continuousOn_thzLinkSuccessProbCov net hpos).mul
      (continuous_thzDistCCDF net hpos).continuousOn).mul (continuousOn_thzAssocProbDisc net hpos)
  have hg_nn : ∀ r, 0 < r → 0 ≤ g r := fun r _ ↦
    mul_nonneg (mul_nonneg (thzLinkSuccessProb_nonneg net r) (thzDistCCDF_pos net r).le)
      (thzAssocProbDisc_nonneg net hpos r)
  have hg_int : IntegrableOn
      (fun ρ ↦ (∫ θ in (0 : ℝ)..(2 * π), thzThinnedDensity net (polarPoint ρ θ) * ρ) * g ρ)
      (Ioi 0) := by
    rw [thz_polar_kernel_eq]
    exact integrableOn_thzCoverageDiscBranch_Ioi net hpos
  have hcongr : (∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) net.rC,
        ENNReal.ofReal (thzThinnedDensity net x) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (thzLinkSuccessProb net ‖x‖) *
              ENNReal.expNeg (thzThinnedIntensityOn net (Metric.closedBall 0 net.rC)
                (Metric.closedBall 0 ‖x‖)) *
              P {ω | ENNReal.ofReal (rT2R net ‖x‖) <
                nearestRelayDist (reliableLocations (rfReliableMarked net (mRF ω)))}) x) =
      ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) net.rC,
        ENNReal.ofReal (thzThinnedDensity net x) *
          ({x : EuclideanSpace ℝ (Fin 2) | 0 < ‖x‖}).indicator
            (fun x ↦ ENNReal.ofReal (g ‖x‖)) x := by
    refine setLIntegral_congr_fun measurableSet_closedBall fun x hxBall ↦ ?_
    have hle : ‖x‖ ≤ net.rC := by simpa [Metric.mem_closedBall, dist_zero_right] using hxBall
    by_cases hx : 0 < ‖x‖
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        thzThinnedIntensityOn_disc_closedBall net hpos hx.le, min_eq_left hle,
        expNeg_ofReal_eq_ofReal_exp_neg_cov (thzMeanCount_nonneg_cov net hpos hx.le),
        ← thzDistCCDF_def,
        rfNearestDist_ennreal_ccdf_disc hpos hmRF (rT2R_pos net hpos hx).le,
        ← thzAssocProbDisc_eq_rfDistCCDF net hpos ‖x‖,
        ← ENNReal.ofReal_mul (thzLinkSuccessProb_nonneg net ‖x‖),
        ← ENNReal.ofReal_mul (mul_nonneg (thzLinkSuccessProb_nonneg net ‖x‖)
          (thzDistCCDF_pos net ‖x‖).le)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hnn_int : 0 ≤ ∫ ρ in (0 : ℝ)..net.rC,
      thzDistPDF net ρ * thzAssocProbDisc net ρ * thzLinkSuccessProb net ρ := by
    refine intervalIntegral.integral_nonneg hrC.le fun ρ hρ ↦ ?_
    exact mul_nonneg (mul_nonneg (thzDistPDF_nonneg net hpos hρ.1)
      (thzAssocProbDisc_nonneg net hpos ρ)) (thzLinkSuccessProb_nonneg net ρ)
  rw [Measure.real_def, heq, hcongr,
    polar_lintegral_withDensity_closedBall (continuous_thzThinnedDensityCov net hpos)
      (thzThinnedDensity_nonnegCov net hpos) hg_cont hg_nn hg_int hrC,
    thz_polar_kernel_eq, ENNReal.toReal_ofReal hnn_int]

/-- **Theorem 1 (finite-disc model, Eq. (21) conditioned on $\mathcal{C}(x_D, R_C)$)**: for
independent marked RF and THz Poisson point processes restricted to $\mathcal{C}(x_D, R_C)$, the
HRS coverage probability equals `hrsCoverageDisc net`. -/
theorem hrsCoverageEvent_real_eq_disc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {mRF mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    (hind : IndepFun mRF mTHz P) :
    P.real {ω | hrsCoverageEvent net
        (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} =
      hrsCoverageDisc net := by
  let ERF : Set Ω := {ω | hrsRFCoveredOn net Set.univ
    (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))}
  let ETHz : Set Ω := {ω | hrsTHzCoveredOn net Set.univ
    (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))}
  have hunion : {ω | hrsCoverageEvent net
      (rfReliableMarked net (mRF ω)) (thzReliableMarked net (mTHz ω))} = ERF ∪ ETHz := by
    ext ω
    simp only [ERF, ETHz, mem_ofPred_eq, mem_union, hrsCoverageEvent_def, hrsCoverageEventOn_def]
  have hdisj : Disjoint ERF ETHz := Set.disjoint_left.mpr fun ω h1 h2 ↦
    disjoint_hrsRFCoveredOn_hrsTHzCoveredOn net hpos Set.univ _ _ ⟨h1, h2⟩
  obtain ⟨hnmTHz, _⟩ := hrsTHzCoveredOn_ennreal_eq hpos measurableSet_closedBall hmRF hmTHz hind
  rw [hunion, Measure.real_def, measure_union₀ hnmTHz hdisj.aedisjoint,
    ENNReal.toReal_add (measure_ne_top P ERF) (measure_ne_top P ETHz),
    ← Measure.real_def, ← Measure.real_def,
    hrsRFCovered_real_eq_disc hpos hmRF hmTHz hind,
    hrsTHzCovered_real_eq_disc hpos hmRF hmTHz hind,
    hrsCoverageDisc_def]

end Papers.arxiv_2303_10021
