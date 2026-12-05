module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengying Lou, Baha Eddine Youcef Belmekki, and Mohamed-Slim Alouini, "Coverage Analysis of
Hybrid RF/THz Networks With Best Relay Selection", arXiv:2303.10021 (v1),
https://arxiv.org/abs/2303.10021. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_10021.ChannelModel
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.PointProcess.Poisson.Acceptance
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Nearest-Relay Distance Distributions and Point-Process Thinning

This module establishes the independent thinning laws for the reliable RF and THz relay point
processes (`rfReliableMarked`, `thzReliableMarked`, and `reliableLocations`), proves the
polar-coordinate evaluation of the thinned spatial intensities `rfThinnedIntensityOn` and
`thzThinnedIntensityOn` on discs $\mathcal{C}(x_D, r)$, characterizes the nearest-relay distance
event `ENNReal.ofReal r < nearestRelayDist Φ` in terms of void counts on `Metric.closedBall 0 r`,
and proves Lemmas 1 and 2 of the paper in both the whole-plane ($\mathbb{R}^2$) and finite-disc
($\mathcal{C}(x_D, R_C)$) models, together with differentiability, improper integrability, and an
explicit counterexample for the typographical `ρ` variable in Eq. (6) (`\label{PDF of RF}`).

## Main declarations

- `Papers.«arxiv-2303.10021».rfThinnedIntensityOn`,
  `Papers.«arxiv-2303.10021».thzThinnedIntensityOn`: thinned spatial intensity measures
  restricted to a set $S \subseteq \mathbb{R}^2$.
- `Papers.«arxiv-2303.10021».isPoissonRandomMeasure_rfReliableMarked`,
  `Papers.«arxiv-2303.10021».isPoissonRandomMeasure_thzReliableMarked`,
  `Papers.«arxiv-2303.10021».isPoissonRandomMeasure_reliableLocations_rf`,
  `Papers.«arxiv-2303.10021».isPoissonRandomMeasure_reliableLocations_thz`: thinning theorems
  for the reliable marked point processes and their planar projections.
- `Papers.«arxiv-2303.10021».rfThinnedIntensityOn_univ_closedBall`,
  `Papers.«arxiv-2303.10021».rfThinnedIntensityOn_disc_closedBall`,
  `Papers.«arxiv-2303.10021».thzThinnedIntensityOn_univ_closedBall`,
  `Papers.«arxiv-2303.10021».thzThinnedIntensityOn_disc_closedBall`,
  `Papers.«arxiv-2303.10021».ofReal_lt_nearestRelayDist_iff`: polar-coordinate intensity
  evaluation and nearest-relay void characterization.
- `Papers.«arxiv-2303.10021».rfNearestDist_ccdf_wholePlane`,
  `Papers.«arxiv-2303.10021».rfNearestDist_ccdf_disc`,
  `Papers.«arxiv-2303.10021».thzNearestDist_ccdf_wholePlane`,
  `Papers.«arxiv-2303.10021».thzNearestDist_ccdf_disc`,
  `Papers.«arxiv-2303.10021».neg_deriv_rfDistCCDF`,
  `Papers.«arxiv-2303.10021».neg_deriv_thzDistCCDF`: Lemmas 1 and 2 (nearest-relay distance
  CCDFs and PDFs as negative derivatives).
- `Papers.«arxiv-2303.10021».literal_eq6_pdf_ne_rfDistPDF`: counterexample showing the
  typographical `ρ` inside the outer angular integral of Eq. (6) disagrees with `-deriv rfDistCCDF`.

## Source correspondence

- `main.tex` (`arXiv:2303.10021v1`), Section III:
  Lemma 1 (`\label{lemma1}`, Eqs. (5)--(6), thinning Eqs. (7)--(10)) and Lemma 2
  (`\label{lemma3}`, Eqs. (11)--(14)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2303_10021

/-! ### Thinned spatial intensity measures -/

/-- Effective spatial intensity measure of reliable RF relays restricted to
$S \subseteq \mathbb{R}^2$. -/
def rfThinnedIntensityOn (net : HybridRelayNetwork) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.withDensity fun x ↦ ENNReal.ofReal (rfThinnedDensity net x)).restrict S

/-- Unfolding lemma for `rfThinnedIntensityOn`. -/
theorem rfThinnedIntensityOn_def (net : HybridRelayNetwork)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    rfThinnedIntensityOn net S =
      (volume.withDensity fun x ↦ ENNReal.ofReal (rfThinnedDensity net x)).restrict S := by
  rfl

/-- Effective spatial intensity measure of reliable THz relays restricted to
$S \subseteq \mathbb{R}^2$. -/
def thzThinnedIntensityOn (net : HybridRelayNetwork) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.withDensity fun x ↦ ENNReal.ofReal (thzThinnedDensity net x)).restrict S

/-- Unfolding lemma for `thzThinnedIntensityOn`. -/
theorem thzThinnedIntensityOn_def (net : HybridRelayNetwork)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    thzThinnedIntensityOn net S =
      (volume.withDensity fun x ↦ ENNReal.ofReal (thzThinnedDensity net x)).restrict S := by
  rfl

/-! ### Helper regularity, bounds, and Euclidean measure lemmas -/

private def euclideanTwoEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_euclideanTwoEquiv :
    MeasurePreserving euclideanTwoEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma euclideanTwoEquiv_polarCoord_symm (ρ θ : ℝ) :
    euclideanTwoEquiv (polarCoord.symm (ρ, θ)) = polarPoint ρ θ := by
  ext i
  fin_cases i
  · change ρ * Real.cos θ = (polarPoint ρ θ) 0
    rw [polarPoint_def]
    rfl
  · change ρ * Real.sin θ = (polarPoint ρ θ) 1
    rw [polarPoint_def]
    rfl

private lemma continuous_polarPoint : Continuous fun p : ℝ × ℝ ↦ polarPoint p.1 p.2 := by
  have hcomp : (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 * Real.cos p.2
        else p.1 * Real.sin p.2) := by
    ext p i
    fin_cases i <;> rw [polarPoint_def] <;> rfl
  rw [hcomp]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

private lemma volume_euclideanTwo_singleton (x : EuclideanSpace ℝ (Fin 2)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x} = 0 := by
  rw [← measurePreserving_euclideanTwoEquiv.map_eq,
    Measure.map_apply euclideanTwoEquiv.measurable (measurableSet_singleton x)]
  have hpre : euclideanTwoEquiv ⁻¹' {x} =
      {(euclideanTwoEquiv.symm x).1} ×ˢ {(euclideanTwoEquiv.symm x).2} := by
    ext ⟨u, v⟩
    simp only [mem_preimage, mem_singleton_iff, mem_prod]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h1, h2⟩
      have hp : (u, v) = euclideanTwoEquiv.symm x := Prod.ext h1 h2
      rw [hp, euclideanTwoEquiv.apply_symm_apply]
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma continuous_rfThinnedDensity (net : HybridRelayNetwork) (hpos : net.Positive) :
    Continuous (rfThinnedDensity net) := by
  have hβ : 0 < net.rf.beta :=
    (RFParams.positive_iff net.rf).mp ((HybridRelayNetwork.positive_iff net).mp hpos).1 |>.2.2.2.1
  rw [funext (rfThinnedDensity_def net)]
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  exact (continuous_const.mul
    ((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hβ.le)).div_const _

private lemma continuous_thzThinnedDensity (net : HybridRelayNetwork) (hpos : net.Positive) :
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

private lemma rfThinnedDensity_nonneg (net : HybridRelayNetwork) (hpos : net.Positive)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rfThinnedDensity net x := by
  have hd : 0 ≤ net.rf.density :=
    (RFParams.positive_iff net.rf).mp ((HybridRelayNetwork.positive_iff net).mp hpos).1
      |>.2.2.2.2.2.2
  rw [rfThinnedDensity_def]
  exact mul_nonneg hd (Real.exp_nonneg _)

private lemma rfThinnedDensity_le_density (net : HybridRelayNetwork) (hpos : net.Positive)
    (x : EuclideanSpace ℝ (Fin 2)) : rfThinnedDensity net x ≤ net.rf.density := by
  rcases (HybridRelayNetwork.positive_iff net).mp hpos with ⟨hrf, _, _, _, hyTh⟩
  rcases (RFParams.positive_iff net.rf).mp hrf with ⟨heps, hgain, _, _, hbw, hnoise, hd⟩
  have hgam : 0 < net.rf.gamma := net.rf.gamma_pos hrf
  have hτ : 0 < rateThreshold net.rf.bw net.yTh := rateThreshold_pos hbw hyTh
  rw [rfThinnedDensity_def]
  refine mul_le_of_le_one_right hd (Real.exp_le_one_iff.mpr ?_)
  have hnum : 0 ≤ rateThreshold net.rf.bw net.yTh * net.rf.noise *
      (dist x (sourceLoc net.rSD)) ^ net.rf.beta :=
    mul_nonneg (mul_nonneg hτ.le hnoise.le) (Real.rpow_nonneg dist_nonneg _)
  have hden : 0 < net.rf.eps * net.rf.gain * net.rf.gamma := by positivity
  rw [neg_mul, neg_mul, neg_div, neg_nonpos]
  exact div_nonneg hnum hden.le

private lemma thzThinnedDensity_nonneg (net : HybridRelayNetwork) (hpos : net.Positive)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ thzThinnedDensity net x := by
  have hd : 0 ≤ net.thz.density :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.2.2.2.2
  rw [thzThinnedDensity_def]
  exact mul_nonneg hd (Real.regularizedUpperGamma_nonneg _ _)

private lemma thzThinnedDensity_le_density (net : HybridRelayNetwork) (hpos : net.Positive)
    (x : EuclideanSpace ℝ (Fin 2)) : thzThinnedDensity net x ≤ net.thz.density := by
  have hd : 0 ≤ net.thz.density :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.2.2.2.2
  rw [thzThinnedDensity_def]
  exact mul_le_of_le_one_right hd (Real.regularizedUpperGamma_le_one _ _)

/-- Continuity of `(ρ, θ) ↦ rfThinnedDensityPolar net ρ θ` on `ℝ × ℝ`. -/
theorem continuous_rfThinnedDensityPolar (net : HybridRelayNetwork) (hpos : net.Positive) :
    Continuous fun p : ℝ × ℝ ↦ rfThinnedDensityPolar net p.1 p.2 := by
  have heq : (fun p : ℝ × ℝ ↦ rfThinnedDensityPolar net p.1 p.2) =
      fun p ↦ rfThinnedDensity net (polarPoint p.1 p.2) := by
    ext p
    exact (rfThinnedDensity_polarPoint net p.1 p.2).symm
  rw [heq]
  exact (continuous_rfThinnedDensity net hpos).comp continuous_polarPoint

/-- Continuity of `(ρ, θ) ↦ thzThinnedDensityPolar net ρ θ` on `ℝ × ℝ`. -/
theorem continuous_thzThinnedDensityPolar (net : HybridRelayNetwork) (hpos : net.Positive) :
    Continuous fun p : ℝ × ℝ ↦ thzThinnedDensityPolar net p.1 p.2 := by
  have heq : (fun p : ℝ × ℝ ↦ thzThinnedDensityPolar net p.1 p.2) =
      fun p ↦ thzThinnedDensity net (polarPoint p.1 p.2) := by
    ext p
    exact (thzThinnedDensity_polarPoint net p.1 p.2).symm
  rw [heq]
  exact (continuous_thzThinnedDensity net hpos).comp continuous_polarPoint

/-- Finiteness on compact sets for `rfThinnedIntensityOn net S`. -/
theorem isFiniteMeasureOnCompacts_rfThinnedIntensityOn (net : HybridRelayNetwork)
    (hpos : net.Positive) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsFiniteMeasureOnCompacts (rfThinnedIntensityOn net S) := by
  rw [rfThinnedIntensityOn_def]
  have hle : volume.withDensity (fun x ↦ ENNReal.ofReal (rfThinnedDensity net x)) ≤
      ENNReal.ofReal net.rf.density • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [withDensity_apply _ hA, smul_apply, smul_eq_mul, ← setLIntegral_const]
    exact setLIntegral_mono_ae (by fun_prop)
      (Eventually.of_forall fun x _ ↦
        ENNReal.ofReal_le_ofReal (rfThinnedDensity_le_density net hpos x))
  refine ⟨fun K hK ↦ (Measure.restrict_le_self.trans hle K).trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- Finiteness on compact sets for `thzThinnedIntensityOn net S`. -/
theorem isFiniteMeasureOnCompacts_thzThinnedIntensityOn (net : HybridRelayNetwork)
    (hpos : net.Positive) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsFiniteMeasureOnCompacts (thzThinnedIntensityOn net S) := by
  rw [thzThinnedIntensityOn_def]
  have hle : volume.withDensity (fun x ↦ ENNReal.ofReal (thzThinnedDensity net x)) ≤
      ENNReal.ofReal net.thz.density • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [withDensity_apply _ hA, smul_apply, smul_eq_mul, ← setLIntegral_const]
    exact setLIntegral_mono_ae (by fun_prop)
      (Eventually.of_forall fun x _ ↦
        ENNReal.ofReal_le_ofReal (thzThinnedDensity_le_density net hpos x))
  refine ⟨fun K hK ↦ (Measure.restrict_le_self.trans hle K).trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- Sigma-finiteness of `rfThinnedIntensityOn net S`. -/
theorem sigmaFinite_rfThinnedIntensityOn (net : HybridRelayNetwork) (hpos : net.Positive)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    SigmaFinite (rfThinnedIntensityOn net S) :=
  let _ := isFiniteMeasureOnCompacts_rfThinnedIntensityOn net hpos S
  inferInstance

/-- Sigma-finiteness of `thzThinnedIntensityOn net S`. -/
theorem sigmaFinite_thzThinnedIntensityOn (net : HybridRelayNetwork) (hpos : net.Positive)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    SigmaFinite (thzThinnedIntensityOn net S) :=
  let _ := isFiniteMeasureOnCompacts_thzThinnedIntensityOn net hpos S
  inferInstance

/-! ### Thinning of the marked RF and THz Poisson point processes -/

private def swapMarkEquiv :
    EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ≃ᵐ (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun q := (q.1.1, q.2, q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  measurable_invFun :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))

private lemma measure_map_swapMarkEquiv_prod {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν₁ : Measure β) (ν₂ : Measure γ)
    [SigmaFinite μ] [SigmaFinite ν₁] [SigmaFinite ν₂] :
    (μ.prod (ν₁.prod ν₂)).map (fun p : α × β × γ ↦ ((p.1, p.2.2), p.2.1)) =
      (μ.prod ν₂).prod ν₁ := by
  let e1 : α × β × γ → α × γ × β := Prod.map id Prod.swap
  let e2 : α × γ × β → (α × γ) × β := MeasurableEquiv.prodAssoc.symm
  have heq : (fun p : α × β × γ ↦ ((p.1, p.2.2), p.2.1)) = e2 ∘ e1 := by
    ext ⟨x, b, c⟩ <;> rfl
  rw [heq, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap measurable_swap)]
  have h1 : (μ.prod (ν₁.prod ν₂)).map e1 = μ.prod (ν₂.prod ν₁) := by
    dsimp [e1]
    rw [← Measure.map_prod_map μ (ν₁.prod ν₂) measurable_id measurable_swap, Measure.map_id,
      Measure.prod_swap]
  rw [h1, ← Measure.prodAssoc_prod (μ := μ) (ν := ν₂) (τ := ν₁),
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable]
  simp

private lemma withDensity_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {f : α → ℝ≥0∞} (hf : Measurable f) (hσ : SigmaFinite (μ.withDensity f)) :
    (μ.prod ν).withDensity (fun p ↦ f p.1) = (μ.withDensity f).prod ν := by
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [withDensity_apply _ (hs.prod ht), withDensity_apply _ hs,
    setLIntegral_prod (fun p : α × β ↦ f p.1) (hf.comp measurable_fst).aemeasurable]
  refine Eq.trans ?_ (lintegral_mul_const (μ := μ.restrict s) (ν t) hf)
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  simp only [setLIntegral_const]

private lemma sigmaFinite_smul_volume_restrict (c : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    SigmaFinite
      ((ENNReal.ofReal c • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict S) := by
  have _ : IsFiniteMeasureOnCompacts
      ((ENNReal.ofReal c • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict S) := by
    refine ⟨fun K hK ↦ (Measure.restrict_le_self K).trans_lt ?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  infer_instance

/-- Measurability of the RF source-decoding acceptance region `rfAcceptSet net`. -/
theorem measurableSet_rfAcceptSet (net : HybridRelayNetwork) :
    MeasurableSet (rfAcceptSet net) := by
  have heq : rfAcceptSet net =
      {p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ | p.1 = sourceLoc net.rSD}ᶜ ∩
        {p | rateThreshold net.rf.bw net.yTh <
          net.rf.snr (dist p.1 (sourceLoc net.rSD)) p.2.1} := by
    ext p
    simp [rfAcceptSet_def]
  have hclosed : IsClosed
      {p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ | p.1 = sourceLoc net.rSD} :=
    isClosed_eq continuous_fst continuous_const
  rw [heq]
  refine hclosed.measurableSet.compl.inter ?_
  refine measurableSet_lt measurable_const ?_
  have hsnr : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      net.rf.snr (dist p.1 (sourceLoc net.rSD)) p.2.1) =
      fun p ↦ net.rf.eps * net.rf.gain * net.rf.gamma *
        (dist p.1 (sourceLoc net.rSD)) ^ (-net.rf.beta) * p.2.1 / net.rf.noise := by
    ext p
    exact RFParams.snr_def _ _ _
  rw [hsnr]
  refine ((((continuous_fst.dist continuous_const).measurable.pow_const (-net.rf.beta)).const_mul
    _).mul (measurable_fst.comp measurable_snd)).div_const _

/-- Measurability of the THz source-decoding acceptance region `thzAcceptSet net`. -/
theorem measurableSet_thzAcceptSet (net : HybridRelayNetwork) :
    MeasurableSet (thzAcceptSet net) := by
  have heq : thzAcceptSet net =
      {p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ | p.1 = sourceLoc net.rSD}ᶜ ∩
        {p | rateThreshold net.thz.bw net.yTh <
          net.thz.snr (dist p.1 (sourceLoc net.rSD)) p.2.1} := by
    ext p
    simp [thzAcceptSet_def]
  have hclosed : IsClosed
      {p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ | p.1 = sourceLoc net.rSD} :=
    isClosed_eq continuous_fst continuous_const
  rw [heq]
  refine hclosed.measurableSet.compl.inter ?_
  refine measurableSet_lt measurable_const ?_
  have hsnr : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      net.thz.snr (dist p.1 (sourceLoc net.rSD)) p.2.1) =
      fun p ↦ net.thz.eps * net.thz.gain * net.thz.gamma *
        Real.exp (-net.thz.beta * dist p.1 (sourceLoc net.rSD)) * p.2.1 /
        (net.thz.noise * (dist p.1 (sourceLoc net.rSD)) ^ 2) := by
    ext p
    exact THzParams.snr_def _ _ _
  rw [hsnr]
  fun_prop

private lemma map_fst_restrict_swap_eq (m : Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    {A : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)} (hA : MeasurableSet A) :
    (m.restrict A).map (fun p ↦ (p.1, p.2.2)) =
      ((m.map swapMarkEquiv).restrict (swapMarkEquiv.symm ⁻¹' A)).map Prod.fst := by
  ext s hs
  have hA' : MeasurableSet (swapMarkEquiv.symm ⁻¹' A) := swapMarkEquiv.symm.measurable hA
  have hproj : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_apply hproj hs, Measure.restrict_apply (hproj hs),
    Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
    Measure.map_apply swapMarkEquiv.measurable ((measurable_fst hs).inter hA')]
  congr 1

/-- Independent thinning for the marked RF Poisson point process: `rfReliableMarked net (mRF ω)`
is a Poisson random measure with intensity `(rfThinnedIntensityOn net S).prod rfFadingMeasure`. -/
theorem isPoissonRandomMeasure_rfReliableMarked {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mRF : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net S)) :
    IsPoissonRandomMeasure P (fun ω ↦ rfReliableMarked net (mRF ω))
      ((rfThinnedIntensityOn net S).prod rfFadingMeasure) := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (ENNReal.ofReal net.rf.density • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict S
  have hμ₀_sf : SigmaFinite μ₀ := sigmaFinite_smul_volume_restrict net.rf.density S
  have hmap : IsPoissonRandomMeasure P (fun ω ↦ (mRF ω).map swapMarkEquiv)
      ((μ₀.prod rfFadingMeasure).prod rfFadingMeasure) := by
    have hmp := hmRF.map swapMarkEquiv.measurable
    have heq : (⇑swapMarkEquiv : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → _) =
        fun p ↦ ((p.1, p.2.2), p.2.1) := rfl
    rwa [rfMarkedIntensityOn_def, heq,
      measure_map_swapMarkEquiv_prod μ₀ rfFadingMeasure rfFadingMeasure] at hmp
  let A' : Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ) :=
    swapMarkEquiv.symm ⁻¹' rfAcceptSet net
  have hA' : MeasurableSet A' := swapMarkEquiv.symm.measurable (measurableSet_rfAcceptSet net)
  have hacc := hmap.acceptance hA'
  have hfun : (fun ω ↦ (((mRF ω).map swapMarkEquiv).restrict A').map Prod.fst) =
      fun ω ↦ rfReliableMarked net (mRF ω) := by
    ext ω s
    rw [rfReliableMarked_def, map_fst_restrict_swap_eq (mRF ω) (measurableSet_rfAcceptSet net)]
  rw [hfun] at hacc
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    rfFadingMeasure (Prod.mk (x, (0 : ℝ)) ⁻¹' A')
  have hφ_meas : Measurable φ :=
    (measurable_measure_prodMk_left hA').comp (measurable_id.prodMk measurable_const)
  have hsec : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ rfFadingMeasure (Prod.mk p ⁻¹' A')) =
      fun p ↦ φ p.1 := by
    ext ⟨x, g₂⟩
    dsimp [φ, A', swapMarkEquiv]
    simp [rfAcceptSet_def]
  have hμ₀_φ : μ₀.withDensity φ = rfThinnedIntensityOn net S := by
    ext A hA
    rw [withDensity_apply _ hA, rfThinnedIntensityOn_def, Measure.restrict_apply hA,
      withDensity_apply _ (hA.inter hS)]
    dsimp [μ₀]
    rw [Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure,
      Measure.restrict_restrict hA, smul_eq_mul, ← lintegral_const_mul _ hφ_meas]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    have hne_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ≠ sourceLoc net.rSD := by
      rw [ae_iff]
      have hsub : {x : EuclideanSpace ℝ (Fin 2) | ¬x ≠ sourceLoc net.rSD} =
          {sourceLoc net.rSD} := by
        ext x
        simp
      rw [hsub, volume_euclideanTwo_singleton]
    filter_upwards [hne_ae] with x hx_ne
    have hset : Prod.mk (x, (0 : ℝ)) ⁻¹' A' =
        {g : ℝ | rateThreshold net.rf.bw net.yTh < net.rf.snr (dist x (sourceLoc net.rSD)) g} := by
      ext g
      simp [A', swapMarkEquiv, rfAcceptSet_def, hx_ne]
    have hφ_eq : φ x = ENNReal.ofReal (rfFadingMeasure.real
        {g : ℝ | rateThreshold net.rf.bw net.yTh < net.rf.snr (dist x (sourceLoc net.rSD)) g}) := by
      dsimp [φ]
      rw [hset, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hd : 0 ≤ net.rf.density :=
      (RFParams.positive_iff net.rf).mp ((HybridRelayNetwork.positive_iff net).mp hpos).1
        |>.2.2.2.2.2.2
    rw [hφ_eq, ← ENNReal.ofReal_mul hd, rfThinnedDensity_eq_density_mul_measureReal hpos hx_ne]
  have hσ : SigmaFinite (rfThinnedIntensityOn net S) := sigmaFinite_rfThinnedIntensityOn net hpos S
  rwa [hsec, withDensity_fst_prod μ₀ rfFadingMeasure hφ_meas (hμ₀_φ ▸ hσ), hμ₀_φ] at hacc

/-- Independent thinning for the marked THz Poisson point process: `thzReliableMarked net (mTHz ω)`
is a Poisson random measure with intensity
`(thzThinnedIntensityOn net S).prod (thzFadingMeasure net.thz.alpha net.thz.mu)`. -/
theorem isPoissonRandomMeasure_thzReliableMarked {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net S)) :
    IsPoissonRandomMeasure P (fun ω ↦ thzReliableMarked net (mTHz ω))
      ((thzThinnedIntensityOn net S).prod (thzFadingMeasure net.thz.alpha net.thz.mu)) := by
  have hμ : 0 < net.thz.mu :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.2.1
  have _ : IsProbabilityMeasure (thzFadingMeasure net.thz.alpha net.thz.mu) :=
    isProbabilityMeasure_thzFadingMeasure hμ
  let ν := thzFadingMeasure net.thz.alpha net.thz.mu
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (ENNReal.ofReal net.thz.density • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict S
  have hμ₀_sf : SigmaFinite μ₀ := sigmaFinite_smul_volume_restrict net.thz.density S
  have hmap : IsPoissonRandomMeasure P (fun ω ↦ (mTHz ω).map swapMarkEquiv)
      ((μ₀.prod ν).prod ν) := by
    have hmp := hmTHz.map swapMarkEquiv.measurable
    have heq : (⇑swapMarkEquiv : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → _) =
        fun p ↦ ((p.1, p.2.2), p.2.1) := rfl
    rwa [thzMarkedIntensityOn_def, heq, measure_map_swapMarkEquiv_prod μ₀ ν ν] at hmp
  let A' : Set ((EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ) :=
    swapMarkEquiv.symm ⁻¹' thzAcceptSet net
  have hA' : MeasurableSet A' := swapMarkEquiv.symm.measurable (measurableSet_thzAcceptSet net)
  have hacc := hmap.acceptance hA'
  have hfun : (fun ω ↦ (((mTHz ω).map swapMarkEquiv).restrict A').map Prod.fst) =
      fun ω ↦ thzReliableMarked net (mTHz ω) := by
    ext ω s
    rw [thzReliableMarked_def, map_fst_restrict_swap_eq (mTHz ω) (measurableSet_thzAcceptSet net)]
  rw [hfun] at hacc
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦ ν (Prod.mk (x, (0 : ℝ)) ⁻¹' A')
  have hφ_meas : Measurable φ :=
    (measurable_measure_prodMk_left hA').comp (measurable_id.prodMk measurable_const)
  have hsec : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ν (Prod.mk p ⁻¹' A')) =
      fun p ↦ φ p.1 := by
    ext ⟨x, g₂⟩
    dsimp [φ, A', swapMarkEquiv]
    simp [thzAcceptSet_def]
  have hμ₀_φ : μ₀.withDensity φ = thzThinnedIntensityOn net S := by
    ext A hA
    rw [withDensity_apply _ hA, thzThinnedIntensityOn_def, Measure.restrict_apply hA,
      withDensity_apply _ (hA.inter hS)]
    dsimp [μ₀]
    rw [Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure,
      Measure.restrict_restrict hA, smul_eq_mul, ← lintegral_const_mul _ hφ_meas]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    have hne_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ≠ sourceLoc net.rSD := by
      rw [ae_iff]
      have hsub : {x : EuclideanSpace ℝ (Fin 2) | ¬x ≠ sourceLoc net.rSD} =
          {sourceLoc net.rSD} := by
        ext x
        simp
      rw [hsub, volume_euclideanTwo_singleton]
    filter_upwards [hne_ae] with x hx_ne
    have hset : Prod.mk (x, (0 : ℝ)) ⁻¹' A' =
        {g : ℝ | rateThreshold net.thz.bw net.yTh <
          net.thz.snr (dist x (sourceLoc net.rSD)) g} := by
      ext g
      simp [A', swapMarkEquiv, thzAcceptSet_def, hx_ne]
    have hφ_eq : φ x = ENNReal.ofReal (ν.real
        {g : ℝ | rateThreshold net.thz.bw net.yTh <
          net.thz.snr (dist x (sourceLoc net.rSD)) g}) := by
      dsimp [φ]
      rw [hset, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hd : 0 ≤ net.thz.density :=
      (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
        |>.2.2.2.2.2.2.2.2
    rw [hφ_eq, ← ENNReal.ofReal_mul hd, thzThinnedDensity_eq_density_mul_measureReal hpos hx_ne]
  have hσ : SigmaFinite (thzThinnedIntensityOn net S) :=
    sigmaFinite_thzThinnedIntensityOn net hpos S
  rwa [hsec, withDensity_fst_prod μ₀ ν hφ_meas (hμ₀_φ ▸ hσ), hμ₀_φ] at hacc

/-- The planar locations of reliable RF relays form a Poisson random measure with intensity
`rfThinnedIntensityOn net S`. -/
theorem isPoissonRandomMeasure_reliableLocations_rf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mRF : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net S)) :
    IsPoissonRandomMeasure P (fun ω ↦ reliableLocations (rfReliableMarked net (mRF ω)))
      (rfThinnedIntensityOn net S) := by
  have hmp := (isPoissonRandomMeasure_rfReliableMarked hpos hS hmRF).map measurable_fst
  have hfst : ((rfThinnedIntensityOn net S).prod rfFadingMeasure).map Prod.fst =
      rfThinnedIntensityOn net S := by
    change ((rfThinnedIntensityOn net S).prod rfFadingMeasure).fst = rfThinnedIntensityOn net S
    simp [Measure.fst_prod]
  simpa only [reliableLocations_def, hfst] using hmp

/-- The planar locations of reliable THz relays form a Poisson random measure with intensity
`thzThinnedIntensityOn net S`. -/
theorem isPoissonRandomMeasure_reliableLocations_thz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net S)) :
    IsPoissonRandomMeasure P (fun ω ↦ reliableLocations (thzReliableMarked net (mTHz ω)))
      (thzThinnedIntensityOn net S) := by
  have hμ : 0 < net.thz.mu :=
    (THzParams.positive_iff net.thz).mp ((HybridRelayNetwork.positive_iff net).mp hpos).2.1
      |>.2.2.2.2.2.1
  have _ : IsProbabilityMeasure (thzFadingMeasure net.thz.alpha net.thz.mu) :=
    isProbabilityMeasure_thzFadingMeasure hμ
  have hmp := (isPoissonRandomMeasure_thzReliableMarked hpos hS hmTHz).map measurable_fst
  have hfst : ((thzThinnedIntensityOn net S).prod (thzFadingMeasure net.thz.alpha net.thz.mu)).map
      Prod.fst = thzThinnedIntensityOn net S := by
    change ((thzThinnedIntensityOn net S).prod (thzFadingMeasure net.thz.alpha net.thz.mu)).fst =
      thzThinnedIntensityOn net S
    simp [Measure.fst_prod]
  simpa only [reliableLocations_def, hfst] using hmp

/-! ### Polar-coordinate evaluation of thinned intensities -/

private lemma intervalIntegral_polar_periodic (g : ℝ → ℝ)
    (hg_per : Function.Periodic g (2 * π)) :
    ∫ θ in Ioo (-π) π, g θ = ∫ θ in (0 : ℝ)..(2 * π), g θ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hπ : ∫ θ in (-π)..π, g θ = ∫ θ in (-π)..((-π) + 2 * π), g θ := by
    rw [show (-π : ℝ) + 2 * π = π by ring]
  rw [hπ, hg_per.intervalIntegral_add_eq (-π) 0, zero_add]

private lemma polar_closedBall_withDensity_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 ≤ r) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (Metric.closedBall 0 r) =
      ENNReal.ofReal (∫ ρ in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..(2 * π), f (polarPoint ρ θ) * ρ) := by
  rw [withDensity_apply _ measurableSet_closedBall, ← lintegral_indicator measurableSet_closedBall]
  rw [← measurePreserving_euclideanTwoEquiv.lintegral_comp_emb
      euclideanTwoEquiv.measurableEmbedding]
  rw [← lintegral_comp_polarCoord_symm]
  have hpt (p : ℝ × ℝ) : euclideanTwoEquiv (polarCoord.symm p) = polarPoint p.1 p.2 :=
    euclideanTwoEquiv_polarCoord_symm p.1 p.2
  simp_rw [hpt]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hzero : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 0).indicator
          (fun x ↦ ENNReal.ofReal (f x)) (polarPoint p.1 p.2))
        (fun _ ↦ (0 : ℝ≥0∞)) polarCoord.target := by
      rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
      have hnot : polarPoint ρ θ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 0 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_polarPoint, abs_of_pos hρ]
        exact not_le_of_gt hρ
      dsimp only
      rw [indicator_of_notMem hnot, smul_zero]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hzero, lintegral_zero,
      intervalIntegral.integral_same, ENNReal.ofReal_zero]
  · let T : Set (ℝ × ℝ) := Ioc (0 : ℝ) r ×ˢ Ioo (-π) π
    have hT_meas : MeasurableSet T := measurableSet_Ioc.prod measurableSet_Ioo
    have heq : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).indicator
            (fun x ↦ ENNReal.ofReal (f x)) (polarPoint p.1 p.2))
        (T.indicator fun p ↦ ENNReal.ofReal (f (polarPoint p.1 p.2) * p.1)) polarCoord.target := by
      rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
      have hmem : polarPoint ρ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ↔ ρ ≤ r := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_polarPoint, abs_of_pos hρ]
      dsimp only
      by_cases hρr : ρ ≤ r
      · have hpT : (ρ, θ) ∈ T := ⟨⟨hρ, hρr⟩, hθ⟩
        rw [indicator_of_mem (hmem.mpr hρr), indicator_of_mem hpT, smul_eq_mul,
          ← ENNReal.ofReal_mul hρ.le, mul_comm]
      · have hpT : (ρ, θ) ∉ T := fun h ↦ hρr h.1.2
        rw [indicator_of_notMem (mt hmem.mp hρr), indicator_of_notMem hpT, smul_zero]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet heq,
      setLIntegral_indicator hT_meas, polarCoord_target,
      inter_eq_left.mpr (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl)]
    have hcont_int : Continuous fun p : ℝ × ℝ ↦ f (polarPoint p.1 p.2) * p.1 :=
      (hf_cont.comp continuous_polarPoint).mul continuous_fst
    have hint : IntegrableOn (fun p : ℝ × ℝ ↦ f (polarPoint p.1 p.2) * p.1) T :=
      (hcont_int.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    have hnn : ∀ᵐ p ∂volume.restrict T, 0 ≤ f (polarPoint p.1 p.2) * p.1 := by
      filter_upwards [ae_restrict_mem hT_meas] with p hp
      exact mul_nonneg (hf_nn _) hp.1.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint, ← intervalIntegral.integral_of_le hr]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    refine intervalIntegral_polar_periodic _ ?_
    intro θ
    have hpp : polarPoint ρ (θ + 2 * π) = polarPoint ρ θ := by
      rw [polarPoint_def, polarPoint_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
    dsimp
    rw [hpp]

/-- Exact polar-coordinate intensity on $\mathcal{C}(0, r)$ in the whole-plane RF model. -/
theorem rfThinnedIntensityOn_univ_closedBall (net : HybridRelayNetwork) (hpos : net.Positive)
    {r : ℝ} (hr : 0 ≤ r) :
    rfThinnedIntensityOn net Set.univ (Metric.closedBall 0 r) =
      ENNReal.ofReal (rfMeanCount net r) := by
  rw [rfThinnedIntensityOn_def, Measure.restrict_univ,
    polar_closedBall_withDensity_eq (continuous_rfThinnedDensity net hpos)
      (rfThinnedDensity_nonneg net hpos) hr,
    rfMeanCount_def]
  simp_rw [rfThinnedDensity_polarPoint]

/-- Exact polar-coordinate intensity on $\mathcal{C}(0, r)$ in the finite-disc RF model. -/
theorem rfThinnedIntensityOn_disc_closedBall (net : HybridRelayNetwork) (hpos : net.Positive)
    {r : ℝ} (hr : 0 ≤ r) :
    rfThinnedIntensityOn net (Metric.closedBall 0 net.rC) (Metric.closedBall 0 r) =
      ENNReal.ofReal (rfMeanCount net (min r net.rC)) := by
  have hrC : 0 < net.rC :=
    (HybridRelayNetwork.positive_iff net).mp hpos |>.2.2.2.1
  have hinter : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) net.rC =
      Metric.closedBall 0 (min r net.rC) := by
    ext x
    simp [Metric.mem_closedBall, le_min_iff]
  have h1 := rfThinnedIntensityOn_univ_closedBall net hpos (le_min hr hrC.le)
  rw [rfThinnedIntensityOn_def, Measure.restrict_univ] at h1
  rw [rfThinnedIntensityOn_def, Measure.restrict_apply measurableSet_closedBall, hinter, h1]

/-- Exact polar-coordinate intensity on $\mathcal{C}(0, r)$ in the whole-plane THz model. -/
theorem thzThinnedIntensityOn_univ_closedBall (net : HybridRelayNetwork) (hpos : net.Positive)
    {r : ℝ} (hr : 0 ≤ r) :
    thzThinnedIntensityOn net Set.univ (Metric.closedBall 0 r) =
      ENNReal.ofReal (thzMeanCount net r) := by
  rw [thzThinnedIntensityOn_def, Measure.restrict_univ,
    polar_closedBall_withDensity_eq (continuous_thzThinnedDensity net hpos)
      (thzThinnedDensity_nonneg net hpos) hr,
    thzMeanCount_def]
  simp_rw [thzThinnedDensity_polarPoint]

/-- Exact polar-coordinate intensity on $\mathcal{C}(0, r)$ in the finite-disc THz model. -/
theorem thzThinnedIntensityOn_disc_closedBall (net : HybridRelayNetwork) (hpos : net.Positive)
    {r : ℝ} (hr : 0 ≤ r) :
    thzThinnedIntensityOn net (Metric.closedBall 0 net.rC) (Metric.closedBall 0 r) =
      ENNReal.ofReal (thzMeanCount net (min r net.rC)) := by
  have hrC : 0 < net.rC :=
    (HybridRelayNetwork.positive_iff net).mp hpos |>.2.2.2.1
  have hinter : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) net.rC =
      Metric.closedBall 0 (min r net.rC) := by
    ext x
    simp [Metric.mem_closedBall, le_min_iff]
  have h1 := thzThinnedIntensityOn_univ_closedBall net hpos (le_min hr hrC.le)
  rw [thzThinnedIntensityOn_def, Measure.restrict_univ] at h1
  rw [thzThinnedIntensityOn_def, Measure.restrict_apply measurableSet_closedBall, hinter, h1]

/-! ### Nearest-relay distance and void equivalence -/

private lemma singleton_ne_zero_of_mem_support {Φ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsLocallyFiniteMeasure Φ] (hInt : Φ.IsIntegerValued)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Φ.support) : Φ {x} ≠ 0 := by
  intro hzero
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦ Metric.closedBall x ((1 : ℝ) / (n + 1))
  have hB0 : Φ (B 0) ≠ ∞ := (isCompact_closedBall x _).measure_lt_top.ne
  have hBm : ∀ n, MeasurableSet (B n) := fun _ ↦ measurableSet_closedBall
  have hBanti : Antitone B := fun m n hmn ↦ Metric.closedBall_subset_closedBall (by gcongr)
  have hBiInter : ⋂ n, B n = {x} := by
    ext y
    simp only [mem_iInter, B, Metric.mem_closedBall, mem_singleton_iff]
    constructor
    · intro hy
      by_contra hne
      have hd : 0 < dist y x := dist_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      have hle := hy n
      linarith
    · rintro rfl n
      rw [dist_self]
      positivity
  have htend : Tendsto (fun n ↦ Φ (B n)) atTop (𝓝 (Φ {x})) := by
    rw [← hBiInter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hBm n).nullMeasurableSet) hBanti ⟨0, hB0⟩
  rw [hzero] at htend
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds zero_lt_one)).exists
  have hlt : Φ (B n) < ∞ := lt_of_le_of_lt (measure_mono (hBanti (Nat.zero_le n))) hB0.lt_top
  obtain ⟨k, hk⟩ := hInt.exists_eq_natCast (hBm n) hlt
  rw [hk] at hn
  have hk1 : (k : ℝ≥0∞) < (1 : ℕ) := by simpa using hn
  have hk0 : k = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp hk1)
  have hBn0 : Φ (B n) = 0 := by simp [hk, hk0]
  have hball0 : Φ (Metric.ball x ((1 : ℝ) / (n + 1))) = 0 :=
    measure_mono_null Metric.ball_subset_closedBall hBn0
  have hnhds : Metric.ball x ((1 : ℝ) / (n + 1)) ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (by positivity)
  exact (Measure.notMem_support_iff_exists.mpr ⟨_, hnhds, hball0⟩) hx

/-- Equivalence between `ENNReal.ofReal r < nearestRelayDist Φ` and the void condition
`Φ (Metric.closedBall 0 r) = 0` for locally finite integer-valued point measures on
$\mathbb{R}^2$. -/
theorem ofReal_lt_nearestRelayDist_iff {Φ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsLocallyFiniteMeasure Φ] (hInt : Φ.IsIntegerValued) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal r < nearestRelayDist Φ ↔ Φ (Metric.closedBall 0 r) = 0 := by
  rw [nearestRelayDist_def]
  constructor
  · intro hlt
    by_contra hne
    obtain ⟨x, hxBall, hxSupp⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hne)
    have hle : sInf ((fun y : EuclideanSpace ℝ (Fin 2) ↦ edist y 0) '' Φ.support) ≤ edist x 0 :=
      sInf_le ⟨x, hxSupp, rfl⟩
    have hed : edist x 0 ≤ ENNReal.ofReal r := by
      rw [edist_dist, dist_zero_right]
      exact ENNReal.ofReal_le_ofReal
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hxBall)
    exact (lt_of_le_of_lt (hle.trans hed) hlt).false
  · intro hvoid
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Φ.support ∩ Metric.closedBall 0 (r + 1)
    by_cases hK : K.Nonempty
    · have hKcomp : IsCompact K := (isCompact_closedBall 0 (r + 1)).inter_left Φ.isClosed_support
      obtain ⟨x₀, hx₀K, hx₀min⟩ := hKcomp.exists_isMinOn hK continuous_norm.continuousOn
      have hx₀_supp : x₀ ∈ Φ.support := hx₀K.1
      have hsing : Φ {x₀} ≠ 0 := singleton_ne_zero_of_mem_support hInt hx₀_supp
      have hx₀_out : x₀ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := fun hmem ↦
        hsing (measure_mono_null (singleton_subset_iff.mpr hmem) hvoid)
      have hx₀_gt : r < ‖x₀‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_out
      let m : ℝ := min (r + 1) ‖x₀‖
      have hm_gt : r < m := lt_min (by linarith) hx₀_gt
      have hm_le : ENNReal.ofReal m ≤ sInf ((fun y : EuclideanSpace ℝ (Fin 2) ↦ edist y 0) ''
          Φ.support) := by
        refine le_sInf ?_
        rintro _ ⟨y, hySupp, rfl⟩
        dsimp
        rw [edist_dist, dist_zero_right]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hyBall : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + 1)
        · exact (min_le_right _ _).trans (hx₀min ⟨hySupp, hyBall⟩)
        · have hy_gt : r + 1 < ‖y‖ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hyBall
          exact (min_le_left _ _).trans hy_gt.le
      exact (ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hm_gt)).mpr hm_gt |>.trans_le hm_le
    · rw [not_nonempty_iff_eq_empty] at hK
      have hm_le : ENNReal.ofReal (r + 1) ≤
          sInf ((fun y : EuclideanSpace ℝ (Fin 2) ↦ edist y 0) '' Φ.support) := by
        refine le_sInf ?_
        rintro _ ⟨y, hySupp, rfl⟩
        dsimp
        rw [edist_dist, dist_zero_right]
        refine ENNReal.ofReal_le_ofReal ?_
        have hyBall : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + 1) := fun hmem ↦ by
          have : y ∈ K := ⟨hySupp, hmem⟩
          rw [hK] at this
          exact this
        have hy_gt : r + 1 < ‖y‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hyBall
        exact hy_gt.le
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith) |>.trans_le hm_le

/-! ### Lemmas 1 and 2: Nearest-relay distance CCDFs and PDFs -/

private lemma expNeg_ofReal_eq_ofReal_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  have h1 : ENNReal.ofReal x = (x.toNNReal : ℝ≥0∞) := rfl
  rw [h1, ENNReal.expNeg_coe]
  simp [Real.coe_toNNReal x hx]
  rfl

private lemma rfMeanCount_nonneg (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ rfMeanCount net r := by
  rw [rfMeanCount_def]
  refine intervalIntegral.integral_nonneg hr fun ρ hρ ↦ ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_
  rw [← rfThinnedDensity_polarPoint]
  exact mul_nonneg (rfThinnedDensity_nonneg net hpos _) hρ.1

private lemma thzMeanCount_nonneg (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ thzMeanCount net r := by
  rw [thzMeanCount_def]
  refine intervalIntegral.integral_nonneg hr fun ρ hρ ↦ ?_
  refine intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_
  rw [← thzThinnedDensity_polarPoint]
  exact mul_nonneg (thzThinnedDensity_nonneg net hpos _) hρ.1

/-- **Lemma 1 (CCDF, whole-plane model, ENNReal measure)**: tail probability of the nearest reliable
RF relay distance under `rfMarkedIntensityOn net Set.univ`. -/
theorem rfNearestDist_ennreal_ccdf_wholePlane {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mRF : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net Set.univ))
    {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ENNReal.ofReal r < nearestRelayDist (reliableLocations (rfReliableMarked net (mRF ω)))} =
      ENNReal.ofReal (rfDistCCDF net r) := by
  let N := fun ω ↦ reliableLocations (rfReliableMarked net (mRF ω))
  have hN : IsPoissonRandomMeasure P N (rfThinnedIntensityOn net Set.univ) :=
    isPoissonRandomMeasure_reliableLocations_rf hpos MeasurableSet.univ hmRF
  have _ : SigmaFinite (rfThinnedIntensityOn net Set.univ) :=
    sigmaFinite_rfThinnedIntensityOn net hpos Set.univ
  have _ : IsFiniteMeasureOnCompacts (rfThinnedIntensityOn net Set.univ) :=
    isFiniteMeasureOnCompacts_rfThinnedIntensityOn net hpos Set.univ
  have hae : {ω | ENNReal.ofReal r < nearestRelayDist (N ω)} =ᵐ[P]
      {ω | N ω (Metric.closedBall 0 r) = 0} := by
    filter_upwards [hN.ae_isLocallyFiniteMeasure, hN.ae_isIntegerValued] with ω hlf hint
    exact ofReal_lt_nearestRelayDist_iff hint hr
  rw [measure_congr hae, ← Measure.voidProb_def, hN.voidProb_eq measurableSet_closedBall,
    rfThinnedIntensityOn_univ_closedBall net hpos hr,
    expNeg_ofReal_eq_ofReal_exp_neg (rfMeanCount_nonneg net hpos hr), rfDistCCDF_def]

/-- **Lemma 1 (CCDF, whole-plane model)**:
$\mathbb{P}[R_{D,\mathrm{RF}} > r] = \overline{F}_{R_D,\mathrm{RF}}(r)$ for all $r \ge 0$. -/
theorem rfNearestDist_ccdf_wholePlane {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mRF : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net Set.univ))
    {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | ENNReal.ofReal r <
        nearestRelayDist (reliableLocations (rfReliableMarked net (mRF ω)))} =
      rfDistCCDF net r := by
  rw [Measure.real_def, rfNearestDist_ennreal_ccdf_wholePlane hpos hmRF hr,
    ENNReal.toReal_ofReal (by rw [rfDistCCDF_def]; exact (Real.exp_pos _).le)]

/-- **Lemma 1 (CCDF, finite-disc model, clipped radius)**: under deployment on
$\mathcal{C}(x_D, R_C)$, $\mathbb{P}[R_{D,\mathrm{RF}} > r] =
\overline{F}_{R_D,\mathrm{RF}}(\min(r, R_C))$ for all $r \ge 0$. -/
theorem rfNearestDist_ennreal_ccdf_disc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mRF : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ENNReal.ofReal r < nearestRelayDist (reliableLocations (rfReliableMarked net (mRF ω)))} =
      ENNReal.ofReal (rfDistCCDF net (min r net.rC)) := by
  let N := fun ω ↦ reliableLocations (rfReliableMarked net (mRF ω))
  have hN : IsPoissonRandomMeasure P N (rfThinnedIntensityOn net (Metric.closedBall 0 net.rC)) :=
    isPoissonRandomMeasure_reliableLocations_rf hpos measurableSet_closedBall hmRF
  have _ : SigmaFinite (rfThinnedIntensityOn net (Metric.closedBall 0 net.rC)) :=
    sigmaFinite_rfThinnedIntensityOn net hpos _
  have _ : IsFiniteMeasureOnCompacts (rfThinnedIntensityOn net (Metric.closedBall 0 net.rC)) :=
    isFiniteMeasureOnCompacts_rfThinnedIntensityOn net hpos _
  have hae : {ω | ENNReal.ofReal r < nearestRelayDist (N ω)} =ᵐ[P]
      {ω | N ω (Metric.closedBall 0 r) = 0} := by
    filter_upwards [hN.ae_isLocallyFiniteMeasure, hN.ae_isIntegerValued] with ω hlf hint
    exact ofReal_lt_nearestRelayDist_iff hint hr
  have hrC : 0 < net.rC := (HybridRelayNetwork.positive_iff net).mp hpos |>.2.2.2.1
  rw [measure_congr hae, ← Measure.voidProb_def, hN.voidProb_eq measurableSet_closedBall,
    rfThinnedIntensityOn_disc_closedBall net hpos hr,
    expNeg_ofReal_eq_ofReal_exp_neg (rfMeanCount_nonneg net hpos (le_min hr hrC.le)),
    rfDistCCDF_def]

/-- **Lemma 1 (CCDF, finite-disc model)**:
$\mathbb{P}[R_{D,\mathrm{RF}} > r] = \overline{F}_{R_D,\mathrm{RF}}(r)$ for $0 \le r \le R_C$. -/
theorem rfNearestDist_ccdf_disc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mRF : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmRF : IsPoissonRandomMeasure P mRF (rfMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    {r : ℝ} (hr : 0 ≤ r) (hrC : r ≤ net.rC) :
    P.real {ω | ENNReal.ofReal r <
        nearestRelayDist (reliableLocations (rfReliableMarked net (mRF ω)))} =
      rfDistCCDF net r := by
  rw [Measure.real_def, rfNearestDist_ennreal_ccdf_disc hpos hmRF hr, min_eq_left hrC,
    ENNReal.toReal_ofReal (by rw [rfDistCCDF_def]; exact (Real.exp_pos _).le)]

/-- **Lemma 2 (CCDF, whole-plane model, ENNReal measure)**: tail probability of the nearest reliable
THz relay distance under `thzMarkedIntensityOn net Set.univ`. -/
theorem thzNearestDist_ennreal_ccdf_wholePlane {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net Set.univ))
    {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ENNReal.ofReal r <
        nearestRelayDist (reliableLocations (thzReliableMarked net (mTHz ω)))} =
      ENNReal.ofReal (thzDistCCDF net r) := by
  let N := fun ω ↦ reliableLocations (thzReliableMarked net (mTHz ω))
  have hN : IsPoissonRandomMeasure P N (thzThinnedIntensityOn net Set.univ) :=
    isPoissonRandomMeasure_reliableLocations_thz hpos MeasurableSet.univ hmTHz
  have _ : SigmaFinite (thzThinnedIntensityOn net Set.univ) :=
    sigmaFinite_thzThinnedIntensityOn net hpos Set.univ
  have _ : IsFiniteMeasureOnCompacts (thzThinnedIntensityOn net Set.univ) :=
    isFiniteMeasureOnCompacts_thzThinnedIntensityOn net hpos Set.univ
  have hae : {ω | ENNReal.ofReal r < nearestRelayDist (N ω)} =ᵐ[P]
      {ω | N ω (Metric.closedBall 0 r) = 0} := by
    filter_upwards [hN.ae_isLocallyFiniteMeasure, hN.ae_isIntegerValued] with ω hlf hint
    exact ofReal_lt_nearestRelayDist_iff hint hr
  rw [measure_congr hae, ← Measure.voidProb_def, hN.voidProb_eq measurableSet_closedBall,
    thzThinnedIntensityOn_univ_closedBall net hpos hr,
    expNeg_ofReal_eq_ofReal_exp_neg (thzMeanCount_nonneg net hpos hr), thzDistCCDF_def]

/-- **Lemma 2 (CCDF, whole-plane model)**:
$\mathbb{P}[R_{D,\mathrm{THz}} > r] = \overline{F}_{R_D,\mathrm{THz}}(r)$ for all $r \ge 0$. -/
theorem thzNearestDist_ccdf_wholePlane {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net Set.univ))
    {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | ENNReal.ofReal r <
        nearestRelayDist (reliableLocations (thzReliableMarked net (mTHz ω)))} =
      thzDistCCDF net r := by
  rw [Measure.real_def, thzNearestDist_ennreal_ccdf_wholePlane hpos hmTHz hr,
    ENNReal.toReal_ofReal (by rw [thzDistCCDF_def]; exact (Real.exp_pos _).le)]

/-- **Lemma 2 (CCDF, finite-disc model, clipped radius)**: under deployment on
$\mathcal{C}(x_D, R_C)$, $\mathbb{P}[R_{D,\mathrm{THz}} > r] =
\overline{F}_{R_D,\mathrm{THz}}(\min(r, R_C))$ for all $r \ge 0$. -/
theorem thzNearestDist_ennreal_ccdf_disc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ENNReal.ofReal r <
        nearestRelayDist (reliableLocations (thzReliableMarked net (mTHz ω)))} =
      ENNReal.ofReal (thzDistCCDF net (min r net.rC)) := by
  let N := fun ω ↦ reliableLocations (thzReliableMarked net (mTHz ω))
  have hN : IsPoissonRandomMeasure P N (thzThinnedIntensityOn net (Metric.closedBall 0 net.rC)) :=
    isPoissonRandomMeasure_reliableLocations_thz hpos measurableSet_closedBall hmTHz
  have _ : SigmaFinite (thzThinnedIntensityOn net (Metric.closedBall 0 net.rC)) :=
    sigmaFinite_thzThinnedIntensityOn net hpos _
  have _ : IsFiniteMeasureOnCompacts (thzThinnedIntensityOn net (Metric.closedBall 0 net.rC)) :=
    isFiniteMeasureOnCompacts_thzThinnedIntensityOn net hpos _
  have hae : {ω | ENNReal.ofReal r < nearestRelayDist (N ω)} =ᵐ[P]
      {ω | N ω (Metric.closedBall 0 r) = 0} := by
    filter_upwards [hN.ae_isLocallyFiniteMeasure, hN.ae_isIntegerValued] with ω hlf hint
    exact ofReal_lt_nearestRelayDist_iff hint hr
  have hrC : 0 < net.rC := (HybridRelayNetwork.positive_iff net).mp hpos |>.2.2.2.1
  rw [measure_congr hae, ← Measure.voidProb_def, hN.voidProb_eq measurableSet_closedBall,
    thzThinnedIntensityOn_disc_closedBall net hpos hr,
    expNeg_ofReal_eq_ofReal_exp_neg (thzMeanCount_nonneg net hpos (le_min hr hrC.le)),
    thzDistCCDF_def]

/-- **Lemma 2 (CCDF, finite-disc model)**:
$\mathbb{P}[R_{D,\mathrm{THz}} > r] = \overline{F}_{R_D,\mathrm{THz}}(r)$ for $0 \le r \le R_C$. -/
theorem thzNearestDist_ccdf_disc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mTHz : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}
    {net : HybridRelayNetwork} (hpos : net.Positive)
    (hmTHz : IsPoissonRandomMeasure P mTHz (thzMarkedIntensityOn net (Metric.closedBall 0 net.rC)))
    {r : ℝ} (hr : 0 ≤ r) (hrC : r ≤ net.rC) :
    P.real {ω | ENNReal.ofReal r <
        nearestRelayDist (reliableLocations (thzReliableMarked net (mTHz ω)))} =
      thzDistCCDF net r := by
  rw [Measure.real_def, thzNearestDist_ennreal_ccdf_disc hpos hmTHz hr, min_eq_left hrC,
    ENNReal.toReal_ofReal (by rw [thzDistCCDF_def]; exact (Real.exp_pos _).le)]

/-! ### Derivatives, fundamental theorem of calculus, and improper integrability -/

/-- Differentiability of `rfMeanCount net` on `ℝ`. -/
theorem hasDerivAt_rfMeanCount (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    HasDerivAt (rfMeanCount net)
      (r * ∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensityPolar net r θ) r := by
  let g : ℝ → ℝ := fun ρ ↦ ∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensityPolar net ρ θ * ρ
  have hg_cont : Continuous g := by
    dsimp [g]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_rfThinnedDensityPolar net hpos).mul continuous_fst) 0 (2 * π)
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
    (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have heq : rfMeanCount net = fun x ↦ ∫ ρ in (0 : ℝ)..x, g ρ := by
    ext x
    exact rfMeanCount_def net x
  rw [heq]
  convert hderiv using 1
  dsimp [g]
  rw [intervalIntegral.integral_mul_const, mul_comm]

/-- Differentiability of `rfDistCCDF net` with derivative `-rfDistPDF net r`. -/
theorem hasDerivAt_rfDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    HasDerivAt (rfDistCCDF net) (-rfDistPDF net r) r := by
  have heq : rfDistCCDF net = fun x ↦ Real.exp (-rfMeanCount net x) := by
    ext x
    exact rfDistCCDF_def net x
  rw [heq]
  have hd := (hasDerivAt_rfMeanCount net hpos r).neg.exp
  convert hd using 1
  rw [rfDistPDF_def, rfDistCCDF_def]
  dsimp
  ring

/-- **Lemma 1 (PDF derivative identity)**:
$-\frac{\mathrm{d}}{\mathrm{d}r}\overline{F}_{R_D,\mathrm{RF}}(r) = f_{R_D,\mathrm{RF}}(r)$. -/
theorem neg_deriv_rfDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    -deriv (rfDistCCDF net) r = rfDistPDF net r := by
  rw [(hasDerivAt_rfDistCCDF net hpos r).deriv, neg_neg]

/-- Continuity of `rfDistCCDF net` on `ℝ`. -/
theorem continuous_rfDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) :
    Continuous (rfDistCCDF net) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_rfDistCCDF net hpos r).continuousAt

/-- Continuity of `rfDistPDF net` on `ℝ`. -/
theorem continuous_rfDistPDF (net : HybridRelayNetwork) (hpos : net.Positive) :
    Continuous (rfDistPDF net) := by
  rw [funext (rfDistPDF_def net)]
  have hint_cont : Continuous fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensityPolar net r θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_rfThinnedDensityPolar net hpos) 0 (2 * π)
  exact (continuous_id.mul hint_cont).mul (continuous_rfDistCCDF net hpos)

/-- Nonnegativity of `rfDistPDF net r` for `0 ≤ r`. -/
theorem rfDistPDF_nonneg (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ rfDistPDF net r := by
  rw [rfDistPDF_def, rfDistCCDF_def]
  refine mul_nonneg (mul_nonneg hr ?_) (Real.exp_nonneg _)
  refine intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_
  rw [← rfThinnedDensity_polarPoint]
  exact rfThinnedDensity_nonneg net hpos _

/-- Positivity `0 < rfDistCCDF net r` for all `r : ℝ`. -/
theorem rfDistCCDF_pos (net : HybridRelayNetwork) (r : ℝ) : 0 < rfDistCCDF net r := by
  rw [rfDistCCDF_def]
  exact Real.exp_pos _

/-- Upper bound `rfDistCCDF net r ≤ 1` for `0 ≤ r`. -/
theorem rfDistCCDF_le_one (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ} (hr : 0 ≤ r) :
    rfDistCCDF net r ≤ 1 := by
  rw [rfDistCCDF_def, Real.exp_le_one_iff]
  linarith [rfMeanCount_nonneg net hpos hr]

/-- Value at zero: `rfDistCCDF net 0 = 1`. -/
@[simp]
theorem rfDistCCDF_zero (net : HybridRelayNetwork) : rfDistCCDF net 0 = 1 := by
  rw [rfDistCCDF_def, rfMeanCount_def, intervalIntegral.integral_same, neg_zero, Real.exp_zero]

/-- Fundamental theorem of calculus for `rfDistPDF net`. -/
theorem intervalIntegral_rfDistPDF (net : HybridRelayNetwork) (hpos : net.Positive) (a b : ℝ) :
    ∫ r in a..b, rfDistPDF net r = rfDistCCDF net a - rfDistCCDF net b := by
  have hd : ∀ r ∈ uIcc a b,
      HasDerivAt (fun x ↦ (-1 : ℝ) * rfDistCCDF net x) (rfDistPDF net r) r := by
    intro r _
    convert (hasDerivAt_rfDistCCDF net hpos r).const_mul (-1) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_rfDistPDF net hpos).intervalIntegrable a b)]
  ring

/-- Integral of `rfDistPDF net` over `0..b` equals `1 - rfDistCCDF net b`. -/
theorem intervalIntegral_rfDistPDF_zero (net : HybridRelayNetwork) (hpos : net.Positive) (b : ℝ) :
    ∫ r in (0 : ℝ)..b, rfDistPDF net r = 1 - rfDistCCDF net b := by
  rw [intervalIntegral_rfDistPDF net hpos 0 b, rfDistCCDF_zero]

/-- Antitonicity of `rfDistCCDF net` on `[0, ∞)`. -/
theorem antitoneOn_rfDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) :
    AntitoneOn (rfDistCCDF net) (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (continuous_rfDistCCDF net hpos).continuousOn
    (fun r _ ↦ (hasDerivAt_rfDistCCDF net hpos r).hasDerivWithinAt)
    fun _ hr ↦ neg_nonpos.mpr (rfDistPDF_nonneg net hpos (mem_Ioi.mp (interior_Ici (a := (0 : ℝ)) ▸
      hr)).le)

/-- Improper integrability of `rfDistPDF net` on `(0, ∞)`. -/
theorem integrableOn_rfDistPDF_Ioi (net : HybridRelayNetwork) (hpos : net.Positive) :
    IntegrableOn (rfDistPDF net) (Ioi 0) := by
  let g : ℝ → ℝ := fun r ↦ rfDistCCDF net (max r 0)
  have hg_anti : Antitone g := fun a b hab ↦
    antitoneOn_rfDistCCDF net hpos (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hab)
  have hg_bdd : BddBelow (range g) := ⟨0, by rintro _ ⟨r, rfl⟩; exact (rfDistCCDF_pos net _).le⟩
  have htend : Tendsto (rfDistCCDF net) atTop (𝓝 (⨅ r : ℝ, g r)) :=
    (tendsto_atTop_ciInf hg_anti hg_bdd).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by simp [g, max_eq_left hr])
  have hint_neg : IntegrableOn (fun r ↦ -rfDistPDF net r) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun r _ ↦ hasDerivAt_rfDistCCDF net hpos r)
      (fun _ hr ↦ neg_nonpos.mpr (rfDistPDF_nonneg net hpos hr.out.le)) htend
  exact hint_neg.neg.congr_fun (fun _ _ ↦ neg_neg _) measurableSet_Ioi

/-- Differentiability of `thzMeanCount net` on `ℝ`. -/
theorem hasDerivAt_thzMeanCount (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    HasDerivAt (thzMeanCount net)
      (r * ∫ θ in (0 : ℝ)..(2 * π), thzThinnedDensityPolar net r θ) r := by
  let g : ℝ → ℝ := fun ρ ↦ ∫ θ in (0 : ℝ)..(2 * π), thzThinnedDensityPolar net ρ θ * ρ
  have hg_cont : Continuous g := by
    dsimp [g]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_thzThinnedDensityPolar net hpos).mul continuous_fst) 0 (2 * π)
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
    (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have heq : thzMeanCount net = fun x ↦ ∫ ρ in (0 : ℝ)..x, g ρ := by
    ext x
    exact thzMeanCount_def net x
  rw [heq]
  convert hderiv using 1
  dsimp [g]
  rw [intervalIntegral.integral_mul_const, mul_comm]

/-- Differentiability of `thzDistCCDF net` with derivative `-thzDistPDF net r`. -/
theorem hasDerivAt_thzDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    HasDerivAt (thzDistCCDF net) (-thzDistPDF net r) r := by
  have heq : thzDistCCDF net = fun x ↦ Real.exp (-thzMeanCount net x) := by
    ext x
    exact thzDistCCDF_def net x
  rw [heq]
  have hd := (hasDerivAt_thzMeanCount net hpos r).neg.exp
  convert hd using 1
  rw [thzDistPDF_def, thzDistCCDF_def]
  dsimp
  ring

/-- **Lemma 2 (PDF derivative identity)**:
$-\frac{\mathrm{d}}{\mathrm{d}r}\overline{F}_{R_D,\mathrm{THz}}(r) = f_{R_D,\mathrm{THz}}(r)$. -/
theorem neg_deriv_thzDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) (r : ℝ) :
    -deriv (thzDistCCDF net) r = thzDistPDF net r := by
  rw [(hasDerivAt_thzDistCCDF net hpos r).deriv, neg_neg]

/-- Continuity of `thzDistCCDF net` on `ℝ`. -/
theorem continuous_thzDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) :
    Continuous (thzDistCCDF net) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_thzDistCCDF net hpos r).continuousAt

/-- Continuity of `thzDistPDF net` on `ℝ`. -/
theorem continuous_thzDistPDF (net : HybridRelayNetwork) (hpos : net.Positive) :
    Continuous (thzDistPDF net) := by
  rw [funext (thzDistPDF_def net)]
  have hint_cont : Continuous fun r : ℝ ↦
      ∫ θ in (0 : ℝ)..(2 * π), thzThinnedDensityPolar net r θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_thzThinnedDensityPolar net hpos) 0 (2 * π)
  exact (continuous_id.mul hint_cont).mul (continuous_thzDistCCDF net hpos)

/-- Nonnegativity of `thzDistPDF net r` for `0 ≤ r`. -/
theorem thzDistPDF_nonneg (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ thzDistPDF net r := by
  rw [thzDistPDF_def, thzDistCCDF_def]
  refine mul_nonneg (mul_nonneg hr ?_) (Real.exp_nonneg _)
  refine intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ ?_
  rw [← thzThinnedDensity_polarPoint]
  exact thzThinnedDensity_nonneg net hpos _

/-- Positivity `0 < thzDistCCDF net r` for all `r : ℝ`. -/
theorem thzDistCCDF_pos (net : HybridRelayNetwork) (r : ℝ) : 0 < thzDistCCDF net r := by
  rw [thzDistCCDF_def]
  exact Real.exp_pos _

/-- Upper bound `thzDistCCDF net r ≤ 1` for `0 ≤ r`. -/
theorem thzDistCCDF_le_one (net : HybridRelayNetwork) (hpos : net.Positive) {r : ℝ} (hr : 0 ≤ r) :
    thzDistCCDF net r ≤ 1 := by
  rw [thzDistCCDF_def, Real.exp_le_one_iff]
  linarith [thzMeanCount_nonneg net hpos hr]

/-- Value at zero: `thzDistCCDF net 0 = 1`. -/
@[simp]
theorem thzDistCCDF_zero (net : HybridRelayNetwork) : thzDistCCDF net 0 = 1 := by
  rw [thzDistCCDF_def, thzMeanCount_def, intervalIntegral.integral_same, neg_zero, Real.exp_zero]

/-- Fundamental theorem of calculus for `thzDistPDF net`. -/
theorem intervalIntegral_thzDistPDF (net : HybridRelayNetwork) (hpos : net.Positive) (a b : ℝ) :
    ∫ r in a..b, thzDistPDF net r = thzDistCCDF net a - thzDistCCDF net b := by
  have hd : ∀ r ∈ uIcc a b,
      HasDerivAt (fun x ↦ (-1 : ℝ) * thzDistCCDF net x) (thzDistPDF net r) r := by
    intro r _
    convert (hasDerivAt_thzDistCCDF net hpos r).const_mul (-1) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_thzDistPDF net hpos).intervalIntegrable a b)]
  ring

/-- Integral of `thzDistPDF net` over `0..b` equals `1 - thzDistCCDF net b`. -/
theorem intervalIntegral_thzDistPDF_zero (net : HybridRelayNetwork) (hpos : net.Positive)
    (b : ℝ) :
    ∫ r in (0 : ℝ)..b, thzDistPDF net r = 1 - thzDistCCDF net b := by
  rw [intervalIntegral_thzDistPDF net hpos 0 b, thzDistCCDF_zero]

/-- Antitonicity of `thzDistCCDF net` on `[0, ∞)`. -/
theorem antitoneOn_thzDistCCDF (net : HybridRelayNetwork) (hpos : net.Positive) :
    AntitoneOn (thzDistCCDF net) (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (continuous_thzDistCCDF net hpos).continuousOn
    (fun r _ ↦ (hasDerivAt_thzDistCCDF net hpos r).hasDerivWithinAt)
    fun _ hr ↦ neg_nonpos.mpr
      (thzDistPDF_nonneg net hpos (mem_Ioi.mp (interior_Ici (a := (0 : ℝ)) ▸ hr)).le)

/-- Improper integrability of `thzDistPDF net` on `(0, ∞)`. -/
theorem integrableOn_thzDistPDF_Ioi (net : HybridRelayNetwork) (hpos : net.Positive) :
    IntegrableOn (thzDistPDF net) (Ioi 0) := by
  let g : ℝ → ℝ := fun r ↦ thzDistCCDF net (max r 0)
  have hg_anti : Antitone g := fun a b hab ↦
    antitoneOn_thzDistCCDF net hpos (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hab)
  have hg_bdd : BddBelow (range g) := ⟨0, by rintro _ ⟨r, rfl⟩; exact (thzDistCCDF_pos net _).le⟩
  have htend : Tendsto (thzDistCCDF net) atTop (𝓝 (⨅ r : ℝ, g r)) :=
    (tendsto_atTop_ciInf hg_anti hg_bdd).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by simp [g, max_eq_left hr])
  have hint_neg : IntegrableOn (fun r ↦ -thzDistPDF net r) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun r _ ↦ hasDerivAt_thzDistCCDF net hpos r)
      (fun _ hr ↦ neg_nonpos.mpr (thzDistPDF_nonneg net hpos hr.out.le)) htend
  exact hint_neg.neg.congr_fun (fun _ _ ↦ neg_neg _) measurableSet_Ioi

/-! ### Counterexample for the typographical `ρ` variable in Eq. (6) -/

/-- Counterexample showing that evaluating the outer angular integral of Eq. (6) at `ρ = 0`
instead of the differentiation radius `r = 3` (with `R_{SD} = 1`) yields a value strictly greater
than `-deriv (rfDistCCDF net) 3 = rfDistPDF net 3`. -/
theorem literal_eq6_pdf_ne_rfDistPDF :
    ∃ net : HybridRelayNetwork, net.Positive ∧
      net.rSD = 1 ∧
      -deriv (rfDistCCDF net) 3 <
        3 * (∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensityPolar net 0 θ) * rfDistCCDF net 3 := by
  let rf : RFParams := ⟨1, 1, 1, 2, 1, 1, 1⟩
  let thz : THzParams := ⟨1, 1, 1, 1, 2, 1, 1, 1, 1⟩
  let net : HybridRelayNetwork := ⟨rf, thz, 1, 10, 1⟩
  have hpos : net.Positive := by
    rw [HybridRelayNetwork.positive_iff, RFParams.positive_iff, THzParams.positive_iff]
    refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num⟩ <;> norm_num [rf, thz]
  refine ⟨net, hpos, rfl, ?_⟩
  rw [neg_deriv_rfDistCCDF net hpos 3, rfDistPDF_def]
  have hlt_pt : ∀ θ : ℝ, rfThinnedDensityPolar net 3 θ < rfThinnedDensityPolar net 0 θ := by
    intro θ
    rw [rfThinnedDensityPolar_def, rfThinnedDensityPolar_def]
    refine mul_lt_mul_of_pos_left (Real.exp_strictMono ?_) (by norm_num [net, rf])
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hd0 : distSqPolar net.rSD 0 θ = 1 := by
      rw [distSqPolar_def]
      norm_num [net]
    have hd3 : 4 ≤ distSqPolar net.rSD 3 θ := by
      rw [distSqPolar_def]
      change 4 ≤ 3 ^ 2 + 1 ^ 2 - 2 * 3 * 1 * Real.cos θ
      linarith
    have hβ : net.rf.beta / 2 = 1 := by norm_num [net, rf]
    rw [hd0, hβ, Real.rpow_one, Real.rpow_one]
    have hgam : 0 < net.rf.gamma :=
      net.rf.gamma_pos ((HybridRelayNetwork.positive_iff net).mp hpos).1
    have hτ : 0 < rateThreshold net.rf.bw net.yTh := rateThreshold_pos (by norm_num [net, rf])
      (by norm_num [net])
    have hden : 0 < net.rf.eps * net.rf.gain * net.rf.gamma := by
      have : net.rf.eps = 1 := rfl
      have : net.rf.gain = 1 := rfl
      positivity
    rw [show -rateThreshold net.rf.bw net.yTh * net.rf.noise * distSqPolar net.rSD 3 θ /
          (net.rf.eps * net.rf.gain * net.rf.gamma) =
        -(rateThreshold net.rf.bw net.yTh * net.rf.noise * distSqPolar net.rSD 3 θ /
          (net.rf.eps * net.rf.gain * net.rf.gamma)) by ring,
      show -rateThreshold net.rf.bw net.yTh * net.rf.noise * 1 /
          (net.rf.eps * net.rf.gain * net.rf.gamma) =
        -(rateThreshold net.rf.bw net.yTh * net.rf.noise * 1 /
          (net.rf.eps * net.rf.gain * net.rf.gamma)) by ring,
      neg_lt_neg_iff]
    refine div_lt_div_of_pos_right ?_ hden
    have hnum_pos : 0 < rateThreshold net.rf.bw net.yTh * net.rf.noise := by
      have : net.rf.noise = 1 := rfl
      positivity
    nlinarith
  have hcont3 : Continuous fun θ : ℝ ↦ rfThinnedDensityPolar net 3 θ :=
    (continuous_rfThinnedDensityPolar net hpos).comp (continuous_const.prodMk continuous_id)
  have hcont0 : Continuous fun θ : ℝ ↦ rfThinnedDensityPolar net 0 θ :=
    (continuous_rfThinnedDensityPolar net hpos).comp (continuous_const.prodMk continuous_id)
  have hint_lt : (∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensityPolar net 3 θ) <
      ∫ θ in (0 : ℝ)..(2 * π), rfThinnedDensityPolar net 0 θ :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
      hcont3.continuousOn hcont0.continuousOn (fun θ _ ↦ (hlt_pt θ).le)
      ⟨0, ⟨le_rfl, (by positivity)⟩, hlt_pt 0⟩
  have hccdf : 0 < rfDistCCDF net 3 := rfDistCCDF_pos net 3
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hint_lt (by norm_num)) hccdf

end Papers.arxiv_2303_10021
