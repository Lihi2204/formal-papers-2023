module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Miodrag Mateljević,
   "Estimates of partial derivatives for harmonic functions on the unit disc", arXiv:2302.09623,
   https://arxiv.org/abs/2302.09623v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.HarmonicMapping.Convolution
public import PaperLib.Analysis.HarmonicMapping.PoissonCircle
public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Preliminaries: Hardy, Bergman, Poisson, Riesz Projection, and Polar Derivatives

This module formalizes the foundational function spaces, integral operators, and differential
operators on the open unit disc $\mathbb{D} = B(0, 1) \subset \mathbb{C}$ and unit circle
$\mathbb{T} = S(0, 1) \subset \mathbb{C}$ from Section 1 and Section 2 of Adel Khalfallah and
Miodrag Mateljević, *Estimates of partial derivatives for harmonic functions on the unit disc*
(`arXiv:2302.09623v1`).

## Main declarations

* `Papers.arxiv_2302_09623.circleLpNorm`: normalized $L^p(\mathbb{T})$ norm for
  $p \in [1, \infty]$ with respect to `Complex.unitCircleMeasure`.
* `Papers.arxiv_2302_09623.radialMeanLp`, `Papers.arxiv_2302_09623.hardyENorm`,
  `Papers.arxiv_2302_09623.hardyNorm`: radial $L^p$ means $M_p(r, f)$ and Hardy norms $\|f\|_p$
  for $p \in [1, \infty]$.
* `Papers.arxiv_2302_09623.MemHarmonicHardy`, `Papers.arxiv_2302_09623.MemAnalyticHardy`,
  `Papers.arxiv_2302_09623.MemBergman`: membership in $h^p(\mathbb{D})$, $H^p(\mathbb{D})$, and
  $B^p(\mathbb{D})$ across $p \in [1, \infty]$, together with bridges to `Complex.DiskHardySpace`
  and `Complex.DiskBergmanSpace` and the inclusion $H^p(\mathbb{D}) \subseteq B^p(\mathbb{D})$.
* `Papers.arxiv_2302_09623.unitPoissonKernel`, `Papers.arxiv_2302_09623.conjPoissonKernel`,
  `Papers.arxiv_2302_09623.conjPoissonIntegral`, `Papers.arxiv_2302_09623.rieszProjection`,
  `Papers.arxiv_2302_09623.harmonicConjugate`, `Papers.arxiv_2302_09623.boundaryRieszProj`,
  `Papers.arxiv_2302_09623.circleHilbertTransform`: the Poisson and conjugate Poisson kernels and
  integrals, Riesz projection $P_+$, normalized harmonic conjugate $\tilde{f}$, Cauchy-Szegő
  boundary projection $C(\phi)$, and circular Hilbert transform $H(\phi)$.
* `Papers.arxiv_2302_09623.IsBoundaryAC`, `Papers.arxiv_2302_09623.boundaryAngularDeriv`,
  `Papers.arxiv_2302_09623.polarThetaDeriv`, `Papers.arxiv_2302_09623.polarRadialDeriv`,
  `Papers.arxiv_2302_09623.scaledPolarRadialDeriv`: absolutely continuous boundary functions $F$
  on $\mathbb{T}$, angular derivative $\dot{F}(e^{it}) = \frac{d}{dt} F(e^{it})$, and polar
  derivatives $f_\theta$, $f_r$, and $r f_r$.

## Source correspondence

* Section 1.1 (`main.tex:320-394`): $\partial_z$, $\overline{\partial}_z$, $h^p(\mathbb{D})$,
  $H^p(\mathbb{D})$, $L^p(\mathbb{T})$, $P(z)$, $P[F]$, $B^p(\mathbb{D})$, and
  $H^p(\mathbb{D}) \subseteq B^p(\mathbb{D})$.
* Section 1.2 (`main.tex:395-434`): $\tilde{f}$, $P_+(f)$,
  $\tilde{P}[\phi]$, $C(\phi)$, and $H(\phi)$.
* Section 2 (`main.tex:528-540`): $f_\theta$, $f_r$, $r f_r$, and
  $\widetilde{f_\theta} = r f_r$.

## Formalization notes

* In `main.tex:424`, $P[\phi] + i \tilde{P}[\phi] = P[\phi](0) + 2 P_+(\phi)$
  omits the minus sign on $P[\phi](0)$ from `main.tex:409`; for $\phi \equiv 1$
  the printed right-hand side equals $3$ while the left-hand side equals $1$
  (`cong2_printed_sign_counterexample`), and the exact identity is
  $P[\phi] + i \tilde{P}[\phi] = -P[\phi](0) + 2 P_+(\phi)$
  (`complexPoissonIntegral_add_I_mul_conjPoissonIntegral`).
* In `main.tex:433`, the principal-value integrand of $H(\phi)(e^{i\theta})$ prints
  $\phi(e^{i\theta})$ in the numerator in place of the integration variable $\phi(e^{it})$
  (`hilbertTransform_printed_const_numerator_zero`).
-/

public section

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Real Topology ComplexConjugate

namespace Papers.arxiv_2302_09623

local instance instIsProbabilityMeasureUnitCircle :
    IsProbabilityMeasure Complex.unitCircleMeasure :=
  Complex.isProbabilityMeasure_unitCircleMeasure

/-! ### Normalized $L^p(\mathbb{T})$, Hardy spaces $h^p, H^p$, and Bergman spaces $B^p$ -/

/-- Normalized $L^p(\mathbb{T})$ norm $\|F\|_{L^p}$ of $F : \mathbb{C} \to \mathbb{C}$ with respect
to normalized arc-length measure `Complex.unitCircleMeasure`. -/
noncomputable def circleLpNorm (p : ℝ≥0∞) (F : ℂ → ℂ) : ℝ :=
  (eLpNorm F p Complex.unitCircleMeasure).toReal

theorem circleLpNorm_def (p : ℝ≥0∞) (F : ℂ → ℂ) :
    circleLpNorm p F = (eLpNorm F p Complex.unitCircleMeasure).toReal := by
  rfl

@[simp]
theorem circleLpNorm_nonneg (p : ℝ≥0∞) (F : ℂ → ℂ) : 0 ≤ circleLpNorm p F :=
  ENNReal.toReal_nonneg

@[simp]
theorem circleLpNorm_zero (p : ℝ≥0∞) : circleLpNorm p 0 = 0 := by
  simp [circleLpNorm]

theorem circleLpNorm_conj (p : ℝ≥0∞) (F : ℂ → ℂ) :
    circleLpNorm p (fun w ↦ conj (F w)) = circleLpNorm p F := by
  by_cases hF : AEStronglyMeasurable F Complex.unitCircleMeasure
  · have hFc : AEStronglyMeasurable (fun w ↦ conj (F w)) Complex.unitCircleMeasure :=
      continuous_conj.comp_aestronglyMeasurable hF
    simp only [circleLpNorm]
    congr 1
    exact eLpNorm_congr_norm_ae hFc hF (Eventually.of_forall fun w ↦ RCLike.norm_conj (F w))
  · have hFc : ¬ AEStronglyMeasurable (fun w ↦ conj (F w)) Complex.unitCircleMeasure := fun h ↦
      hF (by simpa using continuous_conj.comp_aestronglyMeasurable h)
    simp [circleLpNorm, eLpNorm_of_not_aestronglyMeasurable hF,
      eLpNorm_of_not_aestronglyMeasurable hFc]

/-- Radial $p$-mean $M_p(r, f)$ on $|z| = r$ for $p \in (0, \infty)$ and $r \in \mathbb{R}$. -/
noncomputable def radialMeanLp (p r : ℝ) (f : ℂ → ℂ) : ℝ :=
  Complex.diskIntegralMeanLp p r f

theorem radialMeanLp_def (p r : ℝ) (f : ℂ → ℂ) :
    radialMeanLp p r f = Complex.diskIntegralMeanLp p r f := by
  rfl

@[simp]
theorem radialMeanLp_nonneg (p r : ℝ) (f : ℂ → ℂ) : 0 ≤ radialMeanLp p r f :=
  Complex.diskIntegralMeanLp_nonneg p r f

/-- Extended-real Hardy norm on the open unit disc $\mathbb{D}$: for $p = \infty$ it is
$\sup_{z \in \mathbb{D}} \|f(z)\|ₑ$, and for finite $p$ it is $\sup_{r \in (0, 1)} M_p(r, f)$ in
`ℝ≥0∞`. -/
noncomputable def hardyENorm (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ⊤ then ⨆ z : ball (0 : ℂ) 1, (‖f z.1‖₊ : ℝ≥0∞)
  else ⨆ r : Ioo (0 : ℝ) 1, eLpNorm (fun w : ℂ ↦ f ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure

theorem hardyENorm_def (p : ℝ≥0∞) (f : ℂ → ℂ) :
    hardyENorm p f =
      if p = ⊤ then ⨆ z : ball (0 : ℂ) 1, (‖f z.1‖₊ : ℝ≥0∞)
      else ⨆ r : Ioo (0 : ℝ) 1,
        eLpNorm (fun w : ℂ ↦ f ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure := by
  rfl

@[simp]
theorem hardyENorm_top (f : ℂ → ℂ) :
    hardyENorm ⊤ f = ⨆ z : ball (0 : ℂ) 1, (‖f z.1‖₊ : ℝ≥0∞) := by
  simp [hardyENorm]

theorem hardyENorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (f : ℂ → ℂ) :
    hardyENorm p f =
      ⨆ r : Ioo (0 : ℝ) 1, eLpNorm (fun w : ℂ ↦ f ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure := by
  simp [hardyENorm, hp]

/-- Real-valued Hardy norm $\|f\|_p$ on $\mathbb{D}$ for $p \in [1, \infty]$. -/
noncomputable def hardyNorm (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ :=
  (hardyENorm p f).toReal

theorem hardyNorm_def (p : ℝ≥0∞) (f : ℂ → ℂ) : hardyNorm p f = (hardyENorm p f).toReal := by
  rfl

@[simp]
theorem hardyNorm_nonneg (p : ℝ≥0∞) (f : ℂ → ℂ) : 0 ≤ hardyNorm p f :=
  ENNReal.toReal_nonneg

/-- Membership in the harmonic Hardy space $h^p(\mathbb{D})$ ($p \in [1, \infty]$): $f$ is
complex-valued harmonic on $\mathbb{D} = B(0, 1)$ and has finite `hardyENorm p f`. -/
def MemHarmonicHardy (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  1 ≤ p ∧ InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ hardyENorm p f < ⊤

theorem memHarmonicHardy_def (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemHarmonicHardy p f =
      (1 ≤ p ∧ InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ hardyENorm p f < ⊤) := by
  rfl

theorem memHarmonicHardy_iff {p : ℝ≥0∞} {f : ℂ → ℂ} :
    MemHarmonicHardy p f ↔
      1 ≤ p ∧ InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ hardyENorm p f < ⊤ := by
  rfl

/-- Membership in the analytic Hardy space $H^p(\mathbb{D})$ ($p \in [1, \infty]$): $f$ is analytic
(`DifferentiableOn ℂ`) on $\mathbb{D} = B(0, 1)$ and has finite `hardyENorm p f`. -/
def MemAnalyticHardy (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  1 ≤ p ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ hardyENorm p f < ⊤

theorem memAnalyticHardy_def (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemAnalyticHardy p f =
      (1 ≤ p ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ hardyENorm p f < ⊤) := by
  rfl

theorem memAnalyticHardy_iff {p : ℝ≥0∞} {f : ℂ → ℂ} :
    MemAnalyticHardy p f ↔
      1 ≤ p ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ hardyENorm p f < ⊤ := by
  rfl

/-- Every analytic function on $\mathbb{D}$ is harmonic on $\mathbb{D}$, so $H^p(\mathbb{D})$
consists precisely of the analytic elements of $h^p(\mathbb{D})$. -/
theorem memAnalyticHardy_iff_memHarmonicHardy_and_differentiableOn {p : ℝ≥0∞} {f : ℂ → ℂ} :
    MemAnalyticHardy p f ↔
      MemHarmonicHardy p f ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by
  refine ⟨fun ⟨hp, hd, hfin⟩ ↦ ⟨⟨hp, ?_, hfin⟩, hd⟩, fun ⟨⟨hp, _, hfin⟩, hd⟩ ↦ ⟨hp, hd, hfin⟩⟩
  simpa using Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
    (hd.analyticOnNhd isOpen_ball) (analyticOnNhd_const (v := (0 : ℂ)))

theorem MemAnalyticHardy.memHarmonicHardy {p : ℝ≥0∞} {f : ℂ → ℂ} (hf : MemAnalyticHardy p f) :
    MemHarmonicHardy p f :=
  (memAnalyticHardy_iff_memHarmonicHardy_and_differentiableOn.mp hf).1

/-- Extended-real Bergman norm on $\mathbb{D}$: for $p = \infty$ it is
$\sup_{z \in \mathbb{D}} \|f(z)\|ₑ$, and for finite $p$ it is `eLpNorm f p Complex.diskAreaMeasure`
with normalized area measure $d\sigma(z) = \frac{1}{\pi}\,dx\,dy$. -/
noncomputable def bergmanENorm (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  if p = ⊤ then ⨆ z : ball (0 : ℂ) 1, (‖f z.1‖₊ : ℝ≥0∞)
  else eLpNorm f p Complex.diskAreaMeasure

theorem bergmanENorm_def (p : ℝ≥0∞) (f : ℂ → ℂ) :
    bergmanENorm p f =
      if p = ⊤ then ⨆ z : ball (0 : ℂ) 1, (‖f z.1‖₊ : ℝ≥0∞)
      else eLpNorm f p Complex.diskAreaMeasure := by
  rfl

@[simp]
theorem bergmanENorm_top (f : ℂ → ℂ) :
    bergmanENorm ⊤ f = ⨆ z : ball (0 : ℂ) 1, (‖f z.1‖₊ : ℝ≥0∞) := by
  simp [bergmanENorm]

theorem bergmanENorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (f : ℂ → ℂ) :
    bergmanENorm p f = eLpNorm f p Complex.diskAreaMeasure := by
  simp [bergmanENorm, hp]

/-- Real-valued Bergman norm $\|f\|_{b^p}$ on $\mathbb{D}$ for $p \in [1, \infty]$. -/
noncomputable def bergmanNorm (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ :=
  (bergmanENorm p f).toReal

theorem bergmanNorm_def (p : ℝ≥0∞) (f : ℂ → ℂ) :
    bergmanNorm p f = (bergmanENorm p f).toReal := by
  rfl

@[simp]
theorem bergmanNorm_nonneg (p : ℝ≥0∞) (f : ℂ → ℂ) : 0 ≤ bergmanNorm p f :=
  ENNReal.toReal_nonneg

/-- Membership in the Bergman space $B^p(\mathbb{D})$ ($p \in [1, \infty]$): $f$ is analytic on
$\mathbb{D} = B(0, 1)$ and has finite `bergmanENorm p f`. -/
def MemBergman (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  1 ≤ p ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ bergmanENorm p f < ⊤

theorem memBergman_def (p : ℝ≥0∞) (f : ℂ → ℂ) :
    MemBergman p f =
      (1 ≤ p ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ bergmanENorm p f < ⊤) := by
  rfl

theorem memBergman_iff {p : ℝ≥0∞} {f : ℂ → ℂ} :
    MemBergman p f ↔
      1 ≤ p ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ bergmanENorm p f < ⊤ := by
  rfl

theorem memBergman_top_iff_memAnalyticHardy_top {f : ℂ → ℂ} :
    MemBergman ⊤ f ↔ MemAnalyticHardy ⊤ f := by
  simp [MemBergman, MemAnalyticHardy]

/-! ### Bridges to `DiskHardySpace`, `DiskBergmanSpace`, and $H^p \subseteq B^p$ -/

private lemma memLp_radial_of_continuousOn {p : ℝ≥0∞} {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    MemLp (fun w : ℂ ↦ f ((r : ℂ) * w)) p Complex.unitCircleMeasure := by
  have hcont_sphere : ContinuousOn (fun w : ℂ ↦ f ((r : ℂ) * w)) (sphere (0 : ℂ) 1) := by
    refine hf.comp (continuous_const.mul continuous_id).continuousOn fun w hw ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hw
    rw [mem_ball_zero_iff, norm_mul, hw, mul_one, Complex.norm_of_nonneg hr0]
    exact hr1
  have hcont_θ : Continuous (fun θ : ℝ ↦ f ((r : ℂ) * Complex.unitCircleParam θ)) :=
    hcont_sphere.comp_continuous Complex.continuous_unitCircleParam fun θ ↦ by
      rw [← Complex.unitCircleSet_def]
      exact Complex.unitCircleParam_mem_unitCircleSet θ
  have haesm : AEStronglyMeasurable (fun w : ℂ ↦ f ((r : ℂ) * w)) Complex.unitCircleMeasure :=
    Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr hcont_θ.aestronglyMeasurable
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hcont_sphere
  refine MemLp.of_bound haesm M ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
  rw [Complex.unitCircleSet_def] at hw
  exact hM w hw

/-- For $0 < p < \infty$, $0 \le r < 1$, and $f$ continuous on $\mathbb{D}$, the radial slice
`eLpNorm` equals `(Complex.DiskHardySpace.radialMean p f r) ^ (1 / p)` in `ℝ≥0∞`. -/
theorem eLpNorm_radial_ofReal_eq_radialMean {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    eLpNorm (fun w : ℂ ↦ f ((r : ℂ) * w)) (ENNReal.ofReal p) Complex.unitCircleMeasure =
      ENNReal.ofReal ((Complex.DiskHardySpace.radialMean p f r) ^ (1 / p)) := by
  have hmem := memLp_radial_of_continuousOn (p := ENNReal.ofReal p) hf hr0 hr1
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint_rpow : Integrable (fun w : ℂ ↦ ‖f ((r : ℂ) * w)‖ ^ p) Complex.unitCircleMeasure := by
    simpa [ENNReal.toReal_ofReal hp.le] using hmem.integrable_norm_rpow hp0 hptop
  have hlin : (∫⁻ a, (‖f ((r : ℂ) * a)‖ₑ : ℝ≥0∞) ^ p ∂Complex.unitCircleMeasure) =
      ∫⁻ a, ENNReal.ofReal (‖f ((r : ℂ) * a)‖ ^ p) ∂Complex.unitCircleMeasure := by
    refine lintegral_congr fun w ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmem.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow, hlin,
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hint_rpow.aestronglyMeasurable,
    Complex.integral_unitCircleMeasure_eq, smul_eq_mul,
    Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
  rfl

/-- For $0 < p < \infty$, $0 \le r < 1$, and $f$ continuous on $\mathbb{D}$, `radialMeanLp p r f`
agrees with the real radial slice `eLpNorm`. -/
theorem radialMeanLp_eq_eLpNorm_toReal {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialMeanLp p r f =
      (eLpNorm (fun w : ℂ ↦ f ((r : ℂ) * w))
        (ENNReal.ofReal p) Complex.unitCircleMeasure).toReal := by
  rw [eLpNorm_radial_ofReal_eq_radialMean hp hf hr0 hr1,
    ENNReal.toReal_ofReal
      (Real.rpow_nonneg (Complex.DiskHardySpace.radialMean_nonneg p f r) (1 / p)),
    radialMeanLp_def, Complex.diskIntegralMeanLp_def,
    Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [mul_comm (θ : ℂ) Complex.I]

/-- Equivalence between `MemAnalyticHardy (ENNReal.ofReal p) f` and `Complex.DiskHardySpace`
boundedness for $1 \le p < \infty$. -/
theorem memAnalyticHardy_ofReal_iff_satisfiesHardyBound {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} :
    MemAnalyticHardy (ENNReal.ofReal p) f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ Complex.DiskHardySpace.SatisfiesHardyBound p f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine ⟨fun ⟨_, hdf, hfin⟩ ↦ ⟨hdf, ?_⟩, fun ⟨hdf, hb⟩ ↦ ⟨hp1, hdf, ?_⟩⟩
  · rw [hardyENorm_of_ne_top ENNReal.ofReal_ne_top] at hfin
    rw [Complex.DiskHardySpace.satisfiesHardyBound_iff]
    set M := (⨆ r : Ioo (0 : ℝ) 1,
      eLpNorm (fun w : ℂ ↦ f ((r.1 : ℂ) * w)) (ENNReal.ofReal p)
        Complex.unitCircleMeasure).toReal
    refine ⟨max (‖f 0‖ ^ p) (M ^ p), fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr.1 with rfl | hrpos
    · refine le_trans ?_ (le_max_left _ _)
      rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
      simp only [Complex.ofReal_zero, zero_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      exact le_of_eq (by field_simp [Real.pi_pos.ne'])
    · refine le_trans ?_ (le_max_right _ _)
      have hle : eLpNorm (fun w : ℂ ↦ f ((r : ℂ) * w)) (ENNReal.ofReal p)
          Complex.unitCircleMeasure ≤ ENNReal.ofReal M := by
        rw [ENNReal.ofReal_toReal hfin.ne]
        exact le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
          eLpNorm (fun w : ℂ ↦ f ((s.1 : ℂ) * w)) (ENNReal.ofReal p)
            Complex.unitCircleMeasure) ⟨r, hrpos, hr.2⟩
      rw [eLpNorm_radial_ofReal_eq_radialMean hp0 hdf.continuousOn hrpos.le hr.2] at hle
      have hle_real : (Complex.DiskHardySpace.radialMean p f r) ^ (1 / p) ≤ M :=
        (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
      have hnn : 0 ≤ Complex.DiskHardySpace.radialMean p f r :=
        Complex.DiskHardySpace.radialMean_nonneg p f r
      calc
        Complex.DiskHardySpace.radialMean p f r
            = ((Complex.DiskHardySpace.radialMean p f r) ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne', Real.rpow_one]
        _ ≤ M ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hle_real hp0.le
  · rw [hardyENorm_of_ne_top ENNReal.ofReal_ne_top]
    obtain ⟨M, hM⟩ := (Complex.DiskHardySpace.satisfiesHardyBound_iff p f).mp hb
    refine lt_of_le_of_lt
      (b := ENNReal.ofReal ((max M 0) ^ (1 / p))) (iSup_le fun r ↦ ?_) ENNReal.ofReal_lt_top
    rw [eLpNorm_radial_ofReal_eq_radialMean hp0 hdf.continuousOn r.2.1.le r.2.2]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (Complex.DiskHardySpace.radialMean_nonneg p f r.1) ?_ (by positivity))
    exact (hM r.1 ⟨r.2.1.le, r.2.2⟩).trans (le_max_left M 0)

/-- Equivalence between `MemBergman (ENNReal.ofReal p) f` and `MemLp` on `Complex.diskAreaMeasure`
for $1 \le p < \infty$. -/
theorem memBergman_ofReal_iff {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ} :
    MemBergman (ENNReal.ofReal p) f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
        MemLp f (ENNReal.ofReal p) Complex.diskAreaMeasure := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  constructor
  · rintro ⟨_, hdf, hfin⟩
    rw [bergmanENorm_of_ne_top ENNReal.ofReal_ne_top] at hfin
    exact ⟨hdf, hfin⟩
  · rintro ⟨hdf, hm⟩
    rw [MemBergman, bergmanENorm_of_ne_top ENNReal.ofReal_ne_top]
    exact ⟨hp1, hdf, hm.eLpNorm_lt_top⟩

private lemma measurable_indicator_ball_of_continuousOn {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator f) := by
  classical
  have hpw : (ball (0 : ℂ) 1).piecewise f 0 = (ball (0 : ℂ) 1).indicator f :=
    Set.piecewise_eq_indicator
  rw [← hpw]
  exact hf.measurable_piecewise continuousOn_const isOpen_ball.measurableSet

/-- For every continuous function $f$ on $\mathbb{D}$ and every $p \in [1, \infty]$,
`bergmanENorm p f ≤ hardyENorm p f`. -/
theorem bergmanENorm_le_hardyENorm {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) :
    bergmanENorm p f ≤ hardyENorm p f := by
  by_cases htop : p = ⊤
  · subst htop; simp
  · rw [bergmanENorm_of_ne_top htop, hardyENorm_of_ne_top htop]
    set q : ℝ := p.toReal
    have hq1 : 1 ≤ q := by simpa using ENNReal.toReal_mono htop hp
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    have hp_eq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal htop
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    set S : ℝ≥0∞ := ⨆ r : Ioo (0 : ℝ) 1,
      eLpNorm (fun w : ℂ ↦ f ((r.1 : ℂ) * w)) p Complex.unitCircleMeasure
    by_cases hS : S = ⊤
    · exact le_of_le_of_eq le_top hS.symm
    let F : ℂ → ℂ := (ball (0 : ℂ) 1).indicator f
    have hF_ae : F =ᵐ[Complex.diskAreaMeasure] f := by
      filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
      exact indicator_of_mem hz f
    have hF_meas : Measurable F := measurable_indicator_ball_of_continuousOn hf
    rw [← eLpNorm_congr_ae hF_ae,
      eLpNorm_eq_eLpNorm' hp0 htop hF_meas.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    have hmeas_g : Measurable (fun z : ℂ ↦ (‖F z‖ₑ : ℝ≥0∞) ^ q) :=
      hF_meas.eNorm.pow_const q
    rw [Complex.lintegral_diskAreaMeasure_eq_polar _ hmeas_g]
    have hinner_le : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, (‖F (circleMap 0 r θ)‖ₑ : ℝ≥0∞) ^ q ≤
          ENNReal.ofReal (2 * Real.pi) * S ^ q := by
      intro r hr
      have hslice : eLpNorm (fun w : ℂ ↦ f ((r : ℂ) * w)) p Complex.unitCircleMeasure ≤ S :=
        le_iSup (fun s : Ioo (0 : ℝ) 1 ↦
          eLpNorm (fun w : ℂ ↦ f ((s.1 : ℂ) * w)) p Complex.unitCircleMeasure) ⟨r, hr⟩
      rw [← hp_eq, eLpNorm_radial_ofReal_eq_radialMean hq0 hf hr.1.le hr.2] at hslice
      have hslice_q : ENNReal.ofReal (Complex.DiskHardySpace.radialMean q f r) ≤ S ^ q := by
        have h1 := ENNReal.rpow_le_rpow hslice hq0.le
        have hnn : 0 ≤ Complex.DiskHardySpace.radialMean q f r :=
          Complex.DiskHardySpace.radialMean_nonneg q f r
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _) hq0.le,
          ← Real.rpow_mul hnn, one_div_mul_cancel hq0.ne', Real.rpow_one] at h1
        exact h1
      have hcont_c : Continuous (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ q) := by
        have hc : Continuous (fun θ : ℝ ↦ f (circleMap 0 r θ)) :=
          hf.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
            exact hr.2
        exact hc.norm.rpow_const fun _ ↦ Or.inr hq0.le
      have hper : Function.Periodic (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ q) (2 * Real.pi) :=
        fun θ ↦ by simp [periodic_circleMap 0 r θ]
      have hint_eq : ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖ ^ q =
          (2 * Real.pi) * Complex.DiskHardySpace.radialMean q f r := by
        have hsh := hper.intervalIntegral_add_eq (-Real.pi) 0
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hsh
        rw [hsh, Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
          mul_inv_cancel_left₀ Real.two_pi_pos.ne']
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp [circleMap, mul_comm Complex.I]
      have hlin_eq : ∫⁻ θ in Ioo (-Real.pi) Real.pi, (‖F (circleMap 0 r θ)‖ₑ : ℝ≥0∞) ^ q =
          ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 r θ)‖ ^ q) := by
        have hF_on : ∀ θ, F (circleMap 0 r θ) = f (circleMap 0 r θ) := fun θ ↦
          indicator_of_mem
            (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2) f
        simp_rw [hF_on]
        have hint_Ioo : IntegrableOn (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ q)
            (Ioo (-Real.pi) Real.pi) volume :=
          hcont_c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hcongr : ∫⁻ θ in Ioo (-Real.pi) Real.pi, (‖f (circleMap 0 r θ)‖ₑ : ℝ≥0∞) ^ q =
            ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖f (circleMap 0 r θ)‖ ^ q) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
        rw [hcongr, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← ofReal_integral_eq_lintegral_ofReal hint_Ioo
            (Eventually.of_forall fun _ ↦ by positivity)]
      rw [hlin_eq, hint_eq, ENNReal.ofReal_mul Real.two_pi_pos.le]
      exact mul_le_mul_right hslice_q _
    have hrad_le :
        ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            (‖F (circleMap 0 r θ)‖ₑ : ℝ≥0∞) ^ q ≤ S ^ q := by
      have hint_r : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
        have hid_int : IntegrableOn (fun r : ℝ ↦ r) (Ioo (0 : ℝ) 1) volume :=
          continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hid_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun r : ℝ ↦ r :=
          (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ hr.1.le
        rw [← ofReal_integral_eq_lintegral_ofReal hid_int hid_nn,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one, integral_id]
        norm_num
      calc
        ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              (‖F (circleMap 0 r θ)‖ₑ : ℝ≥0∞) ^ q
          ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal r * (ENNReal.ofReal (2 * Real.pi) * S ^ q) := by
            refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_) _
            exact mul_le_mul_right (hinner_le r hr) _
        _ = (ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (2 * Real.pi) *
              ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r) * S ^ q := by
            have hconst : ∫⁻ r in Ioo (0 : ℝ) 1,
                ENNReal.ofReal r * (ENNReal.ofReal (2 * Real.pi) * S ^ q) =
                (ENNReal.ofReal (2 * Real.pi) * S ^ q) *
                  ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r := by
              simp_rw [mul_comm (ENNReal.ofReal _) (ENNReal.ofReal (2 * Real.pi) * S ^ q)]
              exact lintegral_const_mul _ ENNReal.measurable_ofReal
            rw [hconst]
            ring
        _ = S ^ q := by
            rw [hint_r, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
              ← ENNReal.ofReal_mul (by positivity),
              show Real.pi⁻¹ * (2 * Real.pi) * (1 / 2 : ℝ) = 1 by field_simp [Real.pi_pos.ne'],
              ENNReal.ofReal_one, one_mul]
    calc
      (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            (‖F (circleMap 0 r θ)‖ₑ : ℝ≥0∞) ^ q) ^ (1 / q)
          ≤ (S ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hrad_le (by positivity)
      _ = S := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- Inclusion $H^p(\mathbb{D}) \subseteq B^p(\mathbb{D})$ for every $p \in [1, \infty]$
(`main.tex:393`). -/
theorem MemAnalyticHardy.memBergman {p : ℝ≥0∞} {f : ℂ → ℂ} (hf : MemAnalyticHardy p f) :
    MemBergman p f :=
  ⟨hf.1, hf.2.1, (bergmanENorm_le_hardyENorm hf.1 hf.2.1.continuousOn).trans_lt hf.2.2⟩

/-! ### Poisson kernel, conjugate Poisson kernel, Riesz projection, and Hilbert transform -/

/-- The unit-disc Poisson kernel $P(z) = \frac{1 - |z|^2}{|1 - z|^2}$ (`main.tex:371`). -/
noncomputable def unitPoissonKernel (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2

theorem unitPoissonKernel_def (z : ℂ) :
    unitPoissonKernel z = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  rfl

@[simp]
theorem unitPoissonKernel_zero : unitPoissonKernel 0 = 1 := by
  simp [unitPoissonKernel]

/-- For $w \in \mathbb{T}$, `unitPoissonKernel (z * conj w)` equals `poissonKernel 0 z w`. -/
theorem unitPoissonKernel_mul_conj {z w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    unitPoissonKernel (z * conj w) = poissonKernel 0 z w := by
  have hnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hw_conj : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have hsub : ‖w - z‖ = ‖1 - z * conj w‖ := by
    calc
      ‖w - z‖ = ‖w * (1 - z * conj w)‖ := by
        congr 1
        rw [mul_sub, mul_one, ← mul_assoc, mul_comm w z, mul_assoc, hw_conj, mul_one]
      _ = ‖1 - z * conj w‖ := by rw [norm_mul, hnorm, one_mul]
  rw [unitPoissonKernel_def, poissonKernel_def, sub_zero, sub_zero, hnorm, one_pow,
    norm_mul, RCLike.norm_conj, hnorm, mul_one, hsub]

/-- Integral formula for `Complex.complexPoissonIntegral F` against `Complex.unitCircleMeasure`
on $\mathbb{D}$ (`main.tex:375`). -/
theorem complexPoissonIntegral_eq_integral_unitCircleMeasure {F : ℂ → ℂ}
    (hF : Integrable F Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexPoissonIntegral F z =
      ∫ w, (unitPoissonKernel (z * conj w) : ℂ) * F w ∂Complex.unitCircleMeasure := by
  have hz_not_sph : z ∉ sphere (0 : ℂ) 1 := fun hs ↦
    (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hs)
  have hK_cont : ContinuousOn (poissonKernel 0 z) Complex.unitCircleSet := by
    rw [Complex.unitCircleSet_def]
    exact TauCeti.continuousOn_poissonKernel hz_not_sph
  obtain ⟨M, hM⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
  have hK_meas : AEStronglyMeasurable (fun w : ℂ ↦ (poissonKernel 0 z w : ℂ))
      Complex.unitCircleMeasure := by
    refine Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr ?_
    exact ((Complex.continuous_ofReal.comp_continuousOn hK_cont).comp_continuous
      Complex.continuous_unitCircleParam
      Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable
  have hint_prod : Integrable (fun w : ℂ ↦ (poissonKernel 0 z w : ℂ) * F w)
      Complex.unitCircleMeasure := by
    refine (hF.norm.const_mul M).mono' (hK_meas.mul hF.aestronglyMeasurable) ?_
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hM w hw) (norm_nonneg _)
  have hre : TauCeti.planarPoissonIntegral (fun ζ ↦ (F ζ).re) 0 1 z =
      ∫ w, poissonKernel 0 z w * (F w).re ∂Complex.unitCircleMeasure := by
    rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def,
      Complex.integral_unitCircleMeasure_eq]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [Complex.unitCircleParam_eq_circleMap]
  have him : TauCeti.planarPoissonIntegral (fun ζ ↦ (F ζ).im) 0 1 z =
      ∫ w, poissonKernel 0 z w * (F w).im ∂Complex.unitCircleMeasure := by
    rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def,
      Complex.integral_unitCircleMeasure_eq]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [Complex.unitCircleParam_eq_circleMap]
  have hre_int : (∫ w, (poissonKernel 0 z w : ℂ) * F w ∂Complex.unitCircleMeasure).re =
      ∫ w, poissonKernel 0 z w * (F w).re ∂Complex.unitCircleMeasure := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp
  have him_int : (∫ w, (poissonKernel 0 z w : ℂ) * F w ∂Complex.unitCircleMeasure).im =
      ∫ w, poissonKernel 0 z w * (F w).im ∂Complex.unitCircleMeasure := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp
  rw [Complex.complexPoissonIntegral_apply_of_mem_ball hz, hre, him, ← hre_int, ← him_int,
    mul_comm Complex.I, Complex.re_add_im]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
  rw [Complex.unitCircleSet_def] at hw
  rw [unitPoissonKernel_mul_conj hw]

/-- At the origin $0 \in \mathbb{D}$, $P[F](0) = \int_{\mathbb{T}} F\,d\mu$. -/
theorem complexPoissonIntegral_zero {F : ℂ → ℂ}
    (hF : Integrable F Complex.unitCircleMeasure) :
    Complex.complexPoissonIntegral F 0 = ∫ w, F w ∂Complex.unitCircleMeasure := by
  rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hF (mem_ball_self zero_lt_one)]
  simp

/-- The Riesz projection $P_+(f)$ of a harmonic function $f$ on $\mathbb{D}$, mapping
$f(r e^{i\theta}) = \sum_{n \in \mathbb{Z}} c_n r^{|n|} e^{in\theta}$ to its analytic part
$\sum_{n \ge 0} c_n z^n$ (`main.tex:406`). -/
noncomputable def rieszProjection (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.harmonicAnalyticPart f z

theorem rieszProjection_def (f : ℂ → ℂ) :
    rieszProjection f = Complex.harmonicAnalyticPart f := by
  rfl

@[simp]
theorem rieszProjection_zero_pt (f : ℂ → ℂ) : rieszProjection f 0 = f 0 :=
  Complex.harmonicAnalyticPart_zero f

/-- The normalized harmonic conjugate $\tilde{f}$ of $f$ on $\mathbb{D}$, satisfying
$\tilde{f}(0) = 0$ and $f + i \tilde{f} = -f(0) + 2 P_+(f)$ (`main.tex:400-410`). -/
noncomputable def harmonicConjugate (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -Complex.I * (2 * rieszProjection f z - f 0 - f z)

theorem harmonicConjugate_def (f : ℂ → ℂ) (z : ℂ) :
    harmonicConjugate f z = -Complex.I * (2 * rieszProjection f z - f 0 - f z) := by
  rfl

@[simp]
theorem harmonicConjugate_zero_pt (f : ℂ → ℂ) : harmonicConjugate f 0 = 0 := by
  rw [harmonicConjugate_def, rieszProjection_zero_pt]
  ring

/-- Algebraic relation $f(z) + i \tilde{f}(z) = -f(0) + 2 P_+(f)(z)$ (`main.tex:403, 409`,
`\label{cong}` and `\label{harconj2}`). -/
theorem add_I_mul_harmonicConjugate (f : ℂ → ℂ) (z : ℂ) :
    f z + Complex.I * harmonicConjugate f z = -f 0 + 2 * rieszProjection f z := by
  rw [harmonicConjugate_def]
  calc
    f z + Complex.I * (-Complex.I * (2 * rieszProjection f z - f 0 - f z))
        = f z + (-(Complex.I * Complex.I)) * (2 * rieszProjection f z - f 0 - f z) := by ring
    _ = -f 0 + 2 * rieszProjection f z := by rw [Complex.I_mul_I]; ring

/-- If $f$ is harmonic on $\mathbb{D}$, then $P_+(f)$ is analytic on $\mathbb{D}$. -/
theorem differentiableOn_rieszProjection {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (rieszProjection f) (ball (0 : ℂ) 1) :=
  Complex.differentiableOn_harmonicAnalyticPart hf

/-- If $f$ is harmonic on $\mathbb{D}$, then $\tilde{f}$ is harmonic on $\mathbb{D}$. -/
theorem harmonicOnNhd_harmonicConjugate {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicOnNhd (harmonicConjugate f) (ball (0 : ℂ) 1) := by
  have hh : AnalyticOnNhd ℂ (fun z ↦ -Complex.I * (rieszProjection f z - f 0))
      (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul
      ((Complex.analyticOnNhd_harmonicAnalyticPart hf).sub analyticOnNhd_const)
  have hg : AnalyticOnNhd ℂ (fun z ↦ -Complex.I * Complex.harmonicCoanalyticPart f z)
      (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (Complex.analyticOnNhd_harmonicCoanalyticPart hf)
  have hsum := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  intro z hz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hsum z hz)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have hdecomp := Complex.harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hf hw
  dsimp only [harmonicConjugate, rieszProjection]
  rw [← hdecomp, map_mul, map_neg, Complex.conj_I, neg_neg]
  ring

/-- The conjugate Poisson kernel $\tilde{P}(z) = \mathrm{Im}\frac{1 + z}{1 - z}$
(`main.tex:416`). -/
noncomputable def conjPoissonKernel (z : ℂ) : ℝ :=
  ((1 + z) / (1 - z)).im

theorem conjPoissonKernel_def (z : ℂ) :
    conjPoissonKernel z = ((1 + z) / (1 - z)).im := by
  rfl

@[simp]
theorem conjPoissonKernel_zero : conjPoissonKernel 0 = 0 := by
  simp [conjPoissonKernel]

/-- Polar-coordinate formula
$\tilde{P}(r e^{i\theta}) = \frac{2 r \sin\theta}{1 + r^2 - 2 r \cos\theta}$ (`main.tex:416`). -/
theorem conjPoissonKernel_polar (r θ : ℝ) :
    conjPoissonKernel ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      2 * r * Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_re : z.re = r * Real.cos θ := by
    simp [z, mul_comm Complex.I]
  have hz_im : z.im = r * Real.sin θ := by
    simp [z, mul_comm Complex.I]
  have hden : Complex.normSq (1 - z) = 1 + r ^ 2 - 2 * r * Real.cos θ := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hz_re, hz_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [conjPoissonKernel_def, Complex.div_im, ← hden]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    Complex.sub_re, Complex.sub_im, hz_re, hz_im]
  ring

/-- The conjugate Poisson integral $\tilde{P}[\phi](z)$ (`main.tex:413`). -/
noncomputable def conjPoissonIntegral (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w, (conjPoissonKernel (z * conj w) : ℂ) * φ w ∂Complex.unitCircleMeasure

theorem conjPoissonIntegral_def (φ : ℂ → ℂ) (z : ℂ) :
    conjPoissonIntegral φ z =
      ∫ w, (conjPoissonKernel (z * conj w) : ℂ) * φ w ∂Complex.unitCircleMeasure := by
  rfl

/-- The Cauchy-Szegő / Riesz boundary projection $C(\phi)(z) = P_+(\phi)(z)$ (`main.tex:419`). -/
noncomputable def boundaryRieszProj (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w, (1 - z * conj w)⁻¹ * φ w ∂Complex.unitCircleMeasure

theorem boundaryRieszProj_def (φ : ℂ → ℂ) (z : ℂ) :
    boundaryRieszProj φ z =
      ∫ w, (1 - z * conj w)⁻¹ * φ w ∂Complex.unitCircleMeasure := by
  rfl

@[simp]
theorem boundaryRieszProj_zero_pt (φ : ℂ → ℂ) :
    boundaryRieszProj φ 0 = ∫ w, φ w ∂Complex.unitCircleMeasure := by
  simp [boundaryRieszProj]

/-- Contour-integral representation
$C(\phi)(z) = \frac{1}{2\pi i}\oint_{\mathbb{T}} \frac{\phi(w)}{w - z}\,dw$ (`main.tex:419`). -/
theorem boundaryRieszProj_eq_circleIntegral (φ : ℂ → ℂ) (z : ℂ) :
    boundaryRieszProj φ z = (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ w in C(0, 1), φ w / (w - z) := by
  rw [boundaryRieszProj_def,
    ← Complex.two_pi_I_inv_smul_circleIntegral_inv_smul_eq_integral_unitCircleMeasure]
  simp only [smul_eq_mul]
  congr 1
  refine circleIntegral.integral_congr zero_le_one fun w hw ↦ ?_
  have hnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hw0 : w ≠ 0 := by intro h; simp [h] at hnorm
  have hconj : conj w = w⁻¹ :=
    Complex.star_eq_inv_of_mem_unitCircleSet (Complex.mem_unitCircleSet_iff.mpr hnorm)
  have hsub : w - z = w * (1 - z * w⁻¹) := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm w z, mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  rw [hconj, hsub, div_eq_mul_inv, mul_inv]
  ring

private lemma one_sub_mul_conj_ne_zero {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ sphere (0 : ℂ) 1) : 1 - z * conj w ≠ 0 := by
  intro h
  have h1 : ‖z * conj w‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, mul_one] at h1
  exact (mem_ball_zero_iff.mp hz).ne h1

private lemma norm_one_sub_mul_conj_ge {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R)
    (hw : w ∈ sphere (0 : ℂ) 1) : 1 - R ≤ ‖1 - z * conj w‖ := by
  have h1 : 1 - ‖z * conj w‖ ≤ ‖(1 : ℂ) - z * conj w‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (z * conj w)
  rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, mul_one] at h1
  linarith

private lemma integrable_inv_one_sub_mul_conj {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun w : ℂ ↦ (1 - z * conj w)⁻¹ * φ w) Complex.unitCircleMeasure := by
  have hcont : ContinuousOn (fun w : ℂ ↦ (1 - z * conj w)⁻¹) Complex.unitCircleSet := by
    rw [Complex.unitCircleSet_def]
    refine ContinuousOn.inv₀
      (continuousOn_const.sub (continuousOn_const.mul continuous_conj.continuousOn)) ?_
    exact fun w hw ↦ one_sub_mul_conj_ne_zero hz hw
  obtain ⟨M, hM⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hcont
  have haesm : AEStronglyMeasurable (fun w : ℂ ↦ (1 - z * conj w)⁻¹) Complex.unitCircleMeasure :=
    Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
      (hcont.comp_continuous Complex.continuous_unitCircleParam
        Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable
  refine (hφ.norm.const_mul M).mono' (haesm.mul hφ.aestronglyMeasurable) ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM w hw) (norm_nonneg _)

/-- Complex derivative of the Cauchy-Szegő projection $C(\phi)$ inside $\mathbb{D}$:
$C(\phi)'(z) = \int_{\mathbb{T}} \frac{\bar{w}}{(1 - z \bar{w})^2} \phi(w)\,d\mu(w)$. -/
theorem hasDerivAt_boundaryRieszProj {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    HasDerivAt (boundaryRieszProj φ)
      (∫ w, (conj w / (1 - z₀ * conj w) ^ 2) * φ w ∂Complex.unitCircleMeasure) z₀ := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set R : ℝ := (1 + ‖z₀‖) / 2
  have hR_gt : ‖z₀‖ < R := by dsimp [R]; linarith
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR_lt
  have hnhds : ball (0 : ℂ) R ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hR_gt)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball (0 : ℂ) R) hnhds
    (F := fun z w ↦ (1 - z * conj w)⁻¹ * φ w)
    (F' := fun z w ↦ (conj w / (1 - z * conj w) ^ 2) * φ w)
    (bound := fun w ↦ (1 - R)⁻¹ ^ 2 * ‖φ w‖) ?_
    (integrable_inv_one_sub_mul_conj hφ hz₀) ?_ ?_
    (hφ.norm.const_mul _) ?_).2
  · filter_upwards [hnhds] with z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hR_lt.le hz
    exact (integrable_inv_one_sub_mul_conj hφ hz1).aestronglyMeasurable
  · have hcont : ContinuousOn (fun w : ℂ ↦ conj w / (1 - z₀ * conj w) ^ 2)
        Complex.unitCircleSet := by
      rw [Complex.unitCircleSet_def]
      refine continuous_conj.continuousOn.div
        ((continuousOn_const.sub (continuousOn_const.mul continuous_conj.continuousOn)).pow 2) ?_
      exact fun w hw ↦ pow_ne_zero 2 (one_sub_mul_conj_ne_zero hz₀ hw)
    exact (Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
      (hcont.comp_continuous Complex.continuous_unitCircleParam
        Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul hφ.aestronglyMeasurable
  · filter_upwards [Complex.ae_mem_unitCircleSet] with w hw z hz
    rw [Complex.unitCircleSet_def] at hw
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    have hge : 1 - R ≤ ‖1 - z * conj w‖ := norm_one_sub_mul_conj_ge hzR hw
    rw [norm_mul, norm_div, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, norm_pow,
      one_div]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [inv_pow]
    exact inv_anti₀ (pow_pos h1R_pos 2) (pow_le_pow_left₀ h1R_pos.le hge 2)
  · filter_upwards [Complex.ae_mem_unitCircleSet] with w hw z hz
    rw [Complex.unitCircleSet_def] at hw
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hR_lt.le hz
    have hne : 1 - z * conj w ≠ 0 := one_sub_mul_conj_ne_zero hz1 hw
    have hd1 : HasDerivAt (fun ζ : ℂ ↦ 1 - ζ * conj w) (-conj w) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).mul_const (conj w))
    simpa [div_eq_mul_inv, neg_neg] using (hd1.inv hne).mul_const (φ w)

/-- For every $\phi \in L^1(\mathbb{T})$, $C(\phi)$ is analytic on $\mathbb{D}$. -/
theorem differentiableOn_boundaryRieszProj {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) :
    DifferentiableOn ℂ (boundaryRieszProj φ) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_boundaryRieszProj hφ hz).differentiableAt.differentiableWithinAt

private lemma herglotz_kernel_decomp {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    (unitPoissonKernel ζ : ℂ) + Complex.I * (conjPoissonKernel ζ : ℂ) = 2 * (1 - ζ)⁻¹ - 1 ∧
      (unitPoissonKernel ζ : ℂ) = (1 - ζ)⁻¹ + conj ((1 - ζ)⁻¹ - 1) := by
  have hne : 1 - ζ ≠ 0 := fun h ↦ hζ.ne (by rw [(sub_eq_zero.mp h).symm, norm_one])
  have hre : unitPoissonKernel ζ = ((1 + ζ) / (1 - ζ)).re := by
    rw [unitPoissonKernel_def, Complex.div_re, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply ζ]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im, zero_add, zero_sub]
    have hden : Complex.normSq (1 - ζ) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
    field_simp [hden]
    ring
  refine ⟨?_, ?_⟩
  · rw [hre, conjPoissonKernel_def, mul_comm Complex.I, Complex.re_add_im]
    field_simp [hne]
    ring
  · have hsum : (1 - ζ)⁻¹ + conj ((1 - ζ)⁻¹ - 1) = (unitPoissonKernel ζ : ℂ) := by
      have hne_c : 1 - conj ζ ≠ 0 := fun h ↦ hne (by simpa using congrArg conj h)
      rw [map_sub, map_one, map_inv₀, map_sub, map_one]
      have hprod : (1 - ζ) * (1 - conj ζ) = ((‖1 - ζ‖ ^ 2 : ℝ) : ℂ) := by
        have hc : 1 - conj ζ = conj (1 - ζ) := by simp
        rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hzz : ζ * conj ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [unitPoissonKernel_def, Complex.ofReal_div]
      calc
        (1 - ζ)⁻¹ + ((1 - conj ζ)⁻¹ - 1)
            = ((1 - conj ζ) + (1 - ζ) - (1 - ζ) * (1 - conj ζ)) /
                ((1 - ζ) * (1 - conj ζ)) := by
              field_simp [hne, hne_c]; ring
        _ = (1 - ζ * conj ζ) / ((1 - ζ) * (1 - conj ζ)) := by ring
        _ = (((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ)) / ((‖1 - ζ‖ ^ 2 : ℝ) : ℂ) := by
              rw [hzz, hprod]; push_cast; rfl
    exact hsum.symm

/-- Harmonic decomposition of $P[\phi]$ on $\mathbb{D}$ for $\phi \in L^1(\mathbb{T})$:
$P[\phi](z) = C(\phi)(z) + \overline{C(\bar{\phi})(z) - C(\bar{\phi})(0)}$. -/
theorem complexPoissonIntegral_eq_add_conj_boundaryRieszProj {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexPoissonIntegral φ z =
      boundaryRieszProj φ z +
        conj (boundaryRieszProj (fun w ↦ conj (φ w)) z -
          boundaryRieszProj (fun w ↦ conj (φ w)) 0) := by
  have hφ_conj : Integrable (fun w ↦ conj (φ w)) Complex.unitCircleMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hφ
  have hint1 := integrable_inv_one_sub_mul_conj hφ hz
  have hint2 := integrable_inv_one_sub_mul_conj hφ_conj hz
  have hconj_int : conj (∫ w, ((1 - z * conj w)⁻¹ * conj (φ w) - conj (φ w))
        ∂Complex.unitCircleMeasure) =
      ∫ w, conj ((1 - z * conj w)⁻¹ * conj (φ w) - conj (φ w)) ∂Complex.unitCircleMeasure := by
    simpa [Function.comp_def] using
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm (hint2.sub hφ_conj)).symm
  have hint_c : Integrable
      (fun w : ℂ ↦ conj ((1 - z * conj w)⁻¹ * conj (φ w) - conj (φ w)))
      Complex.unitCircleMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hint2.sub hφ_conj)
  rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ hz,
    boundaryRieszProj_def, boundaryRieszProj_def, boundaryRieszProj_zero_pt,
    ← integral_sub hint2 hφ_conj, hconj_int, ← integral_add hint1 hint_c]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
  rw [Complex.unitCircleSet_def] at hw
  have hnorm : ‖z * conj w‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, mul_one]
    exact mem_ball_zero_iff.mp hz
  have hk := (herglotz_kernel_decomp hnorm).2
  rw [hk]
  simp only [add_mul, sub_mul, map_sub, map_one, one_mul, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

/-- For every $\phi \in L^1(\mathbb{T})$, $P[\phi]$ is harmonic on $\mathbb{D}$. -/
theorem harmonicOnNhd_complexPoissonIntegral_of_integrable {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) :
    InnerProductSpace.HarmonicOnNhd (Complex.complexPoissonIntegral φ) (ball (0 : ℂ) 1) := by
  have hφ_conj : Integrable (fun w ↦ conj (φ w)) Complex.unitCircleMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hφ
  have hh : AnalyticOnNhd ℂ (boundaryRieszProj φ) (ball (0 : ℂ) 1) :=
    (differentiableOn_boundaryRieszProj hφ).analyticOnNhd isOpen_ball
  have hg : AnalyticOnNhd ℂ
      (fun z ↦ boundaryRieszProj (fun w ↦ conj (φ w)) z -
        boundaryRieszProj (fun w ↦ conj (φ w)) 0) (ball (0 : ℂ) 1) :=
    ((differentiableOn_boundaryRieszProj hφ_conj).analyticOnNhd isOpen_ball).sub analyticOnNhd_const
  have hsum := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  intro z hz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hsum z hz)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact (complexPoissonIntegral_eq_add_conj_boundaryRieszProj hφ hw).symm

/-- Holomorphic partial derivative $\partial_z P[\phi](z)$ on $\mathbb{D}$ (`main.tex:596`). -/
theorem planarWirtingerDeriv_complexPoissonIntegral {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.planarWirtingerDeriv (Complex.complexPoissonIntegral φ) z =
      ∫ w, (conj w / (1 - z * conj w) ^ 2) * φ w ∂Complex.unitCircleMeasure := by
  have hφ_conj : Integrable (fun w ↦ conj (φ w)) Complex.unitCircleMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hφ
  have heq : Complex.complexPoissonIntegral φ =ᶠ[𝓝 z]
      fun ζ ↦ boundaryRieszProj φ ζ +
        conj (boundaryRieszProj (fun w ↦ conj (φ w)) ζ -
          boundaryRieszProj (fun w ↦ conj (φ w)) 0) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    exact complexPoissonIntegral_eq_add_conj_boundaryRieszProj hφ hζ
  rw [heq.planarWirtingerDeriv,
    Complex.planarWirtingerDeriv_add_conj
      (hasDerivAt_boundaryRieszProj hφ hz).differentiableAt
      ((hasDerivAt_boundaryRieszProj hφ_conj hz).differentiableAt.sub_const _),
    (hasDerivAt_boundaryRieszProj hφ hz).deriv]

/-- Antiholomorphic partial derivative $\overline{\partial}_z P[\phi](z)$ on $\mathbb{D}$
(`main.tex:604`). -/
theorem planarWirtingerDerivBar_complexPoissonIntegral {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.planarWirtingerDerivBar (Complex.complexPoissonIntegral φ) z =
      ∫ w, (w / (1 - conj z * w) ^ 2) * φ w ∂Complex.unitCircleMeasure := by
  have hφ_conj : Integrable (fun w ↦ conj (φ w)) Complex.unitCircleMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hφ
  have heq : Complex.complexPoissonIntegral φ =ᶠ[𝓝 z]
      fun ζ ↦ boundaryRieszProj φ ζ +
        conj (boundaryRieszProj (fun w ↦ conj (φ w)) ζ -
          boundaryRieszProj (fun w ↦ conj (φ w)) 0) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    exact complexPoissonIntegral_eq_add_conj_boundaryRieszProj hφ hζ
  have hder := (hasDerivAt_boundaryRieszProj hφ_conj hz).sub_const
    (boundaryRieszProj (fun w ↦ conj (φ w)) 0)
  rw [heq.planarWirtingerDerivBar,
    Complex.planarWirtingerDerivBar_add_conj
      (hasDerivAt_boundaryRieszProj hφ hz).differentiableAt hder.differentiableAt,
    hder.deriv]
  have hint : Integrable (fun w : ℂ ↦ (conj w / (1 - z * conj w) ^ 2) * conj (φ w))
      Complex.unitCircleMeasure := by
    have hcont : ContinuousOn (fun w : ℂ ↦ conj w / (1 - z * conj w) ^ 2)
        Complex.unitCircleSet := by
      rw [Complex.unitCircleSet_def]
      refine continuous_conj.continuousOn.div
        ((continuousOn_const.sub (continuousOn_const.mul continuous_conj.continuousOn)).pow 2) ?_
      exact fun w hw ↦ pow_ne_zero 2 (one_sub_mul_conj_ne_zero hz hw)
    obtain ⟨M, hM⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hcont
    refine (hφ_conj.norm.const_mul M).mono'
      ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
        (hcont.comp_continuous Complex.continuous_unitCircleParam
          Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
        hφ_conj.aestronglyMeasurable) ?_
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM w hw) (norm_nonneg _)
  have hcomm := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint).symm
  dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [hcomm]
  refine integral_congr_ae ?_
  filter_upwards with w
  simp

/-- Riesz projection of a Poisson integral equals the Cauchy-Szegő integral:
$P_+(P[\phi])(z) = C(\phi)(z)$ for $\phi \in L^1(\mathbb{T})$ and $z \in \mathbb{D}$
(`main.tex:419`). -/
theorem rieszProjection_complexPoissonIntegral {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    rieszProjection (Complex.complexPoissonIntegral φ) z = boundaryRieszProj φ z := by
  have hφ_conj : Integrable (fun w ↦ conj (φ w)) Complex.unitCircleMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hφ
  exact Complex.harmonicAnalyticPart_eq_of_add_conj
    (differentiableOn_boundaryRieszProj hφ)
    ((differentiableOn_boundaryRieszProj hφ_conj).sub (differentiableOn_const _))
    (sub_self _)
    (fun w hw ↦ complexPoissonIntegral_eq_add_conj_boundaryRieszProj hφ hw) hz

/-- Sharp repaired equation `\label{cong:2}` (`main.tex:424`): for $\phi \in L^1(\mathbb{T})$ and
$z \in \mathbb{D}$, $P[\phi](z) + i \tilde{P}[\phi](z) = -P[\phi](0) + 2 C(\phi)(z)$. -/
theorem complexPoissonIntegral_add_I_mul_conjPoissonIntegral {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.complexPoissonIntegral φ z + Complex.I * conjPoissonIntegral φ z =
      -Complex.complexPoissonIntegral φ 0 + 2 * boundaryRieszProj φ z := by
  have hK_cont : ContinuousOn (fun w : ℂ ↦ (conjPoissonKernel (z * conj w) : ℂ))
      Complex.unitCircleSet := by
    rw [Complex.unitCircleSet_def]
    have hinv : ContinuousOn (fun w : ℂ ↦ (1 + z * conj w) / (1 - z * conj w))
        (sphere (0 : ℂ) 1) :=
      (continuousOn_const.add (continuousOn_const.mul continuous_conj.continuousOn)).div
        (continuousOn_const.sub (continuousOn_const.mul continuous_conj.continuousOn))
        fun w hw ↦ one_sub_mul_conj_ne_zero hz hw
    exact Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_im.comp_continuousOn hinv)
  obtain ⟨M, hM⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
  have hint_conjP : Integrable (fun w : ℂ ↦ (conjPoissonKernel (z * conj w) : ℂ) * φ w)
      Complex.unitCircleMeasure := by
    refine (hφ.norm.const_mul M).mono'
      ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
        (hK_cont.comp_continuous Complex.continuous_unitCircleParam
          Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
        hφ.aestronglyMeasurable) ?_
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM w hw) (norm_nonneg _)
  have hint_P : Integrable (fun w : ℂ ↦ (unitPoissonKernel (z * conj w) : ℂ) * φ w)
      Complex.unitCircleMeasure := by
    have hP_cont : ContinuousOn (fun w : ℂ ↦ (unitPoissonKernel (z * conj w) : ℂ))
        Complex.unitCircleSet := by
      rw [Complex.unitCircleSet_def]
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine (continuousOn_const.sub
        ((continuous_norm.comp (continuous_const.mul continuous_conj)).continuousOn.pow 2)).div
        ((continuous_norm.comp
          (continuous_const.sub (continuous_const.mul continuous_conj))).continuousOn.pow 2) ?_
      intro w hw
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_sub_mul_conj_ne_zero hz hw))
    obtain ⟨MP, hMP⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn hP_cont
    refine (hφ.norm.const_mul MP).mono'
      ((Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr
        (hP_cont.comp_continuous Complex.continuous_unitCircleParam
          Complex.unitCircleParam_mem_unitCircleSet).aestronglyMeasurable).mul
        hφ.aestronglyMeasurable) ?_
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMP w hw) (norm_nonneg _)
  have hint_C := integrable_inv_one_sub_mul_conj hφ hz
  have hL : Complex.complexPoissonIntegral φ z + Complex.I * conjPoissonIntegral φ z =
      ∫ w, ((unitPoissonKernel (z * conj w) : ℂ) * φ w +
        Complex.I * ((conjPoissonKernel (z * conj w) : ℂ) * φ w)) ∂Complex.unitCircleMeasure := by
    rw [complexPoissonIntegral_eq_integral_unitCircleMeasure hφ hz,
      conjPoissonIntegral_def, ← integral_const_mul, ← integral_add hint_P (hint_conjP.const_mul _)]
  have hR : -Complex.complexPoissonIntegral φ 0 + 2 * boundaryRieszProj φ z =
      ∫ w, (-φ w + 2 * ((1 - z * conj w)⁻¹ * φ w)) ∂Complex.unitCircleMeasure := by
    have hint_neg : Integrable (fun w ↦ -φ w) Complex.unitCircleMeasure := hφ.neg
    have hint_two : Integrable (fun w ↦ (2 : ℂ) * ((1 - z * conj w)⁻¹ * φ w))
        Complex.unitCircleMeasure := hint_C.const_mul (2 : ℂ)
    rw [complexPoissonIntegral_zero hφ, boundaryRieszProj_def, ← integral_const_mul, ← integral_neg,
      ← integral_add hint_neg hint_two]
  rw [hL, hR]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
  rw [Complex.unitCircleSet_def] at hw
  have hnorm : ‖z * conj w‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj, mem_sphere_zero_iff_norm.mp hw, mul_one]
    exact mem_ball_zero_iff.mp hz
  have hk := (herglotz_kernel_decomp hnorm).1
  calc
    (unitPoissonKernel (z * conj w) : ℂ) * φ w +
        Complex.I * ((conjPoissonKernel (z * conj w) : ℂ) * φ w)
        = ((unitPoissonKernel (z * conj w) : ℂ) +
            Complex.I * (conjPoissonKernel (z * conj w) : ℂ)) * φ w := by ring
    _ = (2 * (1 - z * conj w)⁻¹ - 1) * φ w := by rw [hk]
    _ = -φ w + 2 * ((1 - z * conj w)⁻¹ * φ w) := by ring

/-- Counterexample to the omitted minus sign on $P[\phi](0)$ in `main.tex:424`:
for the constant function $\phi \equiv 1 \in L^1(\mathbb{T})$ at $z = 0 \in \mathbb{D}$,
$P[1](0) + i \tilde{P}[1](0) = 1 \ne 3 = P[1](0) + 2 C(1)(0)$. -/
theorem cong2_printed_sign_counterexample :
    ∃ (φ : ℂ → ℂ) (z : ℂ),
      Integrable φ Complex.unitCircleMeasure ∧ z ∈ ball (0 : ℂ) 1 ∧
        Complex.complexPoissonIntegral φ z + Complex.I * conjPoissonIntegral φ z ≠
          Complex.complexPoissonIntegral φ 0 + 2 * boundaryRieszProj φ z := by
  refine ⟨fun _ ↦ 1, 0, integrable_const 1, mem_ball_self zero_lt_one, ?_⟩
  have hP0 : Complex.complexPoissonIntegral (fun _ : ℂ ↦ (1 : ℂ)) 0 = 1 :=
    Complex.complexPoissonIntegral_const 1 (mem_ball_self zero_lt_one)
  have hPt0 : conjPoissonIntegral (fun _ : ℂ ↦ (1 : ℂ)) 0 = 0 := by
    simp [conjPoissonIntegral]
  have hC0 : boundaryRieszProj (fun _ : ℂ ↦ (1 : ℂ)) 0 = 1 := by
    rw [boundaryRieszProj_zero_pt, integral_const]
    simp [Measure.real]
  rw [hP0, hPt0, hC0]
  norm_num

/-- For every $\phi \in L^1(\mathbb{T})$ and $z \in \mathbb{D}$, the harmonic conjugate of
$P[\phi]$ agrees with the conjugate Poisson integral $\tilde{P}[\phi]$ (`main.tex:411-413`). -/
theorem harmonicConjugate_complexPoissonIntegral {φ : ℂ → ℂ}
    (hφ : Integrable φ Complex.unitCircleMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicConjugate (Complex.complexPoissonIntegral φ) z = conjPoissonIntegral φ z := by
  have h1 := add_I_mul_harmonicConjugate (Complex.complexPoissonIntegral φ) z
  rw [rieszProjection_complexPoissonIntegral hφ hz] at h1
  have h2 := complexPoissonIntegral_add_I_mul_conjPoissonIntegral hφ hz
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h1 - h2)

/-- Truncated circular Hilbert transform at cutoff $\varepsilon > 0$. -/
noncomputable def circleHilbertTransformTrunc (ε : ℝ) (φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ))⁻¹ *
    ∫ u in {u : ℝ | u ∈ Ioc (-Real.pi) Real.pi ∧ ε < |u|},
      φ (w * Complex.exp (-Complex.I * (u : ℂ))) / (Real.tan (u / 2) : ℂ)

theorem circleHilbertTransformTrunc_def (ε : ℝ) (φ : ℂ → ℂ) (w : ℂ) :
    circleHilbertTransformTrunc ε φ w =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ u in {u : ℝ | u ∈ Ioc (-Real.pi) Real.pi ∧ ε < |u|},
          φ (w * Complex.exp (-Complex.I * (u : ℂ))) / (Real.tan (u / 2) : ℂ) := by
  rfl

/-- The circular Hilbert transform $H(\phi)(w) = \tilde{\phi}(w)$ defined by principal value on
$\mathbb{T}$ (`main.tex:433`, with integration variable $\phi(e^{it})$). -/
noncomputable def circleHilbertTransform (φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦ circleHilbertTransformTrunc ε φ w

theorem circleHilbertTransform_def (φ : ℂ → ℂ) (w : ℂ) :
    circleHilbertTransform φ w =
      limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦ circleHilbertTransformTrunc ε φ w := by
  rfl

/-- Formalization note for `main.tex:433`: if the numerator of the principal-value integrand were
held fixed at $\phi(e^{i\theta})$ instead of $\phi(e^{it})$, oddness of $\cot(u / 2)$ forces every
truncated integral with $\varepsilon > 0$ to vanish identically. -/
theorem hilbertTransform_printed_const_numerator_zero (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ u in {u : ℝ | u ∈ Ioc (-Real.pi) Real.pi ∧ ε < |u|},
      c / (Real.tan (u / 2) : ℂ) = 0 := by
  by_cases hle : Real.pi ≤ ε
  · have hemp : {u : ℝ | u ∈ Ioc (-Real.pi) Real.pi ∧ ε < |u|} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro ⟨h1, h2⟩
      exact not_lt.mpr ((abs_le.mpr ⟨by linarith, h2⟩).trans hle)
    rw [hemp, setIntegral_empty]
  · push Not at hle
    have hdiff :
        {u : ℝ | u ∈ Ioc (-Real.pi) Real.pi ∧ ε < |u|} =ᵐ[volume]
          Ioo (-Real.pi) (-ε) ∪ Ioo ε Real.pi := by
      have hsub1 : Ioo (-Real.pi) (-ε) ∪ Ioo ε Real.pi ⊆
          {u : ℝ | u ∈ Ioc (-Real.pi) Real.pi ∧ ε < |u|} := by
        intro u hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨h1, by linarith⟩, by rw [abs_of_neg (by linarith)]; linarith⟩
        · exact ⟨⟨by linarith, h2.le⟩, by rw [abs_of_pos (by linarith)]; exact h1⟩
      have hsub2 : {u : ℝ | u ∈ Ioc (-Real.pi) Real.pi ∧ ε < |u|} \
          (Ioo (-Real.pi) (-ε) ∪ Ioo ε Real.pi) ⊆ {Real.pi} := by
        intro u ⟨⟨⟨h1, h2⟩, habs⟩, hnot⟩
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
        rcases lt_trichotomy u 0 with huneg | rfl | hupos
        · exfalso
          rw [abs_of_neg huneg] at habs
          rcases hnot.1 with hle1 | hle2 <;> linarith
        · exfalso; simp at habs; linarith
        · rw [abs_of_pos hupos] at habs
          rcases hnot.2 with hle1 | hle2
          · linarith
          · exact mem_singleton_iff.mpr (le_antisymm h2 hle2)
      rw [ae_eq_set]
      exact ⟨measure_mono_null hsub2 (measure_singleton _),
        measure_mono_null (fun u hu ↦ (hu.2 (hsub1 hu.1)).elim) measure_empty⟩
    rw [setIntegral_congr_set hdiff]
    have hdisj : Disjoint (Ioo (-Real.pi) (-ε)) (Ioo ε Real.pi) :=
      Set.disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2, hu2.1]
    have hcot_pos : ∀ u ∈ Ioo ε Real.pi,
        c / (Real.tan (u / 2) : ℂ) = c * ((Real.cos (u / 2) / Real.sin (u / 2) : ℝ) : ℂ) := by
      intro u ⟨hu1, hu2⟩
      have hsin : Real.sin (u / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
      have hcos : Real.cos (u / 2) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
      rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr hsin, Complex.ofReal_ne_zero.mpr hcos]
    have hcot_neg : ∀ u ∈ Ioo (-Real.pi) (-ε),
        c / (Real.tan (u / 2) : ℂ) = c * ((Real.cos (u / 2) / Real.sin (u / 2) : ℝ) : ℂ) := by
      intro u ⟨hu1, hu2⟩
      have hsin : Real.sin (u / 2) ≠ 0 := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := -(u / 2)) (by linarith)
          (by linarith [Real.pi_pos])
        intro hz
        rw [Real.sin_neg, hz, neg_zero] at hpos
        exact lt_irrefl 0 hpos
      have hcos : Real.cos (u / 2) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩).ne'
      rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr hsin, Complex.ofReal_ne_zero.mpr hcos]
    have hint_pos : IntegrableOn (fun u : ℝ ↦ c / (Real.tan (u / 2) : ℂ))
        (Ioo ε Real.pi) volume := by
      refine ((ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self).congr_fun
        (fun u hu ↦ (hcot_pos u hu).symm) measurableSet_Ioo
      refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
      refine ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn).div
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn) fun u hu ↦ ?_
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1])
        (by linarith [hu.2, Real.pi_pos])).ne'
    have hint_neg : IntegrableOn (fun u : ℝ ↦ c / (Real.tan (u / 2) : ℂ))
        (Ioo (-Real.pi) (-ε)) volume := by
      refine ((ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self).congr_fun
        (fun u hu ↦ (hcot_neg u hu).symm) measurableSet_Ioo
      refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
      refine ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn).div
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn) fun u hu ↦ ?_
      have hpos := Real.sin_pos_of_pos_of_lt_pi (x := -(u / 2)) (by linarith [hu.2])
        (by linarith [hu.1, Real.pi_pos])
      intro hz
      change Real.sin (u / 2) = 0 at hz
      rw [Real.sin_neg, hz, neg_zero] at hpos
      exact lt_irrefl 0 hpos
    have hneg_eq : ∫ u in Ioo (-Real.pi) (-ε), c / (Real.tan (u / 2) : ℂ) =
        -(∫ u in Ioo ε Real.pi, c / (Real.tan (u / 2) : ℂ)) := by
      have h1 : ∫ u in Ioo (-Real.pi) (-ε), c / (Real.tan (u / 2) : ℂ) =
          ∫ u in (-Real.pi)..(-ε), c / (Real.tan (u / 2) : ℂ) := by
        rw [intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have h2 : ∫ u in Ioo ε Real.pi, c / (Real.tan (u / 2) : ℂ) =
          ∫ u in ε..Real.pi, c / (Real.tan (u / 2) : ℂ) := by
        rw [intervalIntegral.integral_of_le hle.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have h3 := intervalIntegral.integral_comp_neg
        (f := fun u : ℝ ↦ c / (Real.tan (u / 2) : ℂ)) (a := ε) (b := Real.pi)
      rw [h1, h2, ← h3, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [neg_div, Real.tan_neg, Complex.ofReal_neg, div_neg]
    rw [setIntegral_union hdisj measurableSet_Ioo hint_neg hint_pos, hneg_eq, neg_add_cancel]

/-! ### Absolutely continuous boundary functions and polar derivatives -/

/-- A function $F : \mathbb{C} \to \mathbb{C}$ on $\mathbb{T}$ is *absolutely continuous on the unit
circle* if $t \mapsto F(e^{it})$ is absolutely continuous on $[0, 2\pi]$ (`main.tex:307`). -/
def IsBoundaryAC (F : ℂ → ℂ) : Prop :=
  AbsolutelyContinuousOnInterval (fun t : ℝ ↦ F (Complex.exp (Complex.I * (t : ℂ))))
    0 (2 * Real.pi)

theorem isBoundaryAC_def (F : ℂ → ℂ) :
    IsBoundaryAC F =
      AbsolutelyContinuousOnInterval (fun t : ℝ ↦ F (Complex.exp (Complex.I * (t : ℂ))))
        0 (2 * Real.pi) := by
  rfl

theorem isBoundaryAC_iff {F : ℂ → ℂ} :
    IsBoundaryAC F ↔
      AbsolutelyContinuousOnInterval (fun t : ℝ ↦ F (Complex.exp (Complex.I * (t : ℂ))))
        0 (2 * Real.pi) := by
  rfl

/-- Angular derivative $\dot{F}(w) = \left.\frac{d}{ds} F(w e^{is})\right|_{s = 0}$, matching
$\dot{F}(e^{it}) = \frac{d}{dt} F(e^{it})$ everywhere on $\mathbb{R}$ (`main.tex:307`). -/
noncomputable def boundaryAngularDeriv (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  deriv (fun s : ℝ ↦ F (w * Complex.exp (Complex.I * (s : ℂ)))) 0

theorem boundaryAngularDeriv_def (F : ℂ → ℂ) (w : ℂ) :
    boundaryAngularDeriv F w =
      deriv (fun s : ℝ ↦ F (w * Complex.exp (Complex.I * (s : ℂ)))) 0 := by
  rfl

/-- Pointwise agreement $\dot{F}(e^{it}) = \frac{d}{dt}(s \mapsto F(e^{is}))(t)$ for every
$t \in \mathbb{R}$. -/
theorem boundaryAngularDeriv_unitCircleParam (F : ℂ → ℂ) (t : ℝ) :
    boundaryAngularDeriv F (Complex.unitCircleParam t) =
      deriv (fun u : ℝ ↦ F (Complex.exp (Complex.I * (u : ℂ)))) t := by
  rw [boundaryAngularDeriv_def, Complex.unitCircleParam_def]
  let g : ℝ → ℂ := fun u ↦ F (Complex.exp (Complex.I * (u : ℂ)))
  have hfun : (fun s : ℝ ↦ F (Complex.exp (Complex.I * (t : ℂ)) *
        Complex.exp (Complex.I * (s : ℂ)))) = fun s : ℝ ↦ g (s + t) := by
    ext s
    dsimp only [g]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [hfun]
  simpa [g] using deriv_comp_add_const g t 0

/-- Polar angular derivative $f_\theta(z) = i (z f_z(z) - \bar{z} f_{\bar{z}}(z))$
(`main.tex:531`). -/
noncomputable def polarThetaDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.I * (z * Complex.planarWirtingerDeriv f z -
    conj z * Complex.planarWirtingerDerivBar f z)

theorem polarThetaDeriv_def (f : ℂ → ℂ) (z : ℂ) :
    polarThetaDeriv f z =
      Complex.I * (z * Complex.planarWirtingerDeriv f z -
        conj z * Complex.planarWirtingerDerivBar f z) := by
  rfl

@[simp]
theorem polarThetaDeriv_zero_pt (f : ℂ → ℂ) : polarThetaDeriv f 0 = 0 := by
  simp [polarThetaDeriv]

/-- Polar radial derivative $f_r(z) = f_z(z) e^{i\theta} + f_{\bar{z}}(z) e^{-i\theta}$ for
$z = r e^{i\theta} \ne 0$, extended by $0$ at $z = 0$ (`main.tex:531`). -/
noncomputable def polarRadialDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0
  else Complex.planarWirtingerDeriv f z * (z / (‖z‖ : ℂ)) +
    Complex.planarWirtingerDerivBar f z * (conj z / (‖z‖ : ℂ))

theorem polarRadialDeriv_def (f : ℂ → ℂ) (z : ℂ) :
    polarRadialDeriv f z =
      if z = 0 then 0
      else Complex.planarWirtingerDeriv f z * (z / (‖z‖ : ℂ)) +
        Complex.planarWirtingerDerivBar f z * (conj z / (‖z‖ : ℂ)) := by
  rfl

/-- Scaled polar radial derivative $(r f_r)(z) = |z| f_r(z) = z f_z(z) + \bar{z} f_{\bar{z}}(z)$
(`main.tex:534-539`). -/
noncomputable def scaledPolarRadialDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (‖z‖ : ℂ) * polarRadialDeriv f z

theorem scaledPolarRadialDeriv_def (f : ℂ → ℂ) (z : ℂ) :
    scaledPolarRadialDeriv f z = (‖z‖ : ℂ) * polarRadialDeriv f z := by
  rfl

/-- Smooth coordinate formula $(r f_r)(z) = z f_z(z) + \bar{z} f_{\bar{z}}(z)$ valid for all
$z \in \mathbb{C}$, including $z = 0$. -/
theorem scaledPolarRadialDeriv_eq (f : ℂ → ℂ) (z : ℂ) :
    scaledPolarRadialDeriv f z =
      z * Complex.planarWirtingerDeriv f z + conj z * Complex.planarWirtingerDerivBar f z := by
  rw [scaledPolarRadialDeriv_def, polarRadialDeriv_def]
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hnorm_ne]

@[simp]
theorem scaledPolarRadialDeriv_zero_pt (f : ℂ → ℂ) : scaledPolarRadialDeriv f 0 = 0 := by
  simp [scaledPolarRadialDeriv_eq]

/-- Fundamental polar-Wirtinger identity $2 i z f_z(z) = f_\theta(z) + i (r f_r)(z)$
(`main.tex:536`). -/
theorem two_mul_I_mul_planarWirtingerDeriv_eq (f : ℂ → ℂ) (z : ℂ) :
    2 * Complex.I * z * Complex.planarWirtingerDeriv f z =
      polarThetaDeriv f z + Complex.I * scaledPolarRadialDeriv f z := by
  rw [polarThetaDeriv_def, scaledPolarRadialDeriv_eq]
  ring

/-- If $f$ is harmonic on $\mathbb{D}$, then both $f_\theta$ and $r f_r$ are harmonic on
$\mathbb{D}$, and $r f_r$ is the normalized harmonic conjugate of $f_\theta$
(`main.tex:534-540`). -/
theorem harmonicOnNhd_polarThetaDeriv_and_conjugate {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    InnerProductSpace.HarmonicOnNhd (polarThetaDeriv f) (ball (0 : ℂ) 1) ∧
      InnerProductSpace.HarmonicOnNhd (scaledPolarRadialDeriv f) (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        harmonicConjugate (polarThetaDeriv f) z = scaledPolarRadialDeriv f z := by
  have hfz_an : AnalyticOnNhd ℂ (fun z ↦ z * Complex.planarWirtingerDeriv f z)
      (ball (0 : ℂ) 1) := by
    refine analyticOnNhd_id.mul ?_
    exact ((Complex.analyticOnNhd_harmonicAnalyticPart hf).deriv).congr isOpen_ball fun z hz ↦
      Complex.deriv_harmonicAnalyticPart hf hz
  have hfzb_an : AnalyticOnNhd ℂ (fun z ↦ z * conj (Complex.planarWirtingerDerivBar f z))
      (ball (0 : ℂ) 1) := by
    refine analyticOnNhd_id.mul ?_
    exact ((Complex.analyticOnNhd_harmonicCoanalyticPart hf).deriv).congr isOpen_ball fun z hz ↦
      Complex.deriv_harmonicCoanalyticPart hf hz
  have hθ_eq : ∀ z, polarThetaDeriv f z =
      (Complex.I * (z * Complex.planarWirtingerDeriv f z)) +
        conj (Complex.I * (z * conj (Complex.planarWirtingerDerivBar f z))) := fun z ↦ by
    rw [polarThetaDeriv_def]
    simp only [map_mul, Complex.conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hr_eq : ∀ z, scaledPolarRadialDeriv f z =
      (z * Complex.planarWirtingerDeriv f z) +
        conj (z * conj (Complex.planarWirtingerDerivBar f z)) := fun z ↦ by
    rw [scaledPolarRadialDeriv_eq]
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hθ_harm : InnerProductSpace.HarmonicOnNhd (polarThetaDeriv f) (ball (0 : ℂ) 1) := by
    have h := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
      ((analyticOnNhd_const (v := Complex.I)).mul hfz_an)
      ((analyticOnNhd_const (v := Complex.I)).mul hfzb_an)
    rwa [show (fun z ↦ Complex.I * (z * Complex.planarWirtingerDeriv f z) +
        conj (Complex.I * (z * conj (Complex.planarWirtingerDerivBar f z)))) = polarThetaDeriv f
      from funext fun z ↦ (hθ_eq z).symm] at h
  have hr_harm : InnerProductSpace.HarmonicOnNhd (scaledPolarRadialDeriv f) (ball (0 : ℂ) 1) := by
    have h := Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hfz_an hfzb_an
    rwa [show (fun z ↦ z * Complex.planarWirtingerDeriv f z +
        conj (z * conj (Complex.planarWirtingerDerivBar f z))) = scaledPolarRadialDeriv f
      from funext fun z ↦ (hr_eq z).symm] at h
  refine ⟨hθ_harm, hr_harm, fun z hz ↦ ?_⟩
  have hproj : rieszProjection (polarThetaDeriv f) z =
      Complex.I * (z * Complex.planarWirtingerDeriv f z) :=
    Complex.harmonicAnalyticPart_eq_of_add_conj
      ((analyticOnNhd_const (v := Complex.I)).mul hfz_an).differentiableOn
      ((analyticOnNhd_const (v := Complex.I)).mul hfzb_an).differentiableOn
      (by simp) (fun w _ ↦ hθ_eq w) hz
  rw [harmonicConjugate_def, hproj, polarThetaDeriv_zero_pt, sub_zero]
  have hrel := two_mul_I_mul_planarWirtingerDeriv_eq f z
  exact mul_left_cancel₀ Complex.I_ne_zero (by
    calc
      Complex.I * (-Complex.I * (2 * (Complex.I * (z * Complex.planarWirtingerDeriv f z)) -
          polarThetaDeriv f z))
          = (-(Complex.I * Complex.I)) *
              (2 * Complex.I * z * Complex.planarWirtingerDeriv f z - polarThetaDeriv f z) := by
            ring
      _ = 2 * Complex.I * z * Complex.planarWirtingerDeriv f z - polarThetaDeriv f z := by
            rw [Complex.I_mul_I]; ring
      _ = Complex.I * scaledPolarRadialDeriv f z := by linear_combination hrel)

end Papers.arxiv_2302_09623
