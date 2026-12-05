module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import PaperLib.Probability.BrownianMotion.KilledBessel

import PaperLib.Probability.BrownianMotion.BridgeMaxTail
import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# First Exit Time Laplace Transform of the 3-Dimensional Bessel Process (`(LT1)`)

Section 6 of Salminen and Vignat (`arXiv:2303.05942v1`, `main.tex:784-808`), defining the first
exit time $H_1 = \inf\{t \ge 0 : R_t \ge 1\}$ of a 3-dimensional Bessel process initiated at $0$,
proving the exponential Bessel martingale
$e^{-\alpha t} \sinh(\sqrt{2\alpha}\, R_t) / (\sqrt{2\alpha}\, R_t)$, and establishing the
Borodin–Salminen Laplace transform formula `(LT1)`:
$\mathbb{E}[e^{-\alpha H_1}] = \sqrt{2\alpha} / \sinh(\sqrt{2\alpha})$ for $\alpha > 0$.

## Main declarations

* `Papers.«arxiv-2303.05942».bessel3DExitTime`: first exit time $H_1$ of `bessel3D 0 W` from
  $[0, 1)$.
* `Papers.«arxiv-2303.05942».sinhDiv`: continuous even extension of $\sinh(u)/u$ to $u = 0$.
* `Papers.«arxiv-2303.05942».besselExpMartingale`: exponential Bessel martingale
  $e^{-\alpha t}\,\mathrm{sinhDiv}(\sqrt{2\alpha}\, R_t)$.
* `Papers.«arxiv-2303.05942».bessel3D_exitTime_laplace`: Laplace transform identity `(LT1)`.
* `Papers.«arxiv-2303.05942».exists_bessel3D_exitTime_witness`: joint non-vacuity witness on
  `piGluedWienerProcess (Fin 3)` / `piGluedWienerMeasure (Fin 3)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 6,
lines 784–808: definition of $H_1$ at line 786 and `(LT1)` at lines 804–808).
-/

public section

noncomputable section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2303_05942

/-! ### 1. First Exit Time `H₁` of the 3D Bessel Process (`main.tex:784-787`) -/

section ExitTime

/-- First exit time $H_1 = \inf\{t \ge 0 : R_t \ge 1\}$ of the 3-dimensional Bessel process
`bessel3D 0 W` from $[0, 1)$. -/
def bessel3DExitTime {Ω : Type*} (W : Fin 3 → ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  MeasureTheory.firstExitTime (bessel3D 0 W) (Set.Iio 1) ω

/-- Definitional unfolding of `bessel3DExitTime`. -/
theorem bessel3DExitTime_def {Ω : Type*} (W : Fin 3 → ℝ≥0 → Ω → ℝ) :
    bessel3DExitTime W = MeasureTheory.firstExitTime (bessel3D 0 W) (Set.Iio 1) := by rfl

/-- Pointwise evaluation of `bessel3DExitTime`. -/
@[simp]
theorem bessel3DExitTime_apply {Ω : Type*} (W : Fin 3 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bessel3DExitTime W ω = MeasureTheory.firstExitTime (bessel3D 0 W) (Set.Iio 1) ω := by rfl

/-- `bessel3DExitTime` coincides with the first exit time of `euclideanDisplacedProcess 0 W` from
the open unit ball `Metric.ball 0 1` in $\mathbb{R}^3$. -/
theorem bessel3DExitTime_eq_firstExitTime_ball {Ω : Type*} (W : Fin 3 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    bessel3DExitTime W ω =
      MeasureTheory.firstExitTime (euclideanDisplacedProcess 0 W) (Metric.ball 0 1) ω := by
  simp only [bessel3DExitTime_apply, MeasureTheory.firstExitTime_apply, Set.mem_Iio,
    Metric.mem_ball, dist_zero_right, bessel3D_zero, norm_euclideanDisplacedProcess]

/-- `bessel3DExitTime W` is an `ℱ`-stopping time whenever each coordinate `W i` is `ℱ`-adapted
and has continuous sample paths. -/
theorem isStoppingTime_bessel3DExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hadp : ∀ i : Fin 3, Adapted ℱ (W i))
    (hcont : ∀ i ω, Continuous (W i · ω)) :
    IsStoppingTime ℱ (bessel3DExitTime W) := by
  have hadp_R : Adapted ℱ (bessel3D 0 W) := fun t ↦ by
    have heq : bessel3D 0 W t = fun ω ↦ ‖euclideanDisplacedProcess 0 W t ω‖ :=
      funext fun ω ↦ by rw [bessel3D_zero, norm_euclideanDisplacedProcess]
    rw [heq]
    exact continuous_norm.measurable.comp (adapted_euclideanDisplacedProcess 0 hadp t)
  exact MeasureTheory.Adapted.isStoppingTime_firstExitTime hadp_R
    (fun ω ↦ continuous_bessel3D fun i ↦ hcont i ω) isOpen_Iio

/-- `bessel3DExitTime W` is measurable whenever coordinate evaluations are measurable and paths
are continuous. -/
theorem measurable_bessel3DExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ i : Fin 3, ∀ t : ℝ≥0, Measurable (W i t))
    (hcont : ∀ i ω, Continuous (W i · ω)) :
    Measurable (bessel3DExitTime W) := by
  have hmeas_R : ∀ t, Measurable (bessel3D 0 W t) := fun t ↦ by
    have heq : bessel3D 0 W t = fun ω ↦ ‖euclideanDisplacedProcess 0 W t ω‖ :=
      funext fun ω ↦ by rw [bessel3D_zero, norm_euclideanDisplacedProcess]
    rw [heq]
    exact continuous_norm.measurable.comp (measurable_euclideanDisplacedProcess 0 hmeas t)
  exact MeasureTheory.measurable_firstExitTime hmeas_R
    (fun ω ↦ continuous_bessel3D fun i ↦ hcont i ω) isOpen_Iio

/-- Almost-sure finiteness of `bessel3DExitTime` under `IsIndepPreBrownian W P`. -/
theorem bessel3DExitTime_lt_top_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin 3 → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P) :
    ∀ᵐ ω ∂P, bessel3DExitTime W ω < ⊤ := by
  simpa only [bessel3DExitTime_eq_firstExitTime_ball] using
    hW.ae_firstExitTime_lt_top_of_isBounded 0 Metric.isBounded_ball

/-- Almost-sure finiteness of `bessel3DExitTime` under `IsFilteredIndepPreBrownian ℱ W P`. -/
theorem ae_bessel3DExitTime_lt_top_of_filtered {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) :
    ∀ᵐ ω ∂P, bessel3DExitTime W ω < ⊤ := by
  have := hW.isProbabilityMeasure
  let W1 : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ ↦ W 0
  have hW1 : IsIndepPreBrownian W1 P := by
    refine ⟨this, fun _ ↦ hW.2.1 0, ?_⟩
    rw [iIndepFun_iff]
    intro s f hf
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
    · simp
    · have hs : s = {a} := by
        ext b; exact ⟨fun hb ↦ Finset.mem_singleton.mpr (Subsingleton.elim b a),
          fun hb ↦ Finset.mem_singleton.mp hb ▸ ha⟩
      subst hs; simp
  have hae := hW1.ae_firstExitTime_lt_top_of_isBounded 0
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1))
  filter_upwards [hae] with ω hω
  rw [bessel3DExitTime_eq_firstExitTime_ball]
  have hex : ∃ r : ℝ≥0, euclideanDisplacedProcess 0 W1 r ω ∉ Metric.ball 0 1 := by
    by_contra hnone; push Not at hnone
    have hemp : {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, t = (r : WithTop ℝ≥0) ∧
        euclideanDisplacedProcess 0 W1 r ω ∉ Metric.ball 0 1} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_not]
      rintro r rfl; exact hnone r
    rw [MeasureTheory.firstExitTime_apply, hemp, sInf_empty] at hω
    exact lt_irrefl (⊤ : WithTop ℝ≥0) hω
  obtain ⟨r, hr⟩ := hex
  have h1 : 1 ≤ |W 0 r ω| := by
    have hnorm : 1 ≤ ‖euclideanDisplacedProcess 0 W1 r ω‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hr
    simpa [norm_euclideanDisplacedProcess, besselProcess_apply, squaredBesselProcess_apply,
      Fin.sum_univ_one, W1, Real.sqrt_sq_eq_abs] using hnorm
  have hnot : euclideanDisplacedProcess 0 W r ω ∉ Metric.ball 0 1 := by
    simp only [Metric.mem_ball, dist_zero_right, not_lt]
    have hle : |W 0 r ω| ≤ ‖euclideanDisplacedProcess 0 W r ω‖ := by
      simpa [Real.norm_eq_abs, euclideanDisplacedProcess_apply] using
        PiLp.norm_apply_le (euclideanDisplacedProcess 0 W r ω) 0
    exact h1.trans hle
  exact (MeasureTheory.firstExitTime_le_of_notMem hnot).trans_lt (WithTop.coe_lt_top r)

/-- When `W` starts at `0` with continuous paths and `bessel3DExitTime W ω < ⊤`, the 3D Bessel
process attains value `1` at `(bessel3DExitTime W ω).untopD 0`. -/
theorem bessel3D_untop_bessel3DExitTime_eq_one {Ω : Type*} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i : Fin 3, Continuous (W i · ω)) (h0 : ∀ i : Fin 3, W i 0 ω = 0)
    (hfin : bessel3DExitTime W ω < ⊤) :
    bessel3D 0 W ((bessel3DExitTime W ω).untopD 0) ω = 1 := by
  have hR0 : bessel3D 0 W 0 ω ∈ Set.Iio (1 : ℝ) := by
    simp [besselProcess_apply, squaredBesselProcess_apply, h0]
  have hfront := MeasureTheory.mem_frontier_of_firstExitTime_lt_top isOpen_Iio
    (continuous_bessel3D hcont) hR0 hfin
  simpa [frontier_Iio] using hfront

/-- For continuous `W` starting at `0`, `bessel3D 0 W t ω ≤ 1` for all `t` up to
`bessel3DExitTime W ω`. -/
theorem bessel3D_le_one_of_le_bessel3DExitTime {Ω : Type*} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i : Fin 3, Continuous (W i · ω)) (h0 : ∀ i : Fin 3, W i 0 ω = 0)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ bessel3DExitTime W ω) :
    bessel3D 0 W t ω ≤ 1 := by
  have hR0 : bessel3D 0 W 0 ω ∈ closure (Set.Iio (1 : ℝ)) := by
    apply subset_closure
    simp [besselProcess_apply, squaredBesselProcess_apply, h0]
  have hmem := MeasureTheory.mem_closure_of_le_firstExitTime
    (continuous_bessel3D hcont) hR0 ht
  simpa [closure_Iio] using hmem

end ExitTime

/-! ### 2. `sinhDiv` and the Exponential Bessel Martingale (`main.tex:804-808`) -/

section SinhDivAndMartingaleDef

/-- Continuous even extension of $\sinh(u) / u$ to $\mathbb{R}$, with `sinhDiv 0 = 1`. -/
def sinhDiv (u : ℝ) : ℝ := if u = 0 then 1 else Real.sinh u / u

/-- Definitional unfolding of `sinhDiv`. -/
theorem sinhDiv_def (u : ℝ) : sinhDiv u = if u = 0 then 1 else Real.sinh u / u := by rfl

/-- Pointwise evaluation of `sinhDiv`. -/
theorem sinhDiv_apply (u : ℝ) : sinhDiv u = if u = 0 then 1 else Real.sinh u / u := by rfl

/-- `sinhDiv` takes value `1` at `0`. -/
@[simp]
theorem sinhDiv_zero : sinhDiv 0 = 1 := by simp [sinhDiv_apply]

/-- `sinhDiv` is an even function: `sinhDiv (-u) = sinhDiv u`. -/
@[simp]
theorem sinhDiv_neg (u : ℝ) : sinhDiv (-u) = sinhDiv u := by
  by_cases hu : u = 0
  · subst hu; simp
  · simp [sinhDiv_apply, hu, Real.sinh_neg, div_neg, neg_div]

private lemma hasDerivAt_sinh_local (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  rw [show Real.sinh = fun y ↦ (Real.exp y - Real.exp (-y)) / 2 from
    funext Real.sinh_eq, Real.cosh_eq]
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  exact ((h1.sub h2).div_const 2).congr_deriv (by ring)

/-- Exact integral representation $\mathrm{sinhDiv}(u) = \int_0^1 \cosh(u t)\,dt$ for all
`u : ℝ`. -/
theorem sinhDiv_eq_integral_cosh (u : ℝ) :
    sinhDiv u = ∫ t in (0 : ℝ)..1, Real.cosh (u * t) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.sinh (u * s) / u) (Real.cosh (u * t)) t := fun t _ ↦ by
      have hm : HasDerivAt (fun s : ℝ ↦ u * s) u t := by
        simpa using (hasDerivAt_id t).const_mul u
      have hc := (hasDerivAt_sinh_local (u * t)).comp t hm
      exact (hc.div_const u).congr_deriv (by field_simp [hu])
    have hint : IntervalIntegrable (fun t ↦ Real.cosh (u * t)) volume 0 1 :=
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [sinhDiv_apply, hu]

private lemma one_le_cosh_local (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have hx : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg]
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  have hmul : 2 * Real.exp x ≤ Real.exp x * Real.exp x + 1 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hmul hx.le
  rw [mul_div_cancel_right₀ _ hx.ne', add_div, mul_div_cancel_right₀ _ hx.ne', one_div] at hdiv
  linarith

private lemma cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
  have h2 : 0 ≤ 1 - Real.exp (-a - b) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hid : (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) =
      (Real.exp b - Real.exp a) * (1 - Real.exp (-a - b)) := by
    have ha' : Real.exp b * Real.exp (-a - b) = Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb' : Real.exp a * Real.exp (-a - b) = Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [mul_sub (Real.exp b - Real.exp a) 1 (Real.exp (-a - b)),
      sub_mul (Real.exp b) (Real.exp a) (Real.exp (-a - b))]
  linarith [mul_nonneg h1 h2]

/-- Global lower bound `1 ≤ sinhDiv u` for all `u : ℝ`. -/
theorem one_le_sinhDiv (u : ℝ) : 1 ≤ sinhDiv u := by
  rw [sinhDiv_eq_integral_cosh]
  calc (1 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by simp
    _ ≤ ∫ t in (0 : ℝ)..1, Real.cosh (u * t) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (continuous_const.intervalIntegrable _ _)
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
        fun t _ ↦ one_le_cosh_local _

/-- Strict positivity `0 < sinhDiv u` for all `u : ℝ`. -/
theorem sinhDiv_pos (u : ℝ) : 0 < sinhDiv u := lt_of_lt_of_le zero_lt_one (one_le_sinhDiv u)

/-- Exponential domination `sinhDiv u ≤ Real.exp |u|` for all `u : ℝ`. -/
theorem sinhDiv_le_exp_abs (u : ℝ) : sinhDiv u ≤ Real.exp |u| := by
  rw [sinhDiv_eq_integral_cosh]
  calc ∫ t in (0 : ℝ)..1, Real.cosh (u * t)
      ≤ ∫ _ in (0 : ℝ)..1, Real.exp |u| := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t ht ↦ ?_
        rw [Real.cosh_eq]
        have hle1 : Real.exp (u * t) ≤ Real.exp |u| := Real.exp_le_exp.mpr <|
          (le_abs_self _).trans <| by
            rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_right (abs_nonneg _) ht.2
        have hle2 : Real.exp (-(u * t)) ≤ Real.exp |u| := Real.exp_le_exp.mpr <|
          (neg_le_abs _).trans <| by
            rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_right (abs_nonneg _) ht.2
        linarith
    _ = Real.exp |u| := by simp

/-- Monotonicity of `sinhDiv` on `[0, ∞)`. -/
theorem sinhDiv_mono_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : sinhDiv u ≤ sinhDiv v := by
  rw [sinhDiv_eq_integral_cosh, sinhDiv_eq_integral_cosh]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    fun t ht ↦ cosh_le_cosh_of_nonneg (mul_nonneg hu ht.1) (mul_le_mul_of_nonneg_right huv ht.1)

/-- Continuity of `sinhDiv` on `ℝ`. -/
theorem continuous_sinhDiv : Continuous sinhDiv := by
  rw [show sinhDiv = fun u ↦ ∫ t in (0 : ℝ)..1, Real.cosh (u * t) from
    funext sinhDiv_eq_integral_cosh]
  have hc : Continuous (Function.uncurry fun u t : ℝ ↦ Real.cosh (u * t)) :=
    Real.continuous_cosh.comp (continuous_fst.mul continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

/-- Exponential Bessel martingale $M_t^\alpha = e^{-\alpha t}\, \mathrm{sinhDiv}(\sqrt{2\alpha}\,
R_t)$ for the 3D Bessel process `bessel3D 0 W`. -/
def besselExpMartingale {Ω : Type*} (α : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  Real.exp (-α * (t : ℝ)) * sinhDiv (Real.sqrt (2 * α) * bessel3D 0 W t ω)

/-- Definitional unfolding of `besselExpMartingale`. -/
theorem besselExpMartingale_def {Ω : Type*} (α : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) :
    besselExpMartingale α W = fun (t : ℝ≥0) (ω : Ω) ↦
      Real.exp (-α * (t : ℝ)) * sinhDiv (Real.sqrt (2 * α) * bessel3D 0 W t ω) := by rfl

/-- Pointwise evaluation of `besselExpMartingale`. -/
@[simp]
theorem besselExpMartingale_apply {Ω : Type*} (α : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) :
    besselExpMartingale α W t ω =
      Real.exp (-α * (t : ℝ)) * sinhDiv (Real.sqrt (2 * α) * bessel3D 0 W t ω) := by rfl

end SinhDivAndMartingaleDef

/-! ### 3. 1D Bessel3D Laplace-Spherical Integral Identity -/

section BesselTransitionIntegral

private lemma heatKernel1D_shift_mul_exp_eq {h : ℝ} (hh : 0 < h) (c a y : ℝ) :
    heatKernel1D h (y - c) * Real.exp (a * y) =
      Real.exp (a * c + a ^ 2 * h / 2) * heatKernel1D h (y - (c + a * h)) := by
  rw [heatKernel1D_of_pos hh, heatKernel1D_of_pos hh]
  have hexp : Real.exp (-(y - c) ^ 2 / (2 * h)) * Real.exp (a * y) =
      Real.exp (a * c + a ^ 2 * h / 2) * Real.exp (-(y - (c + a * h)) ^ 2 / (2 * h)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hh.ne']
    ring
  calc (√(2 * Real.pi * h))⁻¹ * Real.exp (-(y - c) ^ 2 / (2 * h)) * Real.exp (a * y)
      = (√(2 * Real.pi * h))⁻¹ *
          (Real.exp (-(y - c) ^ 2 / (2 * h)) * Real.exp (a * y)) := by ring
    _ = (√(2 * Real.pi * h))⁻¹ *
          (Real.exp (a * c + a ^ 2 * h / 2) *
            Real.exp (-(y - (c + a * h)) ^ 2 / (2 * h))) := by rw [hexp]
    _ = _ := by ring

private lemma integrable_heatKernel1D_shift_mul_exp {h : ℝ} (hh : 0 < h) (c a : ℝ) :
    Integrable (fun y : ℝ ↦ heatKernel1D h (y - c) * Real.exp (a * y)) volume := by
  have heq : (fun y : ℝ ↦ heatKernel1D h (y - c) * Real.exp (a * y)) =
      fun y ↦ Real.exp (a * c + a ^ 2 * h / 2) * heatKernel1D h (y - (c + a * h)) :=
    funext (heatKernel1D_shift_mul_exp_eq hh c a)
  rw [heq]
  exact ((integrable_heatKernel1D h).comp_sub_right (c + a * h)).const_mul _

private lemma integral_heatKernel1D_shift_mul_exp {h : ℝ} (hh : 0 < h) (c a : ℝ) :
    ∫ y : ℝ, heatKernel1D h (y - c) * Real.exp (a * y) =
      Real.exp (a * c + a ^ 2 * h / 2) := by
  have heq : (fun y : ℝ ↦ heatKernel1D h (y - c) * Real.exp (a * y)) =
      fun y ↦ Real.exp (a * c + a ^ 2 * h / 2) * heatKernel1D h (y - (c + a * h)) :=
    funext (heatKernel1D_shift_mul_exp_eq hh c a)
  rw [heq, integral_const_mul, integral_sub_right_eq_self (heatKernel1D h) (c + a * h),
    integral_heatKernel1D hh, mul_one]

private lemma integrable_id_mul_heatKernel1D {h : ℝ} (hh : 0 < h) :
    Integrable (fun z : ℝ ↦ z * heatKernel1D h z) volume := by
  have hdom : Integrable (fun z : ℝ ↦
      heatKernel1D h (z - 0) * Real.exp (1 * z) +
        heatKernel1D h (z - 0) * Real.exp (-1 * z)) volume :=
    (integrable_heatKernel1D_shift_mul_exp hh 0 1).add
      (integrable_heatKernel1D_shift_mul_exp hh 0 (-1))
  refine hdom.mono' (measurable_id.mul (measurable_heatKernel1D h)).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  have hnz : 0 ≤ heatKernel1D h z := heatKernel1D_nonneg h z
  have hz : |z| ≤ Real.exp z + Real.exp (-z) := by
    have h1 : |z| ≤ Real.exp |z| := by linarith [Real.add_one_le_exp |z|]
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0] at h1 ⊢; linarith [Real.exp_pos (-z)]
    · rw [abs_of_neg hz0] at h1 ⊢; linarith [Real.exp_pos z]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnz]
  calc |z| * heatKernel1D h z
      ≤ (Real.exp z + Real.exp (-z)) * heatKernel1D h z :=
        mul_le_mul_of_nonneg_right hz hnz
    _ = heatKernel1D h (z - 0) * Real.exp (1 * z) +
          heatKernel1D h (z - 0) * Real.exp (-1 * z) := by
        simp only [sub_zero, one_mul, neg_mul]; ring

private lemma integral_id_mul_heatKernel1D {h : ℝ} (_hh : 0 < h) :
    ∫ z : ℝ, z * heatKernel1D h z = 0 := by
  have hneg : ∫ z : ℝ, z * heatKernel1D h z = -∫ z : ℝ, z * heatKernel1D h z := by
    conv_lhs => rw [← integral_neg_eq_self (fun z : ℝ ↦ z * heatKernel1D h z) volume]
    simp only [heatKernel1D_neg, neg_mul, integral_neg]
  linarith

private lemma integrable_id_mul_heatKernel1D_mul_exp {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Integrable (fun y : ℝ ↦ y * heatKernel1D h y * Real.exp (a * y)) volume := by
  have heq : (fun y : ℝ ↦ y * heatKernel1D h y * Real.exp (a * y)) = fun y ↦
      Real.exp (a ^ 2 * h / 2) * ((y - a * h) * heatKernel1D h (y - a * h)) +
        (a * h * Real.exp (a ^ 2 * h / 2)) * heatKernel1D h (y - a * h) := by
    ext y
    have h0 := heatKernel1D_shift_mul_exp_eq hh 0 a y
    rw [sub_zero, mul_zero, zero_add, zero_add] at h0
    calc y * heatKernel1D h y * Real.exp (a * y)
        = y * (heatKernel1D h y * Real.exp (a * y)) := by ring
      _ = y * (Real.exp (a ^ 2 * h / 2) * heatKernel1D h (y - a * h)) := by rw [h0]
      _ = _ := by ring
  rw [heq]
  exact (((integrable_id_mul_heatKernel1D hh).comp_sub_right (a * h)).const_mul _).add
    (((integrable_heatKernel1D h).comp_sub_right (a * h)).const_mul _)

private lemma integral_id_mul_heatKernel1D_mul_exp {h : ℝ} (hh : 0 < h) (a : ℝ) :
    ∫ y : ℝ, y * heatKernel1D h y * Real.exp (a * y) = a * h * Real.exp (a ^ 2 * h / 2) := by
  have heq : (fun y : ℝ ↦ y * heatKernel1D h y * Real.exp (a * y)) = fun y ↦
      Real.exp (a ^ 2 * h / 2) * ((y - a * h) * heatKernel1D h (y - a * h)) +
        (a * h * Real.exp (a ^ 2 * h / 2)) * heatKernel1D h (y - a * h) := by
    ext y
    have h0 := heatKernel1D_shift_mul_exp_eq hh 0 a y
    rw [sub_zero, mul_zero, zero_add, zero_add] at h0
    calc y * heatKernel1D h y * Real.exp (a * y)
        = y * (heatKernel1D h y * Real.exp (a * y)) := by ring
      _ = y * (Real.exp (a ^ 2 * h / 2) * heatKernel1D h (y - a * h)) := by rw [h0]
      _ = _ := by ring
  rw [heq, integral_add (((integrable_id_mul_heatKernel1D hh).comp_sub_right (a * h)).const_mul _)
    (((integrable_heatKernel1D h).comp_sub_right (a * h)).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub_right_eq_self (fun z : ℝ ↦ z * heatKernel1D h z) (a * h),
    integral_id_mul_heatKernel1D hh,
    integral_sub_right_eq_self (heatKernel1D h) (a * h),
    integral_heatKernel1D hh]
  ring

private lemma integral_Ioi_zero_eq_half_of_even {f : ℝ → ℝ}
    (hf : Integrable f volume) (heven : ∀ y : ℝ, f (-y) = f y) :
    ∫ y in Set.Ioi (0 : ℝ), f y = (1 / 2 : ℝ) * ∫ y : ℝ, f y := by
  have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hf
  rw [Set.compl_Iic] at hsplit
  have hleft : ∫ y in Set.Iic (0 : ℝ), f y = ∫ y in Set.Ioi (0 : ℝ), f y := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
      ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (Set.indicator (Set.Ioi (0 : ℝ)) f) volume]
    congr 1; ext y
    by_cases hy : y < 0
    · have hy' : 0 < -y := neg_pos.mpr hy
      simp [Set.indicator_of_mem (Set.mem_Iio.mpr hy),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hy'), heven y]
    · have hy' : ¬ 0 < -y := by linarith
      simp [Set.indicator_of_notMem (show y ∉ Set.Iio (0 : ℝ) from hy),
        Set.indicator_of_notMem (show -y ∉ Set.Ioi (0 : ℝ) from hy')]
  linarith

/-- Integrability of `y ↦ bessel3DTransitionDensity h r y * sinhDiv (θ * y)` on `(0, ∞)`. -/
theorem integrableOn_Ioi_bessel3DTransitionDensity_mul_sinhDiv {h r θ : ℝ}
    (hh : 0 < h) (hr : 0 ≤ r) (hθ : 0 < θ) :
    IntegrableOn (fun y ↦ bessel3DTransitionDensity h r y * sinhDiv (θ * y))
      (Set.Ioi (0 : ℝ)) volume := by
  rcases hr.eq_or_lt with rfl | hrpos
  · let G : ℝ → ℝ := fun y ↦ (1 / (θ * h)) *
        (y * heatKernel1D h y * Real.exp (θ * y) - y * heatKernel1D h y * Real.exp (-θ * y))
    have hG_int : Integrable G volume :=
      ((integrable_id_mul_heatKernel1D_mul_exp hh θ).sub
        (integrable_id_mul_heatKernel1D_mul_exp hh (-θ))).const_mul _
    refine (hG_int.integrableOn (s := Set.Ioi (0 : ℝ))).congr_fun (fun y hy ↦ ?_)
      measurableSet_Ioi
    have hy0 : 0 < y := hy
    rw [bessel3DTransitionDensity_zero_left hh hy0, sinhDiv_def,
      ite_eq_right (mul_pos hθ hy0).ne', Real.sinh_eq]
    dsimp only [G]
    field_simp [hθ.ne', hh.ne', hy0.ne']
  · let F : ℝ → ℝ := fun y ↦ (1 / (2 * θ * r)) *
        ((heatKernel1D h (y - r) * Real.exp (θ * y) -
          heatKernel1D h (y - r) * Real.exp (-θ * y)) -
         (heatKernel1D h (y - (-r)) * Real.exp (θ * y) -
          heatKernel1D h (y - (-r)) * Real.exp (-θ * y)))
    have hF_int : Integrable F volume :=
      (((integrable_heatKernel1D_shift_mul_exp hh r θ).sub
          (integrable_heatKernel1D_shift_mul_exp hh r (-θ))).sub
        ((integrable_heatKernel1D_shift_mul_exp hh (-r) θ).sub
          (integrable_heatKernel1D_shift_mul_exp hh (-r) (-θ)))).const_mul _
    refine (hF_int.integrableOn (s := Set.Ioi (0 : ℝ))).congr_fun (fun y hy ↦ ?_)
      measurableSet_Ioi
    have hy0 : 0 < y := hy
    rw [bessel3DTransitionDensity_of_pos hh hrpos hy0, dirichletHalfLineKernel_def,
      heatKernel1D_sub_comm h r y, sinhDiv_def, ite_eq_right (mul_pos hθ hy0).ne', Real.sinh_eq]
    dsimp only [F]
    simp only [sub_neg_eq_add, add_comm r y]
    field_simp [hθ.ne', hrpos.ne', hy0.ne']

/-- **1D Bessel3D Laplace-spherical identity**: for `h > 0`, `r ≥ 0`, and `θ > 0`,
`∫ y in Ioi 0, bessel3DTransitionDensity h r y * sinhDiv (θ * y) =
  exp (θ^2 * h / 2) * sinhDiv (θ * r)`. -/
theorem integral_Ioi_bessel3DTransitionDensity_mul_sinhDiv {h r θ : ℝ}
    (hh : 0 < h) (hr : 0 ≤ r) (hθ : 0 < θ) :
    ∫ y in Set.Ioi (0 : ℝ), bessel3DTransitionDensity h r y * sinhDiv (θ * y) =
      Real.exp (θ ^ 2 * h / 2) * sinhDiv (θ * r) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · let G : ℝ → ℝ := fun y ↦ (1 / (θ * h)) *
        (y * heatKernel1D h y * Real.exp (θ * y) - y * heatKernel1D h y * Real.exp (-θ * y))
    have hG_int : Integrable G volume :=
      ((integrable_id_mul_heatKernel1D_mul_exp hh θ).sub
        (integrable_id_mul_heatKernel1D_mul_exp hh (-θ))).const_mul _
    have hG_even : ∀ y : ℝ, G (-y) = G y := fun y ↦ by
      dsimp only [G]
      rw [heatKernel1D_neg]
      simp only [neg_mul, mul_neg, neg_neg]
      ring
    have hcongr : Set.EqOn (fun y ↦ bessel3DTransitionDensity h 0 y * sinhDiv (θ * y)) G
        (Set.Ioi (0 : ℝ)) := fun y hy ↦ by
      have hy0 : 0 < y := hy
      dsimp only
      rw [bessel3DTransitionDensity_zero_left hh hy0, sinhDiv_def,
        ite_eq_right (mul_pos hθ hy0).ne', Real.sinh_eq]
      dsimp only [G]
      field_simp [hθ.ne', hh.ne', hy0.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_zero_eq_half_of_even hG_int hG_even]
    have hG_val : ∫ y : ℝ, G y = 2 * Real.exp (θ ^ 2 * h / 2) := by
      dsimp only [G]
      rw [integral_const_mul, integral_sub (integrable_id_mul_heatKernel1D_mul_exp hh θ)
        (integrable_id_mul_heatKernel1D_mul_exp hh (-θ)),
        integral_id_mul_heatKernel1D_mul_exp hh θ,
        integral_id_mul_heatKernel1D_mul_exp hh (-θ)]
      simp only [neg_sq]
      field_simp [hθ.ne', hh.ne']
      ring
    rw [hG_val, mul_zero, sinhDiv_zero, mul_one]
    ring
  · let F : ℝ → ℝ := fun y ↦ (1 / (2 * θ * r)) *
        ((heatKernel1D h (y - r) * Real.exp (θ * y) -
          heatKernel1D h (y - r) * Real.exp (-θ * y)) -
         (heatKernel1D h (y - (-r)) * Real.exp (θ * y) -
          heatKernel1D h (y - (-r)) * Real.exp (-θ * y)))
    have hF_int : Integrable F volume :=
      (((integrable_heatKernel1D_shift_mul_exp hh r θ).sub
          (integrable_heatKernel1D_shift_mul_exp hh r (-θ))).sub
        ((integrable_heatKernel1D_shift_mul_exp hh (-r) θ).sub
          (integrable_heatKernel1D_shift_mul_exp hh (-r) (-θ)))).const_mul _
    have hF_even : ∀ y : ℝ, F (-y) = F y := fun y ↦ by
      dsimp only [F]
      have hk1 : heatKernel1D h (-y - r) = heatKernel1D h (y + r) := by
        rw [← heatKernel1D_neg]; congr 1; ring
      have hk2 : heatKernel1D h (-y - (-r)) = heatKernel1D h (y - r) := by
        rw [← heatKernel1D_neg]; congr 1; ring
      rw [hk1, hk2]
      simp only [sub_neg_eq_add, mul_neg, neg_mul, neg_neg]
      ring
    have hcongr : Set.EqOn (fun y ↦ bessel3DTransitionDensity h r y * sinhDiv (θ * y)) F
        (Set.Ioi (0 : ℝ)) := fun y hy ↦ by
      have hy0 : 0 < y := hy
      dsimp only
      rw [bessel3DTransitionDensity_of_pos hh hrpos hy0, dirichletHalfLineKernel_def,
        heatKernel1D_sub_comm h r y, sinhDiv_def, ite_eq_right (mul_pos hθ hy0).ne', Real.sinh_eq]
      dsimp only [F]
      simp only [sub_neg_eq_add, add_comm r y]
      field_simp [hθ.ne', hrpos.ne', hy0.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_zero_eq_half_of_even hF_int hF_even]
    have hF_val : ∫ y : ℝ, F y =
        2 * (Real.exp (θ ^ 2 * h / 2) * sinhDiv (θ * r)) := by
      dsimp only [F]
      have hi1 := integrable_heatKernel1D_shift_mul_exp hh r θ
      have hi2 := integrable_heatKernel1D_shift_mul_exp hh r (-θ)
      have hi3 := integrable_heatKernel1D_shift_mul_exp hh (-r) θ
      have hi4 := integrable_heatKernel1D_shift_mul_exp hh (-r) (-θ)
      have hsub :
          ∫ y : ℝ, (heatKernel1D h (y - r) * Real.exp (θ * y) -
              heatKernel1D h (y - r) * Real.exp (-θ * y)) -
            (heatKernel1D h (y - (-r)) * Real.exp (θ * y) -
              heatKernel1D h (y - (-r)) * Real.exp (-θ * y)) =
          (∫ y : ℝ, heatKernel1D h (y - r) * Real.exp (θ * y) -
              heatKernel1D h (y - r) * Real.exp (-θ * y)) -
            (∫ y : ℝ, heatKernel1D h (y - (-r)) * Real.exp (θ * y) -
              heatKernel1D h (y - (-r)) * Real.exp (-θ * y)) :=
        integral_sub (hi1.sub hi2) (hi3.sub hi4)
      rw [integral_const_mul, hsub, integral_sub hi1 hi2, integral_sub hi3 hi4,
        integral_heatKernel1D_shift_mul_exp hh r θ,
        integral_heatKernel1D_shift_mul_exp hh r (-θ),
        integral_heatKernel1D_shift_mul_exp hh (-r) θ,
        integral_heatKernel1D_shift_mul_exp hh (-r) (-θ),
        sinhDiv_def, ite_eq_right (mul_pos hθ hrpos).ne', Real.sinh_eq]
      simp only [neg_mul, mul_neg, neg_sq, neg_neg]
      have he1 := Real.exp_add (θ * r) (θ ^ 2 * h / 2)
      have he2 := Real.exp_add (-(θ * r)) (θ ^ 2 * h / 2)
      rw [he1, he2]
      field_simp [hθ.ne', hrpos.ne']
      ring
    rw [hF_val]
    ring

/-- ENNReal lintegral form of the 1D Bessel3D Laplace-spherical identity. -/
theorem lintegral_Ioi_bessel3DTransitionDensity_mul_sinhDiv {h r θ : ℝ}
    (hh : 0 < h) (hr : 0 ≤ r) (hθ : 0 < θ) :
    ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (bessel3DTransitionDensity h r y) * ENNReal.ofReal (sinhDiv (θ * y)) =
      ENNReal.ofReal (Real.exp (θ ^ 2 * h / 2) * sinhDiv (θ * r)) := by
  have hint := integrableOn_Ioi_bessel3DTransitionDensity_mul_sinhDiv hh hr hθ
  have hnn : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ bessel3DTransitionDensity h r y * sinhDiv (θ * y) :=
    Eventually.of_forall fun y ↦
      mul_nonneg (bessel3DTransitionDensity_nonneg h r y) (sinhDiv_pos _).le
  have hcongr : ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (bessel3DTransitionDensity h r y) * ENNReal.ofReal (sinhDiv (θ * y)) =
      ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (bessel3DTransitionDensity h r y * sinhDiv (θ * y)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    exact (ENNReal.ofReal_mul (bessel3DTransitionDensity_nonneg h r y)).symm
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_Ioi_bessel3DTransitionDensity_mul_sinhDiv hh hr hθ]

end BesselTransitionIntegral

/-! ### 4. Rotational Invariance of 3D Gaussian Vectors -/

section Gaussian3DRotation

private def gauss3D (v : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 v).map (WithLp.toLp 2)

private lemma map_toLp_indepPreBrownian {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {W' : Fin 3 → ℝ≥0 → Ω' → ℝ} (hW' : IsIndepPreBrownian W' P') (v : ℝ≥0) :
    P'.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W' i v ω)) = gauss3D v := by
  have := hW'.isProbabilityMeasure
  have hcoord : ∀ i : Fin 3, AEMeasurable (fun ω ↦ W' i v ω) P' :=
    fun i ↦ (hW'.coord i).aemeasurable v
  have hpi : P'.map (fun ω i ↦ W' i v ω) = Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 v := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hcoord).mp (hW'.iIndepFun_eval v)]
    congr 1; funext i; exact ((hW'.coord i).hasLaw_eval v).map_eq
  rw [gauss3D, ← hpi, AEMeasurable.map_map_of_aemeasurable
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.aemeasurable
    (aemeasurable_pi_iff.mpr hcoord)]
  rfl

private lemma map_linearIsometry_gaussian3D (v : ℝ≥0)
    (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (gauss3D v).map U = gauss3D v := by
  let W₀ := piGluedWienerProcess (Fin 3)
  let P₀ := piGluedWienerMeasure (Fin 3)
  have hW₀ := isIndepPreBrownian_piGluedWienerProcess (Fin 3)
  have h1 : P₀.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i v ω)) = gauss3D v :=
    map_toLp_indepPreBrownian hW₀ v
  have h2 : P₀.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ orthRotatedProcess U W₀ i v ω)) =
      gauss3D v :=
    map_toLp_indepPreBrownian (hW₀.orthRotatedProcess U) v
  have hcomp : (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ orthRotatedProcess U W₀ i v ω)) =
      U ∘ fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i v ω) := by
    ext ω i; simp [orthRotatedProcess_apply]
  have hmeas_vec : AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i v ω)) P₀ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hW₀.coord i).aemeasurable v)
  calc (gauss3D v).map U
      = (P₀.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i v ω))).map U := by rw [h1]
    _ = P₀.map (U ∘ fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i v ω)) :=
          AEMeasurable.map_map_of_aemeasurable U.continuous.measurable.aemeasurable hmeas_vec
    _ = gauss3D v := by rw [← hcomp, h2]

/-- **Rotational invariance of 3D Gaussian displacements**: for any `x : EuclideanSpace ℝ (Fin 3)`
and centered independent 3D Gaussian vector `Δ` with coordinate variance `h > 0`, `‖x + Δ‖` has
density `bessel3DTransitionDensity h ‖x‖`. -/
theorem hasLaw_norm_add_of_iIndepFun_gaussian3D {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (x : EuclideanSpace ℝ (Fin 3))
    {Δ : Ω → EuclideanSpace ℝ (Fin 3)} {h : ℝ} (hh : 0 < h)
    (hind : iIndepFun (fun (i : Fin 3) ω ↦ Δ ω i) P)
    (hlaw : ∀ i : Fin 3, HasLaw (fun ω ↦ Δ ω i) (gaussianReal 0 h.toNNReal) P) :
    HasLaw (fun ω ↦ ‖x + Δ ω‖)
      (volume.withDensity fun y ↦ ENNReal.ofReal (bessel3DTransitionDensity h ‖x‖ y)) P := by
  have hcoord : ∀ i : Fin 3, AEMeasurable (fun ω ↦ Δ ω i) P := fun i ↦ (hlaw i).aemeasurable
  have hΔ_ae : AEMeasurable Δ P := by
    have heq : Δ = (WithLp.toLp 2) ∘ fun ω (i : Fin 3) ↦ Δ ω i := funext fun ω ↦ rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr hcoord)
  have hΔ_map : P.map Δ = gauss3D h.toNNReal := by
    have hpi : P.map (fun ω i ↦ Δ ω i) =
        Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 h.toNNReal := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map hcoord).mp hind]
      congr 1; funext i; exact (hlaw i).map_eq
    have heq : Δ = (WithLp.toLp 2) ∘ fun ω (i : Fin 3) ↦ Δ ω i := funext fun ω ↦ rfl
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.aemeasurable
      (aemeasurable_pi_iff.mpr hcoord), hpi, gauss3D]
  have hmeas_norm : Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖x + z‖) :=
    continuous_norm.measurable.comp (measurable_const.add measurable_id)
  refine ⟨hmeas_norm.comp_aemeasurable hΔ_ae, ?_⟩
  rw [show (fun ω ↦ ‖x + Δ ω‖) = (fun z ↦ ‖x + z‖) ∘ Δ from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmeas_norm.aemeasurable hΔ_ae, hΔ_map]
  let w : EuclideanSpace ℝ (Fin 3) := bessel3DOrigin ‖x‖
  let U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Submodule.reflection (ℝ ∙ (x - w))ᗮ
  have hUv : U x = w :=
    Submodule.reflection_sub (by rw [norm_bessel3DOrigin, abs_of_nonneg (norm_nonneg x)])
  have hmeas_w : Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖w + z‖) :=
    continuous_norm.measurable.comp (measurable_const.add measurable_id)
  have hnorm_eq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖x + z‖) =
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖w + z‖) ∘ U := funext fun z ↦ by
    rw [Function.comp_apply, ← U.norm_map, map_add, hUv]
  rw [hnorm_eq, ← Measure.map_map hmeas_w U.continuous.measurable,
    show (⇑U : _ → _) = ⇑U.toLinearIsometry from rfl,
    map_linearIsometry_gaussian3D h.toNNReal U.toLinearIsometry]
  let W₀ := piGluedWienerProcess (Fin 3)
  let P₀ := piGluedWienerMeasure (Fin 3)
  have hW₀ := isIndepPreBrownian_piGluedWienerProcess (Fin 3)
  have hmeas_vec : AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i h.toNNReal ω)) P₀ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hW₀.coord i).aemeasurable h.toNNReal)
  rw [← map_toLp_indepPreBrownian hW₀ h.toNNReal,
    AEMeasurable.map_map_of_aemeasurable hmeas_w.aemeasurable hmeas_vec]
  have hR_eq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖w + z‖) ∘
      (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i h.toNNReal ω)) = bessel3D ‖x‖ W₀ h.toNNReal := by
    ext ω
    rw [Function.comp_apply, bessel3D_apply, ← norm_euclideanDisplacedProcess]
    congr 1
  rw [hR_eq, (hW₀.hasLaw_bessel3D (norm_nonneg x) (Real.toNNReal_pos.mpr hh)).map_eq,
    Real.coe_toNNReal h hh.le]

private lemma lintegral_sinhDiv_norm_add_gaussian3D (x : EuclideanSpace ℝ (Fin 3))
    {h : ℝ≥0} (hh : 0 < h) {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (sinhDiv (θ * ‖x + z‖)) ∂(gauss3D h) =
      ENNReal.ofReal (Real.exp (θ ^ 2 * (h : ℝ) / 2) * sinhDiv (θ * ‖x‖)) := by
  let W₀ := piGluedWienerProcess (Fin 3)
  let P₀ := piGluedWienerMeasure (Fin 3)
  have hW₀ := isIndepPreBrownian_piGluedWienerProcess (Fin 3)
  let Δ : _ → EuclideanSpace ℝ (Fin 3) := fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i h ω)
  have hΔ_law : HasLaw (fun ω ↦ ‖x + Δ ω‖)
      (volume.withDensity fun y ↦ ENNReal.ofReal (bessel3DTransitionDensity (h : ℝ) ‖x‖ y)) P₀ := by
    have hlaw_c : ∀ i : Fin 3, HasLaw (fun ω ↦ Δ ω i) (gaussianReal 0 (h : ℝ).toNNReal) P₀ :=
      fun i ↦ by simpa [Δ, Real.toNNReal_coe] using (hW₀.coord i).hasLaw_eval h
    exact hasLaw_norm_add_of_iIndepFun_gaussian3D x (NNReal.coe_pos.mpr hh)
      (hW₀.iIndepFun_eval h) hlaw_c
  have hmeas_f : Measurable (fun y : ℝ ↦ ENNReal.ofReal (sinhDiv (θ * y))) :=
    ENNReal.measurable_ofReal.comp
      (continuous_sinhDiv.measurable.comp (measurable_const.mul measurable_id))
  have hmeas_g : Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (sinhDiv (θ * ‖x + z‖))) :=
    hmeas_f.comp (continuous_norm.measurable.comp (measurable_const.add measurable_id))
  have hmeas_vec : AEMeasurable Δ P₀ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hW₀.coord i).aemeasurable h)
  have hdens_meas : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (bessel3DTransitionDensity (h : ℝ) ‖x‖ y)) :=
    ENNReal.measurable_ofReal.comp (measurable_bessel3DTransitionDensity_right _ _)
  rw [← map_toLp_indepPreBrownian hW₀ h]
  change ∫⁻ z, ENNReal.ofReal (sinhDiv (θ * ‖x + z‖)) ∂(P₀.map Δ) = _
  rw [lintegral_map' hmeas_g.aemeasurable hmeas_vec]
  have h1 : ∫⁻ ω, ENNReal.ofReal (sinhDiv (θ * ‖x + Δ ω‖)) ∂P₀ =
      ∫⁻ y, ENNReal.ofReal (sinhDiv (θ * y)) ∂(P₀.map fun ω ↦ ‖x + Δ ω‖) :=
    (lintegral_map' hmeas_f.aemeasurable hΔ_law.aemeasurable).symm
  rw [h1, hΔ_law.map_eq, lintegral_withDensity_eq_lintegral_mul _ hdens_meas hmeas_f]
  have hcongr : ∫⁻ y, ENNReal.ofReal (bessel3DTransitionDensity (h : ℝ) ‖x‖ y) *
        ENNReal.ofReal (sinhDiv (θ * y)) =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (bessel3DTransitionDensity (h : ℝ) ‖x‖ y) *
        ENNReal.ofReal (sinhDiv (θ * y)) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : 0 < y
    · simp [hy]
    · simp [hy, bessel3DTransitionDensity_of_nonpos_right (h : ℝ) ‖x‖ (not_lt.mp hy)]
  simp only [Pi.mul_apply]
  rw [hcongr]
  exact lintegral_Ioi_bessel3DTransitionDensity_mul_sinhDiv (NNReal.coe_pos.mpr hh)
    (norm_nonneg x) hθ

end Gaussian3DRotation

/-! ### 5. Exponential Bessel Martingale and Optional Stopping (`(LT1)`) -/

section MartingaleAndExitLaplace

private lemma besselExpMartingale_pos {Ω : Type*} (α : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : 0 < besselExpMartingale α W t ω :=
  mul_pos (Real.exp_pos _) (sinhDiv_pos _)

private lemma besselExpMartingale_zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (α : ℝ) :
    besselExpMartingale α W 0 =ᵐ[P] fun _ ↦ (1 : ℝ) := by
  filter_upwards [ae_all_iff.mpr fun i ↦ (hW.2.1 i).eval_zero_ae_eq_zero] with ω hω
  simp [besselExpMartingale_apply, besselProcess_apply, squaredBesselProcess_apply, hω]

private lemma measurable_indicator_const_one {Ω : Type*} (m : MeasurableSpace Ω) {A : Set Ω}
    (hA : MeasurableSet[m] A) : Measurable[m] (A.indicator fun _ : Ω ↦ (1 : ℝ)) :=
  Measurable.indicator measurable_const hA

private lemma measurable_besselExpMartingale_sub {Ω : Type*} (m : MeasurableSpace Ω)
    {W : Fin 3 → ℝ≥0 → Ω → ℝ} {α : ℝ} {t : ℝ≥0} (hR : Measurable[m] (bessel3D 0 W t)) :
    Measurable[m] (besselExpMartingale α W t) := by
  unfold besselExpMartingale
  exact measurable_const.mul (continuous_sinhDiv.measurable.comp (measurable_const.mul hR))

private lemma setLIntegral_besselExpMartingale_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {α : ℝ} (hα : 0 < α) {s t : ℝ≥0} (hst : s < t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫⁻ ω in A, ENNReal.ofReal (besselExpMartingale α W t ω) ∂P =
      ∫⁻ ω in A, ENNReal.ofReal (besselExpMartingale α W s ω) ∂P := by
  have := hW.isProbabilityMeasure
  let θ : ℝ := Real.sqrt (2 * α)
  have hθ : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  let Xs : Ω → EuclideanSpace ℝ (Fin 3) := fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W i s ω)
  let Δ : Ω → EuclideanSpace ℝ (Fin 3) :=
    fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W i t ω - W i s ω)
  let Y : Ω → ℝ × EuclideanSpace ℝ (Fin 3) :=
    fun ω ↦ (A.indicator (fun _ ↦ (1 : ℝ)) ω, Xs ω)
  have hXs_meas_F : Measurable[ℱ s] Xs :=
    @Measurable.comp Ω (Fin 3 → ℝ) (EuclideanSpace ℝ (Fin 3)) (ℱ s) _ _ _ _
      (WithLp.measurable_toLp 2 _)
      (@measurable_pi_iff Ω (Fin 3) (fun _ ↦ ℝ) (ℱ s) _ |>.mpr fun i ↦ hW.2.2.1 i s)
  have hY_meas_F : Measurable[ℱ s] Y :=
    (measurable_indicator_const_one (ℱ s) hA).prodMk hXs_meas_F
  have hY_meas : Measurable Y := hY_meas_F.mono (ℱ.le s) le_rfl
  have hΔ_raw_meas : Measurable (fun ω (i : Fin 3) ↦ W i t ω - W i s ω) :=
    measurable_pi_iff.mpr fun i ↦
      ((hW.2.2.1 i t).mono (ℱ.le t) le_rfl).sub ((hW.2.2.1 i s).mono (ℱ.le s) le_rfl)
  have hΔ_meas : Measurable Δ := (WithLp.measurable_toLp 2 _).comp hΔ_raw_meas
  have hind : IndepFun Y Δ P := by
    refine (IndepFun_iff_Indep Y Δ P).mpr ?_
    refine indep_of_indep_of_le_right
      (indep_of_indep_of_le_left ((hW.2.2.2 hst.le).2).symm hY_meas_F.comap_le) ?_
    rw [show Δ = (WithLp.toLp 2) ∘ (fun ω (i : Fin 3) ↦ W i t ω - W i s ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (WithLp.measurable_toLp 2 _).comap_le
  have hΔ_map : P.map Δ = gauss3D (t - s) := by
    have hcoord : ∀ i : Fin 3, AEMeasurable (fun ω ↦ W i t ω - W i s ω) P := fun i ↦
      (((hW.2.2.1 i t).mono (ℱ.le t) le_rfl).sub
        ((hW.2.2.1 i s).mono (ℱ.le s) le_rfl)).aemeasurable
    have hpi : P.map (fun ω (i : Fin 3) ↦ W i t ω - W i s ω) =
        Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (t - s) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map hcoord).mp (hW.2.2.2 hst.le).1]
      congr 1; funext i; exact ((hW.2.1 i).hasLaw_sub_of_le hst.le).map_eq
    rw [gauss3D, ← hpi, AEMeasurable.map_map_of_aemeasurable
      (WithLp.measurable_toLp 2 _).aemeasurable hΔ_raw_meas.aemeasurable]
    rfl
  let _ : IsProbabilityMeasure (gauss3D (t - s)) :=
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).mpr
      inferInstance
  let φ : (ℝ × EuclideanSpace ℝ (Fin 3)) × EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal p.1.1 * ENNReal.ofReal (sinhDiv (θ * ‖p.1.2 + p.2‖))
  have hφ_meas : Measurable φ :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp (continuous_sinhDiv.measurable.comp
        (measurable_const.mul (continuous_norm.measurable.comp
          ((measurable_snd.comp measurable_fst).add measurable_snd)))))
  let ψ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal y.1 *
      ENNReal.ofReal (Real.exp (θ ^ 2 * ((t - s : ℝ≥0) : ℝ) / 2) * sinhDiv (θ * ‖y.2‖))
  have hψ_meas : Measurable ψ :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (continuous_sinhDiv.measurable.comp
        (measurable_const.mul (continuous_norm.measurable.comp measurable_snd)))))
  have hprod : ∫⁻ ω, φ (Y ω, Δ ω) ∂P = ∫⁻ ω, ψ (Y ω) ∂P := by
    calc ∫⁻ ω, φ (Y ω, Δ ω) ∂P
        = ∫⁻ p, φ p ∂(P.map (fun ω ↦ (Y ω, Δ ω))) :=
            (lintegral_map hφ_meas (hY_meas.prodMk hΔ_meas)).symm
      _ = ∫⁻ p, φ p ∂((P.map Y).prod (gauss3D (t - s))) := by
            rw [hind.map_prod_eq_prod_map_map hY_meas.aemeasurable hΔ_meas.aemeasurable, hΔ_map]
      _ = ∫⁻ y, (∫⁻ z, φ (y, z) ∂gauss3D (t - s)) ∂(P.map Y) :=
            lintegral_prod φ hφ_meas.aemeasurable
      _ = ∫⁻ y, ψ y ∂(P.map Y) := by
            refine lintegral_congr fun y ↦ ?_
            dsimp only [φ, ψ]
            have hm_in : Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦
                ENNReal.ofReal (sinhDiv (θ * ‖y.2 + z‖))) :=
              ENNReal.measurable_ofReal.comp (continuous_sinhDiv.measurable.comp
                (measurable_const.mul (continuous_norm.measurable.comp
                  (measurable_const.add measurable_id))))
            rw [lintegral_const_mul (ENNReal.ofReal y.1) hm_in,
              lintegral_sinhDiv_norm_add_gaussian3D y.2 (tsub_pos_of_lt hst) hθ]
      _ = ∫⁻ ω, ψ (Y ω) ∂P := lintegral_map hψ_meas hY_meas
  have hA_meas : MeasurableSet A := ℱ.le s A hA
  rw [← lintegral_indicator hA_meas, ← lintegral_indicator hA_meas]
  have hlhs : (fun ω ↦ A.indicator (fun ω' ↦ ENNReal.ofReal (besselExpMartingale α W t ω')) ω) =
      fun ω ↦ ENNReal.ofReal (Real.exp (-α * (t : ℝ))) * φ (Y ω, Δ ω) := by
    ext ω
    have hnorm_t : ‖Xs ω + Δ ω‖ = bessel3D 0 W t ω := by
      rw [bessel3D_zero, ← norm_euclideanDisplacedProcess]
      congr 1; ext i; simp [Xs, Δ, euclideanDisplacedProcess_apply]
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, φ, Y, ENNReal.ofReal_one, one_mul, hnorm_t,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, besselExpMartingale_apply, θ]
    · simp [Set.indicator_of_notMem hω, φ, Y]
  have hrhs : (fun ω ↦ A.indicator (fun ω' ↦ ENNReal.ofReal (besselExpMartingale α W s ω')) ω) =
      fun ω ↦ ENNReal.ofReal (Real.exp (-α * (t : ℝ))) * ψ (Y ω) := by
    ext ω
    have hnorm_s : ‖Xs ω‖ = bessel3D 0 W s ω := by
      rw [bessel3D_zero, ← norm_euclideanDisplacedProcess]
      congr 1; ext i; simp [Xs, euclideanDisplacedProcess_apply]
    have hexp_eq : Real.exp (-α * (t : ℝ)) *
        (Real.exp (θ ^ 2 * ((t - s : ℝ≥0) : ℝ) / 2) * sinhDiv (θ * bessel3D 0 W s ω)) =
        besselExpMartingale α W s ω := by
      rw [← mul_assoc, ← Real.exp_add, besselExpMartingale_apply]
      congr 1
      dsimp only [θ]
      rw [Real.sq_sqrt (by positivity), NNReal.coe_sub hst.le]
      congr 1; ring
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, ψ, Y, ENNReal.ofReal_one, one_mul, hnorm_s,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, hexp_eq]
    · simp [Set.indicator_of_notMem hω, ψ, Y]
  have hφ_comp : Measurable (fun ω ↦ φ (Y ω, Δ ω)) := hφ_meas.comp (hY_meas.prodMk hΔ_meas)
  have hψ_comp : Measurable (fun ω ↦ ψ (Y ω)) := hψ_meas.comp hY_meas
  rw [hlhs, hrhs, lintegral_const_mul (ENNReal.ofReal (Real.exp (-α * (t : ℝ)))) hφ_comp,
    lintegral_const_mul (ENNReal.ofReal (Real.exp (-α * (t : ℝ)))) hψ_comp, hprod]

private lemma stronglyAdapted_besselExpMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hadp : ∀ i : Fin 3, Adapted ℱ (W i)) (α : ℝ) :
    StronglyAdapted ℱ (besselExpMartingale α W) := fun t ↦ by
  have hR : Measurable[ℱ t] (bessel3D 0 W t) := by
    have heq : bessel3D 0 W t = fun ω ↦ ‖euclideanDisplacedProcess 0 W t ω‖ :=
      funext fun ω ↦ by rw [bessel3D_zero, norm_euclideanDisplacedProcess]
    rw [heq]
    exact continuous_norm.measurable.comp (adapted_euclideanDisplacedProcess 0 hadp t)
  exact (measurable_besselExpMartingale_sub (ℱ t) hR).stronglyMeasurable

/-- Integrability of `besselExpMartingale α W t` at every time `t : ℝ≥0` for `α > 0`. -/
theorem integrable_besselExpMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    Integrable (besselExpMartingale α W t) P := by
  have := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · exact (integrable_const (1 : ℝ)).congr (besselExpMartingale_zero_ae_eq hW α).symm
  · have hmeas : AEStronglyMeasurable (besselExpMartingale α W t) P :=
      ((stronglyAdapted_besselExpMartingale hW.2.2.1 α t).mono (ℱ.le t)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_def]
    have hcongr : (∫⁻ ω, ‖besselExpMartingale α W t ω‖ₑ ∂P) =
        ∫⁻ ω in Set.univ, ENNReal.ofReal (besselExpMartingale α W t ω) ∂P := by
      rw [Measure.restrict_univ]
      refine lintegral_congr fun ω ↦ ?_
      exact Real.eNorm_eq_ofReal (besselExpMartingale_pos α W t ω).le
    have h0_ae : (fun ω ↦ ENNReal.ofReal (besselExpMartingale α W 0 ω)) =ᵐ[P]
        fun _ ↦ ENNReal.ofReal 1 :=
      (besselExpMartingale_zero_ae_eq hW α).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]
    rw [hcongr, setLIntegral_besselExpMartingale_step hW hα ht MeasurableSet.univ,
      Measure.restrict_univ, lintegral_congr_ae h0_ae]
    simp

/-- Unit expectation `∫ ω, besselExpMartingale α W t ω ∂P = 1` for `α > 0` and `t : ℝ≥0`. -/
theorem integral_besselExpMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    ∫ ω, besselExpMartingale α W t ω ∂P = 1 := by
  have := hW.isProbabilityMeasure
  have hint := integrable_besselExpMartingale hW hα t
  have hnn : 0 ≤ᵐ[P] besselExpMartingale α W t :=
    Eventually.of_forall fun ω ↦ (besselExpMartingale_pos α W t ω).le
  have h0_ae : (fun ω ↦ ENNReal.ofReal (besselExpMartingale α W 0 ω)) =ᵐ[P]
      fun _ ↦ ENNReal.ofReal 1 :=
    (besselExpMartingale_zero_ae_eq hW α).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]
  have hof : ENNReal.ofReal (∫ ω, besselExpMartingale α W t ω ∂P) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · rw [lintegral_congr_ae h0_ae]; simp
    · rw [← Measure.restrict_univ (μ := P),
        setLIntegral_besselExpMartingale_step hW hα ht MeasurableSet.univ,
        Measure.restrict_univ, lintegral_congr_ae h0_ae]
      simp
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) zero_le_one).mp hof

/-- **Exponential Bessel martingale theorem**: for any `α > 0` and filtered independent 3D
pre-Brownian motion `W`, `besselExpMartingale α W` is a true `ℱ`-martingale under `P`. -/
theorem martingale_besselExpMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {α : ℝ} (hα : 0 < α) :
    Martingale (besselExpMartingale α W) ℱ P := by
  have := hW.isProbabilityMeasure
  have hadp := stronglyAdapted_besselExpMartingale hW.2.2.1 α
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  rcases hst.eq_or_lt with rfl | hlt
  · exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s)
      (integrable_besselExpMartingale hW hα s)).eventuallyEq
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
      (integrable_besselExpMartingale hW hα t)
      (fun A _ _ ↦ (integrable_besselExpMartingale hW hα s).integrableOn)
      (fun A hA _ ↦ ?_) (hadp s).aestronglyMeasurable).symm
    have hs_int : IntegrableOn (besselExpMartingale α W s) A P :=
      (integrable_besselExpMartingale hW hα s).integrableOn
    have ht_int : IntegrableOn (besselExpMartingale α W t) A P :=
      (integrable_besselExpMartingale hW hα t).integrableOn
    have hs_nn : 0 ≤ᵐ[P.restrict A] besselExpMartingale α W s :=
      Eventually.of_forall fun ω ↦ (besselExpMartingale_pos α W s ω).le
    have ht_nn : 0 ≤ᵐ[P.restrict A] besselExpMartingale α W t :=
      Eventually.of_forall fun ω ↦ (besselExpMartingale_pos α W t ω).le
    have hof : ENNReal.ofReal (∫ ω in A, besselExpMartingale α W s ω ∂P) =
        ENNReal.ofReal (∫ ω in A, besselExpMartingale α W t ω ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hs_int hs_nn,
        ofReal_integral_eq_lintegral_ofReal ht_int ht_nn,
        setLIntegral_besselExpMartingale_step hW hα hlt hA]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hs_nn)
      (integral_nonneg_of_ae ht_nn)).mp hof

private lemma bessel3D_zero_le_sum_abs {Ω : Type*} (W : Fin 3 → ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    bessel3D 0 W u ω ≤ |W 0 u ω| + |W 1 u ω| + |W 2 u ω| := by
  rw [bessel3D_apply, besselProcess_apply]
  have hsum : squaredBesselProcess (bessel3DOrigin 0) W u ω =
      (W 0 u ω) ^ 2 + (W 1 u ω) ^ 2 + (W 2 u ω) ^ 2 := by
    simp [squaredBesselProcess_apply, Fin.sum_univ_three]
  rw [hsum]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (W 0 u ω), abs_nonneg (W 1 u ω), abs_nonneg (W 2 u ω),
    sq_abs (W 0 u ω), sq_abs (W 1 u ω), sq_abs (W 2 u ω)]

private lemma exp_mul_add_three_le {θ a b c : ℝ} (hθ : 0 ≤ θ) :
    Real.exp (θ * (a + b + c)) ≤
      Real.exp (3 * θ * a) + Real.exp (3 * θ * b) + Real.exp (3 * θ * c) := by
  have h3 : a + b + c ≤ 3 * a ∨ a + b + c ≤ 3 * b ∨ a + b + c ≤ 3 * c := by
    by_contra h; push Not at h; linarith
  rcases h3 with ha | hb | hc
  · have hle : Real.exp (θ * (a + b + c)) ≤ Real.exp (3 * θ * a) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (3 * θ * b), Real.exp_pos (3 * θ * c)]
  · have hle : Real.exp (θ * (a + b + c)) ≤ Real.exp (3 * θ * b) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (3 * θ * a), Real.exp_pos (3 * θ * c)]
  · have hle : Real.exp (θ * (a + b + c)) ≤ Real.exp (3 * θ * c) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (3 * θ * a), Real.exp_pos (3 * θ * b)]

private lemma stoppedValue_besselExpMartingale_min_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ i : Fin 3, ∀ ω : Ω, Continuous (W i · ω))
    (h0 : ∀ i : Fin 3, ∀ ω : Ω, W i 0 ω = 0)
    {α : ℝ} (hα : 0 < α) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hT : 0 < T) :
    AEStronglyMeasurable
      (stoppedValue (besselExpMartingale α W) (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P ∧
    ∫ ω, stoppedValue (besselExpMartingale α W)
      (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω ∂P = 1 := by
  have := hW.isProbabilityMeasure
  let σn : ℕ → Ω → WithTop ℝ≥0 :=
    fun n ω ↦ min (TauCeti.dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  have hσn_st : ∀ n, IsStoppingTime ℱ (σn n) := fun n ↦
    (hτ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσn_cnt : ∀ n, (Set.range (σn n)).Countable := fun n ↦
    (TauCeti.countable_range_dyadicCeilTime τ n).range_min
      ((Set.countable_singleton _).mono Set.range_const_subset)
  have hσn_le : ∀ n ω, σn n ω ≤ T := fun _ _ ↦ min_le_right _ _
  have hM := martingale_besselExpMartingale hW hα
  have hint_n : ∀ n, Integrable (stoppedValue (besselExpMartingale α W) (σn n)) P := fun n ↦
    hM.integrable_stoppedValue_of_countable_range (hσn_st n) (hσn_cnt n) (hσn_le n)
  have hexp_n : ∀ n, ∫ ω, stoppedValue (besselExpMartingale α W) (σn n) ω ∂P = 1 := fun n ↦ by
    have hce := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσn_st n) (hσn_le n) (hσn_cnt n)
    rw [integral_congr_ae hce, integral_condExp, integral_besselExpMartingale hW hα T]
  let θ : ℝ := Real.sqrt (2 * α)
  have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
  let Z : Fin 3 → Ω → ℝ := fun i ω ↦ incrementRunningMaxAbs (W i) 0 T ω
  let bound : Ω → ℝ := fun ω ↦
    Real.exp (3 * θ * Z 0 ω) + Real.exp (3 * θ * Z 1 ω) + Real.exp (3 * θ * Z 2 ω)
  have hZ_int : ∀ i : Fin 3, Integrable (fun ω ↦ Real.exp ((3 * θ) * Z i ω)) P := fun i ↦ by
    have hZ_nn : 0 ≤ᵐ[P] Z i :=
      Eventually.of_forall fun ω ↦ incrementRunningMaxAbs_nonneg (hcont i ω) bot_le
    have hZ_meas : AEMeasurable (Z i) P :=
      (measurable_incrementRunningMaxAbs
        (fun u ↦ (hW.2.2.1 i u).mono (ℱ.le u) le_rfl) (hcont i) 0 T).aemeasurable
    have hv : 0 < 2 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ)) := by
      rw [NNReal.coe_zero, sub_zero]
      exact mul_pos two_pos (NNReal.coe_pos.mpr hT)
    have hWi_sm : ∀ u : ℝ≥0, StronglyMeasurable (W i u) :=
      fun u ↦ ((hW.2.2.1 i u).mono (ℱ.le u) le_rfl).stronglyMeasurable
    refine integrable_exp_mul_of_subgaussian_tail hZ_nn hZ_meas (by norm_num : (0 : ℝ) ≤ 4) hv
      (fun r hr ↦ ?_) (3 * θ)
    exact (hW.2.1 i).measureReal_lt_incrementRunningMaxAbs_le hWi_sm (hcont i) hT hr
  have hint_bound : Integrable bound P := ((hZ_int 0).add (hZ_int 1)).add (hZ_int 2)
  have hdom : ∀ n, ∀ᵐ ω ∂P, ‖stoppedValue (besselExpMartingale α W) (σn n) ω‖ ≤ bound ω :=
    fun n ↦ Eventually.of_forall fun ω ↦ by
      let u : ℝ≥0 := (σn n ω).untopA
      have hu_le_T : u ≤ T := by
        cases hval : σn n ω with
        | top => exact False.elim (WithTop.not_top_le_coe T (hval ▸ hσn_le n ω))
        | coe v =>
          have hv : u = v := by rw [show u = (σn n ω).untopA from rfl, hval]; rfl
          exact hv ▸ WithTop.coe_le_coe.mp (hval ▸ hσn_le n ω)
      change ‖besselExpMartingale α W u ω‖ ≤ bound ω
      rw [Real.norm_eq_abs, abs_of_pos (besselExpMartingale_pos α W u ω), besselExpMartingale_apply]
      have hexp1 : Real.exp (-α * (u : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg])
      have hW_le : ∀ i : Fin 3, |W i u ω| ≤ Z i ω := fun i ↦ by
        have h := le_incrementRunningMaxAbs_of_mem_Icc (hcont i ω) ⟨bot_le, hu_le_T⟩
        simpa [Z, h0 i ω] using h
      have hR_le : bessel3D 0 W u ω ≤ Z 0 ω + Z 1 ω + Z 2 ω :=
        (bessel3D_zero_le_sum_abs W u ω).trans
          (add_le_add (add_le_add (hW_le 0) (hW_le 1)) (hW_le 2))
      have hsinh_le : sinhDiv (θ * bessel3D 0 W u ω) ≤ Real.exp (θ * (Z 0 ω + Z 1 ω + Z 2 ω)) := by
        calc sinhDiv (θ * bessel3D 0 W u ω)
            ≤ Real.exp |θ * bessel3D 0 W u ω| := sinhDiv_le_exp_abs _
          _ = Real.exp (θ * bessel3D 0 W u ω) := by
                rw [abs_of_nonneg (mul_nonneg hθ_nn (bessel3D_nonneg 0 W u ω))]
          _ ≤ Real.exp (θ * (Z 0 ω + Z 1 ω + Z 2 ω)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR_le hθ_nn)
      calc Real.exp (-α * (u : ℝ)) * sinhDiv (θ * bessel3D 0 W u ω)
          ≤ 1 * Real.exp (θ * (Z 0 ω + Z 1 ω + Z 2 ω)) :=
              mul_le_mul hexp1 hsinh_le (sinhDiv_pos _).le zero_le_one
        _ = Real.exp (θ * (Z 0 ω + Z 1 ω + Z 2 ω)) := one_mul _
        _ ≤ bound ω := exp_mul_add_three_le hθ_nn
  have hlim_pt : ∀ ω, Tendsto (fun n ↦ stoppedValue (besselExpMartingale α W) (σn n) ω)
      atTop (𝓝 (stoppedValue (besselExpMartingale α W)
        (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω)) := fun ω ↦ by
    have hM_cont : Continuous (fun u ↦ besselExpMartingale α W u ω) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        (continuous_sinhDiv.comp (continuous_const.mul (continuous_bessel3D fun i ↦ hcont i ω)))
    have hconv := TauCeti.tendsto_stoppedProcess_dyadicCeilTime (besselExpMartingale α W) τ T ω
      hM_cont.continuousAt.continuousWithinAt
    simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), σn] using hconv
  have haesm : AEStronglyMeasurable
      (stoppedValue (besselExpMartingale α W) (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hint_n n).aestronglyMeasurable)
      (Eventually.of_forall hlim_pt)
  have hlim_int := tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (hint_n n).aestronglyMeasurable) hint_bound hdom (Eventually.of_forall hlim_pt)
  simp_rw [hexp_n] at hlim_int
  exact ⟨haesm, tendsto_nhds_unique hlim_int tendsto_const_nhds⟩

/-- **First exit time Laplace transform of the 3-dimensional Bessel process**:
for any filtered independent 3-dimensional Brownian motion `W` with continuous sample paths
starting at `0` and any `α > 0`,
`∫ ω, exp (-α * (bessel3DExitTime W ω).untopD 0) ∂P = √(2 * α) / sinh(√(2 * α))`. -/
theorem bessel3D_exitTime_laplace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ i : Fin 3, ∀ ω : Ω, Continuous (W i · ω))
    (h0 : ∀ i : Fin 3, ∀ ω : Ω, W i 0 ω = 0)
    {α : ℝ} (hα : 0 < α) :
    ∫ ω, Real.exp (-α * (((bessel3DExitTime W ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      Real.sqrt (2 * α) / Real.sinh (Real.sqrt (2 * α)) := by
  have := hW.isProbabilityMeasure
  let τ := bessel3DExitTime W
  let θ : ℝ := Real.sqrt (2 * α)
  have hθ : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_bessel3DExitTime ℱ hW.2.2.1 hcont
  let TN : ℕ → ℝ≥0 := fun N ↦ (N : ℝ≥0) + 1
  have hTN_pos : ∀ N : ℕ, 0 < TN N := fun N ↦ by positivity
  let fn : ℕ → Ω → ℝ := fun N ω ↦
    stoppedValue (besselExpMartingale α W) (fun ω' ↦ min (τ ω') (TN N : WithTop ℝ≥0)) ω
  have hfn_step := fun N : ℕ ↦
    stoppedValue_besselExpMartingale_min_const hW hcont h0 hα hτ_st (hTN_pos N)
  have hfn_dom : ∀ N : ℕ, ∀ᵐ ω ∂P, ‖fn N ω‖ ≤ sinhDiv θ := fun N ↦ Eventually.of_forall fun ω ↦ by
    let u : ℝ≥0 := (min (τ ω) (TN N : WithTop ℝ≥0)).untopA
    have hu_le : (u : WithTop ℝ≥0) ≤ τ ω := by
      cases hval : min (τ ω) (TN N : WithTop ℝ≥0) with
      | top => exact False.elim (WithTop.not_top_le_coe (TN N) (hval ▸ min_le_right _ _))
      | coe v =>
        have hv : u = v := by
          rw [show u = (min (τ ω) (TN N : WithTop ℝ≥0)).untopA from rfl, hval]; rfl
        exact hv ▸ hval ▸ min_le_left _ _
    change ‖besselExpMartingale α W u ω‖ ≤ sinhDiv θ
    rw [Real.norm_eq_abs, abs_of_pos (besselExpMartingale_pos α W u ω), besselExpMartingale_apply]
    have hexp1 : Real.exp (-α * (u : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg])
    have hR1 : bessel3D 0 W u ω ≤ 1 :=
      bessel3D_le_one_of_le_bessel3DExitTime (fun i ↦ hcont i ω) (fun i ↦ h0 i ω) hu_le
    have hsinh1 : sinhDiv (θ * bessel3D 0 W u ω) ≤ sinhDiv θ := by
      simpa only [mul_one] using sinhDiv_mono_nonneg
        (mul_nonneg hθ.le (bessel3D_nonneg 0 W u ω)) (mul_le_mul_of_nonneg_left hR1 hθ.le)
    calc Real.exp (-α * (u : ℝ)) * sinhDiv (θ * bessel3D 0 W u ω)
        ≤ 1 * sinhDiv θ := mul_le_mul hexp1 hsinh1 (sinhDiv_pos _).le zero_le_one
      _ = sinhDiv θ := one_mul _
  let g : Ω → ℝ := fun ω ↦ Real.exp (-α * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) * sinhDiv θ
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ fn N ω) atTop (𝓝 (g ω)) := by
    filter_upwards [ae_bessel3DExitTime_lt_top_of_filtered hW] with ω hfin
    cases hτ_val : τ ω with
    | top => exact absurd hτ_val hfin.ne
    | coe u =>
      have huntop : (τ ω).untopD 0 = u := by rw [hτ_val]; rfl
      have hR_eq : bessel3D 0 W u ω = 1 :=
        huntop ▸ bessel3D_untop_bessel3DExitTime_eq_one (fun i ↦ hcont i ω) (fun i ↦ h0 i ω) hfin
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
      have huN : u ≤ TN N := by
        have h1 : (u : ℝ) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
        have h2 : u ≤ (N : ℝ≥0) := NNReal.coe_le_coe.mp h1
        exact h2.trans le_self_add
      have huntopA : (min (τ ω) (TN N : WithTop ℝ≥0)).untopA = u := by
        rw [hτ_val, min_eq_left (WithTop.coe_le_coe.mpr huN)]; rfl
      change besselExpMartingale α W (min (τ ω) (TN N : WithTop ℝ≥0)).untopA ω = g ω
      rw [huntopA, besselExpMartingale_apply, hR_eq, mul_one]
      simp only [g, huntop, θ]
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ sinhDiv θ)
    (fun N ↦ (hfn_step N).1) (integrable_const _) hfn_dom hlim_ae
  rw [show (fun N : ℕ ↦ ∫ ω, fn N ω ∂P) = fun _ ↦ (1 : ℝ) from funext fun N ↦ (hfn_step N).2]
    at hint_lim
  have hint_g : ∫ ω, g ω ∂P = 1 := tendsto_nhds_unique hint_lim tendsto_const_nhds
  dsimp only [g] at hint_g
  rw [integral_mul_const] at hint_g
  have hval : sinhDiv θ = Real.sinh θ / θ := by rw [sinhDiv_def, ite_eq_right hθ.ne']
  have hsinh_pos : 0 < Real.sinh θ := by
    have hp := sinhDiv_pos θ
    rwa [hval, div_pos_iff_of_pos_right hθ] at hp
  rw [hval] at hint_g
  rw [eq_div_iff hsinh_pos.ne']
  field_simp [hθ.ne'] at hint_g
  simpa only [τ, θ, neg_mul] using hint_g

/-- Filtration-free form of `bessel3D_exitTime_laplace` for any independent 3-dimensional
pre-Brownian motion `W` with measurable evaluations and continuous sample paths starting at `0`. -/
theorem bessel3D_exitTime_laplace_of_indepPreBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P)
    (hmeas : ∀ i : Fin 3, ∀ t : ℝ≥0, Measurable (W i t))
    (hcont : ∀ i : Fin 3, ∀ ω : Ω, Continuous (W i · ω))
    (h0 : ∀ i : Fin 3, ∀ ω : Ω, W i 0 ω = 0)
    {α : ℝ} (hα : 0 < α) :
    ∫ ω, Real.exp (-α * (((bessel3DExitTime W ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      Real.sqrt (2 * α) / Real.sinh (Real.sqrt (2 * α)) := by
  have hsm : ∀ t : ℝ≥0, StronglyMeasurable (fun ω (i : Fin 3) ↦ W i t ω) :=
    fun t ↦ (measurable_pi_iff.mpr fun i ↦ hmeas i t).stronglyMeasurable
  exact bessel3D_exitTime_laplace (hW.isFilteredIndepPreBrownian_natural hsm) hcont h0 hα

/-- Concrete Wiener-space witness for `bessel3D_exitTime_laplace`: on `piGluedWienerProcess (Fin 3)`
under `piGluedWienerMeasure (Fin 3)`, the first exit time `bessel3DExitTime` is a.s. finite and has
exact Laplace transform `√(2 * α) / sinh(√(2 * α))` for every `α > 0`. -/
theorem exists_bessel3D_exitTime_witness :
    (∀ᵐ ω ∂(piGluedWienerMeasure (Fin 3)),
      bessel3DExitTime (piGluedWienerProcess (Fin 3)) ω < ⊤) ∧
    ∀ α : ℝ, 0 < α →
      ∫ ω, Real.exp (-α *
          (((bessel3DExitTime (piGluedWienerProcess (Fin 3)) ω).untopD 0 : ℝ≥0) : ℝ))
          ∂(piGluedWienerMeasure (Fin 3)) =
        Real.sqrt (2 * α) / Real.sinh (Real.sqrt (2 * α)) := by
  refine ⟨bessel3DExitTime_lt_top_ae (isIndepPreBrownian_piGluedWienerProcess (Fin 3)),
    fun α hα ↦ bessel3D_exitTime_laplace (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 3))
      (fun i ω ↦ continuous_gluedWienerProcess (ω i))
      (fun i ω ↦ by simp [piGluedWienerProcess_apply]) hα⟩

end MartingaleAndExitLaplace

end Papers.arxiv_2303_05942
