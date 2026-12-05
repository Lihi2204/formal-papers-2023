module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2305_07264.Defs
public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Papers.arxiv_2305_07264.PolarCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gain
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Schauder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Unit-Disc Harmonic Oscillation Eliminator and Planar Poisson Regularity

Concrete Poisson-integral construction and origin gradient bound for the harmonic boundary
oscillation eliminator $\psi_k$ on $B_1 \subset \mathbb{C}$, together with planar interior $C^1$
and $C^2$ Schauder regularity for distributional solutions of $\Delta u = F$ on open subsets of
$\mathbb{C}$, proved under standard Lean axioms.

## Main declarations

* `unitDiscHarmonicEliminator`, `unitDiscHarmonicEliminator_def`,
  `isHarmonicOscillationEliminator_unitDisc`: Poisson-integral construction of $\psi_k$ solving
  $\Delta \psi_k = 0$ in $B_1$ with boundary data $u_k - (2\pi)^{-1} \int_{\partial B_1} u_k$.
* `norm_gradient_zero_le_of_harmonicOnNhd`, `norm_gradient_unitDiscHarmonicEliminator_zero_le`:
  sharp origin gradient bound $\|\nabla \psi(0)\| \le 2 B$ from $|\psi| \le B$ on $\partial B_1$.
* `contDiffOn_one_of_distributional_laplacian`, `contDiffOn_two_of_distributional_laplacian_c1`,
  `contDiffOn_two_of_distributional_laplacian_holder`: planar distributional-to-classical
  regularity for $\Delta u = F$ under continuous, $C^1$, and locally Hölder right-hand sides $F$.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §§1–3: harmonic eliminator
`\label{psi-eq}`, gradient non-vanishing estimate `\label{h-assum-2}`, and interior elliptic
regularity for `\label{main-2}` and `\label{euq-v-k}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07264

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
  TopologicalSpace
open scoped ContDiff Convolution Distributions Gradient NNReal Pointwise Topology

/-! ### Part 1: Unit-Disc Harmonic Oscillation Eliminator and Gradient Bound at `0` -/

/-- The harmonic boundary-oscillation eliminator on the closed unit disc: inside `ball 0 1` it is
the planar Poisson integral of `w ↦ u w - circleAverage u`, and outside `ball 0 1` it equals
`u z - circleAverage u`. -/
def unitDiscHarmonicEliminator (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ < 1 then TauCeti.planarPoissonIntegral (fun w ↦ u w - circleAverage u) 0 1 z
  else u z - circleAverage u

/-- Definitional unfolding of `unitDiscHarmonicEliminator`. -/
theorem unitDiscHarmonicEliminator_def (u : ℂ → ℝ) (z : ℂ) :
    unitDiscHarmonicEliminator u z =
      if ‖z‖ < 1 then TauCeti.planarPoissonIntegral (fun w ↦ u w - circleAverage u) 0 1 z
      else u z - circleAverage u := by rfl

/-- Inside `ball 0 1`, `unitDiscHarmonicEliminator u` agrees with the planar Poisson integral. -/
theorem unitDiscHarmonicEliminator_of_norm_lt_one (u : ℂ → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    unitDiscHarmonicEliminator u z =
      TauCeti.planarPoissonIntegral (fun w ↦ u w - circleAverage u) 0 1 z := by
  simp [unitDiscHarmonicEliminator_def, hz]

/-- Outside `ball 0 1`, `unitDiscHarmonicEliminator u z` equals `u z - circleAverage u`. -/
theorem unitDiscHarmonicEliminator_of_one_le_norm (u : ℂ → ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    unitDiscHarmonicEliminator u z = u z - circleAverage u := by
  simp [unitDiscHarmonicEliminator_def, not_lt.mpr hz]

/-- For a constant function, `unitDiscHarmonicEliminator` vanishes identically. -/
@[simp]
theorem unitDiscHarmonicEliminator_const (c : ℝ) (z : ℂ) :
    unitDiscHarmonicEliminator (fun _ ↦ c) z = 0 := by
  simp [unitDiscHarmonicEliminator_def]

private lemma circleAverage_eq_real_circleAverage (f : ℂ → ℝ) :
    circleAverage f = Real.circleAverage f 0 1 := by
  rw [circleAverage_def, Real.circleAverage_def, smul_eq_mul]
  exact congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ by simp [circleMap])

/-- At the origin, `unitDiscHarmonicEliminator u 0 = 0` for continuous boundary data on
`sphere 0 1`. -/
theorem unitDiscHarmonicEliminator_zero {u : ℂ → ℝ} (hu : ContinuousOn u (sphere 0 1)) :
    unitDiscHarmonicEliminator u 0 = 0 := by
  rw [unitDiscHarmonicEliminator_of_norm_lt_one u (by simp), TauCeti.planarPoissonIntegral_def]
  have hcongr : EqOn (poissonKernel 0 0 • fun w ↦ u w - circleAverage u)
      (fun w ↦ u w - circleAverage u) (sphere 0 |(1 : ℝ)|) := fun w hw ↦ by
    simp [poissonKernel_def, show ‖w‖ = 1 by simpa [mem_sphere] using hw]
  have hint : CircleIntegrable u 0 1 :=
    (show ContinuousOn u (sphere 0 |(1 : ℝ)|) by rwa [abs_one]).circleIntegrable'
  rw [Real.circleAverage_congr_sphere hcongr,
    Real.circleAverage_fun_sub hint continuousOn_const.circleIntegrable',
    Real.circleAverage_const, ← circleAverage_eq_real_circleAverage, sub_self]

/-- For any sequence `u : ℕ → ℂ → ℝ` of functions continuous on `closedBall 0 1`, the Poisson
extension `fun k ↦ unitDiscHarmonicEliminator (u k)` satisfies
`isHarmonicOscillationEliminator`. -/
theorem isHarmonicOscillationEliminator_unitDisc (u : ℕ → ℂ → ℝ)
    (hu : ∀ k, ContinuousOn (u k) (Metric.closedBall 0 1)) :
    isHarmonicOscillationEliminator u (fun k ↦ unitDiscHarmonicEliminator (u k)) := by
  rw [isHarmonicOscillationEliminator_iff]; intro k
  let g : ℂ → ℝ := fun w ↦ u k w - circleAverage (u k)
  let ψ : ℂ → ℝ := unitDiscHarmonicEliminator (u k)
  have hg_sph1 : ContinuousOn g (sphere 0 1) :=
    ((hu k).mono sphere_subset_closedBall).sub continuousOn_const
  have hg_cont : ContinuousOn g (sphere 0 |(1 : ℝ)|) := by rwa [abs_one]
  have hP_harm : HarmonicOnNhd (TauCeti.planarPoissonIntegral g 0 1) (sphere 0 |(1 : ℝ)|)ᶜ :=
    TauCeti.harmonicOnNhd_planarPoissonIntegral hg_cont.circleIntegrable'
  have hψ_harm : HarmonicOnNhd ψ (ball 0 1) := fun z hz ↦ by
    have hz_compl : z ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
      simp only [mem_compl_iff, mem_sphere, dist_zero_right, abs_one]
      exact (mem_ball_zero_iff.mp hz).ne
    have heq : ψ =ᶠ[𝓝 z] TauCeti.planarPoissonIntegral g 0 1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact unitDiscHarmonicEliminator_of_norm_lt_one (u k) (mem_ball_zero_iff.mp hw)
    exact (harmonicAt_congr_nhds heq).mpr (hP_harm z hz_compl)
  refine ⟨hψ_harm, fun z hz ↦ ?_, fun x hx ↦ unitDiscHarmonicEliminator_of_one_le_norm (u k)
    (by simpa [mem_sphere] using hx.ge)⟩
  rw [mem_closedBall, dist_zero_right] at hz
  rcases lt_or_eq_of_le hz with hlt | heq_norm
  · exact (hψ_harm z (mem_ball_zero_iff.mpr hlt)).1.continuousAt.continuousWithinAt
  · have hz_sph : z ∈ sphere (0 : ℂ) |(1 : ℝ)| := by simp [heq_norm]
    change Tendsto ψ (𝓝[closedBall 0 1] z) (𝓝 (ψ z))
    rw [show ψ z = g z from unitDiscHarmonicEliminator_of_one_le_norm (u k) heq_norm.ge,
      ← ball_union_sphere, nhdsWithin_union, tendsto_sup]
    constructor
    · refine (show Tendsto (TauCeti.planarPoissonIntegral g 0 1) (𝓝[ball 0 1] z) (𝓝 (g z)) by
        simpa only [abs_one] using TauCeti.tendsto_planarPoissonIntegral hg_cont hz_sph).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (unitDiscHarmonicEliminator_of_norm_lt_one (u k) (mem_ball_zero_iff.mp hw)).symm
    · refine (hg_sph1 z (by simp [heq_norm])).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (unitDiscHarmonicEliminator_of_one_le_norm (u k)
        (by simpa [mem_sphere] using hw.ge)).symm

/-- Interior gradient estimate at the origin for any function harmonic on `ball 0 1` and
continuous on `closedBall 0 1`: if `|ψ z| ≤ B` on `sphere 0 1`, then `‖gradient ψ 0‖ ≤ 2 * B`. -/
theorem norm_gradient_zero_le_of_harmonicOnNhd {ψ : ℂ → ℝ} {B : ℝ}
    (hψ_harm : HarmonicOnNhd ψ (Metric.ball 0 1))
    (hψ_cont : ContinuousOn ψ (Metric.closedBall 0 1))
    (hB0 : 0 ≤ B) (hB : ∀ z ∈ Metric.sphere (0 : ℂ) 1, |ψ z| ≤ B) :
    ‖gradient ψ 0‖ ≤ 2 * B := by
  have hψ_hcl : HarmonicContOnCl ψ (ball 0 1) :=
    ⟨hψ_harm, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  have hψ_sph : ContinuousOn ψ (sphere 0 |(1 : ℝ)|) := by
    rw [abs_one]; exact hψ_cont.mono sphere_subset_closedBall
  have hψc_ci : CircleIntegrable (fun ζ : ℂ ↦ (ψ ζ : ℂ)) 0 1 :=
    (Complex.continuous_ofReal.comp_continuousOn hψ_sph).circleIntegrable'
  let F : ℂ → ℂ := fun w ↦
    Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (ψ ζ : ℂ)) 0 1
  let D : ℂ := Real.circleAverage (fun ζ : ℂ ↦ (2 * ζ / (ζ - 0) ^ 2) • (ψ ζ : ℂ)) 0 1
  have hF_deriv : HasDerivAt F D 0 :=
    hasDerivAt_circleAverage_herglotzRieszKernel_smul hψc_ci (by simp)
  have heq : ψ =ᶠ[𝓝 (0 : ℂ)] fun w ↦ (F w).re := by
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    have hw_not_sph : w ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
      simp only [mem_sphere, dist_zero_right, abs_one]; exact (mem_ball_zero_iff.mp hw).ne
    dsimp only [F]
    rw [re_circleAverage_herglotzRieszKernel_smul hψ_sph.circleIntegrable' hw_not_sph,
      ← poissonKernel_eq_re_herglotzRieszKernel, hψ_hcl.circleAverage_poissonKernel_smul hw]
  have hD_norm : ‖D‖ ≤ 2 * B := by
    have hnorm_ci : CircleIntegrable
        (fun ζ : ℂ ↦ ‖(2 * ζ / (ζ - 0) ^ 2) • (ψ ζ : ℂ)‖) 0 1 := by
      have hsub : ContinuousOn (fun ζ : ℂ ↦ ‖(2 * ζ / (ζ - 0) ^ 2) * (ψ ζ : ℂ)‖)
          (sphere 0 |(1 : ℝ)|) := by
        refine continuous_norm.comp_continuousOn (ContinuousOn.mul ?_
          (Complex.continuous_ofReal.comp_continuousOn hψ_sph))
        refine (continuousOn_const.mul continuousOn_id).div ((continuousOn_id.sub
          continuousOn_const).pow 2) fun ζ hζ ↦ pow_ne_zero 2 ?_
        rw [sub_zero]; rintro rfl; simp at hζ
      simpa only [smul_eq_mul] using hsub.circleIntegrable'
    refine Real.norm_circleAverage_le_circleAverage_norm.trans
      (Real.circleAverage_mono_on_of_le_circle hnorm_ci fun ζ hζ ↦ ?_)
    have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere] using hζ
    rw [sub_zero, norm_smul, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, hζ1,
      Complex.norm_real, Real.norm_eq_abs, one_pow, mul_one, div_one]
    exact mul_le_mul_of_nonneg_left (hB ζ (by simpa [mem_sphere] using hζ1)) two_pos.le
  have hψ_fderiv : HasFDerivAt ψ
      (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ D).restrictScalars ℝ)) 0 :=
    (Complex.reCLM.hasFDerivAt.comp 0
      (hF_deriv.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq heq
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hψ_fderiv.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg two_pos.le hB0) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply, smul_eq_mul, Real.norm_eq_abs]
  calc |(v * D).re| ≤ ‖v * D‖ := Complex.abs_re_le_norm (v * D)
    _ = ‖D‖ * ‖v‖ := by rw [norm_mul, mul_comm]
    _ ≤ 2 * B * ‖v‖ := mul_le_mul_of_nonneg_right hD_norm (norm_nonneg v)

/-- Interior gradient estimate at the origin for `unitDiscHarmonicEliminator u`: if `u` is
continuous on `closedBall 0 1` and `|u z - circleAverage u| ≤ B` on `sphere 0 1`, then
`‖gradient (unitDiscHarmonicEliminator u) 0‖ ≤ 2 * B`. -/
theorem norm_gradient_unitDiscHarmonicEliminator_zero_le {u : ℂ → ℝ} {B : ℝ}
    (hu : ContinuousOn u (Metric.closedBall 0 1)) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) 1, |u z - circleAverage u| ≤ B) :
    ‖gradient (unitDiscHarmonicEliminator u) 0‖ ≤ 2 * B := by
  have hψ := (isHarmonicOscillationEliminator_iff (fun _ ↦ u)
    (fun _ ↦ unitDiscHarmonicEliminator u)).mp
    (isHarmonicOscillationEliminator_unitDisc (fun _ ↦ u) (fun _ ↦ hu)) 0
  exact norm_gradient_zero_le_of_harmonicOnNhd hψ.1 hψ.2.1 hB0 fun z hz ↦ by
    rw [hψ.2.2 z hz]; exact hB z hz

/-! ### Part 2: Planar Distributional-to-Classical Poisson Regularity (`Δu = F`) -/

private lemma harmonicOnNhd_add_planarNewtonianKernel_convolution (U : Opens ℂ) {u F g : ℂ → ℝ}
    {x₀ : ℂ} {r : ℝ} (hu : ContinuousOn u U)
    (hdist : ∀ φ : 𝓓(U, ℝ),
      ∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * u x = ∫ x : ℂ, (φ : ℂ → ℝ) x * F x)
    (hball : ball x₀ r ⊆ U) (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g)
    (hg_eq : EqOn g F (ball x₀ r)) :
    HarmonicOnNhd (u + (TauCeti.planarNewtonianKernel ⋆ g)) (ball x₀ r) := by
  let w : ℂ → ℝ := TauCeti.planarNewtonianKernel ⋆ g
  have hw_cont : Continuous w :=
    (TauCeti.contDiff_succ_planarNewtonianKernel_convolution
      (contDiff_zero.mpr hg_cont) hg_cpt).continuous
  have huw_cont : ContinuousOn (u + w) (openBall x₀ r) :=
    (hu.mono hball).add hw_cont.continuousOn
  rw [← coe_openBall, TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) huw_cont,
    TauCeti.weaklyHarmonicOn_iff]
  refine ⟨huw_cont.locallyIntegrableOn isOpen_ball.measurableSet, fun ψ ↦ ?_⟩
  let φ : 𝓓(U, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hball⟩
  have hψ2 : ContDiff ℝ 2 (ψ : ℂ → ℝ) := ψ.contDiff.of_le (by simp)
  have hI_u : Integrable (fun x : ℂ ↦ Laplacian.laplacian (ψ : ℂ → ℝ) x * u x) volume := by
    have hsupp : Function.support (fun x : ℂ ↦ Laplacian.laplacian (ψ : ℂ → ℝ) x * u x) ⊆
        tsupport (ψ : ℂ → ℝ) := fun x hx ↦
      TauCeti.tsupport_laplacian_subset _ (subset_tsupport _ (left_ne_zero_of_mul hx))
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    exact (hψ2.continuous_laplacian.continuousOn.mul
      (hu.mono (ψ.tsupport_subset.trans hball))).integrableOn_compact ψ.hasCompactSupport
  have hI_w : Integrable (fun x : ℂ ↦ Laplacian.laplacian (ψ : ℂ → ℝ) x * w x) volume :=
    (hψ2.continuous_laplacian.mul hw_cont).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.laplacian.mul_right
  have heq_int : ∫ x : ℂ, (ψ : ℂ → ℝ) x * F x = ∫ x : ℂ, (ψ : ℂ → ℝ) x * g x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ ball x₀ r
    · rw [hg_eq hx]
    · simp [ψ.zero_on_compl hx]
  have hadd_pt : (fun x : ℂ ↦ Laplacian.laplacian (ψ : ℂ → ℝ) x • (u + w) x) =
      (fun x : ℂ ↦ Laplacian.laplacian (ψ : ℂ → ℝ) x * u x +
        Laplacian.laplacian (ψ : ℂ → ℝ) x * w x) :=
    funext fun x ↦ by simp [Pi.add_apply, smul_eq_mul, mul_add]
  rw [hadd_pt, integral_add hI_u hI_w, show (ψ : ℂ → ℝ) = (φ : ℂ → ℝ) from rfl, hdist φ,
    show (φ : ℂ → ℝ) = (ψ : ℂ → ℝ) from rfl, heq_int,
    TauCeti.integral_laplacian_mul_planarNewtonianKernel_convolution hg_cont hg_cpt hψ2
      ψ.hasCompactSupport, add_neg_cancel]

private lemma contDiffOn_succ_of_distributional_laplacian (U : Opens ℂ) {k : ℕ∞} {u F : ℂ → ℝ}
    (hk : k ≤ 1) (hu : ContinuousOn u U) (hF : ContDiffOn ℝ k F U)
    (hdist : ∀ φ : 𝓓(U, ℝ),
      ∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * u x = ∫ x : ℂ, (φ : ℂ → ℝ) x * F x) :
    ContDiffOn ℝ ((k : ℕ∞ω) + 1) u U := by
  intro x₀ hx₀
  obtain ⟨r₀, hr₀_pos, hr₀U⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx₀)
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  let b : ContDiffBump x₀ := ⟨r, r₀, hr_pos, half_lt_self hr₀_pos⟩
  let g : ℂ → ℝ := fun x ↦ b x • F x
  have htsupp : tsupport (b : ℂ → ℝ) ⊆ U := by simpa only [b.tsupport_eq] using hr₀U
  have hg_ck : ContDiff ℝ k g :=
    hF.contDiff_smul_of_tsupport_subset U.isOpen b.contDiff.contDiffOn htsupp
  have hg_cpt : HasCompactSupport g := b.hasCompactSupport.smul_right
  have hball_sub : ball x₀ r ⊆ U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr₀_pos.le))).trans
      hr₀U
  have hg_eq : EqOn g F (ball x₀ r) := fun x hx ↦ by
    dsimp only [g]; rw [b.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]
  let w : ℂ → ℝ := TauCeti.planarNewtonianKernel ⋆ g
  have hw_ck : ContDiff ℝ ((k : ℕ∞ω) + 1) w :=
    TauCeti.contDiff_succ_planarNewtonianKernel_convolution hg_ck hg_cpt
  have huw_harm : HarmonicOnNhd (u + w) (ball x₀ r) :=
    harmonicOnNhd_add_planarNewtonianKernel_convolution U hu hdist hball_sub hg_ck.continuous
      hg_cpt hg_eq
  have hle2 : ((k : ℕ∞ω) + 1) ≤ 2 := by
    have h1 : (k : ℕ∞ω) ≤ 1 := by exact_mod_cast hk
    exact add_le_add h1 le_rfl
  have huw_ck : ContDiffAt ℝ ((k : ℕ∞ω) + 1) (u + w) x₀ :=
    (huw_harm x₀ (mem_ball_self hr_pos)).1.of_le hle2
  exact ((huw_ck.sub hw_ck.contDiffAt).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (add_sub_cancel_right (u x) (w x)).symm)).contDiffWithinAt

private lemma laplacian_eq_of_contDiffOn_two_of_distributional (U : Opens ℂ) {u F : ℂ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u U) (hF : ContinuousOn F U)
    (hdist : ∀ φ : 𝓓(U, ℝ),
      ∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * u x = ∫ x : ℂ, (φ : ℂ → ℝ) x * F x) :
    ∀ x ∈ U, Laplacian.laplacian u x = F x := by
  let d : ℂ → ℝ := fun x ↦ Laplacian.laplacian u x - F x
  have hd_cont : ContinuousOn d U := (hu_c2.continuousOn_laplacian U.isOpen).sub hF
  have hd_ae : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ (U : Set ℂ) → d x = 0 := by
    refine U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hd_cont.locallyIntegrableOn U.isOpen.measurableSet) fun ψ hψ hψc hψU ↦ ?_
    let φ : 𝓓(U, ℝ) := ⟨ψ, hψ, hψc, hψU⟩
    have hint : ∀ {q : ℂ → ℝ}, ContinuousOn q U → Integrable (fun x ↦ ψ x * q x) volume :=
      fun hq ↦ (integrableOn_iff_integrable_of_support_subset
        (fun x hx ↦ subset_tsupport ψ (left_ne_zero_of_mul hx))).mp
        ((hψ.continuous.continuousOn.mul (hq.mono hψU)).integrableOn_compact hψc)
    have hpt : (fun x : ℂ ↦ ψ x • d x) =
        fun x ↦ ψ x * Laplacian.laplacian u x - ψ x * F x :=
      funext fun x ↦ by simp [d, smul_eq_mul, mul_sub]
    rw [hpt, integral_sub (hint (hu_c2.continuousOn_laplacian U.isOpen)) (hint hF),
      show ψ = (φ : ℂ → ℝ) from rfl,
      ← integral_laplacian_mul_eq_integral_mul_laplacian U hu_c2 φ, hdist φ, sub_self]
  intro x₀ hx₀; by_contra hne
  have hd0 : d x₀ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hd_cont x₀ hx₀) (|d x₀| / 2)
    (half_pos (abs_pos.mpr hd0))
  obtain ⟨r₁, hr₁_pos, hr₁U⟩ := Metric.isOpen_iff.mp U.isOpen x₀ hx₀
  let r : ℝ := min δ r₁
  have hsub : ball x₀ r ⊆ {x | ¬(x ∈ (U : Set ℂ) → d x = 0)} := fun x hx h_imp ↦ by
    have hlt := hδ (hr₁U (ball_subset_ball (min_le_right δ r₁) hx))
      ((mem_ball.mp hx).trans_le (min_le_left δ r₁))
    rw [h_imp (hr₁U (ball_subset_ball (min_le_right δ r₁) hx)),
      Real.dist_eq, zero_sub, abs_neg] at hlt
    linarith [abs_pos.mpr hd0]
  exact (Metric.measure_ball_pos volume x₀ (lt_min hδ_pos hr₁_pos)).ne'
    (measure_mono_null hsub (ae_iff.mp hd_ae))

/-- **`C¹` interior bootstrap for the planar distributional Poisson equation**: if `u` and `F` are
continuous on `U : Opens ℂ` and `Δ u = F` holds distributionally on `U`, then `u` is `C¹` on
`U`. -/
theorem contDiffOn_one_of_distributional_laplacian (U : TopologicalSpace.Opens ℂ)
    {u F : ℂ → ℝ} (hu : ContinuousOn u U) (hF : ContinuousOn F U)
    (hdist : ∀ φ : 𝓓(U, ℝ),
      ∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * u x = ∫ x : ℂ, (φ : ℂ → ℝ) x * F x) :
    ContDiffOn ℝ 1 u U := by
  simpa using contDiffOn_succ_of_distributional_laplacian U zero_le_one hu
    (contDiffOn_zero.mpr hF) hdist

/-- **`C²` interior regularity for the planar distributional Poisson equation with `C¹` source**:
if `u` is continuous on `U : Opens ℂ`, `F` is `C¹` on `U`, and `Δ u = F` holds distributionally on
`U`, then `u` is `C²` on `U` and `Δ u x = F x` holds classically at every `x ∈ U`. -/
theorem contDiffOn_two_of_distributional_laplacian_c1 (U : TopologicalSpace.Opens ℂ)
    {u F : ℂ → ℝ} (hu : ContinuousOn u U) (hF : ContDiffOn ℝ 1 F U)
    (hdist : ∀ φ : 𝓓(U, ℝ),
      ∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * u x = ∫ x : ℂ, (φ : ℂ → ℝ) x * F x) :
    ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, Laplacian.laplacian u x = F x := by
  have hu_c2 : ContDiffOn ℝ 2 u U := by
    exact_mod_cast contDiffOn_succ_of_distributional_laplacian U le_rfl hu hF hdist
  exact ⟨hu_c2, laplacian_eq_of_contDiffOn_two_of_distributional U hu_c2 hF.continuousOn hdist⟩

/-! ### Schauder `C²` Regularity via `γ / 2` Hölder Interpolation of Smooth Potentials -/

private lemma opNorm_clm_complex_real_le (L : ℂ →L[ℝ] ℝ) : ‖L‖ ≤ |L 1| + |L Complex.I| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
  calc |z.re * L 1 + z.im * L Complex.I|
      ≤ |z.re| * |L 1| + |z.im| * |L Complex.I| := by
          simpa only [abs_mul] using abs_add_le (z.re * L 1) (z.im * L Complex.I)
    _ ≤ ‖z‖ * |L 1| + ‖z‖ * |L Complex.I| :=
        add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (abs_nonneg _))
    _ = (|L 1| + |L Complex.I|) * ‖z‖ := by ring

private lemma planarNewtonianKernel_convolution_sub {f₁ f₂ : ℂ → ℝ}
    (hf₁ : Continuous f₁) (hc₁ : HasCompactSupport f₁)
    (hf₂ : Continuous f₂) (hc₂ : HasCompactSupport f₂) :
    TauCeti.planarNewtonianKernel ⋆ (f₁ - f₂) =
      (TauCeti.planarNewtonianKernel ⋆ f₁) - (TauCeti.planarNewtonianKernel ⋆ f₂) := by
  have he₁ := hc₁.convolutionExists_right TauCeti.locallyIntegrable_planarNewtonianKernel hf₁
    (L := lsmul ℝ ℝ)
  have hc₂' : HasCompactSupport ((-1 : ℝ) • f₂) := hc₂.smul_left
  have he₂ := hc₂'.convolutionExists_right TauCeti.locallyIntegrable_planarNewtonianKernel
    (hf₂.const_smul (-1 : ℝ)) (L := lsmul ℝ ℝ)
  rw [show f₁ - f₂ = f₁ + (-1 : ℝ) • f₂ by ext x; simp [sub_eq_add_neg],
    he₁.distrib_add he₂, convolution_smul]
  ext x; simp [sub_eq_add_neg]

private lemma holderWith_half_of_holderWith_and_bound {f : ℂ → ℝ} {H γ ε : ℝ≥0} {δ : ℝ}
    (hγ0 : 0 < γ) (hδ0 : 0 < δ) (hfH : HolderWith H γ f)
    (hδ_le : (H : ℝ) * δ ^ ((γ / 2 : ℝ≥0) : ℝ) ≤ ε)
    (hf_bnd : ∀ x, ‖f x‖ ≤ (ε : ℝ) * δ ^ ((γ / 2 : ℝ≥0) : ℝ) / 2) :
    HolderWith ε (γ / 2) f := by
  let β : ℝ := ((γ / 2 : ℝ≥0) : ℝ)
  have hβ_pos : 0 < β := by dsimp [β]; exact half_pos (NNReal.coe_pos.mpr hγ0)
  rw [← holderOnWith_univ, holderOnWith_iff_dist_le]; intro x _ y _
  by_cases hxy : dist x y ≤ δ
  · have hf_dist : dist (f x) (f y) ≤ (H : ℝ) * dist x y ^ (γ : ℝ) :=
      (holderOnWith_iff_dist_le.mp (hfH.holderOnWith univ)) x trivial y trivial
    have hsplit : dist x y ^ (γ : ℝ) = dist x y ^ β * dist x y ^ β := by
      rw [← Real.rpow_add_of_nonneg dist_nonneg hβ_pos.le hβ_pos.le]
      congr 1; dsimp [β]; ring
    have hpow_le : dist x y ^ β ≤ δ ^ β := Real.rpow_le_rpow dist_nonneg hxy hβ_pos.le
    calc dist (f x) (f y) ≤ ((H : ℝ) * dist x y ^ β) * dist x y ^ β := by
            rw [mul_assoc, ← hsplit]; exact hf_dist
      _ ≤ ((H : ℝ) * δ ^ β) * dist x y ^ β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le H.coe_nonneg)
            (Real.rpow_nonneg dist_nonneg _)
      _ ≤ (ε : ℝ) * dist x y ^ β :=
          mul_le_mul_of_nonneg_right hδ_le (Real.rpow_nonneg dist_nonneg _)
  · push Not at hxy
    have hpow_ge : δ ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hδ0.le hxy.le hβ_pos.le
    calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ (ε : ℝ) * δ ^ β / 2 + (ε : ℝ) * δ ^ β / 2 := add_le_add (hf_bnd x) (hf_bnd y)
      _ = (ε : ℝ) * δ ^ β := add_halves _
      _ ≤ (ε : ℝ) * dist x y ^ β := mul_le_mul_of_nonneg_left hpow_ge ε.coe_nonneg

private lemma exists_tendstoUniformlyOn_of_uniformCauchySeqOn {Y : Type*}
    [NormedAddCommGroup Y] [CompleteSpace Y] {F : ℕ → ℂ → Y} {s : Set ℂ}
    (hcauchy : UniformCauchySeqOn F atTop s) (hcont : ∀ n, ContinuousOn (F n) s) :
    ∃ G : ℂ → Y, ContinuousOn G s ∧ TendstoUniformlyOn F G atTop s := by
  let G : ℂ → Y := fun x ↦ limUnder atTop (fun n ↦ F n x)
  have hlim : TendstoUniformlyOn F G atTop s :=
    hcauchy.tendstoUniformlyOn_of_tendsto fun x hx ↦ (hcauchy.cauchySeq hx).tendsto_limUnder
  exact ⟨G, hlim.continuousOn (Eventually.of_forall hcont).frequently, hlim⟩

private lemma uniformCauchySeqOn_fderiv_two_planarNewtonianKernel {g : ℂ → ℝ} {g_seq : ℕ → ℂ → ℝ}
    {H γ : ℝ≥0} {x₀ : ℂ} {r : ℝ} (hr : 0 < r) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hg_seq_smooth : ∀ n, ContDiff ℝ ∞ (g_seq n))
    (hg_seq_supp : ∀ n, Function.support (g_seq n) ⊆ closedBall x₀ (4 * r))
    (hg_seq_cpt : ∀ n, HasCompactSupport (g_seq n))
    (hg_seq_holder : ∀ n, HolderWith H γ (g_seq n))
    (hg_seq_unif : TendstoUniformly g_seq g atTop) :
    UniformCauchySeqOn
      (fun n ↦ fderiv ℝ (fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ (g_seq n))))
      atTop (ball x₀ (2 * r)) := by
  let w_seq : ℕ → ℂ → ℝ := fun n ↦ TauCeti.planarNewtonianKernel ⋆ (g_seq n)
  have hw_seq_smooth : ∀ n, ContDiff ℝ ∞ (w_seq n) := fun n ↦
    TauCeti.contDiff_planarNewtonianKernel_convolution (hg_seq_smooth n) (hg_seq_cpt n)
  let β : ℝ≥0 := γ / 2
  have hβ0 : 0 < β := half_pos hγ0
  have hβ1 : β < 1 := (NNReal.half_lt_self hγ0.ne').trans hγ1
  obtain ⟨C_sch, hC_sch⟩ :=
    TauCeti.exists_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution
      hβ0 hβ1 x₀ (r := 4 * r) (R := 2 * r) (by positivity) (by positivity)
  have hC0 : (0 : ℝ) ≤ C_sch := C_sch.coe_nonneg
  rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
  have hden_pos : 0 < 2 * ((C_sch : ℝ) + 1) + 1 := by linarith
  let η_nn : ℝ≥0 := ⟨ε / (2 * ((C_sch : ℝ) + 1) + 1), div_nonneg hε.le hden_pos.le⟩
  have hη_pos : (0 : ℝ) < η_nn := div_pos hε hden_pos
  have hβ_real_pos : (0 : ℝ) < (β : ℝ) := NNReal.coe_pos.mpr hβ0
  have h2H_pos : 0 < 2 * (H : ℝ) + 1 := by linarith [H.coe_nonneg]
  let base : ℝ := (η_nn : ℝ) / (2 * (H : ℝ) + 1)
  have hbase_pos : 0 < base := div_pos hη_pos h2H_pos
  let δ : ℝ := min 1 (base ^ ((β : ℝ)⁻¹))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos hbase_pos _)
  have hδ_rpow : ((H + H : ℝ≥0) : ℝ) * δ ^ (β : ℝ) ≤ (η_nn : ℝ) := by
    have h1 : δ ^ (β : ℝ) ≤ base :=
      (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hβ_real_pos.le).trans_eq
        (by rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hβ_real_pos.ne', Real.rpow_one])
    calc ((H + H : ℝ≥0) : ℝ) * δ ^ (β : ℝ) = (2 * (H : ℝ)) * δ ^ (β : ℝ) := by push_cast; ring
      _ ≤ (2 * (H : ℝ)) * base :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le H.coe_nonneg)
      _ ≤ (2 * (H : ℝ) + 1) * base :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hbase_pos.le
      _ = (η_nn : ℝ) := mul_div_cancel₀ _ h2H_pos.ne'
  let μ_sup : ℝ := (η_nn : ℝ) * δ ^ (β : ℝ) / 4
  have hμ_pos : 0 < μ_sup :=
    div_pos (mul_pos hη_pos (Real.rpow_pos_of_pos hδ_pos _)) (by norm_num)
  obtain ⟨N, hN⟩ :=
    (Metric.tendstoUniformly_iff.mp hg_seq_unif μ_sup hμ_pos).exists_forall_of_atTop
  refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
  let f_mn : ℂ → ℝ := g_seq m - g_seq n
  have hf_mn_bnd1 : ∀ z, ‖f_mn z‖ ≤ (η_nn : ℝ) * δ ^ (β : ℝ) / 2 := fun z ↦ by
    dsimp only [f_mn]; rw [Pi.sub_apply, ← dist_eq_norm]
    calc dist (g_seq m z) (g_seq n z)
        ≤ dist (g_seq m z) (g z) + dist (g z) (g_seq n z) := dist_triangle _ _ _
      _ ≤ μ_sup + μ_sup := by
          rw [dist_comm (g_seq m z) (g z)]; exact add_le_add (hN m hm z).le (hN n hn z).le
      _ = (η_nn : ℝ) * δ ^ (β : ℝ) / 2 := by dsimp [μ_sup]; ring
  have hf_mn_bnd2 : ∀ z, ‖f_mn z‖ ≤ (η_nn : ℝ) := fun z ↦ by
    have hpow1 : δ ^ (β : ℝ) ≤ 1 := Real.rpow_le_one hδ_pos.le (min_le_left _ _) hβ_real_pos.le
    exact (hf_mn_bnd1 z).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow1 hη_pos.le) two_pos.le).trans (by linarith))
  have hf_mn_γ : HolderWith (H + H) γ f_mn :=
    holderOnWith_univ.mp (((hg_seq_holder m).holderOnWith univ).sub
      ((hg_seq_holder n).holderOnWith univ))
  have hf_mn_β : HolderWith η_nn β f_mn :=
    holderWith_half_of_holderWith_and_bound hγ0 hδ_pos hf_mn_γ hδ_rpow hf_mn_bnd1
  have hsupp_mn : Function.support f_mn ⊆ closedBall x₀ (4 * r) :=
    (Function.support_sub _ _).trans (union_subset (hg_seq_supp m) (hg_seq_supp n))
  have hsch := (hC_sch (f := f_mn) (H := η_nn) (M := η_nn)
    ((hg_seq_smooth m).sub (hg_seq_smooth n)) hsupp_mn hf_mn_β hf_mn_bnd2).2 x
    (ball_subset_closedBall hx)
  have hfd2_eq : fderiv ℝ (fderiv ℝ (w_seq m)) x - fderiv ℝ (fderiv ℝ (w_seq n)) x =
      TauCeti.continuousMultilinearCurryFin2 ℝ ℂ ℝ
        (iteratedFDeriv ℝ 2 (TauCeti.planarNewtonianKernel ⋆ f_mn) x) := by
    rw [TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
      planarNewtonianKernel_convolution_sub (hg_seq_smooth m).continuous (hg_seq_cpt m)
        (hg_seq_smooth n).continuous (hg_seq_cpt n),
      show fderiv ℝ (w_seq m - w_seq n) = fderiv ℝ (w_seq m) - fderiv ℝ (w_seq n) from
        funext fun y ↦ fderiv_sub ((hw_seq_smooth m).differentiable (by simp) y)
          ((hw_seq_smooth n).differentiable (by simp) y),
      fderiv_sub (((hw_seq_smooth m).fderiv_right (m := 1) (by simp)).differentiable (by simp) x)
        (((hw_seq_smooth n).fderiv_right (m := 1) (by simp)).differentiable (by simp) x)]
  rw [dist_eq_norm, hfd2_eq, LinearIsometryEquiv.norm_map]
  calc ‖iteratedFDeriv ℝ 2 (TauCeti.planarNewtonianKernel ⋆ f_mn) x‖
      ≤ (C_sch * (η_nn + η_nn) : ℝ≥0) := hsch
    _ = 2 * (C_sch : ℝ) * (η_nn : ℝ) := by push_cast; ring
    _ < (2 * ((C_sch : ℝ) + 1) + 1) * (η_nn : ℝ) := mul_lt_mul_of_pos_right (by linarith) hη_pos
    _ = ε := mul_div_cancel₀ ε hden_pos.ne'

private lemma contDiffOn_two_planarNewtonianKernel_convolution_of_holderWith
    {g : ℂ → ℝ} {H γ : ℝ≥0} {x₀ : ℂ} {r : ℝ} (hr : 0 < r) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsupp : Function.support g ⊆ closedBall x₀ (3 * r)) (hgH : HolderWith H γ g) :
    ContDiffOn ℝ 2 (TauCeti.planarNewtonianKernel ⋆ g) (ball x₀ (2 * r)) := by
  have hg_unif : UniformContinuous g := hgH.uniformContinuous hγ0
  have hg_cont : Continuous g := hg_unif.continuous
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 * r)) hsupp
  let ρ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking hr
  let g_seq : ℕ → ℂ → ℝ := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] g
  have hg_seq_smooth : ∀ n, ContDiff ℝ ∞ (g_seq n) := fun n ↦
    HasCompactSupport.contDiff_convolution_left _ (ρ n).hasCompactSupport_normed
      (ρ n).contDiff_normed hg_cont.locallyIntegrable
  have hg_seq_supp : ∀ n, Function.support (g_seq n) ⊆ closedBall x₀ (4 * r) := fun n z hz ↦ by
    rcases Set.mem_add.mp ((ρ n).tsupport_normed_convolution_subset (subset_tsupport _ hz)) with
      ⟨a, ha, b_pt, hb, rfl⟩
    have ha_le : ‖a‖ ≤ r := (mem_closedBall_zero_iff.mp ha).trans
      (by rw [ContDiffBump.rOut_shrinking]; exact div_le_self hr.le (by linarith))
    have hb_le : dist b_pt x₀ ≤ 3 * r :=
      mem_closedBall.mp (closure_minimal hsupp isClosed_closedBall hb)
    rw [mem_closedBall, dist_eq_norm, add_sub_assoc]
    calc ‖a + (b_pt - x₀)‖ ≤ ‖a‖ + ‖b_pt - x₀‖ := norm_add_le _ _
      _ ≤ r + 3 * r := add_le_add ha_le (by rwa [← dist_eq_norm])
      _ = 4 * r := by ring
  have hg_seq_cpt : ∀ n, HasCompactSupport (g_seq n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (4 * r))
      (hg_seq_supp n)
  have hg_seq_holder : ∀ n, HolderWith H γ (g_seq n) := fun n ↦ by
    rw [← holderOnWith_univ, holderOnWith_iff_dist_le]; intro x _ y _
    refine (ρ n).dist_normed_convolution_le_of_dist_sub_le hg_cont fun t ↦ ?_
    simpa only [dist_sub_right] using
      (holderOnWith_iff_dist_le.mp (hgH.holderOnWith univ)) (x - t) trivial (y - t) trivial
  have hg_seq_unif : TendstoUniformly g_seq g atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (ContDiffBump.tendsto_rOut_shrinking hr)
      hg_unif
  let w : ℂ → ℝ := TauCeti.planarNewtonianKernel ⋆ g
  let w_seq : ℕ → ℂ → ℝ := fun n ↦ TauCeti.planarNewtonianKernel ⋆ (g_seq n)
  have hw_seq_smooth : ∀ n, ContDiff ℝ ∞ (w_seq n) := fun n ↦
    TauCeti.contDiff_planarNewtonianKernel_convolution (hg_seq_smooth n) (hg_seq_cpt n)
  have hw_tendsto : ∀ x ∈ ball x₀ (2 * r), Tendsto (fun n ↦ w_seq n x) atTop (𝓝 (w x)) := by
    intro x hx; rw [Metric.tendsto_nhds]; intro ε hε
    let J : ℝ := ∫ z, ‖(closedBall (0 : ℂ) (4 * r + 2 * r)).indicator
      TauCeti.planarNewtonianKernel z‖
    have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ norm_nonneg _
    let η : ℝ := ε / (J + 1)
    have hη : 0 < η := div_pos hε (by linarith)
    filter_upwards [Metric.tendstoUniformly_iff.mp hg_seq_unif η hη] with n hn
    have hsupp_diff : Function.support (g_seq n - g) ⊆ closedBall x₀ (4 * r) :=
      (Function.support_sub _ _).trans (union_subset (hg_seq_supp n)
        (hsupp.trans (closedBall_subset_closedBall (by linarith))))
    rw [dist_eq_norm, show w_seq n x - w x = (TauCeti.planarNewtonianKernel ⋆ (g_seq n - g)) x by
      rw [planarNewtonianKernel_convolution_sub (hg_seq_smooth n).continuous (hg_seq_cpt n)
        hg_cont hg_cpt, Pi.sub_apply]]
    calc ‖(TauCeti.planarNewtonianKernel ⋆ (g_seq n - g)) x‖
        ≤ J * η := TauCeti.norm_planarNewtonianKernel_convolution_le hsupp_diff
            (fun z ↦ by rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]; exact (hn z).le)
            (ball_subset_closedBall hx)
      _ < (J + 1) * η := mul_lt_mul_of_pos_right (lt_add_one J) hη
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hf1_cauchy : UniformCauchySeqOn (fun n ↦ fderiv ℝ (w_seq n)) atTop (ball x₀ (2 * r)) := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    let D : ℝ := 2 * (4 * r + 2 * r)
    let η : ℝ := ε / (4 * D + 1)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hg_seq_unif η hη_pos).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
    have hdiff_bnd : ∀ z, ‖(g_seq m - g_seq n) z‖ ≤ 2 * η := fun z ↦ by
      rw [Pi.sub_apply, ← dist_eq_norm]
      calc dist (g_seq m z) (g_seq n z)
          ≤ dist (g_seq m z) (g z) + dist (g z) (g_seq n z) := dist_triangle _ _ _
        _ ≤ η + η := by
            rw [dist_comm (g_seq m z) (g z)]; exact add_le_add (hN m hm z).le (hN n hn z).le
        _ = 2 * η := by ring
    have hsupp_mn : Function.support (g_seq m - g_seq n) ⊆ closedBall x₀ (4 * r) :=
      (Function.support_sub _ _).trans (union_subset (hg_seq_supp m) (hg_seq_supp n))
    obtain ⟨hb1, hbI⟩ :=
      TauCeti.abs_fderiv_planarNewtonianKernel_convolution_apply_one_le_and_apply_I_le
        (((hg_seq_smooth m).sub (hg_seq_smooth n)).of_le (by simp)) (by positivity)
        (by positivity) hsupp_mn hdiff_bnd (ball_subset_closedBall hx)
    rw [dist_eq_norm, show fderiv ℝ (w_seq m) x - fderiv ℝ (w_seq n) x =
        fderiv ℝ (TauCeti.planarNewtonianKernel ⋆ (g_seq m - g_seq n)) x by
      rw [planarNewtonianKernel_convolution_sub (hg_seq_smooth m).continuous
        (hg_seq_cpt m) (hg_seq_smooth n).continuous (hg_seq_cpt n),
        fderiv_sub ((hw_seq_smooth m).differentiable (by simp) x)
          ((hw_seq_smooth n).differentiable (by simp) x)]]
    exact (opNorm_clm_complex_real_le _).trans_lt ((add_le_add hb1 hbI).trans_lt
      (by calc D * (2 * η) + D * (2 * η) = 4 * D * η := by ring
            _ < (4 * D + 1) * η := mul_lt_mul_of_pos_right (lt_add_one _) hη_pos
            _ = ε := mul_div_cancel₀ ε (by positivity)))
  have hf2_cauchy := uniformCauchySeqOn_fderiv_two_planarNewtonianKernel hr hγ0 hγ1
    hg_seq_smooth hg_seq_supp hg_seq_cpt hg_seq_holder hg_seq_unif
  obtain ⟨W₁, _, hW₁_unif⟩ := exists_tendstoUniformlyOn_of_uniformCauchySeqOn hf1_cauchy
    fun n ↦ ((hw_seq_smooth n).continuous_fderiv (by simp)).continuousOn
  obtain ⟨W₂, hW₂_cont, hW₂_unif⟩ := exists_tendstoUniformlyOn_of_uniformCauchySeqOn hf2_cauchy
    fun n ↦ (((hw_seq_smooth n).fderiv_right (m := 1) (by simp)).continuous_fderiv
      (by simp)).continuousOn
  have hw_fderiv : ∀ x ∈ ball x₀ (2 * r), HasFDerivAt w (W₁ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hW₁_unif
      (fun n y _ ↦ ((hw_seq_smooth n).differentiable (by simp) y).hasFDerivAt) hw_tendsto hx
  have hW₁_fderiv : ∀ x ∈ ball x₀ (2 * r), HasFDerivAt W₁ (W₂ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hW₂_unif
      (fun n y _ ↦ (((hw_seq_smooth n).fderiv_right (m := 1) (by simp)).differentiable
        (by simp) y).hasFDerivAt) (fun y hy ↦ hW₁_unif.tendsto_at hy) hx
  have hW₁_c1 : ContDiffOn ℝ 1 W₁ (ball x₀ (2 * r)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun x hx ↦ (hW₁_fderiv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h,
      contDiffOn_zero.mpr (hW₂_cont.congr fun x hx ↦ (hW₁_fderiv x hx).fderiv)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  exact ⟨fun x hx ↦ (hw_fderiv x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, hW₁_c1.congr fun x hx ↦ (hw_fderiv x hx).fderiv⟩

/-- **Planar `C²` Schauder regularity for the distributional Poisson equation**: if `u` is
continuous on `U : Opens ℂ`, `F` is locally `γ`-Hölder on `U` for some `γ ∈ (0, 1)`, and `Δ u = F`
holds distributionally on `U`, then `u` is `C²` on `U` and solves `Δ u x = F x` classically at
every `x ∈ U`. -/
theorem contDiffOn_two_of_distributional_laplacian_holder (U : TopologicalSpace.Opens ℂ)
    {u F : ℂ → ℝ} {γ : NNReal} (hu : ContinuousOn u U) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF : ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U ∧
      ∃ K : NNReal, HolderOnWith K γ F (Metric.ball x r))
    (hdist : ∀ φ : 𝓓(U, ℝ),
      ∫ x : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) x * u x = ∫ x : ℂ, (φ : ℂ → ℝ) x * F x) :
    ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, Laplacian.laplacian u x = F x := by
  have hF_cont : ContinuousOn F U := fun x hx ↦ by
    obtain ⟨r, hr, _, K, hK⟩ := hF x hx
    exact ((hK.continuousOn hγ0).continuousAt (ball_mem_nhds x hr)).continuousWithinAt
  have hu_c2 : ContDiffOn ℝ 2 u U := fun x₀ hx₀ ↦ by
    obtain ⟨r₀, hr₀_pos, hr₀U, K₀, hK₀⟩ := hF x₀ hx₀
    let r : ℝ := r₀ / 4
    have hr_pos : 0 < r := by positivity
    let s : Set ℂ := closedBall x₀ (3 * r)
    have hs_ball : s ⊆ ball x₀ r₀ := fun z hz ↦
      mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by dsimp [r]; linarith))
    have hsU : s ⊆ U := hs_ball.trans hr₀U
    obtain ⟨M_raw, hM_raw⟩ := (isCompact_closedBall x₀ (3 * r)).exists_bound_of_continuousOn
      (hF_cont.mono hsU)
    let M₀ : ℝ≥0 := Real.toNNReal M_raw
    have hF_norm : ∀ x ∈ s, ‖F x‖ ≤ M₀ := fun x hx ↦
      (hM_raw x hx).trans (Real.le_coe_toNNReal M_raw)
    let b : ContDiffBump x₀ := ⟨2 * r, 3 * r, by positivity, by linarith⟩
    obtain ⟨Cχ, hCχ, hNχ⟩ :=
      (b.contDiff (n := 1)).exists_holderWith_and_norm_le_of_hasCompactSupport
        b.hasCompactSupport hγ1.le
    have hχ0 : ∀ x ∉ s, (b : ℂ → ℝ) x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (by simpa [s, b.tsupport_eq] using h)
    let g : ℂ → ℝ := fun x ↦ b x * F x
    have hgH : HolderWith (Cχ * K₀ + M₀ * Cχ) γ g :=
      hCχ.smul_of_eq_zero (hK₀.mono hs_ball) hNχ hF_norm hχ0
    have hsupp_g : Function.support g ⊆ closedBall x₀ (3 * r) := fun x hx ↦ by
      by_contra hnot; exact hx (by simp [g, hχ0 x hnot])
    have hg_cpt : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 * r)) hsupp_g
    have hball2_sub : ball x₀ (2 * r) ⊆ U :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hsU
    have hg_eq : EqOn g F (ball x₀ (2 * r)) := fun x hx ↦ by
      dsimp only [g]; rw [b.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
    let w : ℂ → ℝ := TauCeti.planarNewtonianKernel ⋆ g
    have hw_c2 : ContDiffOn ℝ 2 w (ball x₀ (2 * r)) :=
      contDiffOn_two_planarNewtonianKernel_convolution_of_holderWith hr_pos hγ0 hγ1 hsupp_g hgH
    have huw_harm : HarmonicOnNhd (u + w) (ball x₀ (2 * r)) :=
      harmonicOnNhd_add_planarNewtonianKernel_convolution U hu hdist hball2_sub
        (hgH.continuous hγ0) hg_cpt hg_eq
    have huw_c2 : ContDiffAt ℝ 2 (u + w) x₀ := (huw_harm x₀ (mem_ball_self (by positivity))).1
    have hw_c2_at : ContDiffAt ℝ 2 w x₀ := hw_c2.contDiffAt (ball_mem_nhds x₀ (by positivity))
    exact ((huw_c2.sub hw_c2_at).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (add_sub_cancel_right (u x) (w x)).symm)).contDiffWithinAt
  exact ⟨hu_c2, laplacian_eq_of_contDiffOn_two_of_distributional U hu_c2 hF_cont hdist⟩

end Papers.arxiv_2305_07264

end
