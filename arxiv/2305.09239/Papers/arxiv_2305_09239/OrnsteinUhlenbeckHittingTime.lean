module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, "Convex Environmental
   Contours for Non-Stationary Processes", arXiv:2305.09239, https://arxiv.org/abs/2305.09239.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.OptimalStopping.BrownianOptionalSampling
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2305_09239.OrnsteinUhlenbeckExample
public import Papers.arxiv_2305_09239.ProcessContours

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.Integral.Integrable
import TauCeti.Probability.Process.HittingTime

/-!
# Standardized Ornstein–Uhlenbeck Mean Hitting-Time Identity (Ricciardi–Sato)

Unconditional formalization of the Ricciardi–Sato mean first-exit time formula stated in Section 6
(`\label{sec:thex}`, `main.tex:886-889`) of Åsmund Hausken Sande, *Convex Environmental Contours
for Non-Stationary Processes* (`arXiv:2305.09239`):

For any continuous filtered pre-Brownian motion $(\mathcal{F}, W, P)$, rate $\theta > 0$, and
pathwise standardized Ornstein–Uhlenbeck process
$X_t = \sqrt{2\theta} \int_0^t e^{-\theta (t - s)}\,dW_s$ starting at $X_0 = 0$:
$$
  \mathbb{E}\bigl[\tau_{[b, \infty)}\bigr]
  = \frac{\sqrt{\pi}}{\theta\sqrt{2}} \int_0^b
      \left(1 + \mathrm{erf}\!\left(\frac{t}{\sqrt{2}}\right)\right) e^{t^2 / 2}\,dt
  = \mathrm{ouMeanHittingTime}\;\theta\;b.
$$

## Proof architecture

1. `isItoProcess_ornsteinUhlenbeckPathwise`: `ornsteinUhlenbeckPathwise γ μ σ x₀ W` solves the
   Brownian Itô SDE $dX_t = -\gamma (X_t - \mu)\,dt + \sigma\,dW_t$ in the sense of `IsItoProcess`.
2. Two-sided exit stopping time $\tau_{a, b} = \tau_{(-\infty, -a]} \wedge \tau_{[b, \infty)}$ for
   $a, b > 0$: applying the stopped $C^2$ Itô formula
   (`IsItoProcess.stoppedProcess_comp_contDiffOn`) on $\mathbb{R}$ to
   $u(x) = \mathrm{ouMeanHittingTime}\;\theta\;b - \mathrm{ouMeanHittingTime}\;\theta\;x$
   (solving $-\theta x u'(x) + \theta u''(x) = -1$) and the scale function
   $s(x) = \int_0^x e^{t^2 / 2}\,dt$ (solving $-\theta x s'(x) + \theta s''(x) = 0$) yields bounded
   stopped diffusions, hence zero-mean Brownian Itô martingales on every deterministic horizon $T$.
3. Taking $T \to \infty$ gives $\tau_{a, b} < \infty$ almost surely,
   $P(\tau_{(-\infty, -a]} < \tau_{[b, \infty)}) = s(b) / (s(a) + s(b))$, and
   $\mathbb{E}[\tau_{a, b}] = g(b) - \frac{s(b)}{s(a) + s(b)} (g(b) - g(-a))$.
4. The Mills-ratio Gaussian tail bound (`gaussianQ_le_half_mul_exp_neg_sq_div_two`) shows
   $-g(-a) = O(a)$ while $s(a) \ge e^{(a - 1)^2 / 2}$, so sending $a \to \infty$ by monotone
   convergence establishes `lintegral_hittingAfter_Ici_ornsteinUhlenbeckPathwise`.
5. Applying `isFilteredPreBrownianReal_neg` and pathwise negation symmetry gives
   `lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise` for every unit direction
   $u \in S^0 = \{\pm 1\}$.

## Source correspondence

* Section 6 (`main.tex:884-889`): `isItoProcess_ornsteinUhlenbeckPathwise`,
  `lintegral_hittingAfter_Ici_ornsteinUhlenbeckPathwise`,
  `lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2305_09239

/-! ### 1. `IsItoProcess` representation of Doob's pathwise Ornstein–Uhlenbeck process -/

section OUAsItoProcess

private lemma nnvolume_Ioc_integral_eq {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  have hpre : NNReal.toReal ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t := by
    ext s
    simp [NNReal.coe_pos, NNReal.coe_le_coe]
  have hmap :
      (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)).map NNReal.toReal =
        volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
    rw [← hpre, ← Measure.restrict_map NNReal.isClosedEmbedding_coe.measurable measurableSet_Ioc,
      TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (by intro x hx; exact hx.1.le)]
  have hint := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) (g := fun x : ℝ ↦ f x.toNNReal)
  simp only [Real.toNNReal_coe] at hint
  rw [hmap] at hint
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hint]

/-- Doob's pathwise Ornstein–Uhlenbeck process `ornsteinUhlenbeckPathwise γ μ σ x₀ W` driven by a
continuous filtered pre-Brownian motion `(ℱ, W, P)` is a continuous Brownian Itô process with
drift `-γ * (X_t - μ)` and constant diffusion `σ`. -/
theorem isItoProcess_ornsteinUhlenbeckPathwise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous (fun t ↦ W t ω))
    (γ μ σ x₀ : ℝ) :
    IsItoProcess ℱ W P (ornsteinUhlenbeckPathwise γ μ σ x₀ W)
      (fun t ω ↦ -γ * (ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω - μ))
      (fun _ _ ↦ σ) := by
  let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℝ := ornsteinUhlenbeckPathwise γ μ σ x₀ W
  let μ_X : ℝ≥0 → Ω → ℝ := fun t ω ↦ -γ * (X t ω - μ)
  have hXc : ∀ ω, Continuous (fun t ↦ X t ω) :=
    fun ω ↦ continuous_ornsteinUhlenbeckPathwise γ μ σ x₀ (hWc ω)
  have hX_adap : StronglyAdapted ℱ X :=
    stronglyAdapted_ornsteinUhlenbeckPathwise γ μ σ x₀ hW.adapted.stronglyAdapted hWc
  have hX_pred : IsStronglyPredictable ℱ X := hX_adap.isStronglyPredictable_of_continuous hXc
  have hμ_adap : StronglyAdapted ℱ μ_X :=
    fun t ↦ stronglyMeasurable_const.mul ((hX_adap t).sub stronglyMeasurable_const)
  have hμc : ∀ ω, Continuous (fun t ↦ μ_X t ω) :=
    fun ω ↦ continuous_const.mul ((hXc ω).sub continuous_const)
  have hμ_pred : IsStronglyPredictable ℱ μ_X := hμ_adap.isStronglyPredictable_of_continuous hμc
  have hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ_X s ω) (Set.Ioc 0 T) nnvolume :=
    Eventually.of_forall fun ω T ↦ (hμc ω).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hσ_loc : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ σ) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  refine ⟨hW, Eventually.of_forall hWc, hX_pred, Eventually.of_forall hXc, hμ_pred, hμ_int,
    hσ_loc, ?_⟩
  have hloc := hW.localItoIntegral_const_indist (Eventually.of_forall hWc) (ξ := fun _ ↦ σ)
    stronglyMeasurable_const
  filter_upwards [hloc] with ω hω t
  have hIto : hW.localItoIntegral (fun _ _ ↦ σ) t ω = σ * (W t ω - W 0 ω) := hω t
  have hDrift : (∫ s in Set.Ioc (0 : ℝ≥0) t, μ_X s ω ∂nnvolume) =
      -γ * ∫ r in (0 : ℝ)..(t : ℝ), (X r.toNNReal ω - μ) := by
    have heq_fn : (fun s : ℝ≥0 ↦ μ_X s ω) = fun s ↦ -γ * (X s ω - μ) := rfl
    rw [heq_fn, integral_const_mul, nnvolume_Ioc_integral_eq t]
  rw [ornsteinUhlenbeckPathwise_zero, hDrift, hIto]
  linarith [ornsteinUhlenbeckPathwise_eq_integral γ μ σ x₀ (hWc ω) t]

end OUAsItoProcess

/-! ### 2. Smoothness, differential equations, and Mills-ratio bounds for `u` and `s` -/

section OUGeneratorODE

private noncomputable def ouScale (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2 / 2)

private lemma ouScale_zero : ouScale 0 = 0 := by
  simp [ouScale]

private lemma ouScale_neg (x : ℝ) : ouScale (-x) = -ouScale x := by
  have heq : (∫ t in (0 : ℝ)..x, Real.exp (t ^ 2 / 2)) =
      ∫ t in (-x)..(0 : ℝ), Real.exp (t ^ 2 / 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      fun t : ℝ ↦ Real.exp (t ^ 2 / 2)
    simpa only [neg_sq, neg_zero] using hcomp
  rw [ouScale, ouScale, heq, intervalIntegral.integral_symm]

private lemma hasDerivAt_ouScale (x : ℝ) : HasDerivAt ouScale (Real.exp (x ^ 2 / 2)) x := by
  have hc : Continuous fun t : ℝ ↦ Real.exp (t ^ 2 / 2) :=
    Real.continuous_exp.comp ((continuous_pow 2).div_const 2)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma deriv_ouScale : deriv ouScale = fun x : ℝ ↦ Real.exp (x ^ 2 / 2) :=
  funext fun x ↦ (hasDerivAt_ouScale x).deriv

private lemma hasDerivAt_deriv_ouScale (x : ℝ) :
    HasDerivAt (deriv ouScale) (x * Real.exp (x ^ 2 / 2)) x := by
  rw [deriv_ouScale]
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
    ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
  refine ((Real.hasDerivAt_exp (x ^ 2 / 2)).comp x hsq).congr_deriv ?_
  ring

private lemma contDiff_two_ouScale : ContDiff ℝ 2 ouScale := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_ouScale x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [deriv_ouScale]
  exact ((contDiff_id.pow 2).div_const 2).exp

private lemma ouScale_generator_eq_zero {θ : ℝ} (_hθ : 0 ≤ θ) (x : ℝ) :
    deriv ouScale x * (-θ * x) +
      (1 / 2) * deriv (deriv ouScale) x * (Real.sqrt (2 * θ)) ^ 2 = 0 := by
  rw [(hasDerivAt_ouScale x).deriv, (hasDerivAt_deriv_ouScale x).deriv,
    Real.sq_sqrt (by positivity)]
  ring

private lemma ouScale_pos {x : ℝ} (hx : 0 < x) : 0 < ouScale x := by
  have hc : Continuous fun t : ℝ ↦ Real.exp (t ^ 2 / 2) :=
    Real.continuous_exp.comp ((continuous_pow 2).div_const 2)
  exact intervalIntegral.intervalIntegral_pos_of_pos (hc.intervalIntegrable 0 x)
    (fun t ↦ Real.exp_pos _) hx

private lemma ouScale_ge_exp {a : ℝ} (ha : 1 ≤ a) :
    Real.exp ((a - 1) ^ 2 / 2) ≤ ouScale a := by
  have hc : Continuous fun t : ℝ ↦ Real.exp (t ^ 2 / 2) :=
    Real.continuous_exp.comp ((continuous_pow 2).div_const 2)
  have ha0 : 0 ≤ a - 1 := by linarith
  have ha1 : a - 1 ≤ a := by linarith
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..(a - 1), Real.exp (t ^ 2 / 2) :=
    intervalIntegral.integral_nonneg ha0 fun t _ ↦ (Real.exp_pos _).le
  have h2 : Real.exp ((a - 1) ^ 2 / 2) ≤ ∫ t in (a - 1)..a, Real.exp (t ^ 2 / 2) := by
    have hconst : (∫ _ in (a - 1)..a, Real.exp ((a - 1) ^ 2 / 2)) =
        Real.exp ((a - 1) ^ 2 / 2) := by
      simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on ha1
      (intervalIntegrable_const (μ := volume) (c := Real.exp ((a - 1) ^ 2 / 2)))
      (hc.intervalIntegrable _ _) fun t ht ↦ Real.exp_le_exp.mpr ?_
    have hsq : (a - 1) ^ 2 ≤ t ^ 2 :=
      pow_le_pow_left₀ ha0 ht.1 2
    linarith
  have hsplit : ouScale a = (∫ t in (0 : ℝ)..(a - 1), Real.exp (t ^ 2 / 2)) +
      ∫ t in (a - 1)..a, Real.exp (t ^ 2 / 2) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (a - 1))
      (hc.intervalIntegrable (a - 1) a)).symm
  linarith

private noncomputable def ouPotential (θ b x : ℝ) : ℝ :=
  ouMeanHittingTime θ b - ouMeanHittingTime θ x

private lemma ouPotential_zero (θ b : ℝ) : ouPotential θ b 0 = ouMeanHittingTime θ b := by
  simp [ouPotential]

private lemma ouPotential_self (θ b : ℝ) : ouPotential θ b b = 0 := by
  simp [ouPotential]

private lemma hasDerivAt_ouPotential (θ b x : ℝ) :
    HasDerivAt (ouPotential θ b)
      (-(Real.sqrt Real.pi / (θ * Real.sqrt 2)) *
        ((1 + TauCeti.Real.erf (x / Real.sqrt 2)) * Real.exp (x ^ 2 / 2))) x := by
  have hc := hasDerivAt_const x (ouMeanHittingTime θ b)
  have hg := hasDerivAt_ouMeanHittingTime θ x
  exact (hc.sub hg).congr_deriv (by ring)

private lemma deriv_ouPotential (θ b : ℝ) :
    deriv (ouPotential θ b) = fun x : ℝ ↦
      -(Real.sqrt Real.pi / (θ * Real.sqrt 2)) *
        ((1 + TauCeti.Real.erf (x / Real.sqrt 2)) * Real.exp (x ^ 2 / 2)) :=
  funext fun x ↦ (hasDerivAt_ouPotential θ b x).deriv

private lemma hasDerivAt_deriv_ouPotential {θ : ℝ} (hθ : 0 < θ) (b x : ℝ) :
    HasDerivAt (deriv (ouPotential θ b)) (-(1 / θ) + x * deriv (ouPotential θ b) x) x := by
  rw [deriv_ouPotential]
  let c : ℝ := -(Real.sqrt Real.pi / (θ * Real.sqrt 2))
  have herf : HasDerivAt (fun y : ℝ ↦ 1 + TauCeti.Real.erf (y / Real.sqrt 2))
      (2 / Real.sqrt Real.pi * Real.exp (-(x / Real.sqrt 2) ^ 2) * (1 / Real.sqrt 2)) x := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt 2) (1 / Real.sqrt 2) x := by
      simpa using (hasDerivAt_id x).div_const (Real.sqrt 2)
    exact ((TauCeti.Real.hasDerivAt_erf (x / Real.sqrt 2)).comp x hdiv).const_add 1
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2 / 2)) (x * Real.exp (x ^ 2 / 2)) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    refine ((Real.hasDerivAt_exp (x ^ 2 / 2)).comp x hsq).congr_deriv ?_
    ring
  have hprod := (herf.mul hexp).const_mul c
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hexp_cancel : Real.exp (-(x / Real.sqrt 2) ^ 2) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    have hz : -(x / Real.sqrt 2) ^ 2 + x ^ 2 / 2 = 0 := by
      rw [div_pow, Real.sq_sqrt two_pos.le]
      ring
    rw [hz, Real.exp_zero]
  refine hprod.congr_deriv ?_
  calc
    c * ((2 / Real.sqrt Real.pi * Real.exp (-(x / Real.sqrt 2) ^ 2) * (1 / Real.sqrt 2)) *
        Real.exp (x ^ 2 / 2) +
        (1 + TauCeti.Real.erf (x / Real.sqrt 2)) * (x * Real.exp (x ^ 2 / 2)))
      = c * (2 / Real.sqrt Real.pi * (1 / Real.sqrt 2)) *
          (Real.exp (-(x / Real.sqrt 2) ^ 2) * Real.exp (x ^ 2 / 2)) +
        x * (c * ((1 + TauCeti.Real.erf (x / Real.sqrt 2)) * Real.exp (x ^ 2 / 2))) := by
          ring
    _ = -(1 / θ) +
          x * (c * ((1 + TauCeti.Real.erf (x / Real.sqrt 2)) * Real.exp (x ^ 2 / 2))) := by
          rw [hexp_cancel, mul_one]
          congr 1
          dsimp only [c]
          field_simp [hθ.ne', hpi, h2]
          rw [Real.sq_sqrt two_pos.le]

private lemma contDiff_two_ouPotential {θ : ℝ} (hθ : 0 < θ) (b : ℝ) :
    ContDiff ℝ 2 (ouPotential θ b) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_ouPotential θ b x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_deriv_ouPotential hθ b x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiff_zero]
  have heq : deriv (deriv (ouPotential θ b)) = fun x ↦
      -(1 / θ) + x * (-(Real.sqrt Real.pi / (θ * Real.sqrt 2)) *
        ((1 + TauCeti.Real.erf (x / Real.sqrt 2)) * Real.exp (x ^ 2 / 2))) := by
    ext x
    rw [(hasDerivAt_deriv_ouPotential hθ b x).deriv, deriv_ouPotential]
  rw [heq]
  have hc : Continuous fun x : ℝ ↦ TauCeti.Real.erf (x / Real.sqrt 2) :=
    TauCeti.Real.continuous_erf.comp (continuous_id.div_const _)
  fun_prop

private lemma ouPotential_generator_eq_neg_one {θ : ℝ} (hθ : 0 < θ) (b x : ℝ) :
    deriv (ouPotential θ b) x * (-θ * x) +
      (1 / 2) * deriv (deriv (ouPotential θ b)) x * (Real.sqrt (2 * θ)) ^ 2 = -1 := by
  rw [(hasDerivAt_deriv_ouPotential hθ b x).deriv, Real.sq_sqrt (by positivity)]
  field_simp [hθ.ne']
  ring

private lemma ouMeanHittingTime_neg_abs_le {θ a : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a) :
    -ouMeanHittingTime θ (-a) ≤ (Real.sqrt Real.pi / (θ * Real.sqrt 2)) * a := by
  rw [ouMeanHittingTime_def, ← mul_neg, ← intervalIntegral.integral_symm]
  have hint_le : ∫ t in (-a)..(0 : ℝ),
      (1 + TauCeti.Real.erf (t / Real.sqrt 2)) * Real.exp (t ^ 2 / 2) ≤ a := by
    have hconst : (∫ _ in (-a)..(0 : ℝ), (1 : ℝ)) = a := by simp
    conv_rhs => rw [← hconst]
    refine intervalIntegral.integral_mono_on (neg_nonpos.mpr ha)
      (((continuous_const.add (TauCeti.Real.continuous_erf.comp
        (continuous_id.div_const _))).mul
        (Real.continuous_exp.comp ((continuous_pow 2).div_const 2))).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun t ht ↦ ?_
    have hnt : 0 ≤ -t := neg_nonneg.mpr ht.2
    have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two hnt
    rw [gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def] at hq
    have herf : 1 + TauCeti.Real.erf (t / Real.sqrt 2) =
        1 - TauCeti.Real.erf (-t / Real.sqrt 2) := by
      rw [neg_div, TauCeti.Real.erf_neg]
      ring
    have hbound : 1 + TauCeti.Real.erf (t / Real.sqrt 2) ≤ Real.exp (-(t ^ 2 / 2)) := by
      rw [herf]
      have hsq : (-t) ^ 2 = t ^ 2 := by ring
      have hneg : -t ^ 2 / 2 = -(t ^ 2 / 2) := by ring
      rw [hsq, hneg] at hq
      linarith
    have hexp_mul := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (t ^ 2 / 2)).le
    have hcancel : Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith [hexp_mul, hcancel]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

end OUGeneratorODE

/-! ### 3. Stopped bounded Itô argument and Ricciardi–Sato proof -/

section StoppedItoProof

private lemma brownianIntegrable_of_stronglyPredictable_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) {M : ℝ} (hbdd : ∀ t ω, |H t ω| ≤ M) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH, fun T ↦ ?_⟩
  let μT : Measure ℝ≥0 :=
    Measure.comap ((↑) : ℝ≥0 → ℝ) (volume.restrict (Set.Ioc 0 (T : ℝ)))
  have _ : IsFiniteMeasure μT := ⟨by
    dsimp only [μT]
    rw [NNReal.comap_volume_restrict_Ioc_univ]
    exact ENNReal.coe_lt_top⟩
  exact MemLp.of_bound (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable M
    (Eventually.of_forall fun ⟨t, ω⟩ ↦ by simpa [Real.norm_eq_abs] using hbdd t ω)

private lemma mem_Icc_of_le_min_hittingAfter {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {ω : Ω} (h0 : X 0 ω = 0)
    (hXc : Continuous (fun t ↦ X t ω)) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤
      min (MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω)
        (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω)) :
    X t ω ∈ Set.Icc (-a) b := by
  let τneg := MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω
  let τpos := MeasureTheory.hittingAfter X (Set.Ici b) 0 ω
  rcases lt_or_eq_of_le ht with hlt | heq
  · have h1 :=
      MeasureTheory.notMem_of_lt_hittingAfter (lt_of_lt_of_le hlt (min_le_left _ _)) bot_le
    have h2 :=
      MeasureTheory.notMem_of_lt_hittingAfter (lt_of_lt_of_le hlt (min_le_right _ _)) bot_le
    simp only [Set.mem_Iic, Set.mem_Ici, not_le] at h1 h2
    exact ⟨h1.le, h2.le⟩
  · rcases eq_or_ne t 0 with rfl | ht_ne
    · rw [h0]; exact ⟨by linarith, by linarith⟩
    · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht_ne
      let s : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) * t
      have hs_lt : ∀ n : ℕ, s n < t := fun n ↦ by
        have hfrac : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 :=
          div_lt_one (by positivity) |>.mpr (lt_add_one _)
        simpa [s] using mul_lt_mul_of_pos_right hfrac ht_pos
      have hs_mem : ∀ n : ℕ, X (s n) ω ∈ Set.Icc (-a) b := fun n ↦ by
        have hlt_min : ((s n : ℝ≥0) : WithTop ℝ≥0) < min τneg τpos :=
          heq ▸ WithTop.coe_lt_coe.mpr (hs_lt n)
        have h1 := MeasureTheory.notMem_of_lt_hittingAfter
          (lt_of_lt_of_le hlt_min (min_le_left _ _)) bot_le
        have h2 := MeasureTheory.notMem_of_lt_hittingAfter
          (lt_of_lt_of_le hlt_min (min_le_right _ _)) bot_le
        simp only [Set.mem_Iic, Set.mem_Ici, not_le] at h1 h2
        exact ⟨h1.le, h2.le⟩
      have hs_lim : Tendsto s atTop (𝓝 t) := by
        rw [← NNReal.tendsto_coe]
        have hfrac : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
          tendsto_natCast_div_add_atTop 1
        have hmul := hfrac.mul_const (t : ℝ)
        rw [one_mul] at hmul
        refine hmul.congr fun n ↦ ?_
        simp [s]
      exact isClosed_Icc.mem_of_tendsto ((hXc.tendsto t).comp hs_lim) (Eventually.of_forall hs_mem)

private lemma exit_cases_of_min_hittingAfter_ne_top {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {ω : Ω} (h0 : X 0 ω = 0)
    (hXc : Continuous (fun t ↦ X t ω))
    (hfin : min (MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω)
      (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω) ≠ ⊤) :
    (MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω <
        MeasureTheory.hittingAfter X (Set.Ici b) 0 ω ∧
      min (MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω)
        (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω) =
          MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω ∧
      X (min (MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω)
        (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω)).untopA ω = -a) ∨
    (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω <
        MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω ∧
      min (MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω)
        (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω) =
          MeasureTheory.hittingAfter X (Set.Ici b) 0 ω ∧
      X (min (MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω)
        (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω)).untopA ω = b) := by
  let τneg := MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω
  let τpos := MeasureTheory.hittingAfter X (Set.Ici b) 0 ω
  let τ := min τneg τpos
  have hle_self : ((τ.untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ := by
    cases hτ : τ with
    | top => exact absurd hτ hfin
    | coe u => exact (show (τ.untopA : ℝ≥0) = u by rw [hτ]; rfl) ▸ le_rfl
  have hIcc := mem_Icc_of_le_min_hittingAfter ha hb h0 hXc hle_self
  rcases lt_trichotomy τneg τpos with hlt | heq | hgt
  · left
    have hτ_eq : τ = τneg := min_eq_left hlt.le
    have hneg_ne : τneg ≠ ⊤ := hτ_eq ▸ (hfin : τ ≠ ⊤)
    obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Iic.exists_hittingAfter_eq hXc hneg_ne
    have huntop : τ.untopA = u := by
      dsimp only [τ, τneg] at hτ_eq ⊢
      rw [hτ_eq, hu_eq]
      rfl
    rw [huntop] at hIcc ⊢
    exact ⟨hlt, hτ_eq, le_antisymm hu_mem hIcc.1⟩
  · exfalso
    have hneg_ne : τneg ≠ ⊤ := by rwa [← min_eq_left heq.le]
    obtain ⟨u, hu_eq, _, hu_neg⟩ := isClosed_Iic.exists_hittingAfter_eq hXc hneg_ne
    obtain ⟨v, hv_eq, _, hv_pos⟩ := isClosed_Ici.exists_hittingAfter_eq hXc (heq ▸ hneg_ne)
    have huv : u = v := WithTop.coe_injective (hu_eq.symm.trans (heq.trans hv_eq))
    rw [← huv] at hv_pos
    linarith [show X u ω ≤ -a from hu_neg, show b ≤ X u ω from hv_pos]
  · right
    have hτ_eq : τ = τpos := min_eq_right hgt.le
    have hpos_ne : τpos ≠ ⊤ := hτ_eq ▸ (hfin : τ ≠ ⊤)
    obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Ici.exists_hittingAfter_eq hXc hpos_ne
    have huntop : τ.untopA = u := by
      dsimp only [τ, τpos] at hτ_eq ⊢
      rw [hτ_eq, hu_eq]
      rfl
    rw [huntop] at hIcc ⊢
    exact ⟨hgt, hτ_eq, le_antisymm hIcc.2 hu_mem⟩

private def toENNReal : WithTop ℝ≥0 → ℝ≥0∞ :=
  WithTop.recTopCoe (⊤ : ℝ≥0∞) ((↑) : ℝ≥0 → ℝ≥0∞)

private lemma toENNReal_top : toENNReal ⊤ = ⊤ := rfl

private lemma toENNReal_coe (r : ℝ≥0) : toENNReal (r : WithTop ℝ≥0) = (r : ℝ≥0∞) := rfl

private lemma measurable_toENNReal : Measurable toENNReal := by
  refine measurable_of_Ioi fun a ↦ ?_
  rcases eq_top_or_lt_top a with rfl | ha
  · rw [Set.Ioi_top, Set.preimage_empty]; exact MeasurableSet.empty
  · lift a to ℝ≥0 using ha.ne with r
    have hpre : toENNReal ⁻¹' Set.Ioi (r : ℝ≥0∞) = Set.Ioi (r : WithTop ℝ≥0) := by
      ext x
      rcases eq_or_ne x ⊤ with rfl | hx
      · change (r : ℝ≥0∞) < ⊤ ↔ (r : WithTop ℝ≥0) < ⊤
        exact iff_of_true ENNReal.coe_lt_top (WithTop.coe_lt_top r)
      · lift x to ℝ≥0 using hx with b
        change (r : ℝ≥0∞) < (b : ℝ≥0∞) ↔ (r : WithTop ℝ≥0) < (b : WithTop ℝ≥0)
        rw [ENNReal.coe_lt_coe, WithTop.coe_lt_coe]
    rw [hpre]
    exact measurableSet_Ioi

private lemma toENNReal_eq_self (x : WithTop ℝ≥0) : toENNReal x = (x : ℝ≥0∞) := by
  cases x <;> rfl

private lemma toENNReal_le_iff {x y : WithTop ℝ≥0} : toENNReal x ≤ toENNReal y ↔ x ≤ y := by
  rcases eq_or_ne x ⊤ with rfl | hx <;> rcases eq_or_ne y ⊤ with rfl | hy
  · simp [toENNReal_top]
  · lift y to ℝ≥0 using hy with b
    change (⊤ : ℝ≥0∞) ≤ (b : ℝ≥0∞) ↔ (⊤ : WithTop ℝ≥0) ≤ (b : WithTop ℝ≥0)
    exact iff_of_false (not_le.mpr ENNReal.coe_lt_top) (not_le.mpr (WithTop.coe_lt_top b))
  · lift x to ℝ≥0 using hx with a
    change (a : ℝ≥0∞) ≤ ⊤ ↔ (a : WithTop ℝ≥0) ≤ ⊤
    exact iff_of_true le_top le_top
  · lift x to ℝ≥0 using hx with a
    lift y to ℝ≥0 using hy with b
    change (a : ℝ≥0∞) ≤ (b : ℝ≥0∞) ↔ (a : WithTop ℝ≥0) ≤ (b : WithTop ℝ≥0)
    rw [ENNReal.coe_le_coe, WithTop.coe_le_coe]

private lemma toENNReal_lt_iff {x y : WithTop ℝ≥0} : toENNReal x < toENNReal y ↔ x < y := by
  rcases eq_or_ne x ⊤ with rfl | hx <;> rcases eq_or_ne y ⊤ with rfl | hy
  · simp [toENNReal_top]
  · lift y to ℝ≥0 using hy with b
    change (⊤ : ℝ≥0∞) < (b : ℝ≥0∞) ↔ (⊤ : WithTop ℝ≥0) < (b : WithTop ℝ≥0)
    exact iff_of_false not_top_lt not_top_lt
  · lift x to ℝ≥0 using hx with a
    change (a : ℝ≥0∞) < ⊤ ↔ (a : WithTop ℝ≥0) < ⊤
    exact iff_of_true ENNReal.coe_lt_top (WithTop.coe_lt_top a)
  · lift x to ℝ≥0 using hx with a
    lift y to ℝ≥0 using hy with b
    change (a : ℝ≥0∞) < (b : ℝ≥0∞) ↔ (a : WithTop ℝ≥0) < (b : WithTop ℝ≥0)
    rw [ENNReal.coe_lt_coe, WithTop.coe_lt_coe]

private lemma toENNReal_min (x y : WithTop ℝ≥0) :
    min (toENNReal x) (toENNReal y) = toENNReal (min x y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (toENNReal_le_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (toENNReal_le_iff.mpr h)]

private lemma setIntegral_Ioc_ite_le_neg_one (τ : WithTop ℝ≥0) (T : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) T, (if (s : WithTop ℝ≥0) ≤ τ then (-1 : ℝ) else 0) ∂nnvolume =
      -(min (T : ℝ≥0∞) (toENNReal τ)).toReal := by
  let r : ℝ≥0 := min T (τ.untopD T)
  have hind : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T,
      (if (s : WithTop ℝ≥0) ≤ τ then (-1 : ℝ) else 0) =
        (Set.Ioc (0 : ℝ≥0) r).indicator (fun _ ↦ (-1 : ℝ)) s := fun s hs ↦ by
    cases τ with
    | top =>
      have hr : r = T := min_eq_left le_rfl
      have hle : (s : WithTop ℝ≥0) ≤ ⊤ := le_top
      rw [hr, Set.indicator_of_mem hs]
      simp only [hle, ite_true]
    | coe u =>
      have hr : r = min T u := rfl
      by_cases hsu : s ≤ u
      · have hsr : s ∈ Set.Ioc 0 r := ⟨hs.1, hr ▸ le_min hs.2 hsu⟩
        have hle : (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) := by exact_mod_cast hsu
        rw [Set.indicator_of_mem hsr]
        simp only [hle, ite_true]
      · have hsr : s ∉ Set.Ioc 0 r := fun h ↦ hsu (h.2.trans (hr ▸ min_le_right _ _))
        have hnot : ¬ (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) := fun h ↦ hsu (by exact_mod_cast h)
        rw [Set.indicator_of_notMem hsr]
        simp only [hnot, ite_false]
  rw [setIntegral_congr_fun measurableSet_Ioc hind, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (min_le_left _ _)),
    setIntegral_const, measureReal_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
    smul_eq_mul, mul_neg, mul_one]
  congr 1
  cases τ with
  | top =>
    have hr : min T (WithTop.untopD T (⊤ : WithTop ℝ≥0)) = T := min_eq_left le_rfl
    rw [hr, toENNReal_top, min_eq_left le_top, ENNReal.coe_toReal]
  | coe u =>
    have hr : min T (WithTop.untopD T (u : WithTop ℝ≥0)) = min T u := rfl
    rw [hr, toENNReal_coe, ← ENNReal.coe_min, ENNReal.coe_toReal]

private lemma ou_two_sided_exit_identity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous (fun t ↦ W t ω))
    {θ a b : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hb : 0 < b) :
    let X := ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W
    let τ := fun ω ↦ min (MeasureTheory.hittingAfter X (Set.Iic (-a)) 0 ω)
      (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω)
    (∀ᵐ ω ∂P, τ ω < ⊤) ∧
      (∫⁻ ω, toENNReal (τ ω) ∂P) =
        ENNReal.ofReal (ouMeanHittingTime θ b -
          (ouScale b / (ouScale a + ouScale b)) *
            (ouMeanHittingTime θ b - ouMeanHittingTime θ (-a))) := by
  let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro X τ
  let τneg := MeasureTheory.hittingAfter X (Set.Iic (-a)) 0
  let τpos := MeasureTheory.hittingAfter X (Set.Ici b) 0
  let τ_enn : Ω → ℝ≥0∞ := fun ω ↦ toENNReal (τ ω)
  have hXc : ∀ ω, Continuous (fun t ↦ X t ω) :=
    fun ω ↦ continuous_ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (hWc ω)
  have hX0 : ∀ ω, X 0 ω = 0 := fun ω ↦ ornsteinUhlenbeckPathwise_zero θ 0 (Real.sqrt (2 * θ)) 0 W ω
  have hX_ito := isItoProcess_ornsteinUhlenbeckPathwise hW hWc θ 0 (Real.sqrt (2 * θ)) 0
  have hX_adap : Adapted ℱ X := hX_ito.stronglyAdapted_X.adapted
  have hτneg_st : IsStoppingTime ℱ τneg := hX_adap.isStoppingTime_hittingAfter_of_isClosed hXc
    isClosed_Iic 0
  have hτpos_st : IsStoppingTime ℱ τpos := hX_adap.isStoppingTime_hittingAfter_of_isClosed hXc
    isClosed_Ici 0
  have hτ_st : IsStoppingTime ℱ τ := hτneg_st.min hτpos_st
  have hτ_meas : Measurable τ := hτ_st.measurable'
  have hτ_enn_meas : Measurable τ_enn := measurable_toENNReal.comp hτ_meas
  have hτneg_meas : Measurable τneg := hτneg_st.measurable'
  have hτpos_meas : Measurable τpos := hτpos_st.measurable'
  have hX_stop_mem (t : ℝ≥0) (ω : Ω) : MeasureTheory.stoppedProcess X τ t ω ∈ Set.Icc (-a) b := by
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [MeasureTheory.stoppedProcess_eq_of_le hle]
      exact mem_Icc_of_le_min_hittingAfter ha hb (hX0 ω) (hXc ω) hle
    · cases hτω : τ ω with
      | top => exact absurd (hτω ▸ le_top) hle
      | coe u =>
        have hge : τ ω ≤ (t : WithTop ℝ≥0) := (lt_of_not_ge hle).le
        rw [MeasureTheory.stoppedProcess_eq_of_ge hge,
          show (τ ω).untopA = u by rw [hτω]; rfl]
        exact mem_Icc_of_le_min_hittingAfter ha hb (hX0 ω) (hXc ω) (hτω ▸ le_rfl)
  -- Apply stopped C^2 Itô to F₁ = ouPotential θ b
  let F₁ : ℝ → ℝ := ouPotential θ b
  have hF₁_c2 : ContDiff ℝ 2 F₁ := contDiff_two_ouPotential hθ b
  have hF₁_stop := hX_ito.stoppedProcess_comp_contDiffOn hτ_st isOpen_univ hF₁_c2.contDiffOn
    hF₁_c2.continuous.measurable (Eventually.of_forall fun _ _ _ ↦ trivial)
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_Icc (a := -a) (b := b)).exists_bound_of_continuousOn
      (hF₁_c2.continuous_deriv (by norm_num)).continuousOn
  have hdiff₁_bi : BrownianIntegrable ℱ P
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then deriv F₁ (X t ω) * Real.sqrt (2 * θ) else 0) :=
    brownianIntegrable_of_stronglyPredictable_bdd (M := max C₁ 0 * Real.sqrt (2 * θ))
      hF₁_stop.locallyBrownianIntegrable_diff.isStronglyPredictable fun t ω ↦ by
        by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
        · simp only [hle, ite_true, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hx := hC₁ (X t ω) (mem_Icc_of_le_min_hittingAfter ha hb (hX0 ω) (hXc ω) hle)
          rw [Real.norm_eq_abs] at hx
          exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (Real.sqrt_nonneg _)
        · simp only [hle, ite_false, abs_zero]
          exact mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  have hF₁_eq (T : ℝ≥0) :
      ∫ ω, MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ T ω ∂P =
        ouMeanHittingTime θ b - ∫ ω, (min (T : ℝ≥0∞) (τ_enn ω)).toReal ∂P := by
    have hloc₁ := hW.localItoIntegral_eq_itoIntegral_indist (Eventually.of_forall hWc) hdiff₁_bi
    have hae : (fun ω ↦ MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ T ω) =ᵐ[P]
        fun ω ↦ ouMeanHittingTime θ b - (min (T : ℝ≥0∞) (τ_enn ω)).toReal +
          hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
            deriv F₁ (X t ω) * Real.sqrt (2 * θ) else 0) T ω := by
      filter_upwards [hF₁_stop.eq_indist, hloc₁] with ω hω hI
      have h0 := hω T
      change MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ T ω =
        MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ 0 ω +
          (∫ s in Set.Ioc (0 : ℝ≥0) T, (if (s : WithTop ℝ≥0) ≤ τ ω then
            deriv F₁ (X s ω) * (-θ * (X s ω - 0)) +
              (1 / 2) * deriv (deriv F₁) (X s ω) * (Real.sqrt (2 * θ)) ^ 2 else 0) ∂nnvolume) +
          hW.localItoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
            deriv F₁ (X t ω) * Real.sqrt (2 * θ) else 0) T ω at h0
      have hdrift : (∫ s in Set.Ioc (0 : ℝ≥0) T, (if (s : WithTop ℝ≥0) ≤ τ ω then
            deriv F₁ (X s ω) * (-θ * (X s ω - 0)) +
              (1 / 2) * deriv (deriv F₁) (X s ω) * (Real.sqrt (2 * θ)) ^ 2 else 0) ∂nnvolume) =
          -(min (T : ℝ≥0∞) (τ_enn ω)).toReal := by
        have hrew : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
              deriv F₁ (X s ω) * (-θ * (X s ω - 0)) +
                (1 / 2) * deriv (deriv F₁) (X s ω) * (Real.sqrt (2 * θ)) ^ 2 else 0) =
            fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ ω then (-1 : ℝ) else 0 := by
          ext s
          split_ifs
          · rw [sub_zero]
            exact ouPotential_generator_eq_neg_one hθ b (X s ω)
          · rfl
        rw [hrew, setIntegral_Ioc_ite_le_neg_one]
      have hinit : MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ 0 ω =
          ouMeanHittingTime θ b := by
        rw [MeasureTheory.stoppedProcess_eq_of_le bot_le, hX0 ω]
        exact ouPotential_zero θ b
      rw [hinit, hdrift, hI T] at h0
      linarith
    have hY_int :
        Integrable (fun ω ↦ MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ T ω) P := by
      have hY_sm : StronglyMeasurable
          (fun ω ↦ MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ T ω) :=
        (hF₁_stop.stronglyAdapted_X T).mono (ℱ.le T)
      obtain ⟨B₁, hB₁⟩ :=
        (isCompact_Icc (a := -a) (b := b)).exists_bound_of_continuousOn
          hF₁_c2.continuous.continuousOn
      refine Integrable.of_bound hY_sm.aestronglyMeasurable B₁ (Eventually.of_forall fun ω ↦ ?_)
      have hsp : MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ T ω =
          F₁ (MeasureTheory.stoppedProcess X τ T ω) := rfl
      rw [hsp]
      exact hB₁ _ (hX_stop_mem T ω)
    have hmin_int : Integrable (fun ω ↦ (min (T : ℝ≥0∞) (τ_enn ω)).toReal) P := by
      have hm_meas : Measurable (fun ω ↦ (min (T : ℝ≥0∞) (τ_enn ω)).toReal) :=
        (measurable_const.min hτ_enn_meas).ennreal_toReal
      refine Integrable.of_bound hm_meas.aestronglyMeasurable (T : ℝ)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_left _ _)
    have hconst_sub :
        Integrable (fun ω ↦ ouMeanHittingTime θ b - (min (T : ℝ≥0∞) (τ_enn ω)).toReal) P :=
      (integrable_const _).sub hmin_int
    have hito_int : Integrable (hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F₁ (X t ω) * Real.sqrt (2 * θ) else 0) T) P :=
      (hW.memLp_itoIntegral (Eventually.of_forall hWc) hdiff₁_bi T).integrable one_le_two
    have hito_zero : ∫ ω, hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F₁ (X t ω) * Real.sqrt (2 * θ) else 0) T ω ∂P = 0 :=
      hW.integral_itoIntegral_eq_zero (Eventually.of_forall hWc) hdiff₁_bi T
    rw [integral_congr_ae hae, integral_add hconst_sub hito_int,
      integral_sub (integrable_const (ouMeanHittingTime θ b)) hmin_int, integral_const,
      probReal_univ, one_smul, hito_zero, add_zero]
  -- Step A: prove τ < ⊤ a.s.
  have hY₁_nonneg (T : ℝ≥0) (ω : Ω) :
      0 ≤ MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ T ω := by
    have hsp : MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ T ω =
        F₁ (MeasureTheory.stoppedProcess X τ T ω) := rfl
    rw [hsp]
    have hle_b := (hX_stop_mem T ω).2
    have hmono := (strictMono_ouMeanHittingTime hθ).monotone hle_b
    change 0 ≤ ouMeanHittingTime θ b - ouMeanHittingTime θ (MeasureTheory.stoppedProcess X τ T ω)
    linarith
  have hmin_le_gb (T : ℝ≥0) :
      ∫ ω, (min (T : ℝ≥0∞) (τ_enn ω)).toReal ∂P ≤ ouMeanHittingTime θ b := by
    have h1 := hF₁_eq T
    have h2 : 0 ≤ ∫ ω, MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ T ω ∂P :=
      integral_nonneg (hY₁_nonneg T)
    linarith
  have htop_null : P {ω | τ ω = ⊤} = 0 := by
    have hmeas_top : MeasurableSet {ω | τ ω = ⊤} :=
      measurableSet_eq_fun hτ_meas measurable_const
    have hbound (n : ℕ) : (n : ℝ) * P.real {ω | τ ω = ⊤} ≤ ouMeanHittingTime θ b := by
      have hmin_int : Integrable (fun ω ↦ (min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω)).toReal) P := by
        refine Integrable.of_bound
          ((measurable_const.min hτ_enn_meas).ennreal_toReal).aestronglyMeasurable (n : ℝ)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_left _ _)).trans_eq (by simp)
      have hset_eq : (n : ℝ) * P.real {ω | τ ω = ⊤} =
          ∫ ω in {ω | τ ω = ⊤}, (min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω)).toReal ∂P := by
        have hcongr : Set.EqOn
            (fun ω ↦ (min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω)).toReal)
            (fun _ ↦ (n : ℝ)) {ω | τ ω = ⊤} := fun ω hω ↦ by
          dsimp only
          have htop_enn : τ_enn ω = ⊤ := by dsimp only [τ_enn]; rw [hω, toENNReal_top]
          rw [htop_enn, min_eq_left le_top, ENNReal.coe_toReal]
          simp
        rw [setIntegral_congr_fun hmeas_top hcongr, setIntegral_const, smul_eq_mul, mul_comm]
      have hset_le : ∫ ω in {ω | τ ω = ⊤}, (min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω)).toReal ∂P ≤
          ∫ ω, (min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω)).toReal ∂P :=
        setIntegral_le_integral hmin_int (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      exact hset_eq.symm ▸ hset_le.trans (hmin_le_gb (n : ℝ≥0))
    have hp_zero : P.real {ω | τ ω = ⊤} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      by_contra hpos
      push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (ouMeanHittingTime θ b / P.real {ω | τ ω = ⊤})
      have hn' := (div_lt_iff₀ hpos).mp hn
      linarith [hbound n]
    rwa [measureReal_eq_zero_iff (measure_ne_top P _)] at hp_zero
  have hae_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := by
    rw [ae_iff]
    convert htop_null using 2
    ext ω
    simp [lt_top_iff_ne_top]
  refine ⟨hae_fin, ?_⟩
  -- Step B: Apply stopped C^2 Itô to F₂ = ouScale
  let F₂ : ℝ → ℝ := ouScale
  have hF₂_c2 : ContDiff ℝ 2 F₂ := contDiff_two_ouScale
  have hF₂_stop := hX_ito.stoppedProcess_comp_contDiffOn hτ_st isOpen_univ hF₂_c2.contDiffOn
    hF₂_c2.continuous.measurable (Eventually.of_forall fun _ _ _ ↦ trivial)
  obtain ⟨C₂, hC₂⟩ :=
    (isCompact_Icc (a := -a) (b := b)).exists_bound_of_continuousOn
      (hF₂_c2.continuous_deriv (by norm_num)).continuousOn
  have hdiff₂_bi : BrownianIntegrable ℱ P
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then deriv F₂ (X t ω) * Real.sqrt (2 * θ) else 0) :=
    brownianIntegrable_of_stronglyPredictable_bdd (M := max C₂ 0 * Real.sqrt (2 * θ))
      hF₂_stop.locallyBrownianIntegrable_diff.isStronglyPredictable fun t ω ↦ by
        by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
        · simp only [hle, ite_true, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hx := hC₂ (X t ω) (mem_Icc_of_le_min_hittingAfter ha hb (hX0 ω) (hXc ω) hle)
          rw [Real.norm_eq_abs] at hx
          exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (Real.sqrt_nonneg _)
        · simp only [hle, ite_false, abs_zero]
          exact mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  have hF₂_eq (T : ℝ≥0) :
      ∫ ω, MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ T ω ∂P = 0 := by
    have hloc₂ := hW.localItoIntegral_eq_itoIntegral_indist (Eventually.of_forall hWc) hdiff₂_bi
    have hae : (fun ω ↦ MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ T ω) =ᵐ[P]
        hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          deriv F₂ (X t ω) * Real.sqrt (2 * θ) else 0) T := by
      filter_upwards [hF₂_stop.eq_indist, hloc₂] with ω hω hI
      have h0 := hω T
      change MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ T ω =
        MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ 0 ω +
          (∫ s in Set.Ioc (0 : ℝ≥0) T, (if (s : WithTop ℝ≥0) ≤ τ ω then
            deriv F₂ (X s ω) * (-θ * (X s ω - 0)) +
              (1 / 2) * deriv (deriv F₂) (X s ω) * (Real.sqrt (2 * θ)) ^ 2 else 0) ∂nnvolume) +
          hW.localItoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
            deriv F₂ (X t ω) * Real.sqrt (2 * θ) else 0) T ω at h0
      have hdrift : (∫ s in Set.Ioc (0 : ℝ≥0) T, (if (s : WithTop ℝ≥0) ≤ τ ω then
            deriv F₂ (X s ω) * (-θ * (X s ω - 0)) +
              (1 / 2) * deriv (deriv F₂) (X s ω) * (Real.sqrt (2 * θ)) ^ 2 else 0)
            ∂nnvolume) = 0 := by
        have hrew : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
              deriv F₂ (X s ω) * (-θ * (X s ω - 0)) +
                (1 / 2) * deriv (deriv F₂) (X s ω) * (Real.sqrt (2 * θ)) ^ 2 else 0) =
            fun _ : ℝ≥0 ↦ (0 : ℝ) := by
          ext s
          split_ifs
          · rw [sub_zero]
            exact ouScale_generator_eq_zero hθ.le (X s ω)
          · rfl
        rw [hrew, integral_zero]
      have hinit : MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ 0 ω = 0 := by
        rw [MeasureTheory.stoppedProcess_eq_of_le bot_le, hX0 ω]
        exact ouScale_zero
      rw [hinit, hdrift, zero_add, zero_add, hI T] at h0
      exact h0
    rw [integral_congr_ae hae]
    exact hW.integral_itoIntegral_eq_zero (Eventually.of_forall hWc) hdiff₂_bi T
  -- Limit as n → ∞ of stopped processes F₁ and F₂
  let A_neg : Set Ω := {ω | τneg ω < τpos ω}
  let A_pos : Set Ω := {ω | τpos ω < τneg ω}
  have hAneg_meas : MeasurableSet A_neg := measurableSet_lt hτneg_meas hτpos_meas
  have hApos_meas : MeasurableSet A_pos := measurableSet_lt hτpos_meas hτneg_meas
  have hlim_F₁_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ (n : ℝ≥0) ω)
        atTop (𝓝 (A_neg.indicator (fun _ ↦ F₁ (-a)) ω)) := by
    filter_upwards [hae_fin] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_gt (τ ω).untopA
    have hult : ∀ᶠ n : ℕ in atTop,
        MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ (n : ℝ≥0) ω =
          A_neg.indicator (fun _ ↦ F₁ (-a)) ω := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hle_n : τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
        cases hτω : τ ω with
        | top => exact absurd hτω hω.ne
        | coe u =>
          have hu_eq : (τ ω).untopA = u := by rw [hτω]; rfl
          have hN' : u < (N : ℝ≥0) := hu_eq ▸ hN
          exact WithTop.coe_le_coe.mpr (hN'.le.trans (Nat.cast_le.mpr hn))
      rw [MeasureTheory.stoppedProcess_eq_of_ge hle_n]
      rcases exit_cases_of_min_hittingAfter_ne_top ha hb (hX0 ω) (hXc ω) hω.ne with
        ⟨hlt, _, hval⟩ | ⟨hgt, _, hval⟩
      · have hmem : ω ∈ A_neg := hlt
        rw [Set.indicator_of_mem hmem, hval]
      · have hnot : ω ∉ A_neg := not_lt.mpr hgt.le
        rw [Set.indicator_of_notMem hnot, hval]
        exact ouPotential_self θ b
    exact tendsto_const_nhds.congr' (hult.mono fun _ h ↦ h.symm)
  have hlim_F₂_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ (n : ℝ≥0) ω)
        atTop (𝓝 (A_neg.indicator (fun _ ↦ F₂ (-a)) ω + A_pos.indicator (fun _ ↦ F₂ b) ω)) := by
    filter_upwards [hae_fin] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_gt (τ ω).untopA
    have hult : ∀ᶠ n : ℕ in atTop,
        MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ (n : ℝ≥0) ω =
          A_neg.indicator (fun _ ↦ F₂ (-a)) ω + A_pos.indicator (fun _ ↦ F₂ b) ω := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hle_n : τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
        cases hτω : τ ω with
        | top => exact absurd hτω hω.ne
        | coe u =>
          have hu_eq : (τ ω).untopA = u := by rw [hτω]; rfl
          have hN' : u < (N : ℝ≥0) := hu_eq ▸ hN
          exact WithTop.coe_le_coe.mpr (hN'.le.trans (Nat.cast_le.mpr hn))
      rw [MeasureTheory.stoppedProcess_eq_of_ge hle_n]
      rcases exit_cases_of_min_hittingAfter_ne_top ha hb (hX0 ω) (hXc ω) hω.ne with
        ⟨hlt, _, hval⟩ | ⟨hgt, _, hval⟩
      · rw [Set.indicator_of_mem hlt, Set.indicator_of_notMem (not_lt.mpr hlt.le), add_zero, hval]
      · rw [Set.indicator_of_notMem (not_lt.mpr hgt.le), Set.indicator_of_mem hgt, zero_add, hval]
    exact tendsto_const_nhds.congr' (hult.mono fun _ h ↦ h.symm)
  obtain ⟨B₁, hB₁⟩ :=
    (isCompact_Icc (a := -a) (b := b)).exists_bound_of_continuousOn hF₁_c2.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ :=
    (isCompact_Icc (a := -a) (b := b)).exists_bound_of_continuousOn hF₂_c2.continuous.continuousOn
  have hm₁ (n : ℕ) : AEStronglyMeasurable
      (fun ω ↦ MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ (n : ℝ≥0) ω) P :=
    ((hF₁_stop.stronglyAdapted_X (n : ℝ≥0)).mono (ℱ.le (n : ℝ≥0))).aestronglyMeasurable
  have hm₂ (n : ℕ) : AEStronglyMeasurable
      (fun ω ↦ MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ (n : ℝ≥0) ω) P :=
    ((hF₂_stop.stronglyAdapted_X (n : ℝ≥0)).mono (ℱ.le (n : ℝ≥0))).aestronglyMeasurable
  have hY₁_lim : Tendsto
      (fun n : ℕ ↦ ∫ ω, MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ (n : ℝ≥0) ω ∂P)
      atTop (𝓝 (P.real A_neg * F₁ (-a))) := by
    have hlim_int := tendsto_integral_of_dominated_convergence (fun _ ↦ max B₁ 0) hm₁
      (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ by
        have hsp : MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ (n : ℝ≥0) ω =
            F₁ (MeasureTheory.stoppedProcess X τ (n : ℝ≥0) ω) := rfl
        rw [hsp]
        exact (hB₁ _ (hX_stop_mem _ ω)).trans (le_max_left _ _))
      hlim_F₁_ae
    have heval : ∫ ω, A_neg.indicator (fun _ ↦ F₁ (-a)) ω ∂P = P.real A_neg * F₁ (-a) := by
      rw [integral_indicator hAneg_meas, setIntegral_const, smul_eq_mul]
    rwa [heval] at hlim_int
  have hY₂_lim : Tendsto
      (fun n : ℕ ↦ ∫ ω, MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ (n : ℝ≥0) ω ∂P)
      atTop (𝓝 (P.real A_neg * F₂ (-a) + P.real A_pos * F₂ b)) := by
    have hlim_int := tendsto_integral_of_dominated_convergence (fun _ ↦ max B₂ 0) hm₂
      (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ by
        have hsp : MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ (n : ℝ≥0) ω =
            F₂ (MeasureTheory.stoppedProcess X τ (n : ℝ≥0) ω) := rfl
        rw [hsp]
        exact (hB₂ _ (hX_stop_mem _ ω)).trans (le_max_left _ _))
      hlim_F₂_ae
    have hI_neg : Integrable (A_neg.indicator fun _ : Ω ↦ F₂ (-a)) P :=
      (integrable_const _).indicator hAneg_meas
    have hI_pos : Integrable (A_pos.indicator fun _ : Ω ↦ F₂ b) P :=
      (integrable_const _).indicator hApos_meas
    have heval :
        ∫ ω, (A_neg.indicator (fun _ ↦ F₂ (-a)) ω + A_pos.indicator (fun _ ↦ F₂ b) ω) ∂P =
          P.real A_neg * F₂ (-a) + P.real A_pos * F₂ b := by
      rw [integral_add hI_neg hI_pos, integral_indicator hAneg_meas, integral_indicator hApos_meas,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    rwa [heval] at hlim_int
  have hF₂_zero_all : (fun n : ℕ ↦
      ∫ ω, MeasureTheory.stoppedProcess (fun t ω ↦ F₂ (X t ω)) τ (n : ℝ≥0) ω ∂P) = fun _ ↦ 0 :=
    funext fun n ↦ hF₂_eq (n : ℝ≥0)
  rw [hF₂_zero_all] at hY₂_lim
  have hsum_zero : P.real A_neg * F₂ (-a) + P.real A_pos * F₂ b = 0 :=
    tendsto_nhds_unique hY₂_lim tendsto_const_nhds
  have hsum_prob : P.real A_neg + P.real A_pos = 1 := by
    have hunion : A_neg ∪ A_pos =ᵐ[P] Set.univ := by
      rw [ae_eq_univ]
      have hsub : (A_neg ∪ A_pos)ᶜ ⊆ {ω | τ ω = ⊤} := by
        intro ω hω
        rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
        by_contra hne
        rcases exit_cases_of_min_hittingAfter_ne_top ha hb (hX0 ω) (hXc ω) hne with
          ⟨hlt, _⟩ | ⟨hgt, _⟩
        · exact hω.1 hlt
        · exact hω.2 hgt
      exact measure_mono_null hsub htop_null
    have hdisj : Disjoint A_neg A_pos := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact lt_asymm (show τneg ω < τpos ω from h1) (show τpos ω < τneg ω from h2)
    rw [← measureReal_union hdisj hApos_meas, measureReal_congr hunion, probReal_univ]
  have hp_neg_eq : P.real A_neg = ouScale b / (ouScale a + ouScale b) := by
    have hF₂_neg : F₂ (-a) = -ouScale a := ouScale_neg a
    have hsa : 0 < ouScale a := ouScale_pos ha
    have hsb : 0 < ouScale b := ouScale_pos hb
    have hden : ouScale a + ouScale b ≠ 0 := by linarith
    rw [hF₂_neg] at hsum_zero
    have heq1 : P.real A_neg * (ouScale a + ouScale b) = ouScale b := by
      change P.real A_neg * -ouScale a + P.real A_pos * ouScale b = 0 at hsum_zero
      nlinarith [hsum_zero, hsum_prob]
    exact (eq_div_iff hden).mpr heq1
  have hmin_lim :
      Tendsto (fun n : ℕ ↦ ∫ ω, (min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω)).toReal ∂P)
        atTop (𝓝 (ouMeanHittingTime θ b -
          (ouScale b / (ouScale a + ouScale b)) *
            (ouMeanHittingTime θ b - ouMeanHittingTime θ (-a)))) := by
    have hrew : (fun n : ℕ ↦ ∫ ω, (min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω)).toReal ∂P) =
        fun n : ℕ ↦ ouMeanHittingTime θ b -
          ∫ ω, MeasureTheory.stoppedProcess (fun t ω ↦ F₁ (X t ω)) τ (n : ℝ≥0) ω ∂P := by
      ext n
      linarith [hF₁_eq (n : ℝ≥0)]
    rw [hrew, ← hp_neg_eq]
    exact (tendsto_const_nhds (x := ouMeanHittingTime θ b)).sub hY₁_lim
  have hlin_lim : Tendsto (fun n : ℕ ↦ ∫⁻ ω, min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω) ∂P)
      atTop (𝓝 (∫⁻ ω, τ_enn ω ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (measurable_const.min hτ_enn_meas).aemeasurable) ?_ ?_
    · exact Eventually.of_forall fun ω m n hmn ↦
        min_le_min (ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hmn)) le_rfl
    · refine Eventually.of_forall fun ω ↦ ?_
      cases hτω : τ ω with
      | top =>
        have h1 : τ_enn ω = ⊤ := by dsimp only [τ_enn]; rw [hτω, toENNReal_top]
        simp_rw [h1, min_eq_left le_top]
        exact ENNReal.tendsto_nat_nhds_top
      | coe u =>
        have h1 : τ_enn ω = (u : ℝ≥0∞) := by dsimp only [τ_enn]; rw [hτω, toENNReal_coe]
        simp_rw [h1]
        obtain ⟨N, hN⟩ := exists_nat_ge u
        have hult : ∀ᶠ n : ℕ in atTop, min ((n : ℝ≥0) : ℝ≥0∞) (u : ℝ≥0∞) = u := by
          refine eventually_atTop.mpr ⟨N, fun n hn ↦ min_eq_right ?_⟩
          exact ENNReal.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn))
        exact tendsto_const_nhds.congr' (hult.mono fun _ h ↦ h.symm)
  have hofReal_eq (n : ℕ) :
      ENNReal.ofReal (∫ ω, (min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω)).toReal ∂P) =
        ∫⁻ ω, min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω) ∂P := by
    have hmin_int : Integrable (fun ω ↦ (min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω)).toReal) P := by
      refine Integrable.of_bound
        ((measurable_const.min hτ_enn_meas).ennreal_toReal).aestronglyMeasurable (n : ℝ)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_left _ _)).trans_eq (by simp)
    rw [ofReal_integral_eq_lintegral_ofReal hmin_int
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    refine lintegral_congr fun ω ↦ ?_
    have hne : min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    exact ENNReal.ofReal_toReal hne
  have hlim_enn : Tendsto (fun n : ℕ ↦ ∫⁻ ω, min ((n : ℝ≥0) : ℝ≥0∞) (τ_enn ω) ∂P)
      atTop (𝓝 (ENNReal.ofReal (ouMeanHittingTime θ b -
        (ouScale b / (ouScale a + ouScale b)) *
          (ouMeanHittingTime θ b - ouMeanHittingTime θ (-a))))) := by
    simp_rw [← hofReal_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmin_lim
  exact tendsto_nhds_unique hlin_lim hlim_enn

/-- **Ricciardi–Sato mean hitting-time identity** for Doob's pathwise standardized
Ornstein–Uhlenbeck process (`main.tex:886-889`): for any continuous filtered pre-Brownian motion
`(ℱ, W, P)`, mean-reversion rate `θ > 0`, and barrier level `b : ℝ`, the expected first hitting time
of `[b, ∞)` starting from `X_0 = 0` equals `ENNReal.ofReal (ouMeanHittingTime θ b)`. -/
theorem lintegral_hittingAfter_Ici_ornsteinUhlenbeckPathwise
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous (fun t ↦ W t ω))
    {θ : ℝ} (hθ : 0 < θ) (b : ℝ) :
    (∫⁻ ω, (MeasureTheory.hittingAfter
      (ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W) (Set.Ici b) 0 ω : ℝ≥0∞) ∂P) =
      ENNReal.ofReal (ouMeanHittingTime θ b) := by
  let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W
  have hXc : ∀ ω, Continuous (fun t ↦ X t ω) :=
    fun ω ↦ continuous_ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (hWc ω)
  have hX0 : ∀ ω, X 0 ω = 0 := fun ω ↦ ornsteinUhlenbeckPathwise_zero θ 0 (Real.sqrt (2 * θ)) 0 W ω
  rcases le_or_gt b 0 with hb_le | hb_pos
  · have hhit_zero : ∀ ω, MeasureTheory.hittingAfter X (Set.Ici b) 0 ω = 0 := fun ω ↦ by
      have h0_mem : X 0 ω ∈ Set.Ici b := by rw [hX0 ω]; exact hb_le
      exact le_antisymm (MeasureTheory.hittingAfter_le_of_mem bot_le h0_mem) bot_le
    have hmean_nonpos : ouMeanHittingTime θ b ≤ 0 := by
      simpa [ouMeanHittingTime_zero] using (strictMono_ouMeanHittingTime hθ).monotone hb_le
    have h_zero : ∀ ω, @Eq ℝ≥0∞ (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω) 0 := fun ω ↦ by
      rw [hhit_zero ω]; rfl
    rw [lintegral_congr h_zero]
    change (∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P) = _
    rw [lintegral_zero, ENNReal.ofReal_eq_zero.mpr hmean_nonpos]
  · let a : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let τpos : Ω → ℝ≥0∞ := fun ω ↦ toENNReal (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω)
    let τn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      min (toENNReal (MeasureTheory.hittingAfter X (Set.Iic (-a n)) 0 ω)) (τpos ω)
    have hX_adap : Adapted ℱ X :=
      (isItoProcess_ornsteinUhlenbeckPathwise hW hWc θ 0
        (Real.sqrt (2 * θ)) 0).stronglyAdapted_X.adapted
    have hτpos_meas : Measurable τpos :=
      measurable_toENNReal.comp
        (hX_adap.isStoppingTime_hittingAfter_of_isClosed hXc isClosed_Ici 0).measurable'
    have hτn_meas (n : ℕ) : Measurable (τn n) :=
      (measurable_toENNReal.comp
        (hX_adap.isStoppingTime_hittingAfter_of_isClosed hXc isClosed_Iic 0).measurable').min
        hτpos_meas
    have hτn_mono : ∀ ω, Monotone (fun n : ℕ ↦ τn n ω) := fun ω m n hmn ↦ by
      have hsub : Set.Iic (-a n) ⊆ Set.Iic (-a m) := by
        intro x hx
        simp only [Set.mem_Iic, a] at hx ⊢
        linarith [show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hmn]
      exact min_le_min (toENNReal_le_iff.mpr (MeasureTheory.hittingAfter_anti X 0 hsub ω)) le_rfl
    have hneg_tendsto : ∀ ω (T : ℝ≥0), ∃ N : ℕ, ∀ n ≥ N,
        (T : WithTop ℝ≥0) < MeasureTheory.hittingAfter X (Set.Iic (-a n)) 0 ω := by
      intro ω T
      obtain ⟨m, hm⟩ :=
        (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
          (hXc ω).continuousOn
      obtain ⟨N, hN⟩ := exists_nat_gt m
      refine ⟨N, fun n hn ↦ ?_⟩
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨u, hu, hu_mem⟩ := (isClosed_Iic.hittingAfter_le_iff (hXc ω)).mp hle
      have hbd := hm u hu
      rw [Real.norm_eq_abs] at hbd
      have han : m + 1 ≤ a n := by
        dsimp only [a]
        linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
      simp only [Set.mem_Iic] at hu_mem
      linarith [abs_le.mp hbd]
    have hτn_lim : ∀ ω, Tendsto (fun n : ℕ ↦ τn n ω) atTop (𝓝 (τpos ω)) := by
      intro ω
      rcases eq_top_or_lt_top (τpos ω) with hτp | hτp
      · rw [hτp, ENNReal.tendsto_nhds_top_iff_nnreal]
        intro T
        obtain ⟨N, hN⟩ := hneg_tendsto ω T
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        dsimp only [τn]
        rw [hτp]
        have hN_enn :
            (T : ℝ≥0∞) < toENNReal (MeasureTheory.hittingAfter X (Set.Iic (-a n)) 0 ω) := by
          rw [← toENNReal_coe, toENNReal_lt_iff]
          exact hN n hn
        exact hN_enn.trans_le (le_min le_rfl le_top)
      · lift (τpos ω) to ℝ≥0 using hτp.ne with u hu
        obtain ⟨N, hN⟩ := hneg_tendsto ω u
        have hult : ∀ᶠ n : ℕ in atTop, τn n ω = (u : ℝ≥0∞) := by
          refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
          dsimp only [τn]
          rw [← hu]
          have hN_enn :
              (u : ℝ≥0∞) ≤ toENNReal (MeasureTheory.hittingAfter X (Set.Iic (-a n)) 0 ω) := by
            rw [← toENNReal_coe, toENNReal_le_iff]
            exact (hN n hn).le
          exact min_eq_right hN_enn
        exact tendsto_const_nhds.congr' (hult.mono fun _ h ↦ h.symm)
    have hlint_lim : Tendsto (fun n : ℕ ↦ ∫⁻ ω, τn n ω ∂P) atTop (𝓝 (∫⁻ ω, τpos ω ∂P)) :=
      lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hτn_meas n).aemeasurable)
        (Eventually.of_forall hτn_mono) (Eventually.of_forall hτn_lim)
    have hval_n (n : ℕ) : (∫⁻ ω, τn n ω ∂P) = ENNReal.ofReal (ouMeanHittingTime θ b -
        (ouScale b / (ouScale (a n) + ouScale b)) *
          (ouMeanHittingTime θ b - ouMeanHittingTime θ (-a n))) := by
      have hcongr : (∫⁻ ω, τn n ω ∂P) =
          ∫⁻ ω, toENNReal (min (MeasureTheory.hittingAfter X (Set.Iic (-a n)) 0 ω)
            (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω)) ∂P :=
        lintegral_congr fun ω ↦ toENNReal_min _ _
      rw [hcongr]
      exact (ou_two_sided_exit_identity hW hWc hθ (by positivity : 0 < a n) hb_pos).2
    have herr_lim : Tendsto (fun n : ℕ ↦ (ouScale b / (ouScale (a n) + ouScale b)) *
        (ouMeanHittingTime θ b - ouMeanHittingTime θ (-a n))) atTop (𝓝 0) := by
      let c := Real.sqrt Real.pi / (θ * Real.sqrt 2)
      have hupp_lim : Tendsto (fun n : ℕ ↦
          ouScale b * (ouMeanHittingTime θ b + c * (n + 1 : ℝ)) /
            (1 + (n : ℝ) ^ 2 / 2)) atTop (𝓝 0) := by
        have hnum_split : (fun n : ℕ ↦
            (ouScale b * (ouMeanHittingTime θ b + c * (n + 1 : ℝ))) / (1 + (n : ℝ) ^ 2 / 2)) =
            fun n : ℕ ↦
              (ouScale b * (ouMeanHittingTime θ b + c)) * (1 / (1 + (n : ℝ) ^ 2 / 2)) +
              (ouScale b * c) * ((n : ℝ) / (1 + (n : ℝ) ^ 2 / 2)) := by
          ext n; ring
        rw [hnum_split, show (0 : ℝ) =
            (ouScale b * (ouMeanHittingTime θ b + c)) * 0 + (ouScale b * c) * 0 by ring]
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + (n : ℝ) ^ 2 / 2)) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
            (show Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) by
              simpa [div_eq_mul_inv] using
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]
        have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (1 + (n : ℝ) ^ 2 / 2)) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
            (show Tendsto (fun n : ℕ ↦ (4 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) by
              simpa [div_eq_mul_inv] using
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]
        exact ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2))
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hupp_lim
      · have hsb : 0 < ouScale b := ouScale_pos hb_pos
        have hsa : 0 < ouScale (a n) := ouScale_pos (by positivity)
        have hdiff : 0 ≤ ouMeanHittingTime θ b - ouMeanHittingTime θ (-a n) := by
          have := (strictMono_ouMeanHittingTime hθ).monotone
            (show -a n ≤ b by linarith [show 0 ≤ a n by positivity])
          linarith
        positivity
      · have hsa_ge : 1 + (n : ℝ) ^ 2 / 2 ≤ ouScale (a n) := by
          have hexp := ouScale_ge_exp (show 1 ≤ a n by dsimp [a]; linarith)
          have hadd := Real.add_one_le_exp ((a n - 1) ^ 2 / 2)
          have heq : a n - 1 = (n : ℝ) := by dsimp only [a]; ring
          rw [heq] at hexp hadd
          linarith
        have hsb : 0 < ouScale b := ouScale_pos hb_pos
        have hnum_le : ouMeanHittingTime θ b - ouMeanHittingTime θ (-a n) ≤
            ouMeanHittingTime θ b + c * (n + 1 : ℝ) := by
          have := ouMeanHittingTime_neg_abs_le hθ (show 0 ≤ a n by positivity)
          dsimp only [a, c] at this ⊢
          linarith
        have hden_le : 1 + (n : ℝ) ^ 2 / 2 ≤ ouScale (a n) + ouScale b := by linarith
        have hdiv_le : ouScale b / (ouScale (a n) + ouScale b) ≤
            ouScale b / (1 + (n : ℝ) ^ 2 / 2) :=
          div_le_div_of_nonneg_left hsb.le (by positivity) hden_le
        have hdiff_nn : 0 ≤ ouMeanHittingTime θ b - ouMeanHittingTime θ (-a n) := by
          have := (strictMono_ouMeanHittingTime hθ).monotone
            (show -a n ≤ b by linarith [show 0 ≤ a n by positivity])
          linarith
        calc
          (ouScale b / (ouScale (a n) + ouScale b)) *
              (ouMeanHittingTime θ b - ouMeanHittingTime θ (-a n))
            ≤ (ouScale b / (1 + (n : ℝ) ^ 2 / 2)) *
                (ouMeanHittingTime θ b + c * (n + 1 : ℝ)) :=
              mul_le_mul hdiv_le hnum_le hdiff_nn (by positivity)
          _ = ouScale b * (ouMeanHittingTime θ b + c * (n + 1 : ℝ)) /
                (1 + (n : ℝ) ^ 2 / 2) := by ring
    have hRHS_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (ouMeanHittingTime θ b -
        (ouScale b / (ouScale (a n) + ouScale b)) *
          (ouMeanHittingTime θ b - ouMeanHittingTime θ (-a n))))
        atTop (𝓝 (ENNReal.ofReal (ouMeanHittingTime θ b))) := by
      have hreal : Tendsto (fun n : ℕ ↦ ouMeanHittingTime θ b -
          (ouScale b / (ouScale (a n) + ouScale b)) *
            (ouMeanHittingTime θ b - ouMeanHittingTime θ (-a n)))
          atTop (𝓝 (ouMeanHittingTime θ b)) := by
        simpa using (tendsto_const_nhds (x := ouMeanHittingTime θ b)).sub herr_lim
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    simp_rw [hval_n] at hlint_lim
    have heq_pos : (∫⁻ ω, (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω : ℝ≥0∞) ∂P) =
        ∫⁻ ω, τpos ω ∂P := lintegral_congr fun ω ↦ (toENNReal_eq_self _).symm
    rw [heq_pos]
    exact tendsto_nhds_unique hlint_lim hRHS_lim

private lemma ornsteinUhlenbeckPathwise_neg_local {Ω : Type*} (θ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    ornsteinUhlenbeckPathwise θ 0 σ 0 (-W) = -ornsteinUhlenbeckPathwise θ 0 σ 0 W := by
  ext t ω
  simp only [Pi.neg_apply, ornsteinUhlenbeckPathwise_apply,
    zero_add, sub_zero, mul_zero, add_zero]
  have hint :
      (∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-θ * ((t : ℝ) - s)) * (-W s.toNNReal ω - -W 0 ω)) =
        -(∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-θ * ((t : ℝ) - s)) * (W s.toNNReal ω - W 0 ω)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [hint]
  ring

private lemma hittingAfter_apply_eq_of_mem_iff {Ω α β : Type*} {V : ℝ≥0 → Ω → α}
    {W : ℝ≥0 → Ω → β} {F : Set α} {G : Set β}
    (hmem : ∀ s : ℝ≥0, ∀ ω : Ω, V s ω ∈ F ↔ W s ω ∈ G) (ω : Ω) :
    MeasureTheory.hittingAfter V F 0 ω = MeasureTheory.hittingAfter W G 0 ω := by
  have hlt : ∀ t : ℝ≥0,
      MeasureTheory.hittingAfter V F 0 ω < (t : WithTop ℝ≥0) ↔
        MeasureTheory.hittingAfter W G 0 ω < (t : WithTop ℝ≥0) := fun t ↦ by
    rw [MeasureTheory.hittingAfter_lt_iff, MeasureTheory.hittingAfter_lt_iff]
    simp only [hmem]
  have hle : ∀ (f g : WithTop ℝ≥0),
      (∀ t : ℝ≥0, f < (t : WithTop ℝ≥0) → g < (t : WithTop ℝ≥0)) → g ≤ f := by
    intro f g hfg
    by_contra hnot
    rw [not_le] at hnot
    cases hf : f with
    | top => rw [hf] at hnot; exact not_le.mpr hnot le_top
    | coe t =>
      have hg_lt : g < ((t + 1 : ℝ≥0) : WithTop ℝ≥0) :=
        hfg (t + 1) (hf ▸ WithTop.coe_lt_coe.mpr (lt_add_one t))
      cases hg : g with
      | top => rw [hg] at hg_lt; exact not_top_lt hg_lt
      | coe s =>
        rw [hf, hg, WithTop.coe_lt_coe] at hnot
        have hs := hfg s (hf ▸ WithTop.coe_lt_coe.mpr hnot)
        rw [hg] at hs
        exact lt_irrefl _ hs
  exact le_antisymm (hle _ _ fun t ht ↦ (hlt t).mpr ht) (hle _ _ fun t ht ↦ (hlt t).mp ht)

/-- **Full directional Ricciardi–Sato identity** on `EuclideanSpace ℝ (Fin 1)` (`main.tex:884-889`):
for any continuous filtered pre-Brownian motion `(ℱ, W, P)`, `θ > 0`, unit direction
`u ∈ S^0 ⊂ ℝ^1`, and barrier threshold `b : ℝ`, the embedded pathwise standardized
Ornstein–Uhlenbeck process starting at `0` satisfies
$\mathbb{E}[\tau_{\Pi^+(u, b)}] = \mathrm{ouMeanHittingTime}\;\theta\;b$. -/
theorem lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous (fun t ↦ W t ω))
    {θ : ℝ} (hθ : 0 < θ) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (b : ℝ) :
    (∫⁻ ω, firstHittingTime
      (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W t ω])
      (upperHalfSpace u b) ω ∂P) =
      ENNReal.ofReal (ouMeanHittingTime θ b) := by
  have hu0 : u 0 = 1 ∨ u 0 = -1 := by
    have hnorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have hsq : u 0 ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq u
      rw [hnorm, one_pow, Fin.sum_univ_one] at h
      exact h.symm
    exact sq_eq_one_iff.mp hsq
  let X := ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W
  let V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![X t ω]
  rcases hu0 with hpos | hneg
  · have heq_hit : ∀ ω, firstHittingTime V (upperHalfSpace u b) ω =
        (MeasureTheory.hittingAfter X (Set.Ici b) 0 ω : ℝ≥0∞) := fun ω ↦ by
      rw [firstHittingTime_apply]
      exact_mod_cast hittingAfter_apply_eq_of_mem_iff (fun s ω' ↦ by
        rw [mem_upperHalfSpace, Set.mem_Ici, PiLp.inner_apply, Fin.sum_univ_one]
        simp [V, hpos]) ω
    rw [lintegral_congr heq_hit]
    exact lintegral_hittingAfter_Ici_ornsteinUhlenbeckPathwise hW hWc hθ b
  · have hWneg : IsFilteredPreBrownianReal ℱ (-W) P := isFilteredPreBrownianReal_neg hW
    have hWcneg : ∀ ω, Continuous (fun t ↦ (-W) t ω) := fun ω ↦ (hWc ω).neg
    have hXneg : -X = ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 (-W) :=
      (ornsteinUhlenbeckPathwise_neg_local θ (Real.sqrt (2 * θ)) W).symm
    have heq_hit : ∀ ω, firstHittingTime V (upperHalfSpace u b) ω =
        (MeasureTheory.hittingAfter (-X) (Set.Ici b) 0 ω : ℝ≥0∞) := fun ω ↦ by
      rw [firstHittingTime_apply]
      exact_mod_cast hittingAfter_apply_eq_of_mem_iff (fun s ω' ↦ by
        rw [mem_upperHalfSpace, Set.mem_Ici, PiLp.inner_apply, Fin.sum_univ_one]
        simp [V, hneg]) ω
    rw [lintegral_congr heq_hit]
    simp_rw [hXneg]
    exact lintegral_hittingAfter_Ici_ornsteinUhlenbeckPathwise hWneg hWcneg hθ b

end StoppedItoProof

end Papers.arxiv_2305_09239

end
