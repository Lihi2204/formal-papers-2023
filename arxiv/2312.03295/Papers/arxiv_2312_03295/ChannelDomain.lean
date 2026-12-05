module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2312_03295.ChannelSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2312_03295.EnergyMethod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Boundary Layer Convergence and SL-PINN Residual Analysis on the Channel Domain

Formalizes Section 2 (`Channel_Domain.tex`) of Gie, Hong, Jung, and Lee (`arXiv:2312.03295`)
for `-ε Δu^ε - u^ε_y = f` on `Ω = (0, 1)²` with `1`-periodic boundary conditions in `x` and
zero Dirichlet boundary conditions at `y = 0, 1`, proved under standard Lean axioms.

## Main declarations

* `channelLimitSol`, `channelLimitSol_pde`, `channelLimitSol_top`, `channelLimitSol_periodic`,
  `contDiff_channelLimitSol`: outer limit solution `u⁰(x, y) = ∫_y^1 f(x, s) ds`
  (`\eqref{e:square_limit}`).
* `channelCorrector`, `channelCorrector_ode`, `channelCorrector_bottom`, `channelCorrector_top`,
  `channelCorrector_periodic`: boundary-layer corrector `φ⁰` (`\eqref{e:square_cor}`,
  `\eqref{eq:sq_cor_sol}`).
* `exists_channelH1Per0_of_contDiff`, `channelApprox_mem_channelH1Per0`,
  `channelApprox_residual_bound`, `conver_thm_channel`: membership of `u⁰ + φ⁰` in
  `H¹_{per,0}((0, 1)²)`, uniform `O(ε)` residual bound, and Theorem `\ref{conver_thm_channel}`.
* `SatisfiesChannelCompat`, `channelModifiedCorrector`, `channelSLPINN`,
  `channelSLPINN_residual_eq`: compatibility `\eqref{compat:channel}`, SL-PINN ansatz
  `\eqref{e:app_sol_enriched_con-def}`, and exact residual cancellation `\eqref{e:square_loss}`.
* `channelTestForcing`, `satisfiesChannelCompat_channelTestForcing`,
  `channelTestForcing_converges`: benchmark `f(x, y) = sin(2πx)` (`Channel_Domain.tex:149`),
  verifying `\eqref{compat:channel}` and intended-domain non-vacuity of `conver_thm_channel`.

## Source correspondence

Corresponds to `\eqref{e:square_limit}`--`\eqref{eq:sq_cor_sol}`, `\eqref{compat:channel}`,
Theorem `\ref{conver_thm_channel}`, `\eqref{e:app_sol_enriched_con-def}`, `\eqref{e:square_loss}`,
and Figure `\ref{fig1}` in `Channel_Domain.tex`.

-/

public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal Topology Gradient InnerProductSpace

/-! ### Slice Derivative, Continuity & Integration Helpers -/

private noncomputable def projX : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
private noncomputable def projY' : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

private lemma hasDerivAt_partialX_val {u : E2 → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun t ↦ u (mkE2 t y)) (partialX u (mkE2 x y)) x := by
  simpa [partialX_apply, mkE2_apply_zero, mkE2_apply_one] using
    (hasDerivAt_sliceX (hu (mkE2 x y))).differentiableAt.hasDerivAt

private lemma hasDerivAt_partialY_val {u : E2 → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun t ↦ u (mkE2 x t)) (partialY u (mkE2 x y)) y := by
  simpa [partialY_apply, mkE2_apply_zero, mkE2_apply_one] using
    (hasDerivAt_sliceY (hu (mkE2 x y))).differentiableAt.hasDerivAt

private lemma hasDerivAt_partialX_two {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (x y : ℝ) :
    HasDerivAt (fun t ↦ partialX u (mkE2 t y)) (iteratedPartialXY u 2 0 (mkE2 x y)) x := by
  simpa [mkE2_apply_zero, mkE2_apply_one, iteratedPartialXY_two_zero_eq_fderiv hu] using
    hasDerivAt_partialX_sliceX hu (mkE2 x y)

private lemma hasDerivAt_partialY_two {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (x y : ℝ) :
    HasDerivAt (fun t ↦ partialY u (mkE2 x t)) (iteratedPartialXY u 0 2 (mkE2 x y)) y := by
  simpa [mkE2_apply_zero, mkE2_apply_one, iteratedPartialXY_zero_two_eq_fderiv hu] using
    hasDerivAt_partialY_sliceY hu (mkE2 x y)

private lemma continuous_grad_of_contDiff {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) : Continuous (∇ u) :=
  (InnerProductSpace.toDual ℝ E2).symm.continuous.comp (hu.continuous_fderiv (by norm_num))

private lemma continuous_partialX_of_contDiff {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (partialX u) := by
  rw [show partialX u = fun p ↦ (∇ u p) 0 from
    funext fun p ↦ partialX_eq_gradient_zero (hu.differentiable (by norm_num) p)]
  exact projX.continuous.comp (continuous_grad_of_contDiff hu)

private lemma continuous_partialY_of_contDiff {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (partialY u) := by
  rw [show partialY u = fun p ↦ (∇ u p) 1 from
    funext fun p ↦ partialY_eq_gradient_one' (hu.differentiable (by norm_num) p)]
  exact projY'.continuous.comp (continuous_grad_of_contDiff hu)

private lemma continuous_fderiv2_apply {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (e : E2) :
    Continuous (fun p ↦ fderiv ℝ (fderiv ℝ u) p e e) :=
  (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
    ((ContinuousLinearMap.apply ℝ (E2 →L[ℝ] ℝ) e).continuous.comp
      ((hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)))

private lemma continuous_iteratedPartialXY_two_zero {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (iteratedPartialXY u 2 0) := by
  rw [show iteratedPartialXY u 2 0 = _ from funext (iteratedPartialXY_two_zero_eq_fderiv hu)]
  exact continuous_fderiv2_apply hu _

private lemma continuous_iteratedPartialXY_zero_two {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (iteratedPartialXY u 0 2) := by
  rw [show iteratedPartialXY u 0 2 = _ from funext (iteratedPartialXY_zero_two_eq_fderiv hu)]
  exact continuous_fderiv2_apply hu _

private lemma continuous_convectionDiffOp {ε : ℝ} {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (convectionDiffOp ε u) := by
  have hlap : Continuous (Δ u) := by
    rw [show Δ u = fun p ↦ iteratedPartialXY u 2 0 p + iteratedPartialXY u 0 2 p from
      funext (laplacian_eq_add_iteratedPartialXY hu)]
    exact (continuous_iteratedPartialXY_two_zero hu).add (continuous_iteratedPartialXY_zero_two hu)
  exact (continuous_const.mul hlap).sub (continuous_partialY_of_contDiff hu)

private lemma partialX_periodic {u : E2 → ℝ}
    (hper : ∀ x y : ℝ, u (mkE2 (x + 1) y) = u (mkE2 x y)) (x y : ℝ) :
    partialX u (mkE2 (x + 1) y) = partialX u (mkE2 x y) := by
  simp only [partialX_apply, mkE2_apply_zero, mkE2_apply_one]
  have h := deriv_comp_add_const (f := fun t ↦ u (mkE2 t y)) (1 : ℝ) x
  rw [show (fun t ↦ u (mkE2 (t + 1) y)) = fun t ↦ u (mkE2 t y) from funext fun t ↦ hper t y] at h
  exact h.symm

private lemma mkE2_mem_closedBall_two {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    mkE2 x y ∈ Metric.closedBall (0 : E2) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [mkE2_norm_sq x y, norm_nonneg (mkE2 x y), hx.1, hx.2, hy.1, hy.2]

private lemma integrableOn_channelOmega_of_continuous {g : E2 → ℝ} (hg : Continuous g) :
    IntegrableOn g (channelOmega : Set E2) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
    channelOmega_subset_closedBall

private lemma memLp_channelOmega_of_continuous {g : E2 → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (channelOmega : Set E2)) := by
  have : IsFiniteMeasure (volume.restrict (channelOmega : Set E2)) :=
    ⟨by simp [volume_channelOmega]⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem channelOmega.isOpen.measurableSet] with p hp
  exact hC p (channelOmega_subset_closedBall hp)

private lemma eLpNorm_toReal_le_of_bound_channel {g : E2 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg : AEStronglyMeasurable g (volume.restrict (channelOmega : Set E2)))
    (hbdd : ∀ᵐ p ∂volume.restrict (channelOmega : Set E2), ‖g p‖ ≤ R) :
    (eLpNorm g 2 (volume.restrict (channelOmega : Set E2))).toReal ≤ R := by
  have hle := eLpNorm_le_of_ae_bound (p := 2) hg hbdd
  simp only [Measure.restrict_apply_univ, volume_channelOmega, ENNReal.one_rpow, one_mul] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by rw [ENNReal.toReal_ofReal hR])

private lemma ibp_unit {u v u' v' : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu' : Continuous u') (hv' : Continuous v') (hdu : ∀ t, HasDerivAt u (u' t) t)
    (hdv : ∀ t, HasDerivAt v (v' t) t) (hbd : u 1 * v 1 = u 0 * v 0) :
    ∫ t in (0 : ℝ)..1, u t * v' t = -∫ t in (0 : ℝ)..1, u' t * v t := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    hu.continuousOn hv.continuousOn (fun t _ ↦ hdu t) (fun t _ ↦ hdv t)
    (hu'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _), hbd, sub_self, zero_sub]

/-! ### Smooth `y`-Cutoff & Membership in `H¹_{per,0}((0, 1)²)` -/

private noncomputable def channelCutoffY (δ y : ℝ) : ℝ :=
  Real.smoothTransition ((y - δ) / δ) * Real.smoothTransition (((1 - δ) - y) / δ)

private lemma contDiff_channelCutoffY (δ : ℝ) : ContDiff ℝ 2 (channelCutoffY δ) :=
  ((Real.smoothTransition.contDiff (n := 2)).comp
    ((contDiff_id.sub contDiff_const).div_const δ)).mul
    ((Real.smoothTransition.contDiff (n := 2)).comp
      ((contDiff_const.sub contDiff_id).div_const δ))

private lemma hasDerivAt_channelCutoffY (δ y : ℝ) :
    HasDerivAt (channelCutoffY δ)
      (deriv Real.smoothTransition ((y - δ) / δ) * (1 / δ) *
          Real.smoothTransition (((1 - δ) - y) / δ) +
        Real.smoothTransition ((y - δ) / δ) *
          (deriv Real.smoothTransition (((1 - δ) - y) / δ) * (-1 / δ))) y := by
  have h1 := ((hasDerivAt_id' y).sub_const δ).div_const δ
  have h2 : HasDerivAt (fun t ↦ ((1 - δ) - t) / δ) (-1 / δ) y := by
    simpa using ((hasDerivAt_const y (1 - δ)).sub (hasDerivAt_id' y)).div_const δ
  have h := h1.smoothTransition.mul h2.smoothTransition; rw [Pi.mul_def] at h; exact h

private lemma abs_deriv_channelCutoffY_le {δ L : ℝ} (hδ : 0 < δ)
    (hL : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ L) (y : ℝ) :
    |deriv (channelCutoffY δ) y| ≤ 2 * L / δ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hd : 0 < 1 / δ := one_div_pos.mpr hδ
  rw [(hasDerivAt_channelCutoffY δ y).deriv]
  have hb : ∀ a b, |deriv Real.smoothTransition a * (1 / δ) * Real.smoothTransition b| ≤ L / δ :=
    fun a b ↦ by
      rw [abs_mul, abs_mul, abs_of_pos hd]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hL a) hd.le)
        (Real.smoothTransition.abs_le_one b) (abs_nonneg _) (mul_nonneg hL0 hd.le)).trans_eq
        (by ring)
  have h2 : |Real.smoothTransition ((y - δ) / δ) *
      (deriv Real.smoothTransition (((1 - δ) - y) / δ) * (-1 / δ))| ≤ L / δ := by
    rw [show |Real.smoothTransition ((y - δ) / δ) *
        (deriv Real.smoothTransition (((1 - δ) - y) / δ) * (-1 / δ))| =
        |deriv Real.smoothTransition (((1 - δ) - y) / δ) * (1 / δ) *
          Real.smoothTransition ((y - δ) / δ)| by simp only [abs_mul, neg_div, abs_neg]; ring]
    exact hb _ _
  exact (abs_add_le _ _).trans ((add_le_add (hb _ _) h2).trans_eq (by ring))

/-- Any `C²` `1`-periodic-in-`x` function on `ℝ²` vanishing at `y = 0` and `y = 1` defines an
element of the periodic-Dirichlet Sobolev space `H¹_{per,0}((0, 1)²)`. -/
theorem exists_channelH1Per0_of_contDiff {U : E2 → ℝ} (hU : ContDiff ℝ 2 U)
    (hU_per : ∀ x y : ℝ, U (mkE2 (x + 1) y) = U (mkE2 x y))
    (hU_bdry : ∀ x : ℝ, U (mkE2 x 0) = 0 ∧ U (mkE2 x 1) = 0) :
    ∃ U_w : channelH1Per0,
      TauCeti.W1p.value (U_w : TauCeti.W1p volume channelOmega 2)
        =ᵐ[volume.restrict (channelOmega : Set E2)] U ∧
      TauCeti.W1p.gradient (U_w : TauCeti.W1p volume channelOmega 2)
        =ᵐ[volume.restrict (channelOmega : Set E2)] ∇ U := by
  obtain ⟨U_h1, hU_val, hU_grad⟩ := exists_w1p_of_contDiff hU
  refine ⟨⟨U_h1, ?_⟩, hU_val, hU_grad⟩
  change U_h1 ∈ (channelH1Per0Submodule : Set (TauCeti.W1p volume channelOmega 2))
  rw [← isClosed_channelH1Per0Submodule.closure_eq, Metric.mem_closure_iff]
  intro η hη
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
    (hU.continuous.norm.add (continuous_grad_of_contDiff hU).norm).continuousOn
  let M : ℝ := max 0 M0; have hM0' : 0 ≤ M := le_max_left _ _
  have hUgradM : ∀ p ∈ Metric.closedBall (0 : E2) 2, |U p| + ‖∇ U p‖ ≤ M := fun p hp ↦ by
    have h := hM0 p hp; simp only [Pi.add_apply, Real.norm_eq_abs] at h
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))] at h
    exact h.trans (le_max_right _ _)
  let C : ℝ := max 1 (M ^ 2 + (M + 6 * L * M) ^ 2)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min (1 / 12) (η ^ 2 / (12 * C))
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos (sq_pos_of_pos hη) (by positivity))
  have hδ12 : δ ≤ 1 / 12 := min_le_left _ _
  have hδC : 6 * C * δ < η ^ 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * C)).mp
      (min_le_right (1 / 12 : ℝ) (η ^ 2 / (12 * C)))
    nlinarith [sq_pos_of_pos hη]
  let φ : E2 → ℝ := fun p ↦ channelCutoffY δ (p 1) * U p
  have hφ_cd : ContDiff ℝ 2 φ := ((contDiff_channelCutoffY δ).comp projY'.contDiff).mul hU
  have hφ_test : IsChannelPeriodicTest φ := (isChannelPeriodicTest_iff φ).mpr
    ⟨hφ_cd, fun x y ↦ by simp only [φ, mkE2_apply_one, hU_per x y], ⟨δ, hδpos, fun p hp ↦ by
      rcases hp with h | h
      · simp [φ, channelCutoffY, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith : p 1 - δ ≤ 0) hδpos.le)]
      · simp [φ, channelCutoffY, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith : (1 - δ) - p 1 ≤ 0) hδpos.le)]⟩⟩
  refine ⟨ofChannelPeriodicTest φ hφ_test, ofChannelPeriodicTest_mem_channelH1Per0 hφ_test, ?_⟩
  let G : E2 → ℝ := fun p ↦ (U p - φ p) ^ 2 + ‖∇ U p - ∇ φ p‖ ^ 2
  have hG_cont : Continuous G := ((hU.continuous.sub hφ_cd.continuous).pow 2).add
    (((continuous_grad_of_contDiff hU).sub (continuous_grad_of_contDiff hφ_cd)).norm.pow 2)
  have hdiff_sq : dist U_h1 (ofChannelPeriodicTest φ hφ_test) ^ 2 =
      ∫ p in (channelOmega : Set E2), G p := by
    let D := U_h1 - ofChannelPeriodicTest φ hφ_test
    have hgsub : ∀ᵐ p ∂volume.restrict (channelOmega : Set E2),
        TauCeti.W1p.gradient D p = TauCeti.W1p.gradient U_h1 p -
          TauCeti.W1p.gradient (ofChannelPeriodicTest φ hφ_test) p := by
      rw [show TauCeti.W1p.gradient D = TauCeti.W1p.gradient U_h1 -
        TauCeti.W1p.gradient (ofChannelPeriodicTest φ hφ_test) by
        simp [D, ← TauCeti.W1p.gradientL_apply]]; exact Lp.coeFn_sub _ _
    rw [dist_eq_norm, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← integral_add (Lp.memLp (TauCeti.W1p.value D)).integrable_sq
        (Lp.memLp (TauCeti.W1p.gradient D)).norm.integrable_sq]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_sub_ae U_h1 (ofChannelPeriodicTest φ hφ_test),
      hgsub, hU_val, hU_grad, value_ofChannelPeriodicTest_ae hφ_test,
      gradient_ofChannelPeriodicTest_ae hφ_test] with p hvs hgs huv hug hφv hφg
    simp only [D, G, hvs, Pi.sub_apply, hgs, huv, hug, hφv, hφg]
  have hgrad_diff : ∀ p : E2, ∇ U p - ∇ φ p = (1 - channelCutoffY δ (p 1)) • ∇ U p -
      (deriv (channelCutoffY δ) (p 1) * U p) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    intro p
    have hfdχ : HasFDerivAt (fun q : E2 ↦ channelCutoffY δ (q 1))
        (deriv (channelCutoffY δ) (p 1) • projY') p := by
      simpa [Function.comp_def, projY'] using ((contDiff_channelCutoffY δ).differentiable
        (by norm_num) (p 1)).hasDerivAt.comp_hasFDerivAt p projY'.hasFDerivAt
    have hfdeq : fderiv ℝ φ p = channelCutoffY δ (p 1) • fderiv ℝ U p +
        U p • (deriv (channelCutoffY δ) (p 1) • projY') :=
      (hfdχ.mul (hU.differentiable (by norm_num) p).hasFDerivAt).fderiv
    have hgradφ : ∇ φ p = channelCutoffY δ (p 1) • ∇ U p +
        (deriv (channelCutoffY δ) (p 1) * U p) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      apply (InnerProductSpace.toDual ℝ E2).injective; ext v
      rw [gradient, LinearIsometryEquiv.apply_symm_apply, hfdeq]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, conj_trivial,
        gradient, LinearIsometryEquiv.apply_symm_apply]
      change channelCutoffY δ (p 1) * fderiv ℝ U p v +
        U p * (deriv (channelCutoffY δ) (p 1) * v 1) = _; ring
    rw [hgradφ]; module
  have hG_strip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      y ≤ 3 * δ ∨ 1 - 3 * δ ≤ y → G (mkE2 x y) ≤ C := by
    intro x hx y hy hstrip
    have hUM : |U (mkE2 x y)| ≤ M :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hUgradM _ (mkE2_mem_closedBall_two hx hy))
    have hgradM : ‖∇ U (mkE2 x y)‖ ≤ M :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hUgradM _ (mkE2_mem_closedBall_two hx hy))
    have h1mc : |1 - channelCutoffY δ y| ≤ 1 := by
      have hc0 : 0 ≤ channelCutoffY δ y :=
        mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
      have hc1 : channelCutoffY δ y ≤ 1 := (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
      rw [abs_of_nonneg (sub_nonneg.mpr hc1)]; linarith
    have hlip : ∀ y₂ ∈ Icc (0 : ℝ) 1,
        |U (mkE2 x y) - U (mkE2 x y₂)| ≤ M * |y - y₂| := fun y₂ hy₂ ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun t ↦ U (mkE2 x t)) (s := Icc (0 : ℝ) 1) (C := M)
        (fun t _ ↦ (hasDerivAt_partialY_val (hU.differentiable (by norm_num)) x t).differentiableAt)
        (fun t ht ↦ by
          rw [(hasDerivAt_partialY_val (hU.differentiable (by norm_num)) x t).deriv,
            Real.norm_eq_abs, partialY_eq_gradient_one' (hU.differentiable (by norm_num) _)]
          have hpi : |(∇ U (mkE2 x t)) 1| ≤ ‖∇ U (mkE2 x t)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ U (mkE2 x t)) (1 : Fin 2)
          exact hpi.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
            (hUgradM _ (mkE2_mem_closedBall_two hx ht)))) (convex_Icc 0 1) hy₂ hy
    have hU_small : |U (mkE2 x y)| ≤ 3 * M * δ := by
      rcases hstrip with hlo | hhi
      · have h := hlip 0 ⟨le_rfl, zero_le_one⟩
        rw [(hU_bdry x).1, sub_zero, sub_zero, abs_of_nonneg hy.1] at h; nlinarith
      · have h := hlip 1 ⟨zero_le_one, le_rfl⟩
        rw [(hU_bdry x).2, sub_zero, abs_of_nonpos (sub_nonpos.mpr hy.2)] at h; nlinarith
    have ha : |U (mkE2 x y) - φ (mkE2 x y)| ≤ M := by
      rw [show U (mkE2 x y) - φ (mkE2 x y) = (1 - channelCutoffY δ y) * U (mkE2 x y) by
        simp only [φ, mkE2_apply_one]; ring, abs_mul]
      exact (mul_le_mul h1mc hUM (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    have hn : ‖∇ U (mkE2 x y) - ∇ φ (mkE2 x y)‖ ≤ M + 6 * L * M := by
      rw [hgrad_diff, mkE2_apply_one]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul h1mc hgradM (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
      · rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_mul]
        exact (mul_le_mul (abs_deriv_channelCutoffY_le hδpos hL y) hU_small
          (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hδpos.ne']; ring)
    have hnn : 0 ≤ M + 6 * L * M := by positivity
    have hsq1 : (U (mkE2 x y) - φ (mkE2 x y)) ^ 2 ≤ M ^ 2 := by
      nlinarith [sq_abs (U (mkE2 x y) - φ (mkE2 x y)), abs_nonneg (U (mkE2 x y) - φ (mkE2 x y))]
    exact (add_le_add hsq1
      (by nlinarith [norm_nonneg (∇ U (mkE2 x y) - ∇ φ (mkE2 x y))])).trans (le_max_right _ _)
  have hinner_le : ∀ x ∈ Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..1, G (mkE2 x y) ≤ 6 * C * δ := by
    intro x hx
    have hGs : Continuous (fun y ↦ G (mkE2 x y)) :=
      hG_cont.comp (continuous_mkE2.comp (continuous_const.prodMk continuous_id))
    have hI1 : ∫ y in (0 : ℝ)..(3 * δ), G (mkE2 x y) ≤ 3 * δ * C :=
      (intervalIntegral.integral_mono_on (by linarith) (hGs.intervalIntegrable _ _)
        intervalIntegrable_const fun y hy ↦
          hG_strip x hx y ⟨hy.1, by linarith [hy.2]⟩ (Or.inl hy.2)).trans_eq
        (by simp [intervalIntegral.integral_const])
    have hI2 : ∫ y in (3 * δ)..(1 - 3 * δ), G (mkE2 x y) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
        rw [uIcc_of_le (by linarith)] at hy
        have h1 : 1 < (y - δ) / δ := (one_lt_div hδpos).2 (by linarith [hy.1])
        have h2 : 1 < ((1 - δ) - y) / δ := (one_lt_div hδpos).2 (by linarith [hy.2])
        have hc : channelCutoffY δ y = 1 := by
          simp only [channelCutoffY, Real.smoothTransition.one_of_one_le h1.le,
            Real.smoothTransition.one_of_one_le h2.le, mul_one]
        have hd : deriv (channelCutoffY δ) y = 0 := by
          rw [(hasDerivAt_channelCutoffY δ y).deriv, Real.smoothTransition.deriv_of_one_lt h1,
            Real.smoothTransition.deriv_of_one_lt h2]; ring
        dsimp only [G]; rw [hgrad_diff]; simp [φ, hc, hd], intervalIntegral.integral_zero]
    have hI3 : ∫ y in (1 - 3 * δ)..1, G (mkE2 x y) ≤ 3 * δ * C :=
      (intervalIntegral.integral_mono_on (by linarith) (hGs.intervalIntegrable _ _)
        intervalIntegrable_const fun y hy ↦
          hG_strip x hx y ⟨by linarith [hy.1], hy.2⟩ (Or.inr hy.1)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hGs.intervalIntegrable (μ := volume) 0 (3 * δ))
      (hGs.intervalIntegrable (μ := volume) (3 * δ) 1),
      intervalIntegral.integral_add_adjacent_intervals
        (hGs.intervalIntegrable (μ := volume) (3 * δ) (1 - 3 * δ))
        (hGs.intervalIntegrable (μ := volume) (1 - 3 * δ) 1)]
  have hint_lt : dist U_h1 (ofChannelPeriodicTest φ hφ_test) ^ 2 < η ^ 2 := by
    rw [hdiff_sq, setIntegral_channelOmega_eq_xy hG_cont]
    exact ((intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_integral_channel hG_cont) intervalIntegrable_const hinner_le).trans_eq
      (by simp [intervalIntegral.integral_const])).trans_lt hδC
  nlinarith [dist_nonneg (x := U_h1) (y := ofChannelPeriodicTest φ hφ_test), hη]

/-! ### Periodic Integration by Parts & Weighted Energy Estimate on `H¹_{per,0}((0, 1)²)` -/

private lemma energyFormH1_convectionDiff_channel_of_contDiff (ε : ℝ) {U : E2 → ℝ}
    (hU : ContDiff ℝ 2 U) (hU_per : ∀ x y : ℝ, U (mkE2 (x + 1) y) = U (mkE2 x y))
    {U_h1 : TauCeti.W1p volume channelOmega 2}
    (hU_grad : TauCeti.W1p.gradient U_h1 =ᵐ[volume.restrict (channelOmega : Set E2)] ∇ U)
    (v : channelH1Per0) :
    TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
        U_h1 (v : TauCeti.W1p volume channelOmega 2) =
      ∫ x in (channelOmega : Set E2),
        convectionDiffOp ε U x * TauCeti.W1p.value (v : TauCeti.W1p volume channelOmega 2) x := by
  have hLU_mem := memLp_channelOmega_of_continuous (continuous_convectionDiffOp (ε := ε) hU)
  have hcont_lhs : Continuous (fun w : TauCeti.W1p volume channelOmega 2 ↦
      TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0 U_h1 w) := by
    rw [show (fun w : TauCeti.W1p volume channelOmega 2 ↦
        TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0 U_h1 w) =
      fun w ↦ TauCeti.PDE.energyFormH1L (memLp_energyIntegrand_convectionDiff channelOmega ε)
        U_h1 w from funext fun w ↦ by simp [TauCeti.PDE.energyFormH1L_apply]]
    exact (TauCeti.PDE.energyFormH1L
      (memLp_energyIntegrand_convectionDiff channelOmega ε) U_h1).continuous
  have hcont_rhs : Continuous (fun w : TauCeti.W1p volume channelOmega 2 ↦
      ∫ x in (channelOmega : Set E2), convectionDiffOp ε U x * TauCeti.W1p.value w x) := by
    let ℓ : TauCeti.W1p volume channelOmega 2 →L[ℝ] ℝ :=
      (innerSL ℝ (hLU_mem.toLp (convectionDiffOp ε U))).comp TauCeti.W1p.valueL
    rw [show (fun w : TauCeti.W1p volume channelOmega 2 ↦ ∫ x in (channelOmega : Set E2),
        convectionDiffOp ε U x * TauCeti.W1p.value w x) = fun w ↦ ℓ w from funext fun w ↦ by
      simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, TauCeti.W1p.valueL_apply]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hLU_mem.coeFn_toLp] with p hp
      rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]]
    exact ℓ.continuous
  refine channelH1Per0Submodule_subset_of_isClosed (isClosed_eq hcont_lhs hcont_rhs)
    (fun φ hφ ↦ ?_) v.2
  obtain ⟨hφ_cd, hφ_per, δ, hδ, h0⟩ := (isChannelPeriodicTest_iff φ).mp hφ
  change TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0 U_h1
      (ofChannelPeriodicTest φ hφ) =
    ∫ x in (channelOmega : Set E2),
      convectionDiffOp ε U x * TauCeti.W1p.value (ofChannelPeriodicTest φ hφ) x
  rw [energyFormH1_convectionDiff_eq_integral]
  have hdiff_ae : ∫ p in (channelOmega : Set E2),
      ⟪TauCeti.W1p.gradient U_h1 p, TauCeti.W1p.gradient (ofChannelPeriodicTest φ hφ) p⟫_ℝ =
      ∫ p in (channelOmega : Set E2), (partialX U p * partialX φ p + partialY U p * partialY φ p) :=
    integral_congr_ae (by
      filter_upwards [hU_grad, gradient_ofChannelPeriodicTest_ae hφ] with p h1 h2
      rw [h1, h2, inner_gradient_eq_partials (hU.differentiable (by norm_num) p)
        (hφ_cd.differentiable (by norm_num) p)])
  have hdrift_ae : ∫ p in (channelOmega : Set E2),
      (TauCeti.W1p.gradient U_h1 p) 1 * TauCeti.W1p.value (ofChannelPeriodicTest φ hφ) p =
      ∫ p in (channelOmega : Set E2), partialY U p * φ p :=
    integral_congr_ae (by
      filter_upwards [hU_grad, value_ofChannelPeriodicTest_ae hφ] with p h1 h2
      rw [h1, h2, partialY_eq_gradient_one' (hU.differentiable (by norm_num) p)])
  have hrhs_ae : ∫ p in (channelOmega : Set E2),
      convectionDiffOp ε U p * TauCeti.W1p.value (ofChannelPeriodicTest φ hφ) p =
      ∫ p in (channelOmega : Set E2), convectionDiffOp ε U p * φ p :=
    integral_congr_ae (by filter_upwards [value_ofChannelPeriodicTest_ae hφ] with p hp; rw [hp])
  have hx_c : Continuous (fun p ↦ partialX U p * partialX φ p) :=
    (continuous_partialX_of_contDiff hU).mul (continuous_partialX_of_contDiff hφ_cd)
  have hy_c : Continuous (fun p ↦ partialY U p * partialY φ p) :=
    (continuous_partialY_of_contDiff hU).mul (continuous_partialY_of_contDiff hφ_cd)
  have hxx_c : Continuous (fun p ↦ iteratedPartialXY U 2 0 p * φ p) :=
    (continuous_iteratedPartialXY_two_zero hU).mul hφ_cd.continuous
  have hyy_c : Continuous (fun p ↦ iteratedPartialXY U 0 2 p * φ p) :=
    (continuous_iteratedPartialXY_zero_two hU).mul hφ_cd.continuous
  have hibp_x : ∫ p in (channelOmega : Set E2), partialX U p * partialX φ p =
      -∫ p in (channelOmega : Set E2), iteratedPartialXY U 2 0 p * φ p := by
    rw [setIntegral_channelOmega_eq_yx hx_c, setIntegral_channelOmega_eq_yx hxx_c,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hm : Continuous (fun x ↦ mkE2 x y) :=
      continuous_mkE2.comp (continuous_id.prodMk continuous_const)
    exact ibp_unit ((continuous_partialX_of_contDiff hU).comp hm) (hφ_cd.continuous.comp hm)
      ((continuous_iteratedPartialXY_two_zero hU).comp hm)
      ((continuous_partialX_of_contDiff hφ_cd).comp hm)
      (fun x ↦ hasDerivAt_partialX_two hU x y)
      (fun x ↦ hasDerivAt_partialX_val (hφ_cd.differentiable (by norm_num)) x y)
      (by rw [show partialX U (mkE2 1 y) = partialX U (mkE2 0 y) by
        simpa using partialX_periodic hU_per 0 y,
        show φ (mkE2 1 y) = φ (mkE2 0 y) by simpa using hφ_per 0 y])
  have hibp_y : ∫ p in (channelOmega : Set E2), partialY U p * partialY φ p =
      -∫ p in (channelOmega : Set E2), iteratedPartialXY U 0 2 p * φ p := by
    rw [setIntegral_channelOmega_eq_xy hy_c, setIntegral_channelOmega_eq_xy hyy_c,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hm : Continuous (fun y ↦ mkE2 x y) :=
      continuous_mkE2.comp (continuous_const.prodMk continuous_id)
    exact ibp_unit ((continuous_partialY_of_contDiff hU).comp hm) (hφ_cd.continuous.comp hm)
      ((continuous_iteratedPartialXY_zero_two hU).comp hm)
      ((continuous_partialY_of_contDiff hφ_cd).comp hm)
      (fun y ↦ hasDerivAt_partialY_two hU x y)
      (fun y ↦ hasDerivAt_partialY_val (hφ_cd.differentiable (by norm_num)) x y)
      (by rw [h0 (mkE2 x 0) (Or.inl (by simp [mkE2_apply_one, hδ.le])),
        h0 (mkE2 x 1) (Or.inr (by simp [mkE2_apply_one]; linarith)), mul_zero, mul_zero])
  rw [hdiff_ae, hdrift_ae, hrhs_ae, integral_add (integrableOn_channelOmega_of_continuous hx_c)
      (integrableOn_channelOmega_of_continuous hy_c), hibp_x, hibp_y, ← neg_add,
    ← integral_add (integrableOn_channelOmega_of_continuous hxx_c)
      (integrableOn_channelOmega_of_continuous hyy_c), mul_neg, ← neg_mul, ← integral_const_mul,
    ← integral_sub (integrableOn_channelOmega_of_continuous
      (g := fun p ↦ -ε * (iteratedPartialXY U 2 0 p * φ p + iteratedPartialXY U 0 2 p * φ p))
      (continuous_const.mul (hxx_c.add hyy_c)))
      (integrableOn_channelOmega_of_continuous (g := fun p ↦ partialY U p * φ p)
        ((continuous_partialY_of_contDiff hU).mul hφ_cd.continuous))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [convectionDiffOp_apply, laplacian_eq_add_iteratedPartialXY hU p]; ring

private lemma channel_energy_estimate {ε R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    {f : E2 → ℝ} {f_Lp : Lp ℝ 2 (volume.restrict (channelOmega : Set E2))}
    (hf_ae : (f_Lp : E2 → ℝ) =ᵐ[volume.restrict (channelOmega : Set E2)] f)
    {u_eps : channelH1Per0} (hu_eps : IsWeakChannelSolution ε f_Lp u_eps)
    {U : E2 → ℝ} (hU : ContDiff ℝ 2 U)
    (hU_per : ∀ x y : ℝ, U (mkE2 (x + 1) y) = U (mkE2 x y))
    (hU_bdry : ∀ x : ℝ, U (mkE2 x 0) = 0 ∧ U (mkE2 x 1) = 0)
    (hres : ∀ p ∈ (channelOmega : Set E2), |f p - convectionDiffOp ε U p| ≤ R) :
    ∃ U_w : channelH1Per0,
      TauCeti.W1p.value (U_w : TauCeti.W1p volume channelOmega 2)
        =ᵐ[volume.restrict (channelOmega : Set E2)] U ∧
      TauCeti.W1p.gradient (U_w : TauCeti.W1p volume channelOmega 2)
        =ᵐ[volume.restrict (channelOmega : Set E2)] ∇ U ∧
      ‖TauCeti.W1p.value ((u_eps - U_w : channelH1Per0) :
          TauCeti.W1p volume channelOmega 2)‖ +
        Real.sqrt ε * ‖((u_eps - U_w : channelH1Per0) :
          TauCeti.W1p volume channelOmega 2)‖ ≤ 10 * R := by
  obtain ⟨U_w, hU_val, hU_grad⟩ := exists_channelH1Per0_of_contDiff hU hU_per hU_bdry
  refine ⟨U_w, hU_val, hU_grad, ?_⟩
  let w : channelH1Per0 := u_eps - U_w
  let wv : TauCeti.W1p volume channelOmega 2 := mulChannelWeight w
  let r : E2 → ℝ := fun p ↦ f_Lp p - convectionDiffOp ε U p
  have hLU_mem := memLp_channelOmega_of_continuous (continuous_convectionDiffOp (ε := ε) hU)
  have hr_mem : MemLp r 2 (volume.restrict (channelOmega : Set E2)) := (Lp.memLp f_Lp).sub hLU_mem
  have hr_norm : ‖hr_mem.toLp r‖ ≤ R := by
    rw [Lp.norm_def, eLpNorm_congr_ae hr_mem.coeFn_toLp]
    refine eLpNorm_toReal_le_of_bound_channel hR hr_mem.aestronglyMeasurable ?_
    filter_upwards [hf_ae, ae_restrict_mem channelOmega.isOpen.measurableSet] with p hfp hp
    rw [Real.norm_eq_abs]; simpa [r, hfp] using hres p hp
  have hi_f : Integrable (fun p ↦ f_Lp p * TauCeti.W1p.value wv p)
      (volume.restrict (channelOmega : Set E2)) :=
    (Lp.memLp f_Lp).integrable_mul (Lp.memLp (TauCeti.W1p.value wv))
  have hi_L : Integrable (fun p ↦ convectionDiffOp ε U p * TauCeti.W1p.value wv p)
      (volume.restrict (channelOmega : Set E2)) :=
    hLU_mem.integrable_mul (Lp.memLp (TauCeti.W1p.value wv))
  have hweak : TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
      (w : TauCeti.W1p volume channelOmega 2) wv =
      ∫ p in (channelOmega : Set E2), r p * TauCeti.W1p.value wv p := by
    rw [show (w : TauCeti.W1p volume channelOmega 2) =
        (u_eps : TauCeti.W1p volume channelOmega 2) - (U_w : TauCeti.W1p volume channelOmega 2) from
        Submodule.coe_sub _ u_eps U_w,
      TauCeti.PDE.energyFormH1_sub_left (memLp_energyIntegrand_convectionDiff channelOmega ε),
      (isWeakChannelSolution_iff ε f_Lp u_eps).mp hu_eps (mulChannelWeight w),
      energyFormH1_convectionDiff_channel_of_contDiff ε hU hU_per hU_grad (mulChannelWeight w),
      ← integral_sub hi_f hi_L]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [r]; ring)
  have hrhs_le : ∫ p in (channelOmega : Set E2), r p * TauCeti.W1p.value wv p ≤
      (2 * R) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)‖ := by
    rw [show ∫ p in (channelOmega : Set E2), r p * TauCeti.W1p.value wv p =
        ⟪hr_mem.toLp r, TauCeti.W1p.value wv⟫_ℝ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hr_mem.coeFn_toLp] with p hp
      rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]]
    exact (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul hr_norm (norm_value_mulChannelWeight_le w) (norm_nonneg _) hR)).trans_eq (by ring)
  have hcomb := (weighted_channel_energy_lower_bound hε w).trans (hweak.le.trans hrhs_le)
  set nv := ‖TauCeti.W1p.value (w : TauCeti.W1p volume channelOmega 2)‖
  set ng := ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume channelOmega 2)‖
  set nw := ‖(w : TauCeti.W1p volume channelOmega 2)‖
  have hnv : 0 ≤ nv := norm_nonneg _
  have hnw : nw ≤ nv + ng :=
    TauCeti.W1p.norm_le_norm_value_add_norm_gradient (w : TauCeti.W1p volume channelOmega 2)
  have hmain : (1 / 4 : ℝ) * nv ^ 2 + ε * ng ^ 2 ≤ (2 * R) ^ 2 := by
    nlinarith [sq_nonneg (nv / 2 - 2 * R)]
  have hnv_le : nv ≤ 4 * R := by nlinarith [sq_nonneg ng]
  have hng_le : Real.sqrt ε * ng ≤ 2 * R := by
    have : (Real.sqrt ε * ng) ^ 2 ≤ (2 * R) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε.le]; nlinarith [sq_nonneg nv]
    nlinarith
  have hsqrt_le : Real.sqrt ε ≤ 1 := by rw [Real.sqrt_le_one]; exact hε1
  nlinarith [mul_le_mul_of_nonneg_left hnw (Real.sqrt_nonneg ε), Real.sqrt_nonneg ε]

/-! ### Outer Limit Solution `u⁰` & Boundary-Layer Corrector `φ⁰` -/

/-- Outer limit solution `u⁰(x, y) = ∫_y^1 f(x, s) ds` of `\eqref{e:square_limit}`:
`-u⁰_y = f` in `Ω`, `u⁰ = 0` at `y = 1`, `1`-periodic in `x`. -/
@[expose] noncomputable def channelLimitSol (f : E2 → ℝ) (p : E2) : ℝ :=
  ∫ s in p 1..1, f (mkE2 (p 0) s)

lemma channelLimitSol_apply (f : E2 → ℝ) (p : E2) :
    channelLimitSol f p = ∫ s in p 1..1, f (mkE2 (p 0) s) := rfl

/-- Top boundary condition `u⁰(x, 1) = 0` (`\eqref{e:square_limit}`). -/
theorem channelLimitSol_top (f : E2 → ℝ) (x : ℝ) : channelLimitSol f (mkE2 x 1) = 0 := by
  simp [channelLimitSol]

/-- Periodicity in `x` of the outer limit solution `u⁰` (`\eqref{e:square_limit}`). -/
theorem channelLimitSol_periodic {f : E2 → ℝ}
    (hf_per : ∀ x y : ℝ, f (mkE2 (x + 1) y) = f (mkE2 x y)) (x y : ℝ) :
    channelLimitSol f (mkE2 (x + 1) y) = channelLimitSol f (mkE2 x y) := by
  simp only [channelLimitSol, mkE2_apply_zero, mkE2_apply_one, hf_per]

/-- The outer limit solution satisfies `-u⁰_y = f` everywhere (`\eqref{e:square_limit}`). -/
theorem channelLimitSol_pde {f : E2 → ℝ} (hf : Continuous f) (p : E2) :
    -partialY (channelLimitSol f) p = f p := by
  have hslice : Continuous (fun s : ℝ ↦ f (mkE2 (p 0) s)) :=
    hf.comp (continuous_mkE2.comp (continuous_const.prodMk continuous_id))
  have hd : HasDerivAt (fun y : ℝ ↦ channelLimitSol f (mkE2 (p 0) y))
      (-f (mkE2 (p 0) (p 1))) (p 1) := by
    rw [show (fun y : ℝ ↦ channelLimitSol f (mkE2 (p 0) y)) =
        fun y ↦ -(∫ s in (1 : ℝ)..y, f (mkE2 (p 0) s)) from funext fun y ↦ by
      simp only [channelLimitSol, mkE2_apply_zero, mkE2_apply_one]
      rw [intervalIntegral.integral_symm]]
    exact (intervalIntegral.integral_hasDerivAt_right (hslice.intervalIntegrable _ _)
      (hslice.stronglyMeasurableAtFilter _ _) hslice.continuousAt).neg
  rw [partialY_apply, hd.deriv, neg_neg, mkE2_eta]

/-- If `f ∈ C²(ℝ²)`, then the outer limit solution `u⁰` is `C²(ℝ²)`. -/
theorem contDiff_channelLimitSol {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (channelLimitSol f) := by
  rw [show channelLimitSol f = fun p : E2 ↦
      (1 - p 1) * ∫ t in (0 : ℝ)..1, f (mkE2 (p 0) (p 1 + (1 - p 1) * t)) from funext fun p ↦ by
    have h := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ f (mkE2 (p 0) s)) (1 - p 1) (p 1)
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at h; exact h.symm]
  have hkern : ContDiff ℝ 2 (fun q : E2 × ℝ ↦ f (mkE2 (q.1 0) (q.1 1 + (1 - q.1 1) * q.2))) :=
    hf.comp (contDiff_mkE2.comp ((projX.contDiff.comp contDiff_fst).prodMk
      ((projY'.contDiff.comp contDiff_fst).add
        ((contDiff_const.sub (projY'.contDiff.comp contDiff_fst)).mul contDiff_snd))))
  exact (contDiff_const.sub projY'.contDiff).mul hkern.parametric_intervalIntegral

private noncomputable def channelLayerProfile (ε y : ℝ) : ℝ :=
  (Real.exp (-y / ε) - Real.exp (-1 / ε)) / (1 - Real.exp (-1 / ε))

private lemma one_sub_exp_neg_inv_pos {ε : ℝ} (hε : 0 < ε) : 0 < 1 - Real.exp (-1 / ε) := by
  linarith [Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hε)]

private lemma abs_channelLayerProfile_le_one {ε y : ℝ} (hε : 0 < ε) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |channelLayerProfile ε y| ≤ 1 := by
  have hden := one_sub_exp_neg_inv_pos hε
  have hnn : 0 ≤ channelLayerProfile ε y := div_nonneg (by
    linarith [Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith : (-1 : ℝ) ≤ -y) hε.le)])
    hden.le
  rw [abs_of_nonneg hnn, channelLayerProfile, div_le_one hden]
  linarith [Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith : -y ≤ 0) hε.le)]

private lemma hasDerivAt_channelLayerProfile (ε y : ℝ) :
    HasDerivAt (channelLayerProfile ε)
      (-(1 / ε) * Real.exp (-y / ε) / (1 - Real.exp (-1 / ε))) y := by
  have h1 : HasDerivAt (fun t ↦ -t / ε) (-(1 / ε)) y := by
    simpa [neg_div] using (hasDerivAt_id' y).neg.div_const ε
  have h2 := (h1.exp.sub_const (Real.exp (-1 / ε))).div_const (1 - Real.exp (-1 / ε))
  rwa [show Real.exp (-y / ε) * -(1 / ε) / (1 - Real.exp (-1 / ε)) =
    -(1 / ε) * Real.exp (-y / ε) / (1 - Real.exp (-1 / ε)) by ring] at h2

private lemma hasDerivAt_deriv_channelLayerProfile (ε y : ℝ) :
    HasDerivAt (deriv (channelLayerProfile ε))
      ((1 / ε ^ 2) * Real.exp (-y / ε) / (1 - Real.exp (-1 / ε))) y := by
  rw [show deriv (channelLayerProfile ε) =
      fun t ↦ -(1 / ε) * Real.exp (-t / ε) / (1 - Real.exp (-1 / ε)) from
    funext fun t ↦ (hasDerivAt_channelLayerProfile ε t).deriv]
  have h1 : HasDerivAt (fun t ↦ -t / ε) (-(1 / ε)) y := by
    simpa [neg_div] using (hasDerivAt_id' y).neg.div_const ε
  have h2 := (h1.exp.const_mul (-(1 / ε))).div_const (1 - Real.exp (-1 / ε))
  rwa [show -(1 / ε) * (Real.exp (-y / ε) * -(1 / ε)) / (1 - Real.exp (-1 / ε)) =
    (1 / ε ^ 2) * Real.exp (-y / ε) / (1 - Real.exp (-1 / ε)) by ring] at h2

/-- Boundary-layer corrector `φ⁰(x, y) = -u⁰(x, 0) (e^{-y/ε} - e^{-1/ε}) / (1 - e^{-1/ε})`
solving `\eqref{e:square_cor}` and `\eqref{eq:sq_cor_sol}`. -/
@[expose] noncomputable def channelCorrector (f : E2 → ℝ) (ε : ℝ) (p : E2) : ℝ :=
  -channelLimitSol f (mkE2 (p 0) 0) *
    ((Real.exp (-p 1 / ε) - Real.exp (-1 / ε)) / (1 - Real.exp (-1 / ε)))

lemma channelCorrector_apply (f : E2 → ℝ) (ε : ℝ) (p : E2) :
    channelCorrector f ε p =
      -channelLimitSol f (mkE2 (p 0) 0) *
        ((Real.exp (-p 1 / ε) - Real.exp (-1 / ε)) / (1 - Real.exp (-1 / ε))) := rfl

/-- Bottom boundary condition `φ⁰(x, 0) = -u⁰(x, 0)` (`\eqref{e:square_cor}`). -/
theorem channelCorrector_bottom (f : E2 → ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    channelCorrector f ε (mkE2 x 0) = -channelLimitSol f (mkE2 x 0) := by
  simp [channelCorrector, div_self (one_sub_exp_neg_inv_pos hε).ne']

/-- Top boundary condition `φ⁰(x, 1) = 0` (`\eqref{eq:sq_cor_sol}`). -/
theorem channelCorrector_top (f : E2 → ℝ) (ε x : ℝ) :
    channelCorrector f ε (mkE2 x 1) = 0 := by simp [channelCorrector]

/-- Periodicity in `x` of the boundary-layer corrector `φ⁰` (`\eqref{e:square_cor}`). -/
theorem channelCorrector_periodic {f : E2 → ℝ}
    (hf_per : ∀ x y : ℝ, f (mkE2 (x + 1) y) = f (mkE2 x y)) (ε x y : ℝ) :
    channelCorrector f ε (mkE2 (x + 1) y) = channelCorrector f ε (mkE2 x y) := by
  simp only [channelCorrector, mkE2_apply_zero, mkE2_apply_one, channelLimitSol_periodic hf_per]

/-- If `f ∈ C²(ℝ²)`, then the boundary-layer corrector `φ⁰` is `C²(ℝ²)`. -/
theorem contDiff_channelCorrector {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (ε : ℝ) :
    ContDiff ℝ 2 (channelCorrector f ε) :=
  (((contDiff_channelLimitSol hf).comp
    (contDiff_mkE2.comp (projX.contDiff.prodMk contDiff_const))).neg).mul
    (((Real.contDiff_exp.comp (projY'.contDiff.neg.div_const ε)).sub contDiff_const).div_const
      (1 - Real.exp (-1 / ε)))

/-- Corrector ODE `-ε φ⁰_{yy} - φ⁰_y = 0` (equivalently `φ⁰_{ȳȳ} + φ⁰_{ȳ} = 0` in
`\eqref{e:square_cor}`). -/
theorem channelCorrector_ode (f : E2 → ℝ) {ε : ℝ} (hε : 0 < ε) (p : E2) :
    -ε * iteratedPartialXY (channelCorrector f ε) 0 2 p -
      partialY (channelCorrector f ε) p = 0 := by
  set c := -channelLimitSol f (mkE2 (p 0) 0)
  have hd1 : ∀ y : ℝ, HasDerivAt (fun t ↦ channelCorrector f ε (mkE2 (p 0) t))
      (c * (-(1 / ε) * Real.exp (-y / ε) / (1 - Real.exp (-1 / ε)))) y := fun y ↦ by
    simpa [channelCorrector, channelLayerProfile, c] using
      (hasDerivAt_channelLayerProfile ε y).const_mul c
  have hd2 : HasDerivAt (deriv (fun t ↦ channelCorrector f ε (mkE2 (p 0) t)))
      (c * ((1 / ε ^ 2) * Real.exp (-p 1 / ε) / (1 - Real.exp (-1 / ε)))) (p 1) := by
    rw [show deriv (fun t ↦ channelCorrector f ε (mkE2 (p 0) t)) =
        fun y ↦ c * deriv (channelLayerProfile ε) y from
      funext fun y ↦ by rw [(hd1 y).deriv, (hasDerivAt_channelLayerProfile ε y).deriv]]
    exact (hasDerivAt_deriv_channelLayerProfile ε (p 1)).const_mul c
  rw [partialY_apply, (hd1 (p 1)).deriv, iteratedPartialXY_apply]
  simp only [iteratedDeriv_zero, iteratedDeriv_succ]
  rw [hd2.deriv]; field_simp [hε.ne']; ring

private lemma channelCorrector_dxx (f : E2 → ℝ) (ε : ℝ) (p : E2) :
    iteratedPartialXY (channelCorrector f ε) 2 0 p =
      -iteratedPartialXY (channelLimitSol f) 2 0 (mkE2 (p 0) 0) *
        channelLayerProfile ε (p 1) := by
  simp only [iteratedPartialXY_apply, iteratedDeriv_zero, channelCorrector,
    channelLayerProfile, mkE2_apply_zero, mkE2_apply_one]
  rw [show (fun x ↦ -channelLimitSol f (mkE2 x 0) *
      ((Real.exp (-p 1 / ε) - Real.exp (-1 / ε)) / (1 - Real.exp (-1 / ε)))) =
      fun x ↦ (-((Real.exp (-p 1 / ε) - Real.exp (-1 / ε)) / (1 - Real.exp (-1 / ε)))) *
        channelLimitSol f (mkE2 x 0) from funext fun _ ↦ by ring,
    iteratedDeriv_const_mul_field]; ring

/-! ### Composite Approximation `u⁰ + φ⁰`, Residual Bound & Convergence Theorem -/

/-- The composite boundary-layer approximation `u⁰ + φ⁰` belongs to `H¹_{per,0}((0, 1)²)`. -/
theorem channelApprox_mem_channelH1Per0 {f : E2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_per : ∀ x y : ℝ, f (mkE2 (x + 1) y) = f (mkE2 x y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U0_w : channelH1Per0,
      TauCeti.W1p.value (U0_w : TauCeti.W1p volume channelOmega 2)
        =ᵐ[volume.restrict (channelOmega : Set E2)]
          (fun p ↦ channelLimitSol f p + channelCorrector f ε p) ∧
      TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume channelOmega 2)
        =ᵐ[volume.restrict (channelOmega : Set E2)]
          ∇ (fun p ↦ channelLimitSol f p + channelCorrector f ε p) :=
  exists_channelH1Per0_of_contDiff
    ((contDiff_channelLimitSol hf).add (contDiff_channelCorrector hf ε))
    (fun x y ↦ by rw [channelLimitSol_periodic hf_per, channelCorrector_periodic hf_per])
    (fun x ↦ ⟨by rw [channelCorrector_bottom f hε x, add_neg_cancel],
      by rw [channelLimitSol_top, channelCorrector_top, add_zero]⟩)

private lemma channelApprox_residual_eq {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) {ε : ℝ} (hε : 0 < ε)
    (p : E2) :
    f p - convectionDiffOp ε (fun q ↦ channelLimitSol f q + channelCorrector f ε q) p =
      ε * (Δ (channelLimitSol f) p + iteratedPartialXY (channelCorrector f ε) 2 0 p) := by
  have hu0 := contDiff_channelLimitSol hf
  have hphi := contDiff_channelCorrector hf ε
  have hU : ContDiff ℝ 2 (fun q ↦ channelLimitSol f q + channelCorrector f ε q) := hu0.add hphi
  have hfd : fderiv ℝ (fun q ↦ channelLimitSol f q + channelCorrector f ε q) =
      fun q ↦ fderiv ℝ (channelLimitSol f) q + fderiv ℝ (channelCorrector f ε) q :=
    funext fun q ↦ fderiv_add (hu0.differentiable (by norm_num) q)
      (hphi.differentiable (by norm_num) q)
  have hfd2 : fderiv ℝ (fderiv ℝ (fun q ↦ channelLimitSol f q + channelCorrector f ε q)) p =
      fderiv ℝ (fderiv ℝ (channelLimitSol f)) p + fderiv ℝ (fderiv ℝ (channelCorrector f ε)) p := by
    rw [hfd]
    exact fderiv_add ((hu0.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p)
      ((hphi.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p)
  have hpy : partialY (fun q ↦ channelLimitSol f q + channelCorrector f ε q) p =
      partialY (channelLimitSol f) p + partialY (channelCorrector f ε) p := by
    simpa [partialY_apply, mkE2_eta, Pi.add_def] using
      ((hasDerivAt_partialY_val (hu0.differentiable (by norm_num)) (p 0) (p 1)).add
        (hasDerivAt_partialY_val (hphi.differentiable (by norm_num)) (p 0) (p 1))).deriv
  rw [convectionDiffOp_apply, laplacian_eq_add_iteratedPartialXY hU p,
    iteratedPartialXY_two_zero_eq_fderiv hU, iteratedPartialXY_zero_two_eq_fderiv hU, hfd2,
    add_apply, add_apply, add_apply, add_apply, ← iteratedPartialXY_two_zero_eq_fderiv hu0,
    ← iteratedPartialXY_two_zero_eq_fderiv hphi, ← iteratedPartialXY_zero_two_eq_fderiv hu0,
    ← iteratedPartialXY_zero_two_eq_fderiv hphi, hpy, laplacian_eq_add_iteratedPartialXY hu0 p]
  linarith [channelLimitSol_pde hf.continuous p, channelCorrector_ode f hε p]

/-- Uniform `O(ε)` residual bound for the composite approximation `u⁰ + φ⁰` on `Ω = (0, 1)²`. -/
theorem channelApprox_residual_bound {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C ≥ 0, ∀ ε : ℝ, 0 < ε →
      (∀ p ∈ (channelOmega : Set E2),
        |f p - convectionDiffOp ε (fun q ↦ channelLimitSol f q + channelCorrector f ε q) p| ≤
          C * ε) ∧
      (eLpNorm (fun p ↦ f p - convectionDiffOp ε
          (fun q ↦ channelLimitSol f q + channelCorrector f ε q) p) 2
        (volume.restrict (channelOmega : Set E2))).toReal ≤ C * ε := by
  have hu0 := contDiff_channelLimitSol hf
  have hlap_c : Continuous (Δ (channelLimitSol f)) := by
    rw [show Δ (channelLimitSol f) = fun p ↦ iteratedPartialXY (channelLimitSol f) 2 0 p +
        iteratedPartialXY (channelLimitSol f) 0 2 p from
      funext (laplacian_eq_add_iteratedPartialXY hu0)]
    exact (continuous_iteratedPartialXY_two_zero hu0).add
      (continuous_iteratedPartialXY_zero_two hu0)
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
    hlap_c.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
    ((continuous_iteratedPartialXY_two_zero hu0).comp
      (continuous_mkE2.comp (projX.continuous.prodMk continuous_const))).continuousOn
  refine ⟨max 0 C1 + max 0 C2, add_nonneg (le_max_left _ _) (le_max_left _ _), fun ε hε ↦ ?_⟩
  have hpt : ∀ p ∈ (channelOmega : Set E2),
      |f p - convectionDiffOp ε (fun q ↦ channelLimitSol f q + channelCorrector f ε q) p| ≤
        (max 0 C1 + max 0 C2) * ε := by
    intro p hp
    have hpb := channelOmega_subset_closedBall hp
    rw [mem_channelOmega_iff] at hp
    rw [channelApprox_residual_eq hf hε p, abs_mul, abs_of_pos hε, channelCorrector_dxx]
    have h1 : |Δ (channelLimitSol f) p| ≤ max 0 C1 :=
      (by simpa [Real.norm_eq_abs] using hC1 p hpb : |Δ (channelLimitSol f) p| ≤ C1).trans
        (le_max_right _ _)
    have h2 : |-iteratedPartialXY (channelLimitSol f) 2 0 (mkE2 (p 0) 0) *
        channelLayerProfile ε (p 1)| ≤ max 0 C2 := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul ((by simpa [Real.norm_eq_abs, projX] using hC2 p hpb :
          |iteratedPartialXY (channelLimitSol f) 2 0 (mkE2 (p 0) 0)| ≤ C2).trans (le_max_right _ _))
        (abs_channelLayerProfile_le_one hε hp.2.2.1.le hp.2.2.2.le)
        (abs_nonneg _) (le_max_left _ _)).trans_eq (mul_one _)
    nlinarith [(abs_add_le _ _).trans (add_le_add h1 h2)]
  refine ⟨hpt, eLpNorm_toReal_le_of_bound_channel
    (mul_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) hε.le)
    ((hf.continuous.sub (continuous_convectionDiffOp
      (hu0.add (contDiff_channelCorrector hf ε)))).aestronglyMeasurable) ?_⟩
  filter_upwards [ae_restrict_mem channelOmega.isOpen.measurableSet] with p hp
  rw [Real.norm_eq_abs]; exact hpt p hp

/-- **Theorem `\ref{conver_thm_channel}` (`Channel_Domain.tex:60-66`)**: boundary-layer
convergence estimate on `Ω = (0, 1)²`. For any `C²` `1`-periodic-in-`x` forcing `f`, there exists
`κ > 0` independent of `ε ∈ (0, 1]` such that the weak solution `u^ε ∈ H¹_{per,0}((0, 1)²)` of
`\eqref{e:square}` satisfies
`‖u^ε - (u⁰ + φ⁰)‖_{L²(Ω)} + √ε ‖u^ε - (u⁰ + φ⁰)‖_{H¹(Ω)} ≤ κ ε`.

Periodicity in `x` and `C²` regularity suffice directly; `\eqref{compat:channel}` is formalized in
`SatisfiesChannelCompat` and verified for `channelTestForcing`. -/
theorem conver_thm_channel {f : E2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_per : ∀ x y : ℝ, f (mkE2 (x + 1) y) = f (mkE2 x y))
    (f_Lp : Lp ℝ 2 (volume.restrict (channelOmega : Set E2)))
    (hf_ae : (f_Lp : E2 → ℝ) =ᵐ[volume.restrict (channelOmega : Set E2)] f) :
    ∃ κ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ u_eps : channelH1Per0, IsWeakChannelSolution ε f_Lp u_eps →
        ∃ U0_w : channelH1Per0,
          TauCeti.W1p.value (U0_w : TauCeti.W1p volume channelOmega 2)
            =ᵐ[volume.restrict (channelOmega : Set E2)]
              (fun p ↦ channelLimitSol f p + channelCorrector f ε p) ∧
          TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume channelOmega 2)
            =ᵐ[volume.restrict (channelOmega : Set E2)]
              ∇ (fun p ↦ channelLimitSol f p + channelCorrector f ε p) ∧
          ‖TauCeti.W1p.value ((u_eps - U0_w : channelH1Per0) :
              TauCeti.W1p volume channelOmega 2)‖ +
            Real.sqrt ε * ‖((u_eps - U0_w : channelH1Per0) :
              TauCeti.W1p volume channelOmega 2)‖ ≤ κ * ε := by
  obtain ⟨C, hC0, hres⟩ := channelApprox_residual_bound hf
  refine ⟨10 * C + 1, by linarith, fun ε hε hε1 u_eps hu_eps ↦ ?_⟩
  obtain ⟨U0_w, hval, hgrad, hbound⟩ := channel_energy_estimate hε hε1 (mul_nonneg hC0 hε.le)
    hf_ae hu_eps ((contDiff_channelLimitSol hf).add (contDiff_channelCorrector hf ε))
    (fun x y ↦ by rw [channelLimitSol_periodic hf_per, channelCorrector_periodic hf_per])
    (fun x ↦ ⟨by rw [channelCorrector_bottom f hε x, add_neg_cancel],
      by rw [channelLimitSol_top, channelCorrector_top, add_zero]⟩)
    (hres ε hε).1
  exact ⟨U0_w, hval, hgrad, hbound.trans (by nlinarith)⟩

/-! ### Compatibility Conditions `\eqref{compat:channel}` & SL-PINN Residual Cancellation -/

/-- Compatibility conditions `\eqref{compat:channel}` (`Channel_Domain.tex:52-57`):
`∂_y^j u⁰(0, 1) = ∂_y^j u⁰(1, 1) = 0` for `0 ≤ j ≤ 1`, and `f = f_{xx} = 0` at `x = 0, 1`. -/
@[expose] def SatisfiesChannelCompat (f : E2 → ℝ) : Prop :=
  (∀ j : ℕ, j ≤ 1 →
    iteratedPartialXY (channelLimitSol f) 0 j (mkE2 0 1) = 0 ∧
    iteratedPartialXY (channelLimitSol f) 0 j (mkE2 1 1) = 0) ∧
  (∀ y : ℝ, f (mkE2 0 y) = 0 ∧ f (mkE2 1 y) = 0 ∧
    iteratedPartialXY f 2 0 (mkE2 0 y) = 0 ∧ iteratedPartialXY f 2 0 (mkE2 1 y) = 0)

lemma satisfiesChannelCompat_iff (f : E2 → ℝ) :
    SatisfiesChannelCompat f ↔
      (∀ j : ℕ, j ≤ 1 →
        iteratedPartialXY (channelLimitSol f) 0 j (mkE2 0 1) = 0 ∧
        iteratedPartialXY (channelLimitSol f) 0 j (mkE2 1 1) = 0) ∧
      (∀ y : ℝ, f (mkE2 0 y) = 0 ∧ f (mkE2 1 y) = 0 ∧
        iteratedPartialXY f 2 0 (mkE2 0 y) = 0 ∧ iteratedPartialXY f 2 0 (mkE2 1 y) = 0) := Iff.rfl

/-- Modified boundary-layer corrector `φ̄⁰(y) = exp(-y / ε)` (`Channel_Domain.tex:99`). -/
@[expose] noncomputable def channelModifiedCorrector (ε y : ℝ) : ℝ := Real.exp (-y / ε)

/-- SL-PINN ansatz on the channel domain (`\eqref{e:app_sol_enriched_con-def}`):
`ũ(x, y) = x (x - 1) ((y - 1) û(x, y) + û(x, 0) exp(-y / ε))`. -/
@[expose] noncomputable def channelSLPINN (ε : ℝ) (u_hat : E2 → ℝ) (p : E2) : ℝ :=
  p 0 * (p 0 - 1) *
    ((p 1 - 1) * u_hat p + u_hat (mkE2 (p 0) 0) * channelModifiedCorrector ε (p 1))

lemma channelSLPINN_apply (ε : ℝ) (u_hat : E2 → ℝ) (p : E2) :
    channelSLPINN ε u_hat p = p 0 * (p 0 - 1) *
      ((p 1 - 1) * u_hat p + u_hat (mkE2 (p 0) 0) * Real.exp (-p 1 / ε)) := rfl

/-- Boundary vanishing of the SL-PINN ansatz `ũ` at `x = 0`, `x = 1`, and `y = 0`. -/
theorem channelSLPINN_bdry (ε : ℝ) (u_hat : E2 → ℝ) (x y : ℝ) :
    channelSLPINN ε u_hat (mkE2 0 y) = 0 ∧ channelSLPINN ε u_hat (mkE2 1 y) = 0 ∧
    channelSLPINN ε u_hat (mkE2 x 0) = 0 :=
  ⟨by simp [channelSLPINN], by simp [channelSLPINN],
    by simp [channelSLPINN, channelModifiedCorrector]⟩

/-- Smoothness of the SL-PINN ansatz `ũ` for any `C²` network `û`. -/
theorem contDiff_channelSLPINN (ε : ℝ) {u_hat : E2 → ℝ} (hu : ContDiff ℝ 2 u_hat) :
    ContDiff ℝ 2 (channelSLPINN ε u_hat) :=
  (projX.contDiff.mul (projX.contDiff.sub contDiff_const)).mul
    (((projY'.contDiff.sub contDiff_const).mul hu).add
      ((hu.comp (contDiff_mkE2.comp (projX.contDiff.prodMk contDiff_const))).mul
        (Real.contDiff_exp.comp (projY'.contDiff.neg.div_const ε))))

/-- Exact residual cancellation identity `\eqref{e:square_loss}` (`Channel_Domain.tex:108-117`):
the stiff `O(ε⁻¹)` boundary-layer derivatives cancel identically. -/
theorem channelSLPINN_residual_eq {ε : ℝ} (hε : ε ≠ 0) {u_hat : E2 → ℝ}
    (hu : ContDiff ℝ 2 u_hat) (f : E2 → ℝ) (p : E2) :
    convectionDiffOp ε (channelSLPINN ε u_hat) p - f p =
      -2 * ε * ((p 1 - 1) * u_hat p +
          u_hat (mkE2 (p 0) 0) * channelModifiedCorrector ε (p 1)) -
        ε * ((p 0) ^ 2 - p 0) * iteratedPartialXY u_hat 2 0 (mkE2 (p 0) 0) *
          channelModifiedCorrector ε (p 1) -
        2 * ε * ((2 * p 0 - 1) * (p 1 - 1) * partialX u_hat p +
          ((p 0) ^ 2 - p 0) * partialY u_hat p) -
        2 * ε * (2 * p 0 - 1) * partialX u_hat (mkE2 (p 0) 0) *
          channelModifiedCorrector ε (p 1) -
        ε * ((p 0) ^ 2 - p 0) * (p 1 - 1) *
          (iteratedPartialXY u_hat 2 0 p + iteratedPartialXY u_hat 0 2 p) -
        ((p 0) ^ 2 - p 0) * (u_hat p + (p 1 - 1) * partialY u_hat p) - f p := by
  have hu_diff := hu.differentiable (by norm_num)
  have hutilde_cd := contDiff_channelSLPINN ε hu
  set x := p 0; set y := p 1; set φb := channelModifiedCorrector ε y
  have hA_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s * (s - 1)) (2 * t - 1) t := fun t ↦ by
    have h := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).sub_const 1); rw [Pi.mul_def] at h
    rwa [show 1 * (t - 1) + t * 1 = 2 * t - 1 by ring] at h
  have hd_x1 : ∀ t : ℝ, HasDerivAt (fun s ↦ channelSLPINN ε u_hat (mkE2 s y))
      ((2 * t - 1) * ((y - 1) * u_hat (mkE2 t y) + u_hat (mkE2 t 0) * φb) +
        (t * (t - 1)) * ((y - 1) * partialX u_hat (mkE2 t y) +
          partialX u_hat (mkE2 t 0) * φb)) t := fun t ↦ by
    have hB := ((hasDerivAt_partialX_val hu_diff t y).const_mul (y - 1)).add
      ((hasDerivAt_partialX_val hu_diff t 0).mul_const φb); rw [Pi.add_def] at hB
    simpa [channelSLPINN, mkE2_apply_zero, mkE2_apply_one, φb, Pi.mul_def] using (hA_d t).mul hB
  have hd_x2 : HasDerivAt (fun t ↦ partialX (channelSLPINN ε u_hat) (mkE2 t y))
      (2 * ((y - 1) * u_hat (mkE2 x y) + u_hat (mkE2 x 0) * φb) +
        2 * (2 * x - 1) * ((y - 1) * partialX u_hat (mkE2 x y) +
          partialX u_hat (mkE2 x 0) * φb) +
        (x * (x - 1)) * ((y - 1) * iteratedPartialXY u_hat 2 0 (mkE2 x y) +
          iteratedPartialXY u_hat 2 0 (mkE2 x 0) * φb)) x := by
    rw [show (fun t ↦ partialX (channelSLPINN ε u_hat) (mkE2 t y)) =
        fun t ↦ (2 * t - 1) * ((y - 1) * u_hat (mkE2 t y) + u_hat (mkE2 t 0) * φb) +
          (t * (t - 1)) * ((y - 1) * partialX u_hat (mkE2 t y) +
            partialX u_hat (mkE2 t 0) * φb) from funext fun t ↦ by
        simpa [partialX_apply, mkE2_apply_zero, mkE2_apply_one] using (hd_x1 t).deriv]
    have hA1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
      simpa using ((hasDerivAt_id' x).const_mul 2).sub_const 1
    have hB1 := ((hasDerivAt_partialX_val hu_diff x y).const_mul (y - 1)).add
      ((hasDerivAt_partialX_val hu_diff x 0).mul_const φb); rw [Pi.add_def] at hB1
    have hB2 := ((hasDerivAt_partialX_two hu x y).const_mul (y - 1)).add
      ((hasDerivAt_partialX_two hu x 0).mul_const φb); rw [Pi.add_def] at hB2
    have hsum := (hA1.mul hB1).add ((hA_d x).mul hB2)
    rw [Pi.add_def, Pi.mul_def, Pi.mul_def] at hsum; convert hsum using 1; ring
  have hd_exp : ∀ s : ℝ, HasDerivAt (channelModifiedCorrector ε)
      (-(1 / ε) * channelModifiedCorrector ε s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t ↦ -t / ε) (-(1 / ε)) s := by
      simpa [neg_div] using (hasDerivAt_id' s).neg.div_const ε
    have h2 := h1.exp; rwa [mul_comm] at h2
  have hd_y1 : ∀ s : ℝ, HasDerivAt (fun t ↦ channelSLPINN ε u_hat (mkE2 x t))
      (x * (x - 1) * (u_hat (mkE2 x s) + (s - 1) * partialY u_hat (mkE2 x s) -
        (1 / ε) * u_hat (mkE2 x 0) * channelModifiedCorrector ε s)) s := fun s ↦ by
    have h1 := ((hasDerivAt_id' s).sub_const 1).mul (hasDerivAt_partialY_val hu_diff x s)
    rw [Pi.mul_def] at h1
    have htot := (h1.add ((hd_exp s).const_mul (u_hat (mkE2 x 0)))).const_mul (x * (x - 1))
    rw [Pi.add_def] at htot
    simpa [channelSLPINN, mkE2_apply_zero, mkE2_apply_one] using
      (show HasDerivAt _ _ s by convert htot using 1; ring)
  have hd_y2 : HasDerivAt (fun s ↦ partialY (channelSLPINN ε u_hat) (mkE2 x s))
      (x * (x - 1) * (2 * partialY u_hat (mkE2 x y) +
        (y - 1) * iteratedPartialXY u_hat 0 2 (mkE2 x y) +
        (1 / ε ^ 2) * u_hat (mkE2 x 0) * φb)) y := by
    rw [show (fun s ↦ partialY (channelSLPINN ε u_hat) (mkE2 x s)) =
        fun s ↦ x * (x - 1) * (u_hat (mkE2 x s) + (s - 1) * partialY u_hat (mkE2 x s) -
          (1 / ε) * u_hat (mkE2 x 0) * channelModifiedCorrector ε s) from funext fun s ↦ by
        simpa [partialY_apply, mkE2_apply_zero, mkE2_apply_one] using (hd_y1 s).deriv]
    have h2 := ((hasDerivAt_id' y).sub_const 1).mul (hasDerivAt_partialY_two hu x y)
    rw [Pi.mul_def] at h2
    have htot := (((hasDerivAt_partialY_val hu_diff x y).add h2).sub
      ((hd_exp y).const_mul ((1 / ε) * u_hat (mkE2 x 0)))).const_mul (x * (x - 1))
    rw [Pi.sub_def, Pi.add_def] at htot; convert htot using 1; ring
  have huxx := (hasDerivAt_partialX_two hutilde_cd x y).unique hd_x2
  have huyy := (hasDerivAt_partialY_two hutilde_cd x y).unique hd_y2
  have huy : partialY (channelSLPINN ε u_hat) p =
      x * (x - 1) * (u_hat p + (y - 1) * partialY u_hat p - (1 / ε) * u_hat (mkE2 x 0) * φb) := by
    simpa [partialY_apply, x, y, mkE2_eta] using (hd_y1 y).deriv
  simp only [x, y, mkE2_eta] at huxx huyy
  rw [convectionDiffOp_apply, laplacian_eq_add_iteratedPartialXY hutilde_cd p, huxx, huyy, huy]
  dsimp only [x, y, φb]; field_simp [hε]; ring

/-! ### Benchmark Forcing `f(x, y) = sin(2πx)` & Intended-Domain Non-Vacuity -/

/-- Benchmark forcing `f(x, y) = sin(2πx)` from Figure `\ref{fig1}` (`Channel_Domain.tex:149`). -/
@[expose] noncomputable def channelTestForcing (p : E2) : ℝ := Real.sin (2 * Real.pi * p 0)

lemma channelTestForcing_apply (p : E2) :
    channelTestForcing p = Real.sin (2 * Real.pi * p 0) := rfl

/-- `channelTestForcing` is `C²` on `ℝ²`. -/
theorem contDiff_channelTestForcing : ContDiff ℝ 2 channelTestForcing :=
  Real.contDiff_sin.comp (contDiff_const.mul projX.contDiff)

/-- `channelTestForcing` is `1`-periodic in `x`. -/
theorem channelTestForcing_periodic (x y : ℝ) :
    channelTestForcing (mkE2 (x + 1) y) = channelTestForcing (mkE2 x y) := by
  simp only [channelTestForcing, mkE2_apply_zero]
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Explicit outer limit solution `u⁰(x, y) = (1 - y) sin(2πx)` for `f(x, y) = sin(2πx)`. -/
theorem channelLimitSol_channelTestForcing (p : E2) :
    channelLimitSol channelTestForcing p = (1 - p 1) * Real.sin (2 * Real.pi * p 0) := by
  simp [channelLimitSol, channelTestForcing, intervalIntegral.integral_const]

/-- `channelTestForcing` satisfies `\eqref{compat:channel}` (`Channel_Domain.tex:52-57`). -/
theorem satisfiesChannelCompat_channelTestForcing : SatisfiesChannelCompat channelTestForcing := by
  have hlin : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := fun x ↦ by
    simpa using (hasDerivAt_id' x).const_mul (2 * Real.pi)
  have hd2 : ∀ x y : ℝ, iteratedPartialXY channelTestForcing 2 0 (mkE2 x y) =
      -(2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * x) := fun x y ↦ by
    rw [iteratedPartialXY_apply]
    simp only [iteratedDeriv_zero, iteratedDeriv_succ, mkE2_apply_zero, mkE2_apply_one]
    rw [show deriv (fun t ↦ channelTestForcing (mkE2 t y)) =
        fun t ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t) from funext fun t ↦ by
        rw [show (fun s ↦ channelTestForcing (mkE2 s y)) = fun s ↦ Real.sin (2 * Real.pi * s) by
          ext s; simp [channelTestForcing], (hlin t).sin.deriv]; ring,
      ((hlin x).cos.const_mul (2 * Real.pi)).deriv]; ring
  refine ⟨fun j hj ↦ ?_, fun y ↦ ⟨by simp [channelTestForcing], by simp [channelTestForcing],
    by simp [hd2], by simp [hd2]⟩⟩
  interval_cases j
  · simp [iteratedPartialXY_zero_zero, channelLimitSol_top]
  · simp only [iteratedPartialXY_zero_one]
    have h0 := channelLimitSol_pde contDiff_channelTestForcing.continuous (mkE2 0 1)
    have h1 := channelLimitSol_pde contDiff_channelTestForcing.continuous (mkE2 1 1)
    simp only [channelTestForcing, mkE2_apply_zero, mul_zero, Real.sin_zero, mul_one,
      Real.sin_two_pi] at h0 h1
    exact ⟨by linarith, by linarith⟩

/-- `L²(Ω)` representative of the benchmark forcing `f(x, y) = sin(2πx)`. -/
noncomputable def channelTestForcingLp : Lp ℝ 2 (volume.restrict (channelOmega : Set E2)) :=
  (memLp_channelOmega_of_continuous contDiff_channelTestForcing.continuous).toLp channelTestForcing

/-- Intended-domain non-vacuity of `conver_thm_channel`: for `f(x, y) = sin(2πx)`
(`Channel_Domain.tex:149`), weak solutions `u^ε ∈ H¹_{per,0}((0, 1)²)` exist for all `ε ∈ (0, 1]`
and converge to `u⁰ + φ⁰` at rate `O(ε)`. -/
theorem channelTestForcing_converges :
    ∃ κ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ u_eps U0_w : channelH1Per0,
        IsWeakChannelSolution ε channelTestForcingLp u_eps ∧
        TauCeti.W1p.value (U0_w : TauCeti.W1p volume channelOmega 2)
          =ᵐ[volume.restrict (channelOmega : Set E2)]
            (fun p ↦ channelLimitSol channelTestForcing p +
              channelCorrector channelTestForcing ε p) ∧
        TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume channelOmega 2)
          =ᵐ[volume.restrict (channelOmega : Set E2)]
            ∇ (fun p ↦ channelLimitSol channelTestForcing p +
              channelCorrector channelTestForcing ε p) ∧
        ‖TauCeti.W1p.value ((u_eps - U0_w : channelH1Per0) :
            TauCeti.W1p volume channelOmega 2)‖ +
          Real.sqrt ε * ‖((u_eps - U0_w : channelH1Per0) :
            TauCeti.W1p volume channelOmega 2)‖ ≤ κ * ε := by
  obtain ⟨κ, hκ, hconv⟩ := conver_thm_channel contDiff_channelTestForcing
    channelTestForcing_periodic channelTestForcingLp
    (memLp_channelOmega_of_continuous contDiff_channelTestForcing.continuous).coeFn_toLp
  refine ⟨κ, hκ, fun ε hε hε1 ↦ ?_⟩
  obtain ⟨u_eps, hu_eps, -⟩ := existsUnique_weakChannelSolution hε channelTestForcingLp
  obtain ⟨U0_w, hval, hgrad, hbound⟩ := hconv ε hε hε1 u_eps hu_eps
  exact ⟨u_eps, U0_w, hu_eps, hval, hgrad, hbound⟩

end Papers.arxiv_2312_03295
