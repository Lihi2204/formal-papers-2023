module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import Papers.arxiv_2309_00093.Kernels.Operators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Volterra Integral Operators in $H^1(0, 1)$

This module establishes variable-endpoint Leibniz differentiation for smooth Volterra kernels and
lifts lower- and upper-triangular Volterra operators to bounded linear operators and continuous
linear equivalences on $H^1(0, 1)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_00093.hasDerivAt_volterraKernel_integral`, `hasDerivAt_upperVolterra_fun`,
  `hasDerivAt_diag_kernel`
* `Papers.arxiv_2309_00093.lowerVolterraH1CLM`, `upperVolterraH1CLM`
* `Papers.arxiv_2309_00093.backsteppingEquivH1`, `observerBacksteppingEquivH1`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  first-order spatial derivatives of `\eqref{-18}`, `\eqref{inverse of transformation 1}`,
  `\eqref{equation59}`--`\eqref{equation60}` (`\eqref{one derivative wv1}`), and
  `\eqref{2newlabelequation75-rewrite}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Real Topology

namespace Papers.arxiv_2309_00093

private abbrev unitIoo : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

private abbrev volIoo : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureVolIooSobH1 : IsFiniteMeasure volIoo := ⟨by simp⟩

private instance instIsFiniteMeasureOpensIooSobH1 :
    IsFiniteMeasure (volume.restrict (unitIoo : Set ℝ)) := ⟨by simp⟩

private theorem ae_imp_Ioo {P : ℝ → Prop} (h : ∀ᵐ x ∂volIoo, P x) :
    ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → P x :=
  (ae_restrict_iff' measurableSet_Ioo).1 h

/-! ### Section 6A: Variable-endpoint Volterra differentiation -/

section VolterraDiff

/-- Variable upper-endpoint Leibniz formula for $\int_a^x K(x, y)\,f(y)\,dy$ with $f$
continuous and $K$ smooth ($C^\infty$). -/
theorem hasDerivAt_volterraKernel_integral {K : ℝ → ℝ → ℝ}
    (hK : ContDiff ℝ ∞ (Function.uncurry K)) {f : ℝ → ℝ} (hf : Continuous f) (a x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ y in a..x, K x y * f y)
      (K x₀ x₀ * f x₀ + ∫ y in a..x₀, pderivX K x₀ y * f y) x₀ := by
  let G₁ : ℝ → ℝ := fun x ↦ ∫ y in a..x₀, K x y * f y
  let G₂ : ℝ → ℝ := fun x ↦ ∫ y in x₀..x, K x₀ y * f y
  let rem : ℝ → ℝ := fun x ↦ ∫ y in x₀..x, (K x y - K x₀ y) * f y
  have hG₁ : HasDerivAt G₁ (∫ y in a..x₀, pderivX K x₀ y * f y) x₀ := by
    have hK_bd : ∀ y ∈ uIcc a x₀, ∀ x ∈ Metric.closedBall x₀ 1,
        HasDerivAt (fun s ↦ K s y * f y) (pderivX K x y * f y) x := fun y _ x _ ↦
      (hasDerivAt_fst_pderivX isOpen_univ (by simp) hK.contDiffOn (mem_univ (x, y))).mul_const (f y)
    have hF_meas : ∀ x ∈ Metric.closedBall x₀ 1,
        AEStronglyMeasurable (fun y ↦ K x y * f y) volume := fun x _ ↦
      ((hK.continuous.comp (continuous_const.prodMk continuous_id)).mul hf).aestronglyMeasurable
    have hF_int : IntervalIntegrable (fun y ↦ K x₀ y * f y) volume a x₀ :=
      ((hK.continuous.comp (continuous_const.prodMk continuous_id)).mul hf).intervalIntegrable a x₀
    have hF'_meas : AEStronglyMeasurable (fun y ↦ pderivX K x₀ y * f y) volume :=
      (((contDiff_pderivX hK).continuous.comp (continuous_const.prodMk continuous_id)).mul
        hf).aestronglyMeasurable
    obtain ⟨M₁, hM₁⟩ :=
      ((isCompact_closedBall x₀ 1).prod
        (isCompact_uIcc (a := a) (b := x₀))).exists_bound_of_continuousOn
        (contDiff_pderivX hK).continuous.continuousOn
    obtain ⟨M₂, hM₂⟩ :=
      (isCompact_uIcc (a := a) (b := x₀)).exists_bound_of_continuousOn hf.continuousOn
    have hM₁_nn : 0 ≤ M₁ := le_trans (norm_nonneg _)
      (hM₁ (x₀, a) ⟨Metric.mem_closedBall_self zero_le_one, left_mem_uIcc (a := a) (b := x₀)⟩)
    let bound : ℝ → ℝ := fun _ ↦ M₁ * M₂
    have hbound : ∀ᵐ y ∂volume, y ∈ uIcc a x₀ → ∀ x ∈ Metric.closedBall x₀ 1,
        ‖pderivX K x y * f y‖ ≤ bound y := by
      filter_upwards with y hy x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM₁ (x, y) ⟨hx, hy⟩) (hM₂ y hy) (abs_nonneg _) hM₁_nn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds x₀ zero_lt_one)
      (Filter.Eventually.mono (Metric.closedBall_mem_nhds x₀ zero_lt_one) fun x hx ↦
        (hF_meas x hx).restrict)
      hF_int hF'_meas.restrict
      (hbound.mono fun y hy hyI x hx ↦ hy (uIoc_subset_uIcc hyI) x hx)
      intervalIntegrable_const
      (.of_forall fun y hy x hx ↦ hK_bd y (uIoc_subset_uIcc hy) x hx)).2
  have hG₂ : HasDerivAt G₂ (K x₀ x₀ * f x₀) x₀ := by
    have hc : Continuous (fun y ↦ K x₀ y * f y) :=
      (hK.continuous.comp (continuous_const.prodMk continuous_id)).mul hf
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x₀ x₀)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x₀)) hc.continuousAt
  have hrem : HasDerivAt rem 0 x₀ := by
    obtain ⟨M₁, hM₁⟩ := ((isCompact_closedBall x₀ 1).prod
      (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn
      (contDiff_pderivX hK).continuous.continuousOn
    obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn hf.continuousOn
    have hM₁_nn : 0 ≤ M₁ := le_trans (norm_nonneg _)
      (hM₁ (x₀, x₀)
        ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩)
    have hM₂_nn : 0 ≤ M₂ :=
      le_trans (norm_nonneg _) (hM₂ x₀ (Metric.mem_closedBall_self zero_le_one))
    have hrem_bound : ∀ x ∈ Metric.closedBall x₀ 1, |rem x| ≤ (M₁ * M₂) * ‖x - x₀‖ ^ 2 := by
      intro x hx
      have hdiff : ∀ y ∈ uIcc x₀ x, |(K x y - K x₀ y) * f y| ≤ (M₁ * M₂) * ‖x - x₀‖ := by
        intro y hy
        have hy1 : y ∈ Metric.closedBall x₀ 1 := by
          rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
          rcases le_total x₀ x with hle | hle
          · rw [uIcc_of_le hle] at hy
            exact abs_sub_le_iff.mpr ⟨by linarith [hy.2, abs_le.mp hx |>.2],
              by linarith [hy.1, abs_le.mp hx |>.1]⟩
          · rw [uIcc_of_ge hle] at hy
            exact abs_sub_le_iff.mpr ⟨by linarith [hy.2, abs_le.mp hx |>.2],
              by linarith [hy.1, abs_le.mp hx |>.1]⟩
        have hderiv : ∀ s ∈ Metric.closedBall x₀ 1, DifferentiableAt ℝ (fun r ↦ K r y) s :=
          fun s _ ↦ (hasDerivAt_fst_pderivX isOpen_univ (by simp) hK.contDiffOn
            (mem_univ (s, y))).differentiableAt
        have hbd : ∀ s ∈ Metric.closedBall x₀ 1, ‖deriv (fun r ↦ K r y) s‖ ≤ M₁ :=
          fun s hs ↦ hM₁ (s, y) ⟨hs, hy1⟩
        have hmvt := (convex_closedBall x₀ 1).norm_image_sub_le_of_norm_deriv_le hderiv hbd
          (Metric.mem_closedBall_self zero_le_one) hx
        have hK_bd : |K x y - K x₀ y| ≤ M₁ * ‖x - x₀‖ := by
          simpa [Real.norm_eq_abs, dist_eq_norm] using hmvt
        rw [abs_mul]
        calc |K x y - K x₀ y| * |f y| ≤ (M₁ * ‖x - x₀‖) * M₂ :=
              mul_le_mul hK_bd (hM₂ y hy1) (abs_nonneg _) (mul_nonneg hM₁_nn (norm_nonneg _))
          _ = M₁ * M₂ * ‖x - x₀‖ := by ring
      have hint_norm : ‖rem x‖ ≤ (M₁ * M₂ * ‖x - x₀‖) * |x - x₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
          simpa [Real.norm_eq_abs] using hdiff y (uIoc_subset_uIcc hy)
      simpa [rem, Real.norm_eq_abs, sq, mul_assoc, mul_left_comm] using hint_norm
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.trans_isBigO ?_ (Asymptotics.isBigO_refl (fun x ↦ x - x₀) (𝓝 x₀))
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one,
      Metric.ball_mem_nhds x₀ (div_pos hc (add_pos_of_nonneg_of_pos (mul_nonneg hM₁_nn hM₂_nn)
        zero_lt_one))] with x hx1 hx2
    have hnorm := hrem_bound x hx1
    have hdist : ‖x - x₀‖ < c / (M₁ * M₂ + 1) := by simpa [dist_eq_norm] using hx2
    calc ‖rem x - rem x₀ - (x - x₀) • 0‖ = |rem x| := by simp [rem, Real.norm_eq_abs]
      _ ≤ M₁ * M₂ * ‖x - x₀‖ ^ 2 := hnorm
      _ ≤ (M₁ * M₂ + 1) * ‖x - x₀‖ * ‖x - x₀‖ := by
          have : 0 ≤ ‖x - x₀‖ ^ 2 := sq_nonneg _; nlinarith [norm_nonneg (x - x₀)]
      _ ≤ (M₁ * M₂ + 1) * (c / (M₁ * M₂ + 1)) * ‖x - x₀‖ := by gcongr
      _ = c * ‖x - x₀‖ := by field_simp [(by positivity : M₁ * M₂ + 1 ≠ 0)]
  have heq : (fun x ↦ ∫ y in a..x, K x y * f y) = fun x ↦ G₁ x + G₂ x + rem x := by
    ext x
    have hc₁ : Continuous (fun y ↦ K x y * f y) :=
      (hK.continuous.comp (continuous_const.prodMk continuous_id)).mul hf
    have hc₂ : Continuous (fun y ↦ K x₀ y * f y) :=
      (hK.continuous.comp (continuous_const.prodMk continuous_id)).mul hf
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hc₁.intervalIntegrable a x₀ (μ := volume)) (hc₁.intervalIntegrable x₀ x (μ := volume))
    have hsub := intervalIntegral.integral_sub (hc₁.intervalIntegrable x₀ x (μ := volume))
      (hc₂.intervalIntegrable x₀ x (μ := volume))
    have hmul : ∀ y, K x y * f y - K x₀ y * f y = (K x y - K x₀ y) * f y := fun y ↦ by ring
    simp_rw [hmul] at hsub
    dsimp [G₁, G₂, rem]; linarith
  rw [heq]; exact ((hG₁.fun_add hG₂).fun_add hrem).congr_deriv (by ring)

/-- Derivative of the upper Volterra integral $\int_x^1 K(x, y)\,f(y)\,dy$ for $f$ continuous
and $K$ smooth. -/
theorem hasDerivAt_upperVolterra_fun {K : ℝ → ℝ → ℝ} (hK : ContDiff ℝ ∞ (Function.uncurry K))
    {f : ℝ → ℝ} (hf : Continuous f) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ y in x..1, K x y * f y)
      (-(K x₀ x₀ * f x₀) + ∫ y in x₀..1, pderivX K x₀ y * f y) x₀ := by
  have heq : (fun x ↦ ∫ y in x..1, K x y * f y) = fun x ↦ -(∫ y in (1 : ℝ)..x, K x y * f y) :=
    funext fun x ↦ intervalIntegral.integral_symm 1 x
  rw [heq]
  refine (hasDerivAt_volterraKernel_integral hK hf 1 x₀).neg.congr_deriv ?_
  rw [intervalIntegral.integral_symm x₀ 1]; ring

/-- Diagonal derivative $\frac{d}{dx} K(x, x) = K_x(x, x) + K_y(x, x)$ for smooth $K$. -/
theorem hasDerivAt_diag_kernel {K : ℝ → ℝ → ℝ}
    (hK : ContDiff ℝ ∞ (Function.uncurry K)) (x : ℝ) :
    HasDerivAt (fun s ↦ K s s) (pderivX K x x + pderivY K x x) x := by
  let diag : ℝ → ℝ × ℝ := fun s ↦ (s, s)
  let hpair : HasDerivAt diag ((1 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_id' x)
  have hKfd : HasFDerivAt (Function.uncurry K) (fderiv ℝ (Function.uncurry K) (x, x)) (diag x) :=
    (hK.differentiable (by simp) (x, x)).hasFDerivAt
  have hf : HasFDerivAt (fun s ↦ Function.uncurry K (diag s))
      ((fderiv ℝ (Function.uncurry K) (x, x)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (1 : ℝ)))) x :=
    hKfd.comp x hpair.hasFDerivAt
  have hder : HasDerivAt (fun s ↦ K s s)
      (fderiv ℝ (Function.uncurry K) (x, x) ((1 : ℝ), (1 : ℝ))) x := by
    simpa [diag] using hf.hasDerivAt
  have hvec : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  refine hder.congr_deriv ?_
  rw [hvec, map_add, ← pderivX_eq_fderiv isOpen_univ (by simp) hK.contDiffOn (mem_univ _),
    ← pderivY_eq_fderiv isOpen_univ (by simp) hK.contDiffOn (mem_univ _)]

end VolterraDiff

/-! ### Section 6B: $H^1(0, 1)$ Volterra operators and equivalences -/

section H1Volterra

/-- Pointwise multiplier operator on $L^2(0, 1)$ by a function continuous on $[0, 1]$. -/
def diagMulCLM (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1)) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let M : ℝ := Classical.choose (isCompact_Icc.exists_bound_of_continuousOn ha)
  have hM : ∀ x ∈ Icc (0 : ℝ) 1, ‖a x‖ ≤ M :=
    Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn ha)
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hmem : ∀ u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      MemLp (fun x ↦ a x * u x) 2 volIoo := fun u ↦ by
    refine MemLp.mono' ((Lp.memLp u).norm.const_mul M)
      ((ha.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) |>.mul (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right (hM x (Ioo_subset_Icc_self hx)) (abs_nonneg _)
  refine LinearMap.mkContinuous
    { toFun := fun u ↦ (hmem u).toLp (fun x ↦ a x * u x)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(hmem (u + v)).coeFn_toLp, (hmem u).coeFn_toLp, (hmem v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _)]
          with x huv hu hv hadd1 hadd2
        rw [huv, hadd2, Pi.add_apply, hu, hv, hadd1, Pi.add_apply]; ring
      map_smul' := fun r u ↦ Lp.ext <| by
        filter_upwards [(hmem (r • u)).coeFn_toLp, (hmem u).coeFn_toLp, Lp.coeFn_smul r u,
          Lp.coeFn_smul r ((hmem u).toLp _)] with x hru hu hsm1 hsm2
        rw [RingHom.id_apply, hru, hsm2, Pi.smul_apply, smul_eq_mul, hu, hsm1, Pi.smul_apply,
          smul_eq_mul]; ring }
    M fun u ↦ by
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      calc (eLpNorm (fun x ↦ a x * u x) 2 volIoo).toReal
          ≤ (eLpNorm ((M • u : Lp ℝ 2 volIoo) : ℝ → ℝ) 2 volIoo).toReal := by
            refine ENNReal.toReal_mono (Lp.memLp (M • u)).eLpNorm_ne_top
              (eLpNorm_mono_ae (hmem u).aestronglyMeasurable ?_)
            filter_upwards [ae_restrict_mem measurableSet_Ioo, Lp.coeFn_smul M u] with x hx hsm
            rw [hsm, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
              abs_mul, abs_of_nonneg hM_nn]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hM x (Ioo_subset_Icc_self hx)) (abs_nonneg _)
        _ = M * ‖u‖ := by
            rw [← Lp.norm_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM_nn]

/-- Almost-everywhere evaluation of `diagMulCLM a ha u` on `(0, 1)`. -/
theorem coeFn_diagMulCLM (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (diagMulCLM a ha u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ a x * u x := by
  dsimp only [diagMulCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Weak directional derivative on `(0, 1)` from everywhere-on-`(0, 1)` classical differentiability
of continuous `g, g'`. -/
theorem hasWeakLineDerivOn_Ioo_of_hasDerivAt {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g g' 1 :=
  TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hg.continuousOn.locallyIntegrableOn measurableSet_Ioo)
    (hg'.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (hd x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)

private theorem hasWeakFDerivOn_Ioo_of_hasDerivAt
    {V G : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hV : g =ᵐ[volIoo] (V : ℝ → ℝ)) (hG : g' =ᵐ[volIoo] (G : ℝ → ℝ))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x) :
    TauCeti.HasWeakFDerivOn volume unitIoo (V : ℝ → ℝ) (fun x ↦ innerSL ℝ (G x)) := by
  refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hw := (hasWeakLineDerivOn_Ioo_of_hasDerivAt hg hg' hd).smul_direction v
  simp only [smul_eq_mul, mul_one] at hw
  refine (hw.congr_ae hV).congr_ae_deriv ?_
  filter_upwards [hG] with x hx
  simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

/-- Continuity of $x \mapsto \int_0^x K(x, y)\,f(y)\,dy$ for continuous $K$ and $f$. -/
theorem continuous_lowerVolterra_of_continuous (K : ℝ → ℝ → ℝ)
    (hK : Continuous (Function.uncurry K)) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ ∫ y in (0 : ℝ)..x, K x y * f y) := by
  have heq : (fun x ↦ ∫ y in (0 : ℝ)..x, K x y * f y) =
      fun x ↦ x * ∫ t in (0 : ℝ)..1, K x (t * x) * f (t * x) := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hc := intervalIntegral.integral_comp_mul_left (fun y ↦ K x y * f y) hx0 (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hc
      rw [show (fun t : ℝ ↦ K x (t * x) * f (t * x)) = fun t : ℝ ↦ K x (x * t) * f (x * t) from
        funext fun t ↦ by ring_nf, hc, mul_inv_cancel_left₀ hx0]
  rw [heq]
  exact continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((hK.comp (continuous_fst.prodMk (continuous_snd.mul continuous_fst))).mul
      (hf.comp (continuous_snd.mul continuous_fst))) 0 1)

/-- Continuity of $x \mapsto \int_x^1 K(x, y)\,f(y)\,dy$ for continuous $K$ and $f$. -/
theorem continuous_upperVolterra_of_continuous (K : ℝ → ℝ → ℝ)
    (hK : Continuous (Function.uncurry K)) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ ∫ y in x..1, K x y * f y) := by
  have heq : (fun x ↦ ∫ y in x..1, K x y * f y) =
      fun x ↦ (1 - x) * ∫ t in (0 : ℝ)..1, K x (x + t * (1 - x)) * f (x + t * (1 - x)) := by
    ext x
    by_cases hx1 : x = 1
    · subst hx1; simp
    · have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      have hc :=
        intervalIntegral.integral_comp_mul_add (fun y ↦ K x y * f y) hne x (a := 0) (b := 1)
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hc
      rw [show (fun t : ℝ ↦ K x (x + t * (1 - x)) * f (x + t * (1 - x))) =
          fun t : ℝ ↦ K x ((1 - x) * t + x) * f ((1 - x) * t + x) from
        funext fun t ↦ by ring_nf, hc, mul_inv_cancel_left₀ hne]
  rw [heq]
  exact (continuous_const.sub continuous_id).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hK.comp (continuous_fst.prodMk
        (continuous_fst.add (continuous_snd.mul (continuous_const.sub continuous_fst))))).mul
        (hf.comp (continuous_fst.add
          (continuous_snd.mul (continuous_const.sub continuous_fst))))) 0 1)

private theorem lowerVolterraH1_weak (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (lowerVolterraCLM K hK.continuous (TauCeti.W1p.value u) : ℝ → ℝ)
      (fun x ↦ innerSL ℝ
        ((diagMulCLM (fun x ↦ K x x)
            (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn +
          lowerVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous)
          (TauCeti.W1p.value u) x)) := by
  let ha : ContinuousOn (fun x ↦ K x x) (Icc (0 : ℝ) 1) :=
    (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
  let D_diag := diagMulCLM (fun x ↦ K x x) ha
  let V_dx := lowerVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous
  let T₀ := lowerVolterraCLM K hK.continuous
  let T₁ := D_diag + V_dx
  let uRep : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y)
  have huRep_cont : Continuous uRep :=
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one u).continuous.comp continuous_projIcc
  have huRep_ae : uRep =ᵐ[volIoo] (TauCeti.W1p.value u : ℝ → ℝ) :=
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u).symm
  let g : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, K x y * uRep y
  let g' : ℝ → ℝ := fun x ↦ K x x * uRep x + ∫ y in (0 : ℝ)..x, pderivX K x y * uRep y
  have hg_cont : Continuous g :=
    continuous_lowerVolterra_of_continuous K hK.continuous huRep_cont
  have hg'_cont : Continuous g' :=
    ((hK.continuous.comp (continuous_id.prodMk continuous_id)).mul huRep_cont).add
      (continuous_lowerVolterra_of_continuous (pderivX K) (contDiff_pderivX hK).continuous
        huRep_cont)
  have hg_ae : g =ᵐ[volIoo] (T₀ (TauCeti.W1p.value u) : ℝ → ℝ) := by
    filter_upwards [coeFn_lowerVolterraCLM hK.continuous (TauCeti.W1p.value u),
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo huRep_ae] with y hy_imp hyI
    rw [uIoc_of_le hxI.1.le] at hyI
    rw [hy_imp ⟨hyI.1, hyI.2.trans_lt hxI.2⟩]
  have hg'_ae : g' =ᵐ[volIoo] (T₁ (TauCeti.W1p.value u) : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_add (D_diag (TauCeti.W1p.value u)) (V_dx (TauCeti.W1p.value u)),
      coeFn_diagMulCLM (fun x ↦ K x x) ha (TauCeti.W1p.value u),
      coeFn_lowerVolterraCLM (contDiff_pderivX hK).continuous (TauCeti.W1p.value u),
      huRep_ae, ae_restrict_mem measurableSet_Ioo] with x hadd hdiag hvolt hxu hxI
    dsimp only [T₁, D_diag, V_dx] at hadd hdiag hvolt ⊢
    rw [add_apply, hadd, Pi.add_apply, hdiag, hvolt]
    dsimp [g']; rw [hxu]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo huRep_ae] with y hy_imp hyI
    rw [uIoc_of_le hxI.1.le] at hyI
    rw [hy_imp ⟨hyI.1, hyI.2.trans_lt hxI.2⟩]
  exact hasWeakFDerivOn_Ioo_of_hasDerivAt hg_cont hg'_cont hg_ae hg'_ae
    fun x _ ↦ hasDerivAt_volterraKernel_integral hK huRep_cont 0 x

/-- Lower Volterra bounded linear operator on $H^1(0, 1)$, sending
$u \mapsto (x \mapsto \int_0^x K(x, y)\,u(y)\,dy)$. -/
def lowerVolterraH1CLM (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K)) :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →L[ℝ]
      TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        TauCeti.W1p.mk (lowerVolterraCLM K hK.continuous (TauCeti.W1p.value u))
          ((diagMulCLM (fun x ↦ K x x)
              (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn +
            lowerVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous)
            (TauCeti.W1p.value u))
          (lowerVolterraH1_weak K hK u)
      map_add' := fun u v ↦ by
        apply TauCeti.W1p.ext_value
        conv_lhs =>
          rw [TauCeti.W1p.value_mk, ← TauCeti.W1p.valueL_apply, map_add,
            TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, map_add]
        conv_rhs =>
          rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk]
      map_smul' := fun r u ↦ by
        apply TauCeti.W1p.ext_value
        rw [RingHom.id_apply]
        conv_lhs =>
          rw [TauCeti.W1p.value_mk, ← TauCeti.W1p.valueL_apply, map_smul,
            TauCeti.W1p.valueL_apply, map_smul]
        conv_rhs =>
          rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.value_mk] }
    (‖lowerVolterraCLM K hK.continuous‖ +
      ‖diagMulCLM (fun x ↦ K x x)
          (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn +
        lowerVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous‖)
    fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans ?_
      rw [TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk]
      have h0 : ‖lowerVolterraCLM K hK.continuous (TauCeti.W1p.value u)‖ ≤
          ‖lowerVolterraCLM K hK.continuous‖ * ‖u‖ :=
        ((lowerVolterraCLM K hK.continuous).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le u) (norm_nonneg _))
      have h1 : ‖(diagMulCLM (fun x ↦ K x x)
            (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn +
          lowerVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous)
            (TauCeti.W1p.value u)‖ ≤
          ‖diagMulCLM (fun x ↦ K x x)
            (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn +
          lowerVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous‖ * ‖u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le u) (norm_nonneg _))
      linarith

/-- Value compatibility of `lowerVolterraH1CLM`. -/
theorem value_lowerVolterraH1CLM (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    TauCeti.W1p.value (lowerVolterraH1CLM K hK u) =
      lowerVolterraCLM K hK.continuous (TauCeti.W1p.value u) := by
  dsimp only [lowerVolterraH1CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact TauCeti.W1p.value_mk _ _ _

/-- Gradient compatibility of `lowerVolterraH1CLM`. -/
theorem gradient_lowerVolterraH1CLM_ae (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    (TauCeti.W1p.gradient (lowerVolterraH1CLM K hK u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ K x x * TauCeti.W1p.value u x +
        ∫ y in (0 : ℝ)..x, pderivX K x y * TauCeti.W1p.value u y := by
  dsimp only [lowerVolterraH1CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.W1p.gradient_mk]
  filter_upwards [Lp.coeFn_add (diagMulCLM (fun x ↦ K x x)
        (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
        (TauCeti.W1p.value u))
      (lowerVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous (TauCeti.W1p.value u)),
    coeFn_diagMulCLM (fun x ↦ K x x)
      (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn (TauCeti.W1p.value u),
    coeFn_lowerVolterraCLM (contDiff_pderivX hK).continuous (TauCeti.W1p.value u)]
    with x hadd hdiag hvolt
  rw [add_apply, hadd, Pi.add_apply, hdiag, hvolt]

private theorem upperVolterraH1_weak (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (upperVolterraCLM K hK.continuous (TauCeti.W1p.value u) : ℝ → ℝ)
      (fun x ↦ innerSL ℝ
        ((-diagMulCLM (fun x ↦ K x x)
            (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn +
          upperVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous)
          (TauCeti.W1p.value u) x)) := by
  let ha : ContinuousOn (fun x ↦ K x x) (Icc (0 : ℝ) 1) :=
    (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
  let D_diag := diagMulCLM (fun x ↦ K x x) ha
  let V_dx := upperVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous
  let T₀ := upperVolterraCLM K hK.continuous
  let T₁ := -D_diag + V_dx
  let uRep : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y)
  have huRep_cont : Continuous uRep :=
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one u).continuous.comp continuous_projIcc
  have huRep_ae : uRep =ᵐ[volIoo] (TauCeti.W1p.value u : ℝ → ℝ) :=
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u).symm
  let g : ℝ → ℝ := fun x ↦ ∫ y in x..1, K x y * uRep y
  let g' : ℝ → ℝ := fun x ↦ -(K x x * uRep x) + ∫ y in x..1, pderivX K x y * uRep y
  have hg_cont : Continuous g :=
    continuous_upperVolterra_of_continuous K hK.continuous huRep_cont
  have hg'_cont : Continuous g' :=
    ((hK.continuous.comp (continuous_id.prodMk continuous_id)).mul huRep_cont).neg.add
      (continuous_upperVolterra_of_continuous (pderivX K) (contDiff_pderivX hK).continuous
        huRep_cont)
  have hg_ae : g =ᵐ[volIoo] (T₀ (TauCeti.W1p.value u) : ℝ → ℝ) := by
    filter_upwards [coeFn_upperVolterraCLM hK.continuous (TauCeti.W1p.value u),
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo huRep_ae, volume.ae_ne 1] with y hy_imp hy1 hyI
    rw [uIoc_of_le hxI.2.le] at hyI
    rw [hy_imp ⟨hxI.1.trans hyI.1, lt_of_le_of_ne hyI.2 hy1⟩]
  have hg'_ae : g' =ᵐ[volIoo] (T₁ (TauCeti.W1p.value u) : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_add (-(D_diag (TauCeti.W1p.value u))) (V_dx (TauCeti.W1p.value u)),
      Lp.coeFn_neg (D_diag (TauCeti.W1p.value u)),
      coeFn_diagMulCLM (fun x ↦ K x x) ha (TauCeti.W1p.value u),
      coeFn_upperVolterraCLM (contDiff_pderivX hK).continuous (TauCeti.W1p.value u),
      huRep_ae, ae_restrict_mem measurableSet_Ioo] with x hadd hneg hdiag hvolt hxu hxI
    dsimp only [T₁, D_diag, V_dx] at hadd hneg hdiag hvolt ⊢
    rw [add_apply, neg_apply, hadd, Pi.add_apply, hneg, Pi.neg_apply, hdiag, hvolt]
    dsimp [g']; rw [hxu]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo huRep_ae, volume.ae_ne 1] with y hy_imp hy1 hyI
    rw [uIoc_of_le hxI.2.le] at hyI
    rw [hy_imp ⟨hxI.1.trans hyI.1, lt_of_le_of_ne hyI.2 hy1⟩]
  exact hasWeakFDerivOn_Ioo_of_hasDerivAt hg_cont hg'_cont hg_ae hg'_ae
    fun x _ ↦ hasDerivAt_upperVolterra_fun hK huRep_cont x

/-- Upper Volterra bounded linear operator on $H^1(0, 1)$, sending
$u \mapsto (x \mapsto \int_x^1 K(x, y)\,u(y)\,dy)$. -/
def upperVolterraH1CLM (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K)) :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →L[ℝ]
      TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        TauCeti.W1p.mk (upperVolterraCLM K hK.continuous (TauCeti.W1p.value u))
          ((-diagMulCLM (fun x ↦ K x x)
              (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn +
            upperVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous)
            (TauCeti.W1p.value u))
          (upperVolterraH1_weak K hK u)
      map_add' := fun u v ↦ by
        apply TauCeti.W1p.ext_value
        conv_lhs =>
          rw [TauCeti.W1p.value_mk, ← TauCeti.W1p.valueL_apply, map_add,
            TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, map_add]
        conv_rhs =>
          rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk]
      map_smul' := fun r u ↦ by
        apply TauCeti.W1p.ext_value
        rw [RingHom.id_apply]
        conv_lhs =>
          rw [TauCeti.W1p.value_mk, ← TauCeti.W1p.valueL_apply, map_smul,
            TauCeti.W1p.valueL_apply, map_smul]
        conv_rhs =>
          rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.value_mk] }
    (‖upperVolterraCLM K hK.continuous‖ +
      ‖-diagMulCLM (fun x ↦ K x x)
          (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn +
        upperVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous‖)
    fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans ?_
      rw [TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk]
      have h0 : ‖upperVolterraCLM K hK.continuous (TauCeti.W1p.value u)‖ ≤
          ‖upperVolterraCLM K hK.continuous‖ * ‖u‖ :=
        ((upperVolterraCLM K hK.continuous).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le u) (norm_nonneg _))
      have h1 : ‖(-diagMulCLM (fun x ↦ K x x)
            (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn +
          upperVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous)
            (TauCeti.W1p.value u)‖ ≤
          ‖-diagMulCLM (fun x ↦ K x x)
            (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn +
          upperVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous‖ * ‖u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le u) (norm_nonneg _))
      linarith

/-- Value compatibility of `upperVolterraH1CLM`. -/
theorem value_upperVolterraH1CLM (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    TauCeti.W1p.value (upperVolterraH1CLM K hK u) =
      upperVolterraCLM K hK.continuous (TauCeti.W1p.value u) := by
  dsimp only [upperVolterraH1CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact TauCeti.W1p.value_mk _ _ _

/-- Gradient compatibility of `upperVolterraH1CLM`. -/
theorem gradient_upperVolterraH1CLM_ae (K : ℝ → ℝ → ℝ) (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    (TauCeti.W1p.gradient (upperVolterraH1CLM K hK u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ -(K x x * TauCeti.W1p.value u x) +
        ∫ y in x..1, pderivX K x y * TauCeti.W1p.value u y := by
  dsimp only [upperVolterraH1CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.W1p.gradient_mk]
  filter_upwards [Lp.coeFn_add (-(diagMulCLM (fun x ↦ K x x)
        (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
        (TauCeti.W1p.value u)))
      (upperVolterraCLM (pderivX K) (contDiff_pderivX hK).continuous (TauCeti.W1p.value u)),
    Lp.coeFn_neg (diagMulCLM (fun x ↦ K x x)
      (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
      (TauCeti.W1p.value u)),
    coeFn_diagMulCLM (fun x ↦ K x x)
      (hK.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn (TauCeti.W1p.value u),
    coeFn_upperVolterraCLM (contDiff_pderivX hK).continuous (TauCeti.W1p.value u)]
    with x hadd hneg hdiag hvolt
  rw [add_apply, neg_apply, hadd, Pi.add_apply, hneg, Pi.neg_apply, hdiag, hvolt]

/-- Continuous-representative pointwise evaluation of `lowerVolterraH1CLM K hK u` on `[0, 1]`. -/
theorem intervalRepresentativeL_lowerVolterraH1CLM (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (lowerVolterraH1CLM K hK u) ⟨x, hx⟩ =
      ∫ y in (0 : ℝ)..x,
        K x y * TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y) := by
  let uRep : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y)
  have huRep_cont : Continuous uRep :=
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one u).continuous.comp continuous_projIcc
  let g : ℝ → ℝ := fun s ↦ ∫ y in (0 : ℝ)..s, K s y * uRep y
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuous_lowerVolterra_of_continuous K hK.continuous huRep_cont).continuousOn
  have hae : (TauCeti.W1p.value (lowerVolterraH1CLM K hK u) : ℝ → ℝ) =ᵐ[volIoo] g := by
    rw [value_lowerVolterraH1CLM]
    filter_upwards [coeFn_lowerVolterraCLM hK.continuous (TauCeti.W1p.value u),
      ae_restrict_mem measurableSet_Ioo] with s hs hsI
    rw [hs]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u)]
      with y hy_imp hyI
    rw [uIoc_of_le hsI.1.le] at hyI
    rw [hy_imp ⟨hyI.1, hyI.2.trans_lt hsI.2⟩]
  exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
    (lowerVolterraH1CLM K hK u) hg_cont hae hx

/-- Endpoint value of `lowerVolterraH1CLM K hK u` at $x = 0$ is $0$. -/
theorem intervalRepresentativeL_lowerVolterraH1CLM_zero (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (lowerVolterraH1CLM K hK u)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
  rw [intervalRepresentativeL_lowerVolterraH1CLM K hK u (left_mem_Icc.2 zero_le_one),
    intervalIntegral.integral_same]

/-- Continuous-representative pointwise evaluation of `upperVolterraH1CLM K hK u` on `[0, 1]`. -/
theorem intervalRepresentativeL_upperVolterraH1CLM (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (upperVolterraH1CLM K hK u) ⟨x, hx⟩ =
      ∫ y in x..1,
        K x y * TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y) := by
  let uRep : ℝ → ℝ := fun y ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y)
  have huRep_cont : Continuous uRep :=
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one u).continuous.comp continuous_projIcc
  let g : ℝ → ℝ := fun s ↦ ∫ y in s..1, K s y * uRep y
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuous_upperVolterra_of_continuous K hK.continuous huRep_cont).continuousOn
  have hae : (TauCeti.W1p.value (upperVolterraH1CLM K hK u) : ℝ → ℝ) =ᵐ[volIoo] g := by
    rw [value_upperVolterraH1CLM]
    filter_upwards [coeFn_upperVolterraCLM hK.continuous (TauCeti.W1p.value u),
      ae_restrict_mem measurableSet_Ioo] with s hs hsI
    rw [hs]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_imp_Ioo (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u),
        volume.ae_ne 1]
      with y hy_imp hy1 hyI
    rw [uIoc_of_le hsI.2.le] at hyI
    rw [hy_imp ⟨hsI.1.trans hyI.1, lt_of_le_of_ne hyI.2 hy1⟩]
  exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
    (upperVolterraH1CLM K hK u) hg_cont hae hx

/-- Endpoint value of `upperVolterraH1CLM K hK u` at $x = 1$ is $0$. -/
theorem intervalRepresentativeL_upperVolterraH1CLM_one (K : ℝ → ℝ → ℝ)
    (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (upperVolterraH1CLM K hK u)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by
  rw [intervalRepresentativeL_upperVolterraH1CLM K hK u (right_mem_Icc.2 zero_le_one),
    intervalIntegral.integral_same]

/-- Forward/inverse backstepping continuous linear equivalence on $H^1(0, 1)$. -/
@[expose]
def backsteppingEquivH1 (c : ℝ) :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ≃L[ℝ]
      TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 where
  toLinearEquiv :=
    { toFun := fun u ↦ u - lowerVolterraH1CLM (kernelKa c) (contDiff_kernelKa c) u
      map_add' := fun u v ↦ by rw [map_add]; abel
      map_smul' := fun r u ↦ by rw [map_smul, RingHom.id_apply, smul_sub]
      invFun := fun u ↦ u + lowerVolterraH1CLM (kernelLa c) (contDiff_kernelLa c) u
      left_inv := fun u ↦ by
        apply TauCeti.W1p.ext_value; dsimp only
        have h1 : TauCeti.W1p.value (u - lowerVolterraH1CLM (kernelKa c) (contDiff_kernelKa c) u) =
            TauCeti.W1p.value u -
              lowerVolterraCLM (kernelKa c) (contDiff_kernelKa c).continuous
                (TauCeti.W1p.value u) := by
          rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply, value_lowerVolterraH1CLM]
        rw [← TauCeti.W1p.valueL_apply, map_add, map_sub, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, value_lowerVolterraH1CLM,
          value_lowerVolterraH1CLM, h1]
        exact (backsteppingEquivL2 c).left_inv (TauCeti.W1p.value u)
      right_inv := fun u ↦ by
        apply TauCeti.W1p.ext_value; dsimp only
        have h1 : TauCeti.W1p.value (u + lowerVolterraH1CLM (kernelLa c) (contDiff_kernelLa c) u) =
            TauCeti.W1p.value u +
              lowerVolterraCLM (kernelLa c) (contDiff_kernelLa c).continuous
                (TauCeti.W1p.value u) := by
          rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply, value_lowerVolterraH1CLM]
        rw [← TauCeti.W1p.valueL_apply, map_sub, map_add, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, value_lowerVolterraH1CLM,
          value_lowerVolterraH1CLM, h1]
        exact (backsteppingEquivL2 c).right_inv (TauCeti.W1p.value u) }
  continuous_toFun :=
    (ContinuousLinearMap.id ℝ (TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) -
      lowerVolterraH1CLM (kernelKa c) (contDiff_kernelKa c)).continuous
  continuous_invFun :=
    (ContinuousLinearMap.id ℝ (TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) +
      lowerVolterraH1CLM (kernelLa c) (contDiff_kernelLa c)).continuous

/-- Observer backstepping continuous linear equivalence on $H^1(0, 1)$. -/
@[expose]
def observerBacksteppingEquivH1 (c : ℝ) :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ≃L[ℝ]
      TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 where
  toLinearEquiv :=
    { toFun := fun u ↦ u - upperVolterraH1CLM (kernelKb c) (contDiff_kernelKb c) u
      map_add' := fun u v ↦ by rw [map_add]; abel
      map_smul' := fun r u ↦ by rw [map_smul, RingHom.id_apply, smul_sub]
      invFun := fun u ↦ u + upperVolterraH1CLM (kernelLb c) (contDiff_kernelLb c) u
      left_inv := fun u ↦ by
        apply TauCeti.W1p.ext_value; dsimp only
        have h1 : TauCeti.W1p.value (u - upperVolterraH1CLM (kernelKb c) (contDiff_kernelKb c) u) =
            TauCeti.W1p.value u -
              upperVolterraCLM (kernelKb c) (contDiff_kernelKb c).continuous
                (TauCeti.W1p.value u) := by
          rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply, value_upperVolterraH1CLM]
        rw [← TauCeti.W1p.valueL_apply, map_add, map_sub, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, value_upperVolterraH1CLM,
          value_upperVolterraH1CLM, h1]
        exact (observerBacksteppingEquivL2 c).left_inv (TauCeti.W1p.value u)
      right_inv := fun u ↦ by
        apply TauCeti.W1p.ext_value; dsimp only
        have h1 : TauCeti.W1p.value (u + upperVolterraH1CLM (kernelLb c) (contDiff_kernelLb c) u) =
            TauCeti.W1p.value u +
              upperVolterraCLM (kernelLb c) (contDiff_kernelLb c).continuous
                (TauCeti.W1p.value u) := by
          rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply, value_upperVolterraH1CLM]
        rw [← TauCeti.W1p.valueL_apply, map_sub, map_add, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, value_upperVolterraH1CLM,
          value_upperVolterraH1CLM, h1]
        exact (observerBacksteppingEquivL2 c).right_inv (TauCeti.W1p.value u) }
  continuous_toFun :=
    (ContinuousLinearMap.id ℝ (TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) -
      upperVolterraH1CLM (kernelKb c) (contDiff_kernelKb c)).continuous
  continuous_invFun :=
    (ContinuousLinearMap.id ℝ (TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) +
      upperVolterraH1CLM (kernelLb c) (contDiff_kernelLb c)).continuous

theorem backsteppingEquivH1_apply (c : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    backsteppingEquivH1 c u = u - lowerVolterraH1CLM (kernelKa c) (contDiff_kernelKa c) u := rfl

theorem backsteppingEquivH1_symm_apply (c : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    (backsteppingEquivH1 c).symm u =
      u + lowerVolterraH1CLM (kernelLa c) (contDiff_kernelLa c) u := rfl

theorem observerBacksteppingEquivH1_apply (c : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    observerBacksteppingEquivH1 c u =
      u - upperVolterraH1CLM (kernelKb c) (contDiff_kernelKb c) u := rfl

theorem observerBacksteppingEquivH1_symm_apply (c : ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    (observerBacksteppingEquivH1 c).symm u =
      u + upperVolterraH1CLM (kernelLb c) (contDiff_kernelLb c) u := rfl

end H1Volterra

end Papers.arxiv_2309_00093

end
