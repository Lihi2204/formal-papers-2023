module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.UniversalApproximationExt
public import PaperLib.NumericalAnalysis.TimeIntegration.ForwardEuler
public import Papers.arxiv_2302_00045.TrainingLosses

/-!
# Control-Field Compactness, `L^2(Ω)` Curve Differentiation, and ROM Euler Stability

Preliminary calculus and discretization bridges for error analysis of neural control of parametric
PDE solutions (`arXiv:2302.00045`, Section 3.3.2):

1. Uniform norm, Fréchet-derivative, and Lipschitz bounds `(M_V, L_V)` on `closure Θ` for smooth
   and `Real.tanh`-realized neural control fields `V`.
2. Dominated pointwise-to-`L^2(μ)` continuity and difference-quotient differentiation bridges for
   time-indexed curves in `Lp ℝ 2 μ` and `Lp ℝ 2 (volume.restrict Ω)`.
3. Parameter-space and `L^2(Ω)` reduced-order model (ROM) Forward Euler discretization bounds
   along `eulerControlTrajectory` under discrete subset invariance inside `closure Θ`.

## Main declarations

- **Control-field compactness and Lipschitz bounds**: `exists_pos_norm_bound_of_continuousOn`,
  `exists_pos_controlField_bounds_of_convex`, `exists_pos_controlField_bounds_of_contDiffOn`,
  `exists_pos_controlField_bounds_of_contDiff`,
  `exists_pos_controlField_bounds_realizeEuclid_tanh`.
- **`L^2` curve continuity and differentiation bridge**: `norm_lp_two_sq_eq_integral`,
  `inner_lp_two_eq_integral`, `continuousOn_lp_of_dominated`,
  `continuousOn_lp_of_continuousOn_prod`, `hasDerivWithinAt_lp_of_dominated_slope`,
  `hasDerivWithinAt_lp_of_dominated_deriv`, `hasDerivAt_lp_of_dominated_deriv_Ioo`,
  `hasDerivAt_toLp_of_dominated_deriv`.
- **Forward Euler parameter and `L^2(Ω)` ROM discretization bounds**:
  `norm_eulerControlTrajectory_sub_le`, `norm_eulerControlTrajectory_exact_init_sub_le`,
  `norm_toLp_sub_le_mul_sqrt_volume`, `norm_toLp_sub_le_mul_sqrt_volume_of_grad_le`,
  `norm_toLp_eulerControlTrajectory_sub_le_of_lipschitz`,
  `norm_toLp_eulerControlTrajectory_sub_le`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Section 3.3.2 (`\label{subsubsec:nonlinear-error}`, `\eqref{eq:MV}`):
  `exists_pos_norm_bound_of_continuousOn`, `exists_pos_controlField_bounds_of_convex`,
  `exists_pos_controlField_bounds_of_contDiffOn`, `exists_pos_controlField_bounds_of_contDiff`,
  `exists_pos_controlField_bounds_realizeEuclid_tanh`.
- Section 3.3.2 (`\eqref{eq:dD}`–`\eqref{eq:IJ}`): `norm_lp_two_sq_eq_integral`,
  `inner_lp_two_eq_integral`, `continuousOn_lp_of_dominated`,
  `continuousOn_lp_of_continuousOn_prod`, `hasDerivWithinAt_lp_of_dominated_slope`,
  `hasDerivWithinAt_lp_of_dominated_deriv`, `hasDerivAt_lp_of_dominated_deriv_Ioo`,
  `hasDerivAt_toLp_of_dominated_deriv`.
- Corollary 3.7 (`\label{cor:ode-numerical-approx-error}`, `\eqref{eq:uhatttheta-utheta-L2}`,
  `\eqref{eq:theta-ode-error}`): `norm_eulerControlTrajectory_sub_le`,
  `norm_eulerControlTrajectory_exact_init_sub_le`, `norm_toLp_sub_le_mul_sqrt_volume`,
  `norm_toLp_sub_le_mul_sqrt_volume_of_grad_le`,
  `norm_toLp_eulerControlTrajectory_sub_le_of_lipschitz`,
  `norm_toLp_eulerControlTrajectory_sub_le`.

## Formalization Notes

See `README.md#formalization-notes`: in `\label{cor:ode-numerical-approx-error}`
(`\eqref{eq:uhatttheta-utheta-L2}`), the Forward Euler ROM discretization bound requires discrete
subset invariance inside `closure Θ` and scales with `L_u * √|Ω|` rather than `L_V * |Ω|`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Bornology Filter InnerProductSpace MeasureTheory Metric NumericalAnalysis Set TauCeti
  TauCeti.PDE TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Real RealInnerProductSpace Topology

/-! ### 1. Compactness and Lipschitz Bounds for Smooth Control Fields -/

section ControlFieldBounds

/-- On any bounded parameter set `Θ ⊆ EuclideanSpace ℝ (Fin m)`, every vector-valued map `V`
continuous on `closure Θ` admits a strictly positive uniform norm bound `M_V > 0` on `closure Θ`. -/
theorem exists_pos_norm_bound_of_continuousOn {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsBounded Θ) {V : EuclideanSpace ℝ (Fin m) → E}
    (hV : ContinuousOn V (closure Θ)) :
    ∃ M_V > 0, ∀ θ ∈ closure Θ, ‖V θ‖ ≤ M_V := by
  obtain ⟨M₀, hM₀⟩ := hΘ.isCompact_closure.exists_bound_of_continuousOn hV
  refine ⟨max M₀ 0 + 1, by positivity, fun θ hθ ↦ ?_⟩
  linarith [hM₀ θ hθ, le_max_left M₀ 0]

/-- On a bounded parameter set `Θ` with convex closure `closure Θ`, if `V` is differentiable at
every point of `closure Θ` with continuous Fréchet derivative on `closure Θ`, there exist
`M_V > 0` and `L_V > 0` bounding `‖V θ‖`, `‖fderiv ℝ V θ‖`, and the Lipschitz constant of `V`
across `closure Θ`. -/
theorem exists_pos_controlField_bounds_of_convex {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsBounded Θ)
    (hconv : Convex ℝ (closure Θ)) {V : EuclideanSpace ℝ (Fin m) → E}
    (hV_diff : ∀ θ ∈ closure Θ, DifferentiableAt ℝ V θ)
    (hV_fderiv : ContinuousOn (fderiv ℝ V) (closure Θ)) :
    ∃ M_V > 0, ∃ L_V > 0,
      (∀ θ ∈ closure Θ, ‖V θ‖ ≤ M_V) ∧ (∀ θ ∈ closure Θ, ‖fderiv ℝ V θ‖ ≤ L_V) ∧
      ∀ θ₁ ∈ closure Θ, ∀ θ₂ ∈ closure Θ, ‖V θ₁ - V θ₂‖ ≤ L_V * ‖θ₁ - θ₂‖ := by
  have hV_cont : ContinuousOn V (closure Θ) :=
    fun θ hθ ↦ (hV_diff θ hθ).continuousAt.continuousWithinAt
  obtain ⟨M_V, hM_pos, hM⟩ := exists_pos_norm_bound_of_continuousOn hΘ hV_cont
  obtain ⟨L_V, hL_pos, hL⟩ := exists_pos_norm_bound_of_continuousOn hΘ hV_fderiv
  exact ⟨M_V, hM_pos, L_V, hL_pos, hM, hL, fun _ hθ₁ _ hθ₂ ↦
    hconv.norm_image_sub_le_of_norm_fderiv_le hV_diff hL hθ₂ hθ₁⟩

/-- On a bounded parameter set `Θ` with convex closure `closure Θ`, if `V` is `C^1` on an open
neighborhood `U` of `closure Θ`, there exist `M_V > 0` and `L_V > 0` bounding `‖V θ‖`,
`‖fderiv ℝ V θ‖`, and the Lipschitz constant of `V` across `closure Θ`. -/
theorem exists_pos_controlField_bounds_of_contDiffOn {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Θ U : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsBounded Θ)
    (hconv : Convex ℝ (closure Θ)) (hU_open : IsOpen U) (hsub : closure Θ ⊆ U)
    {V : EuclideanSpace ℝ (Fin m) → E} (hV : ContDiffOn ℝ 1 V U) :
    ∃ M_V > 0, ∃ L_V > 0,
      (∀ θ ∈ closure Θ, ‖V θ‖ ≤ M_V) ∧ (∀ θ ∈ closure Θ, ‖fderiv ℝ V θ‖ ≤ L_V) ∧
      ∀ θ₁ ∈ closure Θ, ∀ θ₂ ∈ closure Θ, ‖V θ₁ - V θ₂‖ ≤ L_V * ‖θ₁ - θ₂‖ :=
  exists_pos_controlField_bounds_of_convex hΘ hconv
    (fun _ hθ ↦ (hV.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds (hsub hθ)))
    ((hV.continuousOn_fderiv_of_isOpen hU_open le_rfl).mono hsub)

/-- For any globally `C^1` map `V` and any bounded parameter set `Θ ⊆ EuclideanSpace ℝ (Fin m)`
(without any convexity assumption on `Θ`), there exist `M_V > 0` and `L_V > 0` bounding `‖V θ‖`,
`‖fderiv ℝ V θ‖`, and `‖V θ₁ - V θ₂‖ ≤ L_V * ‖θ₁ - θ₂‖` across `closure Θ`. -/
theorem exists_pos_controlField_bounds_of_contDiff {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsBounded Θ)
    {V : EuclideanSpace ℝ (Fin m) → E} (hV : ContDiff ℝ 1 V) :
    ∃ M_V > 0, ∃ L_V > 0,
      (∀ θ ∈ closure Θ, ‖V θ‖ ≤ M_V) ∧ (∀ θ ∈ closure Θ, ‖fderiv ℝ V θ‖ ≤ L_V) ∧
      ∀ θ₁ ∈ closure Θ, ∀ θ₂ ∈ closure Θ, ‖V θ₁ - V θ₂‖ ≤ L_V * ‖θ₁ - θ₂‖ := by
  obtain ⟨R, hR⟩ := hΘ.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  have hball_conv : Convex ℝ (closure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R)) := by
    rw [IsClosed.closure_eq Metric.isClosed_closedBall]; exact convex_closedBall 0 R
  have hsub : closure Θ ⊆ closure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :=
    hR.trans subset_closure
  obtain ⟨M_V, hM_pos, L_V, hL_pos, hM, hL, hLip⟩ :=
    exists_pos_controlField_bounds_of_convex Metric.isBounded_closedBall hball_conv
      (fun _ _ ↦ (hV.differentiable one_ne_zero).differentiableAt)
      (hV.continuous_fderiv one_ne_zero).continuousOn
  exact ⟨M_V, hM_pos, L_V, hL_pos, fun θ hθ ↦ hM θ (hsub hθ), fun θ hθ ↦ hL θ (hsub hθ),
    fun θ₁ hθ₁ θ₂ hθ₂ ↦ hLip θ₁ (hsub hθ₁) θ₂ (hsub hθ₂)⟩

/-- Every `Real.tanh`-activated feedforward neural control field
`Φ.realizeEuclid Real.tanh hin hout` on a bounded parameter set `Θ ⊆ EuclideanSpace ℝ (Fin m)`
admits strictly positive constants `M_V > 0` and `L_V > 0` bounding its norm, Fréchet derivative
norm, and Lipschitz constant on `closure Θ`. -/
theorem exists_pos_controlField_bounds_realizeEuclid_tanh {m n : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsBounded Θ)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    ∃ M_V > 0, ∃ L_V > 0,
      (∀ θ ∈ closure Θ, ‖Φ.realizeEuclid Real.tanh hin hout θ‖ ≤ M_V) ∧
      (∀ θ ∈ closure Θ, ‖fderiv ℝ (Φ.realizeEuclid Real.tanh hin hout) θ‖ ≤ L_V) ∧
      ∀ θ₁ ∈ closure Θ, ∀ θ₂ ∈ closure Θ,
        ‖Φ.realizeEuclid Real.tanh hin hout θ₁ - Φ.realizeEuclid Real.tanh hin hout θ₂‖ ≤
          L_V * ‖θ₁ - θ₂‖ :=
  exists_pos_controlField_bounds_of_contDiff hΘ (Φ.contDiff_realizeEuclid_tanh hin hout)

end ControlFieldBounds

/-! ### 2. `L^2` Curve Continuity and Differentiation Bridge -/

section LpCurveCalculus

/-- Squared `L^2(μ)` norm identity for an element `f : Lp ℝ 2 μ` represented `μ`-a.e. by `w`. -/
theorem norm_lp_two_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : Lp ℝ 2 μ} {w : X → ℝ} (hf : ⇑f =ᵐ[μ] w) : ‖f‖ ^ 2 = ∫ x, (w x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, sq]

/-- `L^2(μ)` inner-product integral identity for `f, g : Lp ℝ 2 μ` represented `μ`-a.e. by
`w₁, w₂`. -/
theorem inner_lp_two_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : Lp ℝ 2 μ} {w₁ w₂ : X → ℝ} (hf : ⇑f =ᵐ[μ] w₁) (hg : ⇑g =ᵐ[μ] w₂) :
    ⟪f, g⟫_ℝ = ∫ x, w₁ x * w₂ x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x hx₁ hx₂
  simp only [RCLike.inner_apply, conj_trivial, hx₁, hx₂, mul_comm]

private lemma tendsto_norm_zero_of_tendsto_norm_sq_zero {ι E : Type*} {l : Filter ι}
    [SeminormedAddCommGroup E] {g : ι → E} (h : Tendsto (fun s ↦ ‖g s‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun s ↦ ‖g s‖) l (𝓝 0) := by
  have hsqrt : Tendsto (fun s ↦ Real.sqrt (‖g s‖ ^ 2)) l (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Dominated pointwise time-continuity implies `ContinuousOn` in `Lp ℝ 2 μ`. -/
theorem continuousOn_lp_of_dominated {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set ℝ} {W : ℝ → Lp ℝ 2 μ} {w : ℝ → X → ℝ} (hW : ∀ s ∈ S, ⇑(W s) =ᵐ[μ] w s)
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (fun s ↦ w s x) S)
    (hdom : ∃ B : X → ℝ, MemLp B 2 μ ∧ ∀ s ∈ S, ∀ᵐ x ∂μ, |w s x| ≤ B x) :
    ContinuousOn W S := by
  obtain ⟨B, hB_lp, hB⟩ := hdom
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_norm_zero_of_tendsto_norm_sq_zero ?_
  let F : ℝ → X → ℝ := fun s x ↦ (w s x - w t x) ^ 2
  have hF_meas : ∀ᶠ s in 𝓝[S] t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hae : (fun x ↦ (W s x - W t x) ^ 2) =ᵐ[μ] F s := by
      filter_upwards [hW s hs, hW t ht] with x hxs hxt; simp only [F, hxs, hxt]
    exact (((Lp.aestronglyMeasurable (W s)).sub (Lp.aestronglyMeasurable (W t))).pow 2).congr hae
  have h_bound : ∀ᶠ s in 𝓝[S] t, ∀ᵐ x ∂μ, ‖F s x‖ ≤ (2 * |B x|) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hB s hs, hB t ht] with x hxs hxt
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |w s x - w t x| ≤ 2 * |B x| := by
      linarith [abs_sub (w s x) (w t x), le_abs_self (B x)]
    exact (sq_abs (w s x - w t x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
  have h_lim : ∀ᵐ x ∂μ, Tendsto (fun s ↦ F s x) (𝓝[S] t) (𝓝 0) := by
    filter_upwards [hcont] with x hx
    simpa only [F, sub_self, zero_pow two_ne_zero] using
      (((hx t ht).tendsto.sub_const (w t x)).pow 2)
  have htend_int : Tendsto (fun s ↦ ∫ x, F s x ∂μ) (𝓝[S] t) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun x ↦ (2 * |B x|) ^ 2) hF_meas h_bound
        (hB_lp.abs.const_mul 2).integrable_sq h_lim
  refine htend_int.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsub_ae : ⇑(W s - W t) =ᵐ[μ] fun x ↦ w s x - w t x := by
    filter_upwards [Lp.coeFn_sub (W s) (W t), hW s hs, hW t ht] with x hx1 hxs hxt
    rw [hx1, Pi.sub_apply, hxs, hxt]
  exact (norm_lp_two_sq_eq_integral hsub_ae).symm

/-- On a bounded open set `Ω ⊆ EuclideanSpace ℝ (Fin d)`, joint continuity of `w` on
`Set.Icc a b ×ˢ closure Ω` implies `ContinuousOn` of its `Lp ℝ 2 (volume.restrict Ω)` curve on
`Set.Icc a b`. -/
theorem continuousOn_lp_of_continuousOn_prod {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {a b : ℝ}
    {W : ℝ → Lp ℝ 2 (volume.restrict Ω)} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : ∀ s ∈ Set.Icc a b, ⇑(W s) =ᵐ[volume.restrict Ω] w s)
    (hw : ContinuousOn (Function.uncurry w)
      (Set.Icc a b ×ˢ closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ContinuousOn W (Set.Icc a b) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hΩ.isCompact_closure).exists_bound_of_continuousOn hw
  refine continuousOn_lp_of_dominated hW ?_ ⟨fun _ ↦ max M 0, memLp_const (max M 0), ?_⟩
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hw.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, subset_closure hx⟩
  · intro s hs
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hMx : |w s x| ≤ M := by
      simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using
        hM (s, x) ⟨hs, subset_closure hx⟩
    exact hMx.trans (le_max_left M 0)

/-- **Dominated difference-quotient bridge in `Lp ℝ 2 μ`**: if a family `w s` represents `W s` on
`S`, differentiates `μ`-a.e. at `t ∈ S` to `w'`, and has `L^2(μ)`-dominated difference quotients
near `t` within `S \ {t}`, then `HasDerivWithinAt W W' S t` holds in `Lp ℝ 2 μ`. -/
theorem hasDerivWithinAt_lp_of_dominated_slope {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set ℝ} {t : ℝ} (ht : t ∈ S) {W : ℝ → Lp ℝ 2 μ} {W' : Lp ℝ 2 μ}
    {w : ℝ → X → ℝ} {w' : X → ℝ}
    (hW : ∀ s ∈ S, ⇑(W s) =ᵐ[μ] w s) (hW' : ⇑W' =ᵐ[μ] w')
    (hderiv : ∀ᵐ x ∂μ, HasDerivWithinAt (fun s ↦ w s x) (w' x) S t)
    (hdom : ∃ B : X → ℝ, MemLp B 2 μ ∧
      ∀ᶠ s in 𝓝[S \ {t}] t, ∀ᵐ x ∂μ, |w s x - w t x| ≤ B x * |s - t|) :
    HasDerivWithinAt W W' S t := by
  obtain ⟨B, hB_lp, hB⟩ := hdom
  have hw'_lp : MemLp w' 2 μ := (Lp.memLp W').ae_eq hW'
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_norm_zero_of_tendsto_norm_sq_zero ?_
  let F : ℝ → X → ℝ := fun s x ↦ ((s - t)⁻¹ * (w s x - w t x) - w' x) ^ 2
  have hF_meas : ∀ᶠ s in 𝓝[S \ {t}] t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hae : (fun x ↦ ((s - t)⁻¹ * (W s x - W t x) - W' x) ^ 2) =ᵐ[μ] F s := by
      filter_upwards [hW s hs.1, hW t ht, hW'] with x hxs hxt hx'
      simp only [F, hxs, hxt, hx']
    exact (((((Lp.aestronglyMeasurable (W s)).sub (Lp.aestronglyMeasurable (W t))).const_mul
      (s - t)⁻¹).sub (Lp.aestronglyMeasurable W')).pow 2).congr hae
  have h_bound : ∀ᶠ s in 𝓝[S \ {t}] t, ∀ᵐ x ∂μ, ‖F s x‖ ≤ (|B x| + |w' x|) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hB] with s hs hbs
    have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hs.2)
    filter_upwards [hbs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hq : |(s - t)⁻¹ * (w s x - w t x)| ≤ |B x| := by
      rw [abs_mul, abs_inv]
      calc |s - t|⁻¹ * |w s x - w t x|
          ≤ |s - t|⁻¹ * (B x * |s - t|) :=
            mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hst_pos.le)
        _ = B x := by field_simp [hst_pos.ne']
        _ ≤ |B x| := le_abs_self (B x)
    have hsum : |(s - t)⁻¹ * (w s x - w t x) - w' x| ≤ |B x| + |w' x| :=
      (abs_sub _ _).trans (add_le_add hq le_rfl)
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsum 2)
  have h_lim : ∀ᵐ x ∂μ, Tendsto (fun s ↦ F s x) (𝓝[S \ {t}] t) (𝓝 0) := by
    filter_upwards [hderiv] with x hx
    have hsl : Tendsto (fun s ↦ (s - t)⁻¹ * (w s x - w t x) - w' x) (𝓝[S \ {t}] t) (𝓝 0) := by
      simpa only [slope_def_field, div_eq_inv_mul, sub_self] using
        (hasDerivWithinAt_iff_tendsto_slope.mp hx).sub_const (w' x)
    simpa only [F, zero_pow two_ne_zero] using hsl.pow 2
  have htend_int : Tendsto (fun s ↦ ∫ x, F s x ∂μ) (𝓝[S \ {t}] t) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun x ↦ (|B x| + |w' x|) ^ 2) hF_meas
        h_bound (hB_lp.abs.add hw'_lp.abs).integrable_sq h_lim
  refine htend_int.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsl_ae : ⇑(slope W t s - W') =ᵐ[μ] fun x ↦ (s - t)⁻¹ * (w s x - w t x) - w' x := by
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_sub ((s - t)⁻¹ • (W s - W t)) W',
      Lp.coeFn_smul (s - t)⁻¹ (W s - W t), Lp.coeFn_sub (W s) (W t),
      hW s hs.1, hW t ht, hW'] with x hx1 hx2 hx3 hxs hxt hx'
    rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, Pi.sub_apply, hxs, hxt, hx']
  exact (norm_lp_two_sq_eq_integral hsl_ae).symm

/-- **Mean-value `L^2(Ω)` curve derivative on convex time domains**: on any open set
`Ω ⊆ EuclideanSpace ℝ (Fin d)` and convex `S ⊆ ℝ` (such as `Set.Icc 0 T`), pointwise
differentiability `HasDerivWithinAt` on `S` with an `L^2(Ω)`-dominated time derivative yields
`HasDerivWithinAt` in `Lp ℝ 2 (volume.restrict Ω)`. -/
theorem hasDerivWithinAt_lp_of_dominated_deriv {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {S : Set ℝ} (hS : Convex ℝ S) {t : ℝ} (ht : t ∈ S) {W : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    {w w_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : ∀ s ∈ S, ⇑(W s) =ᵐ[volume.restrict Ω] w s) (hw_t : MemLp (w_t t) 2 (volume.restrict Ω))
    (hderiv : ∀ s ∈ S, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      HasDerivWithinAt (fun τ ↦ w τ x) (w_t s x) S s)
    (hdom : ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B 2 (volume.restrict Ω) ∧
      ∀ s ∈ S, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |w_t s x| ≤ B x) :
    HasDerivWithinAt W (hw_t.toLp (w_t t)) S t := by
  obtain ⟨B, hB_lp, hB⟩ := hdom
  refine hasDerivWithinAt_lp_of_dominated_slope ht hW hw_t.coeFn_toLp ?_ ⟨B, hB_lp, ?_⟩
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx; exact hderiv t ht x hx
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simpa only [Real.norm_eq_abs] using
      hS.norm_image_sub_le_of_norm_hasDerivWithin_le (fun τ hτ ↦ hderiv τ hτ x hx)
        (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using hB τ hτ x hx) ht hs.1

/-- **Interior `(a, b)` `L^2(Ω)` curve derivative**: if `w` differentiates pointwise on
`Set.Ioo a b × Ω` to `w_t` with an `L^2(Ω)`-dominated time derivative on `(a, b)`, then `W` has
time derivative `hw_t.toLp (w_t t)` in `Lp ℝ 2 (volume.restrict Ω)` at every `t ∈ Set.Ioo a b`. -/
theorem hasDerivAt_lp_of_dominated_deriv_Ioo {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {a b t : ℝ} (ht : t ∈ Set.Ioo a b) {W : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    {w w_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hW : ∀ s ∈ Set.Ioo a b, ⇑(W s) =ᵐ[volume.restrict Ω] w s)
    (hw_t : MemLp (w_t t) 2 (volume.restrict Ω))
    (hderiv : ∀ s ∈ Set.Ioo a b, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      HasDerivAt (fun τ ↦ w τ x) (w_t s x) s)
    (hdom : ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B 2 (volume.restrict Ω) ∧
      ∀ s ∈ Set.Ioo a b, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |w_t s x| ≤ B x) :
    HasDerivAt W (hw_t.toLp (w_t t)) t :=
  (hasDerivWithinAt_lp_of_dominated_deriv (convex_Ioo a b) ht hW hw_t
    (fun s hs x hx ↦ (hderiv s hs x hx).hasDerivWithinAt) hdom).hasDerivAt
    (Ioo_mem_nhds ht.1 ht.2)

/-- Direct `MemLp.toLp` curve differentiation on `(a, b)` in `Lp ℝ 2 (volume.restrict Ω)`. -/
theorem hasDerivAt_toLp_of_dominated_deriv {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {a b t : ℝ} (ht : t ∈ Set.Ioo a b) {w w_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ s, MemLp (w s) 2 (volume.restrict Ω)) (hw_t : MemLp (w_t t) 2 (volume.restrict Ω))
    (hderiv : ∀ s ∈ Set.Ioo a b, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      HasDerivAt (fun τ ↦ w τ x) (w_t s x) s)
    (hdom : ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, MemLp B 2 (volume.restrict Ω) ∧
      ∀ s ∈ Set.Ioo a b, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |w_t s x| ≤ B x) :
    HasDerivAt (fun s ↦ (hw s).toLp (w s)) (hw_t.toLp (w_t t)) t :=
  hasDerivAt_lp_of_dominated_deriv_Ioo ht (fun s _ ↦ (hw s).coeFn_toLp) hw_t hderiv hdom

end LpCurveCalculus

/-! ### 3. Forward Euler Parameter and `L^2(Ω)` ROM Discretization Bounds -/

section EulerDiscretizationCore

variable {m d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
  {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {θ : ℝ → EuclideanSpace ℝ (Fin m)} {h L_V M_V : ℝ} {n : ℕ}

/-- **Parameter Forward Euler global error bound** for `eulerControlTrajectory` under discrete
subset invariance inside `closure Θ`. -/
theorem norm_eulerControlTrajectory_sub_le (θ₀ : EuclideanSpace ℝ (Fin m)) (hh : 0 ≤ h)
    (hL_V : 0 ≤ L_V) (hθ_mem : ∀ τ ∈ Set.Icc 0 (n * h), θ τ ∈ closure Θ)
    (hθ_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivWithinAt θ (V (θ τ)) (Set.Icc 0 (n * h)) τ)
    (hiter_mem : ∀ k < n, eulerControlTrajectory V h θ₀ k ∈ closure Θ)
    (hM_V : ∀ ζ ∈ closure Θ, ‖V ζ‖ ≤ M_V)
    (hLip_V : ∀ ζ₁ ∈ closure Θ, ∀ ζ₂ ∈ closure Θ, ‖V ζ₁ - V ζ₂‖ ≤ L_V * ‖ζ₁ - ζ₂‖) :
    ‖eulerControlTrajectory V h θ₀ n - θ (n * h)‖ ≤
      Real.exp (L_V * (n * h)) * ‖θ₀ - θ 0‖ + h * M_V / 2 * (Real.exp (L_V * (n * h)) - 1) := by
  rw [eulerControlTrajectory_eq_iterate]
  exact norm_forwardEulerStep_iterate_sub_le_exp θ₀ hh hL_V hθ_mem hθ_ode
    (fun k hk ↦ by rw [← eulerControlTrajectory_eq_iterate]; exact hiter_mem k hk) hM_V hLip_V

/-- **Exact-initial-parameter Forward Euler global error bound** for
`eulerControlTrajectory V h (θ 0)`. -/
theorem norm_eulerControlTrajectory_exact_init_sub_le (hh : 0 ≤ h) (hL_V : 0 ≤ L_V)
    (hθ_mem : ∀ τ ∈ Set.Icc 0 (n * h), θ τ ∈ closure Θ)
    (hθ_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivWithinAt θ (V (θ τ)) (Set.Icc 0 (n * h)) τ)
    (hiter_mem : ∀ k < n, eulerControlTrajectory V h (θ 0) k ∈ closure Θ)
    (hM_V : ∀ ζ ∈ closure Θ, ‖V ζ‖ ≤ M_V)
    (hLip_V : ∀ ζ₁ ∈ closure Θ, ∀ ζ₂ ∈ closure Θ, ‖V ζ₁ - V ζ₂‖ ≤ L_V * ‖ζ₁ - ζ₂‖) :
    ‖eulerControlTrajectory V h (θ 0) n - θ (n * h)‖ ≤
      h * M_V / 2 * (Real.exp (L_V * (n * h)) - 1) := by
  simpa using norm_eulerControlTrajectory_sub_le (θ 0) hh hL_V hθ_mem hθ_ode hiter_mem hM_V hLip_V

/-- **Pointwise-to-`L^2(Ω)` ROM Lipschitz bound**: if `|u θ₁ x - u θ₂ x| ≤ L_u * ‖θ₁ - θ₂‖` across
a bounded open set `Ω`, then
`‖toLp (u θ₁) - toLp (u θ₂)‖ ≤ L_u * √(volume.real Ω) * ‖θ₁ - θ₂‖`. -/
theorem norm_toLp_sub_le_mul_sqrt_volume (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)} {L_u : ℝ} (hL_u : 0 ≤ L_u)
    (hu₁ : MemLp (u θ₁) 2 (volume.restrict Ω)) (hu₂ : MemLp (u θ₂) 2 (volume.restrict Ω))
    (hlip : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |u θ₁ x - u θ₂ x| ≤ L_u * ‖θ₁ - θ₂‖) :
    ‖hu₁.toLp (u θ₁) - hu₂.toLp (u θ₂)‖ ≤
      L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖θ₁ - θ₂‖ := by
  let C : ℝ := L_u * ‖θ₁ - θ₂‖
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hsub_ae : ⇑(hu₁.toLp (u θ₁) - hu₂.toLp (u θ₂)) =ᵐ[volume.restrict Ω]
      fun x ↦ u θ₁ x - u θ₂ x := by
    filter_upwards [Lp.coeFn_sub (hu₁.toLp (u θ₁)) (hu₂.toLp (u θ₂)),
      hu₁.coeFn_toLp, hu₂.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  have hint_le : ∫ x in Ω, (u θ₁ x - u θ₂ x) ^ 2 ≤
      (L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖θ₁ - θ₂‖) ^ 2 := by
    calc ∫ x in Ω, (u θ₁ x - u θ₂ x) ^ 2
        ≤ ∫ _x in Ω, C ^ 2 := by
          refine integral_mono_ae (hu₁.sub hu₂).integrable_sq (integrable_const (C ^ 2)) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hlip x hx) 2)
      _ = volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * C ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
      _ = (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2 * C ^ 2 := by
          rw [Real.sq_sqrt measureReal_nonneg]
      _ = (L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) *
            ‖θ₁ - θ₂‖) ^ 2 := by dsimp only [C]; ring
  have hrhs_nn : 0 ≤ L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) *
      ‖θ₁ - θ₂‖ := mul_nonneg (mul_nonneg hL_u (Real.sqrt_nonneg _)) (norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), norm_lp_two_sq_eq_integral hsub_ae, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hint_le

/-- **Gradient-to-`L^2(Ω)` ROM Lipschitz bound on convex `closure Θ`**: if
`‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ L_u` across `closure Θ × Ω` with `Convex ℝ (closure Θ)`, then
`‖toLp (u θ₁) - toLp (u θ₂)‖ ≤ L_u * √(volume.real Ω) * ‖θ₁ - θ₂‖`. -/
theorem norm_toLp_sub_le_mul_sqrt_volume_of_grad_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hconv : Convex ℝ (closure Θ))
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)} (hθ₁ : θ₁ ∈ closure Θ) (hθ₂ : θ₂ ∈ closure Θ)
    {L_u : ℝ} (hL_u : 0 ≤ L_u)
    (hu₁ : MemLp (u θ₁) 2 (volume.restrict Ω)) (hu₂ : MemLp (u θ₂) 2 (volume.restrict Ω))
    (hu_diff : ∀ ζ ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (fun θ' ↦ u θ' x) ζ)
    (hu_grad_le : ∀ ζ ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖spatialGrad (fun θ' ↦ u θ' x) ζ‖ ≤ L_u) :
    ‖hu₁.toLp (u θ₁) - hu₂.toLp (u θ₂)‖ ≤
      L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖θ₁ - θ₂‖ := by
  refine norm_toLp_sub_le_mul_sqrt_volume hΩ hL_u hu₁ hu₂ fun x hx ↦ ?_
  have hfderiv_le : ∀ ζ ∈ closure Θ, ‖fderiv ℝ (fun θ' ↦ u θ' x) ζ‖ ≤ L_u := fun ζ hζ ↦ by
    have heq : ‖fderiv ℝ (fun θ' ↦ u θ' x) ζ‖ = ‖spatialGrad (fun θ' ↦ u θ' x) ζ‖ := by
      rw [spatialGrad_eq_gradient]
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.norm_map _).symm
    rw [heq]; exact hu_grad_le ζ hζ x hx
  simpa only [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_fderiv_le (fun ζ hζ ↦ hu_diff ζ hζ x hx) hfderiv_le hθ₂ hθ₁

/-- **Direct `L^2(Ω)`-Lipschitz ROM Forward Euler discretization bound**. -/
theorem norm_toLp_eulerControlTrajectory_sub_le_of_lipschitz {M_u : ℝ}
    (hh : 0 ≤ h) (hL_V : 0 ≤ L_V) (hM_u : 0 ≤ M_u)
    (hu_lp : ∀ θ' ∈ closure Θ, MemLp (u θ') 2 (volume.restrict Ω))
    (hu_lip : ∀ ζ₁ (hζ₁ : ζ₁ ∈ closure Θ) ζ₂ (hζ₂ : ζ₂ ∈ closure Θ),
      ‖(hu_lp ζ₁ hζ₁).toLp (u ζ₁) - (hu_lp ζ₂ hζ₂).toLp (u ζ₂)‖ ≤ M_u * ‖ζ₁ - ζ₂‖)
    (hθ_mem : ∀ τ ∈ Set.Icc 0 (n * h), θ τ ∈ closure Θ)
    (hθ_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivWithinAt θ (V (θ τ)) (Set.Icc 0 (n * h)) τ)
    (hiter_mem : ∀ k ≤ n, eulerControlTrajectory V h (θ 0) k ∈ closure Θ)
    (hM_V : ∀ ζ ∈ closure Θ, ‖V ζ‖ ≤ M_V)
    (hLip_V : ∀ ζ₁ ∈ closure Θ, ∀ ζ₂ ∈ closure Θ, ‖V ζ₁ - V ζ₂‖ ≤ L_V * ‖ζ₁ - ζ₂‖) :
    ‖(hu_lp (eulerControlTrajectory V h (θ 0) n) (hiter_mem n le_rfl)).toLp
        (u (eulerControlTrajectory V h (θ 0) n)) -
      (hu_lp (θ (n * h)) (hθ_mem (n * h) ⟨mul_nonneg (Nat.cast_nonneg n) hh, le_rfl⟩)).toLp
        (u (θ (n * h)))‖ ≤
      M_u * (h * M_V / 2 * (Real.exp (L_V * (n * h)) - 1)) :=
  (hu_lip _ (hiter_mem n le_rfl) _
    (hθ_mem (n * h) ⟨mul_nonneg (Nat.cast_nonneg n) hh, le_rfl⟩)).trans
    (mul_le_mul_of_nonneg_left
      (norm_eulerControlTrajectory_exact_init_sub_le hh hL_V hθ_mem hθ_ode
        (fun k hk ↦ hiter_mem k hk.le) hM_V hLip_V) hM_u)

/-- **Repaired Forward Euler `L^2(Ω)` ROM discretization bound**: under parameter gradient bound
`‖spatialGrad (fun ζ ↦ u ζ x) θ'‖ ≤ L_u` on convex `closure Θ`, the ROM Forward Euler error is
bounded by `L_u * √(volume.real Ω) * h * M_V / 2 * (exp (L_V * (n * h)) - 1)`. -/
theorem norm_toLp_eulerControlTrajectory_sub_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconv : Convex ℝ (closure Θ)) {L_u : ℝ} (hh : 0 ≤ h) (hL_V : 0 ≤ L_V) (hL_u : 0 ≤ L_u)
    (hu_lp : ∀ θ' ∈ closure Θ, MemLp (u θ') 2 (volume.restrict Ω))
    (hu_param_diff : ∀ ζ ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (fun θ' ↦ u θ' x) ζ)
    (hu_grad_le : ∀ ζ ∈ closure Θ, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖spatialGrad (fun θ' ↦ u θ' x) ζ‖ ≤ L_u)
    (hθ_mem : ∀ τ ∈ Set.Icc 0 (n * h), θ τ ∈ closure Θ)
    (hθ_ode : ∀ τ ∈ Set.Icc 0 (n * h), HasDerivWithinAt θ (V (θ τ)) (Set.Icc 0 (n * h)) τ)
    (hiter_mem : ∀ k ≤ n, eulerControlTrajectory V h (θ 0) k ∈ closure Θ)
    (hM_V : ∀ ζ ∈ closure Θ, ‖V ζ‖ ≤ M_V)
    (hLip_V : ∀ ζ₁ ∈ closure Θ, ∀ ζ₂ ∈ closure Θ, ‖V ζ₁ - V ζ₂‖ ≤ L_V * ‖ζ₁ - ζ₂‖) :
    ‖(hu_lp (eulerControlTrajectory V h (θ 0) n) (hiter_mem n le_rfl)).toLp
        (u (eulerControlTrajectory V h (θ 0) n)) -
      (hu_lp (θ (n * h)) (hθ_mem (n * h) ⟨mul_nonneg (Nat.cast_nonneg n) hh, le_rfl⟩)).toLp
        (u (θ (n * h)))‖ ≤
      L_u * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * h * M_V / 2 *
        (Real.exp (L_V * (n * h)) - 1) :=
  (norm_toLp_eulerControlTrajectory_sub_le_of_lipschitz hh hL_V
    (mul_nonneg hL_u (Real.sqrt_nonneg _)) hu_lp
    (fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ norm_toLp_sub_le_mul_sqrt_volume_of_grad_le hΩ hconv hζ₁ hζ₂ hL_u
      (hu_lp ζ₁ hζ₁) (hu_lp ζ₂ hζ₂) hu_param_diff hu_grad_le)
    hθ_mem hθ_ode hiter_mem hM_V hLip_V).trans_eq (by ring)

end EulerDiscretizationCore

end Papers.arxiv_2302_00045

end
