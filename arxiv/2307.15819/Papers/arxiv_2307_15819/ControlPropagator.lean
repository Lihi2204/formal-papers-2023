module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.AlgebraCalc

/-!
# Two-Parameter Unitary Evolution Propagator and Piecewise Constant Controls

This module constructs the two-parameter unitary evolution propagator `controlPropagator` for
`-\Delta + \langle u(t), P\rangle` on `H^s(\mathbb{R}^N, \mathbb{C})`, establishes its groupoid
composition and strong continuity properties, and proves boundedness, interval integrability,
and right-continuous concatenation closure for piecewise constant controls (`arXiv:2307.15819`,
Sections 2 and 6).

## Main declarations

* `Papers.«arxiv-2307.15819».freePropagator_comp`,
  `Papers.«arxiv-2307.15819».tendsto_freePropagator_apply`: composition and strong continuity of
  the constant-coefficient drift-momentum propagator `\exp(i a \Delta - i \langle b, P \rangle)`.
* `Papers.«arxiv-2307.15819».controlPropagator`,
  `Papers.«arxiv-2307.15819».norm_controlPropagator_apply`,
  `Papers.«arxiv-2307.15819».controlPropagator_self`,
  `Papers.«arxiv-2307.15819».controlPropagator_comp`,
  `Papers.«arxiv-2307.15819».continuousOn_controlPropagator_apply`: two-parameter unitary
  propagator `\exp(i(t-\tau)\Delta - i\langle \int_\tau^t u(r)\,dr, P\rangle)`.
* `Papers.«arxiv-2307.15819».IsPiecewiseConstantOn.exists_bound`,
  `Papers.«arxiv-2307.15819».IsPiecewiseConstantOn.intervalIntegrable`: boundedness and
  integrability of piecewise constant controls.
* `Papers.«arxiv-2307.15819».concatControlHalfOpen`,
  `Papers.«arxiv-2307.15819».IsPiecewiseConstantOn.concatHalfOpen`: right-continuous control
  concatenation preserving `IsPiecewiseConstantOn`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap FourierTransform BesselPotentialSpace ENNReal Topology

namespace Papers.arxiv_2307_15819

theorem driftTransportSymbol_add (N : ℕ) (a₁ a₂ : ℝ) (b₁ b₂ : Fin N → ℝ) (ξ : Space N) :
    driftTransportSymbol N (a₁ + a₂) (b₁ + b₂) ξ =
      driftTransportSymbol N a₁ b₁ ξ + driftTransportSymbol N a₂ b₂ ξ := by
  simp only [driftTransportSymbol_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  ring

theorem freePropagator_comp (N : ℕ) (s a₁ a₂ : ℝ) (b₁ b₂ : Fin N → ℝ) :
    freePropagator N s a₁ b₁ ∘L freePropagator N s a₂ b₂ =
      freePropagator N s (a₁ + a₂) (b₁ + b₂) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  refine BesselPotentialSpace.injective_toLp (E := Space N) (F := ℂ) (s := s) (p := 2) ?_
  rw [ContinuousLinearMap.comp_apply, freePropagator_def, freePropagator_def,
    freePropagator_def, BesselPotentialSpace.toLp_phasePropagator,
    BesselPotentialSpace.toLp_phasePropagator, BesselPotentialSpace.toLp_phasePropagator]
  refine (Lp.fourierTransformₗᵢ (Space N) ℂ).injective (Lp.ext ?_)
  filter_upwards [TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
      (driftTransportSymbol N a₁ b₁) 1
      (TauCeti.phasePropagator ℂ (driftTransportSymbol N a₂ b₂) 1 ψ.toLp),
    TauCeti.coeFn_fourier_phasePropagator (F := ℂ) (driftTransportSymbol N a₂ b₂) 1 ψ.toLp,
    TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
      (driftTransportSymbol N (a₁ + a₂) (b₁ + b₂)) 1 ψ.toLp] with ξ h1 h2 h12
  change (𝓕 (TauCeti.phasePropagator ℂ (driftTransportSymbol N a₁ b₁) 1
      (TauCeti.phasePropagator ℂ (driftTransportSymbol N a₂ b₂) 1 ψ.toLp)) :
      Lp ℂ 2 volume) ξ =
    (𝓕 (TauCeti.phasePropagator ℂ (driftTransportSymbol N (a₁ + a₂) (b₁ + b₂)) 1 ψ.toLp) :
      Lp ℂ 2 volume) ξ
  rw [h1, h2, h12, TauCeti.phaseSymbol_apply, TauCeti.phaseSymbol_apply, TauCeti.phaseSymbol_apply,
    one_mul, one_mul, one_mul, driftTransportSymbol_add, Complex.ofReal_add, add_mul,
    Complex.exp_add, mul_smul]

theorem tendsto_freePropagator_apply (N : ℕ) (s : ℝ) {ι : Type*} {l : Filter ι}
    [IsCountablyGenerated l]
    {a : ι → ℝ} {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀))
    {b : ι → Fin N → ℝ} {b₀ : Fin N → ℝ} (hb : Tendsto b l (𝓝 b₀))
    (ψ : StateSpace N s) :
    Tendsto (fun i ↦ freePropagator N s (a i) (b i) ψ) l (𝓝 (freePropagator N s a₀ b₀ ψ)) := by
  have hL2 : Tendsto (fun i ↦ (freePropagator N s (a i) (b i) ψ).toLp) l
      (𝓝 (freePropagator N s a₀ b₀ ψ).toLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun i ↦
        ∫ ξ : Space N, ‖(𝓕 (freePropagator N s (a i) (b i) ψ).toLp : Lp ℂ 2 volume) ξ -
          (𝓕 (freePropagator N s a₀ b₀ ψ).toLp : Lp ℂ 2 volume) ξ‖ ^ 2) l (𝓝 0) := by
      have hconv : Tendsto (fun i ↦
          ∫ ξ : Space N, ‖(TauCeti.phaseSymbol (driftTransportSymbol N (a i) (b i)) 1 ξ -
            TauCeti.phaseSymbol (driftTransportSymbol N a₀ b₀) 1 ξ) •
              (𝓕 ψ.toLp : Lp ℂ 2 volume) ξ‖ ^ 2) l (𝓝 0) := by
        have hdom : Tendsto (fun i ↦
            ∫ ξ : Space N, ‖(TauCeti.phaseSymbol (driftTransportSymbol N (a i) (b i)) 1 ξ -
              TauCeti.phaseSymbol (driftTransportSymbol N a₀ b₀) 1 ξ) •
                (𝓕 ψ.toLp : Lp ℂ 2 volume) ξ‖ ^ 2) l
            (𝓝 (∫ _ : Space N, (0 : ℝ))) := by
          refine tendsto_integral_filter_of_dominated_convergence (G := ℝ) (l := l)
            (fun ξ ↦ 4 * ‖(𝓕 ψ.toLp : Lp ℂ 2 volume) ξ‖ ^ 2)
            (.of_forall fun i ↦ ?_) (.of_forall fun i ↦ ?_)
            (((Lp.memLp (𝓕 ψ.toLp)).integrable_norm_rpow two_ne_zero
                ENNReal.ofNat_ne_top).const_mul 4
              |>.congr (.of_forall fun ξ ↦ by
                change 4 * ‖(𝓕 ψ.toLp : Lp ℂ 2 volume) ξ‖ ^ (2 : ℝ) =
                  4 * ‖(𝓕 ψ.toLp : Lp ℂ 2 volume) ξ‖ ^ 2
                rw [Real.rpow_two]))
            (.of_forall fun ξ ↦ ?_)
          · exact (((TauCeti.continuous_phaseSymbol (driftTransportSymbol N (a i) (b i)) 1).sub
              (TauCeti.continuous_phaseSymbol (driftTransportSymbol N a₀ b₀)
                1)).aestronglyMeasurable.smul
              (Lp.aestronglyMeasurable (𝓕 ψ.toLp))).norm.pow 2
          · filter_upwards with ξ
            rw [Real.norm_of_nonneg (by positivity), norm_smul, mul_pow]
            have hph : ‖TauCeti.phaseSymbol (driftTransportSymbol N (a i) (b i)) 1 ξ -
                TauCeti.phaseSymbol (driftTransportSymbol N a₀ b₀) 1 ξ‖ ≤ 2 := by
              calc ‖TauCeti.phaseSymbol (driftTransportSymbol N (a i) (b i)) 1 ξ -
                    TauCeti.phaseSymbol (driftTransportSymbol N a₀ b₀) 1 ξ‖
                  ≤ ‖TauCeti.phaseSymbol (driftTransportSymbol N (a i) (b i)) 1 ξ‖ +
                      ‖TauCeti.phaseSymbol (driftTransportSymbol N a₀ b₀) 1 ξ‖ := norm_sub_le _ _
                _ = 1 + 1 := by simp only [TauCeti.phaseSymbol_apply, Complex.norm_exp_ofReal_mul_I]
                _ = 2 := by norm_num
            have hph_sq : ‖TauCeti.phaseSymbol (driftTransportSymbol N (a i) (b i)) 1 ξ -
                TauCeti.phaseSymbol (driftTransportSymbol N a₀ b₀) 1 ξ‖ ^ 2 ≤ 4 := by
              nlinarith [norm_nonneg (TauCeti.phaseSymbol (driftTransportSymbol N (a i) (b i)) 1 ξ -
                TauCeti.phaseSymbol (driftTransportSymbol N a₀ b₀) 1 ξ)]
            exact mul_le_mul_of_nonneg_right hph_sq (sq_nonneg _)
          · have hsum : Tendsto (fun i ↦ ∑ j : Fin N, b i j * ξ j) l
                (𝓝 (∑ j : Fin N, b₀ j * ξ j)) := by
              induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
              | empty => exact tendsto_const_nhds
              | @insert j s hj ih =>
                  simp only [Finset.sum_insert hj]
                  exact (((continuous_apply j).tendsto _).comp hb |>.mul tendsto_const_nhds).add ih
            have hsym : Tendsto (fun i ↦ driftTransportSymbol N (a i) (b i) ξ) l
                (𝓝 (driftTransportSymbol N a₀ b₀ ξ)) := by
              simp only [driftTransportSymbol_apply]
              exact (((tendsto_const_nhds.mul ha).mul tendsto_const_nhds).neg).add
                (tendsto_const_nhds.mul hsum)
            have hph : Tendsto (fun i ↦
                TauCeti.phaseSymbol (driftTransportSymbol N (a i) (b i)) 1 ξ -
                TauCeti.phaseSymbol (driftTransportSymbol N a₀ b₀) 1 ξ) l (𝓝 0) := by
              have hc : Continuous (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) := by fun_prop
              simpa [TauCeti.phaseSymbol_apply] using
                ((hc.tendsto _).comp hsym).sub_const
                  (Complex.exp ((driftTransportSymbol N a₀ b₀ ξ : ℂ) * Complex.I))
            simpa using (hph.smul_const ((𝓕 ψ.toLp : Lp ℂ 2 volume) ξ)).norm.pow 2
        simpa only [integral_zero] using hdom
      refine hconv.congr fun i ↦ (integral_congr_ae ?_).symm
      filter_upwards [TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
          (driftTransportSymbol N (a i) (b i)) 1 ψ.toLp,
        TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
          (driftTransportSymbol N a₀ b₀) 1 ψ.toLp] with ξ h1 h0
      rw [freePropagator_def, freePropagator_def,
        BesselPotentialSpace.toLp_phasePropagator, BesselPotentialSpace.toLp_phasePropagator,
        h1, h0, sub_smul]
    have hnorm : Tendsto (fun i ↦ ‖(𝓕 (freePropagator N s (a i) (b i) ψ).toLp : Lp ℂ 2 volume) -
        (𝓕 (freePropagator N s a₀ b₀ ψ).toLp : Lp ℂ 2 volume)‖) l (𝓝 0) := by
      have hsq' : Tendsto (fun i ↦ ‖(𝓕 (freePropagator N s (a i) (b i) ψ).toLp : Lp ℂ 2 volume) -
          (𝓕 (freePropagator N s a₀ b₀ ψ).toLp : Lp ℂ 2 volume)‖ ^ 2) l (𝓝 0) := by
        refine hsq.congr fun i ↦ ?_
        let d := 𝓕 (freePropagator N s (a i) (b i) ψ).toLp - 𝓕 (freePropagator N s a₀ b₀ ψ).toLp
        have hd : ‖d‖ ^ 2 = ∫ ξ : Space N, ‖(d : Lp ℂ 2 volume) ξ‖ ^ 2 := by
          have hre : ‖d‖ ^ 2 = Complex.re (inner ℂ d d) := by
            simp only [inner_self_eq_norm_sq_to_K]
            norm_cast
          rw [hre, L2.inner_def, ← Complex.reCLM_apply,
            ← Complex.reCLM.integral_comp_comm (L2.integrable_inner d d)]
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
          norm_cast
        refine (hd.trans (integral_congr_ae ?_)).symm
        filter_upwards [Lp.coeFn_sub (𝓕 (freePropagator N s (a i) (b i) ψ).toLp)
          (𝓕 (freePropagator N s a₀ b₀ ψ).toLp)] with ξ hsub
        dsimp only [d]
        rw [hsub, Pi.sub_apply]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq'
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun i ↦ Real.sqrt_sq (norm_nonneg _)
    refine hnorm.congr fun i ↦ ?_
    have hft := (Lp.fourierTransformₗᵢ (Space N) ℂ).norm_map
      ((freePropagator N s (a i) (b i) ψ).toLp - (freePropagator N s a₀ b₀ ψ).toLp)
    rw [map_sub] at hft
    exact hft
  rw [tendsto_iff_norm_sub_tendsto_zero] at hL2 ⊢
  refine hL2.congr fun i ↦ ?_
  rw [← (BesselPotentialSpace.toLpₗᵢ (Space N) ℂ s 2).norm_map, map_sub,
    BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply]

/-- Two-parameter unitary linear propagator
`U(t, \tau) = \exp(i(t-\tau)\Delta - i\langle \int_\tau^t u(r)\,dr, P\rangle)`
on `H^s(\mathbb{R}^N, \mathbb{C})` associated with a control law `ctrl`. -/
@[expose] def controlPropagator (N : ℕ) (s : ℝ) (ctrl : ControlLaw N) (t τ : ℝ) :
    StateSpace N s →L[ℂ] StateSpace N s :=
  freePropagator N s (t - τ) (controlMomentumIntegral N ctrl τ t)

theorem controlPropagator_def (N : ℕ) (s : ℝ) (ctrl : ControlLaw N) (t τ : ℝ) :
    controlPropagator N s ctrl t τ =
      freePropagator N s (t - τ) (controlMomentumIntegral N ctrl τ t) :=
  rfl

@[simp]
theorem norm_controlPropagator_apply (N : ℕ) (s : ℝ) (ctrl : ControlLaw N) (t τ : ℝ)
    (ψ : StateSpace N s) :
    ‖controlPropagator N s ctrl t τ ψ‖ = ‖ψ‖ :=
  norm_freePropagator_apply N s (t - τ) (controlMomentumIntegral N ctrl τ t) ψ

@[simp]
theorem controlPropagator_self (N : ℕ) (s : ℝ) (ctrl : ControlLaw N) (t : ℝ) :
    controlPropagator N s ctrl t t = ContinuousLinearMap.id ℂ (StateSpace N s) := by
  have h0 : controlMomentumIntegral N ctrl t t = 0 := by
    ext j
    simp [controlMomentumIntegral_def]
  rw [controlPropagator, sub_self, h0, freePropagator_zero]

theorem controlPropagator_comp (N : ℕ) (s : ℝ) (ctrl : ControlLaw N) {t r τ : ℝ}
    (hint : ∀ j : Fin N, IntervalIntegrable (fun x ↦ (ctrl x).2 j) volume (min (min t r) τ)
      (max (max t r) τ)) :
    controlPropagator N s ctrl t r ∘L controlPropagator N s ctrl r τ =
      controlPropagator N s ctrl t τ := by
  rw [controlPropagator, controlPropagator, controlPropagator, freePropagator_comp]
  congr 1
  · ring
  · ext j
    simp only [Pi.add_apply, controlMomentumIntegral_def]
    have hmin_le : min (min t r) τ ≤ max (max t r) τ :=
      le_trans (min_le_right _ _) (le_max_right _ _)
    have hτ_mem : τ ∈ uIcc (min (min t r) τ) (max (max t r) τ) := by
      rw [uIcc_of_le hmin_le]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    have hr_mem : r ∈ uIcc (min (min t r) τ) (max (max t r) τ) := by
      rw [uIcc_of_le hmin_le]
      exact ⟨min_le_of_left_le (min_le_right _ _), le_max_of_le_left (le_max_right _ _)⟩
    have ht_mem : t ∈ uIcc (min (min t r) τ) (max (max t r) τ) := by
      rw [uIcc_of_le hmin_le]
      exact ⟨min_le_of_left_le (min_le_left _ _), le_max_of_le_left (le_max_left _ _)⟩
    have hrτ : IntervalIntegrable (fun x ↦ (ctrl x).2 j) volume τ r :=
      (hint j).mono_set (uIcc_subset_uIcc hτ_mem hr_mem)
    have htr : IntervalIntegrable (fun x ↦ (ctrl x).2 j) volume r t :=
      (hint j).mono_set (uIcc_subset_uIcc hr_mem ht_mem)
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hrτ htr

theorem continuousOn_controlPropagator_apply (N : ℕ) (s : ℝ) (ctrl : ControlLaw N) {a b : ℝ}
    (hab : a ≤ b) (hint : ∀ j : Fin N, IntervalIntegrable (fun x ↦ (ctrl x).2 j) volume a b)
    (ψ : StateSpace N s) :
    ContinuousOn (fun p : ℝ × ℝ ↦ controlPropagator N s ctrl p.1 p.2 ψ)
      (Icc a b ×ˢ Icc a b) := by
  intro p₀ hp₀
  have h1 : Tendsto (fun p : ℝ × ℝ ↦ p.1 - p.2) (𝓝[Icc a b ×ˢ Icc a b] p₀) (𝓝 (p₀.1 - p₀.2)) :=
    ((continuous_fst.sub continuous_snd).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun p : ℝ × ℝ ↦ controlMomentumIntegral N ctrl p.2 p.1)
      (𝓝[Icc a b ×ˢ Icc a b] p₀) (𝓝 (controlMomentumIntegral N ctrl p₀.2 p₀.1)) := by
    rw [tendsto_pi_nhds]
    intro j
    have hint_icc : IntegrableOn (fun x ↦ (ctrl x).2 j) (Icc a b) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hint j))
    have hprim := intervalIntegral.continuousOn_primitive_interval (f := fun x ↦ (ctrl x).2 j)
      (μ := volume) (a := a) (b := b) (by rwa [uIcc_of_le hab])
    rw [uIcc_of_le hab] at hprim
    have heq : ∀ p ∈ Icc a b ×ˢ Icc a b,
        controlMomentumIntegral N ctrl p.2 p.1 j =
          (∫ x in a..p.1, (ctrl x).2 j) - (∫ x in a..p.2, (ctrl x).2 j) := by
      intro p hp
      simp only [controlMomentumIntegral_def]
      have h_ap2 : IntervalIntegrable (fun x ↦ (ctrl x).2 j) volume a p.2 :=
        (hint j).mono_set
          (by rw [uIcc_of_le hab, uIcc_of_le hp.2.1]; exact Icc_subset_Icc_right hp.2.2)
      have hp1 : p.1 ∈ uIcc a b := by rw [uIcc_of_le hab]; exact hp.1
      have hp2 : p.2 ∈ uIcc a b := by rw [uIcc_of_le hab]; exact hp.2
      have h_p2p1 : IntervalIntegrable (fun x ↦ (ctrl x).2 j) volume p.2 p.1 :=
        (hint j).mono_set (uIcc_subset_uIcc hp2 hp1)
      linarith [intervalIntegral.integral_add_adjacent_intervals h_ap2 h_p2p1]
    have hlim : Tendsto (fun p : ℝ × ℝ ↦
        (∫ x in a..p.1, (ctrl x).2 j) - (∫ x in a..p.2, (ctrl x).2 j))
        (𝓝[Icc a b ×ˢ Icc a b] p₀)
        (𝓝 ((∫ x in a..p₀.1, (ctrl x).2 j) - (∫ x in a..p₀.2, (ctrl x).2 j))) := by
      refine Tendsto.sub ?_ ?_
      · exact (hprim p₀.1 hp₀.1).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (eventually_mem_nhdsWithin.mono fun _ hp ↦ hp.1))
      · exact (hprim p₀.2 hp₀.2).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (eventually_mem_nhdsWithin.mono fun _ hp ↦ hp.2))
    rw [← heq p₀ hp₀] at hlim
    exact hlim.congr' (eventually_mem_nhdsWithin.mono fun p hp ↦ (heq p hp).symm)
  exact tendsto_freePropagator_apply N s h1 h2 ψ

/-- Any piecewise constant control on `[0, T]` is bounded on `[0, T]`. -/
theorem IsPiecewiseConstantOn.exists_bound {N : ℕ} {T : ℝ} {ctrl : ControlLaw N}
    (hctrl : IsPiecewiseConstantOn N T ctrl) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T,
      |(ctrl t).1| ≤ M ∧ ∀ j : Fin N, |(ctrl t).2 j| ≤ M := by
  obtain ⟨m, t, val, ht0, htm, hmono, hpiece⟩ := hctrl
  let M := |(ctrl 0).1| + (∑ j : Fin N, |(ctrl 0).2 j|) +
    ∑ k : Fin m, (|(val k).1| + ∑ j : Fin N, |(val k).2 j|)
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  refine ⟨M, hM, fun r hr ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hT0 : T = 0 := by rw [← htm, ← ht0]; rfl
    have hr0 : r = 0 := by linarith [hr.1, hr.2]
    subst hT0 hr0
    constructor
    · have hsum0 : 0 ≤ ∑ j : Fin N, |(ctrl 0).2 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsumk : 0 ≤ ∑ k : Fin 0, (|(val k).1| + ∑ j : Fin N, |(val k).2 j|) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp only [M]
      linarith
    · intro j
      have hj_le : |(ctrl 0).2 j| ≤ ∑ i : Fin N, |(ctrl 0).2 i| :=
        Finset.single_le_sum (f := fun i : Fin N ↦ |(ctrl 0).2 i|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hsumk : 0 ≤ ∑ k : Fin 0, (|(val k).1| + ∑ j : Fin N, |(val k).2 j|) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp only [M]
      linarith [abs_nonneg (ctrl 0).1]
  · have hex : ∃ k : Fin m, t k.castSucc ≤ r ∧
        (k.1 + 1 = m → r ≤ t k.succ) ∧ (k.1 + 1 < m → r < t k.succ) := by
      have hset : (Finset.univ.filter fun k : Fin m ↦ t k.castSucc ≤ r).Nonempty :=
        ⟨⟨0, hm⟩, by simpa [ht0] using hr.1⟩
      let k := (Finset.univ.filter fun k : Fin m ↦ t k.castSucc ≤ r).max' hset
      have hk_mem := Finset.max'_mem (Finset.univ.filter fun k : Fin m ↦ t k.castSucc ≤ r) hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
      refine ⟨k, hk_mem, fun hlast ↦ ?_, fun hlt ↦ ?_⟩
      · have hsucc : k.succ = Fin.last m := Fin.ext hlast
        rw [hsucc, htm]
        exact hr.2
      · by_contra hge
        push Not at hge
        let k' : Fin m := ⟨k.1 + 1, hlt⟩
        have hk'_le : k' ≤ k :=
          Finset.le_max' _ k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        exact Nat.not_succ_le_self k.1 hk'_le
    obtain ⟨k, hlo, hhi1, hhi2⟩ := hex
    rw [hpiece k hlo hhi1 hhi2]
    have hk_le : |(val k).1| + ∑ j : Fin N, |(val k).2 j| ≤
        ∑ i : Fin m, (|(val i).1| + ∑ j : Fin N, |(val i).2 j|) :=
      Finset.single_le_sum (f := fun i : Fin m ↦ |(val i).1| + ∑ j : Fin N, |(val i).2 j|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ k)
    have h0_nn : 0 ≤ |(ctrl 0).1| + ∑ j : Fin N, |(ctrl 0).2 j| := by positivity
    constructor
    · have hsum_nn : 0 ≤ ∑ j : Fin N, |(val k).2 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp only [M]
      linarith
    · intro j
      have hj_le : |(val k).2 j| ≤ ∑ i : Fin N, |(val k).2 i| :=
        Finset.single_le_sum (f := fun i : Fin N ↦ |(val k).2 i|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      dsimp only [M]
      linarith [abs_nonneg (val k).1]

theorem IsPiecewiseConstantOn.intervalIntegrable {N : ℕ} {T : ℝ}
    {ctrl : ControlLaw N} (hctrl : IsPiecewiseConstantOn N T ctrl) :
    IntervalIntegrable (fun r ↦ (ctrl r).1) volume 0 T ∧
      ∀ j : Fin N, IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume 0 T := by
  obtain ⟨m, t, val, ht0, htm, hmono, hpiece⟩ := hctrl
  have hsub : ∀ (k : ℕ) (hk : k ≤ m),
      IntervalIntegrable (fun r ↦ (ctrl r).1) volume 0 (t ⟨k, Nat.lt_succ_of_le hk⟩) ∧
      ∀ j : Fin N,
        IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume 0 (t ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k hk
    induction k with
    | zero =>
        have h0 : t ⟨0, Nat.lt_succ_of_le hk⟩ = 0 := ht0
        rw [h0]
        exact ⟨IntervalIntegrable.refl, fun _ ↦ IntervalIntegrable.refl⟩
    | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
        let kf : Fin m := ⟨k, hk⟩
        have hle : t kf.castSucc ≤ t kf.succ := hmono (Fin.castSucc_le_succ kf)
        have hconst : ∀ r ∈ Ioo (t kf.castSucc) (t kf.succ), ctrl r = val kf := fun r hr ↦
          hpiece kf hr.1.le (fun _ ↦ hr.2.le) (fun _ ↦ hr.2)
        have h1 : IntervalIntegrable (fun r ↦ (ctrl r).1) volume (t kf.castSucc) (t kf.succ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
          exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
            (fun r hr ↦ congrArg Prod.fst (hconst r hr).symm) measurableSet_Ioo
        have h2 : ∀ j, IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume
            (t kf.castSucc) (t kf.succ) := by
          intro j
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
          exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
            (fun r hr ↦ congrFun (congrArg Prod.snd (hconst r hr).symm) j) measurableSet_Ioo
        exact ⟨ih1.trans h1, fun j ↦ (ih2 j).trans (h2 j)⟩
  have hfin : (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m := rfl
  have hres := hsub m le_rfl
  rwa [hfin, htm] at hres

/-- Right-continuous control concatenation on `[0, T₁ + T₂]`, equal to `u(t)` for `t < T₁` and
`v(t - T₁)` for `t ≥ T₁`. Agrees with `concatControl` everywhere except possibly at `t = T₁`. -/
def concatControlHalfOpen (N : ℕ) (T₁ : ℝ) (u v : ControlLaw N) : ControlLaw N :=
  fun t ↦ if t < T₁ then u t else v (t - T₁)

theorem concatControlHalfOpen_apply_of_lt {N : ℕ} {T₁ t : ℝ} (ht : t < T₁) (u v : ControlLaw N) :
    concatControlHalfOpen N T₁ u v t = u t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem concatControlHalfOpen_apply_of_ge {N : ℕ} {T₁ t : ℝ} (ht : T₁ ≤ t) (u v : ControlLaw N) :
    concatControlHalfOpen N T₁ u v t = v (t - T₁) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

theorem concatControlHalfOpen_ae_eq_concatControl (N : ℕ) (T₁ : ℝ) (u v : ControlLaw N) :
    concatControlHalfOpen N T₁ u v =ᵐ[volume] concatControl N T₁ u v := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {t : ℝ | ¬ concatControlHalfOpen N T₁ u v t = concatControl N T₁ u v t} ⊆ {T₁} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, concatControlHalfOpen, concatControl_def] at ht
    by_cases hlt : t < T₁
    · simp [hlt, le_of_lt hlt] at ht
    · push Not at hlt
      rcases eq_or_lt_of_le hlt with rfl | hgt
      · exact Set.mem_singleton _
      · simp [not_lt.mpr (le_of_lt hgt), not_le.mpr hgt] at ht
  exact measure_mono_null hsub (measure_singleton T₁)

/-- Concatenation `concatControlHalfOpen` of two piecewise constant controls on `[0, T₁]` and
`[0, T₂]` (`0 < T₂`) is piecewise constant on `[0, T₁ + T₂]`. -/
theorem IsPiecewiseConstantOn.concatHalfOpen {N : ℕ} {T₁ T₂ : ℝ} (hT₂ : 0 < T₂)
    {u v : ControlLaw N} (hu : IsPiecewiseConstantOn N T₁ u) (hv : IsPiecewiseConstantOn N T₂ v) :
    IsPiecewiseConstantOn N (T₁ + T₂) (concatControlHalfOpen N T₁ u v) := by
  obtain ⟨m₁, t₁, val₁, ht₁0, ht₁m, hmono₁, hpiece₁⟩ := hu
  obtain ⟨m₂, t₂, val₂, ht₂0, ht₂m, hmono₂, hpiece₂⟩ := hv
  have hm₂_pos : 0 < m₂ := by
    by_contra hm₂0
    have hm₂ : m₂ = 0 := by omega
    subst hm₂
    have h0 : T₂ = 0 := by rw [← ht₂m, ← ht₂0]; rfl
    linarith
  let t : Fin (m₁ + m₂ + 1) → ℝ := fun i ↦
    if h : i.1 ≤ m₁ then t₁ ⟨i.1, Nat.lt_succ_of_le h⟩
    else T₁ + t₂ ⟨i.1 - m₁, by omega⟩
  let val : Fin (m₁ + m₂) → ℝ × (Fin N → ℝ) := fun k ↦
    if h : k.1 < m₁ then val₁ ⟨k.1, h⟩
    else val₂ ⟨k.1 - m₁, by omega⟩
  refine ⟨m₁ + m₂, t, val, ?_, ?_, ?_, ?_⟩
  · simp [t, ht₁0]
  · have hlast_eq : (Fin.last (m₁ + m₂) : Fin (m₁ + m₂ + 1)) = ⟨m₁ + m₂, Nat.lt_succ_self _⟩ := rfl
    dsimp only [t]
    rw [hlast_eq, dite_eq_right (by dsimp only; omega)]
    have ht2_last : t₂ ⟨m₁ + m₂ - m₁, by omega⟩ = t₂ (Fin.last m₂) :=
      congrArg t₂ (Fin.ext (by simp))
    rw [ht2_last, ht₂m]
  · intro i j hij
    dsimp only [t]
    split_ifs with hi hj hj
    · exact hmono₁ hij
    · have hle1 : t₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ T₁ := by
        rw [← ht₁m]; exact hmono₁ (Fin.le_last _)
      have hge0 : 0 ≤ t₂ ⟨j.1 - m₁, by omega⟩ := by
        rw [← ht₂0]; exact hmono₂ (Fin.zero_le _)
      linarith
    · omega
    · have hsub : (⟨i.1 - m₁, by omega⟩ : Fin (m₂ + 1)) ≤ ⟨j.1 - m₁, by omega⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      linarith [hmono₂ hsub]
  · intro k r hlo hlast hlt
    dsimp only [t, val] at hlo hlast hlt ⊢
    simp only [Fin.val_castSucc, Fin.val_succ] at hlo hlast hlt
    by_cases hk : k.1 < m₁
    · have hk1 : k.1 + 1 ≤ m₁ := by omega
      have hlt_all : k.1 + 1 < m₁ + m₂ := by omega
      rw [dite_eq_left (Nat.le_of_lt hk)] at hlo
      rw [dite_eq_left hk]
      have hlt_r := hlt hlt_all
      rw [dite_eq_left hk1] at hlt_r
      have hr_lt : r < T₁ := by
        have hle1 : t₁ ⟨k.1 + 1, Nat.lt_succ_of_le hk1⟩ ≤ T₁ := by
          rw [← ht₁m]; exact hmono₁ (Fin.le_last _)
        linarith
      rw [concatControlHalfOpen_apply_of_lt hr_lt]
      exact hpiece₁ ⟨k.1, hk⟩ hlo (fun _ ↦ hlt_r.le) (fun _ ↦ hlt_r)
    · by_cases hkm₁ : k.1 = m₁
      · rw [dite_eq_left (by omega)] at hlo
        rw [dite_eq_right hk]
        have hcast_eq : (⟨k.1, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext hkm₁
        rw [hcast_eq, ht₁m] at hlo
        rw [concatControlHalfOpen_apply_of_ge hlo]
        have h0_le : t₂ (⟨0, hm₂_pos⟩ : Fin m₂).castSucc ≤ r - T₁ := by
          have hz : (⟨0, hm₂_pos⟩ : Fin m₂).castSucc = 0 := rfl
          rw [hz, ht₂0]
          linarith
        refine (hpiece₂ ⟨0, hm₂_pos⟩ h0_le
          (fun heq ↦ by
            have heq' : 0 + 1 = m₂ := heq
            have h1 : k.1 + 1 = m₁ + m₂ := by omega
            have hlast_r := hlast h1
            rw [dite_eq_right (by omega)] at hlast_r
            have hidx : (⟨k.1 + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) = (⟨0, hm₂_pos⟩ : Fin m₂).succ :=
              Fin.ext (by simp [hkm₁])
            rw [hidx] at hlast_r
            linarith)
          (fun hlt' ↦ by
            have hlt'' : 0 + 1 < m₂ := hlt'
            have h1 : k.1 + 1 < m₁ + m₂ := by omega
            have hlt_r := hlt h1
            rw [dite_eq_right (by omega)] at hlt_r
            have hidx : (⟨k.1 + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) = (⟨0, hm₂_pos⟩ : Fin m₂).succ :=
              Fin.ext (by simp [hkm₁])
            rw [hidx] at hlt_r
            linarith)).trans (congrArg val₂ (Fin.ext (by simp [hkm₁])))
      · rw [dite_eq_right (by omega)] at hlo
        rw [dite_eq_right hk]
        change T₁ + t₂ (⟨k.1 - m₁, by omega⟩ : Fin m₂).castSucc ≤ r at hlo
        have hge0 : 0 ≤ t₂ (⟨k.1 - m₁, by omega⟩ : Fin m₂).castSucc := by
          rw [← ht₂0]; exact hmono₂ (Fin.zero_le _)
        have hr_ge : T₁ ≤ r := by linarith
        rw [concatControlHalfOpen_apply_of_ge hr_ge]
        exact hpiece₂ ⟨k.1 - m₁, by omega⟩ (by linarith)
          (fun heq ↦ by
            have heq' : (k.1 - m₁) + 1 = m₂ := heq
            have h1 : k.1 + 1 = m₁ + m₂ := by omega
            have hlast_r := hlast h1
            rw [dite_eq_right (by omega)] at hlast_r
            have hidx : (⟨k.1 + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
                (⟨k.1 - m₁, by omega⟩ : Fin m₂).succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [hidx] at hlast_r
            linarith)
          (fun hlt' ↦ by
            have hlt'' : (k.1 - m₁) + 1 < m₂ := hlt'
            have h1 : k.1 + 1 < m₁ + m₂ := by omega
            have hlt_r := hlt h1
            rw [dite_eq_right (by omega)] at hlt_r
            have hidx : (⟨k.1 + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
                (⟨k.1 - m₁, by omega⟩ : Fin m₂).succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [hidx] at hlt_r
            linarith)

end Papers.arxiv_2307_15819
