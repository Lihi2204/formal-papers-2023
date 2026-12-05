module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhe Zhang, Jun Zheng, Guchuan Zhu,
   "Power Tracking Control of Heterogeneous Populations of TCLs with Partially Measured States",
   arXiv:2310.07906 (v1), https://arxiv.org/abs/2310.07906v1, DOI:
   https://doi.org/10.1109/ACCESS.2024.3392511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07906.Conservation
public import Papers.arxiv_2310_07906.ErrorDynamics
public import Papers.arxiv_2310_07906.Nonnegativity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2310_07906.Leibniz

/-!
# Closed-Loop Synthesis of Continuity, Error ODE, FTISS, Conservation, and Non-Negativeness

End-to-end synthesis of Sections 2–4 of Zhang, Zheng, and Zhu (`arXiv:2310.07906v1`):

1. **Continuity and feedback well-definedness (Remark 4.2)**: continuity of the augmented
   output `powerOutput`, tracking error `trackingError`, signed fractional power
   `|e| ^ γ * Real.sign e`, boundary density sum `f₁ (xOver t) t + f₀ (xUnder t) t`, and
   feedback control law `controlLaw` on `(0, ∞)` and `[0, ∞)`.
2. **Closed-loop tracking error dynamics and FTISS bound (Theorems 1–4 combined)**: removal of
   the nonvanishing-denominator hypothesis `f₁ (xOver t) t + f₀ (xUnder t) t ≠ 0` via
   `boundary_sum_pos`, verification of Carathéodory solution regularity for `trackingError`, and
   the full closed-loop well-posedness, mass conservation, nonnegativity, and FTISS bound.

## Main declarations

* `continuousOn_powerOutput_Ici`, `continuousOn_trackingError_Ici`,
  `continuous_abs_rpow_mul_sign`, `continuousOn_boundary_sum_Ici`,
  `continuousOn_controlLaw_Ioi`, `continuousOn_controlLaw_Ici`.
* `closedLoop_error_ode`, `closedLoop_error_ode_of_fluxBCs`,
  `closedLoop_isCaratheodorySol`, `isLocallyEssBounded_errorDisturbance_of_continuousOn`.
* `closedLoop_trackingError_ftiss_bound`, `closedLoop_trackingError_ftiss_bound_of_fluxBCs`.

## Source correspondence

* `TCL_arxiv.tex` (`arXiv:2310.07906v1`):
  - Remark 4.2 (lines 563–565): `continuousOn_controlLaw_Ioi`, `continuousOn_controlLaw_Ici`.
  - Theorems 1–4: `closedLoop_error_ode`,
    `closedLoop_trackingError_ftiss_bound`, `closedLoop_trackingError_ftiss_bound_of_fluxBCs`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_07906

/-! ## 1. Continuity and Well-Definedness of the Feedback Controller (Remark 4.2) -/

section Continuity

/-- Continuity of the augmented power output `powerOutput` on `[0, ∞)`. -/
theorem continuousOn_powerOutput_Ici {p : TCLParams} {xUnder xOver u : ℝ → ℝ}
    {f₀ f₁ : ℝ → ℝ → ℝ} (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁) :
    ContinuousOn (powerOutput p xUnder xOver f₀ f₁) (Set.Ici 0) := by
  have hreg0 := (isSolutionF0Reg_iff p xUnder xOver f₀).mp hf₀
  have hreg1 := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  have hc_a : ContinuousOn (fun t ↦ ∫ x in p.xL..xUnder t, f₀ x t) (Set.Ici 0) :=
    continuousOn_moving_intervalIntegral_Ici continuousOn_const hdb.continuousOn_xUnder
      (fun _ ht ↦ (hdb.xL_lt_xUnder ht).le) hreg0.1.continuousOn_slab
  have hc_b1 : ContinuousOn (fun t ↦ ∫ x in xUnder t..xOver t, f₁ x t) (Set.Ici 0) :=
    continuousOn_moving_intervalIntegral_Ici hdb.continuousOn_xUnder hdb.continuousOn_xOver
      (fun _ ht ↦ (hdb.xUnder_lt_xOver ht).le) hreg1.1.continuousOn_slab
  have hc_c : ContinuousOn (fun t ↦ ∫ x in xOver t..p.xH, f₁ x t) (Set.Ici 0) :=
    continuousOn_moving_intervalIntegral_Ici hdb.continuousOn_xOver continuousOn_const
      (fun _ ht ↦ (hdb.xOver_lt_xH ht).le) hreg1.2.continuousOn_slab
  have htot : ContinuousOn (totalPower p xUnder f₁) (Set.Ici 0) := by
    refine ((continuousOn_const (c := p.P / p.η)).mul (hc_b1.add hc_c)).congr fun t ht ↦ ?_
    have hi1 : IntervalIntegrable (fun x ↦ f₁ x t) volume (xUnder t) (xOver t) :=
      (hreg1.1.continuousOn_Icc ht).intervalIntegrable_of_Icc (hdb.xUnder_lt_xOver ht).le
    have hi2 : IntervalIntegrable (fun x ↦ f₁ x t) volume (xOver t) p.xH :=
      (hreg1.2.continuousOn_Icc ht).intervalIntegrable_of_Icc (hdb.xOver_lt_xH ht).le
    rw [totalPower_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    rfl
  refine ((htot.add ((continuousOn_const (c := p.P / p.η)).mul hc_c)).sub
    ((continuousOn_const (c := p.P / p.η)).mul hc_a)).congr fun t _ ↦ ?_
  rw [powerOutput_def]
  rfl

/-- Continuity of the tracking error `trackingError` on `[0, ∞)` when `yd` is continuous
on `[0, ∞)`. -/
theorem continuousOn_trackingError_Ici {p : TCLParams} {xUnder xOver u yd : ℝ → ℝ}
    {f₀ f₁ : ℝ → ℝ → ℝ} (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hyd : ContinuousOn yd (Set.Ici 0)) :
    ContinuousOn (trackingError p xUnder xOver f₀ f₁ yd) (Set.Ici 0) :=
  ((continuousOn_powerOutput_Ici hdb hf₀ hf₁).sub hyd).congr fun _ _ ↦ trackingError_def ..

/-- Continuity of the signed fractional power `e ↦ |e| ^ γ * Real.sign e` on `ℝ` for
`0 < γ`. -/
theorem continuous_abs_rpow_mul_sign {γ : ℝ} (hγ : 0 < γ) :
    Continuous (fun e : ℝ ↦ |e| ^ γ * Real.sign e) := by
  have hrpow : Continuous (fun e : ℝ ↦ |e| ^ γ) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hγ.le
  rw [continuous_iff_continuousAt]
  intro e₀
  rcases lt_trichotomy e₀ 0 with he | rfl | he
  · have hev : (fun e : ℝ ↦ |e| ^ γ * Real.sign e) =ᶠ[𝓝 e₀] -(fun e : ℝ ↦ |e| ^ γ) := by
      filter_upwards [Iio_mem_nhds he] with e he'
      simp [Real.sign_of_neg he']
    exact hrpow.neg.continuousAt.congr_of_eventuallyEq hev
  · have hlim : Tendsto (fun e : ℝ ↦ |e| ^ γ) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hγ.ne'] using hrpow.continuousAt (x := (0 : ℝ)) |>.tendsto
    have hnorm : ∀ e : ℝ, ‖|e| ^ γ * Real.sign e‖ ≤ |e| ^ γ := fun e ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg e) γ)]
      rcases lt_trichotomy e 0 with h | rfl | h
      · simp [Real.sign_of_neg h]
      · simp [Real.rpow_nonneg le_rfl γ]
      · simp [Real.sign_of_pos h]
    have h0 : |0| ^ γ * Real.sign (0 : ℝ) = 0 := by simp
    rw [ContinuousAt, h0]
    exact squeeze_zero_norm hnorm hlim
  · have hev : (fun e : ℝ ↦ |e| ^ γ * Real.sign e) =ᶠ[𝓝 e₀] fun e ↦ |e| ^ γ := by
      filter_upwards [Ioi_mem_nhds he] with e he'
      simp [Real.sign_of_pos he']
    exact hrpow.continuousAt.congr_of_eventuallyEq hev

/-- Continuity of the boundary density sum `t ↦ f₁ (xOver t) t + f₀ (xUnder t) t` on
`[0, ∞)`. -/
theorem continuousOn_boundary_sum_Ici {p : TCLParams} {xUnder xOver u : ℝ → ℝ}
    {f₀ f₁ : ℝ → ℝ → ℝ} (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁) :
    ContinuousOn (fun t ↦ f₁ (xOver t) t + f₀ (xUnder t) t) (Set.Ici 0) := by
  have hreg0 := (isSolutionF0Reg_iff p xUnder xOver f₀).mp hf₀
  have hreg1 := (isSolutionF1Reg_iff p xUnder xOver f₁).mp hf₁
  have hc1 : ContinuousOn (fun t ↦ f₁ (xOver t) t) (Set.Ici 0) :=
    hreg1.2.continuousOn_slab.comp (hdb.continuousOn_xOver.prodMk continuousOn_id)
      fun t ht ↦ ⟨ht, le_rfl, (hdb.xOver_lt_xH ht).le⟩
  have hc0 : ContinuousOn (fun t ↦ f₀ (xUnder t) t) (Set.Ici 0) :=
    hreg0.1.continuousOn_slab.comp (hdb.continuousOn_xUnder.prodMk continuousOn_id)
      fun t ht ↦ ⟨ht, (hdb.xL_lt_xUnder ht).le, le_rfl⟩
  exact hc1.add hc0

/-- Continuity and well-definedness of `controlLaw` (`TCL_arxiv.tex:563-565`): the feedback
control law has strictly positive denominator and is continuous on `(0, ∞)`. -/
theorem continuousOn_controlLaw_Ioi {p : TCLParams} {k γ : ℝ} (hγ : 0 < γ)
    {xa u xUnder xOver yd yd' : ℝ → ℝ} {g f₀ f₁ : ℝ → ℝ → ℝ}
    {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0)
    (hyd : ContinuousOn yd (Set.Ici 0)) (hyd' : ContinuousOn yd' (Set.Ioi 0)) :
    (∀ t : ℝ, 0 < t → 0 < 2 * (f₁ (xOver t) t + f₀ (xUnder t) t)) ∧
    ContinuousOn (controlLaw p k γ xUnder xOver f₀ f₁
      (trackingError p xUnder xOver f₀ f₁ yd) yd') (Set.Ioi 0) := by
  have hpos := boundary_sum_pos hdb hxa hg hf₀ hf₁ hpde hbc hic hinit
  have hden_pos : ∀ t : ℝ, 0 < t → 0 < 2 * (f₁ (xOver t) t + f₀ (xUnder t) t) :=
    fun t ht ↦ mul_pos two_pos (by linarith [hpos t ht])
  refine ⟨hden_pos, ?_⟩
  have he : ContinuousOn (trackingError p xUnder xOver f₀ f₁ yd) (Set.Ioi 0) :=
    (continuousOn_trackingError_Ici hdb hf₀ hf₁ hyd).mono Set.Ioi_subset_Ici_self
  have hnum : ContinuousOn (fun t ↦
      k * |trackingError p xUnder xOver f₀ f₁ yd t| ^ γ *
        Real.sign (trackingError p xUnder xOver f₀ f₁ yd t) +
      auxControlPhi p yd' t) (Set.Ioi 0) := by
    have h1 := ((continuous_abs_rpow_mul_sign hγ).comp_continuousOn he).const_mul k
    have h2 : ContinuousOn (auxControlPhi p yd') (Set.Ioi 0) :=
      ((continuousOn_const (c := -(p.η / p.P))).mul hyd').congr
        fun t _ ↦ auxControlPhi_def p yd' t
    exact (h1.congr fun t _ ↦ by dsimp only [Function.comp_apply]; ring).add h2
  have hden : ContinuousOn (fun t ↦ 2 * (f₁ (xOver t) t + f₀ (xUnder t) t)) (Set.Ioi 0) :=
    ((continuousOn_boundary_sum_Ici hdb hf₀ hf₁).mono Set.Ioi_subset_Ici_self).const_mul 2
  exact (hnum.div hden fun t ht ↦ (hden_pos t ht).ne').congr fun t _ ↦ controlLaw_def ..

/-- Half-line continuity of `controlLaw` on `[0, ∞)` when `yd'` is continuous on `[0, ∞)` and
the boundary density sum is nonzero at `t = 0`. -/
theorem continuousOn_controlLaw_Ici {p : TCLParams} {k γ : ℝ} (hγ : 0 < γ)
    {xa u xUnder xOver yd yd' : ℝ → ℝ} {g f₀ f₁ : ℝ → ℝ → ℝ}
    {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0)
    (hyd : ContinuousOn yd (Set.Ici 0)) (hyd' : ContinuousOn yd' (Set.Ici 0))
    (h0 : f₁ (xOver 0) 0 + f₀ (xUnder 0) 0 ≠ 0) :
    ContinuousOn (controlLaw p k γ xUnder xOver f₀ f₁
      (trackingError p xUnder xOver f₀ f₁ yd) yd') (Set.Ici 0) := by
  have hpos := boundary_sum_pos hdb hxa hg hf₀ hf₁ hpde hbc hic hinit
  have he := continuousOn_trackingError_Ici hdb hf₀ hf₁ hyd
  have hnum : ContinuousOn (fun t ↦
      k * |trackingError p xUnder xOver f₀ f₁ yd t| ^ γ *
        Real.sign (trackingError p xUnder xOver f₀ f₁ yd t) +
      auxControlPhi p yd' t) (Set.Ici 0) := by
    have h1 := ((continuous_abs_rpow_mul_sign hγ).comp_continuousOn he).const_mul k
    have h2 : ContinuousOn (auxControlPhi p yd') (Set.Ici 0) :=
      ((continuousOn_const (c := -(p.η / p.P))).mul hyd').congr
        fun t _ ↦ auxControlPhi_def p yd' t
    exact (h1.congr fun t _ ↦ by dsimp only [Function.comp_apply]; ring).add h2
  have hden : ContinuousOn (fun t ↦ 2 * (f₁ (xOver t) t + f₀ (xUnder t) t)) (Set.Ici 0) :=
    (continuousOn_boundary_sum_Ici hdb hf₀ hf₁).const_mul 2
  refine (hnum.div hden fun t ht ↦ ?_).congr fun t _ ↦ controlLaw_def ..
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact mul_ne_zero two_ne_zero h0
  · exact (mul_pos two_pos (by linarith [hpos t ht_pos])).ne'

end Continuity

/-! ## 2. Closed-Loop Tracking Error Synthesis and Full Well-Posedness Theorem -/

section Synthesis

/-- Closed-loop tracking error ODE combining `error_ode_of_derivBCs` with `boundary_sum_pos` to
discharge the nonvanishing denominator automatically. -/
theorem closedLoop_error_ode (p : TCLParams) {k γ : ℝ}
    {xa u xUnder xOver yd yd' : ℝ → ℝ} {g f₀ f₁ : ℝ → ℝ → ℝ}
    {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0)
    (hyd : ∀ t : ℝ, 0 < t → HasDerivAt yd (yd' t) t)
    (hctrl : ∀ t : ℝ, 0 < t →
      u t = controlLaw p k γ xUnder xOver f₀ f₁
        (trackingError p xUnder xOver f₀ f₁ yd) yd' t) :
    ∀ t : ℝ, 0 < t →
      HasDerivAt (trackingError p xUnder xOver f₀ f₁ yd)
        (errorRHS p k γ (trackingError p xUnder xOver f₀ f₁ yd t)
          (errorDisturbance p xa xUnder xOver g f₀ f₁ t)) t := by
  have hpos := boundary_sum_pos hdb hxa hg hf₀ hf₁ hpde hbc hic hinit
  exact error_ode_of_derivBCs p hdb hg.continuous hf₀ hf₁ hpde hbc hyd hctrl
    fun t ht ↦ by linarith [hpos t ht]

/-- Closed-loop tracking error ODE under probability-flux boundary conditions
`SatisfiesFluxBCs`. -/
theorem closedLoop_error_ode_of_fluxBCs (p : TCLParams) {k γ : ℝ}
    {xa u xUnder xOver yd yd' : ℝ → ℝ} {g f₀ f₁ : ℝ → ℝ → ℝ}
    {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesFluxBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0)
    (hyd : ∀ t : ℝ, 0 < t → HasDerivAt yd (yd' t) t)
    (hctrl : ∀ t : ℝ, 0 < t →
      u t = controlLaw p k γ xUnder xOver f₀ f₁
        (trackingError p xUnder xOver f₀ f₁ yd) yd' t) :
    ∀ t : ℝ, 0 < t →
      HasDerivAt (trackingError p xUnder xOver f₀ f₁ yd)
        (errorRHS p k γ (trackingError p xUnder xOver f₀ f₁ yd t)
          (errorDisturbance p xa xUnder xOver g f₀ f₁ t)) t :=
  closedLoop_error_ode p hdb hxa hg hf₀ hf₁ hpde
    ((satisfiesFluxBCs_iff_satisfiesDerivBCs p xa u xUnder xOver f₀ f₁).mp hbc)
    hic hinit hyd hctrl

/-- Every continuous disturbance on `[0, ∞)` is locally essentially bounded
(`IsLocallyEssBounded`). -/
theorem isLocallyEssBounded_errorDisturbance_of_continuousOn
    {Γ : ℝ → ℝ} (hΓ : ContinuousOn Γ (Set.Ici 0)) :
    IsLocallyEssBounded Γ :=
  IsLocallyEssBounded.of_continuousOn hΓ

/-- The closed-loop tracking error trajectory `trackingError` is a Carathéodory forward
solution of `errorRHS p k γ` driven by `errorDisturbance` whenever `errorDisturbance` is
locally essentially bounded (`IsLocallyEssBounded`). -/
theorem closedLoop_isCaratheodorySol (p : TCLParams) {k γ : ℝ} (hγ : 0 < γ)
    {xa u xUnder xOver yd yd' : ℝ → ℝ} {g f₀ f₁ : ℝ → ℝ → ℝ}
    {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0)
    (hyd_cont : ContinuousOn yd (Set.Ici 0))
    (hyd : ∀ t : ℝ, 0 < t → HasDerivAt yd (yd' t) t)
    (hctrl : ∀ t : ℝ, 0 < t →
      u t = controlLaw p k γ xUnder xOver f₀ f₁
        (trackingError p xUnder xOver f₀ f₁ yd) yd' t)
    (hΓ : IsLocallyEssBounded (errorDisturbance p xa xUnder xOver g f₀ f₁)) :
    IsCaratheodorySol (errorRHS p k γ)
      (errorDisturbance p xa xUnder xOver g f₀ f₁)
      (trackingError p xUnder xOver f₀ f₁ yd 0)
      (trackingError p xUnder xOver f₀ f₁ yd) := by
  let e : ℝ → ℝ := trackingError p xUnder xOver f₀ f₁ yd
  let Γ : ℝ → ℝ := errorDisturbance p xa xUnder xOver g f₀ f₁
  have he_cont : ContinuousOn e (Set.Ici 0) :=
    continuousOn_trackingError_Ici hdb hf₀ hf₁ hyd_cont
  have hderiv := closedLoop_error_ode p hdb hxa hg hf₀ hf₁ hpde hbc hic hinit hyd hctrl
  have hint_rhs : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t ↦ errorRHS p k γ (e t) (Γ t)) volume 0 T := fun T hT ↦ by
    have h1_cont : ContinuousOn (fun t ↦ -(p.P / p.η) * k * (|e t| ^ γ * Real.sign (e t)))
        (Set.Icc 0 T) :=
      ((continuous_abs_rpow_mul_sign hγ).comp_continuousOn
        (he_cont.mono Set.Icc_subset_Ici_self)).const_mul _
    have h1_int : IntervalIntegrable
        (fun t ↦ -(p.P / p.η) * k * (|e t| ^ γ * Real.sign (e t))) volume 0 T :=
      h1_cont.intervalIntegrable_of_Icc hT
    have h2_int : IntervalIntegrable Γ volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
        ⟨by simp [Real.volume_Icc]⟩
      exact (hΓ.memLp hT).integrable le_top
    exact (h1_int.add h2_int).congr fun t _ ↦ by rw [errorRHS_def]; ring
  rw [isCaratheodorySol_iff]
  refine ⟨rfl, fun T hT ↦ ?_, ?_⟩
  · refine ⟨fun t ↦ errorRHS p k γ (e t) (Γ t), hint_rhs T hT, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
        (he_cont.mono Set.Icc_subset_Ici_self) (fun s hs ↦ hderiv s hs.1)
        (hint_rhs t ht_pos.le)
      exact eq_add_of_sub_eq' hftc.symm
  · rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioi_ae_eq_Ici]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact hderiv t ht

/-- **Full closed-loop TCL population theorem** (`arXiv:2310.07906v1`): under the coupled
Fokker-Planck PDEs, deadband admissibility `(U)`,
flux conditions `(G1)`-`(G3)`, initial data `(F1)` with unit initial mass, strip regularity
`(F2)`-`(F3)`, derivative boundary conditions, and the boundary-measurement feedback law
`controlLaw`:
1. total probability mass equals `1` for all `t ≥ 0`;
2. `f₀ ≥ 0` on `[xL, xOver(t)]` and `f₁ ≥ 0` on `[xUnder(t), xH]` for all `t ≥ 0`;
3. `f₀(xUnder(t), t) + f₁(xOver(t), t) > 0` for all `t > 0`; and
4. there exist comparison functions `β ∈ GKL` and `ϑ ∈ K` such that the tracking error satisfies
   `|e(t)| ≤ β(|e(0)|, t) + ϑ(‖Γ‖_{L^∞(0,t)})` for all `t ≥ 0`. -/
theorem closedLoop_trackingError_ftiss_bound (p : TCLParams) {k γ : ℝ}
    (hk : 0 < k) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {xa u xUnder xOver yd yd' : ℝ → ℝ} {g f₀ f₁ : ℝ → ℝ → ℝ}
    {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0)
    (hmass0 : (∫ x in p.xL..xUnder 0, f0a0 x) + (∫ x in xUnder 0..xOver 0, f0b0 x) +
      (∫ x in xUnder 0..xOver 0, f1b0 x) + (∫ x in xOver 0..p.xH, f1c0 x) = 1)
    (hyd_cont : ContinuousOn yd (Set.Ici 0))
    (hyd : ∀ t : ℝ, 0 < t → HasDerivAt yd (yd' t) t)
    (hctrl : ∀ t : ℝ, 0 < t →
      u t = controlLaw p k γ xUnder xOver f₀ f₁
        (trackingError p xUnder xOver f₀ f₁ yd) yd' t)
    (hΓ : IsLocallyEssBounded (errorDisturbance p xa xUnder xOver g f₀ f₁)) :
    (∀ t : ℝ, 0 ≤ t → totalMass p xUnder xOver f₀ f₁ t = 1) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc p.xL (xOver t), 0 ≤ f₀ x t) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc (xUnder t) p.xH, 0 ≤ f₁ x t) ∧
    (∀ t : ℝ, 0 < t → 0 < f₀ (xUnder t) t + f₁ (xOver t) t) ∧
    ∃ β ϑ, IsGeneralClassKL β ∧ ODE.IsClassK ϑ ∧
      ∀ t : ℝ, 0 ≤ t →
        |trackingError p xUnder xOver f₀ f₁ yd t| ≤
          β |trackingError p xUnder xOver f₀ f₁ yd 0| t +
            ϑ (essSupNorm (errorDisturbance p xa xUnder xOver g f₀ f₁) t) := by
  refine ⟨mass_conservation_of_derivBCs hdb hg.continuous hf₀ hf₁ hpde hbc hic hmass0,
    nonneg_f0 hdb hxa hg hf₀ hpde hbc hic hinit,
    nonneg_f1 hdb hxa hg hf₁ hpde hbc hic hinit,
    boundary_sum_pos hdb hxa hg hf₀ hf₁ hpde hbc hic hinit, ?_⟩
  obtain ⟨β, ϑ, hβ, hϑ, hbound⟩ := (isFTISS_iff).mp (errorDynamics_isFTISS p hk hγ)
  have hsol := closedLoop_isCaratheodorySol p hγ.1 hdb hxa hg hf₀ hf₁ hpde hbc hic hinit
    hyd_cont hyd hctrl hΓ
  refine ⟨β, ϑ, hβ, hϑ, fun t ht ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using hbound _ _ hΓ _ hsol t ht

/-- Full closed-loop TCL population theorem under probability-flux boundary conditions
`SatisfiesFluxBCs`. -/
theorem closedLoop_trackingError_ftiss_bound_of_fluxBCs (p : TCLParams) {k γ : ℝ}
    (hk : 0 < k) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {xa u xUnder xOver yd yd' : ℝ → ℝ} {g f₀ f₁ : ℝ → ℝ → ℝ}
    {f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ}
    (hdb : IsDeadbandCurves p xUnder xOver u)
    (hxa : ContinuousOn xa (Set.Ici 0)) (hg : IsForcedSwitchFlux g)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) (hf₁ : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    (hbc : SatisfiesFluxBCs p xa u xUnder xOver f₀ f₁)
    (hic : SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁)
    (hinit : IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0)
    (hmass0 : (∫ x in p.xL..xUnder 0, f0a0 x) + (∫ x in xUnder 0..xOver 0, f0b0 x) +
      (∫ x in xUnder 0..xOver 0, f1b0 x) + (∫ x in xOver 0..p.xH, f1c0 x) = 1)
    (hyd_cont : ContinuousOn yd (Set.Ici 0))
    (hyd : ∀ t : ℝ, 0 < t → HasDerivAt yd (yd' t) t)
    (hctrl : ∀ t : ℝ, 0 < t →
      u t = controlLaw p k γ xUnder xOver f₀ f₁
        (trackingError p xUnder xOver f₀ f₁ yd) yd' t)
    (hΓ : IsLocallyEssBounded (errorDisturbance p xa xUnder xOver g f₀ f₁)) :
    (∀ t : ℝ, 0 ≤ t → totalMass p xUnder xOver f₀ f₁ t = 1) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc p.xL (xOver t), 0 ≤ f₀ x t) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc (xUnder t) p.xH, 0 ≤ f₁ x t) ∧
    (∀ t : ℝ, 0 < t → 0 < f₀ (xUnder t) t + f₁ (xOver t) t) ∧
    ∃ β ϑ, IsGeneralClassKL β ∧ ODE.IsClassK ϑ ∧
      ∀ t : ℝ, 0 ≤ t →
        |trackingError p xUnder xOver f₀ f₁ yd t| ≤
          β |trackingError p xUnder xOver f₀ f₁ yd 0| t +
            ϑ (essSupNorm (errorDisturbance p xa xUnder xOver g f₀ f₁) t) :=
  closedLoop_trackingError_ftiss_bound p hk hγ hdb hxa hg hf₀ hf₁ hpde
    ((satisfiesFluxBCs_iff_satisfiesDerivBCs p xa u xUnder xOver f₀ f₁).mp hbc)
    hic hinit hmass0 hyd_cont hyd hctrl hΓ

end Synthesis

end Papers.arxiv_2310_07906
