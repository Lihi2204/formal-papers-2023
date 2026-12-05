module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v1),
   https://arxiv.org/abs/2307.02059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.WignerMoyal
public import Papers.arxiv_2307_02059.WignerGaussians
public import Papers.arxiv_2307_02059.DisplacementGaussian
public import Papers.arxiv_2307_02059.SqueezingTrotter
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transfer Fidelities and Joint Non-Vacuity Witnesses

Quantitative state-transfer fidelity evaluation (Sec. 5) and joint intended-domain witnesses for
`arXiv:2307.02059v1`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) (the compiling errata counterexamples reside in `ErrataCounterexamples.lean`):

* **Pure-state and Uhlmann fidelities**: equality of Uhlmann and pure-state fidelity for rank-one
  targets (`uhlmannFidelity_traceClassRankOne_right`), unit upper bound (`pureFidelity_le_one`),
  normalized empirical ensemble average `empiricalAvgState` (repairing the missing `1/M` factor in
  `main.tex:614`, Eq. `(84)`), and Moyal trace evaluation on the vacuum state
  (`pureFidelity_vacuum_eq_moyal`).
* **Exact vacuum transfer fidelities (Sec. 5.1–5.2)**: closed-form vacuum transfer fidelity under
  mixed displacement and real squeezing (`pureFidelity_displace_realSqueeze_vacuum`), pure
  displacement (`exp(-‖α‖²)`), real and complex squeezing (`(cosh γ)⁻¹`, `(cosh ‖z‖)⁻¹`), random
  unitary ensemble averages, and strict improvement of even-step parity and quarter-turn
  decoupling over uncontrolled noise propagation.
* **Joint non-vacuity witnesses**:
  - Finite ergodic shift on `(ZMod 3, uniform)` with `Ergodic (T^[2])`, instantiating
    `ae_tendsto_dispProtocolA_ergodic`, `tendsto_avg_dispProtocolA_ergodic`, and
    `tendsto_wignerOp_squeezeProtocolA_complex_of_altCesaro_zero`, together with a non-Gaussian
    density-state mixture and a strictly positive-definite covariance matrix.
  - Nonzero bounded skew-adjoint `ℤ₄` decoupling operator `witnessSkewOp` instantiating
    `tendsto_finiteGroup_phaseRotZMod_dd_id 2`.
  - Guarded Mellin convergence and nonzero evaluation on `vacuumState`
    (`witness_mellin_realSqueeze_vacuum`), instantiating `mellin_realSqueeze_phase_general`.
  - Guarded 2D log-coordinate Fourier–Laplace integrability and nonzero quadrant evaluation on
    `vacuumState` (`witness_logFourier_realSqueeze_vacuum`), instantiating
    `logCoordFourier_realSqueezeChannel_unit_weight`.

## Main declarations

* `Papers.arxiv_2307_02059.uhlmannFidelity_traceClassRankOne_right`
* `Papers.arxiv_2307_02059.pureFidelity_le_one`, `empiricalAvgState`
* `Papers.arxiv_2307_02059.pureFidelity_displace_realSqueeze_vacuum`
* `Papers.arxiv_2307_02059.pureFidelity_displaceChannel_vacuum`
* `Papers.arxiv_2307_02059.pureFidelity_complexSqueezeChannel_vacuum`
* `Papers.arxiv_2307_02059.pureFidelity_displaceProtocol_const_even_vacuum`
* `Papers.arxiv_2307_02059.pureFidelity_squeezeProtocol_const_even_vacuum`
* `Papers.arxiv_2307_02059.zmod3Shift_ergodic_sq`, `witnessSkewOp`
* `Papers.arxiv_2307_02059.witness_mellin_realSqueeze_vacuum`,
  `Papers.arxiv_2307_02059.witness_logFourier_realSqueeze_vacuum`

## Source correspondence

* `sec:numerical` (`main.tex:587–615`, Eq. `(81)`, Eq. `(84)`):
  `uhlmannFidelity_traceClassRankOne_right`, `uhlmannFidelity_vacuumState`,
  `uhlmannFidelity_vacuumState_self`, `pureFidelity_le_one`, `empiricalAvgState`,
  `isDensityState_empiricalAvgState`, `pureFidelity_empiricalAvgState`.
* `sec:numer-displace`, `sec:numer-squeeze`: `pureFidelity_displaceChannel_vacuum`,
  `pureFidelity_randomUnitaryChannel_displaceOp_vacuum`,
  `pureFidelity_displaceProtocol_const_even_vacuum`, `pureFidelity_displace_noControl_lt_one`,
  `pureFidelity_realSqueezeChannel_vacuum`, `pureFidelity_complexSqueezeChannel_vacuum`,
  `pureFidelity_randomUnitaryChannel_complexSqueezeOp_vacuum`,
  `pureFidelity_squeezeProtocol_const_even_vacuum`, `pureFidelity_realSqueeze_noControl_lt_one`,
  `pureFidelity_displace_realSqueeze_vacuum`.

## Formalization Notes

* `empiricalAvgState` repairs `main.tex:614` Eq. `(84)` (`1/M` factor omitted in
  `∑_{ζ=1}^M ρ_ζ(ℓ)`). All nine compiling errata counterexamples are collected in
  `ErrataCounterexamples.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap SchwartzMap TauCeti
open Compat
open scoped ENNReal InnerProductSpace Matrix Real

/-! ### Uhlmann fidelity, pure-state fidelity, and empirical ensemble average -/

section FidelityRelations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a positive trace-class state `ρ` and any rank-one operator `|ψ⟩⟨ψ|`, Uhlmann fidelity
agrees with `pureFidelity ρ ψ = Re ⟪ψ, ρ ψ⟫_ℂ`. -/
theorem uhlmannFidelity_traceClassRankOne_right {ρ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) (ψ : H) :
    uhlmannFidelity ρ (traceClassRankOne ψ ψ) = pureFidelity ρ ψ := by
  let S : H →L[ℂ] H := CFC.sqrt ρ.toContinuousLinearMap
  let v : H := S ψ
  have hρ_nn : 0 ≤ ρ.toContinuousLinearMap := TauCeti.isTraceClassPositive_iff_nonneg.mp hρ
  have hS_nn : 0 ≤ S := CFC.sqrt_nonneg ρ.toContinuousLinearMap
  have hS_adj : ContinuousLinearMap.adjoint S = S :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hS_nn).isSelfAdjoint.adjoint_eq
  have hS_sq : S ∘L S = ρ.toContinuousLinearMap :=
    CFC.sqrt_mul_sqrt_self ρ.toContinuousLinearMap hρ_nn
  have hconj : S ∘L (traceClassRankOne ψ ψ).toContinuousLinearMap ∘L S =
      InnerProductSpace.rankOne ℂ v v := by
    ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.toContinuousLinearMap_traceClassRankOne, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, map_smul]
    have hinner : ⟪ψ, S x⟫_ℂ = ⟪v, x⟫_ℂ := by
      calc
        ⟪ψ, S x⟫_ℂ = ⟪ψ, ContinuousLinearMap.adjoint S x⟫_ℂ := by rw [hS_adj]
        _ = ⟪S ψ, x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right S ψ x
    rw [hinner]
  have hfid_v : pureFidelity ρ ψ = ‖v‖ ^ 2 := by
    rw [pureFidelity_def, ← hS_sq, ContinuousLinearMap.comp_apply]
    have hinner : ⟪ψ, S v⟫_ℂ = ⟪v, v⟫_ℂ := by
      calc
        ⟪ψ, S v⟫_ℂ = ⟪ψ, ContinuousLinearMap.adjoint S v⟫_ℂ := by rw [hS_adj]
        _ = ⟪S ψ, v⟫_ℂ := ContinuousLinearMap.adjoint_inner_right S ψ v
    rw [hinner, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [uhlmannFidelity_def, hconj, hfid_v]
  by_cases hv : v = 0
  · have hzero : InnerProductSpace.rankOne ℂ v v = 0 := by
      ext x
      simp [hv]
    rw [hzero, CFC.sqrt_zero]
    simp [hv]
  · let B : H →L[ℂ] H := ((‖v‖⁻¹ : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ v v
    have hB_nn : 0 ≤ B := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive]
      exact (InnerProductSpace.isPositive_rankOne_self v).smul_of_nonneg
        (RCLike.ofReal_nonneg.2 (inv_nonneg.mpr (norm_nonneg v)))
    have hB_sq : B * B = InnerProductSpace.rankOne ℂ v v := by
      ext x
      change B (B x) = InnerProductSpace.rankOne ℂ v v x
      simp only [B, smul_apply, InnerProductSpace.rankOne_apply, map_smul, smul_smul,
        inner_self_eq_norm_sq_to_K]
      have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      congr 1
      calc
        ((‖v‖⁻¹ : ℝ) : ℂ) * ⟪v, x⟫_ℂ * (((‖v‖⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2)
            = (((‖v‖ : ℂ)⁻¹ * (‖v‖ : ℂ)) * ((‖v‖ : ℂ)⁻¹ * (‖v‖ : ℂ))) * ⟪v, x⟫_ℂ := by
              rw [Complex.ofReal_inv]; ring
        _ = ⟪v, x⟫_ℂ := by rw [inv_mul_cancel₀ hvn, one_mul, one_mul]
    have hsqrt : CFC.sqrt (InnerProductSpace.rankOne ℂ v v) = B :=
      CFC.sqrt_unique hB_sq hB_nn
    have hnorm : B.nuclearENorm = ENNReal.ofReal ‖v‖ := by
      rw [show B = ((‖v‖⁻¹ : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ v v from rfl,
        ContinuousLinearMap.nuclearENorm_smul, ContinuousLinearMap.nuclearENorm_rankOne]
      have h1 : ‖((‖v‖⁻¹ : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ‖v‖⁻¹ := by
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      rw [h1, ← ofReal_norm, ← ENNReal.ofReal_mul hv_pos.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hv_pos.le), inv_mul_cancel_left₀ hv_pos.ne']
    rw [hsqrt, hnorm, ENNReal.toReal_ofReal (norm_nonneg v)]

/-- Uhlmann fidelity against `vacuumState` equals `pureFidelity ρ vacuumVec` for positive `ρ`. -/
theorem uhlmannFidelity_vacuumState {ρ : TraceClassEnd CVHilbert}
    (hρ : IsTraceClassPositive ρ) :
    uhlmannFidelity ρ vacuumState = pureFidelity ρ vacuumVec := by
  rw [vacuumState_def, uhlmannFidelity_traceClassRankOne_right hρ vacuumVec]

/-- Self-fidelity of the vacuum state equals `1`. -/
theorem uhlmannFidelity_vacuumState_self :
    uhlmannFidelity vacuumState vacuumState = 1 := by
  rw [uhlmannFidelity_vacuumState (TauCeti.isDensityState_iff.mp isDensityState_vacuumState).1,
    vacuumState_def, pureFidelity_self norm_vacuumVec]

/-- For every density state `ρ` and unit vector `ψ`, `0 ≤ pureFidelity ρ ψ ≤ 1`. -/
theorem pureFidelity_le_one {ρ : TraceClassEnd H} (hρ : IsDensityState ρ)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    0 ≤ pureFidelity ρ ψ ∧ pureFidelity ρ ψ ≤ 1 := by
  refine ⟨pureFidelity_nonneg (TauCeti.isDensityState_iff.mp hρ).1 ψ, ?_⟩
  rw [pureFidelity_def]
  calc
    (⟪ψ, ρ.toContinuousLinearMap ψ⟫_ℂ).re
        ≤ ‖⟪ψ, ρ.toContinuousLinearMap ψ⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖ψ‖ * ‖ρ.toContinuousLinearMap ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖ρ.toContinuousLinearMap‖ * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg ψ)
    _ = ‖ρ.toContinuousLinearMap‖ := by rw [hψ]; ring
    _ ≤ ‖ρ‖ := TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le ρ
    _ = 1 := hρ.norm_eq_one

/-- Normalized empirical ensemble average `(1 / M) ∑ i, ρs i` on `TraceClassEnd H`, supplying
the `1 / M` normalization omitted in `main.tex:614`, Eq. `(84)`. -/
def empiricalAvgState (M : ℕ) (ρs : Fin M → TraceClassEnd H) : TraceClassEnd H :=
  ((M : ℂ)⁻¹) • ∑ i : Fin M, ρs i

theorem empiricalAvgState_def (M : ℕ) (ρs : Fin M → TraceClassEnd H) :
    empiricalAvgState M ρs = ((M : ℂ)⁻¹) • ∑ i : Fin M, ρs i :=
  empiricalAvgState.eq_1 M ρs

/-- Trace of `empiricalAvgState M ρs`. -/
theorem traceClassTraceCLM_empiricalAvgState (M : ℕ) (ρs : Fin M → TraceClassEnd H) :
    traceClassTraceCLM ℂ H (empiricalAvgState M ρs) =
      ((M : ℂ)⁻¹) * ∑ i : Fin M, traceClassTraceCLM ℂ H (ρs i) := by
  rw [empiricalAvgState_def, map_smul, map_sum, smul_eq_mul]

/-- Any nonempty empirical average of density states is a density state. -/
theorem isDensityState_empiricalAvgState {M : ℕ} (hM : 0 < M)
    {ρs : Fin M → TraceClassEnd H} (hρ : ∀ i, IsDensityState (ρs i)) :
    IsDensityState (empiricalAvgState M ρs) := by
  rw [TauCeti.isDensityState_iff, empiricalAvgState_def]
  refine ⟨?_, ?_⟩
  · have hsum_pos : IsTraceClassPositive (∑ i : Fin M, ρs i) := by
      refine Finset.sum_induction ρs IsTraceClassPositive
        (fun _ _ ha hb ↦ ha.add hb) TauCeti.isTraceClassPositive_zero
        fun i _ ↦ (TauCeti.isDensityState_iff.mp (hρ i)).1
    have hsmul : ((M : ℂ)⁻¹) • ∑ i : Fin M, ρs i = (M : ℝ)⁻¹ • ∑ i : Fin M, ρs i := by
      rw [← algebraMap_smul ℂ (M : ℝ)⁻¹ (∑ i : Fin M, ρs i), Complex.coe_algebraMap,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hsmul]
    exact hsum_pos.smul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
  · have htr : ∀ i : Fin M, traceClassTraceCLM ℂ H (ρs i) = 1 :=
      fun i ↦ (TauCeti.isDensityState_iff.mp (hρ i)).2
    rw [map_smul, map_sum, smul_eq_mul]
    simp_rw [htr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    exact inv_mul_cancel₀ hMc

/-- Pure-state fidelity is affine on `empiricalAvgState M ρs`. -/
theorem pureFidelity_empiricalAvgState (M : ℕ) (ρs : Fin M → TraceClassEnd H) (ψ : H) :
    pureFidelity (empiricalAvgState M ρs) ψ =
      (M : ℝ)⁻¹ * ∑ i : Fin M, pureFidelity (ρs i) ψ := by
  rw [pureFidelity_def, empiricalAvgState_def,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul]
  have hsum_clm : (∑ i : Fin M, ρs i).toContinuousLinearMap =
      ∑ i : Fin M, (ρs i).toContinuousLinearMap := by
    have hL := map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      (OperatorIdealFamily.traceClass ℂ |>.operatorGauge H H)) ρs Finset.univ
    simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using hL
  rw [hsum_clm, smul_apply, sum_apply, inner_smul_right, inner_sum]
  have hcast : ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.reCLM_apply, map_sum]
  simp only [Complex.reCLM_apply, pureFidelity_def]

end FidelityRelations

/-! ### Exact vacuum transfer fidelities via Moyal trace and Gaussian integration -/

section VacuumTransferFidelity

private lemma traceClassTraceCLM_mulLeft_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) (ρ : TraceClassEnd H) :
    traceClassTraceCLM ℂ H (TauCeti.mulLeftCLM (InnerProductSpace.rankOne ℂ v v) ρ) =
      ⟪v, ρ.toContinuousLinearMap v⟫_ℂ := by
  let L : TraceClassEnd H →L[ℂ] ℂ :=
    (traceClassTraceCLM ℂ H).comp (TauCeti.mulLeftCLM (InnerProductSpace.rankOne ℂ v v))
  let toCLML : TraceClassEnd H →L[ℂ] (H →L[ℂ] H) :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _
  let R : TraceClassEnd H →L[ℂ] ℂ :=
    (innerSL ℂ v).comp ((ContinuousLinearMap.apply ℂ H v).comp toCLML)
  have hL_apply : ∀ σ : TraceClassEnd H,
      L σ = traceClassTraceCLM ℂ H (TauCeti.mulLeftCLM (InnerProductSpace.rankOne ℂ v v) σ) :=
    fun _ ↦ rfl
  have hR_apply : ∀ σ : TraceClassEnd H, R σ = ⟪v, σ.toContinuousLinearMap v⟫_ℂ := fun σ ↦ by
    simp [R, toCLML, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
  rw [← hL_apply ρ, ← hR_apply ρ]
  have hrank : ∀ x y : H, L (traceClassRankOne x y) = R (traceClassRankOne x y) := by
    intro x y
    have hmul : TauCeti.mulLeftCLM (InnerProductSpace.rankOne ℂ v v) (traceClassRankOne x y) =
        traceClassRankOne (⟪v, x⟫_ℂ • v) y := by
      apply OperatorGauge.Carrier.ext
      rw [TauCeti.toContinuousLinearMap_mulLeftCLM,
        TauCeti.toContinuousLinearMap_traceClassRankOne,
        TauCeti.toContinuousLinearMap_traceClassRankOne]
      ext w
      simp [InnerProductSpace.rankOne_apply, smul_smul, mul_comm]
    rw [hL_apply, hR_apply, hmul, TauCeti.traceClassTraceCLM_traceClassRankOne,
      TauCeti.toContinuousLinearMap_traceClassRankOne, InnerProductSpace.rankOne_apply,
      inner_smul_right, inner_smul_right, mul_comm]
  obtain ⟨y, u, _, hhas⟩ := exists_hasSum_traceClassRankOne ρ
  have hsum : ∀ N : ℕ, L (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)) =
      R (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)) := fun N ↦ by
    simp only [map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ hrank (y n) (u n)
  have hL : Tendsto (fun N ↦ L (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)))
      atTop (𝓝 (L ρ)) := L.continuous.continuousAt.tendsto.comp hhas.tendsto_sum_nat
  have hR : Tendsto (fun N ↦ R (∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)))
      atTop (𝓝 (R ρ)) := R.continuous.continuousAt.tendsto.comp hhas.tendsto_sum_nat
  exact tendsto_nhds_unique hL (hR.congr fun N ↦ (hsum N).symm)

/-- Moyal phase-space integral formula for `pureFidelity ρ vacuumVec`. -/
theorem pureFidelity_vacuum_eq_moyal (ρ : TraceClassEnd CVHilbert) :
    pureFidelity ρ vacuumVec =
      ((2 * Real.pi : ℂ) *
        ∫ q : ℝ × ℝ, wignerOp ρ q.1 q.2 * wignerOp vacuumState q.1 q.2).re := by
  have hm := (moyal_trace_wignerOp vacuumState ρ).2
  have hvac_pos := (TauCeti.isDensityState_iff.mp isDensityState_vacuumState).1
  have hadj : TauCeti.traceClassAdjointLIE vacuumState = vacuumState := hvac_pos.adjoint_eq
  have hstar : ∀ q : ℝ × ℝ, star (wignerOp vacuumState q.1 q.2) = wignerOp vacuumState q.1 q.2 :=
    fun q ↦ by
      have him := wignerOp_im_eq_zero_of_isTraceClassPositive hvac_pos q.1 q.2
      exact Complex.ext (by simp) (by simp [him])
  simp_rw [hstar] at hm
  rw [hadj] at hm
  have htr : traceClassTraceCLM ℂ CVHilbert
      (TauCeti.mulLeftCLM vacuumState.toContinuousLinearMap ρ) =
      ⟪vacuumVec, ρ.toContinuousLinearMap vacuumVec⟫_ℂ := by
    rw [vacuumState_def, TauCeti.toContinuousLinearMap_traceClassRankOne,
      traceClassTraceCLM_mulLeft_rankOne]
  rw [htr] at hm
  rw [pureFidelity_def, hm]

private lemma integrable_exp_neg_squeeze_shift (a u : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (-(Real.exp (2 * a) * (t - u) ^ 2 + t ^ 2))) volume := by
  let A : ℝ := Real.exp (2 * a) + 1
  have hA : 0 < A := by positivity
  let c : ℝ := Real.exp (2 * a) / A * u
  have heq : (fun t : ℝ ↦ Real.exp (-(Real.exp (2 * a) * (t - u) ^ 2 + t ^ 2))) =
      fun t : ℝ ↦ Real.exp (-(Real.exp (2 * a) / A * u ^ 2)) *
        Real.exp (-A * (t - c) ^ 2) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    dsimp only [c]
    field_simp [hA.ne']
    dsimp only [A]
    ring
  rw [heq]
  exact ((integrable_exp_neg_mul_sq hA).comp_sub_right c).const_mul _

private lemma integral_exp_neg_squeeze_shift (a u : ℝ) :
    ∫ t : ℝ, Real.exp (-(Real.exp (2 * a) * (t - u) ^ 2 + t ^ 2)) =
      Real.exp (-(Real.exp (2 * a) / (Real.exp (2 * a) + 1) * u ^ 2)) *
        Real.sqrt (Real.pi / (Real.exp (2 * a) + 1)) := by
  let A : ℝ := Real.exp (2 * a) + 1
  have hA : 0 < A := by positivity
  let c : ℝ := Real.exp (2 * a) / A * u
  have heq : (fun t : ℝ ↦ Real.exp (-(Real.exp (2 * a) * (t - u) ^ 2 + t ^ 2))) =
      fun t : ℝ ↦ Real.exp (-(Real.exp (2 * a) / A * u ^ 2)) *
        Real.exp (-A * (t - c) ^ 2) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    dsimp only [c]
    field_simp [hA.ne']
    dsimp only [A]
    ring
  rw [heq, integral_const_mul, integral_sub_right_eq_self (fun t ↦ Real.exp (-A * t ^ 2)) c,
    integral_gaussian]

/-- Exact vacuum transfer fidelity under real squeezing `𝒮(γ)` followed by displacement `𝒟(α)`
(Sec. 5.1–5.2). -/
theorem pureFidelity_displace_realSqueeze_vacuum (α : ℂ) (γ : ℝ) :
    pureFidelity (displaceChannel α (realSqueezeChannel γ vacuumState)) vacuumVec =
      (Real.cosh γ)⁻¹ *
        Real.exp (-(Real.exp γ * α.re ^ 2 + Real.exp (-γ) * α.im ^ 2) / Real.cosh γ) := by
  rw [pureFidelity_vacuum_eq_moyal]
  let x₀ : ℝ := Real.sqrt 2 * α.re
  let p₀ : ℝ := Real.sqrt 2 * α.im
  have hα : α = phaseCoord x₀ p₀ := by
    apply Complex.ext <;> [rw [phaseCoord_re]; rw [phaseCoord_im]] <;>
      exact (mul_div_cancel_left₀ _ (Real.sqrt_pos.2 zero_lt_two).ne').symm
  let fx : ℝ → ℝ := fun x ↦ Real.exp (-(Real.exp (2 * γ) * (x - x₀) ^ 2 + x ^ 2))
  let fp : ℝ → ℝ := fun p ↦ Real.exp (-(Real.exp (-2 * γ) * (p - p₀) ^ 2 + p ^ 2))
  have hint_eq :
      (fun q : ℝ × ℝ ↦ wignerOp (displaceChannel α (realSqueezeChannel γ vacuumState)) q.1 q.2 *
        wignerOp vacuumState q.1 q.2) =
      fun q : ℝ × ℝ ↦ ((Real.pi : ℂ)⁻¹ ^ 2) * ((fx q.1 * fp q.2 : ℝ) : ℂ) := by
    funext q
    conv_lhs => rw [hα]
    rw [wignerOp_displaceChannel, wignerOp_realSqueezeChannel]
    have hvac : ∀ a b : ℝ, wignerOp vacuumState a b =
        ((Real.pi : ℂ)⁻¹) * Complex.exp (-((a ^ 2 + b ^ 2 : ℝ) : ℂ)) := fun a b ↦ by
      rw [vacuumState_def, vacuumVec_def, wignerOp_hermiteZeroState]
    rw [hvac, hvac]
    have hexp1 : (Real.exp γ * (q.1 - x₀)) ^ 2 + (Real.exp (-γ) * (q.2 - p₀)) ^ 2 =
        Real.exp (2 * γ) * (q.1 - x₀) ^ 2 + Real.exp (-2 * γ) * (q.2 - p₀) ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    rw [hexp1]
    simp only [fx, fp, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add, ← sq]
    congr 2
    push_cast
    ring
  rw [hint_eq, integral_const_mul]
  have hreal_int : ∫ q : ℝ × ℝ, ((fx q.1 * fp q.2 : ℝ) : ℂ) =
      (((∫ q : ℝ × ℝ, fx q.1 * fp q.2 : ℝ) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hreal_int]
  have hprod : ∫ q : ℝ × ℝ, fx q.1 * fp q.2 = (∫ x : ℝ, fx x) * (∫ p : ℝ, fp p) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← integral_prod_mul]
  rw [hprod]
  have hx_int : ∫ x : ℝ, fx x =
      Real.exp (-(Real.exp (2 * γ) / (Real.exp (2 * γ) + 1) * x₀ ^ 2)) *
        Real.sqrt (Real.pi / (Real.exp (2 * γ) + 1)) :=
    integral_exp_neg_squeeze_shift γ x₀
  have hp_int : ∫ p : ℝ, fp p =
      Real.exp (-(Real.exp (-2 * γ) / (Real.exp (-2 * γ) + 1) * p₀ ^ 2)) *
        Real.sqrt (Real.pi / (Real.exp (-2 * γ) + 1)) := by
    simpa [fp, mul_neg] using integral_exp_neg_squeeze_shift (-γ) p₀
  rw [hx_int, hp_int]
  have hmul_re : ((2 * Real.pi : ℂ) * (((Real.pi : ℂ)⁻¹ ^ 2) *
      ((Real.exp (-(Real.exp (2 * γ) / (Real.exp (2 * γ) + 1) * x₀ ^ 2)) *
        Real.sqrt (Real.pi / (Real.exp (2 * γ) + 1)) *
      (Real.exp (-(Real.exp (-2 * γ) / (Real.exp (-2 * γ) + 1) * p₀ ^ 2)) *
        Real.sqrt (Real.pi / (Real.exp (-2 * γ) + 1))) : ℝ) : ℂ))).re =
      (2 / Real.pi) *
        (Real.sqrt (Real.pi / (Real.exp (2 * γ) + 1)) *
          Real.sqrt (Real.pi / (Real.exp (-2 * γ) + 1))) *
        (Real.exp (-(Real.exp (2 * γ) / (Real.exp (2 * γ) + 1) * x₀ ^ 2)) *
          Real.exp (-(Real.exp (-2 * γ) / (Real.exp (-2 * γ) + 1) * p₀ ^ 2))) := by
    have hre : ∀ C : ℝ, ((2 * Real.pi : ℂ) * (((Real.pi : ℂ)⁻¹ ^ 2) * (C : ℂ))) =
        ((((2 * Real.pi) * (Real.pi⁻¹ ^ 2) * C : ℝ)) : ℂ) := fun C ↦ by
      push_cast; ring
    rw [hre, Complex.ofReal_re]
    field_simp [Real.pi_ne_zero]
  rw [hmul_re]
  have hcosh_pos : 0 < Real.cosh γ := Real.cosh_pos γ
  have hden1 : Real.exp (2 * γ) + 1 = 2 * Real.exp γ * Real.cosh γ := by
    rw [Real.cosh_eq, show (2 : ℝ) * γ = γ + γ by ring, Real.exp_add]
    have hinv := Real.exp_neg γ
    field_simp [(Real.exp_pos γ).ne']
    rw [hinv]
    field_simp [(Real.exp_pos γ).ne']
  have hden2 : Real.exp (-2 * γ) + 1 = 2 * Real.exp (-γ) * Real.cosh γ := by
    rw [Real.cosh_eq, show -(2 : ℝ) * γ = -γ + -γ by ring, Real.exp_add, Real.exp_neg]
    field_simp [(Real.exp_pos γ).ne']
    ring
  have hsqrt_prod : (2 / Real.pi) *
      (Real.sqrt (Real.pi / (Real.exp (2 * γ) + 1)) *
        Real.sqrt (Real.pi / (Real.exp (-2 * γ) + 1))) = (Real.cosh γ)⁻¹ := by
    rw [← Real.sqrt_mul (div_pos Real.pi_pos (by positivity)).le, hden1, hden2]
    have hprod_in : (Real.pi / (2 * Real.exp γ * Real.cosh γ)) *
        (Real.pi / (2 * Real.exp (-γ) * Real.cosh γ)) =
        (Real.pi / (2 * Real.cosh γ)) ^ 2 := by
      have hexp : Real.exp γ * Real.exp (-γ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        (Real.pi / (2 * Real.exp γ * Real.cosh γ)) *
            (Real.pi / (2 * Real.exp (-γ) * Real.cosh γ))
            = Real.pi ^ 2 / (4 * (Real.exp γ * Real.exp (-γ)) * (Real.cosh γ) ^ 2) := by ring
        _ = (Real.pi / (2 * Real.cosh γ)) ^ 2 := by rw [hexp]; ring
    rw [hprod_in, Real.sqrt_sq (div_pos Real.pi_pos (by positivity)).le]
    field_simp [Real.pi_ne_zero, hcosh_pos.ne']
  have hexp_prod :
      Real.exp (-(Real.exp (2 * γ) / (Real.exp (2 * γ) + 1) * x₀ ^ 2)) *
        Real.exp (-(Real.exp (-2 * γ) / (Real.exp (-2 * γ) + 1) * p₀ ^ 2)) =
        Real.exp (-(Real.exp γ * α.re ^ 2 + Real.exp (-γ) * α.im ^ 2) / Real.cosh γ) := by
    rw [← Real.exp_add]
    congr 1
    have hx₀_sq : x₀ ^ 2 = 2 * α.re ^ 2 := by
      dsimp only [x₀]; rw [mul_pow, Real.sq_sqrt zero_le_two]
    have hp₀_sq : p₀ ^ 2 = 2 * α.im ^ 2 := by
      dsimp only [p₀]; rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [hx₀_sq, hp₀_sq, hden1, hden2, show (2 : ℝ) * γ = γ + γ by ring, Real.exp_add,
      show -(2 : ℝ) * γ = -γ + -γ by ring, Real.exp_add]
    field_simp [(Real.exp_pos γ).ne', (Real.exp_pos (-γ)).ne', hcosh_pos.ne']
    ring
  rw [hsqrt_prod, hexp_prod]

/-- Exact vacuum transfer fidelity under displacement noise `𝒟(α)` (Sec. 5.1):
`F(𝒟(α)[ρ_vac], |0⟩⟨0|) = exp(-‖α‖²)`. -/
theorem pureFidelity_displaceChannel_vacuum (α : ℂ) :
    pureFidelity (displaceChannel α vacuumState) vacuumVec = Real.exp (-‖α‖ ^ 2) := by
  have h := pureFidelity_displace_realSqueeze_vacuum α 0
  rw [realSqueezeChannel_zero, ContinuousLinearMap.id_apply, Real.cosh_zero, Real.exp_zero,
    neg_zero, Real.exp_zero] at h
  have hnorm : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simpa [hnorm] using h

/-- Exact vacuum transfer fidelity under real squeezing noise `𝒮(γ)` (Sec. 5.2):
`F(𝒮(γ)[ρ_vac], |0⟩⟨0|) = (cosh γ)⁻¹`. -/
theorem pureFidelity_realSqueezeChannel_vacuum (γ : ℝ) :
    pureFidelity (realSqueezeChannel γ vacuumState) vacuumVec = (Real.cosh γ)⁻¹ := by
  simpa using pureFidelity_displace_realSqueeze_vacuum 0 γ

/-- Phase rotations leave `vacuumState` invariant. -/
@[simp]
theorem rotChannel_vacuumState (θ : ℝ) : rotChannel θ vacuumState = vacuumState := by
  rw [rotChannel_def, vacuumState_def, unitaryConjOfEquiv_traceClassRankOne, vacuumVec_def,
    phaseRotationOp_hermiteFunctionLp]
  apply OperatorGauge.Carrier.ext
  rw [TauCeti.toContinuousLinearMap_traceClassRankOne,
    TauCeti.toContinuousLinearMap_traceClassRankOne]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [Nat.cast_zero, zero_add, mul_one, InnerProductSpace.rankOne_apply, inner_smul_left,
    smul_smul]
  have hmul : Complex.exp (-Complex.I * (θ : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (-Complex.I * (θ : ℂ))) = 1 := by
    rw [starRingEnd_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  congr 1
  rw [mul_right_comm, mul_comm ((starRingEnd ℂ) _), hmul, one_mul]

/-- Pure-state fidelity against `vacuumVec` is invariant under phase rotations `rotChannel θ`. -/
@[simp]
theorem pureFidelity_rotChannel_vacuum (θ : ℝ) (ρ : TraceClassEnd CVHilbert) :
    pureFidelity (rotChannel θ ρ) vacuumVec = pureFidelity ρ vacuumVec := by
  rw [pureFidelity_def, pureFidelity_def, rotChannel_def, unitaryConjOfEquiv_def,
    TauCeti.toContinuousLinearMap_unitaryConjCLM]
  simp only [ContinuousLinearMap.comp_apply, adjoint_equivToCLM, equivToCLM_apply]
  have hadj : ∀ φ : CVHilbert, ⟪vacuumVec, phaseRotationOp θ φ⟫_ℂ =
      ⟪(phaseRotationOp θ).symm vacuumVec, φ⟫_ℂ := fun φ ↦ by
    have h := (phaseRotationOp θ).inner_map_map ((phaseRotationOp θ).symm vacuumVec) φ
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  rw [hadj, phaseRotationOp_symm, vacuumVec_def, phaseRotationOp_hermiteFunctionLp]
  simp only [Nat.cast_zero, zero_add, mul_one, inner_smul_left, inner_smul_right,
    ContinuousLinearMap.map_smul]
  have hmul : Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ))) = 1 := by
    rw [starRingEnd_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  rw [← mul_assoc, hmul, one_mul]

/-- Exact vacuum transfer fidelity under complex squeezing noise `𝒮(z)` (Sec. 5.2):
`F(𝒮(z)[ρ_vac], |0⟩⟨0|) = (cosh ‖z‖)⁻¹`. -/
theorem pureFidelity_complexSqueezeChannel_vacuum (z : ℂ) :
    pureFidelity (complexSqueezeChannel z vacuumState) vacuumVec = (Real.cosh ‖z‖)⁻¹ := by
  have hcomp : complexSqueezeChannel z =
      (rotChannel (-Complex.arg z / 2)).comp
        ((realSqueezeChannel ‖z‖).comp (rotChannel (Complex.arg z / 2))) := by
    rw [complexSqueezeChannel_def, rotChannel_def, rotChannel_def, realSqueezeChannel_def,
      unitaryConjOfEquiv_comp, unitaryConjOfEquiv_comp]
    congr 1
    exact LinearIsometryEquiv.ext fun ψ ↦ complexSqueezeOp_apply z ψ
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    pureFidelity_rotChannel_vacuum, rotChannel_vacuumState,
    pureFidelity_realSqueezeChannel_vacuum]

private def vacuumFidCLM : TraceClassEnd CVHilbert →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((((innerSL ℂ vacuumVec).restrictScalars ℝ).comp
        ((ContinuousLinearMap.apply ℂ CVHilbert vacuumVec).restrictScalars ℝ)).comp
      ((TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).restrictScalars ℝ))

private lemma vacuumFidCLM_apply (ρ : TraceClassEnd CVHilbert) :
    vacuumFidCLM ρ = pureFidelity ρ vacuumVec := by
  simp [vacuumFidCLM, pureFidelity_def,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]

/-- Ensemble vacuum transfer fidelity under a random-displacement channel. -/
theorem pureFidelity_randomUnitaryChannel_displaceOp_vacuum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {α : Ω → ℂ} (hα : AEStronglyMeasurable α μ) :
    pureFidelity (randomUnitaryChannel μ (fun ω ↦ displaceOp (α ω)) vacuumState) vacuumVec =
      ∫ ω, Real.exp (-‖α ω‖ ^ 2) ∂μ := by
  have hint := integrable_unitaryConjOfEquiv μ (fun ω ↦ displaceOp (α ω)) vacuumState
    (aestronglyMeasurable_unitaryConjOfEquiv_of_continuous μ displaceOp continuous_displaceOp
      hα.aemeasurable vacuumState)
  rw [← vacuumFidCLM_apply, randomUnitaryChannel_def, ← vacuumFidCLM.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  simp_rw [vacuumFidCLM_apply, ← displaceChannel_def, pureFidelity_displaceChannel_vacuum]

/-- Ensemble vacuum transfer fidelity under a random-complex-squeezing channel. -/
theorem pureFidelity_randomUnitaryChannel_complexSqueezeOp_vacuum {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {z : Ω → ℂ}
    (hz : AEStronglyMeasurable z μ) :
    pureFidelity
        (randomUnitaryChannel μ (fun ω ↦ complexSqueezeOp (z ω)) vacuumState) vacuumVec =
      ∫ ω, (Real.cosh ‖z ω‖)⁻¹ ∂μ := by
  have hint := integrable_unitaryConjOfEquiv μ (fun ω ↦ complexSqueezeOp (z ω)) vacuumState
    (aestronglyMeasurable_unitaryConjOfEquiv_of_continuous μ complexSqueezeOp
      continuous_complexSqueezeOp hz.aemeasurable vacuumState)
  rw [← vacuumFidCLM_apply, randomUnitaryChannel_def, ← vacuumFidCLM.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  simp_rw [vacuumFidCLM_apply, ← complexSqueezeChannel_def,
    pureFidelity_complexSqueezeChannel_vacuum]

/-- Even-step parity decoupling completely restores vacuum fidelity `= 1` under constant
displacement noise `α₀`. -/
theorem pureFidelity_displaceProtocol_const_even_vacuum {n : ℕ} (hn : Even n) (α₀ : ℂ) :
    pureFidelity
        (seqInterleaved (dispProtocolA n) (fun _ : Fin n ↦ displaceChannel α₀) vacuumState)
        vacuumVec = 1 := by
  rw [seqInterleaved_dispProtocolA_const_even hn α₀, ContinuousLinearMap.id_apply,
    vacuumState_def, pureFidelity_self norm_vacuumVec]

/-- Uhlmann vacuum fidelity `= 1` for even-step parity decoupling under constant displacement
noise. -/
theorem uhlmannFidelity_displaceProtocol_const_even_vacuum {n : ℕ} (hn : Even n) (α₀ : ℂ) :
    uhlmannFidelity
        (seqInterleaved (dispProtocolA n) (fun _ : Fin n ↦ displaceChannel α₀) vacuumState)
        vacuumState = 1 := by
  have hpos : IsTraceClassPositive
      (seqInterleaved (dispProtocolA n) (fun _ : Fin n ↦ displaceChannel α₀) vacuumState) := by
    rw [seqInterleaved_dispProtocolA_const_even hn α₀, ContinuousLinearMap.id_apply]
    exact (TauCeti.isDensityState_iff.mp isDensityState_vacuumState).1
  rw [uhlmannFidelity_vacuumState hpos, pureFidelity_displaceProtocol_const_even_vacuum hn α₀]

/-- Uncontrolled `n`-step constant displacement noise `α₀ ≠ 0` (`n ≥ 1`) strictly degrades
vacuum pure-state fidelity to `exp(-n² ‖α₀‖²) < 1`. -/
theorem pureFidelity_displace_noControl_lt_one {n : ℕ} (hn : 1 ≤ n) {α₀ : ℂ} (hα : α₀ ≠ 0) :
    pureFidelity (seqCompose (fun _ : Fin n ↦ displaceChannel α₀) vacuumState) vacuumVec =
        Real.exp (-((n : ℝ) ^ 2 * ‖α₀‖ ^ 2)) ∧
      Real.exp (-((n : ℝ) ^ 2 * ‖α₀‖ ^ 2)) < 1 := by
  rw [seqCompose_displaceChannel, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    pureFidelity_displaceChannel_vacuum, norm_mul, Complex.norm_natCast, mul_pow]
  refine ⟨rfl, Real.exp_lt_one_iff.mpr ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < ‖α₀‖ := norm_pos_iff.mpr hα
  exact neg_neg_of_pos (mul_pos (pow_pos hn_pos 2) (pow_pos hα_pos 2))

/-- Uncontrolled `n`-step constant displacement noise (`n ≥ 1`, `α₀ ≠ 0`) strictly degrades
Uhlmann vacuum fidelity below `1`. -/
theorem uhlmannFidelity_displace_noControl_lt_one {n : ℕ} (hn : 1 ≤ n) {α₀ : ℂ} (hα : α₀ ≠ 0) :
    uhlmannFidelity (seqCompose (fun _ : Fin n ↦ displaceChannel α₀) vacuumState) vacuumState =
        Real.exp (-((n : ℝ) ^ 2 * ‖α₀‖ ^ 2)) ∧
      Real.exp (-((n : ℝ) ^ 2 * ‖α₀‖ ^ 2)) < 1 := by
  have hpos : IsTraceClassPositive
      (seqCompose (fun _ : Fin n ↦ displaceChannel α₀) vacuumState) := by
    rw [seqCompose_displaceChannel]
    exact (TauCeti.isTraceClassCPTP_iff.1
      (isTraceClassCPTP_displaceChannel _)).1.map_isTraceClassPositive
      (TauCeti.isDensityState_iff.mp isDensityState_vacuumState).1
  rw [uhlmannFidelity_vacuumState hpos]
  exact pureFidelity_displace_noControl_lt_one hn hα

/-- Even-step quarter-turn decoupling completely restores vacuum fidelity `= 1` under constant
real squeezing noise `γ₀`. -/
theorem pureFidelity_squeezeProtocol_const_even_vacuum {n : ℕ} (hn : Even n) (γ₀ : ℝ) :
    pureFidelity
        (seqInterleaved (squeezeProtocolA n) (fun _ : Fin n ↦ realSqueezeChannel γ₀) vacuumState)
        vacuumVec = 1 := by
  rw [seqInterleaved_squeezeProtocolA_const_even hn γ₀, ContinuousLinearMap.id_apply,
    vacuumState_def, pureFidelity_self norm_vacuumVec]

/-- Uhlmann vacuum fidelity `= 1` for even-step quarter-turn decoupling under constant real
squeezing noise. -/
theorem uhlmannFidelity_squeezeProtocol_const_even_vacuum {n : ℕ} (hn : Even n) (γ₀ : ℝ) :
    uhlmannFidelity
        (seqInterleaved (squeezeProtocolA n) (fun _ : Fin n ↦ realSqueezeChannel γ₀) vacuumState)
        vacuumState = 1 := by
  have hpos : IsTraceClassPositive
      (seqInterleaved (squeezeProtocolA n) (fun _ : Fin n ↦ realSqueezeChannel γ₀)
        vacuumState) := by
    rw [seqInterleaved_squeezeProtocolA_const_even hn γ₀, ContinuousLinearMap.id_apply]
    exact (TauCeti.isDensityState_iff.mp isDensityState_vacuumState).1
  rw [uhlmannFidelity_vacuumState hpos, pureFidelity_squeezeProtocol_const_even_vacuum hn γ₀]

/-- Uncontrolled `n`-step constant real squeezing `γ₀ ≠ 0` (`n ≥ 1`) strictly degrades vacuum
pure-state fidelity to `(cosh (n * γ₀))⁻¹ < 1`. -/
theorem pureFidelity_realSqueeze_noControl_lt_one {n : ℕ} (hn : 1 ≤ n) {γ₀ : ℝ} (hγ : γ₀ ≠ 0) :
    pureFidelity (seqCompose (fun _ : Fin n ↦ realSqueezeChannel γ₀) vacuumState) vacuumVec =
        (Real.cosh ((n : ℝ) * γ₀))⁻¹ ∧
      (Real.cosh ((n : ℝ) * γ₀))⁻¹ < 1 := by
  rw [seqCompose_realSqueezeChannel, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    pureFidelity_realSqueezeChannel_vacuum]
  have hne : (n : ℝ) * γ₀ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hγ
  have hgt : 1 < Real.cosh ((n : ℝ) * γ₀) := Real.one_lt_cosh.mpr hne
  exact ⟨rfl, inv_lt_one_of_one_lt₀ hgt⟩

/-- Uncontrolled `n`-step constant real squeezing (`n ≥ 1`, `γ₀ ≠ 0`) strictly degrades Uhlmann
vacuum fidelity below `1`. -/
theorem uhlmannFidelity_realSqueeze_noControl_lt_one {n : ℕ} (hn : 1 ≤ n) {γ₀ : ℝ} (hγ : γ₀ ≠ 0) :
    uhlmannFidelity (seqCompose (fun _ : Fin n ↦ realSqueezeChannel γ₀) vacuumState)
        vacuumState = (Real.cosh ((n : ℝ) * γ₀))⁻¹ ∧
      (Real.cosh ((n : ℝ) * γ₀))⁻¹ < 1 := by
  have hpos : IsTraceClassPositive
      (seqCompose (fun _ : Fin n ↦ realSqueezeChannel γ₀) vacuumState) := by
    rw [seqCompose_realSqueezeChannel]
    exact (TauCeti.isTraceClassCPTP_iff.1
      (isTraceClassCPTP_realSqueezeChannel _)).1.map_isTraceClassPositive
      (TauCeti.isDensityState_iff.mp isDensityState_vacuumState).1
  rw [uhlmannFidelity_vacuumState hpos]
  exact pureFidelity_realSqueeze_noControl_lt_one hn hγ

end VacuumTransferFidelity

/-! ### Intended-domain joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Uniform PMF on `ZMod 3`. -/
def zmod3UniformPMF : PMF (ZMod 3) :=
  PMF.ofFintype (fun _ : ZMod 3 ↦ (3 : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Uniform probability measure on `ZMod 3`. -/
def zmod3UniformMeasure : Measure (ZMod 3) :=
  zmod3UniformPMF.toMeasure

theorem zmod3UniformMeasure_def :
    zmod3UniformMeasure = zmod3UniformPMF.toMeasure :=
  zmod3UniformMeasure.eq_1

/-- Unit shift `x ↦ x + 1` on `ZMod 3`. -/
def zmod3Shift (x : ZMod 3) : ZMod 3 :=
  x + 1

theorem zmod3Shift_def (x : ZMod 3) : zmod3Shift x = x + 1 :=
  zmod3Shift.eq_1 x

theorem isProbabilityMeasure_zmod3UniformMeasure :
    IsProbabilityMeasure zmod3UniformMeasure := by
  rw [zmod3UniformMeasure_def]
  exact PMF.toMeasure.isProbabilityMeasure _

theorem zmod3Shift_measurePreserving :
    MeasurePreserving zmod3Shift zmod3UniformMeasure zmod3UniformMeasure := by
  have hmeas : Measurable zmod3Shift := measurable_of_countable zmod3Shift
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, zmod3UniformMeasure_def, zmod3UniformPMF,
    PMF.toMeasure_ofFintype_apply _ _ (hmeas hs), PMF.toMeasure_ofFintype_apply _ _ hs]
  have hpre : (zmod3Shift ⁻¹' s).indicator (fun _ : ZMod 3 ↦ (3 : ℝ≥0∞)⁻¹) =
      fun x ↦ s.indicator (fun _ : ZMod 3 ↦ (3 : ℝ≥0∞)⁻¹) (zmod3Shift x) := by
    funext x
    by_cases hx : zmod3Shift x ∈ s <;> simp [hx]
  rw [hpre]
  exact (Equiv.addRight (1 : ZMod 3)).tsum_eq
    (fun y ↦ s.indicator (fun _ : ZMod 3 ↦ (3 : ℝ≥0∞)⁻¹) y)

/-- The two-step shift `zmod3Shift^[2]` (`x ↦ x + 2`) is strictly ergodic on
`(ZMod 3, zmod3UniformMeasure)`. -/
theorem zmod3Shift_ergodic_sq :
    Ergodic (zmod3Shift^[2]) zmod3UniformMeasure := by
  refine Ergodic.of_preimage_eq (zmod3Shift_measurePreserving.iterate 2) ?_
  intro s _ hinv
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hne : s.Nonempty
  · right
    obtain ⟨x₀, hx₀⟩ := hne
    have hstep : ∀ x ∈ s, zmod3Shift^[2] x ∈ s := fun x hx ↦ by
      rw [← hinv] at hx
      exact hx
    have h1 : x₀ + 2 ∈ s := by
      have h := hstep x₀ hx₀
      simpa [Function.iterate_succ_apply, zmod3Shift_def, add_assoc, one_add_one_eq_two] using h
    have h2 : x₀ + 1 ∈ s := by
      have h := hstep (x₀ + 2) h1
      have hid : zmod3Shift^[2] (x₀ + 2) = x₀ + 1 := by
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, zmod3Shift_def]
        ring_nf
        rfl
      rwa [hid] at h
    have huniv : s = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true]
      have hcases : ∀ d : ZMod 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
      rcases hcases (y - x₀) with h | h | h
      · rwa [sub_eq_zero.mp h]
      · rw [show y = x₀ + 1 by linear_combination h]; exact h2
      · rw [show y = x₀ + 2 by linear_combination h]; exact h1
    rw [huniv]
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp hne]

/-- Non-constant complex noise observable on `ZMod 3`. -/
def zmod3Noise (k : ZMod 3) : ℂ :=
  if k = 0 then 1 else Complex.I

theorem zmod3Noise_def (k : ZMod 3) : zmod3Noise k = if k = 0 then 1 else Complex.I :=
  zmod3Noise.eq_1 k

private lemma zmod3_ae_pointwise {P : ZMod 3 → Prop}
    (h : ∀ᵐ ω ∂zmod3UniformMeasure, P ω) (ω : ZMod 3) : P ω := by
  by_contra hnot
  have hle : zmod3UniformMeasure {ω} ≤ zmod3UniformMeasure {ω | ¬P ω} :=
    measure_mono (Set.singleton_subset_iff.mpr hnot)
  have h0 : zmod3UniformMeasure {ω | ¬P ω} = 0 := ae_iff.mp h
  have hsing : zmod3UniformMeasure {ω} = (3 : ℝ≥0∞)⁻¹ := by
    rw [zmod3UniformMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [zmod3UniformPMF]
  rw [h0, hsing] at hle
  exact absurd hle (by norm_num)

/-- Concrete joint witness instantiating `ae_tendsto_dispProtocolA_ergodic` and
`tendsto_avg_dispProtocolA_ergodic` on a finite nontrivial `ZMod 3` ergodic shift with
non-constant complex noise and a non-vacuum displaced Gaussian state. -/
theorem witness_dispProtocolA_ergodic_zmod3 :
    let ρ : TraceClassEnd CVHilbert := gaussianSpreadState (phaseCoord 1 0) one_pos
    IsDensityState ρ ∧
      (∀ ω : ZMod 3, Tendsto (fun N : ℕ ↦
          seqInterleaved (dispProtocolA (2 * N))
            (fun k ↦ displaceChannel ((1 / (2 * N : ℝ)) • zmod3Noise ((zmod3Shift^[k.val]) ω)))
            ρ) atTop (𝓝 ρ)) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω,
          seqInterleaved (dispProtocolA (2 * N))
            (fun k ↦ displaceChannel ((1 / (2 * N : ℝ)) • zmod3Noise ((zmod3Shift^[k.val]) ω)))
            ρ ∂zmod3UniformMeasure) atTop (𝓝 ρ) := by
  intro ρ
  have _instProb : IsProbabilityMeasure zmod3UniformMeasure :=
    isProbabilityMeasure_zmod3UniformMeasure
  have hint : Integrable zmod3Noise zmod3UniformMeasure := Integrable.of_finite
  refine ⟨isDensityState_gaussianSpreadState (phaseCoord 1 0) one_pos, ?_, ?_⟩
  · have hae := ae_tendsto_dispProtocolA_ergodic zmod3UniformMeasure
      zmod3Shift_measurePreserving zmod3Shift_ergodic_sq hint 1 ρ
    exact zmod3_ae_pointwise hae
  · exact tendsto_avg_dispProtocolA_ergodic zmod3UniformMeasure
      zmod3Shift_measurePreserving zmod3Shift_ergodic_sq hint 1 ρ

/-- Concrete joint witness instantiating
`tendsto_wignerOp_squeezeProtocolA_complex_of_altCesaro_zero`
with non-real complex squeezing noise generated by `zmod3Noise`. -/
theorem witness_squeezeProtocolA_complex_zmod3 :
    let w : ℕ → ℂ := fun k ↦ zmod3Noise (k : ZMod 3)
    let ρ : TraceClassEnd CVHilbert := gaussianSpreadState (phaseCoord 1 0) one_pos
    (∀ k, ‖w k‖ ≤ 1) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) • w k)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ wignerOp (seqInterleaved (squeezeProtocolA N)
        (fun k : Fin N ↦ complexSqueezeChannel (((1 / (N : ℝ) : ℝ) : ℂ) * w k.val)) ρ) 1 0)
        atTop (𝓝 (wignerOp ρ 1 0)) := by
  intro w ρ
  have hw_bound : ∀ k, ‖w k‖ ≤ 1 := fun k ↦ by
    dsimp only [w]
    rw [zmod3Noise_def]
    split_ifs <;> simp
  have hperiod : ∀ q : ℕ, ∑ k ∈ Finset.range (6 * q), (-1 : ℝ) ^ (k + 1) • w k = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : ∑ k ∈ Finset.range (6 * (q + 1)), (-1 : ℝ) ^ (k + 1) • w k =
          ∑ k ∈ Finset.range (6 * q), (-1 : ℝ) ^ (k + 1) • w k +
            ∑ j ∈ Finset.range 6, (-1 : ℝ) ^ (6 * q + j + 1) • w (6 * q + j) := by
        rw [show 6 * (q + 1) = 6 * q + 6 by ring, Finset.sum_range_add]
      have h6 : ∑ j ∈ Finset.range 6, (-1 : ℝ) ^ (6 * q + j + 1) • w (6 * q + j) = 0 := by
        have hterm : ∀ j : ℕ, (-1 : ℝ) ^ (6 * q + j + 1) • w (6 * q + j) =
            (-1 : ℝ) ^ (j + 1) • w j := fun j ↦ by
          have hp : (-1 : ℝ) ^ (6 * q + j + 1) = (-1 : ℝ) ^ (j + 1) := by
            rw [show 6 * q + j + 1 = 2 * (3 * q) + (j + 1) by ring, pow_add,
              (even_two_mul (3 * q)).neg_one_pow, one_mul]
          have hw' : w (6 * q + j) = w j := by
            dsimp only [w]
            have hz : ((6 * q + j : ℕ) : ZMod 3) = (j : ZMod 3) := by
              push_cast
              rw [show (6 : ZMod 3) = 0 from rfl, zero_mul, zero_add]
            rw [hz]
          rw [hp, hw']
        have hw0 : w 0 = 1 := by
          dsimp [w]; rw [zmod3Noise_def]; exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
        have hw1 : w 1 = Complex.I := by
          dsimp [w]; rw [zmod3Noise_def]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))
        have hw2 : w 2 = Complex.I := by
          dsimp [w]; rw [zmod3Noise_def]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))
        have hw3 : w 3 = 1 := by
          dsimp [w]; rw [zmod3Noise_def]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : ((3 : ℕ) : ZMod 3) = 0) h)
        have hw4 : w 4 = Complex.I := by
          dsimp [w]; rw [zmod3Noise_def]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))
        have hw5 : w 5 = Complex.I := by
          dsimp [w]; rw [zmod3Noise_def]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))
        simp_rw [hterm]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          hw0, hw1, hw2, hw3, hw4, hw5, Complex.real_smul]
        norm_num
      rw [hstep, ih, h6, zero_add]
  have hces_bound : ∀ n : ℕ, 1 ≤ n →
      ‖((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) • w k‖ ≤ 6 * (n : ℝ)⁻¹ := by
    intro n hn1
    have hsplit : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) • w k =
        ∑ k ∈ Finset.Ico (6 * (n / 6)) n, (-1 : ℝ) ^ (k + 1) • w k := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.mul_div_le n 6), hperiod (n / 6), zero_add]
    rw [hsplit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hle : ‖∑ k ∈ Finset.Ico (6 * (n / 6)) n, (-1 : ℝ) ^ (k + 1) • w k‖ ≤ 6 := by
      have hcard : n - 6 * (n / 6) < 6 := by omega
      calc
        ‖∑ k ∈ Finset.Ico (6 * (n / 6)) n, (-1 : ℝ) ^ (k + 1) • w k‖
            ≤ ∑ k ∈ Finset.Ico (6 * (n / 6)) n, ‖(-1 : ℝ) ^ (k + 1) • w k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ico (6 * (n / 6)) n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, abs_neg_one_pow, one_mul]
              exact hw_bound k
        _ = (n - 6 * (n / 6) : ℕ) := by simp
        _ ≤ 6 := by exact_mod_cast hcard.le
    calc
      (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.Ico (6 * (n / 6)) n, (-1 : ℝ) ^ (k + 1) • w k‖
          ≤ (n : ℝ)⁻¹ * 6 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 6 * (n : ℝ)⁻¹ := mul_comm _ _
  have hw_cesaro : Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) • w k)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul (6 : ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn1
    simpa using hces_bound n hn1
  exact ⟨hw_bound, hw_cesaro,
    tendsto_wignerOp_squeezeProtocolA_complex_of_altCesaro_zero 1 w hw_bound hw_cesaro 1 ρ 1 0⟩

/-- Non-Gaussian equal-weight mixture of two distinct displaced Gaussian spread states. -/
def witnessNonGaussianMix : TraceClassEnd CVHilbert :=
  (2⁻¹ : ℂ) • gaussianSpreadState 0 one_pos + (2⁻¹ : ℂ) • gaussianSpreadState 1 one_pos

theorem witnessNonGaussianMix_def :
    witnessNonGaussianMix =
      (2⁻¹ : ℂ) • gaussianSpreadState 0 one_pos + (2⁻¹ : ℂ) • gaussianSpreadState 1 one_pos :=
  witnessNonGaussianMix.eq_1

theorem isDensityState_witnessNonGaussianMix : IsDensityState witnessNonGaussianMix := by
  have h := isDensityState_gaussianMixture (fun _ : Fin 2 ↦ (2⁻¹ : ℝ))
    (fun i : Fin 2 ↦ if i = 0 then 0 else 1) (fun _ : Fin 2 ↦ 1)
    (fun _ ↦ one_pos) (fun _ ↦ by norm_num) (by norm_num)
  simpa [witnessNonGaussianMix_def, Fin.sum_univ_two] using h

/-- Concrete strictly positive-definite `2 × 2` covariance matrix `[[2, 1], [1, 2]]`. -/
def witnessCovMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 2]]

theorem witnessCovMatrix_def :
    witnessCovMatrix = Matrix.of ![![2, 1], ![1, 2]] :=
  witnessCovMatrix.eq_1

theorem posDef_witnessCovMatrix : witnessCovMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessCovMatrix_def]
  · have hquad : star v ⬝ᵥ (witnessCovMatrix *ᵥ v) =
        v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 := by
      simp [witnessCovMatrix_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hsum : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      apply hv
      ext i
      fin_cases i <;> assumption
    linarith [sq_nonneg (v 0 + v 1)]

private lemma hermiteLp_inner (a b : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ a, TauCeti.hermiteFunctionLp ℂ b⟫_ℂ =
      if a = b then 1 else 0 := by
  have hcoe := TauCeti.coe_hermiteHilbertBasis (𝕜 := ℂ)
  rw [← congr_fun hcoe a, ← congr_fun hcoe b]
  split_ifs with hab
  · subst hab
    rw [inner_self_eq_norm_sq_to_K, (TauCeti.hermiteHilbertBasis ℂ).orthonormal.1 a]
    norm_num
  · exact (TauCeti.hermiteHilbertBasis ℂ).orthonormal.2 hab

/-- Nonzero bounded anti-Hermitian operator `|0⟩⟨1| - |1⟩⟨0|` on `CVHilbert`. -/
def witnessSkewOp : CVHilbert →L[ℂ] CVHilbert :=
  InnerProductSpace.rankOne ℂ (TauCeti.hermiteFunctionLp ℂ 0) (TauCeti.hermiteFunctionLp ℂ 1) -
    InnerProductSpace.rankOne ℂ (TauCeti.hermiteFunctionLp ℂ 1) (TauCeti.hermiteFunctionLp ℂ 0)

theorem witnessSkewOp_def :
    witnessSkewOp =
      InnerProductSpace.rankOne ℂ (TauCeti.hermiteFunctionLp ℂ 0)
          (TauCeti.hermiteFunctionLp ℂ 1) -
        InnerProductSpace.rankOne ℂ (TauCeti.hermiteFunctionLp ℂ 1)
          (TauCeti.hermiteFunctionLp ℂ 0) :=
  witnessSkewOp.eq_1

theorem adjoint_witnessSkewOp : ContinuousLinearMap.adjoint witnessSkewOp = -witnessSkewOp := by
  rw [witnessSkewOp_def, map_sub, InnerProductSpace.adjoint_rankOne,
    InnerProductSpace.adjoint_rankOne]
  abel

theorem witnessSkewOp_ne_zero : witnessSkewOp ≠ 0 := by
  intro h0
  have h1 := congrArg (fun T : CVHilbert →L[ℂ] CVHilbert ↦
    ⟪TauCeti.hermiteFunctionLp ℂ 0, T (TauCeti.hermiteFunctionLp ℂ 1)⟫_ℂ) h0
  simp only [witnessSkewOp_def, sub_apply, InnerProductSpace.rankOne_apply,
    inner_sub_right, inner_smul_right, hermiteLp_inner, zero_apply] at h1
  norm_num at h1

private lemma phaseRotationOp_conj_witnessSkewOp_hermite (θ : ℝ) (n : ℕ) :
    (equivToCLM (phaseRotationOp θ).symm).comp
        (witnessSkewOp.comp (equivToCLM (phaseRotationOp θ)))
        (TauCeti.hermiteFunctionLp ℂ n) =
      if n = 0 then (-Complex.exp (Complex.I * (θ : ℂ))) • TauCeti.hermiteFunctionLp ℂ 1
      else if n = 1 then Complex.exp (-Complex.I * (θ : ℂ)) • TauCeti.hermiteFunctionLp ℂ 0
      else 0 := by
  simp only [ContinuousLinearMap.comp_apply, equivToCLM_apply, phaseRotationOp_hermiteFunctionLp]
  rw [witnessSkewOp_def, sub_apply, map_sub]
  simp only [InnerProductSpace.rankOne_apply, map_smul, phaseRotationOp_symm,
    phaseRotationOp_hermiteFunctionLp, hermiteLp_inner]
  rcases n with _ | _ | n
  · simp [smul_smul, ← Complex.exp_add]
    congr 2
    ring
  · simp [smul_smul, ← Complex.exp_add]
    congr 2
    ring
  · simp

theorem groupAverageOp_phaseRotZMod_witnessSkewOp :
    groupAverageOp (phaseRotZMod 2) witnessSkewOp = 0 := by
  refine groupAverageOp_phaseRotZMod_eq_zero_of_hermite 2 fun n ↦ ?_
  rw [groupAverageOp_def, smul_apply, sum_apply,
    phaseRotZMod_two_sum_eq (fun U : CVHilbert ≃ₗᵢ[ℂ] CVHilbert ↦
      (equivToCLM U.symm).comp (witnessSkewOp.comp (equivToCLM U))
        (TauCeti.hermiteFunctionLp ℂ n)),
    show (1 : CVHilbert ≃ₗᵢ[ℂ] CVHilbert) = phaseRotationOp 0 from phaseRotationOp_zero.symm]
  simp only [phaseRotationOp_conj_witnessSkewOp_hermite]
  have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hnpi2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
        -((Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hnpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have h3pi2 : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I, neg_one_mul]
  have hn3pi2 : Complex.exp (-Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show -Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I,
      neg_one_mul, inv_neg, Complex.inv_I, neg_neg]
  rcases n with _ | _ | n
  · simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hpi2, hpi, h3pi2]
    module
  · simp only [zero_add, Nat.one_ne_zero, ↓reduceIte, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, hnpi2, hnpi, hn3pi2]
    module
  · simp

/-- Concrete joint witness instantiating `tendsto_finiteGroup_phaseRotZMod_dd_id 2` on the
nonzero bounded anti-Hermitian operator `witnessSkewOp` and non-vacuum `gaussianSpreadState`. -/
theorem witness_finiteGroup_phaseRotZMod_dd_id :
    let e : Fin (Fintype.card (Multiplicative (ZMod (2 * 2)))) ≃
        Multiplicative (ZMod (2 * 2)) :=
      (Fintype.equivFinOfCardEq (phaseRotZMod_card 2)).symm
    let ρ : TraceClassEnd CVHilbert := gaussianSpreadState (phaseCoord 1 0) one_pos
    witnessSkewOp ≠ 0 ∧
      ContinuousLinearMap.adjoint witnessSkewOp = -witnessSkewOp ∧
      groupAverageOp (phaseRotZMod 2) witnessSkewOp = 0 ∧
      Tendsto (fun N : ℕ ↦ TauCeti.unitaryConjCLM
          ((ddCycleOp (phaseRotZMod 2) e witnessSkewOp
            ((1 / ((N : ℝ) *
              (Fintype.card (Multiplicative (ZMod (2 * 2))) : ℝ)) : ℝ) : ℂ)) ^ N)
          ρ) atTop (𝓝 ρ) :=
  ⟨witnessSkewOp_ne_zero, adjoint_witnessSkewOp, groupAverageOp_phaseRotZMod_witnessSkewOp,
    tendsto_finiteGroup_phaseRotZMod_dd_id 2 _ adjoint_witnessSkewOp
      groupAverageOp_phaseRotZMod_witnessSkewOp 1 _⟩

private lemma wignerOp_vacuumState_prod (x p : ℝ) :
    wignerOp vacuumState x p =
      ((Real.pi : ℂ)⁻¹ * (Real.exp (-(x ^ 2)) : ℂ)) * (Real.exp (-(p ^ 2)) : ℂ) := by
  rw [vacuumState_def, vacuumVec_def, wignerOp_hermiteZeroState, Complex.ofReal_add, neg_add,
    Complex.exp_add]
  simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  rw [mul_assoc]

private lemma mellinConvergent_exp_neg_sq {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun y : ℝ ↦ (Real.exp (-(y ^ 2)) : ℂ)) s := by
  refine mellinConvergent_of_isBigO_rpow_exp (a := 1) (b := 0) one_pos ?_ ?_ ?_
    (by simpa using hs)
  · exact (Continuous.locallyIntegrable (by fun_prop)).locallyIntegrableOn _
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    nlinarith
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Eventually.of_forall fun t ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_zero, Real.rpow_zero,
      norm_one, one_mul, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (sq_nonneg t)

/-- Concrete joint witness instantiating `mellin_realSqueeze_phase_general` on `vacuumState`:
both inner and outer `MellinConvergent` hypotheses hold at `(s₁, s₂) = (1, 2)`, propagate to
`realSqueezeChannel Γ vacuumState`, and yield the nonzero value `exp Γ * (4 * √π)⁻¹ ≠ 0`. -/
theorem witness_mellin_realSqueeze_vacuum (Γ : ℝ) :
    (∀ x : ℝ, MellinConvergent (fun p : ℝ ↦ wignerOp vacuumState x p) 2) ∧
      MellinConvergent (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp vacuumState x p) 2) 1 ∧
      (∀ x : ℝ,
        MellinConvergent (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ vacuumState) x p) 2) ∧
      MellinConvergent
        (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ vacuumState) x p) 2)
        1 ∧
      mellin
          (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ vacuumState) x p) 2)
          1 =
        Complex.exp (Γ : ℂ) * ((4 * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ∧
      Complex.exp (Γ : ℂ) * ((4 * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ≠ 0 := by
  have hm1 : mellin (fun y : ℝ ↦ (Real.exp (-(y ^ 2)) : ℂ)) 1 =
      ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) := by
    rw [mellin]
    have hsub : (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) • (Real.exp (-(t ^ 2)) : ℂ)) =
        fun t : ℝ ↦ ((Real.exp (-(1 : ℝ) * t ^ 2) : ℝ) : ℂ) := by
      funext t
      simp [sub_self, Complex.cpow_zero]
    have hof : (∫ t in Set.Ioi 0, ((Real.exp (-(1 : ℝ) * t ^ 2) : ℝ) : ℂ)) =
        ((∫ t in Set.Ioi 0, Real.exp (-(1 : ℝ) * t ^ 2) : ℝ) : ℂ) := integral_ofReal
    rw [hsub, hof, integral_gaussian_Ioi 1, div_one]
  have hm2 : mellin (fun y : ℝ ↦ (Real.exp (-(y ^ 2)) : ℂ)) 2 = (2 : ℂ)⁻¹ := by
    rw [mellin]
    have hsub : Set.EqOn
        (fun t : ℝ ↦ (t : ℂ) ^ ((2 : ℂ) - 1) • (Real.exp (-(t ^ 2)) : ℂ))
        (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-(1 : ℂ) * (t : ℂ) ^ 2)) (Set.Ioi 0) := by
      intro t _
      dsimp only
      rw [show (2 : ℂ) - 1 = (1 : ℂ) by norm_num, Complex.cpow_one, smul_eq_mul, neg_mul, one_mul,
        ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    rw [setIntegral_congr_fun measurableSet_Ioi hsub,
      integral_mul_cexp_neg_mul_sq (by norm_num : 0 < (1 : ℂ).re), mul_one]
  have hinner : ∀ x : ℝ, MellinConvergent (fun p : ℝ ↦ wignerOp vacuumState x p) 2 := fun x ↦ by
    have hfun : (fun p : ℝ ↦ wignerOp vacuumState x p) =
        fun p : ℝ ↦ ((Real.pi : ℂ)⁻¹ * (Real.exp (-(x ^ 2)) : ℂ)) •
          (Real.exp (-(p ^ 2)) : ℂ) :=
      funext fun p ↦ wignerOp_vacuumState_prod x p
    rw [hfun]
    exact (mellinConvergent_exp_neg_sq (by norm_num)).const_smul _
  have hinner_val :
      (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp vacuumState x p) 2) =
        fun x : ℝ ↦ ((Real.pi : ℂ)⁻¹ * (2 : ℂ)⁻¹) • (Real.exp (-(x ^ 2)) : ℂ) := by
    funext x
    have hfun : (fun p : ℝ ↦ wignerOp vacuumState x p) =
        fun p : ℝ ↦ ((Real.pi : ℂ)⁻¹ * (Real.exp (-(x ^ 2)) : ℂ)) •
          (Real.exp (-(p ^ 2)) : ℂ) :=
      funext fun p ↦ wignerOp_vacuumState_prod x p
    rw [hfun, mellin_const_smul, hm2, smul_eq_mul, smul_eq_mul]
    ring
  have houter : MellinConvergent
      (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp vacuumState x p) 2) 1 := by
    rw [hinner_val]
    exact (mellinConvergent_exp_neg_sq (by norm_num)).const_smul _
  obtain ⟨hconv_in, hconv_out, heq⟩ :=
    mellin_realSqueeze_phase_general Γ 1 2 vacuumState hinner houter
  have hval0 :
      mellin (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp vacuumState x p) 2) 1 =
        ((4 * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [hinner_val, mellin_const_smul, hm1, smul_eq_mul]
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hreal : Real.pi⁻¹ * 2⁻¹ * (Real.sqrt Real.pi / 2) = (4 * Real.sqrt Real.pi)⁻¹ := by
      calc
        Real.pi⁻¹ * 2⁻¹ * (Real.sqrt Real.pi / 2)
            = Real.sqrt Real.pi / (4 * Real.pi) := by ring
        _ = Real.sqrt Real.pi / (4 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by rw [hsqpi]
        _ = (4 * Real.sqrt Real.pi)⁻¹ := by field_simp [hsqrt_ne]
    rw [← Complex.ofReal_inv Real.pi, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal, Complex.ofReal_inv]
  have heq' : mellin
      (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ vacuumState) x p) 2) 1 =
      Complex.exp (Γ : ℂ) * ((4 * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [heq, hval0, show ((2 : ℂ) - 1) * (Γ : ℂ) = (Γ : ℂ) by ring]
  have hnz : Complex.exp (Γ : ℂ) * ((4 * Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
  exact ⟨hinner, houter, hconv_in, hconv_out, heq', hnz⟩

private lemma integrable_exp_mul_exp_neg_exp_sq :
    Integrable (fun u : ℝ ↦ Real.exp u * Real.exp (-(Real.exp u ^ 2))) volume := by
  have hcont : Continuous (fun u : ℝ ↦ Real.exp u * Real.exp (-(Real.exp u ^ 2))) := by
    fun_prop
  have hIic : IntegrableOn (fun u : ℝ ↦ Real.exp u * Real.exp (-(Real.exp u ^ 2)))
      (Set.Iic 0) := by
    refine (integrableOn_exp_Iic 0).mono' hcont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
    have hle1 : Real.exp (-(Real.exp u ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    exact mul_le_of_le_one_right (Real.exp_pos _).le hle1
  have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp u * Real.exp (-(Real.exp u ^ 2)))
      (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le, ← Real.exp_add]
    have hsq : Real.exp u ^ 2 = Real.exp (2 * u) := by
      rw [sq, ← Real.exp_add, two_mul]
    have hbound : 2 * u ≤ Real.exp (2 * u) := by
      linarith [Real.add_one_le_exp (2 * u)]
    rw [Real.exp_le_exp, hsq]
    linarith [hu]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_complex_exp_mul_exp_neg_exp_sq (w : ℝ) :
    Integrable (fun u : ℝ ↦
        Complex.exp ((1 + Complex.I * (w : ℂ)) * (u : ℂ)) * (Real.exp (-(Real.exp u ^ 2)) : ℂ))
      volume := by
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp ((1 + Complex.I * (w : ℂ)) * (u : ℂ)) * (Real.exp (-(Real.exp u ^ 2)) : ℂ)) := by
    fun_prop
  refine integrable_exp_mul_exp_neg_exp_sq.mono' hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun u ↦ ?_
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hre : ((1 + Complex.I * (w : ℂ)) * (u : ℂ)).re = u := by
    simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre]

/-- Concrete joint witness instantiating `logCoordFourier_realSqueezeChannel_unit_weight` on the
first quadrant `(1, 1)` for `vacuumState`: proves full 2D `Integrable` for every `(r, t) : ℝ × ℝ`,
propagates integrability to `realSqueezeChannel Γ vacuumState`, and evaluates
`logCoordFourier 1 1 1 1 vacuumState = (4 : ℂ)⁻¹ ≠ 0`. -/
theorem witness_logFourier_realSqueeze_vacuum (Γ r t : ℝ) :
    Integrable (fun uv : ℝ × ℝ ↦
        Complex.exp ((1 + Complex.I * (r : ℂ)) * (uv.1 : ℂ) +
          (1 + Complex.I * (t : ℂ)) * (uv.2 : ℂ)) *
          wignerOp vacuumState (1 * Real.exp uv.1) (1 * Real.exp uv.2))
      (volume : Measure (ℝ × ℝ)) ∧
    Integrable (fun uv : ℝ × ℝ ↦
        Complex.exp ((1 + Complex.I * (r : ℂ)) * (uv.1 : ℂ) +
          (1 + Complex.I * (t : ℂ)) * (uv.2 : ℂ)) *
          wignerOp (realSqueezeChannel Γ vacuumState) (1 * Real.exp uv.1) (1 * Real.exp uv.2))
      (volume : Measure (ℝ × ℝ)) ∧
    logCoordFourier 1 1 (1 + Complex.I * (r : ℂ)) (1 + Complex.I * (t : ℂ))
        (realSqueezeChannel Γ vacuumState) =
      Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (Γ : ℂ)) *
        logCoordFourier 1 1 (1 + Complex.I * (r : ℂ)) (1 + Complex.I * (t : ℂ)) vacuumState ∧
    logCoordFourier 1 1 1 1 vacuumState = (4 : ℂ)⁻¹ ∧
    (4 : ℂ)⁻¹ ≠ 0 := by
  let f : ℝ → ℝ → ℂ := fun w u ↦
    Complex.exp ((1 + Complex.I * (w : ℂ)) * (u : ℂ)) * (Real.exp (-(Real.exp u ^ 2)) : ℂ)
  have hsplit : ∀ (a b : ℝ) (uv : ℝ × ℝ),
      Complex.exp ((1 + Complex.I * (a : ℂ)) * (uv.1 : ℂ) +
        (1 + Complex.I * (b : ℂ)) * (uv.2 : ℂ)) *
        wignerOp vacuumState (1 * Real.exp uv.1) (1 * Real.exp uv.2) =
      ((Real.pi : ℂ)⁻¹) * (f a uv.1 * f b uv.2) := fun a b uv ↦ by
    rw [one_mul, one_mul, wignerOp_vacuumState_prod, Complex.exp_add]
    dsimp only [f]
    ring
  have hint : Integrable (fun uv : ℝ × ℝ ↦
      Complex.exp ((1 + Complex.I * (r : ℂ)) * (uv.1 : ℂ) +
        (1 + Complex.I * (t : ℂ)) * (uv.2 : ℂ)) *
        wignerOp vacuumState (1 * Real.exp uv.1) (1 * Real.exp uv.2))
      (volume : Measure (ℝ × ℝ)) := by
    have hfun : (fun uv : ℝ × ℝ ↦
        Complex.exp ((1 + Complex.I * (r : ℂ)) * (uv.1 : ℂ) +
          (1 + Complex.I * (t : ℂ)) * (uv.2 : ℂ)) *
          wignerOp vacuumState (1 * Real.exp uv.1) (1 * Real.exp uv.2)) =
        fun uv : ℝ × ℝ ↦ ((Real.pi : ℂ)⁻¹) * (f r uv.1 * f t uv.2) :=
      funext fun uv ↦ hsplit r t uv
    rw [hfun, Measure.volume_eq_prod ℝ ℝ]
    exact ((integrable_complex_exp_mul_exp_neg_exp_sq r).mul_prod
      (integrable_complex_exp_mul_exp_neg_exp_sq t)).const_mul _
  obtain ⟨hint_sq, heq_sq⟩ :=
    logCoordFourier_realSqueezeChannel_unit_weight Γ 1 1 r t vacuumState hint
  have h1d : ∫ u : ℝ, Real.exp u * Real.exp (-(Real.exp u ^ 2)) = Real.sqrt Real.pi / 2 := by
    have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
      (fun y : ℝ ↦ Real.exp (-(1 : ℝ) * y ^ 2))
    rw [Set.image_univ, Real.range_exp] at himg
    have heq_in : (fun u : ℝ ↦ |Real.exp u| • Real.exp (-(1 : ℝ) * Real.exp u ^ 2)) =
        fun u : ℝ ↦ Real.exp u * Real.exp (-(Real.exp u ^ 2)) := by
      funext u
      rw [smul_eq_mul, abs_of_pos (Real.exp_pos u), neg_mul, one_mul]
    rw [heq_in, Measure.restrict_univ, integral_gaussian_Ioi 1, div_one] at himg
    exact himg.symm
  have hval11 : logCoordFourier 1 1 1 1 vacuumState = (4 : ℂ)⁻¹ := by
    rw [logCoordFourier_def]
    have hfun : (fun uv : ℝ × ℝ ↦
        Complex.exp ((1 : ℂ) * (uv.1 : ℂ) + (1 : ℂ) * (uv.2 : ℂ)) *
          wignerOp vacuumState (1 * Real.exp uv.1) (1 * Real.exp uv.2)) =
        fun uv : ℝ × ℝ ↦ ((Real.pi : ℂ)⁻¹) *
          (((Real.exp uv.1 * Real.exp (-(Real.exp uv.1 ^ 2))) *
            (Real.exp uv.2 * Real.exp (-(Real.exp uv.2 ^ 2))) : ℝ) : ℂ) := by
      funext uv
      have hs := hsplit 0 0 uv
      simp only [Complex.ofReal_zero, mul_zero, add_zero] at hs
      rw [hs]
      dsimp only [f]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, one_mul, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul]
    have hof :
        (∫ uv : ℝ × ℝ, (((Real.exp uv.1 * Real.exp (-(Real.exp uv.1 ^ 2))) *
          (Real.exp uv.2 * Real.exp (-(Real.exp uv.2 ^ 2))) : ℝ) : ℂ)) =
        ((∫ uv : ℝ × ℝ, (Real.exp uv.1 * Real.exp (-(Real.exp uv.1 ^ 2))) *
          (Real.exp uv.2 * Real.exp (-(Real.exp uv.2 ^ 2))) : ℝ) : ℂ) := integral_ofReal
    have hpm := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun x : ℝ ↦ Real.exp x * Real.exp (-(Real.exp x ^ 2)))
      (fun y : ℝ ↦ Real.exp y * Real.exp (-(Real.exp y ^ 2)))
    rw [hfun, integral_const_mul, hof, Measure.volume_eq_prod ℝ ℝ, hpm, h1d]
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hreal : Real.pi⁻¹ * (Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2)) = (4 : ℝ)⁻¹ := by
      calc
        Real.pi⁻¹ * (Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2))
            = Real.pi⁻¹ * ((Real.sqrt Real.pi * Real.sqrt Real.pi) / 4) := by ring
        _ = Real.pi⁻¹ * (Real.pi / 4) := by rw [hsqpi]
        _ = (4 : ℝ)⁻¹ := by field_simp [Real.pi_ne_zero]
    rw [← Complex.ofReal_inv Real.pi, ← Complex.ofReal_mul, hreal]
    norm_num
  exact ⟨hint, hint_sq, heq_sq, hval11, by norm_num⟩

end NonVacuityWitnesses

end Papers.arxiv_2307_02059

