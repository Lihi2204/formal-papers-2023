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

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Operator.Nuclear
import TauCeti.Analysis.OperatorIdeal.Carrier
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt

/-!
# Random-Unitary Transfer Channels, Interleaving, Fidelity, and Group Decoupling

Foundational channel and dynamical-decoupling infrastructure for `arXiv:2307.02059v1`:

* `CVHilbert`: single-mode continuous-variable Hilbert space `L²(ℝ; ℂ)`.
* Random-unitary channels `randomUnitaryChannel` and interleaved intervention protocols
  `seqInterleaved`, preserving positivity, trace, and density states
  (`TauCeti.IsDensityState`, `TauCeti.IsTraceClassCPTP`).
* General finite-group dynamical decoupling averaging lemma (Sec. 3.1, `main.tex:195–206`,
  Eqs. `(21)–(23)`), including the Hahn spin-echo identity on `ℂ²` (`EuclideanSpace ℂ (Fin 2)`).
* Pure-state and trace-class Uhlmann fidelity (`pureFidelity`, `uhlmannFidelity`) used in Sec. 5.

## Main declarations

* `Papers.arxiv_2307_02059.CVHilbert`
* `Papers.arxiv_2307_02059.unitaryConjOfEquiv`
* `Papers.arxiv_2307_02059.randomUnitaryChannel`
* `Papers.arxiv_2307_02059.seqInterleaved`
* `Papers.arxiv_2307_02059.groupAverageOp`
* `Papers.arxiv_2307_02059.pureFidelity`
* `Papers.arxiv_2307_02059.uhlmannFidelity`

## Source correspondence

* `sec:noisy-channel`: `randomUnitaryChannel`,
  `randomUnitaryChannel_isTraceClassPositive`, `traceClassTraceCLM_randomUnitaryChannel`,
  `randomUnitaryChannel_isDensityState`.
* `sec:setup`: `CVHilbert`.
* `sec:DD`:
  `groupAverageOp`, `commute_groupAverageOp`, `hahnSpinEcho_eq_one`.
* `sec:intervention`: `seqInterleaved`, `seqInterleaved_split`,
  `isTraceClassCPTP_seqInterleaved`.
* `sec:numerical` (`main.tex:587–590`, Eq. `(81)`): `pureFidelity`, `uhlmannFidelity`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap PaperLib.OperatorIdeal TauCeti
open scoped ENNReal ComplexOrder InnerProductSpace

export PaperLib.OperatorIdeal (
  TraceClassEnd traceClassRankOne IsTraceClassPositive IsDensityState
  IsTraceClassCP IsTraceClassCPTP IsTracePreserving
)

namespace Compat.TauCeti
export PaperLib.OperatorIdeal (
  unitaryConjCLM unitaryConjCLM_def toContinuousLinearMap_unitaryConjCLM
  norm_unitaryConjCLM_apply_of_mem_unitary norm_unitaryConjCLM_sub_le
  traceClassTraceCLM_unitaryConjCLM_of_mem_unitary
  traceClassRankOne toContinuousLinearMap_traceClassRankOne norm_traceClassRankOne
  traceClassTraceCLM_traceClassRankOne
  mulLeftCLM toContinuousLinearMap_mulLeftCLM norm_mulLeftCLM_le
  mulRightCLM toContinuousLinearMap_mulRightCLM
  sandwichCLM_one_one
  traceClassAdjointLIE toContinuousLinearMap_traceClassAdjointLIE
  traceClassAdjointLIE_apply_apply
  traceClassTraceCLM_adjoint traceClassTraceCLM_mulLeft_eq_mulRight
  IsDensityState isDensityState_iff isDensityState_traceClassRankOne
  IsTraceClassCPTP isTraceClassCPTP_id isTraceClassCPTP_iff isTraceClassCPTP_unitaryConjCLM
  isTraceClassCP_iff isTraceClassPositive_iff isTraceClassPositive_iff_nonneg
  isTraceClassPositive_zero isTracePreserving_iff
)
end Compat.TauCeti

open Compat

/-- Single-mode continuous-variable Hilbert space `L²(ℝ; ℂ)` (Sec. 2.2, `main.tex:75–77`,
Eq. `(2)`). -/
abbrev CVHilbert : Type := Lp ℂ 2 (volume : Measure ℝ)

section UnitaryChannels

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded linear operator underlying a `ℂ`-linear isometric automorphism `U : H ≃ₗᵢ[ℂ] H`. -/
def equivToCLM (U : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  U.toContinuousLinearEquiv.toContinuousLinearMap

@[simp, grind =]
theorem equivToCLM_apply (U : H ≃ₗᵢ[ℂ] H) (ψ : H) : equivToCLM U ψ = U ψ := by
  rw [equivToCLM]
  rfl

@[simp, grind =]
theorem equivToCLM_refl : equivToCLM (LinearIsometryEquiv.refl ℂ H) = 1 := by
  ext x
  simp

@[simp, grind =]
theorem equivToCLM_trans (U V : H ≃ₗᵢ[ℂ] H) :
    equivToCLM (V.trans U) = (equivToCLM U).comp (equivToCLM V) := by
  ext x
  simp

section CompleteUnitary

variable [CompleteSpace H]

/-- The adjoint of `equivToCLM U` is `equivToCLM U.symm`. -/
@[simp, grind =]
theorem adjoint_equivToCLM (U : H ≃ₗᵢ[ℂ] H) :
    ContinuousLinearMap.adjoint (equivToCLM U) = equivToCLM U.symm := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, equivToCLM_apply, equivToCLM_apply]
  calc
    ⟪U y, x⟫_ℂ = ⟪U y, U (U.symm x)⟫_ℂ := by simp
    _ = ⟪y, U.symm x⟫_ℂ := U.inner_map_map y (U.symm x)

/-- Every `ℂ`-linear isometric automorphism `U : H ≃ₗᵢ[ℂ] H` is unitary in `H →L[ℂ] H`. -/
theorem equivToCLM_mem_unitary (U : H ≃ₗᵢ[ℂ] H) : equivToCLM U ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff]
  constructor
  · ext x
    change (ContinuousLinearMap.adjoint (equivToCLM U)) (equivToCLM U x) = x
    simp
  · ext x
    change equivToCLM U ((ContinuousLinearMap.adjoint (equivToCLM U)) x) = x
    simp

/-- Unitary conjugation superoperator `ρ ↦ U ρ U†` on `TraceClassEnd H` induced by
`U : H ≃ₗᵢ[ℂ] H`. -/
def unitaryConjOfEquiv (U : H ≃ₗᵢ[ℂ] H) : TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  TauCeti.unitaryConjCLM (equivToCLM U)

theorem unitaryConjOfEquiv_def (U : H ≃ₗᵢ[ℂ] H) :
    unitaryConjOfEquiv U = TauCeti.unitaryConjCLM (equivToCLM U) :=
  unitaryConjOfEquiv.eq_1 U

@[simp, grind =]
theorem unitaryConjOfEquiv_refl :
    unitaryConjOfEquiv (LinearIsometryEquiv.refl ℂ H) =
      ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  rw [unitaryConjOfEquiv_def, equivToCLM_refl]
  apply ContinuousLinearMap.ext
  intro ρ
  apply OperatorGauge.Carrier.ext
  rw [TauCeti.toContinuousLinearMap_unitaryConjCLM]
  ext x
  have hadj : ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) = 1 := ContinuousLinearMap.adjoint_id
  rw [hadj]
  rfl

/-- Unitary conjugation by `U : H ≃ₗᵢ[ℂ] H` is a CPTP superoperator on `TraceClassEnd H`. -/
theorem isTraceClassCPTP_unitaryConjOfEquiv (U : H ≃ₗᵢ[ℂ] H) :
    IsTraceClassCPTP (unitaryConjOfEquiv U) := by
  rw [unitaryConjOfEquiv_def]
  exact TauCeti.isTraceClassCPTP_unitaryConjCLM (equivToCLM_mem_unitary U)

/-- Composition law `unitaryConjOfEquiv U ∘ unitaryConjOfEquiv V = unitaryConjOfEquiv (V.trans U)`.
-/
@[simp, grind =]
theorem unitaryConjOfEquiv_comp (U V : H ≃ₗᵢ[ℂ] H) :
    (unitaryConjOfEquiv U).comp (unitaryConjOfEquiv V) = unitaryConjOfEquiv (V.trans U) := by
  apply ContinuousLinearMap.ext
  intro ρ
  apply OperatorGauge.Carrier.ext
  simp only [ContinuousLinearMap.comp_apply, unitaryConjOfEquiv_def,
    TauCeti.toContinuousLinearMap_unitaryConjCLM, equivToCLM_trans]
  ext x
  simp [ContinuousLinearMap.adjoint_comp]

/-- Inverse cancellation `unitaryConjOfEquiv U.symm ∘ unitaryConjOfEquiv U = id`. -/
@[grind =]
theorem unitaryConjOfEquiv_symm_comp (U : H ≃ₗᵢ[ℂ] H) :
    (unitaryConjOfEquiv U.symm).comp (unitaryConjOfEquiv U) =
      ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  rw [unitaryConjOfEquiv_comp, LinearIsometryEquiv.self_trans_symm, unitaryConjOfEquiv_refl]

/-- Inverse cancellation `unitaryConjOfEquiv U ∘ unitaryConjOfEquiv U.symm = id`. -/
@[grind =]
theorem unitaryConjOfEquiv_comp_symm (U : H ≃ₗᵢ[ℂ] H) :
    (unitaryConjOfEquiv U).comp (unitaryConjOfEquiv U.symm) =
      ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  rw [unitaryConjOfEquiv_comp, LinearIsometryEquiv.symm_trans_self, unitaryConjOfEquiv_refl]

/-- Action of `unitaryConjOfEquiv U` on a rank-one operator `|ψ⟩⟨φ|`. -/
@[simp]
theorem unitaryConjOfEquiv_traceClassRankOne (U : H ≃ₗᵢ[ℂ] H) (ψ φ : H) :
    unitaryConjOfEquiv U (traceClassRankOne ψ φ) = traceClassRankOne (U ψ) (U φ) := by
  apply OperatorGauge.Carrier.ext
  rw [unitaryConjOfEquiv_def, TauCeti.toContinuousLinearMap_unitaryConjCLM,
    TauCeti.toContinuousLinearMap_traceClassRankOne,
    TauCeti.toContinuousLinearMap_traceClassRankOne, adjoint_equivToCLM]
  ext x
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, equivToCLM_apply]
  have hinner : ⟪φ, U.symm x⟫_ℂ = ⟪U φ, x⟫_ℂ := by
    calc
      ⟪φ, U.symm x⟫_ℂ = ⟪U φ, U (U.symm x)⟫_ℂ := (U.inner_map_map φ (U.symm x)).symm
      _ = ⟪U φ, x⟫_ℂ := by simp
  rw [hinner, map_smul]

/-- Joint continuity of `(ψ, φ) ↦ traceClassRankOne ψ φ` in `TraceClassEnd H`. -/
theorem continuous_traceClassRankOne :
    Continuous (fun p : H × H ↦ traceClassRankOne p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨u₀, v₀⟩ ε hε
  let M : ℝ := max (‖v₀‖ + 1) (‖u₀‖ + 1)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let δ : ℝ := min 1 (ε / (3 * M))
  refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun ⟨u, v⟩ huv ↦ ?_⟩
  rw [Prod.dist_eq, sup_lt_iff, dist_eq_norm, dist_eq_norm] at huv
  have hu : ‖u - u₀‖ < δ := huv.1
  have hv : ‖v - v₀‖ < δ := huv.2
  have hu1 : ‖u - u₀‖ < 1 := hu.trans_le (min_le_left _ _)
  have hv1 : ‖v - v₀‖ < 1 := hv.trans_le (min_le_left _ _)
  have hv_le : ‖v‖ ≤ M := by
    have h := norm_add_le (v - v₀) v₀
    rw [sub_add_cancel] at h
    exact h.trans (by linarith [le_max_left (‖v₀‖ + 1) (‖u₀‖ + 1)])
  have hsplit : traceClassRankOne u v - traceClassRankOne u₀ v₀ =
      traceClassRankOne (u - u₀) v + traceClassRankOne u₀ (v - v₀) := by
    apply OperatorGauge.Carrier.ext
    ext w
    simp [TauCeti.toContinuousLinearMap_traceClassRankOne, InnerProductSpace.rankOne_apply]
  have hu₀_le : ‖u₀‖ ≤ M :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right (‖v₀‖ + 1) (‖u₀‖ + 1))
  rw [dist_eq_norm, hsplit]
  calc
    ‖traceClassRankOne (u - u₀) v + traceClassRankOne u₀ (v - v₀)‖
        ≤ ‖traceClassRankOne (u - u₀) v‖ + ‖traceClassRankOne u₀ (v - v₀)‖ := norm_add_le _ _
    _ = ‖u - u₀‖ * ‖v‖ + ‖u₀‖ * ‖v - v₀‖ := by simp [TauCeti.norm_traceClassRankOne]
    _ ≤ δ * M + M * δ :=
        add_le_add
          (mul_le_mul hu.le hv_le (norm_nonneg _)
            (lt_min zero_lt_one (div_pos hε (by positivity))).le)
          (mul_le_mul hu₀_le hv.le (norm_nonneg _) hM.le)
    _ = 2 * (δ * M) := by ring
    _ ≤ 2 * (ε / (3 * M) * M) := by gcongr; exact min_le_right _ _
    _ = (2 / 3 : ℝ) * ε := by field_simp [hM.ne']
    _ < ε := by linarith

/-- Every trace-class operator `ρ : TraceClassEnd H` admits a trace-norm convergent expansion
`HasSum (fun n ↦ traceClassRankOne (y n) (u n)) ρ`. -/
theorem exists_hasSum_traceClassRankOne (ρ : TraceClassEnd H) :
    ∃ (y u : ℕ → H),
      Summable (fun n ↦ ‖y n‖ * ‖u n‖) ∧ HasSum (fun n ↦ traceClassRankOne (y n) (u n)) ρ := by
  let T : NuclearOperator ℂ H H := (NuclearOperator.traceClassEquiv ℂ H H).symm ρ
  have hT_eq : T.toContinuousLinearMap = ρ.toContinuousLinearMap :=
    NuclearOperator.toContinuousLinearMap_traceClassEquiv_symm ρ
  obtain ⟨f, y, hsum, hfy, -⟩ := exists_hasSum_smulRight_of_nuclearGauge_lt T.gauge_lt_top
  rw [hT_eq] at hsum
  let u : ℕ → H := fun n ↦ (InnerProductSpace.toDual ℂ H).symm (f n)
  have hu_norm : ∀ n, ‖u n‖ = ‖f n‖ := fun n ↦ (InnerProductSpace.toDual ℂ H).symm.norm_map (f n)
  have hsumm : Summable (fun n ↦ ‖y n‖ * ‖u n‖) := by
    refine hfy.congr fun n ↦ ?_
    rw [hu_norm, mul_comm]
  have _instCS : CompleteSpace (TraceClassEnd H) :=
    (NuclearOperator.traceClassEquiv ℂ H H).symm.toIsometryEquiv.completeSpace
  have hsumm_tc : Summable (fun n ↦ traceClassRankOne (y n) (u n)) := by
    refine Summable.of_norm ?_
    refine hsumm.congr fun n ↦ ?_
    rw [TauCeti.norm_traceClassRankOne]
  have hhas : HasSum (fun n ↦ traceClassRankOne (y n) (u n))
      (∑' n, traceClassRankOne (y n) (u n)) := hsumm_tc.hasSum
  have hto : HasSum (fun n ↦ (traceClassRankOne (y n) (u n)).toContinuousLinearMap)
      (∑' n, traceClassRankOne (y n) (u n)).toContinuousLinearMap := by
    simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      (OperatorGauge.Carrier.toContinuousLinearMapL _).hasSum hhas
  have hrank : ∀ n, (traceClassRankOne (y n) (u n)).toContinuousLinearMap =
      (f n).smulRight (y n) := fun n ↦ by
    ext w
    rw [TauCeti.toContinuousLinearMap_traceClassRankOne, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.smulRight_apply]
    have hf : InnerProductSpace.toDual ℂ H (u n) = f n :=
      (InnerProductSpace.toDual ℂ H).apply_symm_apply (f n)
    rw [← hf, InnerProductSpace.toDual_apply_apply]
  have hto' : HasSum (fun n ↦ (f n).smulRight (y n))
      (∑' n, traceClassRankOne (y n) (u n)).toContinuousLinearMap := by
    refine hto.congr_fun fun n ↦ (hrank n).symm
  have hρ_eq : (∑' n, traceClassRankOne (y n) (u n)) = ρ :=
    OperatorGauge.Carrier.ext (hto'.unique hsum)
  refine ⟨y, u, hsumm, ?_⟩
  simpa only [hρ_eq] using hhas

/-- If a family of unitaries `x ↦ U x` is strongly continuous on `H`, then `x ↦ U x ρ U x†` is
continuous in the trace norm of `TraceClassEnd H` for every `ρ : TraceClassEnd H`. -/
theorem continuous_unitaryConjOfEquiv {X : Type*} [TopologicalSpace X]
    (U : X → (H ≃ₗᵢ[ℂ] H)) (hU : ∀ ψ : H, Continuous (fun x ↦ U x ψ)) (ρ : TraceClassEnd H) :
    Continuous (fun x ↦ unitaryConjOfEquiv (U x) ρ) := by
  obtain ⟨y, u, _, hhas⟩ := exists_hasSum_traceClassRankOne ρ
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n))
      atTop (𝓝 ρ) := hhas.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / 3) (by positivity)
  let σ : TraceClassEnd H := ∑ n ∈ Finset.range N, traceClassRankOne (y n) (u n)
  have hσ_dist : ‖ρ - σ‖ < ε / 3 := by
    simpa [σ, dist_eq_norm, norm_sub_rev] using hN N le_rfl
  have hcont_σ : Continuous (fun x ↦ unitaryConjOfEquiv (U x) σ) := by
    have heq : (fun x ↦ unitaryConjOfEquiv (U x) σ) =
        fun x ↦ ∑ n ∈ Finset.range N, traceClassRankOne (U x (y n)) (U x (u n)) := by
      funext x
      simp only [σ, map_sum, unitaryConjOfEquiv_traceClassRankOne]
    rw [heq]
    induction Finset.range N using Finset.induction with
    | empty => simpa using continuous_const
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (continuous_traceClassRankOne.comp ((hU (y k)).prodMk (hU (u k)))).add ih
  have hσ_ev := Metric.tendsto_nhds.mp (hcont_σ.continuousAt.tendsto (x := x₀)) (ε / 3)
    (by positivity)
  filter_upwards [hσ_ev] with x hx
  have h1 : ‖unitaryConjOfEquiv (U x) ρ - unitaryConjOfEquiv (U x) σ‖ = ‖ρ - σ‖ := by
    rw [← map_sub, unitaryConjOfEquiv_def, TauCeti.norm_unitaryConjCLM_apply_of_mem_unitary]
    exact equivToCLM_mem_unitary (U x)
  have h2 : ‖unitaryConjOfEquiv (U x₀) σ - unitaryConjOfEquiv (U x₀) ρ‖ = ‖ρ - σ‖ := by
    rw [← map_sub, norm_sub_rev, unitaryConjOfEquiv_def,
      TauCeti.norm_unitaryConjCLM_apply_of_mem_unitary]
    exact equivToCLM_mem_unitary (U x₀)
  have h3 : ‖unitaryConjOfEquiv (U x) σ - unitaryConjOfEquiv (U x₀) σ‖ < ε / 3 := by
    simpa [dist_eq_norm] using hx
  rw [dist_eq_norm]
  calc
    ‖unitaryConjOfEquiv (U x) ρ - unitaryConjOfEquiv (U x₀) ρ‖
        = ‖(unitaryConjOfEquiv (U x) ρ - unitaryConjOfEquiv (U x) σ) +
            ((unitaryConjOfEquiv (U x) σ - unitaryConjOfEquiv (U x₀) σ) +
              (unitaryConjOfEquiv (U x₀) σ - unitaryConjOfEquiv (U x₀) ρ))‖ := by
          congr 1; abel
    _ ≤ ‖unitaryConjOfEquiv (U x) ρ - unitaryConjOfEquiv (U x) σ‖ +
          (‖unitaryConjOfEquiv (U x) σ - unitaryConjOfEquiv (U x₀) σ‖ +
            ‖unitaryConjOfEquiv (U x₀) σ - unitaryConjOfEquiv (U x₀) ρ‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

end CompleteUnitary

end UnitaryChannels

section RandomUnitaryChannel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Random-unitary quantum channel `ℰ[ρ] = ∫ ω, U(ω) ρ U(ω)† ∂μ(ω)` on `TraceClassEnd H`
(Sec. 2.1, `main.tex:60`, Eq. `(1)`). -/
def randomUnitaryChannel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → (H ≃ₗᵢ[ℂ] H)) (ρ : TraceClassEnd H) : TraceClassEnd H :=
  ∫ ω, unitaryConjOfEquiv (U ω) ρ ∂μ

theorem randomUnitaryChannel_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → (H ≃ₗᵢ[ℂ] H)) (ρ : TraceClassEnd H) :
    randomUnitaryChannel μ U ρ = ∫ ω, unitaryConjOfEquiv (U ω) ρ ∂μ :=
  randomUnitaryChannel.eq_1 μ U ρ

/-- Pointwise trace-norm bound `‖unitaryConjOfEquiv (U ω) ρ‖ = ‖ρ‖`. -/
@[simp]
theorem norm_unitaryConjOfEquiv (U : H ≃ₗᵢ[ℂ] H) (ρ : TraceClassEnd H) :
    ‖unitaryConjOfEquiv U ρ‖ = ‖ρ‖ := by
  rw [unitaryConjOfEquiv_def]
  exact TauCeti.norm_unitaryConjCLM_apply_of_mem_unitary (equivToCLM_mem_unitary U) ρ

/-- Any `AEStronglyMeasurable` family of unitary conjugations on a finite measure space is Bochner
integrable on every `ρ : TraceClassEnd H`. -/
theorem integrable_unitaryConjOfEquiv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (U : Ω → (H ≃ₗᵢ[ℂ] H)) (ρ : TraceClassEnd H)
    (hmeas : AEStronglyMeasurable (fun ω ↦ unitaryConjOfEquiv (U ω) ρ) μ) :
    Integrable (fun ω ↦ unitaryConjOfEquiv (U ω) ρ) μ :=
  Integrable.of_bound hmeas ‖ρ‖ (ae_of_all μ fun ω ↦ by rw [norm_unitaryConjOfEquiv])

/-- Strongly continuous unitary families evaluated along an `AEMeasurable` parameter `p : Ω → X`
yield trace-norm `AEStronglyMeasurable` operator-conjugation orbits, provided `X` has a
second-countable metrizable Borel structure (e.g., `X = ℝ` or `X = ℂ`). -/
theorem aestronglyMeasurable_unitaryConjOfEquiv_of_continuous
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    (μ : Measure Ω) (U : X → (H ≃ₗᵢ[ℂ] H))
    (hU : ∀ ψ : H, Continuous (fun x ↦ U x ψ)) {p : Ω → X} (hp : AEMeasurable p μ)
    (ρ : TraceClassEnd H) :
    AEStronglyMeasurable (fun ω ↦ unitaryConjOfEquiv (U (p ω)) ρ) μ := by
  have hcont := continuous_unitaryConjOfEquiv U hU ρ
  exact hcont.comp_aestronglyMeasurable hp.aestronglyMeasurable

/-- Linearity of `randomUnitaryChannel` under addition. -/
theorem randomUnitaryChannel_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → (H ≃ₗᵢ[ℂ] H)) {ρ σ : TraceClassEnd H}
    (hρ : Integrable (fun ω ↦ unitaryConjOfEquiv (U ω) ρ) μ)
    (hσ : Integrable (fun ω ↦ unitaryConjOfEquiv (U ω) σ) μ) :
    randomUnitaryChannel μ U (ρ + σ) =
      randomUnitaryChannel μ U ρ + randomUnitaryChannel μ U σ := by
  simp only [randomUnitaryChannel_def, map_add]
  exact integral_add hρ hσ

/-- Linearity of `randomUnitaryChannel` under scalar multiplication. -/
theorem randomUnitaryChannel_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → (H ≃ₗᵢ[ℂ] H)) (c : ℂ) (ρ : TraceClassEnd H) :
    randomUnitaryChannel μ U (c • ρ) = c • randomUnitaryChannel μ U ρ := by
  simp only [randomUnitaryChannel_def, map_smul]
  exact integral_smul c (fun ω ↦ unitaryConjOfEquiv (U ω) ρ)

/-- Random-unitary channels over a probability measure preserve the trace. -/
theorem traceClassTraceCLM_randomUnitaryChannel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → (H ≃ₗᵢ[ℂ] H)) (ρ : TraceClassEnd H)
    (hint : Integrable (fun ω ↦ unitaryConjOfEquiv (U ω) ρ) μ) :
    traceClassTraceCLM ℂ H (randomUnitaryChannel μ U ρ) = traceClassTraceCLM ℂ H ρ := by
  rw [randomUnitaryChannel_def]
  let trR : TraceClassEnd H →L[ℝ] ℂ := (traceClassTraceCLM ℂ H).restrictScalars ℝ
  have htr : ∀ σ : TraceClassEnd H, traceClassTraceCLM ℂ H σ = trR σ := fun _ ↦ rfl
  rw [htr, ← trR.integral_comp_comm hint]
  have hconst : (fun ω ↦ trR (unitaryConjOfEquiv (U ω) ρ)) =
      fun _ ↦ traceClassTraceCLM ℂ H ρ := by
    funext ω
    change traceClassTraceCLM ℂ H (unitaryConjOfEquiv (U ω) ρ) = _
    rw [unitaryConjOfEquiv_def]
    exact TauCeti.traceClassTraceCLM_unitaryConjCLM_of_mem_unitary
      (equivToCLM_mem_unitary (U ω)) ρ
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- Random-unitary channels preserve trace-class positivity. -/
theorem randomUnitaryChannel_isTraceClassPositive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → (H ≃ₗᵢ[ℂ] H)) {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ)
    (hint : Integrable (fun ω ↦ unitaryConjOfEquiv (U ω) ρ) μ) :
    IsTraceClassPositive (randomUnitaryChannel μ U ρ) := by
  rw [TauCeti.isTraceClassPositive_iff, ContinuousLinearMap.isPositive_iff_complex]
  let toCLM : TraceClassEnd H →L[ℝ] (H →L[ℂ] H) :=
    (OperatorGauge.Carrier.toContinuousLinearMapL _).restrictScalars ℝ
  have htoCLM : ∀ σ : TraceClassEnd H, toCLM σ = σ.toContinuousLinearMap := fun σ ↦
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply σ
  have hclm : (randomUnitaryChannel μ U ρ).toContinuousLinearMap =
      ∫ ω, toCLM (unitaryConjOfEquiv (U ω) ρ) ∂μ := by
    rw [randomUnitaryChannel_def, ← htoCLM]
    exact (toCLM.integral_comp_comm hint).symm
  have hint_clm : Integrable (fun ω ↦ toCLM (unitaryConjOfEquiv (U ω) ρ)) μ :=
    toCLM.integrable_comp hint
  intro ψ
  let evalPsi : (H →L[ℂ] H) →L[ℝ] ℂ :=
    (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).comp
      (((innerSL ℂ ψ).comp (ContinuousLinearMap.apply ℂ H ψ)).restrictScalars ℝ)
  have heval : ∀ T : H →L[ℂ] H, evalPsi T = ⟪T ψ, ψ⟫_ℂ := fun T ↦ by
    simp [evalPsi, inner_conj_symm]
  have hint_inner :
      Integrable (fun ω ↦ ⟪(unitaryConjOfEquiv (U ω) ρ).toContinuousLinearMap ψ, ψ⟫_ℂ) μ := by
    refine (evalPsi.integrable_comp hint_clm).congr ?_
    filter_upwards with ω
    rw [heval, htoCLM]
  have hinner : ⟪(randomUnitaryChannel μ U ρ).toContinuousLinearMap ψ, ψ⟫_ℂ =
      ∫ ω, ⟪(unitaryConjOfEquiv (U ω) ρ).toContinuousLinearMap ψ, ψ⟫_ℂ ∂μ := by
    rw [← heval, hclm, ← evalPsi.integral_comp_comm hint_clm]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only
    rw [heval, htoCLM]
  rw [hinner]
  have hpos_pt : ∀ ω, (unitaryConjOfEquiv (U ω) ρ).toContinuousLinearMap.IsPositive := fun ω ↦
    TauCeti.isTraceClassPositive_iff.1
      ((TauCeti.isTraceClassCPTP_iff.1
        (isTraceClassCPTP_unitaryConjOfEquiv (U ω))).1.map_isTraceClassPositive hρ)
  have hre : ∀ ω,
      (RCLike.re ⟪(unitaryConjOfEquiv (U ω) ρ).toContinuousLinearMap ψ, ψ⟫_ℂ : ℂ) =
        ⟪(unitaryConjOfEquiv (U ω) ρ).toContinuousLinearMap ψ, ψ⟫_ℂ := fun ω ↦
    ((ContinuousLinearMap.isPositive_iff_complex _).1 (hpos_pt ω) ψ).1
  have hnn : ∀ ω, 0 ≤ (⟪(unitaryConjOfEquiv (U ω) ρ).toContinuousLinearMap ψ, ψ⟫_ℂ).re :=
    fun ω ↦ ((ContinuousLinearMap.isPositive_iff_complex _).1 (hpos_pt ω) ψ).2
  have hint_re : Integrable
      (fun ω ↦ (⟪(unitaryConjOfEquiv (U ω) ρ).toContinuousLinearMap ψ, ψ⟫_ℂ).re) μ :=
    Complex.reCLM.integrable_comp hint_inner
  have hre_eq : ∫ ω, ⟪(unitaryConjOfEquiv (U ω) ρ).toContinuousLinearMap ψ, ψ⟫_ℂ ∂μ =
      Complex.ofRealCLM
        (∫ ω, (⟪(unitaryConjOfEquiv (U ω) ρ).toContinuousLinearMap ψ, ψ⟫_ℂ).re ∂μ) := by
    rw [← Complex.ofRealCLM.integral_comp_comm hint_re]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    exact (hre ω).symm
  rw [hre_eq]
  refine ⟨by simp, integral_nonneg hnn⟩

/-- Random-unitary channels over a probability measure preserve density states. -/
theorem randomUnitaryChannel_isDensityState {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → (H ≃ₗᵢ[ℂ] H)) {ρ : TraceClassEnd H}
    (hρ : IsDensityState ρ)
    (hint : Integrable (fun ω ↦ unitaryConjOfEquiv (U ω) ρ) μ) :
    IsDensityState (randomUnitaryChannel μ U ρ) := by
  rw [TauCeti.isDensityState_iff] at hρ ⊢
  exact ⟨randomUnitaryChannel_isTraceClassPositive μ U hρ.1 hint,
    (traceClassTraceCLM_randomUnitaryChannel μ U ρ hint).trans hρ.2⟩

/-- Random-unitary channels over a probability measure contract trace norm. -/
theorem norm_randomUnitaryChannel_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → (H ≃ₗᵢ[ℂ] H)) (ρ : TraceClassEnd H) :
    ‖randomUnitaryChannel μ U ρ‖ ≤ ‖ρ‖ := by
  calc
    ‖randomUnitaryChannel μ U ρ‖ ≤ ∫ ω, ‖unitaryConjOfEquiv (U ω) ρ‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ _ : Ω, ‖ρ‖ ∂μ := by simp only [norm_unitaryConjOfEquiv]
    _ = ‖ρ‖ := by simp

/-- Random-unitary channel packaged as a bounded `ℂ`-linear superoperator
`TraceClassEnd H →L[ℂ] TraceClassEnd H`. -/
def randomUnitaryChannelCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → (H ≃ₗᵢ[ℂ] H))
    (hmeas : ∀ ρ : TraceClassEnd H,
      AEStronglyMeasurable (fun ω ↦ unitaryConjOfEquiv (U ω) ρ) μ) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  LinearMap.mkContinuous
    { toFun := randomUnitaryChannel μ U
      map_add' := fun ρ σ ↦ randomUnitaryChannel_add μ U
        (integrable_unitaryConjOfEquiv μ U ρ (hmeas ρ))
        (integrable_unitaryConjOfEquiv μ U σ (hmeas σ))
      map_smul' := fun c ρ ↦ randomUnitaryChannel_smul μ U c ρ }
    1 (fun ρ ↦ by
      change ‖randomUnitaryChannel μ U ρ‖ ≤ 1 * ‖ρ‖
      rw [one_mul]
      exact norm_randomUnitaryChannel_le μ U ρ)

@[simp]
theorem randomUnitaryChannelCLM_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → (H ≃ₗᵢ[ℂ] H))
    (hmeas : ∀ ρ : TraceClassEnd H,
      AEStronglyMeasurable (fun ω ↦ unitaryConjOfEquiv (U ω) ρ) μ)
    (ρ : TraceClassEnd H) :
    randomUnitaryChannelCLM μ U hmeas ρ = randomUnitaryChannel μ U ρ :=
  LinearMap.mkContinuous_apply _ _ _ _

/-- Random-unitary channels over a probability measure are completely positive. -/
theorem isTraceClassCP_randomUnitaryChannelCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → (H ≃ₗᵢ[ℂ] H))
    (hmeas : ∀ ρ : TraceClassEnd H,
      AEStronglyMeasurable (fun ω ↦ unitaryConjOfEquiv (U ω) ρ) μ) :
    IsTraceClassCP (randomUnitaryChannelCLM μ U hmeas) := by
  rw [TauCeti.isTraceClassCP_iff]
  intro k M hM
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro B
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  let toCLM : TraceClassEnd H →L[ℝ] (H →L[ℂ] H) :=
    (OperatorGauge.Carrier.toContinuousLinearMapL _).restrictScalars ℝ
  have htoCLM : ∀ σ : TraceClassEnd H, toCLM σ = σ.toContinuousLinearMap := fun σ ↦
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply σ
  have hint : ∀ i j : Fin k, Integrable (fun ω ↦ unitaryConjOfEquiv (U ω) (M i j)) μ :=
    fun i j ↦ integrable_unitaryConjOfEquiv μ U (M i j) (hmeas (M i j))
  let term : Ω → (H →L[ℂ] H) := fun ω ↦
    ∑ i, ∑ j, star (B i) * (unitaryConjOfEquiv (U ω) (M i j)).toContinuousLinearMap * B j
  have hterm_int : ∀ i j : Fin k, Integrable
      (fun ω ↦ star (B i) * (unitaryConjOfEquiv (U ω) (M i j)).toContinuousLinearMap * B j)
      μ := fun i j ↦ by
    let L := (ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) (star (B i)) (B j)).comp toCLM
    simpa [L, htoCLM] using L.integrable_comp (hint i j)
  have hsum_int :
      (∑ i, ∑ j, star (B i) *
        ((M.map (randomUnitaryChannelCLM μ U hmeas)).map
          OperatorGauge.Carrier.toContinuousLinearMap i j) * B j) =
        ∫ ω, term ω ∂μ := by
    have hev : ∀ i j : Fin k,
        star (B i) * (randomUnitaryChannel μ U (M i j)).toContinuousLinearMap * B j =
          ∫ ω, star (B i) *
            (unitaryConjOfEquiv (U ω) (M i j)).toContinuousLinearMap * B j ∂μ := fun i j ↦ by
      let L := (ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) (star (B i)) (B j)).comp toCLM
      rw [randomUnitaryChannel_def]
      simpa [L, htoCLM] using (L.integral_comp_comm (hint i j)).symm
    simp only [CStarMatrix.map_apply, randomUnitaryChannelCLM_apply]
    simp_rw [hev]
    have hrow : ∀ i : Fin k,
        (∑ j : Fin k, ∫ ω,
          star (B i) * (unitaryConjOfEquiv (U ω) (M i j)).toContinuousLinearMap * B j ∂μ) =
          ∫ ω, ∑ j : Fin k,
            star (B i) * (unitaryConjOfEquiv (U ω) (M i j)).toContinuousLinearMap * B j ∂μ :=
      fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j).symm
    simp_rw [hrow]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j).symm
  have hterm_tot : Integrable term μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
  let evalX : (H →L[ℂ] H) →L[ℝ] ℂ :=
    (Complex.conjCLE.toContinuousLinearMap.restrictScalars ℝ).comp
      (((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)).restrictScalars ℝ)
  have hevalX : ∀ T : H →L[ℂ] H, evalX T = ⟪T x, x⟫_ℂ := fun T ↦ by
    simp [evalX, inner_conj_symm]
  have happly : ⟪(∑ i, ∑ j, star (B i) * ((M.map (randomUnitaryChannelCLM μ U hmeas)).map
        OperatorGauge.Carrier.toContinuousLinearMap i j) * B j) x, x⟫_ℂ =
      ∫ ω, ⟪term ω x, x⟫_ℂ ∂μ := by
    rw [hsum_int, ← hevalX, ← evalX.integral_comp_comm hterm_tot]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only
    exact hevalX (term ω)
  rw [happly]
  have hpt : ∀ ω, (RCLike.re ⟪term ω x, x⟫_ℂ : ℂ) = ⟪term ω x, x⟫_ℂ ∧
      0 ≤ (⟪term ω x, x⟫_ℂ).re := fun ω ↦
    (ContinuousLinearMap.isPositive_iff_complex (term ω)).1
      (ContinuousLinearMap.nonneg_iff_isPositive.1
        ((CStarMatrix.nonneg_iff_forall_sum_nonneg.1
          ((TauCeti.isTraceClassCP_iff.1
            (TauCeti.isTraceClassCPTP_iff.1
              (isTraceClassCPTP_unitaryConjOfEquiv (U ω))).1) k M hM)) B)) x
  have hint_inner : Integrable (fun ω ↦ ⟪term ω x, x⟫_ℂ) μ :=
    evalX.integrable_comp hterm_tot |>.congr (ae_of_all μ fun ω ↦ hevalX (term ω))
  have hint_re : Integrable (fun ω ↦ (⟪term ω x, x⟫_ℂ).re) μ :=
    Complex.reCLM.integrable_comp hint_inner
  have hre_eq : ∫ ω, ⟪term ω x, x⟫_ℂ ∂μ =
      Complex.ofRealCLM (∫ ω, (⟪term ω x, x⟫_ℂ).re ∂μ) := by
    rw [← Complex.ofRealCLM.integral_comp_comm hint_re]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    exact (hpt ω).1.symm
  rw [hre_eq]
  refine ⟨by simp, integral_nonneg fun ω ↦ (hpt ω).2⟩

/-- Random-unitary channels over a probability measure are CPTP. -/
theorem isTraceClassCPTP_randomUnitaryChannelCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → (H ≃ₗᵢ[ℂ] H))
    (hmeas : ∀ ρ : TraceClassEnd H,
      AEStronglyMeasurable (fun ω ↦ unitaryConjOfEquiv (U ω) ρ) μ) :
    IsTraceClassCPTP (randomUnitaryChannelCLM μ U hmeas) := by
  rw [TauCeti.isTraceClassCPTP_iff, TauCeti.isTracePreserving_iff]
  refine ⟨isTraceClassCP_randomUnitaryChannelCLM μ U hmeas, fun ρ ↦ ?_⟩
  exact traceClassTraceCLM_randomUnitaryChannel μ U ρ
    (integrable_unitaryConjOfEquiv μ U ρ (hmeas ρ))

/-- Composition `𝒞_λ = ℰ_λ ∘ 𝒞` modeling a noisy state-transfer channel
(Sec. 2.1, `main.tex:57`). -/
def noisyChannel (E C : TraceClassEnd H →L[ℂ] TraceClassEnd H) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  E.comp C

theorem isTraceClassCPTP_noisyChannel {E C : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hE : IsTraceClassCPTP E) (hC : IsTraceClassCPTP C) :
    IsTraceClassCPTP (noisyChannel E C) :=
  hE.comp hC

end RandomUnitaryChannel

section Interleaving

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Sequential composition of `n` superoperators `F 0, ..., F (n - 1)` in physical time order:
`(F (n - 1) ∘ ... ∘ F 0)`. -/
def seqCompose {n : ℕ} (F : Fin n → (TraceClassEnd H →L[ℂ] TraceClassEnd H)) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  (List.ofFn F).foldl (fun acc step ↦ step.comp acc) (ContinuousLinearMap.id ℂ _)

@[simp]
theorem seqCompose_zero (F : Fin 0 → (TraceClassEnd H →L[ℂ] TraceClassEnd H)) :
    seqCompose F = ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
  simp [seqCompose]

theorem seqCompose_succ {n : ℕ} (F : Fin (n + 1) → (TraceClassEnd H →L[ℂ] TraceClassEnd H)) :
    seqCompose F = (F (Fin.last n)).comp (seqCompose (fun k : Fin n ↦ F k.castSucc)) := by
  rw [seqCompose, seqCompose, List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl

/-- Interleaved controlled channel
`𝒜ₙ ∘ ℰₙ ∘ 𝒜ₙ₋₁ ∘ ... ∘ 𝒜₁ ∘ ℰ₁ ∘ 𝒜₀` on `TraceClassEnd H` (Sec. 3.2, `main.tex:257`,
Eq. `(29)`). -/
def seqInterleaved {n : ℕ}
    (A : Fin (n + 1) → (TraceClassEnd H →L[ℂ] TraceClassEnd H))
    (E : Fin n → (TraceClassEnd H →L[ℂ] TraceClassEnd H)) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  (seqCompose (fun k : Fin n ↦ (A k.succ).comp (E k))).comp (A 0)

@[simp]
theorem seqInterleaved_zero
    (A : Fin 1 → (TraceClassEnd H →L[ℂ] TraceClassEnd H))
    (E : Fin 0 → (TraceClassEnd H →L[ℂ] TraceClassEnd H)) :
    seqInterleaved A E = A 0 := by
  simp [seqInterleaved]

theorem seqInterleaved_succ {n : ℕ}
    (A : Fin (n + 2) → (TraceClassEnd H →L[ℂ] TraceClassEnd H))
    (E : Fin (n + 1) → (TraceClassEnd H →L[ℂ] TraceClassEnd H)) :
    seqInterleaved A E =
      ((A (Fin.last (n + 1))).comp (E (Fin.last n))).comp
        (seqInterleaved (fun k : Fin (n + 1) ↦ A k.castSucc) (fun k : Fin n ↦ E k.castSucc)) := by
  simp only [seqInterleaved, seqCompose_succ, ContinuousLinearMap.comp_assoc]
  rfl

/-- Composition of CPTP maps preserves `IsTraceClassCPTP`: an interleaved channel built from
CPTP noise channels and CPTP interventions is CPTP. -/
theorem isTraceClassCPTP_seqInterleaved {n : ℕ}
    {A : Fin (n + 1) → (TraceClassEnd H →L[ℂ] TraceClassEnd H)}
    {E : Fin n → (TraceClassEnd H →L[ℂ] TraceClassEnd H)}
    (hA : ∀ k, IsTraceClassCPTP (A k)) (hE : ∀ k, IsTraceClassCPTP (E k)) :
    IsTraceClassCPTP (seqInterleaved A E) := by
  induction n with
  | zero =>
    rw [seqInterleaved_zero]
    exact hA 0
  | succ m ih =>
    rw [seqInterleaved_succ]
    exact (hA (Fin.last (m + 1))).comp ((hE (Fin.last m)).comp
      (ih (fun k ↦ hA k.castSucc) (fun k ↦ hE k.castSucc)))

private theorem seqCompose_split_aux {n : ℕ}
    (M N : Fin (n + 1) → (TraceClassEnd H →L[ℂ] TraceClassEnd H))
    (E : Fin n → (TraceClassEnd H →L[ℂ] TraceClassEnd H)) :
    (M (Fin.last n)).comp
        (seqCompose (fun k : Fin n ↦ ((N k.succ).comp (E k)).comp (M k.castSucc))) =
      (seqCompose (fun k : Fin n ↦ ((M k.succ).comp (N k.succ)).comp (E k))).comp (M 0) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [seqCompose_succ, seqCompose_succ]
    have hprev := ih (fun k : Fin (m + 1) ↦ M k.castSucc)
      (fun k : Fin (m + 1) ↦ N k.castSucc) (fun k : Fin m ↦ E k.castSucc)
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have h0 : (Fin.castSucc (0 : Fin (m + 1)) : Fin (m + 2)) = 0 := rfl
    simp only [hsucc, h0] at hprev ⊢
    simp_rw [← Fin.succ_castSucc] at hprev
    calc
      (M (Fin.last (m + 1))).comp
          ((((N (Fin.last (m + 1))).comp (E (Fin.last m))).comp (M (Fin.last m).castSucc)).comp
            (seqCompose fun k : Fin m ↦
              ((N k.castSucc.succ).comp (E k.castSucc)).comp (M k.castSucc.castSucc)))
        = (((M (Fin.last (m + 1))).comp (N (Fin.last (m + 1)))).comp (E (Fin.last m))).comp
            ((M (Fin.last m).castSucc).comp
              (seqCompose fun k : Fin m ↦
                ((N k.castSucc.succ).comp (E k.castSucc)).comp (M k.castSucc.castSucc))) := by
          ext ρ x; simp
      _ = (((M (Fin.last (m + 1))).comp (N (Fin.last (m + 1)))).comp (E (Fin.last m))).comp
            ((seqCompose fun k : Fin m ↦
              ((M k.castSucc.succ).comp (N k.castSucc.succ)).comp (E k.castSucc)).comp (M 0)) := by
          rw [hprev]
      _ = ((((M (Fin.last (m + 1))).comp (N (Fin.last (m + 1)))).comp (E (Fin.last m))).comp
            (seqCompose fun k : Fin m ↦
              ((M k.castSucc.succ).comp (N k.castSucc.succ)).comp (E k.castSucc))).comp
            (M 0) := by
          ext ρ x; simp

/-- Telescoping factorization of an interleaved channel (Sec. 3.3, `main.tex:269–282`,
Eqs. `(31)–(34)`): if every `A k` factors as `M k ∘ N k` with boundary normalization
`N 0 = id` and `M n = id`, then `seqInterleaved A E` equals the sequential product
`∏_{k=0}^{n-1} (N_{k+1} ∘ E_k ∘ M_k)`. -/
theorem seqInterleaved_split {n : ℕ}
    (A M N : Fin (n + 1) → (TraceClassEnd H →L[ℂ] TraceClassEnd H))
    (E : Fin n → (TraceClassEnd H →L[ℂ] TraceClassEnd H))
    (hsplit : ∀ k : Fin (n + 1), A k = (M k).comp (N k))
    (hN0 : N 0 = ContinuousLinearMap.id ℂ _)
    (hMn : M (Fin.last n) = ContinuousLinearMap.id ℂ _) :
    seqInterleaved A E =
      seqCompose (fun k : Fin n ↦ ((N k.succ).comp (E k)).comp (M k.castSucc)) := by
  have h := seqCompose_split_aux M N E
  rw [hMn, ContinuousLinearMap.id_comp] at h
  have hM0 : M 0 = A 0 := by rw [hsplit 0, hN0, ContinuousLinearMap.comp_id]
  have hMN : ∀ k : Fin n, (M k.succ).comp (N k.succ) = A k.succ := fun k ↦ (hsplit k.succ).symm
  simp_rw [hMN, hM0] at h
  exact h.symm

end Interleaving

section GroupDecoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite control-group average `(1 / |G|) ∑_{g ∈ G} g† A g` on `H →L[ℂ] H`
(Sec. 3.1, `main.tex:195`, Eq. `(21)`). -/
def groupAverageOp {G : Type*} [Fintype G]
    (ρ : G → (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (equivToCLM (ρ g).symm).comp (A.comp (equivToCLM (ρ g)))

omit [CompleteSpace H] in
theorem groupAverageOp_def {G : Type*} [Fintype G]
    (ρ : G → (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H) :
    groupAverageOp ρ A = ((Fintype.card G : ℂ)⁻¹) •
      ∑ g : G, (equivToCLM (ρ g).symm).comp (A.comp (equivToCLM (ρ g))) :=
  groupAverageOp.eq_1 ρ A

omit [CompleteSpace H] in
/-- The control-group average commutes with every element of a group representation `ρ`
(Sec. 3.1, `main.tex:197`: `overline{S}_α` commutes with `G`). -/
theorem commute_groupAverageOp {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H) (h : G) :
    (equivToCLM (ρ h)).comp (groupAverageOp (fun g ↦ ρ g) A) =
      (groupAverageOp (fun g ↦ ρ g) A).comp (equivToCLM (ρ h)) := by
  have heq : (equivToCLM (ρ h)).comp
      (∑ g : G, (equivToCLM (ρ g).symm).comp (A.comp (equivToCLM (ρ g)))) =
      (∑ g : G, (equivToCLM (ρ g).symm).comp (A.comp (equivToCLM (ρ g)))).comp
        (equivToCLM (ρ h)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply, sum_apply, equivToCLM_apply]
    rw [map_sum]
    have hmul : ∀ g : G,
        ρ h ((ρ g).symm (A (ρ g x))) =
          (ρ (g * h⁻¹)).symm (A (ρ (g * h⁻¹) (ρ h x))) := by
      intro g
      have h1 : ρ (g * h⁻¹) (ρ h x) = ρ g x := by
        calc
          ρ (g * h⁻¹) (ρ h x) = ((ρ (g * h⁻¹)) * (ρ h)) x := rfl
          _ = ρ ((g * h⁻¹) * h) x := by rw [← map_mul]
          _ = ρ g x := by simp
      have h2 : ρ h ((ρ g).symm (A (ρ g x))) = (ρ (g * h⁻¹)).symm (A (ρ g x)) := by
        apply (ρ (g * h⁻¹)).injective
        simp only [LinearIsometryEquiv.apply_symm_apply]
        calc
          ρ (g * h⁻¹) (ρ h ((ρ g).symm (A (ρ g x)))) =
              ((ρ (g * h⁻¹)) * (ρ h)) ((ρ g).symm (A (ρ g x))) := rfl
          _ = ρ ((g * h⁻¹) * h) ((ρ g).symm (A (ρ g x))) := by rw [← map_mul]
          _ = ρ g ((ρ g).symm (A (ρ g x))) := by simp
          _ = A (ρ g x) := by simp
      rw [h1, h2]
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ (fun _ ↦ rfl)
  rw [groupAverageOp_def, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, heq]

/-- Hahn spin-echo identity on `ℂ²` (Sec. 3.1, `main.tex:206`, Eq. `(23)`):
`σₓ exp(-i (τ/2) B σ_z) σₓ exp(-i (τ/2) B σ_z) = 1`. -/
theorem hahnSpinEcho_eq_one (τ B : ℝ) :
    let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)
    let σxMat : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then 0 else 1
    let σzMat : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    let σx : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      e.symm.toContinuousLinearMap.comp
        ((Matrix.toLin' σxMat).toContinuousLinearMap.comp e.toContinuousLinearMap)
    let σz : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      e.symm.toContinuousLinearMap.comp
        ((Matrix.toLin' σzMat).toContinuousLinearMap.comp e.toContinuousLinearMap)
    σx * NormedSpace.exp ((-Complex.I * ((τ / 2 * B : ℝ) : ℂ)) • σz) * σx *
      NormedSpace.exp ((-Complex.I * ((τ / 2 * B : ℝ) : ℂ)) • σz) = 1 := by
  intro e σxMat σzMat σx σz
  have hσx_sq : σx * σx = 1 := by
    ext x i
    fin_cases i <;> simp [σx, σxMat, e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hσx_conj : σx * σz * σx = -σz := by
    ext x i
    fin_cases i <;> simp [σx, σz, σxMat, σzMat, e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  let ux : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ :=
    ⟨σx, σx, hσx_sq, hσx_sq⟩
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (-Complex.I * ((τ / 2 * B : ℝ) : ℂ)) • σz
  let instQ := NormedAlgebra.restrictScalars ℚ ℂ
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  have hconj : σx * NormedSpace.exp A * σx = NormedSpace.exp (-A) := by
    have hu := @NormedSpace.exp_units_conj _ _ instQ _ ux A
    have hux : (ux : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = σx := rfl
    have hux_inv : ((ux⁻¹ : _) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = σx :=
      rfl
    have hsmul : σx * A * σx = -A := by
      simp only [A]
      rw [mul_smul_comm, smul_mul_assoc, hσx_conj, smul_neg]
    rw [hux, hux_inv, hsmul] at hu
    exact hu.symm
  have hadd := @NormedSpace.exp_add_of_commute _ _ instQ _ (-A) A
    (Commute.neg_left (Commute.refl A))
  change σx * NormedSpace.exp A * σx * NormedSpace.exp A = 1
  rw [hconj, ← hadd, neg_add_cancel, NormedSpace.exp_zero]

end GroupDecoupling

section Fidelity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pure-state fidelity `F(ρ, |ψ⟩⟨ψ|) = Re ⟪ψ, ρ ψ⟫_ℂ` for a trace-class operator `ρ` and
state vector `ψ : H`. -/
def pureFidelity (ρ : TraceClassEnd H) (ψ : H) : ℝ :=
  (⟪ψ, ρ.toContinuousLinearMap ψ⟫_ℂ).re

theorem pureFidelity_def (ρ : TraceClassEnd H) (ψ : H) :
    pureFidelity ρ ψ = (⟪ψ, ρ.toContinuousLinearMap ψ⟫_ℂ).re :=
  pureFidelity.eq_1 ρ ψ

theorem pureFidelity_nonneg {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) (ψ : H) :
    0 ≤ pureFidelity ρ ψ := by
  rw [TauCeti.isTraceClassPositive_iff, ContinuousLinearMap.isPositive_iff_complex] at hρ
  have h1 := (hρ ψ).1
  have h2 := (hρ ψ).2
  rw [pureFidelity_def]
  have hconj : (⟪ψ, ρ.toContinuousLinearMap ψ⟫_ℂ).re = (⟪ρ.toContinuousLinearMap ψ, ψ⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [hconj]
  exact h2

theorem pureFidelity_self {ψ : H} (hψ : ‖ψ‖ = 1) :
    pureFidelity (traceClassRankOne ψ ψ) ψ = 1 := by
  simp [pureFidelity_def, TauCeti.toContinuousLinearMap_traceClassRankOne,
    InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hψ]

/-- Uhlmann fidelity `F(ρ, σ) = (Tr √(√ρ σ √ρ))²` on positive trace-class operators (Sec. 5,
`main.tex:588–590`, Eq. `(81)`), expressed as `(‖√(√ρ σ √ρ)‖₁)²` via the nuclear norm. -/
def uhlmannFidelity (ρ σ : TraceClassEnd H) : ℝ :=
  ((CFC.sqrt (CFC.sqrt ρ.toContinuousLinearMap ∘L
      σ.toContinuousLinearMap ∘L CFC.sqrt ρ.toContinuousLinearMap)).nuclearENorm.toReal) ^ 2

theorem uhlmannFidelity_def (ρ σ : TraceClassEnd H) :
    uhlmannFidelity ρ σ =
      ((CFC.sqrt (CFC.sqrt ρ.toContinuousLinearMap ∘L
          σ.toContinuousLinearMap ∘L
            CFC.sqrt ρ.toContinuousLinearMap)).nuclearENorm.toReal) ^ 2 :=
  uhlmannFidelity.eq_1 ρ σ

theorem uhlmannFidelity_nonneg (ρ σ : TraceClassEnd H) : 0 ≤ uhlmannFidelity ρ σ :=
  sq_nonneg _

end Fidelity

end Papers.arxiv_2307_02059
