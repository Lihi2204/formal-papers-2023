module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A generalization of
   the achievable rate of a MISO system using Bode-Fano wideband matching theory",
   arXiv:2310.09723 (v1), https://arxiv.org/abs/2310.09723v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Achievable Rate Optimization Definitions and Pointwise Waterfilling

Core problem specification for achievable rate maximization under generalized Bode-Fano matching
constraints, the extended-nonnegative Bode-Fano log-barrier justification, admissibility and
feasibility predicates, and pointwise frequency-domain waterfilling optimality on `[0, 1)`.

## Main declarations

* `BodeFanoProblem`, `achievableRate`, `bodeFanoIntegral`, `bodeFanoConstraint`,
  `bodeFanoENNRealIntegral`, `ae_lt_one_of_bodeFanoENNRealIntegral_lt_top`, `admissibleSet`,
  `IsFeasible`, `IsOptimal`: convex optimization formulation and log-barrier justification.
* `restrict_Ioi_inter_Icc_eq`, `bodeFanoIntegral_eq_Icc`: passband integral restriction.
* `waterfillingCoeff`, `optimalTransmission`, `pointwise_lagrangian_strict_max`,
  `pointwise_lagrangian_max`: waterfilling formula and pointwise Lagrangian maximization.

## Source correspondence

Read against `main_Nitish_TWC_preprint.tex` (`arXiv:2310.09723v1`):

* Section 3.1–3.2, Eq. `\label{problem1}` (`(18a)`–`(18c)`): `BodeFanoProblem`,
  `achievableRate`, `bodeFanoIntegral`, `bodeFanoConstraint`, `admissibleSet`, `IsFeasible`,
  `IsOptimal`.
* Section 3.3, Theorem `\label{thm: t and mu}` (`(21a)`): `waterfillingCoeff`,
  `optimalTransmission`, `pointwise_lagrangian_strict_max`, `pointwise_lagrangian_max`.
-/

public section
noncomputable section

namespace Papers.arxiv_2310_09723

open MeasureTheory Set

/-! ### Section 1: Achievable Rate Optimization Problem (`problem1`) -/

/-- Specification of the Bode-Fano constrained wideband achievable rate optimization problem:
passband `[fMin, fMax]`, ideal lossless SNR profile `snrIdeal`, `N_BF` Bode-Fano kernel weights
`xiBF`, and upper bounds `bBF`. -/
@[ext]
structure BodeFanoProblem (N_BF : ℕ) where
  /-- Lower passband frequency limit `f_min` (Hz). -/
  fMin : ℝ
  /-- Upper passband frequency limit `f_max` (Hz). -/
  fMax : ℝ
  /-- Ideal lossless SNR profile `SNR_ideal(f)`. -/
  snrIdeal : ℝ → ℝ
  /-- Bode-Fano kernel pre-log weights `ξ_{BF, i}(f)`. -/
  xiBF : Fin N_BF → ℝ → ℝ
  /-- Bode-Fano integral upper bounds `B_{BF, i}`. -/
  bBF : Fin N_BF → ℝ

namespace BodeFanoProblem

variable {N_BF : ℕ} (P : BodeFanoProblem N_BF)

/-- Achievable rate functional `∫ f ∈ [fMin, fMax], log₂(1 + snrIdeal f * T f)`. -/
def achievableRate (T : ℝ → ℝ) : ℝ :=
  ∫ f in Set.Icc P.fMin P.fMax, Real.logb 2 (1 + P.snrIdeal f * T f)

/-- Defining formula for `achievableRate`. -/
theorem achievableRate_def (T : ℝ → ℝ) :
    P.achievableRate T = ∫ f in Set.Icc P.fMin P.fMax, Real.logb 2 (1 + P.snrIdeal f * T f) :=
  (rfl)

/-- The zero transmission coefficient achieves zero rate. -/
@[simp]
theorem achievableRate_zero : P.achievableRate 0 = 0 := by
  simp [achievableRate_def]

/-- The `i`-th Bode-Fano integral `∫ f ∈ (0, ∞), ξ_{BF,i}(f) * log(1 / (1 - T f))`. -/
def bodeFanoIntegral (T : ℝ → ℝ) (i : Fin N_BF) : ℝ :=
  ∫ f in Set.Ioi (0 : ℝ), P.xiBF i f * Real.log (1 / (1 - T f))

/-- Defining formula for `bodeFanoIntegral`. -/
theorem bodeFanoIntegral_def (T : ℝ → ℝ) (i : Fin N_BF) :
    P.bodeFanoIntegral T i = ∫ f in Set.Ioi (0 : ℝ), P.xiBF i f * Real.log (1 / (1 - T f)) :=
  (rfl)

/-- The zero transmission coefficient has zero Bode-Fano integral. -/
@[simp]
theorem bodeFanoIntegral_zero (i : Fin N_BF) : P.bodeFanoIntegral 0 i = 0 := by
  simp [bodeFanoIntegral_def]

/-- The `i`-th Bode-Fano inequality constraint `bodeFanoIntegral P T i - bBF i ≤ 0`. -/
def bodeFanoConstraint (T : ℝ → ℝ) (i : Fin N_BF) : ℝ :=
  P.bodeFanoIntegral T i - P.bBF i

/-- Defining formula for `bodeFanoConstraint`. -/
theorem bodeFanoConstraint_def (T : ℝ → ℝ) (i : Fin N_BF) :
    P.bodeFanoConstraint T i = P.bodeFanoIntegral T i - P.bBF i :=
  (rfl)

/-- Value of `bodeFanoConstraint` at `T = 0`. -/
@[simp]
theorem bodeFanoConstraint_zero (i : Fin N_BF) : P.bodeFanoConstraint 0 i = -P.bBF i := by
  simp [bodeFanoConstraint_def]

/-- Extended nonnegative Bode-Fano Lebesgue integral assigning `⊤` wherever `T f ≥ 1` and
`xiBF i f ≠ 0`, avoiding Lean's totalized `Real.log (1 / 0) = 0`. -/
def bodeFanoENNRealIntegral (T : ℝ → ℝ) (i : Fin N_BF) : ENNReal :=
  ∫⁻ f in Set.Ioi (0 : ℝ),
    if T f < 1 then ENNReal.ofReal (P.xiBF i f * Real.log (1 / (1 - T f)))
    else if P.xiBF i f = 0 then 0 else ⊤

/-- Defining formula for `bodeFanoENNRealIntegral`. -/
theorem bodeFanoENNRealIntegral_def (T : ℝ → ℝ) (i : Fin N_BF) :
    P.bodeFanoENNRealIntegral T i =
      ∫⁻ f in Set.Ioi (0 : ℝ),
        if T f < 1 then ENNReal.ofReal (P.xiBF i f * Real.log (1 / (1 - T f)))
        else if P.xiBF i f = 0 then 0 else ⊤ :=
  (rfl)

/-- Finiteness of the extended Bode-Fano integral forces `T f < 1` a.e. where `0 < xiBF i f`. -/
theorem ae_lt_one_of_bodeFanoENNRealIntegral_lt_top {T : ℝ → ℝ} {i : Fin N_BF}
    (hT_meas : Measurable T) (hxi_meas : AEMeasurable (P.xiBF i) (volume.restrict (Set.Ioi 0)))
    (hfin : P.bodeFanoENNRealIntegral T i < ⊤) :
    ∀ᵐ f ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 < P.xiBF i f → T f < 1 := by
  let xi_m : ℝ → ℝ := hxi_meas.mk (P.xiBF i)
  have hxi_m_meas : Measurable xi_m := hxi_meas.measurable_mk
  have hxi_ae : P.xiBF i =ᵐ[volume.restrict (Set.Ioi 0)] xi_m := hxi_meas.ae_eq_mk
  let g : ℝ → ENNReal := fun f ↦
    if T f < 1 then ENNReal.ofReal (P.xiBF i f * Real.log (1 / (1 - T f)))
    else if P.xiBF i f = 0 then 0 else ⊤
  let g_m : ℝ → ENNReal := fun f ↦
    if T f < 1 then ENNReal.ofReal (xi_m f * Real.log (1 / (1 - T f)))
    else if xi_m f = 0 then 0 else ⊤
  have hg_m_meas : Measurable g_m := by
    have h1 : Measurable (fun f ↦ ENNReal.ofReal (xi_m f * Real.log (1 / (1 - T f)))) :=
      ENNReal.measurable_ofReal.comp
        (hxi_m_meas.mul
          (Real.measurable_log.comp (measurable_const.div (measurable_const.sub hT_meas))))
    have h2 : Measurable (fun f ↦ if xi_m f = 0 then (0 : ENNReal) else ⊤) :=
      Measurable.ite (hxi_m_meas (measurableSet_singleton 0)) measurable_const measurable_const
    exact Measurable.ite (hT_meas measurableSet_Iio) h1 h2
  have hg_ae : g =ᵐ[volume.restrict (Set.Ioi 0)] g_m := by
    filter_upwards [hxi_ae] with f hf
    simp [g, g_m, hf]
  have hg_meas : AEMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hg_m_meas.aemeasurable.congr hg_ae.symm
  have hlt := MeasureTheory.ae_lt_top' hg_meas
    (by simpa [bodeFanoENNRealIntegral_def, g] using hfin.ne)
  filter_upwards [hlt] with f hf hxi_pos
  by_contra hnot
  have hge : g f = ⊤ := by simp [g, hnot, hxi_pos.ne']
  rw [hge] at hf
  exact lt_irrefl ⊤ hf

/-- Admissible set of measurable transmission profiles `0 ≤ T < 1` supported on `[fMin, fMax]`
with integrable Bode-Fano log-barriers. -/
def admissibleSet : Set (ℝ → ℝ) :=
  {T | Measurable T ∧ (∀ f, 0 ≤ T f) ∧ (∀ f, T f < 1) ∧
    (∀ f, f ∉ Set.Icc P.fMin P.fMax → T f = 0) ∧
    (∀ i, IntegrableOn (fun f ↦ P.xiBF i f * Real.log (1 / (1 - T f))) (Set.Ioi 0))}

/-- Defining set-comprehension for `admissibleSet`. -/
theorem admissibleSet_def :
    P.admissibleSet =
      {T | Measurable T ∧ (∀ f, 0 ≤ T f) ∧ (∀ f, T f < 1) ∧
        (∀ f, f ∉ Set.Icc P.fMin P.fMax → T f = 0) ∧
        (∀ i, IntegrableOn (fun f ↦ P.xiBF i f * Real.log (1 / (1 - T f))) (Set.Ioi 0))} :=
  (rfl)

/-- Membership characterization of `admissibleSet`. -/
@[simp]
theorem mem_admissibleSet_iff {T : ℝ → ℝ} :
    T ∈ P.admissibleSet ↔
      Measurable T ∧ (∀ f, 0 ≤ T f) ∧ (∀ f, T f < 1) ∧
        (∀ f, f ∉ Set.Icc P.fMin P.fMax → T f = 0) ∧
        (∀ i, IntegrableOn (fun f ↦ P.xiBF i f * Real.log (1 / (1 - T f))) (Set.Ioi 0)) :=
  (Iff.rfl)

/-- The identically zero transmission coefficient is admissible. -/
theorem zero_mem_admissibleSet : (0 : ℝ → ℝ) ∈ P.admissibleSet := by
  refine ⟨measurable_const, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, fun _ _ ↦ rfl, fun i ↦ ?_⟩
  simp

/-- Feasibility of `T` for the Bode-Fano constrained problem via `TauCeti.ineqFeasibleSet`. -/
def IsFeasible (T : ℝ → ℝ) : Prop :=
  T ∈ TauCeti.ineqFeasibleSet P.admissibleSet (fun i T ↦ P.bodeFanoConstraint T i)

/-- Defining condition for `IsFeasible`. -/
theorem isFeasible_def (T : ℝ → ℝ) :
    P.IsFeasible T ↔
      T ∈ TauCeti.ineqFeasibleSet P.admissibleSet (fun i T ↦ P.bodeFanoConstraint T i) :=
  (Iff.rfl)

/-- Expanded characterization of `IsFeasible`. -/
@[simp]
theorem isFeasible_iff {T : ℝ → ℝ} :
    P.IsFeasible T ↔ T ∈ P.admissibleSet ∧ ∀ i, P.bodeFanoConstraint T i ≤ 0 := by
  simp only [isFeasible_def, TauCeti.mem_ineqFeasibleSet_iff]

/-- The zero transmission coefficient is feasible whenever `0 ≤ bBF i` for all `i`. -/
theorem zero_isFeasible (hb : ∀ i, 0 ≤ P.bBF i) : P.IsFeasible 0 :=
  (P.isFeasible_iff).mpr ⟨P.zero_mem_admissibleSet, fun i ↦ by simpa using hb i⟩

/-- Optimality of `TStar` for maximizing `achievableRate` over `IsFeasible` functions. -/
def IsOptimal (TStar : ℝ → ℝ) : Prop :=
  P.IsFeasible TStar ∧ ∀ T, P.IsFeasible T → P.achievableRate T ≤ P.achievableRate TStar

/-- Defining condition for `IsOptimal`. -/
theorem isOptimal_def (TStar : ℝ → ℝ) :
    P.IsOptimal TStar ↔
      P.IsFeasible TStar ∧ ∀ T, P.IsFeasible T → P.achievableRate T ≤ P.achievableRate TStar :=
  (Iff.rfl)

/-- Equivalence between `IsOptimal` and `IsMinOn` for `-achievableRate`. -/
theorem isOptimal_iff_isMinOn {TStar : ℝ → ℝ} :
    P.IsOptimal TStar ↔
      P.IsFeasible TStar ∧
        IsMinOn (fun T ↦ -P.achievableRate T)
          (TauCeti.ineqFeasibleSet P.admissibleSet (fun i T ↦ P.bodeFanoConstraint T i))
          TStar := by
  simp only [isOptimal_def, isMinOn_iff, TauCeti.mem_ineqFeasibleSet_iff, isFeasible_iff,
    neg_le_neg_iff]

/-- When `0 ≤ P.fMin`, restricting `volume` to `(0, ∞) ∩ [fMin, fMax]` agrees with restricting to
`[fMin, fMax]` since `{fMin}` has Lebesgue measure zero. -/
theorem restrict_Ioi_inter_Icc_eq (hfMin : 0 ≤ P.fMin) :
    volume.restrict (Set.Ioi (0 : ℝ) ∩ Set.Icc P.fMin P.fMax) =
      volume.restrict (Set.Icc P.fMin P.fMax) := by
  refine Measure.restrict_congr_set ?_
  have h_ae : (Set.Ioc P.fMin P.fMax : Set ℝ) =ᵐ[volume] Set.Icc P.fMin P.fMax :=
    MeasureTheory.Ioc_ae_eq_Icc
  filter_upwards [h_ae] with f hf
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hf_ioc : f ∈ Set.Ioc P.fMin P.fMax := hf.mpr h
  exact hfMin.trans_lt hf_ioc.1

/-- For an admissible profile supported on `[fMin, fMax]` with `0 ≤ fMin`, the Bode-Fano
integral over `(0, ∞)` equals the integral over the passband `[fMin, fMax]`. -/
theorem bodeFanoIntegral_eq_Icc (hfMin : 0 ≤ P.fMin) {T : ℝ → ℝ} (hT : T ∈ P.admissibleSet)
    (i : Fin N_BF) :
    P.bodeFanoIntegral T i =
      ∫ f in Set.Icc P.fMin P.fMax, P.xiBF i f * Real.log (1 / (1 - T f)) := by
  rw [bodeFanoIntegral_def]
  have hsupp : ∀ f ∉ Set.Icc P.fMin P.fMax, P.xiBF i f * Real.log (1 / (1 - T f)) = 0 := by
    intro f hf
    rw [hT.2.2.2.1 f hf]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  rw [Measure.restrict_restrict measurableSet_Icc, inter_comm]
  rw [P.restrict_Ioi_inter_Icc_eq hfMin]

end BodeFanoProblem

/-! ### Section 2: Pointwise Waterfilling Calculus (`eqn: thm1`) -/

/-- Pointwise frequency-domain waterfilling transmission coefficient `[ (1 - ln 2 * M / S) /
(1 + ln 2 * M) ]^+`, guarded to `0` when `S ≤ 0`. -/
def waterfillingCoeff (S M : ℝ) : ℝ :=
  if S ≤ 0 then 0 else max 0 ((1 - Real.log 2 * M / S) / (1 + Real.log 2 * M))

/-- Defining formula for `waterfillingCoeff`. -/
theorem waterfillingCoeff_def (S M : ℝ) :
    waterfillingCoeff S M =
      if S ≤ 0 then 0 else max 0 ((1 - Real.log 2 * M / S) / (1 + Real.log 2 * M)) :=
  (rfl)

/-- Simplification of `waterfillingCoeff` when `S ≤ 0`. -/
@[simp]
theorem waterfillingCoeff_of_nonpos {S M : ℝ} (hS : S ≤ 0) : waterfillingCoeff S M = 0 := by
  simp [waterfillingCoeff_def, hS]

/-- Formula for `waterfillingCoeff` when `0 < S`. -/
theorem waterfillingCoeff_of_pos {S M : ℝ} (hS : 0 < S) :
    waterfillingCoeff S M = max 0 ((1 - Real.log 2 * M / S) / (1 + Real.log 2 * M)) := by
  simp [waterfillingCoeff_def, not_le.mpr hS]

/-- `waterfillingCoeff` is always nonnegative. -/
theorem waterfillingCoeff_nonneg (S M : ℝ) : 0 ≤ waterfillingCoeff S M := by
  by_cases hS : S ≤ 0
  · simp [hS]
  · simp [waterfillingCoeff_def, hS]

/-- `waterfillingCoeff` is at most `1` whenever `0 ≤ M`. -/
theorem waterfillingCoeff_le_one {S M : ℝ} (hM : 0 ≤ M) : waterfillingCoeff S M ≤ 1 := by
  by_cases hS : S ≤ 0
  · simp [hS]
  · have hSpos : 0 < S := lt_of_not_ge hS
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden : 0 < 1 + Real.log 2 * M := by positivity
    rw [waterfillingCoeff_of_pos hSpos, max_le_iff]
    refine ⟨zero_le_one, (div_le_one hden).mpr ?_⟩
    have hnum : 0 ≤ Real.log 2 * M / S := by positivity
    linarith [mul_nonneg hlog2.le hM]

/-- `waterfillingCoeff` is strictly less than `1` whenever `0 < M`. -/
theorem waterfillingCoeff_lt_one {S M : ℝ} (hM : 0 < M) : waterfillingCoeff S M < 1 := by
  by_cases hS : S ≤ 0
  · simp [hS]
  · have hSpos : 0 < S := lt_of_not_ge hS
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden : 0 < 1 + Real.log 2 * M := by positivity
    rw [waterfillingCoeff_of_pos hSpos, max_lt_iff]
    refine ⟨zero_lt_one, (div_lt_one hden).mpr ?_⟩
    have hpos1 : 0 < Real.log 2 * M / S := by positivity
    have hpos2 : 0 < Real.log 2 * M := by positivity
    linarith

/-- Characterization of when `waterfillingCoeff S M = 0` for `0 ≤ M`. -/
theorem waterfillingCoeff_eq_zero_iff {S M : ℝ} (hM : 0 ≤ M) :
    waterfillingCoeff S M = 0 ↔ S ≤ Real.log 2 * M := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hS : S ≤ 0
  · simp [hS, hS.trans (mul_nonneg hlog2.le hM)]
  · have hSpos : 0 < S := lt_of_not_ge hS
    have hden : 0 < 1 + Real.log 2 * M := by positivity
    rw [waterfillingCoeff_of_pos hSpos, max_eq_left_iff, div_le_iff₀ hden, zero_mul, sub_nonpos]
    exact one_le_div hSpos

/-- `waterfillingCoeff` is monotone in `S` for `0 ≤ M`. -/
theorem waterfillingCoeff_mono_snr {S₁ S₂ M : ℝ} (hM : 0 ≤ M) (hS : S₁ ≤ S₂) :
    waterfillingCoeff S₁ M ≤ waterfillingCoeff S₂ M := by
  by_cases hS₁ : S₁ ≤ 0
  · rw [waterfillingCoeff_of_nonpos hS₁]
    exact waterfillingCoeff_nonneg S₂ M
  · have h1 : 0 < S₁ := lt_of_not_ge hS₁
    have h2 : 0 < S₂ := h1.trans_le hS
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden : 0 < 1 + Real.log 2 * M := by positivity
    rw [waterfillingCoeff_of_pos h1, waterfillingCoeff_of_pos h2]
    refine max_le_max_left 0 (div_le_div_of_nonneg_right ?_ hden.le)
    have hdiv : Real.log 2 * M / S₂ ≤ Real.log 2 * M / S₁ :=
      div_le_div_of_nonneg_left (mul_nonneg hlog2.le hM) h1 hS
    linarith

/-- `waterfillingCoeff` is antitone in the penalty `M` on `[0, ∞)`. -/
theorem waterfillingCoeff_antitone_penalty {S M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    waterfillingCoeff S M₂ ≤ waterfillingCoeff S M₁ := by
  by_cases hS : S ≤ 0
  · simp [hS]
  · have hSpos : 0 < S := lt_of_not_ge hS
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hM₂ : 0 ≤ M₂ := hM₁.trans hM
    have hd1 : 0 < 1 + Real.log 2 * M₁ := by positivity
    have hd2 : 0 < 1 + Real.log 2 * M₂ := by positivity
    rw [waterfillingCoeff_of_pos hSpos, waterfillingCoeff_of_pos hSpos]
    refine max_le (le_max_left _ _) ?_
    by_cases hnum : (1 - Real.log 2 * M₂ / S) ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hnum hd2.le).trans (le_max_left _ _)
    · push Not at hnum
      refine le_trans ?_ (le_max_right _ _)
      have hnum_le : 1 - Real.log 2 * M₂ / S ≤ 1 - Real.log 2 * M₁ / S := by
        have hdiv : Real.log 2 * M₁ / S ≤ Real.log 2 * M₂ / S :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hlog2.le) hSpos.le
        linarith
      have hden_le : 1 + Real.log 2 * M₁ ≤ 1 + Real.log 2 * M₂ := by
        linarith [mul_le_mul_of_nonneg_left hM hlog2.le]
      exact (div_le_div_of_nonneg_right hnum_le hd2.le).trans
        (div_le_div_of_nonneg_left (hnum.le.trans hnum_le) hd1 hden_le)

/-- Optimal transmission profile induced by Lagrange multipliers `μ : Fin N_BF → ℝ`. -/
def BodeFanoProblem.optimalTransmission {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (μ : Fin N_BF → ℝ) (f : ℝ) : ℝ :=
  if f ∈ Set.Icc P.fMin P.fMax then
    waterfillingCoeff (P.snrIdeal f) (∑ i, μ i * P.xiBF i f)
  else 0

/-- Defining formula for `optimalTransmission`. -/
theorem BodeFanoProblem.optimalTransmission_def {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (μ : Fin N_BF → ℝ) (f : ℝ) :
    P.optimalTransmission μ f =
      if f ∈ Set.Icc P.fMin P.fMax then
        waterfillingCoeff (P.snrIdeal f) (∑ i, μ i * P.xiBF i f)
      else 0 :=
  (rfl)

/-- In-band evaluation of `optimalTransmission`. -/
@[simp]
theorem BodeFanoProblem.optimalTransmission_of_mem {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    {μ : Fin N_BF → ℝ} {f : ℝ} (hf : f ∈ Set.Icc P.fMin P.fMax) :
    P.optimalTransmission μ f = waterfillingCoeff (P.snrIdeal f) (∑ i, μ i * P.xiBF i f) := by
  simp [optimalTransmission_def, hf]

/-- Out-of-band evaluation of `optimalTransmission`. -/
@[simp]
theorem BodeFanoProblem.optimalTransmission_of_notMem {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    {μ : Fin N_BF → ℝ} {f : ℝ} (hf : f ∉ Set.Icc P.fMin P.fMax) :
    P.optimalTransmission μ f = 0 := by
  simp [optimalTransmission_def, hf]

/-- `optimalTransmission` is nonnegative everywhere. -/
theorem BodeFanoProblem.optimalTransmission_nonneg {N_BF : ℕ} (P : BodeFanoProblem N_BF)
    (μ : Fin N_BF → ℝ) (f : ℝ) : 0 ≤ P.optimalTransmission μ f := by
  by_cases hf : f ∈ Set.Icc P.fMin P.fMax
  · simp [hf, waterfillingCoeff_nonneg]
  · simp [hf]

/-- Pointwise Lagrangian objective at `(S, M)` is strictly maximized on `[0, 1)` at
`waterfillingCoeff S M` whenever `0 ≤ S` and `0 < M`. -/
theorem pointwise_lagrangian_strict_max {S M t : ℝ} (hS : 0 ≤ S) (hM : 0 < M)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (hne : t ≠ waterfillingCoeff S M) :
    Real.logb 2 (1 + S * t) - M * Real.log (1 / (1 - t)) <
      Real.logb 2 (1 + S * waterfillingCoeff S M) -
        M * Real.log (1 / (1 - waterfillingCoeff S M)) := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t < 1 := ht.2
  by_cases hS0 : S ≤ 0
  · have hSe : S = 0 := le_antisymm hS0 hS
    subst hSe
    rw [waterfillingCoeff_of_nonpos le_rfl] at hne ⊢
    have hgt : 0 < t := lt_of_le_of_ne ht0 hne.symm
    have hlog_pos : 0 < Real.log (1 / (1 - t)) :=
      Real.log_pos (one_lt_one_div (by linarith) (by linarith))
    simp only [zero_mul, add_zero, Real.logb_one, sub_zero, div_one, Real.log_one, mul_zero,
      zero_sub, neg_lt_zero]
    exact mul_pos hM hlog_pos
  · have hSpos : 0 < S := lt_of_not_ge hS0
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let t0 : ℝ := (1 - Real.log 2 * M / S) / (1 + Real.log 2 * M)
    let ts : ℝ := waterfillingCoeff S M
    have hts_def : ts = max 0 t0 := waterfillingCoeff_of_pos hSpos
    have hts0 : 0 ≤ ts := waterfillingCoeff_nonneg S M
    have hts1 : ts < 1 := waterfillingCoeff_lt_one hM
    let φ : ℝ → ℝ := fun u ↦ Real.logb 2 (1 + S * u) + M * Real.log (1 - u)
    have hφ_eq : ∀ u ∈ Set.Ico (0 : ℝ) 1,
        Real.logb 2 (1 + S * u) - M * Real.log (1 / (1 - u)) = φ u := by
      intro u _
      simp only [φ, one_div, Real.log_inv, mul_neg, sub_neg_eq_add]
    rw [hφ_eq t ht, hφ_eq ts ⟨hts0, hts1⟩]
    have hderiv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt φ (S / ((1 + S * u) * Real.log 2) - M / (1 - u)) u := by
      intro u hu
      have h1 : 0 < 1 + S * u := by nlinarith [hu.1]
      have h2 : 0 < 1 - u := by linarith [hu.2]
      have hd1 : HasDerivAt (fun x ↦ Real.log (1 + S * x) / Real.log 2)
          ((S / (1 + S * u)) / Real.log 2) u := by
        have hlin : HasDerivAt (fun x ↦ 1 + S * x) S u := by
          simpa using ((hasDerivAt_id u).const_mul S).const_add (1 : ℝ)
        exact ((hlin.log h1.ne').div_const (Real.log 2)).congr_deriv (by simp [div_eq_mul_inv])
      have hd2 : HasDerivAt (fun x ↦ M * Real.log (1 - x)) (-(M / (1 - u))) u := by
        have hsub : HasDerivAt (fun x ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
        refine ((hsub.log h2.ne').const_mul M).congr_deriv ?_
        ring
      have heq : φ = fun x ↦ Real.log (1 + S * x) / Real.log 2 + M * Real.log (1 - x) := by
        ext x; simp [φ, Real.logb]
      rw [heq]
      refine (hd1.add hd2).congr_deriv ?_
      field_simp [h1.ne', h2.ne', hlog2.ne']
      ring
    have hderiv_sign : ∀ u ∈ Set.Ico (0 : ℝ) 1,
        S / ((1 + S * u) * Real.log 2) - M / (1 - u) =
          (S * (1 + Real.log 2 * M) * (t0 - u)) / ((1 + S * u) * Real.log 2 * (1 - u)) := by
      intro u hu
      have h1 : (1 + S * u) ≠ 0 := by nlinarith [hu.1]
      have h2 : (1 - u) ≠ 0 := by linarith [hu.2]
      have h3 : (1 + Real.log 2 * M) ≠ 0 := by positivity
      dsimp only [t0]
      field_simp [h1, h2, h3, hlog2.ne', hSpos.ne']
      ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · change t < ts at hlt
      have hts_eq : ts = t0 := by
        rw [hts_def, max_eq_right_iff]
        by_contra! hneg
        rw [hts_def, max_eq_left hneg.le] at hlt
        linarith
      have hcont : ContinuousOn φ (Set.Icc t ts) := fun u hu ↦
        (hderiv u ⟨ht0.trans hu.1, hu.2.trans_lt hts1⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo t ts,
          HasDerivAt φ (S / ((1 + S * u) * Real.log 2) - M / (1 - u)) u :=
        fun u hu ↦ hderiv u ⟨ht0.trans hu.1.le, hu.2.trans hts1⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hlt hcont hdiff
      have hc_sign := hderiv_sign c ⟨ht0.trans hc.1.le, hc.2.trans hts1⟩
      have hnum_pos : 0 < S * (1 + Real.log 2 * M) * (t0 - c) := by
        have ht0c : 0 < t0 - c := by linarith [hc.2]
        positivity
      have hden_pos : 0 < (1 + S * c) * Real.log 2 * (1 - c) := by
        have hc0 : 0 ≤ c := ht0.trans hc.1.le
        have hc1 : 0 < 1 - c := by linarith [hc.2, hts1]
        positivity
      have hpos_slope : 0 < (φ ts - φ t) / (ts - t) := by
        rw [← hslope, hc_sign]
        exact div_pos hnum_pos hden_pos
      have hdiff_pos : 0 < ts - t := sub_pos.mpr hlt
      nlinarith [mul_pos hpos_slope hdiff_pos, mul_div_cancel₀ (φ ts - φ t) hdiff_pos.ne']
    · change ts < t at hgt
      have hcont : ContinuousOn φ (Set.Icc ts t) := fun u hu ↦
        (hderiv u ⟨hts0.trans hu.1, hu.2.trans_lt ht1⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo ts t,
          HasDerivAt φ (S / ((1 + S * u) * Real.log 2) - M / (1 - u)) u :=
        fun u hu ↦ hderiv u ⟨hts0.trans hu.1.le, hu.2.trans ht1⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hgt hcont hdiff
      have hc_sign := hderiv_sign c ⟨hts0.trans hc.1.le, hc.2.trans ht1⟩
      have ht0_le : t0 ≤ ts := by rw [hts_def]; exact le_max_right _ _
      have hnum_neg : S * (1 + Real.log 2 * M) * (t0 - c) < 0 := by
        have hct0 : t0 - c < 0 := by linarith [hc.1, ht0_le]
        exact mul_neg_of_pos_of_neg (by positivity) hct0
      have hden_pos : 0 < (1 + S * c) * Real.log 2 * (1 - c) := by
        have hc0 : 0 ≤ c := hts0.trans hc.1.le
        have hc1 : 0 < 1 - c := by linarith [hc.2, ht1]
        positivity
      have hneg_slope : (φ t - φ ts) / (t - ts) < 0 := by
        rw [← hslope, hc_sign]
        exact div_neg_of_neg_of_pos hnum_neg hden_pos
      have hdiff_pos : 0 < t - ts := sub_pos.mpr hgt
      have hmul : ((φ t - φ ts) / (t - ts)) * (t - ts) < 0 :=
        mul_neg_of_neg_of_pos hneg_slope hdiff_pos
      rw [div_mul_cancel₀ _ hdiff_pos.ne'] at hmul
      linarith

/-- Non-strict pointwise Lagrangian maximization on `[0, 1)` at `waterfillingCoeff S M`. -/
theorem pointwise_lagrangian_max {S M t : ℝ} (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hMS : 0 < M ∨ S ≤ 0) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    Real.logb 2 (1 + S * t) - M * Real.log (1 / (1 - t)) ≤
      Real.logb 2 (1 + S * waterfillingCoeff S M) -
        M * Real.log (1 / (1 - waterfillingCoeff S M)) := by
  by_cases hne : t = waterfillingCoeff S M
  · rw [hne]
  · rcases hMS with hMpos | hS0
    · exact (pointwise_lagrangian_strict_max hS hMpos ht hne).le
    · have hSe : S = 0 := le_antisymm hS0 hS
      subst hSe
      rw [waterfillingCoeff_of_nonpos le_rfl]
      have hlog_nn : 0 ≤ Real.log (1 / (1 - t)) :=
        Real.log_nonneg (one_le_one_div (by linarith [ht.2]) (by linarith [ht.1, ht.2]))
      simp only [zero_mul, add_zero, Real.logb_one, zero_sub, div_one, Real.log_one, mul_zero,
        sub_zero]
      linarith [mul_nonneg hM hlog_nn]

end Papers.arxiv_2310_09723
