module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Shuang Chen, Lianyong Qian,
   "Bell-INGARCH Model", arXiv:2311.11352, https://arxiv.org/abs/2311.11352. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Bell.Basic
public import Mathlib.Probability.CondVar
public import TauCeti.Probability.Process.PathLaw.Filtration

import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Filtered Conditional Bell Specification and Bell-INGARCH$(p, q)$ Definitions

Formalizes the filtered conditional Bell distribution specification and the general,
parameter-linear, nonlinear, and mean-linear Bell-INGARCH$(p, q)$ model predicates of Section 3 of
Ying Wang, Shuang Chen, and Lianyong Qian, *Bell-INGARCH Model* (`arXiv:2311.11352v1`), deriving
the conditional expectation and conditional variance formulas directly from the filtered
conditional Bell law.

## Main declarations

- **Conditional mean and conditional variance maps**:
  `condMeanBell`, `condMeanBell_def`, `condMeanBell_apply`, `condMeanBell_nonneg`,
  `condVarBell`, `condVarBell_def`, `condVarBell_apply`, `condVarBell_nonneg`,
  `strictMono_mul_exp_nnreal`.
- **Filtered conditional Bell model and derived conditional moments**:
  `IsCondBell`, `isCondBell_iff`, `IsCondBell.measurable_X`, `IsCondBell.measurable_lam`,
  `IsCondBell.stronglyMeasurable_condMeanBell`, `IsCondBell.stronglyMeasurable_condVarBell`,
  `IsCondBell.condExp_comp_eq_integral_bellMeasure_of_integrable`,
  `IsCondBell.condExp_comp_eq_integral_bellMeasure`, `IsCondBell.integrable_natCast_iff`,
  `IsCondBell.condExp_natCast_eq`, `IsCondBell.condExp_sq_natCast_eq`,
  `IsCondBell.condVar_natCast_eq`.
- **Bell-INGARCH$(p, q)$ model predicates**:
  `IsGeneralBellIngarch`, `IsLinearBellIngarch`, `isLinearBellIngarch_zero_right`,
  `isLinearBellIngarch_zero_left`, `IsCondBellNat`, `IsOneSidedGeneralBellIngarch11`,
  `IsOneSidedLinearBellIngarch11`, `IsNonlinearBellIngarch`, `isNonlinearBellIngarch_zero_iff`,
  `IsMeanLinearBellIngarch`.

## Source correspondence

Corresponds to Section 3 (`main.tex`, lines 122–147):
- `\label{e3.1}` and `q = 0` / `p = 0` specializations (`main.tex`, lines 124–129): `IsCondBell`,
  `IsCondBellNat`, `IsGeneralBellIngarch`, `IsOneSidedGeneralBellIngarch11`,
  `isLinearBellIngarch_zero_right`, `isLinearBellIngarch_zero_left`.
- Conditional expectation and conditional variance display (`main.tex`, lines 130–132):
  `condMeanBell`, `condVarBell`, `IsCondBell.integrable_natCast_iff`,
  `IsCondBell.condExp_natCast_eq`, `IsCondBell.condVar_natCast_eq`.
- `\label{e3.2}` (`main.tex`, lines 135–138): `IsLinearBellIngarch`,
  `IsLinearBellIngarch.lam_ae_eq_one_one`, `IsOneSidedLinearBellIngarch11`.
- `\label{e3.3}` and `γ = 0` reduction (`main.tex`, lines 140–144): `IsNonlinearBellIngarch`,
  `isNonlinearBellIngarch_zero_iff` (defined one-sided on `ℕ` for `{X_t, t ≥ 1}` with initial
  value `lam 0`, matching `main.tex`, lines 124 and 140–144).
- Mean-linear conditional expectation recursion used in Section 3 moment derivations
  (`main.tex`, lines 147 and 174): `IsMeanLinearBellIngarch`.

## Formalization notes

In Section 3 (`main.tex`, line 137 vs. line 174), equation `(3.2)` specifies a linear recursion on
the Bell parameter $\lambda_t$, whereas the moment and autocovariance formulas in Section 3 invoke
a linear recursion on the conditional mean $Z_t = \lambda_t e^{\lambda_t}$; both specifications are
defined separately as `IsLinearBellIngarch` and `IsMeanLinearBellIngarch` (see `README.md`,
`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_11352

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Conditional mean and conditional variance formulas -/

/-- Conditional mean process `Z_t(ω) = lam_t(ω) * exp (lam_t(ω))` associated with a nonnegative
Bell parameter process `lam : ℤ → Ω → ℝ≥0`. -/
def condMeanBell {Ω : Type*} (lam : ℤ → Ω → ℝ≥0) (t : ℤ) (ω : Ω) : ℝ :=
  (lam t ω : ℝ) * Real.exp (lam t ω : ℝ)

/-- Defining equation for `condMeanBell`. -/
theorem condMeanBell_def {Ω : Type*} (lam : ℤ → Ω → ℝ≥0) (t : ℤ) :
    condMeanBell lam t = fun ω ↦ (lam t ω : ℝ) * Real.exp (lam t ω : ℝ) := by rfl

@[simp, grind =]
theorem condMeanBell_apply {Ω : Type*} (lam : ℤ → Ω → ℝ≥0) (t : ℤ) (ω : Ω) :
    condMeanBell lam t ω = (lam t ω : ℝ) * Real.exp (lam t ω : ℝ) := by rfl

/-- `condMeanBell lam t ω` is everywhere nonnegative. -/
theorem condMeanBell_nonneg {Ω : Type*} (lam : ℤ → Ω → ℝ≥0) (t : ℤ) (ω : Ω) :
    0 ≤ condMeanBell lam t ω := by
  rw [condMeanBell_apply]; positivity

/-- Conditional variance process `lam_t(ω) * (1 + lam_t(ω)) * exp (lam_t(ω))` associated with a
nonnegative Bell parameter process `lam : ℤ → Ω → ℝ≥0`. -/
def condVarBell {Ω : Type*} (lam : ℤ → Ω → ℝ≥0) (t : ℤ) (ω : Ω) : ℝ :=
  (lam t ω : ℝ) * (1 + (lam t ω : ℝ)) * Real.exp (lam t ω : ℝ)

/-- Defining equation for `condVarBell`. -/
theorem condVarBell_def {Ω : Type*} (lam : ℤ → Ω → ℝ≥0) (t : ℤ) :
    condVarBell lam t =
      fun ω ↦ (lam t ω : ℝ) * (1 + (lam t ω : ℝ)) * Real.exp (lam t ω : ℝ) := by rfl

@[simp, grind =]
theorem condVarBell_apply {Ω : Type*} (lam : ℤ → Ω → ℝ≥0) (t : ℤ) (ω : Ω) :
    condVarBell lam t ω =
      (lam t ω : ℝ) * (1 + (lam t ω : ℝ)) * Real.exp (lam t ω : ℝ) := by rfl

/-- `condVarBell lam t ω` is everywhere nonnegative. -/
theorem condVarBell_nonneg {Ω : Type*} (lam : ℤ → Ω → ℝ≥0) (t : ℤ) (ω : Ω) :
    0 ≤ condVarBell lam t ω := by
  rw [condVarBell_apply]; positivity

/-- The Bell mean map `θ ↦ θ * exp θ` is strictly increasing on `ℝ≥0`. -/
theorem strictMono_mul_exp_nnreal :
    StrictMono (fun θ : ℝ≥0 ↦ (θ : ℝ) * Real.exp (θ : ℝ)) := fun a b hab ↦ by
  have hab' : (a : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.mpr hab
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_lt_exp.mpr hab').le a.coe_nonneg)
    (mul_lt_mul_of_pos_right hab' (Real.exp_pos _))

private lemma measureReal_le_one_of_prob {α : Type*} {mα : MeasurableSpace α}
    (ν : Measure[mα] α) [IsProbabilityMeasure ν] (s : Set α) : ν.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

/-! ### 2. Filtered conditional Bell specification and derived conditional moments -/

section CondBell

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Measure-theoretic conditional Bell specification `X_t | ℱ_{t-1} ~ Bell(lam_t)` on a filtered
measurable space `(Ω, mΩ, ℱ)` under a measure `μ`:
- `X` is adapted to `ℱ`,
- `lam` is predictable (`ℱ (t - 1)`-measurable) and `μ`-almost everywhere strictly positive,
- for every `t : ℤ` and `k : ℕ`, the conditional probability of `{X_t = k}` given `ℱ (t - 1)`
  equals `(bellMeasure (lam t ·)).real {k}` almost everywhere. -/
structure IsCondBell (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → ℕ) (lam : ℤ → Ω → ℝ≥0)
    (μ : Measure[mΩ] Ω) : Prop where
  /-- Each count `X t` is measurable with respect to `ℱ t`. -/
  adapted : ∀ t : ℤ, Measurable[ℱ t] (X t)
  /-- Each parameter `lam t` is measurable with respect to `ℱ (t - 1)`. -/
  lam_predictable : ∀ t : ℤ, Measurable[ℱ (t - 1)] (lam t)
  /-- Each parameter `lam t` is `μ`-almost everywhere strictly positive. -/
  lam_pos : ∀ t : ℤ, ∀ᵐ ω ∂μ, 0 < lam t ω
  /-- Conditional singleton law of `X t` given `ℱ (t - 1)`. -/
  condLaw_singleton : ∀ (t : ℤ) (k : ℕ),
    μ[Set.indicator {ω | X t ω = k} (fun _ ↦ (1 : ℝ)) | ℱ (t - 1)] =ᵐ[μ]
      fun ω ↦ (bellMeasure (lam t ω)).real {k}

section CondBellProps

variable {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → ℕ} {lam : ℤ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}

@[grind =]
theorem isCondBell_iff :
    IsCondBell ℱ X lam μ ↔ (∀ t : ℤ, Measurable[ℱ t] (X t)) ∧
      (∀ t : ℤ, Measurable[ℱ (t - 1)] (lam t)) ∧ (∀ t : ℤ, ∀ᵐ ω ∂μ, 0 < lam t ω) ∧
      (∀ (t : ℤ) (k : ℕ), μ[Set.indicator {ω | X t ω = k} (fun _ ↦ (1 : ℝ)) | ℱ (t - 1)] =ᵐ[μ]
        fun ω ↦ (bellMeasure (lam t ω)).real {k}) :=
  ⟨fun h ↦ ⟨h.adapted, h.lam_predictable, h.lam_pos, h.condLaw_singleton⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Ambient measurability of `X t` from `IsCondBell`. -/
theorem IsCondBell.measurable_X (h : IsCondBell ℱ X lam μ) (t : ℤ) : Measurable[mΩ] (X t) :=
  (h.adapted t).mono (ℱ.le t) le_rfl

/-- Ambient measurability of `lam t` from `IsCondBell`. -/
theorem IsCondBell.measurable_lam (h : IsCondBell ℱ X lam μ) (t : ℤ) : Measurable[mΩ] (lam t) :=
  (h.lam_predictable t).mono (ℱ.le (t - 1)) le_rfl

/-- `condMeanBell lam t` is strongly measurable with respect to `ℱ (t - 1)`. -/
theorem IsCondBell.stronglyMeasurable_condMeanBell (h : IsCondBell ℱ X lam μ) (t : ℤ) :
    StronglyMeasurable[ℱ (t - 1)] (condMeanBell lam t) := by
  rw [condMeanBell_def]
  have hcoe : Measurable[ℱ (t - 1)] (fun ω ↦ (lam t ω : ℝ)) :=
    measurable_coe_nnreal_real.comp (h.lam_predictable t)
  exact (hcoe.mul (Real.measurable_exp.comp hcoe)).stronglyMeasurable

/-- `condVarBell lam t` is strongly measurable with respect to `ℱ (t - 1)`. -/
theorem IsCondBell.stronglyMeasurable_condVarBell (h : IsCondBell ℱ X lam μ) (t : ℤ) :
    StronglyMeasurable[ℱ (t - 1)] (condVarBell lam t) := by
  rw [condVarBell_def]
  have hcoe : Measurable[ℱ (t - 1)] (fun ω ↦ (lam t ω : ℝ)) :=
    measurable_coe_nnreal_real.comp (h.lam_predictable t)
  exact ((hcoe.mul (measurable_const.add hcoe)).mul
    (Real.measurable_exp.comp hcoe)).stronglyMeasurable

private def condBellStepKernel (h : IsCondBell ℱ X lam μ) (t : ℤ) : @Kernel Ω ℕ (ℱ (t - 1)) _ :=
  @Kernel.mk Ω ℕ (ℱ (t - 1)) _ (fun ω ↦ bellMeasure (lam t ω))
    (measurable_bellMeasure.comp (h.lam_predictable t))

section FiniteMeasureCondBell

variable [IsFiniteMeasure μ]

private lemma setLIntegral_singleton_eq_bellMeasure (h : IsCondBell ℱ X lam μ) (t : ℤ) (k : ℕ)
    {A : Set Ω} (hA : MeasurableSet[ℱ (t - 1)] A) :
    (μ.restrict A) {ω | X t ω = k} = ∫⁻ ω in A, bellMeasure (lam t ω) {k} ∂μ := by
  have hA_amb : MeasurableSet[mΩ] A := ℱ.le (t - 1) A hA
  have hEk : MeasurableSet[mΩ] {ω : Ω | X t ω = k} :=
    (measurableSet_singleton k).preimage (h.measurable_X t)
  have hind_int : Integrable (Set.indicator {ω | X t ω = k} (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hEk
  have h_trim : IsFiniteMeasure (μ.trim (ℱ.le (t - 1))) := isFiniteMeasure_trim (ℱ.le (t - 1))
  have hset_int : ∫ ω in A, Set.indicator {ω | X t ω = k} (fun _ ↦ (1 : ℝ)) ω ∂μ =
      ∫ ω in A, (bellMeasure (lam t ω)).real {k} ∂μ := by
    rw [← setIntegral_condExp (ℱ.le (t - 1)) hind_int hA]
    exact setIntegral_congr_ae hA_amb ((h.condLaw_singleton t k).mono fun ω hω _ ↦ hω)
  have hlhs_real : ∫ ω in A, Set.indicator {ω | X t ω = k} (fun _ ↦ (1 : ℝ)) ω ∂μ =
      ((μ.restrict A) {ω | X t ω = k}).toReal := by
    rw [integral_indicator hEk, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hpk_meas : Measurable[mΩ] (fun ω ↦ (bellMeasure (lam t ω)).real {k}) :=
    (((condBellStepKernel h t).measurable_coe (measurableSet_singleton k)).ennreal_toReal).mono
      (ℱ.le (t - 1)) le_rfl
  have hpk_int : Integrable (fun ω ↦ (bellMeasure (lam t ω)).real {k}) (μ.restrict A) := by
    refine Integrable.of_bound hpk_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one_of_prob (bellMeasure (lam t ω)) {k}
  have hrhs_ofReal : ENNReal.ofReal (∫ ω in A, (bellMeasure (lam t ω)).real {k} ∂μ) =
      ∫⁻ ω in A, bellMeasure (lam t ω) {k} ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hpk_int
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
    exact lintegral_congr fun ω ↦ ofReal_measureReal (measure_ne_top (bellMeasure (lam t ω)) {k})
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.restrict A) _), ← hlhs_real, hset_int, hrhs_ofReal]

private lemma setLIntegral_comp_eq_lintegral_bellMeasure (h : IsCondBell ℱ X lam μ) (t : ℤ)
    (f : ℕ → ℝ≥0∞) {A : Set Ω} (hA : MeasurableSet[ℱ (t - 1)] A) :
    ∫⁻ ω in A, f (X t ω) ∂μ = ∫⁻ ω in A, (∫⁻ z : ℕ, f z ∂bellMeasure (lam t ω)) ∂μ := by
  have hdecomp (ω : Ω) :
      f (X t ω) = ∑' k : ℕ, Set.indicator {ω' : Ω | X t ω' = k} (fun _ ↦ f k) ω := by
    simp [Set.indicator_apply, eq_comm]
  have hEk (k : ℕ) : MeasurableSet[mΩ] {ω' : Ω | X t ω' = k} :=
    (measurableSet_singleton k).preimage (h.measurable_X t)
  have hmeas_k (k : ℕ) : Measurable[mΩ] (fun ω ↦ bellMeasure (lam t ω) {k}) :=
    ((condBellStepKernel h t).measurable_coe (measurableSet_singleton k)).mono
      (ℱ.le (t - 1)) le_rfl
  calc ∫⁻ ω in A, f (X t ω) ∂μ
      = ∫⁻ ω in A, (∑' k : ℕ, Set.indicator {ω' : Ω | X t ω' = k} (fun _ ↦ f k) ω) ∂μ := by
        simp_rw [← hdecomp]
    _ = ∑' k : ℕ, ∫⁻ ω in A, Set.indicator {ω' : Ω | X t ω' = k} (fun _ ↦ f k) ω ∂μ :=
        lintegral_tsum fun k ↦ (measurable_const.indicator (hEk k)).aemeasurable
    _ = ∑' k : ℕ, f k * (μ.restrict A) {ω' : Ω | X t ω' = k} := tsum_congr fun k ↦ by
        rw [lintegral_indicator (hEk k), setLIntegral_const]
    _ = ∑' k : ℕ, ∫⁻ ω in A, f k * bellMeasure (lam t ω) {k} ∂μ := tsum_congr fun k ↦ by
        rw [setLIntegral_singleton_eq_bellMeasure h t k hA, lintegral_const_mul (f k) (hmeas_k k)]
    _ = ∫⁻ ω in A, (∑' k : ℕ, f k * bellMeasure (lam t ω) {k}) ∂μ :=
        (lintegral_tsum fun k ↦ ((hmeas_k k).const_mul (f k)).aemeasurable).symm
    _ = ∫⁻ ω in A, (∫⁻ z : ℕ, f z ∂bellMeasure (lam t ω)) ∂μ :=
        lintegral_congr fun _ ↦ (lintegral_countable' _).symm

/-- Unconditional Tonelli `lintegral` identity under `IsCondBell`: for every nonnegative functional
`f : ℕ → ℝ≥0∞`, `∫⁻ ω, f (X t ω) ∂μ = ∫⁻ ω, (∫⁻ z, f z ∂bellMeasure (lam t ω)) ∂μ`. -/
theorem IsCondBell.lintegral_comp_eq (h : IsCondBell ℱ X lam μ) (t : ℤ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ ω, f (X t ω) ∂μ = ∫⁻ ω, (∫⁻ z : ℕ, f z ∂bellMeasure (lam t ω)) ∂μ := by
  simpa only [Measure.restrict_univ] using
    setLIntegral_comp_eq_lintegral_bellMeasure h t f MeasurableSet.univ

private lemma stronglyMeasurable_and_integrable_bellIntegral (h : IsCondBell ℱ X lam μ) (t : ℤ)
    {v : ℕ → ℝ} (hv_int : Integrable (fun ω ↦ v (X t ω)) μ) :
    StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ ∫ z, v z ∂bellMeasure (lam t ω)) ∧
      Integrable (fun ω ↦ ∫ z, v z ∂bellMeasure (lam t ω)) μ := by
  have hsm : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ ∫ z, v z ∂bellMeasure (lam t ω)) :=
    StronglyMeasurable.integral_kernel (mα := ℱ (t - 1)) (κ := condBellStepKernel h t)
      StronglyMeasurable.of_discrete
  have hton := setLIntegral_comp_eq_lintegral_bellMeasure h t (fun k ↦ ‖v k‖ₑ) MeasurableSet.univ
  rw [Measure.restrict_univ] at hton
  refine ⟨hsm, (hsm.mono (ℱ.le (t - 1))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm _)
    (by rw [← hton]; exact hv_int.hasFiniteIntegral)

private lemma setIntegral_nonneg_comp_eq_integral_bellMeasure (h : IsCondBell ℱ X lam μ) (t : ℤ)
    {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hu_bell : ∀ θ : ℝ≥0, Integrable u (bellMeasure θ))
    (hu_int : Integrable (fun ω ↦ u (X t ω)) μ) {A : Set Ω} (hA : MeasurableSet[ℱ (t - 1)] A) :
    ∫ ω in A, u (X t ω) ∂μ = ∫ ω in A, (∫ z, u z ∂bellMeasure (lam t ω)) ∂μ := by
  let H : Ω → ℝ := fun ω ↦ ∫ z, u z ∂bellMeasure (lam t ω)
  have hH := (stronglyMeasurable_and_integrable_bellIntegral h t hu_int).2
  have hH_nn (ω : Ω) : 0 ≤ H ω := integral_nonneg fun z ↦ hu_nn z
  have hH_ofReal (ω : Ω) :
      ENNReal.ofReal (H ω) = ∫⁻ z, ENNReal.ofReal (u z) ∂bellMeasure (lam t ω) :=
    ofReal_integral_eq_lintegral_ofReal (hu_bell (lam t ω)) (Eventually.of_forall hu_nn)
  have hofReal_eq :
      ENNReal.ofReal (∫ ω in A, u (X t ω) ∂μ) = ENNReal.ofReal (∫ ω in A, H ω ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hu_int.restrict
      (Eventually.of_forall fun ω ↦ hu_nn (X t ω)),
      ofReal_integral_eq_lintegral_ofReal hH.restrict (Eventually.of_forall hH_nn),
      setLIntegral_comp_eq_lintegral_bellMeasure h t (fun z ↦ ENNReal.ofReal (u z)) hA]
    exact lintegral_congr fun ω ↦ (hH_ofReal ω).symm
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hu_nn (X t ω)), hofReal_eq,
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hH_nn ω)]

/-- General conditional expectation formula under `IsCondBell`: for any `g : ℕ → ℝ` that is
integrable under every `bellMeasure θ` and satisfies `Integrable (fun ω ↦ g (X t ω)) μ`,
`μ[g ∘ X_t | ℱ_{t-1}] =ᵐ[μ] fun ω ↦ ∫ z, g z ∂bellMeasure (lam t ω)`. -/
theorem IsCondBell.condExp_comp_eq_integral_bellMeasure_of_integrable (h : IsCondBell ℱ X lam μ)
    (t : ℤ) {g : ℕ → ℝ} (hg_bell : ∀ θ : ℝ≥0, Integrable g (bellMeasure θ))
    (hg_int : Integrable (fun ω ↦ g (X t ω)) μ) :
    μ[fun ω ↦ g (X t ω) | ℱ (t - 1)] =ᵐ[μ] fun ω ↦ ∫ z, g z ∂bellMeasure (lam t ω) := by
  let gPos : ℕ → ℝ := fun k ↦ max (g k) 0
  let gNeg : ℕ → ℝ := fun k ↦ max (-g k) 0
  have hg_split (k : ℕ) : g k = gPos k - gNeg k := (max_zero_sub_max_neg_zero_eq_self (g k)).symm
  have hgPos_bell (θ : ℝ≥0) : Integrable gPos (bellMeasure θ) := (hg_bell θ).pos_part
  have hgNeg_bell (θ : ℝ≥0) : Integrable gNeg (bellMeasure θ) := (hg_bell θ).neg.pos_part
  have hgPos_int : Integrable (fun ω ↦ gPos (X t ω)) μ := hg_int.pos_part
  have hgNeg_int : Integrable (fun ω ↦ gNeg (X t ω)) μ := hg_int.neg.pos_part
  obtain ⟨hH_sm, hH_int⟩ := stronglyMeasurable_and_integrable_bellIntegral h t hg_int
  have hPos_H_int := (stronglyMeasurable_and_integrable_bellIntegral h t hgPos_int).2
  have hNeg_H_int := (stronglyMeasurable_and_integrable_bellIntegral h t hgNeg_int).2
  have h_trim : IsFiniteMeasure (μ.trim (ℱ.le (t - 1))) := isFiniteMeasure_trim (ℱ.le (t - 1))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le (t - 1)) hg_int
    (fun _ _ _ ↦ hH_int.integrableOn) (fun A hA _ ↦ ?_) hH_sm.aestronglyMeasurable).symm
  have hH_eq (ω : Ω) : (∫ z, g z ∂bellMeasure (lam t ω)) =
      (∫ z, gPos z ∂bellMeasure (lam t ω)) - ∫ z, gNeg z ∂bellMeasure (lam t ω) := by
    simp_rw [hg_split]; exact integral_sub (hgPos_bell (lam t ω)) (hgNeg_bell (lam t ω))
  have hlhs : ∫ ω in A, g (X t ω) ∂μ =
      (∫ ω in A, gPos (X t ω) ∂μ) - ∫ ω in A, gNeg (X t ω) ∂μ := by
    simp_rw [hg_split]; exact integral_sub hgPos_int.restrict hgNeg_int.restrict
  have hrhs : ∫ ω in A, (∫ z, g z ∂bellMeasure (lam t ω)) ∂μ =
      (∫ ω in A, (∫ z, gPos z ∂bellMeasure (lam t ω)) ∂μ) -
        ∫ ω in A, (∫ z, gNeg z ∂bellMeasure (lam t ω)) ∂μ := by
    simp_rw [hH_eq]; exact integral_sub hPos_H_int.restrict hNeg_H_int.restrict
  rw [hlhs, hrhs,
    setIntegral_nonneg_comp_eq_integral_bellMeasure h t (fun _ ↦ le_max_right _ _)
      hgPos_bell hgPos_int hA,
    setIntegral_nonneg_comp_eq_integral_bellMeasure h t (fun _ ↦ le_max_right _ _)
      hgNeg_bell hgNeg_int hA]

/-- Conditional expectation of any bounded test function `g : ℕ → ℝ` composed with `X t`:
`μ[g ∘ X_t | ℱ_{t-1}] =ᵐ[μ] fun ω ↦ ∫ z, g z ∂bellMeasure (lam t ω)`. -/
theorem IsCondBell.condExp_comp_eq_integral_bellMeasure (h : IsCondBell ℱ X lam μ) (t : ℤ)
    {g : ℕ → ℝ} (hg : ∃ C : ℝ, ∀ k : ℕ, |g k| ≤ C) :
    μ[fun ω ↦ g (X t ω) | ℱ (t - 1)] =ᵐ[μ] fun ω ↦ ∫ z, g z ∂bellMeasure (lam t ω) := by
  obtain ⟨C, hC⟩ := hg
  have hg_bell (θ : ℝ≥0) : Integrable g (bellMeasure θ) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
      (Eventually.of_forall fun k ↦ (Real.norm_eq_abs (g k)).trans_le (hC k))
  have hg_int : Integrable (fun ω ↦ g (X t ω)) μ :=
    Integrable.of_bound (Measurable.of_discrete.comp (h.measurable_X t)).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs (g (X t ω))).trans_le (hC (X t ω)))
  exact h.condExp_comp_eq_integral_bellMeasure_of_integrable t hg_bell hg_int

/-- Tonelli integrability equivalence under `IsCondBell`: the count `X t` has finite first moment
under `μ` if and only if the conditional mean `condMeanBell lam t` is integrable under `μ`. -/
theorem IsCondBell.integrable_natCast_iff (h : IsCondBell ℱ X lam μ) (t : ℤ) :
    Integrable (fun ω ↦ (X t ω : ℝ)) μ ↔ Integrable (condMeanBell lam t) μ := by
  have hX_meas : AEStronglyMeasurable (fun ω ↦ (X t ω : ℝ)) μ :=
    (Measurable.of_discrete.comp (h.measurable_X t)).aestronglyMeasurable
  have hZ_meas : AEStronglyMeasurable (condMeanBell lam t) μ :=
    ((h.stronglyMeasurable_condMeanBell t).mono (ℱ.le (t - 1))).aestronglyMeasurable
  have hton := setLIntegral_comp_eq_lintegral_bellMeasure h t
    (fun z : ℕ ↦ ‖(z : ℝ)‖ₑ) MeasurableSet.univ
  rw [Measure.restrict_univ] at hton
  have hbell_lint (θ : ℝ≥0) : ∫⁻ z : ℕ, ‖(z : ℝ)‖ₑ ∂bellMeasure θ =
      ENNReal.ofReal ((θ : ℝ) * Real.exp (θ : ℝ)) := by
    have heq (z : ℕ) : ‖(z : ℝ)‖ₑ = ENNReal.ofReal (z : ℝ) :=
      Real.eNorm_eq_ofReal (Nat.cast_nonneg z)
    simp_rw [heq]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_natCast_bellMeasure θ 1).integrable le_rfl)
      (Eventually.of_forall fun z ↦ Nat.cast_nonneg z), integral_natCast_bellMeasure]
  have hrhs_eq (ω : Ω) :
      (∫⁻ z : ℕ, ‖(z : ℝ)‖ₑ ∂bellMeasure (lam t ω)) = ‖condMeanBell lam t ω‖ₑ := by
    rw [hbell_lint (lam t ω), ← condMeanBell_apply,
      Real.eNorm_eq_ofReal (condMeanBell_nonneg lam t ω)]
  simp_rw [hrhs_eq] at hton
  simp only [Integrable, hX_meas, hZ_meas, true_and, hasFiniteIntegral_iff_eNorm, hton]

/-- Derived conditional expectation identity `E[X_t | ℱ_{t-1}] = lam_t * exp(lam_t)` almost
everywhere for an integrable count `X t` satisfying `IsCondBell`. -/
theorem IsCondBell.condExp_natCast_eq (h : IsCondBell ℱ X lam μ) {t : ℤ}
    (hX : Integrable (fun ω ↦ (X t ω : ℝ)) μ) :
    μ[fun ω ↦ (X t ω : ℝ) | ℱ (t - 1)] =ᵐ[μ] condMeanBell lam t := by
  filter_upwards [h.condExp_comp_eq_integral_bellMeasure_of_integrable t
    (fun θ ↦ (memLp_natCast_bellMeasure θ 1).integrable le_rfl) hX] with ω hω
  rw [hω, integral_natCast_bellMeasure, condMeanBell_apply]

/-- Derived conditional second raw moment identity under `IsCondBell` for `X t ∈ L²(μ)`. -/
theorem IsCondBell.condExp_sq_natCast_eq (h : IsCondBell ℱ X lam μ) {t : ℤ}
    (hX : MemLp (fun ω ↦ (X t ω : ℝ)) 2 μ) :
    μ[fun ω ↦ (X t ω : ℝ) ^ 2 | ℱ (t - 1)] =ᵐ[μ]
      fun ω ↦ condMeanBell lam t ω ^ 2 + condVarBell lam t ω := by
  filter_upwards [h.condExp_comp_eq_integral_bellMeasure_of_integrable
    (g := fun z : ℕ ↦ (z : ℝ) ^ 2) t (fun θ ↦ (memLp_natCast_bellMeasure θ 2).integrable_sq)
    hX.integrable_sq] with ω hω
  rw [hω, integral_sq_natCast_bellMeasure, condMeanBell_apply, condVarBell_apply]

/-- Derived conditional variance identity `Var[X_t | ℱ_{t-1}] = lam_t * (1 + lam_t) * exp(lam_t)`
almost everywhere for `X t ∈ L²(μ)` satisfying `IsCondBell`. -/
theorem IsCondBell.condVar_natCast_eq (h : IsCondBell ℱ X lam μ) {t : ℤ}
    (hX : MemLp (fun ω ↦ (X t ω : ℝ)) 2 μ) :
    Var[fun ω ↦ (X t ω : ℝ); μ | ℱ (t - 1)] =ᵐ[μ] condVarBell lam t := by
  have hdecomp := condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le (t - 1)) hX
  have h1 := h.condExp_natCast_eq (hX.integrable one_le_two)
  have h2 : μ[(fun ω ↦ (X t ω : ℝ)) ^ 2 | ℱ (t - 1)] =ᵐ[μ]
      fun ω ↦ condMeanBell lam t ω ^ 2 + condVarBell lam t ω := h.condExp_sq_natCast_eq hX
  filter_upwards [hdecomp, h1, h2] with ω hω hω1 hω2
  dsimp only [Pi.sub_apply, Pi.pow_apply] at hω ⊢
  rw [hω, hω2, hω1]; ring

end FiniteMeasureCondBell
end CondBellProps
end CondBell

/-! ### 3. Bell-INGARCH$(p, q)$ model specification predicates -/

section ModelPredicates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- General Bell-INGARCH$(p, q)$ specification: `IsCondBell ℱ X lam μ` together with the
almost-sure feedback recursion `lam_t = f(X_{t-1}, …, X_{t-p}, lam_{t-1}, …, lam_{t-q})`. -/
def IsGeneralBellIngarch (p q : ℕ) (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → ℕ) (lam : ℤ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω) : Prop :=
  IsCondBell ℱ X lam μ ∧ ∀ t : ℤ, ∀ᵐ ω ∂μ,
    lam t ω = f (fun i : Fin p ↦ X (t - (i.1 + 1)) ω) (fun j : Fin q ↦ lam (t - (j.1 + 1)) ω)

/-- Parameter-linear Bell-INGARCH$(p, q)$ specification:
`lam_t = α₀ + ∑_{i=1}^p α_i X_{t-i} + ∑_{j=1}^q β_j lam_{t-j}` almost surely. -/
def IsLinearBellIngarch (p q : ℕ) (α₀ : ℝ≥0) (α : Fin p → ℝ≥0) (β : Fin q → ℝ≥0)
    (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → ℕ) (lam : ℤ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω) : Prop :=
  IsGeneralBellIngarch p q
    (fun xs ls ↦ α₀ + ∑ i, α i * (xs i : ℝ≥0) + ∑ j, β j * ls j) ℱ X lam μ

/-- Mean-linear Bell-INGARCH$(p, q)$ specification: `IsCondBell ℱ X lam μ` together with the
linear recursion `Z_t = α₀ + ∑_{i=1}^p α_i X_{t-i} + ∑_{j=1}^q β_j Z_{t-j}` on the conditional
mean process `Z_t = condMeanBell lam t`. -/
def IsMeanLinearBellIngarch (p q : ℕ) (α₀ : ℝ≥0) (α : Fin p → ℝ≥0) (β : Fin q → ℝ≥0)
    (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → ℕ) (lam : ℤ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω) : Prop :=
  IsCondBell ℱ X lam μ ∧ ∀ t : ℤ, ∀ᵐ ω ∂μ, condMeanBell lam t ω = (α₀ : ℝ) +
    ∑ i : Fin p, (α i : ℝ) * (X (t - (i.1 + 1)) ω : ℝ) +
    ∑ j : Fin q, (β j : ℝ) * condMeanBell lam (t - (j.1 + 1)) ω

/-- One-sided (`ℕ`-indexed) measure-theoretic conditional Bell specification
`X_{t+1} | ℱ_t ~ Bell(lam_{t+1})` with initial state `(X 0, lam 0)` (`main.tex`, line 124):
- `X t` is adapted to `ℱ t` for every `t : ℕ`,
- `lam 0` is `ℱ 0`-measurable and `lam (t + 1)` is `ℱ t`-measurable for every `t : ℕ`,
- `lam (t + 1)` is `μ`-almost everywhere strictly positive for every `t : ℕ`,
- for every `t : ℕ` and `k : ℕ`, the conditional probability of `{X_{t+1} = k}` given `ℱ t`
  equals `(bellMeasure (lam (t + 1) ·)).real {k}` almost everywhere. -/
structure IsCondBellNat (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ) (lam : ℕ → Ω → ℝ≥0)
    (μ : Measure[mΩ] Ω) : Prop where
  /-- Each count `X t` is measurable with respect to `ℱ t`. -/
  adapted : ∀ t : ℕ, Measurable[ℱ t] (X t)
  /-- The initial intensity `lam 0` is measurable with respect to `ℱ 0`. -/
  lam_zero_measurable : Measurable[ℱ 0] (lam 0)
  /-- Each post-initial intensity `lam (t + 1)` is measurable with respect to `ℱ t`. -/
  lam_predictable : ∀ t : ℕ, Measurable[ℱ t] (lam (t + 1))
  /-- Each post-initial intensity `lam (t + 1)` is `μ`-almost everywhere strictly positive. -/
  lam_pos : ∀ t : ℕ, ∀ᵐ ω ∂μ, 0 < lam (t + 1) ω
  /-- Conditional singleton law of `X (t + 1)` given `ℱ t`. -/
  condLaw_singleton : ∀ (t : ℕ) (k : ℕ),
    μ[Set.indicator {ω | X (t + 1) ω = k} (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ]
      fun ω ↦ (bellMeasure (lam (t + 1) ω)).real {k}

/-- One-sided general order-`(1, 1)` Bell-INGARCH specification (`main.tex`, lines 124–129):
`IsCondBellNat ℱ X lam μ` together with `lam_{t+1} = f X_t lam_t` almost surely for all `t : ℕ`. -/
def IsOneSidedGeneralBellIngarch11 (f : ℕ → ℝ≥0 → ℝ≥0)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ) (lam : ℕ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω) : Prop :=
  IsCondBellNat ℱ X lam μ ∧ ∀ t : ℕ, ∀ᵐ ω ∂μ, lam (t + 1) ω = f (X t ω) (lam t ω)

/-- One-sided parameter-linear Bell-INGARCH$(1, 1)$ specification (`main.tex`, `(3.2)`):
`lam_{t+1} = α₀ + α₁ X_t + β₁ lam_t` almost surely for all `t : ℕ`. -/
def IsOneSidedLinearBellIngarch11 (α₀ α₁ β₁ : ℝ≥0)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ) (lam : ℕ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω) : Prop :=
  IsOneSidedGeneralBellIngarch11 (fun x l ↦ α₀ + α₁ * (x : ℝ≥0) + β₁ * l) ℱ X lam μ

/-- One-sided nonlinear perturbed Bell-INGARCH$(1, 1)$ specification (`main.tex`, `(3.3)`):
`lam_{t+1} = α₀ / (1 + lam_t)^γ + α₁ X_t + β₁ lam_t` almost surely for all `t : ℕ`, matching the
one-sided process `{X_t, t ≥ 1}` with initial value `lam 0` (`main.tex`, lines 124, 140–144). -/
def IsNonlinearBellIngarch (α₀ α₁ β₁ γ : ℝ≥0)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ) (lam : ℕ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω) : Prop :=
  IsOneSidedGeneralBellIngarch11
    (fun x l ↦ α₀ / (1 + l) ^ (γ : ℝ) + α₁ * (x : ℝ≥0) + β₁ * l) ℱ X lam μ

section ModelPredicateLemmas

variable {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → ℕ} {lam : ℤ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}

/-- Defining equation for `IsGeneralBellIngarch`. -/
theorem isGeneralBellIngarch_def (p q : ℕ) (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → ℕ) (lam : ℤ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω) :
    IsGeneralBellIngarch p q f ℱ X lam μ = (IsCondBell ℱ X lam μ ∧ ∀ t : ℤ, ∀ᵐ ω ∂μ,
      lam t ω = f (fun i : Fin p ↦ X (t - (i.1 + 1)) ω)
        (fun j : Fin q ↦ lam (t - (j.1 + 1)) ω)) := by rfl

@[grind =]
theorem isGeneralBellIngarch_iff {p q : ℕ} {f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0} :
    IsGeneralBellIngarch p q f ℱ X lam μ ↔ IsCondBell ℱ X lam μ ∧ ∀ t : ℤ, ∀ᵐ ω ∂μ,
      lam t ω = f (fun i : Fin p ↦ X (t - (i.1 + 1)) ω)
        (fun j : Fin q ↦ lam (t - (j.1 + 1)) ω) := by rfl

/-- Underlying `IsCondBell` property of a general Bell-INGARCH$(p, q)$ process. -/
theorem IsGeneralBellIngarch.isCondBell {p q : ℕ} {f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0}
    (h : IsGeneralBellIngarch p q f ℱ X lam μ) : IsCondBell ℱ X lam μ :=
  (isGeneralBellIngarch_iff.mp h).1

/-- Almost-sure parameter recursion of a general Bell-INGARCH$(p, q)$ process. -/
theorem IsGeneralBellIngarch.lam_ae_eq {p q : ℕ} {f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0}
    (h : IsGeneralBellIngarch p q f ℱ X lam μ) (t : ℤ) :
    ∀ᵐ ω ∂μ, lam t ω = f (fun i : Fin p ↦ X (t - (i.1 + 1)) ω)
      (fun j : Fin q ↦ lam (t - (j.1 + 1)) ω) :=
  (isGeneralBellIngarch_iff.mp h).2 t

/-- Defining equation for `IsLinearBellIngarch`. -/
theorem isLinearBellIngarch_def (p q : ℕ) (α₀ : ℝ≥0) (α : Fin p → ℝ≥0) (β : Fin q → ℝ≥0)
    (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → ℕ) (lam : ℤ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω) :
    IsLinearBellIngarch p q α₀ α β ℱ X lam μ = IsGeneralBellIngarch p q
      (fun xs ls ↦ α₀ + ∑ i, α i * (xs i : ℝ≥0) + ∑ j, β j * ls j) ℱ X lam μ := by rfl

@[grind =]
theorem isLinearBellIngarch_iff {p q : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0} {β : Fin q → ℝ≥0} :
    IsLinearBellIngarch p q α₀ α β ℱ X lam μ ↔ IsCondBell ℱ X lam μ ∧ ∀ t : ℤ, ∀ᵐ ω ∂μ,
      lam t ω = α₀ + ∑ i : Fin p, α i * (X (t - (i.1 + 1)) ω : ℝ≥0) +
        ∑ j : Fin q, β j * lam (t - (j.1 + 1)) ω := by
  rw [isLinearBellIngarch_def, isGeneralBellIngarch_iff]

/-- Underlying `IsCondBell` property of a parameter-linear Bell-INGARCH$(p, q)$ process. -/
theorem IsLinearBellIngarch.isCondBell {p q : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0} {β : Fin q → ℝ≥0}
    (h : IsLinearBellIngarch p q α₀ α β ℱ X lam μ) : IsCondBell ℱ X lam μ :=
  (isLinearBellIngarch_iff.mp h).1

/-- Almost-sure linear recursion of `lam t` in `ℝ≥0`. -/
theorem IsLinearBellIngarch.lam_ae_eq {p q : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0} {β : Fin q → ℝ≥0}
    (h : IsLinearBellIngarch p q α₀ α β ℱ X lam μ) (t : ℤ) :
    ∀ᵐ ω ∂μ, lam t ω = α₀ + ∑ i : Fin p, α i * (X (t - (i.1 + 1)) ω : ℝ≥0) +
      ∑ j : Fin q, β j * lam (t - (j.1 + 1)) ω :=
  (isLinearBellIngarch_iff.mp h).2 t

/-- Order-$(1, 1)$ linear Bell-INGARCH recursion `lam_t = α₀ + α_1 X_{t-1} + β_1 lam_{t-1}`. -/
theorem IsLinearBellIngarch.lam_ae_eq_one_one {α₀ : ℝ≥0} {α β : Fin 1 → ℝ≥0}
    (h : IsLinearBellIngarch 1 1 α₀ α β ℱ X lam μ) (t : ℤ) :
    ∀ᵐ ω ∂μ, lam t ω = α₀ + α 0 * (X (t - 1) ω : ℝ≥0) + β 0 * lam (t - 1) ω := by
  filter_upwards [h.lam_ae_eq t] with ω hω; simpa using hω

/-- Pure ARCH specialization `q = 0` (`BELL-INGARCH(p)`):
`lam_t = α₀ + ∑_{i=1}^p α_i X_{t-i}` almost surely. -/
theorem isLinearBellIngarch_zero_right {p : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0}
    {β : Fin 0 → ℝ≥0} :
    IsLinearBellIngarch p 0 α₀ α β ℱ X lam μ ↔ IsCondBell ℱ X lam μ ∧ ∀ t : ℤ, ∀ᵐ ω ∂μ,
      lam t ω = α₀ + ∑ i : Fin p, α i * (X (t - (i.1 + 1)) ω : ℝ≥0) := by
  simp [isLinearBellIngarch_iff]

/-- Pure feedback specialization `p = 0` (`BELL-INGARCH(q)`):
`lam_t = α₀ + ∑_{j=1}^q β_j lam_{t-j}` almost surely. -/
theorem isLinearBellIngarch_zero_left {q : ℕ} {α₀ : ℝ≥0} {α : Fin 0 → ℝ≥0}
    {β : Fin q → ℝ≥0} :
    IsLinearBellIngarch 0 q α₀ α β ℱ X lam μ ↔ IsCondBell ℱ X lam μ ∧ ∀ t : ℤ, ∀ᵐ ω ∂μ,
      lam t ω = α₀ + ∑ j : Fin q, β j * lam (t - (j.1 + 1)) ω := by
  simp [isLinearBellIngarch_iff]

/-- Defining equation for `IsMeanLinearBellIngarch`. -/
theorem isMeanLinearBellIngarch_def (p q : ℕ) (α₀ : ℝ≥0) (α : Fin p → ℝ≥0) (β : Fin q → ℝ≥0)
    (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → ℕ) (lam : ℤ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω) :
    IsMeanLinearBellIngarch p q α₀ α β ℱ X lam μ =
      (IsCondBell ℱ X lam μ ∧ ∀ t : ℤ, ∀ᵐ ω ∂μ, condMeanBell lam t ω = (α₀ : ℝ) +
        ∑ i : Fin p, (α i : ℝ) * (X (t - (i.1 + 1)) ω : ℝ) +
        ∑ j : Fin q, (β j : ℝ) * condMeanBell lam (t - (j.1 + 1)) ω) := by rfl

@[grind =]
theorem isMeanLinearBellIngarch_iff {p q : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0} {β : Fin q → ℝ≥0} :
    IsMeanLinearBellIngarch p q α₀ α β ℱ X lam μ ↔
      IsCondBell ℱ X lam μ ∧ ∀ t : ℤ, ∀ᵐ ω ∂μ, condMeanBell lam t ω = (α₀ : ℝ) +
        ∑ i : Fin p, (α i : ℝ) * (X (t - (i.1 + 1)) ω : ℝ) +
        ∑ j : Fin q, (β j : ℝ) * condMeanBell lam (t - (j.1 + 1)) ω := by rfl

/-- Underlying `IsCondBell` property of a mean-linear Bell-INGARCH$(p, q)$ process. -/
theorem IsMeanLinearBellIngarch.isCondBell {p q : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0}
    {β : Fin q → ℝ≥0} (h : IsMeanLinearBellIngarch p q α₀ α β ℱ X lam μ) :
    IsCondBell ℱ X lam μ :=
  (isMeanLinearBellIngarch_iff.mp h).1

/-- Almost-sure linear recursion of `condMeanBell lam t` under `IsMeanLinearBellIngarch`. -/
theorem IsMeanLinearBellIngarch.condMeanBell_ae_eq {p q : ℕ} {α₀ : ℝ≥0} {α : Fin p → ℝ≥0}
    {β : Fin q → ℝ≥0} (h : IsMeanLinearBellIngarch p q α₀ α β ℱ X lam μ) (t : ℤ) :
    ∀ᵐ ω ∂μ, condMeanBell lam t ω = (α₀ : ℝ) +
      ∑ i : Fin p, (α i : ℝ) * (X (t - (i.1 + 1)) ω : ℝ) +
      ∑ j : Fin q, (β j : ℝ) * condMeanBell lam (t - (j.1 + 1)) ω :=
  (isMeanLinearBellIngarch_iff.mp h).2 t

end ModelPredicateLemmas

section OneSidedModelPredicateLemmas

variable {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ} {lam : ℕ → Ω → ℝ≥0} {μ : Measure[mΩ] Ω}

@[grind =]
theorem isCondBellNat_iff :
    IsCondBellNat ℱ X lam μ ↔ (∀ t : ℕ, Measurable[ℱ t] (X t)) ∧
      Measurable[ℱ 0] (lam 0) ∧ (∀ t : ℕ, Measurable[ℱ t] (lam (t + 1))) ∧
      (∀ t : ℕ, ∀ᵐ ω ∂μ, 0 < lam (t + 1) ω) ∧
      (∀ (t : ℕ) (k : ℕ), μ[Set.indicator {ω | X (t + 1) ω = k} (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ]
        fun ω ↦ (bellMeasure (lam (t + 1) ω)).real {k}) :=
  ⟨fun h ↦ ⟨h.adapted, h.lam_zero_measurable, h.lam_predictable, h.lam_pos, h.condLaw_singleton⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

@[grind =]
theorem isOneSidedGeneralBellIngarch11_iff {f : ℕ → ℝ≥0 → ℝ≥0} :
    IsOneSidedGeneralBellIngarch11 f ℱ X lam μ ↔
      IsCondBellNat ℱ X lam μ ∧ ∀ t : ℕ, ∀ᵐ ω ∂μ, lam (t + 1) ω = f (X t ω) (lam t ω) := Iff.rfl

/-- Underlying `IsCondBellNat` property of a one-sided general Bell-INGARCH$(1, 1)$ process. -/
theorem IsOneSidedGeneralBellIngarch11.isCondBellNat {f : ℕ → ℝ≥0 → ℝ≥0}
    (h : IsOneSidedGeneralBellIngarch11 f ℱ X lam μ) : IsCondBellNat ℱ X lam μ :=
  h.1

/-- Almost-sure parameter recursion of a one-sided general Bell-INGARCH$(1, 1)$ process. -/
theorem IsOneSidedGeneralBellIngarch11.lam_ae_eq {f : ℕ → ℝ≥0 → ℝ≥0}
    (h : IsOneSidedGeneralBellIngarch11 f ℱ X lam μ) (t : ℕ) :
    ∀ᵐ ω ∂μ, lam (t + 1) ω = f (X t ω) (lam t ω) :=
  h.2 t

@[grind =]
theorem isOneSidedLinearBellIngarch11_iff {α₀ α₁ β₁ : ℝ≥0} :
    IsOneSidedLinearBellIngarch11 α₀ α₁ β₁ ℱ X lam μ ↔
      IsCondBellNat ℱ X lam μ ∧ ∀ t : ℕ, ∀ᵐ ω ∂μ,
        lam (t + 1) ω = α₀ + α₁ * (X t ω : ℝ≥0) + β₁ * lam t ω := Iff.rfl

/-- Defining equation for `IsNonlinearBellIngarch`. -/
theorem isNonlinearBellIngarch_def (α₀ α₁ β₁ γ : ℝ≥0)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ) (lam : ℕ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω) :
    IsNonlinearBellIngarch α₀ α₁ β₁ γ ℱ X lam μ = IsOneSidedGeneralBellIngarch11
      (fun x l ↦ α₀ / (1 + l) ^ (γ : ℝ) + α₁ * (x : ℝ≥0) + β₁ * l) ℱ X lam μ := by rfl

@[grind =]
theorem isNonlinearBellIngarch_iff {α₀ α₁ β₁ γ : ℝ≥0} :
    IsNonlinearBellIngarch α₀ α₁ β₁ γ ℱ X lam μ ↔ IsCondBellNat ℱ X lam μ ∧ ∀ t : ℕ, ∀ᵐ ω ∂μ,
      lam (t + 1) ω = α₀ / (1 + lam t ω) ^ (γ : ℝ) +
        α₁ * (X t ω : ℝ≥0) + β₁ * lam t ω := Iff.rfl

/-- Underlying `IsCondBellNat` property of a one-sided nonlinear Bell-INGARCH$(1, 1)$ process. -/
theorem IsNonlinearBellIngarch.isCondBellNat {α₀ α₁ β₁ γ : ℝ≥0}
    (h : IsNonlinearBellIngarch α₀ α₁ β₁ γ ℱ X lam μ) : IsCondBellNat ℱ X lam μ :=
  h.1

/-- Real-valued form of the one-sided nonlinear Bell-INGARCH$(1, 1)$ recursion (`main.tex`,
`(3.3)`). -/
theorem IsNonlinearBellIngarch.lam_coe_ae_eq {α₀ α₁ β₁ γ : ℝ≥0}
    (h : IsNonlinearBellIngarch α₀ α₁ β₁ γ ℱ X lam μ) (t : ℕ) :
    ∀ᵐ ω ∂μ, (lam (t + 1) ω : ℝ) = (α₀ : ℝ) / (1 + (lam t ω : ℝ)) ^ (γ : ℝ) +
      (α₁ : ℝ) * (X t ω : ℝ) + (β₁ : ℝ) * (lam t ω : ℝ) := by
  filter_upwards [(isNonlinearBellIngarch_iff.mp h).2 t] with ω hω; exact_mod_cast hω

/-- At perturbation exponent `γ = 0`, the one-sided nonlinear Bell-INGARCH$(1, 1)$ specification
coincides with the one-sided linear Bell-INGARCH$(1, 1)$ specification (`main.tex`, lines
140–144). -/
theorem isNonlinearBellIngarch_zero_iff {α₀ α₁ β₁ : ℝ≥0} :
    IsNonlinearBellIngarch α₀ α₁ β₁ 0 ℱ X lam μ ↔
      IsOneSidedLinearBellIngarch11 α₀ α₁ β₁ ℱ X lam μ := by
  simp [isNonlinearBellIngarch_iff, isOneSidedLinearBellIngarch11_iff]

end OneSidedModelPredicateLemmas
end ModelPredicates

end Papers.arxiv_2311_11352
