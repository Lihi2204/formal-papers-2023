module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gutiérrez, Adrián Canella-Ortiz,
   Carlos Pérez-Espigares, "Finding the effective dynamics to make rare events typical in
   chaotic maps", arXiv:2304.13754 (v1), https://arxiv.org/abs/2304.13754v1, DOI:
   https://doi.org/10.1103/PhysRevLett.131.227201. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.TransferOperator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Frobenius–Perron Operator, Preimage Branch-Sum Identity, and Tilted Koopman Duality

Formalizes the Frobenius–Perron and tilted transfer-operator foundations of Ricardo Gutiérrez,
Adrián Canella-Ortiz, and Carlos Pérez-Espigares, *Finding the effective dynamics to make rare
events typical in chaotic maps* (`arXiv:2304.13754v1`), under standard Lean axioms:

1. **Frobenius–Perron and Koopman operators**: Radon–Nikodym pushforward density operator `fpOp`,
   pullback Koopman observable operator `koopmanOp`, $L^1$–$L^\infty$ duality under
   quasi-measure-preserving maps (`isTransferOperator_fpOp_of_qmp`, `integral_mul_fpOp`),
   probability conservation (`koopmanOp_one`, `integral_fpOp_eq`), invariant densities
   (`IsInvariantDensity`, `IsInvariantDensity.measurePreserving`), and the piecewise-$C^1$
   interval preimage branch-sum bridge (`integral_mul_intervalTransferOp_log_deriv`,
   `quasiMeasurePreserving_of_isPiecewiseMonotoneWith`, `fpOp_ae_eq_intervalTransferOp`).
2. **Time-averaged observables and tilted operators**: Birkhoff trajectory average
   `timeAvgObservable` and its stationary expectation `integral_timeAvgObservable_eq`,
   $s$-ensemble path weight `tiltedPathWeight`, tilted Frobenius–Perron operator `tiltedFPOp`,
   tilted Koopman operator `tiltedKoopmanOp`, almost-everywhere preimage branch-sum representation
   `tiltedFPOp_ae_eq_intervalTransferOp`, duality `integral_mul_tiltedFPOp`, and $N$-step iterate
   identities (`tiltedKoopmanOp_iterate`, `integral_mul_iterate_tiltedFPOp`,
   `integral_iterate_tiltedFPOp_eq`).

## Main declarations

* `Papers.arxiv_2304_13754.fpOp`, `Papers.arxiv_2304_13754.koopmanOp`,
  `Papers.arxiv_2304_13754.isTransferOperator_fpOp_of_qmp`,
  `Papers.arxiv_2304_13754.IsInvariantDensity`,
  `Papers.arxiv_2304_13754.integral_mul_intervalTransferOp_log_deriv`,
  `Papers.arxiv_2304_13754.fpOp_ae_eq_intervalTransferOp`
* `Papers.arxiv_2304_13754.timeAvgObservable`,
  `Papers.arxiv_2304_13754.integral_timeAvgObservable_eq`,
  `Papers.arxiv_2304_13754.tiltedPathWeight`, `Papers.arxiv_2304_13754.tiltedFPOp`,
  `Papers.arxiv_2304_13754.tiltedKoopmanOp`,
  `Papers.arxiv_2304_13754.tiltedFPOp_ae_eq_intervalTransferOp`,
  `Papers.arxiv_2304_13754.integral_mul_tiltedFPOp`,
  `Papers.arxiv_2304_13754.integral_iterate_tiltedFPOp_eq`

## Source correspondence

* Main text lines 55–58 and SM §S1.1 `\label{L}`, `\label{dag2}`
  (lines 831–852, 918–923): `fpOp`, `koopmanOp`, `isTransferOperator_fpOp_of_qmp`,
  `integral_mul_fpOp`, `koopmanOp_one`, `integral_fpOp_eq`, `IsInvariantDensity`,
  `IsInvariantDensity.measurePreserving`, `integral_mul_intervalTransferOp_log_deriv`,
  `quasiMeasurePreserving_of_isPiecewiseMonotoneWith`, `fpOp_ae_eq_intervalTransferOp`.
* Main text lines 60–74 and SM §S1.2 `\label{Ls}` (lines 856–871, 949):
  `timeAvgObservable`, `integral_timeAvgObservable_eq`, `tiltedPathWeight`, `tiltedFPOp`,
  `tiltedKoopmanOp`, `tiltedFPOp_zero`, `tiltedKoopmanOp_zero`, `tiltedKoopmanOp_one`,
  `tiltedFPOp_ae_eq_intervalTransferOp`, `integral_mul_tiltedFPOp`, `tiltedKoopmanOp_iterate`,
  `integral_mul_iterate_tiltedFPOp`, `integral_iterate_tiltedFPOp_eq`.

## Formalization Notes

None in this module; see `Papers.arxiv_2304_13754.LargeDeviationRate`,
`Papers.arxiv_2304_13754.DoobOperator`, `Papers.arxiv_2304_13754.IterativeEigenvalue`,
`Papers.arxiv_2304_13754.TentDoublingExamples`, `Papers.arxiv_2304_13754.LogisticLyapunovScgf`,
and `Papers.arxiv_2304_13754.LogisticLyapunovDPT` for formal errata analyses.
-/

public section

namespace MeasureTheory

open Filter Function Set
open scoped ENNReal

/-- Radon–Nikodym transfer (Frobenius–Perron) operator pushing forward signed densities along `f`
with respect to a reference measure `μ`. -/
noncomputable def transferOperator {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (α : X → ℝ) (x : X) : ℝ :=
  (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (α y) 0))).map f).rnDeriv μ x).toReal -
    (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (-α y) 0))).map f).rnDeriv μ x).toReal

/-- Pointwise definitional equation for `MeasureTheory.transferOperator`. -/
theorem transferOperator_def {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (α : X → ℝ) (x : X) :
    transferOperator f μ α x =
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (α y) 0))).map f).rnDeriv μ x).toReal -
        (((μ.withDensity (fun y ↦ ENNReal.ofReal (max (-α y) 0))).map f).rnDeriv μ x).toReal := by
  rfl

/-- Predicate stating that `L` is an $L^1(\mu)$–$L^\infty(\mu)$ transfer operator for `(f, μ)`. -/
def IsTransferOperator {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (L : (X → ℝ) → (X → ℝ)) : Prop :=
  ∀ α : X → ℝ, Integrable α μ →
    Integrable (L α) μ ∧
      ∀ β : X → ℝ, MemLp β ∞ μ → ∫ x, β x * L α x ∂μ = ∫ y, β (f y) * α y ∂μ

/-- A transfer operator maps `Integrable` functions to `Integrable` functions. -/
theorem IsTransferOperator.integrable {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} {L : (X → ℝ) → (X → ℝ)} (hL : IsTransferOperator f μ L)
    {α : X → ℝ} (hα : Integrable α μ) :
    Integrable (L α) μ :=
  (hL α hα).1

/-- Duality pairing for a transfer operator against an $L^\infty(\mu)$ observable. -/
theorem IsTransferOperator.integral_mul {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} {L : (X → ℝ) → (X → ℝ)} (hL : IsTransferOperator f μ L)
    {α β : X → ℝ} (hα : Integrable α μ) (hβ : MemLp β ∞ μ) :
    ∫ x, β x * L α x ∂μ = ∫ y, β (f y) * α y ∂μ :=
  (hL α hα).2 β hβ

/-- Total integral conservation for a transfer operator. -/
theorem IsTransferOperator.integral_eq {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} {L : (X → ℝ) → (X → ℝ)} (hL : IsTransferOperator f μ L)
    {α : X → ℝ} (hα : Integrable α μ) :
    ∫ x, L α x ∂μ = ∫ y, α y ∂μ := by
  simpa using hL.integral_mul hα (memLp_top_const (1 : ℝ))

/-- Set-integral duality for a transfer operator along a measurable map. -/
theorem IsTransferOperator.integral_set {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} {L : (X → ℝ) → (X → ℝ)} (hL : IsTransferOperator f μ L)
    (hf : Measurable f) {α : X → ℝ} (hα : Integrable α μ) {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, L α x ∂μ = ∫ y in f ⁻¹' s, α y ∂μ := by
  let β : X → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hβ_meas : Measurable β := measurable_const.indicator hs
  have hβ : MemLp β ∞ μ := memLp_top_of_bound hβ_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [β, Real.norm_eq_abs]; by_cases hx : x ∈ s <;> simp [hx])
  have hmul := hL.integral_mul hα hβ
  have hlhs : (fun x ↦ β x * L α x) = s.indicator (L α) := by
    ext x; by_cases hx : x ∈ s <;> simp [β, hx]
  have hrhs : (fun y ↦ β (f y) * α y) = (f ⁻¹' s).indicator α := by
    ext y; by_cases hy : f y ∈ s <;> simp [β, hy]
  rw [hlhs, hrhs, integral_indicator hs, integral_indicator (hf hs)] at hmul
  exact hmul

private lemma ae_eq_of_integral_mul_memLp_top_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u₁ u₂ : X → ℝ} (hu₁ : Integrable u₁ μ) (hu₂ : Integrable u₂ μ)
    (hpair : ∀ β : X → ℝ, MemLp β ∞ μ → ∫ x, β x * u₁ x ∂μ = ∫ x, β x * u₂ x ∂μ) :
    u₁ =ᵐ[μ] u₂ := by
  have hd_int : Integrable (u₁ - u₂) μ := hu₁.sub hu₂
  let v := hd_int.aestronglyMeasurable.mk (u₁ - u₂)
  let β : X → ℝ := fun x ↦ if 0 ≤ v x then 1 else -1
  have hβ_meas : Measurable β := Measurable.ite
    (measurableSet_le measurable_const hd_int.aestronglyMeasurable.measurable_mk)
    measurable_const measurable_const
  have hβ_bdd : MemLp β ∞ μ := memLp_top_of_bound hβ_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by simp only [β, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hmul₁ : Integrable (fun x ↦ β x * u₁ x) μ :=
    memLp_one_iff_integrable.mp (hβ_bdd.mul (memLp_one_iff_integrable.mpr hu₁))
  have hmul₂ : Integrable (fun x ↦ β x * u₂ x) μ :=
    memLp_one_iff_integrable.mp (hβ_bdd.mul (memLp_one_iff_integrable.mpr hu₂))
  have hzero : ∫ x, |u₁ x - u₂ x| ∂μ = 0 := by
    have hsub : ∫ x, β x * (u₁ x - u₂ x) ∂μ = 0 := by
      have heq : (fun x ↦ β x * (u₁ x - u₂ x)) = fun x ↦ β x * u₁ x - β x * u₂ x :=
        funext fun _ ↦ mul_sub _ _ _
      rw [heq, integral_sub hmul₁ hmul₂, hpair β hβ_bdd, sub_self]
    rw [← hsub]
    refine integral_congr_ae (hd_int.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ ?_)
    dsimp only; have hx' : u₁ x - u₂ x = v x := hx
    rw [hx']; simp only [β]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h), neg_one_mul]
  have hae : (fun x ↦ |u₁ x - u₂ x|) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hd_int.abs).mp hzero
  exact hae.mono fun x hx ↦ sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- Almost-everywhere congruence of a transfer operator on `Integrable` functions. -/
theorem IsTransferOperator.ae_eq_of_ae_eq {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} {L : (X → ℝ) → (X → ℝ)} (hL : IsTransferOperator f μ L)
    {α₁ α₂ : X → ℝ} (hα₁ : Integrable α₁ μ) (hae : α₁ =ᵐ[μ] α₂) :
    L α₁ =ᵐ[μ] L α₂ := by
  have hα₂ : Integrable α₂ μ := hα₁.congr hae
  refine ae_eq_of_integral_mul_memLp_top_eq (hL.integrable hα₁) (hL.integrable hα₂) fun β hβ ↦ ?_
  rw [hL.integral_mul hα₁ hβ, hL.integral_mul hα₂ hβ]
  exact integral_congr_ae (hae.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Almost-everywhere scalar homogeneity of a transfer operator on `Integrable` functions. -/
theorem IsTransferOperator.ae_smul {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} {L : (X → ℝ) → (X → ℝ)} (hL : IsTransferOperator f μ L)
    (c : ℝ) {α : X → ℝ} (hα : Integrable α μ) :
    L (c • α) =ᵐ[μ] c • L α := by
  have hcα : Integrable (c • α) μ := hα.smul c
  refine ae_eq_of_integral_mul_memLp_top_eq (hL.integrable hcα) ((hL.integrable hα).smul c)
    fun β hβ ↦ ?_
  rw [hL.integral_mul hcα hβ]
  have h1 : ∫ y, β (f y) * (c • α) y ∂μ = c * ∫ y, β (f y) * α y ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have h2 : ∫ x, β x * (c • L α) x ∂μ = c * ∫ x, β x * L α x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
  rw [h1, h2, hL.integral_mul hα hβ]

end MeasureTheory

namespace Papers.arxiv_2304_13754

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Frobenius–Perron and Koopman operators -/

/-- The Frobenius–Perron operator pushing forward signed densities along a map $f$ with respect to
a reference measure $\mu$, realized via `MeasureTheory.transferOperator`. -/
noncomputable def fpOp {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (α : X → ℝ) : X → ℝ :=
  MeasureTheory.transferOperator f μ α

/-- Unapplied definitional equation for `fpOp`. -/
theorem fpOp_def {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X) (α : X → ℝ) :
    fpOp f μ α = MeasureTheory.transferOperator f μ α := by rfl

/-- Pointwise evaluation of `fpOp`. -/
theorem fpOp_apply {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (α : X → ℝ) (x : X) :
    fpOp f μ α x = MeasureTheory.transferOperator f μ α x := by rfl

/-- The adjoint Frobenius–Perron (Koopman) operator pulling back observables along $f$. -/
def koopmanOp {X : Type*} (f : X → X) (β : X → ℝ) (x : X) : ℝ := β (f x)

/-- Unapplied definitional equation for `koopmanOp`. -/
theorem koopmanOp_def {X : Type*} (f : X → X) (β : X → ℝ) :
    koopmanOp f β = fun x ↦ β (f x) := by rfl

/-- Pointwise evaluation of `koopmanOp`. -/
theorem koopmanOp_apply {X : Type*} (f : X → X) (β : X → ℝ) (x : X) :
    koopmanOp f β x = β (f x) := by rfl

/-- The Koopman operator preserves the constant unit observable. -/
theorem koopmanOp_one {X : Type*} (f : X → X) :
    koopmanOp f (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by rfl

private lemma memLp_top_comp_qmp {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    (hqmp : QuasiMeasurePreserving f μ μ) {β : X → ℝ} (hβ : MemLp β ∞ μ) :
    MemLp (β ∘ f) ∞ μ := by
  have hmeas : AEStronglyMeasurable (β ∘ f) μ :=
    hβ.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hlt : eLpNormEssSup β μ < ∞ := by
    have h := hβ.eLpNorm_lt_top; rwa [eLpNorm_exponent_top hβ.aestronglyMeasurable] at h
  have hbnd : ∀ᵐ y ∂μ, ‖β y‖ ≤ (eLpNormEssSup β μ).toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup β μ] with y hy
    rwa [Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal hlt.ne, ← Real.eNorm_eq_ofReal_abs]
  exact memLp_top_of_bound hmeas (eLpNormEssSup β μ).toReal (hqmp.ae hbnd)

private lemma rnDeriv_pushforward_duality_of_qmp {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {ψ : X → ℝ}
    (hψ : Integrable ψ μ) (hψ_nonneg : ∀ y, 0 ≤ ψ y) :
    Integrable
        (fun x ↦ (((μ.withDensity (fun y ↦ ENNReal.ofReal (ψ y))).map f).rnDeriv μ x).toReal) μ ∧
      ∀ β : X → ℝ, MemLp β ∞ μ →
        ∫ x, β x *
            (((μ.withDensity (fun y ↦ ENNReal.ofReal (ψ y))).map f).rnDeriv μ x).toReal ∂μ =
          ∫ y, β (f y) * ψ y ∂μ := by
  let w : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ψ y)
  let ν : Measure X := (μ.withDensity w).map f
  have hw_meas : AEMeasurable w μ := hψ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hw_lt : ∀ᵐ y ∂μ, w y < ∞ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hqmp_w : QuasiMeasurePreserving f (μ.withDensity w) μ :=
    hqmp.mono_left (withDensity_absolutelyContinuous μ w)
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.map_apply_of_aemeasurable hqmp_w.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (lintegral_mono fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hψ_nonneg y)]).trans_lt hψ.hasFiniteIntegral⟩
  have hν_ac : ν ≪ μ := hqmp_w.absolutelyContinuous
  have hu_int : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν Set.univ))
  refine ⟨hu_int, fun β hβ ↦ ?_⟩
  have h1 : ∫ x, β x * (ν.rnDeriv μ x).toReal ∂μ = ∫ x, β x ∂ν := by
    have h_eq : (fun x ↦ (ν.rnDeriv μ x).toReal • β x) =
        fun x ↦ β x * (ν.rnDeriv μ x).toReal := funext fun _ ↦ by rw [smul_eq_mul, mul_comm]
    rw [← h_eq, ← integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv ν μ) (Measure.rnDeriv_lt_top ν μ),
      Measure.withDensity_rnDeriv_eq ν μ hν_ac]
  have h2 : ∫ x, β x ∂ν = ∫ y, β (f y) ∂(μ.withDensity w) :=
    integral_map hqmp_w.aemeasurable (hβ.aestronglyMeasurable.mono_ac hν_ac)
  have h3 : ∫ y, β (f y) ∂(μ.withDensity w) = ∫ y, β (f y) * ψ y ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_meas hw_lt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [w, smul_eq_mul, ENNReal.toReal_ofReal (hψ_nonneg y)]; ring
  exact h1.trans (h2.trans h3)

/-- Under any quasi-measure-preserving transformation $f$ on a finite measure space $(X, \mu)$,
`fpOp f μ` satisfies `MeasureTheory.IsTransferOperator`, generalizing the measure-preserving case
to non-singular maps. -/
theorem isTransferOperator_fpOp_of_qmp {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) :
    MeasureTheory.IsTransferOperator f μ (fpOp f μ) := by
  intro α hα
  let αp : X → ℝ := fun y ↦ max (α y) 0
  let αm : X → ℝ := fun y ↦ max (-α y) 0
  have hαp_int : Integrable αp μ := hα.sup (integrable_zero X ℝ μ)
  have hαm_int : Integrable αm μ := hα.neg.sup (integrable_zero X ℝ μ)
  have hp := rnDeriv_pushforward_duality_of_qmp hqmp hαp_int (fun _ ↦ le_max_right _ _)
  have hm := rnDeriv_pushforward_duality_of_qmp hqmp hαm_int (fun _ ↦ le_max_right _ _)
  refine ⟨hp.1.sub hm.1, fun β hβ ↦ ?_⟩
  have hβf : MemLp (β ∘ f) ∞ μ := memLp_top_comp_qmp hqmp hβ
  have hmul_p : Integrable (fun x ↦ β x *
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (αp y))).map f).rnDeriv μ x).toReal) μ :=
    memLp_one_iff_integrable.mp (hβ.mul (memLp_one_iff_integrable.mpr hp.1))
  have hmul_m : Integrable (fun x ↦ β x *
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (αm y))).map f).rnDeriv μ x).toReal) μ :=
    memLp_one_iff_integrable.mp (hβ.mul (memLp_one_iff_integrable.mpr hm.1))
  have hrhs_p : Integrable (fun y ↦ β (f y) * αp y) μ :=
    memLp_one_iff_integrable.mp (hβf.mul (memLp_one_iff_integrable.mpr hαp_int))
  have hrhs_m : Integrable (fun y ↦ β (f y) * αm y) μ :=
    memLp_one_iff_integrable.mp (hβf.mul (memLp_one_iff_integrable.mpr hαm_int))
  have hlhs_eq : ∫ x, β x * fpOp f μ α x ∂μ =
      ∫ x, β x * (((μ.withDensity (fun y ↦ ENNReal.ofReal (αp y))).map f).rnDeriv μ x).toReal ∂μ -
      ∫ x, β x *
        (((μ.withDensity (fun y ↦ ENNReal.ofReal (αm y))).map f).rnDeriv μ x).toReal ∂μ := by
    rw [← integral_sub hmul_p hmul_m]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [fpOp_apply, MeasureTheory.transferOperator_def, mul_sub]; rfl)
  have hrhs_eq : ∫ y, β (f y) * α y ∂μ =
      ∫ y, β (f y) * αp y ∂μ - ∫ y, β (f y) * αm y ∂μ := by
    rw [← integral_sub hrhs_p hrhs_m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    rcases le_total 0 (α y) with hy | hy
    · simp [αp, αm, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
    · simp [αp, αm, max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]
  rw [hlhs_eq, hrhs_eq, hp.2 β hβ, hm.2 β hβ]

/-- Duality pairing $\langle \beta, L[\alpha] \rangle = \langle L^\dagger[\beta], \alpha \rangle$
between the Frobenius–Perron and Koopman operators. -/
theorem integral_mul_fpOp {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {α β : X → ℝ}
    (hα : Integrable α μ) (hβ : MemLp β ∞ μ) :
    ∫ x, β x * fpOp f μ α x ∂μ = ∫ x, koopmanOp f β x * α x ∂μ :=
  (isTransferOperator_fpOp_of_qmp hqmp).integral_mul hα hβ

/-- Conservation of total integral (probability mass) under the Frobenius–Perron operator. -/
theorem integral_fpOp_eq {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {α : X → ℝ} (hα : Integrable α μ) :
    ∫ x, fpOp f μ α x ∂μ = ∫ x, α x ∂μ :=
  (isTransferOperator_fpOp_of_qmp hqmp).integral_eq hα

/-- Predicate asserting that $\rho$ is a normalized invariant probability density of $f$ with
respect to $\mu$: $\rho \ge 0$ a.e., $\rho \in L^1(\mu)$, $\int \rho\, d\mu = 1$, and
$L[\rho] = \rho$ a.e. -/
def IsInvariantDensity {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (ρ : X → ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 ≤ ρ x) ∧ Integrable ρ μ ∧ (∫ x, ρ x ∂μ = 1) ∧ (fpOp f μ ρ =ᵐ[μ] ρ)

/-- Definitional equation for `IsInvariantDensity`. -/
theorem isInvariantDensity_def {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (ρ : X → ℝ) :
    IsInvariantDensity f μ ρ =
      ((∀ᵐ x ∂μ, 0 ≤ ρ x) ∧ Integrable ρ μ ∧ (∫ x, ρ x ∂μ = 1) ∧ (fpOp f μ ρ =ᵐ[μ] ρ)) := by rfl

/-- Characterization of `IsInvariantDensity`. -/
theorem isInvariantDensity_iff {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    {ρ : X → ℝ} :
    IsInvariantDensity f μ ρ ↔
      (∀ᵐ x ∂μ, 0 ≤ ρ x) ∧ Integrable ρ μ ∧ (∫ x, ρ x ∂μ = 1) ∧ (fpOp f μ ρ =ᵐ[μ] ρ) := by rfl

/-- An invariant probability density $\rho$ defines a probability measure $\rho\, d\mu$. -/
theorem IsInvariantDensity.isProbabilityMeasure {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} {ρ : X → ℝ} (hρ : IsInvariantDensity f μ ρ) :
    IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  rcases hρ with ⟨hρ_nn, hρ_int, hρ_one, _⟩
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int hρ_nn, hρ_one, ENNReal.ofReal_one]

/-- An invariant density $\rho$ satisfying $L[\rho] = \rho$ a.e. makes the weighted measure
$\rho\, d\mu$ invariant under $f$. -/
theorem IsInvariantDensity.measurePreserving {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ)
    (hf : Measurable f) {ρ : X → ℝ} (hρ : IsInvariantDensity f μ ρ) :
    MeasurePreserving f (μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  rcases hρ with ⟨hρ_nn, hρ_int, _, hρ_fix⟩
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int.integrableOn (ae_restrict_of_ae hρ_nn),
    ← ofReal_integral_eq_lintegral_ofReal hρ_int.integrableOn (ae_restrict_of_ae hρ_nn),
    ← (isTransferOperator_fpOp_of_qmp hqmp).integral_set hf hρ_int hs]
  congr 1
  exact setIntegral_congr_ae hs (hρ_fix.mono fun _ hx _ ↦ hx)

private lemma integral_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    obtain ⟨hint_t, hsum_t⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hint_a := hf a (Finset.mem_insert_self a t)
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact ⟨hint_a.add hint_t, by rw [integral_add hint_a hint_t, Finset.sum_insert ha, hsum_t]⟩

private lemma intervalTransferOp_log_deriv_duality_and_integrable {N : ℕ} {f f' : ℝ → ℝ}
    {b : Fin (N + 1) → ℝ} (hd : Dynamics.IsPiecewiseMonotoneWith f b)
    (hf' : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), HasDerivAt f (f' y) y)
    (hf'0 : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), f' y ≠ 0)
    {α β : ℝ → ℝ} (hα : IntegrableOn α (Ico (0 : ℝ) 1))
    (hβ_meas : Measurable β) {C : ℝ} (hβ_bdd : ∀ x ∈ Ico (0 : ℝ) 1, |β x| ≤ C) :
    IntegrableOn (fun x ↦ β x * Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) α x)
        (Ico (0 : ℝ) 1) ∧
      ∫ x in Ico (0 : ℝ) 1,
          β x * Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) α x =
        ∫ y in Ico (0 : ℝ) 1, β (f y) * α y := by
  let φ : ℝ → ℝ := fun y ↦ -Real.log |f' y|
  let gBranch : Fin N → ℝ → ℝ := fun i z ↦
    β z * (Real.exp (φ (Dynamics.branchInv f b i z)) * α (Dynamics.branchInv f b i z))
  let hBranch : Fin N → ℝ → ℝ := fun i x ↦
    (Dynamics.openBranchImage f b i).indicator (gBranch i) x
  have hβf_int : IntegrableOn (fun y ↦ β (f y) * α y) (Ico (0 : ℝ) 1) := by
    have haesm : AEStronglyMeasurable (fun y ↦ β (f y)) (volume.restrict (Ico (0 : ℝ) 1)) :=
      (hβ_meas.comp hd.measurable_indicator_Ico).aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ico).mono fun y hy ↦ by
          simp [Function.comp_apply, indicator_of_mem hy])
    have hbnd : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), ‖β (f y)‖ ≤ C :=
      (ae_restrict_mem measurableSet_Ico).mono fun y hy ↦ hβ_bdd (f y) (hd.mapsTo_Ico hy)
    exact Integrable.bdd_mul hα haesm hbnd
  have hpoint : ∀ i : Fin N, ∀ y ∈ Dynamics.openBranch b i,
      |f' y| • gBranch i (f y) = β (f y) * α y := fun i y hy ↦ by
    have hpos : 0 < |f' y| := abs_pos.mpr (hf'0 i y (by rwa [← Dynamics.openBranch_def]))
    simp only [gBranch, φ, smul_eq_mul, hd.branchInv_left_inv i hy, Real.exp_neg,
      Real.exp_log hpos]
    field_simp [hpos.ne']
  have hBranch_int : ∀ i : Fin N, IntegrableOn (hBranch i) (Ico (0 : ℝ) 1) ∧
      ∫ x in Ico (0 : ℝ) 1, hBranch i x = ∫ y in Dynamics.branchAtom b i, β (f y) * α y := by
    intro i
    have hs : MeasurableSet (Dynamics.openBranch b i) := by
      rw [Dynamics.openBranch_def]; exact measurableSet_Ioo
    have hderiv : ∀ y ∈ Dynamics.openBranch b i,
        HasDerivWithinAt f (f' y) (Dynamics.openBranch b i) y := fun y hy ↦
      (hf' i y (by rwa [← Dynamics.openBranch_def])).hasDerivWithinAt
    have hint_smul : IntegrableOn (fun y ↦ |f' y| • gBranch i (f y)) (Dynamics.openBranch b i) :=
      (hβf_int.mono_set (hd.openBranch_subset_Ico i)).congr_fun
        (fun y hy ↦ (hpoint i y hy).symm) hs
    have hint_img : IntegrableOn (gBranch i) (Dynamics.openBranchImage f b i) := by
      rw [Dynamics.openBranchImage_def]
      exact (integrableOn_image_iff_integrableOn_abs_deriv_smul hs hderiv
        (hd.injOn_openBranch i) (gBranch i)).mpr hint_smul
    have himg_sub : Dynamics.openBranchImage f b i ⊆ Ico (0 : ℝ) 1 := by
      rw [Dynamics.openBranchImage_def]
      rintro _ ⟨y, hy, rfl⟩; exact hd.mapsTo_Ico (hd.openBranch_subset_Ico i hy)
    have hmeas_img := hd.measurableSet_openBranchImage i
    refine ⟨((integrable_indicator_iff hmeas_img).mpr hint_img).integrableOn, ?_⟩
    rw [show ∫ x in Ico (0 : ℝ) 1, hBranch i x =
        ∫ x in Dynamics.openBranchImage f b i, gBranch i x by
      rw [setIntegral_indicator hmeas_img, inter_eq_self_of_subset_right himg_sub]]
    rw [Dynamics.openBranchImage_def,
      integral_image_eq_integral_abs_deriv_smul hs hderiv (hd.injOn_openBranch i) (gBranch i),
      setIntegral_congr_fun hs (hpoint i), Dynamics.openBranch_def, Dynamics.branchAtom_def,
      setIntegral_congr_set Ioo_ae_eq_Ico]
  have hae_decomp :
      (fun x ↦ β x * Dynamics.intervalTransferOp f φ α x) =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
        fun x ↦ ∑ i : Fin N, hBranch i x := by
    have hae_not_bp : ∀ᵐ x : ℝ, ∀ i : Fin N, x ≠ f (b i.castSucc) :=
      eventually_all.mpr fun _ ↦ ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_of_ae hae_not_bp] with x hx
    rw [hd.intervalTransferOp_eq_ambient_branch_sum φ α x, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    have hzero : (∑ i : Fin N, β x * ({f (b i.castSucc)} : Set ℝ).indicator
        (fun _ ↦ Real.exp (φ (b i.castSucc)) * α (b i.castSucc)) x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [indicator_of_notMem (by simpa using hx i), mul_zero]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : x ∈ Dynamics.openBranchImage f b i <;>
      simp [hBranch, gBranch, hmem]
  have hsum := integral_finset_sum_fun Finset.univ (fun i _ ↦ (hBranch_int i).1)
  refine ⟨hsum.1.congr hae_decomp.symm, ?_⟩
  rw [integral_congr_ae hae_decomp, hsum.2]
  calc ∑ i : Fin N, ∫ x in Ico (0 : ℝ) 1, hBranch i x
      = ∑ i : Fin N, ∫ y in Dynamics.branchAtom b i, β (f y) * α y :=
        Finset.sum_congr rfl fun i _ ↦ (hBranch_int i).2
    _ = ∫ y in ⋃ i ∈ (Finset.univ : Finset (Fin N)), Dynamics.branchAtom b i, β (f y) * α y := by
        symm
        exact integral_biUnion_finset Finset.univ
          (fun i _ ↦ by rw [Dynamics.branchAtom_def]; exact measurableSet_Ico)
          (hd.pairwise_disjoint_branchAtom.set_pairwise _) fun i _ ↦
            hβf_int.mono_set (hd.branchAtom_subset_Ico i)
    _ = ∫ y in Ico (0 : ℝ) 1, β (f y) * α y := by simp [hd.iUnion_branchAtom]

/-- Piecewise-$C^1$ preimage branch-sum bridge on $[0, 1)$: for a piecewise strictly monotone
interval map $f$ with nonvanishing derivative $f'$ on each open monotonicity branch, the concrete
preimage sum $\sum_{z \in f^{-1}(x) \cap [0, 1)} \alpha(z) / |f'(z)|$ represented by
`Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) α` satisfies Frobenius–Perron duality
against bounded measurable observables. -/
theorem integral_mul_intervalTransferOp_log_deriv {N : ℕ} {f f' : ℝ → ℝ}
    {b : Fin (N + 1) → ℝ} (hd : Dynamics.IsPiecewiseMonotoneWith f b)
    (hf' : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), HasDerivAt f (f' y) y)
    (hf'0 : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), f' y ≠ 0)
    {α β : ℝ → ℝ} (hα : IntegrableOn α (Ico (0 : ℝ) 1))
    (hβ_meas : Measurable β) {C : ℝ} (hβ_bdd : ∀ x ∈ Ico (0 : ℝ) 1, |β x| ≤ C) :
    ∫ x in Ico (0 : ℝ) 1,
        β x * Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) α x =
      ∫ y in Ico (0 : ℝ) 1, β (f y) * α y :=
  (intervalTransferOp_log_deriv_duality_and_integrable hd hf' hf'0 hα hβ_meas hβ_bdd).2

/-- Lebesgue integrability of `Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) α` on
$[0, 1)$ for any piecewise strictly monotone $C^1$ interval map with nonvanishing branch
derivative. -/
theorem integrableOn_intervalTransferOp_log_deriv {N : ℕ} {f f' : ℝ → ℝ}
    {b : Fin (N + 1) → ℝ} (hd : Dynamics.IsPiecewiseMonotoneWith f b)
    (hf' : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), HasDerivAt f (f' y) y)
    (hf'0 : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), f' y ≠ 0)
    {α : ℝ → ℝ} (hα : IntegrableOn α (Ico (0 : ℝ) 1)) :
    IntegrableOn (Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) α) (Ico (0 : ℝ) 1) := by
  simpa using (intervalTransferOp_log_deriv_duality_and_integrable hd hf' hf'0 hα measurable_const
    (C := 1) (fun _ _ ↦ by norm_num : ∀ x ∈ Ico (0 : ℝ) 1, |(1 : ℝ)| ≤ 1)).1

/-- Any measurable piecewise strictly monotone $C^1$ interval map $f$ with nonvanishing derivative
on each open monotonicity branch is quasi-measure-preserving on `volume.restrict (Ico 0 1)`. -/
theorem quasiMeasurePreserving_of_isPiecewiseMonotoneWith {N : ℕ} {f f' : ℝ → ℝ}
    {b : Fin (N + 1) → ℝ} (hd : Dynamics.IsPiecewiseMonotoneWith f b) (hf_meas : Measurable f)
    (hf' : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), HasDerivAt f (f' y) y)
    (hf'0 : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), f' y ≠ 0) :
    QuasiMeasurePreserving f (volume.restrict (Ico (0 : ℝ) 1))
      (volume.restrict (Ico (0 : ℝ) 1)) := by
  let μ := volume.restrict (Ico (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  refine ⟨hf_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  let β : ℝ → ℝ := (s ∩ Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hβ_meas : Measurable β := measurable_const.indicator (hs.inter measurableSet_Ico)
  have hβ_bdd : ∀ x ∈ Ico (0 : ℝ) 1, |β x| ≤ 1 := fun x _ ↦ by
    simp only [β]; by_cases hx : x ∈ s ∩ Ico (0 : ℝ) 1 <;> simp [hx]
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ico (0 : ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Ico])
  have hdual := integral_mul_intervalTransferOp_log_deriv hd hf' hf'0 h1_int hβ_meas hβ_bdd
  have hlhs : ∫ x in Ico (0 : ℝ) 1,
      β x * Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) (fun _ ↦ 1) x = 0 := by
    have hcongr : (fun x ↦ β x *
          Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) (fun _ ↦ 1) x) =
        (s ∩ Ico (0 : ℝ) 1).indicator
          (Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) (fun _ ↦ 1)) := by
      ext x; by_cases hx : x ∈ s ∩ Ico (0 : ℝ) 1 <;> simp [β, hx]
    rw [hcongr, setIntegral_indicator (hs.inter measurableSet_Ico)]
    have hvol : volume (Ico (0 : ℝ) 1 ∩ (s ∩ Ico 0 1)) = 0 := by
      have heq : Ico (0 : ℝ) 1 ∩ (s ∩ Ico 0 1) = s ∩ Ico 0 1 := by ext x; simp
      rw [heq, ← Measure.restrict_apply hs]; exact hμs
    exact setIntegral_measure_zero _ hvol
  have hrhs : ∫ y in Ico (0 : ℝ) 1, β (f y) * 1 = (μ (f ⁻¹' s)).toReal := by
    have hcongr : EqOn (fun y ↦ β (f y) * (1 : ℝ)) ((f ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)))
        (Ico (0 : ℝ) 1) := fun y hy ↦ by
      have hfy : f y ∈ Ico (0 : ℝ) 1 := hd.mapsTo_Ico hy
      by_cases hys : f y ∈ s <;> simp [β, hys, hfy]
    rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_indicator (hf_meas hs),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply (hf_meas hs), inter_comm]
  have htoReal : (μ (f ⁻¹' s)).toReal = 0 := by linarith
  rw [Measure.map_apply hf_meas hs]
  exact (ENNReal.toReal_eq_zero_iff (μ (f ⁻¹' s))).mp htoReal |>.resolve_right
    (measure_ne_top μ (f ⁻¹' s))

private lemma ae_eq_of_integral_mul_bounded_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u₁ u₂ : X → ℝ} (hu₁ : Integrable u₁ μ) (hu₂ : Integrable u₂ μ)
    (hpair : ∀ β : X → ℝ, Measurable β → (∀ x, |β x| ≤ 1) →
      ∫ x, β x * u₁ x ∂μ = ∫ x, β x * u₂ x ∂μ) :
    u₁ =ᵐ[μ] u₂ := by
  have hd_int : Integrable (u₁ - u₂) μ := hu₁.sub hu₂
  let v := hd_int.aestronglyMeasurable.mk (u₁ - u₂)
  let β : X → ℝ := fun x ↦ if 0 ≤ v x then 1 else -1
  have hβ_meas : Measurable β := Measurable.ite
    (measurableSet_le measurable_const hd_int.aestronglyMeasurable.measurable_mk)
    measurable_const measurable_const
  have hβ_abs : ∀ x, |β x| ≤ 1 := fun x ↦ by simp only [β]; split_ifs <;> norm_num
  have hβ_bdd : MemLp β ∞ μ :=
    memLp_top_of_bound hβ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hβ_abs)
  have hmul₁ : Integrable (fun x ↦ β x * u₁ x) μ :=
    memLp_one_iff_integrable.mp (hβ_bdd.mul (memLp_one_iff_integrable.mpr hu₁))
  have hmul₂ : Integrable (fun x ↦ β x * u₂ x) μ :=
    memLp_one_iff_integrable.mp (hβ_bdd.mul (memLp_one_iff_integrable.mpr hu₂))
  have hzero : ∫ x, |u₁ x - u₂ x| ∂μ = 0 := by
    have hsub : ∫ x, β x * (u₁ x - u₂ x) ∂μ = 0 := by
      have heq : (fun x ↦ β x * (u₁ x - u₂ x)) = fun x ↦ β x * u₁ x - β x * u₂ x :=
        funext fun _ ↦ mul_sub _ _ _
      rw [heq, integral_sub hmul₁ hmul₂, hpair β hβ_meas hβ_abs, sub_self]
    rw [← hsub]
    refine integral_congr_ae (hd_int.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ ?_)
    dsimp only; have hx' : u₁ x - u₂ x = v x := hx
    rw [hx']; simp only [β]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h), neg_one_mul]
  have hae : (fun x ↦ |u₁ x - u₂ x|) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hd_int.abs).mp hzero
  exact hae.mono fun x hx ↦ sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- Almost-everywhere equality between the Radon–Nikodym Frobenius–Perron operator `fpOp` on
`volume.restrict (Ico 0 1)` and the preimage branch sum
$\sum_{z \in f^{-1}(x) \cap [0, 1)} \alpha(z) / |f'(z)|$ represented by
`Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) α`. -/
theorem fpOp_ae_eq_intervalTransferOp {N : ℕ} {f f' : ℝ → ℝ}
    {b : Fin (N + 1) → ℝ} (hd : Dynamics.IsPiecewiseMonotoneWith f b) (hf_meas : Measurable f)
    (hf' : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), HasDerivAt f (f' y) y)
    (hf'0 : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), f' y ≠ 0)
    {α : ℝ → ℝ} (hα : IntegrableOn α (Ico (0 : ℝ) 1)) :
    fpOp f (volume.restrict (Ico (0 : ℝ) 1)) α =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      Dynamics.intervalTransferOp f (fun y ↦ -Real.log |f' y|) α := by
  let μ := volume.restrict (Ico (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  have hqmp := quasiMeasurePreserving_of_isPiecewiseMonotoneWith hd hf_meas hf' hf'0
  refine ae_eq_of_integral_mul_bounded_eq ((isTransferOperator_fpOp_of_qmp hqmp).integrable hα)
    (integrableOn_intervalTransferOp_log_deriv hd hf' hf'0 hα) fun β hβ_meas hβ_abs ↦ ?_
  have hβ_bdd : MemLp β ∞ μ :=
    memLp_top_of_bound hβ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hβ_abs)
  rw [integral_mul_fpOp hqmp hα hβ_bdd,
    integral_mul_intervalTransferOp_log_deriv hd hf' hf'0 hα hβ_meas fun x _ ↦ hβ_abs x]
  rfl

/-! ### Section 2: Time-averaged observable, tilted operators, and duality -/

/-- The finite-time trajectory observable $N^{-1} \sum_{k=0}^{N-1} g(f^k(x))$, defined via the
canonical Birkhoff average `birkhoffAverage ℝ f g N x`. -/
noncomputable def timeAvgObservable {X : Type*} (f : X → X) (g : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  birkhoffAverage ℝ f g N x

/-- Unapplied definitional equation for `timeAvgObservable`. -/
theorem timeAvgObservable_def {X : Type*} (f : X → X) (g : X → ℝ) (N : ℕ) :
    timeAvgObservable f g N = birkhoffAverage ℝ f g N := by rfl

/-- Pointwise evaluation of `timeAvgObservable`. -/
theorem timeAvgObservable_apply {X : Type*} (f : X → X) (g : X → ℝ) (N : ℕ) (x : X) :
    timeAvgObservable f g N x = birkhoffAverage ℝ f g N x := by rfl

/-- Explicit finite-sum representation of `timeAvgObservable`. -/
theorem timeAvgObservable_eq_sum {X : Type*} (f : X → X) (g : X → ℝ) (N : ℕ) (x : X) :
    timeAvgObservable f g N x = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g ((f^[k]) x) := by
  simp [timeAvgObservable_apply, birkhoffAverage, birkhoffSum]

/-- Stationary expectation identity: under any $f$-invariant measure $\nu$, the ensemble average of
`timeAvgObservable f g N` for $N \ne 0$ equals the phase-space average $\int g\, d\nu$. -/
theorem integral_timeAvgObservable_eq {X : Type*} [MeasurableSpace X] {f : X → X} {ν : Measure X}
    (hf : MeasurePreserving f ν ν) {g : X → ℝ} (hg : Integrable g ν) {N : ℕ} (hN : N ≠ 0) :
    ∫ x, timeAvgObservable f g N x ∂ν = ∫ x, g x ∂ν := by
  have hsum := integral_finset_sum_fun (μ := ν) (Finset.range N) (f := fun k x ↦ g ((f^[k]) x))
    (fun k _ ↦ (hf.iterate k).integrable_comp_of_integrable hg)
  have hstep : ∀ k : ℕ, ∫ x, g ((f^[k]) x) ∂ν = ∫ x, g x ∂ν := fun k ↦ by
    have hmeas : AEStronglyMeasurable g (ν.map (f^[k])) := by
      rw [(hf.iterate k).map_eq]; exact hg.aestronglyMeasurable
    exact (integral_map (hf.iterate k).measurable.aemeasurable hmeas).symm.trans
      (by rw [(hf.iterate k).map_eq])
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [funext (timeAvgObservable_eq_sum f g N), integral_const_mul, hsum.2,
    Finset.sum_congr rfl fun k _ ↦ hstep k, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN']

/-- Exponential $s$-ensemble path weight $\exp(-s \sum_{k=0}^{N-1} g(f^k(x)))$ along an $N$-step
orbit starting at $x$. -/
noncomputable def tiltedPathWeight {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (N : ℕ)
    (x : X) : ℝ :=
  Real.exp (-s * ∑ k ∈ Finset.range N, g ((f^[k]) x))

/-- Unapplied definitional equation for `tiltedPathWeight`. -/
theorem tiltedPathWeight_def {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (N : ℕ) :
    tiltedPathWeight f g s N = fun x ↦ Real.exp (-s * ∑ k ∈ Finset.range N, g ((f^[k]) x)) := by
  rfl

/-- Pointwise evaluation of `tiltedPathWeight`. -/
theorem tiltedPathWeight_apply {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (N : ℕ)
    (x : X) :
    tiltedPathWeight f g s N x = Real.exp (-s * ∑ k ∈ Finset.range N, g ((f^[k]) x)) := by rfl

/-- Zero-horizon path weight equals $1$. -/
theorem tiltedPathWeight_zero {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (x : X) :
    tiltedPathWeight f g s 0 x = 1 := by simp [tiltedPathWeight_apply]

/-- One-step cocycle factorization of `tiltedPathWeight`. -/
theorem tiltedPathWeight_succ {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (N : ℕ) (x : X) :
    tiltedPathWeight f g s (N + 1) x =
      Real.exp (-s * g x) * tiltedPathWeight f g s N (f x) := by
  simp only [tiltedPathWeight_apply, Finset.sum_range_succ', Function.iterate_zero_apply,
    Function.iterate_succ_apply]
  rw [← Real.exp_add]; congr 1; ring

/-- Additive cocycle factorization of `tiltedPathWeight` over horizon $M + N$. -/
theorem tiltedPathWeight_add {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (M N : ℕ) (x : X) :
    tiltedPathWeight f g s (M + N) x =
      tiltedPathWeight f g s M x * tiltedPathWeight f g s N ((f^[M]) x) := by
  simp only [tiltedPathWeight_apply, Finset.sum_range_add]
  have hshift : (∑ k ∈ Finset.range N, g ((f^[M + k]) x)) =
      ∑ k ∈ Finset.range N, g ((f^[k]) ((f^[M]) x)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [add_comm M k, Function.iterate_add_apply]
  rw [hshift, ← Real.exp_add]; congr 1; ring

/-- Strict positivity of `tiltedPathWeight`. -/
theorem tiltedPathWeight_pos {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (N : ℕ) (x : X) :
    0 < tiltedPathWeight f g s N x := Real.exp_pos _

/-- Relation between `tiltedPathWeight` and `timeAvgObservable` for positive horizon $N \ne 0$. -/
theorem tiltedPathWeight_eq_exp_timeAvgObservable {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ)
    {N : ℕ} (hN : N ≠ 0) (x : X) :
    tiltedPathWeight f g s N x = Real.exp (-s * (N : ℝ) * timeAvgObservable f g N x) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [tiltedPathWeight_apply, timeAvgObservable_eq_sum]; congr 1; field_simp [hN']

/-- The tilted Frobenius–Perron operator $L_s[\alpha] = L[y \mapsto e^{-s g(y)} \alpha(y)]$. -/
noncomputable def tiltedFPOp {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (s : ℝ) (α : X → ℝ) : X → ℝ :=
  fpOp f μ (fun y ↦ Real.exp (-s * g y) * α y)

/-- Unapplied definitional equation for `tiltedFPOp`. -/
theorem tiltedFPOp_def {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (s : ℝ) (α : X → ℝ) :
    tiltedFPOp f μ g s α = fpOp f μ (fun y ↦ Real.exp (-s * g y) * α y) := by rfl

/-- Pointwise evaluation of `tiltedFPOp`. -/
theorem tiltedFPOp_apply {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (s : ℝ) (α : X → ℝ) (x : X) :
    tiltedFPOp f μ g s α x = fpOp f μ (fun y ↦ Real.exp (-s * g y) * α y) x := by rfl

/-- The tilted adjoint (Koopman) operator $L_s^\dagger[\beta](x) = e^{-s g(x)} \beta(f(x))$. -/
noncomputable def tiltedKoopmanOp {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ)
    (β : X → ℝ) (x : X) : ℝ :=
  Real.exp (-s * g x) * β (f x)

/-- Unapplied definitional equation for `tiltedKoopmanOp`. -/
theorem tiltedKoopmanOp_def {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (β : X → ℝ) :
    tiltedKoopmanOp f g s β = fun x ↦ Real.exp (-s * g x) * β (f x) := by rfl

/-- Pointwise evaluation of `tiltedKoopmanOp`. -/
theorem tiltedKoopmanOp_apply {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (β : X → ℝ)
    (x : X) :
    tiltedKoopmanOp f g s β x = Real.exp (-s * g x) * β (f x) := by rfl

/-- At zero biasing field $s = 0$, the tilted Frobenius–Perron operator reduces to `fpOp`. -/
theorem tiltedFPOp_zero {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g α : X → ℝ) :
    tiltedFPOp f μ g 0 α = fpOp f μ α := by simp [tiltedFPOp_def]

/-- At zero biasing field $s = 0$, the tilted Koopman operator reduces to `koopmanOp`. -/
theorem tiltedKoopmanOp_zero {X : Type*} (f : X → X) (g β : X → ℝ) :
    tiltedKoopmanOp f g 0 β = koopmanOp f β := by
  ext x; simp [tiltedKoopmanOp_apply, koopmanOp_apply]

/-- Action of the tilted Koopman operator on the constant unit observable. -/
theorem tiltedKoopmanOp_one {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (x : X) :
    tiltedKoopmanOp f g s (fun _ ↦ 1) x = Real.exp (-s * g x) := by
  simp [tiltedKoopmanOp_apply]

private lemma memLp_top_exp_neg_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : MemLp g ∞ μ) (s : ℝ) :
    MemLp (fun y ↦ Real.exp (-s * g y)) ∞ μ := by
  have hmeas : AEStronglyMeasurable (fun y ↦ Real.exp (-s * g y)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hg.aestronglyMeasurable
  have hlt : eLpNormEssSup g μ < ∞ := by
    have h := hg.eLpNorm_lt_top; rwa [eLpNorm_exponent_top hg.aestronglyMeasurable] at h
  refine memLp_top_of_bound hmeas (Real.exp (|s| * (eLpNormEssSup g μ).toReal)) ?_
  filter_upwards [eNorm_ae_le_eLpNormEssSup g μ] with y hy
  have hgy : |g y| ≤ (eLpNormEssSup g μ).toReal := by
    rwa [← ENNReal.ofReal_le_iff_le_toReal hlt.ne, ← Real.eNorm_eq_ofReal_abs]
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr ?_
  calc -s * g y ≤ |-s * g y| := le_abs_self _
    _ = |s| * |g y| := by rw [abs_mul, abs_neg]
    _ ≤ |s| * (eLpNormEssSup g μ).toReal := mul_le_mul_of_nonneg_left hgy (abs_nonneg s)

/-- Almost-everywhere equality between `tiltedFPOp` on `volume.restrict (Ico 0 1)` and the tilted
preimage branch sum $\sum_{z \in f^{-1}(x) \cap [0, 1)} e^{-s g(z)} \alpha(z) / |f'(z)|$
represented by `Dynamics.intervalTransferOp f (fun z ↦ -s * g z - Real.log |f' z|) α`. -/
theorem tiltedFPOp_ae_eq_intervalTransferOp {N : ℕ} {f f' : ℝ → ℝ}
    {b : Fin (N + 1) → ℝ} (hd : Dynamics.IsPiecewiseMonotoneWith f b) (hf_meas : Measurable f)
    (hf' : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), HasDerivAt f (f' y) y)
    (hf'0 : ∀ i : Fin N, ∀ y ∈ Ioo (b i.castSucc) (b i.succ), f' y ≠ 0)
    {g α : ℝ → ℝ} (hg : MemLp g ∞ (volume.restrict (Ico (0 : ℝ) 1)))
    (hα : IntegrableOn α (Ico (0 : ℝ) 1)) (s : ℝ) :
    tiltedFPOp f (volume.restrict (Ico (0 : ℝ) 1)) g s α =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      Dynamics.intervalTransferOp f (fun z ↦ -s * g z - Real.log |f' z|) α := by
  have hprod : IntegrableOn (fun y ↦ Real.exp (-s * g y) * α y) (Ico (0 : ℝ) 1) :=
    memLp_one_iff_integrable.mp
      ((memLp_top_exp_neg_mul hg s).mul (memLp_one_iff_integrable.mpr hα))
  refine (fpOp_ae_eq_intervalTransferOp hd hf_meas hf' hf'0 hprod).trans
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Dynamics.intervalTransferOp_def]
  refine finsum_congr fun y ↦ finsum_congr fun _ ↦ ?_
  rw [show -s * g y - Real.log |f' y| = -Real.log |f' y| + -s * g y by ring, Real.exp_add]
  ring

/-- Integrability of `tiltedFPOp` on $L^1(\mu)$ for bounded measurable observable $g$. -/
theorem integrable_tiltedFPOp {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g α : X → ℝ}
    (hg : MemLp g ∞ μ) (hα : Integrable α μ) (s : ℝ) :
    Integrable (tiltedFPOp f μ g s α) μ := by
  have hprod : Integrable (fun y ↦ Real.exp (-s * g y) * α y) μ :=
    memLp_one_iff_integrable.mp
      ((memLp_top_exp_neg_mul hg s).mul (memLp_one_iff_integrable.mpr hα))
  exact (isTransferOperator_fpOp_of_qmp hqmp).integrable hprod

/-- Iterated integrability of `tiltedFPOp` on $L^1(\mu)$. -/
theorem integrable_iterate_tiltedFPOp {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g α : X → ℝ}
    (hg : MemLp g ∞ μ) (hα : Integrable α μ) (s : ℝ) (N : ℕ) :
    Integrable ((tiltedFPOp f μ g s)^[N] α) μ := by
  induction N with
  | zero => simpa using hα
  | succ k ih => rw [Function.iterate_succ_apply']; exact integrable_tiltedFPOp hqmp hg ih s

/-- $L^\infty(\mu)$ boundedness of `tiltedKoopmanOp` under a quasi-measure-preserving map and
bounded observable $g$. -/
theorem memLp_top_tiltedKoopmanOp {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} (hqmp : QuasiMeasurePreserving f μ μ) {g β : X → ℝ}
    (hg : MemLp g ∞ μ) (hβ : MemLp β ∞ μ) (s : ℝ) :
    MemLp (tiltedKoopmanOp f g s β) ∞ μ :=
  (memLp_top_exp_neg_mul hg s).mul (memLp_top_comp_qmp hqmp hβ)

/-- Iterated $L^\infty(\mu)$ boundedness of `tiltedKoopmanOp`. -/
theorem memLp_top_iterate_tiltedKoopmanOp {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} (hqmp : QuasiMeasurePreserving f μ μ) {g β : X → ℝ}
    (hg : MemLp g ∞ μ) (hβ : MemLp β ∞ μ) (s : ℝ) (N : ℕ) :
    MemLp ((tiltedKoopmanOp f g s)^[N] β) ∞ μ := by
  induction N with
  | zero => simpa using hβ
  | succ k ih => rw [Function.iterate_succ_apply']; exact memLp_top_tiltedKoopmanOp hqmp hg ih s

/-- Duality pairing $\langle \beta, L_s[\alpha] \rangle =
\langle L_s^\dagger[\beta], \alpha \rangle$ between the tilted Frobenius–Perron and tilted Koopman
operators. -/
theorem integral_mul_tiltedFPOp {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g α β : X → ℝ}
    (hg : MemLp g ∞ μ) (hα : Integrable α μ) (hβ : MemLp β ∞ μ) (s : ℝ) :
    ∫ x, β x * tiltedFPOp f μ g s α x ∂μ = ∫ x, tiltedKoopmanOp f g s β x * α x ∂μ := by
  have hprod : Integrable (fun y ↦ Real.exp (-s * g y) * α y) μ :=
    memLp_one_iff_integrable.mp
      ((memLp_top_exp_neg_mul hg s).mul (memLp_one_iff_integrable.mpr hα))
  rw [tiltedFPOp_def, integral_mul_fpOp hqmp hprod hβ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp only [koopmanOp_apply, tiltedKoopmanOp_apply]; ring)

/-- Pointwise $N$-step iterate formula for `tiltedKoopmanOp` via `tiltedPathWeight`. -/
theorem tiltedKoopmanOp_iterate {X : Type*} (f : X → X) (g : X → ℝ) (s : ℝ) (N : ℕ)
    (β : X → ℝ) (x : X) :
    (tiltedKoopmanOp f g s)^[N] β x = tiltedPathWeight f g s N x * β ((f^[N]) x) := by
  induction N generalizing x with
  | zero => simp [tiltedPathWeight_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', tiltedKoopmanOp_apply, ih (f x), tiltedPathWeight_succ,
      Function.iterate_succ_apply]
    ring

/-- Iterated duality pairing $\langle \beta, L_s^N[\alpha] \rangle =
\langle (L_s^\dagger)^N[\beta], \alpha \rangle$. -/
theorem integral_mul_iterate_tiltedFPOp {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g α β : X → ℝ}
    (hg : MemLp g ∞ μ) (hα : Integrable α μ) (hβ : MemLp β ∞ μ) (s : ℝ) (N : ℕ) :
    ∫ x, β x * (tiltedFPOp f μ g s)^[N] α x ∂μ =
      ∫ x, (tiltedKoopmanOp f g s)^[N] β x * α x ∂μ := by
  induction N generalizing β with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      integral_mul_tiltedFPOp hqmp hg (integrable_iterate_tiltedFPOp hqmp hg hα s k) hβ s,
      ih (memLp_top_tiltedKoopmanOp hqmp hg hβ s)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [Function.iterate_succ_apply])

/-- Total integral of the $N$-th iterate of `tiltedFPOp` equals the $s$-ensemble path-weighted
expectation of the initial density $\alpha$. -/
theorem integral_iterate_tiltedFPOp_eq {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g α : X → ℝ}
    (hg : MemLp g ∞ μ) (hα : Integrable α μ) (s : ℝ) (N : ℕ) :
    ∫ x, (tiltedFPOp f μ g s)^[N] α x ∂μ = ∫ x, tiltedPathWeight f g s N x * α x ∂μ := by
  simpa [tiltedKoopmanOp_iterate] using
    integral_mul_iterate_tiltedFPOp hqmp hg hα (memLp_top_const (1 : ℝ)) s N

/-- Almost-everywhere congruence for `tiltedFPOp` on $L^1(\mu)$. -/
theorem tiltedFPOp_ae_eq_of_ae_eq {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g α₁ α₂ : X → ℝ}
    (hg : MemLp g ∞ μ) (hα₁ : Integrable α₁ μ) (hae : α₁ =ᵐ[μ] α₂) (s : ℝ) :
    tiltedFPOp f μ g s α₁ =ᵐ[μ] tiltedFPOp f μ g s α₂ := by
  have hprod : Integrable (fun y ↦ Real.exp (-s * g y) * α₁ y) μ :=
    memLp_one_iff_integrable.mp
      ((memLp_top_exp_neg_mul hg s).mul (memLp_one_iff_integrable.mpr hα₁))
  exact (isTransferOperator_fpOp_of_qmp hqmp).ae_eq_of_ae_eq hprod
    (hae.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Almost-everywhere scalar homogeneity of `tiltedFPOp` on $L^1(\mu)$. -/
theorem tiltedFPOp_ae_smul {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g α : X → ℝ}
    (hg : MemLp g ∞ μ) (hα : Integrable α μ) (s c : ℝ) :
    tiltedFPOp f μ g s (c • α) =ᵐ[μ] c • tiltedFPOp f μ g s α := by
  have hprod : Integrable (fun y ↦ Real.exp (-s * g y) * α y) μ :=
    memLp_one_iff_integrable.mp
      ((memLp_top_exp_neg_mul hg s).mul (memLp_one_iff_integrable.mpr hα))
  have heq : (fun y ↦ Real.exp (-s * g y) * (c • α) y) =
      c • fun y ↦ Real.exp (-s * g y) * α y := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [tiltedFPOp_def, heq]
  exact (isTransferOperator_fpOp_of_qmp hqmp).ae_smul c hprod

end Papers.arxiv_2304_13754
