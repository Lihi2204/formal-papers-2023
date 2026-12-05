module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangfeng Wang, Hongteng Xu, Moyi Yang,
   "Decentralized Entropic Optimal Transport for Distributed Distribution Comparison",
   arXiv:2301.12065, https://arxiv.org/abs/2301.12065. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12065.ApproxError
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.OptimalTransport.Entropic.SchroedingerSystem

/-!
# Unconditional Protocol-Mismatch Repair for Theorem 1 (`thm:approx_error`)

Constructs bounded measurable optimal dual potentials for density-ratio bounded communication
protocols via `TauCeti.exists_isCoupling_withDensity_exp_add`, and derives an explicit,
unconditional protocol-mismatch error bound repairing Theorem 1 (`thm:approx_error`,
`main.tex:760-768`) of Wang, Xu, and Yang (`arXiv:2301.12065`) for every communication protocol `E`
when the cost is bounded (`0 ≤ c ≤ B`) and the storage protocol is strictly positive
(`0 < m₀ ≤ p_i q_j`).

## Main results

* `densityRatioDualLowerBound`, `exists_optimal_potentials_of_density_ratio`: existence of bounded
  measurable optimal potentials attaining `surrogateEOT c ε E μ γ` with explicit pointwise bounds
  on every local dual value whenever `κ r_i s_j ≤ E_{ij} ≤ Λ r_i s_j`.
* `protocolErrorConst`, `approx_error_repaired`, `approx_error_repaired_literal`:
  `|W̃_ε(μ, γ) - W_ε(μ, γ)| ≤ protocolErrorConst B ε m₀ · σ` for every `IsCommProtocol E`.
* `approx_error_repaired_nonvacuity`: concrete 2-agent non-degenerate joint-hypothesis witness.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2301_12065

private theorem measure_finset_sum_apply'' {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (ν : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Auxiliary: if `a • ν ≤ ρ` and `ρ ≤ b • ν` for finite measures, then `a ≤ ρ.rnDeriv ν ≤ b`
almost everywhere with respect to `ν`. -/
private theorem ae_rnDeriv_mem_Icc {α : Type*} [MeasurableSpace α]
    {ρ ν : Measure α} [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {a b : ℝ≥0∞} (hlow : a • ν ≤ ρ) (hhigh : ρ ≤ b • ν) :
    ∀ᵐ z ∂ν, a ≤ ρ.rnDeriv ν z ∧ ρ.rnDeriv ν z ≤ b := by
  have hac : ρ ≪ ν := Measure.absolutelyContinuous_of_le_smul hhigh
  have hwd : ∀ s : Set α, MeasurableSet s → ∫⁻ z in s, ρ.rnDeriv ν z ∂ν = ρ s := fun s hs ↦ by
    rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq ρ ν hac]
  have h1 : (fun _ ↦ a) ≤ᵐ[ν] ρ.rnDeriv ν :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ ↦ by
      rw [setLIntegral_const, hwd s hs]
      exact hlow s
  have h2 : ρ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ b :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ρ.measurable_rnDeriv ν) fun s hs _ ↦ by
      rw [setLIntegral_const, hwd s hs]
      exact hhigh s
  exact h1.and h2

/-- Explicit local dual lower-bound constant for density-ratio bounded protocols
`κ r_i s_j ≤ E_{ij} ≤ Λ r_i s_j`. -/
def densityRatioDualLowerBound (B ε κ Λ : ℝ) : ℝ :=
  -(B + ε * Real.log (Λ ^ 2 / κ) + ε * ((Λ / κ ^ 2) * Real.exp (2 * B / ε)))

/-- Formula for `densityRatioDualLowerBound`. -/
theorem densityRatioDualLowerBound_eq (B ε κ Λ : ℝ) :
    densityRatioDualLowerBound B ε κ Λ =
      -(B + ε * Real.log (Λ ^ 2 / κ) + ε * ((Λ / κ ^ 2) * Real.exp (2 * B / ε))) :=
  (rfl)

/-- Auxiliary: if `π = (μ'.prod γ').withDensity (exp(φ₁ + ψ₁ + g))` is a coupling of probability
measures `μ'` and `γ'` with `∫ exp(ψ₁) dγ' = 1` and `log κ - B / ε ≤ g ≤ log Λ`, then
`-log Λ ≤ φ₁ ≤ B / ε - log κ` `μ'`-a.e. and `|ψ₁| ≤ B / ε + log(Λ / κ)` `γ'`-a.e. -/
private theorem ae_bounds_of_coupling_withDensity {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ' : Measure X} {γ' : Measure Y} [IsProbabilityMeasure μ'] [IsProbabilityMeasure γ']
    {φ₁ : X → ℝ} {ψ₁ : Y → ℝ} {g : X × Y → ℝ}
    (hφ₁m : Measurable φ₁) (hψ₁m : Measurable ψ₁) (hg_meas : Measurable g)
    {B ε κ Λ : ℝ} (hκ : 0 < κ) (hΛ : 0 < Λ)
    (hg_low : ∀ z, Real.log κ - B / ε ≤ g z) (hg_high : ∀ z, g z ≤ Real.log Λ)
    (hψ₁_lint : ∫⁻ y, ENNReal.ofReal (Real.exp (ψ₁ y)) ∂γ' = 1)
    (hπ_coup : TauCeti.IsCoupling
      ((μ'.prod γ').withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ₁ z.1 + ψ₁ z.2 + g z)))
      μ' γ') :
    (∀ᵐ x ∂μ', -Real.log Λ ≤ φ₁ x ∧ φ₁ x ≤ B / ε - Real.log κ) ∧
    (∀ᵐ y ∂γ', -(B / ε + Real.log (Λ / κ)) ≤ ψ₁ y ∧ ψ₁ y ≤ B / ε + Real.log (Λ / κ)) := by
  let π := (μ'.prod γ').withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ₁ z.1 + ψ₁ z.2 + g z))
  have hmeas_d : Measurable fun z : X × Y ↦ ENNReal.ofReal (Real.exp (φ₁ z.1 + ψ₁ z.2 + g z)) :=
    (Real.measurable_exp.comp
      (((hφ₁m.comp measurable_fst).add (hψ₁m.comp measurable_snd)).add hg_meas)).ennreal_ofReal
  -- Step 1: First marginal yields a.e. bounds on `φ₁`.
  have hφ₁_ae : ∀ᵐ x ∂μ', -Real.log Λ ≤ φ₁ x ∧ φ₁ x ≤ B / ε - Real.log κ := by
    have hmar : ∀ s : Set X, MeasurableSet s →
        ∫⁻ x in s, (∫⁻ y, ENNReal.ofReal (Real.exp (φ₁ x + ψ₁ y + g (x, y))) ∂γ') ∂μ' = μ' s := by
      intro s hs
      have h1 : π (Prod.fst ⁻¹' s) = μ' s := by
        rw [← Measure.map_apply measurable_fst hs]
        exact hπ_coup.fst_eq ▸ rfl
      rw [← h1]
      simp only [π, withDensity_apply _ (measurable_fst hs)]
      rw [← lintegral_indicator (measurable_fst hs),
        lintegral_prod _ (hmeas_d.indicator (measurable_fst hs)).aemeasurable,
        ← lintegral_indicator hs]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ s <;> simp [hx]
    have hslice : (fun x ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (φ₁ x + ψ₁ y + g (x, y))) ∂γ') =ᵐ[μ']
        fun _ ↦ (1 : ℝ≥0∞) := by
      have hm1 : Measurable fun x ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (φ₁ x + ψ₁ y + g (x, y))) ∂γ' :=
        hmeas_d.lintegral_prod_right'
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm1 measurable_const
        fun s hs _ ↦ ?_
      rw [hmar s hs, setLIntegral_const, one_mul]
    filter_upwards [hslice] with x hx
    have hfact : ∫⁻ y, ENNReal.ofReal (Real.exp (φ₁ x + ψ₁ y + g (x, y))) ∂γ' =
        ENNReal.ofReal (Real.exp (φ₁ x)) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (ψ₁ y + g (x, y))) ∂γ' := by
      have hmg : Measurable fun y ↦ ENNReal.ofReal (Real.exp (ψ₁ y + g (x, y))) :=
        (Real.measurable_exp.comp
          (hψ₁m.add (hg_meas.comp (measurable_const.prodMk measurable_id)))).ennreal_ofReal
      rw [← lintegral_const_mul _ hmg]
      refine lintegral_congr fun y ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_assoc]
    have hlow_int : ENNReal.ofReal (κ * Real.exp (-B / ε)) ≤
        ∫⁻ y, ENNReal.ofReal (Real.exp (ψ₁ y + g (x, y))) ∂γ' := by
      calc ENNReal.ofReal (κ * Real.exp (-B / ε))
          = ENNReal.ofReal (κ * Real.exp (-B / ε)) *
              ∫⁻ y, ENNReal.ofReal (Real.exp (ψ₁ y)) ∂γ' := by rw [hψ₁_lint, mul_one]
        _ = ∫⁻ y, ENNReal.ofReal (κ * Real.exp (-B / ε)) *
              ENNReal.ofReal (Real.exp (ψ₁ y)) ∂γ' :=
            (lintegral_const_mul _ (Real.measurable_exp.comp hψ₁m).ennreal_ofReal).symm
        _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (ψ₁ y + g (x, y))) ∂γ' := by
            refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hge : κ * Real.exp (-B / ε) ≤ Real.exp (g (x, y)) := by
              rw [← Real.exp_log hκ, ← Real.exp_add, Real.exp_le_exp]
              have : Real.log κ + -B / ε = Real.log κ - B / ε := by ring
              linarith [hg_low (x, y), this]
            rw [Real.exp_add, mul_comm (Real.exp (ψ₁ y))]
            exact mul_le_mul_of_nonneg_right hge (Real.exp_pos _).le
    have hhigh_int : ∫⁻ y, ENNReal.ofReal (Real.exp (ψ₁ y + g (x, y))) ∂γ' ≤
        ENNReal.ofReal Λ := by
      calc ∫⁻ y, ENNReal.ofReal (Real.exp (ψ₁ y + g (x, y))) ∂γ'
          ≤ ∫⁻ y, ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ψ₁ y)) ∂γ' := by
            refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_mul hΛ.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : Real.exp (g (x, y)) ≤ Λ := by
              rw [← Real.exp_log hΛ, Real.exp_le_exp]; exact hg_high (x, y)
            rw [Real.exp_add, mul_comm (Real.exp (ψ₁ y))]
            exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = ENNReal.ofReal Λ * ∫⁻ y, ENNReal.ofReal (Real.exp (ψ₁ y)) ∂γ' :=
            lintegral_const_mul _ (Real.measurable_exp.comp hψ₁m).ennreal_ofReal
        _ = ENNReal.ofReal Λ := by rw [hψ₁_lint, mul_one]
    constructor
    · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (φ₁ x) * Λ) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hx, hfact]
        gcongr
      have h2 : 1 ≤ Real.exp (φ₁ x) * Λ :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using h1)
      have h3 : Real.exp (-Real.log Λ) ≤ Real.exp (φ₁ x) := by
        rw [Real.exp_neg, Real.exp_log hΛ]
        exact (inv_le_iff_one_le_mul₀' hΛ).mpr (by linarith)
      exact Real.exp_le_exp.mp h3
    · have h1 : ENNReal.ofReal (Real.exp (φ₁ x) * (κ * Real.exp (-B / ε))) ≤ 1 := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hx, hfact]
        gcongr
      have h2 : Real.exp (φ₁ x) * (κ * Real.exp (-B / ε)) ≤ 1 :=
        (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using h1)
      have h3 : Real.exp (φ₁ x) ≤ Real.exp (B / ε - Real.log κ) := by
        rw [Real.exp_sub, Real.exp_log hκ, le_div_iff₀ hκ]
        have hpos : 0 < Real.exp (B / ε) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right h2 hpos.le
        have hcancel : Real.exp (-B / ε) * Real.exp (B / ε) = 1 := by
          rw [← Real.exp_add, show -B / ε + B / ε = 0 by ring, Real.exp_zero]
        nlinarith [hmul, hcancel]
      exact Real.exp_le_exp.mp h3
  -- Step 2: Second marginal yields a.e. bounds on `ψ₁`.
  have hφ₁_lint_low : ENNReal.ofReal Λ⁻¹ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x)) ∂μ' := by
    calc ENNReal.ofReal Λ⁻¹ = ∫⁻ _, ENNReal.ofReal Λ⁻¹ ∂μ' := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x)) ∂μ' := by
          refine lintegral_mono_ae (hφ₁_ae.mono fun x hx ↦ ?_)
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_log hΛ, ← Real.exp_neg, Real.exp_le_exp]
          exact hx.1
  have hφ₁_lint_high : ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x)) ∂μ' ≤
      ENNReal.ofReal (κ⁻¹ * Real.exp (B / ε)) := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x)) ∂μ'
        ≤ ∫⁻ _, ENNReal.ofReal (κ⁻¹ * Real.exp (B / ε)) ∂μ' := by
          refine lintegral_mono_ae (hφ₁_ae.mono fun x hx ↦ ?_)
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_log hκ, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
          linarith [hx.2]
      _ = ENNReal.ofReal (κ⁻¹ * Real.exp (B / ε)) := by simp
  have hψ₁_ae : ∀ᵐ y ∂γ',
      -(B / ε + Real.log (Λ / κ)) ≤ ψ₁ y ∧ ψ₁ y ≤ B / ε + Real.log (Λ / κ) := by
    have hmar : ∀ t : Set Y, MeasurableSet t →
        ∫⁻ y in t, (∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x + ψ₁ y + g (x, y))) ∂μ') ∂γ' = γ' t := by
      intro t ht
      have h1 : π (Prod.snd ⁻¹' t) = γ' t := by
        rw [← Measure.map_apply measurable_snd ht]
        exact hπ_coup.snd_eq ▸ rfl
      rw [← h1]
      simp only [π, withDensity_apply _ (measurable_snd ht)]
      rw [← lintegral_indicator (measurable_snd ht),
        lintegral_prod_symm _ (hmeas_d.indicator (measurable_snd ht)).aemeasurable,
        ← lintegral_indicator ht]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ t <;> simp [hy]
    have hslice : (fun y ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x + ψ₁ y + g (x, y))) ∂μ') =ᵐ[γ']
        fun _ ↦ (1 : ℝ≥0∞) := by
      have hm1 : Measurable fun y ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x + ψ₁ y + g (x, y))) ∂μ' :=
        hmeas_d.lintegral_prod_left'
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm1 measurable_const
        fun t ht _ ↦ ?_
      rw [hmar t ht, setLIntegral_const, one_mul]
    filter_upwards [hslice] with y hy
    have hfact : ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x + ψ₁ y + g (x, y))) ∂μ' =
        ENNReal.ofReal (Real.exp (ψ₁ y)) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x + g (x, y))) ∂μ' := by
      have hmg : Measurable fun x ↦ ENNReal.ofReal (Real.exp (φ₁ x + g (x, y))) :=
        (Real.measurable_exp.comp
          (hφ₁m.add (hg_meas.comp (measurable_id.prodMk measurable_const)))).ennreal_ofReal
      rw [← lintegral_const_mul _ hmg]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    have hlow_int : ENNReal.ofReal ((κ / Λ) * Real.exp (-B / ε)) ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x + g (x, y))) ∂μ' := by
      calc ENNReal.ofReal ((κ / Λ) * Real.exp (-B / ε))
          = ENNReal.ofReal (κ * Real.exp (-B / ε)) * ENNReal.ofReal Λ⁻¹ := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (κ * Real.exp (-B / ε)) *
              ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x)) ∂μ' := by gcongr
        _ = ∫⁻ x, ENNReal.ofReal (κ * Real.exp (-B / ε)) *
              ENNReal.ofReal (Real.exp (φ₁ x)) ∂μ' :=
            (lintegral_const_mul _ (Real.measurable_exp.comp hφ₁m).ennreal_ofReal).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x + g (x, y))) ∂μ' := by
            refine lintegral_mono fun x ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hge : κ * Real.exp (-B / ε) ≤ Real.exp (g (x, y)) := by
              rw [← Real.exp_log hκ, ← Real.exp_add, Real.exp_le_exp]
              have : Real.log κ + -B / ε = Real.log κ - B / ε := by ring
              linarith [hg_low (x, y), this]
            rw [Real.exp_add, mul_comm (Real.exp (φ₁ x))]
            exact mul_le_mul_of_nonneg_right hge (Real.exp_pos _).le
    have hhigh_int : ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x + g (x, y))) ∂μ' ≤
        ENNReal.ofReal ((Λ / κ) * Real.exp (B / ε)) := by
      calc ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x + g (x, y))) ∂μ'
          ≤ ∫⁻ x, ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (φ₁ x)) ∂μ' := by
            refine lintegral_mono fun x ↦ ?_
            rw [← ENNReal.ofReal_mul hΛ.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : Real.exp (g (x, y)) ≤ Λ := by
              rw [← Real.exp_log hΛ, Real.exp_le_exp]; exact hg_high (x, y)
            rw [Real.exp_add, mul_comm (Real.exp (φ₁ x))]
            exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = ENNReal.ofReal Λ * ∫⁻ x, ENNReal.ofReal (Real.exp (φ₁ x)) ∂μ' :=
            lintegral_const_mul _ (Real.measurable_exp.comp hφ₁m).ennreal_ofReal
        _ ≤ ENNReal.ofReal Λ * ENNReal.ofReal (κ⁻¹ * Real.exp (B / ε)) := by gcongr
        _ = ENNReal.ofReal ((Λ / κ) * Real.exp (B / ε)) := by
            rw [← ENNReal.ofReal_mul hΛ.le]; congr 1; ring
    constructor
    · have h1 : (1 : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp (ψ₁ y) * ((Λ / κ) * Real.exp (B / ε))) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hy, hfact]
        gcongr
      have h2 : 1 ≤ Real.exp (ψ₁ y) * ((Λ / κ) * Real.exp (B / ε)) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using h1)
      have h3 : Real.exp (-(B / ε + Real.log (Λ / κ))) ≤ Real.exp (ψ₁ y) := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log (div_pos hΛ hκ),
          inv_le_iff_one_le_mul₀' (by positivity)]
        linarith
      exact Real.exp_le_exp.mp h3
    · have h1 : ENNReal.ofReal (Real.exp (ψ₁ y) * ((κ / Λ) * Real.exp (-B / ε))) ≤ 1 := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hy, hfact]
        gcongr
      have h2 : Real.exp (ψ₁ y) * ((κ / Λ) * Real.exp (-B / ε)) ≤ 1 :=
        (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using h1)
      have h3 : Real.exp (ψ₁ y) ≤ Real.exp (B / ε + Real.log (Λ / κ)) := by
        rw [Real.exp_add, Real.exp_log (div_pos hΛ hκ)]
        have hpos : 0 < (Λ / κ) * Real.exp (B / ε) := by positivity
        have hmul := mul_le_mul_of_nonneg_right h2 hpos.le
        have hcancel : ((κ / Λ) * Real.exp (-B / ε)) * ((Λ / κ) * Real.exp (B / ε)) = 1 := by
          have hexp : Real.exp (-B / ε) * Real.exp (B / ε) = 1 := by
            rw [← Real.exp_add, show -B / ε + B / ε = 0 by ring, Real.exp_zero]
          calc ((κ / Λ) * Real.exp (-B / ε)) * ((Λ / κ) * Real.exp (B / ε))
              = (κ / Λ * (Λ / κ)) * (Real.exp (-B / ε) * Real.exp (B / ε)) := by ring
            _ = 1 := by rw [hexp, mul_one]; field_simp [hκ.ne', hΛ.ne']
        nlinarith [hmul, hcancel]
      exact Real.exp_le_exp.mp h3
  exact ⟨hφ₁_ae, hψ₁_ae⟩

/-- Existence of bounded measurable optimal potentials for a density-ratio bounded communication
protocol `κ r_i s_j ≤ E_{ij} ≤ Λ r_i s_j` (`0 < κ ≤ Λ`) with strictly positive marginals `r, s`. -/
theorem exists_optimal_potentials_of_density_ratio {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {E : I → J → ℝ} (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)]
    {κ Λ : ℝ} (hκ : 0 < κ) (hκΛ : κ ≤ Λ)
    (hE_low : ∀ i j, κ * (commRowSum E i * commColSum E j) ≤ E i j)
    (hE_high : ∀ i j, E i j ≤ Λ * (commRowSum E i * commColSum E j)) :
    ∃ (u : X → ℝ) (v : Y → ℝ),
      IsBoundedMeasurable u ∧ IsBoundedMeasurable v ∧
      commDualObj c ε E μ γ u v = surrogateEOT c ε E μ γ ∧
      (∀ i j, densityRatioDualLowerBound B ε κ Λ ≤
        TauCeti.entropicDualValue c ε (μ i) (γ j) u v) ∧
      (∀ i j, TauCeti.entropicDualValue c ε (μ i) (γ j) u v ≤ (B : ℝ)) := by
  have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  have hΛ : 0 < Λ := hκ.trans_le hκΛ
  let r := commRowSum E
  let s := commColSum E
  let μ' : Measure X := mixtureMeasure r μ
  let γ' : Measure Y := mixtureMeasure s γ
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_mixtureMeasure hE.isSimplex_rowSum μ
  have : IsProbabilityMeasure γ' := isProbabilityMeasure_mixtureMeasure hE.isSimplex_colSum γ
  let RE : Measure (X × Y) := ∑ i, ∑ j, ENNReal.ofReal (E i j) • ((μ i).prod (γ j))
  have : IsFiniteMeasure RE :=
    isFiniteMeasure_finset_sum Finset.univ _ fun i _ ↦
      isFiniteMeasure_finset_sum Finset.univ _ fun j _ ↦
        isFiniteMeasure_smul_ofReal _ _
  have hprod_eq : μ'.prod γ' =
      ∑ i, ∑ j, ENNReal.ofReal (r i * s j) • ((μ i).prod (γ j)) :=
    mixtureMeasure_prod_mixtureMeasure hE.isSimplex_rowSum.nonneg μ γ
  have hRE_low : ENNReal.ofReal κ • (μ'.prod γ') ≤ RE := by
    intro A
    rw [smul_apply, smul_eq_mul, hprod_eq, measure_finset_sum_apply'', measure_finset_sum_apply'',
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [measure_finset_sum_apply'', measure_finset_sum_apply'', Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hκ.le]
    rw [mul_assoc κ (r i) (s j)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hE_low i j)) _
  have hRE_high : RE ≤ ENNReal.ofReal Λ • (μ'.prod γ') := by
    intro A
    rw [smul_apply, smul_eq_mul, hprod_eq, measure_finset_sum_apply'', measure_finset_sum_apply'',
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [measure_finset_sum_apply'', measure_finset_sum_apply'', Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hΛ.le]
    rw [mul_assoc Λ (r i) (s j)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hE_high i j)) _
  have hRE_ac : RE ≪ μ'.prod γ' := Measure.absolutelyContinuous_of_le_smul hRE_high
  have hrn_bounds := ae_rnDeriv_mem_Icc hRE_low hRE_high
  let h : X × Y → ℝ := fun z ↦ min Λ (max κ (RE.rnDeriv (μ'.prod γ') z).toReal)
  have hh_meas : Measurable h :=
    measurable_const.min (measurable_const.max (RE.measurable_rnDeriv (μ'.prod γ')).ennreal_toReal)
  have hh_low : ∀ z, κ ≤ h z := fun z ↦ le_min hκΛ (le_max_left _ _)
  have hh_high : ∀ z, h z ≤ Λ := fun z ↦ min_le_left _ _
  have hh_ae : (fun z ↦ ENNReal.ofReal (h z)) =ᵐ[μ'.prod γ'] RE.rnDeriv (μ'.prod γ') := by
    filter_upwards [hrn_bounds] with z ⟨h1, h2⟩
    have hne : RE.rnDeriv (μ'.prod γ') z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
    have h1' : κ ≤ (RE.rnDeriv (μ'.prod γ') z).toReal := by
      have := ENNReal.toReal_mono hne h1
      rwa [ENNReal.toReal_ofReal hκ.le] at this
    have h2' : (RE.rnDeriv (μ'.prod γ') z).toReal ≤ Λ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
      rwa [ENNReal.toReal_ofReal hΛ.le] at this
    have hh_eq : h z = (RE.rnDeriv (μ'.prod γ') z).toReal := by
      simp only [h, max_eq_right h1', min_eq_right h2']
    rw [hh_eq, ENNReal.ofReal_toReal hne]
  have hRE_wd : RE = (μ'.prod γ').withDensity (fun z ↦ ENNReal.ofReal (h z)) := by
    rw [withDensity_congr_ae hh_ae, Measure.withDensity_rnDeriv_eq RE (μ'.prod γ') hRE_ac]
  let g : X × Y → ℝ := fun z ↦ Real.log (h z) - (c z).toReal / (ε : ℝ)
  have hg_meas : Measurable g := (hh_meas.log).sub (hc.ennreal_toReal.div_const _)
  have hc_toReal_le : ∀ z, (c z).toReal ≤ (B : ℝ) := fun z ↦ by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top (hcB z)
    simpa using this
  have hg_low : ∀ z, Real.log κ - (B : ℝ) / (ε : ℝ) ≤ g z := fun z ↦ by
    have hl : Real.log κ ≤ Real.log (h z) := Real.log_le_log hκ (hh_low z)
    have hc' : (c z).toReal / (ε : ℝ) ≤ (B : ℝ) / (ε : ℝ) :=
      div_le_div_of_nonneg_right (hc_toReal_le z) hεpos.le
    linarith
  have hg_high : ∀ z, g z ≤ Real.log Λ := fun z ↦ by
    have hl : Real.log (h z) ≤ Real.log Λ := Real.log_le_log (hκ.trans_le (hh_low z)) (hh_high z)
    have hc' : 0 ≤ (c z).toReal / (ε : ℝ) := div_nonneg ENNReal.toReal_nonneg hεpos.le
    linarith
  let M : ℝ := max |Real.log κ - (B : ℝ) / (ε : ℝ)| |Real.log Λ|
  have hg_bound : ∀ z, |g z| ≤ M := fun z ↦ by
    rw [abs_le]
    exact ⟨by linarith [le_max_left |Real.log κ - (B : ℝ) / (ε : ℝ)| |Real.log Λ|,
      neg_abs_le (Real.log κ - (B : ℝ) / (ε : ℝ)), hg_low z],
      by linarith [le_max_right |Real.log κ - (B : ℝ) / (ε : ℝ)| |Real.log Λ|,
        le_abs_self (Real.log Λ), hg_high z]⟩
  obtain ⟨φ, ψ, C, hφm, hψm, hφC, hψC, hπ_coup⟩ :=
    TauCeti.exists_isCoupling_withDensity_exp_add (μ := μ') (ν := γ')
      (by rw [measure_univ, measure_univ]) hg_meas hg_bound
  have hψ_exp_int : Integrable (fun y ↦ Real.exp (ψ y)) γ' :=
    Integrable.of_bound (Real.measurable_exp.comp hψm).aestronglyMeasurable (Real.exp C)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact le_of_abs_le (hψC y))
  have hψ_exp_pos : 0 < ∫ y, Real.exp (ψ y) ∂γ' := by
    have hlow : Real.exp (-C) ≤ ∫ y, Real.exp (ψ y) ∂γ' := by
      calc Real.exp (-C) = ∫ _, Real.exp (-C) ∂γ' := by simp
        _ ≤ ∫ y, Real.exp (ψ y) ∂γ' := by
            refine integral_mono (integrable_const _) hψ_exp_int fun y ↦ ?_
            rw [Real.exp_le_exp]
            linarith [(abs_le.mp (hψC y)).1]
    exact (Real.exp_pos (-C)).trans_le hlow
  let a : ℝ := Real.log (∫ y, Real.exp (ψ y) ∂γ')
  let φ₁ : X → ℝ := fun x ↦ φ x + a
  let ψ₁ : Y → ℝ := fun y ↦ ψ y - a
  have hφ₁m : Measurable φ₁ := hφm.add measurable_const
  have hψ₁m : Measurable ψ₁ := hψm.sub measurable_const
  have hψ₁_exp_int : Integrable (fun y ↦ Real.exp (ψ₁ y)) γ' := by
    have : (fun y ↦ Real.exp (ψ₁ y)) = fun y ↦ Real.exp (-a) * Real.exp (ψ y) := by
      ext y; simp [ψ₁, sub_eq_add_neg, Real.exp_add, mul_comm]
    rw [this]; exact hψ_exp_int.const_mul _
  have hψ₁_lint : ∫⁻ y, ENNReal.ofReal (Real.exp (ψ₁ y)) ∂γ' = 1 := by
    have h1 : ∫ y, Real.exp (ψ₁ y) ∂γ' = 1 := by
      have : (fun y ↦ Real.exp (ψ₁ y)) =
          fun y ↦ (∫ y', Real.exp (ψ y') ∂γ')⁻¹ * Real.exp (ψ y) := by
        ext y
        simp only [ψ₁, sub_eq_add_neg, Real.exp_add, Real.exp_neg, a, Real.exp_log hψ_exp_pos]
        ring
      rw [this, integral_const_mul, inv_mul_cancel₀ hψ_exp_pos.ne']
    rw [← ofReal_integral_eq_lintegral_ofReal hψ₁_exp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      h1, ENNReal.ofReal_one]
  have hdens_eq : (fun z : X × Y ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 + g z))) =
      fun z ↦ ENNReal.ofReal (Real.exp (φ₁ z.1 + ψ₁ z.2 + g z)) := by
    ext z; simp [φ₁, ψ₁]
  rw [hdens_eq] at hπ_coup
  obtain ⟨hφ₁_ae, hψ₁_ae⟩ := ae_bounds_of_coupling_withDensity hφ₁m hψ₁m hg_meas
    hκ hΛ hg_low hg_high hψ₁_lint hπ_coup
  -- Clamp `φ₁` and `ψ₁` everywhere to their a.e. intervals and scale by `ε`.
  let φlo : ℝ := -Real.log Λ
  let φhi : ℝ := (B : ℝ) / (ε : ℝ) - Real.log κ
  let ψhi : ℝ := (B : ℝ) / (ε : ℝ) + Real.log (Λ / κ)
  have hφ_lohi : φlo ≤ φhi := by
    have hlog : Real.log κ ≤ Real.log Λ := Real.log_le_log hκ hκΛ
    have hBe : 0 ≤ (B : ℝ) / (ε : ℝ) := div_nonneg B.coe_nonneg hεpos.le
    linarith
  have hψ_lohi : -ψhi ≤ ψhi := by
    have hlog : 0 ≤ Real.log (Λ / κ) := Real.log_nonneg ((one_le_div hκ).mpr hκΛ)
    have hBe : 0 ≤ (B : ℝ) / (ε : ℝ) := div_nonneg B.coe_nonneg hεpos.le
    linarith
  let φ₂ : X → ℝ := fun x ↦ min φhi (max φlo (φ₁ x))
  let ψ₂ : Y → ℝ := fun y ↦ min ψhi (max (-ψhi) (ψ₁ y))
  have hφ₂m : Measurable φ₂ := measurable_const.min (measurable_const.max hφ₁m)
  have hψ₂m : Measurable ψ₂ := measurable_const.min (measurable_const.max hψ₁m)
  have hφ₂_low : ∀ x, φlo ≤ φ₂ x := fun x ↦ le_min hφ_lohi (le_max_left _ _)
  have hφ₂_high : ∀ x, φ₂ x ≤ φhi := fun x ↦ min_le_left _ _
  have hψ₂_low : ∀ y, -ψhi ≤ ψ₂ y := fun y ↦ le_min hψ_lohi (le_max_left _ _)
  have hψ₂_high : ∀ y, ψ₂ y ≤ ψhi := fun y ↦ min_le_left _ _
  have hφ₂_ae : φ₂ =ᵐ[μ'] φ₁ := hφ₁_ae.mono fun x ⟨h1, h2⟩ ↦ by
    dsimp only [φ₂]
    rw [max_eq_right h1, min_eq_right h2]
  have hψ₂_ae : ψ₂ =ᵐ[γ'] ψ₁ := hψ₁_ae.mono fun y ⟨h1, h2⟩ ↦ by
    dsimp only [ψ₂]
    rw [max_eq_right h1, min_eq_right h2]
  let u : X → ℝ := fun x ↦ (ε : ℝ) * φ₂ x
  let v : Y → ℝ := fun y ↦ (ε : ℝ) * ψ₂ y
  have huBM : IsBoundedMeasurable u :=
    ⟨measurable_const.mul hφ₂m, (ε : ℝ) * max |φlo| |φhi|, fun x ↦ by
      rw [abs_mul, abs_of_pos hεpos]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hεpos.le
      · linarith [hφ₂_low x, neg_abs_le φlo, le_max_left |φlo| |φhi|]
      · linarith [hφ₂_high x, le_abs_self φhi, le_max_right |φlo| |φhi|]⟩
  have hvBM : IsBoundedMeasurable v :=
    ⟨measurable_const.mul hψ₂m, (ε : ℝ) * ψhi, fun y ↦ by
      rw [abs_mul, abs_of_pos hεpos]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hψ₂_low y, hψ₂_high y⟩) hεpos.le⟩
  let π := (μ'.prod γ').withDensity fun z ↦ ENNReal.ofReal (Real.exp (φ₁ z.1 + ψ₁ z.2 + g z))
  have hπ_eq_RE : π = RE.withDensity fun z ↦
      ENNReal.ofReal (TauCeti.entropicGibbsFactor c ε u v z) := by
    have hwd : RE.withDensity (fun z ↦ ENNReal.ofReal (TauCeti.entropicGibbsFactor c ε u v z)) =
        (μ'.prod γ').withDensity fun z ↦
          ENNReal.ofReal (h z) * ENNReal.ofReal (TauCeti.entropicGibbsFactor c ε u v z) := by
      rw [hRE_wd, ← withDensity_mul _ hh_meas.ennreal_ofReal
        (TauCeti.measurable_entropicGibbsFactor hc huBM.measurable hvBM.measurable).ennreal_ofReal]
      rfl
    rw [hwd]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hφ₂_ae,
      Measure.quasiMeasurePreserving_snd.ae hψ₂_ae] with z hz1 hz2
    have hfin : c z ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hcB z)
    rw [TauCeti.entropicGibbsFactor_of_ne_top hfin,
      ← ENNReal.ofReal_mul (hκ.le.trans (hh_low z))]
    congr 1
    have hhh : h z = Real.exp (Real.log (h z)) := (Real.exp_log (hκ.trans_le (hh_low z))).symm
    rw [hhh, ← Real.exp_add]
    congr 1
    simp only [u, v, g, hz1, hz2]
    field_simp [hεpos.ne']
    ring
  have : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
  have hcomm_eq : ∀ (u' : X → ℝ) (v' : Y → ℝ), IsBoundedMeasurable u' → IsBoundedMeasurable v' →
      commDualObj c ε E μ γ u' v' =
        (∫ x, u' x ∂μ') + (∫ y, v' y ∂γ') -
          (ε : ℝ) * ∫ z, (TauCeti.entropicGibbsFactor c ε u' v' z - 1) ∂RE := by
    intro u' v' hu' hv'
    rcases hu'.exists_bound with ⟨Cu', hCu'⟩
    rcases hv'.exists_bound with ⟨Cv', hCv'⟩
    have hexp : ∀ i j, Integrable (TauCeti.entropicGibbsFactor c ε u' v') ((μ i).prod (γ j)) :=
      fun _ _ ↦ TauCeti.integrable_entropicGibbsFactor_of_le hc hu'.measurable hv'.measurable
        (fun x ↦ le_of_abs_le (hCu' x)) (fun y ↦ le_of_abs_le (hCv' y))
    rw [commDualObj_eq_sum]
    simp only [TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def]
    rw [integral_mixtureMeasure hE.isSimplex_rowSum.nonneg μ (fun _ ↦ hu'.integrable),
      integral_mixtureMeasure hE.isSimplex_colSum.nonneg γ (fun _ ↦ hv'.integrable)]
    have hIntRE : ∀ i j, Integrable (fun z ↦ TauCeti.entropicGibbsFactor c ε u' v' z - 1)
        (ENNReal.ofReal (E i j) • ((μ i).prod (γ j))) := fun i j ↦
      ((hexp i j).sub (integrable_const 1)).smul_measure ENNReal.ofReal_ne_top
    have hREint : ∫ z, (TauCeti.entropicGibbsFactor c ε u' v' z - 1) ∂RE =
        ∑ i, ∑ j, E i j *
          ∫ z, (TauCeti.entropicGibbsFactor c ε u' v' z - 1) ∂((μ i).prod (γ j)) := by
      rw [integral_finsetSum_measure (fun i _ ↦
        integrable_finsetSum_measure.mpr fun j _ ↦ hIntRE i j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum_measure (fun j _ ↦ hIntRE i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hE.nonneg i j), smul_eq_mul]
    rw [hREint]
    have h1 : ∑ i, ∑ j, E i j * ∫ x, u' x ∂(μ i) = ∑ i, r i * ∫ x, u' x ∂(μ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, ← commRowSum_eq]
    have h2 : ∑ i, ∑ j, E i j * ∫ y, v' y ∂(γ j) = ∑ j, s j * ∫ y, v' y ∂(γ j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← commColSum_eq]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hopt_ge : ∀ (u' : X → ℝ) (v' : Y → ℝ), IsBoundedMeasurable u' → IsBoundedMeasurable v' →
      commDualObj c ε E μ γ u' v' ≤ commDualObj c ε E μ γ u v := by
    intro u' v' hu' hv'
    rw [hcomm_eq u' v' hu' hv', hcomm_eq u v huBM hvBM]
    rcases hu'.exists_bound with ⟨Cu', hCu'⟩
    rcases hv'.exists_bound with ⟨Cv', hCv'⟩
    rcases huBM.exists_bound with ⟨Cu, hCu⟩
    rcases hvBM.exists_bound with ⟨Cv, hCv⟩
    have hgibbs_int_RE : ∀ (f : X → ℝ) (k : Y → ℝ), IsBoundedMeasurable f → IsBoundedMeasurable k →
        Integrable (TauCeti.entropicGibbsFactor c ε f k) RE := by
      intro f k hf hk
      rcases hf.exists_bound with ⟨Cf, hCf⟩
      rcases hk.exists_bound with ⟨Ck, hCk⟩
      refine Integrable.of_bound
        (TauCeti.measurable_entropicGibbsFactor hc hf.measurable hk.measurable).aestronglyMeasurable
        (Real.exp ((Cf + Ck) / (ε : ℝ))) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (TauCeti.entropicGibbsFactor_nonneg z)]
      have hfin : c z ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hcB z)
      rw [TauCeti.entropicGibbsFactor_of_ne_top hfin, Real.exp_le_exp]
      have hcz : 0 ≤ (c z).toReal := ENNReal.toReal_nonneg
      exact div_le_div_of_nonneg_right
        (by linarith [le_of_abs_le (hCf z.1), le_of_abs_le (hCk z.2), hcz]) hεpos.le
    have hgu_int : Integrable (TauCeti.entropicGibbsFactor c ε u v) RE :=
      hgibbs_int_RE u v huBM hvBM
    have hgu'_int : Integrable (TauCeti.entropicGibbsFactor c ε u' v') RE :=
      hgibbs_int_RE u' v' hu' hv'
    have hmar_u : ∫ x, u' x ∂μ' - ∫ x, u x ∂μ' = ∫ z, (u' z.1 - u z.1) ∂π := by
      rw [← integral_sub hu'.integrable huBM.integrable, ← hπ_coup.fst_eq]
      change ∫ x, (u' x - u x) ∂Measure.map Prod.fst π = _
      exact integral_map measurable_fst.aemeasurable
        (hu'.measurable.sub huBM.measurable).aestronglyMeasurable
    have hmar_v : ∫ y, v' y ∂γ' - ∫ y, v y ∂γ' = ∫ z, (v' z.2 - v z.2) ∂π := by
      rw [← integral_sub hv'.integrable hvBM.integrable, ← hπ_coup.snd_eq]
      change ∫ y, (v' y - v y) ∂Measure.map Prod.snd π = _
      exact integral_map measurable_snd.aemeasurable
        (hv'.measurable.sub hvBM.measurable).aestronglyMeasurable
    have hpi_u : Integrable (fun z : X × Y ↦ u' z.1 - u z.1) π :=
      Integrable.of_bound
        ((hu'.measurable.sub huBM.measurable).comp measurable_fst).aestronglyMeasurable
        (Cu' + Cu) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (add_le_add (hCu' z.1) (hCu z.1)))
    have hpi_v : Integrable (fun z : X × Y ↦ v' z.2 - v z.2) π :=
      Integrable.of_bound
        ((hv'.measurable.sub hvBM.measurable).comp measurable_snd).aestronglyMeasurable
        (Cv' + Cv) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (add_le_add (hCv' z.2) (hCv z.2)))
    have hlin : ∫ z, (u' z.1 - u z.1) ∂π + ∫ z, (v' z.2 - v z.2) ∂π =
        ∫ z, TauCeti.entropicGibbsFactor c ε u v z * ((u' z.1 - u z.1) + (v' z.2 - v z.2)) ∂RE := by
      rw [← integral_add hpi_u hpi_v, hπ_eq_RE, integral_withDensity_eq_integral_toReal_smul
        (TauCeti.measurable_entropicGibbsFactor hc huBM.measurable hvBM.measurable).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (TauCeti.entropicGibbsFactor_nonneg z), smul_eq_mul]
    have hpen : (ε : ℝ) * ∫ z, (TauCeti.entropicGibbsFactor c ε u' v' z - 1) ∂RE -
        (ε : ℝ) * ∫ z, (TauCeti.entropicGibbsFactor c ε u v z - 1) ∂RE =
        ∫ z, (ε : ℝ) * (TauCeti.entropicGibbsFactor c ε u' v' z -
          TauCeti.entropicGibbsFactor c ε u v z) ∂RE := by
      have h1 : Integrable (fun z ↦ TauCeti.entropicGibbsFactor c ε u' v' z - 1) RE :=
        hgu'_int.sub (integrable_const 1)
      have h2 : Integrable (fun z ↦ TauCeti.entropicGibbsFactor c ε u v z - 1) RE :=
        hgu_int.sub (integrable_const 1)
      rw [← mul_sub, ← integral_sub h1 h2, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have hdiff_int : Integrable (fun z ↦ TauCeti.entropicGibbsFactor c ε u v z *
        ((u' z.1 - u z.1) + (v' z.2 - v z.2))) RE := by
      have hmul := hgu_int.bdd_mul
        ((((hu'.measurable.sub huBM.measurable).comp measurable_fst).add
          ((hv'.measurable.sub hvBM.measurable).comp measurable_snd)).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ show ‖(u' z.1 - u z.1) + (v' z.2 - v z.2)‖ ≤
          (Cu' + Cu) + (Cv' + Cv) by
          rw [Real.norm_eq_abs]
          exact (abs_add_le _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add (hCu' z.1) (hCu z.1)))
            ((abs_sub _ _).trans (add_le_add (hCv' z.2) (hCv z.2)))))
      exact hmul.congr (ae_of_all _ fun z ↦ mul_comm _ _)
    have hpoint : ∫ z, TauCeti.entropicGibbsFactor c ε u v z *
        ((u' z.1 - u z.1) + (v' z.2 - v z.2)) ∂RE ≤
        ∫ z, (ε : ℝ) * (TauCeti.entropicGibbsFactor c ε u' v' z -
          TauCeti.entropicGibbsFactor c ε u v z) ∂RE := by
      refine integral_mono hdiff_int ((hgu'_int.sub hgu_int).const_mul _) fun z ↦ ?_
      have hfin : c z ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hcB z)
      rw [TauCeti.entropicGibbsFactor_of_ne_top hfin, TauCeti.entropicGibbsFactor_of_ne_top hfin]
      set Δ : ℝ := ((u' z.1 - u z.1) + (v' z.2 - v z.2)) / (ε : ℝ)
      have hexp_mul : Real.exp ((u' z.1 + v' z.2 - (c z).toReal) / (ε : ℝ)) =
          Real.exp ((u z.1 + v z.2 - (c z).toReal) / (ε : ℝ)) * Real.exp Δ := by
        rw [← Real.exp_add]; congr 1; simp only [Δ]; ring
      rw [hexp_mul]
      have h1 : Δ ≤ Real.exp Δ - 1 := by linarith [Real.add_one_le_exp Δ]
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg hεpos.le (Real.exp_pos ((u z.1 + v z.2 - (c z).toReal) / (ε : ℝ))).le)
      have h3 : (ε : ℝ) * Real.exp ((u z.1 + v z.2 - (c z).toReal) / (ε : ℝ)) * Δ =
          Real.exp ((u z.1 + v z.2 - (c z).toReal) / (ε : ℝ)) *
            ((u' z.1 - u z.1) + (v' z.2 - v z.2)) := by
        simp only [Δ]; field_simp [hεpos.ne']
      linarith [h2, h3]
    linarith [hmar_u, hmar_v, hlin, hpen, hpoint]
  have hopt_eq : commDualObj c ε E μ γ u v = surrogateEOT c ε E μ γ := by
    rw [surrogateEOT_eq_sSup]
    refine le_antisymm (le_csSup (bddAbove_commDualObj hc hcB hε hE μ γ)
      ⟨u, v, huBM, hvBM, rfl⟩) ?_
    refine csSup_le ⟨commDualObj c ε E μ γ u v, u, v, huBM, hvBM, rfl⟩ ?_
    rintro _ ⟨u', v', hu', hv', rfl⟩
    exact hopt_ge u' v' hu' hv'
  refine ⟨u, v, huBM, hvBM, hopt_eq, ?_, ?_⟩
  · intro i j
    rw [TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def]
    have hIu : (ε : ℝ) * φlo ≤ ∫ x, u x ∂(μ i) := by
      calc (ε : ℝ) * φlo = ∫ _, (ε : ℝ) * φlo ∂(μ i) := by simp
        _ ≤ ∫ x, u x ∂(μ i) := integral_mono (integrable_const _) huBM.integrable
            (fun x ↦ mul_le_mul_of_nonneg_left (hφ₂_low x) hεpos.le)
    have hIv : (ε : ℝ) * (-ψhi) ≤ ∫ y, v y ∂(γ j) := by
      calc (ε : ℝ) * (-ψhi) = ∫ _, (ε : ℝ) * (-ψhi) ∂(γ j) := by simp
        _ ≤ ∫ y, v y ∂(γ j) := integral_mono (integrable_const _) hvBM.integrable
            (fun y ↦ mul_le_mul_of_nonneg_left (hψ₂_low y) hεpos.le)
    have hg_ub : ∀ z, TauCeti.entropicGibbsFactor c ε u v z - 1 ≤
        (Λ / κ ^ 2) * Real.exp (2 * (B : ℝ) / (ε : ℝ)) := by
      intro z
      have hfin : c z ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hcB z)
      rw [TauCeti.entropicGibbsFactor_of_ne_top hfin]
      have hexp_le : Real.exp ((u z.1 + v z.2 - (c z).toReal) / (ε : ℝ)) ≤
          (Λ / κ ^ 2) * Real.exp (2 * (B : ℝ) / (ε : ℝ)) := by
        have h1 : (u z.1 + v z.2 - (c z).toReal) / (ε : ℝ) ≤ φhi + ψhi := by
          have hc0 : 0 ≤ (c z).toReal := ENNReal.toReal_nonneg
          have hsum := add_le_add (mul_le_mul_of_nonneg_left (hφ₂_high z.1) hεpos.le)
            (mul_le_mul_of_nonneg_left (hψ₂_high z.2) hεpos.le)
          exact (div_le_iff₀ hεpos).mpr (by linarith)
        calc Real.exp ((u z.1 + v z.2 - (c z).toReal) / (ε : ℝ))
            ≤ Real.exp (φhi + ψhi) := Real.exp_le_exp.mpr h1
          _ = Real.exp (Real.log (Λ / κ ^ 2) + 2 * (B : ℝ) / (ε : ℝ)) := by
              congr 1
              simp only [φhi, ψhi]
              rw [Real.log_div hΛ.ne' (pow_ne_zero 2 hκ.ne'), Real.log_pow,
                Real.log_div hΛ.ne' hκ.ne']
              push_cast; ring
          _ = (Λ / κ ^ 2) * Real.exp (2 * (B : ℝ) / (ε : ℝ)) := by
              rw [Real.exp_add, Real.exp_log (by positivity)]
      linarith
    have hIg : ∫ z, (TauCeti.entropicGibbsFactor c ε u v z - 1) ∂(μ i).prod (γ j) ≤
        (Λ / κ ^ 2) * Real.exp (2 * (B : ℝ) / (ε : ℝ)) := by
      rcases huBM.exists_bound with ⟨Cu, hCu⟩
      rcases hvBM.exists_bound with ⟨Cv, hCv⟩
      have hexp := TauCeti.integrable_entropicGibbsFactor_of_le (ε := ε) (μ := μ i) (ν := γ j)
        hc huBM.measurable hvBM.measurable (fun x ↦ le_of_abs_le (hCu x))
        (fun y ↦ le_of_abs_le (hCv y))
      calc ∫ z, (TauCeti.entropicGibbsFactor c ε u v z - 1) ∂(μ i).prod (γ j)
          ≤ ∫ _, (Λ / κ ^ 2) * Real.exp (2 * (B : ℝ) / (ε : ℝ)) ∂(μ i).prod (γ j) :=
            integral_mono (hexp.sub (integrable_const 1)) (integrable_const _) hg_ub
        _ = (Λ / κ ^ 2) * Real.exp (2 * (B : ℝ) / (ε : ℝ)) := by simp
    have hlog_eq : (ε : ℝ) * φlo + (ε : ℝ) * (-ψhi) =
        -((B : ℝ) + (ε : ℝ) * Real.log (Λ ^ 2 / κ)) := by
      simp only [φlo, ψhi]
      rw [Real.log_div (pow_ne_zero 2 hΛ.ne') hκ.ne', Real.log_pow, Real.log_div hΛ.ne' hκ.ne']
      push_cast
      field_simp [hεpos.ne']
      ring
    rw [densityRatioDualLowerBound_eq]
    nlinarith [hIu, hIv, hIg, hlog_eq, hεpos]
  · intro i j
    rcases huBM.exists_bound with ⟨Cu, hCu⟩
    rcases hvBM.exists_bound with ⟨Cv, hCv⟩
    exact (TauCeti.entropicDualValue_le_toReal_entropicTransportCost
      (TauCeti.entropicTransportCost_ne_top_of_ae_le (ae_of_all _ hcB) ε)
      hc.aemeasurable hε huBM.integrable hvBM.integrable
      (TauCeti.integrable_entropicGibbsFactor_of_le hc huBM.measurable hvBM.measurable
        (fun x ↦ le_of_abs_le (hCu x)) (fun y ↦ le_of_abs_le (hCv y)))).trans
      (toReal_entropicTransportCost_le hcB ε (μ i) (γ j))

/-- Explicit universal protocol-mismatch constant `M(B, ε, m₀)` for bounded cost `0 ≤ c ≤ B`,
regularization `ε > 0`, and storage floor `m₀ ≤ p_i q_j`. -/
def protocolErrorConst (B ε m₀ : ℝ) : ℝ :=
  max (B + ε * (Real.log 162 + 122 * Real.exp (2 * B / ε)) / 2) (2 * B / m₀)

/-- Nonnegativity of `protocolErrorConst`. -/
theorem protocolErrorConst_nonneg {B ε m₀ : ℝ} (hB : 0 ≤ B) (hm₀ : 0 < m₀) :
    0 ≤ protocolErrorConst B ε m₀ :=
  le_trans (div_nonneg (mul_nonneg zero_le_two hB) hm₀.le) (le_max_right _ _)

/-- **Unconditional repaired Theorem 1 (`thm:approx_error`, `main.tex:760-768`)**:
for any bounded measurable cost `0 ≤ c ≤ B`, regularization `ε > 0`, positive storage protocol
`p ⊗ q` with `0 < m₀ ≤ p_i q_j`, and **every** communication protocol `E` with
`protocolMismatch E p q ≤ σ`,
`|W̃_ε(μ, γ) - W_ε(μ, γ)| ≤ protocolErrorConst B ε m₀ · σ`. -/
theorem approx_error_repaired {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {p : I → ℝ} {q : J → ℝ} {E : I → J → ℝ}
    (hp : IsPosSimplex p) (hq : IsPosSimplex q) (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)]
    {m₀ σ : ℝ} (hm₀ : 0 < m₀) (hm₀_le : ∀ i j, m₀ ≤ p i * q j)
    (hσ : protocolMismatch E p q ≤ σ) :
    |surrogateEOT c ε E μ γ -
      (TauCeti.entropicTransportCost c ε (mixtureMeasure p μ) (mixtureMeasure q γ)).toReal| ≤
      protocolErrorConst B ε m₀ * σ := by
  have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  rw [← surrogateEOT_storage_eq_entropicTransportCost hc hcB hε hp.isSimplex hq.isSimplex μ γ]
  by_cases hsmall : protocolMismatch E p q ≤ m₀ / 2
  · have hE_near : ∀ i j,
        (1 / 2 : ℝ) * (p i * q j) ≤ E i j ∧ E i j ≤ (3 / 2 : ℝ) * (p i * q j) := by
      intro i j
      have habs : |E i j - p i * q j| ≤ protocolMismatch E p q := by
        rw [protocolMismatch_eq]
        have h1 : |E i j - p i * q j| ≤ ∑ j', |E i j' - p i * q j'| :=
          Finset.single_le_sum (f := fun j' ↦ |E i j' - p i * q j'|)
            (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)
        exact h1.trans (Finset.single_le_sum
          (f := fun i' ↦ ∑ j', |E i' j' - p i' * q j'|)
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _) (Finset.mem_univ i))
      have hle : |E i j - p i * q j| ≤ (1 / 2 : ℝ) * (p i * q j) := by
        linarith [hm₀_le i j]
      exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
    have hr_near : ∀ i,
        (1 / 2 : ℝ) * p i ≤ commRowSum E i ∧ commRowSum E i ≤ (3 / 2 : ℝ) * p i := by
      intro i
      rw [commRowSum_eq]
      constructor
      · calc (1 / 2 : ℝ) * p i = ∑ j, (1 / 2 : ℝ) * (p i * q j) := by
              simp only [← Finset.mul_sum, hq.sum_eq_one, mul_one]
          _ ≤ ∑ j, E i j := Finset.sum_le_sum fun j _ ↦ (hE_near i j).1
      · calc ∑ j, E i j ≤ ∑ j, (3 / 2 : ℝ) * (p i * q j) :=
              Finset.sum_le_sum fun j _ ↦ (hE_near i j).2
          _ = (3 / 2 : ℝ) * p i := by simp only [← Finset.mul_sum, hq.sum_eq_one, mul_one]
    have hs_near : ∀ j,
        (1 / 2 : ℝ) * q j ≤ commColSum E j ∧ commColSum E j ≤ (3 / 2 : ℝ) * q j := by
      intro j
      rw [commColSum_eq]
      constructor
      · calc (1 / 2 : ℝ) * q j = ∑ i, (1 / 2 : ℝ) * (p i * q j) := by
              rw [show ∑ i, (1 / 2 : ℝ) * (p i * q j) = ((1 / 2 : ℝ) * ∑ i, p i) * q j by
                rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
                hp.sum_eq_one, mul_one]
          _ ≤ ∑ i, E i j := Finset.sum_le_sum fun i _ ↦ (hE_near i j).1
      · calc ∑ i, E i j ≤ ∑ i, (3 / 2 : ℝ) * (p i * q j) :=
              Finset.sum_le_sum fun i _ ↦ (hE_near i j).2
          _ = (3 / 2 : ℝ) * q j := by
              rw [show ∑ i, (3 / 2 : ℝ) * (p i * q j) = ((3 / 2 : ℝ) * ∑ i, p i) * q j by
                rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
                hp.sum_eq_one, mul_one]
    have hE_low : ∀ i j, (2 / 9 : ℝ) * (commRowSum E i * commColSum E j) ≤ E i j := fun i j ↦ by
      have h1 : commRowSum E i * commColSum E j ≤ ((3 / 2 : ℝ) * p i) * ((3 / 2 : ℝ) * q j) :=
        mul_le_mul (hr_near i).2 (hs_near j).2 (by linarith [(hs_near j).1, hq.pos j])
          (by linarith [hp.pos i])
      linarith [(hE_near i j).1]
    have hE_high : ∀ i j, E i j ≤ 6 * (commRowSum E i * commColSum E j) := fun i j ↦ by
      have h1 : ((1 / 2 : ℝ) * p i) * ((1 / 2 : ℝ) * q j) ≤ commRowSum E i * commColSum E j :=
        mul_le_mul (hr_near i).1 (hs_near j).1 (by linarith [hq.pos j])
          (by linarith [(hr_near i).1, hp.pos i])
      linarith [(hE_near i j).2]
    have hP := hp.isSimplex.isCommProtocol_storage hq.isSimplex
    obtain ⟨u₁, v₁, hu₁, hv₁, hopt₁, h1low, h1high⟩ :=
      exists_optimal_potentials_of_density_ratio hc hcB hε hP μ γ
        (κ := 2 / 9) (Λ := 6) (by norm_num) (by norm_num)
        (fun i j ↦ by
          rw [commRowSum_storageProtocol hq.isSimplex, commColSum_storageProtocol hp.isSimplex,
            storageProtocol_apply]
          have : 0 ≤ p i * q j := mul_nonneg (hp.pos i).le (hq.pos j).le
          linarith)
        (fun i j ↦ by
          rw [commRowSum_storageProtocol hq.isSimplex, commColSum_storageProtocol hp.isSimplex,
            storageProtocol_apply]
          have : 0 ≤ p i * q j := mul_nonneg (hp.pos i).le (hq.pos j).le
          linarith)
    obtain ⟨u₂, v₂, hu₂, hv₂, hopt₂, h2low, h2high⟩ :=
      exists_optimal_potentials_of_density_ratio hc hcB hε hE μ γ
        (κ := 2 / 9) (Λ := 6) (by norm_num) (by norm_num) hE_low hE_high
    have hrange := approx_error_of_range_bound hc hcB hε hp.isSimplex hq.isSimplex hE μ γ
      hu₁ hv₁ hu₂ hv₂ hopt₁ hopt₂ hσ h1low h1high h2low h2high
    have hσ0 : 0 ≤ σ := (protocolMismatch_nonneg E p q).trans hσ
    have hconst : ((B : ℝ) - densityRatioDualLowerBound B ε (2 / 9) 6) / 2 ≤
        protocolErrorConst B ε m₀ := by
      rw [densityRatioDualLowerBound_eq, protocolErrorConst]
      refine le_trans ?_ (le_max_left _ _)
      have h162 : (6 : ℝ) ^ 2 / (2 / 9 : ℝ) = 162 := by norm_num
      have h122 : (6 : ℝ) / (2 / 9 : ℝ) ^ 2 ≤ 122 := by norm_num
      rw [h162]
      have hexp : 0 ≤ Real.exp (2 * (B : ℝ) / (ε : ℝ)) := (Real.exp_pos _).le
      nlinarith
    exact hrange.trans (mul_le_mul_of_nonneg_right hconst hσ0)
  · push Not at hsmall
    have hE_nn := surrogateEOT_nonneg hc hcB hε hE μ γ
    have hE_le := surrogateEOT_le_bound hc hcB hε hE μ γ
    have hP := hp.isSimplex.isCommProtocol_storage hq.isSimplex
    have hP_nn := surrogateEOT_nonneg hc hcB hε hP μ γ
    have hP_le := surrogateEOT_le_bound hc hcB hε hP μ γ
    have habs : |surrogateEOT c ε E μ γ - surrogateEOT c ε (storageProtocol p q) μ γ| ≤ (B : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hσ_gt : m₀ / 2 < σ := hsmall.trans_le hσ
    have hB_le : (B : ℝ) ≤ (2 * (B : ℝ) / m₀) * σ := by
      have : (2 * (B : ℝ) / m₀) * (m₀ / 2) = (B : ℝ) := by field_simp [hm₀.ne']
      calc (B : ℝ) = (2 * (B : ℝ) / m₀) * (m₀ / 2) := this.symm
        _ ≤ (2 * (B : ℝ) / m₀) * σ :=
            mul_le_mul_of_nonneg_left hσ_gt.le (by positivity)
    exact habs.trans (hB_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))

/-- **Unconditional repaired Theorem 1 in the paper's literal (`eq:dual-eot`) convention**:
the `-ε` shift cancels identically, yielding the exact same `protocolErrorConst B ε m₀ · σ`
bound on `|surrogateLiteralEOT c ε E μ γ - surrogateLiteralEOT c ε (storageProtocol p q) μ γ|`. -/
theorem approx_error_repaired_literal {I J X Y : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {B : ℝ≥0} (hc : Measurable c) (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {p : I → ℝ} {q : J → ℝ} {E : I → J → ℝ}
    (hp : IsPosSimplex p) (hq : IsPosSimplex q) (hE : IsCommProtocol E)
    (μ : I → Measure X) (γ : J → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ j, IsProbabilityMeasure (γ j)]
    {m₀ σ : ℝ} (hm₀ : 0 < m₀) (hm₀_le : ∀ i j, m₀ ≤ p i * q j)
    (hσ : protocolMismatch E p q ≤ σ) :
    |surrogateLiteralEOT c ε E μ γ - surrogateLiteralEOT c ε (storageProtocol p q) μ γ| ≤
      protocolErrorConst B ε m₀ * σ := by
  have hP := hp.isSimplex.isCommProtocol_storage hq.isSimplex
  rw [surrogateLiteralEOT_eq_sub hE μ γ (bddAbove_commDualObj hc hcB hε hE μ γ),
    surrogateLiteralEOT_eq_sub hP μ γ (bddAbove_commDualObj hc hcB hε hP μ γ),
    sub_sub_sub_cancel_right,
    surrogateEOT_storage_eq_entropicTransportCost hc hcB hε hp.isSimplex hq.isSimplex μ γ]
  exact approx_error_repaired hc hcB hε hp hq hE μ γ hm₀ hm₀_le hσ

/-- Joint non-vacuity witness for `approx_error_repaired`: a non-degenerate 2-agent instance
satisfying every hypothesis of `approx_error_repaired` simultaneously. -/
theorem approx_error_repaired_nonvacuity :
    ∃ (c : Fin 2 × Fin 2 → ℝ≥0∞) (B ε : ℝ≥0) (p q : Fin 2 → ℝ) (E : Fin 2 → Fin 2 → ℝ)
      (μ γ : Fin 2 → Measure (Fin 2)) (m₀ σ : ℝ),
      Measurable c ∧ (∀ z, c z ≤ B) ∧ ε ≠ 0 ∧
      IsPosSimplex p ∧ IsPosSimplex q ∧ IsCommProtocol E ∧
      (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ j, IsProbabilityMeasure (γ j)) ∧
      0 < m₀ ∧ (∀ i j, m₀ ≤ p i * q j) ∧ protocolMismatch E p q ≤ σ ∧
      |surrogateEOT c ε E μ γ -
        (TauCeti.entropicTransportCost c ε (mixtureMeasure p μ) (mixtureMeasure q γ)).toReal| ≤
        protocolErrorConst B ε m₀ * σ := by
  refine ⟨ceCost, 6, 1, ceWeights, ceWeights, ceComm,
    fun i ↦ Measure.dirac i, fun j ↦ Measure.dirac j, 1 / 2500, 1 / 2500,
    measurable_of_finite ceCost, ceCost_le_six, one_ne_zero,
    ceWeights_isPosSimplex, ceWeights_isPosSimplex, ceComm_isCommProtocol,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, by norm_num, ceWeights_mul_ge, ?_, ?_⟩
  · rw [ce_protocolMismatch]
  · exact approx_error_repaired (measurable_of_finite ceCost) ceCost_le_six one_ne_zero
      ceWeights_isPosSimplex ceWeights_isPosSimplex ceComm_isCommProtocol
      (fun i ↦ Measure.dirac i) (fun j ↦ Measure.dirac j) (by norm_num) ceWeights_mul_ge
      (by rw [ce_protocolMismatch])

end Papers.arxiv_2301_12065
