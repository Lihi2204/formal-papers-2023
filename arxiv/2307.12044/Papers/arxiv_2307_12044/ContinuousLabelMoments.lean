module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli-Perturbation Moments, Taylor Remainder, and Remark 4 Notes (`arXiv:2307.12044`)

Formalization of the Bernoulli-perturbation moment identities, Taylor remainder bound, and the two
Remark 4 repairs from Giacomo Albi and Federica Ferrarese, *Kinetic description of swarming dynamics
with topological interaction and transient leaders* (`arXiv:2307.12044`,
`AF_arxiv.tex`):

- Bernoulli power moments (`integral_pow_eq_of_mem_zero_one`) and 1st/2nd/3rd moments of
  `Θ (1 + χ)` (`integral_bernoulli_mul_one_add`, `integral_bernoulli_mul_one_add_sq`,
  `integral_bernoulli_mul_one_add_cube`).
- Counterexample to the printed `β = 1 / ε` grazing scaling
  (`erratum_grazing_scaling_beta_inv_diverges`) and repaired `β = ε` scaling limits
  (`repaired_grazing_scaling_limits`).
- Counterexamples to Eq. `(3.42)` third-order remainder (`erratum_third_order_remainder_coeff`,
  `erratum_third_order_remainder_bump`).
- Global `C³(ℝ)` quadratic Lagrange Taylor remainder bound (`abs_taylor_deg2_add_le`).

## Source correspondence
- `AF_arxiv.tex`, lines 730–762 (`remark_kincont`, `eq:weak_boltz_taylor`,
  `eq:reminder`).

## Source notes
1. Line 761 prints `β = 1 / ε` instead of `β = ε` (`ν β = ν̄ / ε² → +∞` as `ε → 0⁺` and
   `β > 1` on `(0, 1)`).
2. Eq. `(3.42)` (line 750) writes `1 / 3` instead of `1 / 6` and `∂²_λ φ` instead of `∂³_λ φ`
   (tested on `φ(λ) = λ³` and on a smooth compactly supported bump `φ ∈ C_c^∞((0, 1))`).
-/

public section

namespace Papers.arxiv_2307_12044

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Interval

section Moments

/-- **Bernoulli power moments**: `𝔼[Θ^m] = p` for `m ≥ 1`. -/
theorem integral_pow_eq_of_mem_zero_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Θ : Ω → ℝ} {p : ℝ} (hΘ01 : ∀ ω, Θ ω = 0 ∨ Θ ω = 1) (hp : ∫ ω, Θ ω ∂μ = p)
    {m : ℕ} (hm : 1 ≤ m) : ∫ ω, (Θ ω) ^ m ∂μ = p := by
  have heq : (fun ω ↦ (Θ ω) ^ m) = Θ := funext fun ω ↦ by
    rcases hΘ01 ω with h0 | h1
    · rw [h0, zero_pow (by omega)]
    · rw [h1, one_pow]
  rw [heq, hp]

/-- Integrability of `χ` from integrability of `χ^2` on a finite measure space. -/
lemma integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {χ : Ω → ℝ} (hχ_meas : AEMeasurable χ μ)
    (hχ2 : Integrable (fun ω ↦ χ ω ^ 2) μ) : Integrable χ μ := by
  refine ((integrable_const (1 : ℝ)).add hχ2).mono' hχ_meas.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; nlinarith [sq_abs (χ ω), sq_nonneg (|χ ω| - 1)]

/-- Integrability of `χ^2` from integrability of `|χ|^3` on a finite measure space. -/
lemma integrable_sq_of_integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {χ : Ω → ℝ} (hχ_meas : AEMeasurable χ μ)
    (hχ3 : Integrable (fun ω ↦ |χ ω| ^ 3) μ) : Integrable (fun ω ↦ χ ω ^ 2) μ := by
  refine ((integrable_const (1 : ℝ)).add hχ3).mono' (hχ_meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
  rcases le_or_gt |χ ω| 1 with h | h <;>
    nlinarith [pow_nonneg (abs_nonneg (χ ω)) 3, sq_nonneg (|χ ω|)]

/-- **First-order Bernoulli-perturbation moment**: `𝔼[Θ (1 + χ)] = p`. -/
theorem integral_bernoulli_mul_one_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Θ χ : Ω → ℝ} {p : ℝ}
    (hΘ_meas : AEMeasurable Θ μ) (hχ_meas : AEMeasurable χ μ) (hInd : Θ ⟂ᵢ[μ] χ)
    (hΘ_mean : ∫ ω, Θ ω ∂μ = p) (hχ_int : Integrable χ μ) (hχ_mean : ∫ ω, χ ω ∂μ = 0) :
    ∫ ω, Θ ω * (1 + χ ω) ∂μ = p := by
  have hsplit := hInd.integral_fun_comp_mul_comp hΘ_meas hχ_meas (f := id) (g := fun t ↦ 1 + t)
    (by fun_prop) (by fun_prop)
  dsimp only [id_eq] at hsplit
  rw [hsplit, hΘ_mean, integral_add (integrable_const 1) hχ_int, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hχ_mean, add_zero, mul_one]

/-- **Second-order Bernoulli-perturbation moment**: `𝔼[(Θ (1 + χ))^2] = p (1 + ς^2)`. -/
theorem integral_bernoulli_mul_one_add_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Θ χ : Ω → ℝ} {p σSq : ℝ}
    (hΘ_meas : AEMeasurable Θ μ) (hχ_meas : AEMeasurable χ μ) (hInd : Θ ⟂ᵢ[μ] χ)
    (hΘ01 : ∀ ω, Θ ω = 0 ∨ Θ ω = 1) (hΘ_mean : ∫ ω, Θ ω ∂μ = p)
    (hχ2_int : Integrable (fun ω ↦ χ ω ^ 2) μ)
    (hχ_mean : ∫ ω, χ ω ∂μ = 0) (hχ2_mean : ∫ ω, χ ω ^ 2 ∂μ = σSq) :
    ∫ ω, (Θ ω * (1 + χ ω)) ^ 2 ∂μ = p * (1 + σSq) := by
  have hχ_int := integrable_of_integrable_sq hχ_meas hχ2_int
  have hsplit := hInd.integral_fun_comp_mul_comp hΘ_meas hχ_meas
    (f := fun t ↦ t ^ 2) (g := fun t ↦ (1 + t) ^ 2) (by fun_prop) (by fun_prop)
  have hint1 : Integrable (fun ω ↦ 1 + 2 * χ ω) μ :=
    (integrable_const 1).fun_add (hχ_int.const_mul 2)
  rw [show (fun ω ↦ (Θ ω * (1 + χ ω)) ^ 2) = fun ω ↦ (Θ ω) ^ 2 * (1 + χ ω) ^ 2 from
      funext fun _ ↦ by ring, hsplit, integral_pow_eq_of_mem_zero_one hΘ01 hΘ_mean (by norm_num),
    show (fun ω ↦ (1 + χ ω) ^ 2) = fun ω ↦ (1 + 2 * χ ω) + χ ω ^ 2 from
      funext fun _ ↦ by ring,
    integral_add hint1 hχ2_int, integral_add (integrable_const 1) (hχ_int.const_mul 2),
    integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul, hχ_mean, hχ2_mean]; ring

/-- **Third-order Bernoulli-perturbation moment**:
`𝔼[(Θ (1 + χ))^3] = p (1 + 3 ς^2 + μ_3)`. -/
theorem integral_bernoulli_mul_one_add_cube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Θ χ : Ω → ℝ} {p σSq μ₃ : ℝ}
    (hΘ_meas : AEMeasurable Θ μ) (hχ_meas : AEMeasurable χ μ) (hInd : Θ ⟂ᵢ[μ] χ)
    (hΘ01 : ∀ ω, Θ ω = 0 ∨ Θ ω = 1) (hΘ_mean : ∫ ω, Θ ω ∂μ = p)
    (hχ3_int : Integrable (fun ω ↦ |χ ω| ^ 3) μ)
    (hχ_mean : ∫ ω, χ ω ∂μ = 0) (hχ2_mean : ∫ ω, χ ω ^ 2 ∂μ = σSq)
    (hχ3_mean : ∫ ω, χ ω ^ 3 ∂μ = μ₃) :
    ∫ ω, (Θ ω * (1 + χ ω)) ^ 3 ∂μ = p * (1 + 3 * σSq + μ₃) := by
  have hχ2_int := integrable_sq_of_integrable_abs_cube hχ_meas hχ3_int
  have hχ_int := integrable_of_integrable_sq hχ_meas hχ2_int
  have hχ3_int' : Integrable (fun ω ↦ χ ω ^ 3) μ := hχ3_int.mono'
    (hχ_meas.pow_const 3).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_pow])
  have hsplit := hInd.integral_fun_comp_mul_comp hΘ_meas hχ_meas
    (f := fun t ↦ t ^ 3) (g := fun t ↦ (1 + t) ^ 3) (by fun_prop) (by fun_prop)
  have hint1 : Integrable (fun ω ↦ 1 + 3 * χ ω) μ :=
    (integrable_const 1).fun_add (hχ_int.const_mul 3)
  rw [show (fun ω ↦ (Θ ω * (1 + χ ω)) ^ 3) = fun ω ↦ (Θ ω) ^ 3 * (1 + χ ω) ^ 3 from
      funext fun _ ↦ by ring, hsplit, integral_pow_eq_of_mem_zero_one hΘ01 hΘ_mean (by norm_num),
    show (fun ω ↦ (1 + χ ω) ^ 3) = fun ω ↦ (1 + 3 * χ ω + 3 * χ ω ^ 2) + χ ω ^ 3 from
      funext fun _ ↦ by ring,
    integral_add (hint1.fun_add (hχ2_int.const_mul 3)) hχ3_int',
    integral_add hint1 (hχ2_int.const_mul 3),
    integral_add (integrable_const 1) (hχ_int.const_mul 3), integral_const_mul,
    integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul, hχ_mean, hχ2_mean, hχ3_mean]; ring

end Moments

section ErrataAndTaylor

/-- **Counterexample to the `β = 1 / ε` grazing scaling** (Remark 4, line 761). -/
theorem erratum_grazing_scaling_beta_inv_diverges {νBar : ℝ} (hν : 0 < νBar) :
    let ν : ℝ → ℝ := fun ε ↦ νBar / ε
    let β : ℝ → ℝ := fun ε ↦ 1 / ε
    (∀ ε : ℝ, 0 < ε → ν ε * β ε = νBar / ε ^ 2) ∧
      Tendsto (fun ε ↦ ν ε * β ε) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, 1 < β ε) := by
  intro ν β
  refine ⟨fun ε _ ↦ by dsimp [ν, β]; ring, ?_, fun ε hε ↦ one_lt_one_div hε.1 hε.2⟩
  have h1 : Tendsto (fun ε : ℝ ↦ ε⁻¹ * ε⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.atTop_mul_atTop₀ tendsto_inv_nhdsGT_zero
  refine (Tendsto.const_mul_atTop hν h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _; dsimp [ν, β]; ring

/-- **Repaired grazing-collision scaling limits** for `ν = ν̄ / ε`, `β = ε`, `ς = 1 / √ε`. -/
theorem repaired_grazing_scaling_limits (νBar : ℝ) :
    let ν : ℝ → ℝ := fun ε ↦ νBar / ε
    let β : ℝ → ℝ := fun ε ↦ ε
    let σ : ℝ → ℝ := fun ε ↦ 1 / Real.sqrt ε
    (∀ ε ∈ Set.Ioc (0 : ℝ) 1, β ε ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ε : ℝ, 0 < ε → ν ε * β ε = νBar) ∧
      Tendsto (fun ε ↦ ν ε * β ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 νBar) ∧
      (∀ ε : ℝ, 0 < ε → ν ε * (β ε) ^ 2 * (1 + (σ ε) ^ 2) = νBar * (1 + ε)) ∧
      Tendsto (fun ε ↦ ν ε * (β ε) ^ 2 * (1 + (σ ε) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 νBar) := by
  intro ν β σ
  refine ⟨fun _ hε ↦ hε, fun ε hε ↦ div_mul_cancel₀ νBar hε.ne', ?_, fun ε hε ↦ ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε; exact (div_mul_cancel₀ νBar hε.ne').symm
  · dsimp [ν, β, σ]; rw [div_pow, one_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']; ring
  · have hlim : Tendsto (fun ε : ℝ ↦ νBar * (1 + ε)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 νBar) := by
      have hc : Continuous (fun ε : ℝ ↦ νBar * (1 + ε)) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp [ν, β, σ]; rw [div_pow, one_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']; ring

private lemma integral_unit_poly4 (a b c d e : ℝ) :
    ∫ x in (0 : ℝ)..1, (a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e) =
      a / 5 + b / 4 + c / 3 + d / 2 + e := by
  have hi : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, x ^ k = (k + 1 : ℝ)⁻¹ := fun k ↦ by
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, one_div]
  have hc : ∀ (m : ℝ) (k : ℕ), IntervalIntegrable (fun x : ℝ ↦ m * x ^ k) volume 0 1 :=
    fun m k ↦ (by fun_prop : Continuous fun x : ℝ ↦ m * x ^ k).intervalIntegrable 0 1
  have hx1 : ∫ x in (0 : ℝ)..1, x = (2 : ℝ)⁻¹ := by
    simpa only [pow_one] using (hi 1).trans (by norm_num)
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun x : ℝ ↦
        a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_add ((by fun_prop : Continuous fun x : ℝ ↦
        a * x ^ 4 + b * x ^ 3 + c * x ^ 2).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x : ℝ ↦ d * x).intervalIntegrable 0 1),
    intervalIntegral.integral_add ((by fun_prop : Continuous fun x : ℝ ↦
        a * x ^ 4 + b * x ^ 3).intervalIntegrable 0 1) (hc c 2),
    intervalIntegral.integral_add (hc a 4) (hc b 3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, hi 4, hi 3, hi 2, hx1]
  norm_num; ring

private lemma int_uv_cube_diff :
    ∫ lam in (0 : ℝ)..1, (∫ lamStar in (0 : ℝ)..1, lamStar * (lamStar - lam) ^ 3) * (1 : ℝ) =
      (1 : ℝ) / 30 := by
  have hinner : ∀ lam : ℝ,
      ∫ lamStar in (0 : ℝ)..1, lamStar * (lamStar - lam) ^ 3 =
        (0 : ℝ) * lam ^ 4 + (-1 / 2) * lam ^ 3 + 1 * lam ^ 2 + (-3 / 4) * lam + 1 / 5 :=
    fun lam ↦ by
    rw [show (fun x : ℝ ↦ x * (x - lam) ^ 3) =
      fun x ↦ 1 * x ^ 4 + (-3 * lam) * x ^ 3 + (3 * lam ^ 2) * x ^ 2 + (-lam ^ 3) * x + 0 from
      funext fun _ ↦ by ring, integral_unit_poly4]; ring
  simp_rw [hinner, mul_one, integral_unit_poly4]; norm_num

/-- First three derivatives of `y ↦ y^3`. -/
lemma cube_derivs (x : ℝ) :
    deriv (fun y : ℝ ↦ y ^ 3) x = 3 * x ^ 2 ∧
      iteratedDeriv 2 (fun y : ℝ ↦ y ^ 3) x = 6 * x ∧
      iteratedDeriv 3 (fun y : ℝ ↦ y ^ 3) x = 6 := by
  have hd1 : ∀ y : ℝ, deriv (fun z : ℝ ↦ z ^ 3) y = 3 * y ^ 2 := fun y ↦ by simp
  have hd2 : ∀ y : ℝ, iteratedDeriv 2 (fun z : ℝ ↦ z ^ 3) y = 6 * y := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun z : ℝ ↦ z ^ 3) = fun w ↦ 3 * w ^ 2 from funext hd1]
    have hda : HasDerivAt (fun w : ℝ ↦ 3 * w ^ 2) (3 * (2 * y)) y :=
      (hasDerivAt_pow 2 y).const_mul 3 |>.congr_deriv (by ring)
    rw [hda.deriv]; ring
  have hd3 : iteratedDeriv 3 (fun z : ℝ ↦ z ^ 3) x = 6 := by
    rw [iteratedDeriv_succ,
      show iteratedDeriv 2 (fun z : ℝ ↦ z ^ 3) = fun w ↦ 6 * w from funext hd2]
    exact (by simpa using (hasDerivAt_id x).const_mul 6 : HasDerivAt (fun w ↦ 6 * w) 6 x).deriv
  exact ⟨hd1 x, hd2 x, hd3⟩

/-- **Counterexample to the third-order remainder formula** (eq. 3.42) on `φ(λ) = λ^3`. -/
theorem erratum_third_order_remainder_coeff :
    let φ : ℝ → ℝ := fun lam ↦ lam ^ 3
    let p : ℝ → ℝ → ℝ := fun lamStar _ ↦ lamStar
    let f : ℝ → ℝ := fun _ ↦ 1
    let exactRem : ℝ := ∫ lam in (0 : ℝ)..1, (∫ lamStar in (0 : ℝ)..1,
      p lamStar lam * (φ lamStar - φ lam - deriv φ lam * (lamStar - lam) -
        (1 / 2) * iteratedDeriv 2 φ lam * (lamStar - lam) ^ 2)) * f lam
    let oneThirdD3 : ℝ := ∫ lam in (0 : ℝ)..1, (∫ lamStar in (0 : ℝ)..1,
      (1 / 3 : ℝ) * p lamStar lam * (lamStar - lam) ^ 3 * iteratedDeriv 3 φ lam) * f lam
    let oneThirdD2 : ℝ := ∫ lam in (0 : ℝ)..1, (∫ lamStar in (0 : ℝ)..1,
      (1 / 3 : ℝ) * p lamStar lam * (lamStar - lam) ^ 3 * iteratedDeriv 2 φ lam) * f lam
    exactRem = 1 / 30 ∧ oneThirdD3 = 1 / 15 ∧ oneThirdD2 = 0 ∧
      oneThirdD3 ≠ exactRem ∧ oneThirdD2 ≠ exactRem := by
  intro φ p f exactRem oneThirdD3 oneThirdD2
  have hexact : exactRem = 1 / 30 := by
    dsimp [exactRem, p, f]
    simp_rw [show ∀ lam lamStar : ℝ,
      lamStar * (φ lamStar - φ lam - deriv φ lam * (lamStar - lam) -
        (1 / 2) * iteratedDeriv 2 φ lam * (lamStar - lam) ^ 2) =
      lamStar * (lamStar - lam) ^ 3 from fun lam lamStar ↦ by
        rw [(cube_derivs lam).1, (cube_derivs lam).2.1]; dsimp [φ]; ring]
    exact int_uv_cube_diff
  have hd3_val : oneThirdD3 = 1 / 15 := by
    dsimp [oneThirdD3, p, f]
    simp_rw [show ∀ lam lamStar : ℝ,
      (1 / 3 : ℝ) * lamStar * (lamStar - lam) ^ 3 * iteratedDeriv 3 φ lam =
      2 * (lamStar * (lamStar - lam) ^ 3) from fun lam _ ↦ by rw [(cube_derivs lam).2.2]; ring,
      intervalIntegral.integral_const_mul, mul_one]
    rw [intervalIntegral.integral_const_mul]
    have h := int_uv_cube_diff; simp_rw [mul_one] at h; rw [h]; norm_num
  have hd2_val : oneThirdD2 = 0 := by
    dsimp [oneThirdD2, p, f]
    have hinner : ∀ lam : ℝ, ∫ lamStar in (0 : ℝ)..1, (1 / 3 : ℝ) * lamStar *
        (lamStar - lam) ^ 3 * iteratedDeriv 2 φ lam =
        2 * lam * (1 / 5 - (3 / 4) * lam + lam ^ 2 - (1 / 2) * lam ^ 3) := fun lam ↦ by
      rw [(cube_derivs lam).2.1, show (fun x : ℝ ↦ (1 / 3 : ℝ) * x * (x - lam) ^ 3 * (6 * lam)) =
        fun x ↦ (2 * lam) * (1 * x ^ 4 + (-3 * lam) * x ^ 3 + (3 * lam ^ 2) * x ^ 2 +
          (-lam ^ 3) * x + 0) from funext fun _ ↦ by ring,
        intervalIntegral.integral_const_mul, integral_unit_poly4]; ring
    simp_rw [hinner, mul_one]
    rw [show (fun lam : ℝ ↦ 2 * lam * (1 / 5 - (3 / 4) * lam + lam ^ 2 - (1 / 2) * lam ^ 3)) =
      fun lam ↦ (-1 : ℝ) * lam ^ 4 + 2 * lam ^ 3 + (-3 / 2) * lam ^ 2 + (2 / 5) * lam + 0 from
      funext fun _ ↦ by ring, integral_unit_poly4]; norm_num
  refine ⟨hexact, hd3_val, hd2_val, ?_, ?_⟩ <;> linarith

/-- **Global `C³(ℝ)` quadratic Lagrange Taylor remainder bound**. -/
theorem abs_taylor_deg2_add_le {φ : ℝ → ℝ} {C₃ : ℝ} (hφ : ContDiff ℝ 3 φ)
    (hC₃ : ∀ y, |iteratedDeriv 3 φ y| ≤ C₃) (x h : ℝ) :
    |φ (x + h) - (φ x + deriv φ x * h + (1 / 2) * iteratedDeriv 2 φ x * h ^ 2)| ≤
      (C₃ / 6) * |h| ^ 3 := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hne : x ≠ x + h := fun heq ↦ hh (by linarith)
    have hu : UniqueDiffOn ℝ (Set.uIcc x (x + h)) := uniqueDiffOn_uIcc hne
    obtain ⟨ξ, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne hφ.contDiffOn
    have hx_mem : x ∈ Set.uIcc x (x + h) := Set.left_mem_uIcc
    have hd1 : iteratedDerivWithin 1 φ (Set.uIcc x (x + h)) x = deriv φ x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, ← iteratedDeriv_one,
        iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv hu (hφ.of_le (by norm_num)).contDiffAt hx_mem]
    have hd2 : iteratedDerivWithin 2 φ (Set.uIcc x (x + h)) x = iteratedDeriv 2 φ x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv hu (hφ.of_le (by norm_num)).contDiffAt hx_mem]
    have hpoly : taylorWithinEval φ 2 (Set.uIcc x (x + h)) x (x + h) =
        φ x + deriv φ x * h + (1 / 2) * iteratedDeriv 2 φ x * h ^ 2 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, smul_eq_mul,
        hd1, hd2, add_sub_cancel_left]; ring
    rw [hpoly, add_sub_cancel_left] at hrem
    have hfac : ((Nat.factorial (2 + 1) : ℕ) : ℝ) = 6 := by norm_num
    rw [hrem, hfac, abs_div, abs_mul, abs_pow, show |(6 : ℝ)| = 6 by norm_num]
    linarith [mul_le_mul_of_nonneg_right (hC₃ ξ) (pow_nonneg (abs_nonneg h) 3)]

private lemma eq_zero_at_endpoints_of_tsupport_Ioo {g : ℝ → ℝ}
    (hsupp : tsupport g ⊆ Set.Ioo (0 : ℝ) 1) : g 0 = 0 ∧ g 1 = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).1.ne' rfl,
    image_eq_zero_of_notMem_tsupport fun h ↦ (hsupp h).2.ne rfl⟩

/-- **Counterexample to Eq. `(3.42)` on a smooth test function in `C_c^∞((0, 1))`**:
for `p ≡ 1`, `f ≡ 1`, `ν = β = 1`, `χ ≡ 0`, and every interpolation weight `τ : ℝ`, the literal
Eq. `(3.42)` integral with `∂²_λ φ(λ̄)` vanishes while the exact third-order Taylor remainder is
strictly negative (`-2 * ∫_0^1 φ < 0`). -/
theorem erratum_third_order_remainder_bump :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 ∧
      (∀ lam, 0 ≤ φ lam) ∧ 0 < ∫ lam in (0 : ℝ)..1, φ lam ∧
      ∀ τ : ℝ,
        let barLam : ℝ → ℝ → ℝ := fun lam lamStar ↦ τ * lamStar + (1 - τ) * lam
        let exactRem : ℝ := ∫ lam in (0 : ℝ)..1, ∫ lamStar in (0 : ℝ)..1,
          (φ lamStar - φ lam - deriv φ lam * (lamStar - lam) -
            (1 / 2) * iteratedDeriv 2 φ lam * (lamStar - lam) ^ 2)
        let oneThirdD2 : ℝ := ∫ lam in (0 : ℝ)..1, ∫ lamStar in (0 : ℝ)..1,
          (1 / 3 : ℝ) * (lamStar - lam) ^ 3 * iteratedDeriv 2 φ (barLam lam lamStar)
        exactRem = -2 * ∫ lam in (0 : ℝ)..1, φ lam ∧
          oneThirdD2 = 0 ∧ oneThirdD2 ≠ exactRem := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := fun x ↦ b (x - 1 / 2) + b (1 / 2 - x)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((b.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)).add
      ((b.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id))
  have hφ_supp : tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 := by
    have hsub : Function.support φ ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
      intro x hx
      by_contra hn
      simp only [Set.mem_Icc, not_and_or, not_le] at hn
      have hdist : (1 / 4 : ℝ) ≤ dist (x - 1 / 2) 0 ∧ (1 / 4 : ℝ) ≤ dist (1 / 2 - x) 0 := by
        rw [Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_sub_comm (1 / 2) x]
        rcases hn with h | h
        · have h1 : (1 / 4 : ℝ) < |x - 1 / 2| := by rw [lt_abs]; right; linarith
          exact ⟨h1.le, h1.le⟩
        · have h1 : (1 / 4 : ℝ) < |x - 1 / 2| := by rw [lt_abs]; left; linarith
          exact ⟨h1.le, h1.le⟩
      exact Function.mem_support.mp hx (by
        dsimp only [φ]
        rw [b.zero_of_le_dist hdist.1, b.zero_of_le_dist hdist.2, add_zero])
    exact (closure_minimal hsub isClosed_Icc).trans fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hφ_nonneg : ∀ lam, 0 ≤ φ lam := fun lam ↦
    add_nonneg (b.nonneg' _) (b.nonneg' _)
  have hφ_int_pos : 0 < ∫ lam in (0 : ℝ)..1, φ lam := by
    refine intervalIntegral.integral_pos zero_lt_one hφ_smooth.continuous.continuousOn
      (fun lam _ ↦ hφ_nonneg lam) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only [φ]
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    rw [sub_self, hb0]
    norm_num
  have hφ_symm : ∀ u, φ (1 - u) = φ u := fun u ↦ by
    dsimp only [φ]
    rw [show 1 - u - 1 / 2 = 1 / 2 - u by ring, show 1 / 2 - (1 - u) = u - 1 / 2 by ring,
      add_comm]
  have hφ1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by norm_num)
  have hφ2 : ContDiff ℝ 2 φ := hφ_smooth.of_le (by norm_num)
  have hd1_symm : ∀ u, deriv φ (1 - u) = -deriv φ u := fun u ↦ by
    have hcomp : HasDerivAt (fun x ↦ φ (1 - x)) (deriv φ (1 - u) * (-1)) u := by
      have h1 := (hφ1.differentiable one_ne_zero (1 - u)).hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      exact h1.comp u h2
    have heq : (fun x ↦ φ (1 - x)) = φ := funext hφ_symm
    rw [heq] at hcomp
    linarith [hcomp.unique (hφ1.differentiable one_ne_zero u).hasDerivAt]
  have hd2_symm : ∀ u, iteratedDeriv 2 φ (1 - u) = iteratedDeriv 2 φ u := fun u ↦ by
    have hd1_smooth : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ2).2.2
    have hcomp : HasDerivAt (fun x ↦ deriv φ (1 - x)) (deriv (deriv φ) (1 - u) * (-1)) u := by
      have h1 := (hd1_smooth.differentiable one_ne_zero (1 - u)).hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      exact h1.comp u h2
    have heq : (fun x ↦ deriv φ (1 - x)) = fun x ↦ -deriv φ x := funext hd1_symm
    rw [heq] at hcomp
    have hneg := (hd1_smooth.differentiable one_ne_zero u).hasDerivAt.neg
    have huniq := hcomp.unique hneg
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    linarith
  have hd1_supp : tsupport (deriv φ) ⊆ Set.Ioo (0 : ℝ) 1 :=
    tsupport_deriv_subset.trans hφ_supp
  have hbd0 := eq_zero_at_endpoints_of_tsupport_Ioo hφ_supp
  have hbd1 := eq_zero_at_endpoints_of_tsupport_Ioo hd1_supp
  refine ⟨φ, hφ_smooth, hφ_supp, hφ_nonneg, hφ_int_pos, fun τ ↦ ?_⟩
  intro barLam exactRem oneThirdD2
  set I : ℝ := ∫ lam in (0 : ℝ)..1, φ lam
  have hd2_cont : Continuous (iteratedDeriv 2 φ) := hφ2.continuous_iteratedDeriv 2 le_rfl
  have hd1_cont : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
  have hibp1 : ∫ lam in (0 : ℝ)..1, (1 / 2 - lam) * deriv φ lam = I := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun lam : ℝ ↦ 1 / 2 - lam)
      (u' := fun _ ↦ (-1 : ℝ)) (v := φ) (v' := deriv φ)
      (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_sub (1 / 2 : ℝ)))
      (fun x _ ↦ (hφ1.differentiable one_ne_zero x).hasDerivAt)
      (continuous_const.intervalIntegrable 0 1) (hd1_cont.intervalIntegrable 0 1)
    rw [hbd0.1, hbd0.2, mul_zero, mul_zero, sub_self, zero_sub,
      show (fun x : ℝ ↦ (-1 : ℝ) * φ x) = fun x ↦ -(φ x) from funext fun _ ↦ by ring,
      intervalIntegral.integral_neg, neg_neg] at h1
    exact h1
  have hibp2_step1 : ∫ lam in (0 : ℝ)..1, (lam ^ 2 - lam + 1 / 3) * deriv (deriv φ) lam =
      -∫ lam in (0 : ℝ)..1, (2 * lam - 1) * deriv φ lam := by
    have hd1_smooth : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ2).2.2
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun lam : ℝ ↦ lam ^ 2 - lam + 1 / 3) (u' := fun lam : ℝ ↦ 2 * lam - 1)
      (v := deriv φ) (v' := deriv (deriv φ))
      (fun x _ ↦ by
        have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact ((hp.sub (hasDerivAt_id x)).add_const _).congr_deriv (by ring))
      (fun x _ ↦ (hd1_smooth.differentiable one_ne_zero x).hasDerivAt)
      ((by fun_prop : Continuous fun lam : ℝ ↦ 2 * lam - 1).intervalIntegrable 0 1)
      ((hd1_smooth.continuous_deriv le_rfl).intervalIntegrable 0 1)
    rw [hbd1.1, hbd1.2, mul_zero, mul_zero, sub_self, zero_sub] at h1
    exact h1
  have hibp2_step2 : ∫ lam in (0 : ℝ)..1, (2 * lam - 1) * deriv φ lam = -2 * I := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun lam : ℝ ↦ 2 * lam - 1) (u' := fun _ ↦ (2 : ℝ))
      (v := φ) (v' := deriv φ)
      (fun x _ ↦ (((hasDerivAt_id x).const_mul 2).sub_const 1).congr_deriv (by ring))
      (fun x _ ↦ (hφ1.differentiable one_ne_zero x).hasDerivAt)
      (continuous_const.intervalIntegrable 0 1) (hd1_cont.intervalIntegrable 0 1)
    rw [hbd0.1, hbd0.2, mul_zero, mul_zero, sub_self, zero_sub] at h1
    rw [h1, intervalIntegral.integral_const_mul]
    change -(2 * I) = -2 * I
    ring
  have hibp2 : ∫ lam in (0 : ℝ)..1, (lam ^ 2 - lam + 1 / 3) * iteratedDeriv 2 φ lam = 2 * I := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hibp2_step1, hibp2_step2]; ring
  have hinner : ∀ lam : ℝ, ∫ lamStar in (0 : ℝ)..1,
      (φ lamStar - φ lam - deriv φ lam * (lamStar - lam) -
        (1 / 2) * iteratedDeriv 2 φ lam * (lamStar - lam) ^ 2) =
      I - φ lam - deriv φ lam * (1 / 2 - lam) -
        (1 / 2) * iteratedDeriv 2 φ lam * (lam ^ 2 - lam + 1 / 3) := fun lam ↦ by
    have hc1 : IntervalIntegrable (fun lamStar ↦ φ lamStar - φ lam) volume 0 1 :=
      (hφ_smooth.continuous.sub continuous_const).intervalIntegrable 0 1
    have hc2 : IntervalIntegrable (fun lamStar ↦ deriv φ lam * (lamStar - lam)) volume 0 1 :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 0 1
    have hc3 : IntervalIntegrable
        (fun lamStar ↦ (1 / 2) * iteratedDeriv 2 φ lam * (lamStar - lam) ^ 2) volume 0 1 :=
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable 0 1
    have hpoly1 : ∫ lamStar in (0 : ℝ)..1, lamStar - lam = 1 / 2 - lam := by
      have hp := integral_unit_poly4 0 0 0 1 (-lam)
      rw [show (fun x : ℝ ↦ x - lam) = fun x ↦
        0 * x ^ 4 + 0 * x ^ 3 + 0 * x ^ 2 + 1 * x + (-lam) from funext fun _ ↦ by ring, hp]
      ring
    have hpoly2 : ∫ lamStar in (0 : ℝ)..1, (lamStar - lam) ^ 2 = lam ^ 2 - lam + 1 / 3 := by
      have hp := integral_unit_poly4 0 0 1 (-2 * lam) (lam ^ 2)
      rw [show (fun x : ℝ ↦ (x - lam) ^ 2) = fun x ↦
        0 * x ^ 4 + 0 * x ^ 3 + 1 * x ^ 2 + (-2 * lam) * x + lam ^ 2 from
        funext fun _ ↦ by ring, hp]
      ring
    rw [intervalIntegral.integral_sub (hc1.sub hc2) hc3, intervalIntegral.integral_sub hc1 hc2,
      intervalIntegral.integral_sub (hφ_smooth.continuous.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hpoly1, hpoly2]
    simp only [sub_zero, one_smul]
    rfl
  have hexact : exactRem = -2 * I := by
    dsimp only [exactRem]
    simp_rw [hinner]
    have hi0 : IntervalIntegrable (fun lam ↦ I - φ lam) volume 0 1 :=
      (continuous_const.sub hφ_smooth.continuous).intervalIntegrable 0 1
    have hi1 : IntervalIntegrable (fun lam ↦ deriv φ lam * (1 / 2 - lam)) volume 0 1 :=
      (hd1_cont.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun lam ↦ (1 / 2) * iteratedDeriv 2 φ lam * (lam ^ 2 - lam + 1 / 3)) volume 0 1 :=
      ((continuous_const.mul hd2_cont).mul (by fun_prop)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (hi0.sub hi1) hi2, intervalIntegral.integral_sub hi0 hi1,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
        (hφ_smooth.continuous.intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      show (fun lam ↦ deriv φ lam * (1 / 2 - lam)) = fun lam ↦ (1 / 2 - lam) * deriv φ lam from
        funext fun _ ↦ by ring,
      hibp1,
      show (fun lam ↦ (1 / 2) * iteratedDeriv 2 φ lam * (lam ^ 2 - lam + 1 / 3)) =
        fun lam ↦ (1 / 2) * ((lam ^ 2 - lam + 1 / 3) * iteratedDeriv 2 φ lam) from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, hibp2]
    change (I - I) - I - (1 / 2) * (2 * I) = -2 * I
    ring
  have hd2_neg : oneThirdD2 = -oneThirdD2 := by
    have hflip1 : oneThirdD2 = ∫ lam in (0 : ℝ)..1, ∫ lamStar in (0 : ℝ)..1,
        (1 / 3 : ℝ) * (lamStar - (1 - lam)) ^ 3 * iteratedDeriv 2 φ (barLam (1 - lam) lamStar) := by
      dsimp only [oneThirdD2]
      simpa using (intervalIntegral.integral_comp_sub_left
        (fun lam ↦ ∫ lamStar in (0 : ℝ)..1,
          (1 / 3 : ℝ) * (lamStar - lam) ^ 3 * iteratedDeriv 2 φ (barLam lam lamStar))
        (a := (0 : ℝ)) (b := (1 : ℝ)) (1 : ℝ)).symm
    have hflip2 : ∀ lam : ℝ, ∫ lamStar in (0 : ℝ)..1,
        (1 / 3 : ℝ) * (lamStar - (1 - lam)) ^ 3 * iteratedDeriv 2 φ (barLam (1 - lam) lamStar) =
      -∫ lamStar in (0 : ℝ)..1,
        (1 / 3 : ℝ) * (lamStar - lam) ^ 3 * iteratedDeriv 2 φ (barLam lam lamStar) := fun lam ↦ by
      have hc := (intervalIntegral.integral_comp_sub_left
        (fun lamStar ↦ (1 / 3 : ℝ) * (lamStar - (1 - lam)) ^ 3 *
          iteratedDeriv 2 φ (barLam (1 - lam) lamStar)) (a := (0 : ℝ)) (b := (1 : ℝ)) (1 : ℝ)).symm
      simp only [sub_zero, sub_self] at hc
      rw [hc, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun lamStar _ ↦ ?_
      rw [show barLam (1 - lam) (1 - lamStar) = 1 - barLam lam lamStar by dsimp [barLam]; ring,
        hd2_symm (barLam lam lamStar)]
      ring
    calc oneThirdD2 = ∫ lam in (0 : ℝ)..1, ∫ lamStar in (0 : ℝ)..1,
          (1 / 3 : ℝ) * (lamStar - (1 - lam)) ^ 3 *
            iteratedDeriv 2 φ (barLam (1 - lam) lamStar) := hflip1
      _ = ∫ lam in (0 : ℝ)..1, -∫ lamStar in (0 : ℝ)..1,
          (1 / 3 : ℝ) * (lamStar - lam) ^ 3 * iteratedDeriv 2 φ (barLam lam lamStar) := by
          refine intervalIntegral.integral_congr fun lam _ ↦ hflip2 lam
      _ = -oneThirdD2 := by rw [intervalIntegral.integral_neg]
  have hd2_zero : oneThirdD2 = 0 := by linarith
  refine ⟨hexact, hd2_zero, ?_⟩
  rw [hd2_zero, hexact]
  linarith

end ErrataAndTaylor

end Papers.arxiv_2307_12044
