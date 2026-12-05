module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Alexeenko, Vasileios Charisopoulos,
   "Reducing Aggregate Electric Vehicle Battery Capacity through Sharing", arXiv:2304.10461
   (v1), https://arxiv.org/abs/2304.10461. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10461.InnerApprox
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.LogSobolev.Herbst
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Appendix B: Gaussian Capacity Reduction Analysis

Formalization of Appendix B (`\label{sec:app-gaus_ex}`, `appendix.tex:21-79`) of
`arXiv:2304.10461v1`: exact half-normal mean, sharp `\sigma`-sub-Gaussianity via Gaussian
log-Sobolev/Herbst concentration (`appendix.tex:57`), `(P-SI)` and `(P-S)` feasibility, quantile
and relative capacity reduction formulas, `\Omega(N\sigma)` `sInf` capacity savings, Case-1
refutations, and an unconditional 20-driver Gaussian witness.

## Main declarations

- `halfNormal_integral_eq`, `hasSubgaussianMGF_halfNormal`: half-normal mean and sharp
  `\sigma`-sub-Gaussian MGF bound (`appendix.tex:47-61`).
- `gaussian_innerApprox_feasible`, `gaussian_shared_feasible`: `(P-SI)` and `(P-S)` feasibility
  (`appendix.tex:37-68`).
- `cdf_gaussianReal_zero_one_mem_Ioo`, `cdf_gaussianReal_mul_one_add_eq`,
  `quantileCapacity_gaussianReal`: normal CDF bounds and `F_i^{-1}(\Phi(\mu)) = \mu(1+\sigma)`.
- `gaussian_capacity_reduction_omega`, `gaussian_capacity_reduction_omega_of_hasLaw`,
  `gaussian_capacity_reduction_sInf_innerApprox`, `gaussian_capacity_reduction_sInf_shared`,
  `gaussian_capacity_reduction_sInf_shared_nonneg`, `gaussian_relativeCapacityReduction_eq`:
  exact, `sInf`, relative, and `\Omega(N\sigma)` capacity savings (`appendix.tex:32-36`, `65-78`).
- `not_exp_tail_le_of_log_threshold`, `gaussian_capacity_reduction_false_of_small_mean`:
  Case-1 refutations (`appendix.tex:62`, `72-73`).
- `exists_nonDegenerate_gaussianBenchmark_witness`: 20-driver Gaussian witness (`\mu=\sigma=1`).

## Source correspondence & formalization notes

- `appendix.tex:21-79`
- See `Papers/arxiv_2304_10461/README.md` (`## Formalization Notes`) regarding `t` in
  `appendix.tex:62` and the algebraic coefficients in `appendix.tex:72-73`.
-/

namespace Papers.arxiv_2304_10461

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

public section

private theorem max_zero_eq_add_abs_div_two (x : ℝ) : max 0 x = (x + |x|) / 2 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, abs_of_nonneg hx]; ring
  · rw [max_eq_left hx, abs_of_nonpos hx]; ring

private theorem halfNormal_integral_gaussianReal {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ x, max 0 x ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ = σ / Real.sqrt (2 * Real.pi) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
    (logSobolevInequality_gaussianReal 0 v).integrable_of_lipschitzWith LipschitzWith.id
  have hint_abs : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 v) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 v
  simp_rw [max_zero_eq_add_abs_div_two]
  rw [integral_div, integral_add hint_id hint_abs, integral_id_gaussianReal,
    TauCeti.Probability.integral_abs_gaussianReal v, zero_add]
  have hcoe : (v : ℝ) = σ ^ 2 := rfl
  rw [hcoe, show (2 : ℝ) * σ ^ 2 / Real.pi = (2 * σ / Real.sqrt (2 * Real.pi)) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring, Real.sqrt_sq (by positivity)]
  ring

/-- The positive part `\max(0, \zeta)` of a centered Gaussian variable
`\zeta \sim \mathcal{N}(0, \sigma^2)` (`0 < \sigma`) has expectation `\sigma / \sqrt{2\pi}`
(`\label{sec:app-gaus_ex}`, `appendix.tex:47-52`). -/
theorem halfNormal_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hζ : HasLaw ζ (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, max 0 (ζ ω) ∂P = σ / Real.sqrt (2 * Real.pi) := by
  rw [← integral_map hζ.aemeasurable (by fun_prop), hζ.map_eq]
  exact halfNormal_integral_gaussianReal hσ.le

/-- Sharp `\sigma`-sub-Gaussian MGF bound (`HasSubgaussianMGF ... ⟨\sigma^2, ...⟩`) for the
centered positive part of any `\mathcal{N}(0, \sigma^2)` random variable (`0 < \sigma`)
(`\label{sec:app-gaus_ex}`, `appendix.tex:57-61`). -/
theorem hasSubgaussianMGF_halfNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hζ : HasLaw ζ (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasSubgaussianMGF (fun ω ↦ max 0 (ζ ω) - σ / Real.sqrt (2 * Real.pi))
      ⟨σ ^ 2, sq_nonneg σ⟩ P := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ max (0 : ℝ) x) := by
    simpa using (LipschitzWith.const (0 : ℝ)).max LipschitzWith.id
  have hint : ∫ y, max 0 y ∂gaussianReal 0 v = σ / Real.sqrt (2 * Real.pi) :=
    halfNormal_integral_gaussianReal hσ.le
  have hsub : HasSubgaussianMGF (fun x : ℝ ↦ max 0 x - σ / Real.sqrt (2 * Real.pi))
      v (gaussianReal 0 v) := by
    have h :=
      (logSobolevInequality_gaussianReal 0 v).hasSubgaussianMGF_sub_integral_of_lipschitzWith hlip
    simpa only [one_pow, mul_one, hint] using h
  rw [← hζ.map_eq] at hsub
  exact hsub.of_map hζ.aemeasurable

private theorem sqrt_two_mul_nat {b : ℝ} {N : ℕ} (hN : 0 < (N : ℝ)) :
    Real.sqrt (2 * (N : ℝ) * b) = (N : ℝ) * Real.sqrt (2 * b / (N : ℝ)) := by
  have harg : 2 * (N : ℝ) * b = (N : ℝ) ^ 2 * (2 * b / (N : ℝ)) := by field_simp
  rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN.le]

/-- Under independent Gaussian trip energies `\xi_i \sim \mathcal{N}(\mu, \sigma^2)`, choosing
personal capacities `x_i = \mu` and shared capacity
`s = N \sigma / \sqrt{2\pi} + \sigma \sqrt{2 N \log(1 / (1 - \alpha))}` is feasible for the
inner-approximation problem `(P-SI)` (`\label{sec:app-gaus_ex}`, `appendix.tex:39-68`). -/
theorem gaussian_innerApprox_feasible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {ξ : Fin N → Ω → ℝ} {μ σ α : ℝ}
    (hσ : 0 < σ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let x : Fin N → ℝ := fun _ ↦ μ
    let s : ℝ := (N : ℝ) * σ / Real.sqrt (2 * Real.pi) +
      σ * Real.sqrt (2 * (N : ℝ) * Real.log (1 / (1 - α)))
    IsFeasibleInnerApprox P ξ α x s := by
  intro x s
  rw [isFeasibleInnerApprox_iff]
  by_cases hN : N = 0
  · subst hN
    have huniv : {ω | totalShortfall x (fun j ↦ ξ j ω) ≤ s} = Set.univ := by
      ext ω; rw [Set.mem_ofPred_eq, totalShortfall_def]; simp [s]
    rw [huniv, measure_univ]; exact ENNReal.ofReal_le_one.mpr hα₁.le
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have h1mα : 0 < 1 - α := sub_pos.mpr hα₁
    have hlog_nonneg : 0 ≤ Real.log (1 / (1 - α)) :=
      Real.log_nonneg ((one_le_div h1mα).mpr (by linarith))
    let Y : Fin N → Ω → ℝ := fun i ω ↦ max 0 (ξ i ω - μ) - σ / Real.sqrt (2 * Real.pi)
    have hindepY : iIndepFun Y P :=
      hindep.comp (fun _ z ↦ max 0 (z - μ) - σ / Real.sqrt (2 * Real.pi)) (fun _ ↦ by fun_prop)
    have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasSubgaussianMGF (Y i) ⟨σ ^ 2, sq_nonneg σ⟩ P := fun i _ ↦
      hasSubgaussianMGF_halfNormal hσ (by simpa using gaussianReal_sub_const (hlaw i) μ)
    let t : ℝ := σ * Real.sqrt (2 * (N : ℝ) * Real.log (1 / (1 - α)))
    have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepY hsubG (ε := t)
      (by positivity)
    have hsum_eq : ∀ ω, ∑ i : Fin N, Y i ω =
        totalShortfall x (fun j ↦ ξ j ω) - (N : ℝ) * σ / Real.sqrt (2 * Real.pi) := by
      intro ω
      simp only [Y, totalShortfall_def, shortfall_def, x]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp_rw [max_comm (0 : ℝ)]; ring
    have hevent_eq : {ω | t ≤ ∑ i : Fin N, Y i ω} = {ω | s ≤ totalShortfall x (fun j ↦ ξ j ω)} := by
      ext ω; simp only [Set.mem_ofPred_eq, hsum_eq ω, s, t]; constructor <;> intro h <;> linarith
    rw [hevent_eq] at htail
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hden : 2 * NNReal.toReal (∑ _i ∈ (Finset.univ : Finset (Fin N)),
        (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) = 2 * (N : ℝ) * σ ^ 2 := by
      have hsum : (∑ _i ∈ (Finset.univ : Finset (Fin N)), v) = (N : ℝ≥0) * v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change 2 * NNReal.toReal (∑ _i ∈ (Finset.univ : Finset (Fin N)), v) = 2 * (N : ℝ) * σ ^ 2
      rw [hsum, NNReal.coe_mul, NNReal.coe_natCast]
      change 2 * ((N : ℝ) * σ ^ 2) = 2 * (N : ℝ) * σ ^ 2
      ring
    have hexp_eq : Real.exp (-t ^ 2 / (2 * NNReal.toReal (∑ _i ∈ (Finset.univ : Finset (Fin N)),
        (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)))) = 1 - α := by
      have htsq : t ^ 2 = σ ^ 2 * (2 * (N : ℝ) * Real.log (1 / (1 - α))) := by
        simp only [t, mul_pow, Real.sq_sqrt (by positivity : 0 ≤
          2 * (N : ℝ) * Real.log (1 / (1 - α)))]
      rw [htsq, hden, neg_div, show (σ ^ 2 * (2 * (N : ℝ) * Real.log (1 / (1 - α)))) /
          (2 * (N : ℝ) * σ ^ 2) = Real.log (1 / (1 - α)) by field_simp,
        one_div, Real.log_inv, neg_neg, Real.exp_log h1mα]
    rw [hexp_eq] at htail
    let S : Ω → ℝ := fun ω ↦ totalShortfall x (fun j ↦ ξ j ω)
    have hS_eq : S = fun ω ↦ ∑ i : Fin N, max (ξ i ω - μ) 0 := by
      ext ω
      simp only [S, totalShortfall_def, shortfall_def, x]
    have hS_aem : AEMeasurable S P := by
      rw [hS_eq]
      exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        AEMeasurable.sup ((hlaw i).aemeasurable.sub aemeasurable_const) aemeasurable_const
    have hgt_le : P {ω | s < S ω} ≤ ENNReal.ofReal (1 - α) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal ((ENNReal.toReal_mono (measure_ne_top P _)
        (measure_mono (show {ω | s < S ω} ⊆ {ω | s ≤ totalShortfall x (fun j ↦ ξ j ω)} from
          fun _ h ↦ le_of_lt (show s < totalShortfall x (fun j ↦ ξ j _) from h)))).trans htail)
    have hcompl_eq : P {ω | S ω ≤ s} = 1 - P {ω | s < S ω} := by
      have : IsProbabilityMeasure (P.map S) :=
        (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
      have hsum_one : (P.map S) (Set.Iic s) + (P.map S) (Set.Ioi s) = 1 := by
        rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
          Set.Iic_union_Ioi, measure_univ]
      rw [Measure.map_apply_of_aemeasurable hS_aem measurableSet_Iic,
        Measure.map_apply_of_aemeasurable hS_aem measurableSet_Ioi] at hsum_one
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hsum_one
    change ENNReal.ofReal α ≤ P {ω | S ω ≤ s}
    rw [hcompl_eq, show ENNReal.ofReal α = 1 - ENNReal.ofReal (1 - α) by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h1mα.le]; congr 1; ring]
    exact tsub_le_tsub_left hgt_le 1

/-- Corollary combining `gaussian_innerApprox_feasible` with the inner-approximation feasibility
guarantee `inner_approx_feasible`: under any shortfall-minimizing
allocation rule `f`, the Gaussian configuration `x_i = \mu`,
`s = N \sigma / \sqrt{2\pi} + \sigma \sqrt{2 N \log(1 / (1 - \alpha))}` is feasible for the
shared battery sizing problem `(P-S)` (`\label{sec:app-gaus_ex}`, `appendix.tex:37-68`). -/
theorem gaussian_shared_feasible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {ξ : Fin N → Ω → ℝ} {μ σ α : ℝ}
    {f : AllocationRule (Fin N)} (hf : IsShortfallMinimizing f)
    (hσ : 0 < σ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let x : Fin N → ℝ := fun _ ↦ μ
    let s : ℝ := (N : ℝ) * σ / Real.sqrt (2 * Real.pi) +
      σ * Real.sqrt (2 * (N : ℝ) * Real.log (1 / (1 - α)))
    IsFeasibleShared P ξ (fun _ ↦ α) f x s :=
  inner_approx_feasible hf (gaussian_innerApprox_feasible hσ hα₀ hα₁ hindep hlaw)
    (fun _ ↦ le_rfl)

private theorem gaussian_savings_omega_core {μ σ α : ℝ}
    (hσ : 0 < σ) (hα₀ : 0 < α) (hα₁ : α < 1) (hμ : 1 / Real.sqrt (2 * Real.pi) < μ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (M : ℕ), N₀ ≤ M →
      let xM : Fin M → ℝ := fun _ ↦ μ
      let sM : ℝ := (M : ℝ) * σ / Real.sqrt (2 * Real.pi) +
        σ * Real.sqrt (2 * (M : ℝ) * Real.log (1 / (1 - α)))
      c * ((M : ℝ) * σ) ≤
        nonSharedCapacity (fun _ : Fin M ↦ μ * (1 + σ)) - sharedCapacity xM sM := by
  have hlog_nonneg : 0 ≤ Real.log (1 / (1 - α)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hα₁)).mpr (by linarith))
  let c₀ : ℝ := μ - 1 / Real.sqrt (2 * Real.pi)
  have hc₀_pos : 0 < c₀ := sub_pos.mpr hμ
  let K : ℝ := (2 * Real.log (1 / (1 - α))) / (c₀ / 2) ^ 2
  refine ⟨c₀ / 2, half_pos hc₀_pos, Nat.ceil K + 1, fun M hM ↦ ?_⟩
  intro xM sM
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM_ge : K ≤ (M : ℝ) := (Nat.le_ceil K).trans (Nat.cast_le.mpr (by omega))
  rw [nonSharedCapacity_def, sharedCapacity_def]
  simp only [xM, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sM,
    sqrt_two_mul_nat hM_pos]
  have hrad_le : Real.sqrt (2 * Real.log (1 / (1 - α)) / (M : ℝ)) ≤ c₀ / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (div_le_iff₀ hM_pos).mpr ?_⟩
    linarith [(div_le_iff₀ (sq_pos_of_pos (half_pos hc₀_pos))).mp hM_ge]
  have hdiff_eq : (M : ℝ) * (μ * (1 + σ)) -
      ((M : ℝ) * σ / Real.sqrt (2 * Real.pi) +
        σ * ((M : ℝ) * Real.sqrt (2 * Real.log (1 / (1 - α)) / (M : ℝ))) +
        (M : ℝ) * μ) =
      ((M : ℝ) * σ) * (c₀ - Real.sqrt (2 * Real.log (1 / (1 - α)) / (M : ℝ))) := by
    simp only [c₀]; ring
  rw [hdiff_eq]
  have hmul := mul_le_mul_of_nonneg_left (show c₀ / 2 ≤ c₀ -
    Real.sqrt (2 * Real.log (1 / (1 - α)) / (M : ℝ)) by linarith)
    (show 0 ≤ (M : ℝ) * σ by positivity)
  linarith

/-- Under the Gaussian benchmark where quantiles equal `F_i^{-1}(\alpha) = \mu(1 + \sigma)`
with `1 / \sqrt{2\pi} < \mu`, the aggregate capacity savings `nonSharedCapacity - sharedCapacity`
achieved by `(x, s)` equals
`N \sigma (\mu - 1/\sqrt{2\pi} - \sqrt{2 \log(1 / (1 - \alpha)) / N})` for `N \ge 1`, and is
bounded below by `((\mu - 1/\sqrt{2\pi}) / 2) N \sigma` for all sufficiently large `N`,
establishing `\Omega(N\sigma)` capacity savings (`\label{sec:app-gaus_ex}`, `appendix.tex:32-36`,
`65-78`). -/
theorem gaussian_capacity_reduction_omega {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ξ : Fin N → Ω → ℝ} {μ σ α : ℝ}
    (hσ : 0 < σ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hμ : 1 / Real.sqrt (2 * Real.pi) < μ)
    (hquant : ∀ i : Fin N, quantileCapacity P ξ (fun _ ↦ α) i = μ * (1 + σ)) :
    let x : Fin N → ℝ := fun _ ↦ μ
    let s : ℝ := (N : ℝ) * σ / Real.sqrt (2 * Real.pi) +
      σ * Real.sqrt (2 * (N : ℝ) * Real.log (1 / (1 - α)))
    (1 ≤ N →
      nonSharedCapacity (fun i ↦ quantileCapacity P ξ (fun _ ↦ α) i) - sharedCapacity x s =
        (N : ℝ) * σ * (μ - 1 / Real.sqrt (2 * Real.pi) -
          Real.sqrt (2 * Real.log (1 / (1 - α)) / (N : ℝ)))) ∧
    (∃ c > 0, ∃ N₀ : ℕ, ∀ (M : ℕ), N₀ ≤ M →
      let xM : Fin M → ℝ := fun _ ↦ μ
      let sM : ℝ := (M : ℝ) * σ / Real.sqrt (2 * Real.pi) +
        σ * Real.sqrt (2 * (M : ℝ) * Real.log (1 / (1 - α)))
      c * ((M : ℝ) * σ) ≤
        nonSharedCapacity (fun _ : Fin M ↦ μ * (1 + σ)) - sharedCapacity xM sM) := by
  intro x s
  refine ⟨fun hN1 ↦ ?_, gaussian_savings_omega_core hσ hα₀ hα₁ hμ⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN1)
  rw [nonSharedCapacity_def, sharedCapacity_def]
  simp only [hquant, x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s,
    sqrt_two_mul_nat hN_pos]
  ring

/-- For any `\mu \in \mathbb{R}`, the standard normal CDF value `\alpha = \Phi(\mu)` satisfies
`0 < \alpha` and `\alpha < 1` (`\label{sec:app-gaus_ex}`, `appendix.tex:32`). -/
theorem cdf_gaussianReal_zero_one_mem_Ioo (μ : ℝ) :
    0 < cdf (gaussianReal 0 1) μ ∧ cdf (gaussianReal 0 1) μ < 1 :=
  ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero μ,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero μ⟩

/-- For a Gaussian random variable `X \sim \mathcal{N}(\mu, \sigma^2)` with `0 < \sigma`, its
CDF evaluated at `\mu(1 + \sigma)` equals the standard normal CDF value `\Phi(\mu)`
(`\label{sec:app-gaus_ex}`, `appendix.tex:32`). -/
theorem cdf_gaussianReal_mul_one_add_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    cdf (P.map X) (μ * (1 + σ)) = cdf (gaussianReal 0 1) μ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg Subtype.val h)
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  rw [hX.map_eq, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv, hv_coe,
    Real.sqrt_sq hσ.le]
  congr 1
  rw [show μ * (1 + σ) - μ = μ * σ by ring, mul_div_cancel_right₀ μ hσ.ne']

/-- Under `\xi_i \sim \mathcal{N}(\mu, \sigma^2)` (`0 < \sigma`) and reliability level
`\alpha = \Phi(\mu)`, the `\alpha`-quantile capacity of driver `i` equals `\mu(1 + \sigma)`
(`\label{sec:app-gaus_ex}`, `appendix.tex:32-36`). -/
theorem quantileCapacity_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (i : ι) :
    quantileCapacity P ξ (fun _ ↦ cdf (gaussianReal 0 1) μ) i = μ * (1 + σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg Subtype.val h)
  rw [quantileCapacity_def, ← cdf_gaussianReal_mul_one_add_eq hσ (hlaw i), (hlaw i).map_eq]
  refine MeasureTheory.Measure.quantile_cdf (gaussianReal μ v)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal μ hv).strictMonoOn _) ?_
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos μ hv _,
    TauCeti.Probability.cdf_gaussianReal_lt_one μ hv _⟩

/-- Under Gaussian trip energies `\xi_i \sim \mathcal{N}(\mu, \sigma^2)` with `0 < \sigma` and
`1 / \sqrt{2\pi} < \mu`, setting `\alpha = \Phi(\mu)` yields `0 < \alpha < 1`, exact aggregate
capacity reduction `N \sigma (\mu - 1/\sqrt{2\pi} - \sqrt{2 \log(1 / (1 - \alpha)) / N})` for
`N \ge 1`, and an `\Omega(M\sigma)` savings lower bound directly for `quantileCapacity` on any
Gaussian family of size `M` (`\label{sec:app-gaus_ex}`, `appendix.tex:32-36`, `65-78`). -/
theorem gaussian_capacity_reduction_omega_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {ξ : Fin N → Ω → ℝ} {μ σ : ℝ}
    (hσ : 0 < σ) (hμ : 1 / Real.sqrt (2 * Real.pi) < μ)
    (hlaw : ∀ i : Fin N, HasLaw (ξ i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let α : ℝ := cdf (gaussianReal 0 1) μ
    let x : Fin N → ℝ := fun _ ↦ μ
    let s : ℝ := (N : ℝ) * σ / Real.sqrt (2 * Real.pi) +
      σ * Real.sqrt (2 * (N : ℝ) * Real.log (1 / (1 - α)))
    (0 < α ∧ α < 1) ∧
    (1 ≤ N →
      nonSharedCapacity (quantileCapacity P ξ (fun _ ↦ α)) - sharedCapacity x s =
        (N : ℝ) * σ * (μ - 1 / Real.sqrt (2 * Real.pi) -
          Real.sqrt (2 * Real.log (1 / (1 - α)) / (N : ℝ)))) ∧
    (∃ c > 0, ∃ N₀ : ℕ, ∀ (M : ℕ), N₀ ≤ M →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {ξ' : Fin M → Ω' → ℝ},
        (∀ j : Fin M, HasLaw (ξ' j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P') →
        let xM : Fin M → ℝ := fun _ ↦ μ
        let sM : ℝ := (M : ℝ) * σ / Real.sqrt (2 * Real.pi) +
          σ * Real.sqrt (2 * (M : ℝ) * Real.log (1 / (1 - α)))
        c * ((M : ℝ) * σ) ≤
          nonSharedCapacity (quantileCapacity P' ξ' (fun _ ↦ α)) - sharedCapacity xM sM) := by
  intro α x s
  obtain ⟨hα₀, hα₁⟩ := cdf_gaussianReal_zero_one_mem_Ioo μ
  obtain ⟨hexact, c, hc, N₀, hbound⟩ := gaussian_capacity_reduction_omega (P := P) (ξ := ξ) hσ
    hα₀ hα₁ hμ (quantileCapacity_gaussianReal hσ hlaw)
  refine ⟨⟨hα₀, hα₁⟩, hexact, c, hc, N₀, fun M hM {Ω'} _ {P'} {ξ'} hlaw' ↦ ?_⟩
  intro xM sM
  rw [show quantileCapacity P' ξ' (fun _ ↦ α) = fun _ : Fin M ↦ μ * (1 + σ) from
    funext (quantileCapacity_gaussianReal hσ hlaw')]
  exact hbound M hM

/-- Direct `sInf` capacity reduction for `(P-SI)` under independent `\mathcal{N}(\mu, \sigma^2)`
trip energies (`0 < \sigma`, `1 / \sqrt{2\pi} < \mu`, `\alpha = \Phi(\mu)`): bounds the optimal
`(P-SI)` value by `sharedCapacity x s`, establishes the explicit savings lower bound on
`\mathsf{opt}_{\mathrm{ns}}^* - \mathsf{opt}_{\mathrm{si}}^*` for `N \ge 1`, and proves
`\Omega(M\sigma)` savings across all large `M` (`\label{sec:app-gaus_ex}`, `appendix.tex:32-36`,
`65-78`). -/
theorem gaussian_capacity_reduction_sInf_innerApprox {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {ξ : Fin N → Ω → ℝ} {μ σ : ℝ}
    (hσ : 0 < σ) (hμ : 1 / Real.sqrt (2 * Real.pi) < μ)
    (hξ : ∀ i : Fin N, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hlaw : ∀ i : Fin N, HasLaw (ξ i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let α : ℝ := cdf (gaussianReal 0 1) μ
    let x : Fin N → ℝ := fun _ ↦ μ
    let s : ℝ := (N : ℝ) * σ / Real.sqrt (2 * Real.pi) +
      σ * Real.sqrt (2 * (N : ℝ) * Real.log (1 / (1 - α)))
    let optNS : ℝ := sInf {c : ℝ | ∃ y, IsFeasibleNonSharedStrict P ξ (fun _ ↦ α) y ∧
      nonSharedCapacity y = c}
    let optSI : ℝ := sInf {sharedCapacity p.1 p.2 |
      p ∈ {p : (Fin N → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α p.1 p.2}}
    optSI ≤ sharedCapacity x s ∧
    (1 ≤ N →
      (N : ℝ) * σ * (μ - 1 / Real.sqrt (2 * Real.pi) -
        Real.sqrt (2 * Real.log (1 / (1 - α)) / (N : ℝ))) ≤ optNS - optSI) ∧
    (∃ c > 0, ∃ N₀ : ℕ, ∀ (M : ℕ), N₀ ≤ M →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {ξ' : Fin M → Ω' → ℝ},
        (∀ j : Fin M, Measurable (ξ' j)) → iIndepFun ξ' P' →
        (∀ j : Fin M, HasLaw (ξ' j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P') →
        c * ((M : ℝ) * σ) ≤
          sInf {c : ℝ | ∃ y, IsFeasibleNonSharedStrict P' ξ' (fun _ ↦ α) y ∧
            nonSharedCapacity y = c} -
          sInf {sharedCapacity p.1 p.2 |
            p ∈ {p : (Fin M → ℝ) × ℝ | IsFeasibleInnerApprox P' ξ' α p.1 p.2}}) := by
  intro α x s optNS optSI
  obtain ⟨⟨hα₀, hα₁⟩, hexact, c, hc, N₀, hbound⟩ :=
    gaussian_capacity_reduction_omega_of_hasLaw hσ hμ hlaw
  have hSI_le : optSI ≤ sharedCapacity x s := csInf_le
    (bddBelow_sharedCapacity_innerApprox hα₀ hξ)
    ⟨(x, s), gaussian_innerApprox_feasible hσ hα₀ hα₁ hindep hlaw, rfl⟩
  have hNS_eq : optNS = nonSharedCapacity (quantileCapacity P ξ (fun _ ↦ α)) :=
    sInf_nonSharedStrictCapacity_eq (fun _ ↦ hα₀) (fun _ ↦ hα₁) hξ
  refine ⟨hSI_le, fun hN1 ↦ ?_, c, hc, N₀,
    fun M hM {Ω'} _ {P'} _ {ξ'} hξ' hindep' hlaw' ↦ ?_⟩
  · have hx := hexact hN1
    dsimp only [α, x, s, optNS, optSI] at hSI_le hNS_eq hx ⊢
    linarith
  · let xM : Fin M → ℝ := fun _ ↦ μ
    let sM : ℝ := (M : ℝ) * σ / Real.sqrt (2 * Real.pi) +
      σ * Real.sqrt (2 * (M : ℝ) * Real.log (1 / (1 - α)))
    have hSI' : sInf {sharedCapacity p.1 p.2 |
        p ∈ {p : (Fin M → ℝ) × ℝ | IsFeasibleInnerApprox P' ξ' α p.1 p.2}} ≤
        sharedCapacity xM sM := csInf_le
      (bddBelow_sharedCapacity_innerApprox hα₀ hξ')
      ⟨(xM, sM), gaussian_innerApprox_feasible hσ hα₀ hα₁ hindep' hlaw', rfl⟩
    have hNS' : sInf {c : ℝ | ∃ y, IsFeasibleNonSharedStrict P' ξ' (fun _ ↦ α) y ∧
        nonSharedCapacity y = c} = nonSharedCapacity (quantileCapacity P' ξ' (fun _ ↦ α)) :=
      sInf_nonSharedStrictCapacity_eq (fun _ ↦ hα₀) (fun _ ↦ hα₁) hξ'
    have hb := hbound M hM hlaw'
    dsimp only [α, xM, sM] at hSI' hNS' hb ⊢
    linarith

/-- Direct `sInf` capacity reduction for `(P-S)` restricted to nonnegative shared capacity
`0 ≤ s`, under any valid measurable shortfall-minimizing allocation rule `f` and union-bound
condition `(N : ℝ) - 1 < N * \Phi(\mu)` (`\label{sec:app-gaus_ex}`, `appendix.tex:32-36`,
`65-78`). -/
theorem gaussian_capacity_reduction_sInf_shared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {ξ : Fin N → Ω → ℝ} {μ σ : ℝ}
    {f : AllocationRule (Fin N)} (hf : IsShortfallMinimizing f)
    (hf_valid : IsValidAllocation f)
    (hf_meas : ∀ x s, Measurable fun ξ' : Fin N → ℝ ↦ f x ξ' s)
    (hσ : 0 < σ) (hμ : 1 / Real.sqrt (2 * Real.pi) < μ)
    (hξ : ∀ i : Fin N, Measurable (ξ i)) (hindep : iIndepFun ξ P)
    (hlaw : ∀ i : Fin N, HasLaw (ξ i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hα_sum : (N : ℝ) - 1 < (N : ℝ) * cdf (gaussianReal 0 1) μ) :
    let α : ℝ := cdf (gaussianReal 0 1) μ
    let x : Fin N → ℝ := fun _ ↦ μ
    let s : ℝ := (N : ℝ) * σ / Real.sqrt (2 * Real.pi) +
      σ * Real.sqrt (2 * (N : ℝ) * Real.log (1 / (1 - α)))
    let optNS : ℝ := sInf {c : ℝ | ∃ y, IsFeasibleNonSharedStrict P ξ (fun _ ↦ α) y ∧
      nonSharedCapacity y = c}
    let optS : ℝ := sInf {sharedCapacity p.1 p.2 |
      p ∈ {p : (Fin N → ℝ) × ℝ | 0 ≤ p.2 ∧ IsFeasibleShared P ξ (fun _ ↦ α) f p.1 p.2}}
    optS ≤ sInf {sharedCapacity p.1 p.2 |
      p ∈ {p : (Fin N → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α p.1 p.2}} ∧
    optS ≤ sharedCapacity x s ∧
    (1 ≤ N →
      (N : ℝ) * σ * (μ - 1 / Real.sqrt (2 * Real.pi) -
        Real.sqrt (2 * Real.log (1 / (1 - α)) / (N : ℝ))) ≤ optNS - optS) := by
  intro α x s optNS optS
  obtain ⟨hα₀, hα₁⟩ := cdf_gaussianReal_zero_one_mem_Ioo μ
  have hfeas : IsFeasibleInnerApprox P ξ α x s :=
    gaussian_innerApprox_feasible hσ hα₀ hα₁ hindep hlaw
  have hS_le_SI : optS ≤ sInf {sharedCapacity p.1 p.2 |
      p ∈ {p : (Fin N → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α p.1 p.2}} :=
    sInf_sharedCapacity_nonneg_s_le_sInf_innerApprox_of_valid hf hf_valid hf_meas hξ
      (by simpa using hα_sum) hα₀ (fun _ ↦ le_rfl) ⟨(x, s), hfeas⟩
  obtain ⟨hSI_le, hred, _⟩ :=
    gaussian_capacity_reduction_sInf_innerApprox.{_, 0} hσ hμ hξ hindep hlaw
  refine ⟨hS_le_SI, hS_le_SI.trans hSI_le, fun hN1 ↦ ?_⟩
  have hred1 := hred hN1
  dsimp only [α, x, s, optNS, optS] at hS_le_SI hSI_le hred1 ⊢
  linarith

/-- Asymptotic `\Omega(M\sigma)` `sInf` capacity reduction for `(P-S)` over nonnegative capacity
configurations `nonnegCapacitySet M` (`0 ≤ x_i ∧ 0 ≤ s`), holding for all sufficiently large `M`
and every shortfall-minimizing allocation rule without union-bound restrictions
(`\label{sec:app-gaus_ex}`, `appendix.tex:32-36`, `65-78`). -/
theorem gaussian_capacity_reduction_sInf_shared_nonneg {μ σ : ℝ}
    (hσ : 0 < σ) (hμ : 1 / Real.sqrt (2 * Real.pi) < μ) :
    let α : ℝ := cdf (gaussianReal 0 1) μ
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (M : ℕ), N₀ ≤ M →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {ξ' : Fin M → Ω' → ℝ} (f : AllocationRule (Fin M)),
        IsShortfallMinimizing f →
        (∀ j : Fin M, Measurable (ξ' j)) → iIndepFun ξ' P' →
        (∀ j : Fin M, HasLaw (ξ' j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P') →
        c * ((M : ℝ) * σ) ≤
          sInf {c : ℝ | ∃ y, IsFeasibleNonSharedStrict P' ξ' (fun _ ↦ α) y ∧
            nonSharedCapacity y = c} -
          sInf {sharedCapacity p.1 p.2 | p ∈ {p : (Fin M → ℝ) × ℝ |
            p ∈ nonnegCapacitySet M ∧ IsFeasibleShared P' ξ' (fun _ ↦ α) f p.1 p.2}} := by
  intro α
  obtain ⟨hα₀, hα₁⟩ := cdf_gaussianReal_zero_one_mem_Ioo μ
  have hμ_pos : 0 < μ := lt_trans (by positivity) hμ
  have hlog_nonneg : 0 ≤ Real.log (1 / (1 - α)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hα₁)).mpr (by linarith))
  obtain ⟨c, hc, N₀, hcore⟩ := gaussian_savings_omega_core hσ hα₀ hα₁ hμ
  refine ⟨c, hc, N₀, fun M hM {Ω'} _ {P'} _ {ξ'} f hf hξ' hindep' hlaw' ↦ ?_⟩
  let xM : Fin M → ℝ := fun _ ↦ μ
  let sM : ℝ := (M : ℝ) * σ / Real.sqrt (2 * Real.pi) +
    σ * Real.sqrt (2 * (M : ℝ) * Real.log (1 / (1 - α)))
  have hfeasM : IsFeasibleInnerApprox P' ξ' α xM sM :=
    gaussian_innerApprox_feasible hσ hα₀ hα₁ hindep' hlaw'
  have hmem : (xM, sM) ∈ nonnegCapacitySet M := by
    rw [mem_nonnegCapacitySet_iff]; exact ⟨fun _ ↦ hμ_pos.le, by positivity⟩
  have hS_le_SI := sInf_sharedCapacity_nonneg_le_sInf_innerApprox hf (fun _ : Fin M ↦ le_rfl)
    ⟨(xM, sM), hmem, hfeasM⟩
  have hSI_le : sInf {sharedCapacity p.1 p.2 | p ∈ {p : (Fin M → ℝ) × ℝ |
      p ∈ nonnegCapacitySet M ∧ IsFeasibleInnerApprox P' ξ' α p.1 p.2}} ≤
      sharedCapacity xM sM := by
    refine csInf_le ⟨0, fun _ ⟨⟨x, s⟩, ⟨hx, _⟩, hc⟩ ↦ ?_⟩ ⟨(xM, sM), ⟨hmem, hfeasM⟩, rfl⟩
    rw [mem_nonnegCapacitySet_iff] at hx
    rw [← hc, sharedCapacity_def]
    exact add_nonneg hx.2 (Finset.sum_nonneg fun i _ ↦ hx.1 i)
  have hNS_eq : sInf {c : ℝ | ∃ y, IsFeasibleNonSharedStrict P' ξ' (fun _ ↦ α) y ∧
      nonSharedCapacity y = c} = nonSharedCapacity (quantileCapacity P' ξ' (fun _ ↦ α)) :=
    sInf_nonSharedStrictCapacity_eq (fun _ ↦ hα₀) (fun _ ↦ hα₁) hξ'
  have hq' : quantileCapacity P' ξ' (fun _ ↦ α) = fun _ : Fin M ↦ μ * (1 + σ) :=
    funext (quantileCapacity_gaussianReal hσ hlaw')
  have hcoreM := hcore M hM
  rw [hq'] at hNS_eq
  dsimp only [α, xM, sM] at hS_le_SI hSI_le hNS_eq hcoreM ⊢
  linarith

/-- Under `\xi_i \sim \mathcal{N}(\mu, \sigma^2)` with `0 < \sigma`, `0 < \mu`, and `1 \le N`,
setting `\alpha = \Phi(\mu)`, the relative battery capacity reduction
`1 - \mathrm{sharedCapacity}(x, s) / \mathrm{nonSharedCapacity}(F^{-1}(\alpha))` equals
`(\sigma / (\mu(1 + \sigma))) (\mu - 1/\sqrt{2\pi} - \sqrt{2 \log(1 / (1 - \alpha)) / N})`
(`\label{sec:app-gaus_ex}`, `appendix.tex:35`, `65-75`; `study_results.tex:90`). -/
theorem gaussian_relativeCapacityReduction_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ξ : Fin N → Ω → ℝ} {μ σ : ℝ}
    (hN : 1 ≤ N) (hσ : 0 < σ) (hμ : 0 < μ)
    (hlaw : ∀ i : Fin N, HasLaw (ξ i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let α : ℝ := cdf (gaussianReal 0 1) μ
    let x : Fin N → ℝ := fun _ ↦ μ
    let s : ℝ := (N : ℝ) * σ / Real.sqrt (2 * Real.pi) +
      σ * Real.sqrt (2 * (N : ℝ) * Real.log (1 / (1 - α)))
    relativeCapacityReduction (nonSharedCapacity (quantileCapacity P ξ (fun _ ↦ α)))
        (sharedCapacity x s) =
      (σ / (μ * (1 + σ))) * (μ - 1 / Real.sqrt (2 * Real.pi) -
        Real.sqrt (2 * Real.log (1 / (1 - α)) / (N : ℝ))) := by
  intro α x s
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hq : ∀ i : Fin N, quantileCapacity P ξ (fun _ ↦ α) i = μ * (1 + σ) :=
    quantileCapacity_gaussianReal hσ hlaw
  rw [relativeCapacityReduction_def, nonSharedCapacity_def, sharedCapacity_def]
  simp only [hq, x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s,
    sqrt_two_mul_nat hN_pos]
  field_simp; ring

/-- Case-1 refutation of the missing square root on the logarithm in `appendix.tex:62`: choosing
`t = K * \sigma * \sqrt{N} * \log(1 / (1 - \alpha))` violates the tail bound
`\exp(-c * t^2 / (\sigma^2 * N)) \le 1 - \alpha` for every `\alpha \in (0, 1 - \exp(-1 / (c K^2)))`,
and in particular for some `\alpha \in (0, 1)`, whenever `0 < c`, `0 < K`, `0 < \sigma`, and
`1 \le N`. -/
theorem not_exp_tail_le_of_log_threshold {c K σ : ℝ} {N : ℕ}
    (hc : 0 < c) (hK : 0 < K) (hσ : 0 < σ) (hN : 1 ≤ N) :
    (∀ {α : ℝ}, 0 < α → α < 1 - Real.exp (-1 / (c * K ^ 2)) →
      let t : ℝ := K * σ * Real.sqrt N * Real.log (1 / (1 - α))
      ¬ Real.exp (-c * t ^ 2 / (σ ^ 2 * (N : ℝ))) ≤ 1 - α) ∧
    (∃ α : ℝ, 0 < α ∧ α < 1 ∧
      let t : ℝ := K * σ * Real.sqrt N * Real.log (1 / (1 - α))
      ¬ Real.exp (-c * t ^ 2 / (σ ^ 2 * (N : ℝ))) ≤ 1 - α) := by
  have h_mem : ∀ {α : ℝ}, 0 < α → α < 1 - Real.exp (-1 / (c * K ^ 2)) →
      let t : ℝ := K * σ * Real.sqrt N * Real.log (1 / (1 - α))
      ¬ Real.exp (-c * t ^ 2 / (σ ^ 2 * (N : ℝ))) ≤ 1 - α := by
    intro α hα₀ hα_ub t hle
    have h1mα : 0 < 1 - α := by linarith [Real.exp_pos (-1 / (c * K ^ 2))]
    let u : ℝ := Real.log (1 / (1 - α))
    have hu_pos : 0 < u := Real.log_pos ((one_lt_div h1mα).mpr (by linarith))
    have hlog_lt : -(1 / (c * K ^ 2)) < Real.log (1 - α) := by
      rw [← neg_div]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (by linarith)
    have hu_eq : u = -Real.log (1 - α) := by simp [u, one_div, Real.log_inv]
    have hcKu_lt : c * K ^ 2 * u < 1 :=
      (lt_div_iff₀' (by positivity)).mp (by rw [hu_eq]; linarith)
    have hquad_lt : c * K ^ 2 * u ^ 2 < u := by nlinarith
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have htsq : t ^ 2 = K ^ 2 * σ ^ 2 * (N : ℝ) * u ^ 2 := by
      simp only [t, u, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), mul_assoc, mul_left_comm,
        mul_comm]
    have hexp_arg : -c * t ^ 2 / (σ ^ 2 * (N : ℝ)) = -(c * K ^ 2 * u ^ 2) := by
      rw [htsq]; field_simp
    have h1mα_eq : 1 - α = Real.exp (-u) := by rw [hu_eq, neg_neg, Real.exp_log h1mα]
    rw [hexp_arg, h1mα_eq] at hle
    linarith [Real.exp_lt_exp.mpr (show -u < -(c * K ^ 2 * u ^ 2) by linarith)]
  refine ⟨h_mem, ?_⟩
  let α₀ : ℝ := 1 - Real.exp (-1 / (2 * c * K ^ 2))
  have hα₀_pos : 0 < α₀ :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  have hlt_arg : -1 / (c * K ^ 2) < -1 / (2 * c * K ^ 2) := by
    rw [neg_div, neg_div]
    have hpos : 0 < 1 / (2 * c * K ^ 2) := by positivity
    have hdbl : 1 / (c * K ^ 2) = 2 * (1 / (2 * c * K ^ 2)) := by ring
    linarith
  have hα₀_ub : α₀ < 1 - Real.exp (-1 / (c * K ^ 2)) := by
    dsimp [α₀]; linarith [Real.exp_lt_exp.mpr hlt_arg]
  exact ⟨α₀, hα₀_pos, by dsimp [α₀]; linarith [Real.exp_pos (-1 / (2 * c * K ^ 2))],
    h_mem hα₀_pos hα₀_ub⟩

/-- When `0 < \mu < 1 / \sqrt{2\pi}` and `0 < \sigma`, with `\alpha = \Phi(\mu)`, the aggregate
capacity difference `nonSharedCapacity (fun _ : Fin M ↦ \mu(1 + \sigma)) - sharedCapacity xM sM`
is strictly negative for every `M \ge 1` (while `0 < nonSharedCapacity`). This confirms
`appendix.tex:72-73` (`README.md`, `## Formalization Notes`), where `1` was printed instead of
`\mu` inside `N\sigma(\mu - 1/\sqrt{2\pi} - \cdots)` (`\label{sec:app-gaus_ex}`,
`appendix.tex:70-76`). -/
theorem gaussian_capacity_reduction_false_of_small_mean {μ σ : ℝ}
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1 / Real.sqrt (2 * Real.pi)) (hσ : 0 < σ) :
    let α : ℝ := cdf (gaussianReal 0 1) μ
    ∃ N₀ : ℕ, ∀ (M : ℕ), N₀ ≤ M →
      let xM : Fin M → ℝ := fun _ ↦ μ
      let sM : ℝ := (M : ℝ) * σ / Real.sqrt (2 * Real.pi) +
        σ * Real.sqrt (2 * (M : ℝ) * Real.log (1 / (1 - α)))
      0 < nonSharedCapacity (fun _ : Fin M ↦ μ * (1 + σ)) ∧
        nonSharedCapacity (fun _ : Fin M ↦ μ * (1 + σ)) - sharedCapacity xM sM < 0 := by
  intro α
  refine ⟨1, fun M hM ↦ ?_⟩
  intro xM sM
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hM)
  rw [nonSharedCapacity_def, sharedCapacity_def]
  simp only [xM, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sM,
    sqrt_two_mul_nat hM_pos]
  refine ⟨by positivity, ?_⟩
  have hdiff_eq : (M : ℝ) * (μ * (1 + σ)) -
      ((M : ℝ) * σ / Real.sqrt (2 * Real.pi) +
        σ * ((M : ℝ) * Real.sqrt (2 * Real.log (1 / (1 - α)) / (M : ℝ))) +
        (M : ℝ) * μ) =
      ((M : ℝ) * σ) *
        ((μ - 1 / Real.sqrt (2 * Real.pi)) -
          Real.sqrt (2 * Real.log (1 / (1 - α)) / (M : ℝ))) := by ring
  rw [hdiff_eq]
  have hfac_neg : (μ - 1 / Real.sqrt (2 * Real.pi)) -
      Real.sqrt (2 * Real.log (1 / (1 - α)) / (M : ℝ)) < 0 := by
    linarith [sub_neg.mpr hμ₁, Real.sqrt_nonneg (2 * Real.log (1 / (1 - α)) / (M : ℝ))]
  exact mul_neg_of_pos_of_neg (mul_pos hM_pos hσ) hfac_neg

/-- Unconditional non-degenerate 20-driver Gaussian witness (`\mu = 1`, `\sigma = 1`, `N = 20`)
on `Measure.pi fun _ : Fin 20 ↦ gaussianReal 1 1`: demonstrates joint feasibility for `(P-SI)`
and `(P-S)` under any shortfall-minimizing allocation rule together with strictly positive savings
`optSI < optNS`. -/
theorem exists_nonDegenerate_gaussianBenchmark_witness :
    let P : Measure (Fin 20 → ℝ) := Measure.pi fun _ ↦ gaussianReal 1 1
    let ξ : Fin 20 → (Fin 20 → ℝ) → ℝ := fun i ω ↦ ω i
    let α : ℝ := cdf (gaussianReal 0 1) 1
    let x : Fin 20 → ℝ := fun _ ↦ 1
    let s : ℝ := 20 * 1 / Real.sqrt (2 * Real.pi) +
      1 * Real.sqrt (2 * (20 : ℝ) * Real.log (1 / (1 - α)))
    IsProbabilityMeasure P ∧
    (0 < α ∧ α < 1) ∧
    (∀ i : Fin 20, HasLaw (ξ i) (gaussianReal 1 ⟨1 ^ 2, sq_nonneg 1⟩) P) ∧
    iIndepFun ξ P ∧
    IsFeasibleInnerApprox P ξ α x s ∧
    0 < s ∧
    (∀ f : AllocationRule (Fin 20), IsShortfallMinimizing f →
      IsFeasibleShared P ξ (fun _ ↦ α) f x s) ∧
    sharedCapacity x s < nonSharedCapacity (quantileCapacity P ξ (fun _ ↦ α)) ∧
    sInf {sharedCapacity p.1 p.2 |
      p ∈ {p : (Fin 20 → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α p.1 p.2}} <
      sInf {c : ℝ | ∃ y, IsFeasibleNonSharedStrict P ξ (fun _ ↦ α) y ∧
        nonSharedCapacity y = c} := by
  intro P ξ α x s
  have hmeas : ∀ i : Fin 20, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hindep : iIndepFun ξ P := ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hv1 : (⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
  have hlaw : ∀ i : Fin 20, HasLaw (ξ i) (gaussianReal 1 ⟨1 ^ 2, sq_nonneg 1⟩) P := fun i ↦
    ⟨(hmeas i).aemeasurable, by
      rw [hv1]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 20 ↦ gaussianReal 1 1) i).map_eq⟩
  obtain ⟨hα₀, hα₁⟩ := cdf_gaussianReal_zero_one_mem_Ioo 1
  have hfeas := gaussian_innerApprox_feasible one_pos hα₀ hα₁ hindep hlaw
  have hs_pos : 0 < s := by
    have h1 : 0 < (20 : ℝ) * 1 / Real.sqrt (2 * Real.pi) := by positivity
    have h2 : 0 ≤ (1 : ℝ) * Real.sqrt (2 * (20 : ℝ) * Real.log (1 / (1 - α))) := by positivity
    dsimp only [s]
    linarith
  have htail_1 : (1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(9 / 8 : ℝ))) ≤
      1 - α := by
    have hle := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
      (m := 0) (s := 1) (t := 1 / 2) 1 (by norm_num)
    have hmeas_ioi : (gaussianReal 0 1).real (Set.Ioi 1) = 1 - α := by
      simpa [TauCeti.Probability.cdf_gaussianReal_zero_one_neg 1] using
        TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 1
    rw [hmeas_ioi, gaussianPDFReal_def] at hle
    dsimp only at hle
    rw [show -(1 + 1 / 2 - 0 : ℝ) ^ 2 / (2 * ↑(1 : ℝ≥0)) = -(9 / 8 : ℝ) by norm_num,
      show (↑(1 : ℝ≥0) : ℝ) = 1 from rfl, mul_one] at hle
    simpa [one_div, Real.sqrt_mul zero_le_two, mul_inv, mul_assoc] using hle
  have hinv_le : 1 / (1 - α) ≤ 2 * Real.sqrt (2 * Real.pi) * Real.exp (9 / 8 : ℝ) := by
    refine (one_div_le_one_div_of_le (by positivity) htail_1).trans_eq ?_
    rw [Real.exp_neg]; field_simp
  have hpi_ub : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hexp_eighth : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
    have hmul : (7 / 8 : ℝ) * Real.exp (1 / 8 : ℝ) ≤ 1 := by
      calc (7 / 8 : ℝ) * Real.exp (1 / 8 : ℝ)
          ≤ Real.exp (-(1 / 8 : ℝ)) * Real.exp (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hexp_98 : Real.exp (9 / 8 : ℝ) < 3.11 := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 8 : ℝ), hexp_eighth]
  have hprod_lt : 2 * Real.sqrt (2 * Real.pi) * Real.exp (9 / 8 : ℝ) < 18.66 := by
    nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.exp_pos (9 / 8 : ℝ)]
  have hexp3_gt : (20 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos (1 : ℝ)]
  have hlog_lt : Real.log (1 / (1 - α)) < 3 := by
    rw [Real.log_lt_iff_lt_exp (one_div_pos.mpr (sub_pos.mpr hα₁))]; linarith
  have hpi_lb : (2.4 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
  have hterm1 : (20 : ℝ) * 1 / Real.sqrt (2 * Real.pi) < 20 / 2.4 := by
    simpa using div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lb
  have hterm2 : (1 : ℝ) * Real.sqrt (2 * (20 : ℝ) * Real.log (1 / (1 - α))) < 11 := by
    rw [one_mul, Real.sqrt_lt' (by norm_num)]; linarith
  have hs_lt : s < 20 := by dsimp only [s]; linarith
  have hq := quantileCapacity_gaussianReal one_pos hlaw
  have hcap_lt : sharedCapacity x s < nonSharedCapacity (quantileCapacity P ξ (fun _ ↦ α)) := by
    rw [sharedCapacity_def, nonSharedCapacity_def]
    dsimp only [α] at hs_lt ⊢
    simp only [hq, x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h20 : ((20 : ℕ) : ℝ) = (20 : ℝ) := by norm_num
    rw [h20]
    linarith [hs_lt]
  have hoptNS_eq : sInf {c : ℝ | ∃ y, IsFeasibleNonSharedStrict P ξ (fun _ ↦ α) y ∧
      nonSharedCapacity y = c} = nonSharedCapacity (quantileCapacity P ξ (fun _ ↦ α)) :=
    sInf_nonSharedStrictCapacity_eq (fun _ ↦ hα₀) (fun _ ↦ hα₁) hmeas
  have hoptSI_le : sInf {sharedCapacity p.1 p.2 |
      p ∈ {p : (Fin 20 → ℝ) × ℝ | IsFeasibleInnerApprox P ξ α p.1 p.2}} ≤ sharedCapacity x s :=
    csInf_le (bddBelow_sharedCapacity_innerApprox hα₀ hmeas) ⟨(x, s), hfeas, rfl⟩
  exact ⟨inferInstance, ⟨hα₀, hα₁⟩, hlaw, hindep, hfeas, hs_pos,
    fun _ hf ↦ gaussian_shared_feasible hf one_pos hα₀ hα₁ hindep hlaw, hcap_lt, by linarith⟩

end

end Papers.arxiv_2304_10461
