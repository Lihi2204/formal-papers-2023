module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2309_11893.RPSSNRStatistics
public import Papers.arxiv_2309_11893.SystemModel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Ergodic Capacity Analysis (Section IV-D)

This module formalizes Section IV-D (Ergodic Capacity, Eq. (17) and large-$N$ / high-SNR
asymptotics) of Selimis, Peppas, Alexandropoulos, and Lazarakis, *On the Performance Analysis of
RIS-Empowered Communications Over Nakagami-$m$ Fading* (`arXiv:2309.11893v1`).

## Main declarations

- `ergodicCapacity`, `ergodicCapacity_nonneg`, `opsErgodicCapacity_ge_rps`,
  `ergodicCapacity_le_jensen`, `ergodicCapacity_eq_jensen_iff`: Exact ergodic capacity
  $\mathbb{E}[\log_2(1 + \gamma)]$, OPS domination over RPS, and Jensen's upper bound with
  exact equality characterization.
- `ergodicCapacitySecondOrderApprox`, `ergodicCapacitySecondOrderApprox_eq_variance`,
  `log_one_add_second_order_lagrange`, `log_one_add_second_order_remainder`,
  `ergodicCapacity_sub_secondOrderApprox_le`: Second-order Taylor approximation around the mean SNR
  $\mu(1)$ (Eq. (17) with denominator $(1 + \mu(1))^2$), variance identity, Lagrange and cubic
  remainder bounds, and `ergodicCapacitySecondOrderApprox_erratum_counterexample`.
- `rpsLargeNErgodicCapacity`, `integral_log_one_add_mul_exp_rate`, `ergodicCapacity_expMeasure`,
  `rpsLargeNErgodicCapacity_eq_ergodicCapacity`: Gradshteyn–Ryzhik Eq. (4.337/2) integral identity
  and large-$N$ closed-form RPS ergodic capacity $\frac{1}{\ln 2} e^\lambda E_1(\lambda)$.
- `tendsto_rpsLargeNErgodicCapacity_highSNR`, `tendsto_rpsLargeNErgodicCapacity_highSNR_slope`,
  `tendsto_rpsLargeNErgodicCapacity_diff_powerOffset`, `rpsLargeNErgodicCapacity_mono_N`:
  High-SNR asymptotics proving slope $1$, logarithmic power offset scaling with $N$, and
  monotonicity in $N$.
- `intendedDomain_ergodicCapacity_witness`: Section V parameter witness showing positive finite
  capacity and strict Jensen gap on `expMeasure`.

## Source correspondence

- Section IV-D (`RISCOMMLsubmitted.tex:255-268`), Eq. (17): `ergodicCapacity`,
  `ergodicCapacitySecondOrderApprox`, `rpsLargeNErgodicCapacity`, and asymptotic theorems.

## Formalization Notes

- `RISCOMMLsubmitted.tex:262` (Eq. (17)): the printed second-order Taylor approximation places
  $2(1 + \mu(2))^2$ in the denominator instead of $2(1 + \mu(1))^2$; see
  `ergodicCapacitySecondOrderApprox_erratum_counterexample`.
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal ENNReal

public section

/-! ### Exact Ergodic Capacity, OPS Domination, and Jensen Bound (Section IV-D) -/

/-- Exact ergodic capacity
$\mathbb{E}\langle C \rangle = \frac{1}{\ln 2}\mathbb{E}\langle \ln(1 + \gamma)\rangle$
of an instantaneous SNR random variable $\gamma$ under probability measure `P`
(Section IV-D, `RISCOMMLsubmitted.tex:257`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def ergodicCapacity {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (γ : Ω₀ → ℝ) : ℝ :=
  (1 / Real.log 2) * ∫ ω, Real.log (1 + γ ω) ∂P

/-- Unfolding lemma for `ergodicCapacity`. -/
theorem ergodicCapacity_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) (γ : Ω₀ → ℝ) :
    ergodicCapacity P γ = (1 / Real.log 2) * ∫ ω, Real.log (1 + γ ω) ∂P :=
  rfl

/-- Nonnegativity of `ergodicCapacity` whenever `0 ≤ γ ω` almost everywhere. -/
theorem ergodicCapacity_nonneg {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {γ : Ω₀ → ℝ} (hγ : ∀ᵐ ω ∂P, 0 ≤ γ ω) :
    0 ≤ ergodicCapacity P γ := by
  rw [ergodicCapacity_def]
  have hlog2 : 0 ≤ 1 / Real.log 2 := by positivity [Real.log_pos one_lt_two]
  refine mul_nonneg hlog2 (integral_nonneg_of_ae ?_)
  filter_upwards [hγ] with ω hω
  exact Real.log_nonneg (by linarith)

/-- Optimal Phase Shifting achieves at least the ergodic capacity of Random Phase Shifting
because $\gamma_R(\omega) \le \gamma_C(\omega)$ pointwise (`rpsSNR_le_opsSNR`). -/
theorem opsErgodicCapacity_ge_rps {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (s : Finset ι) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hd : Ω₀ → ℝ) (h g : ι → Ω₀ → ℝ) (phiD : Ω₀ → ℝ) (phase : ι → Ω₀ → ℝ)
    (hhd : ∀ ω, 0 ≤ hd ω) (hh : ∀ n ∈ s, ∀ ω, 0 ≤ h n ω) (hg : ∀ n ∈ s, ∀ ω, 0 ≤ g n ω)
    (hint_rps : Integrable (fun ω ↦
      Real.log (1 + rpsSNR s ρ (fun n ↦ h n ω) (fun n ↦ g n ω) (fun n ↦ phase n ω)
        (hd ω) (phiD ω))) P)
    (hint_ops : Integrable (fun ω ↦
      Real.log (1 + opsSNR s ρ (fun n ↦ h n ω) (fun n ↦ g n ω) (hd ω))) P) :
    ergodicCapacity P (fun ω ↦ rpsSNR s ρ (fun n ↦ h n ω) (fun n ↦ g n ω)
        (fun n ↦ phase n ω) (hd ω) (phiD ω)) ≤
      ergodicCapacity P (fun ω ↦ opsSNR s ρ (fun n ↦ h n ω) (fun n ↦ g n ω) (hd ω)) := by
  rw [ergodicCapacity_def, ergodicCapacity_def]
  have hlog2 : 0 ≤ 1 / Real.log 2 := by positivity [Real.log_pos one_lt_two]
  refine mul_le_mul_of_nonneg_left (integral_mono hint_rps hint_ops fun ω ↦ ?_) hlog2
  have hrps_nn : 0 ≤ rpsSNR s ρ (fun n ↦ h n ω) (fun n ↦ g n ω) (fun n ↦ phase n ω)
      (hd ω) (phiD ω) :=
    rpsSNR_nonneg s hρ _ _ _ _ _
  have hle : rpsSNR s ρ (fun n ↦ h n ω) (fun n ↦ g n ω) (fun n ↦ phase n ω) (hd ω) (phiD ω) ≤
      opsSNR s ρ (fun n ↦ h n ω) (fun n ↦ g n ω) (hd ω) :=
    rpsSNR_le_opsSNR s hρ (fun n hn ↦ hh n hn ω) (fun n hn ↦ hg n hn ω) _ (hhd ω) _
  exact Real.log_le_log (by linarith) (by linarith)

private lemma strictConcaveOn_log_one_add :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ Real.log (1 + x)) := by
  refine ⟨convex_Ici (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx' : 1 + x ∈ Ioi (0 : ℝ) := by simp only [mem_Ici] at hx; simp only [mem_Ioi]; linarith
  have hy' : 1 + y ∈ Ioi (0 : ℝ) := by simp only [mem_Ici] at hy; simp only [mem_Ioi]; linarith
  have hxy' : 1 + x ≠ 1 + y := fun h ↦ hxy (by linarith)
  have hconv : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by linear_combination hab
  have hlt := strictConcaveOn_log_Ioi.2 hx' hy' hxy' ha hb hab
  simpa only [smul_eq_mul, hconv] using hlt

private lemma continuousOn_log_one_add :
    ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Ici (0 : ℝ)) := by
  refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn ?_
  intro x hx
  simp only [mem_Ici] at hx
  linarith

/-- **Jensen's upper bound on ergodic capacity**: for any nonnegative integrable SNR $\gamma$
on a probability space, $\mathbb{E}[\log_2(1 + \gamma)] \le \log_2(1 + \mathbb{E}[\gamma])$. -/
theorem ergodicCapacity_le_jensen {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {γ : Ω₀ → ℝ} (hγ : ∀ᵐ ω ∂P, 0 ≤ γ ω) (hγ_int : Integrable γ P)
    (hlog_int : Integrable (fun ω ↦ Real.log (1 + γ ω)) P) :
    ergodicCapacity P γ ≤ (1 / Real.log 2) * Real.log (1 + ∫ ω, γ ω ∂P) := by
  rw [ergodicCapacity_def]
  have hlog2 : 0 ≤ 1 / Real.log 2 := by positivity [Real.log_pos one_lt_two]
  have hmem : ∀ᵐ ω ∂P, γ ω ∈ Ici (0 : ℝ) := hγ
  exact mul_le_mul_of_nonneg_left
    (strictConcaveOn_log_one_add.concaveOn.le_map_integral continuousOn_log_one_add
      isClosed_Ici hmem hγ_int hlog_int) hlog2

/-- **Equality characterization in Jensen's ergodic-capacity bound**: equality holds if and only
if $\gamma$ is almost surely constant. -/
theorem ergodicCapacity_eq_jensen_iff {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {γ : Ω₀ → ℝ} (hγ : ∀ᵐ ω ∂P, 0 ≤ γ ω) (hγ_int : Integrable γ P)
    (hlog_int : Integrable (fun ω ↦ Real.log (1 + γ ω)) P) :
    ergodicCapacity P γ = (1 / Real.log 2) * Real.log (1 + ∫ ω, γ ω ∂P) ↔
      γ =ᵐ[P] Function.const Ω₀ (∫ ω, γ ω ∂P) := by
  rw [ergodicCapacity_def]
  have hlog2_ne : (1 / Real.log 2 : ℝ) ≠ 0 := one_div_ne_zero (Real.log_pos one_lt_two).ne'
  rw [mul_right_inj' hlog2_ne]
  constructor
  · intro heq
    have hdisj := strictConcaveOn_log_one_add.ae_eq_const_or_lt_map_average
      continuousOn_log_one_add isClosed_Ici hγ hγ_int hlog_int
    simp only [average_eq_integral] at hdisj
    exact hdisj.resolve_right heq.not_lt
  · intro hconst
    have hcongr : (fun ω ↦ Real.log (1 + γ ω)) =ᵐ[P]
        fun _ ↦ Real.log (1 + ∫ ω, γ ω ∂P) :=
      hconst.mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-! ### Second-Order Taylor Approximation, Remainder Bound, and Eq. (17) Erratum -/

/-- Corrected second-order Taylor approximation of ergodic capacity around the first moment
$\mu(1) = \mathbb{E}[\gamma]$:
$\frac{1}{\ln 2}\left[\ln(1 + \mu(1)) - \frac{\mu(2) - \mu(1)^2}{2(1 + \mu(1))^2}\right]$
(Section IV-D, Eq. (17), repairing $(1 + \mu(2))^2 \mapsto (1 + \mu(1))^2$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def ergodicCapacitySecondOrderApprox (μ₁ μ₂ : ℝ) : ℝ :=
  (1 / Real.log 2) * (Real.log (1 + μ₁) - (μ₂ - μ₁ ^ 2) / (2 * (1 + μ₁) ^ 2))

/-- Unfolding lemma for `ergodicCapacitySecondOrderApprox`. -/
theorem ergodicCapacitySecondOrderApprox_def (μ₁ μ₂ : ℝ) :
    ergodicCapacitySecondOrderApprox μ₁ μ₂ =
      (1 / Real.log 2) * (Real.log (1 + μ₁) - (μ₂ - μ₁ ^ 2) / (2 * (1 + μ₁) ^ 2)) :=
  rfl

/-- Rewriting `ergodicCapacitySecondOrderApprox` in terms of `ProbabilityTheory.variance`. -/
theorem ergodicCapacitySecondOrderApprox_eq_variance {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {γ : Ω₀ → ℝ} (hγ : MemLp γ 2 P) :
    ergodicCapacitySecondOrderApprox (∫ ω, γ ω ∂P) (∫ ω, γ ω ^ 2 ∂P) =
      (1 / Real.log 2) *
        (Real.log (1 + ∫ ω, γ ω ∂P) - variance γ P / (2 * (1 + ∫ ω, γ ω ∂P) ^ 2)) := by
  rw [ergodicCapacitySecondOrderApprox_def, variance_eq_sub hγ]
  rfl

private lemma contDiffOn_log_one_add_Ioi :
    ContDiffOn ℝ ((2 : ℕ) + 1) (fun t : ℝ ↦ Real.log (1 + t)) (Ioi (-1 : ℝ)) := by
  have h0 : ContDiffOn ℝ ((2 : ℕ) + 1) Real.log {0}ᶜ := Real.contDiffOn_log
  have h1 : ContDiffOn ℝ ((2 : ℕ) + 1) (fun t : ℝ ↦ 1 + t) (Ioi (-1 : ℝ)) :=
    (contDiff_const.add contDiff_id).contDiffOn
  refine h0.comp h1 fun t ht ↦ ?_
  simp only [mem_Ioi] at ht
  simp only [mem_compl_iff, mem_singleton_iff]
  linarith

private lemma iteratedDeriv_log_one_add_one {t : ℝ} (ht : -1 < t) :
    iteratedDeriv 1 (fun u : ℝ ↦ Real.log (1 + u)) t = (1 + t)⁻¹ := by
  rw [iteratedDeriv_one]
  have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 : ℝ) / (1 + t)) t :=
    ((hasDerivAt_id' t).const_add 1).log (by linarith)
  simpa using hd.deriv

private lemma iteratedDeriv_log_one_add_two {t : ℝ} (ht : -1 < t) :
    iteratedDeriv 2 (fun u : ℝ ↦ Real.log (1 + u)) t = -((1 + t) ^ 2)⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (fun u : ℝ ↦ Real.log (1 + u)) =ᶠ[𝓝 t] fun u : ℝ ↦ (1 + u)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hd : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) ((1 : ℝ) / (1 + u)) u :=
      ((hasDerivAt_id' u).const_add 1).log (by linarith [mem_Ioi.mp hu])
    simpa using hd.deriv
  have hd_inv : HasDerivAt (fun u : ℝ ↦ (1 + u)⁻¹) (-((1 + t) ^ 2)⁻¹) t :=
    (((hasDerivAt_id' t).const_add 1).inv (by linarith)).congr_deriv (by ring)
  rw [hev.deriv_eq, hd_inv.deriv]

private lemma iteratedDeriv_log_one_add_three {t : ℝ} (ht : -1 < t) :
    iteratedDeriv 3 (fun u : ℝ ↦ Real.log (1 + u)) t = 2 / (1 + t) ^ 3 := by
  rw [iteratedDeriv_succ]
  have hev : iteratedDeriv 2 (fun u : ℝ ↦ Real.log (1 + u)) =ᶠ[𝓝 t]
      fun u : ℝ ↦ -((1 + u) ^ 2)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact iteratedDeriv_log_one_add_two hu
  have h1t : 1 + t ≠ 0 := by linarith
  have hpow2 : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 h1t
  have hd_sq : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ 2) (2 * (1 + t)) t :=
    (((hasDerivAt_id' t).const_add 1).pow 2).congr_deriv (by ring)
  have hd_neg_inv : HasDerivAt (fun u : ℝ ↦ -((1 + u) ^ 2)⁻¹) (2 / (1 + t) ^ 3) t := by
    refine (hd_sq.inv hpow2).neg.congr_deriv ?_
    field_simp [h1t]
  rw [hev.deriv_eq, hd_neg_inv.deriv]

/-- Exact Lagrange-form 3rd-order Taylor remainder for `x ↦ Real.log (1 + x)` around `μ₁ ≥ 0`
on `[0, ∞)` when `μ₁ ≠ x`. -/
theorem log_one_add_second_order_lagrange {x μ₁ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ₁)
    (hne : μ₁ ≠ x) :
    ∃ ξ ∈ uIoo μ₁ x,
      Real.log (1 + x) =
        Real.log (1 + μ₁) + (x - μ₁) / (1 + μ₁) - (x - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2) +
          (x - μ₁) ^ 3 / (3 * (1 + ξ) ^ 3) := by
  have huIcc_sub : uIcc μ₁ x ⊆ Ioi (-1 : ℝ) := by
    intro t ht
    rw [mem_uIcc] at ht
    simp only [mem_Ioi]
    rcases ht with h | h <;> linarith
  have hf_on : ContDiffOn ℝ ((2 : ℕ) + 1) (fun t : ℝ ↦ Real.log (1 + t)) (uIcc μ₁ x) :=
    contDiffOn_log_one_add_Ioi.mono huIcc_sub
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf_on
  have hμ_in : μ₁ ∈ uIcc μ₁ x := left_mem_uIcc
  have hμ_gt : -1 < μ₁ := by linarith
  have h1μ₁ : 0 < 1 + μ₁ := by linarith
  have hf_at : ∀ k : ℕ, k ≤ 2 → ContDiffAt ℝ k (fun t : ℝ ↦ Real.log (1 + t)) μ₁ := fun k hk ↦
    (contDiffOn_log_one_add_Ioi.contDiffAt (isOpen_Ioi.mem_nhds hμ_gt)).of_le
      (by exact_mod_cast (by omega : k ≤ 3))
  have htaylor :
      taylorWithinEval (fun t : ℝ ↦ Real.log (1 + t)) 2 (uIcc μ₁ x) μ₁ x =
        Real.log (1 + μ₁) + (x - μ₁) / (1 + μ₁) - (x - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2) := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hu := uniqueDiffOn_uIcc hne
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf_at 0 (by omega)) hμ_in,
      iteratedDerivWithin_eq_iteratedDeriv hu (hf_at 1 (by omega)) hμ_in,
      iteratedDerivWithin_eq_iteratedDeriv hu (hf_at 2 (by omega)) hμ_in,
      iteratedDeriv_zero, iteratedDeriv_log_one_add_one hμ_gt,
      iteratedDeriv_log_one_add_two hμ_gt]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, smul_eq_mul]
    field_simp [h1μ₁.ne']
    ring
  have hξ_in : ξ ∈ Ioi (-1 : ℝ) := huIcc_sub (Ioo_subset_Icc_self hξ_mem)
  rw [htaylor, iteratedDeriv_log_one_add_three hξ_in] at hξ_eq
  refine ⟨ξ, hξ_mem, ?_⟩
  have hfac3 : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hfac3] at hξ_eq
  have hlog : Real.log (1 + x) = Real.log (1 + μ₁) + (x - μ₁) / (1 + μ₁) -
      (x - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2) +
      2 / (1 + ξ) ^ 3 * (x - μ₁) ^ (2 + 1) / 6 := by
    linarith
  have h1ξ_ne : 1 + ξ ≠ 0 := by linarith [mem_Ioi.mp hξ_in]
  rw [hlog]
  field_simp [h1ξ_ne]
  ring

/-- Uniform cubic remainder bound for the second-order Taylor approximation of `x ↦ log (1 + x)`
on `[0, ∞)`:
$|\ln(1 + x) - [\ln(1 + \mu_1) + \frac{x - \mu_1}{1 + \mu_1} -
\frac{(x - \mu_1)^2}{2(1 + \mu_1)^2}]| \le \frac{|x - \mu_1|^3}{3}$. -/
theorem log_one_add_second_order_remainder {x μ₁ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ₁) :
    |Real.log (1 + x) - (Real.log (1 + μ₁) + (x - μ₁) / (1 + μ₁) -
        (x - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2))| ≤
      |x - μ₁| ^ 3 / 3 := by
  by_cases hxeq : μ₁ = x
  · subst hxeq
    simp
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := log_one_add_second_order_lagrange hx hμ hxeq
    have hξ_nonneg : 0 ≤ ξ := (le_min hμ hx).trans hξ_mem.1.le
    have hden_ge : (3 : ℝ) ≤ 3 * (1 + ξ) ^ 3 := by
      have h1ξ : 1 ≤ (1 + ξ) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    have hsub :
        Real.log (1 + x) - (Real.log (1 + μ₁) + (x - μ₁) / (1 + μ₁) -
            (x - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2)) =
          (x - μ₁) ^ 3 / (3 * (1 + ξ) ^ 3) := by
      linarith
    rw [hsub, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 3 * (1 + ξ) ^ 3)]
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) 3) (by positivity) hden_ge

/-- Error bound for the second-order Taylor approximation of ergodic capacity in terms of the
third central absolute moment of the SNR $\gamma$. -/
theorem ergodicCapacity_sub_secondOrderApprox_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {γ : Ω₀ → ℝ}
    (hγ_nn : ∀ᵐ ω ∂P, 0 ≤ γ ω) (hγ_int : Integrable γ P)
    (hγ2_int : Integrable (fun ω ↦ γ ω ^ 2) P)
    (hγ3_int : Integrable (fun ω ↦ |γ ω - ∫ ω', γ ω' ∂P| ^ 3) P)
    (hlog_int : Integrable (fun ω ↦ Real.log (1 + γ ω)) P) :
    |ergodicCapacity P γ -
        ergodicCapacitySecondOrderApprox (∫ ω, γ ω ∂P) (∫ ω, γ ω ^ 2 ∂P)| ≤
      (1 / Real.log 2) * ((∫ ω, |γ ω - ∫ ω', γ ω' ∂P| ^ 3 ∂P) / 3) := by
  set μ₁ : ℝ := ∫ ω, γ ω ∂P
  set μ₂ : ℝ := ∫ ω, γ ω ^ 2 ∂P
  have hμ₁_nn : 0 ≤ μ₁ := integral_nonneg_of_ae hγ_nn
  let T : Ω₀ → ℝ := fun ω ↦
    Real.log (1 + μ₁) + (γ ω - μ₁) / (1 + μ₁) - (γ ω - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2)
  have hT_lin_int : Integrable (fun ω ↦ (γ ω - μ₁) / (1 + μ₁)) P := by
    have h0 : Integrable (fun ω ↦ (1 + μ₁)⁻¹ * (γ ω - μ₁)) P :=
      (hγ_int.sub (integrable_const μ₁)).const_mul (1 + μ₁)⁻¹
    exact h0.congr (ae_of_all _ fun ω ↦ by ring)
  have hT_quad_int : Integrable (fun ω ↦ (γ ω - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2)) P := by
    have heq : (fun ω ↦ (γ ω - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2)) = fun ω ↦
        (2 * (1 + μ₁) ^ 2)⁻¹ * (γ ω ^ 2 - (2 * μ₁) * γ ω + μ₁ ^ 2) := by
      ext ω; ring
    rw [heq]
    have h0 : Integrable (fun ω ↦ γ ω ^ 2 - (2 * μ₁) * γ ω + μ₁ ^ 2) P :=
      (hγ2_int.sub (hγ_int.const_mul (2 * μ₁))).add (integrable_const (μ₁ ^ 2))
    exact h0.const_mul _
  have hT_int : Integrable T P := ((integrable_const _).add hT_lin_int).sub hT_quad_int
  have hlin_zero : ∫ ω, (γ ω - μ₁) / (1 + μ₁) ∂P = 0 := by
    have heq : (fun ω ↦ (γ ω - μ₁) / (1 + μ₁)) = fun ω ↦ (1 + μ₁)⁻¹ * (γ ω - μ₁) := by
      ext ω; ring
    rw [heq, integral_const_mul, integral_sub hγ_int (integrable_const μ₁), integral_const]
    simp [μ₁]
  have hquad_val : ∫ ω, (γ ω - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2) ∂P =
      (μ₂ - μ₁ ^ 2) / (2 * (1 + μ₁) ^ 2) := by
    have heq : (fun ω ↦ (γ ω - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2)) = fun ω ↦
        (2 * (1 + μ₁) ^ 2)⁻¹ * (γ ω ^ 2 - (2 * μ₁) * γ ω + μ₁ ^ 2) := by
      ext ω; ring
    have h_sub_int : Integrable (fun ω ↦ γ ω ^ 2 - 2 * μ₁ * γ ω) P :=
      hγ2_int.sub (hγ_int.const_mul (2 * μ₁))
    rw [heq, integral_const_mul,
      integral_add (f := fun ω ↦ γ ω ^ 2 - 2 * μ₁ * γ ω) (g := fun _ ↦ μ₁ ^ 2)
        h_sub_int (integrable_const (μ₁ ^ 2)),
      integral_sub (f := fun ω ↦ γ ω ^ 2) (g := fun ω ↦ 2 * μ₁ * γ ω)
        hγ2_int (hγ_int.const_mul (2 * μ₁)),
      integral_const_mul, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    change (2 * (1 + μ₁) ^ 2)⁻¹ * (μ₂ - 2 * μ₁ * μ₁ + μ₁ ^ 2) = _
    ring
  have hT_val : ∫ ω, T ω ∂P = Real.log (1 + μ₁) - (μ₂ - μ₁ ^ 2) / (2 * (1 + μ₁) ^ 2) := by
    dsimp only [T]
    rw [integral_sub (f := fun ω ↦ Real.log (1 + μ₁) + (γ ω - μ₁) / (1 + μ₁))
        (g := fun ω ↦ (γ ω - μ₁) ^ 2 / (2 * (1 + μ₁) ^ 2))
        ((integrable_const (Real.log (1 + μ₁))).add hT_lin_int) hT_quad_int,
      integral_add (f := fun _ ↦ Real.log (1 + μ₁)) (g := fun ω ↦ (γ ω - μ₁) / (1 + μ₁))
        (integrable_const (Real.log (1 + μ₁))) hT_lin_int,
      integral_const, hlin_zero, hquad_val]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, add_zero]
  rw [ergodicCapacity_def, ergodicCapacitySecondOrderApprox_def, ← hT_val, ← mul_sub,
    ← integral_sub hlog_int hT_int]
  have hlog2 : 0 < 1 / Real.log 2 := by positivity [Real.log_pos one_lt_two]
  rw [abs_mul, abs_of_pos hlog2]
  refine mul_le_mul_of_nonneg_left ?_ hlog2.le
  calc
    |∫ ω, (Real.log (1 + γ ω) - T ω) ∂P|
      = ‖∫ ω, (Real.log (1 + γ ω) - T ω) ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖Real.log (1 + γ ω) - T ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |γ ω - μ₁| ^ 3 / 3 ∂P := by
        refine integral_mono_ae (hlog_int.sub hT_int).norm (hγ3_int.div_const 3) ?_
        filter_upwards [hγ_nn] with ω hω
        rw [Real.norm_eq_abs]
        exact log_one_add_second_order_remainder hω hμ₁_nn
    _ = (∫ ω, |γ ω - μ₁| ^ 3 ∂P) / 3 := integral_div 3 _

/-- Erratum counterexample (`RISCOMMLsubmitted.tex:262`, Eq. (17)): Eq. (17) prints
$(1 + \mu(2))^2$ in the denominator instead of $(1 + \mu(1))^2$. On a fair Bernoulli SNR taking
values $1$ and $3$ ($\mu(1) = 2$, $\mu(2) = 5$, $\mathrm{Var}(\gamma) = 1$), the printed formula
evaluates with denominator $2(1 + 5)^2 = 72$ rather than $2(1 + 2)^2 = 18$. -/
theorem ergodicCapacitySecondOrderApprox_erratum_counterexample :
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let γ : Bool → ℝ := fun b ↦ if b then 1 else 3
    IsProbabilityMeasure P ∧
      (∫ b, γ b ∂P = 2) ∧
      (∫ b, γ b ^ 2 ∂P = 5) ∧
      variance γ P = 1 ∧
      (1 / Real.log 2) * (Real.log (1 + 2) - (5 - 2 ^ 2) / (2 * (1 + 5) ^ 2)) ≠
        ergodicCapacitySecondOrderApprox 2 5 := by
  intro P γ
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    dsimp only [P]
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      one_div, ENNReal.inv_two_add_inv_two]
  have hint_eval :
      ∀ f : Bool → ℝ, ∫ b, f b ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    intro f
    have hsm1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hsm2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    dsimp only [P]
    rw [integral_add_measure hsm1 hsm2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hμ₁ : ∫ b, γ b ∂P = 2 := by
    rw [hint_eval]
    norm_num [γ]
  have hμ₂ : ∫ b, γ b ^ 2 ∂P = 5 := by
    rw [hint_eval]
    norm_num [γ]
  have hmem2 : MemLp γ 2 P := by
    refine MemLp.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 3 (ae_of_all _ fun b ↦ ?_)
    cases b <;> norm_num [γ]
  have hvar : variance γ P = 1 := by
    rw [variance_eq_sub hmem2]
    change ∫ b, γ b ^ 2 ∂P - (∫ b, γ b ∂P) ^ 2 = 1
    rw [hμ₁, hμ₂]
    norm_num
  have hne : (1 / Real.log 2) * (Real.log (1 + 2) - (5 - 2 ^ 2) / (2 * (1 + 5) ^ 2)) ≠
      ergodicCapacitySecondOrderApprox 2 5 := by
    rw [ergodicCapacitySecondOrderApprox_def]
    have hlog2 : (1 / Real.log 2 : ℝ) ≠ 0 := one_div_ne_zero (Real.log_pos one_lt_two).ne'
    intro heq
    have heq' := mul_left_cancel₀ hlog2 heq
    linarith
  exact ⟨hP_prob, hμ₁, hμ₂, hvar, hne⟩

/-! ### Large-$N$ RPS Closed-Form Capacity & High-SNR Asymptotics (Section IV-D) -/

/-- Closed-form large-$N$ RPS ergodic capacity
$\frac{1}{\ln 2}\exp\!\left(\frac{1}{2\sigma_1^2}\right)
E_1\!\left(\frac{1}{2\sigma_1^2}\right)$
with rate $\lambda = 1/(2\sigma_1^2) = (N \rho \Omega_g \Omega_h)^{-1}$
(Section IV-D, `RISCOMMLsubmitted.tex:267`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsLargeNErgodicCapacity (N : ℕ) (ρ ΩH ΩG : ℝ) : ℝ :=
  (1 / Real.log 2) * Real.exp (rpsLargeNExpRate N ρ ΩH ΩG) *
    Real.expIntegralE1 (rpsLargeNExpRate N ρ ΩH ΩG)

/-- Unfolding lemma for `rpsLargeNErgodicCapacity`. -/
theorem rpsLargeNErgodicCapacity_def (N : ℕ) (ρ ΩH ΩG : ℝ) :
    rpsLargeNErgodicCapacity N ρ ΩH ΩG =
      (1 / Real.log 2) * Real.exp (rpsLargeNExpRate N ρ ΩH ΩG) *
        Real.expIntegralE1 (rpsLargeNExpRate N ρ ΩH ΩG) :=
  rfl

private lemma rpsLargeNExpRate_eq_inv (N : ℕ) (ρ ΩH ΩG : ℝ) :
    rpsLargeNExpRate N ρ ΩH ΩG = ((N : ℝ) * ρ * ΩG * ΩH)⁻¹ := by
  rw [rpsLargeNExpRate_def, rpsLargeNVariance_def]
  rw [show 2 * ((N : ℝ) * ρ * ΩG * ΩH / 2) = (N : ℝ) * ρ * ΩG * ΩH by ring, one_div]

private lemma integrableOn_log_one_add_mul_exp_rate {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 + x) * (lam * Real.exp (-lam * x))) (Ioi 0) := by
  have hid_one : Integrable id (expMeasure lam) :=
    (TauCeti.Probability.integrable_pow_expMeasure hlam 1).congr (ae_of_all _ fun x ↦ pow_one x)
  have hid_exp : IntegrableOn (fun x : ℝ ↦ (lam * Real.exp (-(lam * x))) * x) (Ioi 0) :=
    ((TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam id).mp
      hid_one).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + x) * (lam * Real.exp (-lam * x)))
      (volume.restrict (Ioi 0)) :=
    (Measurable.mul (Real.measurable_log.comp (measurable_const.add measurable_id))
      (measurable_const.mul ((measurable_const_mul (-lam)).exp))).aestronglyMeasurable
  refine hid_exp.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hlog_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (by positivity))]
  have hmul := mul_le_mul_of_nonneg_right hlog_le (by positivity : 0 ≤ lam * Real.exp (-lam * x))
  rw [show lam * Real.exp (-(lam * x)) * x = x * (lam * Real.exp (-lam * x)) by
    rw [neg_mul]; ring]
  exact hmul

/-- Gradshteyn–Ryzhik Eq. (4.337/2) exponential-logarithmic integral identity:
$\int_0^\infty \ln(1 + x)\,\lambda e^{-\lambda x}\,\mathrm{d}x = e^\lambda E_1(\lambda)$
for all $\lambda > 0$ (Section IV-D, `RISCOMMLsubmitted.tex:265-267`). -/
theorem integral_log_one_add_mul_exp_rate {lam : ℝ} (hlam : 0 < lam) :
    ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * (lam * Real.exp (-lam * x)) =
      Real.exp lam * Real.expIntegralE1 lam := by
  have hint_Ioi := integrableOn_log_one_add_mul_exp_rate hlam
  let F : ℝ → ℝ := fun x ↦
    -Real.exp (-lam * x) * Real.log (1 + x) - Real.exp lam * Real.expIntegralE1 (lam * (1 + x))
  have hF_deriv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.log (1 + x) * (lam * Real.exp (-lam * x))) x := by
    intro x (hx : 0 ≤ x)
    have h1x : 0 < 1 + x := by linarith
    have hd_exp : HasDerivAt (fun t : ℝ ↦ -Real.exp (-lam * t)) (lam * Real.exp (-lam * x)) x := by
      have h := (((hasDerivAt_id' x).const_mul (-lam)).exp).neg
      refine h.congr_deriv ?_
      ring
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log h1x.ne'
    have hd1 := hd_exp.mul hd_log
    have hE1 := (Real.hasDerivAt_expIntegralE1 (mul_pos hlam h1x)).comp x
      (((hasDerivAt_id' x).const_add 1).const_mul lam)
    have hd2 := hE1.const_mul (Real.exp lam)
    refine (hd1.sub hd2).congr_deriv ?_
    have hexp_eq : Real.exp lam * Real.exp (-(lam * (1 + x))) = Real.exp (-lam * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have h1x_ne : 1 + x ≠ 0 := h1x.ne'
    calc
      lam * Real.exp (-lam * x) * Real.log (1 + x) +
          -Real.exp (-lam * x) * (1 / (1 + x)) -
          Real.exp lam * (-Real.exp (-(lam * (1 + x))) / (lam * (1 + x)) * (lam * 1))
        = lam * Real.exp (-lam * x) * Real.log (1 + x) - Real.exp (-lam * x) / (1 + x) +
            (Real.exp lam * Real.exp (-(lam * (1 + x)))) * (lam / (lam * (1 + x))) := by ring
      _ = lam * Real.exp (-lam * x) * Real.log (1 + x) - Real.exp (-lam * x) / (1 + x) +
            Real.exp (-lam * x) / (1 + x) := by
            rw [hexp_eq, show lam / (lam * (1 + x)) = 1 / (1 + x) by field_simp [hlam_ne, h1x_ne]]
            ring
      _ = Real.log (1 + x) * (lam * Real.exp (-lam * x)) := by ring
  have hF0 : F 0 = -(Real.exp lam * Real.expIntegralE1 lam) := by
    simp [F]
  have h_ftc : ∀ R ≥ (0 : ℝ),
      ∫ x in (0 : ℝ)..R, Real.log (1 + x) * (lam * Real.exp (-lam * x)) = F R - F 0 := by
    intro R hR
    have hint_0R : IntervalIntegrable
        (fun x : ℝ ↦ Real.log (1 + x) * (lam * Real.exp (-lam * x))) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hint_Ioi.mono_set Ioc_subset_Ioi_self)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hF_deriv x (by rw [uIcc_of_le hR] at hx; exact hx.1)) hint_0R
  have hlim_lhs := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_Ioi tendsto_id
  have hlim_term1 : Tendsto (fun R : ℝ ↦ Real.exp (-lam * R) * Real.log (1 + R)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun R : ℝ ↦ R * Real.exp (-lam * R)) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hlam)
      have h1 := h0.const_mul lam⁻¹
      rw [mul_zero] at h1
      refine h1.congr' (eventually_atTop.mpr ⟨0, fun R _ ↦ ?_⟩)
      dsimp only [Function.comp_apply, id_eq]
      rw [pow_one, neg_mul]
      field_simp [hlam.ne']
    refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun R hR ↦ ?_⟩)
      (eventually_atTop.mpr ⟨0, fun R hR ↦ ?_⟩) hmul
    · exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (by linarith))
    · have hlog_le : Real.log (1 + R) ≤ R := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + R)]
      rw [mul_comm R (Real.exp (-lam * R))]
      exact mul_le_mul_of_nonneg_left hlog_le (Real.exp_pos _).le
  have hlim_term2 : Tendsto (fun R : ℝ ↦ Real.exp lam * Real.expIntegralE1 (lam * (1 + R)))
      atTop (𝓝 0) := by
    have hE1_lim : Tendsto (fun R : ℝ ↦ Real.expIntegralE1 (lam * (1 + R))) atTop (𝓝 0) := by
      have hmaj : Tendsto (fun R : ℝ ↦ Real.exp (-(lam * (1 + R))) / lam) atTop (𝓝 0) := by
        have h_arg : Tendsto (fun R : ℝ ↦ -(lam * (1 + R))) atTop atBot := by
          have hp : Tendsto (fun R : ℝ ↦ lam * (1 + R)) atTop atTop :=
            (tendsto_atTop_add_const_left _ 1 tendsto_id).const_mul_atTop hlam
          exact tendsto_neg_atTop_atBot.comp hp
        simpa using (Real.tendsto_exp_atBot.comp h_arg).div_const lam
      refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun R hR ↦ ?_⟩)
        (eventually_atTop.mpr ⟨0, fun R hR ↦ ?_⟩) hmaj
      · exact (Real.expIntegralE1_pos (mul_pos hlam (by linarith))).le
      · have hpos : 0 < lam * (1 + R) := mul_pos hlam (by linarith)
        calc Real.expIntegralE1 (lam * (1 + R))
          _ ≤ Real.exp (-(lam * (1 + R))) / (lam * (1 + R)) :=
              Real.expIntegralE1_le_exp_neg_div hpos
          _ ≤ Real.exp (-(lam * (1 + R))) / lam :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le hlam (by nlinarith)
    simpa using hE1_lim.const_mul (Real.exp lam)
  have hlim_rhs : Tendsto (fun R : ℝ ↦ F R - F 0) atTop
      (𝓝 (Real.exp lam * Real.expIntegralE1 lam)) := by
    have h0 : Tendsto (fun R : ℝ ↦ -(Real.exp (-lam * R) * Real.log (1 + R)) -
        Real.exp lam * Real.expIntegralE1 (lam * (1 + R)) +
        Real.exp lam * Real.expIntegralE1 lam) atTop
        (𝓝 (-0 - 0 + Real.exp lam * Real.expIntegralE1 lam)) :=
      ((hlim_term1.neg).sub hlim_term2).add tendsto_const_nhds
    rw [neg_zero, sub_zero, zero_add] at h0
    refine h0.congr' (eventually_atTop.mpr ⟨0, fun R _ ↦ ?_⟩)
    change _ = F R - F 0
    rw [hF0]
    dsimp only [F]
    ring
  have hlim_eq : Tendsto (fun R : ℝ ↦ F R - F 0) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), Real.log (1 + x) * (lam * Real.exp (-lam * x)))) :=
    hlim_lhs.congr' (eventually_atTop.mpr ⟨0, fun R hR ↦ h_ftc R hR⟩)
  exact tendsto_nhds_unique hlim_eq hlim_rhs

/-- Ergodic capacity of an exponential SNR variable $\gamma \sim \mathrm{Exp}(\lambda)$
($\lambda > 0$) equals $\frac{1}{\ln 2} e^\lambda E_1(\lambda)$. -/
theorem ergodicCapacity_expMeasure {lam : ℝ} (hlam : 0 < lam) :
    ergodicCapacity (expMeasure lam) id =
      (1 / Real.log 2) * Real.exp lam * Real.expIntegralE1 lam := by
  rw [ergodicCapacity_def, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
  have heq : (fun x : ℝ ↦ (lam * Real.exp (-(lam * x))) • Real.log (1 + id x)) =
      fun x : ℝ ↦ Real.log (1 + x) * (lam * Real.exp (-lam * x)) := by
    ext x; simp only [smul_eq_mul, id_eq, neg_mul]; ring
  rw [heq, integral_log_one_add_mul_exp_rate hlam]
  ring

/-- In the large-$N$ Gaussian regime `rpsLargeN_gaussian_sq_sum_law` where
$\mathrm{Re}\{Y\}, \mathrm{Im}\{Y\} \stackrel{\text{i.i.d.}}{\sim}
\mathcal{N}(0, \sigma_1^2)$ with $\sigma_1^2 = \mathrm{rpsLargeNVariance}\,N\,\rho\,\Omega_h\,
\Omega_g$, the ergodic capacity equals `rpsLargeNErgodicCapacity N ρ ΩH ΩG`. -/
theorem rpsLargeNErgodicCapacity_eq_ergodicCapacity {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {YR YI : Ω₀ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {ρ ΩH ΩG : ℝ} (hρ : 0 < ρ) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hYR : HasLaw YR (gaussianReal 0 ⟨rpsLargeNVariance N ρ ΩH ΩG, by
      rw [rpsLargeNVariance_def]; positivity⟩) P)
    (hYI : HasLaw YI (gaussianReal 0 ⟨rpsLargeNVariance N ρ ΩH ΩG, by
      rw [rpsLargeNVariance_def]; positivity⟩) P)
    (hindep : IndepFun YR YI P) :
    ergodicCapacity P (fun ω ↦ YR ω ^ 2 + YI ω ^ 2) = rpsLargeNErgodicCapacity N ρ ΩH ΩG := by
  have hvar_pos : 0 < rpsLargeNVariance N ρ ΩH ΩG := by
    rw [rpsLargeNVariance_def]; positivity
  set σ₁ : ℝ := Real.sqrt (rpsLargeNVariance N ρ ΩH ΩG)
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr hvar_pos
  have hσ₁_sq : σ₁ ^ 2 = rpsLargeNVariance N ρ ΩH ΩG := Real.sq_sqrt hvar_pos.le
  have hvar_eq : (⟨rpsLargeNVariance N ρ ΩH ΩG, hvar_pos.le⟩ : ℝ≥0) =
      ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ := Subtype.ext hσ₁_sq.symm
  rw [hvar_eq] at hYR hYI
  obtain ⟨hlaw, _, _⟩ := rpsLargeN_gaussian_sq_sum_law hσ₁ hYR hYI hindep
  have hrate_eq : 1 / (2 * σ₁ ^ 2) = rpsLargeNExpRate N ρ ΩH ΩG := by
    rw [rpsLargeNExpRate_def, hσ₁_sq]
  have hrate_pos : 0 < rpsLargeNExpRate N ρ ΩH ΩG := by
    rw [← hrate_eq]; positivity
  rw [hrate_eq] at hlaw
  have hcomp : ∫ ω, Real.log (1 + (YR ω ^ 2 + YI ω ^ 2)) ∂P =
      ∫ x, Real.log (1 + x) ∂expMeasure (rpsLargeNExpRate N ρ ΩH ΩG) :=
    hlaw.integral_comp (Measurable.aestronglyMeasurable
      (Real.measurable_log.comp (measurable_const.add measurable_id)))
  rw [ergodicCapacity_def, hcomp,
    show (fun x : ℝ ↦ Real.log (1 + x)) = fun x : ℝ ↦ Real.log (1 + id x) from rfl,
    ← ergodicCapacity_def, ergodicCapacity_expMeasure hrate_pos, rpsLargeNErgodicCapacity_def]

/-- Small-argument asymptotic expansion $E_1(\lambda) + \ln \lambda + \gamma \to 0$ as
$\lambda \to 0^+$. -/
theorem tendsto_expIntegralE1_add_log_nhdsGT_zero :
    Tendsto (fun lam : ℝ ↦ Real.expIntegralE1 lam + Real.log lam + Real.eulerMascheroniConstant)
      (𝓝[>] 0) (𝓝 0) := by
  have hmaj : Tendsto (fun lam : ℝ ↦ Real.exp lam - 1) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun lam : ℝ ↦ Real.exp lam - (1 : ℝ)) (𝓝 0) (𝓝 (Real.exp 0 - 1)) :=
      (Real.continuous_exp.continuousAt (x := (0 : ℝ))).sub continuousAt_const
    rw [Real.exp_zero, sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [Real.expIntegralE1_eq_tsum hlam]
  have heq : -Real.eulerMascheroniConstant - Real.log lam +
      (∑' n : ℕ, (-1 : ℝ) ^ n * lam ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) +
      Real.log lam + Real.eulerMascheroniConstant =
      ∑' n : ℕ, (-1 : ℝ) ^ n * lam ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by ring
  rw [heq]
  have hsum_exp : HasSum (fun n : ℕ ↦ lam ^ n / (n.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp lam
  have hsum_shift : Summable (fun n : ℕ ↦ lam ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial lam)
  have htsum_shift : ∑' n : ℕ, lam ^ (n + 1) / ((n + 1).factorial : ℝ) = Real.exp lam - 1 := by
    have h0 := hsum_exp.tsum_eq
    rw [(Real.summable_pow_div_factorial lam).tsum_eq_zero_add] at h0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    linarith
  have hbound : ∀ n : ℕ, ‖(-1 : ℝ) ^ n * lam ^ (n + 1) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖ ≤
      lam ^ (n + 1) / ((n + 1).factorial : ℝ) := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hlam _), abs_of_pos (by positivity :
        (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))]
    exact div_le_div_of_nonneg_left (pow_nonneg hlam.le _) (by positivity)
      (le_mul_of_one_le_left (by positivity) hn1)
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖(-1 : ℝ) ^ n * lam ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖) :=
    hsum_shift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  calc
    ‖∑' n : ℕ, (-1 : ℝ) ^ n * lam ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖
      ≤ ∑' n : ℕ, ‖(-1 : ℝ) ^ n * lam ^ (n + 1) /
          (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, lam ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        hnorm_sum.tsum_le_tsum hbound hsum_shift
    _ = Real.exp lam - 1 := htsum_shift

/-- Small-argument asymptotic $e^\lambda E_1(\lambda) + \ln \lambda + \gamma \to 0$ as
$\lambda \to 0^+$. -/
theorem tendsto_exp_mul_expIntegralE1_add_log_nhdsGT_zero :
    Tendsto (fun lam : ℝ ↦
        Real.exp lam * Real.expIntegralE1 lam + Real.log lam + Real.eulerMascheroniConstant)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun lam : ℝ ↦ Real.exp lam *
      (Real.expIntegralE1 lam + Real.log lam + Real.eulerMascheroniConstant)) (𝓝[>] 0) (𝓝 0) := by
    have hexp : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h : Tendsto Real.exp (𝓝 (0 : ℝ)) (𝓝 (Real.exp 0)) :=
        Real.continuous_exp.continuousAt (x := (0 : ℝ))
      rw [Real.exp_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa using hexp.mul tendsto_expIntegralE1_add_log_nhdsGT_zero
  have hlam_log : Tendsto (fun lam : ℝ ↦ lam * Real.log lam) (𝓝[>] 0) (𝓝 0) := by
    have h_neg : Tendsto (fun lam : ℝ ↦ -Real.log lam) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h_neg).neg
    rw [neg_zero] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    dsimp only [Function.comp_apply]
    rw [pow_one, neg_neg, Real.exp_log hlam]
    ring
  have h2 : Tendsto (fun lam : ℝ ↦
      (Real.exp lam - 1) * (-Real.log lam - Real.eulerMascheroniConstant)) (𝓝[>] 0) (𝓝 0) := by
    have hmaj : Tendsto (fun lam : ℝ ↦
        2 * |lam * Real.log lam| + 2 * |Real.eulerMascheroniConstant| * lam) (𝓝[>] 0) (𝓝 0) := by
      have ha := (hlam_log.abs).const_mul 2
      have hb : Tendsto (fun lam : ℝ ↦ (2 * |Real.eulerMascheroniConstant|) * lam)
          (𝓝[>] 0) (𝓝 0) := by
        have hid : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] 0) (𝓝 0) :=
          (continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using hid.const_mul (2 * |Real.eulerMascheroniConstant|)
      simpa using ha.add hb
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
    have hexp_nn : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam.1.le)
    have h1mlam_pos : 0 < 1 - lam := by linarith [hlam.2]
    have hexp_neg_le : 1 - lam ≤ Real.exp (-lam) := by linarith [Real.add_one_le_exp (-lam)]
    have hexp_le : Real.exp lam ≤ (1 - lam)⁻¹ := by
      have h0 := (inv_le_inv₀ (Real.exp_pos (-lam)) h1mlam_pos).mpr hexp_neg_le
      rwa [Real.exp_neg, inv_inv] at h0
    have hexp_sub_le : Real.exp lam - 1 ≤ 2 * lam := by
      have h1 : (1 - lam)⁻¹ - 1 = lam / (1 - lam) := by
        field_simp [h1mlam_pos.ne']
        ring
      have h2' : lam / (1 - lam) ≤ 2 * lam := by
        have hhalf : (1 / 2 : ℝ) ≤ 1 - lam := by linarith [hlam.2]
        calc lam / (1 - lam) ≤ lam / (1 / 2) :=
              div_le_div_of_nonneg_left hlam.1.le (by norm_num) hhalf
          _ = 2 * lam := by ring
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_nn]
    calc (Real.exp lam - 1) * |-Real.log lam - Real.eulerMascheroniConstant|
      _ ≤ (2 * lam) * (|Real.log lam| + |Real.eulerMascheroniConstant|) := by
          refine mul_le_mul hexp_sub_le ?_ (abs_nonneg _) (by linarith [hlam.1])
          calc |-Real.log lam - Real.eulerMascheroniConstant|
            _ = |-(Real.log lam + Real.eulerMascheroniConstant)| := by ring_nf
            _ = |Real.log lam + Real.eulerMascheroniConstant| := abs_neg _
            _ ≤ |Real.log lam| + |Real.eulerMascheroniConstant| := abs_add_le _ _
      _ = 2 * |lam * Real.log lam| + 2 * |Real.eulerMascheroniConstant| * lam := by
          rw [abs_mul, abs_of_pos hlam.1]
          ring
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr fun lam ↦ ?_
  ring

/-- High-SNR ($\rho \to \infty$) asymptotic expansion of the large-$N$ RPS ergodic capacity
(Section IV-D, `RISCOMMLsubmitted.tex:267`):
$\mathbb{E}\langle C \rangle - \frac{1}{\ln 2}(\ln \rho + \ln(N \Omega_g \Omega_h) - \gamma)
\to 0$. -/
theorem tendsto_rpsLargeNErgodicCapacity_highSNR {N : ℕ} (hN : 1 ≤ N)
    {ΩH ΩG : ℝ} (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) :
    Tendsto (fun ρ : ℝ ↦ rpsLargeNErgodicCapacity N ρ ΩH ΩG -
        (1 / Real.log 2) * (Real.log ρ + Real.log ((N : ℝ) * ΩG * ΩH) -
          Real.eulerMascheroniConstant))
      atTop (𝓝 0) := by
  have hC_pos : 0 < (N : ℝ) * ΩG * ΩH := by positivity
  have hrate_tendsto : Tendsto (fun ρ : ℝ ↦ rpsLargeNExpRate N ρ ΩH ΩG) atTop (𝓝[>] 0) := by
    have hprod : Tendsto (fun ρ : ℝ ↦ (N : ℝ) * ρ * ΩG * ΩH) atTop atTop := by
      have h0 := tendsto_id.const_mul_atTop hC_pos
      refine h0.congr fun ρ ↦ ?_
      dsimp only [id_eq]; ring
    exact (tendsto_inv_atTop_nhdsGT_zero.comp hprod).congr fun ρ ↦
      (rpsLargeNExpRate_eq_inv N ρ ΩH ΩG).symm
  have hcomp := (tendsto_exp_mul_expIntegralE1_add_log_nhdsGT_zero.comp hrate_tendsto).const_mul
    (1 / Real.log 2)
  rw [mul_zero] at hcomp
  refine hcomp.congr' (eventually_atTop.mpr ⟨1, fun ρ hρ ↦ ?_⟩)
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  dsimp only [Function.comp_apply]
  rw [rpsLargeNErgodicCapacity_def, rpsLargeNExpRate_eq_inv]
  have hlog_inv : Real.log (((N : ℝ) * ρ * ΩG * ΩH)⁻¹) =
      -(Real.log ρ + Real.log ((N : ℝ) * ΩG * ΩH)) := by
    rw [Real.log_inv, show (N : ℝ) * ρ * ΩG * ΩH = ρ * ((N : ℝ) * ΩG * ΩH) by ring,
      Real.log_mul hρ_pos.ne' hC_pos.ne']
  rw [hlog_inv]
  ring

/-- High-SNR ergodic capacity slope equals $1$:
$\lim_{\rho \to \infty} \frac{\mathbb{E}\langle C \rangle}{\log_2 \rho} = 1$
(Section IV-D, `RISCOMMLsubmitted.tex:267`). -/
theorem tendsto_rpsLargeNErgodicCapacity_highSNR_slope {N : ℕ} (hN : 1 ≤ N)
    {ΩH ΩG : ℝ} (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) :
    Tendsto (fun ρ : ℝ ↦ rpsLargeNErgodicCapacity N ρ ΩH ΩG / (Real.log ρ / Real.log 2))
      atTop (𝓝 1) := by
  have hinv_log : Tendsto (fun ρ : ℝ ↦ (Real.log ρ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hinv_log2 : Tendsto (fun ρ : ℝ ↦ (Real.log ρ / Real.log 2)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun ρ : ℝ ↦ Real.log ρ / Real.log 2) atTop atTop :=
      Real.tendsto_log_atTop.atTop_mul_const (by positivity [Real.log_pos one_lt_two])
    exact tendsto_inv_atTop_zero.comp h
  have h1 := (tendsto_rpsLargeNErgodicCapacity_highSNR hN hΩH hΩG).mul hinv_log2
  have h2 := hinv_log.const_mul (Real.log ((N : ℝ) * ΩG * ΩH) - Real.eulerMascheroniConstant)
  have hsum := (h1.add (tendsto_const_nhds (x := (1 : ℝ)))).add h2
  simp only [mul_zero, zero_add, add_zero] at hsum
  refine hsum.congr' (eventually_atTop.mpr ⟨2, fun ρ hρ ↦ ?_⟩)
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  field_simp [hlogρ_pos.ne', hlog2_pos.ne']
  ring

/-- High-SNR power offset difference between $N_2$ and $N_1$ RIS elements scales logarithmically:
$\lim_{\rho \to \infty} (C_{N_2}(\rho) - C_{N_1}(\rho)) = \log_2(N_2 / N_1)$
(Section IV-D, `RISCOMMLsubmitted.tex:267`). -/
theorem tendsto_rpsLargeNErgodicCapacity_diff_powerOffset {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁)
    (hN₂ : 1 ≤ N₂) {ΩH ΩG : ℝ} (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) :
    Tendsto (fun ρ : ℝ ↦
        rpsLargeNErgodicCapacity N₂ ρ ΩH ΩG - rpsLargeNErgodicCapacity N₁ ρ ΩH ΩG)
      atTop (𝓝 ((1 / Real.log 2) * Real.log ((N₂ : ℝ) / (N₁ : ℝ)))) := by
  have hdiff := (tendsto_rpsLargeNErgodicCapacity_highSNR hN₂ hΩH hΩG).sub
    (tendsto_rpsLargeNErgodicCapacity_highSNR hN₁ hΩH hΩG)
  rw [sub_self] at hdiff
  have hsum := hdiff.add (tendsto_const_nhds
    (x := (1 / Real.log 2) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))))
  rw [zero_add] at hsum
  have hN₁_pos : (0 : ℝ) < N₁ := by positivity
  have hN₂_pos : (0 : ℝ) < N₂ := by positivity
  have hlog_eq : Real.log ((N₂ : ℝ) * ΩG * ΩH) - Real.log ((N₁ : ℝ) * ΩG * ΩH) =
      Real.log ((N₂ : ℝ) / (N₁ : ℝ)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp [hΩG.ne', hΩH.ne']
  refine hsum.congr fun ρ ↦ ?_
  calc
    rpsLargeNErgodicCapacity N₂ ρ ΩH ΩG -
        (1 / Real.log 2) * (Real.log ρ + Real.log ((N₂ : ℝ) * ΩG * ΩH) -
          Real.eulerMascheroniConstant) -
        (rpsLargeNErgodicCapacity N₁ ρ ΩH ΩG -
          (1 / Real.log 2) * (Real.log ρ + Real.log ((N₁ : ℝ) * ΩG * ΩH) -
            Real.eulerMascheroniConstant)) +
        (1 / Real.log 2) * Real.log ((N₂ : ℝ) / (N₁ : ℝ))
      = rpsLargeNErgodicCapacity N₂ ρ ΩH ΩG - rpsLargeNErgodicCapacity N₁ ρ ΩH ΩG -
          (1 / Real.log 2) * (Real.log ((N₂ : ℝ) * ΩG * ΩH) - Real.log ((N₁ : ℝ) * ΩG * ΩH)) +
          (1 / Real.log 2) * Real.log ((N₂ : ℝ) / (N₁ : ℝ)) := by ring
    _ = rpsLargeNErgodicCapacity N₂ ρ ΩH ΩG - rpsLargeNErgodicCapacity N₁ ρ ΩH ΩG := by
          rw [hlog_eq]; ring

private lemma integrable_log_one_add_expMeasure {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x : ℝ ↦ Real.log (1 + x)) (expMeasure lam) := by
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam]
  refine (integrableOn_log_one_add_mul_exp_rate hlam).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [smul_eq_mul]
  rw [neg_mul]
  ring

/-- Monotonicity of the large-$N$ RPS ergodic capacity in the number of RIS elements $N$
(proved via exponential-measure scaling `(expMeasure 1).map (lam⁻¹ * ·) = expMeasure lam`). -/
theorem rpsLargeNErgodicCapacity_mono_N {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₁₂ : N₁ ≤ N₂)
    {ρ ΩH ΩG : ℝ} (hρ : 0 < ρ) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) :
    rpsLargeNErgodicCapacity N₁ ρ ΩH ΩG ≤ rpsLargeNErgodicCapacity N₂ ρ ΩH ΩG := by
  have hN₂ : 1 ≤ N₂ := hN₁.trans hN₁₂
  set lam₁ : ℝ := rpsLargeNExpRate N₁ ρ ΩH ΩG
  set lam₂ : ℝ := rpsLargeNExpRate N₂ ρ ΩH ΩG
  have hlam₁ : 0 < lam₁ := by dsimp only [lam₁]; rw [rpsLargeNExpRate_eq_inv]; positivity
  have hlam₂ : 0 < lam₂ := by dsimp only [lam₂]; rw [rpsLargeNExpRate_eq_inv]; positivity
  have hlam_le : lam₂ ≤ lam₁ := by
    dsimp only [lam₁, lam₂]
    rw [rpsLargeNExpRate_eq_inv, rpsLargeNExpRate_eq_inv]
    refine inv_anti₀ (by positivity) ?_
    have hN_le : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₁₂
    nlinarith [mul_pos (mul_pos hρ hΩG) hΩH]
  have hinv_le : lam₁⁻¹ ≤ lam₂⁻¹ := inv_anti₀ hlam₂ hlam_le
  have hmap : ∀ {lam : ℝ} (hlam : 0 < lam),
      (expMeasure 1).map (fun u : ℝ ↦ lam⁻¹ * u) = expMeasure lam := by
    intro lam hlam
    simpa [div_inv_eq_mul, one_mul] using
      TauCeti.Probability.expMeasure_map_const_mul (r := (1 : ℝ)) (inv_pos.mpr hlam)
  have hint_scale : ∀ {lam : ℝ} (hlam : 0 < lam),
      Integrable (fun u : ℝ ↦ Real.log (1 + lam⁻¹ * u)) (expMeasure 1) := by
    intro lam hlam
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + x)) (expMeasure lam) :=
      (Real.measurable_log.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    rw [← hmap hlam] at hm
    have h0 := (integrable_map_measure hm (measurable_const_mul lam⁻¹).aemeasurable).mp
    apply h0
    rw [hmap hlam]
    exact integrable_log_one_add_expMeasure hlam
  have heq_int : ∀ {lam : ℝ} (hlam : 0 < lam),
      ∫ x, Real.log (1 + x) ∂expMeasure lam =
        ∫ u, Real.log (1 + lam⁻¹ * u) ∂expMeasure 1 := by
    intro lam hlam
    have h_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + x)) (expMeasure lam) :=
      (Real.measurable_log.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    rw [← hmap hlam] at h_meas ⊢
    exact integral_map (measurable_const_mul lam⁻¹).aemeasurable h_meas
  have hmono_int : ∫ x, Real.log (1 + x) ∂expMeasure lam₁ ≤
      ∫ x, Real.log (1 + x) ∂expMeasure lam₂ := by
    rw [heq_int hlam₁, heq_int hlam₂]
    refine integral_mono_ae (hint_scale hlam₁) (hint_scale hlam₂) ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with u hu
    have h1 : 0 < 1 + lam₁⁻¹ * u := by positivity
    have h2 : 1 + lam₁⁻¹ * u ≤ 1 + lam₂⁻¹ * u := by nlinarith
    exact Real.log_le_log h1 h2
  have hcap_mono : ergodicCapacity (expMeasure lam₁) id ≤ ergodicCapacity (expMeasure lam₂) id := by
    rw [ergodicCapacity_def, ergodicCapacity_def]
    exact mul_le_mul_of_nonneg_left hmono_int (by positivity [Real.log_pos one_lt_two])
  simpa only [ergodicCapacity_expMeasure hlam₁, ergodicCapacity_expMeasure hlam₂,
    rpsLargeNErgodicCapacity_def] using hcap_mono

/-! ### Intended-Domain Non-Vacuity Witness (Section V Parameters) -/

/-- Intended-domain witness with Section V parameters ($N = 4$, $r_h = r_g = 20\text{ m}$,
pathloss exponent $\alpha = 2.5$, carrier $2.45\text{ GHz}$, and $\rho = 100$):
$\Omega > 0$, the large-$N$ RPS ergodic capacity is strictly positive, and Jensen's inequality is
strict on `expMeasure`. -/
theorem intendedDomain_ergodicCapacity_witness :
    let Ω : ℝ := pathLossOmega (3e8 / 2.45e9) 20 2.5
    let lam : ℝ := rpsLargeNExpRate 4 100 Ω Ω
    0 < Ω ∧
      0 < rpsLargeNErgodicCapacity 4 100 Ω Ω ∧
      ergodicCapacity (expMeasure lam) id <
        (1 / Real.log 2) * Real.log (1 + ∫ x, id x ∂expMeasure lam) := by
  dsimp only
  have hΩ : 0 < pathLossOmega (3e8 / 2.45e9) 20 2.5 :=
    pathLossOmega_pos (by norm_num) (by norm_num) 2.5
  set Ω : ℝ := pathLossOmega (3e8 / 2.45e9) 20 2.5
  set lam : ℝ := rpsLargeNExpRate 4 100 Ω Ω
  have hlam : 0 < lam := by
    dsimp only [lam]; rw [rpsLargeNExpRate_eq_inv]; positivity
  have hcap_pos : 0 < rpsLargeNErgodicCapacity 4 100 Ω Ω := by
    rw [rpsLargeNErgodicCapacity_def]
    have hlog2 : 0 < 1 / Real.log 2 := by positivity [Real.log_pos one_lt_two]
    exact mul_pos (mul_pos hlog2 (Real.exp_pos _)) (Real.expIntegralE1_pos hlam)
  have _ : IsProbabilityMeasure (expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have hγ_nn : ∀ᵐ x ∂expMeasure lam, 0 ≤ id x :=
    (TauCeti.Probability.ae_pos_expMeasure lam).mono fun _ hx ↦ hx.le
  have hγ_int : Integrable id (expMeasure lam) :=
    (TauCeti.Probability.integrable_pow_expMeasure hlam 1).congr (ae_of_all _ fun x ↦ pow_one x)
  have hlog_int : Integrable (fun x : ℝ ↦ Real.log (1 + id x)) (expMeasure lam) :=
    integrable_log_one_add_expMeasure hlam
  have hle := ergodicCapacity_le_jensen hγ_nn hγ_int hlog_int
  have hne : ergodicCapacity (expMeasure lam) id ≠
      (1 / Real.log 2) * Real.log (1 + ∫ x, id x ∂expMeasure lam) := by
    intro heq
    have hconst := (ergodicCapacity_eq_jensen_iff hγ_nn hγ_int hlog_int).mp heq
    set c : ℝ := ∫ x, id x ∂expMeasure lam
    have hcompl : expMeasure lam {c}ᶜ = 0 := ae_iff.mp hconst
    have hsing : expMeasure lam {c} = 0 := measure_singleton c
    have huniv : expMeasure lam Set.univ = 0 := by
      have h1 : expMeasure lam Set.univ ≤ expMeasure lam {c} + expMeasure lam {c}ᶜ := by
        calc expMeasure lam Set.univ = expMeasure lam ({c} ∪ {c}ᶜ) := by simp
          _ ≤ expMeasure lam {c} + expMeasure lam {c}ᶜ := measure_union_le _ _
      rw [hsing, hcompl, add_zero] at h1
      exact le_antisymm h1 bot_le
    have hprob : expMeasure lam Set.univ = 1 := measure_univ
    rw [huniv] at hprob
    exact zero_ne_one hprob
  exact ⟨hΩ, hcap_pos, lt_of_le_of_ne hle hne⟩

end

end Papers.arxiv_2309_11893
