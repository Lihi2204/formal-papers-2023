module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Polaczyk,
   "Concentration bounds for sampling without replacement and Hoeffding statistics",
   arXiv:2301.03096 (v1), https://arxiv.org/abs/2301.03096. Original paper copyright (c) 2023
   Bartłomiej Polaczyk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.Integral.Entropy

import PaperLib.Probability.LogSobolev.Entropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Variants of the Herbst Argument

This module formalizes Appendix C ("Variants of the Herbst argument") of Bartłomiej Polaczyk,
*Concentration bounds for sampling without replacement and Hoeffding statistics*
(`arXiv:2301.03096v1`, https://arxiv.org/abs/2301.03096), under standard Lean axioms.

For a real-valued random variable `X` on a probability space `(Ω, μ)` that is `μ`-integrable and
whose Laplace transform `mgf X μ l = ∫ ω, Real.exp (l * X ω) ∂μ` is integrable on `[0, ∞)`, we
establish:

1. **Entropy–Laplace identities and right-hand slope at zero**: exact expressions for the
   functional entropy `μ.entropy (fun ω ↦ Real.exp (l * X ω))` in terms of expectations and the
   derivative `deriv (mgf X μ) l` on `[0, ∞)`, right-hand convergence
   `Real.log (mgf X μ l) / l → ∫ ω, X ω ∂μ` as `l → 0⁺`, and zero-entropy almost-everywhere
   constancy for exponential tilts.
2. **Poisson–Bennett Herbst variant**: integrating the differential inequality
   `l * deriv (mgf X μ) l - mgf X μ l * log (mgf X μ l) ≤ a * l ^ 2 * exp (b * l) * mgf X μ l`
   yields the centered cumulant bound `(a / b) * l * (exp (b * l) - 1)` and the Bennett-type upper
   tail bound `exp (-(t / (2 * b)) * log (1 + (b / (2 * a)) * t))`, together with functional-entropy
   and strict-tail specializations (including the degenerate `a = 0` case).
3. **Self-bounding Herbst–Bernstein variant**: integrating
   `l * deriv (mgf X μ) l - mgf X μ l * log (mgf X μ l)` bounded by
   `l ^ 2 * (a * deriv (mgf X μ) l + b * mgf X μ l)`
   yields `(1 - a * l) * log (∫ exp (l * X) ∂μ) ≤ l * ∫ X ∂μ + b * l ^ 2` for arbitrary `a, b : ℝ`,
   and when `0 < a` and `X` is not `μ`-almost everywhere constant, strict positivity
   `0 < a * ∫ X ∂μ + b` and the two-regime Bernstein tail bound.
4. **Localized Herbst–Bernstein variant**: integrating
   `l * deriv (mgf X μ) l - mgf X μ l * log (mgf X μ l) ≤ b * l ^ 2 * mgf X μ l` on `[0, ε]` yields
   the localized sub-gamma tail bound `exp (-min (ε * t / 2) (t ^ 2 / (4 * b)))`, extended to
   `0 ≤ b` under the functional-entropy hypothesis via zero-entropy rigidity at `b = 0`.

## Main declarations

* `Papers.arxiv_2301_03096.entropy_exp_mul_eq_integral`: functional entropy of
  `ω ↦ Real.exp (l * X ω)` expressed directly via Bochner integrals.
* `Papers.arxiv_2301_03096.entropy_exp_mul_eq_deriv_mgf`: functional entropy identity
  `μ.entropy (exp (l * X)) = l * deriv (mgf X μ) l - mgf X μ l * Real.log (mgf X μ l)`
  for `0 ≤ l`.
* `Papers.arxiv_2301_03096.tendsto_log_mgf_div_nhdsGT_zero`: right-hand limit
  `Real.log (mgf X μ l) / l → ∫ ω, X ω ∂μ` as `l → 0⁺`.
* `Papers.arxiv_2301_03096.ae_eq_integral_of_entropy_exp_nonpos`: if `0 < l` and
  `μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤ 0`, then `X =ᵐ[μ] fun _ ↦ ∫ ω', X ω' ∂μ`.
* `Papers.arxiv_2301_03096.herbst_poisson_cgf_le`,
  `Papers.arxiv_2301_03096.herbst_poisson_cgf_le_of_entropy`: centered cumulant-generating bound
  `Real.log (∫ exp (l * (X - ∫ X)) ∂μ) ≤ (a / b) * l * (Real.exp (b * l) - 1)`.
* `Papers.arxiv_2301_03096.herbst_poisson_tail`,
  `Papers.arxiv_2301_03096.herbst_poisson_tail_gt`,
  `Papers.arxiv_2301_03096.herbst_poisson_tail_of_entropy`,
  `Papers.arxiv_2301_03096.herbst_poisson_tail_gt_of_entropy`,
  `Papers.arxiv_2301_03096.herbst_poisson_tail_gt_of_entropy_nonneg`: Poisson–Bennett upper tail
  bounds from the Herbst differential or functional-entropy inequality.
* `Papers.arxiv_2301_03096.herbst_bernstein_laplace`,
  `Papers.arxiv_2301_03096.herbst_bernstein_laplace_of_entropy`: tilted cumulant inequality
  `(1 - a * l) * Real.log (∫ exp (l * X) ∂μ) ≤ l * ∫ X ∂μ + b * l ^ 2`.
* `Papers.arxiv_2301_03096.herbst_bernstein_pos_and_tail`,
  `Papers.arxiv_2301_03096.herbst_bernstein_pos_and_tail_of_entropy`: positivity
  `0 < a * ∫ X ∂μ + b` and Bernstein tail bound for non-constant `X` when `0 < a`.
* `Papers.arxiv_2301_03096.herbst_bernstein2`,
  `Papers.arxiv_2301_03096.herbst_bernstein2_of_entropy`,
  `Papers.arxiv_2301_03096.herbst_bernstein2_of_entropy_nonneg`: localized `[0, ε]`
  Herbst–Bernstein tail bounds for `0 < b` and `0 ≤ b`.
* `Papers.arxiv_2301_03096.exists_herbst_bernstein_witness`: concrete non-constant Bernoulli
  observable on `Bool` witnessing joint satisfiability of the self-bounding Herbst–Bernstein
  hypotheses.

## Source correspondence

* `sampling.tex`, Appendix C ("Variants of the Herbst argument",
  lines 1595–1817):
  - Entropy–Laplace display (lines 1598–1605) ↔
    `Papers.arxiv_2301_03096.entropy_exp_mul_eq_deriv_mgf`,
    `Papers.arxiv_2301_03096.entropy_exp_mul_eq_integral`.
  - Right-hand slope $H(0^+) = \mathbb{E} X$ (lines 1642, 1729) ↔
    `Papers.arxiv_2301_03096.tendsto_log_mgf_div_nhdsGT_zero`.
  - Proposition C.1 (Eqs. (C.1)–(C.3)) ↔
    `Papers.arxiv_2301_03096.herbst_poisson_cgf_le`,
    `Papers.arxiv_2301_03096.herbst_poisson_cgf_le_of_entropy`,
    `Papers.arxiv_2301_03096.herbst_poisson_tail`,
    `Papers.arxiv_2301_03096.herbst_poisson_tail_gt`,
    `Papers.arxiv_2301_03096.herbst_poisson_tail_of_entropy`,
    `Papers.arxiv_2301_03096.herbst_poisson_tail_gt_of_entropy`,
    `Papers.arxiv_2301_03096.herbst_poisson_tail_gt_of_entropy_nonneg`.
  - Proposition C.2 (Eqs. (C.4)–(C.6)) ↔
    `Papers.arxiv_2301_03096.herbst_bernstein_laplace`,
    `Papers.arxiv_2301_03096.herbst_bernstein_laplace_of_entropy`,
    `Papers.arxiv_2301_03096.herbst_bernstein_pos_and_tail`,
    `Papers.arxiv_2301_03096.herbst_bernstein_pos_and_tail_of_entropy`.
  - Proposition C.3 (Eqs. (C.8)–(C.9)) ↔
    `Papers.arxiv_2301_03096.herbst_bernstein2`,
    `Papers.arxiv_2301_03096.herbst_bernstein2_of_entropy`,
    `Papers.arxiv_2301_03096.herbst_bernstein2_of_entropy_nonneg`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2301_03096

/-! ### 1. Analytic regularity of one-sided Laplace transforms and the entropy–Laplace identity -/

section EntropyLaplace

private lemma mem_interior_integrableExpSet_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ}
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {l : ℝ} (hl : 0 < l) : l ∈ interior (integrableExpSet X μ) :=
  mem_interior.mpr ⟨Ioi 0, fun _ hs ↦ hint _ hs.le, isOpen_Ioi, hl⟩

private lemma integrable_mul_exp_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ}
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {l : ℝ} (hl : 0 < l) : Integrable (fun ω ↦ X ω * Real.exp (l * X ω)) μ := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (mem_interior_integrableExpSet_of_pos hint hl) 1

/-- Integral formula for the functional entropy of an exponential tilt `ω ↦ Real.exp (l * X ω)`
with respect to any measure `μ`. -/
theorem entropy_exp_mul_eq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (l : ℝ) :
    μ.entropy (fun ω ↦ Real.exp (l * X ω)) =
      l * (∫ ω, X ω * Real.exp (l * X ω) ∂μ) -
        (∫ ω, Real.exp (l * X ω) ∂μ) * Real.log (∫ ω, Real.exp (l * X ω) ∂μ) := by
  rw [Measure.entropy_def]
  have hpt : (fun ω ↦ Real.exp (l * X ω) * Real.log (Real.exp (l * X ω))) =
      fun ω ↦ l * (X ω * Real.exp (l * X ω)) :=
    funext fun ω ↦ by rw [Real.log_exp]; ring
  rw [hpt, integral_const_mul]

/-- **Entropy–Laplace identity**: if `ω ↦ Real.exp (l * X ω)` is `μ`-integrable for all `l ≥ 0`,
then for every `l ≥ 0` the functional entropy of `ω ↦ Real.exp (l * X ω)` equals
`l * deriv (mgf X μ) l - mgf X μ l * Real.log (mgf X μ l)`. -/
theorem entropy_exp_mul_eq_deriv_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {l : ℝ} (hl : 0 ≤ l) :
    μ.entropy (fun ω ↦ Real.exp (l * X ω)) =
      l * deriv (mgf X μ) l - mgf X μ l * Real.log (mgf X μ l) := by
  rw [entropy_exp_mul_eq_integral]
  rcases hl.eq_or_lt with rfl | hl_pos
  · simp [mgf]
  · rw [deriv_mgf (mem_interior_integrableExpSet_of_pos hint hl_pos), mgf]

/-- **Zero-entropy rigidity for exponential tilts**: on a probability space, if `ω ↦ exp (l * X ω)`
is integrable for all `l ≥ 0` and `μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤ 0` at some `l > 0`,
then `X` is `μ`-almost everywhere equal to its expectation `∫ ω', X ω' ∂μ`. -/
theorem ae_eq_integral_of_entropy_exp_nonpos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {l : ℝ} (hl : 0 < l)
    (hent : μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤ 0) :
    X =ᵐ[μ] fun _ ↦ ∫ ω', X ω' ∂μ := by
  let g : Ω → ℝ := fun ω ↦ Real.exp (l * X ω)
  have hg0 : 0 ≤ᵐ[μ] g := ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  have hg : Integrable g μ := hint l hl.le
  have hglog : Integrable (fun ω ↦ g ω * Real.log (g ω)) μ := by
    have hpt : (fun ω ↦ g ω * Real.log (g ω)) = fun ω ↦ l * (X ω * Real.exp (l * X ω)) :=
      funext fun ω ↦ by dsimp only [g]; rw [Real.log_exp]; ring
    rw [hpt]
    exact (integrable_mul_exp_of_pos hint hl).const_mul l
  have hent0 : μ.entropy g = 0 :=
    le_antisymm hent (Measure.entropy_nonneg hg0 hg hglog)
  have hae_g : g =ᵐ[μ] fun _ ↦ ∫ y, g y ∂μ :=
    (Measure.entropy_eq_zero_iff_ae_eq_integral hg0 hg hglog).mp hent0
  let c : ℝ := Real.log (∫ y, g y ∂μ) / l
  have hae_c : X =ᵐ[μ] fun _ ↦ c := by
    filter_upwards [hae_g] with ω hω
    have hlog := congrArg Real.log hω
    dsimp only [g] at hlog
    rw [Real.log_exp] at hlog
    exact (eq_div_iff hl.ne').mpr (by linarith)
  have hmean : ∫ ω', X ω' ∂μ = c := by
    rw [integral_congr_ae hae_c, integral_const, probReal_univ, smul_eq_mul, one_mul]
  simpa [hmean] using hae_c

end EntropyLaplace

/-! ### 2. Right-hand derivative of the cumulant-generating function and core Herbst ODE -/

section CoreODE

private lemma exp_mul_sub_one_div_norm_le {s x : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ‖(Real.exp (s * x) - 1) / s‖ ≤ |x| + Real.exp x + 1 := by
  rw [Real.norm_eq_abs]
  rcases le_or_gt x 0 with hx | hx
  · have hsx : s * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le hx
    have hlo : x ≤ (Real.exp (s * x) - 1) / s := by
      rw [le_div_iff₀ hs0]
      linarith [Real.add_one_le_exp (s * x)]
    have hhi : (Real.exp (s * x) - 1) / s ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_le_one_iff.mpr hsx]) hs0.le
    rw [abs_of_nonpos hhi, abs_of_nonpos hx]
    linarith [Real.exp_pos x]
  · have hsx : 0 < s * x := mul_pos hs0 hx
    have hnn : 0 ≤ (Real.exp (s * x) - 1) / s :=
      div_nonneg (by linarith [Real.one_le_exp hsx.le]) hs0.le
    have hconv : Real.exp (s * x) ≤ (1 - s) * 1 + s * Real.exp x := by
      have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ x) (sub_nonneg.mpr hs1) hs0.le
        (sub_add_cancel 1 s)
      simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] using hc
    have hhi : (Real.exp (s * x) - 1) / s ≤ Real.exp x - 1 := by
      rw [div_le_iff₀ hs0]
      linarith
    rw [abs_of_nonneg hnn, abs_of_pos hx]
    linarith

private lemma integrable_exp_mul_sub_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun ω ↦ Real.exp (l * (X ω - ∫ ω', X ω' ∂μ))) μ := by
  have heq : (fun ω ↦ Real.exp (l * (X ω - ∫ ω', X ω' ∂μ))) =
      fun ω ↦ Real.exp (-(l * ∫ ω', X ω' ∂μ)) * Real.exp (l * X ω) :=
    funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  exact (hint l hl).const_mul _

private lemma log_integral_exp_sub_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {l : ℝ} (hl : 0 ≤ l) :
    Real.log (∫ ω, Real.exp (l * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) =
      Real.log (mgf X μ l) - l * ∫ ω', X ω' ∂μ := by
  set m : ℝ := ∫ ω', X ω' ∂μ
  have heq : (fun ω ↦ Real.exp (l * (X ω - m))) =
      fun ω ↦ Real.exp (-(l * m)) * Real.exp (l * X ω) :=
    funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul, ← mgf,
    Real.log_mul (Real.exp_pos _).ne' (mgf_pos (hint l hl)).ne', Real.log_exp]
  ring

private lemma integral_mul_sub_mean_add_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) (l : ℝ) :
    ∫ ω, (l * (X ω - ∫ ω', X ω' ∂μ) + 1) ∂μ = 1 := by
  set m : ℝ := ∫ ω', X ω' ∂μ
  have h1 := integral_add ((hX.sub (integrable_const m)).const_mul l) (integrable_const (1 : ℝ))
  have h2 := integral_sub hX (integrable_const m)
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [h1, integral_const_mul, h2, integral_const, integral_const, probReal_univ, smul_eq_mul,
    one_mul]
  ring

private lemma log_integral_exp_sub_mean_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ Real.log (∫ ω, Real.exp (l * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) := by
  set m : ℝ := ∫ ω', X ω' ∂μ
  have hlin_int : Integrable (fun ω ↦ l * (X ω - m) + 1) μ :=
    ((hX.sub (integrable_const m)).const_mul l).add (integrable_const 1)
  have hle : ∫ ω, (l * (X ω - m) + 1) ∂μ ≤ ∫ ω, Real.exp (l * (X ω - m)) ∂μ :=
    integral_mono hlin_int (integrable_exp_mul_sub_mean hint hl) fun ω ↦
      Real.add_one_le_exp (l * (X ω - m))
  rw [integral_mul_sub_mean_add_one hX l] at hle
  exact Real.log_nonneg hle

private lemma log_integral_exp_sub_mean_pos_of_not_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    (hnc : ¬ ∃ c : ℝ, X =ᵐ[μ] Function.const Ω c) {l : ℝ} (hl : 0 < l) :
    0 < Real.log (∫ ω, Real.exp (l * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) := by
  set m : ℝ := ∫ ω', X ω' ∂μ
  let φ : Ω → ℝ := fun ω ↦ Real.exp (l * (X ω - m)) - (l * (X ω - m) + 1)
  have hlin_int : Integrable (fun ω ↦ l * (X ω - m) + 1) μ :=
    ((hX.sub (integrable_const m)).const_mul l).add (integrable_const 1)
  have hφ_int : Integrable φ μ := (integrable_exp_mul_sub_mean hint hl.le).sub hlin_int
  have hφ_nn : 0 ≤ᵐ[μ] φ :=
    ae_of_all _ fun ω ↦ sub_nonneg.mpr (Real.add_one_le_exp (l * (X ω - m)))
  have hφ_int_nn : 0 ≤ ∫ ω, φ ω ∂μ := integral_nonneg_of_ae hφ_nn
  have hφ_int_ne : ∫ ω, φ ω ∂μ ≠ 0 := by
    intro h0
    have hae0 : φ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hφ_nn hφ_int).mp h0
    refine hnc ⟨m, ?_⟩
    filter_upwards [hae0] with ω hω
    have heq : Real.exp (l * (X ω - m)) = l * (X ω - m) + 1 := sub_eq_zero.mp hω
    have hmul0 : l * (X ω - m) = 0 := by
      by_contra hne
      exact (Real.add_one_lt_exp hne).ne' heq
    rcases mul_eq_zero.mp hmul0 with hl0 | hsub0
    · exact absurd hl0 hl.ne'
    · exact sub_eq_zero.mp hsub0
  have hφ_pos : 0 < ∫ ω, φ ω ∂μ := lt_of_le_of_ne hφ_int_nn hφ_int_ne.symm
  have hsub_eq : ∫ ω, φ ω ∂μ = (∫ ω, Real.exp (l * (X ω - m)) ∂μ) - 1 := by
    have hsub := integral_sub (integrable_exp_mul_sub_mean hint hl.le) hlin_int
    dsimp only [φ]
    rw [hsub, integral_mul_sub_mean_add_one hX l]
  exact Real.log_pos (by linarith)

/-- **Right-hand slope of the cumulant-generating function at zero**: if `X` is `μ`-integrable on a
probability space `(Ω, μ)` and `ω ↦ Real.exp (l * X ω)` is `μ`-integrable for all `l ≥ 0`, then
`Real.log (mgf X μ l) / l → ∫ ω, X ω ∂μ` as `l → 0⁺`. -/
theorem tendsto_log_mgf_div_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ) :
    Tendsto (fun l ↦ Real.log (mgf X μ l) / l) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
  let F : ℝ → Ω → ℝ := fun s ω ↦ (Real.exp (s * X ω) - 1) / s
  have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F s) μ :=
    Eventually.of_forall fun s ↦
      (((hX.aemeasurable.const_mul s).exp.sub aemeasurable_const).div_const s).aestronglyMeasurable
  have hbound_int : Integrable (fun ω ↦ |X ω| + Real.exp (X ω) + 1) μ := by
    have hexp1 : Integrable (fun ω ↦ Real.exp (X ω)) μ := by simpa using hint 1 zero_le_one
    exact (hX.abs.add hexp1).add (integrable_const 1)
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂μ, ‖F s ω‖ ≤ |X ω| + Real.exp (X ω) + 1 :=
    eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun s hs ↦
      ae_of_all _ fun ω ↦ exp_mul_sub_one_div_norm_le hs.1 hs.2
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun s ↦ F s ω) (𝓝[>] 0) (𝓝 (X ω)) := by
    refine ae_of_all _ fun ω ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (s * X ω)) (X ω) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X ω)).exp
    exact ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hs ↦ ne_of_gt hs)).congr fun s ↦ by
        simp [F, slope_def_field]
  have hdom : Tendsto (fun s ↦ ∫ ω, F s ω ∂μ) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hbound_int hlim
  have hdom_mgf : Tendsto (fun s ↦ (mgf X μ s - 1) / s) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
    refine hdom.congr' (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
    have hsub := integral_sub (hint s hs.le) (integrable_const (1 : ℝ))
    dsimp only [F]
    rw [integral_div, hsub, integral_const, probReal_univ, smul_eq_mul, one_mul, mgf]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_mgf
    (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
    (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ ?_)
  · have hnn := log_integral_exp_sub_mean_nonneg hX hint hs.le
    rw [log_integral_exp_sub_mean hint hs.le] at hnn
    exact (le_div_iff₀ hs).mpr (by linarith)
  · exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (mgf_pos (hint s hs.le))) hs.le

private lemma tendsto_log_mgf_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ) :
    Tendsto (fun l ↦ Real.log (mgf X μ l)) (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto (fun l ↦ (Real.log (mgf X μ l) / l) * l) (𝓝[>] 0)
      (𝓝 ((∫ ω, X ω ∂μ) * 0)) :=
    (tendsto_log_mgf_div_nhdsGT_zero hX hint).mul
      (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [mul_zero] at hm
  exact hm.congr' (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦
    div_mul_cancel₀ _ hs.ne')

private lemma hasDerivAt_log_mgf_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u ↦ Real.log (mgf X μ u) / u)
      ((s * deriv (mgf X μ) s - mgf X μ s * Real.log (mgf X μ s)) /
        (s ^ 2 * mgf X μ s)) s := by
  have hs_int := mem_interior_integrableExpSet_of_pos hint hs
  have hpos := mgf_pos (hint s hs.le)
  have hd_mgf : HasDerivAt (mgf X μ) (deriv (mgf X μ) s) s := by
    rw [deriv_mgf hs_int]
    exact hasDerivAt_mgf hs_int
  have hd_div := (hd_mgf.log hpos.ne').div (hasDerivAt_id s) hs.ne'
  convert hd_div using 1
  · rfl
  · dsimp only [id]
    field_simp [hs.ne', hpos.ne']

private lemma log_mgf_div_sub_le_of_ode {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {l : ℝ} (hl : 0 < l) {ψ ψ' : ℝ → ℝ} {ψ₀ : ℝ}
    (hψ_deriv : ∀ s ∈ Ioc 0 l, HasDerivAt ψ (ψ' s) s)
    (hψ_tend : Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀))
    (hode : ∀ s ∈ Ioc 0 l,
      s * deriv (mgf X μ) s - mgf X μ s * Real.log (mgf X μ s) ≤
        s ^ 2 * mgf X μ s * ψ' s) :
    Real.log (mgf X μ l) / l - ψ l ≤ (∫ ω, X ω ∂μ) - ψ₀ := by
  let g : ℝ → ℝ := fun s ↦ Real.log (mgf X μ s) / s - ψ s
  have hg_deriv : ∀ s ∈ Ioc 0 l,
      HasDerivAt g
        ((s * deriv (mgf X μ) s - mgf X μ s * Real.log (mgf X μ s)) /
          (s ^ 2 * mgf X μ s) - ψ' s) s := fun s hs ↦
    (hasDerivAt_log_mgf_div hint hs.1).sub (hψ_deriv s hs)
  have hg_deriv_nonpos : ∀ s ∈ Ioc 0 l, deriv g s ≤ 0 := fun s hs ↦ by
    rw [(hg_deriv s hs).deriv]
    have hpos := mgf_pos (hint s hs.1.le)
    rw [show (s * deriv (mgf X μ) s - mgf X μ s * Real.log (mgf X μ s)) /
          (s ^ 2 * mgf X μ s) - ψ' s =
        (s * deriv (mgf X μ) s - mgf X μ s * Real.log (mgf X μ s) -
          s ^ 2 * mgf X μ s * ψ' s) / (s ^ 2 * mgf X μ s) by
      field_simp [hs.1.ne', hpos.ne']]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hode s hs))
      (mul_nonneg (sq_nonneg _) hpos.le)
  have hg_anti : AntitoneOn g (Ioc 0 l) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 l)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ hg_deriv_nonpos s (interior_subset hs))
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 ((∫ ω, X ω ∂μ) - ψ₀)) :=
    (tendsto_log_mgf_div_nhdsGT_zero hX hint).sub hψ_tend
  exact ge_of_tendsto hg_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT hl) fun s hs ↦
      hg_anti ⟨hs.1, hs.2.le⟩ ⟨hl, le_rfl⟩ hs.2.le

private lemma measureReal_ge_add_le_exp_of_cgf_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {l B : ℝ} (hl : 0 ≤ l)
    (hcgf : Real.log (∫ ω, Real.exp (l * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) ≤ B) (t : ℝ) :
    μ.real {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ≤ Real.exp (-l * t + B) := by
  set m : ℝ := ∫ ω', X ω' ∂μ
  have hset : {ω : Ω | m + t ≤ X ω} = {ω : Ω | t ≤ X ω - m} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine (measure_ge_le_exp_cgf t hl (integrable_exp_mul_sub_mean hint hl)).trans ?_
  exact Real.exp_le_exp.mpr (by linarith [show cgf (fun ω ↦ X ω - m) μ l ≤ B from hcgf])

private lemma measureReal_gt_le_measureReal_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (c : ℝ) :
    μ.real {ω | c < X ω} ≤ μ.real {ω | c ≤ X ω} :=
  measureReal_mono fun ω (hω : c < X ω) ↦ show c ≤ X ω from le_of_lt hω

end CoreODE

/-! ### 3. Poisson–Bennett Herbst variant -/

section HerbstPoisson

/-- **Herbst Poisson–Bennett centered cumulant bound**: if the Laplace transform `mgf X μ` satisfies
`l * deriv (mgf X μ) l - mgf X μ l * log (mgf X μ l) ≤ a * l ^ 2 * exp (b * l) * mgf X μ l`
for all `l ≥ 0` with `0 < b`, then for all `l ≥ 0`,
`Real.log (∫ ω, Real.exp (l * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) ≤ (a / b) * l * (Real.exp (b * l) - 1)`. -/
theorem herbst_poisson_cgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ} (hb : 0 < b)
    (hF : ∀ l : ℝ, 0 ≤ l →
      l * deriv (mgf X μ) l - mgf X μ l * Real.log (mgf X μ l) ≤
        a * l ^ 2 * Real.exp (b * l) * mgf X μ l)
    {l : ℝ} (hl : 0 ≤ l) :
    Real.log (∫ ω, Real.exp (l * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) ≤
      (a / b) * l * (Real.exp (b * l) - 1) := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · simp
  · have hode := log_mgf_div_sub_le_of_ode hX hint hl_pos
      (ψ := fun s ↦ (a / b) * Real.exp (b * s))
      (ψ' := fun s ↦ a * Real.exp (b * s))
      (ψ₀ := a / b)
      (fun s _ ↦ by
        convert (((hasDerivAt_id s).const_mul b).exp.const_mul (a / b)) using 1
        · rfl
        · dsimp only [id]
          field_simp [hb.ne'])
      (by
        have hc : ContinuousAt (fun s : ℝ ↦ (a / b) * Real.exp (b * s)) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
      (fun s hs ↦ by linarith [hF s hs.1.le])
    rw [log_integral_exp_sub_mean hint hl_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hode hl_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hl_pos.ne'] at hmul
    linarith

/-- **Herbst Poisson–Bennett centered cumulant bound (functional-entropy form)**: if
`μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤ a * l ^ 2 * Real.exp (b * l) * ∫ ω, Real.exp (l * X ω) ∂μ`
for all `l ≥ 0` with `0 < b`, then for all `l ≥ 0`,
`Real.log (∫ ω, Real.exp (l * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) ≤ (a / b) * l * (Real.exp (b * l) - 1)`. -/
theorem herbst_poisson_cgf_le_of_entropy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ} (hb : 0 < b)
    (hent : ∀ l : ℝ, 0 ≤ l →
      μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤
        a * l ^ 2 * Real.exp (b * l) * ∫ ω, Real.exp (l * X ω) ∂μ)
    {l : ℝ} (hl : 0 ≤ l) :
    Real.log (∫ ω, Real.exp (l * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) ≤
      (a / b) * l * (Real.exp (b * l) - 1) :=
  herbst_poisson_cgf_le hX hint hb
    (fun s hs ↦ by rw [← entropy_exp_mul_eq_deriv_mgf hint hs, mgf]; exact hent s hs) hl

/-- **Herbst Poisson–Bennett upper tail bound**: if `0 < a`, `0 < b`, and
`l * deriv (mgf X μ) l - mgf X μ l * log (mgf X μ l) ≤ a * l ^ 2 * exp (b * l) * mgf X μ l`
for all `l ≥ 0`, then for every `t ≥ 0`,
`μ.real {ω | ∫ X ∂μ + t ≤ X ω} ≤ exp (-(t / (2 * b)) * log (1 + (b / (2 * a)) * t))`. -/
theorem herbst_poisson_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF : ∀ l : ℝ, 0 ≤ l →
      l * deriv (mgf X μ) l - mgf X μ l * Real.log (mgf X μ l) ≤
        a * l ^ 2 * Real.exp (b * l) * mgf X μ l)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ≤
      Real.exp (-(t / (2 * b)) * Real.log (1 + (b / (2 * a)) * t)) := by
  let u : ℝ := 1 + (b / (2 * a)) * t
  have hu_ge : 1 ≤ u := by
    dsimp only [u]
    linarith [show 0 ≤ (b / (2 * a)) * t by positivity]
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
  let l : ℝ := (1 / b) * Real.log u
  have hl : 0 ≤ l := mul_nonneg (by positivity) (Real.log_nonneg hu_ge)
  have hcgf := herbst_poisson_cgf_le hX hint hb hF hl
  have hch := measureReal_ge_add_le_exp_of_cgf_le hint hl hcgf t
  refine hch.trans_eq ?_
  congr 1
  have hbl : b * l = Real.log u := by dsimp only [l]; field_simp [hb.ne']
  rw [hbl, Real.exp_log hu_pos]
  dsimp only [l, u]
  field_simp [ha.ne', hb.ne']
  ring

/-- Strict-inequality variant of `herbst_poisson_tail` bounding
`μ.real {ω | ∫ ω', X ω' ∂μ + t < X ω}` for `t ≥ 0`. -/
theorem herbst_poisson_tail_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF : ∀ l : ℝ, 0 ≤ l →
      l * deriv (mgf X μ) l - mgf X μ l * Real.log (mgf X μ l) ≤
        a * l ^ 2 * Real.exp (b * l) * mgf X μ l)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', X ω' ∂μ + t < X ω} ≤
      Real.exp (-(t / (2 * b)) * Real.log (1 + (b / (2 * a)) * t)) :=
  (measureReal_gt_le_measureReal_ge μ X _).trans (herbst_poisson_tail hX hint ha hb hF ht)

/-- Functional-entropy wrapper for `herbst_poisson_tail`: if `0 < a`, `0 < b`, and
`μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤ a * l ^ 2 * Real.exp (b * l) * ∫ ω, Real.exp (l * X ω) ∂μ`
for all `l ≥ 0`, then for every `t ≥ 0`,
`μ.real {ω | ∫ X ∂μ + t ≤ X ω} ≤ exp (-(t / (2 * b)) * log (1 + (b / (2 * a)) * t))`. -/
theorem herbst_poisson_tail_of_entropy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hent : ∀ l : ℝ, 0 ≤ l →
      μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤
        a * l ^ 2 * Real.exp (b * l) * ∫ ω, Real.exp (l * X ω) ∂μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ≤
      Real.exp (-(t / (2 * b)) * Real.log (1 + (b / (2 * a)) * t)) :=
  herbst_poisson_tail hX hint ha hb
    (fun s hs ↦ by rw [← entropy_exp_mul_eq_deriv_mgf hint hs, mgf]; exact hent s hs) ht

/-- Strict-inequality functional-entropy wrapper for `herbst_poisson_tail` when `0 < a` and
`0 < b`. -/
theorem herbst_poisson_tail_gt_of_entropy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hent : ∀ l : ℝ, 0 ≤ l →
      μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤
        a * l ^ 2 * Real.exp (b * l) * ∫ ω, Real.exp (l * X ω) ∂μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', X ω' ∂μ + t < X ω} ≤
      Real.exp (-(t / (2 * b)) * Real.log (1 + (b / (2 * a)) * t)) :=
  (measureReal_gt_le_measureReal_ge μ X _).trans
    (herbst_poisson_tail_of_entropy hX hint ha hb hent ht)

/-- Extended strict-tail Poisson–Bennett bound allowing `0 ≤ a` and `0 < b`: when `a = 0`, zero
functional entropy forces `X =ᵐ[μ] ∫ X ∂μ`, so `{ω | ∫ X ∂μ + t < X ω}` has `μ`-measure zero for
all `t ≥ 0`. -/
theorem herbst_poisson_tail_gt_of_entropy_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hent : ∀ l : ℝ, 0 ≤ l →
      μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤
        a * l ^ 2 * Real.exp (b * l) * ∫ ω, Real.exp (l * X ω) ∂μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', X ω' ∂μ + t < X ω} ≤
      Real.exp (-(t / (2 * b)) * Real.log (1 + (b / (2 * a)) * t)) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hae : X =ᵐ[μ] fun _ ↦ ∫ ω', X ω' ∂μ :=
      ae_eq_integral_of_entropy_exp_nonpos hint zero_lt_one (by simpa using hent 1 zero_le_one)
    have hsub : {ω : Ω | ∫ ω', X ω' ∂μ + t < X ω} ⊆
        {ω : Ω | ¬ X ω = (fun _ ↦ ∫ ω', X ω' ∂μ) ω} := by
      intro ω hω heq
      simp only [Set.mem_ofPred_eq] at hω heq
      linarith
    have hnull : μ {ω | ∫ ω', X ω' ∂μ + t < X ω} = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · exact herbst_poisson_tail_gt_of_entropy hX hint ha_pos hb hent ht

end HerbstPoisson

/-! ### 4. Self-bounding Herbst–Bernstein variant -/

section HerbstBernstein

/-- **Herbst–Bernstein tilted cumulant inequality**: for any `a b : ℝ`, if
`l * deriv (mgf X μ) l - mgf X μ l * log (mgf X μ l)` is bounded above by
`l ^ 2 * (a * deriv (mgf X μ) l + b * mgf X μ l)` for all `l ≥ 0`, then for all `l ≥ 0`,
`(1 - a * l) * Real.log (∫ ω, Real.exp (l * X ω) ∂μ) ≤ l * (∫ ω, X ω ∂μ) + b * l ^ 2`. -/
theorem herbst_bernstein_laplace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ}
    (hF : ∀ l : ℝ, 0 ≤ l →
      l * deriv (mgf X μ) l - mgf X μ l * Real.log (mgf X μ l) ≤
        l ^ 2 * (a * deriv (mgf X μ) l + b * mgf X μ l))
    {l : ℝ} (hl : 0 ≤ l) :
    (1 - a * l) * Real.log (∫ ω, Real.exp (l * X ω) ∂μ) ≤
      l * (∫ ω, X ω ∂μ) + b * l ^ 2 := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · simp
  · have hode := log_mgf_div_sub_le_of_ode hX hint hl_pos
      (ψ := fun s ↦ a * Real.log (mgf X μ s) + b * s)
      (ψ' := fun s ↦ a * (deriv (mgf X μ) s / mgf X μ s) + b)
      (ψ₀ := 0)
      (fun s hs ↦ by
        have hs_int := mem_interior_integrableExpSet_of_pos hint hs.1
        have hpos := mgf_pos (hint s hs.1.le)
        have hd_mgf : HasDerivAt (mgf X μ) (deriv (mgf X μ) s) s := by
          rw [deriv_mgf hs_int]
          exact hasDerivAt_mgf hs_int
        have hd_b : HasDerivAt (fun u : ℝ ↦ b * u) b s := by
          simpa using (hasDerivAt_id s).const_mul b
        exact ((hd_mgf.log hpos.ne').const_mul a).add hd_b)
      (by
        have ha_t : Tendsto (fun s ↦ a * Real.log (mgf X μ s)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_log_mgf_nhdsGT_zero hX hint).const_mul a
        have hb_t : Tendsto (fun s : ℝ ↦ b * s) (𝓝[>] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun s : ℝ ↦ b * s) 0 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ha_t.add hb_t)
      (fun s hs ↦ by
        have hpos := mgf_pos (hint s hs.1.le)
        have hmul : s ^ 2 * mgf X μ s * (a * (deriv (mgf X μ) s / mgf X μ s) + b) =
            s ^ 2 * (a * deriv (mgf X μ) s + b * mgf X μ s) := by
          field_simp [hpos.ne']
        rw [hmul]
        exact hF s hs.1.le)
    have hmul := mul_le_mul_of_nonneg_left hode hl_pos.le
    rw [sub_zero, mul_sub, mul_div_cancel₀ _ hl_pos.ne'] at hmul
    rw [← mgf]
    nlinarith

/-- **Herbst–Bernstein tilted cumulant inequality (functional-entropy form)**: for any `a b : ℝ`,
if `μ.entropy (exp (l * X)) ≤ l ^ 2 * (a * ∫ X * exp (l * X) ∂μ + b * ∫ exp (l * X) ∂μ)` for all
`l ≥ 0`, then `(1 - a * l) * Real.log (∫ exp (l * X) ∂μ) ≤ l * ∫ X ∂μ + b * l ^ 2` for all
`l ≥ 0`. -/
theorem herbst_bernstein_laplace_of_entropy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ}
    (hent : ∀ l : ℝ, 0 ≤ l →
      μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤
        l ^ 2 * (a * (∫ ω, X ω * Real.exp (l * X ω) ∂μ) + b * ∫ ω, Real.exp (l * X ω) ∂μ))
    {l : ℝ} (hl : 0 ≤ l) :
    (1 - a * l) * Real.log (∫ ω, Real.exp (l * X ω) ∂μ) ≤
      l * (∫ ω, X ω ∂μ) + b * l ^ 2 := by
  refine herbst_bernstein_laplace hX hint (fun s hs ↦ ?_) hl
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [mgf]
  · rw [← entropy_exp_mul_eq_deriv_mgf hint hs_pos.le,
      deriv_mgf (mem_interior_integrableExpSet_of_pos hint hs_pos), mgf]
    exact hent s hs_pos.le

/-- **Self-bounding Herbst–Bernstein concentration inequality**: if `0 < a`, `X` is not `μ`-almost
everywhere constant, and `l * deriv (mgf X μ) l - mgf X μ l * log (mgf X μ l)` is bounded above by
`l ^ 2 * (a * deriv (mgf X μ) l + b * mgf X μ l)` for all `l ≥ 0`, then `0 < a * ∫ X ∂μ + b` and
`μ.real {ω | ∫ X ∂μ + t ≤ X ω} ≤ exp (-min (t / (4 * a)) (t ^ 2 / (8 * (a * ∫ X ∂μ + b))))`
for every `t ≥ 0`. -/
theorem herbst_bernstein_pos_and_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ} (ha : 0 < a) (hnc : ¬ ∃ c : ℝ, X =ᵐ[μ] Function.const Ω c)
    (hF : ∀ l : ℝ, 0 ≤ l →
      l * deriv (mgf X μ) l - mgf X μ l * Real.log (mgf X μ l) ≤
        l ^ 2 * (a * deriv (mgf X μ) l + b * mgf X μ l)) :
    0 < a * (∫ ω, X ω ∂μ) + b ∧
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ≤
          Real.exp (-min (t / (4 * a)) (t ^ 2 / (8 * (a * (∫ ω', X ω' ∂μ) + b)))) := by
  set m : ℝ := ∫ ω', X ω' ∂μ
  set V : ℝ := a * m + b
  have h1a : ∀ l : ℝ, 0 ≤ l →
      (1 - a * l) * Real.log (∫ ω, Real.exp (l * (X ω - m)) ∂μ) ≤ l ^ 2 * V := fun l hl ↦ by
    have hlap := herbst_bernstein_laplace hX hint hF hl
    rw [log_integral_exp_sub_mean hint hl, mgf]
    dsimp only [V, m] at hlap ⊢
    nlinarith
  have hV_pos : 0 < V := by
    let l₀ : ℝ := 1 / (2 * a)
    have hl₀ : 0 < l₀ := by positivity
    have hcgf_pos := log_integral_exp_sub_mean_pos_of_not_const hX hint hnc hl₀
    have h1al₀ : 1 - a * l₀ = 1 / 2 := by dsimp only [l₀]; field_simp [ha.ne']; ring
    have hle := h1a l₀ hl₀.le
    rw [h1al₀] at hle
    have hl₀_sq : 0 < l₀ ^ 2 := sq_pos_of_pos hl₀
    nlinarith
  refine ⟨hV_pos, fun t ht ↦ ?_⟩
  have hcgf_le : ∀ l : ℝ, 0 ≤ l → l ≤ 1 / (2 * a) →
      Real.log (∫ ω, Real.exp (l * (X ω - m)) ∂μ) ≤ 2 * l ^ 2 * V := fun l hl0 hlu ↦ by
    have hal : a * l ≤ 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hlu ha.le
      rwa [show a * (1 / (2 * a)) = 1 / 2 by field_simp [ha.ne']] at hm
    have hnn := log_integral_exp_sub_mean_nonneg hX hint hl0
    have hle := h1a l hl0
    nlinarith
  rcases le_or_gt t (2 * V / a) with ht_le | ht_gt
  · let l : ℝ := t / (4 * V)
    have hl0 : 0 ≤ l := by positivity
    have hlu : l ≤ 1 / (2 * a) := by
      dsimp only [l]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hta : t * a ≤ 2 * V := (le_div_iff₀ ha).mp ht_le
      nlinarith
    have hch := measureReal_ge_add_le_exp_of_cgf_le hint hl0 (hcgf_le l hl0 hlu) t
    have hmin : min (t / (4 * a)) (t ^ 2 / (8 * V)) = t ^ 2 / (8 * V) := by
      refine min_eq_right ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hta : t * a ≤ 2 * V := (le_div_iff₀ ha).mp ht_le
      nlinarith
    refine hch.trans_eq ?_
    rw [hmin]
    congr 1
    dsimp only [l]
    field_simp [hV_pos.ne']
    ring
  · let l : ℝ := 1 / (2 * a)
    have hl0 : 0 ≤ l := by positivity
    have hch := measureReal_ge_add_le_exp_of_cgf_le hint hl0 (hcgf_le l hl0 le_rfl) t
    have hmin : min (t / (4 * a)) (t ^ 2 / (8 * V)) = t / (4 * a) := by
      refine min_eq_left ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hta : 2 * V < t * a := (div_lt_iff₀ ha).mp ht_gt
      have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht_gt
      nlinarith
    refine hch.trans ?_
    rw [hmin]
    refine Real.exp_le_exp.mpr ?_
    have hta : 2 * V < t * a := (div_lt_iff₀ ha).mp ht_gt
    have hexp_eq : -l * t + 2 * l ^ 2 * V = (-2 * a * t + 2 * V) / (4 * a ^ 2) := by
      dsimp only [l]
      field_simp [ha.ne']
      ring
    rw [hexp_eq, show -(t / (4 * a)) = (-a * t) / (4 * a ^ 2) by field_simp [ha.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- Functional-entropy wrapper for `herbst_bernstein_pos_and_tail` when `0 < a` and `X` is not
`μ`-almost everywhere constant. -/
theorem herbst_bernstein_pos_and_tail_of_entropy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {a b : ℝ} (ha : 0 < a) (hnc : ¬ ∃ c : ℝ, X =ᵐ[μ] Function.const Ω c)
    (hent : ∀ l : ℝ, 0 ≤ l →
      μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤
        l ^ 2 * (a * (∫ ω, X ω * Real.exp (l * X ω) ∂μ) + b * ∫ ω, Real.exp (l * X ω) ∂μ)) :
    0 < a * (∫ ω, X ω ∂μ) + b ∧
      ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ≤
          Real.exp (-min (t / (4 * a)) (t ^ 2 / (8 * (a * (∫ ω', X ω' ∂μ) + b)))) := by
  refine herbst_bernstein_pos_and_tail hX hint ha hnc fun s hs ↦ ?_
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [mgf]
  · rw [← entropy_exp_mul_eq_deriv_mgf hint hs_pos.le,
      deriv_mgf (mem_interior_integrableExpSet_of_pos hint hs_pos), mgf]
    exact hent s hs_pos.le

end HerbstBernstein

/-! ### 5. Localized Herbst–Bernstein variant -/

section HerbstBernstein2

private lemma herbst_bernstein2_cgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {ε b : ℝ}
    (hF : ∀ l ∈ Icc 0 ε,
      l * deriv (mgf X μ) l - mgf X μ l * Real.log (mgf X μ l) ≤
        b * l ^ 2 * mgf X μ l)
    {l : ℝ} (hl : l ∈ Icc 0 ε) :
    Real.log (∫ ω, Real.exp (l * (X ω - ∫ ω', X ω' ∂μ)) ∂μ) ≤ b * l ^ 2 := by
  rcases hl.1.eq_or_lt with rfl | hl_pos
  · simp
  · have hode := log_mgf_div_sub_le_of_ode hX hint hl_pos
      (ψ := fun s ↦ b * s)
      (ψ' := fun _ ↦ b)
      (ψ₀ := 0)
      (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul b)
      (by
        have hc : ContinuousAt (fun s : ℝ ↦ b * s) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
      (fun s hs ↦ by linarith [hF s ⟨hs.1.le, hs.2.trans hl.2⟩])
    rw [log_integral_exp_sub_mean hint hl_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hode hl_pos.le
    rw [sub_zero, mul_sub, mul_div_cancel₀ _ hl_pos.ne'] at hmul
    nlinarith

/-- **Localized Herbst–Bernstein concentration inequality**: if `0 < ε`, `0 < b`, and
`l * deriv (mgf X μ) l - mgf X μ l * log (mgf X μ l) ≤ b * l ^ 2 * mgf X μ l` for all
`l ∈ [0, ε]`, then for every `t ≥ 0`,
`μ.real {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ≤ Real.exp (-min (ε * t / 2) (t ^ 2 / (4 * b)))`. -/
theorem herbst_bernstein2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hF : ∀ l ∈ Icc 0 ε,
      l * deriv (mgf X μ) l - mgf X μ l * Real.log (mgf X μ l) ≤
        b * l ^ 2 * mgf X μ l)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ≤
      Real.exp (-min (ε * t / 2) (t ^ 2 / (4 * b))) := by
  rcases le_or_gt t (2 * b * ε) with ht_le | ht_gt
  · let l : ℝ := t / (2 * b)
    have hl0 : 0 ≤ l := by positivity
    have hlu : l ≤ ε := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hch := measureReal_ge_add_le_exp_of_cgf_le hint hl0
      (herbst_bernstein2_cgf_le hX hint hF ⟨hl0, hlu⟩) t
    have hmin : min (ε * t / 2) (t ^ 2 / (4 * b)) = t ^ 2 / (4 * b) := by
      refine min_eq_right ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine hch.trans_eq ?_
    rw [hmin]
    congr 1
    dsimp only [l]
    field_simp [hb.ne']
    ring
  · have hch := measureReal_ge_add_le_exp_of_cgf_le hint hε.le
      (herbst_bernstein2_cgf_le hX hint hF ⟨hε.le, le_rfl⟩) t
    have hmin : min (ε * t / 2) (t ^ 2 / (4 * b)) = ε * t / 2 := by
      refine min_eq_left ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht_gt
      nlinarith
    refine hch.trans ?_
    rw [hmin]
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- Functional-entropy wrapper for `herbst_bernstein2` when `0 < ε` and `0 < b`. -/
theorem herbst_bernstein2_of_entropy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hent : ∀ l ∈ Icc 0 ε,
      μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤
        b * l ^ 2 * ∫ ω, Real.exp (l * X ω) ∂μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ≤
      Real.exp (-min (ε * t / 2) (t ^ 2 / (4 * b))) :=
  herbst_bernstein2 hX hint hε hb
    (fun s hs ↦ by rw [← entropy_exp_mul_eq_deriv_mgf hint hs.1, mgf]; exact hent s hs) ht

/-- Extended localized Herbst–Bernstein concentration inequality for `0 < ε` and `0 ≤ b` under the
functional-entropy bound `μ.entropy (exp (l * X)) ≤ b * l ^ 2 * ∫ exp (l * X) ∂μ` on `[0, ε]`:
when `b = 0`, zero-entropy rigidity forces `X =ᵐ[μ] ∫ X ∂μ` (so `{ω | ∫ X ∂μ + t ≤ X ω}` has
measure `0` for `t > 0` and at most `1` at `t = 0`), while `0 < b` delegates to
`herbst_bernstein2_of_entropy`. -/
theorem herbst_bernstein2_of_entropy_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b)
    (hent : ∀ l ∈ Icc 0 ε,
      μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤
        b * l ^ 2 * ∫ ω, Real.exp (l * X ω) ∂μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ≤
      Real.exp (-min (ε * t / 2) (t ^ 2 / (4 * b))) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hae : X =ᵐ[μ] fun _ ↦ ∫ ω', X ω' ∂μ :=
      ae_eq_integral_of_entropy_exp_nonpos hint hε (by simpa using hent ε ⟨hε.le, le_rfl⟩)
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · have hsub : {ω : Ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ⊆
          {ω : Ω | ¬ X ω = (fun _ ↦ ∫ ω', X ω' ∂μ) ω} := by
        intro ω hω heq
        simp only [Set.mem_ofPred_eq] at hω heq
        linarith
      have hnull : μ {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} = 0 :=
        measure_mono_null hsub (ae_iff.mp hae)
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · exact herbst_bernstein2_of_entropy hX hint hε hb_pos hent ht

end HerbstBernstein2

/-! ### 6. Non-constant probability-space witness -/

section Witness

/-- Existence of a probability measure `μ` on `Bool` and a non-constant Bernoulli observable
`X : Bool → ℝ` satisfying all hypotheses of `herbst_bernstein_pos_and_tail_of_entropy` (with
`a = 1`, `b = 0`), witnessing joint satisfiability of the self-bounding Herbst–Bernstein
assumptions on a genuine probability space. -/
theorem exists_herbst_bernstein_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Bool → ℝ),
      Integrable X μ ∧
        (∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ) ∧
        (¬ ∃ c : ℝ, X =ᵐ[μ] Function.const Bool c) ∧
        (∀ l : ℝ, 0 ≤ l →
          μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤
            l ^ 2 * (1 * (∫ ω, X ω * Real.exp (l * X ω) ∂μ) + 0 * ∫ ω, Real.exp (l * X ω) ∂μ)) ∧
        (0 < 1 * (∫ ω, X ω ∂μ) + 0 ∧
          ∀ t : ℝ, 0 ≤ t →
            μ.real {ω | ∫ ω', X ω' ∂μ + t ≤ X ω} ≤
              Real.exp (-min (t / 4) (t ^ 2 / (8 * (1 * (∫ ω', X ω' ∂μ) + 0))))) := by
  let μ : Measure Bool := Measure.fairCoinBool
  let X : Bool → ℝ := fun ω ↦ if ω then 1 else 0
  have hX : Integrable X μ := Integrable.of_finite
  have hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * X ω)) μ :=
    fun _ _ ↦ Integrable.of_finite
  have hnc : ¬ ∃ c : ℝ, X =ᵐ[μ] Function.const Bool c := by
    rintro ⟨c, hc⟩
    have h0 := ae_iff.mp hc
    have htrue : X true = c := by
      by_contra hne
      have hpos : (0 : ENNReal) < μ {ω | ¬ X ω = Function.const Bool c ω} := by
        refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hne))
        simp [μ, Measure.fairCoinBool_apply]
      exact hpos.ne' h0
    have hfalse : X false = c := by
      by_contra hne
      have hpos : (0 : ENNReal) < μ {ω | ¬ X ω = Function.const Bool c ω} := by
        refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hne))
        simp [μ, Measure.fairCoinBool_apply]
      exact hpos.ne' h0
    have ht1 : (1 : ℝ) = c := by simpa [X] using htrue
    have hf0 : (0 : ℝ) = c := by simpa [X] using hfalse
    linarith
  have hent : ∀ l : ℝ, 0 ≤ l →
      μ.entropy (fun ω ↦ Real.exp (l * X ω)) ≤
        l ^ 2 * (1 * (∫ ω, X ω * Real.exp (l * X ω) ∂μ) + 0 * ∫ ω, Real.exp (l * X ω) ∂μ) := by
    intro l hl
    let g : Bool → ℝ := fun ω ↦ Real.exp (l * X ω)
    have hdef := Measure.entropy_le_integral_entropyDefect
      (μ := μ) (g := g) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      Integrable.of_finite Integrable.of_finite zero_lt_one
    have hint_def : ∫ ω, entropyDefect 1 (g ω) ∂μ = (l * Real.exp l - Real.exp l + 1) / 2 := by
      have hg_int : Integrable (fun ω ↦ entropyDefect 1 (g ω)) μ := Integrable.of_finite
      rw [integral_fintype hg_int]
      simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, μ, Measure.fairCoinBool_apply, measureReal_def]
      norm_num [g, X, entropyDefect_apply]
      ring
    have hint_rhs : ∫ ω, X ω * Real.exp (l * X ω) ∂μ = Real.exp l / 2 := by
      have hr_int : Integrable (fun ω ↦ X ω * Real.exp (l * X ω)) μ := Integrable.of_finite
      rw [integral_fintype hr_int]
      simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, μ, Measure.fairCoinBool_apply, measureReal_def]
      norm_num [X]
      ring
    have hexp_alg : l * Real.exp l - Real.exp l + 1 ≤ l ^ 2 * Real.exp l := by
      have hq : 0 ≤ l ^ 2 - l + 1 := by nlinarith [sq_nonneg (l - 1 / 2)]
      have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp l) hq
      have hcube : 0 ≤ l ^ 3 := pow_nonneg hl 3
      nlinarith
    rw [hint_def] at hdef
    rw [hint_rhs]
    linarith
  have htail := herbst_bernstein_pos_and_tail_of_entropy hX hint zero_lt_one hnc hent
  exact ⟨μ, inferInstance, X, hX, hint, hnc, hent, htail.1, fun t ht ↦ by simpa using htail.2 t ht⟩

end Witness

end Papers.arxiv_2301_03096
