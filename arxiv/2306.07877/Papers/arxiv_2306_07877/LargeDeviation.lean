module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Goldwurm, Marco Vignati,
   "Large deviation properties for pattern statistics in primitive rational models",
   arXiv:2306.07877, https://arxiv.org/abs/2306.07877, DOI:
   https://doi.org/10.1016/j.tcs.2024.115055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Large Deviation Property and Binomial Rate Function

This module formalizes Section 2 of Massimiliano Goldwurm and Marco Vignati,
*Large deviation properties for pattern statistics in primitive rational models*
(`arXiv:2306.07877`):

1. **Large deviation property on an open interval** (`HasLargeDeviationProperty`):
   for a sequence of probability measures `μ : ℕ → Measure ℝ` whose means satisfy
   `∫ x, x ∂(μ n) ~ β n` (`β > 0`), we formalize the left- and right-tail logarithmic limits
   on `(x₀, x₁) ∋ β` together with positivity of the rate function `I x > 0` for `x ≠ β` and
   eventual positivity of the tail probabilities (guarding `Real.log` at `0`), and prove the
   exact equivalence with the exponential `exp (-I x * n + o(n))` form
   (`hasLargeDeviationProperty_iff_exp_form`).
2. **Binomial rate function** (`binomialRate`):
   `binomialRate p x = x * log (x / p) + (1 - x) * log ((1 - x) / (1 - p))`, together with
   its derivatives, strict convexity on `(0, 1)`, unique zero minimum at `x = p`, boundary
   limits `log (1 / (1 - p))` as `x → 0⁺` and `log (1 / p)` as `x → 1⁻`, and vertical tangent
   limits `±∞`.
3. **Binomial large deviation property** (`binomial_hasLargeDeviationProperty`):
   using Stirling's formula and exact monotonicity of the binomial point masses, we prove both
   the sharper `O(log n)` logarithmic tail bounds (`binomial_left_tail_log_isBigO`,
   `binomial_right_tail_log_isBigO`) and the full large deviation property on `(0, 1)`, plus a
   witness at `p = 1 / 2` and a finite counterexample (`not_binomial_floor_le_right_tail`)
   showing that the right-tail lower bound requires `⌈x n⌉` rather than `⌊x n⌋`.

## Main declarations

* `HasLargeDeviationProperty`, `hasLargeDeviationProperty_iff`,
  `hasLargeDeviationProperty_iff_exp_form`
* `binomialRate`, `binomialRate_def`, `binomialRate_self`, `hasDerivAt_binomialRate`,
  `hasDerivAt_deriv_binomialRate`, `strictConvexOn_binomialRate`, `binomialRate_pos`,
  `binomialRate_nonneg`, `tendsto_binomialRate_zero_right`, `tendsto_binomialRate_one_left`,
  `tendsto_deriv_binomialRate_zero_right`, `tendsto_deriv_binomialRate_one_left`
* `binomial_left_tail_log_isBigO`, `binomial_right_tail_log_isBigO`,
  `binomial_hasLargeDeviationProperty`, `binomial_half_hasLargeDeviationProperty`,
  `not_binomial_floor_le_right_tail`

## Source correspondence

Corresponds to Section 2 of `main.tex`:
* Definition 1 (lines 195–213): `HasLargeDeviationProperty`, `hasLargeDeviationProperty_iff`.
* Exponential equivalence (lines 215–221): `hasLargeDeviationProperty_iff_exp_form`.
* Proposition 1 (lines 246–296, equations `\label{primaeqbin}`):
  `binomial_left_tail_log_isBigO`, `binomial_right_tail_log_isBigO`,
  `binomial_hasLargeDeviationProperty`.
* Properties of `B(x)` (lines 298–304): `strictConvexOn_binomialRate`, `binomialRate_self`,
  `binomialRate_pos`, `tendsto_binomialRate_zero_right`, `tendsto_binomialRate_one_left`,
  `tendsto_deriv_binomialRate_zero_right`, `tendsto_deriv_binomialRate_one_left`.

## Formalization Notes

In the proof of Proposition 1 (lines 287–288 of `arXiv:2306.07877`), the right-tail point mass
`N_n(x)` is written with `⌊x n⌋` instead of `⌈x n⌉`; when `x n ∉ ℤ`, `⌊x n⌋ < x n` and the
stated lower bound `N_n(x) ≤ Pr(X_{n,p} ≥ x n)` fails (witnessed by
`not_binomial_floor_le_right_tail` at `n = 2, p = 1/2, x = 3/4`). Replacing `⌊x n⌋` with `⌈x n⌉`
restores the proof; Proposition 1 itself holds as stated.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology

namespace Papers.arxiv_2306_07877

/-! ### 1. Large Deviation Property on an Open Interval -/

section LargeDeviationDef

/-- A sequence of real distributions `μ : ℕ → Measure ℝ` satisfies a *large deviation property*
on the open interval `(x₀, x₁)` around the linear mean slope `β > 0` with *rate function*
`I : ℝ → ℝ` if:
- `0 < β` and `β ∈ (x₀, x₁)`,
- the means satisfy `∫ x, x ∂(μ n) ~ β * n` as `n → ∞`,
- `I x > 0` for every `x ∈ (x₀, x₁)` with `x ≠ β`,
- for every `x ∈ (x₀, β]`, the left tail `(μ n).real (-∞, x n]` is eventually positive and
  `(n : ℝ)⁻¹ * log ((μ n).real (-∞, x n]) → -I x`,
- for every `x ∈ [β, x₁)`, the right tail `(μ n).real [x n, ∞)` is eventually positive and
  `(n : ℝ)⁻¹ * log ((μ n).real [x n, ∞)) → -I x`. -/
structure HasLargeDeviationProperty (μ : ℕ → Measure ℝ) (β x₀ x₁ : ℝ) (rate : ℝ → ℝ) : Prop where
  /-- The asymptotic linear growth constant `β` of the mean is strictly positive. -/
  beta_pos : 0 < β
  /-- The mean growth rate `β` lies in the open interval `(x₀, x₁)`. -/
  beta_mem : β ∈ Ioo x₀ x₁
  /-- The expectations grow asymptotically like `β * n`. -/
  mean_isEquivalent : (fun n : ℕ ↦ ∫ x, x ∂(μ n)) ~[atTop] fun n : ℕ ↦ β * (n : ℝ)
  /-- The rate function is strictly positive away from `β`. -/
  rate_pos : ∀ x ∈ Ioo x₀ x₁, x ≠ β → 0 < rate x
  /-- Eventual positivity of left-tail probabilities (guarding `Real.log` at `0`). -/
  left_tail_pos : ∀ x ∈ Ioc x₀ β, ∀ᶠ n : ℕ in atTop, 0 < (μ n).real (Iic (x * (n : ℝ)))
  /-- Left-tail large deviation limit. -/
  left_tail : ∀ x ∈ Ioc x₀ β,
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log ((μ n).real (Iic (x * (n : ℝ)))))
      atTop (𝓝 (-rate x))
  /-- Eventual positivity of right-tail probabilities (guarding `Real.log` at `0`). -/
  right_tail_pos : ∀ x ∈ Ico β x₁, ∀ᶠ n : ℕ in atTop, 0 < (μ n).real (Ici (x * (n : ℝ)))
  /-- Right-tail large deviation limit. -/
  right_tail : ∀ x ∈ Ico β x₁,
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log ((μ n).real (Ici (x * (n : ℝ)))))
      atTop (𝓝 (-rate x))

/-- Uncurried characterization of `HasLargeDeviationProperty`. -/
theorem hasLargeDeviationProperty_iff {μ : ℕ → Measure ℝ} {β x₀ x₁ : ℝ} {rate : ℝ → ℝ} :
    HasLargeDeviationProperty μ β x₀ x₁ rate ↔
      0 < β ∧ β ∈ Ioo x₀ x₁ ∧
      ((fun n : ℕ ↦ ∫ x, x ∂(μ n)) ~[atTop] fun n : ℕ ↦ β * (n : ℝ)) ∧
      (∀ x ∈ Ioo x₀ x₁, x ≠ β → 0 < rate x) ∧
      (∀ x ∈ Ioc x₀ β, (∀ᶠ n : ℕ in atTop, 0 < (μ n).real (Iic (x * (n : ℝ)))) ∧
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log ((μ n).real (Iic (x * (n : ℝ)))))
          atTop (𝓝 (-rate x))) ∧
      (∀ x ∈ Ico β x₁, (∀ᶠ n : ℕ in atTop, 0 < (μ n).real (Ici (x * (n : ℝ)))) ∧
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log ((μ n).real (Ici (x * (n : ℝ)))))
          atTop (𝓝 (-rate x))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, fun x hx ↦ ⟨h.5 x hx, h.6 x hx⟩,
      fun x hx ↦ ⟨h.7 x hx, h.8 x hx⟩⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, fun x hx ↦ (h5 x hx).1,
      fun x hx ↦ (h5 x hx).2, fun x hx ↦ (h6 x hx).1, fun x hx ↦ (h6 x hx).2⟩⟩

private lemma tendsto_inv_mul_log_iff_exists_exp_isLittleO {a : ℕ → ℝ} {r : ℝ} :
    ((∀ᶠ n : ℕ in atTop, 0 < a n) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log (a n)) atTop (𝓝 (-r))) ↔
    ∃ e : ℕ → ℝ, e =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop, a n = Real.exp (-r * (n : ℝ) + e n) := by
  constructor
  · rintro ⟨hpos, hlim⟩
    refine ⟨fun n ↦ Real.log (a n) + r * (n : ℝ), ?_, ?_⟩
    · rw [isLittleO_iff_tendsto']
      · have hsub : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log (a n) - (-r)) atTop (𝓝 0) :=
          tendsto_sub_nhds_zero_iff.mpr hlim
        refine hsub.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hnr]
        ring
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn h0
        exact absurd h0 (Nat.cast_ne_zero.mpr hn.ne')
    · filter_upwards [hpos] with n hn
      have : -r * (n : ℝ) + (Real.log (a n) + r * (n : ℝ)) = Real.log (a n) := by ring
      rw [this, Real.exp_log hn]
  · rintro ⟨e, he, hexp⟩
    refine ⟨hexp.mono fun n hn ↦ hn ▸ Real.exp_pos _, ?_⟩
    have hdiv : Tendsto (fun n : ℕ ↦ e n / (n : ℝ)) atTop (𝓝 0) := by
      simpa using he.tendsto_div_nhds_zero
    have hlim : Tendsto (fun n : ℕ ↦ -r + e n / (n : ℝ)) atTop (𝓝 (-r)) := by
      simpa using tendsto_const_nhds.add hdiv
    refine hlim.congr' ?_
    filter_upwards [hexp, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    rw [hn, Real.log_exp]
    field_simp [hnr]

/-- **Exponential characterization of the large deviation property**: the logarithmic limit
formulation is equivalent to `Pr(X_n ≤ x n) = exp (-I(x) n + o(n))` for `x ∈ (x₀, β]` and
`Pr(X_n ≥ x n) = exp (-I(x) n + o(n))` for `x ∈ [β, x₁)`. -/
theorem hasLargeDeviationProperty_iff_exp_form {μ : ℕ → Measure ℝ} {β x₀ x₁ : ℝ} {rate : ℝ → ℝ} :
    HasLargeDeviationProperty μ β x₀ x₁ rate ↔
      0 < β ∧ β ∈ Ioo x₀ x₁ ∧
      ((fun n : ℕ ↦ ∫ x, x ∂(μ n)) ~[atTop] fun n : ℕ ↦ β * (n : ℝ)) ∧
      (∀ x ∈ Ioo x₀ x₁, x ≠ β → 0 < rate x) ∧
      (∀ x ∈ Ioc x₀ β, ∃ e : ℕ → ℝ, e =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
        ∀ᶠ n : ℕ in atTop,
          (μ n).real (Iic (x * (n : ℝ))) = Real.exp (-rate x * (n : ℝ) + e n)) ∧
      (∀ x ∈ Ico β x₁, ∃ e : ℕ → ℝ, e =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
        ∀ᶠ n : ℕ in atTop,
          (μ n).real (Ici (x * (n : ℝ))) = Real.exp (-rate x * (n : ℝ) + e n)) := by
  rw [hasLargeDeviationProperty_iff]
  simp only [tendsto_inv_mul_log_iff_exists_exp_isLittleO]

end LargeDeviationDef

/-! ### 2. Binomial Rate Function and Its Analytical Properties -/

section BinomialRate

/-- The Bernoulli/binomial large deviation rate function (relative entropy)
`B(x) = x log (x / p) + (1 - x) log ((1 - x) / (1 - p))`. -/
noncomputable def binomialRate (p x : ℝ) : ℝ :=
  x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))

/-- Definitional unfolding of `ProbabilityTheory.binomialRate`. -/
theorem binomialRate_def (p x : ℝ) :
    binomialRate p x = x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) :=
  rfl

/-- The binomial rate function vanishes at `x = p`. -/
@[simp]
theorem binomialRate_self {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : binomialRate p p = 0 := by
  rw [binomialRate_def, div_self hp.1.ne', div_self (sub_pos.mpr hp.2).ne', Real.log_one]
  ring

private lemma hasDerivAt_log_div_const {x p : ℝ} (hx0 : x ≠ 0) (hp0 : p ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log (y / p)) x⁻¹ x := by
  have hd : HasDerivAt (fun y : ℝ ↦ Real.log (y / p)) ((1 / p) / (x / p)) x :=
    ((hasDerivAt_id x).div_const p).log (div_ne_zero hx0 hp0)
  refine hd.congr_deriv ?_
  field_simp [hx0, hp0]

private lemma hasDerivAt_log_one_sub_div_const {x p : ℝ} (hx1 : 1 - x ≠ 0) (hp1 : 1 - p ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log ((1 - y) / (1 - p))) (-(1 - x)⁻¹) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hd : HasDerivAt (fun y : ℝ ↦ Real.log ((1 - y) / (1 - p)))
      ((-1 / (1 - p)) / ((1 - x) / (1 - p))) x :=
    (hsub.div_const (1 - p)).log (div_ne_zero hx1 hp1)
  refine hd.congr_deriv ?_
  field_simp [hx1, hp1]

/-- First derivative of `binomialRate p` on `(0, 1)`. -/
theorem hasDerivAt_binomialRate {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (binomialRate p) (Real.log (x / p) - Real.log ((1 - x) / (1 - p))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hp0 : p ≠ 0 := hp.1.ne'
  have hp1 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.log (y / p)) (Real.log (x / p) + 1) x := by
    have hmul := (hasDerivAt_id x).fun_mul (hasDerivAt_log_div_const hx0 hp0)
    refine hmul.congr_deriv ?_
    simp [mul_inv_cancel₀ hx0, add_comm]
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log ((1 - y) / (1 - p)))
      (-Real.log ((1 - x) / (1 - p)) - 1) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hmul := hsub.fun_mul (hasDerivAt_log_one_sub_div_const hx1 hp1)
    refine hmul.congr_deriv ?_
    rw [mul_neg, mul_inv_cancel₀ hx1]
    ring
  have hsum : HasDerivAt (binomialRate p)
      ((Real.log (x / p) + 1) + (-Real.log ((1 - x) / (1 - p)) - 1)) x :=
    h1.fun_add h2
  refine hsum.congr_deriv ?_
  ring

/-- Formula for `deriv (binomialRate p) x` on `(0, 1)`. -/
theorem deriv_binomialRate {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (binomialRate p) x = Real.log (x / p) - Real.log ((1 - x) / (1 - p)) :=
  (hasDerivAt_binomialRate hp hx).deriv

/-- Second derivative of `binomialRate p` on `(0, 1)`. -/
theorem hasDerivAt_deriv_binomialRate {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (binomialRate p)) (1 / (x * (1 - x))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hp0 : p ≠ 0 := hp.1.ne'
  have hp1 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hev : deriv (binomialRate p) =ᶠ[𝓝 x]
      fun y ↦ Real.log (y / p) - Real.log ((1 - y) / (1 - p)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using deriv_binomialRate hp hy
  have hsub := ((hasDerivAt_log_div_const hx0 hp0).fun_sub
    (hasDerivAt_log_one_sub_div_const hx1 hp1)).congr_of_eventuallyEq hev
  refine hsub.congr_deriv ?_
  field_simp [hx0, hx1]
  ring

/-- `binomialRate p` is strictly convex on `(0, 1)`. -/
theorem strictConvexOn_binomialRate {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ (Ioo (0 : ℝ) 1) (binomialRate p) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 1) ?_ ?_
  · exact fun x hx ↦ (hasDerivAt_binomialRate hp hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [Function.iterate_succ_apply', Function.iterate_one,
      (hasDerivAt_deriv_binomialRate hp hx).deriv]
    exact one_div_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))

/-- `binomialRate p` is strictly decreasing on `(0, p]`. -/
theorem strictAntiOn_binomialRate_left {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (binomialRate p) (Ioc (0 : ℝ) p) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 p) ?_ ?_
  · exact fun x hx ↦
      (hasDerivAt_binomialRate hp ⟨hx.1, hx.2.trans_lt hp.2⟩).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hp.2⟩
    rw [deriv_binomialRate hp hx_oo, sub_neg]
    refine Real.log_lt_log (div_pos hx.1 hp.1) ?_
    rw [div_lt_div_iff₀ hp.1 (sub_pos.mpr hp.2)]
    nlinarith [hx.2]

/-- `binomialRate p` is strictly increasing on `[p, 1)`. -/
theorem strictMonoOn_binomialRate_right {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (binomialRate p) (Ico p 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico p 1) ?_ ?_
  · exact fun x hx ↦
      (hasDerivAt_binomialRate hp ⟨hp.1.trans_le hx.1, hx.2⟩).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans hx.1, hx.2⟩
    rw [deriv_binomialRate hp hx_oo, sub_pos]
    refine Real.log_lt_log (div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hp.2)) ?_
    rw [div_lt_div_iff₀ (sub_pos.mpr hp.2) hp.1]
    nlinarith [hx.1]

/-- For `x ∈ (0, 1)` with `x ≠ p`, `binomialRate p x > 0`. -/
theorem binomialRate_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ p) : 0 < binomialRate p x := by
  rcases lt_or_gt_of_ne hxp with hlt | hgt
  · rw [← binomialRate_self hp]
    exact strictAntiOn_binomialRate_left hp ⟨hx.1, hlt.le⟩ ⟨hp.1, le_rfl⟩ hlt
  · rw [← binomialRate_self hp]
    exact strictMonoOn_binomialRate_right hp ⟨le_rfl, hp.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-- For `x ∈ (0, 1)`, `0 ≤ binomialRate p x`. -/
theorem binomialRate_nonneg {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ binomialRate p x := by
  by_cases hxp : x = p
  · rw [hxp, binomialRate_self hp]
  · exact (binomialRate_pos hp hx hxp).le

private lemma tendsto_mul_log_zero_right :
    Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  -- Direct composition via `y = x⁻¹ → +∞`: `x * log x = -log(x⁻¹) / x⁻¹ → 0`.
  have hlog : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    simpa [Real.rpow_one] using this
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hneg := (hlog.comp hinv).neg
  rw [neg_zero] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply, Real.log_inv]
  field_simp [ne_of_gt hx]

/-- Boundary limit `B(0⁺) = log (1 / (1 - p))`. -/
theorem tendsto_binomialRate_zero_right {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (binomialRate p) (𝓝[>] 0) (𝓝 (Real.log (1 / (1 - p)))) := by
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.log (x / p)) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ x * Real.log x - x * Real.log p) (𝓝[>] 0)
        (𝓝 (0 - 0 * Real.log p)) :=
      tendsto_mul_log_zero_right.sub
        (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.tendsto 0).mul_const _))
    rw [zero_mul, sub_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.log_div (ne_of_gt hx) hp.1.ne', mul_sub]
  have h2 : Tendsto (fun x : ℝ ↦ (1 - x) * Real.log ((1 - x) / (1 - p))) (𝓝[>] 0)
      (𝓝 ((1 - 0) * Real.log ((1 - 0) / (1 - p)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 - x) * Real.log ((1 - x) / (1 - p))) 0 := by
      refine (continuousAt_const.sub continuousAt_id).mul ?_
      refine (Real.continuousAt_log ?_).comp ((continuousAt_const.sub continuousAt_id).div_const _)
      simp [(sub_pos.mpr hp.2).ne']
    exact hcont.tendsto
  have hsum : Tendsto (binomialRate p) (𝓝[>] 0)
      (𝓝 (0 + (1 - 0) * Real.log ((1 - 0) / (1 - p)))) := h1.add h2
  simpa using hsum

/-- Boundary limit `B(1⁻) = log (1 / p)`. -/
theorem tendsto_binomialRate_one_left {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (binomialRate p) (𝓝[<] 1) (𝓝 (Real.log (1 / p))) := by
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.log (x / p)) (𝓝[<] 1)
      (𝓝 (1 * Real.log (1 / p))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hcont : ContinuousAt (fun x : ℝ ↦ x * Real.log (x / p)) 1 := by
      refine continuousAt_id.mul ?_
      refine (Real.continuousAt_log ?_).comp (continuousAt_id.div_const _)
      simp [hp.1.ne']
    exact hcont.tendsto
  have h2 : Tendsto (fun x : ℝ ↦ (1 - x) * Real.log ((1 - x) / (1 - p))) (𝓝[<] 1) (𝓝 0) := by
    have hmap : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 1) (𝓝 (1 - 1)) :=
          continuousAt_const.sub continuousAt_id
        rw [sub_self] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr hx
    have h0 : Tendsto (fun y : ℝ ↦ y * Real.log (y / (1 - p))) (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun y : ℝ ↦ y * Real.log y - y * Real.log (1 - p)) (𝓝[>] 0)
          (𝓝 (0 - 0 * Real.log (1 - p))) :=
        tendsto_mul_log_zero_right.sub
          (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.tendsto 0).mul_const _))
      rw [zero_mul, sub_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Real.log_div (ne_of_gt hy) (sub_pos.mpr hp.2).ne', mul_sub]
    exact h0.comp hmap
  have hsum : Tendsto (binomialRate p) (𝓝[<] 1) (𝓝 (1 * Real.log (1 / p) + 0)) := h1.add h2
  simpa using hsum

/-- Vertical tangent limit `lim_{x → 0⁺} B'(x) = -∞`. -/
theorem tendsto_deriv_binomialRate_zero_right {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (deriv (binomialRate p)) (𝓝[>] 0) atBot := by
  have hev : deriv (binomialRate p) =ᶠ[𝓝[>] 0]
      fun x ↦ Real.log (x / p) - Real.log ((1 - x) / (1 - p)) := by
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with x hx using deriv_binomialRate hp hx
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (x / p)) (𝓝[>] 0) atBot := by
    have hdiv : Tendsto (fun x : ℝ ↦ x / p) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using tendsto_nhdsWithin_of_tendsto_nhds
          ((continuousAt_id (x := (0 : ℝ))).div_const p)
      · filter_upwards [self_mem_nhdsWithin] with x hx using div_pos hx hp.1
    exact Real.tendsto_log_nhdsGT_zero.comp hdiv
  have h2 : Tendsto (fun x : ℝ ↦ Real.log ((1 - x) / (1 - p))) (𝓝[>] 0)
      (𝓝 (Real.log ((1 - 0) / (1 - p)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    refine (Real.continuousAt_log ?_).comp ((continuousAt_const.sub continuousAt_id).div_const _)
    simp [(sub_pos.mpr hp.2).ne']
  simpa [sub_eq_add_neg] using Filter.Tendsto.atBot_add h1 h2.neg

/-- Vertical tangent limit `lim_{x → 1⁻} B'(x) = +∞`. -/
theorem tendsto_deriv_binomialRate_one_left {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (deriv (binomialRate p)) (𝓝[<] 1) atTop := by
  have hev : deriv (binomialRate p) =ᶠ[𝓝[<] 1]
      fun x ↦ Real.log (x / p) - Real.log ((1 - x) / (1 - p)) := by
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with x hx using deriv_binomialRate hp hx
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (x / p)) (𝓝[<] 1) (𝓝 (Real.log (1 / p))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    refine (Real.continuousAt_log ?_).comp (continuousAt_id.div_const p)
    simp [hp.1.ne']
  have h2 : Tendsto (fun x : ℝ ↦ Real.log ((1 - x) / (1 - p))) (𝓝[<] 1) atBot := by
    have hdiv : Tendsto (fun x : ℝ ↦ (1 - x) / (1 - p)) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Tendsto (fun x : ℝ ↦ (1 - x) / (1 - p)) (𝓝 1) (𝓝 ((1 - 1) / (1 - p))) :=
          ((continuousAt_const.sub continuousAt_id).div_const (1 - p))
        rw [sub_self, zero_div] at hcont
        exact tendsto_nhdsWithin_of_tendsto_nhds hcont
      · filter_upwards [self_mem_nhdsWithin] with x hx using
          div_pos (sub_pos.mpr hx) (sub_pos.mpr hp.2)
    exact Real.tendsto_log_nhdsGT_zero.comp hdiv
  have hneg : Tendsto (fun x : ℝ ↦ -Real.log ((1 - x) / (1 - p))) (𝓝[<] 1) atTop :=
    tendsto_neg_atBot_atTop.comp h2
  simpa [sub_eq_add_neg] using Filter.Tendsto.add_atTop h1 hneg

end BinomialRate

/-! ### 3. Proposition 1: Binomial Large Deviation Property -/

section BinomialLDP

/-- Ratio comparison for adjacent binomial point masses:
`P(X_{n,p} = k) ≤ P(X_{n,p} = k + 1)` whenever `k + 1 ≤ (n + 1) * p`. -/
private lemma binomial_real_singleton_le_succ {n k : ℕ} {p : unitInterval} (hk : k < n)
    (hle : (k + 1 : ℝ) ≤ ((n : ℝ) + 1) * (p : ℝ)) :
    (ProbabilityTheory.binomial n p).real {k} ≤ (ProbabilityTheory.binomial n p).real {k + 1} := by
  rw [ProbabilityTheory.binomial_real_singleton, ProbabilityTheory.binomial_real_singleton]
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hch : (k + 1 : ℝ) * (n.choose (k + 1) : ℝ) = (n - k : ℝ) * (n.choose k : ℝ) := by
    have hnat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
      have h1 := Nat.choose_succ_right_eq n k
      omega
    have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hk.le] at hcast
    linarith
  have hp_nn : 0 ≤ (p : ℝ) := p.2.1
  have hq_nn : 0 ≤ (1 - (p : ℝ)) := sub_nonneg.mpr p.2.2
  rw [hsub, pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ)]
  have hpos_k1 : (0 : ℝ) < k + 1 := by positivity
  have hfactor : (k + 1 : ℝ) * (1 - (p : ℝ)) ≤ (n - k : ℝ) * (p : ℝ) := by nlinarith
  have hineq : (k + 1 : ℝ) * ((n.choose k : ℝ) * (p : ℝ) ^ k *
      ((1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ)))) ≤
      (k + 1 : ℝ) * ((n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) *
      (1 - (p : ℝ)) ^ (n - (k + 1))) := by
    calc (k + 1 : ℝ) * ((n.choose k : ℝ) * (p : ℝ) ^ k *
            ((1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ))))
        = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            ((k + 1 : ℝ) * (1 - (p : ℝ))) := by ring
      _ ≤ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            ((n - k : ℝ) * (p : ℝ)) := by gcongr
      _ = (p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            ((n - k : ℝ) * (n.choose k : ℝ)) := by ring
      _ = (p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            ((k + 1 : ℝ) * (n.choose (k + 1) : ℝ)) := by rw [← hch]
      _ = (k + 1 : ℝ) * ((n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) *
            (1 - (p : ℝ)) ^ (n - (k + 1))) := by ring
  exact le_of_mul_le_mul_left hineq hpos_k1

/-- Ratio comparison for adjacent binomial point masses on the right tail:
`P(X_{n,p} = k + 1) ≤ P(X_{n,p} = k)` whenever `((n : ℝ) + 1) * (p : ℝ) ≤ (k + 1 : ℝ)`. -/
private lemma binomial_real_singleton_succ_le {n k : ℕ} {p : unitInterval} (hk : k < n)
    (hge : ((n : ℝ) + 1) * (p : ℝ) ≤ (k + 1 : ℝ)) :
    (ProbabilityTheory.binomial n p).real {k + 1} ≤ (ProbabilityTheory.binomial n p).real {k} := by
  rw [ProbabilityTheory.binomial_real_singleton, ProbabilityTheory.binomial_real_singleton]
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hch : (k + 1 : ℝ) * (n.choose (k + 1) : ℝ) = (n - k : ℝ) * (n.choose k : ℝ) := by
    have hnat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
      have h1 := Nat.choose_succ_right_eq n k
      omega
    have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hk.le] at hcast
    linarith
  have hp_nn : 0 ≤ (p : ℝ) := p.2.1
  have hq_nn : 0 ≤ (1 - (p : ℝ)) := sub_nonneg.mpr p.2.2
  rw [hsub, pow_succ (1 - (p : ℝ)), pow_succ (p : ℝ)]
  have hpos_k1 : (0 : ℝ) < k + 1 := by positivity
  have hfactor : (n - k : ℝ) * (p : ℝ) ≤ (k + 1 : ℝ) * (1 - (p : ℝ)) := by nlinarith
  have hineq : (k + 1 : ℝ) * ((n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) *
      (1 - (p : ℝ)) ^ (n - (k + 1))) ≤
      (k + 1 : ℝ) * ((n.choose k : ℝ) * (p : ℝ) ^ k *
      ((1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ)))) := by
    calc (k + 1 : ℝ) * ((n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) *
            (1 - (p : ℝ)) ^ (n - (k + 1)))
        = (p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            ((k + 1 : ℝ) * (n.choose (k + 1) : ℝ)) := by ring
      _ = (p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            ((n - k : ℝ) * (n.choose k : ℝ)) := by rw [hch]
      _ = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            ((n - k : ℝ) * (p : ℝ)) := by ring
      _ ≤ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) *
            ((k + 1 : ℝ) * (1 - (p : ℝ))) := by gcongr
      _ = (k + 1 : ℝ) * ((n.choose k : ℝ) * (p : ℝ) ^ k *
            ((1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ)))) := by ring
  exact le_of_mul_le_mul_left hineq hpos_k1

private lemma binomial_real_singleton_mono_left {n : ℕ} {p : unitInterval} {i j : ℕ}
    (hij : i ≤ j) (hj : (j : ℝ) ≤ (n : ℝ) * (p : ℝ)) :
    (ProbabilityTheory.binomial n p).real {i} ≤ (ProbabilityTheory.binomial n p).real {j} := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hmsucc : (m : ℝ) + 1 ≤ (n : ℝ) * (p : ℝ) := by simpa [Nat.cast_succ] using hj
    have hmn : m < n := by
      have hp1 : (p : ℝ) ≤ 1 := p.2.2
      have hmn_r : (m : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast hmn_r
    have hm1 : (m + 1 : ℝ) ≤ ((n : ℝ) + 1) * (p : ℝ) := by
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      linarith
    exact (ih (by linarith)).trans (binomial_real_singleton_le_succ hmn hm1)

private lemma binomial_real_singleton_anti_right {n : ℕ} {p : unitInterval} {i j : ℕ}
    (hij : i ≤ j) (hi : (n : ℝ) * (p : ℝ) ≤ (i : ℝ)) (hj : j ≤ n) :
    (ProbabilityTheory.binomial n p).real {j} ≤ (ProbabilityTheory.binomial n p).real {i} := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hmn : m < n := Nat.lt_of_succ_le hj
    have hm1 : ((n : ℝ) + 1) * (p : ℝ) ≤ (m + 1 : ℝ) := by
      have hp1 : (p : ℝ) ≤ 1 := p.2.2
      have him : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact (binomial_real_singleton_succ_le hmn hm1).trans (ih (Nat.le_of_succ_le hj))

private lemma binomial_map_natCast_real_set (n : ℕ) (p : unitInterval) (S : Set ℝ)
    [DecidablePred (fun k : ℕ ↦ (k : ℝ) ∈ S)] (hS : MeasurableSet S) :
    ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real S =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ∈ S),
        (ProbabilityTheory.binomial n p).real {k} := by
  have h1 : ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real S =
      ∫ x : ℝ, S.indicator 1 x ∂((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)) :=
    (MeasureTheory.integral_indicator_one hS).symm
  rw [h1, MeasureTheory.integral_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.integral_binomial]
  simp only [Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, show Finset.Iic n = Finset.range (n + 1) by ext; simp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ProbabilityTheory.binomial_real_singleton]

private lemma binomial_map_natCast_real_Iic (n : ℕ) (p : unitInterval) (y : ℝ) :
    ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real (Iic y) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ y),
        (ProbabilityTheory.binomial n p).real {k} :=
  binomial_map_natCast_real_set n p (Iic y) measurableSet_Iic

private lemma binomial_map_natCast_real_Ici (n : ℕ) (p : unitInterval) (y : ℝ) :
    ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real (Ici y) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ y ≤ (k : ℝ)),
        (ProbabilityTheory.binomial n p).real {k} :=
  binomial_map_natCast_real_set n p (Ici y) measurableSet_Ici

/-- Stirling logarithmic approximation: `log (n!) = n * log n - n + O(log n)`. -/
private lemma log_factorial_sub_isBigO_log :
    (fun n : ℕ ↦ Real.log (Nat.factorial n : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hst : Tendsto Stirling.stirlingSeq atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlog_st : Tendsto (fun n ↦ Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hst
  have hbdd : (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n) + Real.log (Real.sqrt 2)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
    (hlog_st.add tendsto_const_nhds).isBigO_one ℝ
  have h1_O : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hge : Real.exp 1 ≤ (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      simpa using Real.log_le_log (Real.exp_pos 1) hge
    simp only [norm_one, one_mul, Real.norm_of_nonneg (zero_le_one.trans hlog1)]
    exact hlog1
  have hhalf : (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    isBigO_const_mul_self _ _ _
  have hsum : (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (n : ℝ) +
      (Real.log (Stirling.stirlingSeq n) + Real.log (Real.sqrt 2))) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    hhalf.add (hbdd.trans h1_O)
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hst_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  have hfac_eq : (Nat.factorial n : ℝ) =
      Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    change (Nat.factorial n : ℝ) =
      ((Nat.factorial n : ℝ) / (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)) *
        Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n
    field_simp [hden]
  rw [hfac_eq, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hst_pos.ne' (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.log_mul (Real.sqrt_pos.mpr two_pos).ne' (Real.sqrt_pos.mpr hn_pos).ne',
    Real.log_sqrt hn_pos.le, Real.log_pow, Real.log_div hn_pos.ne' (Real.exp_pos 1).ne',
    Real.log_exp]
  ring

private lemma abs_mul_log_div_le {a b n : ℝ} (ha : 0 < a) (hb : 0 < b) (hn1 : 1 ≤ n)
    (hba : |b - a| ≤ 1) :
    |b * Real.log (b / a)| ≤ 2 / (a / n) + 2 := by
  have hle1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hge1 : 1 - a / b ≤ Real.log (b / a) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne', ← neg_sub, ← Real.log_div hb.ne' ha.ne'] at h1
    linarith
  have hupper : b * Real.log (b / a) ≤ b * (b / a - 1) := mul_le_mul_of_nonneg_left hle1 hb.le
  have hlower : b * (1 - a / b) ≤ b * Real.log (b / a) := mul_le_mul_of_nonneg_left hge1 hb.le
  have hlow_simp : b * (1 - a / b) = b - a := by field_simp [hb.ne']
  have hup_simp : b * (b / a - 1) = (b - a) + (b - a) ^ 2 / a := by field_simp [ha.ne']; ring
  have hsq_le : (b - a) ^ 2 / a ≤ 1 / a := by
    have hsq1 : (b - a) ^ 2 ≤ 1 := by
      have hab := abs_le.mp hba
      nlinarith
    exact div_le_div_of_nonneg_right hsq1 ha.le
  have h1_le : 1 / a ≤ 2 / (a / n) := by
    rw [div_div_eq_mul_div, div_le_div_iff₀ ha ha]
    nlinarith
  have hab := abs_le.mp hba
  have hpos_rhs : 0 ≤ 2 / (a / n) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- Helper: `log (Pr(X_{n,p} = k n)) + binomialRate p x * n = O(log n)` along any sequence `k n`
satisfying `|k n - x n| ≤ 1`. -/
private lemma log_binomial_point_mass_isBigO {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {k : ℕ → ℕ}
    (hk_diff : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - x * (n : ℝ)| ≤ 1) :
    (fun n : ℕ ↦ Real.log ((ProbabilityTheory.binomial n p).real {k n}) +
      binomialRate (p : ℝ) x * (n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  obtain ⟨C, hC_ev⟩ := log_factorial_sub_isBigO_log.bound
  rw [eventually_atTop] at hC_ev
  obtain ⟨N₀, hN₀⟩ := hC_ev
  set C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hst_bound : ∀ m : ℕ, max N₀ 2 ≤ m →
      |Real.log (Nat.factorial m : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ))| ≤
        C₀ * Real.log (m : ℝ) := fun m hm ↦ by
    have hm1 := hN₀ m ((le_max_left _ _).trans hm)
    have hm2 : 2 ≤ m := (le_max_right N₀ 2).trans hm
    have hlog_pos : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog_pos] at hm1
    exact hm1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos)
  have hlarge : ∀ᶠ n : ℕ in atTop,
      max N₀ 2 ≤ n ∧ max N₀ 2 ≤ k n ∧ max N₀ 2 ≤ n - k n ∧ k n ≤ n ∧
      |(k n : ℝ) - x * (n : ℝ)| ≤ 1 ∧ 1 ≤ Real.log (n : ℝ) := by
    have hN1 : ∀ᶠ n : ℕ in atTop, max N₀ 2 ≤ n := eventually_ge_atTop _
    have hN2 : ∀ᶠ n : ℕ in atTop, ((max N₀ 2 : ℕ) : ℝ) + 1 ≤ x * (n : ℝ) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hx0).eventually_ge_atTop _
    have hN3 : ∀ᶠ n : ℕ in atTop, ((max N₀ 2 : ℕ) : ℝ) + 1 ≤ (1 - x) * (n : ℝ) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hx1)).eventually_ge_atTop _
    have hN6 : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
    filter_upwards [hk_diff, hN1, hN2, hN3, hN6] with n hd hn1 hn2 hn3 hn6
    have hd1 := abs_le.mp hd
    have hkn_ge : ((max N₀ 2 : ℕ) : ℝ) ≤ (k n : ℝ) := by linarith
    have hkn_le_n : (k n : ℝ) ≤ (n : ℝ) := by
      have h2_le : (0 : ℝ) ≤ ((max N₀ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hkn_le : k n ≤ n := by exact_mod_cast hkn_le_n
    have hnk_ge : ((max N₀ 2 : ℕ) : ℝ) ≤ ((n - k n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn_le]; linarith
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      simpa using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    exact ⟨hn1, by exact_mod_cast hkn_ge, by exact_mod_cast hnk_ge, hkn_le, hd, hlog1⟩
  set K : ℝ := 3 * C₀ + 2 / x + 2 / (1 - x) +
    |Real.log (x / (p : ℝ))| + |Real.log ((1 - x) / (1 - (p : ℝ)))| + 4
  refine IsBigO.of_bound K ?_
  filter_upwards [hlarge] with n ⟨hn1, hk1, hnk1, hkn_le, hd, hlog1⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog_pos.le]
  have hn_ge2 : 2 ≤ n := (le_max_right N₀ 2).trans hn1
  have hk_ge2 : 2 ≤ k n := (le_max_right N₀ 2).trans hk1
  have hnk_ge2 : 2 ≤ n - k n := (le_max_right N₀ 2).trans hnk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast (by omega : 0 < k n)
  have hnk_pos : (0 : ℝ) < ((n - k n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k n)
  have hch_eq : (n.choose (k n) : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial (k n) : ℝ) * (Nat.factorial (n - k n) : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hkn_le
    have hcast : ((n.choose (k n) * Nat.factorial (k n) * Nat.factorial (n - k n) : ℕ) : ℝ) =
        (Nat.factorial n : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    have hden : (Nat.factorial (k n) : ℝ) * (Nat.factorial (n - k n) : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hden]
    linarith
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hpm : Real.log ((ProbabilityTheory.binomial n p).real {k n}) =
      Real.log (Nat.factorial n : ℝ) - Real.log (Nat.factorial (k n) : ℝ) -
        Real.log (Nat.factorial (n - k n) : ℝ) +
        (k n : ℝ) * Real.log (p : ℝ) + ((n - k n : ℕ) : ℝ) * Real.log (1 - (p : ℝ)) := by
    rw [ProbabilityTheory.binomial_real_singleton, hch_eq]
    have hch_pos : 0 < (Nat.factorial n : ℝ) /
        ((Nat.factorial (k n) : ℝ) * (Nat.factorial (n - k n) : ℝ)) := by positivity
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hch_pos.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  set sn := Real.log (Nat.factorial n : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))
  set sk := Real.log (Nat.factorial (k n) : ℝ) - ((k n : ℝ) * Real.log (k n : ℝ) - (k n : ℝ))
  set snk := Real.log (Nat.factorial (n - k n) : ℝ) -
    (((n - k n : ℕ) : ℝ) * Real.log ((n - k n : ℕ) : ℝ) - ((n - k n : ℕ) : ℝ))
  have hsn_le : |sn| ≤ C₀ * Real.log (n : ℝ) := hst_bound n hn1
  have hsk_le : |sk| ≤ C₀ * Real.log (n : ℝ) :=
    (hst_bound (k n) hk1).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hk_pos (by exact_mod_cast hkn_le)) hC₀_nn)
  have hsnk_le : |snk| ≤ C₀ * Real.log (n : ℝ) :=
    (hst_bound (n - k n) hnk1).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hnk_pos (by exact_mod_cast Nat.sub_le n (k n))) hC₀_nn)
  set δ : ℝ := (k n : ℝ) - x * (n : ℝ)
  set t1 : ℝ := (k n : ℝ) * Real.log ((k n : ℝ) / (x * (n : ℝ)))
  set t2 : ℝ := ((n - k n : ℕ) : ℝ) * Real.log (((n - k n : ℕ) : ℝ) / ((1 - x) * (n : ℝ)))
  set t3 : ℝ := δ * (Real.log (x / (p : ℝ)) - Real.log ((1 - x) / (1 - (p : ℝ))))
  have hmain_id : Real.log ((ProbabilityTheory.binomial n p).real {k n}) +
        binomialRate (p : ℝ) x * (n : ℝ) = (sn - sk - snk) - (t1 + t2) - t3 := by
    rw [hpm, binomialRate_def]
    have hlog1 : Real.log ((k n : ℝ) / (x * (n : ℝ))) =
        Real.log (k n : ℝ) - Real.log x - Real.log (n : ℝ) := by
      rw [Real.log_div hk_pos.ne' (by positivity), Real.log_mul hx0.ne' hn_pos.ne']
      ring
    have hlog2 : Real.log (((n - k n : ℕ) : ℝ) / ((1 - x) * (n : ℝ))) =
        Real.log ((n - k n : ℕ) : ℝ) - Real.log (1 - x) - Real.log (n : ℝ) := by
      rw [Real.log_div hnk_pos.ne' (by positivity), Real.log_mul (sub_pos.mpr hx1).ne' hn_pos.ne']
      ring
    have hlog3 : Real.log (x / (p : ℝ)) = Real.log x - Real.log (p : ℝ) :=
      Real.log_div hx0.ne' hp0.ne'
    have hlog4 : Real.log ((1 - x) / (1 - (p : ℝ))) = Real.log (1 - x) - Real.log (1 - (p : ℝ)) :=
      Real.log_div (sub_pos.mpr hx1).ne' hq_pos.ne'
    dsimp only [sn, sk, snk, t1, t2, t3, δ]
    rw [hlog1, hlog2, hlog3, hlog4, Nat.cast_sub hkn_le]
    ring
  have hb1 : |t1| ≤ 2 / x + 2 := by
    have h := abs_mul_log_div_le (mul_pos hx0 hn_pos) hk_pos hn1_r hd
    rwa [mul_div_cancel_right₀ x hn_pos.ne'] at h
  have hb2 : |t2| ≤ 2 / (1 - x) + 2 := by
    have hdiff2 : |((n - k n : ℕ) : ℝ) - (1 - x) * (n : ℝ)| ≤ 1 := by
      rw [Nat.cast_sub hkn_le, show (n : ℝ) - (k n : ℝ) - (1 - x) * (n : ℝ) = -δ by dsimp [δ]; ring,
        abs_neg]
      exact hd
    have h := abs_mul_log_div_le (mul_pos (sub_pos.mpr hx1) hn_pos) hnk_pos hn1_r hdiff2
    rwa [mul_div_cancel_right₀ (1 - x) hn_pos.ne'] at h
  have hb3 : |t3| ≤ |Real.log (x / (p : ℝ))| + |Real.log ((1 - x) / (1 - (p : ℝ)))| := by
    dsimp only [t3]; rw [abs_mul]
    calc |δ| * |Real.log (x / (p : ℝ)) - Real.log ((1 - x) / (1 - (p : ℝ)))|
        ≤ 1 * (|Real.log (x / (p : ℝ))| + |Real.log ((1 - x) / (1 - (p : ℝ)))|) :=
          mul_le_mul hd (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [hmain_id]
  have htri : |(sn - sk - snk) - (t1 + t2) - t3| ≤
      |sn| + |sk| + |snk| + |t1| + |t2| + |t3| := by
    have h1 := abs_sub ((sn - sk - snk) - (t1 + t2)) t3
    have h2 := abs_sub (sn - sk - snk) (t1 + t2)
    have h3 := abs_sub (sn - sk) snk
    have h4 := abs_sub sn sk
    have h5 := abs_add_le t1 t2
    linarith
  set M : ℝ := 2 / x + 2 / (1 - x) + |Real.log (x / (p : ℝ))| +
    |Real.log ((1 - x) / (1 - (p : ℝ)))| + 4
  have hM_nn : 0 ≤ M := by
    have : 0 < 1 - x := sub_pos.mpr hx1
    positivity
  have hM_mul : M ≤ M * Real.log (n : ℝ) := le_mul_of_one_le_right hM_nn hlog1
  calc |(sn - sk - snk) - (t1 + t2) - t3|
      ≤ |sn| + |sk| + |snk| + |t1| + |t2| + |t3| := htri
    _ ≤ 3 * C₀ * Real.log (n : ℝ) + M := by linarith
    _ ≤ 3 * C₀ * Real.log (n : ℝ) + M * Real.log (n : ℝ) := by linarith
    _ = K * Real.log (n : ℝ) := by dsimp only [K, M]; ring

private lemma log_add_one_isBigO_log :
    (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlog1_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hlog1_nn, Real.norm_of_nonneg hlog_nn]
  calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
    _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num

private lemma log_tail_sub_point_isBigO_log {a b : ℕ → ℝ}
    (hsand : ∀ᶠ n : ℕ in atTop, 0 < b n ∧ b n ≤ a n ∧ a n ≤ ((n : ℝ) + 1) * b n) :
    (fun n : ℕ ↦ Real.log (a n) - Real.log (b n)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine IsBigO.trans ?_ log_add_one_isBigO_log
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hsand, eventually_ge_atTop (1 : ℕ)] with n ⟨hpos, hlow, hup⟩ hn
  have ha_pos : 0 < a n := hpos.trans_le hlow
  have hge0 : 0 ≤ Real.log (a n) - Real.log (b n) := sub_nonneg.mpr (Real.log_le_log hpos hlow)
  have hle : Real.log (a n) - Real.log (b n) ≤ Real.log ((n : ℝ) + 1) := by
    have h1 := Real.log_le_log ha_pos hup
    rw [Real.log_mul (by positivity) hpos.ne'] at h1
    linarith
  have hn1_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith)
  rw [Real.norm_of_nonneg hge0, Real.norm_of_nonneg hn1_nn, one_mul]
  exact hle

/-- Sharper logarithmic left-tail estimate:
`log Pr(X_{n,p} ≤ x n) + B(x) n = O(log n)` for `0 < x ≤ p < 1`. -/
theorem binomial_left_tail_log_isBigO {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (p : ℝ)) :
    (fun n : ℕ ↦ Real.log (((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real
      (Iic (x * (n : ℝ)))) + binomialRate (p : ℝ) x * (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hx1 : x < 1 := hx.2.trans_lt hp1
  let k : ℕ → ℕ := fun n ↦ Nat.floor (x * (n : ℝ))
  have hk_diff : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - x * (n : ℝ)| ≤ 1 := by
    filter_upwards with n
    have hxn : 0 ≤ x * (n : ℝ) := mul_nonneg hx.1.le (Nat.cast_nonneg n)
    have hle := Nat.floor_le hxn
    have hlt := Nat.lt_floor_add_one (x * (n : ℝ))
    rw [abs_le]; constructor <;> linarith
  have hpm_O := log_binomial_point_mass_isBigO hp0 hp1 hx.1 hx1 hk_diff
  have hsand : ∀ᶠ n : ℕ in atTop,
      0 < (ProbabilityTheory.binomial n p).real {k n} ∧
      (ProbabilityTheory.binomial n p).real {k n} ≤
        ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real (Iic (x * (n : ℝ))) ∧
      ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real (Iic (x * (n : ℝ))) ≤
        ((n : ℝ) + 1) * (ProbabilityTheory.binomial n p).real {k n} := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    have hxn : 0 ≤ x * (n : ℝ) := mul_nonneg hx.1.le (Nat.cast_nonneg n)
    have hkn_le_xn : (k n : ℝ) ≤ x * (n : ℝ) := Nat.floor_le hxn
    have hkn_le_pn : (k n : ℝ) ≤ (n : ℝ) * (p : ℝ) :=
      hkn_le_xn.trans (by nlinarith [hx.2, Nat.cast_nonneg (α := ℝ) n])
    have hkn_le_n : k n ≤ n := by
      have : (k n : ℝ) ≤ (n : ℝ) := by nlinarith [hx1, Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast this
    have hpos : 0 < (ProbabilityTheory.binomial n p).real {k n} := by
      rw [ProbabilityTheory.binomial_real_singleton]
      have hch : 0 < (n.choose (k n) : ℝ) := by exact_mod_cast Nat.choose_pos hkn_le_n
      have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      positivity
    rw [binomial_map_natCast_real_Iic]
    set S := (Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ x * (n : ℝ))
    have hk_mem : k n ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn_le_n), hkn_le_xn⟩
    have hlow : (ProbabilityTheory.binomial n p).real {k n} ≤
        ∑ j ∈ S, (ProbabilityTheory.binomial n p).real {j} :=
      Finset.single_le_sum (fun j _ ↦ measureReal_nonneg) hk_mem
    have hup : ∑ j ∈ S, (ProbabilityTheory.binomial n p).real {j} ≤
        ((n : ℝ) + 1) * (ProbabilityTheory.binomial n p).real {k n} := by
      calc ∑ j ∈ S, (ProbabilityTheory.binomial n p).real {j}
          ≤ ∑ _j ∈ S, (ProbabilityTheory.binomial n p).real {k n} := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le_xn : (j : ℝ) ≤ x * (n : ℝ) := (Finset.mem_filter.mp hj).2
            have hjk : j ≤ k n := (Nat.le_floor_iff hxn).mpr hj_le_xn
            exact binomial_real_singleton_mono_left hjk hkn_le_pn
        _ = (S.card : ℝ) * (ProbabilityTheory.binomial n p).real {k n} := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (ProbabilityTheory.binomial n p).real {k n} := by
            have hcard : S.card ≤ n + 1 :=
              (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
            have hcard_r : (S.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcard_r hpos.le
    exact ⟨hpos, hlow, hup⟩
  have hsum := (log_tail_sub_point_isBigO_log hsand).add hpm_O
  refine hsum.congr' (Eventually.of_forall fun n ↦ by ring) EventuallyEq.rfl

/-- Sharper logarithmic right-tail estimate:
`log Pr(X_{n,p} ≥ x n) + B(x) n = O(log n)` for `0 < p ≤ x < 1`. -/
theorem binomial_right_tail_log_isBigO {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {x : ℝ} (hx : x ∈ Ico (p : ℝ) 1) :
    (fun n : ℕ ↦ Real.log (((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real
      (Ici (x * (n : ℝ)))) + binomialRate (p : ℝ) x * (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hx0 : 0 < x := hp0.trans_le hx.1
  let k : ℕ → ℕ := fun n ↦ Nat.ceil (x * (n : ℝ))
  have hk_diff : ∀ᶠ n : ℕ in atTop, |(k n : ℝ) - x * (n : ℝ)| ≤ 1 := by
    filter_upwards with n
    have hxn : 0 ≤ x * (n : ℝ) := mul_nonneg hx0.le (Nat.cast_nonneg n)
    have hge := Nat.le_ceil (x * (n : ℝ))
    have hlt := Nat.ceil_lt_add_one hxn
    rw [abs_le]; constructor <;> linarith
  have hpm_O := log_binomial_point_mass_isBigO hp0 hp1 hx0 hx.2 hk_diff
  have hsand : ∀ᶠ n : ℕ in atTop,
      0 < (ProbabilityTheory.binomial n p).real {k n} ∧
      (ProbabilityTheory.binomial n p).real {k n} ≤
        ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real (Ici (x * (n : ℝ))) ∧
      ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real (Ici (x * (n : ℝ))) ≤
        ((n : ℝ) + 1) * (ProbabilityTheory.binomial n p).real {k n} := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    have hxn_le_n : x * (n : ℝ) ≤ (n : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg n) hx.2.le
    have hkn_le_n : k n ≤ n := Nat.ceil_le.mpr hxn_le_n
    have hxn_le_kn : x * (n : ℝ) ≤ (k n : ℝ) := Nat.le_ceil (x * (n : ℝ))
    have hpn_le_kn : (n : ℝ) * (p : ℝ) ≤ (k n : ℝ) :=
      (by nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) n] : (n : ℝ) * (p : ℝ) ≤ x * (n : ℝ)).trans
        hxn_le_kn
    have hpos : 0 < (ProbabilityTheory.binomial n p).real {k n} := by
      rw [ProbabilityTheory.binomial_real_singleton]
      have hch : 0 < (n.choose (k n) : ℝ) := by exact_mod_cast Nat.choose_pos hkn_le_n
      have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      positivity
    rw [binomial_map_natCast_real_Ici]
    set S := (Finset.range (n + 1)).filter (fun j : ℕ ↦ x * (n : ℝ) ≤ (j : ℝ))
    have hk_mem : k n ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn_le_n), hxn_le_kn⟩
    have hlow : (ProbabilityTheory.binomial n p).real {k n} ≤
        ∑ j ∈ S, (ProbabilityTheory.binomial n p).real {j} :=
      Finset.single_le_sum (fun j _ ↦ measureReal_nonneg) hk_mem
    have hup : ∑ j ∈ S, (ProbabilityTheory.binomial n p).real {j} ≤
        ((n : ℝ) + 1) * (ProbabilityTheory.binomial n p).real {k n} := by
      calc ∑ j ∈ S, (ProbabilityTheory.binomial n p).real {j}
          ≤ ∑ _j ∈ S, (ProbabilityTheory.binomial n p).real {k n} := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_mem := Finset.mem_filter.mp hj
            have hkj : k n ≤ j := Nat.ceil_le.mpr hj_mem.2
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
            exact binomial_real_singleton_anti_right hkj hpn_le_kn hjn
        _ = (S.card : ℝ) * (ProbabilityTheory.binomial n p).real {k n} := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (ProbabilityTheory.binomial n p).real {k n} := by
            have hcard : S.card ≤ n + 1 :=
              (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
            have hcard_r : (S.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcard_r hpos.le
    exact ⟨hpos, hlow, hup⟩
  have hsum := (log_tail_sub_point_isBigO_log hsand).add hpm_O
  refine hsum.congr' (Eventually.of_forall fun n ↦ by ring) EventuallyEq.rfl

private lemma tendsto_of_log_add_isBigO_log {a : ℕ → ℝ} {r : ℝ}
    (h : (fun n : ℕ ↦ Real.log (a n) + r * (n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log (a n)) atTop (𝓝 (-r)) := by
  have hlog_o : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    have := (isLittleO_log_rpow_atTop zero_lt_one).comp_tendsto tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have ho : (fun n : ℕ ↦ Real.log (a n) + r * (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    h.trans_isLittleO hlog_o
  have hdiv : Tendsto (fun n : ℕ ↦ (Real.log (a n) + r * (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero
  have hlim : Tendsto (fun n : ℕ ↦ (Real.log (a n) + r * (n : ℝ)) / (n : ℝ) - r) atTop
      (𝓝 (0 - r)) := hdiv.sub tendsto_const_nhds
  rw [zero_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hnr]
  ring

private lemma integral_binomial_map_natCast (n : ℕ) (p : unitInterval) :
    ∫ x, x ∂((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)) = (p : ℝ) * (n : ℝ) := by
  have hlaw : HasLaw (id : ℝ → ℝ) ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ))
      ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact ProbabilityTheory.integral_of_hasLaw_binomial hlaw

/-- **Proposition 1 (Binomial Large Deviation Property)**: for `p ∈ (0, 1)`, the sequence of
binomial random variables `X_{n,p}` satisfies a large deviation property on `(0, 1)` with rate
function `binomialRate p`. -/
theorem binomial_hasLargeDeviationProperty {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    HasLargeDeviationProperty
      (fun n ↦ (ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ))
      (p : ℝ) 0 1 (binomialRate (p : ℝ)) where
  beta_pos := hp0
  beta_mem := ⟨hp0, hp1⟩
  mean_isEquivalent := by
    simp_rw [integral_binomial_map_natCast]
    exact IsEquivalent.refl
  rate_pos := fun x hx hxp ↦ binomialRate_pos ⟨hp0, hp1⟩ hx hxp
  left_tail_pos := fun x hx ↦ by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    rw [binomial_map_natCast_real_Iic]
    have h0_mem : 0 ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ x * (n : ℝ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n),
        by simp [mul_nonneg hx.1.le (Nat.cast_nonneg n)]⟩
    have h0_pos : 0 < (ProbabilityTheory.binomial n p).real {0} := by
      rw [ProbabilityTheory.binomial_real_singleton, Nat.choose_zero_right]
      have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      positivity
    exact h0_pos.trans_le (Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg) h0_mem)
  left_tail := fun x hx ↦
    tendsto_of_log_add_isBigO_log (binomial_left_tail_log_isBigO hp0 hp1 hx)
  right_tail_pos := fun x hx ↦ by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    rw [binomial_map_natCast_real_Ici]
    have hn_mem : n ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
        mul_le_of_le_one_left (Nat.cast_nonneg n) hx.2.le⟩
    have hn_pos : 0 < (ProbabilityTheory.binomial n p).real {n} := by
      rw [ProbabilityTheory.binomial_real_singleton, Nat.choose_self, Nat.sub_self]
      positivity
    exact hn_pos.trans_le (Finset.single_le_sum (fun _ _ ↦ measureReal_nonneg) hn_mem)
  right_tail := fun x hx ↦
    tendsto_of_log_add_isBigO_log (binomial_right_tail_log_isBigO hp0 hp1 hx)

/-- Concrete intended-domain witness: the fair binomial sequence `Bin(n, 1/2)` satisfies the large
deviation property on `(0, 1)` with rate function `binomialRate (1 / 2)`. -/
theorem binomial_half_hasLargeDeviationProperty :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    HasLargeDeviationProperty
      (fun n ↦ (ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ))
      (1 / 2) 0 1 (binomialRate (1 / 2)) :=
  binomial_hasLargeDeviationProperty (p := ⟨1 / 2, by norm_num⟩) (by norm_num) (by norm_num)

/-- Counterexample to the proof step `N_n(x) ≤ Pr(X_{n,p} ≥ x n)` in Proposition 1 when `N_n(x)`
uses `⌊x n⌋` rather than `⌈x n⌉`: at `n = 2`, `p = 1/2`, `x = 3/4 ∈ [1/2, 1)`,
`⌊x n⌋ = 1` gives `Pr(X_{2,1/2} = 1) = 1/2 > 1/4 = Pr(X_{2,1/2} ≥ 3/2)`. -/
theorem not_binomial_floor_le_right_tail :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let n : ℕ := 2
    let x : ℝ := 3 / 4
    x ∈ Ico (p : ℝ) 1 ∧
      ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).real (Ici (x * (n : ℝ))) <
        (ProbabilityTheory.binomial n p).real {Nat.floor (x * (n : ℝ))} := by
  intro p n x
  refine ⟨⟨by norm_num [p, x], by norm_num [x]⟩, ?_⟩
  have hfl : Nat.floor (x * (n : ℝ)) = 1 := by
    have : x * (n : ℝ) = 3 / 2 := by norm_num [x, n]
    rw [this]
    exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  rw [hfl, binomial_map_natCast_real_Ici]
  have hfilt : (Finset.range (n + 1)).filter (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ)) = {2} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, n, x]
    constructor
    · rintro ⟨hk1, hk2⟩
      interval_cases k
      · norm_num at hk2
      · norm_num at hk2
      · rfl
    · rintro rfl; norm_num
  rw [hfilt, Finset.sum_singleton]
  simp only [ProbabilityTheory.binomial_real_singleton, p, n]
  norm_num [Nat.choose]

end BinomialLDP

end Papers.arxiv_2306_07877
