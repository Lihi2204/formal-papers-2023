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

public import PaperLib.Probability.Distributions.Bell.Properties

/-!
# Bell Numbers and the One-Parameter Bell Distribution

Formalizes Section 2 of Ying Wang, Shuang Chen, and Lianyong Qian, *Bell-INGARCH Model*
(`arXiv:2311.11352v1`), establishing the exponential generating function and Dobiński series of
the Bell numbers together with the probability mass function, probability-generating function,
mean, variance, strict overdispersion, non-nesting and small-parameter total-variation
approximation against the Poisson family, parameter identifiability, strict monotone likelihood
ratio and stochastic monotonicity, infinite divisibility, and the zero-truncated Poisson
compound-Poisson representation of the one-parameter Bell distribution on `ℕ`.

## Main declarations

- **Bell numbers (`Nat.bell`)**:
  `bellNumber_egf`, `bellNumber_egf_tsum`, `bellNumber_dobinski`, `bellNumber_poisson_moment`.
- **Bell probability mass function and random-variable law**:
  `bellPMF_eq_ofReal`, `bellDistribution_pmf`, `bellDistribution_pmf_of_hasLaw`.
- **Probability-generating function, moments, and overdispersion**:
  `bellDistribution_pgf`, `bellDistribution_pgf_of_hasLaw`, `bellDistribution_mean`,
  `bellDistribution_mean_pos`, `bellDistribution_mean_of_hasLaw`, `bellDistribution_var`,
  `bellDistribution_var_of_hasLaw`, `bellDistribution_overdispersion_ratio`,
  `bellDistribution_overdispersed`, `bellDistribution_mean_lt_var`.
- **Non-nesting and small-parameter Poisson approximation**:
  `poisson_not_bellDistribution`, `bellDistribution_not_poisson`, `bellDistribution_eq_poisson_iff`,
  `bellDistribution_tvDist_poisson_le`, `bellDistribution_tendsto_poisson_zero`.
- **Identifiability, strong monotonicity, and infinite divisibility**:
  `bellDistribution_identifiable`, `bellDistribution_mlr_lt`, `bellDistribution_Ici_lt_of_lt`,
  `bellDistribution_cdf_anti`, `bellDistribution_infinitelyDivisible`,
  `bellDistribution_map_cast_infinitelyDivisible`.
- **Zero-truncated Poisson compound representation and disproof of `$Y_i$` conflation**:
  `ztPoissonMeasure_ne_poissonMeasure_exp_sub_one`,
  `not_hasLaw_ztPoisson_and_poisson_exp_sub_one`, `exists_hasLaw_ztPoissonMeasure`,
  `bellDistribution_eq_compoundPoisson`, `bellDistribution_hasLaw_random_sum`.

## Source correspondence

Corresponds to Section 2 (`main.tex`, lines 84–120):
- Exponential generating function display (`main.tex`, lines 88–90):
  `bellNumber_egf`, `bellNumber_egf_tsum`.
- `\label{e2.1}` and unit-rate Poisson moment remark (`main.tex`, lines 92–95):
  `bellNumber_dobinski`, `bellNumber_poisson_moment`.
- Definition 1, `\label{e2.2}` (`main.tex`, lines 98–103):
  `bellPMF_eq_ofReal`, `bellDistribution_pmf`, `bellDistribution_pmf_of_hasLaw`.
- Probability-generating function display (`main.tex`, lines 105–108):
  `bellDistribution_pgf`, `bellDistribution_pgf_of_hasLaw`.
- `\label{e2.3}` and overdispersion index (`main.tex`, lines 110–113):
  `bellDistribution_mean`, `bellDistribution_mean_pos`, `bellDistribution_mean_of_hasLaw`,
  `bellDistribution_var`, `bellDistribution_var_of_hasLaw`,
  `bellDistribution_overdispersion_ratio`, `bellDistribution_overdispersed`,
  `bellDistribution_mean_lt_var`.
- Summary item 1 on non-nesting of Poisson laws and small-parameter Poisson approximation
  (`main.tex`, line 117):
  `poisson_not_bellDistribution`, `bellDistribution_not_poisson`, `bellDistribution_eq_poisson_iff`,
  `bellDistribution_tvDist_poisson_le`, `bellDistribution_tendsto_poisson_zero`.
- Summary item 2 on identifiability, strong monotonicity, and infinite divisibility
  (`main.tex`, line 118):
  `bellDistribution_identifiable`, `bellDistribution_mlr_lt`, `bellDistribution_Ici_lt_of_lt`,
  `bellDistribution_cdf_anti`, `bellDistribution_infinitelyDivisible`,
  `bellDistribution_map_cast_infinitelyDivisible`.
- Summary item 3 on the zero-truncated Poisson compound representation (`main.tex`, line 119):
  `ztPoissonMeasure_ne_poissonMeasure_exp_sub_one`,
  `not_hasLaw_ztPoisson_and_poisson_exp_sub_one`, `exists_hasLaw_ztPoissonMeasure`,
  `bellDistribution_eq_compoundPoisson`, `bellDistribution_hasLaw_random_sum`.

## Formalization notes

For the numbered formulas `(2.1)`–`(2.3)` and PGF/overdispersion identities, none. In the third
summary bullet (`main.tex`, line 119), the text writes both that `$Y_i$` follows the zero-truncated
Poisson distribution with parameter $\theta$ and `$Y_i \sim \mathrm{Poisson}(e^\theta - 1)$`,
conflating the outer random count $N \sim \mathrm{Poisson}(e^\theta - 1)$ with the summands
$Y_i \sim \mathrm{ZTP}(\theta)$. For every $\theta > 0$,
`ztPoissonMeasure_ne_poissonMeasure_exp_sub_one` and
`not_hasLaw_ztPoisson_and_poisson_exp_sub_one` show that these two laws are distinct and cannot
simultaneously govern $Y_i$, while `bellDistribution_eq_compoundPoisson` and
`bellDistribution_hasLaw_random_sum` formalize the repaired compound-Poisson and random-sum
representations (see `README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_11352

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real
open scoped ENNReal NNReal Nat ProbabilityTheory

/-! ### 1. Exponential generating function and Dobiński formula for Bell numbers -/

/-- Exponential generating function of the Bell numbers: for every `x : ℝ`, the power series
`∑ (B_n / n!) x^n` sums to `exp (exp x - 1)`. -/
theorem bellNumber_egf (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n.bell : ℝ) / (n ! : ℝ) * x ^ n) (Real.exp (Real.exp x - 1)) :=
  hasSum_bell_div_factorial_mul_pow x

/-- Series evaluation form of the exponential generating function of the Bell numbers:
`exp (exp x - 1) = ∑' n : ℕ, (B_n / n!) x^n` for every `x : ℝ`. -/
theorem bellNumber_egf_tsum (x : ℝ) :
    Real.exp (Real.exp x - 1) = ∑' n : ℕ, (n.bell : ℝ) / (n ! : ℝ) * x ^ n :=
  (bellNumber_egf x).tsum_eq.symm

/-- Dobiński's formula for the `n`-th Bell number:
`B_n = (1 / e) * ∑' k : ℕ, k ^ n / k!`. -/
theorem bellNumber_dobinski (n : ℕ) :
    (n.bell : ℝ) = 1 / Real.exp 1 * ∑' k : ℕ, (k : ℝ) ^ n / (k ! : ℝ) := by
  rw [one_div, ← Real.exp_neg, dobinski_bell]

/-- Every Bell number `n.bell` equals the `n`-th raw moment of the unit-rate Poisson measure
`poissonMeasure 1`. -/
theorem bellNumber_poisson_moment (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ n ∂poissonMeasure 1 = (n.bell : ℝ) :=
  integral_natCast_pow_poissonMeasure_one n

/-! ### 2. Bell probability mass function and distribution law -/

/-- Point mass of `bellPMF θ` at `z : ℕ` written in the exponential form `θ^z e^{-e^θ + 1} B_z / z!`
of the source definition. -/
theorem bellPMF_eq_ofReal (θ : ℝ≥0) (z : ℕ) :
    bellPMF θ z = ENNReal.ofReal
      ((θ : ℝ) ^ z * Real.exp (-Real.exp (θ : ℝ) + 1) * (z.bell : ℝ) / (z ! : ℝ)) := by
  have hexp : 1 - Real.exp (θ : ℝ) = -Real.exp (θ : ℝ) + 1 := by ring
  rw [bellPMF_apply, hexp]

/-- Real singleton mass of `bellMeasure θ` at `z : ℕ`:
`(bellMeasure θ).real {z} = θ^z * exp (-exp θ + 1) * B_z / z!`. -/
theorem bellDistribution_pmf (θ : ℝ≥0) (z : ℕ) :
    (bellMeasure θ).real {z} =
      (θ : ℝ) ^ z * Real.exp (-Real.exp (θ : ℝ) + 1) * (z.bell : ℝ) / (z ! : ℝ) := by
  have hexp : 1 - Real.exp (θ : ℝ) = -Real.exp (θ : ℝ) + 1 := by ring
  rw [bellMeasure_real_singleton, hexp]

/-- For any `ℕ`-valued random variable `Z` with law `bellMeasure θ` under `μ`, the probability
`μ.real {ω | Z ω = z}` equals `θ^z * exp (-exp θ + 1) * B_z / z!`. -/
theorem bellDistribution_pmf_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    {Z : Ω → ℕ} {θ : ℝ≥0} (hZ : HasLaw Z (bellMeasure θ) μ) (z : ℕ) :
    μ.real {ω | Z ω = z} =
      (θ : ℝ) ^ z * Real.exp (-Real.exp (θ : ℝ) + 1) * (z.bell : ℝ) / (z ! : ℝ) := by
  have hpre : {ω : Ω | Z ω = z} = Z ⁻¹' {z} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable
    (measurableSet_singleton z), hZ.map_eq, ← measureReal_def, bellDistribution_pmf]

/-! ### 3. Probability-generating function, mean, variance, and overdispersion -/

/-- Probability-generating function of `bellMeasure θ`: for all `s : ℝ` (and in particular for
`|s| ≤ 1`), `pgf id (bellMeasure θ) s = exp (exp (s * θ) - exp θ)`. -/
theorem bellDistribution_pgf (θ : ℝ≥0) (s : ℝ) :
    TauCeti.Probability.pgf id (bellMeasure θ) s =
      Real.exp (Real.exp (s * (θ : ℝ)) - Real.exp (θ : ℝ)) :=
  pgf_id_bellMeasure θ s

/-- For any `ℕ`-valued random variable `Z` with law `bellMeasure θ` under `μ` and any `s : ℝ`,
`∫ ω, s ^ Z ω ∂μ = exp (exp (s * θ) - exp θ)`. -/
theorem bellDistribution_pgf_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    {Z : Ω → ℕ} {θ : ℝ≥0} (hZ : HasLaw Z (bellMeasure θ) μ) (s : ℝ) :
    ∫ ω, s ^ Z ω ∂μ = Real.exp (Real.exp (s * (θ : ℝ)) - Real.exp (θ : ℝ)) := by
  rw [← TauCeti.Probability.pgf_def, TauCeti.Probability.HasLaw.pgf_eq hZ, bellDistribution_pgf]

/-- Mean of the Bell distribution `bellMeasure θ`: `∫ z, (z : ℝ) ∂bellMeasure θ = θ * exp θ`. -/
theorem bellDistribution_mean (θ : ℝ≥0) :
    ∫ z : ℕ, (z : ℝ) ∂bellMeasure θ = (θ : ℝ) * Real.exp (θ : ℝ) :=
  integral_natCast_bellMeasure θ

/-- For `0 < θ`, the mean of `bellMeasure θ` is strictly positive. -/
theorem bellDistribution_mean_pos {θ : ℝ≥0} (hθ : 0 < θ) :
    0 < ∫ z : ℕ, (z : ℝ) ∂bellMeasure θ := by
  rw [bellDistribution_mean]
  have hθ' : (0 : ℝ) < (θ : ℝ) := NNReal.coe_pos.mpr hθ
  positivity

/-- For any `ℕ`-valued random variable `Z` with law `bellMeasure θ` under `μ`,
`∫ ω, (Z ω : ℝ) ∂μ = θ * exp θ`. -/
theorem bellDistribution_mean_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    {Z : Ω → ℕ} {θ : ℝ≥0} (hZ : HasLaw Z (bellMeasure θ) μ) :
    ∫ ω, (Z ω : ℝ) ∂μ = (θ : ℝ) * Real.exp (θ : ℝ) := by
  have hmap := integral_map hZ.aemeasurable
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
  rw [hZ.map_eq, bellDistribution_mean] at hmap
  exact hmap.symm

/-- Variance of the Bell distribution `bellMeasure θ`:
`Var[z ↦ (z : ℝ); bellMeasure θ] = θ * (1 + θ) * exp θ`. -/
theorem bellDistribution_var (θ : ℝ≥0) :
    Var[fun z : ℕ ↦ (z : ℝ); bellMeasure θ] =
      (θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ) :=
  variance_natCast_bellMeasure θ

/-- For any `ℕ`-valued random variable `Z` with law `bellMeasure θ` under `μ`,
`Var[ω ↦ (Z ω : ℝ); μ] = θ * (1 + θ) * exp θ`. -/
theorem bellDistribution_var_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    {Z : Ω → ℕ} {θ : ℝ≥0} (hZ : HasLaw Z (bellMeasure θ) μ) :
    Var[fun ω ↦ (Z ω : ℝ); μ] = (θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ) := by
  have hmap : Var[fun z : ℕ ↦ (z : ℝ); μ.map Z] = Var[fun ω ↦ (Z ω : ℝ); μ] :=
    variance_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable hZ.aemeasurable
  rw [← hmap, hZ.map_eq, bellDistribution_var]

/-- Overdispersion index of `bellMeasure θ`: for `0 < θ`, the variance-to-mean ratio equals
`1 + θ`. -/
theorem bellDistribution_overdispersion_ratio {θ : ℝ≥0} (hθ : 0 < θ) :
    Var[fun z : ℕ ↦ (z : ℝ); bellMeasure θ] / (∫ z : ℕ, (z : ℝ) ∂bellMeasure θ) =
      1 + (θ : ℝ) :=
  variance_div_integral_bellMeasure hθ

/-- Strict overdispersion of `bellMeasure θ` in ratio form: for `0 < θ`,
`1 < Var(Z) / E(Z)`. -/
theorem bellDistribution_overdispersed {θ : ℝ≥0} (hθ : 0 < θ) :
    1 < Var[fun z : ℕ ↦ (z : ℝ); bellMeasure θ] / (∫ z : ℕ, (z : ℝ) ∂bellMeasure θ) := by
  rw [bellDistribution_overdispersion_ratio hθ]
  have hθ' : (0 : ℝ) < (θ : ℝ) := NNReal.coe_pos.mpr hθ
  linarith

/-- Strict overdispersion of `bellMeasure θ` in difference form: for `0 < θ`, the mean is strictly
less than the variance. -/
theorem bellDistribution_mean_lt_var {θ : ℝ≥0} (hθ : 0 < θ) :
    ∫ z : ℕ, (z : ℝ) ∂bellMeasure θ < Var[fun z : ℕ ↦ (z : ℝ); bellMeasure θ] :=
  integral_lt_variance_bellMeasure hθ

/-! ### 4. Non-nesting of Poisson laws and parameter identifiability -/

/-- No positive-rate Poisson distribution belongs to the Bell distribution family: for `0 < r`
and every `θ : ℝ≥0`, `poissonMeasure r ≠ bellMeasure θ`. -/
theorem poisson_not_bellDistribution {r : ℝ≥0} (hr : 0 < r) (θ : ℝ≥0) :
    poissonMeasure r ≠ bellMeasure θ := fun heq ↦
  hr.ne' ((bellMeasure_eq_poissonMeasure_iff θ r).mp heq.symm).2

/-- No positive-parameter Bell distribution coincides with any Poisson distribution: for `0 < θ`
and every `r : ℝ≥0`, `bellMeasure θ ≠ poissonMeasure r`. -/
theorem bellDistribution_not_poisson {θ : ℝ≥0} (hθ : 0 < θ) (r : ℝ≥0) :
    bellMeasure θ ≠ poissonMeasure r := fun heq ↦
  hθ.ne' ((bellMeasure_eq_poissonMeasure_iff θ r).mp heq).1

/-- Identifiability of the Bell distribution family: `bellMeasure θ₁ = bellMeasure θ₂` if and only
if `θ₁ = θ₂`. -/
theorem bellDistribution_identifiable {θ₁ θ₂ : ℝ≥0} :
    bellMeasure θ₁ = bellMeasure θ₂ ↔ θ₁ = θ₂ :=
  bellMeasure_eq_iff θ₁ θ₂

/-- Exact intersection of the Bell and Poisson families: `bellMeasure θ = poissonMeasure r` if and
only if `θ = 0` and `r = 0`. -/
theorem bellDistribution_eq_poisson_iff (θ r : ℝ≥0) :
    bellMeasure θ = poissonMeasure r ↔ θ = 0 ∧ r = 0 :=
  bellMeasure_eq_poissonMeasure_iff θ r

/-- Small-parameter total-variation bound between `bellMeasure θ` and `poissonMeasure θ`:
`tvDist (bellMeasure θ) (poissonMeasure θ) ≤ 2 * θ ^ 2` for every `θ : ℝ≥0`. -/
theorem bellDistribution_tvDist_poisson_le (θ : ℝ≥0) :
    tvDist (bellMeasure θ) (poissonMeasure θ) ≤ 2 * (θ : ℝ) ^ 2 :=
  tvDist_bellMeasure_poissonMeasure_le θ

/-- As `θ → 0` in `ℝ≥0`, the total-variation distance between `bellMeasure θ` and
`poissonMeasure θ` converges to `0`. -/
theorem bellDistribution_tendsto_poisson_zero :
    Filter.Tendsto (fun θ : ℝ≥0 ↦ tvDist (bellMeasure θ) (poissonMeasure θ)) (nhds 0) (nhds 0) :=
  tendsto_tvDist_bellMeasure_poissonMeasure_zero

/-! ### 5. Strong monotonicity, infinite divisibility, and compound-Poisson representation -/

/-- Strict monotone likelihood ratio of the Bell family: for `0 < θ₁ < θ₂` and `z₁ < z₂`,
`(bellMeasure θ₁).real {z₂} * (bellMeasure θ₂).real {z₁} <
(bellMeasure θ₁).real {z₁} * (bellMeasure θ₂).real {z₂}`. -/
theorem bellDistribution_mlr_lt {θ₁ θ₂ : ℝ≥0} (hθ₀ : 0 < θ₁) (hθ : θ₁ < θ₂)
    {z₁ z₂ : ℕ} (hz : z₁ < z₂) :
    (bellMeasure θ₁).real {z₂} * (bellMeasure θ₂).real {z₁} <
      (bellMeasure θ₁).real {z₁} * (bellMeasure θ₂).real {z₂} :=
  bellMeasure_mlr_lt hθ₀ hθ hz

/-- Strict upper-tail stochastic monotonicity of `bellMeasure`: for `θ₁ < θ₂` and `0 < k`,
`bellMeasure θ₁ (Set.Ici k) < bellMeasure θ₂ (Set.Ici k)`. -/
theorem bellDistribution_Ici_lt_of_lt {θ₁ θ₂ : ℝ≥0} (hθ : θ₁ < θ₂) {k : ℕ} (hk : 0 < k) :
    bellMeasure θ₁ (Set.Ici k) < bellMeasure θ₂ (Set.Ici k) :=
  bellMeasure_Ici_lt_of_lt hθ hk

/-- Reversed cumulative distribution function comparison for the real pushforward of `bellMeasure`:
for `θ₁ ≤ θ₂` and `x : ℝ`,
`cdf ((bellMeasure θ₂).map Nat.cast) x ≤ cdf ((bellMeasure θ₁).map Nat.cast) x`. -/
theorem bellDistribution_cdf_anti {θ₁ θ₂ : ℝ≥0} (hθ : θ₁ ≤ θ₂) (x : ℝ) :
    cdf ((bellMeasure θ₂).map (Nat.cast : ℕ → ℝ)) x ≤
      cdf ((bellMeasure θ₁).map (Nat.cast : ℕ → ℝ)) x :=
  cdf_map_natCast_bellMeasure_anti hθ x

/-- Every Bell distribution `bellMeasure θ` (`θ : ℝ≥0`) is infinitely divisible on `ℕ`. -/
theorem bellDistribution_infinitelyDivisible (θ : ℝ≥0) :
    IsInfinitelyDivisible (bellMeasure θ) :=
  isInfinitelyDivisible_bellMeasure θ

/-- The real pushforward `(bellMeasure θ).map Nat.cast` is infinitely divisible on `ℝ` for every
`θ : ℝ≥0`. -/
theorem bellDistribution_map_cast_infinitelyDivisible (θ : ℝ≥0) :
    IsInfinitelyDivisible ((bellMeasure θ).map (Nat.cast : ℕ → ℝ)) :=
  isInfinitelyDivisible_map_natCast_bellMeasure θ

/-- For every `θ : ℝ≥0`, the zero-truncated Poisson measure `ztPoissonMeasure θ` is distinct from
the Poisson measure `poissonMeasure (exp θ - 1).toNNReal`. -/
theorem ztPoissonMeasure_ne_poissonMeasure_exp_sub_one (θ : ℝ≥0) :
    ztPoissonMeasure θ ≠ poissonMeasure (Real.exp (θ : ℝ) - 1).toNNReal := by
  intro heq
  have hpgf : TauCeti.Probability.pgf id (ztPoissonMeasure θ) 0 =
      TauCeti.Probability.pgf id (poissonMeasure (Real.exp (θ : ℝ) - 1).toNNReal) 0 :=
    congrArg (fun ν : Measure ℕ ↦ TauCeti.Probability.pgf id ν 0) heq
  rw [pgf_ztPoissonMeasure, ztpPgfFun_zero_right, TauCeti.Probability.pgf_poissonMeasure] at hpgf
  exact (Real.exp_pos _).ne hpgf

/-- Disproof of the literal `Y_i` conflation: no `ℕ`-valued random variable `Y` under any measure
`P` can simultaneously have law `ztPoissonMeasure θ` and law
`poissonMeasure (exp θ - 1).toNNReal`. -/
theorem not_hasLaw_ztPoisson_and_poisson_exp_sub_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} (Y : Ω → ℕ) (θ : ℝ≥0) :
    ¬ (HasLaw Y (ztPoissonMeasure θ) P ∧
      HasLaw Y (poissonMeasure (Real.exp (θ : ℝ) - 1).toNNReal) P) := by
  rintro ⟨h₁, h₂⟩
  exact ztPoissonMeasure_ne_poissonMeasure_exp_sub_one θ (h₁.map_eq.symm.trans h₂.map_eq)

/-- Non-vacuity witness for `not_hasLaw_ztPoisson_and_poisson_exp_sub_one`: for every `θ : ℝ≥0`,
there exists a probability space `(Ω, P)` and random variable `Y : Ω → ℕ` having law
`ztPoissonMeasure θ` while failing to have law `poissonMeasure (exp θ - 1).toNNReal` whenever
`0 < θ`. -/
theorem exists_hasLaw_ztPoissonMeasure (θ : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (Y : Ω → ℕ),
      @IsProbabilityMeasure Ω mΩ P ∧ HasLaw Y (ztPoissonMeasure θ) P :=
  ⟨ℕ, inferInstance, ztPoissonMeasure θ, id, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩⟩

/-- Compound-Poisson representation of `bellMeasure θ`: for every `θ : ℝ≥0`, `bellMeasure θ` equals
the compound Poisson law with outer Poisson rate `(exp θ - 1).toNNReal` and zero-truncated Poisson
jump distribution `ztPoissonMeasure θ`. -/
theorem bellDistribution_eq_compoundPoisson (θ : ℝ≥0) :
    bellMeasure θ =
      TauCeti.Probability.compoundPoissonMeasure
        (Real.exp (θ : ℝ) - 1).toNNReal (ztPoissonMeasure θ) :=
  bellMeasure_eq_compoundPoissonMeasure θ

/-- Repaired random-sum law for `bellMeasure θ`: if `N` has law
`poissonMeasure (exp θ - 1).toNNReal`, `(Y i)` are mutually independent with common law
`ztPoissonMeasure θ`, and `N` is independent of the sequence `Y`, then `∑ i ∈ range (N ω), Y i ω`
has law `bellMeasure θ`. -/
theorem bellDistribution_hasLaw_random_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {N : Ω → ℕ} {Y : ℕ → Ω → ℕ}
    (hN : HasLaw N (poissonMeasure (Real.exp (θ : ℝ) - 1).toNNReal) P)
    (hY : ∀ i, HasLaw (Y i) (ztPoissonMeasure θ) P)
    (hindep : iIndepFun Y P)
    (hNY : IndepFun N (fun ω i ↦ Y i ω) P) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range (N ω), Y i ω) (bellMeasure θ) P :=
  hasLaw_sum_of_hasLaw_ztPoissonMeasure hN hY hindep hNY

end Papers.arxiv_2311_11352
