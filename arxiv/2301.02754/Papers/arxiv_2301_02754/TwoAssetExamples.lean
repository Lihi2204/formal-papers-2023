module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Yi-Shan Wong, "On
   Frequency-Based Optimal Portfolio with Transaction Costs", arXiv:2301.02754 (v1),
   https://arxiv.org/abs/2301.02754, DOI: https://doi.org/10.1109/LCSYS.2023.3334951. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2301_02754.ApproxOptimality
public import Papers.arxiv_2301_02754.DominanceAndSurvival

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Closed-Form Two-Asset Illustrations and Five-Asset Portfolio Instantiation

This module formalizes the concrete portfolio optimization examples from Hsieh and Wong
(`arXiv:2301.02754v1`) on a genuine infinite-product Bernoulli probability space `ℕ → Bool`:

1. **Infinite-product Bernoulli market carrier**:
   - `Papers.arxiv_2301_02754.bernoulliBoolMeasure` and
     `Papers.arxiv_2301_02754.iidBernoulliMeasure`: single-period Bernoulli measure on `Bool`
     and its countable product probability measure `Measure.infinitePi` on `ℕ → Bool`.
   - `Papers.arxiv_2301_02754.isProbabilityMeasure_bernoulliBoolMeasure`,
     `Papers.arxiv_2301_02754.isProbabilityMeasure_iidBernoulliMeasure`,
     `Papers.arxiv_2301_02754.integral_bernoulliBoolMeasure`,
     `Papers.arxiv_2301_02754.integral_iidBernoulli_eval0`,
     `Papers.arxiv_2301_02754.integral_iidBernoulli_eval01`,
     `Papers.arxiv_2301_02754.iIndepFun_iidBernoulli`, and
     `Papers.arxiv_2301_02754.identDistrib_iidBernoulli`.
   - `Papers.arxiv_2301_02754.twoAssetReturn`: two-asset return process combining riskless cash
     ($r_f = 0$) with a risky asset returning $1/2$ or $-1/2$ at each stage $k : \mathbb{N}$.
2. **Two-asset illustration for rebalancing period $n = 1$**:
   - `Papers.arxiv_2301_02754.twoAssetApproxOptWeightOne`,
     `Papers.arxiv_2301_02754.twoAssetExactOptWeightOne`,
     `Papers.arxiv_2301_02754.twoAssetApproxThresholdOne`, and
     `Papers.arxiv_2301_02754.twoAssetExactThresholdOne`.
   - `Papers.arxiv_2301_02754.isMaxOn_twoAsset_approx_n1_interior`,
     `Papers.arxiv_2301_02754.isMaxOn_twoAsset_approx_n1_boundary`,
     `Papers.arxiv_2301_02754.isMaxOn_twoAsset_exact_n1_interior`,
     `Papers.arxiv_2301_02754.isMaxOn_twoAsset_exact_n1_dominance`,
     `Papers.arxiv_2301_02754.twoAsset_n1_zero_cost_kelly`,
     `Papers.arxiv_2301_02754.isMaxOn_twoAsset_exact_n1_zero_cost_kelly_interior`, and
     `Papers.arxiv_2301_02754.isMaxOn_twoAsset_exact_n1_zero_cost_kelly_boundary`.
3. **Two-asset illustration for rebalancing period $n = 2$**:
   - `Papers.arxiv_2301_02754.twoAssetApproxOptWeightTwo`,
     `Papers.arxiv_2301_02754.twoAssetDominanceDiscriminantTwo`, and
     `Papers.arxiv_2301_02754.twoAssetDominanceThresholdTwo`.
   - `Papers.arxiv_2301_02754.isMaxOn_twoAsset_approx_n2_interior`,
     `Papers.arxiv_2301_02754.isMaxOn_twoAsset_exact_n2_dominance`, and
     `Papers.arxiv_2301_02754.twoAsset_n2_zero_cost`.
4. **Five-asset portfolio instantiation**:
   - `Papers.arxiv_2301_02754.fiveAssetCosts`,
     `Papers.arxiv_2301_02754.fiveAssetReturn`,
     `Papers.arxiv_2301_02754.fiveAssetMin`, `Papers.arxiv_2301_02754.fiveAssetMax`,
     `Papers.arxiv_2301_02754.fiveAssetCosts_bounds`,
     `Papers.arxiv_2301_02754.fiveAsset_survival_pos`, and
     `Papers.arxiv_2301_02754.fiveAsset_portfolio_joint_satisfiability`.

## Main declarations

* `Papers.arxiv_2301_02754.bernoulliBoolMeasure`,
  `Papers.arxiv_2301_02754.iidBernoulliMeasure`,
  `Papers.arxiv_2301_02754.isProbabilityMeasure_bernoulliBoolMeasure`,
  `Papers.arxiv_2301_02754.isProbabilityMeasure_iidBernoulliMeasure`,
  `Papers.arxiv_2301_02754.integral_bernoulliBoolMeasure`,
  `Papers.arxiv_2301_02754.integral_iidBernoulli_eval0`,
  `Papers.arxiv_2301_02754.integral_iidBernoulli_eval01`,
  `Papers.arxiv_2301_02754.iIndepFun_iidBernoulli`,
  `Papers.arxiv_2301_02754.identDistrib_iidBernoulli`,
  `Papers.arxiv_2301_02754.twoAssetReturn`
* `Papers.arxiv_2301_02754.twoAssetApproxOptWeightOne`,
  `Papers.arxiv_2301_02754.twoAssetExactOptWeightOne`,
  `Papers.arxiv_2301_02754.twoAssetApproxThresholdOne`,
  `Papers.arxiv_2301_02754.twoAssetExactThresholdOne`,
  `Papers.arxiv_2301_02754.isMaxOn_twoAsset_approx_n1_interior`,
  `Papers.arxiv_2301_02754.isMaxOn_twoAsset_approx_n1_boundary`,
  `Papers.arxiv_2301_02754.isMaxOn_twoAsset_exact_n1_interior`,
  `Papers.arxiv_2301_02754.isMaxOn_twoAsset_exact_n1_dominance`,
  `Papers.arxiv_2301_02754.twoAsset_n1_zero_cost_kelly`,
  `Papers.arxiv_2301_02754.isMaxOn_twoAsset_exact_n1_zero_cost_kelly_interior`,
  `Papers.arxiv_2301_02754.isMaxOn_twoAsset_exact_n1_zero_cost_kelly_boundary`
* `Papers.arxiv_2301_02754.twoAssetApproxOptWeightTwo`,
  `Papers.arxiv_2301_02754.twoAssetDominanceDiscriminantTwo`,
  `Papers.arxiv_2301_02754.twoAssetDominanceThresholdTwo`,
  `Papers.arxiv_2301_02754.isMaxOn_twoAsset_approx_n2_interior`,
  `Papers.arxiv_2301_02754.isMaxOn_twoAsset_exact_n2_dominance`,
  `Papers.arxiv_2301_02754.twoAsset_n2_zero_cost`
* `Papers.arxiv_2301_02754.fiveAssetCosts`,
  `Papers.arxiv_2301_02754.fiveAssetReturn`,
  `Papers.arxiv_2301_02754.fiveAssetCosts_bounds`,
  `Papers.arxiv_2301_02754.fiveAsset_survival_pos`,
  `Papers.arxiv_2301_02754.fiveAsset_portfolio_joint_satisfiability`

## Source correspondence

Anchored to `main_arxiv.tex` (`arXiv:2301.02754v1`):
* `\label{example: two asset toy example}` ($n = 1$): `twoAssetReturn`,
  `twoAssetApproxOptWeightOne`, `twoAssetExactOptWeightOne`, `twoAssetApproxThresholdOne`,
  `twoAssetExactThresholdOne`, `isMaxOn_twoAsset_approx_n1_interior`,
  `isMaxOn_twoAsset_approx_n1_boundary`, `isMaxOn_twoAsset_exact_n1_interior`,
  `isMaxOn_twoAsset_exact_n1_dominance`, `twoAsset_n1_zero_cost_kelly`,
  `isMaxOn_twoAsset_exact_n1_zero_cost_kelly_interior`,
  `isMaxOn_twoAsset_exact_n1_zero_cost_kelly_boundary`.
* `\label{example: two asset toy example}` ($n = 2$): `twoAssetApproxOptWeightTwo`,
  `twoAssetDominanceDiscriminantTwo`, `twoAssetDominanceThresholdTwo`,
  `isMaxOn_twoAsset_approx_n2_interior`, `isMaxOn_twoAsset_exact_n2_dominance`,
  `twoAsset_n2_zero_cost`.
* `\label{example: two fund thm for five asset portfolio}`: `fiveAssetCosts`, `fiveAssetReturn`,
  `fiveAssetMin`, `fiveAssetMax`, `fiveAssetCosts_bounds`, `fiveAsset_survival_pos`,
  `fiveAsset_portfolio_joint_satisfiability`.

## Formalization Notes

In `main_arxiv.tex` (`arXiv:2301.02754v1`), the $n = 1$ two-asset
illustration states that the log-optimal weight
satisfies $K_2^* = \widehat{K}_2^*$ on $(1/2 + c_2, (4 c_2^2 + 8 c_2 + 3)/(4 + 8 c_2)]$ and
$K_2^* = 1$ on $[(4 c_2^2 + 8 c_2 + 3)/(4 + 8 c_2), 1)$. While
`twoAssetApproxThresholdOne c₂ = (4 * c₂ ^ 2 + 8 * c₂ + 3) / (4 + 8 * c₂)` is the exact cutoff
at which the quadratic approximation $\widehat{K}_2^*$ reaches $1$, the exact Dominance Lemma
cutoff at which $K_2^* = 1$ becomes log-optimal is `twoAssetExactThresholdOne c₂ = 3 / 4 + c₂ -
c₂ ^ 2`. For $0 < c_2 < 1/2$, we have $(4 c_2^2 + 8 c_2 + 3)/(4 + 8 c_2) < 3/4 + c_2 - c_2^2$,
so on the intermediate interval $\widehat{K}_2^* = 1$ whereas the true log-optimal weight is
strictly interior ($K_2^* < 1$). Both thresholds coincide at $3/4$ when $c_2 = 0$.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2301_02754

/-! ### Infinite-product Bernoulli market carrier -/

section BernoulliCarrier

/-- Single-stage Bernoulli measure on `Bool` assigning weight `p` to `true` and `1 - p` to
`false`. -/
noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- Definitional unfolding of `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (p : ℝ) :
    bernoulliBoolMeasure p =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false :=
  rfl

/-- Evaluation of `bernoulliBoolMeasure p` on a measurable set `s : Set Bool`. -/
@[simp, grind =]
theorem bernoulliBoolMeasure_apply (p : ℝ) (s : Set Bool) :
    bernoulliBoolMeasure p s =
      ENNReal.ofReal p * s.indicator 1 true + ENNReal.ofReal (1 - p) * s.indicator 1 false := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  simp only [bernoulliBoolMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' true hs, Measure.dirac_apply' false hs]

/-- Infinite-product i.i.d. Bernoulli probability measure on `ℕ → Bool` with success probability
`p` at each stage. -/
noncomputable def iidBernoulliMeasure (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure p)

/-- Definitional unfolding of `iidBernoulliMeasure`. -/
theorem iidBernoulliMeasure_def (p : ℝ) :
    iidBernoulliMeasure p = Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure p) :=
  rfl

/-- Whenever `0 ≤ p` and `p ≤ 1`, `bernoulliBoolMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  refine ⟨?_⟩
  rw [bernoulliBoolMeasure_apply]
  simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]

/-- Whenever `0 ≤ p` and `p ≤ 1`, `iidBernoulliMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_iidBernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (iidBernoulliMeasure p) := by
  have hμ : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  rw [iidBernoulliMeasure_def]
  infer_instance

/-- Expectation of `f : Bool → ℝ` under `bernoulliBoolMeasure p` when `0 ≤ p ≤ 1`. -/
theorem integral_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂(bernoulliBoolMeasure p) = p * f true + (1 - p) * f false := by
  have h1 : Integrable f (ENNReal.ofReal p • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [bernoulliBoolMeasure_def, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Single-coordinate expectation at stage `k` under `iidBernoulliMeasure p`. -/
theorem integral_iidBernoulli_eval {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ)
    (f : Bool → ℝ) :
    ∫ ω, f (ω k) ∂(iidBernoulliMeasure p) = p * f true + (1 - p) * f false := by
  have hμ : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have hf : AEStronglyMeasurable f ((iidBernoulliMeasure p).map (fun ω : ℕ → Bool ↦ ω k)) :=
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply k).aemeasurable hf, iidBernoulliMeasure_def,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliBoolMeasure p) k,
    integral_bernoulliBoolMeasure hp0 hp1 f]

/-- Single-coordinate expectation at stage `0` under `iidBernoulliMeasure p`. -/
theorem integral_iidBernoulli_eval0 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ ω, f (ω 0) ∂(iidBernoulliMeasure p) = p * f true + (1 - p) * f false :=
  integral_iidBernoulli_eval hp0 hp1 0 f

/-- Two-coordinate joint expectation at stages `(0, 1)` under `iidBernoulliMeasure p`. -/
theorem integral_iidBernoulli_eval01 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Bool → Bool → ℝ) :
    ∫ ω, f (ω 0) (ω 1) ∂(iidBernoulliMeasure p) =
      p ^ 2 * f true true + p * (1 - p) * f true false +
        (1 - p) * p * f false true + (1 - p) ^ 2 * f false false := by
  have hμ : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  let g : Bool × Bool → ℝ := fun q ↦ f q.1 q.2
  have hg_meas : Measurable g := Measurable.of_discrete
  have hpair_meas : Measurable (fun ω : ℕ → Bool ↦ (ω 0, ω 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hmap : ∫ ω, f (ω 0) (ω 1) ∂(iidBernoulliMeasure p) =
      ∫ q, g q ∂((bernoulliBoolMeasure p).prod (bernoulliBoolMeasure p)) := by
    calc ∫ ω, f (ω 0) (ω 1) ∂(iidBernoulliMeasure p)
        = ∫ ω, g (ω 0, ω 1) ∂(iidBernoulliMeasure p) := rfl
      _ = ∫ q, g q ∂((iidBernoulliMeasure p).map (fun ω : ℕ → Bool ↦ (ω 0, ω 1))) := by
          rw [← integral_map hpair_meas.aemeasurable hg_meas.aestronglyMeasurable]
      _ = ∫ q, g q ∂((bernoulliBoolMeasure p).prod (bernoulliBoolMeasure p)) := by
          rw [iidBernoulliMeasure_def,
            Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1)]
  have hg_int : Integrable g ((bernoulliBoolMeasure p).prod (bernoulliBoolMeasure p)) :=
    Integrable.of_finite
  rw [hmap, integral_prod g hg_int]
  simp_rw [g, integral_bernoulliBoolMeasure hp0 hp1]
  ring

/-- The coordinate projections `ω ↦ ω k` are mutually independent under `iidBernoulliMeasure p`. -/
theorem iIndepFun_iidBernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.iIndepFun (fun (k : ℕ) (ω : ℕ → Bool) ↦ ω k) (iidBernoulliMeasure p) := by
  have hμ : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  rw [iidBernoulliMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) ↦ b)
    (fun _ ↦ measurable_id)

/-- Any two coordinate projections `ω ↦ ω k` and `ω ↦ ω l` are identically distributed under
`iidBernoulliMeasure p`. -/
theorem identDistrib_iidBernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k l : ℕ) :
    ProbabilityTheory.IdentDistrib (fun ω : ℕ → Bool ↦ ω k) (fun ω : ℕ → Bool ↦ ω l)
      (iidBernoulliMeasure p) (iidBernoulliMeasure p) := by
  have hμ : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  rw [iidBernoulliMeasure_def]
  exact Measure.identDistrib_eval_infinitePi (bernoulliBoolMeasure p) k l

/-- Two-asset per-period return vector at stage `k`: asset `0` is zero-interest cash (`0`) and
asset `1` is a risky binomial asset returning `1 / 2` on `true` and `-(1 / 2)` on `false`. -/
noncomputable def twoAssetReturn (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) : ℝ :=
  if i = 0 then 0 else if ω k then 1 / 2 else -(1 / 2)

/-- Functional definitional identity for `twoAssetReturn`. -/
theorem twoAssetReturn_def (k : ℕ) (ω : ℕ → Bool) :
    twoAssetReturn k ω = fun i ↦ if i = 0 then 0 else if ω k then 1 / 2 else -(1 / 2) :=
  rfl

/-- Coordinatewise evaluation of `twoAssetReturn`. -/
@[simp, grind =]
theorem twoAssetReturn_apply (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) :
    twoAssetReturn k ω i = if i = 0 then 0 else if ω k then 1 / 2 else -(1 / 2) :=
  rfl

/-- Measurability of `twoAssetReturn k` on `(ℕ → Bool, iidBernoulliMeasure p)`. -/
theorem measurable_twoAssetReturn (k : ℕ) : Measurable (twoAssetReturn k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · simp [twoAssetReturn_apply]
  · change Measurable (fun ω : ℕ → Bool ↦ twoAssetReturn k ω 1)
    have hfun : (fun ω : ℕ → Bool ↦ twoAssetReturn k ω 1) =
        (fun b : Bool ↦ if b then (1 / 2 : ℝ) else -(1 / 2)) ∘ (fun ω : ℕ → Bool ↦ ω k) := by
      ext ω
      simp [twoAssetReturn_apply]
    rw [hfun]
    exact Measurable.of_discrete.comp (measurable_pi_apply k)

/-- Uniform per-period return bounds `-1 < -1 / 2 ≤ twoAssetReturn k ω i ≤ 1 / 2`. -/
theorem twoAssetReturn_bounds (k : ℕ) (ω : ℕ → Bool) (i : Fin 2) :
    (-1 : ℝ) < -(1 / 2) ∧ -(1 / 2) ≤ twoAssetReturn k ω i ∧ twoAssetReturn k ω i ≤ 1 / 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [twoAssetReturn_apply]
  split_ifs <;> norm_num

/-- Mutual independence of the stage return vectors `twoAssetReturn k` under
`iidBernoulliMeasure p`. -/
theorem iIndepFun_twoAssetReturn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.iIndepFun twoAssetReturn (iidBernoulliMeasure p) := by
  let g : Bool → Fin 2 → ℝ := fun b i ↦ if i = 0 then 0 else if b then 1 / 2 else -(1 / 2)
  have hg : Measurable g := measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete
  have hcomp : twoAssetReturn = fun k ω ↦ g (ω k) := rfl
  rw [hcomp]
  exact (iIndepFun_iidBernoulli hp0 hp1).comp (fun _ ↦ g) (fun _ ↦ hg)

/-- Identical distribution of the stage return vectors `twoAssetReturn k` and `twoAssetReturn l`
under `iidBernoulliMeasure p`. -/
theorem identDistrib_twoAssetReturn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k l : ℕ) :
    ProbabilityTheory.IdentDistrib (twoAssetReturn k) (twoAssetReturn l)
      (iidBernoulliMeasure p) (iidBernoulliMeasure p) := by
  let g : Bool → Fin 2 → ℝ := fun b i ↦ if i = 0 then 0 else if b then 1 / 2 else -(1 / 2)
  have hg : Measurable g := measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete
  exact (identDistrib_iidBernoulli hp0 hp1 k l).comp hg

end BernoulliCarrier

/-! ### Private KKT and two-asset helpers -/

section PrivateHelpers

private lemma twoAsset_ae_bounds (p : ℝ) :
    ∀ k, ∀ᵐ ω ∂(iidBernoulliMeasure p), ∀ i : Fin 2,
      (![(0 : ℝ), -(1 / 2)] : Fin 2 → ℝ) i ≤ twoAssetReturn k ω i ∧
        twoAssetReturn k ω i ≤ (![(0 : ℝ), 1 / 2] : Fin 2 → ℝ) i := by
  intro k
  refine Eventually.of_forall fun ω i ↦ ?_
  fin_cases i
  · simp [twoAssetReturn_apply]
  · change -(1 / 2 : ℝ) ≤ twoAssetReturn k ω 1 ∧ twoAssetReturn k ω 1 ≤ 1 / 2
    rw [twoAssetReturn_apply]
    split_ifs <;> norm_num

private lemma twoAsset_interior_isMaxOn_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin 2 → ℝ} {X_min X_max c w : Fin 2 → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hw : w ∈ unitSimplex 2)
    (hμ0 : expectedFeeAdjustedReturn P X c n 0 = 0)
    (hq00 : secondMomentFeeAdjustedReturn P X c n 0 0 = 0)
    (hq01 : secondMomentFeeAdjustedReturn P X c n 0 1 = 0)
    (hq10 : secondMomentFeeAdjustedReturn P X c n 1 0 = 0)
    (heq : secondMomentFeeAdjustedReturn P X c n 1 1 * w 1 =
      expectedFeeAdjustedReturn P X c n 1) :
    IsMaxOn (fun K ↦ approxFreqELG P X K c n) (unitSimplex 2) w := by
  refine (isMaxOn_approxFreqELG_iff_kkt hn hX_meas hX_min hX_bnd hw).mpr ?_
  rw [isApproxLogOptimalKKT_iff_forall_le P X c n hw]
  have hgrad0 : approxGrad P X c n w 0 = 0 := by
    rw [approxGrad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hμ0, hq00, hq01]
    ring
  have hgrad1 : approxGrad P X c n w 1 = 0 := by
    rw [approxGrad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hq10, zero_mul, zero_add,
      heq, sub_self]
  have hmult : approxMultiplier P X c n w = 0 := by
    rw [approxMultiplier_apply, dotProduct, Fin.sum_univ_two, hgrad0, hgrad1]
    ring
  intro i
  fin_cases i
  · change approxGrad P X c n w 0 ≤ approxMultiplier P X c n w
    rw [hgrad0, hmult]
  · change approxGrad P X c n w 1 ≤ approxMultiplier P X c n w
    rw [hgrad1, hmult]

private lemma twoAsset_boundary_isMaxOn_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin 2 → ℝ} {X_min X_max c : Fin 2 → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hμ0 : expectedFeeAdjustedReturn P X c n 0 = 0)
    (hq00 : secondMomentFeeAdjustedReturn P X c n 0 0 = 0)
    (hq01 : secondMomentFeeAdjustedReturn P X c n 0 1 = 0)
    (hq10 : secondMomentFeeAdjustedReturn P X c n 1 0 = 0)
    (hle : secondMomentFeeAdjustedReturn P X c n 1 1 ≤
      expectedFeeAdjustedReturn P X c n 1) :
    IsMaxOn (fun K ↦ approxFreqELG P X K c n) (unitSimplex 2) (Pi.single 1 1) := by
  let w : Fin 2 → ℝ := Pi.single 1 1
  have hw : w ∈ unitSimplex 2 := single_mem_unitSimplex 1
  refine (isMaxOn_approxFreqELG_iff_kkt hn hX_meas hX_min hX_bnd hw).mpr ?_
  rw [isApproxLogOptimalKKT_iff_forall_le P X c n hw]
  have hw0 : w 0 = 0 := by simp [w]
  have hw1 : w 1 = 1 := by simp [w]
  have hgrad0 : approxGrad P X c n w 0 = 0 := by
    rw [approxGrad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hμ0, hq00, hq01]
    ring
  have hgrad1 : approxGrad P X c n w 1 =
      expectedFeeAdjustedReturn P X c n 1 - secondMomentFeeAdjustedReturn P X c n 1 1 := by
    rw [approxGrad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hq10, hw1]
    ring
  have hmult : approxMultiplier P X c n w =
      expectedFeeAdjustedReturn P X c n 1 - secondMomentFeeAdjustedReturn P X c n 1 1 := by
    rw [approxMultiplier_apply, dotProduct, Fin.sum_univ_two, hw0, hw1, hgrad0, hgrad1]
    ring
  intro i
  fin_cases i
  · change approxGrad P X c n w 0 ≤ approxMultiplier P X c n w
    rw [hgrad0, hmult]
    linarith
  · change approxGrad P X c n w 1 ≤ approxMultiplier P X c n w
    rw [hgrad1, hmult]

private lemma twoAsset_feeAdjusted_n1_zero (c₂ : ℝ) (ω : ℕ → Bool) :
    feeAdjustedReturn twoAssetReturn ![0, c₂] 1 0 ω = 0 := by
  rw [feeAdjustedReturn_apply, compoundReturn_apply, Finset.prod_range_one, twoAssetReturn_apply]
  simp

private lemma twoAsset_feeAdjusted_n1_one (c₂ : ℝ) (ω : ℕ → Bool) :
    feeAdjustedReturn twoAssetReturn ![0, c₂] 1 1 ω =
      (if ω 0 then (1 / 2 : ℝ) else -(1 / 2)) - c₂ := by
  rw [feeAdjustedReturn_apply, compoundReturn_apply, Finset.prod_range_one, twoAssetReturn_apply]
  simp

private lemma twoAsset_moments_n1 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₂ : ℝ) :
    expectedFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 1 0 = 0 ∧
      expectedFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 1 1 =
        p - 1 / 2 - c₂ ∧
      secondMomentFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 1 0 0 = 0 ∧
      secondMomentFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 1 0 1 = 0 ∧
      secondMomentFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 1 1 0 = 0 ∧
      secondMomentFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 1 1 1 =
        c₂ ^ 2 + c₂ - 2 * c₂ * p + 1 / 4 := by
  simp only [expectedFeeAdjustedReturn_apply, secondMomentFeeAdjustedReturn_apply,
    twoAsset_feeAdjusted_n1_zero, twoAsset_feeAdjusted_n1_one, zero_mul, mul_zero, integral_zero,
    true_and]
  refine ⟨?_, ?_⟩
  · rw [integral_iidBernoulli_eval0 hp0 hp1 (fun b ↦ (if b then (1 / 2 : ℝ) else -(1 / 2)) - c₂)]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  · rw [integral_iidBernoulli_eval0 hp0 hp1
      (fun b ↦ ((if b then (1 / 2 : ℝ) else -(1 / 2)) - c₂) *
        ((if b then (1 / 2 : ℝ) else -(1 / 2)) - c₂))]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

private lemma twoAsset_feeAdjusted_n2_zero (c₂ : ℝ) (ω : ℕ → Bool) :
    feeAdjustedReturn twoAssetReturn ![0, c₂] 2 0 ω = 0 := by
  rw [feeAdjustedReturn_apply, compoundReturn_apply, Finset.prod_range_succ,
    Finset.prod_range_one, twoAssetReturn_apply, twoAssetReturn_apply]
  simp

private lemma twoAsset_feeAdjusted_n2_one (c₂ : ℝ) (ω : ℕ → Bool) :
    feeAdjustedReturn twoAssetReturn ![0, c₂] 2 1 ω =
      (1 + if ω 0 then (1 / 2 : ℝ) else -(1 / 2)) *
        (1 + if ω 1 then (1 / 2 : ℝ) else -(1 / 2)) - 1 - c₂ := by
  rw [feeAdjustedReturn_apply, compoundReturn_apply, Finset.prod_range_succ,
    Finset.prod_range_one, twoAssetReturn_apply, twoAssetReturn_apply]
  simp

private lemma twoAsset_moments_n2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₂ : ℝ) :
    expectedFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 2 0 = 0 ∧
      expectedFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 2 1 =
        p ^ 2 + p - c₂ - 3 / 4 ∧
      secondMomentFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 2 0 0 = 0 ∧
      secondMomentFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 2 0 1 = 0 ∧
      secondMomentFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 2 1 0 = 0 ∧
      secondMomentFeeAdjustedReturn (iidBernoulliMeasure p) twoAssetReturn ![0, c₂] 2 1 1 =
        c₂ ^ 2 + 3 / 2 * c₂ + 2 * p ^ 2 - p - 2 * p ^ 2 * c₂ - 2 * p * c₂ + 9 / 16 := by
  simp only [expectedFeeAdjustedReturn_apply, secondMomentFeeAdjustedReturn_apply,
    twoAsset_feeAdjusted_n2_zero, twoAsset_feeAdjusted_n2_one, zero_mul, mul_zero, integral_zero,
    true_and]
  refine ⟨?_, ?_⟩
  · rw [integral_iidBernoulli_eval01 hp0 hp1 (fun b₀ b₁ ↦
      (1 + if b₀ then (1 / 2 : ℝ) else -(1 / 2)) *
        (1 + if b₁ then (1 / 2 : ℝ) else -(1 / 2)) - 1 - c₂)]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  · rw [integral_iidBernoulli_eval01 hp0 hp1 (fun b₀ b₁ ↦
      ((1 + if b₀ then (1 / 2 : ℝ) else -(1 / 2)) *
        (1 + if b₁ then (1 / 2 : ℝ) else -(1 / 2)) - 1 - c₂) *
      ((1 + if b₀ then (1 / 2 : ℝ) else -(1 / 2)) *
        (1 + if b₁ then (1 / 2 : ℝ) else -(1 / 2)) - 1 - c₂))]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

end PrivateHelpers

/-! ### Two-asset illustration: rebalancing period n = 1 -/

section TwoAssetCaseOne

/-- Closed-form interior approximate log-optimal weight vector for the two-asset market at
rebalancing period `n = 1` with risky transaction cost `c₂` and up-move probability `p`. -/
noncomputable def twoAssetApproxOptWeightOne (c₂ p : ℝ) : Fin 2 → ℝ :=
  ![1 - (-(4 * c₂ - 4 * p + 2)) / (4 * c₂ ^ 2 + 4 * c₂ - 8 * c₂ * p + 1),
    (-(4 * c₂ - 4 * p + 2)) / (4 * c₂ ^ 2 + 4 * c₂ - 8 * c₂ * p + 1)]

/-- Definitional unfolding of `twoAssetApproxOptWeightOne`. -/
theorem twoAssetApproxOptWeightOne_def (c₂ p : ℝ) :
    twoAssetApproxOptWeightOne c₂ p =
      ![1 - (-(4 * c₂ - 4 * p + 2)) / (4 * c₂ ^ 2 + 4 * c₂ - 8 * c₂ * p + 1),
        (-(4 * c₂ - 4 * p + 2)) / (4 * c₂ ^ 2 + 4 * c₂ - 8 * c₂ * p + 1)] :=
  rfl

/-- Coordinatewise evaluation of `twoAssetApproxOptWeightOne`. -/
@[simp, grind =]
theorem twoAssetApproxOptWeightOne_apply (c₂ p : ℝ) (i : Fin 2) :
    twoAssetApproxOptWeightOne c₂ p i =
      (![1 - (-(4 * c₂ - 4 * p + 2)) / (4 * c₂ ^ 2 + 4 * c₂ - 8 * c₂ * p + 1),
        (-(4 * c₂ - 4 * p + 2)) / (4 * c₂ ^ 2 + 4 * c₂ - 8 * c₂ * p + 1)] : Fin 2 → ℝ) i :=
  rfl

/-- Upper probability threshold `(4 * c₂ ^ 2 + 8 * c₂ + 3) / (4 + 8 * c₂)` at which the
approximate log-optimal risky weight at `n = 1` reaches `1`. -/
noncomputable def twoAssetApproxThresholdOne (c₂ : ℝ) : ℝ :=
  (4 * c₂ ^ 2 + 8 * c₂ + 3) / (4 + 8 * c₂)

/-- Definitional unfolding of `twoAssetApproxThresholdOne`. -/
theorem twoAssetApproxThresholdOne_def (c₂ : ℝ) :
    twoAssetApproxThresholdOne c₂ = (4 * c₂ ^ 2 + 8 * c₂ + 3) / (4 + 8 * c₂) :=
  rfl

/-- Exact Dominance Lemma probability threshold `3 / 4 + c₂ - c₂ ^ 2` at which full risky
investment `Pi.single 1 1` maximizes exact expected logarithmic growth at `n = 1`. -/
noncomputable def twoAssetExactThresholdOne (c₂ : ℝ) : ℝ :=
  3 / 4 + c₂ - c₂ ^ 2

/-- Definitional unfolding of `twoAssetExactThresholdOne`. -/
theorem twoAssetExactThresholdOne_def (c₂ : ℝ) :
    twoAssetExactThresholdOne c₂ = 3 / 4 + c₂ - c₂ ^ 2 :=
  rfl

/-- Interior approximate optimality at `n = 1`: when `0 ≤ c₂ < 1 / 2` and
`1 / 2 + c₂ < p ≤ twoAssetApproxThresholdOne c₂`, `twoAssetApproxOptWeightOne c₂ p` lies in
`unitSimplex 2` and maximizes `approxFreqELG` over `unitSimplex 2`. -/
theorem isMaxOn_twoAsset_approx_n1_interior {c₂ p : ℝ}
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1 / 2)
    (hp_low : 1 / 2 + c₂ < p) (hp_high : p ≤ twoAssetApproxThresholdOne c₂) :
    twoAssetApproxOptWeightOne c₂ p ∈ unitSimplex 2 ∧
      IsMaxOn (fun K ↦ approxFreqELG (iidBernoulliMeasure p) twoAssetReturn K ![0, c₂] 1)
        (unitSimplex 2) (twoAssetApproxOptWeightOne c₂ p) := by
  let num : ℝ := -(4 * c₂ - 4 * p + 2)
  let den : ℝ := 4 * c₂ ^ 2 + 4 * c₂ - 8 * c₂ * p + 1
  have hnum_pos : 0 < num := by dsimp [num]; linarith
  have h48_pos : 0 < 4 + 8 * c₂ := by linarith
  have hp_mul : p * (4 + 8 * c₂) ≤ 4 * c₂ ^ 2 + 8 * c₂ + 3 := by
    rw [twoAssetApproxThresholdOne_def] at hp_high
    exact (le_div_iff₀ h48_pos).mp hp_high
  have hnum_le_den : num ≤ den := by
    have hdiff : den - num = 4 * c₂ ^ 2 + 8 * c₂ + 3 - p * (4 + 8 * c₂) := by
      dsimp [num, den]
      ring
    linarith
  have hden_pos : 0 < den := lt_of_lt_of_le hnum_pos hnum_le_den
  have hdiv_nonneg : 0 ≤ num / den := div_nonneg hnum_pos.le hden_pos.le
  have hdiv_le_one : num / den ≤ 1 := (div_le_one hden_pos).mpr hnum_le_den
  have hw_mem : twoAssetApproxOptWeightOne c₂ p ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff, Fin.sum_univ_two]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp only [twoAssetApproxOptWeightOne_apply]
        exact sub_nonneg.mpr hdiv_le_one
      · simp only [twoAssetApproxOptWeightOne_apply]
        exact hdiv_nonneg
    · simp only [twoAssetApproxOptWeightOne_apply]
      dsimp
      ring
  have hp0 : 0 ≤ p := by linarith
  have hthresh_le : twoAssetApproxThresholdOne c₂ ≤ 1 := by
    rw [twoAssetApproxThresholdOne_def, div_le_one h48_pos]
    nlinarith
  have hp1 : p ≤ 1 := hp_high.trans hthresh_le
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure p) :=
    isProbabilityMeasure_iidBernoulliMeasure hp0 hp1
  obtain ⟨hμ0, hμ1, hq00, hq01, hq10, hq11⟩ := twoAsset_moments_n1 hp0 hp1 c₂
  refine ⟨hw_mem, twoAsset_interior_isMaxOn_approx le_rfl measurable_twoAssetReturn
    (fun i ↦ by fin_cases i <;> norm_num) (twoAsset_ae_bounds p)
    hw_mem hμ0 hq00 hq01 hq10 ?_⟩
  rw [hq11, hμ1, twoAssetApproxOptWeightOne_apply]
  dsimp
  calc (c₂ ^ 2 + c₂ - 2 * c₂ * p + 1 / 4) * (num / den)
      = (num / den) * (den / 4) := by
        rw [mul_comm]
        congr 1
        dsimp [den]
        ring
    _ = num / 4 := div_mul_div_cancel₀ hden_pos.ne'
    _ = p - 1 / 2 - c₂ := by
        dsimp [num]
        ring

/-- Boundary approximate optimality at `n = 1`: when `0 ≤ c₂ < 1 / 2` and
`twoAssetApproxThresholdOne c₂ ≤ p ≤ 1`, the full risky allocation `Pi.single 1 1` maximizes
`approxFreqELG` over `unitSimplex 2`. -/
theorem isMaxOn_twoAsset_approx_n1_boundary {c₂ p : ℝ}
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1 / 2)
    (hp_low : twoAssetApproxThresholdOne c₂ ≤ p) (hp_high : p ≤ 1) :
    IsMaxOn (fun K ↦ approxFreqELG (iidBernoulliMeasure p) twoAssetReturn K ![0, c₂] 1)
      (unitSimplex 2) (Pi.single 1 1) := by
  have h48_pos : 0 < 4 + 8 * c₂ := by
    rw [show (4 : ℝ) + 8 * c₂ = 8 * (1 / 2 - c₂) + 16 * c₂ by ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sub_pos.mpr hc₂1))
      (mul_nonneg (by norm_num) hc₂0)
  have hthresh_pos : 0 < twoAssetApproxThresholdOne c₂ := by
    rw [twoAssetApproxThresholdOne_def]
    positivity
  have hp0 : 0 ≤ p := hthresh_pos.le.trans hp_low
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure p) :=
    isProbabilityMeasure_iidBernoulliMeasure hp0 hp_high
  obtain ⟨hμ0, hμ1, hq00, hq01, hq10, hq11⟩ := twoAsset_moments_n1 hp0 hp_high c₂
  refine twoAsset_boundary_isMaxOn_approx le_rfl measurable_twoAssetReturn
    (fun i ↦ by fin_cases i <;> norm_num) (twoAsset_ae_bounds p)
    hμ0 hq00 hq01 hq10 ?_
  rw [hq11, hμ1]
  rw [twoAssetApproxThresholdOne_def] at hp_low
  have hp_mul : 4 * c₂ ^ 2 + 8 * c₂ + 3 ≤ p * (4 + 8 * c₂) := (div_le_iff₀ h48_pos).mp hp_low
  linarith

/-- Exact Dominance Lemma optimality at `n = 1`: when `0 ≤ c₂ < 1 / 2` and
`twoAssetExactThresholdOne c₂ ≤ p ≤ 1`, the full risky allocation `Pi.single 1 1` maximizes
`reducedFreqELG` over `unitSimplex 2`. -/
theorem isMaxOn_twoAsset_exact_n1_dominance {c₂ p : ℝ}
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1 / 2)
    (hp_low : twoAssetExactThresholdOne c₂ ≤ p) (hp_high : p ≤ 1) :
    IsMaxOn (fun K ↦ reducedFreqELG (iidBernoulliMeasure p) twoAssetReturn K ![0, c₂] 1)
      (unitSimplex 2) (Pi.single 1 1) := by
  have hexact_pos : 0 < twoAssetExactThresholdOne c₂ := by
    rw [twoAssetExactThresholdOne_def]
    nlinarith
  have hp0 : 0 ≤ p := hexact_pos.le.trans hp_low
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure p) :=
    isProbabilityMeasure_iidBernoulliMeasure hp0 hp_high
  let X_min : Fin 2 → ℝ := ![0, -(1 / 2)]
  have hX_min : ∀ i, -1 < X_min i := by
    intro i
    fin_cases i <;> norm_num [X_min]
  have hsurv : ∀ i, 0 < (1 + X_min i) ^ 1 - (![0, c₂] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · norm_num [X_min]
    · change 0 < (1 + (-(1 / 2) : ℝ)) ^ 1 - c₂
      linarith
  refine dominance_with_costs le_rfl measurable_twoAssetReturn hX_min (twoAsset_ae_bounds p)
    hsurv ?_
  intro i hij
  fin_cases i
  · change ∫ ω, feeAdjustedGrossReturn twoAssetReturn ![0, c₂] 1 0 ω /
        feeAdjustedGrossReturn twoAssetReturn ![0, c₂] 1 1 ω ∂(iidBernoulliMeasure p) ≤ 1
    have hratio : ∀ ω : ℕ → Bool,
        feeAdjustedGrossReturn twoAssetReturn ![0, c₂] 1 0 ω /
          feeAdjustedGrossReturn twoAssetReturn ![0, c₂] 1 1 ω =
        (fun b : Bool ↦ 1 / (if b then (3 / 2 : ℝ) - c₂ else 1 / 2 - c₂)) (ω 0) := by
      intro ω
      rw [feeAdjustedGrossReturn_apply, feeAdjustedGrossReturn_apply,
        twoAsset_feeAdjusted_n1_zero, twoAsset_feeAdjusted_n1_one]
      by_cases h0 : ω 0 <;> simp [h0] <;> ring
    rw [integral_congr_ae (Eventually.of_forall hratio),
      integral_iidBernoulli_eval0 hp0 hp_high
        (fun b : Bool ↦ 1 / (if b then (3 / 2 : ℝ) - c₂ else 1 / 2 - c₂))]
    dsimp
    set d₁ : ℝ := 3 / 2 - c₂
    set d₂ : ℝ := 1 / 2 - c₂
    have hd1 : 0 < d₁ := by dsimp [d₁]; linarith
    have hd2 : 0 < d₂ := by dsimp [d₂]; linarith
    rw [twoAssetExactThresholdOne_def] at hp_low
    rw [← sub_nonneg]
    have hid : 1 - (p * (1 / d₁) + (1 - p) * (1 / d₂)) =
        (p - (3 / 4 + c₂ - c₂ ^ 2)) / (d₁ * d₂) := by
      rw [eq_div_iff (mul_pos hd1 hd2).ne']
      calc (1 - (p * (1 / d₁) + (1 - p) * (1 / d₂))) * (d₁ * d₂)
          = d₁ * d₂ - p * ((1 / d₁) * d₁) * d₂ - (1 - p) * ((1 / d₂) * d₂) * d₁ := by ring
        _ = d₁ * d₂ - p * 1 * d₂ - (1 - p) * 1 * d₁ := by
            rw [one_div_mul_cancel hd1.ne', one_div_mul_cancel hd2.ne']
        _ = p - (3 / 4 + c₂ - c₂ ^ 2) := by
            dsimp [d₁, d₂]
            ring
    rw [hid]
    exact div_nonneg (sub_nonneg.mpr hp_low) (mul_pos hd1 hd2).le
  · exact absurd rfl hij

/-- Zero-cost Kelly specialization at `n = 1`: when `c₂ = 0`, both the approximate and exact
thresholds equal `3 / 4`, and the risky weight equals `2 * (2 * p - 1)`. -/
theorem twoAsset_n1_zero_cost_kelly (p : ℝ) :
    twoAssetApproxThresholdOne 0 = 3 / 4 ∧
      twoAssetExactThresholdOne 0 = 3 / 4 ∧
      twoAssetApproxOptWeightOne 0 p 1 = 2 * (2 * p - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [twoAssetApproxThresholdOne_def]
  · norm_num [twoAssetExactThresholdOne_def]
  · rw [twoAssetApproxOptWeightOne_apply]
    dsimp
    ring

/-- Closed-form interior exact log-optimal weight vector for the two-asset market at rebalancing
period `n = 1` with risky transaction cost `c₂` and up-move probability `p`. -/
noncomputable def twoAssetExactOptWeightOne (c₂ p : ℝ) : Fin 2 → ℝ :=
  ![1 - (p - 1 / 2 - c₂) / (1 / 4 - c₂ ^ 2), (p - 1 / 2 - c₂) / (1 / 4 - c₂ ^ 2)]

/-- Definitional unfolding of `twoAssetExactOptWeightOne`. -/
theorem twoAssetExactOptWeightOne_def (c₂ p : ℝ) :
    twoAssetExactOptWeightOne c₂ p =
      ![1 - (p - 1 / 2 - c₂) / (1 / 4 - c₂ ^ 2), (p - 1 / 2 - c₂) / (1 / 4 - c₂ ^ 2)] :=
  rfl

/-- Coordinatewise evaluation of `twoAssetExactOptWeightOne`. -/
@[simp, grind =]
theorem twoAssetExactOptWeightOne_apply (c₂ p : ℝ) (i : Fin 2) :
    twoAssetExactOptWeightOne c₂ p i =
      (![1 - (p - 1 / 2 - c₂) / (1 / 4 - c₂ ^ 2),
        (p - 1 / 2 - c₂) / (1 / 4 - c₂ ^ 2)] : Fin 2 → ℝ) i :=
  rfl

/-- Interior exact log-optimality at `n = 1`: when `0 ≤ c₂ < 1 / 2` and
`1 / 2 + c₂ < p ≤ twoAssetExactThresholdOne c₂`, `twoAssetExactOptWeightOne c₂ p` lies in
`unitSimplex 2` and maximizes `reducedFreqELG` over `unitSimplex 2`. -/
theorem isMaxOn_twoAsset_exact_n1_interior {c₂ p : ℝ}
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1 / 2)
    (hp_low : 1 / 2 + c₂ < p) (hp_high : p ≤ twoAssetExactThresholdOne c₂) :
    twoAssetExactOptWeightOne c₂ p ∈ unitSimplex 2 ∧
      IsMaxOn (fun K ↦ reducedFreqELG (iidBernoulliMeasure p) twoAssetReturn K ![0, c₂] 1)
        (unitSimplex 2) (twoAssetExactOptWeightOne c₂ p) := by
  let wStar : Fin 2 → ℝ := twoAssetExactOptWeightOne c₂ p
  have hc₂_sub_pos : 0 < 1 / 2 - c₂ := sub_pos.mpr hc₂1
  have hc₂_add_pos : 0 < 1 / 2 + c₂ := by linarith
  have hden_pos : 0 < (1 / 4 : ℝ) - c₂ ^ 2 := by nlinarith
  have hthresh_eq : twoAssetExactThresholdOne c₂ = 3 / 4 + c₂ - c₂ ^ 2 :=
    twoAssetExactThresholdOne_def c₂
  have hw1_nonneg : 0 ≤ (p - 1 / 2 - c₂) / (1 / 4 - c₂ ^ 2) :=
    div_nonneg (by linarith) hden_pos.le
  have hw1_le_one : (p - 1 / 2 - c₂) / (1 / 4 - c₂ ^ 2) ≤ 1 :=
    (div_le_one hden_pos).mpr (by linarith)
  have hwStar_mem : wStar ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff, Fin.sum_univ_two]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp only [wStar, twoAssetExactOptWeightOne_apply]
        exact sub_nonneg.mpr hw1_le_one
      · simp only [wStar, twoAssetExactOptWeightOne_apply]
        exact hw1_nonneg
    · simp only [wStar, twoAssetExactOptWeightOne_apply]
      dsimp
      ring
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by
    have hsq : 0 < (1 / 2 - c₂) ^ 2 := sq_pos_of_pos hc₂_sub_pos
    linarith
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure p) :=
    isProbabilityMeasure_iidBernoulliMeasure hp_pos.le (by linarith)
  let X_min : Fin 2 → ℝ := ![0, -(1 / 2)]
  have hX_min : ∀ i, -1 < X_min i := fun i ↦ by fin_cases i <;> norm_num [X_min]
  have hsurv : ∀ i, 0 < (1 + X_min i) ^ 1 - (![0, c₂] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · norm_num [X_min]
    · change 0 < (1 + (-(1 / 2) : ℝ)) ^ 1 - c₂
      linarith
  let R := feeAdjustedGrossReturn twoAssetReturn ![0, c₂] 1
  have hadm : ∀ K ∈ unitSimplex 2,
      ProbabilityTheory.IsAdmissibleKellyPortfolio (iidBernoulliMeasure p) R K :=
    fun K hK ↦ integrableLogGrowth_feeAdjusted_of_bounded_pos (by decide : 0 < 2)
      measurable_twoAssetReturn hX_min (twoAsset_ae_bounds p) hsurv hK
  have hR0 : ∀ ω, R 0 ω = 1 := fun ω ↦ by
    dsimp only [R]
    rw [feeAdjustedGrossReturn_apply, twoAsset_feeAdjusted_n1_zero, add_zero]
  have hR1 : ∀ ω, R 1 ω = if ω 0 then 3 / 2 - c₂ else 1 / 2 - c₂ := fun ω ↦ by
    dsimp only [R]
    rw [feeAdjustedGrossReturn_apply, twoAsset_feeAdjusted_n1_one]
    by_cases h0 : ω 0 <;> simp [h0] <;> ring
  have hport : ∀ ω, ProbabilityTheory.portfolioGrossReturn wStar R ω =
      if ω 0 then p / (1 / 2 + c₂) else (1 - p) / (1 / 2 - c₂) := by
    intro ω
    rw [ProbabilityTheory.portfolioGrossReturn_apply, Fin.sum_univ_two, hR0 ω, hR1 ω]
    simp only [wStar, twoAssetExactOptWeightOne_apply]
    dsimp
    set q : ℝ := (p - 1 / 2 - c₂) / (1 / 4 - c₂ ^ 2)
    have hq_eq : q = (p - 1 / 2 - c₂) / ((1 / 2 - c₂) * (1 / 2 + c₂)) := by
      dsimp only [q]
      rw [show (1 / 4 : ℝ) - c₂ ^ 2 = (1 / 2 - c₂) * (1 / 2 + c₂) by ring]
    by_cases h0 : ω 0
    · simp only [h0, ↓reduceIte]
      have hq_mul : q * (1 / 2 - c₂) = (p - 1 / 2 - c₂) / (1 / 2 + c₂) := by
        rw [hq_eq, div_mul_eq_mul_div, mul_comm (1 / 2 - c₂) (1 / 2 + c₂),
          mul_div_mul_right _ _ hc₂_sub_pos.ne']
      rw [show (1 - q) * 1 + q * (3 / 2 - c₂) = 1 + q * (1 / 2 - c₂) by ring, hq_mul,
        one_add_div hc₂_add_pos.ne']
      ring_nf
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hq_mul : q * (1 / 2 + c₂) = (p - 1 / 2 - c₂) / (1 / 2 - c₂) := by
        rw [hq_eq, div_mul_eq_mul_div, mul_div_mul_right _ _ hc₂_add_pos.ne']
      rw [show (1 - q) * 1 + q * (1 / 2 - c₂) = 1 - q * (1 / 2 + c₂) by ring, hq_mul,
        one_sub_div hc₂_sub_pos.ne']
      ring_nf
  let g : Fin 2 → Bool → ℝ := fun i b ↦
    (if i = 0 then 1 else if b then 3 / 2 - c₂ else 1 / 2 - c₂) /
      (if b then p / (1 / 2 + c₂) else (1 - p) / (1 / 2 - c₂))
  have hratio_eq : ∀ i ω,
      R i ω / ProbabilityTheory.portfolioGrossReturn wStar R ω = g i (ω 0) := by
    intro i ω
    fin_cases i
    · change R 0 ω / ProbabilityTheory.portfolioGrossReturn wStar R ω = g 0 (ω 0)
      rw [hR0 ω, hport ω]
      simp [g]
    · change R 1 ω / ProbabilityTheory.portfolioGrossReturn wStar R ω = g 1 (ω 0)
      rw [hR1 ω, hport ω]
      simp [g]
  have h_div : ∀ i : Fin 2, Integrable
      (fun ω ↦ R i ω / ProbabilityTheory.portfolioGrossReturn wStar R ω)
      (iidBernoulliMeasure p) := by
    intro i
    simp_rw [hratio_eq i]
    have hmeas : AEStronglyMeasurable (fun ω : ℕ → Bool ↦ g i (ω 0))
        (iidBernoulliMeasure p) :=
      ((Measurable.of_discrete (f := g i)).comp (measurable_pi_apply 0)).aestronglyMeasurable
    refine (integrable_const (max |g i true| |g i false|)).mono' hmeas ?_
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    cases ω 0
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hint_eq : ∀ i : Fin 2,
      ∫ ω, R i ω / ProbabilityTheory.portfolioGrossReturn wStar R ω
        ∂(iidBernoulliMeasure p) = 1 := by
    intro i
    simp_rw [hratio_eq i]
    rw [integral_iidBernoulli_eval0 hp_pos.le (by linarith) (g i)]
    fin_cases i
    · change p * (1 / (p / (1 / 2 + c₂))) + (1 - p) * (1 / ((1 - p) / (1 / 2 - c₂))) = 1
      rw [one_div_div, one_div_div, mul_div_cancel₀ _ hp_pos.ne', mul_div_cancel₀ _ h1p_pos.ne']
      ring
    · change p * ((3 / 2 - c₂) / (p / (1 / 2 + c₂))) +
          (1 - p) * ((1 / 2 - c₂) / ((1 - p) / (1 / 2 - c₂))) = 1
      rw [div_div_eq_mul_div, div_div_eq_mul_div,
        mul_div_cancel₀ _ hp_pos.ne', mul_div_cancel₀ _ h1p_pos.ne']
      ring
  refine ⟨hwStar_mem, fun K hK ↦ ?_⟩
  have hsub := ProbabilityTheory.admissible_expectedLogGrowth_sub_le_integral_div_sub_one
    (hadm K hK) (hadm wStar hwStar_mem) h_div
  have hsum : (∑ i : Fin 2, K i *
      ∫ ω, R i ω / ProbabilityTheory.portfolioGrossReturn wStar R ω
        ∂(iidBernoulliMeasure p)) = 1 := by
    simp_rw [hint_eq, mul_one]
    exact sum_eq_one_of_mem_unitSimplex hK
  rw [Set.mem_ofPred_eq]
  dsimp only
  rw [reducedFreqELG_def, reducedFreqELG_def]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Zero-cost interior Kelly optimality at `n = 1`: when `1 / 2 < p ≤ 3 / 4`, the Kelly portfolio
`![1 - 2 * (2 * p - 1), 2 * (2 * p - 1)]` lies in `unitSimplex 2` and maximizes `reducedFreqELG`
over `unitSimplex 2`. -/
theorem isMaxOn_twoAsset_exact_n1_zero_cost_kelly_interior {p : ℝ}
    (hp_low : 1 / 2 < p) (hp_high : p ≤ 3 / 4) :
    (![1 - 2 * (2 * p - 1), 2 * (2 * p - 1)] : Fin 2 → ℝ) ∈ unitSimplex 2 ∧
      IsMaxOn (fun K ↦ reducedFreqELG (iidBernoulliMeasure p) twoAssetReturn K ![0, 0] 1)
        (unitSimplex 2) ![1 - 2 * (2 * p - 1), 2 * (2 * p - 1)] := by
  have hw_eq : twoAssetExactOptWeightOne 0 p = ![1 - 2 * (2 * p - 1), 2 * (2 * p - 1)] := by
    ext i
    fin_cases i <;> simp [twoAssetExactOptWeightOne_apply] <;> ring
  have hmax := isMaxOn_twoAsset_exact_n1_interior (le_rfl : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 + (0 : ℝ) < p)
    (by rw [twoAssetExactThresholdOne_def]; linarith)
  rwa [hw_eq] at hmax

/-- Zero-cost boundary Kelly optimality at `n = 1`: when `3 / 4 ≤ p ≤ 1`, full risky investment
`Pi.single 1 1` maximizes `reducedFreqELG` over `unitSimplex 2`. -/
theorem isMaxOn_twoAsset_exact_n1_zero_cost_kelly_boundary {p : ℝ}
    (hp_low : 3 / 4 ≤ p) (hp_high : p ≤ 1) :
    IsMaxOn (fun K ↦ reducedFreqELG (iidBernoulliMeasure p) twoAssetReturn K ![0, 0] 1)
      (unitSimplex 2) (Pi.single 1 1) :=
  isMaxOn_twoAsset_exact_n1_dominance (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [twoAssetExactThresholdOne_def]; linarith) hp_high

end TwoAssetCaseOne

/-! ### Two-asset illustration: rebalancing period n = 2 -/

section TwoAssetCaseTwo

/-- Closed-form interior approximate log-optimal weight vector for the two-asset market at
rebalancing period `n = 2` with risky transaction cost `c₂` and up-move probability `p`. -/
noncomputable def twoAssetApproxOptWeightTwo (c₂ p : ℝ) : Fin 2 → ℝ :=
  ![1 - (16 * p ^ 2 + 16 * p - 16 * c₂ - 12) /
      (16 * c₂ ^ 2 + 24 * c₂ + 32 * p ^ 2 - 16 * p - 32 * p ^ 2 * c₂ - 32 * p * c₂ + 9),
    (16 * p ^ 2 + 16 * p - 16 * c₂ - 12) /
      (16 * c₂ ^ 2 + 24 * c₂ + 32 * p ^ 2 - 16 * p - 32 * p ^ 2 * c₂ - 32 * p * c₂ + 9)]

/-- Definitional unfolding of `twoAssetApproxOptWeightTwo`. -/
theorem twoAssetApproxOptWeightTwo_def (c₂ p : ℝ) :
    twoAssetApproxOptWeightTwo c₂ p =
      ![1 - (16 * p ^ 2 + 16 * p - 16 * c₂ - 12) /
          (16 * c₂ ^ 2 + 24 * c₂ + 32 * p ^ 2 - 16 * p - 32 * p ^ 2 * c₂ - 32 * p * c₂ + 9),
        (16 * p ^ 2 + 16 * p - 16 * c₂ - 12) /
          (16 * c₂ ^ 2 + 24 * c₂ + 32 * p ^ 2 - 16 * p - 32 * p ^ 2 * c₂ - 32 * p * c₂ + 9)] :=
  rfl

/-- Coordinatewise evaluation of `twoAssetApproxOptWeightTwo`. -/
@[simp, grind =]
theorem twoAssetApproxOptWeightTwo_apply (c₂ p : ℝ) (i : Fin 2) :
    twoAssetApproxOptWeightTwo c₂ p i =
      (![1 - (16 * p ^ 2 + 16 * p - 16 * c₂ - 12) /
          (16 * c₂ ^ 2 + 24 * c₂ + 32 * p ^ 2 - 16 * p - 32 * p ^ 2 * c₂ - 32 * p * c₂ + 9),
        (16 * p ^ 2 + 16 * p - 16 * c₂ - 12) /
          (16 * c₂ ^ 2 + 24 * c₂ + 32 * p ^ 2 - 16 * p - 32 * p ^ 2 * c₂ -
            32 * p * c₂ + 9)] : Fin 2 → ℝ) i :=
  rfl

/-- Quartic discriminant polynomial
`-256 * c₂ ^ 4 + 384 * c₂ ^ 3 + 640 * c₂ ^ 2 - 504 * c₂ + 81` governing the Dominance Lemma
threshold at `n = 2`. -/
noncomputable def twoAssetDominanceDiscriminantTwo (c₂ : ℝ) : ℝ :=
  -256 * c₂ ^ 4 + 384 * c₂ ^ 3 + 640 * c₂ ^ 2 - 504 * c₂ + 81

/-- Definitional unfolding of `twoAssetDominanceDiscriminantTwo`. -/
theorem twoAssetDominanceDiscriminantTwo_def (c₂ : ℝ) :
    twoAssetDominanceDiscriminantTwo c₂ =
      -256 * c₂ ^ 4 + 384 * c₂ ^ 3 + 640 * c₂ ^ 2 - 504 * c₂ + 81 :=
  rfl

/-- Exact Dominance Lemma probability threshold at `n = 2` above which full risky allocation
`Pi.single 1 1` maximizes `reducedFreqELG`. -/
noncomputable def twoAssetDominanceThresholdTwo (c₂ : ℝ) : ℝ :=
  -(4 * c₂ - 9) / (8 * c₂ + 6) -
    (1 / 4 : ℝ) * (Real.sqrt (twoAssetDominanceDiscriminantTwo c₂) / (4 * c₂ + 3))

/-- Definitional unfolding of `twoAssetDominanceThresholdTwo`. -/
theorem twoAssetDominanceThresholdTwo_def (c₂ : ℝ) :
    twoAssetDominanceThresholdTwo c₂ =
      -(4 * c₂ - 9) / (8 * c₂ + 6) -
        (1 / 4 : ℝ) * (Real.sqrt (twoAssetDominanceDiscriminantTwo c₂) / (4 * c₂ + 3)) :=
  rfl

/-- Interior approximate optimality at `n = 2`: for all `0 ≤ c₂ < 1 / 4` and
`1 / 2 + c₂ < p ≤ 1`, `twoAssetApproxOptWeightTwo c₂ p` lies strictly in `unitSimplex 2` and
maximizes `approxFreqELG` over `unitSimplex 2`. -/
theorem isMaxOn_twoAsset_approx_n2_interior {c₂ p : ℝ}
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1 / 4)
    (hp_low : 1 / 2 + c₂ < p) (hp_high : p ≤ 1) :
    twoAssetApproxOptWeightTwo c₂ p ∈ unitSimplex 2 ∧
      IsMaxOn (fun K ↦ approxFreqELG (iidBernoulliMeasure p) twoAssetReturn K ![0, c₂] 2)
        (unitSimplex 2) (twoAssetApproxOptWeightTwo c₂ p) := by
  let num : ℝ := 16 * p ^ 2 + 16 * p - 16 * c₂ - 12
  let den : ℝ :=
    16 * c₂ ^ 2 + 24 * c₂ + 32 * p ^ 2 - 16 * p - 32 * p ^ 2 * c₂ - 32 * p * c₂ + 9
  have hp0 : 0 ≤ p := by linarith
  have hnum_pos : 0 < num := by
    have hnum_eq : num = 16 * (p - (1 / 2 + c₂)) * (p + 3 / 2 + c₂) + 16 * c₂ * (1 + c₂) := by
      dsimp [num]
      ring
    have h1 : 0 < 16 * (p - (1 / 2 + c₂)) * (p + 3 / 2 + c₂) := by nlinarith
    have h2 : 0 ≤ 16 * c₂ * (1 + c₂) := by positivity
    linarith
  have hden_sub_num_pos : 0 < den - num := by
    have hdiff_eq : den - num =
        (1 - 4 * c₂) * (5 - 4 * c₂) + 16 * (1 - p) ^ 2 + 32 * c₂ * (1 - p) * (p + 2) := by
      dsimp [num, den]
      ring
    have h1 : 0 < (1 - 4 * c₂) * (5 - 4 * c₂) := by nlinarith
    have h2 : 0 ≤ 16 * (1 - p) ^ 2 := by positivity
    have h3 : 0 ≤ 32 * c₂ * (1 - p) * (p + 2) := by
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_high
      have hp2 : 0 ≤ p + 2 := by linarith
      positivity
    linarith
  have hnum_le_den : num ≤ den := by linarith
  have hden_pos : 0 < den := lt_of_lt_of_le hnum_pos hnum_le_den
  have hw_mem : twoAssetApproxOptWeightTwo c₂ p ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff, Fin.sum_univ_two]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp only [twoAssetApproxOptWeightTwo_apply]
        exact sub_nonneg.mpr ((div_le_one hden_pos).mpr hnum_le_den)
      · simp only [twoAssetApproxOptWeightTwo_apply]
        exact div_nonneg hnum_pos.le hden_pos.le
    · simp only [twoAssetApproxOptWeightTwo_apply]
      dsimp
      ring
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure p) :=
    isProbabilityMeasure_iidBernoulliMeasure hp0 hp_high
  obtain ⟨hμ0, hμ1, hq00, hq01, hq10, hq11⟩ := twoAsset_moments_n2 hp0 hp_high c₂
  refine ⟨hw_mem, twoAsset_interior_isMaxOn_approx (by decide : 1 ≤ 2) measurable_twoAssetReturn
    (fun i ↦ by fin_cases i <;> norm_num) (twoAsset_ae_bounds p)
    hw_mem hμ0 hq00 hq01 hq10 ?_⟩
  rw [hq11, hμ1, twoAssetApproxOptWeightTwo_apply]
  dsimp
  calc (c₂ ^ 2 + 3 / 2 * c₂ + 2 * p ^ 2 - p - 2 * p ^ 2 * c₂ - 2 * p * c₂ + 9 / 16) *
        (num / den)
      = (num / den) * (den / 16) := by
        rw [mul_comm]
        congr 1
        dsimp [den]
        ring
    _ = num / 16 := div_mul_div_cancel₀ hden_pos.ne'
    _ = p ^ 2 + p - c₂ - 3 / 4 := by
        dsimp [num]
        ring

/-- Exact Dominance Lemma optimality at `n = 2`: when `0 ≤ c₂ < 1 / 4` and
`twoAssetDominanceThresholdTwo c₂ ≤ p ≤ 1`, full risky investment `Pi.single 1 1` maximizes
`reducedFreqELG` over `unitSimplex 2`. -/
theorem isMaxOn_twoAsset_exact_n2_dominance {c₂ p : ℝ}
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1 / 4)
    (hp_low : twoAssetDominanceThresholdTwo c₂ ≤ p) (hp_high : p ≤ 1) :
    IsMaxOn (fun K ↦ reducedFreqELG (iidBernoulliMeasure p) twoAssetReturn K ![0, c₂] 2)
      (unitSimplex 2) (Pi.single 1 1) := by
  set Δ : ℝ := twoAssetDominanceDiscriminantTwo c₂
  have hΔ_nonneg : 0 ≤ Δ := by
    have hΔ_eq : Δ = (1 - 4 * c₂) *
        (64 * c₂ ^ 3 + 5 * (1 - 4 * c₂) * (1 + 4 * c₂) + 45 * (1 - 4 * c₂) + 31) := by
      dsimp only [Δ]
      rw [twoAssetDominanceDiscriminantTwo_def]
      ring
    have h1 : 0 ≤ 1 - 4 * c₂ := by linarith
    have h2 : 0 ≤ 1 + 4 * c₂ := by linarith
    rw [hΔ_eq]
    positivity
  have hsqrt_le : Real.sqrt Δ ≤ 2 * (9 - 4 * c₂) := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hgap : (2 * (9 - 4 * c₂)) ^ 2 - Δ =
        (4 * c₂ + 3) ^ 2 * (9 - 4 * c₂) * (3 - 4 * c₂) := by
      dsimp only [Δ]
      rw [twoAssetDominanceDiscriminantTwo_def]
      ring
    have ha : 0 ≤ 9 - 4 * c₂ := by linarith
    have hb : 0 ≤ 3 - 4 * c₂ := by linarith
    have hgap_nonneg : 0 ≤ (2 * (9 - 4 * c₂)) ^ 2 - Δ := by rw [hgap]; positivity
    linarith
  have hthresh_nonneg : 0 ≤ twoAssetDominanceThresholdTwo c₂ := by
    rw [twoAssetDominanceThresholdTwo_def]
    have h43 : 0 < 4 * c₂ + 3 := by linarith
    have hid : -(4 * c₂ - 9) / (8 * c₂ + 6) - (1 / 4 : ℝ) * (Real.sqrt Δ / (4 * c₂ + 3)) =
        (2 * (9 - 4 * c₂) - Real.sqrt Δ) / (4 * (4 * c₂ + 3)) := by
      field_simp [h43.ne']
      ring
    rw [hid]
    exact div_nonneg (sub_nonneg.mpr hsqrt_le) (by positivity)
  have hp0 : 0 ≤ p := hthresh_nonneg.trans hp_low
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure p) :=
    isProbabilityMeasure_iidBernoulliMeasure hp0 hp_high
  let X_min : Fin 2 → ℝ := ![0, -(1 / 2)]
  have hX_min : ∀ i, -1 < X_min i := by
    intro i
    fin_cases i <;> norm_num [X_min]
  have hsurv : ∀ i, 0 < (1 + X_min i) ^ 2 - (![0, c₂] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · norm_num [X_min]
    · change 0 < (1 + (-(1 / 2) : ℝ)) ^ 2 - c₂
      linarith
  refine dominance_with_costs (by decide : 1 ≤ 2) measurable_twoAssetReturn hX_min
    (twoAsset_ae_bounds p) hsurv ?_
  intro i hij
  fin_cases i
  · change ∫ ω, feeAdjustedGrossReturn twoAssetReturn ![0, c₂] 2 0 ω /
        feeAdjustedGrossReturn twoAssetReturn ![0, c₂] 2 1 ω ∂(iidBernoulliMeasure p) ≤ 1
    have hratio : ∀ ω : ℕ → Bool,
        feeAdjustedGrossReturn twoAssetReturn ![0, c₂] 2 0 ω /
          feeAdjustedGrossReturn twoAssetReturn ![0, c₂] 2 1 ω =
        (fun b₀ b₁ : Bool ↦ 1 / ((1 + if b₀ then (1 / 2 : ℝ) else -(1 / 2)) *
          (1 + if b₁ then (1 / 2 : ℝ) else -(1 / 2)) - c₂)) (ω 0) (ω 1) := by
      intro ω
      rw [feeAdjustedGrossReturn_apply, feeAdjustedGrossReturn_apply,
        twoAsset_feeAdjusted_n2_zero, twoAsset_feeAdjusted_n2_one]
      by_cases h0 : ω 0 <;> by_cases h1 : ω 1 <;> simp [h0, h1] <;> ring
    rw [integral_congr_ae (Eventually.of_forall hratio),
      integral_iidBernoulli_eval01 hp0 hp_high
        (fun b₀ b₁ : Bool ↦ 1 / ((1 + if b₀ then (1 / 2 : ℝ) else -(1 / 2)) *
          (1 + if b₁ then (1 / 2 : ℝ) else -(1 / 2)) - c₂))]
    dsimp
    set a₁ : ℝ := 9 / 4 - c₂
    set a₂ : ℝ := 3 / 4 - c₂
    set a₄ : ℝ := 1 / 4 - c₂
    have ha1 : 0 < a₁ := by dsimp [a₁]; linarith
    have ha2 : 0 < a₂ := by dsimp [a₂]; linarith
    have ha4 : 0 < a₄ := by dsimp [a₄]; linarith
    set s : ℝ := Real.sqrt Δ
    set pPlus : ℝ := -(4 * c₂ - 9) / (8 * c₂ + 6) + (1 / 4 : ℝ) * (s / (4 * c₂ + 3))
    have hs_sq : s ^ 2 = -256 * c₂ ^ 4 + 384 * c₂ ^ 3 + 640 * c₂ ^ 2 - 504 * c₂ + 81 := by
      simpa [s, Δ, twoAssetDominanceDiscriminantTwo_def] using Real.sq_sqrt hΔ_nonneg
    have h43 : (4 * c₂ + 3 : ℝ) ≠ 0 := by linarith
    have h86 : (8 * c₂ + 6 : ℝ) ≠ 0 := by linarith
    have hquad_step :
        16 * (4 * c₂ + 3) * (p - twoAssetDominanceThresholdTwo c₂) * (pPlus - p) =
        s ^ 2 / (4 * c₂ + 3) - (16 * (4 * c₂ + 3) * p ^ 2 + 16 * (4 * c₂ - 9) * p +
          4 * (4 * c₂ - 9) ^ 2 / (4 * c₂ + 3)) := by
      rw [twoAssetDominanceThresholdTwo_def]
      dsimp only [pPlus, s, Δ]
      field_simp [h43, h86]
      ring
    have hpoly_eq :
        s ^ 2 / (4 * c₂ + 3) - (16 * (4 * c₂ + 3) * p ^ 2 + 16 * (4 * c₂ - 9) * p +
          4 * (4 * c₂ - 9) ^ 2 / (4 * c₂ + 3)) =
        64 * (a₁ * a₂ * a₄ -
          (p ^ 2 * (a₂ * a₄) + 2 * p * (1 - p) * (a₁ * a₄) + (1 - p) ^ 2 * (a₁ * a₂))) := by
      calc s ^ 2 / (4 * c₂ + 3) - (16 * (4 * c₂ + 3) * p ^ 2 + 16 * (4 * c₂ - 9) * p +
            4 * (4 * c₂ - 9) ^ 2 / (4 * c₂ + 3))
          = (s ^ 2 - (16 * (4 * c₂ + 3) ^ 2 * p ^ 2 + 16 * (4 * c₂ + 3) * (4 * c₂ - 9) * p +
              4 * (4 * c₂ - 9) ^ 2)) / (4 * c₂ + 3) := by
            rw [eq_div_iff h43]
            have h1 : (s ^ 2 / (4 * c₂ + 3)) * (4 * c₂ + 3) = s ^ 2 :=
              div_mul_cancel₀ _ h43
            have h2 : (4 * (4 * c₂ - 9) ^ 2 / (4 * c₂ + 3)) * (4 * c₂ + 3) =
                4 * (4 * c₂ - 9) ^ 2 :=
              div_mul_cancel₀ _ h43
            linarith
        _ = (64 * (a₁ * a₂ * a₄ -
              (p ^ 2 * (a₂ * a₄) + 2 * p * (1 - p) * (a₁ * a₄) +
                (1 - p) ^ 2 * (a₁ * a₂))) * (4 * c₂ + 3)) / (4 * c₂ + 3) := by
            congr 1
            rw [hs_sq]
            dsimp only [a₁, a₂, a₄]
            ring
        _ = 64 * (a₁ * a₂ * a₄ -
              (p ^ 2 * (a₂ * a₄) + 2 * p * (1 - p) * (a₁ * a₄) + (1 - p) ^ 2 * (a₁ * a₂))) :=
            mul_div_cancel_right₀ _ h43
    have hpPlus_ge : p ≤ pPlus := by
      have hmid : 1 ≤ -(4 * c₂ - 9) / (8 * c₂ + 6) := by
        rw [one_le_div (by linarith : 0 < 8 * c₂ + 6)]
        linarith
      have hrad : 0 ≤ (1 / 4 : ℝ) * (s / (4 * c₂ + 3)) := by
        have hsn : 0 ≤ s := Real.sqrt_nonneg Δ
        positivity
      dsimp only [pPlus]
      linarith
    have hprod_nonneg :
        0 ≤ 16 * (4 * c₂ + 3) * (p - twoAssetDominanceThresholdTwo c₂) * (pPlus - p) := by
      have hc : 0 ≤ 16 * (4 * c₂ + 3) := by linarith
      have hp1 : 0 ≤ p - twoAssetDominanceThresholdTwo c₂ := sub_nonneg.mpr hp_low
      have hp2 : 0 ≤ pPlus - p := sub_nonneg.mpr hpPlus_ge
      positivity
    rw [← sub_nonneg]
    have hid :
        1 - (p ^ 2 * (1 / ((1 + (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) - c₂)) +
          p * (1 - p) * (1 / ((1 + (1 / 2 : ℝ)) * (1 + -(1 / 2 : ℝ)) - c₂)) +
          (1 - p) * p * (1 / ((1 + -(1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) - c₂)) +
          (1 - p) ^ 2 * (1 / ((1 + -(1 / 2 : ℝ)) * (1 + -(1 / 2 : ℝ)) - c₂))) =
        (16 * (4 * c₂ + 3) * (p - twoAssetDominanceThresholdTwo c₂) * (pPlus - p)) /
          (64 * a₁ * a₂ * a₄) := by
      have ha1' : (1 + (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) - c₂ = a₁ := by dsimp [a₁]; ring
      have ha2' : (1 + (1 / 2 : ℝ)) * (1 + -(1 / 2 : ℝ)) - c₂ = a₂ := by dsimp [a₂]; ring
      have ha3' : (1 + -(1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) - c₂ = a₂ := by dsimp [a₂]; ring
      have ha4' : (1 + -(1 / 2 : ℝ)) * (1 + -(1 / 2 : ℝ)) - c₂ = a₄ := by dsimp [a₄]; ring
      rw [ha1', ha2', ha3', ha4', hquad_step, hpoly_eq, eq_div_iff (by positivity)]
      calc (1 - (p ^ 2 * (1 / a₁) + p * (1 - p) * (1 / a₂) +
              (1 - p) * p * (1 / a₂) + (1 - p) ^ 2 * (1 / a₄))) * (64 * a₁ * a₂ * a₄)
          = 64 * (a₁ * a₂ * a₄ -
              (p ^ 2 * ((1 / a₁) * a₁) * (a₂ * a₄) +
                2 * p * (1 - p) * ((1 / a₂) * a₂) * (a₁ * a₄) +
                (1 - p) ^ 2 * ((1 / a₄) * a₄) * (a₁ * a₂))) := by ring
        _ = 64 * (a₁ * a₂ * a₄ -
              (p ^ 2 * 1 * (a₂ * a₄) + 2 * p * (1 - p) * 1 * (a₁ * a₄) +
                (1 - p) ^ 2 * 1 * (a₁ * a₂))) := by
            rw [one_div_mul_cancel ha1.ne', one_div_mul_cancel ha2.ne',
              one_div_mul_cancel ha4.ne']
        _ = 64 * (a₁ * a₂ * a₄ -
              (p ^ 2 * (a₂ * a₄) + 2 * p * (1 - p) * (a₁ * a₄) +
                (1 - p) ^ 2 * (a₁ * a₂))) := by ring
    rw [hid]
    exact div_nonneg hprod_nonneg (by positivity)
  · exact absurd rfl hij

/-- Zero-cost specialization at `n = 2`: when `c₂ = 0`, the Dominance Lemma threshold equals
`3 / 4` and the interior approximate risky weight equals
`(16 * p ^ 2 + 16 * p - 12) / (32 * p ^ 2 - 16 * p + 9)`. -/
theorem twoAsset_n2_zero_cost (p : ℝ) :
    twoAssetDominanceThresholdTwo 0 = 3 / 4 ∧
      twoAssetApproxOptWeightTwo 0 p 1 =
        (16 * p ^ 2 + 16 * p - 12) / (32 * p ^ 2 - 16 * p + 9) := by
  refine ⟨?_, ?_⟩
  · rw [twoAssetDominanceThresholdTwo_def, twoAssetDominanceDiscriminantTwo_def]
    have h81 : Real.sqrt (-256 * 0 ^ 4 + 384 * 0 ^ 3 + 640 * 0 ^ 2 - 504 * 0 + 81) = 9 := by
      have heq : (-256 * (0 : ℝ) ^ 4 + 384 * 0 ^ 3 + 640 * 0 ^ 2 - 504 * 0 + 81) = 9 ^ 2 := by
        norm_num
      rw [heq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    rw [h81]
    norm_num
  · rw [twoAssetApproxOptWeightTwo_apply]
    dsimp
    ring_nf

end TwoAssetCaseTwo

/-! ### Five-asset portfolio instantiation -/

section FiveAssetExample

/-- Transaction cost rates for the five-asset portfolio: `0` for the bank account, `0.001%`
(`1 / 100000`) for the three ETFs, and `0.1%` (`1 / 1000`) for cryptocurrency. -/
noncomputable def fiveAssetCosts : Fin 5 → ℝ :=
  ![0, 1 / 100000, 1 / 100000, 1 / 100000, 1 / 1000]

/-- Definitional unfolding of `fiveAssetCosts`. -/
theorem fiveAssetCosts_def :
    fiveAssetCosts = ![0, 1 / 100000, 1 / 100000, 1 / 100000, 1 / 1000] :=
  rfl

/-- Coordinatewise evaluation of `fiveAssetCosts`. -/
@[simp, grind =]
theorem fiveAssetCosts_apply (i : Fin 5) :
    fiveAssetCosts i = (![0, 1 / 100000, 1 / 100000, 1 / 100000, 1 / 1000] : Fin 5 → ℝ) i :=
  rfl

/-- Every coordinate of `fiveAssetCosts` lies in `[0, 1 / 1000]`. -/
theorem fiveAssetCosts_bounds :
    ∀ i : Fin 5, 0 ≤ fiveAssetCosts i ∧ fiveAssetCosts i ≤ 1 / 1000 := by
  intro i
  fin_cases i <;> norm_num [fiveAssetCosts_apply]

/-- Per-period return vector at stage `k` for the five-asset portfolio (bank account with
per-minute interest `0.0001%`, three equity/bond ETFs, and cryptocurrency) driven by `ℕ → Bool`. -/
noncomputable def fiveAssetReturn (k : ℕ) (ω : ℕ → Bool) : Fin 5 → ℝ :=
  ![1 / 1000000,
    if ω k then 1 / 100 else -(1 / 200),
    if ω k then 1 / 200 else -(1 / 400),
    if ω k then 3 / 200 else -(1 / 100),
    if ω k then 1 / 20 else -(1 / 25)]

/-- Definitional unfolding of `fiveAssetReturn`. -/
theorem fiveAssetReturn_def (k : ℕ) (ω : ℕ → Bool) :
    fiveAssetReturn k ω =
      ![1 / 1000000,
        if ω k then 1 / 100 else -(1 / 200),
        if ω k then 1 / 200 else -(1 / 400),
        if ω k then 3 / 200 else -(1 / 100),
        if ω k then 1 / 20 else -(1 / 25)] :=
  rfl

/-- Coordinatewise evaluation of `fiveAssetReturn`. -/
@[simp, grind =]
theorem fiveAssetReturn_apply (k : ℕ) (ω : ℕ → Bool) (i : Fin 5) :
    fiveAssetReturn k ω i =
      (![1 / 1000000,
        if ω k then 1 / 100 else -(1 / 200),
        if ω k then 1 / 200 else -(1 / 400),
        if ω k then 3 / 200 else -(1 / 100),
        if ω k then 1 / 20 else -(1 / 25)] : Fin 5 → ℝ) i :=
  rfl

/-- Per-period lower return bounds for the five-asset portfolio. -/
noncomputable def fiveAssetMin : Fin 5 → ℝ :=
  ![1 / 1000000, -(1 / 200), -(1 / 400), -(1 / 100), -(1 / 25)]

/-- Definitional unfolding of `fiveAssetMin`. -/
theorem fiveAssetMin_def :
    fiveAssetMin = ![1 / 1000000, -(1 / 200), -(1 / 400), -(1 / 100), -(1 / 25)] :=
  rfl

/-- Coordinatewise evaluation of `fiveAssetMin`. -/
@[simp, grind =]
theorem fiveAssetMin_apply (i : Fin 5) :
    fiveAssetMin i =
      (![1 / 1000000, -(1 / 200), -(1 / 400), -(1 / 100), -(1 / 25)] : Fin 5 → ℝ) i :=
  rfl

/-- Per-period upper return bounds for the five-asset portfolio. -/
noncomputable def fiveAssetMax : Fin 5 → ℝ :=
  ![1 / 1000000, 1 / 100, 1 / 200, 3 / 200, 1 / 20]

/-- Definitional unfolding of `fiveAssetMax`. -/
theorem fiveAssetMax_def :
    fiveAssetMax = ![1 / 1000000, 1 / 100, 1 / 200, 3 / 200, 1 / 20] :=
  rfl

/-- Coordinatewise evaluation of `fiveAssetMax`. -/
@[simp, grind =]
theorem fiveAssetMax_apply (i : Fin 5) :
    fiveAssetMax i = (![1 / 1000000, 1 / 100, 1 / 200, 3 / 200, 1 / 20] : Fin 5 → ℝ) i :=
  rfl

/-- Measurability of `fiveAssetReturn k` on `(ℕ → Bool, iidBernoulliMeasure (3 / 5))`. -/
theorem measurable_fiveAssetReturn (k : ℕ) : Measurable (fiveAssetReturn k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · simp [fiveAssetReturn_apply]
  all_goals
    simp only [fiveAssetReturn_apply]
    exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then _ else _)).comp
      (measurable_pi_apply k)

/-- Mutual independence of the stage return vectors `fiveAssetReturn k` under
`iidBernoulliMeasure (3 / 5)`. -/
theorem iIndepFun_fiveAssetReturn :
    ProbabilityTheory.iIndepFun fiveAssetReturn (iidBernoulliMeasure (3 / 5)) := by
  let g : Bool → Fin 5 → ℝ := fun b ↦
    ![1 / 1000000,
      if b then 1 / 100 else -(1 / 200),
      if b then 1 / 200 else -(1 / 400),
      if b then 3 / 200 else -(1 / 100),
      if b then 1 / 20 else -(1 / 25)]
  have hg : Measurable g := measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete
  have hcomp : fiveAssetReturn = fun k ω ↦ g (ω k) := rfl
  rw [hcomp]
  exact (iIndepFun_iidBernoulli (by norm_num) (by norm_num)).comp (fun _ ↦ g) (fun _ ↦ hg)

/-- Identical distribution of the stage return vectors `fiveAssetReturn k` and
`fiveAssetReturn l` under `iidBernoulliMeasure (3 / 5)`. -/
theorem identDistrib_fiveAssetReturn (k l : ℕ) :
    ProbabilityTheory.IdentDistrib (fiveAssetReturn k) (fiveAssetReturn l)
      (iidBernoulliMeasure (3 / 5)) (iidBernoulliMeasure (3 / 5)) := by
  let g : Bool → Fin 5 → ℝ := fun b ↦
    ![1 / 1000000,
      if b then 1 / 100 else -(1 / 200),
      if b then 1 / 200 else -(1 / 400),
      if b then 3 / 200 else -(1 / 100),
      if b then 1 / 20 else -(1 / 25)]
  have hg : Measurable g := measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete
  exact (identDistrib_iidBernoulli (by norm_num) (by norm_num) k l).comp hg

/-- Per-period lower return bounds strictly exceed `-1`. -/
theorem fiveAssetMin_gt_neg_one : ∀ i : Fin 5, -1 < fiveAssetMin i := by
  intro i
  fin_cases i <;> norm_num [fiveAssetMin]

/-- Uniform per-period return bounds for `fiveAssetReturn`. -/
theorem fiveAssetReturn_bounds (k : ℕ) (ω : ℕ → Bool) (i : Fin 5) :
    fiveAssetMin i ≤ fiveAssetReturn k ω i ∧ fiveAssetReturn k ω i ≤ fiveAssetMax i := by
  fin_cases i <;>
    simp only [fiveAssetMin, fiveAssetMax, fiveAssetReturn_apply] <;>
    split_ifs <;>
    norm_num

private lemma pow_ge_pow_five_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {n : ℕ} (hn5 : n ≤ 5) :
    x ^ 5 ≤ x ^ n :=
  pow_le_pow_of_le_one hx0 hx1 hn5

/-- Positive worst-case survival margin `0 < (1 + fiveAssetMin i) ^ n - fiveAssetCosts i` for
every asset `i` across rebalancing periods `n ≤ 5` (including `n = 1` and `n = 5`). -/
theorem fiveAsset_survival_pos {n : ℕ} (hn5 : n ≤ 5) :
    ∀ i : Fin 5, 0 < (1 + fiveAssetMin i) ^ n - fiveAssetCosts i := by
  intro i
  fin_cases i
  · change 0 < (1 + (1 / 1000000 : ℝ)) ^ n - 0
    rw [sub_zero]
    exact pow_pos (by norm_num) n
  · change 0 < (1 + (-(1 / 200) : ℝ)) ^ n - 1 / 100000
    have hpow : (1 + (-(1 / 200) : ℝ)) ^ 5 ≤ (1 + (-(1 / 200) : ℝ)) ^ n :=
      pow_ge_pow_five_of_le_one (by norm_num) (by norm_num) hn5
    linarith [show (1 / 100000 : ℝ) < (1 + (-(1 / 200) : ℝ)) ^ 5 by norm_num]
  · change 0 < (1 + (-(1 / 400) : ℝ)) ^ n - 1 / 100000
    have hpow : (1 + (-(1 / 400) : ℝ)) ^ 5 ≤ (1 + (-(1 / 400) : ℝ)) ^ n :=
      pow_ge_pow_five_of_le_one (by norm_num) (by norm_num) hn5
    linarith [show (1 / 100000 : ℝ) < (1 + (-(1 / 400) : ℝ)) ^ 5 by norm_num]
  · change 0 < (1 + (-(1 / 100) : ℝ)) ^ n - 1 / 100000
    have hpow : (1 + (-(1 / 100) : ℝ)) ^ 5 ≤ (1 + (-(1 / 100) : ℝ)) ^ n :=
      pow_ge_pow_five_of_le_one (by norm_num) (by norm_num) hn5
    linarith [show (1 / 100000 : ℝ) < (1 + (-(1 / 100) : ℝ)) ^ 5 by norm_num]
  · change 0 < (1 + (-(1 / 25) : ℝ)) ^ n - 1 / 1000
    have hpow : (1 + (-(1 / 25) : ℝ)) ^ 5 ≤ (1 + (-(1 / 25) : ℝ)) ^ n :=
      pow_ge_pow_five_of_le_one (by norm_num) (by norm_num) hn5
    linarith [show (1 / 1000 : ℝ) < (1 + (-(1 / 25) : ℝ)) ^ 5 by norm_num]

/-- Joint satisfiability of exact log-optimal attainment (`exists_isMaxOn_freqELG`), approximate
KKT characterization (`isMaxOn_approxFreqELG_iff_kkt`), the two-fund theorem (`two_fund_theorem`),
and almost-sure portfolio survival (`survival_trades_under_costs`) on the five-asset market over
`iidBernoulliMeasure (3 / 5)` for any rebalancing period `1 ≤ n ≤ 5` (such as `n = 1` or `n = 5`).
-/
theorem fiveAsset_portfolio_joint_satisfiability {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    IsProbabilityMeasure (iidBernoulliMeasure (3 / 5)) ∧
      (∀ i : Fin 5, 0 < (1 + fiveAssetMin i) ^ n - fiveAssetCosts i) ∧
      (∃ KStar ∈ unitSimplex 5,
        IsMaxOn (fun K ↦ freqELG (iidBernoulliMeasure (3 / 5)) 1
          (priceProcess (fun _ ↦ 1) fiveAssetReturn) K fiveAssetCosts n)
          (unitSimplex 5) KStar) ∧
      (∃ KHatStar ∈ unitSimplex 5,
        IsMaxOn (fun K ↦ approxFreqELG (iidBernoulliMeasure (3 / 5))
          fiveAssetReturn K fiveAssetCosts n) (unitSimplex 5) KHatStar ∧
        IsApproxLogOptimalKKT (iidBernoulliMeasure (3 / 5))
          fiveAssetReturn fiveAssetCosts n KHatStar) ∧
      (∀ K' ∈ unitSimplex 5, ∀ K'' ∈ unitSimplex 5,
        IsApproxLogOptimalKKT (iidBernoulliMeasure (3 / 5))
          fiveAssetReturn fiveAssetCosts n K' →
        IsApproxLogOptimalKKT (iidBernoulliMeasure (3 / 5))
          fiveAssetReturn fiveAssetCosts n K'' →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          convexCombo α K' K'' ∈ unitSimplex 5 ∧
            IsApproxLogOptimalKKT (iidBernoulliMeasure (3 / 5))
              fiveAssetReturn fiveAssetCosts n (convexCombo α K' K'') ∧
            approxFreqELG (iidBernoulliMeasure (3 / 5))
              fiveAssetReturn (convexCombo α K' K'') fiveAssetCosts n =
              approxFreqELG (iidBernoulliMeasure (3 / 5))
                fiveAssetReturn K' fiveAssetCosts n) ∧
      (∀ K ∈ unitSimplex 5,
        ∀ᵐ ω ∂(iidBernoulliMeasure (3 / 5)),
          0 < accountValueFromPrices 1
            (priceProcess (fun _ ↦ 1) fiveAssetReturn) K fiveAssetCosts n ω) := by
  have hprob : IsProbabilityMeasure (iidBernoulliMeasure (3 / 5)) :=
    isProbabilityMeasure_iidBernoulliMeasure (by norm_num) (by norm_num)
  have hsurv : ∀ i : Fin 5, 0 < (1 + fiveAssetMin i) ^ n - fiveAssetCosts i :=
    fiveAsset_survival_pos hn5
  have hsurv_rpow : ∀ i : Fin 5, fiveAssetCosts i ^ (1 / (n : ℝ)) - 1 < fiveAssetMin i := by
    intro i
    have hi_pos : 0 < (1 + fiveAssetMin i) ^ n - fiveAssetCosts i := hsurv i
    have hc_nonneg : 0 ≤ fiveAssetCosts i := (fiveAssetCosts_bounds i).1
    have hmin_pos : 0 < 1 + fiveAssetMin i := by linarith [fiveAssetMin_gt_neg_one i]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlt_pow : fiveAssetCosts i < (1 + fiveAssetMin i) ^ n := by linarith
    have hlt_rpow : fiveAssetCosts i ^ (1 / (n : ℝ)) < ((1 + fiveAssetMin i) ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_lt_rpow hc_nonneg hlt_pow (by positivity)
    have hrpow_id : ((1 + fiveAssetMin i) ^ n) ^ (1 / (n : ℝ)) = 1 + fiveAssetMin i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmin_pos.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    linarith
  have hae_bnd : ∀ k, ∀ᵐ ω ∂(iidBernoulliMeasure (3 / 5)), ∀ i : Fin 5,
      fiveAssetMin i ≤ fiveAssetReturn k ω i ∧ fiveAssetReturn k ω i ≤ fiveAssetMax i :=
    fun k ↦ Eventually.of_forall (fiveAssetReturn_bounds k)
  refine ⟨hprob, hsurv, ?_, ?_, ?_, ?_⟩
  · exact exists_isMaxOn_freqELG (by decide : 0 < 5) one_ne_zero (fun _ ↦ one_ne_zero)
      measurable_fiveAssetReturn fiveAssetMin_gt_neg_one hae_bnd hsurv
  · obtain ⟨KHatStar, hKHat, hmax⟩ :=
      exists_isMaxOn_approxFreqELG (iidBernoulliMeasure (3 / 5))
        fiveAssetReturn fiveAssetCosts n (by decide : 0 < 5)
    have hkkt := (isMaxOn_approxFreqELG_iff_kkt hn1 measurable_fiveAssetReturn
      fiveAssetMin_gt_neg_one hae_bnd hKHat).mp hmax
    exact ⟨KHatStar, hKHat, hmax, hkkt⟩
  · intro K' hK' K'' hK'' hkkt' hkkt'' α hα
    exact two_fund_theorem hn1 measurable_fiveAssetReturn fiveAssetMin_gt_neg_one hae_bnd
      hK' hK'' hkkt' hkkt'' hα
  · intro K hK
    exact survival_trades_under_costs hn1 zero_lt_one (fun _ ↦ zero_lt_one)
      (fun i ↦ (fiveAssetCosts_bounds i).1) fiveAssetMin_gt_neg_one
      (fun k _ ↦ Eventually.of_forall fun ω i ↦ (fiveAssetReturn_bounds k ω i).1)
      hsurv_rpow hK

end FiveAssetExample

end Papers.arxiv_2301_02754
