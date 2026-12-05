module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Matthew Jacobs, Lekha Patel, Anirban
   Bhattacharya, Debdeep Pati, "Memory Efficient And Minimax Distribution Estimation Under
   Wasserstein Distance Using Bayesian Histograms", arXiv:2307.10099,
   https://arxiv.org/abs/2307.10099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Multinomial and Dirichlet $L^1$ Concentration Bounds

This module formalizes the concentration bounds in $L^1$ distance for Multinomial and Dirichlet
distributions used in the frequentist risk and Bayesian posterior contraction analysis of
Jacobs, Patel, Bhattacharya, and Pati (`arXiv:2307.10099v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_10099.multinomial_l1_expectation_le`,
  `Papers.arxiv_2307_10099.multinomial_l1_expectation_le_sqrt_card`,
  `Papers.arxiv_2307_10099.multinomialConcentration`,
  `Papers.arxiv_2307_10099.HasLaw.multinomialConcentration`,
  `Papers.arxiv_2307_10099.HasLaw.multinomial_l1_expectation_le_sqrt_card`:
  expected normalized $L^1$ deviation bounds $\sqrt{(|\iota| - 1) / n}$ and $\sqrt{|\iota| / n}$
  for $\mathrm{Mult}(n, p)$.
- `Papers.arxiv_2307_10099.dirichlet_coord_beta_marginal_and_variance`:
  coordinate $\mathrm{Beta}(\alpha_j, \bar{\alpha} - \alpha_j)$ marginal law and variance formula
  $\alpha_j (\bar{\alpha} - \alpha_j) / (\bar{\alpha}^2 (\bar{\alpha} + 1))$ for
  $\mathrm{Dir}(\alpha)$.
- `Papers.arxiv_2307_10099.dirichlet_l1_expectation_le`,
  `Papers.arxiv_2307_10099.dirichlet_l1_expectation_mean_le`:
  expected $L^1$ deviation bound $\bar{\alpha}^{-1/2} \sqrt{|\iota|}$ for $\mathrm{Dir}(\alpha)$,
  proved via coordinatewise $L^2$ Jensen's inequality and Cauchy–Schwarz.
- `Papers.arxiv_2307_10099.diricheletConcentration`,
  `Papers.arxiv_2307_10099.dirichletConcentration`,
  `Papers.arxiv_2307_10099.dirichletConcentration_gt`,
  `Papers.arxiv_2307_10099.dirichletConcentration_fintype`,
  `Papers.arxiv_2307_10099.dirichletConcentration_fintype_mean`,
  `Papers.arxiv_2307_10099.dirichletConcentration_fintype_gt`,
  `Papers.arxiv_2307_10099.HasLaw.dirichletConcentration_gt`:
  Markov tail probability bounds at level $\delta > 0$ for $\mathrm{Dir}(\alpha)$.
- `Papers.arxiv_2307_10099.dirichletConcentration_fiber_gt`,
  `Papers.arxiv_2307_10099.dirichletConcentration_partition_gt`,
  `Papers.arxiv_2307_10099.dirichletConcentration_partition_mean_gt`:
  partition-aggregated Dirichlet $L^1$ tail bounds over cell groupings.

## Source correspondence

- `\label{multinomialConcentration}` (`4ddim_bayes_hist.tex`, lines 224–228) and
  `\label{secondTermWassFreq}` (`appendix.tex`, line 121):
  `multinomialConcentration`, `multinomial_l1_expectation_le`,
  `multinomial_l1_expectation_le_sqrt_card`, `HasLaw.multinomialConcentration`,
  `HasLaw.multinomial_l1_expectation_le_sqrt_card`.
- `\label{diricheletConcentration}` (`4ddim_bayes_hist.tex`, lines 232–239) and
  `\label{app:dConcentration}` (`appendix.tex`, lines 8–24):
  `dirichlet_coord_beta_marginal_and_variance`, `dirichlet_l1_expectation_le`,
  `dirichlet_l1_expectation_mean_le`, `diricheletConcentration`, `dirichletConcentration`,
  `dirichletConcentration_gt`, `dirichletConcentration_fintype`,
  `dirichletConcentration_fintype_mean`, `dirichletConcentration_fintype_gt`,
  `HasLaw.dirichletConcentration_gt`.
- `\label{applyingDiricheletConcentration}` (`appendix.tex`, lines 288–293):
  `dirichletConcentration_fiber_gt`, `dirichletConcentration_partition_gt`,
  `dirichletConcentration_partition_mean_gt`.

-/

public section

namespace Papers.arxiv_2307_10099

open Convexity MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Helper $L^1$–variance bound on probability spaces -/

/-- On a probability space, the expected absolute deviation of an $L^2$ random variable from its
mean is bounded by the square root of its variance (Jensen's inequality in $L^2$). -/
private lemma integral_abs_sub_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, |X ω - ∫ x, X x ∂μ| ∂μ) ≤ Real.sqrt (Var[X; μ]) := by
  have hsub : MemLp (fun ω ↦ X ω - ∫ x, X x ∂μ) 2 μ := hX.sub (memLp_const _)
  have hl1 : (∫ ω, |X ω - ∫ x, X x ∂μ| ∂μ) ≤ ‖hsub.toLp (fun ω ↦ X ω - ∫ x, X x ∂μ)‖ := by
    have h := Lp.integral_norm_le_mul_norm (p := 2) (hsub.toLp (fun ω ↦ X ω - ∫ x, X x ∂μ))
    have hcongr : (∫ ω, |X ω - ∫ x, X x ∂μ| ∂μ) =
        ∫ ω, ‖(hsub.toLp (fun ω ↦ X ω - ∫ x, X x ∂μ)) ω‖ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hsub.coeFn_toLp] with ω hω
      rw [hω, Real.norm_eq_abs]
    rw [hcongr]
    simpa [measure_univ] using h
  have hsq : ‖hsub.toLp (fun ω ↦ X ω - ∫ x, X x ∂μ)‖ ^ 2 = Var[X; μ] := by
    rw [hsub.norm_toLp_sq, variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
    simp [Real.norm_eq_abs, sq_abs]
  have heq : ‖hsub.toLp (fun ω ↦ X ω - ∫ x, X x ∂μ)‖ = Real.sqrt (Var[X; μ]) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  exact hl1.trans_eq heq

/-! ### Multinomial $L^1$ concentration -/

private lemma variance_cast_apply_multinomialMeasure {ι : Type*} [Fintype ι] (n : ℕ)
    (p : StdSimplex ℝ≥0 ι) (j : ι) :
    Var[fun x : ι → ℕ ↦ (x j : ℝ); TauCeti.Probability.multinomialMeasure n p] =
      (n : ℝ) * (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) := by
  have hvar :=
    TauCeti.Probability.variance_eval_map_multinomialToEuclidean_multinomialMeasure n p j
  have hmeas_eval : Measurable (fun z : EuclideanSpace ℝ ι ↦ z j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  rw [variance_map hmeas_eval.aemeasurable
    TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable] at hvar
  simpa [Function.comp_def, TauCeti.Probability.multinomialToEuclidean_apply] using hvar

/-- General finite-index Multinomial $L^1$ expectation bound: for $X \sim \mathrm{Mult}(n, p)$ on
a nonempty finite index type $\iota$ with $n \ge 1$,
$\mathbb{E}[\sum_{j \in \iota} |X_j - n p_j| / n] \le \sqrt{(|\iota| - 1) / n}$. -/
theorem multinomial_l1_expectation_le {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} (hn : 1 ≤ n)
    (p : StdSimplex ℝ≥0 ι) :
    (∫ x : ι → ℕ, (∑ j : ι, |(x j : ℝ) - (n : ℝ) * (p.weights j : ℝ)|) / (n : ℝ)
      ∂TauCeti.Probability.multinomialMeasure n p) ≤
      Real.sqrt (((Fintype.card ι - 1 : ℕ) : ℝ) / (n : ℝ)) := by
  let μ := TauCeti.Probability.multinomialMeasure n p
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_p : ∑ j : ι, (p.weights j : ℝ) = 1 := by
    exact_mod_cast p.total_of_fintype
  have hcoord : ∀ j : ι,
      (∫ x : ι → ℕ, |(x j : ℝ) - (n : ℝ) * (p.weights j : ℝ)| ∂μ) ≤
        Real.sqrt (n : ℝ) *
          (Real.sqrt (p.weights j : ℝ) * Real.sqrt (1 - (p.weights j : ℝ))) := by
    intro j
    have hint_j : Integrable (fun x : ι → ℕ ↦ ((x j : ℝ)) ^ 2) μ :=
      TauCeti.Probability.integrable_multinomialMeasure _ n p
    have hmem : MemLp (fun x : ι → ℕ ↦ (x j : ℝ)) 2 μ :=
      (memLp_two_iff_integrable_sq (Integrable.aestronglyMeasurable
        (TauCeti.Probability.integrable_multinomialMeasure _ n p))).mpr hint_j
    have hmean : (∫ x : ι → ℕ, (x j : ℝ) ∂μ) = (n : ℝ) * (p.weights j : ℝ) :=
      TauCeti.Probability.integral_cast_apply_multinomialMeasure n p j
    have hjensen := integral_abs_sub_le_sqrt_variance hmem
    rw [hmean, variance_cast_apply_multinomialMeasure n p j] at hjensen
    have hp_nonneg : 0 ≤ (p.weights j : ℝ) := NNReal.coe_nonneg _
    have hsqrt : Real.sqrt ((n : ℝ) * (p.weights j : ℝ) * (1 - (p.weights j : ℝ))) =
        Real.sqrt (n : ℝ) *
          (Real.sqrt (p.weights j : ℝ) * Real.sqrt (1 - (p.weights j : ℝ))) := by
      rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_mul hp_nonneg]
    exact hjensen.trans_eq hsqrt
  have hcs : ∑ j : ι, Real.sqrt (p.weights j : ℝ) * Real.sqrt (1 - (p.weights j : ℝ)) ≤
      Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
      (fun j ↦ Real.sqrt (p.weights j : ℝ)) (fun j ↦ Real.sqrt (1 - (p.weights j : ℝ)))
    have hsq1 : ∑ j : ι, Real.sqrt (p.weights j : ℝ) ^ 2 = 1 := by
      rw [← hsum_p]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact Real.sq_sqrt (NNReal.coe_nonneg _)
    have hsq2 : ∑ j : ι, Real.sqrt (1 - (p.weights j : ℝ)) ^ 2 =
        ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
      have hterm : ∑ j : ι, Real.sqrt (1 - (p.weights j : ℝ)) ^ 2 =
          ∑ j : ι, (1 - (p.weights j : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (sub_nonneg.mpr ?_)
        exact_mod_cast p.weights_apply_le_one j
      rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, hsum_p, Nat.cast_sub hcard, Nat.cast_one]
    rw [hsq1, hsq2, Real.sqrt_one, one_mul] at h1
    exact h1
  have hint_sum : (∫ x : ι → ℕ,
      (∑ j : ι, |(x j : ℝ) - (n : ℝ) * (p.weights j : ℝ)|) / (n : ℝ) ∂μ) =
      (∑ j : ι, ∫ x : ι → ℕ, |(x j : ℝ) - (n : ℝ) * (p.weights j : ℝ)| ∂μ) / (n : ℝ) := by
    rw [integral_div]
    congr 1
    exact integral_finsetSum Finset.univ fun j _ ↦
      TauCeti.Probability.integrable_multinomialMeasure _ n p
  rw [hint_sum]
  have hsum_le : (∑ j : ι, ∫ x : ι → ℕ, |(x j : ℝ) - (n : ℝ) * (p.weights j : ℝ)| ∂μ) ≤
      Real.sqrt (n : ℝ) * Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    calc
      (∑ j : ι, ∫ x : ι → ℕ, |(x j : ℝ) - (n : ℝ) * (p.weights j : ℝ)| ∂μ)
          ≤ ∑ j : ι, Real.sqrt (n : ℝ) *
              (Real.sqrt (p.weights j : ℝ) * Real.sqrt (1 - (p.weights j : ℝ))) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = Real.sqrt (n : ℝ) *
            ∑ j : ι, Real.sqrt (p.weights j : ℝ) * Real.sqrt (1 - (p.weights j : ℝ)) := by
        rw [← Finset.mul_sum]
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
  calc
    (∑ j : ι, ∫ x : ι → ℕ, |(x j : ℝ) - (n : ℝ) * (p.weights j : ℝ)| ∂μ) / (n : ℝ)
        ≤ (Real.sqrt (n : ℝ) * Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ = Real.sqrt (((Fintype.card ι - 1 : ℕ) : ℝ) / (n : ℝ)) := by
      have hsqrt_n_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        (Real.mul_self_sqrt hn_pos.le).symm
      rw [Real.sqrt_div (Nat.cast_nonneg _)]
      nth_rw 2 [hn_eq]
      rw [mul_div_mul_left _ _ hsqrt_n_ne]

/-- Cardinality form of Multinomial $L^1$ concentration: for $X \sim \mathrm{Mult}(n, p)$ on a
nonempty finite index type $\iota$ with $n \ge 1$,
$\mathbb{E}[\sum_{j \in \iota} |X_j - n p_j| / n] \le \sqrt{|\iota| / n}$. -/
theorem multinomial_l1_expectation_le_sqrt_card {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (hn : 1 ≤ n) (p : StdSimplex ℝ≥0 ι) :
    (∫ x : ι → ℕ, (∑ j : ι, |(x j : ℝ) - (n : ℝ) * (p.weights j : ℝ)|) / (n : ℝ)
      ∂TauCeti.Probability.multinomialMeasure n p) ≤
      Real.sqrt ((Fintype.card ι : ℝ) / (n : ℝ)) := by
  refine (multinomial_l1_expectation_le hn p).trans (Real.sqrt_le_sqrt ?_)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Nat.sub_le (Fintype.card ι) 1

/-- Multinomial $L^1$ concentration on `Fin k`: if $(X_1, \dots, X_k) \sim \mathrm{Mult}(n, p)$
with $k \ge 1$ and $n \ge 1$, and $Z = \sum_{j=1}^k |X_j - n p_j|$, then
$\mathbb{E}[Z / n] \le \sqrt{(k - 1) / n}$. -/
theorem multinomialConcentration {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (p : StdSimplex ℝ≥0 (Fin k)) :
    (∫ x : Fin k → ℕ, (∑ j : Fin k, |(x j : ℝ) - (n : ℝ) * (p.weights j : ℝ)|) / (n : ℝ)
      ∂TauCeti.Probability.multinomialMeasure n p) ≤
      Real.sqrt (((k - 1 : ℕ) : ℝ) / (n : ℝ)) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa [Fintype.card_fin] using multinomial_l1_expectation_le hn p

/-- Random-variable (`HasLaw`) form of Multinomial $L^1$ concentration: for any random count
vector $X : \Omega \to (\iota \to \mathbb{N})$ with law $\mathrm{Mult}(n, p)$ under $P$ and
$n \ge 1$, $\mathbb{E}_P[\sum_j |X_j - n p_j| / n] \le \sqrt{(|\iota| - 1) / n}$. -/
theorem HasLaw.multinomialConcentration {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : Ω → ι → ℕ} {n : ℕ} {p : StdSimplex ℝ≥0 ι}
    (hX : HasLaw X (TauCeti.Probability.multinomialMeasure n p) P) (hn : 1 ≤ n) :
    (∫ ω : Ω, (∑ j : ι, |(X ω j : ℝ) - (n : ℝ) * (p.weights j : ℝ)|) / (n : ℝ) ∂P) ≤
      Real.sqrt (((Fintype.card ι - 1 : ℕ) : ℝ) / (n : ℝ)) := by
  let f : (ι → ℕ) → ℝ :=
    fun x ↦ (∑ j : ι, |(x j : ℝ) - (n : ℝ) * (p.weights j : ℝ)|) / (n : ℝ)
  have hf : AEStronglyMeasurable f (TauCeti.Probability.multinomialMeasure n p) :=
    (TauCeti.Probability.integrable_multinomialMeasure f n p).aestronglyMeasurable
  have heq : (∫ ω : Ω, f (X ω) ∂P) = ∫ x, f x ∂TauCeti.Probability.multinomialMeasure n p :=
    hX.integral_comp hf
  exact heq.trans_le (multinomial_l1_expectation_le hn p)

/-- Random-variable (`HasLaw`) form of the $\sqrt{|\iota| / n}$ Multinomial $L^1$ bound. -/
theorem HasLaw.multinomial_l1_expectation_le_sqrt_card {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {X : Ω → ι → ℕ} {n : ℕ} {p : StdSimplex ℝ≥0 ι}
    (hX : HasLaw X (TauCeti.Probability.multinomialMeasure n p) P) (hn : 1 ≤ n) :
    (∫ ω : Ω, (∑ j : ι, |(X ω j : ℝ) - (n : ℝ) * (p.weights j : ℝ)|) / (n : ℝ) ∂P) ≤
      Real.sqrt ((Fintype.card ι : ℝ) / (n : ℝ)) := by
  refine (HasLaw.multinomialConcentration hX hn).trans (Real.sqrt_le_sqrt ?_)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Nat.sub_le (Fintype.card ι) 1

/-! ### Dirichlet $L^1$ expectation and concentration -/

/-- Beta marginal property of the Dirichlet distribution on a nontrivial finite index type: for
$\pi \sim \mathrm{Dir}(\alpha)$ with $\alpha_j > 0$ and $\bar{\alpha} = \sum_i \alpha_i$, each
coordinate $\pi_j$ has law $\mathrm{Beta}(\alpha_j, \bar{\alpha} - \alpha_j)$ and variance
$\alpha_j (\bar{\alpha} - \alpha_j) / (\bar{\alpha}^2 (\bar{\alpha} + 1))$. -/
theorem dirichlet_coord_beta_marginal_and_variance {ι : Type*} [Fintype ι] [Nontrivial ι]
    {a : ι → ℝ} (ha : ∀ j, 0 < a j) (j : ι) :
    (TauCeti.Probability.dirichletMeasure a).map (fun π ↦ π j) =
        betaMeasure (a j) ((∑ i : ι, a i) - a j) ∧
      Var[fun π ↦ π j; TauCeti.Probability.dirichletMeasure a] =
        a j * ((∑ i : ι, a i) - a j) / ((∑ i : ι, a i) ^ 2 * ((∑ i : ι, a i) + 1)) := by
  classical
  have hsub : ∑ i with i ≠ j, a i = (∑ i : ι, a i) - a j := by
    have hsplit : (∑ i : ι, a i) = a j + ∑ i with i ≠ j, a i := by
      rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp [Finset.mem_erase]
    linarith
  refine ⟨?_, TauCeti.Probability.variance_eval_dirichletMeasure ha j⟩
  rw [TauCeti.Probability.map_eval_dirichletMeasure ha j, hsub]

/-- Expected $L^1$ deviation of a Dirichlet vector around its mean: for
$\pi \sim \mathrm{Dir}(\alpha)$ on a nonempty finite index type $\iota$ with $\alpha_j > 0$ and
$\bar{\alpha} = \sum_{j \in \iota} \alpha_j$,
$\mathbb{E}[\sum_{j \in \iota} |\pi_j - \mathbb{E}[\pi_j]|] \le
  \bar{\alpha}^{-1/2} \sqrt{|\iota|}$. -/
theorem dirichlet_l1_expectation_le {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) :
    (∫ π : EuclideanSpace ℝ ι,
        ∑ j : ι, |π j - ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a|
      ∂TauCeti.Probability.dirichletMeasure a) ≤
      (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) := by
  let μ := TauCeti.Probability.dirichletMeasure a
  let _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  let αBar : ℝ := ∑ j : ι, a j
  have hαBar_pos : 0 < αBar := Finset.sum_pos (fun j _ ↦ ha j) Finset.univ_nonempty
  have ha_le : ∀ j : ι, a j ≤ αBar := by
    classical
    intro j
    exact Finset.single_le_sum (fun i _ ↦ (ha i).le) (Finset.mem_univ j)
  -- Step 1: linearity of expectation and coordinatewise L1-to-variance Jensen bound.
  have hint_coord : ∀ j : ι, Integrable (fun π : EuclideanSpace ℝ ι ↦ |π j - ∫ x, x j ∂μ|) μ := by
    intro j
    exact ((TauCeti.Probability.memLp_eval_dirichletMeasure (a := a) j 1).sub
      (memLp_const _)).integrable le_rfl |>.norm
  have hstep1 : (∫ π : EuclideanSpace ℝ ι, ∑ j : ι, |π j - ∫ x, x j ∂μ| ∂μ) ≤
      ∑ j : ι, Real.sqrt (Var[fun π : EuclideanSpace ℝ ι ↦ π j; μ]) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_coord j]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact integral_abs_sub_le_sqrt_variance (TauCeti.Probability.memLp_eval_dirichletMeasure j 2)
  -- Step 2: substitute exact coordinate variance of Dir(a).
  have hstep2 : (∑ j : ι, Real.sqrt (Var[fun π : EuclideanSpace ℝ ι ↦ π j; μ])) =
      ∑ j : ι, Real.sqrt (a j * (αBar - a j) / (αBar ^ 2 * (αBar + 1))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.Probability.variance_eval_dirichletMeasure ha j]
  -- Step 3: bound αBar^2 (αBar + 1) ≥ αBar^3 since αBar > 0, giving αBar^(-3/2) factor.
  have hrpow_32 : αBar ^ (-(3 / 2 : ℝ)) = 1 / (αBar * Real.sqrt αBar) := by
    rw [Real.rpow_neg hαBar_pos.le]
    have hsplit : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hαBar_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have hstep3 : (∑ j : ι, Real.sqrt (a j * (αBar - a j) / (αBar ^ 2 * (αBar + 1)))) ≤
      αBar ^ (-(3 / 2 : ℝ)) * ∑ j : ι, Real.sqrt (a j * (αBar - a j)) := by
    rw [hrpow_32, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnum_nonneg : 0 ≤ a j * (αBar - a j) :=
      mul_nonneg (ha j).le (sub_nonneg.mpr (ha_le j))
    have hden_le : αBar ^ 3 ≤ αBar ^ 2 * (αBar + 1) := by nlinarith [sq_nonneg αBar]
    have hdiv_le : a j * (αBar - a j) / (αBar ^ 2 * (αBar + 1)) ≤
        a j * (αBar - a j) / αBar ^ 3 :=
      div_le_div_of_nonneg_left hnum_nonneg (pow_pos hαBar_pos 3) hden_le
    calc
      Real.sqrt (a j * (αBar - a j) / (αBar ^ 2 * (αBar + 1)))
          ≤ Real.sqrt (a j * (αBar - a j) / αBar ^ 3) := Real.sqrt_le_sqrt hdiv_le
      _ = 1 / (αBar * Real.sqrt αBar) * Real.sqrt (a j * (αBar - a j)) := by
        rw [Real.sqrt_div hnum_nonneg]
        have hcube : Real.sqrt (αBar ^ 3) = αBar * Real.sqrt αBar := by
          have hpow : αBar ^ 3 = αBar ^ 2 * αBar := by ring
          rw [hpow, Real.sqrt_mul (sq_nonneg αBar), Real.sqrt_sq hαBar_pos.le]
        rw [hcube, div_eq_inv_mul, one_div]
  -- Step 4: Cauchy–Schwarz across coordinates j ∈ ι.
  have hstep4 : αBar ^ (-(3 / 2 : ℝ)) * (∑ j : ι, Real.sqrt (a j * (αBar - a j))) ≤
      αBar ^ (-(3 / 2 : ℝ)) *
        Real.sqrt ((∑ j : ι, a j) * (∑ j : ι, (αBar - a j))) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hαBar_pos.le _)
    have hprod : (∑ j : ι, Real.sqrt (a j * (αBar - a j))) =
        ∑ j : ι, Real.sqrt (a j) * Real.sqrt (αBar - a j) := by
      refine Finset.sum_congr rfl fun j _ ↦ Real.sqrt_mul (ha j).le _
    rw [hprod]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
      (fun j ↦ Real.sqrt (a j)) (fun j ↦ Real.sqrt (αBar - a j))
    have hsq1 : ∑ j : ι, Real.sqrt (a j) ^ 2 = ∑ j : ι, a j :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (ha j).le
    have hsq2 : ∑ j : ι, Real.sqrt (αBar - a j) ^ 2 = ∑ j : ι, (αBar - a j) :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (sub_nonneg.mpr (ha_le j))
    rw [hsq1, hsq2] at hcs
    have hsum1_nonneg : 0 ≤ ∑ j : ι, a j := hαBar_pos.le
    rw [← Real.sqrt_mul hsum1_nonneg] at hcs
    exact hcs
  -- Step 5: evaluate ∑_j a_j = αBar and ∑_j (αBar - a_j) = αBar * |ι| - αBar.
  have hstep5 : αBar ^ (-(3 / 2 : ℝ)) *
      Real.sqrt ((∑ j : ι, a j) * (∑ j : ι, (αBar - a j))) =
      αBar ^ (-(3 / 2 : ℝ)) * Real.sqrt (αBar * (αBar * (Fintype.card ι : ℝ) - αBar)) := by
    have hsum_sub : (∑ j : ι, (αBar - a j)) = αBar * (Fintype.card ι : ℝ) - αBar := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (Fintype.card ι : ℝ) * αBar - αBar = αBar * (Fintype.card ι : ℝ) - αBar
      ring
    rw [hsum_sub]
  -- Step 6: drop -αBar ≤ 0 and simplify αBar^(-3/2) * αBar * √|ι| = αBar^(-1/2) * √|ι|.
  have hstep6 : αBar ^ (-(3 / 2 : ℝ)) *
      Real.sqrt (αBar * (αBar * (Fintype.card ι : ℝ) - αBar)) ≤
      αBar ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) := by
    have hle_inner : αBar * (αBar * (Fintype.card ι : ℝ) - αBar) ≤
        αBar ^ 2 * (Fintype.card ι : ℝ) := by nlinarith
    calc
      αBar ^ (-(3 / 2 : ℝ)) * Real.sqrt (αBar * (αBar * (Fintype.card ι : ℝ) - αBar))
          ≤ αBar ^ (-(3 / 2 : ℝ)) * Real.sqrt (αBar ^ 2 * (Fintype.card ι : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_inner) (Real.rpow_nonneg hαBar_pos.le _)
      _ = αBar ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg αBar), Real.sqrt_sq hαBar_pos.le, ← mul_assoc]
        congr 1
        nth_rw 2 [← Real.rpow_one αBar]
        rw [← Real.rpow_add hαBar_pos]
        norm_num
  exact hstep1.trans (hstep2.trans_le (hstep3.trans (hstep4.trans (hstep5.trans_le hstep6))))

/-- Explicit-mean version of `dirichlet_l1_expectation_le` with coordinate means
$\mathbb{E}[\pi_j] = \alpha_j / \sum_{i \in \iota} \alpha_i$. -/
theorem dirichlet_l1_expectation_mean_le {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) :
    (∫ π : EuclideanSpace ℝ ι, ∑ j : ι, |π j - a j / ∑ i : ι, a i|
      ∂TauCeti.Probability.dirichletMeasure a) ≤
      (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) := by
  have heq : (fun π : EuclideanSpace ℝ ι ↦ ∑ j : ι, |π j - a j / ∑ i : ι, a i|) =
      fun π ↦ ∑ j : ι, |π j - ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a| := by
    ext π
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.Probability.integral_eval_dirichletMeasure ha j]
  rw [heq]
  exact dirichlet_l1_expectation_le ha

/-- General finite-index Dirichlet $L^1$ concentration: for $\pi \sim \mathrm{Dir}(\alpha)$ on a
nonempty finite index type $\iota$ with $\alpha_j > 0$, $\bar{\alpha} = \sum_j \alpha_j$, and
$\delta > 0$,
$\mathbb{P}(\sum_{j \in \iota} |\pi_j - \mathbb{E}[\pi_j]| \ge \bar{\alpha}^{-1/2} \sqrt{|\iota|}
  / \delta) \le \delta$. -/
theorem dirichletConcentration_fintype {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.dirichletMeasure a).real
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) / δ ≤
          ∑ j : ι, |π j - ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a|} ≤ δ := by
  let μ := TauCeti.Probability.dirichletMeasure a
  let _ : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  let f : EuclideanSpace ℝ ι → ℝ := fun π ↦ ∑ j : ι, |π j - ∫ x, x j ∂μ|
  let B : ℝ := (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ)
  have hαBar_pos : 0 < ∑ j : ι, a j := Finset.sum_pos (fun j _ ↦ ha j) Finset.univ_nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos hαBar_pos _) (Real.sqrt_pos.mpr hcard_pos)
  have hf_int : Integrable f μ := by
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((TauCeti.Probability.memLp_eval_dirichletMeasure (a := a) j 1).sub
      (memLp_const _)).integrable le_rfl |>.norm
  have hf_nonneg : 0 ≤ᵐ[μ] f :=
    Filter.Eventually.of_forall fun π ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (B / δ)
  have hexp : ∫ π, f π ∂μ ≤ B := dirichlet_l1_expectation_le ha
  have hbound : B / δ * μ.real {π | B / δ ≤ f π} ≤ B := hmarkov.trans hexp
  have hε_pos : 0 < B / δ := div_pos hB_pos hδ
  calc
    μ.real {π | B / δ ≤ f π} = (B / δ * μ.real {π | B / δ ≤ f π}) / (B / δ) := by
      field_simp [hε_pos.ne']
    _ ≤ B / (B / δ) := div_le_div_of_nonneg_right hbound hε_pos.le
    _ = δ := by field_simp [hB_pos.ne', hδ.ne']

/-- Explicit-mean, non-strict-tail (`≥`) version of `dirichletConcentration_fintype` with
coordinate means $\alpha_j / \sum_i \alpha_i$. -/
theorem dirichletConcentration_fintype_mean {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.dirichletMeasure a).real
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) / δ ≤
          ∑ j : ι, |π j - a j / ∑ i : ι, a i|} ≤ δ := by
  have heq : {π : EuclideanSpace ℝ ι |
      (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) / δ ≤
        ∑ j : ι, |π j - a j / ∑ i : ι, a i|} =
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) / δ ≤
          ∑ j : ι, |π j - ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a|} := by
    ext π
    simp only [Set.mem_ofPred_eq]
    have hsum : (∑ j : ι, |π j - a j / ∑ i : ι, a i|) =
        ∑ j : ι, |π j - ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.Probability.integral_eval_dirichletMeasure ha j]
    rw [hsum]
  rw [heq]
  exact dirichletConcentration_fintype ha hδ

/-- General finite-index strict-tail (`>`) Dirichlet $L^1$ concentration with explicit coordinate
means $\alpha_j / \sum_i \alpha_i$. -/
theorem dirichletConcentration_fintype_gt {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.dirichletMeasure a).real
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) / δ <
          ∑ j : ι, |π j - a j / ∑ i : ι, a i|} ≤ δ := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  have hsub : {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) / δ <
          ∑ j : ι, |π j - a j / ∑ i : ι, a i|} ⊆
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) / δ ≤
          ∑ j : ι, |π j - a j / ∑ i : ι, a i|} := by
    intro π hπ
    simp only [Set.mem_ofPred_eq] at hπ ⊢
    exact le_of_lt hπ
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (dirichletConcentration_fintype_mean ha hδ)

/-- Dirichlet $L^1$ concentration on `Fin k`: for $k \ge 1$,
$(\pi_1, \dots, \pi_k) \sim \mathrm{Dir}(\alpha_1, \dots, \alpha_k)$ with $\alpha_j > 0$,
$\bar{\alpha} := \sum_{j=1}^k \alpha_j$, and $\delta > 0$,
$\mathbb{P}(\sum_{j=1}^k |\pi_j - \mathbb{E}[\pi_j]| \ge \bar{\alpha}^{-1/2} \sqrt{k} / \delta)
  \le \delta$. -/
theorem diricheletConcentration {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℝ} (ha : ∀ j, 0 < a j)
    {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.dirichletMeasure a).real
      {π : EuclideanSpace ℝ (Fin k) |
        (∑ j : Fin k, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (k : ℝ) / δ ≤
          ∑ j : Fin k, |π j - ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a|} ≤ δ := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa [Fintype.card_fin] using dirichletConcentration_fintype ha hδ

/-- Standard-spelling companion to `diricheletConcentration` for Dirichlet $L^1$ concentration on
`Fin k`. -/
theorem dirichletConcentration {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℝ} (ha : ∀ j, 0 < a j)
    {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.dirichletMeasure a).real
      {π : EuclideanSpace ℝ (Fin k) |
        (∑ j : Fin k, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (k : ℝ) / δ ≤
          ∑ j : Fin k, |π j - ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a|} ≤ δ :=
  diricheletConcentration hk ha hδ

/-- Strict-tail (`>`) Dirichlet $L^1$ concentration on `Fin k`. -/
theorem dirichletConcentration_gt {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℝ} (ha : ∀ j, 0 < a j)
    {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.dirichletMeasure a).real
      {π : EuclideanSpace ℝ (Fin k) |
        (∑ j : Fin k, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (k : ℝ) / δ <
          ∑ j : Fin k, |π j - ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a|} ≤ δ := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  have hsub : {π : EuclideanSpace ℝ (Fin k) |
        (∑ j : Fin k, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (k : ℝ) / δ <
          ∑ j : Fin k, |π j - ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a|} ⊆
      {π : EuclideanSpace ℝ (Fin k) |
        (∑ j : Fin k, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (k : ℝ) / δ ≤
          ∑ j : Fin k, |π j - ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a|} := by
    intro π h
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (diricheletConcentration hk ha hδ)

/-- Random-variable (`HasLaw`) form of strict-tail Dirichlet $L^1$ concentration. -/
theorem HasLaw.dirichletConcentration_gt {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ ι} {a : ι → ℝ}
    (hY : HasLaw Y (TauCeti.Probability.dirichletMeasure a) P) (ha : ∀ j, 0 < a j)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω : Ω |
      (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) / δ <
        ∑ j : ι, |Y ω j - a j / ∑ i : ι, a i|} ≤ δ := by
  have hmeas : MeasurableSet {π : EuclideanSpace ℝ ι |
      (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) / δ <
        ∑ j : ι, |π j - a j / ∑ i : ι, a i|} := by
    refine isOpen_lt continuous_const ?_ |>.measurableSet
    have hproj : ∀ j : ι, Continuous (fun π : EuclideanSpace ℝ ι ↦ π j) :=
      fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    fun_prop
  rw [hY.measureReal_eq hmeas]
  exact dirichletConcentration_fintype_gt ha hδ

/-! ### Partition-aggregated Dirichlet concentration -/

/-- Partition-aggregated Dirichlet concentration via a surjective cell-grouping map
$g : \iota \to \kappa$: if $\pi \sim \mathrm{Dir}(\alpha)$ with $\alpha_j > 0$ and
$g : \iota \to \kappa$ is surjective (so its fibers $\{j \in \iota \mid g(j) = s\}$ partition
$\iota$ into nonempty cells), then the fiber sums $(\sum_{g(j) = s} \pi_j)_{s \in \kappa}$ follow
$\mathrm{Dir}((\sum_{g(j) = s} \alpha_j)_{s \in \kappa})$ with total concentration
$\sum_{j \in \iota} \alpha_j$, yielding for every $\delta > 0$:
$\mathbb{P}(\sum_{s \in \kappa} |\sum_{g(j)=s} \pi_j - \sum_{g(j)=s} \alpha_j / \sum_i \alpha_i|
  > (\sum_j \alpha_j)^{-1/2} \sqrt{|\kappa|} / \delta) \le \delta$. -/
theorem dirichletConcentration_fiber_gt {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [DecidableEq κ] {g : ι → κ} (hg : Function.Surjective g) {a : ι → ℝ}
    (ha : ∀ j, 0 < a j) {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.dirichletMeasure a).real
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card κ : ℝ) / δ <
          ∑ s : κ,
            |(∑ j with g j = s, π j) - (∑ j with g j = s, a j / ∑ i : ι, a i)|} ≤ δ := by
  let b : κ → ℝ := fun s ↦ ∑ j with g j = s, a j
  have hb_pos : ∀ s : κ, 0 < b s := by
    intro s
    obtain ⟨j₀, hj₀⟩ := hg s
    exact Finset.sum_pos (fun j _ ↦ ha j) ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hsum_b : ∑ s : κ, b s = ∑ j : ι, a j := by
    simpa [b] using (Finset.sum_fiberwise (Finset.univ : Finset ι) g a)
  have hmap := TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure hg ha
  let S : Set (EuclideanSpace ℝ κ) :=
    {y : EuclideanSpace ℝ κ |
      (∑ s : κ, b s) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card κ : ℝ) / δ <
        ∑ s : κ, |y s - b s / ∑ t : κ, b t|}
  have hS_meas : MeasurableSet S := by
    refine isOpen_lt continuous_const ?_ |>.measurableSet
    have hproj : ∀ s : κ, Continuous (fun y : EuclideanSpace ℝ κ ↦ y s) :=
      fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).continuous
    fun_prop
  have hbound : (TauCeti.Probability.dirichletMeasure b).real S ≤ δ :=
    dirichletConcentration_fintype_gt hb_pos hδ
  have hpre : (TauCeti.Probability.dirichletMeasure b).real S =
      (TauCeti.Probability.dirichletMeasure a).real (TauCeti.euclideanFiberSum g ⁻¹' S) := by
    rw [← hmap, Measure.real_def, Measure.real_def,
      Measure.map_apply (TauCeti.measurable_euclideanFiberSum g) hS_meas]
  have hset_eq : TauCeti.euclideanFiberSum g ⁻¹' S =
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card κ : ℝ) / δ <
          ∑ s : κ, |(∑ j with g j = s, π j) - (∑ j with g j = s, a j / ∑ i : ι, a i)|} := by
    ext π
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, hsum_b, TauCeti.euclideanFiberSum_apply]
    have hmean_eq : ∀ s : κ, b s / ∑ j : ι, a j = ∑ j with g j = s, a j / ∑ i : ι, a i := by
      intro s
      simp [b, Finset.sum_div]
    simp only [hmean_eq]
  rw [← hset_eq, ← hpre]
  exact hbound

/-- Partition-aggregated Dirichlet concentration indexed by an explicit family of
pairwise-disjoint nonempty finsets $I : \kappa \to \mathrm{Finset}\ \iota$ covering $\iota$,
without requiring any `DecidableEq` binder on $\iota$ or $\kappa$. -/
theorem dirichletConcentration_partition_gt {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] {I : κ → Finset ι} (hnonempty : ∀ s : κ, (I s).Nonempty)
    (hdisj : ∀ s₁ s₂ : κ, s₁ ≠ s₂ → Disjoint (I s₁) (I s₂))
    (hcover : ∀ j : ι, ∃ s : κ, j ∈ I s) {a : ι → ℝ} (ha : ∀ j, 0 < a j)
    {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.dirichletMeasure a).real
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card κ : ℝ) / δ <
          ∑ s : κ,
            |(∑ j ∈ I s, π j) -
              (∑ j ∈ I s, ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a)|} ≤ δ := by
  classical
  let ⟨s₀⟩ := ‹Nonempty κ›
  let ⟨j₀, _⟩ := hnonempty s₀
  let _ : Nonempty ι := ⟨j₀⟩
  let g : ι → κ := fun j ↦ Classical.choose (hcover j)
  have hg_mem : ∀ j : ι, j ∈ I (g j) := fun j ↦ Classical.choose_spec (hcover j)
  have hg_iff : ∀ (j : ι) (s : κ), g j = s ↔ j ∈ I s := by
    intro j s
    constructor
    · rintro rfl
      exact hg_mem j
    · intro hjs
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (g j) s hne) (hg_mem j) hjs
  have hg_surj : Function.Surjective g := by
    intro s
    obtain ⟨j, hj⟩ := hnonempty s
    exact ⟨j, (hg_iff j s).mpr hj⟩
  have hfilter : ∀ s : κ, Finset.univ.filter (fun j : ι ↦ g j = s) = I s := by
    intro s
    ext j
    simp [hg_iff j s]
  have hset : {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card κ : ℝ) / δ <
          ∑ s : κ,
            |(∑ j ∈ I s, π j) -
              (∑ j ∈ I s, ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a)|} =
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card κ : ℝ) / δ <
          ∑ s : κ,
            |(∑ j with g j = s, π j) - (∑ j with g j = s, a j / ∑ i : ι, a i)|} := by
    ext π
    simp only [Set.mem_ofPred_eq, hfilter]
    have hmean : ∀ s : κ,
        (∑ j ∈ I s, ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a) =
          ∑ j ∈ I s, a j / ∑ i : ι, a i := by
      intro s
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact TauCeti.Probability.integral_eval_dirichletMeasure ha j
    simp only [hmean]
  rw [hset]
  exact dirichletConcentration_fiber_gt hg_surj ha hδ

/-- Explicit-mean version of `dirichletConcentration_partition_gt` with coordinate means
$\alpha_j / \sum_{i \in \iota} \alpha_i$. -/
theorem dirichletConcentration_partition_mean_gt {ι κ : Type*} [Fintype ι]
    [Fintype κ] [Nonempty κ] {I : κ → Finset ι} (hnonempty : ∀ s : κ, (I s).Nonempty)
    (hdisj : ∀ s₁ s₂ : κ, s₁ ≠ s₂ → Disjoint (I s₁) (I s₂))
    (hcover : ∀ j : ι, ∃ s : κ, j ∈ I s) {a : ι → ℝ} (ha : ∀ j, 0 < a j)
    {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.dirichletMeasure a).real
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card κ : ℝ) / δ <
          ∑ s : κ, |(∑ j ∈ I s, π j) - (∑ j ∈ I s, a j / ∑ i : ι, a i)|} ≤ δ := by
  let ⟨s₀⟩ := ‹Nonempty κ›
  let ⟨j₀, _⟩ := hnonempty s₀
  let _ : Nonempty ι := ⟨j₀⟩
  have hset : {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card κ : ℝ) / δ <
          ∑ s : κ, |(∑ j ∈ I s, π j) - (∑ j ∈ I s, a j / ∑ i : ι, a i)|} =
      {π : EuclideanSpace ℝ ι |
        (∑ j : ι, a j) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Fintype.card κ : ℝ) / δ <
          ∑ s : κ,
            |(∑ j ∈ I s, π j) -
              (∑ j ∈ I s, ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a)|} := by
    ext π
    simp only [Set.mem_ofPred_eq]
    have hmean : ∀ s : κ,
        (∑ j ∈ I s, a j / ∑ i : ι, a i) =
          ∑ j ∈ I s, ∫ x, x j ∂TauCeti.Probability.dirichletMeasure a := by
      intro s
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (TauCeti.Probability.integral_eval_dirichletMeasure ha j).symm
    simp only [hmean]
  rw [hset]
  exact dirichletConcentration_partition_gt hnonempty hdisj hcover ha hδ

end Papers.arxiv_2307_10099
