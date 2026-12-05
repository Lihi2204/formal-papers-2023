module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaitanya Goswami, Amanda Merkley, Pulkit
   Grover, "Computing Unique Information for Poisson and Multinomial Systems", arXiv:2305.07013
   (v1), https://arxiv.org/abs/2305.07013v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2305_07013.PoissonIncidence

import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Multivariate Poisson Distribution with Truncated Higher-Order Covariance

This module formalizes the probability measure construction, closed-form probability mass function
(PMF) derivation, and low-order specializations ($d' = 1$, $d = d' = 1$, and $d = d' = 2$) for the
$d$-dimensional multivariate Poisson distribution $\mathrm{Poisson}(d, d', \boldsymbol{\Lambda})$
with covariance truncated at order $d'$ from Section II-A and Appendix B of Goswami, Merkley, and
Grover (`arXiv:2305.07013v1`), building on `Papers.arxiv_2305_07013.PoissonIncidence`.

## Main declarations

* `Papers.arxiv_2305_07013.generatorPoissonMeasure`,
  `Papers.arxiv_2305_07013.multivariatePoissonMeasure`,
  `Papers.arxiv_2305_07013.measurable_generatorPoissonMeasure`,
  `Papers.arxiv_2305_07013.measurable_multivariatePoissonMeasure`:
  the product measure of mutually independent generator Poisson distributions, its pushforward
  under $A$ defining $\mathrm{Poisson}(d, d', \boldsymbol{\Lambda})$, and Giry-monad measurability
  in $\boldsymbol{\Lambda}$.
* `Papers.arxiv_2305_07013.generatorPoissonMeasure_real_singleton`,
  `Papers.arxiv_2305_07013.generatorPoissonMeasure_real_singleton_ne_pos_exp`,
  `Papers.arxiv_2305_07013.multivariatePoissonQ`,
  `Papers.arxiv_2305_07013.multivariatePoissonMeasure_real_singleton_eq_closed_form`:
  generator PMF (plus counterexample to the omitted minus sign in Appendix B eq. (85)), the
  factorial weight $Q(\mathbf{k}, \mathbf{k}')$, and the factored closed-form PMF of
  $\mathrm{Poisson}(d, d', \boldsymbol{\Lambda})$.
* `Papers.arxiv_2305_07013.multivariatePoissonMeasure_one_eq_pi`,
  `Papers.arxiv_2305_07013.multivariatePoissonMeasure_one_one_real_singleton`,
  `Papers.arxiv_2305_07013.pairGenIdx`,
  `Papers.arxiv_2305_07013.higherPairGenIdx`,
  `Papers.arxiv_2305_07013.applyIncidenceMatrix_two_two_zero`,
  `Papers.arxiv_2305_07013.applyIncidenceMatrix_two_two_one`:
  specializations to $d' = 1$ (independent Poisson components), $d = d' = 1$ (scalar Poisson law),
  and $d = d' = 2$ (bivariate shared-generator decomposition).

## Source correspondence

* Section II-A:
  - Bivariate generator decomposition (eqs. (1)–(2), lines 287–289) ->
    `applyIncidenceMatrix_two_two_zero`, `applyIncidenceMatrix_two_two_one`.
  - Vector form $\mathbf{K} = A \mathbf{K}^g$ (`\label{eq:poisson:dependent_defn}`, line 316) ->
    `multivariatePoissonMeasure`.
  - Closed-form PMF and $Q(\mathbf{k}, \mathbf{k}')$ (`\label{eq:poisson_multivariate:pmf}`,
    lines 342–352) -> `multivariatePoissonQ`,
    `multivariatePoissonMeasure_real_singleton_eq_closed_form`.
  - Independent $d' = 1$ and scalar $d = d' = 1$ reductions (lines 353–356) ->
    `multivariatePoissonMeasure_one_eq_pi`, `multivariatePoissonMeasure_one_one_real_singleton`.
* Appendix B:
  - Fiber-sum PMF -> `multivariatePoissonMeasure_real_singleton_eq_sum_fiber`.
  - Product generator PMF ->
    `generatorPoissonMeasure_real_singleton`, `generatorPoissonMeasure_real_singleton_ne_pos_exp`,
    `multivariatePoissonMeasure_real_singleton_eq_exp_mul_sum_fiber`.
  - Reduced PMF over $C(\mathbf{k})$ ->
    `multivariatePoissonMeasure_real_singleton_eq_sum_higherConstraint_div_factorial`,
    `multivariatePoissonMeasure_real_singleton_eq_sum_higherConstraint_mul_Q`,
    `multivariatePoissonMeasure_real_singleton_eq_closed_form`.

## Formalization Notes

* In Appendix B, eq. (85) (`\label{eq:pmf:2}`, line 1332), the displayed scalar Poisson factor
  omits the minus sign in the exponent, writing $e^{\lambda_{i_1,\dots,i_j}}$ instead of
  $e^{-\lambda_{i_1,\dots,i_j}}$; the subsequent line eq. (86) (`\label{eq:pmf:4}`, line 1340) uses
  the intended factor $e^{-\mathbf{1}^T \boldsymbol{\Lambda}}$ (disproved for the positive-exponent
  expression by `generatorPoissonMeasure_real_singleton_ne_pos_exp` and repaired by
  `generatorPoissonMeasure_real_singleton`).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal Nat ENNReal

namespace Papers.arxiv_2305_07013

/-! ### 1. Multivariate Poisson measure $\mathrm{Poisson}(d, d', \boldsymbol{\Lambda})$ and PMF -/

/-- The joint distribution of the mutually independent Poisson generator vector
$\mathbf{K}^g = (K_\alpha^g)_{\alpha \in \mathrm{GenIdx}\ d\ d'}$ with rate vector
$\boldsymbol{\Lambda} : \mathrm{GenIdx}\ d\ d' \to \mathbb{R}_{\ge 0}$, defined as the product
measure $\bigotimes_\alpha \mathrm{Poisson}(\Lambda_\alpha)$. -/
noncomputable def generatorPoissonMeasure (d d' : ℕ) (Λ : GenIdx d d' → ℝ≥0) :
    Measure (GenIdx d d' → ℕ) :=
  Measure.pi (fun α ↦ poissonMeasure (Λ α))

theorem generatorPoissonMeasure_def (d d' : ℕ) (Λ : GenIdx d d' → ℝ≥0) :
    generatorPoissonMeasure d d' Λ = Measure.pi (fun α ↦ poissonMeasure (Λ α)) := by
  rfl

/-- The generator product measure is a probability measure. -/
instance instIsProbabilityMeasureGeneratorPoissonMeasure (d d' : ℕ)
    (Λ : GenIdx d d' → ℝ≥0) :
    IsProbabilityMeasure (generatorPoissonMeasure d d' Λ) := by
  rw [generatorPoissonMeasure_def]
  infer_instance

/-- The $d$-dimensional multivariate Poisson distribution
$\mathrm{Poisson}(d, d', \boldsymbol{\Lambda})$ with covariance truncated at order $d'$, defined as
the pushforward of `generatorPoissonMeasure d d' Λ` under the incidence matrix map
$\mathbf{K}^g \mapsto A \mathbf{K}^g$. -/
noncomputable def multivariatePoissonMeasure (d d' : ℕ) (Λ : GenIdx d d' → ℝ≥0) :
    Measure (Fin d → ℕ) :=
  (generatorPoissonMeasure d d' Λ).map (applyIncidenceMatrix d d')

theorem multivariatePoissonMeasure_def (d d' : ℕ) (Λ : GenIdx d d' → ℝ≥0) :
    multivariatePoissonMeasure d d' Λ =
      (generatorPoissonMeasure d d' Λ).map (applyIncidenceMatrix d d') := by
  rfl

/-- The multivariate Poisson distribution $\mathrm{Poisson}(d, d', \boldsymbol{\Lambda})$ is a
probability measure. -/
instance instIsProbabilityMeasureMultivariatePoissonMeasure (d d' : ℕ)
    (Λ : GenIdx d d' → ℝ≥0) :
    IsProbabilityMeasure (multivariatePoissonMeasure d d' Λ) := by
  rw [multivariatePoissonMeasure_def]
  infer_instance

/-- The generator product measure `generatorPoissonMeasure d d'` is measurable in the rate vector
$\boldsymbol{\Lambda}$. -/
theorem measurable_generatorPoissonMeasure (d d' : ℕ) :
    Measurable (generatorPoissonMeasure d d') :=
  TauCeti.Probability.measurable_pi_poissonMeasure

/-- The multivariate Poisson measure `multivariatePoissonMeasure d d'` is measurable in the rate
vector $\boldsymbol{\Lambda}$. -/
theorem measurable_multivariatePoissonMeasure (d d' : ℕ) :
    Measurable (multivariatePoissonMeasure d d') :=
  (Measure.measurable_map (applyIncidenceMatrix d d') Measurable.of_discrete).comp
    (measurable_generatorPoissonMeasure d d')

/-- The probability mass function of the mutually independent generator vector $\mathbf{K}^g$
equals $e^{-\mathbf{1}^T \boldsymbol{\Lambda}}
  \prod_\alpha \frac{\Lambda_\alpha^{k_\alpha^g}}{k_\alpha^g!}$
(Appendix B, eq. (85)). -/
theorem generatorPoissonMeasure_real_singleton (d d' : ℕ) (Λ : GenIdx d d' → ℝ≥0)
    (kg : GenIdx d d' → ℕ) :
    (generatorPoissonMeasure d d' Λ).real {kg} =
      Real.exp (- ∑ α : GenIdx d d', (Λ α : ℝ)) *
        ∏ α : GenIdx d d', ((Λ α : ℝ) ^ kg α / (kg α).factorial) := by
  rw [measureReal_def, generatorPoissonMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, poissonMeasure_real_singleton, mul_div_assoc]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- Counterexample to the omitted minus sign in Appendix B, eq. (85): for
$d = d' = 1$, positive rate $\lambda_1 = 1 > 0$, and $\mathbf{k}^g = \mathbf{0}$, the generator PMF
does not equal $\prod_\alpha e^{\lambda_\alpha} \frac{\lambda_\alpha^{k_\alpha^g}}{k_\alpha^g!}$. -/
theorem generatorPoissonMeasure_real_singleton_ne_pos_exp :
    ∃ (Λ : GenIdx 1 1 → ℝ≥0) (kg : GenIdx 1 1 → ℕ),
      (∀ α, 0 < Λ α) ∧
      (generatorPoissonMeasure 1 1 Λ).real {kg} ≠
        ∏ α : GenIdx 1 1,
          (Real.exp (Λ α : ℝ) * ((Λ α : ℝ) ^ kg α / (kg α).factorial)) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ zero_lt_one, ?_⟩
  rw [generatorPoissonMeasure_real_singleton]
  have huniv : (Finset.univ : Finset (GenIdx 1 1)) = {singletonGenIdx le_rfl 0} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_univ _, fun α _ ↦ GenIdx.ext ?_⟩
    have hcard : α.1.card = 1 := by
      have := α.one_le_card
      have := α.card_le
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    rw [Fin.fin_one_eq_zero i] at hi
    simpa using hi
  rw [huniv, Finset.sum_singleton, Finset.prod_singleton, Finset.prod_singleton]
  norm_num

private theorem measureReal_coe_finset {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (s : Finset X) :
    μ.real (s : Set X) = ∑ x ∈ s, μ.real {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      measureReal_union (Set.disjoint_singleton_left.mpr ha) MeasurableSet.of_discrete,
      Finset.sum_insert ha, ih]

/-- The PMF of $\mathbf{K} = A \mathbf{K}^g \sim \mathrm{Poisson}(d, d', \boldsymbol{\Lambda})$ at
$\mathbf{k}$ is the sum of generator PMFs over the finite fiber
$\mathcal{S}_{\mathbf{k}} = \{\mathbf{k}^g \mid A \mathbf{k}^g = \mathbf{k}\}$
(Appendix B, eq. (84)). -/
theorem multivariatePoissonMeasure_real_singleton_eq_sum_fiber (d d' : ℕ)
    (Λ : GenIdx d d' → ℝ≥0) (k : Fin d → ℕ) :
    (multivariatePoissonMeasure d d' Λ).real {k} =
      ∑ kg ∈ generatorFiberFinset d d' k, (generatorPoissonMeasure d d' Λ).real {kg} := by
  rw [multivariatePoissonMeasure_def,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : applyIncidenceMatrix d d' ⁻¹' {k} = (generatorFiberFinset d d' k : Set _) := by
    ext kg
    simp
  rw [hpre, measureReal_coe_finset]

/-- The fiber-sum PMF of $\mathrm{Poisson}(d, d', \boldsymbol{\Lambda})$ with the common factor
$e^{-\mathbf{1}^T \boldsymbol{\Lambda}}$ factored out (Appendix B, eq. (86)). -/
theorem multivariatePoissonMeasure_real_singleton_eq_exp_mul_sum_fiber (d d' : ℕ)
    (Λ : GenIdx d d' → ℝ≥0) (k : Fin d → ℕ) :
    (multivariatePoissonMeasure d d' Λ).real {k} =
      Real.exp (- ∑ α : GenIdx d d', (Λ α : ℝ)) *
        ∑ kg ∈ generatorFiberFinset d d' k,
          ∏ α : GenIdx d d', ((Λ α : ℝ) ^ kg α / (kg α).factorial) := by
  rw [multivariatePoissonMeasure_real_singleton_eq_sum_fiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kg _ ↦ ?_
  exact generatorPoissonMeasure_real_singleton d d' Λ kg

/-- The factorial weight
$Q(\mathbf{k}, \mathbf{k}') = \left(\prod_{i=1}^d \frac{1}{(k_i - (A' \mathbf{k}')_i)!}\right)
\left(\prod_{\alpha \in \mathrm{HigherGenIdx}\ d\ d'} \frac{1}{k'_\alpha!}\right)$
appearing in the closed-form PMF of $\mathrm{Poisson}(d, d', \boldsymbol{\Lambda})$
(eq. (6), line 351, and Appendix B, eq. (89)). -/
noncomputable def multivariatePoissonQ (d d' : ℕ) (k : Fin d → ℕ)
    (k' : HigherGenIdx d d' → ℕ) : ℝ :=
  (∏ i : Fin d, (1 / ((k i - applyHigherIncidence d d' k' i).factorial : ℝ))) *
    (∏ α : HigherGenIdx d d', (1 / ((k' α).factorial : ℝ)))

theorem multivariatePoissonQ_def (d d' : ℕ) (k : Fin d → ℕ)
    (k' : HigherGenIdx d d' → ℕ) :
    multivariatePoissonQ d d' k k' =
      (∏ i : Fin d, (1 / ((k i - applyHigherIncidence d d' k' i).factorial : ℝ))) *
        (∏ α : HigherGenIdx d d', (1 / ((k' α).factorial : ℝ))) := by
  rfl

/-- The factorial weight $Q(\mathbf{k}, \mathbf{k}')$ is strictly positive. -/
theorem multivariatePoissonQ_pos (d d' : ℕ) (k : Fin d → ℕ)
    (k' : HigherGenIdx d d' → ℕ) :
    0 < multivariatePoissonQ d d' k k' := by
  rw [multivariatePoissonQ_def]
  positivity

/-- Substituting $k_i^g = k_i - (A' \mathbf{k}')_i$ reduces the fiber sum over
$\mathcal{S}_{\mathbf{k}}$ to a sum over the higher-order constraint set $C(\mathbf{k})$
(Appendix B, eq. (88)). -/
theorem multivariatePoissonMeasure_real_singleton_eq_sum_higherConstraint_div_factorial
    {d d' : ℕ} (hd' : 1 ≤ d') (Λ : GenIdx d d' → ℝ≥0) (k : Fin d → ℕ) :
    (multivariatePoissonMeasure d d' Λ).real {k} =
      Real.exp (- ∑ α : GenIdx d d', (Λ α : ℝ)) *
        ∑ k' ∈ higherConstraintFinset d d' k,
          ((∏ i : Fin d,
              (Λ (singletonGenIdx hd' i) : ℝ) ^ (k i - applyHigherIncidence d d' k' i) /
                (k i - applyHigherIncidence d d' k' i).factorial) *
            (∏ α : HigherGenIdx d d',
              (Λ (coeHigherGenIdx α) : ℝ) ^ k' α / (k' α).factorial)) := by
  rw [multivariatePoissonMeasure_real_singleton_eq_exp_mul_sum_fiber,
    sum_generatorFiberFinset_eq_sum_higherConstraintFinset hd']
  congr 1
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [prod_genIdx_eq_mul hd']
  simp

/-- Separating the factorial denominator terms into $Q(\mathbf{k}, \mathbf{k}')$ inside the
higher-order constraint sum (Appendix B, eq. (90)). -/
theorem multivariatePoissonMeasure_real_singleton_eq_sum_higherConstraint_mul_Q
    {d d' : ℕ} (hd' : 1 ≤ d') (Λ : GenIdx d d' → ℝ≥0) (k : Fin d → ℕ) :
    (multivariatePoissonMeasure d d' Λ).real {k} =
      Real.exp (- ∑ α : GenIdx d d', (Λ α : ℝ)) *
        ∑ k' ∈ higherConstraintFinset d d' k,
          ((∏ i : Fin d,
              (Λ (singletonGenIdx hd' i) : ℝ) ^ (k i - applyHigherIncidence d d' k' i)) *
            (∏ α : HigherGenIdx d d', (Λ (coeHigherGenIdx α) : ℝ) ^ k' α)) *
          multivariatePoissonQ d d' k k' := by
  rw [multivariatePoissonMeasure_real_singleton_eq_sum_higherConstraint_div_factorial hd']
  congr 1
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [multivariatePoissonQ_def]
  simp only [div_eq_mul_inv, one_mul, Finset.prod_mul_distrib]
  ring

private theorem prod_pow_applyHigherIncidence {d d' : ℕ} (r : Fin d → ℝ)
    (k' : HigherGenIdx d d' → ℕ) :
    ∏ i : Fin d, r i ^ applyHigherIncidence d d' k' i =
      ∏ α : HigherGenIdx d d', (∏ i ∈ α.1, r i) ^ k' α := by
  have h1 : ∀ i : Fin d,
      r i ^ applyHigherIncidence d d' k' i =
        ∏ α : HigherGenIdx d d', (if i ∈ α.1 then r i ^ k' α else 1) := by
    intro i
    rw [applyHigherIncidence_apply, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [← Finset.prod_filter, Finset.filter_univ_mem, Finset.prod_pow]

/-- The closed-form probability mass function of the truncated multivariate Poisson distribution
$\mathrm{Poisson}(d, d', \boldsymbol{\Lambda})$ when all main-effect rates $\lambda_i$ are strictly
positive (Section II-A, eq. (5), and Appendix B, eq. (92)):
$$P(\mathbf{K} = \mathbf{k}) = e^{-\mathbf{1}^T \boldsymbol{\Lambda}}
  \left(\prod_{i=1}^d \lambda_i^{k_i}\right)
  \sum_{\mathbf{k}' \in C(\mathbf{k})}
  \left(\prod_{\alpha \in \mathrm{HigherGenIdx}\ d\ d'}
    \left(\frac{\lambda_\alpha}{\prod_{i \in \alpha} \lambda_i}\right)^{k'_\alpha}\right)
  Q(\mathbf{k}, \mathbf{k}').$$ -/
theorem multivariatePoissonMeasure_real_singleton_eq_closed_form
    {d d' : ℕ} (hd' : 1 ≤ d') (Λ : GenIdx d d' → ℝ≥0)
    (hΛ : ∀ i : Fin d, 0 < Λ (singletonGenIdx hd' i)) (k : Fin d → ℕ) :
    (multivariatePoissonMeasure d d' Λ).real {k} =
      Real.exp (- ∑ α : GenIdx d d', (Λ α : ℝ)) *
        (∏ i : Fin d, (Λ (singletonGenIdx hd' i) : ℝ) ^ k i) *
        ∑ k' ∈ higherConstraintFinset d d' k,
          (∏ α : HigherGenIdx d d',
            ((Λ (coeHigherGenIdx α) : ℝ) /
              ∏ i ∈ α.1, (Λ (singletonGenIdx hd' i) : ℝ)) ^ k' α) *
          multivariatePoissonQ d d' k k' := by
  rw [multivariatePoissonMeasure_real_singleton_eq_sum_higherConstraint_mul_Q hd', mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  rw [← mul_assoc]
  congr 1
  have hk'_le := (mem_higherConstraintFinset_iff d d' k k').mp hk'
  have hsplit :
      ∏ i : Fin d, (Λ (singletonGenIdx hd' i) : ℝ) ^ k i =
        (∏ i : Fin d,
          (Λ (singletonGenIdx hd' i) : ℝ) ^ (k i - applyHigherIncidence d d' k' i)) *
        (∏ i : Fin d,
          (Λ (singletonGenIdx hd' i) : ℝ) ^ applyHigherIncidence d d' k' i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_add, Nat.sub_add_cancel (hk'_le i)]
  rw [hsplit, prod_pow_applyHigherIncidence, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  have hprod_ne : (∏ i ∈ α.1, (Λ (singletonGenIdx hd' i) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_of_gt (NNReal.coe_pos.mpr (hΛ i))
  rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hprod_ne)]

/-! ### 2. Specializations: $d' = 1$ independent product, $d = d' = 1$ scalar, and $d = d' = 2$ -/

/-- When $d' = 1$, there are no higher-order generator indices ($2 \le |\alpha| \le 1$ is empty). -/
instance instIsEmptyHigherGenIdxOne (d : ℕ) : IsEmpty (HigherGenIdx d 1) :=
  ⟨fun α ↦ by
    have h2 := α.two_le_card
    have h1 := α.card_le
    omega⟩

/-- When $d' = 1$, `applyHigherIncidence` is identically zero. -/
theorem applyHigherIncidence_one (d : ℕ) (k' : HigherGenIdx d 1 → ℕ) (l : Fin d) :
    applyHigherIncidence d 1 k' l = 0 := by
  simp

/-- When $d' = 1$, the incidence matrix action is simply evaluation on singletons:
$(A \mathbf{k}^g)_i = k_{\{i\}}^g$. -/
theorem applyIncidenceMatrix_one (d : ℕ) (kg : GenIdx d 1 → ℕ) (i : Fin d) :
    applyIncidenceMatrix d 1 kg i = kg (singletonGenIdx le_rfl i) := by
  rw [applyIncidenceMatrix_eq_singleton_add_higher le_rfl, applyHigherIncidence_one, add_zero]

/-- For $d' = 1$, `singletonGenIdx` gives an equivalence
$\mathrm{Fin}\ d \simeq \mathrm{GenIdx}\ d\ 1$. -/
def finEquivGenIdxOne (d : ℕ) : Fin d ≃ GenIdx d 1 :=
  (Equiv.sumEmpty (Fin d) (HigherGenIdx d 1)).symm.trans (genIdxEquivSum (d := d) le_rfl)

@[simp]
theorem finEquivGenIdxOne_apply (d : ℕ) (i : Fin d) :
    finEquivGenIdxOne d i = singletonGenIdx le_rfl i := by
  simp [finEquivGenIdxOne]

@[simp]
theorem finEquivGenIdxOne_symm_singleton (d : ℕ) (i : Fin d) :
    (finEquivGenIdxOne d).symm (singletonGenIdx le_rfl i) = i := by
  rw [← finEquivGenIdxOne_apply, Equiv.symm_apply_apply]

/-- When $d' = 1$, $\mathrm{Poisson}(d, 1, \boldsymbol{\Lambda})$ reduces to the product measure of
$d$ mutually independent scalar Poisson distributions with rates $\Lambda_{\{i\}}$
(Section II-A, line 353). -/
theorem multivariatePoissonMeasure_one_eq_pi (d : ℕ) (Λ : GenIdx d 1 → ℝ≥0) :
    multivariatePoissonMeasure d 1 Λ =
      Measure.pi (fun i : Fin d ↦ poissonMeasure (Λ (singletonGenIdx le_rfl i))) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [multivariatePoissonMeasure_def,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.univ_pi hs)]
  have hpre :
      applyIncidenceMatrix d 1 ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun α : GenIdx d 1 ↦ s ((finEquivGenIdxOne d).symm α)) := by
    ext kg
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      applyIncidenceMatrix_one]
    exact ⟨fun h α ↦ by
        have h' := h ((finEquivGenIdxOne d).symm α)
        rwa [← finEquivGenIdxOne_apply, Equiv.apply_symm_apply] at h',
      fun h i ↦ by
        simpa [← finEquivGenIdxOne_apply] using h (finEquivGenIdxOne d i)⟩
  rw [hpre, generatorPoissonMeasure_def, Measure.pi_pi, ← (finEquivGenIdxOne d).prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- When $d = 1$ and $d' = 1$, the PMF of $\mathrm{Poisson}(1, 1, \boldsymbol{\Lambda})$ recovers
the scalar Poisson PMF $\frac{e^{-\lambda} \lambda^k}{k!}$
(Section II-A, eq. (7), lines 354–356). -/
theorem multivariatePoissonMeasure_one_one_real_singleton
    (Λ : GenIdx 1 1 → ℝ≥0) (k : Fin 1 → ℕ) :
    (multivariatePoissonMeasure 1 1 Λ).real {k} =
      Real.exp (- (Λ (singletonGenIdx le_rfl 0) : ℝ)) *
        (Λ (singletonGenIdx le_rfl 0) : ℝ) ^ k 0 / (k 0).factorial := by
  rw [multivariatePoissonMeasure_one_eq_pi, measureReal_def, Measure.pi_singleton,
    Fin.prod_univ_one, ← measureReal_def, poissonMeasure_real_singleton]

/-- The pair generator index $\{0, 1\} \in \mathrm{GenIdx}\ 2\ 2$ corresponding to the shared
generator $K_{1,2}^g$ in the bivariate Poisson distribution ($d = 2, d' = 2$). -/
def pairGenIdx : GenIdx 2 2 :=
  ⟨({0, 1} : Finset (Fin 2)), by
    rw [mem_genFinset_iff, Finset.card_pair Fin.zero_ne_one]
    exact ⟨Nat.le_succ 1, le_rfl⟩⟩

theorem pairGenIdx_def :
    pairGenIdx =
      ⟨({0, 1} : Finset (Fin 2)), by
        rw [mem_genFinset_iff, Finset.card_pair Fin.zero_ne_one]
        exact ⟨Nat.le_succ 1, le_rfl⟩⟩ := by
  rfl

@[simp]
theorem pairGenIdx_coe : pairGenIdx.1 = ({0, 1} : Finset (Fin 2)) := by
  rfl

/-- The higher-order pair generator index $\{0, 1\} \in \mathrm{HigherGenIdx}\ 2\ 2$. -/
def higherPairGenIdx : HigherGenIdx 2 2 :=
  ⟨({0, 1} : Finset (Fin 2)), by
    rw [mem_higherGenFinset_iff, Finset.card_pair Fin.zero_ne_one]
    exact ⟨le_rfl, le_rfl⟩⟩

theorem higherPairGenIdx_def :
    higherPairGenIdx =
      ⟨({0, 1} : Finset (Fin 2)), by
        rw [mem_higherGenFinset_iff, Finset.card_pair Fin.zero_ne_one]
        exact ⟨le_rfl, le_rfl⟩⟩ := by
  rfl

@[simp]
theorem higherPairGenIdx_coe : higherPairGenIdx.1 = ({0, 1} : Finset (Fin 2)) := by
  rfl

@[simp]
theorem coeHigherGenIdx_higherPairGenIdx :
    coeHigherGenIdx higherPairGenIdx = pairGenIdx := by
  ext
  simp

private theorem univ_higherGenIdx_two_two :
    (Finset.univ : Finset (HigherGenIdx 2 2)) = {higherPairGenIdx} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨Finset.mem_univ _, fun α _ ↦ HigherGenIdx.ext ?_⟩
  have hcard : α.1.card = 2 := le_antisymm α.card_le α.two_le_card
  have huniv : α.1 = Finset.univ :=
    Finset.eq_univ_of_card α.1 (hcard.trans (Fintype.card_fin 2).symm)
  rw [huniv, higherPairGenIdx_coe]
  ext i
  fin_cases i <;> simp

/-- In the bivariate case ($d = 2, d' = 2$), the first observed component is the sum of the first
main-effect generator and the shared pair generator: $K_1 = K_1^g + K_{1,2}^g$
(Section II-A, eq. (1), line 287). -/
theorem applyIncidenceMatrix_two_two_zero (kg : GenIdx 2 2 → ℕ) :
    applyIncidenceMatrix 2 2 kg 0 =
      kg (singletonGenIdx (Nat.le_succ 1) 0) + kg pairGenIdx := by
  rw [applyIncidenceMatrix_eq_singleton_add_higher (Nat.le_succ 1)]
  congr 1
  rw [applyHigherIncidence_apply, univ_higherGenIdx_two_two, Finset.sum_singleton]
  simp

/-- In the bivariate case ($d = 2, d' = 2$), the second observed component is the sum of the second
main-effect generator and the shared pair generator: $K_2 = K_2^g + K_{1,2}^g$
(Section II-A, eq. (2), line 288). -/
theorem applyIncidenceMatrix_two_two_one (kg : GenIdx 2 2 → ℕ) :
    applyIncidenceMatrix 2 2 kg 1 =
      kg (singletonGenIdx (Nat.le_succ 1) 1) + kg pairGenIdx := by
  rw [applyIncidenceMatrix_eq_singleton_add_higher (Nat.le_succ 1)]
  congr 1
  rw [applyHigherIncidence_apply, univ_higherGenIdx_two_two, Finset.sum_singleton]
  simp

end Papers.arxiv_2305_07013
