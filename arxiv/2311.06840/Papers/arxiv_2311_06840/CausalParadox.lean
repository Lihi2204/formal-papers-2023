module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Mazaheri, Siddharth Jain, Matthew
   Cook, Jehoshua Bruck, "Omitted Labels Induce Nontransitive Paradoxes in Causality",
   arXiv:2311.06840 (v4), https://arxiv.org/abs/2311.06840. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06840.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Domain-Expertise Voting Paradoxes, Causal Interventions, and Curl Bounds

Formalizes the concrete covariate-shift, backdoor do-intervention, and inverse propensity
weighting (IPW) nontransitive paradoxes of Section 2 and Section 4.1 (Table 3 and Equation (2)),
the 3-cycle curl inequality of Section 5, and the Markov-faithful perturbed count table of
Appendix B (Table 4) of `arXiv:2311.06840v4`.

## Main declarations

- `covariateReweightedOpinion`, `truePairwisePrevalence`, `table1Counts`,
  `table1_covariateReweighted_cycle`, `table1_truePairwisePrevalence_half`: covariate-shift
  paradox on the `t = 1` half of Table 3 showing pairwise prevalence `5/9 > 1/2` around the
  3-cycle `(y^(0), y^(1), y^(2))` despite equal true pairwise marginals `1/2`.
- `backdoorDoProb`, `backdoorATE`, `ipwDoProb`, `ipwATE`, `ipwDoProb_eq_backdoorDoProb`,
  `ipwATE_eq_backdoorATE`, `table2Counts`, `table2_backdoor_cycle`, `table2_ipw_cycle`:
  Section 2 equivalence of IPW and backdoor do-interventions and the `+1/9` cyclic ATE paradox
  on Table 3 (Section 4.1, Equation (2)).
- `perturbedCausalTable`, `perturbedWitnessTable`, `perturbedWitness_faithful_to_DAG`,
  `perturbedWitness_ate_cycle`: Appendix B (Table 4) perturbed table satisfying all six
  DAG-faithfulness non-independence conditions while preserving the cyclic ATE paradox.
- `rankingGraph_three_cycle_le_two`, `linearOrderingPolytope_three_cycle_le_two`,
  `three_fourths_cycle_notMem_linearOrderingPolytope`: Section 5 3-cycle curl bound `≤ 2` and
  refutation of `(3/4, 3/4, 3/4)`.

## Source correspondence

Formalizes Section 2 (IPW and backdoor equivalence), Section 4.1 (Table 3 and Equation (2)),
Section 5 (Discussion, curl condition), and Appendix B (Table 4) of `arXiv:2311.06840v4`.
-/

namespace Papers.arxiv_2311_06840

public section

/-! ### Covariate Shift and Situational Opinions -/

/-- Covariate-shift reweighted pairwise opinion
$\sum_x \Pr(x) \Pr(Y = y_1 \mid x, Y \in \{y_1, y_2\})$ given a count table `C : Fin m → Fin n → ℝ`
and target covariate marginal `targetX : Fin m → ℝ`. -/
noncomputable def covariateReweightedOpinion {m n : ℕ} (C : Fin m → Fin n → ℝ)
    (targetX : Fin m → ℝ) (y₁ y₂ : Fin n) : ℝ :=
  ∑ x : Fin m, targetX x * (C x y₁ / (C x y₁ + C x y₂))

/-- Un-reweighted true pairwise conditional prevalence
$\Pr(Y = y_1 \mid Y \in \{y_1, y_2\}) = (\sum_x C(x, y_1)) / \sum_x (C(x, y_1) + C(x, y_2))$. -/
noncomputable def truePairwisePrevalence {m n : ℕ} (C : Fin m → Fin n → ℝ) (y₁ y₂ : Fin n) : ℝ :=
  (∑ x : Fin m, C x y₁) / ((∑ x : Fin m, C x y₁) + (∑ x : Fin m, C x y₂))

/-- Count table from the `t = 1` half of Table 3 (Section 2 / Section 4.1): rows are covariates
`x^(0), x^(1), x^(2)` and columns are labels `y^(0), y^(1), y^(2)`. -/
def table1Counts : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 2
  | 0, 1 => 1
  | 0, 2 => 0
  | 1, 0 => 0
  | 1, 1 => 2
  | 1, 2 => 1
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 2

/-- Uniform covariate distribution `(1/3, 1/3, 1/3)` on `Fin 3`. -/
noncomputable def uniformThree : Fin 3 → ℝ := fun _ => 1 / 3

/-- Cyclic paradox for `table1Counts`: reweighting by the uniform marginal on `X` produces
pairwise opinions `5/9 > 1/2` for `y^(0)` over `y^(1)`, `y^(1)` over `y^(2)`, and `y^(2)` over
`y^(0)`. -/
theorem table1_covariateReweighted_cycle :
    covariateReweightedOpinion table1Counts uniformThree 0 1 = 5 / 9 ∧
      covariateReweightedOpinion table1Counts uniformThree 1 2 = 5 / 9 ∧
      covariateReweightedOpinion table1Counts uniformThree 2 0 = 5 / 9 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [covariateReweightedOpinion, Fin.sum_univ_three, uniformThree, table1Counts]
    norm_num

/-- Without covariate reweighting, every pair in `table1Counts` has true conditional prevalence
`1/2`. -/
theorem table1_truePairwisePrevalence_half :
    truePairwisePrevalence table1Counts 0 1 = 1 / 2 ∧
      truePairwisePrevalence table1Counts 1 2 = 1 / 2 ∧
      truePairwisePrevalence table1Counts 2 0 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [truePairwisePrevalence, Fin.sum_univ_three, table1Counts]
    norm_num

/-! ### Section 2 & Section 4.1: Backdoor Do-Interventions and Inverse Propensity Weighting -/

/-- Total observed count in cell `(t, x)` restricted to labels `{y₁, y₂}`. -/
def restrictedCell {m n : ℕ} (C : Fin 2 → Fin m → Fin n → ℝ)
    (y₁ y₂ : Fin n) (t : Fin 2) (x : Fin m) : ℝ :=
  C t x y₁ + C t x y₂

/-- Marginal probability $\Pr(X = x \mid Y \in \{y_1, y_2\})$ in the restricted domain. -/
noncomputable def restrictedMargX {m n : ℕ} (C : Fin 2 → Fin m → Fin n → ℝ)
    (y₁ y₂ : Fin n) (x : Fin m) : ℝ :=
  (restrictedCell C y₁ y₂ 0 x + restrictedCell C y₁ y₂ 1 x) /
    ∑ x' : Fin m, (restrictedCell C y₁ y₂ 0 x' + restrictedCell C y₁ y₂ 1 x')

/-- Conditional outcome probability $\Pr(Y = y_1 \mid X = x, T = t, Y \in \{y_1, y_2\})$. -/
noncomputable def restrictedCondY {m n : ℕ} (C : Fin 2 → Fin m → Fin n → ℝ)
    (y₁ y₂ : Fin n) (t : Fin 2) (x : Fin m) : ℝ :=
  C t x y₁ / restrictedCell C y₁ y₂ t x

/-- Backdoor adjustment formula
$\Pr(Y = y_1 \mid \mathrm{do}(t), Y \in \{y_1, y_2\}) = \sum_x \Pr(x) \Pr(y_1 \mid x, t)$. -/
noncomputable def backdoorDoProb {m n : ℕ} (C : Fin 2 → Fin m → Fin n → ℝ)
    (y₁ y₂ : Fin n) (t : Fin 2) : ℝ :=
  ∑ x : Fin m, restrictedMargX C y₁ y₂ x * restrictedCondY C y₁ y₂ t x

/-- Average treatment effect $\mathrm{ATE}(y_1, y_2) =
\Pr(Y = y_1 \mid \mathrm{do}(t^{(1)})) - \Pr(Y = y_1 \mid \mathrm{do}(t^{(0)}))$ via backdoor
adjustment. -/
noncomputable def backdoorATE {m n : ℕ} (C : Fin 2 → Fin m → Fin n → ℝ) (y₁ y₂ : Fin n) : ℝ :=
  backdoorDoProb C y₁ y₂ 1 - backdoorDoProb C y₁ y₂ 0

/-- Propensity score $\Pr(T = t \mid X = x, Y \in \{y_1, y_2\})$. -/
noncomputable def propensityScore {m n : ℕ} (C : Fin 2 → Fin m → Fin n → ℝ)
    (y₁ y₂ : Fin n) (t : Fin 2) (x : Fin m) : ℝ :=
  restrictedCell C y₁ y₂ t x /
    (restrictedCell C y₁ y₂ 0 x + restrictedCell C y₁ y₂ 1 x)

/-- Inverse propensity weighting (IPW) pseudo-population expectation
$\mathbb{E}_{\mathrm{ps}}[Y = y_1 \mid t]$. -/
noncomputable def ipwDoProb {m n : ℕ} (C : Fin 2 → Fin m → Fin n → ℝ)
    (y₁ y₂ : Fin n) (t : Fin 2) : ℝ :=
  (∑ x : Fin m, C t x y₁ / propensityScore C y₁ y₂ t x) /
    (∑ x : Fin m, restrictedCell C y₁ y₂ t x / propensityScore C y₁ y₂ t x)

/-- Average treatment effect computed via inverse propensity weighting. -/
noncomputable def ipwATE {m n : ℕ} (C : Fin 2 → Fin m → Fin n → ℝ) (y₁ y₂ : Fin n) : ℝ :=
  ipwDoProb C y₁ y₂ 1 - ipwDoProb C y₁ y₂ 0

/-- Section 2 equivalence: whenever each covariate stratum has positive treatment and control
counts in `{y₁, y₂}`, the IPW pseudo-population expectation equals the backdoor do-intervention
probability. -/
theorem ipwDoProb_eq_backdoorDoProb {m n : ℕ} (C : Fin 2 → Fin m → Fin n → ℝ)
    (y₁ y₂ : Fin n) (t : Fin 2)
    (hcell : ∀ x : Fin m, 0 < restrictedCell C y₁ y₂ t x)
    (hstratum : ∀ x : Fin m,
      0 < restrictedCell C y₁ y₂ 0 x + restrictedCell C y₁ y₂ 1 x)
    (htot : 0 < ∑ x : Fin m,
      (restrictedCell C y₁ y₂ 0 x + restrictedCell C y₁ y₂ 1 x)) :
    ipwDoProb C y₁ y₂ t = backdoorDoProb C y₁ y₂ t := by
  let S : Fin m → ℝ := fun x => restrictedCell C y₁ y₂ 0 x + restrictedCell C y₁ y₂ 1 x
  let Z : ℝ := ∑ x : Fin m, S x
  have hZ : Z ≠ 0 := ne_of_gt htot
  have hnum :
      (∑ x : Fin m, C t x y₁ / propensityScore C y₁ y₂ t x) =
        ∑ x : Fin m, S x * restrictedCondY C y₁ y₂ t x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : restrictedCell C y₁ y₂ t x ≠ 0 := ne_of_gt (hcell x)
    have hs : S x ≠ 0 := ne_of_gt (hstratum x)
    simp only [propensityScore, restrictedCondY]
    change C t x y₁ / (restrictedCell C y₁ y₂ t x / S x) =
      S x * (C t x y₁ / restrictedCell C y₁ y₂ t x)
    field_simp [hc, hs]
  have hden :
      (∑ x : Fin m, restrictedCell C y₁ y₂ t x / propensityScore C y₁ y₂ t x) = Z := by
    have hterm : ∀ x : Fin m,
        restrictedCell C y₁ y₂ t x / propensityScore C y₁ y₂ t x = S x := by
      intro x
      have hc : restrictedCell C y₁ y₂ t x ≠ 0 := ne_of_gt (hcell x)
      have hs : S x ≠ 0 := ne_of_gt (hstratum x)
      simp only [propensityScore]
      change restrictedCell C y₁ y₂ t x / (restrictedCell C y₁ y₂ t x / S x) = S x
      field_simp [hc, hs]
    simp_rw [hterm]
    rfl
  simp only [ipwDoProb, backdoorDoProb, restrictedMargX]
  rw [hnum, hden, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (S x * restrictedCondY C y₁ y₂ t x) * Z⁻¹ = (S x / Z) * restrictedCondY C y₁ y₂ t x
  rw [div_eq_mul_inv]
  ring

/-- IPW and backdoor adjustment yield identical average treatment effects. -/
theorem ipwATE_eq_backdoorATE {m n : ℕ} (C : Fin 2 → Fin m → Fin n → ℝ) (y₁ y₂ : Fin n)
    (hcell0 : ∀ x : Fin m, 0 < restrictedCell C y₁ y₂ 0 x)
    (hcell1 : ∀ x : Fin m, 0 < restrictedCell C y₁ y₂ 1 x)
    (htot : 0 < ∑ x : Fin m,
      (restrictedCell C y₁ y₂ 0 x + restrictedCell C y₁ y₂ 1 x)) :
    ipwATE C y₁ y₂ = backdoorATE C y₁ y₂ := by
  have hstratum : ∀ x : Fin m,
      0 < restrictedCell C y₁ y₂ 0 x + restrictedCell C y₁ y₂ 1 x :=
    fun x => add_pos (hcell0 x) (hcell1 x)
  simp only [ipwATE, backdoorATE]
  rw [ipwDoProb_eq_backdoorDoProb C y₁ y₂ 1 hcell1 hstratum htot,
    ipwDoProb_eq_backdoorDoProb C y₁ y₂ 0 hcell0 hstratum htot]

/-- Count table from Table 3 (Section 2 / Section 4.1): `t = 1` corresponds to $t^{(1)}$ and
`t = 0` corresponds to $t^{(0)}$. -/
def table2Counts : Fin 2 → Fin 3 → Fin 3 → ℝ
  | 1, 0, 0 => 2
  | 1, 0, 1 => 1
  | 1, 0, 2 => 0
  | 1, 1, 0 => 0
  | 1, 1, 1 => 2
  | 1, 1, 2 => 1
  | 1, 2, 0 => 1
  | 1, 2, 1 => 0
  | 1, 2, 2 => 2
  | 0, 0, 0 => 0
  | 0, 0, 1 => 1
  | 0, 0, 2 => 2
  | 0, 1, 0 => 2
  | 0, 1, 1 => 0
  | 0, 1, 2 => 1
  | 0, 2, 0 => 1
  | 0, 2, 1 => 2
  | 0, 2, 2 => 0

/-- Section 4.1 (Equation (2)) cyclic ATE paradox on Table 3:
$\Pr(y^{(0)} \mid \mathrm{do}(t^{(1)}), y \in \{y^{(0)}, y^{(1)}\}) = 5/9$,
$\Pr(y^{(0)} \mid \mathrm{do}(t^{(0)}), y \in \{y^{(0)}, y^{(1)}\}) = 4/9$, and $\mathrm{ATE} =
1/9 > 0$
around all three pairs `(y^(0), y^(1))`, `(y^(1), y^(2))`, and `(y^(2), y^(0))`. -/
theorem table2_backdoor_cycle :
    backdoorDoProb table2Counts 0 1 1 = 5 / 9 ∧
      backdoorDoProb table2Counts 0 1 0 = 4 / 9 ∧
      backdoorATE table2Counts 0 1 = 1 / 9 ∧
      backdoorATE table2Counts 1 2 = 1 / 9 ∧
      backdoorATE table2Counts 2 0 = 1 / 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [backdoorATE, backdoorDoProb, restrictedMargX, restrictedCondY, restrictedCell,
      Fin.sum_univ_three, table2Counts]
    norm_num

/-- IPW cyclic ATE paradox on Table 3: inverse propensity weighting produces the exact same
`+1/9` cycle of average treatment effects. -/
theorem table2_ipw_cycle :
    ipwDoProb table2Counts 0 1 1 = 5 / 9 ∧
      ipwDoProb table2Counts 0 1 0 = 4 / 9 ∧
      ipwATE table2Counts 0 1 = 1 / 9 ∧
      ipwATE table2Counts 1 2 = 1 / 9 ∧
      ipwATE table2Counts 2 0 = 1 / 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [ipwATE, ipwDoProb, propensityScore, restrictedCell,
      Fin.sum_univ_three, table2Counts]
    norm_num

/-! ### Appendix B: Perturbed Causal Table Faithful to the Confounding DAG -/

/-- Parametrized count table from Table 4 in Appendix B. -/
def perturbedCausalTable (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ) (t : Fin 2) (x y : Fin 3) : ℝ :=
  match t.val, x.val, y.val with
  | 1, 0, 0 => 2 * α₁
  | 1, 0, 1 => α₁
  | 1, 1, 1 => 2 * β₁
  | 1, 1, 2 => β₁
  | 1, 2, 0 => γ₁
  | 1, 2, 2 => 2 * γ₁
  | 0, 0, 1 => α₂
  | 0, 0, 2 => 2 * α₂
  | 0, 1, 0 => 2 * β₂
  | 0, 1, 2 => β₂
  | 0, 2, 0 => γ₂
  | 0, 2, 1 => 2 * γ₂
  | _, _, _ => 0

/-- Concrete Appendix B parameter choice $\alpha_1 = \beta_1 = \gamma_1 = 1$,
$\alpha_2 = 1.1$, $\beta_2 = 1.2$, $\gamma_2 = 1.3$. -/
noncomputable def perturbedWitnessTable : Fin 2 → Fin 3 → Fin 3 → ℝ :=
  perturbedCausalTable 1 1 1 (11 / 10) (12 / 10) (13 / 10)

/-- Joint probability mass function normalized from a count table
`C : Fin 2 → Fin 3 → Fin 3 → ℝ`. -/
noncomputable def jointMass3 (C : Fin 2 → Fin 3 → Fin 3 → ℝ) (t : Fin 2) (x y : Fin 3) : ℝ :=
  C t x y / ∑ t' : Fin 2, ∑ x' : Fin 3, ∑ y' : Fin 3, C t' x' y'

/-- Appendix B faithfulness check: on `perturbedWitnessTable`, all six marginal and conditional
non-independences required for faithfulness to the confounding DAG `(X → T, X → Y, T → Y)` hold:
(1) $T \not\perp Y$, (2) $X \not\perp Y$, (3) $T \not\perp X$,
(4) $T \not\perp Y \mid X$, (5) $X \not\perp Y \mid T$, and (6) $T \not\perp X \mid Y$, witnessed
by nonzero cross-product determinants $P(a, b) P(a', b') \neq P(a, b') P(a', b)$. -/
theorem perturbedWitness_faithful_to_DAG :
    let P := jointMass3 perturbedWitnessTable
    -- (1) T ∤ Y at (t=0,1; y=0,2)
    ((∑ x, P 0 x 0) * (∑ x, P 1 x 2) ≠ (∑ x, P 0 x 2) * (∑ x, P 1 x 0)) ∧
    -- (2) X ∤ Y at (x=0,1; y=0,1)
    ((∑ t, P t 0 0) * (∑ t, P t 1 1) ≠ (∑ t, P t 0 1) * (∑ t, P t 1 0)) ∧
    -- (3) T ∤ X at (t=0,1; x=0,1)
    ((∑ y, P 0 0 y) * (∑ y, P 1 1 y) ≠ (∑ y, P 0 1 y) * (∑ y, P 1 0 y)) ∧
    -- (4) T ∤ Y | X=0 at (t=0,1; y=0,1)
    (P 0 0 0 * P 1 0 1 ≠ P 0 0 1 * P 1 0 0) ∧
    -- (5) X ∤ Y | T=0 at (x=0,1; y=0,1)
    (P 0 0 0 * P 0 1 1 ≠ P 0 0 1 * P 0 1 0) ∧
    -- (6) T ∤ X | Y=0 at (t=0,1; x=0,1)
    (P 0 0 0 * P 1 1 0 ≠ P 0 1 0 * P 1 0 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro h
    simp only [jointMass3, Fin.sum_univ_two, Fin.sum_univ_three,
      perturbedWitnessTable, perturbedCausalTable] at h
    norm_num at h

/-- Appendix B cyclic ATE paradox: on `perturbedWitnessTable`, all three pairwise backdoor ATEs
remain strictly positive (`8/67 > 0`, `32/393 > 0`, and `52/393 > 0`). -/
theorem perturbedWitness_ate_cycle :
    backdoorATE perturbedWitnessTable 0 1 = 8 / 67 ∧
      0 < backdoorATE perturbedWitnessTable 0 1 ∧
      0 < backdoorATE perturbedWitnessTable 1 2 ∧
      0 < backdoorATE perturbedWitnessTable 2 0 := by
  have h01 : backdoorATE perturbedWitnessTable 0 1 = 8 / 67 := by
    simp only [backdoorATE, backdoorDoProb, restrictedMargX, restrictedCondY, restrictedCell,
      Fin.sum_univ_three, perturbedWitnessTable, perturbedCausalTable]
    norm_num
  have h12 : backdoorATE perturbedWitnessTable 1 2 = 32 / 393 := by
    simp only [backdoorATE, backdoorDoProb, restrictedMargX, restrictedCondY, restrictedCell,
      Fin.sum_univ_three, perturbedWitnessTable, perturbedCausalTable]
    norm_num
  have h20 : backdoorATE perturbedWitnessTable 2 0 = 52 / 393 := by
    simp only [backdoorATE, backdoorDoProb, restrictedMargX, restrictedCondY, restrictedCell,
      Fin.sum_univ_three, perturbedWitnessTable, perturbedCausalTable]
    norm_num
  exact ⟨h01, by linarith, by linarith, by linarith⟩

/-! ### Section 5: Three-Cycle Curl Bound on the Linear Ordering Polytope -/

/-- Section 5 curl inequality for ranking graphs: along any 3-cycle `(a, b, c)`, a linear
ranking satisfies at most two of the three strict preferences `a ≻ b`, `b ≻ c`, `c ≻ a`. -/
theorem rankingGraph_three_cycle_le_two {n : ℕ} (σ : Equiv.Perm (Fin n))
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    rankingGraph σ ⟨(a, b), hab⟩ + rankingGraph σ ⟨(b, c), hbc⟩ +
      rankingGraph σ ⟨(c, a), hca⟩ ≤ 2 := by
  simp only [rankingGraph_apply]
  split_ifs with h1 h2 h3
  · exact absurd (lt_trans h1 (lt_trans h2 h3)) (lt_irrefl _)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Section 5 curl inequality across the entire linear ordering polytope
$\overline{\mathrm{Co}}(\mathcal{H}_{\mathcal{R}})$: the sum of pairwise weights along any
3-cycle cannot exceed `2`. -/
theorem linearOrderingPolytope_three_cycle_le_two {n : ℕ}
    {f : OrderedPair n → ℝ} (hf : f ∈ linearOrderingPolytope n)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    f ⟨(a, b), hab⟩ + f ⟨(b, c), hbc⟩ + f ⟨(c, a), hca⟩ ≤ 2 := by
  rw [mem_linearOrderingPolytope_iff, mem_convexHull_iff_exists_fintype] at hf
  rcases hf with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
  have hsum :
      (∑ i : ι, w i • z i) ⟨(a, b), hab⟩ + (∑ i : ι, w i • z i) ⟨(b, c), hbc⟩ +
        (∑ i : ι, w i • z i) ⟨(c, a), hca⟩ =
      ∑ i : ι, w i * (z i ⟨(a, b), hab⟩ + z i ⟨(b, c), hbc⟩ + z i ⟨(c, a), hca⟩) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  calc
    ∑ i : ι, w i * (z i ⟨(a, b), hab⟩ + z i ⟨(b, c), hbc⟩ + z i ⟨(c, a), hca⟩)
      ≤ ∑ i : ι, w i * 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases hz i with ⟨σ, hσ⟩
        rw [← hσ]
        exact mul_le_mul_of_nonneg_left (rankingGraph_three_cycle_le_two σ hab hbc hca) (hw0 i)
    _ = 2 := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Section 5 impossibility of a `(3/4, 3/4, 3/4)` preference cycle: since
`3/4 + 3/4 + 3/4 = 9/4 > 2`, no graph with 3-cycle weights `(3/4, 3/4, 3/4)` lies in the
linear ordering polytope. -/
theorem three_fourths_cycle_notMem_linearOrderingPolytope
    {f : OrderedPair 3 → ℝ}
    (h01 : f ⟨(0, 1), by decide⟩ = 3 / 4)
    (h12 : f ⟨(1, 2), by decide⟩ = 3 / 4)
    (h20 : f ⟨(2, 0), by decide⟩ = 3 / 4) :
    f ∉ linearOrderingPolytope 3 := by
  intro hf
  have hle := linearOrderingPolytope_three_cycle_le_two hf
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0)
  linarith

end

end Papers.arxiv_2311_06840
