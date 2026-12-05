module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kanti Bhunre, Tanmay Sen, Arijit
   Sarkar, "A Greedy Approach for Offering to Telecom Subscribers", arXiv:2308.12606 (v1),
   https://arxiv.org/abs/2308.12606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Max

/-!
# Offer Optimization Problem Formulation (`arXiv:2308.12606v1`, Section 2 & Section 3.4)

This module formalizes the mathematical model of the telecom Offer Optimization Problem (OOP)
from Section 2 and Section 3.5 (`OOP with Heterogeneous Offers`) of
Bhunre, Sen, and Sarkar (`arXiv:2308.12606v1`).

## Main declarations

- `acceptanceProb`: exponential offer-acceptance probability $\beta(x; \gamma) = 1 - e^{-\gamma x}$.
- `subscriberRevenue`: expected subscriber revenue
  $f(x; \alpha, \gamma, p) = \beta(x; \gamma)(p - x) + (1 - \beta(x; \gamma))(1 - \alpha)p$.
- `marginalRevenue`: net revenue gain
  $\Delta(x; \alpha, \gamma, p) = (1 - e^{-\gamma x})(\alpha p - x)$.
- `IsFeasibleAssignment`: binary integer program constraints (Eq. (2)): at most one
  offer per subscriber, bucket capacity bounds $\sum_i x_{i,j} \le n_j$, and $x_{i,j} \in \{0, 1\}$.
- `totalExpectedRevenue`: objective function
  $F(\mathbf{x}) = \sum_i f_i(\boldsymbol{\delta} \cdot \mathbf{x}_i)$.
- `subscriberRevenue_eq_baseline_add_marginal`: exact identity
  $f_i(x) = (1 - \alpha_i)p_i + \Delta_i(x)$.
- `totalExpectedRevenue_eq_linear`: exact linearization of $F(\mathbf{x})$ over feasible binary
  matrices.
- `type_budget_bound` and `total_budget_bound`: implicit per-type and total budget inequalities.
- `exists_optimal_assignment`: existence of a global optimal feasible binary assignment.
- `heterogeneous_reduction`: equivalence of heterogeneous non-monetary offers via monetary values.

## Source correspondence

- `main.tex` lines 166–227 (Section 2, Eq. (2)).
- `main.tex` lines 471–477 (`OOP with Heterogeneous Offers`).
-/

public section

namespace Papers.arxiv_2308_12606

open scoped BigOperators

section RevenueModel

/-- Exponential offer-acceptance probability $\beta(x; \gamma) = 1 - e^{-\gamma x}$
for offer incentive $x$ and subscriber sensitivity rate $\gamma$. -/
noncomputable def acceptanceProb (γ x : ℝ) : ℝ :=
  1 - Real.exp (-γ * x)

lemma acceptanceProb_def (γ x : ℝ) :
    acceptanceProb γ x = 1 - Real.exp (-γ * x) := by
  unfold acceptanceProb; rfl

@[simp]
lemma acceptanceProb_zero (γ : ℝ) :
    acceptanceProb γ 0 = 0 := by
  simp [acceptanceProb]

/-- For non-negative acceptance rate $\gamma \ge 0$ and incentive $x \ge 0$,
the acceptance probability satisfies $0 \le \beta(x; \gamma)$. -/
theorem acceptanceProb_nonneg {γ x : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) :
    0 ≤ acceptanceProb γ x := by
  rw [acceptanceProb_def, sub_nonneg, Real.exp_le_one_iff]
  nlinarith

/-- The exponential acceptance probability is always strictly less than $1$. -/
theorem acceptanceProb_lt_one (γ x : ℝ) :
    acceptanceProb γ x < 1 := by
  rw [acceptanceProb_def]
  linarith [Real.exp_pos (-γ * x)]

/-- The exponential acceptance probability is always at most $1$. -/
theorem acceptanceProb_le_one (γ x : ℝ) :
    acceptanceProb γ x ≤ 1 :=
  le_of_lt (acceptanceProb_lt_one γ x)

/-- For strictly positive rate $\gamma > 0$, the acceptance probability
$x \mapsto 1 - e^{-\gamma x}$ is strictly increasing. -/
theorem acceptanceProb_strictMono {γ : ℝ} (hγ : 0 < γ) :
    StrictMono (acceptanceProb γ) := by
  intro a b hab
  rw [acceptanceProb_def, acceptanceProb_def]
  have h1 : -γ * b < -γ * a := by nlinarith
  linarith [Real.exp_lt_exp.mpr h1]

/-- Expected revenue
$f(x; \alpha, \gamma, p) = \beta(x; \gamma)(p - x) + (1 - \beta(x; \gamma))(1 - \alpha)p$
from a subscriber with churn probability $\alpha$, acceptance rate $\gamma$, and top-up $p$
offered incentive $x$. -/
noncomputable def subscriberRevenue (α γ p x : ℝ) : ℝ :=
  acceptanceProb γ x * (p - x) + (1 - acceptanceProb γ x) * ((1 - α) * p)

lemma subscriberRevenue_def (α γ p x : ℝ) :
    subscriberRevenue α γ p x =
      acceptanceProb γ x * (p - x) + (1 - acceptanceProb γ x) * ((1 - α) * p) := by
  unfold subscriberRevenue; rfl

@[simp]
lemma subscriberRevenue_zero (α γ p : ℝ) :
    subscriberRevenue α γ p 0 = (1 - α) * p := by
  simp [subscriberRevenue]

/-- Net marginal revenue gain $\Delta(x; \alpha, \gamma, p) = (1 - e^{-\gamma x})(\alpha p - x)$
relative to making no offer ($x = 0$). -/
noncomputable def marginalRevenue (α γ p x : ℝ) : ℝ :=
  acceptanceProb γ x * (α * p - x)

lemma marginalRevenue_def (α γ p x : ℝ) :
    marginalRevenue α γ p x = acceptanceProb γ x * (α * p - x) := by
  unfold marginalRevenue; rfl

@[simp]
lemma marginalRevenue_zero (α γ p : ℝ) :
    marginalRevenue α γ p 0 = 0 := by
  simp [marginalRevenue]

/-- Exact algebraic decomposition of expected subscriber revenue into no-offer baseline
$(1 - \alpha)p$ plus net marginal gain $(1 - e^{-\gamma x})(\alpha p - x)$. -/
theorem subscriberRevenue_eq_baseline_add_marginal (α γ p x : ℝ) :
    subscriberRevenue α γ p x = (1 - α) * p + marginalRevenue α γ p x := by
  rw [subscriberRevenue_def, marginalRevenue_def]
  ring

/-- Expected revenue is non-negative whenever $\alpha \le 1$, $\gamma \ge 0$,
and $0 \le x \le p$. -/
theorem subscriberRevenue_nonneg {α γ p x : ℝ}
    (hα : α ≤ 1) (hγ : 0 ≤ γ) (hx0 : 0 ≤ x) (hxp : x ≤ p) :
    0 ≤ subscriberRevenue α γ p x := by
  rw [subscriberRevenue_def]
  have hb0 : 0 ≤ acceptanceProb γ x := acceptanceProb_nonneg hγ hx0
  have hb1 : 0 ≤ 1 - acceptanceProb γ x := sub_nonneg.mpr (acceptanceProb_le_one γ x)
  have hp0 : 0 ≤ p := le_trans hx0 hxp
  have h1 : 0 ≤ acceptanceProb γ x * (p - x) := mul_nonneg hb0 (sub_nonneg.mpr hxp)
  have h2 : 0 ≤ (1 - acceptanceProb γ x) * ((1 - α) * p) :=
    mul_nonneg hb1 (mul_nonneg (sub_nonneg.mpr hα) hp0)
  linarith

/-- For $\gamma > 0$ and positive offer $x > 0$, making the offer strictly increases expected
revenue over zero offer if and only if $x < \alpha p$. -/
theorem subscriberRevenue_gt_zero_iff {α γ p x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    subscriberRevenue α γ p 0 < subscriberRevenue α γ p x ↔ x < α * p := by
  rw [subscriberRevenue_zero, subscriberRevenue_eq_baseline_add_marginal, lt_add_iff_pos_right,
    marginalRevenue_def]
  have hb : 0 < acceptanceProb γ x := by
    rw [← acceptanceProb_zero γ]
    exact acceptanceProb_strictMono hγ hx
  constructor
  · intro h
    have hpos : 0 < α * p - x := (mul_pos_iff_of_pos_left hb).mp h
    linarith
  · intro h
    exact mul_pos hb (sub_pos.mpr h)

end RevenueModel

section OptimizationProblem

variable {ι κ : Type*}

/-- Standing parameter admissibility for subscribers: churn probabilities $\alpha_i \in [0, 1]$,
non-negative acceptance rates $\gamma_i \ge 0$, and non-negative top-ups $p_i \ge 0$. -/
def AdmissibleSubscribers (α γ p : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ α i ∧ α i ≤ 1 ∧ 0 ≤ γ i ∧ 0 ≤ p i

lemma admissibleSubscribers_iff (α γ p : ι → ℝ) :
    AdmissibleSubscribers α γ p ↔ ∀ i, 0 ≤ α i ∧ α i ≤ 1 ∧ 0 ≤ γ i ∧ 0 ≤ p i := by
  unfold AdmissibleSubscribers; rfl

/-- Standing parameter admissibility for offer denominations:
$\delta_j \ge 0$ for every offer type $j$. -/
def AdmissibleOffers (δ : κ → ℝ) : Prop :=
  ∀ j, 0 ≤ δ j

lemma admissibleOffers_iff (δ : κ → ℝ) :
    AdmissibleOffers δ ↔ ∀ j, 0 ≤ δ j := by
  unfold AdmissibleOffers; rfl

/-- Total number of available offers $K = \sum_{j=1}^k n_j$. -/
def totalOffers [Fintype κ] (cap : κ → ℕ) : ℕ :=
  ∑ j, cap j

lemma totalOffers_def [Fintype κ] (cap : κ → ℕ) :
    totalOffers cap = ∑ j, cap j := by
  unfold totalOffers; rfl

/-- Total monetary value $w_j = \delta_j n_j$ allocated to offer type $j$. -/
def typeBudget (δ : κ → ℝ) (cap : κ → ℕ) (j : κ) : ℝ :=
  δ j * (cap j : ℝ)

lemma typeBudget_def (δ : κ → ℝ) (cap : κ → ℕ) (j : κ) :
    typeBudget δ cap j = δ j * (cap j : ℝ) := by
  unfold typeBudget; rfl

/-- Total monetary campaign budget $W = \sum_{j=1}^k w_j = \sum_{j=1}^k \delta_j n_j$. -/
def totalBudget [Fintype κ] (δ : κ → ℝ) (cap : κ → ℕ) : ℝ :=
  ∑ j, typeBudget δ cap j

lemma totalBudget_def [Fintype κ] (δ : κ → ℝ) (cap : κ → ℕ) :
    totalBudget δ cap = ∑ j, typeBudget δ cap j := by
  unfold totalBudget; rfl

/-- Feasibility predicate for the Offer Optimization Problem (Eq. (2)):
1. Each subscriber receives at most one offer ($\sum_j X_{i,j} \le 1$).
2. Each offer type respects its capacity ($\sum_i X_{i,j} \le n_j$).
3. Decision variables are binary ($X_{i,j} \in \{0, 1\}$). -/
def IsFeasibleAssignment [Fintype ι] [Fintype κ] (cap : κ → ℕ) (X : Matrix ι κ ℕ) : Prop :=
  (∀ i, ∑ j, X i j ≤ 1) ∧
  (∀ j, ∑ i, X i j ≤ cap j) ∧
  (∀ i j, X i j = 0 ∨ X i j = 1)

lemma isFeasibleAssignment_iff [Fintype ι] [Fintype κ] (cap : κ → ℕ) (X : Matrix ι κ ℕ) :
    IsFeasibleAssignment cap X ↔
      (∀ i, ∑ j, X i j ≤ 1) ∧
      (∀ j, ∑ i, X i j ≤ cap j) ∧
      (∀ i j, X i j = 0 ∨ X i j = 1) := by
  unfold IsFeasibleAssignment; rfl

/-- The all-zero assignment (no offers awarded) is always feasible. -/
theorem zeroAssignment_isFeasible [Fintype ι] [Fintype κ] (cap : κ → ℕ) :
    IsFeasibleAssignment cap (0 : Matrix ι κ ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; simp
  · intro j; simp
  · intro i j; simp

/-- Monetary value $x_i = \sum_{j=1}^k \delta_j X_{i,j}$ assigned to subscriber $i$. -/
def assignedOffer [Fintype κ] (δ : κ → ℝ) (X : Matrix ι κ ℕ) (i : ι) : ℝ :=
  ∑ j, δ j * (X i j : ℝ)

lemma assignedOffer_def [Fintype κ] (δ : κ → ℝ) (X : Matrix ι κ ℕ) (i : ι) :
    assignedOffer δ X i = ∑ j, δ j * (X i j : ℝ) := by
  unfold assignedOffer; rfl

@[simp]
lemma assignedOffer_zero [Fintype κ] (δ : κ → ℝ) (i : ι) :
    assignedOffer δ (0 : Matrix ι κ ℕ) i = 0 := by
  simp [assignedOffer]

/-- Total expected revenue objective
$F(\mathbf{x}) = \sum_{i=1}^n f_i(\boldsymbol{\delta} \cdot \mathbf{x}_i)$. -/
noncomputable def totalExpectedRevenue [Fintype ι] [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (X : Matrix ι κ ℕ) : ℝ :=
  ∑ i, subscriberRevenue (α i) (γ i) (p i) (assignedOffer δ X i)

lemma totalExpectedRevenue_def [Fintype ι] [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (X : Matrix ι κ ℕ) :
    totalExpectedRevenue α γ p δ X =
      ∑ i, subscriberRevenue (α i) (γ i) (p i) (assignedOffer δ X i) := by
  unfold totalExpectedRevenue; rfl

@[simp]
lemma totalExpectedRevenue_zero [Fintype ι] [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) :
    totalExpectedRevenue α γ p δ (0 : Matrix ι κ ℕ) = ∑ i, (1 - α i) * p i := by
  simp [totalExpectedRevenue]

/-- Global optimality predicate for a binary assignment matrix $X$. -/
def IsOptimalAssignment [Fintype ι] [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) (X : Matrix ι κ ℕ) : Prop :=
  IsFeasibleAssignment cap X ∧
    ∀ Y, IsFeasibleAssignment cap Y →
      totalExpectedRevenue α γ p δ Y ≤ totalExpectedRevenue α γ p δ X

lemma isOptimalAssignment_iff [Fintype ι] [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) (X : Matrix ι κ ℕ) :
    IsOptimalAssignment α γ p δ cap X ↔
      IsFeasibleAssignment cap X ∧
        ∀ Y, IsFeasibleAssignment cap Y →
          totalExpectedRevenue α γ p δ Y ≤ totalExpectedRevenue α γ p δ X := by
  unfold IsOptimalAssignment; rfl

/-- Implicit per-type budget bound (`main.tex` line 222):
$\sum_{i=1}^n \delta_j X_{i,j} \le w_j$ follows from $\sum_{i=1}^n X_{i,j} \le n_j$
when $\delta_j \ge 0$. -/
theorem type_budget_bound [Fintype ι] [Fintype κ] {δ : κ → ℝ} {cap : κ → ℕ} {X : Matrix ι κ ℕ}
    (hX : IsFeasibleAssignment cap X) {j : κ} (hδ : 0 ≤ δ j) :
    ∑ i, δ j * (X i j : ℝ) ≤ typeBudget δ cap j := by
  rw [← Finset.mul_sum, typeBudget_def]
  have hcap : ((∑ i, X i j : ℕ) : ℝ) ≤ (cap j : ℝ) := Nat.cast_le.mpr (hX.2.1 j)
  rw [Nat.cast_sum] at hcap
  exact mul_le_mul_of_nonneg_left hcap hδ

/-- Implicit total campaign budget bound (`main.tex` line 222):
$\sum_{j=1}^k \sum_{i=1}^n \delta_j X_{i,j} \le W$ follows from the capacity constraints. -/
theorem total_budget_bound [Fintype ι] [Fintype κ] {δ : κ → ℝ} {cap : κ → ℕ} {X : Matrix ι κ ℕ}
    (hX : IsFeasibleAssignment cap X) (hδ : AdmissibleOffers δ) :
    ∑ j, ∑ i, δ j * (X i j : ℝ) ≤ totalBudget δ cap := by
  rw [totalBudget_def]
  exact Finset.sum_le_sum fun j _ => type_budget_bound hX (hδ j)

private lemma row_subscriberRevenue_eq_linear [Fintype κ]
    (α γ p : ℝ) (δ : κ → ℝ) (row : κ → ℕ)
    (hsum : ∑ j, row j ≤ 1) (hbin : ∀ j, row j = 0 ∨ row j = 1) :
    subscriberRevenue α γ p (∑ j, δ j * (row j : ℝ)) =
      (1 - α) * p + ∑ j, marginalRevenue α γ p (δ j) * (row j : ℝ) := by
  classical
  by_cases hall : ∀ j, row j = 0
  · simp [hall]
  · push Not at hall
    obtain ⟨j₀, hj₀ne⟩ := hall
    have hj₀ : row j₀ = 1 := (hbin j₀).resolve_left hj₀ne
    have hother : ∀ j, j ≠ j₀ → row j = 0 := by
      intro j hj
      by_contra hne
      have hj1 : row j = 1 := (hbin j).resolve_left hne
      have hpair : row j₀ + row j ≤ ∑ l, row l := by
        have hsub : ({j₀, j} : Finset κ) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := row) hsub
        rw [Finset.sum_pair hj.symm] at hle
        exact hle
      omega
    have h1 : ∑ j, δ j * (row j : ℝ) = δ j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj; simp [hother j hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
    have h2 : ∑ j, marginalRevenue α γ p (δ j) * (row j : ℝ) = marginalRevenue α γ p (δ j₀) := by
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj; simp [hother j hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
    rw [h1, h2, subscriberRevenue_eq_baseline_add_marginal]

/-- Exact linearization of the nonlinear binary objective $F(\mathbf{x})$:
for every feasible binary matrix $X$,
$F(X) = \sum_i (1 - \alpha_i)p_i + \sum_i \sum_j \Delta_i(\delta_j) X_{i,j}$. -/
theorem totalExpectedRevenue_eq_linear [Fintype ι] [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) {cap : κ → ℕ} {X : Matrix ι κ ℕ}
    (hX : IsFeasibleAssignment cap X) :
    totalExpectedRevenue α γ p δ X =
      (∑ i, (1 - α i) * p i) +
        ∑ i, ∑ j, marginalRevenue (α i) (γ i) (p i) (δ j) * (X i j : ℝ) := by
  rw [totalExpectedRevenue_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [assignedOffer_def]
  exact row_subscriberRevenue_eq_linear (α i) (γ i) (p i) δ (X i) (hX.1 i) (hX.2.2 i)

/-- Every instance of the Offer Optimization Problem (Eq. (2)) admits
a global optimal feasible binary assignment. -/
theorem exists_optimal_assignment [Fintype ι] [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) :
    ∃ X, IsOptimalAssignment α γ p δ cap X := by
  classical
  let toMat : (ι → κ → Fin 2) → Matrix ι κ ℕ := fun B => Matrix.of fun i j => (B i j).val
  let feasSet : Finset (ι → κ → Fin 2) :=
    Finset.univ.filter fun B => IsFeasibleAssignment cap (toMat B)
  have hne : feasSet.Nonempty := by
    refine ⟨fun _ _ => ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact zeroAssignment_isFeasible cap
  obtain ⟨Bopt, hBoptMem, hBoptMax⟩ :=
    Finset.exists_max_image feasSet (fun B => totalExpectedRevenue α γ p δ (toMat B)) hne
  refine ⟨toMat Bopt, (Finset.mem_filter.mp hBoptMem).2, ?_⟩
  intro Y hY
  let BY : ι → κ → Fin 2 := fun i j =>
    (⟨Y i j, by
      rcases hY.2.2 i j with h0 | h1
      · omega
      · omega⟩ : Fin 2)
  have hto : toMat BY = Y := by
    ext i j
    rfl
  have hBYmem : BY ∈ feasSet := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hto]
    exact hY
  rw [← hto]
  exact hBoptMax BY hBYmem

/-- Reduction of heterogeneous non-monetary offers (`main.tex` Section 3.4) under an equivalence
$e : \kappa' \simeq \kappa$ mapping offer types to equivalent monetary values
$\delta' = \delta \circ e$ and capacities $\mathrm{cap}' = \mathrm{cap} \circ e$. -/
theorem heterogeneous_reduction [Fintype ι] [Fintype κ] {κ' : Type*} [Fintype κ']
    (e : κ' ≃ κ) (cap : κ → ℕ) (X : Matrix ι κ ℕ) :
    IsFeasibleAssignment (cap ∘ e) (X.submatrix id e) ↔ IsFeasibleAssignment cap X := by
  constructor
  · intro ⟨hrow, hcol, hbin⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have h := hrow i
      simp only [Matrix.submatrix_apply, id_eq] at h
      rwa [Equiv.sum_comp e (fun j => X i j)] at h
    · intro j
      have h := hcol (e.symm j)
      simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply, Equiv.apply_symm_apply] at h
      exact h
    · intro i j
      have h := hbin i (e.symm j)
      simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply] at h
      exact h
  · intro ⟨hrow, hcol, hbin⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Matrix.submatrix_apply, id_eq]
      rw [Equiv.sum_comp e (fun j => X i j)]
      exact hrow i
    · intro j'
      simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact hcol (e j')
    · intro i j'
      simp only [Matrix.submatrix_apply, id_eq]
      exact hbin i (e j')

/-- Objective preservation under heterogeneous offer reindexing $e : \kappa' \simeq \kappa$. -/
theorem heterogeneous_revenue_eq [Fintype ι] [Fintype κ] {κ' : Type*} [Fintype κ']
    (e : κ' ≃ κ) (α γ p : ι → ℝ) (δ : κ → ℝ) (X : Matrix ι κ ℕ) :
    totalExpectedRevenue α γ p (δ ∘ e) (X.submatrix id e) = totalExpectedRevenue α γ p δ X := by
  simp only [totalExpectedRevenue_def, assignedOffer_def, Matrix.submatrix_apply, id_eq,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.sum_comp e (fun j => δ j * (X i j : ℝ))]

end OptimizationProblem

end Papers.arxiv_2308_12606
