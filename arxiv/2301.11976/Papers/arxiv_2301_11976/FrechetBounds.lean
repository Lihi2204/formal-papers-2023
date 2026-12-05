module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Philip Dawid, Stephen Senn,
   "Personalised Decision-Making without Counterfactuals", arXiv:2301.11976 (v1),
   https://arxiv.org/abs/2301.11976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2301_11976.DecisionTheory

/-!
# Fréchet Bounds on Probabilities of Benefit and Harm With and Without Covariates

This module formalizes Sections 5.1 and 5.2 of A. Philip Dawid and Stephen Senn,
*Personalised Decision-Making without Counterfactuals* (`arXiv:2301.11976v1`):

- **Section 5.1**: Parametrization of the $2 \times 2$ interventional
  transition matrix $P(\tau, \rho)$ in terms of the average treatment effect
  $\tau$ and outcome prevalence contrast $\rho$, nonnegativity
  characterization $|\tau| + |\rho| \le 1$, degeneracy characterization
  $|\tau| + |\rho| = 1$, Table 1 joint potential-outcome representation with
  slack variable $\xi = \mathrm{PB} + \mathrm{PH}$, Fréchet feasibility bounds
  $|\tau| \le \xi \le 1 - |\rho|$, sharpness/achievability on
  `Measure (Bool × Bool)`, and Remark 1.
- **Section 5.1.1**: Bounds $\mathrm{PB}_- = \frac{1}{2}(|\tau| + \tau)
  = \max\{\tau, 0\}$ and $\mathrm{PB}_+ = \frac{1}{2}(1 - |\rho| + \tau)
  = \min\{\Pr(Y = 1 \mid X \leftarrow 1), \Pr(Y = 0 \mid X \leftarrow 0)\}$ on the probability of
  benefit $\mathrm{PB}$ and probability of harm $\mathrm{PH} = \mathrm{PB} - \tau$, and evaluation
  on Example 1 (`0.28 ≤ PB ≤ 0.49`, `0 ≤ PH ≤ 0.21`).
- **Section 5.2**: Covariate-stratified bounds
  $|\tau(l)| \le \xi(l) \le 1 - |\rho(l)|$, tightened marginal interval
  $L = \sum_l |\tau(l)|\Pr(L = l) \le \xi \le 1 - \sum_l |\rho(l)|\Pr(L = l) = U$, repaired
  marginal identity $\rho = \sum_l \rho(l)\Pr(L = l)$ (with a counterexample to the printed
  $\rho = 1 - \sum_l \rho(l)\Pr(L = l)$ in `analysis.tex:187`),
  strict containment under stratum sign heterogeneity, Remark 2 on point
  identification, and Section 5.2.1 on observational data
  with a sufficient covariate.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Papers.arxiv_2301_11976

@[expose] public section

/-! ### 1. Simplest case: transition matrix $P(\tau, \rho)$ and Table 1 (Section 5.1) -/

section SimplestCase

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Equation (2) (`\label{eq:tau}`, `analysis.tex:51-52`):
$\tau := \Pr(Y = 1 \mid X \leftarrow 1) - \Pr(Y = 1 \mid X \leftarrow 0)$, the average treatment
effect (ATE) of $X$ on $Y$. -/
noncomputable def tauParam (μ_int : Bool → Measure Ω) (Y : Ω → Bool) : ℝ :=
  interventionalProb μ_int Y true true - interventionalProb μ_int Y false true

@[simp]
theorem tauParam_def (μ_int : Bool → Measure Ω) (Y : Ω → Bool) :
    tauParam μ_int Y =
      interventionalProb μ_int Y true true - interventionalProb μ_int Y false true := rfl

theorem tauParam_eq_ate (μ_int : Bool → Measure Ω) (Y : Ω → Bool) :
    tauParam μ_int Y = ate μ_int Y := rfl

/-- Equation (3) (`\label{eq:rho}`, `analysis.tex:53-55`):
$\rho := \Pr(Y = 1 \mid X \leftarrow 1) - \Pr(Y = 0 \mid X \leftarrow 0)$. -/
noncomputable def rhoParam (μ_int : Bool → Measure Ω) (Y : Ω → Bool) : ℝ :=
  interventionalProb μ_int Y true true - interventionalProb μ_int Y false false

@[simp]
theorem rhoParam_def (μ_int : Bool → Measure Ω) (Y : Ω → Bool) :
    rhoParam μ_int Y =
      interventionalProb μ_int Y true true - interventionalProb μ_int Y false false := rfl

/-- Complement probability identity $\Pr(Y = 0 \mid X \leftarrow x)
  = 1 - \Pr(Y = 1 \mid X \leftarrow x)$ under a probability measure `μ_int x`. -/
theorem interventionalProb_false_eq_one_sub (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (x : Bool)
    [IsProbabilityMeasure (μ_int x)] (hY : MeasurableSet {ω | Y ω = true}) :
    interventionalProb μ_int Y x false = 1 - interventionalProb μ_int Y x true := by
  simp only [interventionalProb_def]
  have hcompl : {ω | Y ω = false} = {ω | Y ω = true}ᶜ := by
    ext ω; cases Y ω <;> simp
  rw [hcompl, measureReal_compl hY, probReal_univ]

/-- Section 5.1 (`analysis.tex:57`): equivalent representation
$\rho = \Pr(Y = 1 \mid X \leftarrow 1) + \Pr(Y = 1 \mid X \leftarrow 0) - 1$. -/
theorem rhoParam_eq_add_sub_one (μ_int : Bool → Measure Ω) (Y : Ω → Bool)
    [IsProbabilityMeasure (μ_int false)] (hY : MeasurableSet {ω | Y ω = true}) :
    rhoParam μ_int Y =
      interventionalProb μ_int Y true true + interventionalProb μ_int Y false true - 1 := by
  rw [rhoParam_def, interventionalProb_false_eq_one_sub μ_int Y false hY]
  ring

/-- Equation (4) (`\label{eq:P}`, `analysis.tex:60-71`): the $2 \times 2$ transition matrix
$P = P(\tau, \rho)$ from $X \in \{1, 0\}$ (`true`, `false`) to $Y \in \{1, 0\}$ (`true`, `false`):
$$P(\tau, \rho) = \begin{pmatrix}
  \frac{1}{2}(1 + \tau + \rho) & \frac{1}{2}(1 - \tau - \rho) \\
  \frac{1}{2}(1 - \tau + \rho) & \frac{1}{2}(1 + \tau - \rho)
\end{pmatrix}.$$ -/
noncomputable def transitionMatrix (τ ρ : ℝ) : Matrix Bool Bool ℝ
  | true, true => (1 + τ + ρ) / 2
  | true, false => (1 - τ - ρ) / 2
  | false, true => (1 - τ + ρ) / 2
  | false, false => (1 + τ - ρ) / 2

@[simp]
theorem transitionMatrix_true_true (τ ρ : ℝ) :
    transitionMatrix τ ρ true true = (1 + τ + ρ) / 2 := rfl

@[simp]
theorem transitionMatrix_true_false (τ ρ : ℝ) :
    transitionMatrix τ ρ true false = (1 - τ - ρ) / 2 := rfl

@[simp]
theorem transitionMatrix_false_true (τ ρ : ℝ) :
    transitionMatrix τ ρ false true = (1 - τ + ρ) / 2 := rfl

@[simp]
theorem transitionMatrix_false_false (τ ρ : ℝ) :
    transitionMatrix τ ρ false false = (1 + τ - ρ) / 2 := rfl

/-- Each row of `transitionMatrix τ ρ` sums to $1$. -/
theorem transitionMatrix_row_sum (τ ρ : ℝ) (x : Bool) :
    transitionMatrix τ ρ x true + transitionMatrix τ ρ x false = 1 := by
  cases x <;> simp [transitionMatrix] <;> ring

/-- Section 5.1: the transition matrix $P(\tau, \rho)$ evaluated at
$(\tau, \rho) = (\mathrm{tauParam}, \mathrm{rhoParam})$ recovers all four interventional response
probabilities $\Pr(Y = y \mid X \leftarrow x)$. -/
theorem transitionMatrix_eq_interventionalProb (μ_int : Bool → Measure Ω) (Y : Ω → Bool)
    [IsProbabilityMeasure (μ_int true)] [IsProbabilityMeasure (μ_int false)]
    (hY : MeasurableSet {ω | Y ω = true}) (x y : Bool) :
    transitionMatrix (tauParam μ_int Y) (rhoParam μ_int Y) x y =
      interventionalProb μ_int Y x y := by
  have h1 := interventionalProb_false_eq_one_sub μ_int Y true hY
  have h0 := interventionalProb_false_eq_one_sub μ_int Y false hY
  cases x <;> cases y <;> simp only [transitionMatrix, tauParam_def, rhoParam_def] <;> linarith

/-- **Equation (5) (`\label{eq:rhotau}`, `analysis.tex:71-76`)**: all four transition probabilities
in $P(\tau, \rho)$ are non-negative if and only if $|\tau| + |\rho| \le 1$. -/
theorem transitionMatrix_nonneg_iff (τ ρ : ℝ) :
    (∀ x y : Bool, 0 ≤ transitionMatrix τ ρ x y) ↔ |τ| + |ρ| ≤ 1 := by
  constructor
  · intro h
    have h11 := h true true
    have h10 := h true false
    have h01 := h false true
    have h00 := h false false
    simp only [transitionMatrix] at h11 h10 h01 h00
    rcases le_total 0 τ with hτ | hτ <;> rcases le_total 0 ρ with hρ | hρ
    · rw [abs_of_nonneg hτ, abs_of_nonneg hρ]; linarith
    · rw [abs_of_nonneg hτ, abs_of_nonpos hρ]; linarith
    · rw [abs_of_nonpos hτ, abs_of_nonneg hρ]; linarith
    · rw [abs_of_nonpos hτ, abs_of_nonpos hρ]; linarith
  · intro h x y
    have hτ := le_abs_self τ
    have hτ' := neg_le_abs τ
    have hρ := le_abs_self ρ
    have hρ' := neg_le_abs ρ
    cases x <;> cases y <;> simp only [transitionMatrix] <;> linarith

/-- Section 5.1 (`analysis.tex:77-78`): under the validity condition $|\tau| + |\rho| \le 1$,
equality $|\tau| + |\rho| = 1$ holds if and only if $P(\tau, \rho)$ is degenerate (at least one of
its four entries is $0$). -/
theorem abs_tau_add_abs_rho_eq_one_iff_exists_transitionMatrix_eq_zero (τ ρ : ℝ)
    (h : |τ| + |ρ| ≤ 1) :
    |τ| + |ρ| = 1 ↔ ∃ x y : Bool, transitionMatrix τ ρ x y = 0 := by
  have hτ := le_abs_self τ
  have hτ' := neg_le_abs τ
  have hρ := le_abs_self ρ
  have hρ' := neg_le_abs ρ
  constructor
  · intro heq
    rcases le_total 0 τ with hτ0 | hτ0 <;> rcases le_total 0 ρ with hρ0 | hρ0
    · rw [abs_of_nonneg hτ0, abs_of_nonneg hρ0] at heq
      exact ⟨true, false, by simp [transitionMatrix]; linarith⟩
    · rw [abs_of_nonneg hτ0, abs_of_nonpos hρ0] at heq
      exact ⟨false, true, by simp [transitionMatrix]; linarith⟩
    · rw [abs_of_nonpos hτ0, abs_of_nonneg hρ0] at heq
      exact ⟨false, false, by simp [transitionMatrix]; linarith⟩
    · rw [abs_of_nonpos hτ0, abs_of_nonpos hρ0] at heq
      exact ⟨true, true, by simp [transitionMatrix]; linarith⟩
  · rintro ⟨x, y, hxy⟩
    cases x <;> cases y <;> simp only [transitionMatrix] at hxy <;> linarith

/-- **Table 1 (`\label{tab:r0r1}`, `analysis.tex:86-97`)**: joint probability distribution of
$\mathbf{Y} = (Y(1), Y(0))$ parametrized by $(\tau, \rho)$ and the slack variable $\xi$:
- $(Y(1) = 1, Y(0) = 1) \mapsto \frac{1}{2}(1 + \rho - \xi)$
- $(Y(1) = 1, Y(0) = 0) \mapsto \frac{1}{2}(\xi + \tau)$
- $(Y(1) = 0, Y(0) = 1) \mapsto \frac{1}{2}(\xi - \tau)$
- $(Y(1) = 0, Y(0) = 0) \mapsto \frac{1}{2}(1 - \rho - \xi)$. -/
noncomputable def jointOutcomeTable (τ ρ ξ : ℝ) : Matrix Bool Bool ℝ
  | true, true => (1 + ρ - ξ) / 2
  | true, false => (ξ + τ) / 2
  | false, true => (ξ - τ) / 2
  | false, false => (1 - ρ - ξ) / 2

@[simp]
theorem jointOutcomeTable_true_true (τ ρ ξ : ℝ) :
    jointOutcomeTable τ ρ ξ true true = (1 + ρ - ξ) / 2 := rfl

@[simp]
theorem jointOutcomeTable_true_false (τ ρ ξ : ℝ) :
    jointOutcomeTable τ ρ ξ true false = (ξ + τ) / 2 := rfl

@[simp]
theorem jointOutcomeTable_false_true (τ ρ ξ : ℝ) :
    jointOutcomeTable τ ρ ξ false true = (ξ - τ) / 2 := rfl

@[simp]
theorem jointOutcomeTable_false_false (τ ρ ξ : ℝ) :
    jointOutcomeTable τ ρ ξ false false = (1 - ρ - ξ) / 2 := rfl

/-- Row marginals of Table 1 match the first row of $P(\tau, \rho)$
($\Pr(Y(1) = y_1)$). -/
theorem jointOutcomeTable_row_marginal (τ ρ ξ : ℝ) (y₁ : Bool) :
    jointOutcomeTable τ ρ ξ y₁ true + jointOutcomeTable τ ρ ξ y₁ false =
      transitionMatrix τ ρ true y₁ := by
  cases y₁ <;> simp [jointOutcomeTable, transitionMatrix] <;> ring

/-- Column marginals of Table 1 match the second row of $P(\tau, \rho)$
($\Pr(Y(0) = y_0)$). -/
theorem jointOutcomeTable_col_marginal (τ ρ ξ : ℝ) (y₀ : Bool) :
    jointOutcomeTable τ ρ ξ true y₀ + jointOutcomeTable τ ρ ξ false y₀ =
      transitionMatrix τ ρ false y₀ := by
  cases y₀ <;> simp [jointOutcomeTable, transitionMatrix] <;> ring

/-- The four entries of Table 1 sum to $1$. -/
theorem jointOutcomeTable_total_sum (τ ρ ξ : ℝ) :
    (∑ y₁ : Bool, ∑ y₀ : Bool, jointOutcomeTable τ ρ ξ y₁ y₀) = 1 := by
  simp [jointOutcomeTable]; ring

/-- The slack variable $\xi := \mathrm{PB} + \mathrm{PH}
  = \Pr(Y(1) = 1, Y(0) = 0) + \Pr(Y(1) = 0, Y(0) = 1) = \Pr(Y(1) \neq Y(0))$
in Table 1 (`\label{tab:r0r1}`, `analysis.tex:99-103`). -/
noncomputable def slackXi (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) : ℝ :=
  probBenefit μ Y_pot + probHarm μ Y_pot

@[simp]
theorem slackXi_def (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) :
    slackXi μ Y_pot = probBenefit μ Y_pot + probHarm μ Y_pot := rfl

/-- **Table 1 representation theorem (`\label{tab:r0r1}`, `analysis.tex:84-101`)**: for any
probability measure `μ` and measurable binary potential outcomes `Y_pot : Bool → Ω → Bool`, the four
joint probabilities $\Pr(Y(1) = y_1, Y(0) = y_0)$ are given by `jointOutcomeTable τ ρ ξ y₁ y₀` where
$\tau = \Pr(Y(1) = 1) - \Pr(Y(0) = 1)$, $\rho = \Pr(Y(1) = 1) - \Pr(Y(0) = 0)$, and
$\xi = \mathrm{slackXi}(\mu, Y_{\mathrm{pot}})$. -/
theorem measureReal_potentialOutcome_pair_eq_jointOutcomeTable (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y_pot : Bool → Ω → Bool)
    (hY₁ : MeasurableSet {ω | Y_pot true ω = true})
    (hY₀ : MeasurableSet {ω | Y_pot false ω = true}) (y₁ y₀ : Bool) :
    let τ := μ.real {ω | Y_pot true ω = true} - μ.real {ω | Y_pot false ω = true}
    let ρ := μ.real {ω | Y_pot true ω = true} - μ.real {ω | Y_pot false ω = false}
    let ξ := slackXi μ Y_pot
    μ.real {ω | Y_pot true ω = y₁ ∧ Y_pot false ω = y₀} =
      jointOutcomeTable τ ρ ξ y₁ y₀ := by
  dsimp only
  have hY₁_false : MeasurableSet {ω | Y_pot true ω = false} := by
    convert hY₁.compl using 1; ext ω; cases Y_pot true ω <;> simp
  have hY₀_false : MeasurableSet {ω | Y_pot false ω = false} := by
    convert hY₀.compl using 1; ext ω; cases Y_pot false ω <;> simp
  have h_row1 : μ.real {ω | Y_pot true ω = true} =
      μ.real {ω | Y_pot true ω = true ∧ Y_pot false ω = true} +
        μ.real {ω | Y_pot true ω = true ∧ Y_pot false ω = false} := by
    have hpart : {ω | Y_pot true ω = true} =
        {ω | Y_pot true ω = true ∧ Y_pot false ω = true} ∪
          {ω | Y_pot true ω = true ∧ Y_pot false ω = false} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; cases Y_pot false ω <;> simp
    have hdisj : Disjoint {ω | Y_pot true ω = true ∧ Y_pot false ω = true}
        {ω | Y_pot true ω = true ∧ Y_pot false ω = false} :=
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁ h₂; rw [h₁.2] at h₂; exact Bool.false_ne_true h₂.2.symm
    rw [hpart, measureReal_union hdisj (hY₁.inter hY₀_false)]
  have h_col1 : μ.real {ω | Y_pot false ω = true} =
      μ.real {ω | Y_pot true ω = true ∧ Y_pot false ω = true} +
        μ.real {ω | Y_pot true ω = false ∧ Y_pot false ω = true} := by
    have hpart : {ω | Y_pot false ω = true} =
        {ω | Y_pot true ω = true ∧ Y_pot false ω = true} ∪
          {ω | Y_pot true ω = false ∧ Y_pot false ω = true} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; cases Y_pot true ω <;> simp
    have hdisj : Disjoint {ω | Y_pot true ω = true ∧ Y_pot false ω = true}
        {ω | Y_pot true ω = false ∧ Y_pot false ω = true} :=
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁ h₂; rw [h₁.1] at h₂; exact Bool.false_ne_true h₂.1.symm
    rw [hpart, measureReal_union hdisj (hY₁_false.inter hY₀)]
  have h_col0 : μ.real {ω | Y_pot false ω = false} =
      μ.real {ω | Y_pot true ω = true ∧ Y_pot false ω = false} +
        μ.real {ω | Y_pot true ω = false ∧ Y_pot false ω = false} := by
    have hpart : {ω | Y_pot false ω = false} =
        {ω | Y_pot true ω = true ∧ Y_pot false ω = false} ∪
          {ω | Y_pot true ω = false ∧ Y_pot false ω = false} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; cases Y_pot true ω <;> simp
    have hdisj : Disjoint {ω | Y_pot true ω = true ∧ Y_pot false ω = false}
        {ω | Y_pot true ω = false ∧ Y_pot false ω = false} :=
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁ h₂; rw [h₁.1] at h₂; exact Bool.false_ne_true h₂.1.symm
    rw [hpart, measureReal_union hdisj (hY₁_false.inter hY₀_false)]
  have h_sum1 : μ.real {ω | Y_pot false ω = true} + μ.real {ω | Y_pot false ω = false} = 1 := by
    have hcompl : {ω | Y_pot false ω = false} = {ω | Y_pot false ω = true}ᶜ := by
      ext ω; cases Y_pot false ω <;> simp
    rw [hcompl, measureReal_compl hY₀, probReal_univ]; ring
  simp only [slackXi_def, probBenefit_def, probHarm_def]
  cases y₁ <;> cases y₀ <;> simp only [jointOutcomeTable] <;> linarith

/-- **Equation (6) (`\label{eq:basicineq}`, `analysis.tex:103-107`)**: all four internal entries of
Table 1 (`jointOutcomeTable τ ρ ξ`) are non-negative if and only if
$|\tau| \le \xi \le 1 - |\rho|$. -/
theorem jointOutcomeTable_nonneg_iff (τ ρ ξ : ℝ) :
    (∀ y₁ y₀ : Bool, 0 ≤ jointOutcomeTable τ ρ ξ y₁ y₀) ↔
      |τ| ≤ ξ ∧ ξ ≤ 1 - |ρ| := by
  constructor
  · intro h
    have h11 := h true true
    have h10 := h true false
    have h01 := h false true
    have h00 := h false false
    simp only [jointOutcomeTable] at h11 h10 h01 h00
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    have hρ : |ρ| ≤ 1 - ξ := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rintro ⟨hτ, hρ⟩ y₁ y₀
    have hτ₁ := (abs_le.mp hτ).1
    have hτ₂ := (abs_le.mp hτ).2
    have hρ' : |ρ| ≤ 1 - ξ := by linarith
    have hρ₁ := (abs_le.mp hρ').1
    have hρ₂ := (abs_le.mp hρ').2
    cases y₁ <;> cases y₀ <;> simp only [jointOutcomeTable] <;> linarith

/-- Measure-theoretic Fréchet bounds on $\xi = \mathrm{slackXi}(\mu, Y_{\mathrm{pot}})$: for any
probability measure `μ` and measurable binary potential outcomes `Y_pot`,
$|\tau| \le \xi \le 1 - |\rho|$. -/
theorem slackXi_bounds (μ : Measure Ω) [IsProbabilityMeasure μ] (Y_pot : Bool → Ω → Bool)
    (hY₁ : MeasurableSet {ω | Y_pot true ω = true})
    (hY₀ : MeasurableSet {ω | Y_pot false ω = true}) :
    let τ := μ.real {ω | Y_pot true ω = true} - μ.real {ω | Y_pot false ω = true}
    let ρ := μ.real {ω | Y_pot true ω = true} - μ.real {ω | Y_pot false ω = false}
    |τ| ≤ slackXi μ Y_pot ∧ slackXi μ Y_pot ≤ 1 - |ρ| := by
  dsimp only
  rw [← jointOutcomeTable_nonneg_iff]
  intro y₁ y₀
  rw [← measureReal_potentialOutcome_pair_eq_jointOutcomeTable μ Y_pot hY₁ hY₀ y₁ y₀]
  exact measureReal_nonneg

/-- **Remark 1 (`\label{rem:pointsimp}`, `analysis.tex:112-124`)**: under the marginal validity
condition $|\tau| + |\rho| \le 1$, the interval $[|\tau|, 1 - |\rho|]$ shrinks to a point
($|\tau| = 1 - |\rho|$) if and only if $|\tau| + |\rho| = 1$, i.e. if and only if $P(\tau, \rho)$ is
degenerate ($\Pr(Y = y \mid X \leftarrow x) = 0$ for some $x, y \in \{0, 1\}$). -/
theorem frechetInterval_singleton_iff_degenerate (τ ρ : ℝ) (h : |τ| + |ρ| ≤ 1) :
    (|τ| = 1 - |ρ| ↔ |τ| + |ρ| = 1) ∧
      (|τ| = 1 - |ρ| ↔ ∃ x y : Bool, transitionMatrix τ ρ x y = 0) := by
  have heq : |τ| = 1 - |ρ| ↔ |τ| + |ρ| = 1 := ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  exact ⟨heq, heq.trans (abs_tau_add_abs_rho_eq_one_iff_exists_transitionMatrix_eq_zero τ ρ h)⟩

/-- Remark 1 (`\label{rem:pointsimp}`, `analysis.tex:120-124`): when $\Pr(Y(x) = y) = 0$, both joint
events $(Y(x) = y, Y(\bar{x}) = 0)$ and $(Y(x) = y, Y(\bar{x}) = 1)$ have probability $0$. -/
theorem joint_prob_eq_zero_of_marginal_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y_pot : Bool → Ω → Bool) (x y y_other : Bool)
    (hzero : μ.real {ω | Y_pot x ω = y} = 0) :
    μ.real {ω | Y_pot x ω = y ∧ Y_pot (!x) ω = y_other} = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  rw [← hzero]
  exact measureReal_mono fun ω hω ↦ hω.1

end SimplestCase

/-! ### 2. Bounds on probability of benefit and probability of harm (Section 5.1.1) -/

section BenefitAndHarmBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lower bound $\mathrm{PB}_-(\tau) := \frac{1}{2}(|\tau| + \tau)$ on the probability of benefit
(Section 5.1.1, `analysis.tex:131`). -/
noncomputable def pbLower (τ : ℝ) : ℝ := (|τ| + τ) / 2

@[simp]
theorem pbLower_def (τ : ℝ) : pbLower τ = (|τ| + τ) / 2 := rfl

/-- Upper bound $\mathrm{PB}_+(\tau, \rho) := \frac{1}{2}(1 - |\rho| + \tau)$ on the probability of
benefit (Section 5.1.1, `analysis.tex:132`). -/
noncomputable def pbUpper (τ ρ : ℝ) : ℝ := (1 - |ρ| + τ) / 2

@[simp]
theorem pbUpper_def (τ ρ : ℝ) : pbUpper τ ρ = (1 - |ρ| + τ) / 2 := rfl

/-- Lower bound $\mathrm{PH}_-(\tau) := \frac{1}{2}(|\tau| - \tau)$ on the probability of harm
(Section 5.1.1, `analysis.tex:135`). -/
noncomputable def phLower (τ : ℝ) : ℝ := (|τ| - τ) / 2

@[simp]
theorem phLower_def (τ : ℝ) : phLower τ = (|τ| - τ) / 2 := rfl

/-- Upper bound $\mathrm{PH}_+(\tau, \rho) := \frac{1}{2}(1 - |\rho| - \tau)$ on the probability of
harm (Section 5.1.1, `analysis.tex:135`). -/
noncomputable def phUpper (τ ρ : ℝ) : ℝ := (1 - |ρ| - τ) / 2

@[simp]
theorem phUpper_def (τ ρ : ℝ) : phUpper τ ρ = (1 - |ρ| - τ) / 2 := rfl

/-- Section 5.1.1 (`analysis.tex:131`):
$\mathrm{PB}_-(\tau) = \frac{1}{2}(|\tau| + \tau) = \max\{\tau, 0\}$. -/
theorem pbLower_eq_max (τ : ℝ) : pbLower τ = max τ 0 := by
  unfold pbLower
  rcases le_total 0 τ with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_nonpos h, max_eq_right h]; ring

/-- Section 5.1.1 (`analysis.tex:132-133`):
$\mathrm{PB}_+(\tau, \rho) = \frac{1}{2}(1 - |\rho| + \tau)
  = \min\{\Pr(Y = 1 \mid X \leftarrow 1), \Pr(Y = 0 \mid X \leftarrow 0)\}$. -/
theorem pbUpper_eq_min (τ ρ : ℝ) :
    pbUpper τ ρ = min (transitionMatrix τ ρ true true) (transitionMatrix τ ρ false false) := by
  unfold pbUpper
  simp only [transitionMatrix]
  rcases le_total 0 ρ with h | h
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, min_eq_left (by linarith)]; ring

/-- Section 5.1.1 (`analysis.tex:135`): $\mathrm{PH}_-(\tau) = \mathrm{PB}_-(\tau) - \tau
  = \max\{-\tau, 0\}$. -/
theorem phLower_eq_pbLower_sub_and_max (τ : ℝ) :
    phLower τ = pbLower τ - τ ∧ phLower τ = max (-τ) 0 := by
  unfold phLower pbLower
  refine ⟨by ring, ?_⟩
  rcases le_total 0 τ with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring

/-- Section 5.1.1 (`analysis.tex:135`):
$\mathrm{PH}_+(\tau, \rho) = \mathrm{PB}_+(\tau, \rho) - \tau
  = \min\{\Pr(Y = 0 \mid X \leftarrow 1), \Pr(Y = 1 \mid X \leftarrow 0)\}$. -/
theorem phUpper_eq_pbUpper_sub_and_min (τ ρ : ℝ) :
    phUpper τ ρ = pbUpper τ ρ - τ ∧
      phUpper τ ρ = min (transitionMatrix τ ρ true false) (transitionMatrix τ ρ false true) := by
  unfold phUpper pbUpper
  refine ⟨by ring, ?_⟩
  simp only [transitionMatrix]
  rcases le_total 0 ρ with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos h, min_eq_right (by linarith)]; ring

/-- Section 5.1.1 (`analysis.tex:128-136`): for any probability measure `μ` and measurable binary
potential outcomes `Y_pot`,
- $\mathrm{PB} = \frac{1}{2}(\xi + \tau)$ and
  $\mathrm{PH} = \frac{1}{2}(\xi - \tau) = \mathrm{PB} - \tau$,
- $\mathrm{PB}_-(\tau) \le \mathrm{PB} \le \mathrm{PB}_+(\tau, \rho)$,
- $\mathrm{PH}_-(\tau) \le \mathrm{PH} \le \mathrm{PH}_+(\tau, \rho)$. -/
theorem probBenefit_and_probHarm_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y_pot : Bool → Ω → Bool)
    (hY₁ : MeasurableSet {ω | Y_pot true ω = true})
    (hY₀ : MeasurableSet {ω | Y_pot false ω = true}) :
    let τ := μ.real {ω | Y_pot true ω = true} - μ.real {ω | Y_pot false ω = true}
    let ρ := μ.real {ω | Y_pot true ω = true} - μ.real {ω | Y_pot false ω = false}
    let ξ := slackXi μ Y_pot
    probBenefit μ Y_pot = (ξ + τ) / 2 ∧
      probHarm μ Y_pot = (ξ - τ) / 2 ∧
      probHarm μ Y_pot = probBenefit μ Y_pot - τ ∧
      (pbLower τ ≤ probBenefit μ Y_pot ∧ probBenefit μ Y_pot ≤ pbUpper τ ρ) ∧
      (phLower τ ≤ probHarm μ Y_pot ∧ probHarm μ Y_pot ≤ phUpper τ ρ) := by
  dsimp only
  have hpb := measureReal_potentialOutcome_pair_eq_jointOutcomeTable μ Y_pot hY₁ hY₀ true false
  have hph := measureReal_potentialOutcome_pair_eq_jointOutcomeTable μ Y_pot hY₁ hY₀ false true
  dsimp only [jointOutcomeTable] at hpb hph
  rw [← probBenefit_def] at hpb
  rw [← probHarm_def] at hph
  have hbounds := slackXi_bounds μ Y_pot hY₁ hY₀
  dsimp only at hbounds
  unfold pbLower pbUpper phLower phUpper
  refine ⟨hpb, hph, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Example 1 benefit and harm bounds (`analysis.tex:137-140`)**: for Example 1
($\Pr(Y = 1 \mid X \leftarrow 1) = 0.49$, $\Pr(Y = 1 \mid X \leftarrow 0) = 0.21$), we have
$\tau = 0.28$, $\rho = -0.30$, $\mathrm{PB}_- = 0.28$, $\mathrm{PB}_+ = 0.49$,
$\mathrm{PH}_- = 0$, and $\mathrm{PH}_+ = 0.21$. -/
theorem example1_benefit_and_harm_bounds :
    let p₁ : ℝ := 49 / 100
    let p₀ : ℝ := 21 / 100
    let τ := p₁ - p₀
    let ρ := p₁ - (1 - p₀)
    τ = 28 / 100 ∧
      ρ = -30 / 100 ∧
      pbLower τ = 28 / 100 ∧
      pbUpper τ ρ = 49 / 100 ∧
      phLower τ = 0 ∧
      phUpper τ ρ = 21 / 100 := by
  dsimp only
  unfold pbLower pbUpper phLower phUpper
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num

end BenefitAndHarmBounds

/-! ### 3. Covariate information and tightened Fréchet bounds (Section 5.2) -/

section CovariateBounds

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]

/-- Lower bound $L := \sum_l |\tau(l)| \Pr(L = l)$ on $\xi$ in Equation (8)
(`\label{eq:impb}`, `analysis.tex:182-184`). -/
def covLowerBound (τ_cov w : α → ℝ) : ℝ :=
  ∑ l : α, |τ_cov l| * w l

@[simp]
theorem covLowerBound_def (τ_cov w : α → ℝ) :
    covLowerBound τ_cov w = ∑ l : α, |τ_cov l| * w l := rfl

/-- Upper bound $U := 1 - \sum_l |\rho(l)| \Pr(L = l)$ on $\xi$ in Equation (8)
(`\label{eq:impb}`, `analysis.tex:182-184`). -/
def covUpperBound (ρ_cov w : α → ℝ) : ℝ :=
  1 - ∑ l : α, |ρ_cov l| * w l

@[simp]
theorem covUpperBound_def (ρ_cov w : α → ℝ) :
    covUpperBound ρ_cov w = 1 - ∑ l : α, |ρ_cov l| * w l := rfl

/-- **Equation (8) (`\label{eq:impb}`, `analysis.tex:178-184`)**: when each stratum $l$ satisfies
Equation (7) (`\label{eq:sineq}`, $|\tau(l)| \le \xi(l) \le 1 - |\rho(l)|$) and the covariate
weights satisfy $w(l) \ge 0$ and $\sum_l w(l) = 1$, the marginal slack variable
$\xi = \sum_l \xi(l) w(l)$ satisfies
$$L := \sum_l |\tau(l)| w(l) \le \xi \le 1 - \sum_l |\rho(l)| w(l) =: U.$$ -/
theorem covLowerBound_le_sum_xi_and_le_covUpperBound (τ_cov ρ_cov ξ_cov w : α → ℝ)
    (hw_nonneg : ∀ l, 0 ≤ w l) (hw_sum : ∑ l : α, w l = 1)
    (h_stratum : ∀ l, |τ_cov l| ≤ ξ_cov l ∧ ξ_cov l ≤ 1 - |ρ_cov l|) :
    covLowerBound τ_cov w ≤ ∑ l : α, ξ_cov l * w l ∧
      (∑ l : α, ξ_cov l * w l) ≤ covUpperBound ρ_cov w := by
  unfold covLowerBound covUpperBound
  refine ⟨sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (h_stratum l).1 (hw_nonneg l), ?_⟩
  calc
    ∑ l : α, ξ_cov l * w l ≤ ∑ l : α, (1 - |ρ_cov l|) * w l :=
      sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (h_stratum l).2 (hw_nonneg l)
    _ = (∑ l : α, w l) - ∑ l : α, |ρ_cov l| * w l := by
      simp_rw [sub_mul, one_mul, sum_sub_distrib]
    _ = 1 - ∑ l : α, |ρ_cov l| * w l := by rw [hw_sum]

/-- Law of total probability for $\rho$: when $L$ is unaffected by intervention so that
$\Pr(L = l \mid X \leftarrow 1) = \Pr(L = l \mid X \leftarrow 0) = w(l)$, the unconditional
parameter $\rho$ equals $\sum_l \rho(l) w(l)$, where
$\rho(l) = \Pr(Y = 1 \mid L = l, X \leftarrow 1) - \Pr(Y = 0 \mid L = l, X \leftarrow 0)$
(repaired form of `analysis.tex:187`; see `README.md#formalization-notes`). -/
theorem sum_condRho_mul_marginal_eq_rhoParam (μ_int : Bool → Measure Ω) (Y : Ω → Bool)
    (L : Ω → α) (w : α → ℝ)
    [IsFiniteMeasure (μ_int true)] [IsFiniteMeasure (μ_int false)]
    (hL : ∀ l, MeasurableSet {ω | L ω = l})
    (hY₁ : MeasurableSet {ω | Y ω = true}) (hY₀ : MeasurableSet {ω | Y ω = false})
    (hw₁ : ∀ l, (μ_int true).real {ω | L ω = l} = w l)
    (hw₀ : ∀ l, (μ_int false).real {ω | L ω = l} = w l) :
    ∑ l : α, (condInterventionalProb μ_int Y L l true true -
      condInterventionalProb μ_int Y L l false false) * w l = rhoParam μ_int Y := by
  simp_rw [sub_mul]
  rw [sum_sub_distrib]
  have h1 : ∑ l : α, condInterventionalProb μ_int Y L l true true * w l =
      interventionalProb μ_int Y true true := by
    simp_rw [← hw₁]
    exact sum_condInterventionalProb_mul_marginal μ_int Y L true true hL hY₁
  have h0 : ∑ l : α, condInterventionalProb μ_int Y L l false false * w l =
      interventionalProb μ_int Y false false := by
    simp_rw [← hw₀]
    exact sum_condInterventionalProb_mul_marginal μ_int Y L false false hL hY₀
  rw [h1, h0, rhoParam_def]

/-- Counterexample to the literal printed formula $\rho = 1 - \sum_l \rho(l)\Pr(L = l)$ in
`analysis.tex:187` (`arXiv:2301.11976v1`, Section 5.2): in the paper's own parameter regime
$\Pr(Y = 1 \mid X \leftarrow 1) = 0.49$, $\Pr(Y = 0 \mid X \leftarrow 0) = 0.79$ (so
$\rho = -0.30$), on Example 2's two-stratum ITT covariate with $0.7\rho(1) = -0.51$ and
$0.3\rho(0) = 0.21$, $\sum_l \rho(l)\Pr(L = l) = -0.30 = \rho$, whereas
$1 - \sum_l \rho(l)\Pr(L = l) = 1.30 \neq \rho$. -/
theorem errata_analysis_line187_rho_counterexample :
    let w : Bool → ℝ | true => 7 / 10 | false => 3 / 10
    let ρ_cov : Bool → ℝ | true => (-51 / 100) / (7 / 10) | false => (21 / 100) / (3 / 10)
    let ρ : ℝ := -30 / 100
    (∀ l, 0 < w l) ∧ (∑ l : Bool, w l = 1) ∧
      (∀ l, |ρ_cov l| ≤ 1) ∧
      (∑ l : Bool, ρ_cov l * w l = ρ) ∧
      ρ ≠ 1 - ∑ l : Bool, ρ_cov l * w l := by
  dsimp only
  refine ⟨?_, by simp; norm_num, ?_, by simp; norm_num, by simp; norm_num⟩
  · intro l; cases l <;> norm_num
  · intro l; cases l <;> norm_num

/-- Section 5.2 (`analysis.tex:186-190`): the covariate-tightened interval
$[L, U] = [\mathrm{covLowerBound}, \mathrm{covUpperBound}]$ is always contained in the
unconditional Fréchet interval $[|\tau|, 1 - |\rho|]$ where $\tau = \sum_l \tau(l) w(l)$ and
$\rho = \sum_l \rho(l) w(l)$. -/
theorem covBounds_subset_unconditional_bounds (τ_cov ρ_cov w : α → ℝ)
    (hw_nonneg : ∀ l, 0 ≤ w l) :
    |∑ l : α, τ_cov l * w l| ≤ covLowerBound τ_cov w ∧
      covUpperBound ρ_cov w ≤ 1 - |∑ l : α, ρ_cov l * w l| := by
  unfold covLowerBound covUpperBound
  have h_abs_mul : ∀ (f : α → ℝ) (l : α), |f l * w l| = |f l| * w l := fun f l ↦ by
    rw [abs_mul, abs_of_nonneg (hw_nonneg l)]
  have h1 : |∑ l : α, τ_cov l * w l| ≤ ∑ l : α, |τ_cov l| * w l := by
    calc
      |∑ l : α, τ_cov l * w l| ≤ ∑ l : α, |τ_cov l * w l| := abs_sum_le_sum_abs _ _
      _ = ∑ l : α, |τ_cov l| * w l := sum_congr rfl fun l _ ↦ h_abs_mul τ_cov l
  have h2 : |∑ l : α, ρ_cov l * w l| ≤ ∑ l : α, |ρ_cov l| * w l := by
    calc
      |∑ l : α, ρ_cov l * w l| ≤ ∑ l : α, |ρ_cov l * w l| := abs_sum_le_sum_abs _ _
      _ = ∑ l : α, |ρ_cov l| * w l := sum_congr rfl fun l _ ↦ h_abs_mul ρ_cov l
  exact ⟨h1, by linarith⟩

/-- Strict triangle inequality helper: if two weighted terms in a finite sum have opposite strict
signs, then $|\sum_l f(l) w(l)| < \sum_l |f(l)| w(l)$. -/
private theorem abs_sum_lt_sum_abs_of_mul_neg (f w : α → ℝ)
    (hw_nonneg : ∀ l, 0 ≤ w l) {l₁ l₂ : α} (hw₁ : 0 < w l₁) (hw₂ : 0 < w l₂)
    (hsign : f l₁ * f l₂ < 0) :
    |∑ l : α, f l * w l| < ∑ l : α, |f l| * w l := by
  classical
  have hne : l₁ ≠ l₂ := by
    rintro rfl
    linarith [mul_self_nonneg (f l₁)]
  have hmul_neg : (f l₁ * w l₁) * (f l₂ * w l₂) < 0 := by
    have hw12 : 0 < w l₁ * w l₂ := mul_pos hw₁ hw₂
    calc
      (f l₁ * w l₁) * (f l₂ * w l₂) = (f l₁ * f l₂) * (w l₁ * w l₂) := by ring
      _ < 0 := mul_neg_of_neg_of_pos hsign hw12
  have hpair_abs : |f l₁ * w l₁ + f l₂ * w l₂| < |f l₁ * w l₁| + |f l₂ * w l₂| := by
    rcases lt_trichotomy (f l₁ * w l₁) 0 with ha | ha | ha <;>
      rcases lt_trichotomy (f l₂ * w l₂) 0 with hb | hb | hb
    · exfalso; linarith [mul_pos_of_neg_of_neg ha hb]
    · exfalso; simp [hb] at hmul_neg
    · rw [abs_of_neg ha, abs_of_pos hb]
      rcases le_total 0 (f l₁ * w l₁ + f l₂ * w l₂) with hsum | hsum
      · rw [abs_of_nonneg hsum]; linarith
      · rw [abs_of_nonpos hsum]; linarith
    · exfalso; simp [ha] at hmul_neg
    · exfalso; simp [ha] at hmul_neg
    · exfalso; simp [ha] at hmul_neg
    · rw [abs_of_pos ha, abs_of_neg hb]
      rcases le_total 0 (f l₁ * w l₁ + f l₂ * w l₂) with hsum | hsum
      · rw [abs_of_nonneg hsum]; linarith
      · rw [abs_of_nonpos hsum]; linarith
    · exfalso; simp [hb] at hmul_neg
    · exfalso; linarith [mul_pos ha hb]
  have hpair_lt : |f l₁ * w l₁ + f l₂ * w l₂| < |f l₁| * w l₁ + |f l₂| * w l₂ := by
    rwa [abs_mul, abs_of_pos hw₁, abs_mul, abs_of_pos hw₂] at hpair_abs
  let s : Finset α := {l₁, l₂}
  have hs_sum : ∀ g : α → ℝ, (∑ l : α, g l) = (g l₁ + g l₂) + ∑ l ∈ univ \ s, g l := by
    intro g
    conv_lhs => rw [← sdiff_union_of_subset (subset_univ s)]
    rw [sum_union sdiff_disjoint, sum_pair hne, add_comm]
  rw [hs_sum (fun l ↦ f l * w l), hs_sum (fun l ↦ |f l| * w l)]
  have hrest : |∑ l ∈ univ \ s, f l * w l| ≤ ∑ l ∈ univ \ s, |f l| * w l := by
    calc
      |∑ l ∈ univ \ s, f l * w l| ≤ ∑ l ∈ univ \ s, |f l * w l| := abs_sum_le_sum_abs _ _
      _ = ∑ l ∈ univ \ s, |f l| * w l :=
        sum_congr rfl fun l _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nonneg l)]
  calc
    |(f l₁ * w l₁ + f l₂ * w l₂) + ∑ l ∈ univ \ s, f l * w l|
        ≤ |f l₁ * w l₁ + f l₂ * w l₂| + |∑ l ∈ univ \ s, f l * w l| := abs_add_le _ _
    _ < (|f l₁| * w l₁ + |f l₂| * w l₂) + ∑ l ∈ univ \ s, |f l| * w l :=
      add_lt_add_of_lt_of_le hpair_lt hrest

/-- Section 5.2 (`analysis.tex:187-190`): the covariate-tightened interval $[L, U]$ is strictly
contained in the unconditional interval $[|\tau|, 1 - |\rho|]$ whenever not all $\tau(l)$ have the
same sign ($\tau(l_1)\tau(l_2) < 0$) or not all $\rho(l)$ have the same sign
($\rho(l_1)\rho(l_2) < 0$) on positive-probability strata. -/
theorem covBounds_strict_subset_of_sign_heterogeneity (τ_cov ρ_cov w : α → ℝ)
    (hw_nonneg : ∀ l, 0 ≤ w l) {l₁ l₂ : α} (hw₁ : 0 < w l₁) (hw₂ : 0 < w l₂)
    (h_het : τ_cov l₁ * τ_cov l₂ < 0 ∨ ρ_cov l₁ * ρ_cov l₂ < 0) :
    |∑ l : α, τ_cov l * w l| < covLowerBound τ_cov w ∨
      covUpperBound ρ_cov w < 1 - |∑ l : α, ρ_cov l * w l| := by
  rcases h_het with hτ | hρ
  · exact Or.inl (abs_sum_lt_sum_abs_of_mul_neg τ_cov w hw_nonneg hw₁ hw₂ hτ)
  · right
    unfold covUpperBound
    have hlt := abs_sum_lt_sum_abs_of_mul_neg ρ_cov w hw_nonneg hw₁ hw₂ hρ
    linarith

/-- Section 5.2 (`analysis.tex:191-195`): the covariate-adjusted bounds on the probability of
benefit $\mathrm{PB} = \frac{1}{2}(\xi + \tau)$ equal $\sum_l \mathrm{PB}_-(l) \Pr(L = l)$ and
$\sum_l \mathrm{PB}_+(l) \Pr(L = l)$. -/
theorem cov_probBenefit_bounds_eq_sum_stratum_bounds (τ_cov ρ_cov w : α → ℝ)
    (hw_sum : ∑ l : α, w l = 1) :
    let τ := ∑ l : α, τ_cov l * w l
    (covLowerBound τ_cov w + τ) / 2 = ∑ l : α, pbLower (τ_cov l) * w l ∧
      (covUpperBound ρ_cov w + τ) / 2 = ∑ l : α, pbUpper (τ_cov l) (ρ_cov l) * w l := by
  dsimp only
  unfold covLowerBound covUpperBound pbLower pbUpper
  constructor
  · calc
      ((∑ l : α, |τ_cov l| * w l) + ∑ l : α, τ_cov l * w l) / 2
          = (∑ l : α, (|τ_cov l| * w l + τ_cov l * w l)) / 2 := by rw [← sum_add_distrib]
      _ = ∑ l : α, ((|τ_cov l| + τ_cov l) / 2) * w l := by
        rw [sum_div]; refine sum_congr rfl fun l _ ↦ by ring
  · calc
      (1 - (∑ l : α, |ρ_cov l| * w l) + ∑ l : α, τ_cov l * w l) / 2
          = ((∑ l : α, w l) - (∑ l : α, |ρ_cov l| * w l) + ∑ l : α, τ_cov l * w l) / 2 := by
            rw [hw_sum]
      _ = (∑ l : α, (w l - |ρ_cov l| * w l + τ_cov l * w l)) / 2 := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
      _ = ∑ l : α, ((1 - |ρ_cov l| + τ_cov l) / 2) * w l := by
        rw [sum_div]; refine sum_congr rfl fun l _ ↦ by ring

/-- **Remark 2 (`\label{rem:points}`, `analysis.tex:197-211`)**: when $\Pr(L = l) = w(l) > 0$ and
$|\tau(l)| \le 1 - |\rho(l)|$ for all $l$, the covariate-adjusted interval $[L, U]$ in Equation (8)
reduces to a point ($L = U$) if and only if $|\tau(l)| = 1 - |\rho(l)|$ for every $l$, i.e., if and
only if for each $l$ at least one conditional interventional probability
$\Pr(Y = y \mid L = l, X \leftarrow x)$ is zero. -/
theorem covBounds_eq_iff_forall_stratum_degenerate (τ_cov ρ_cov w : α → ℝ)
    (hw_pos : ∀ l, 0 < w l) (hw_sum : ∑ l : α, w l = 1)
    (h_valid : ∀ l, |τ_cov l| + |ρ_cov l| ≤ 1) :
    (covLowerBound τ_cov w = covUpperBound ρ_cov w ↔
      ∀ l : α, |τ_cov l| = 1 - |ρ_cov l|) ∧
    (covLowerBound τ_cov w = covUpperBound ρ_cov w ↔
      ∀ l : α, ∃ x y : Bool, transitionMatrix (τ_cov l) (ρ_cov l) x y = 0) := by
  have h_Rewrite : covUpperBound ρ_cov w = ∑ l : α, (1 - |ρ_cov l|) * w l := by
    unfold covUpperBound
    simp_rw [sub_mul, one_mul, sum_sub_distrib, hw_sum]
  have h_le : ∀ l ∈ (univ : Finset α), |τ_cov l| * w l ≤ (1 - |ρ_cov l|) * w l := fun l _ ↦
    mul_le_mul_of_nonneg_right (by linarith [h_valid l]) (le_of_lt (hw_pos l))
  have h1 : covLowerBound τ_cov w = covUpperBound ρ_cov w ↔
      ∀ l : α, |τ_cov l| = 1 - |ρ_cov l| := by
    rw [covLowerBound, h_Rewrite, sum_eq_sum_iff_of_le h_le]
    refine ⟨fun h l ↦ mul_right_cancel₀ (ne_of_gt (hw_pos l)) (h l (mem_univ l)),
      fun h l _ ↦ by rw [h l]⟩
  refine ⟨h1, h1.trans ⟨fun h l ↦ ?_, fun h l ↦ ?_⟩⟩
  · exact ((frechetInterval_singleton_iff_degenerate (τ_cov l) (ρ_cov l) (h_valid l)).2).mp (h l)
  · exact ((frechetInterval_singleton_iff_degenerate (τ_cov l) (ρ_cov l) (h_valid l)).2).mpr (h l)

/-- Section 5.2.1 (`\label{sec:obs}`, `analysis.tex:213-228`, Equation (9) `\label{eq:pos}`):
positivity condition $\Pr(L = l, X = x) > 0$ for all $l$ and $x \in \{0, 1\}$, and sufficient
covariate unconfoundedness
$\Pr(Y = y \mid L = l, X = x) = \Pr(Y = y \mid L = l, X \leftarrow x)$. -/
def IsObservationalSufficientCovariate (μ_obs : Measure Ω) (X_obs Y : Ω → Bool) (L : Ω → α)
    (μ_int : Bool → Measure Ω) : Prop :=
  (∀ l x, 0 < μ_obs.real ({ω | L ω = l} ∩ {ω | X_obs ω = x})) ∧
    ∀ l x y,
      (μ_obs[|{ω | L ω = l} ∩ {ω | X_obs ω = x}]).real {ω | Y ω = y} =
        condInterventionalProb μ_int Y L l x y

omit [Fintype α] in
/-- Section 5.2.1 (`\label{sec:obs}`, `analysis.tex:215-228`): when $L$ is a sufficient covariate
satisfying the positivity condition `\eqref{pos}`, the stratum parameters $\tau(l)$ and $\rho(l)$
are identified directly from the observational conditional probabilities
$\Pr(Y = y \mid L = l, X = x)$. -/
theorem observational_identifies_stratum_tau_and_rho (μ_obs : Measure Ω) (X_obs Y : Ω → Bool)
    (L : Ω → α) (μ_int : Bool → Measure Ω)
    (hsuff : IsObservationalSufficientCovariate μ_obs X_obs Y L μ_int) (l : α) :
    cate μ_int Y L l =
      (μ_obs[|{ω | L ω = l} ∩ {ω | X_obs ω = true}]).real {ω | Y ω = true} -
        (μ_obs[|{ω | L ω = l} ∩ {ω | X_obs ω = false}]).real {ω | Y ω = true} ∧
    condInterventionalProb μ_int Y L l true true -
        condInterventionalProb μ_int Y L l false false =
      (μ_obs[|{ω | L ω = l} ∩ {ω | X_obs ω = true}]).real {ω | Y ω = true} -
        (μ_obs[|{ω | L ω = l} ∩ {ω | X_obs ω = false}]).real {ω | Y ω = false} := by
  rw [cate_def, condRecoveryProb_def, condRecoveryProb_def,
    ← condInterventionalProb_def, ← condInterventionalProb_def,
    hsuff.2 l true true, hsuff.2 l false true, hsuff.2 l false false]
  exact ⟨rfl, rfl⟩

/-- Measure-theoretic covariate law of total probability and Equation (8) (`\label{eq:impb}`,
`analysis.tex:178-195`): for any probability measure `μ`, measurable binary potential outcomes
`Y_pot : Bool → Ω → Bool`, and discrete covariate `L : Ω → α`, the unconditional slack variable
$\xi = \mathrm{slackXi}(\mu, Y_{\mathrm{pot}})$ decomposes as
$\sum_l \xi(l) \Pr(L = l)$ and is bounded between `covLowerBound` and `covUpperBound`. -/
theorem measure_covariate_slackXi_and_probBenefit_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y_pot : Bool → Ω → Bool) (L : Ω → α)
    (hL : ∀ l, MeasurableSet {ω | L ω = l})
    (hL_ne : ∀ l, μ {ω | L ω = l} ≠ 0)
    (hY₁ : MeasurableSet {ω | Y_pot true ω = true})
    (hY₀ : MeasurableSet {ω | Y_pot false ω = true}) :
    let w : α → ℝ := fun l ↦ μ.real {ω | L ω = l}
    let ν : α → Measure Ω := fun l ↦ μ[|{ω | L ω = l}]
    let τ_cov : α → ℝ := fun l ↦
      (ν l).real {ω | Y_pot true ω = true} - (ν l).real {ω | Y_pot false ω = true}
    let ρ_cov : α → ℝ := fun l ↦
      (ν l).real {ω | Y_pot true ω = true} - (ν l).real {ω | Y_pot false ω = false}
    let ξ_cov : α → ℝ := fun l ↦ slackXi (ν l) Y_pot
    probBenefit μ Y_pot = ∑ l : α, probBenefit (ν l) Y_pot * w l ∧
      probHarm μ Y_pot = ∑ l : α, probHarm (ν l) Y_pot * w l ∧
      slackXi μ Y_pot = ∑ l : α, ξ_cov l * w l ∧
      covLowerBound τ_cov w ≤ slackXi μ Y_pot ∧
      slackXi μ Y_pot ≤ covUpperBound ρ_cov w := by
  dsimp only
  have hY₁_false : MeasurableSet {ω | Y_pot true ω = false} := by
    convert hY₁.compl using 1; ext ω; cases Y_pot true ω <;> simp
  have hY₀_false : MeasurableSet {ω | Y_pot false ω = false} := by
    convert hY₀.compl using 1; ext ω; cases Y_pot false ω <;> simp
  have h_event : ∀ (E : Set Ω), MeasurableSet E →
      μ.real E = ∑ l : α, (μ[|{ω | L ω = l}]).real E * μ.real {ω | L ω = l} := by
    intro E hE
    have hmul : ∀ l : α,
        (μ[|{ω | L ω = l}]).real E * μ.real {ω | L ω = l} =
          μ.real ({ω | L ω = l} ∩ E) := by
      intro l
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul,
        cond_mul_eq_inter (hL l)]
    simp_rw [hmul]
    have hdisj :
        ((univ : Finset α) : Set α).PairwiseDisjoint (fun l ↦ {ω | L ω = l} ∩ E) := by
      intro l₁ _ l₂ _ hne
      exact Disjoint.mono inf_le_left inf_le_left
        (Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂))
    have hunion : (⋃ l ∈ (univ : Finset α), ({ω | L ω = l} ∩ E)) = E := by
      ext ω; simp
    rw [← measureReal_biUnion_finset hdisj (fun l _ ↦ (hL l).inter hE), hunion]
  have hpb : probBenefit μ Y_pot =
      ∑ l : α, probBenefit (μ[|{ω | L ω = l}]) Y_pot * μ.real {ω | L ω = l} :=
    h_event _ (hY₁.inter hY₀_false)
  have hph : probHarm μ Y_pot =
      ∑ l : α, probHarm (μ[|{ω | L ω = l}]) Y_pot * μ.real {ω | L ω = l} :=
    h_event _ (hY₁_false.inter hY₀)
  have hxi : slackXi μ Y_pot =
      ∑ l : α, slackXi (μ[|{ω | L ω = l}]) Y_pot * μ.real {ω | L ω = l} := by
    rw [slackXi_def, hpb, hph, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ by rw [slackXi_def]; ring
  have hw_sum : ∑ l : α, μ.real {ω | L ω = l} = 1 := by
    have hdisj : ((univ : Finset α) : Set α).PairwiseDisjoint (fun l ↦ {ω | L ω = l}) := by
      intro l₁ _ l₂ _ hne
      exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hunion : (⋃ l ∈ (univ : Finset α), {ω | L ω = l}) = Set.univ := by
      ext ω; simp
    rw [← measureReal_biUnion_finset hdisj (fun l _ ↦ hL l), hunion, probReal_univ]
  have h_stratum : ∀ l : α,
      |((μ[|{ω | L ω = l}]).real {ω | Y_pot true ω = true} -
          (μ[|{ω | L ω = l}]).real {ω | Y_pot false ω = true})| ≤
        slackXi (μ[|{ω | L ω = l}]) Y_pot ∧
      slackXi (μ[|{ω | L ω = l}]) Y_pot ≤
        1 - |((μ[|{ω | L ω = l}]).real {ω | Y_pot true ω = true} -
          (μ[|{ω | L ω = l}]).real {ω | Y_pot false ω = false})| := by
    intro l
    have : IsProbabilityMeasure (μ[|{ω | L ω = l}]) := cond_isProbabilityMeasure (hL_ne l)
    exact slackXi_bounds (μ[|{ω | L ω = l}]) Y_pot hY₁ hY₀
  have h_cov := covLowerBound_le_sum_xi_and_le_covUpperBound
    (fun l ↦ (μ[|{ω | L ω = l}]).real {ω | Y_pot true ω = true} -
      (μ[|{ω | L ω = l}]).real {ω | Y_pot false ω = true})
    (fun l ↦ (μ[|{ω | L ω = l}]).real {ω | Y_pot true ω = true} -
      (μ[|{ω | L ω = l}]).real {ω | Y_pot false ω = false})
    (fun l ↦ slackXi (μ[|{ω | L ω = l}]) Y_pot)
    (fun l ↦ μ.real {ω | L ω = l})
    (fun _ ↦ measureReal_nonneg) hw_sum h_stratum
  rw [← hxi] at h_cov
  exact ⟨hpb, hph, hxi, h_cov.1, h_cov.2⟩

end CovariateBounds

end
end Papers.arxiv_2301_11976
