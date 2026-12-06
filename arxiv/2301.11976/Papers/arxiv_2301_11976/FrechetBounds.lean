module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Philip Dawid, Stephen Senn,
   "Personalised Decision-Making without Counterfactuals", arXiv:2301.11976 (v2),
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

This module formalizes Sections 4.1 and 4.2 of A. Philip Dawid and Stephen Senn,
*Personalised Decision-Making without Counterfactuals* (`arXiv:2301.11976v2`):

- **Section 4.1**: Parametrization of the $2 \times 2$ interventional
  transition matrix $P(\tau, \rho)$ in terms of the average treatment effect
  $\tau$ and outcome prevalence contrast $\rho$, nonnegativity
  characterization $|\tau| + |\rho| \le 1$, degeneracy characterization
  $|\tau| + |\rho| = 1$, Table 1 joint potential-outcome representation with
  slack variable $\xi = \mathrm{PB} + \mathrm{PH}$, Fréchet feasibility bounds
  $|\tau| \le \xi \le 1 - |\rho|$, sharpness/achievability on
  `Measure (Bool × Bool)`, and Remark 1.
- **Section 4.1.1**: Bounds $\mathrm{PB}_- = \frac{1}{2}(|\tau| + \tau)
  = \max\{\tau, 0\}$ and $\mathrm{PB}_+ = \frac{1}{2}(1 - |\rho| + \tau)
  = \min\{\Pr(Y = 1 \mid X \leftarrow 1), \Pr(Y = 0 \mid X \leftarrow 0)\}$ on the probability of
  benefit $\mathrm{PB}$ and probability of harm $\mathrm{PH} = \mathrm{PB} - \tau$, and evaluation
  on Example 1 (`0.28 ≤ PB ≤ 0.49`, `0 ≤ PH ≤ 0.21`).
- **Section 4.1.2 (Biased data)**: Unknown-$\rho$ bounds
  $\max\{\tau, 0\} \le \mathrm{PB} \le \frac{1}{2}(1 + \tau)$ and
  $\max\{-\tau, 0\} \le \mathrm{PH} \le \frac{1}{2}(1 - \tau)$ (tighter than
  $\min\{1, 1 + \tau\}$ when $|\tau| < 1$), and evaluation on Example 1
  (`0.28 ≤ PB ≤ 0.64`, `0 ≤ PH ≤ 0.36`).
- **Section 4.2**: Covariate-stratified bounds for a discrete (countable) covariate $L$,
  $|\tau(l)| \le \xi(l) \le 1 - |\rho(l)|$, tightened marginal interval
  $L = \sum_l |\tau(l)|\Pr(L = l) \le \xi \le 1 - \sum_l |\rho(l)|\Pr(L = l) = U$, repaired
  marginal identity $\rho = \sum_l \rho(l)\Pr(L = l)$ (with a counterexample to the printed
  $\rho = 1 - \sum_l \rho(l)\Pr(L = l)$ in `analysis2.tex:223`),
  strict containment under stratum sign heterogeneity, Remark 2 on point
  identification, and Section 4.2.1 on observational data
  with a sufficient covariate.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Papers.arxiv_2301_11976

public section

/-! ### 1. Simplest case: transition matrix $P(\tau, \rho)$ and Table 1 (Section 4.1) -/

section SimplestCase

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Equation (7) (`analysis2.tex:51-53`):
$\tau := \Pr(Y = 1 \mid X \leftarrow 1) - \Pr(Y = 1 \mid X \leftarrow 0)$, the average treatment
effect (ATE) of $X$ on $Y$. -/
@[nolint defsWithUnderscore]
noncomputable def tauParam (μ_int : Bool → Measure Ω) (Y : Ω → Bool) : ℝ :=
  interventionalProb μ_int Y true true - interventionalProb μ_int Y false true

theorem tauParam_def (μ_int : Bool → Measure Ω) (Y : Ω → Bool) :
    tauParam μ_int Y =
      interventionalProb μ_int Y true true - interventionalProb μ_int Y false true := by rfl

theorem tauParam_eq_ate (μ_int : Bool → Measure Ω) (Y : Ω → Bool) :
    tauParam μ_int Y = ate μ_int Y := by
  rw [tauParam_def, ate_def]

/-- Equation (8) (`analysis2.tex:54-56`):
$\rho := \Pr(Y = 1 \mid X \leftarrow 1) - \Pr(Y = 0 \mid X \leftarrow 0)$. -/
@[nolint defsWithUnderscore]
noncomputable def rhoParam (μ_int : Bool → Measure Ω) (Y : Ω → Bool) : ℝ :=
  interventionalProb μ_int Y true true - interventionalProb μ_int Y false false

theorem rhoParam_def (μ_int : Bool → Measure Ω) (Y : Ω → Bool) :
    rhoParam μ_int Y =
      interventionalProb μ_int Y true true - interventionalProb μ_int Y false false := by rfl

/-- Complement probability identity $\Pr(Y = 0 \mid X \leftarrow x)
  = 1 - \Pr(Y = 1 \mid X \leftarrow x)$ under a probability measure `μ_int x`. -/
theorem interventionalProb_false_eq_one_sub (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (x : Bool)
    [IsProbabilityMeasure (μ_int x)] (hY : MeasurableSet {ω | Y ω = true}) :
    interventionalProb μ_int Y x false = 1 - interventionalProb μ_int Y x true := by
  simp only [interventionalProb_def]
  have hcompl : {ω | Y ω = false} = {ω | Y ω = true}ᶜ := by
    ext ω; cases Y ω <;> simp
  rw [hcompl, measureReal_compl hY, probReal_univ]

/-- Section 4.1 (`analysis2.tex:55`): equivalent representation
$\rho = \Pr(Y = 1 \mid X \leftarrow 1) + \Pr(Y = 1 \mid X \leftarrow 0) - 1$. -/
theorem rhoParam_eq_add_sub_one (μ_int : Bool → Measure Ω) (Y : Ω → Bool)
    [IsProbabilityMeasure (μ_int false)] (hY : MeasurableSet {ω | Y ω = true}) :
    rhoParam μ_int Y =
      interventionalProb μ_int Y true true + interventionalProb μ_int Y false true - 1 := by
  rw [rhoParam_def, interventionalProb_false_eq_one_sub μ_int Y false hY]
  ring

/-- Equation (9) (`analysis2.tex:63-79`): the $2 \times 2$ transition matrix
$P = P(\tau, \rho)$ from $X \in \{1, 0\}$ (`true`, `false`) to $Y \in \{1, 0\}$ (`true`, `false`):
$$P(\tau, \rho) = \begin{pmatrix}
  \frac{1}{2}(1 + \tau + \rho) & \frac{1}{2}(1 - \tau - \rho) \\
  \frac{1}{2}(1 - \tau + \rho) & \frac{1}{2}(1 + \tau - \rho)
\end{pmatrix}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def transitionMatrix (τ ρ : ℝ) : Matrix Bool Bool ℝ
  | true, true => (1 + τ + ρ) / 2
  | true, false => (1 - τ - ρ) / 2
  | false, true => (1 - τ + ρ) / 2
  | false, false => (1 + τ - ρ) / 2

@[simp]
theorem transitionMatrix_true_true (τ ρ : ℝ) :
    transitionMatrix τ ρ true true = (1 + τ + ρ) / 2 := by rfl

@[simp]
theorem transitionMatrix_true_false (τ ρ : ℝ) :
    transitionMatrix τ ρ true false = (1 - τ - ρ) / 2 := by rfl

@[simp]
theorem transitionMatrix_false_true (τ ρ : ℝ) :
    transitionMatrix τ ρ false true = (1 - τ + ρ) / 2 := by rfl

@[simp]
theorem transitionMatrix_false_false (τ ρ : ℝ) :
    transitionMatrix τ ρ false false = (1 + τ - ρ) / 2 := by rfl

/-- Each row of `transitionMatrix τ ρ` sums to $1$. -/
theorem transitionMatrix_row_sum (τ ρ : ℝ) (x : Bool) :
    transitionMatrix τ ρ x true + transitionMatrix τ ρ x false = 1 := by
  cases x <;> simp [transitionMatrix] <;> ring

/-- Section 4.1: the transition matrix $P(\tau, \rho)$ evaluated at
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

/-- **Equation (10) (`analysis2.tex:83-86`)**: all four transition
probabilities in $P(\tau, \rho)$ are non-negative if and only if $|\tau| + |\rho| \le 1$. -/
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

/-- Section 4.1 (`analysis2.tex:87-88`): under the validity condition $|\tau| + |\rho| \le 1$,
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

/-- **Table 1 (`analysis2.tex:94-107`)**: joint probability distribution of
$\mathbf{Y} = (Y(1), Y(0))$ parametrized by $(\tau, \rho)$ and the slack variable $\xi$:
- $(Y(1) = 1, Y(0) = 1) \mapsto \frac{1}{2}(1 + \rho - \xi)$
- $(Y(1) = 1, Y(0) = 0) \mapsto \frac{1}{2}(\xi + \tau)$
- $(Y(1) = 0, Y(0) = 1) \mapsto \frac{1}{2}(\xi - \tau)$
- $(Y(1) = 0, Y(0) = 0) \mapsto \frac{1}{2}(1 - \rho - \xi)$. -/
@[nolint defsWithUnderscore]
noncomputable def jointOutcomeTable (τ ρ ξ : ℝ) : Matrix Bool Bool ℝ
  | true, true => (1 + ρ - ξ) / 2
  | true, false => (ξ + τ) / 2
  | false, true => (ξ - τ) / 2
  | false, false => (1 - ρ - ξ) / 2

@[simp]
theorem jointOutcomeTable_true_true (τ ρ ξ : ℝ) :
    jointOutcomeTable τ ρ ξ true true = (1 + ρ - ξ) / 2 := by rfl

@[simp]
theorem jointOutcomeTable_true_false (τ ρ ξ : ℝ) :
    jointOutcomeTable τ ρ ξ true false = (ξ + τ) / 2 := by rfl

@[simp]
theorem jointOutcomeTable_false_true (τ ρ ξ : ℝ) :
    jointOutcomeTable τ ρ ξ false true = (ξ - τ) / 2 := by rfl

@[simp]
theorem jointOutcomeTable_false_false (τ ρ ξ : ℝ) :
    jointOutcomeTable τ ρ ξ false false = (1 - ρ - ξ) / 2 := by rfl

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
in Table 1 (`analysis2.tex:108-115`). -/
@[nolint defsWithUnderscore]
noncomputable def slackXi (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) : ℝ :=
  probBenefit μ Y_pot + probHarm μ Y_pot

theorem slackXi_def (μ : Measure Ω) (Y_pot : Bool → Ω → Bool) :
    slackXi μ Y_pot = probBenefit μ Y_pot + probHarm μ Y_pot := by rfl

/-- **Table 1 representation theorem (`analysis2.tex:94-119`)**: for any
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

/-- **Equation (11) (`analysis2.tex:116-119`)**: all four internal
entries of Table 1 (`jointOutcomeTable τ ρ ξ`) are non-negative if and only if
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

/-- **Remark 1 (`analysis2.tex:124-136`)**: under the marginal validity
condition $|\tau| + |\rho| \le 1$, the interval $[|\tau|, 1 - |\rho|]$ shrinks to a point
($|\tau| = 1 - |\rho|$) if and only if $|\tau| + |\rho| = 1$, i.e. if and only if $P(\tau, \rho)$ is
degenerate ($\Pr(Y = y \mid X \leftarrow x) = 0$ for some $x, y \in \{0, 1\}$). -/
theorem frechetInterval_singleton_iff_degenerate (τ ρ : ℝ) (h : |τ| + |ρ| ≤ 1) :
    (|τ| = 1 - |ρ| ↔ |τ| + |ρ| = 1) ∧
      (|τ| = 1 - |ρ| ↔ ∃ x y : Bool, transitionMatrix τ ρ x y = 0) := by
  have heq : |τ| = 1 - |ρ| ↔ |τ| + |ρ| = 1 := ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  exact ⟨heq, heq.trans (abs_tau_add_abs_rho_eq_one_iff_exists_transitionMatrix_eq_zero τ ρ h)⟩

/-- Remark 1 (`analysis2.tex:132-136`): when $\Pr(Y(x) = y) = 0$, both
joint events $(Y(x) = y, Y(\bar{x}) = 0)$ and $(Y(x) = y, Y(\bar{x}) = 1)$ have probability $0$. -/
theorem joint_prob_eq_zero_of_marginal_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y_pot : Bool → Ω → Bool) (x y y_other : Bool)
    (hzero : μ.real {ω | Y_pot x ω = y} = 0) :
    μ.real {ω | Y_pot x ω = y ∧ Y_pot (!x) ω = y_other} = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  rw [← hzero]
  exact measureReal_mono fun ω hω ↦ hω.1

end SimplestCase

/-! ### 2. Bounds on probability of benefit and probability of harm (Sections 4.1.1 and 4.1.2) -/

section BenefitAndHarmBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lower bound $\mathrm{PB}_-(\tau) := \frac{1}{2}(|\tau| + \tau)$ on the probability of benefit
(Section 4.1.1, Eq. (12), `analysis2.tex:143-146`). -/
@[nolint defsWithUnderscore]
noncomputable def pbLower (τ : ℝ) : ℝ := (|τ| + τ) / 2

theorem pbLower_def (τ : ℝ) : pbLower τ = (|τ| + τ) / 2 := by rfl

/-- Upper bound $\mathrm{PB}_+(\tau, \rho) := \frac{1}{2}(1 - |\rho| + \tau)$ on the probability of
benefit (Section 4.1.1, Eq. (13), `analysis2.tex:148-152`). -/
@[nolint defsWithUnderscore]
noncomputable def pbUpper (τ ρ : ℝ) : ℝ := (1 - |ρ| + τ) / 2

theorem pbUpper_def (τ ρ : ℝ) : pbUpper τ ρ = (1 - |ρ| + τ) / 2 := by rfl

/-- Lower bound $\mathrm{PH}_-(\tau) := \frac{1}{2}(|\tau| - \tau)$ on the probability of harm
(Section 4.1.1, `analysis2.tex:153-155`). -/
@[nolint defsWithUnderscore]
noncomputable def phLower (τ : ℝ) : ℝ := (|τ| - τ) / 2

theorem phLower_def (τ : ℝ) : phLower τ = (|τ| - τ) / 2 := by rfl

/-- Upper bound $\mathrm{PH}_+(\tau, \rho) := \frac{1}{2}(1 - |\rho| - \tau)$ on the probability of
harm (Section 4.1.1, `analysis2.tex:153-155`). -/
@[nolint defsWithUnderscore]
noncomputable def phUpper (τ ρ : ℝ) : ℝ := (1 - |ρ| - τ) / 2

theorem phUpper_def (τ ρ : ℝ) : phUpper τ ρ = (1 - |ρ| - τ) / 2 := by rfl

/-- Section 4.1.1 (`analysis2.tex:145`):
$\mathrm{PB}_-(\tau) = \frac{1}{2}(|\tau| + \tau) = \max\{\tau, 0\}$. -/
theorem pbLower_eq_max (τ : ℝ) : pbLower τ = max τ 0 := by
  unfold pbLower
  rcases le_total 0 τ with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_nonpos h, max_eq_right h]; ring

/-- Section 4.1.1 (`analysis2.tex:150-151`):
$\mathrm{PB}_+(\tau, \rho) = \frac{1}{2}(1 - |\rho| + \tau)
  = \min\{\Pr(Y = 1 \mid X \leftarrow 1), \Pr(Y = 0 \mid X \leftarrow 0)\}$. -/
theorem pbUpper_eq_min (τ ρ : ℝ) :
    pbUpper τ ρ = min (transitionMatrix τ ρ true true) (transitionMatrix τ ρ false false) := by
  unfold pbUpper
  simp only [transitionMatrix]
  rcases le_total 0 ρ with h | h
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, min_eq_left (by linarith)]; ring

/-- Section 4.1.1 (`analysis2.tex:155`): $\mathrm{PH}_-(\tau) = \mathrm{PB}_-(\tau) - \tau
  = \max\{-\tau, 0\}$. -/
theorem phLower_eq_pbLower_sub_and_max (τ : ℝ) :
    phLower τ = pbLower τ - τ ∧ phLower τ = max (-τ) 0 := by
  unfold phLower pbLower
  refine ⟨by ring, ?_⟩
  rcases le_total 0 τ with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring

/-- Section 4.1.1 (`analysis2.tex:155`):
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

/-- Section 4.1.1 (`analysis2.tex:140-156`): for any probability measure `μ` and measurable binary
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

/-- **Example 1 benefit and harm bounds (`analysis2.tex:157-159`)**: for Example 1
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

/-- **Section 4.1.2 (Biased data, `analysis2.tex:161-172`)**: when $\tau$ is known and
$0 \le |\rho| \le 1 - |\tau|$ (with $\rho$ otherwise unknown),
$\mathrm{PB}_-(\tau) = \max\{\tau, 0\}$, $\mathrm{PB}_+(\tau, \rho) \le \frac{1}{2}(1 + \tau)$,
$\mathrm{PH}_-(\tau) = \max\{-\tau, 0\}$, $\mathrm{PH}_+(\tau, \rho) \le \frac{1}{2}(1 - \tau)$,
and the unknown-$\rho$ upper bound $\frac{1}{2}(1 + \tau)$ is always at most (and strictly
tighter when $|\tau| < 1$ than) $\min\{1, 1 + \tau\}$. -/
theorem biased_data_unknown_rho_bounds (τ ρ : ℝ) (h : |τ| + |ρ| ≤ 1) :
    pbLower τ = max τ 0 ∧
      pbUpper τ ρ ≤ (1 + τ) / 2 ∧
      phLower τ = max (-τ) 0 ∧
      phUpper τ ρ ≤ (1 - τ) / 2 ∧
      (1 + τ) / 2 ≤ min 1 (1 + τ) ∧
      (|τ| < 1 → (1 + τ) / 2 < min 1 (1 + τ)) := by
  have hτ_le : |τ| ≤ 1 := by linarith [abs_nonneg ρ]
  have hτ_bounds := abs_le.mp hτ_le
  refine ⟨pbLower_eq_max τ, ?_, (phLower_eq_pbLower_sub_and_max τ).2, ?_, ?_, ?_⟩
  · unfold pbUpper; linarith [abs_nonneg ρ]
  · unfold phUpper; linarith [abs_nonneg ρ]
  · exact le_min (by linarith) (by linarith)
  · intro hlt
    have hlt_bounds := abs_lt.mp hlt
    exact lt_min (by linarith) (by linarith)

/-- Sharpness of the Section 4.1.2 unknown-$\rho$ bounds: for any $|\tau| \le 1$, $\rho = 0$
satisfies $|\tau| + |\rho| \le 1$ and attains $\mathrm{PB}_+(\tau, 0) = \frac{1}{2}(1 + \tau)$ and
$\mathrm{PH}_+(\tau, 0) = \frac{1}{2}(1 - \tau)$. -/
theorem biased_data_unknown_rho_sharpness (τ : ℝ) (hτ : |τ| ≤ 1) :
    |τ| + |(0 : ℝ)| ≤ 1 ∧
      pbUpper τ 0 = (1 + τ) / 2 ∧
      phUpper τ 0 = (1 - τ) / 2 := by
  refine ⟨by simpa using hτ, ?_, ?_⟩
  · simp [pbUpper]
  · simp [phUpper]

/-- Measure-theoretic Section 4.1.2 bounds (`analysis2.tex:168-171`): for any probability measure
`μ` and measurable potential outcomes `Y_pot` with $\tau = \Pr(Y(1) = 1) - \Pr(Y(0) = 1)$,
$$\max\{\tau, 0\} \le \mathrm{PB} \le \frac{1}{2}(1 + \tau), \qquad
  \max\{-\tau, 0\} \le \mathrm{PH} \le \frac{1}{2}(1 - \tau).$$ -/
theorem biased_data_probBenefit_and_probHarm_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y_pot : Bool → Ω → Bool)
    (hY₁ : MeasurableSet {ω | Y_pot true ω = true})
    (hY₀ : MeasurableSet {ω | Y_pot false ω = true}) :
    let τ := μ.real {ω | Y_pot true ω = true} - μ.real {ω | Y_pot false ω = true}
    max τ 0 ≤ probBenefit μ Y_pot ∧
      probBenefit μ Y_pot ≤ (1 + τ) / 2 ∧
      max (-τ) 0 ≤ probHarm μ Y_pot ∧
      probHarm μ Y_pot ≤ (1 - τ) / 2 := by
  dsimp only
  have h := probBenefit_and_probHarm_bounds μ Y_pot hY₁ hY₀
  dsimp only at h
  rcases h with ⟨_, _, _, ⟨hpb_lo, hpb_hi⟩, ⟨hph_lo, hph_hi⟩⟩
  rw [pbLower_eq_max] at hpb_lo
  rw [(phLower_eq_pbLower_sub_and_max _).2] at hph_lo
  refine ⟨hpb_lo, hpb_hi.trans ?_, hph_lo, hph_hi.trans ?_⟩
  · unfold pbUpper; linarith [abs_nonneg (μ.real {ω | Y_pot true ω = true} -
      μ.real {ω | Y_pot false ω = false})]
  · unfold phUpper; linarith [abs_nonneg (μ.real {ω | Y_pot true ω = true} -
      μ.real {ω | Y_pot false ω = false})]

/-- **Example 1 under biased data (`analysis2.tex:172-174`)**: when $\tau = 0.28$ and $\rho$ is
unknown, $\mathrm{PB} \in [0.28, 0.64]$ and $\mathrm{PH} \in [0, 0.36]$ (strictly tighter than the
upper bound $\min\{1, 1 + \tau\} = 1$). -/
theorem example1_biased_data_bounds :
    let p₁ : ℝ := 49 / 100
    let p₀ : ℝ := 21 / 100
    let τ := p₁ - p₀
    max τ 0 = 28 / 100 ∧
      (1 + τ) / 2 = 64 / 100 ∧
      max (-τ) 0 = 0 ∧
      (1 - τ) / 2 = 36 / 100 ∧
      (1 + τ) / 2 < min 1 (1 + τ) := by
  dsimp only
  norm_num

end BenefitAndHarmBounds

/-! ### 3. Covariate information and tightened Fréchet bounds (Section 4.2) -/

section CovariateBounds

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- Lower bound $L := \sum_l |\tau(l)| \Pr(L = l)$ on $\xi$ in Equation (15)
(`analysis2.tex:217-220`). -/
@[nolint defsWithUnderscore]
noncomputable def covLowerBound (τ_cov w : α → ℝ) : ℝ :=
  ∑' l : α, |τ_cov l| * w l

theorem covLowerBound_def (τ_cov w : α → ℝ) :
    covLowerBound τ_cov w = ∑' l : α, |τ_cov l| * w l := by rfl

/-- Upper bound $U := 1 - \sum_l |\rho(l)| \Pr(L = l)$ on $\xi$ in Equation (15)
(`analysis2.tex:217-220`). -/
@[nolint defsWithUnderscore]
noncomputable def covUpperBound (ρ_cov w : α → ℝ) : ℝ :=
  1 - ∑' l : α, |ρ_cov l| * w l

theorem covUpperBound_def (ρ_cov w : α → ℝ) :
    covUpperBound ρ_cov w = 1 - ∑' l : α, |ρ_cov l| * w l := by rfl

/-- **Equation (15) (`analysis2.tex:214-220`)**: when each stratum $l$ satisfies
Equation (14) ($|\tau(l)| \le \xi(l) \le 1 - |\rho(l)|$) and the covariate
weights satisfy $w(l) \ge 0$ and $\sum_l w(l) = 1$, the marginal slack variable
$\xi = \sum_l \xi(l) w(l)$ satisfies
$$L := \sum_l |\tau(l)| w(l) \le \xi \le 1 - \sum_l |\rho(l)| w(l) =: U.$$ -/
theorem covLowerBound_le_sum_xi_and_le_covUpperBound (τ_cov ρ_cov ξ_cov w : α → ℝ)
    (hw_nonneg : ∀ l, 0 ≤ w l) (hw_summable : Summable w) (hw_sum : ∑' l : α, w l = 1)
    (h_stratum : ∀ l, |τ_cov l| ≤ ξ_cov l ∧ ξ_cov l ≤ 1 - |ρ_cov l|) :
    covLowerBound τ_cov w ≤ ∑' l : α, ξ_cov l * w l ∧
      (∑' l : α, ξ_cov l * w l) ≤ covUpperBound ρ_cov w := by
  have hsum_τ : Summable (fun l ↦ |τ_cov l| * w l) :=
    Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (abs_nonneg _) (hw_nonneg l))
      (fun l ↦ mul_le_of_le_one_left (hw_nonneg l) (by
        have h1 := (h_stratum l).1
        have h2 := (h_stratum l).2
        linarith [abs_nonneg (ρ_cov l)]))
      hw_summable
  have hsum_ξ : Summable (fun l ↦ ξ_cov l * w l) :=
    Summable.of_nonneg_of_le
      (fun l ↦ mul_nonneg ((abs_nonneg _).trans (h_stratum l).1) (hw_nonneg l))
      (fun l ↦ mul_le_of_le_one_left (hw_nonneg l) (by
        linarith [(h_stratum l).2, abs_nonneg (ρ_cov l)]))
      hw_summable
  have hsum_ρ : Summable (fun l ↦ |ρ_cov l| * w l) :=
    Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (abs_nonneg _) (hw_nonneg l))
      (fun l ↦ mul_le_of_le_one_left (hw_nonneg l) (by
        linarith [(h_stratum l).1, (h_stratum l).2, abs_nonneg (τ_cov l)]))
      hw_summable
  have hsum_one_sub : Summable (fun l ↦ (1 - |ρ_cov l|) * w l) := by
    simp_rw [sub_mul, one_mul]
    exact hw_summable.sub hsum_ρ
  unfold covLowerBound covUpperBound
  refine ⟨hsum_τ.tsum_le_tsum (fun l ↦ mul_le_mul_of_nonneg_right (h_stratum l).1 (hw_nonneg l))
    hsum_ξ, ?_⟩
  calc
    ∑' l : α, ξ_cov l * w l ≤ ∑' l : α, (1 - |ρ_cov l|) * w l :=
      hsum_ξ.tsum_le_tsum (fun l ↦ mul_le_mul_of_nonneg_right (h_stratum l).2 (hw_nonneg l))
        hsum_one_sub
    _ = (∑' l : α, w l) - ∑' l : α, |ρ_cov l| * w l := by
      simp_rw [sub_mul, one_mul]
      exact hw_summable.tsum_sub hsum_ρ
    _ = 1 - ∑' l : α, |ρ_cov l| * w l := by rw [hw_sum]

private theorem summable_condInterventionalProb_mul_marginal' [Countable α]
    (μ_int : Bool → Measure Ω) (Y : Ω → Bool) (L : Ω → α) (x y : Bool)
    [IsFiniteMeasure (μ_int x)]
    (hL : ∀ l, MeasurableSet {ω | L ω = l}) (hY : MeasurableSet {ω | Y ω = y}) :
    Summable (fun l : α ↦
      condInterventionalProb μ_int Y L l x y * (μ_int x).real {ω | L ω = l}) := by
  have hmul : ∀ l : α,
      condInterventionalProb μ_int Y L l x y * (μ_int x).real {ω | L ω = l} =
        (μ_int x).real ({ω | L ω = l} ∩ {ω | Y ω = y}) := by
    intro l
    rw [condInterventionalProb_def, Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_mul, cond_mul_eq_inter (hL l)]
  simp_rw [hmul]
  have hdisj : Pairwise fun l₁ l₂ : α ↦
      Disjoint ({ω | L ω = l₁} ∩ {ω | Y ω = y}) ({ω | L ω = l₂} ∩ {ω | Y ω = y}) := by
    intro l₁ l₂ hne
    exact Disjoint.mono inf_le_left inf_le_left
      (Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂))
  have hsum_ne_top : (∑' l : α, (μ_int x) ({ω | L ω = l} ∩ {ω | Y ω = y})) ≠ ⊤ := by
    rw [← measure_iUnion hdisj fun l ↦ (hL l).inter hY]
    exact measure_ne_top _ _
  exact ENNReal.summable_toReal hsum_ne_top

/-- Law of total probability for $\rho$: when $L$ is a discrete (countable) covariate unaffected by
intervention so that $\Pr(L = l \mid X \leftarrow 1) = \Pr(L = l \mid X \leftarrow 0) = w(l)$,
the unconditional parameter $\rho$ equals $\sum_l \rho(l) w(l)$, where
$\rho(l) = \Pr(Y = 1 \mid L = l, X \leftarrow 1) - \Pr(Y = 0 \mid L = l, X \leftarrow 0)$
(repaired form of `analysis2.tex:223`; see `README.md#formalization-notes`). -/
theorem sum_condRho_mul_marginal_eq_rhoParam [Countable α] (μ_int : Bool → Measure Ω)
    (Y : Ω → Bool) (L : Ω → α) (w : α → ℝ)
    [IsFiniteMeasure (μ_int true)] [IsFiniteMeasure (μ_int false)]
    (hL : ∀ l, MeasurableSet {ω | L ω = l})
    (hY₁ : MeasurableSet {ω | Y ω = true}) (hY₀ : MeasurableSet {ω | Y ω = false})
    (hw₁ : ∀ l, (μ_int true).real {ω | L ω = l} = w l)
    (hw₀ : ∀ l, (μ_int false).real {ω | L ω = l} = w l) :
    ∑' l : α, (condInterventionalProb μ_int Y L l true true -
      condInterventionalProb μ_int Y L l false false) * w l = rhoParam μ_int Y := by
  have hs1 : Summable (fun l : α ↦ condInterventionalProb μ_int Y L l true true * w l) := by
    simp_rw [← hw₁]
    exact summable_condInterventionalProb_mul_marginal' μ_int Y L true true hL hY₁
  have hs0 : Summable (fun l : α ↦ condInterventionalProb μ_int Y L l false false * w l) := by
    simp_rw [← hw₀]
    exact summable_condInterventionalProb_mul_marginal' μ_int Y L false false hL hY₀
  simp_rw [sub_mul]
  rw [hs1.tsum_sub hs0]
  have h1 : ∑' l : α, condInterventionalProb μ_int Y L l true true * w l =
      interventionalProb μ_int Y true true := by
    simp_rw [← hw₁]
    exact sum_condInterventionalProb_mul_marginal μ_int Y L true true hL hY₁
  have h0 : ∑' l : α, condInterventionalProb μ_int Y L l false false * w l =
      interventionalProb μ_int Y false false := by
    simp_rw [← hw₀]
    exact sum_condInterventionalProb_mul_marginal μ_int Y L false false hL hY₀
  rw [h1, h0, rhoParam_def]

/-- Counterexample to the literal printed formula $\rho = 1 - \sum_l \rho(l)\Pr(L = l)$ in
`analysis2.tex:223` (`arXiv:2301.11976v2`, Section 4.2): in the paper's own parameter regime
$\Pr(Y = 1 \mid X \leftarrow 1) = 0.49$, $\Pr(Y = 0 \mid X \leftarrow 0) = 0.79$ (so
$\rho = -0.30$), on Example 2's two-stratum PT covariate with $0.7\rho(1) = -0.51$ and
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

/-- Section 4.2 (`analysis2.tex:222-225`): the covariate-tightened interval
$[L, U] = [\mathrm{covLowerBound}, \mathrm{covUpperBound}]$ is always contained in the
unconditional Fréchet interval $[|\tau|, 1 - |\rho|]$ where $\tau = \sum_l \tau(l) w(l)$ and
$\rho = \sum_l \rho(l) w(l)$. -/
theorem covBounds_subset_unconditional_bounds (τ_cov ρ_cov w : α → ℝ)
    (hw_nonneg : ∀ l, 0 ≤ w l)
    (hsum_τ : Summable (fun l ↦ |τ_cov l| * w l))
    (hsum_ρ : Summable (fun l ↦ |ρ_cov l| * w l)) :
    |∑' l : α, τ_cov l * w l| ≤ covLowerBound τ_cov w ∧
      covUpperBound ρ_cov w ≤ 1 - |∑' l : α, ρ_cov l * w l| := by
  unfold covLowerBound covUpperBound
  have hnorm_le : ∀ (f : α → ℝ), Summable (fun l ↦ |f l| * w l) →
      |∑' l : α, f l * w l| ≤ ∑' l : α, |f l| * w l := by
    intro f hsum
    have hnorm : Summable (fun l ↦ ‖f l * w l‖) := by
      refine hsum.congr fun l ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg l)]
    calc
      |∑' l : α, f l * w l| = ‖∑' l : α, f l * w l‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' l : α, ‖f l * w l‖ := norm_tsum_le_tsum_norm hnorm
      _ = ∑' l : α, |f l| * w l := tsum_congr fun l ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg l)]
  exact ⟨hnorm_le τ_cov hsum_τ, by linarith [hnorm_le ρ_cov hsum_ρ]⟩

/-- Strict triangle inequality helper: if two weighted terms in a summable series have opposite
strict signs, then $|\sum_l f(l) w(l)| < \sum_l |f(l)| w(l)$. -/
private theorem abs_sum_lt_sum_abs_of_mul_neg (f w : α → ℝ)
    (hw_nonneg : ∀ l, 0 ≤ w l) (hsum : Summable (fun l ↦ |f l| * w l))
    {l₁ l₂ : α} (hw₁ : 0 < w l₁) (hw₂ : 0 < w l₂)
    (hsign : f l₁ * f l₂ < 0) :
    |∑' l : α, f l * w l| < ∑' l : α, |f l| * w l := by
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
      rcases le_total 0 (f l₁ * w l₁ + f l₂ * w l₂) with hsum0 | hsum0
      · rw [abs_of_nonneg hsum0]; linarith
      · rw [abs_of_nonpos hsum0]; linarith
    · exfalso; simp [ha] at hmul_neg
    · exfalso; simp [ha] at hmul_neg
    · exfalso; simp [ha] at hmul_neg
    · rw [abs_of_pos ha, abs_of_neg hb]
      rcases le_total 0 (f l₁ * w l₁ + f l₂ * w l₂) with hsum0 | hsum0
      · rw [abs_of_nonneg hsum0]; linarith
      · rw [abs_of_nonpos hsum0]; linarith
    · exfalso; simp [hb] at hmul_neg
    · exfalso; linarith [mul_pos ha hb]
  have hpair_lt : |f l₁ * w l₁ + f l₂ * w l₂| < |f l₁| * w l₁ + |f l₂| * w l₂ := by
    rwa [abs_mul, abs_of_pos hw₁, abs_mul, abs_of_pos hw₂] at hpair_abs
  let s : Finset α := {l₁, l₂}
  have hsum_fw : Summable (fun l ↦ f l * w l) := by
    refine Summable.of_norm ?_
    refine hsum.congr fun l ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg l)]
  have hs_split : ∀ (g : α → ℝ), Summable g →
      (∑' l : α, g l) = (g l₁ + g l₂) + ∑' l : α, (if l ∈ s then 0 else g l) := by
    intro g hg
    have h_head : Summable (fun l : α ↦ if l ∈ s then g l else 0) :=
      summable_of_ne_finset_zero (s := s) fun l hl ↦ by simp [hl]
    have h_tail : Summable (fun l : α ↦ if l ∈ s then 0 else g l) := by
      have heq : (fun l : α ↦ if l ∈ s then 0 else g l) =
          fun l : α ↦ g l - (if l ∈ s then g l else 0) := by
        ext l; split_ifs <;> ring
      rw [heq]
      exact hg.sub h_head
    have h_add : (fun l : α ↦ g l) =
        fun l : α ↦ (if l ∈ s then g l else 0) + (if l ∈ s then 0 else g l) := by
      ext l; split_ifs <;> ring
    conv_lhs => rw [h_add]
    have h_sum_head : (∑' l : α, if l ∈ s then g l else 0) = g l₁ + g l₂ := by
      rw [tsum_eq_sum (s := s) (fun l hl ↦ by simp [hl])]
      have h_sub : ∑ l ∈ s, (if l ∈ s then g l else 0) = ∑ l ∈ s, g l :=
        Finset.sum_congr rfl fun l hl ↦ by simp [hl]
      rw [h_sub, Finset.sum_pair hne]
    rw [h_head.tsum_add h_tail, h_sum_head]
  rw [hs_split (fun l ↦ f l * w l) hsum_fw, hs_split (fun l ↦ |f l| * w l) hsum]
  have h_tail_abs : Summable (fun l : α ↦ if l ∈ s then 0 else |f l| * w l) := by
    have heq : (fun l : α ↦ if l ∈ s then 0 else |f l| * w l) =
        fun l : α ↦ |f l| * w l - (if l ∈ s then |f l| * w l else 0) := by
      ext l; split_ifs <;> ring
    rw [heq]
    exact hsum.sub (summable_of_ne_finset_zero (s := s) fun l hl ↦ by simp [hl])
  have h_tail_norm : Summable (fun l : α ↦ ‖if l ∈ s then (0 : ℝ) else f l * w l‖) := by
    refine h_tail_abs.congr fun l ↦ ?_
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg l)]
  have hrest : |∑' l : α, (if l ∈ s then 0 else f l * w l)| ≤
      ∑' l : α, (if l ∈ s then 0 else |f l| * w l) := by
    calc
      |∑' l : α, (if l ∈ s then 0 else f l * w l)|
          = ‖∑' l : α, (if l ∈ s then 0 else f l * w l)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' l : α, ‖if l ∈ s then (0 : ℝ) else f l * w l‖ := norm_tsum_le_tsum_norm h_tail_norm
      _ = ∑' l : α, (if l ∈ s then 0 else |f l| * w l) := tsum_congr fun l ↦ by
        split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg l)]
  calc
    |(f l₁ * w l₁ + f l₂ * w l₂) + ∑' l : α, (if l ∈ s then 0 else f l * w l)|
        ≤ |f l₁ * w l₁ + f l₂ * w l₂| + |∑' l : α, (if l ∈ s then 0 else f l * w l)| :=
          abs_add_le _ _
    _ < (|f l₁| * w l₁ + |f l₂| * w l₂) + ∑' l : α, (if l ∈ s then 0 else |f l| * w l) :=
      add_lt_add_of_lt_of_le hpair_lt hrest

/-- Section 4.2 (`analysis2.tex:223-225`): the covariate-tightened interval $[L, U]$ is strictly
contained in the unconditional interval $[|\tau|, 1 - |\rho|]$ whenever not all $\tau(l)$ have the
same sign ($\tau(l_1)\tau(l_2) < 0$) or not all $\rho(l)$ have the same sign
($\rho(l_1)\rho(l_2) < 0$) on positive-probability strata. -/
theorem covBounds_strict_subset_of_sign_heterogeneity (τ_cov ρ_cov w : α → ℝ)
    (hw_nonneg : ∀ l, 0 ≤ w l)
    (hsum_τ : Summable (fun l ↦ |τ_cov l| * w l))
    (hsum_ρ : Summable (fun l ↦ |ρ_cov l| * w l))
    {l₁ l₂ : α} (hw₁ : 0 < w l₁) (hw₂ : 0 < w l₂)
    (h_het : τ_cov l₁ * τ_cov l₂ < 0 ∨ ρ_cov l₁ * ρ_cov l₂ < 0) :
    |∑' l : α, τ_cov l * w l| < covLowerBound τ_cov w ∨
      covUpperBound ρ_cov w < 1 - |∑' l : α, ρ_cov l * w l| := by
  rcases h_het with hτ | hρ
  · exact Or.inl (abs_sum_lt_sum_abs_of_mul_neg τ_cov w hw_nonneg hsum_τ hw₁ hw₂ hτ)
  · right
    unfold covUpperBound
    have hlt := abs_sum_lt_sum_abs_of_mul_neg ρ_cov w hw_nonneg hsum_ρ hw₁ hw₂ hρ
    linarith

/-- Section 4.2 (`analysis2.tex:227-231`): the covariate-adjusted bounds on the probability of
benefit $\mathrm{PB} = \frac{1}{2}(\xi + \tau)$ equal $\sum_l \mathrm{PB}_-(l) \Pr(L = l)$ and
$\sum_l \mathrm{PB}_+(l) \Pr(L = l)$. -/
theorem cov_probBenefit_bounds_eq_sum_stratum_bounds (τ_cov ρ_cov w : α → ℝ)
    (hw_summable : Summable w) (hw_sum : ∑' l : α, w l = 1)
    (hsum_τ_abs : Summable (fun l ↦ |τ_cov l| * w l))
    (hsum_τ : Summable (fun l ↦ τ_cov l * w l))
    (hsum_ρ_abs : Summable (fun l ↦ |ρ_cov l| * w l)) :
    let τ := ∑' l : α, τ_cov l * w l
    (covLowerBound τ_cov w + τ) / 2 = ∑' l : α, pbLower (τ_cov l) * w l ∧
      (covUpperBound ρ_cov w + τ) / 2 = ∑' l : α, pbUpper (τ_cov l) (ρ_cov l) * w l := by
  dsimp only
  unfold covLowerBound covUpperBound pbLower pbUpper
  constructor
  · calc
      ((∑' l : α, |τ_cov l| * w l) + ∑' l : α, τ_cov l * w l) / 2
          = (∑' l : α, (|τ_cov l| * w l + τ_cov l * w l)) / 2 := by
            rw [← hsum_τ_abs.tsum_add hsum_τ]
      _ = ∑' l : α, ((|τ_cov l| + τ_cov l) / 2) * w l := by
        rw [← tsum_div_const]
        exact tsum_congr fun l ↦ by ring
  · have hsub : Summable (fun l : α ↦ w l - |ρ_cov l| * w l) :=
      hw_summable.sub hsum_ρ_abs
    calc
      (1 - (∑' l : α, |ρ_cov l| * w l) + ∑' l : α, τ_cov l * w l) / 2
          = ((∑' l : α, w l) - (∑' l : α, |ρ_cov l| * w l) + ∑' l : α, τ_cov l * w l) / 2 := by
            rw [hw_sum]
      _ = (∑' l : α, (w l - |ρ_cov l| * w l + τ_cov l * w l)) / 2 := by
        rw [← hw_summable.tsum_sub hsum_ρ_abs, ← hsub.tsum_add hsum_τ]
      _ = ∑' l : α, ((1 - |ρ_cov l| + τ_cov l) / 2) * w l := by
        rw [← tsum_div_const]
        exact tsum_congr fun l ↦ by ring

/-- **Remark 2 (`analysis2.tex:233-247`)**: when $\Pr(L = l) = w(l) > 0$ and
$|\tau(l)| \le 1 - |\rho(l)|$ for all $l$, the covariate-adjusted interval $[L, U]$ in Equation (15)
reduces to a point ($L = U$) if and only if $|\tau(l)| = 1 - |\rho(l)|$ for every $l$, i.e., if and
only if for each $l$ at least one conditional interventional probability
$\Pr(Y = y \mid L = l, X \leftarrow x)$ is zero. -/
theorem covBounds_eq_iff_forall_stratum_degenerate (τ_cov ρ_cov w : α → ℝ)
    (hw_pos : ∀ l, 0 < w l) (hw_summable : Summable w) (hw_sum : ∑' l : α, w l = 1)
    (h_valid : ∀ l, |τ_cov l| + |ρ_cov l| ≤ 1) :
    (covLowerBound τ_cov w = covUpperBound ρ_cov w ↔
      ∀ l : α, |τ_cov l| = 1 - |ρ_cov l|) ∧
    (covLowerBound τ_cov w = covUpperBound ρ_cov w ↔
      ∀ l : α, ∃ x y : Bool, transitionMatrix (τ_cov l) (ρ_cov l) x y = 0) := by
  have hsum_τ : Summable (fun l ↦ |τ_cov l| * w l) :=
    Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (abs_nonneg _) (le_of_lt (hw_pos l)))
      (fun l ↦ mul_le_of_le_one_left (le_of_lt (hw_pos l)) (by
        linarith [h_valid l, abs_nonneg (ρ_cov l)]))
      hw_summable
  have hsum_ρ : Summable (fun l ↦ |ρ_cov l| * w l) :=
    Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (abs_nonneg _) (le_of_lt (hw_pos l)))
      (fun l ↦ mul_le_of_le_one_left (le_of_lt (hw_pos l)) (by
        linarith [h_valid l, abs_nonneg (τ_cov l)]))
      hw_summable
  have hsum_upper : Summable (fun l ↦ (1 - |ρ_cov l|) * w l) := by
    simp_rw [sub_mul, one_mul]
    exact hw_summable.sub hsum_ρ
  have h_Rewrite : covUpperBound ρ_cov w = ∑' l : α, (1 - |ρ_cov l|) * w l := by
    unfold covUpperBound
    simp_rw [sub_mul, one_mul]
    rw [hw_summable.tsum_sub hsum_ρ, hw_sum]
  have h_diff_nonneg : ∀ l, 0 ≤ (1 - |ρ_cov l|) * w l - |τ_cov l| * w l := fun l ↦ by
    have := mul_le_mul_of_nonneg_right (by linarith [h_valid l] : |τ_cov l| ≤ 1 - |ρ_cov l|)
      (le_of_lt (hw_pos l))
    linarith
  have hsum_diff : Summable (fun l ↦ (1 - |ρ_cov l|) * w l - |τ_cov l| * w l) :=
    hsum_upper.sub hsum_τ
  have h1 : covLowerBound τ_cov w = covUpperBound ρ_cov w ↔
      ∀ l : α, |τ_cov l| = 1 - |ρ_cov l| := by
    rw [covLowerBound, h_Rewrite, eq_comm, ← sub_eq_zero, ← hsum_upper.tsum_sub hsum_τ]
    constructor
    · intro h l
      have hle := hsum_diff.le_tsum l (fun k _ ↦ h_diff_nonneg k)
      have h0 : (1 - |ρ_cov l|) * w l - |τ_cov l| * w l = 0 :=
        le_antisymm (hle.trans_eq h) (h_diff_nonneg l)
      have hmul0 : ((1 - |ρ_cov l|) - |τ_cov l|) * w l = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with hd | hw0
      · linarith
      · exfalso; linarith [hw_pos l]
    · intro h
      have hzero : (fun l : α ↦ (1 - |ρ_cov l|) * w l - |τ_cov l| * w l) = fun _ ↦ 0 :=
        funext fun l ↦ by rw [h l]; ring
      rw [hzero, tsum_zero]
  refine ⟨h1, h1.trans ⟨fun h l ↦ ?_, fun h l ↦ ?_⟩⟩
  · exact ((frechetInterval_singleton_iff_degenerate (τ_cov l) (ρ_cov l) (h_valid l)).2).mp (h l)
  · exact ((frechetInterval_singleton_iff_degenerate (τ_cov l) (ρ_cov l) (h_valid l)).2).mpr (h l)

/-- Section 4.2.1 (`analysis2.tex:249-263`, Equation (16)):
positivity condition $\Pr(L = l, X = x) > 0$ for all $l$ and $x \in \{0, 1\}$, and sufficient
covariate unconfoundedness
$\Pr(Y = y \mid L = l, X = x) = \Pr(Y = y \mid L = l, X \leftarrow x)$. -/
@[nolint defsWithUnderscore]
def IsObservationalSufficientCovariate (μ_obs : Measure Ω) (X_obs Y : Ω → Bool) (L : Ω → α)
    (μ_int : Bool → Measure Ω) : Prop :=
  (∀ l x, 0 < μ_obs.real ({ω | L ω = l} ∩ {ω | X_obs ω = x})) ∧
    ∀ l x y,
      (μ_obs[|{ω | L ω = l} ∩ {ω | X_obs ω = x}]).real {ω | Y ω = y} =
        condInterventionalProb μ_int Y L l x y

/-- Section 4.2.1 (`analysis2.tex:251-263`): when $L$ is a sufficient covariate
satisfying the positivity condition (Equation (16)), the stratum parameters $\tau(l)$ and $\rho(l)$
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

/-- Non-vacuity witness for `IsObservationalSufficientCovariate` (Section 4.2.1, Equation (16))
on the finite product probability space `Bool × Bool × Bool`, with strictly
positive probability in all four `(L, X)` cells, unconfoundedness given `L`, and non-zero
stratum treatment effect $\mathrm{CATE}(l) = 1/2$. -/
theorem exists_isObservationalSufficientCovariate_witness :
    ∃ (μ_obs : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ_obs)
      (μ_int : Bool → Measure (Bool × Bool × Bool))
      (_ : IsProbabilityMeasure (μ_int true)) (_ : IsProbabilityMeasure (μ_int false))
      (X_obs Y L : Bool × Bool × Bool → Bool),
      IsObservationalSufficientCovariate μ_obs X_obs Y L μ_int ∧
        (∀ l, cate μ_int Y L l = 1 / 2) := by
  let μ_obs : Measure (Bool × Bool × Bool) :=
    (3 / 16 : ℝ≥0∞) • Measure.dirac (true, true, true) +
    (1 / 16 : ℝ≥0∞) • Measure.dirac (true, true, false) +
    (1 / 16 : ℝ≥0∞) • Measure.dirac (true, false, true) +
    (3 / 16 : ℝ≥0∞) • Measure.dirac (true, false, false) +
    (3 / 16 : ℝ≥0∞) • Measure.dirac (false, true, true) +
    (1 / 16 : ℝ≥0∞) • Measure.dirac (false, true, false) +
    (1 / 16 : ℝ≥0∞) • Measure.dirac (false, false, true) +
    (3 / 16 : ℝ≥0∞) • Measure.dirac (false, false, false)
  let μ_int1 : Measure (Bool × Bool × Bool) :=
    (3 / 8 : ℝ≥0∞) • Measure.dirac (true, true, true) +
    (1 / 8 : ℝ≥0∞) • Measure.dirac (true, true, false) +
    (3 / 8 : ℝ≥0∞) • Measure.dirac (false, true, true) +
    (1 / 8 : ℝ≥0∞) • Measure.dirac (false, true, false)
  let μ_int0 : Measure (Bool × Bool × Bool) :=
    (1 / 8 : ℝ≥0∞) • Measure.dirac (true, false, true) +
    (3 / 8 : ℝ≥0∞) • Measure.dirac (true, false, false) +
    (1 / 8 : ℝ≥0∞) • Measure.dirac (false, false, true) +
    (3 / 8 : ℝ≥0∞) • Measure.dirac (false, false, false)
  let μ_int : Bool → Measure (Bool × Bool × Bool) | true => μ_int1 | false => μ_int0
  have h16 : (16 : ℝ≥0∞) / 16 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  have h8 : (8 : ℝ≥0∞) / 8 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  have hprob_obs : IsProbabilityMeasure μ_obs := by
    constructor
    simp only [μ_obs, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.add_div]
    norm_num [h16]
  have hprob_int1 : IsProbabilityMeasure (μ_int true) := by
    constructor
    simp only [μ_int, μ_int1, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.add_div]
    norm_num [h8]
  have hprob_int0 : IsProbabilityMeasure (μ_int false) := by
    constructor
    simp only [μ_int, μ_int0, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.add_div]
    norm_num [h8]
  let L : Bool × Bool × Bool → Bool := Prod.fst
  let X_obs : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.1
  let Y : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.2
  have hm1 : ∀ l x, MeasurableSet ({ω : Bool × Bool × Bool | L ω = l} ∩ {ω | X_obs ω = x}) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  have hm2 : ∀ l, MeasurableSet {ω : Bool × Bool × Bool | L ω = l} :=
    fun _ ↦ MeasurableSet.of_discrete
  refine ⟨μ_obs, hprob_obs, μ_int, hprob_int1, hprob_int0, X_obs, Y, L, ⟨?_, ?_⟩, ?_⟩
  · intro l x
    cases l <;> cases x <;>
      simp only [Measure.real, μ_obs, L, X_obs, add_apply, smul_apply, Measure.dirac_apply,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.indicator_of_mem, Set.indicator_of_notMem,
        Pi.one_apply, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, and_self,
        and_false, false_and, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
        ← ENNReal.add_div, ENNReal.toReal_div] <;> norm_num
  · intro l x y
    rw [condInterventionalProb_def, Measure.real, Measure.real,
      cond_apply (hm1 l x), cond_apply (hm2 l)]
    cases l <;> cases x <;> cases y <;>
      simp only [μ_obs, μ_int, μ_int1, μ_int0, L, X_obs, Y, add_apply, smul_apply,
        Measure.dirac_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.indicator_of_mem,
        Set.indicator_of_notMem, Pi.one_apply, Bool.true_eq_false, Bool.false_eq_true,
        not_false_eq_true, and_self, and_false, false_and, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add, ← ENNReal.add_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_div] <;> norm_num
  · intro l
    rw [cate_def, condRecoveryProb_def, condRecoveryProb_def,
      Measure.real, Measure.real, cond_apply (hm2 l), cond_apply (hm2 l)]
    cases l <;>
      simp only [μ_int, μ_int1, μ_int0, L, Y, add_apply, smul_apply, Measure.dirac_apply,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.indicator_of_mem, Set.indicator_of_notMem,
        Pi.one_apply, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, and_self,
        and_false, false_and, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
        ← ENNReal.add_div, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div] <;>
      norm_num

/-- Measure-theoretic covariate law of total probability and Equation (15)
(`analysis2.tex:178-231`): for any probability measure `μ`, measurable binary potential outcomes
`Y_pot : Bool → Ω → Bool`, and discrete (countable) covariate `L : Ω → α`, the unconditional slack
variable $\xi = \mathrm{slackXi}(\mu, Y_{\mathrm{pot}})$ decomposes as
$\sum_l \xi(l) \Pr(L = l)$ and is bounded between `covLowerBound` and `covUpperBound`. -/
theorem measure_covariate_slackXi_and_probBenefit_bounds [Countable α]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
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
    probBenefit μ Y_pot = ∑' l : α, probBenefit (ν l) Y_pot * w l ∧
      probHarm μ Y_pot = ∑' l : α, probHarm (ν l) Y_pot * w l ∧
      slackXi μ Y_pot = ∑' l : α, ξ_cov l * w l ∧
      covLowerBound τ_cov w ≤ slackXi μ Y_pot ∧
      slackXi μ Y_pot ≤ covUpperBound ρ_cov w := by
  dsimp only
  have hY₁_false : MeasurableSet {ω | Y_pot true ω = false} := by
    convert hY₁.compl using 1; ext ω; cases Y_pot true ω <;> simp
  have hY₀_false : MeasurableSet {ω | Y_pot false ω = false} := by
    convert hY₀.compl using 1; ext ω; cases Y_pot false ω <;> simp
  have h_event : ∀ (E : Set Ω), MeasurableSet E →
      μ.real E = ∑' l : α, (μ[|{ω | L ω = l}]).real E * μ.real {ω | L ω = l} ∧
        Summable (fun l : α ↦ (μ[|{ω | L ω = l}]).real E * μ.real {ω | L ω = l}) := by
    intro E hE
    have hmul : ∀ l : α,
        (μ[|{ω | L ω = l}]).real E * μ.real {ω | L ω = l} =
          μ.real ({ω | L ω = l} ∩ E) := by
      intro l
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul,
        cond_mul_eq_inter (hL l)]
    simp_rw [hmul]
    have hdisj : Pairwise fun l₁ l₂ : α ↦
        Disjoint ({ω | L ω = l₁} ∩ E) ({ω | L ω = l₂} ∩ E) := by
      intro l₁ l₂ hne
      exact Disjoint.mono inf_le_left inf_le_left
        (Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂))
    have hunion : (⋃ l : α, ({ω | L ω = l} ∩ E)) = E := by
      ext ω; simp
    have hsum_ne_top : (∑' l : α, μ ({ω | L ω = l} ∩ E)) ≠ ⊤ := by
      rw [← measure_iUnion hdisj fun l ↦ (hL l).inter hE]
      exact measure_ne_top _ _
    refine ⟨?_, ENNReal.summable_toReal hsum_ne_top⟩
    change ((μ E).toReal) = ∑' l : α, (μ ({ω | L ω = l} ∩ E)).toReal
    rw [← ENNReal.tsum_toReal_eq (fun l ↦ measure_ne_top _ _),
      ← measure_iUnion hdisj fun l ↦ (hL l).inter hE, hunion]
  have hpb_all := h_event _ (hY₁.inter hY₀_false)
  have hph_all := h_event _ (hY₁_false.inter hY₀)
  have hpb : probBenefit μ Y_pot =
      ∑' l : α, probBenefit (μ[|{ω | L ω = l}]) Y_pot * μ.real {ω | L ω = l} := by
    simpa only [probBenefit_def, Set.ofPred_and] using hpb_all.1
  have hph : probHarm μ Y_pot =
      ∑' l : α, probHarm (μ[|{ω | L ω = l}]) Y_pot * μ.real {ω | L ω = l} := by
    simpa only [probHarm_def, Set.ofPred_and] using hph_all.1
  have hxi : slackXi μ Y_pot =
      ∑' l : α, slackXi (μ[|{ω | L ω = l}]) Y_pot * μ.real {ω | L ω = l} := by
    have hpb_sum : Summable (fun l : α ↦ probBenefit (μ[|{ω | L ω = l}]) Y_pot *
        μ.real {ω | L ω = l}) := by
      simpa only [probBenefit_def, Set.ofPred_and] using hpb_all.2
    have hph_sum : Summable (fun l : α ↦ probHarm (μ[|{ω | L ω = l}]) Y_pot *
        μ.real {ω | L ω = l}) := by
      simpa only [probHarm_def, Set.ofPred_and] using hph_all.2
    rw [slackXi_def, hpb, hph, ← hpb_sum.tsum_add hph_sum]
    exact tsum_congr fun l ↦ by rw [slackXi_def]; ring
  have hw_disj : Pairwise fun l₁ l₂ : α ↦
      Disjoint {ω | L ω = l₁} {ω | L ω = l₂} := by
    intro l₁ l₂ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hw_union : (⋃ l : α, {ω | L ω = l}) = Set.univ := by
    ext ω; simp
  have hw_ne_top : (∑' l : α, μ {ω | L ω = l}) ≠ ⊤ := by
    rw [← measure_iUnion hw_disj hL]
    exact measure_ne_top _ _
  have hw_summable : Summable (fun l : α ↦ μ.real {ω | L ω = l}) :=
    ENNReal.summable_toReal hw_ne_top
  have hw_sum : ∑' l : α, μ.real {ω | L ω = l} = 1 := by
    change ∑' l : α, (μ {ω | L ω = l}).toReal = 1
    rw [← ENNReal.tsum_toReal_eq (fun l ↦ measure_ne_top _ _),
      ← measure_iUnion hw_disj hL, hw_union]
    exact probReal_univ (μ := μ)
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
    (fun _ ↦ measureReal_nonneg) hw_summable hw_sum h_stratum
  rw [← hxi] at h_cov
  exact ⟨hpb, hph, hxi, h_cov.1, h_cov.2⟩

end CovariateBounds

end
end Papers.arxiv_2301_11976
