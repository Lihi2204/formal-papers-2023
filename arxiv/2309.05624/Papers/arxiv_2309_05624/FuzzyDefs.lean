module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Romina Omidi, "An exact
   algorithm for linear optimization problem subject to max-product fuzzy relational
   inequalities with fuzzy constraints", arXiv:2309.05624, https://arxiv.org/abs/2309.05624v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05624.CrispModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fuzzy Constraints, Membership Functions, Violation Vectors, and Auxiliary Objectives

This module defines the mathematical objects of Sections 3 and 4 of Ghodousian and Omidi
(`arXiv:2309.05624v1`): piecewise-linear fuzzy constraint and objective membership functions, crisp
and fuzzy constraint violation vectors, total satisfaction membership, super-optima, auxiliary
affine/minimax functions $\lambda_0, \lambda_i, \lambda_{ij}, \Lambda$, the nonlinear and
linearized auxiliary optimization problems (11)–(13), and the column/entry reduction operators of
Section 4.

## Main declarations

- `Papers.arxiv_2309_05624.rampMembership`,
  `Papers.arxiv_2309_05624.constraintMembership`,
  `Papers.arxiv_2309_05624.bestTargetObj`,
  `Papers.arxiv_2309_05624.objMembership`: piecewise-linear membership functions for fuzzy
  inequalities and objective values.
- `Papers.arxiv_2309_05624.crispViolation`,
  `Papers.arxiv_2309_05624.fuzzyViolation`: crisp (`CCV`) and fuzzy (`FCV`) constraint violation
  vectors.
- `Papers.arxiv_2309_05624.feasibilityMembership`,
  `Papers.arxiv_2309_05624.totalMembership`,
  `Papers.arxiv_2309_05624.IsSuperOptimum`: feasibility membership $\mu_F$, total membership
  $\mu_T$, and super-optimality over $x^*$.
- `Papers.arxiv_2309_05624.invTol`, `Papers.arxiv_2309_05624.constraintInvTol`,
  `Papers.arxiv_2309_05624.objBound`, `Papers.arxiv_2309_05624.constraintBound`,
  `Papers.arxiv_2309_05624.lambda0`, `Papers.arxiv_2309_05624.lambdaRow`,
  `Papers.arxiv_2309_05624.lambdaEntry`, `Papers.arxiv_2309_05624.bigLambda`: auxiliary
  parameters $D_0, D_i, B_0, B_i$ and functions $\lambda_0, \lambda_i, \lambda_{ij}, \Lambda$.
- `Papers.arxiv_2309_05624.IsNonlinearAuxFeasible`,
  `Papers.arxiv_2309_05624.IsNonlinearAuxOptimal`,
  `Papers.arxiv_2309_05624.IsLinearizedFeasible`,
  `Papers.arxiv_2309_05624.IsLinearizedOptimal`: feasibility and optimality predicates for
  auxiliary problems (11)–(12) and linear program (13).
- `Papers.arxiv_2309_05624.negCostCols`, `Papers.arxiv_2309_05624.projectNegCost`,
  `Papers.arxiv_2309_05624.extendFromNegCost`, `Papers.arxiv_2309_05624.activeNegCols`,
  `Papers.arxiv_2309_05624.reducedBigLambda`,
  `Papers.arxiv_2309_05624.thirdSimplifiedMatrix`: column and entry simplification operators for
  Section 4.

## Source correspondence

- Equations (4) and (7) (`paper.tex:142-148, 167-175`):
  `rampMembership`, `constraintMembership`, `bestTargetObj`, `objMembership`.
- Definition 2 (`paper.tex:153-163`): `crispViolation`, `fuzzyViolation`.
- Definition 3 (`paper.tex:180`): `feasibilityMembership`, `totalMembership`, `IsSuperOptimum`.
- Equations (10)–(13) (`paper.tex:196-216`): `invTol`, `constraintInvTol`, `objBound`,
  `constraintBound`, `IsNonlinearAuxFeasible`, `IsNonlinearAuxOptimal`, `IsLinearizedFeasible`,
  `IsLinearizedOptimal`.
- Definition 4 and Equations (14)–(17) (`paper.tex:229-291`): `lambda0`, `lambdaRow`,
  `lambdaEntry`, `bigLambda`, `negCostCols`, `projectNegCost`, `extendFromNegCost`,
  `activeNegCols`, `reducedBigLambda`, `thirdSimplifiedMatrix`.

## Formalization Notes

- Definition 3 (`paper.tex:180`) writes $\min_{i=1}^n$ in the first clause for $\mu_F$ and
  $\min_{i=1}^m$ in the second clause on the same line; $I = \{1, \dots, m\}$ indexes constraints.
- Equation (10) (`paper.tex:197`) writes $B_0 - D_0(a_i \varphi x)$ inside $\min_{i=1}^m$, which
  Equation (11) (`paper.tex:203`) and Definition 4 (`paper.tex:229`) write as
  $B_i - D_i(a_i \varphi x)$.
- Definition 4 (`paper.tex:229`) writes $\Lambda(x) = \max_{i=0}^m \lambda_i(x)$ (and $D_I$ for
  $D_i$), whereas Equations (14)–(15) (`paper.tex:237-244`) identify $\Lambda(x)$ with
  $\min_{i=0}^m \lambda_i(x)$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_05624

section FuzzyDefinitions

variable {I J : Type*}

/-- Piecewise-linear membership function equal to $1$ on $(-\infty, \mathrm{target}]$, decreasing
linearly to $0$ on $[\mathrm{target}, \mathrm{target} + \mathrm{tol}]$, and equal to $0$ above
$\mathrm{target} + \mathrm{tol}$. -/
noncomputable def rampMembership (target tol val : ℝ) : ℝ := by
  classical
  exact if val ≤ target then 1
    else if val ≤ target + tol then 1 - (val - target) / tol
    else 0

@[simp]
lemma rampMembership_of_le {target tol val : ℝ} (h : val ≤ target) :
    rampMembership target tol val = 1 := by
  classical
  simp [rampMembership, h]

lemma rampMembership_of_gt_of_le {target tol val : ℝ} (h₁ : target < val)
    (h₂ : val ≤ target + tol) :
    rampMembership target tol val = 1 - (val - target) / tol := by
  classical
  simp [rampMembership, not_le.mpr h₁, h₂]

lemma rampMembership_of_ge_add {target tol val : ℝ} (htol : 0 < tol) (h : target + tol ≤ val) :
    rampMembership target tol val = 0 := by
  classical
  have hnot_le : ¬ val ≤ target := not_le.mpr (by linarith)
  by_cases heq : val = target + tol
  · subst heq
    simp [rampMembership, hnot_le, ne_of_gt htol]
  · have hgt : target + tol < val := lt_of_le_of_ne h (Ne.symm heq)
    simp [rampMembership, hnot_le, not_le.mpr hgt]

/-- Algebraic clamping representation of `rampMembership` when the tolerance `tol` is positive. -/
lemma rampMembership_eq_max_min {target tol val : ℝ} (htol : 0 < tol) :
    rampMembership target tol val =
      max 0 (min 1 (1 + target / tol - (1 / tol) * val)) := by
  have hlin : 1 + target / tol - (1 / tol) * val = 1 - (val - target) / tol := by
    ring
  rw [hlin]
  by_cases h₁ : val ≤ target
  · rw [rampMembership_of_le h₁]
    have hge1 : 1 ≤ 1 - (val - target) / tol := by
      have hnonpos : (val - target) / tol ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htol)
      linarith
    rw [min_eq_left hge1, max_eq_right zero_le_one]
  · have hgt : target < val := not_le.mp h₁
    by_cases h₂ : val ≤ target + tol
    · rw [rampMembership_of_gt_of_le hgt h₂]
      have hle1 : 1 - (val - target) / tol ≤ 1 := by
        have hpos : 0 < (val - target) / tol := div_pos (by linarith) htol
        linarith
      have hge0 : 0 ≤ 1 - (val - target) / tol := by
        have hdiv_le : (val - target) / tol ≤ 1 := (div_le_one htol).mpr (by linarith)
        linarith
      rw [min_eq_right hle1, max_eq_right hge0]
    · have hgt2 : target + tol < val := not_le.mp h₂
      rw [rampMembership_of_ge_add htol (le_of_lt hgt2)]
      have hlt0 : 1 - (val - target) / tol < 0 := by
        have hdiv_gt : 1 < (val - target) / tol := (one_lt_div htol).mpr (by linarith)
        linarith
      rw [min_eq_right (by linarith), max_eq_left (le_of_lt hlt0)]

lemma rampMembership_nonneg {target tol val : ℝ} (htol : 0 < tol) :
    0 ≤ rampMembership target tol val := by
  rw [rampMembership_eq_max_min htol]
  exact le_max_left 0 _

lemma rampMembership_le_one {target tol val : ℝ} (htol : 0 < tol) :
    rampMembership target tol val ≤ 1 := by
  rw [rampMembership_eq_max_min htol]
  exact max_le zero_le_one (min_le_left 1 _)

/-- Membership value $\mu(a_i \varphi x)$ of the $i$-th fuzzy relational inequality with crisp
right-hand side $b_i$ and admissible violation limit $d_i$. -/
noncomputable def constraintMembership [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (i : I) (x : J → ℝ) : ℝ :=
  rampMembership (b i) (d i) (maxProdRow A x i)

lemma constraintMembership_def [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (i : I) (x : J → ℝ) :
    constraintMembership A b d i x = rampMembership (b i) (d i) (maxProdRow A x i) :=
  le_antisymm le_rfl le_rfl

/-- Crisp constraints violation vector $\mathrm{CCV}(x)_i = \max\{0,\; a_i \varphi x - b_i\}$. -/
def crispViolation [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b : I → ℝ) (x : J → ℝ) (i : I) : ℝ :=
  max 0 (maxProdRow A x i - b i)

lemma crispViolation_def [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b : I → ℝ) (x : J → ℝ) (i : I) :
    crispViolation A b x i = max 0 (maxProdRow A x i - b i) :=
  le_antisymm le_rfl le_rfl

/-- Fuzzy constraints violation vector
$\mathrm{FCV}(x)_i = \max\{0,\; a_i \varphi x - (b_i + d_i)\}$. -/
def fuzzyViolation [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (x : J → ℝ) (i : I) : ℝ :=
  max 0 (maxProdRow A x i - (b i + d i))

lemma fuzzyViolation_def [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (x : J → ℝ) (i : I) :
    fuzzyViolation A b d x i = max 0 (maxProdRow A x i - (b i + d i)) :=
  le_antisymm le_rfl le_rfl

/-- Best-case desirable objective value $z_0 = c^\top x^* - v d_0$. -/
noncomputable def bestTargetObj [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) : ℝ :=
  c ⬝ᵥ crispOptSol A b c - v * d₀

lemma bestTargetObj_def [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) :
    bestTargetObj A b c v d₀ = c ⬝ᵥ crispOptSol A b c - v * d₀ :=
  le_antisymm le_rfl le_rfl

/-- Objective satisfaction membership value $\mu_0(x) = \mu(c^\top x)$ relative to $z_0$ and
interval length $d_0$. -/
noncomputable def objMembership [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) : ℝ :=
  rampMembership (bestTargetObj A b c v d₀) d₀ (c ⬝ᵥ x)

lemma objMembership_def [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) :
    objMembership A b c v d₀ x = rampMembership (bestTargetObj A b c v d₀) d₀ (c ⬝ᵥ x) :=
  le_antisymm le_rfl le_rfl

/-- Feasibility membership value $\mu_F(x) = \min_{i \in I} \mu(a_i \varphi x)$. -/
noncomputable def feasibilityMembership [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (x : J → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ constraintMembership A b d i x)

lemma feasibilityMembership_def [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (x : J → ℝ) :
    feasibilityMembership A b d x =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ constraintMembership A b d i x) :=
  le_antisymm le_rfl le_rfl

@[simp]
lemma le_feasibilityMembership_iff [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {x : J → ℝ} {r : ℝ} :
    r ≤ feasibilityMembership A b d x ↔ ∀ i, r ≤ constraintMembership A b d i x := by
  simp [feasibilityMembership]

lemma feasibilityMembership_le [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (x : J → ℝ) (i : I) :
    feasibilityMembership A b d x ≤ constraintMembership A b d i x :=
  Finset.inf'_le (fun k ↦ constraintMembership A b d k x) (Finset.mem_univ i)

/-- Total membership value $\mu_T(x) = \min\{\mu_0(x), \mu_F(x)\}$. -/
noncomputable def totalMembership [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) : ℝ :=
  min (objMembership A b c v d₀ x) (feasibilityMembership A b d x)

lemma totalMembership_def [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) :
    totalMembership A b d c v d₀ x =
      min (objMembership A b c v d₀ x) (feasibilityMembership A b d x) :=
  le_antisymm le_rfl le_rfl

@[simp]
lemma le_totalMembership_iff [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ} {r : ℝ} :
    r ≤ totalMembership A b d c v d₀ x ↔
      r ≤ objMembership A b c v d₀ x ∧ ∀ i, r ≤ constraintMembership A b d i x := by
  rw [totalMembership_def, le_min_iff, le_feasibilityMembership_iff]

/-- A point $x \in [0, 1]^J$ is a super-optimum if its total membership value strictly exceeds that
of the crisp optimum $x^*$. -/
def IsSuperOptimum [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) : Prop :=
  x ∈ Set.Icc (0 : J → ℝ) 1 ∧
    totalMembership A b d c v d₀ (crispOptSol A b c) < totalMembership A b d c v d₀ x

@[simp]
lemma isSuperOptimum_iff [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ} :
    IsSuperOptimum A b d c v d₀ x ↔
      x ∈ Set.Icc (0 : J → ℝ) 1 ∧
        totalMembership A b d c v d₀ (crispOptSol A b c) < totalMembership A b d c v d₀ x :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Reciprocal objective tolerance $D_0 = 1 / d_0$. -/
noncomputable def invTol (d₀ : ℝ) : ℝ := 1 / d₀

lemma invTol_def (d₀ : ℝ) : invTol d₀ = 1 / d₀ :=
  le_antisymm le_rfl le_rfl

/-- Reciprocal constraint tolerance $D_i = 1 / d_i$. -/
noncomputable def constraintInvTol (d : I → ℝ) (i : I) : ℝ := 1 / d i

lemma constraintInvTol_def (d : I → ℝ) (i : I) : constraintInvTol d i = 1 / d i :=
  le_antisymm le_rfl le_rfl

/-- Scaled objective intercept $B_0 = 1 + z_0 / d_0$. -/
noncomputable def objBound [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) : ℝ :=
  1 + bestTargetObj A b c v d₀ / d₀

lemma objBound_def [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) :
    objBound A b c v d₀ = 1 + bestTargetObj A b c v d₀ / d₀ :=
  le_antisymm le_rfl le_rfl

/-- Scaled constraint intercept $B_i = 1 + b_i / d_i$. -/
noncomputable def constraintBound (b d : I → ℝ) (i : I) : ℝ := 1 + b i / d i

lemma constraintBound_def (b d : I → ℝ) (i : I) : constraintBound b d i = 1 + b i / d i :=
  le_antisymm le_rfl le_rfl

/-- Auxiliary affine objective function $\lambda_0(x) = B_0 - D_0(c^\top x)$. -/
noncomputable def lambda0 [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) : ℝ :=
  objBound A b c v d₀ - invTol d₀ * (c ⬝ᵥ x)

lemma lambda0_def [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) :
    lambda0 A b c v d₀ x = objBound A b c v d₀ - invTol d₀ * (c ⬝ᵥ x) :=
  le_antisymm le_rfl le_rfl

/-- Auxiliary row function $\lambda_i(x) = B_i - D_i(a_i \varphi x)$. -/
noncomputable def lambdaRow [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (i : I) (x : J → ℝ) : ℝ :=
  constraintBound b d i - constraintInvTol d i * maxProdRow A x i

lemma lambdaRow_def [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (i : I) (x : J → ℝ) :
    lambdaRow A b d i x = constraintBound b d i - constraintInvTol d i * maxProdRow A x i :=
  le_antisymm le_rfl le_rfl

/-- Auxiliary coordinatewise function $\lambda_{ij}(t) = B_i - D_i a_{ij} t$. -/
noncomputable def lambdaEntry (A : Matrix I J ℝ) (b d : I → ℝ) (i : I) (j : J) (t : ℝ) : ℝ :=
  constraintBound b d i - constraintInvTol d i * A i j * t

lemma lambdaEntry_def (A : Matrix I J ℝ) (b d : I → ℝ) (i : I) (j : J) (t : ℝ) :
    lambdaEntry A b d i j t = constraintBound b d i - constraintInvTol d i * A i j * t :=
  le_antisymm le_rfl le_rfl

/-- Combined minimax objective $\Lambda(x) = \min\{\lambda_0(x), \min_{i \in I} \lambda_i(x)\}$. -/
noncomputable def bigLambda [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) : ℝ :=
  min (lambda0 A b c v d₀ x)
    (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ lambdaRow A b d i x))

lemma bigLambda_def [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) :
    bigLambda A b d c v d₀ x =
      min (lambda0 A b c v d₀ x)
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ lambdaRow A b d i x)) :=
  le_antisymm le_rfl le_rfl

@[simp]
lemma le_bigLambda_iff [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ} {r : ℝ} :
    r ≤ bigLambda A b d c v d₀ x ↔
      r ≤ lambda0 A b c v d₀ x ∧ ∀ i, r ≤ lambdaRow A b d i x := by
  simp [bigLambda]

lemma bigLambda_le_lambda0 [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) :
    bigLambda A b d c v d₀ x ≤ lambda0 A b c v d₀ x :=
  (le_bigLambda_iff.mp le_rfl).1

lemma bigLambda_le_lambdaRow [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) (i : I) :
    bigLambda A b d c v d₀ x ≤ lambdaRow A b d i x :=
  (le_bigLambda_iff.mp le_rfl).2 i

/-- Feasibility of $(x, \lambda) \in [0, 1]^J \times \mathbb{R}$ for the nonlinear auxiliary
optimization model $D_i(a_i \varphi x) + \lambda \le B_i$ ($i \in I$) and
$D_0(c^\top x) + \lambda \le B_0$. -/
def IsNonlinearAuxFeasible [Fintype I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) (lam : ℝ) : Prop :=
  x ∈ Set.Icc (0 : J → ℝ) 1 ∧
    (∀ i, constraintInvTol d i * maxProdRow A x i + lam ≤ constraintBound b d i) ∧
    invTol d₀ * (c ⬝ᵥ x) + lam ≤ objBound A b c v d₀

@[simp]
lemma isNonlinearAuxFeasible_iff [Fintype I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ} {lam : ℝ} :
    IsNonlinearAuxFeasible A b d c v d₀ x lam ↔
      x ∈ Set.Icc (0 : J → ℝ) 1 ∧
        (∀ i, constraintInvTol d i * maxProdRow A x i + lam ≤ constraintBound b d i) ∧
        invTol d₀ * (c ⬝ᵥ x) + lam ≤ objBound A b c v d₀ :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Global optimality of $(x, \lambda)$ maximizing $\lambda$ subject to `IsNonlinearAuxFeasible`.
-/
def IsNonlinearAuxOptimal [Fintype I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) (lam : ℝ) : Prop :=
  IsNonlinearAuxFeasible A b d c v d₀ x lam ∧
    ∀ x' lam', IsNonlinearAuxFeasible A b d c v d₀ x' lam' → lam' ≤ lam

@[simp]
lemma isNonlinearAuxOptimal_iff [Fintype I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ} {lam : ℝ} :
    IsNonlinearAuxOptimal A b d c v d₀ x lam ↔
      IsNonlinearAuxFeasible A b d c v d₀ x lam ∧
        ∀ x' lam', IsNonlinearAuxFeasible A b d c v d₀ x' lam' → lam' ≤ lam :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Feasibility of $(x, \lambda) \in [0, 1]^J \times \mathbb{R}$ for the linearized optimization
model $D_i a_{ij} x_j + \lambda \le B_i$ ($i \in I,\; j \in J$) and
$D_0(c^\top x) + \lambda \le B_0$. -/
def IsLinearizedFeasible [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) (lam : ℝ) : Prop :=
  x ∈ Set.Icc (0 : J → ℝ) 1 ∧
    (∀ i j, constraintInvTol d i * A i j * x j + lam ≤ constraintBound b d i) ∧
    invTol d₀ * (c ⬝ᵥ x) + lam ≤ objBound A b c v d₀

@[simp]
lemma isLinearizedFeasible_iff [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ} {lam : ℝ} :
    IsLinearizedFeasible A b d c v d₀ x lam ↔
      x ∈ Set.Icc (0 : J → ℝ) 1 ∧
        (∀ i j, constraintInvTol d i * A i j * x j + lam ≤ constraintBound b d i) ∧
        invTol d₀ * (c ⬝ᵥ x) + lam ≤ objBound A b c v d₀ :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Global optimality of $(x, \lambda)$ maximizing $\lambda$ subject to the linear constraints
`IsLinearizedFeasible`. -/
def IsLinearizedOptimal [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) (lam : ℝ) : Prop :=
  IsLinearizedFeasible A b d c v d₀ x lam ∧
    ∀ x' lam', IsLinearizedFeasible A b d c v d₀ x' lam' → lam' ≤ lam

@[simp]
lemma isLinearizedOptimal_iff [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ} {lam : ℝ} :
    IsLinearizedOptimal A b d c v d₀ x lam ↔
      IsLinearizedFeasible A b d c v d₀ x lam ∧
        ∀ x' lam', IsLinearizedFeasible A b d c v d₀ x' lam' → lam' ≤ lam :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Set of negative-cost column indices $J' = \{j \in J : c_j < 0\}$. -/
def negCostCols (c : J → ℝ) : Set J := {j : J | c j < 0}

@[simp]
lemma mem_negCostCols_iff {c : J → ℝ} {j : J} :
    j ∈ negCostCols c ↔ c j < 0 :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Projection onto negative-cost columns, zeroing out all coordinates $j$ with $c_j \ge 0$. -/
noncomputable def projectNegCost (c : J → ℝ) (x : J → ℝ) (j : J) : ℝ := by
  classical
  exact if c j < 0 then x j else 0

@[simp]
lemma projectNegCost_of_neg {c : J → ℝ} {x : J → ℝ} {j : J} (hc : c j < 0) :
    projectNegCost c x j = x j := by
  classical
  simp [projectNegCost, hc]

@[simp]
lemma projectNegCost_of_nonneg {c : J → ℝ} {x : J → ℝ} {j : J} (hc : 0 ≤ c j) :
    projectNegCost c x j = 0 := by
  classical
  simp [projectNegCost, not_lt.mpr hc]

/-- Zero-extension of a vector defined on the negative-cost column subtype $\{j : J // c_j < 0\}$
to the full index set $J$. -/
noncomputable def extendFromNegCost (c : J → ℝ) (y : {j : J // c j < 0} → ℝ) (j : J) : ℝ := by
  classical
  exact if h : c j < 0 then y ⟨j, h⟩ else 0

@[simp]
lemma extendFromNegCost_of_neg {c : J → ℝ} (y : {j : J // c j < 0} → ℝ) {j : J} (hc : c j < 0) :
    extendFromNegCost c y j = y ⟨j, hc⟩ := by
  classical
  simp [extendFromNegCost, hc]

@[simp]
lemma extendFromNegCost_of_nonneg {c : J → ℝ} (y : {j : J // c j < 0} → ℝ) {j : J}
    (hc : 0 ≤ c j) : extendFromNegCost c y j = 0 := by
  classical
  simp [extendFromNegCost, not_lt.mpr hc]

/-- Row-wise active negative-cost column set $J'_i = \{j \in J' : a_{ij} > b_i\}$. -/
def activeNegCols (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (i : I) : Set J :=
  {j : J | c j < 0 ∧ b i < A i j}

@[simp]
lemma mem_activeNegCols_iff {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {i : I} {j : J} :
    j ∈ activeNegCols A b c i ↔ c j < 0 ∧ b i < A i j :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Reduced minimax objective $\min\{\lambda_0(x), \min_{i \in I,\; j \in J'_i} \lambda_{ij}(x_j)\}$
obtained after the second and third simplifications. -/
noncomputable def reducedBigLambda [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) (x : J → ℝ) : ℝ := by
  classical
  exact (Finset.univ : Finset (I × J)).fold min (lambda0 A b c v d₀ x) (fun p ↦
    if p.2 ∈ activeNegCols A b c p.1 then lambdaEntry A b d p.1 p.2 (x p.2)
    else lambda0 A b c v d₀ x)

private lemma le_fold_min_iff' {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ) (r : ℝ) :
    r ≤ s.fold min init f ↔ r ≤ init ∧ ∀ a ∈ s, r ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih =>
    rw [Finset.fold_insert_idem, le_min_iff, ih]
    constructor
    · rintro ⟨hrx, hinit, hs⟩
      refine ⟨hinit, fun a ha ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | hmem
      · exact hrx
      · exact hs a hmem
    · rintro ⟨hinit, hall⟩
      exact ⟨hall x (Finset.mem_insert_self x s), hinit,
        fun a ha ↦ hall a (Finset.mem_insert_of_mem ha)⟩

@[simp]
lemma le_reducedBigLambda_iff [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ} {x : J → ℝ} {r : ℝ} :
    r ≤ reducedBigLambda A b d c v d₀ x ↔
      r ≤ lambda0 A b c v d₀ x ∧
        ∀ i, ∀ j ∈ activeNegCols A b c i, r ≤ lambdaEntry A b d i j (x j) := by
  classical
  simp only [reducedBigLambda]
  rw [le_fold_min_iff']
  constructor
  · rintro ⟨hr0, hall⟩
    refine ⟨hr0, fun i j hij ↦ ?_⟩
    have h := hall (i, j) (Finset.mem_univ (i, j))
    dsimp only at h
    split_ifs at h
    exact h
  · rintro ⟨hr0, hall⟩
    refine ⟨hr0, fun ⟨i, j⟩ _ ↦ ?_⟩
    dsimp only
    split_ifs with hij
    · exact hall i j hij
    · exact hr0

/-- Matrix obtained by the third simplification rule, resetting every entry $(i, j)$ with
$j \notin J'_i$ to $0$. -/
noncomputable def thirdSimplifiedMatrix (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) :
    Matrix I J ℝ := by
  classical
  exact Matrix.of fun i j ↦ if j ∈ activeNegCols A b c i then A i j else 0

lemma thirdSimplifiedMatrix_of_mem {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {i : I} {j : J}
    (h : j ∈ activeNegCols A b c i) :
    thirdSimplifiedMatrix A b c i j = A i j := by
  classical
  unfold thirdSimplifiedMatrix
  rw [Matrix.of_apply]
  split_ifs
  rfl

lemma thirdSimplifiedMatrix_of_notMem {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {i : I} {j : J}
    (h : j ∉ activeNegCols A b c i) :
    thirdSimplifiedMatrix A b c i j = 0 := by
  classical
  unfold thirdSimplifiedMatrix
  rw [Matrix.of_apply]
  split_ifs
  rfl

lemma isFuzzyMatrix_thirdSimplifiedMatrix {A : Matrix I J ℝ} (hA : IsFuzzyMatrix A)
    (b : I → ℝ) (c : J → ℝ) : IsFuzzyMatrix (thirdSimplifiedMatrix A b c) := by
  rw [isFuzzyMatrix_iff]
  intro i j
  by_cases h : j ∈ activeNegCols A b c i
  · rw [thirdSimplifiedMatrix_of_mem h]
    exact ⟨hA.nonneg i j, hA.le_one i j⟩
  · rw [thirdSimplifiedMatrix_of_notMem h]
    exact ⟨le_rfl, zero_le_one⟩

end FuzzyDefinitions

end Papers.arxiv_2309_05624
