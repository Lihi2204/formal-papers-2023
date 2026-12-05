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

public import Papers.arxiv_2309_05624.FuzzyDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Fuzzy Constraint Linearization, Equivalent Models, and Global Attainment

This module formalizes Section 3 of Ghodousian and Omidi (`arXiv:2309.05624v1`): characterizations
of the crisp and fuzzy constraint violation vectors and membership functions, benchmark values at
the crisp optimum $x^*$, the strict bound $\Lambda(x) < 1$ over $[0, 1]^J$, equivalence of
maximizing total membership $\mu_T$ with maximizing $\Lambda$ and solving the auxiliary nonlinear
and linearized programming problems, structural bounds on super-optima, and global attainment on
$[0, 1]^J$.

## Main declarations

- `Papers.arxiv_2309_05624.crispViolation_eq_zero_iff`,
  `Papers.arxiv_2309_05624.fuzzyViolation_eq_zero_iff`,
  `Papers.arxiv_2309_05624.mem_crispFeasibleSet_iff_crispViolation_eq_zero`,
  `Papers.arxiv_2309_05624.constraintMembership_eq_one_iff`,
  `Papers.arxiv_2309_05624.constraintMembership_eq_zero_iff`,
  `Papers.arxiv_2309_05624.crispViolation_lt_iff_constraintMembership_pos`,
  `Papers.arxiv_2309_05624.constraintMembership_eq_max_min_lambdaRow`: violation and constraint
  membership characterizations.
- `Papers.arxiv_2309_05624.objMembership_eq_max_min_lambda0`,
  `Papers.arxiv_2309_05624.objMembership_crispOptSol`,
  `Papers.arxiv_2309_05624.feasibilityMembership_crispOptSol`,
  `Papers.arxiv_2309_05624.bigLambda_crispOptSol`,
  `Papers.arxiv_2309_05624.totalMembership_crispOptSol`: objective clamping and crisp-optimum
  benchmark values.
- `Papers.arxiv_2309_05624.bigLambda_lt_one`,
  `Papers.arxiv_2309_05624.totalMembership_eq_max_zero_bigLambda`,
  `Papers.arxiv_2309_05624.isMaxOn_totalMembership_iff_isMaxOn_bigLambda`: strict bound
  $\Lambda(x) < 1$ and equivalence between maximizing $\mu_T$ and maximizing $\Lambda$.
- `Papers.arxiv_2309_05624.dotProduct_lt_crispOptSol_of_isSuperOptimum`,
  `Papers.arxiv_2309_05624.notMem_crispFeasibleSet_of_isSuperOptimum`,
  `Papers.arxiv_2309_05624.crispViolation_lt_of_isSuperOptimum`,
  `Papers.arxiv_2309_05624.fuzzyViolation_eq_zero_of_isSuperOptimum`,
  `Papers.arxiv_2309_05624.bestTargetObj_lt_dotProduct_of_isMaxOn`: super-optimum and global
  maximizer bounds.
- `Papers.arxiv_2309_05624.isNonlinearAuxFeasible_iff_le_bigLambda`,
  `Papers.arxiv_2309_05624.isLinearizedFeasible_iff_isNonlinearAuxFeasible`,
  `Papers.arxiv_2309_05624.isLinearizedOptimal_iff_isNonlinearAuxOptimal`,
  `Papers.arxiv_2309_05624.isLinearizedOptimal_iff_isMaxOn_bigLambda`,
  `Papers.arxiv_2309_05624.isLinearizedOptimal_iff_isMaxOn_totalMembership`,
  `Papers.arxiv_2309_05624.exists_isLinearizedOptimal`: linearized equivalence and existence.

## Source correspondence

- Equation (4) and Definition 2, Equations (5)–(6)
  (`paper.tex:142-165`):
  `crispViolation_nonneg`, `fuzzyViolation_nonneg`, `fuzzyViolation_le_crispViolation`,
  `crispViolation_eq_zero_iff`, `fuzzyViolation_eq_zero_iff`,
  `mem_crispFeasibleSet_iff_crispViolation_eq_zero`, `constraintMembership_eq_one_iff`,
  `constraintMembership_eq_zero_iff`, `crispViolation_lt_iff_constraintMembership_pos`,
  `constraintMembership_eq_max_min_lambdaRow`.
- Equation (7) and Definition 3 (`paper.tex:167-183`):
  `objMembership_eq_max_min_lambda0`, `rampMembership_bestTargetObj_self`,
  `rampMembership_bestTargetObj_add`, `lambda0_crispOptSol`, `objMembership_crispOptSol`,
  `one_le_lambdaRow_of_mem_crispFeasibleSet`, `feasibilityMembership_crispOptSol`,
  `bigLambda_crispOptSol`, `totalMembership_crispOptSol`.
- Equivalence of Problems (8)–(10) and (14)–(15) (`paper.tex:184-200, 236-244`):
  `bigLambda_lt_one`, `totalMembership_eq_max_zero_bigLambda`,
  `isMaxOn_totalMembership_iff_isMaxOn_bigLambda`.
- Super-optimum and best super-optimum properties (`paper.tex:89, 306, 341`):
  `dotProduct_lt_crispOptSol_of_isSuperOptimum`,
  `dotProduct_lt_bestTargetObj_add_of_isSuperOptimum`,
  `notMem_crispFeasibleSet_of_isSuperOptimum`, `exists_crispViolation_pos_of_isSuperOptimum`,
  `crispViolation_lt_of_isSuperOptimum`, `fuzzyViolation_eq_zero_of_isSuperOptimum`,
  `lambda0_eq_bigLambda_of_isMaxOn`, `bestTargetObj_lt_dotProduct_of_isMaxOn`.
- Equivalence of Problems (11)–(12) and Linear Program (13) (`paper.tex:201-218`):
  `isNonlinearAuxFeasible_iff_le_bigLambda`, `isLinearizedFeasible_iff_isNonlinearAuxFeasible`,
  `isLinearizedOptimal_iff_isNonlinearAuxOptimal`, `isLinearizedOptimal_iff_isMaxOn_bigLambda`,
  `isLinearizedOptimal_iff_isMaxOn_totalMembership`, `exists_isMaxOn_bigLambda`,
  `exists_isMaxOn_totalMembership`, `exists_isLinearizedOptimal`.

## Formalization Notes

- Definition 3 (`paper.tex:180`) writes $\min_{i=1}^n$ in the first formula for $\mu_F$ and
  $\min_{i=1}^m$ on the same line, and Equation (10) (`paper.tex:197`) writes
  $B_0 - D_0(a_i \varphi x)$ where Equation (11) (`paper.tex:203`) writes
  $B_i - D_i(a_i \varphi x)$; both follow `FuzzyDefs`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_05624

private lemma rampMembership_eq_one_iff {target tol val : ℝ} (htol : 0 < tol) :
    rampMembership target tol val = 1 ↔ val ≤ target := by
  refine ⟨fun h ↦ ?_, rampMembership_of_le⟩
  by_contra hnot
  have hgt : target < val := not_le.mp hnot
  by_cases hle : val ≤ target + tol
  · rw [rampMembership_of_gt_of_le hgt hle] at h
    linarith [div_pos (sub_pos.mpr hgt) htol]
  · rw [rampMembership_of_ge_add htol (le_of_lt (not_le.mp hle))] at h
    linarith

private lemma rampMembership_eq_zero_iff {target tol val : ℝ} (htol : 0 < tol) :
    rampMembership target tol val = 0 ↔ target + tol ≤ val := by
  refine ⟨fun h ↦ ?_, rampMembership_of_ge_add htol⟩
  by_contra hnot
  have hlt : val < target + tol := not_le.mp hnot
  by_cases hle : val ≤ target
  · rw [rampMembership_of_le hle] at h
    linarith
  · rw [rampMembership_of_gt_of_le (not_le.mp hle) (le_of_lt hlt)] at h
    linarith [(div_lt_one htol).mpr (by linarith : val - target < tol)]

private lemma rampMembership_pos_iff {target tol val : ℝ} (htol : 0 < tol) :
    0 < rampMembership target tol val ↔ val < target + tol := by
  rw [← not_iff_not, not_lt, not_lt, ← rampMembership_eq_zero_iff htol]
  exact ⟨fun h ↦ le_antisymm h (rampMembership_nonneg htol), fun h ↦ le_of_eq h⟩

section ConstraintViolations

variable {I J : Type*} [Fintype J] [Nonempty J]

/-- Every component of the crisp constraint violation vector is nonnegative. -/
lemma crispViolation_nonneg (A : Matrix I J ℝ) (b : I → ℝ) (x : J → ℝ) (i : I) :
    0 ≤ crispViolation A b x i := by
  rw [crispViolation_def]; exact le_max_left 0 _

/-- Every component of the fuzzy constraint violation vector is nonnegative. -/
lemma fuzzyViolation_nonneg (A : Matrix I J ℝ) (b d : I → ℝ) (x : J → ℝ) (i : I) :
    0 ≤ fuzzyViolation A b d x i := by
  rw [fuzzyViolation_def]; exact le_max_left 0 _

/-- When $d_i \ge 0$, the fuzzy violation never exceeds the crisp violation. -/
lemma fuzzyViolation_le_crispViolation {A : Matrix I J ℝ} {b d : I → ℝ} {x : J → ℝ} {i : I}
    (hdi : 0 ≤ d i) : fuzzyViolation A b d x i ≤ crispViolation A b x i := by
  rw [fuzzyViolation_def, crispViolation_def]
  exact max_le (le_max_left 0 _) (le_trans (by linarith) (le_max_right 0 _))

/-- The $i$-th crisp violation vanishes if and only if $a_i \varphi x \le b_i$. -/
@[simp]
lemma crispViolation_eq_zero_iff {A : Matrix I J ℝ} {b : I → ℝ} {x : J → ℝ} {i : I} :
    crispViolation A b x i = 0 ↔ maxProdRow A x i ≤ b i := by
  rw [crispViolation_def, max_eq_left_iff, sub_nonpos]

/-- The $i$-th fuzzy violation vanishes if and only if $a_i \varphi x \le b_i + d_i$. -/
@[simp]
lemma fuzzyViolation_eq_zero_iff {A : Matrix I J ℝ} {b d : I → ℝ} {x : J → ℝ} {i : I} :
    fuzzyViolation A b d x i = 0 ↔ maxProdRow A x i ≤ b i + d i := by
  rw [fuzzyViolation_def, max_eq_left_iff, sub_nonpos]

/-- A vector $x \in [0, 1]^J$ lies in $S(A, b)$ if and only if all crisp violations vanish. -/
theorem mem_crispFeasibleSet_iff_crispViolation_eq_zero {A : Matrix I J ℝ} {b : I → ℝ}
    {x : J → ℝ} (hx : x ∈ Set.Icc (0 : J → ℝ) 1) :
    x ∈ crispFeasibleSet A b ↔ ∀ i, crispViolation A b x i = 0 := by
  rw [mem_crispFeasibleSet_iff]; simp only [hx, true_and, crispViolation_eq_zero_iff]

lemma constraintMembership_nonneg {A : Matrix I J ℝ} {b d : I → ℝ} {i : I} (hdi : 0 < d i)
    (x : J → ℝ) : 0 ≤ constraintMembership A b d i x := by
  rw [constraintMembership_def]; exact rampMembership_nonneg hdi

lemma constraintMembership_le_one {A : Matrix I J ℝ} {b d : I → ℝ} {i : I} (hdi : 0 < d i)
    (x : J → ℝ) : constraintMembership A b d i x ≤ 1 := by
  rw [constraintMembership_def]; exact rampMembership_le_one hdi

/-- For $d_i > 0$, the $i$-th constraint membership equals $1$ iff $a_i \varphi x \le b_i$. -/
theorem constraintMembership_eq_one_iff {A : Matrix I J ℝ} {b d : I → ℝ} {i : I} {x : J → ℝ}
    (hdi : 0 < d i) : constraintMembership A b d i x = 1 ↔ maxProdRow A x i ≤ b i := by
  rw [constraintMembership_def, rampMembership_eq_one_iff hdi]

lemma constraintMembership_eq_one_iff_crispViolation_eq_zero {A : Matrix I J ℝ} {b d : I → ℝ}
    {i : I} {x : J → ℝ} (hdi : 0 < d i) :
    constraintMembership A b d i x = 1 ↔ crispViolation A b x i = 0 := by
  rw [constraintMembership_eq_one_iff hdi, crispViolation_eq_zero_iff]

/-- For $d_i > 0$, the $i$-th constraint membership vanishes iff $b_i + d_i \le a_i \varphi x$. -/
theorem constraintMembership_eq_zero_iff {A : Matrix I J ℝ} {b d : I → ℝ} {i : I} {x : J → ℝ}
    (hdi : 0 < d i) : constraintMembership A b d i x = 0 ↔ b i + d i ≤ maxProdRow A x i := by
  rw [constraintMembership_def, rampMembership_eq_zero_iff hdi]

/-- For $d_i > 0$, $\mathrm{CCV}(x)_i < d_i$ holds iff $\mu(a_i \varphi x) > 0$. -/
theorem crispViolation_lt_iff_constraintMembership_pos {A : Matrix I J ℝ} {b d : I → ℝ} {i : I}
    {x : J → ℝ} (hdi : 0 < d i) :
    crispViolation A b x i < d i ↔ 0 < constraintMembership A b d i x := by
  rw [crispViolation_def, constraintMembership_def, rampMembership_pos_iff hdi, max_lt_iff]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hdi, by linarith⟩⟩

/-- Clamping identity $\mu(a_i \varphi x) = \max(0, \min(1, \lambda_i(x)))$ for $d_i > 0$. -/
theorem constraintMembership_eq_max_min_lambdaRow {A : Matrix I J ℝ} {b d : I → ℝ} {i : I}
    (hdi : 0 < d i) (x : J → ℝ) :
    constraintMembership A b d i x = max 0 (min 1 (lambdaRow A b d i x)) := by
  rw [constraintMembership_def, rampMembership_eq_max_min hdi, lambdaRow_def, constraintBound_def,
    constraintInvTol_def]

/-- Every crisp-feasible point $x \in S(A, b)$ satisfies $\lambda_i(x) \ge 1$ when $d_i > 0$. -/
lemma one_le_lambdaRow_of_mem_crispFeasibleSet {A : Matrix I J ℝ} {b d : I → ℝ} {i : I}
    {x : J → ℝ} (hdi : 0 < d i) (hx : x ∈ crispFeasibleSet A b) :
    1 ≤ lambdaRow A b d i x := by
  have hrow : maxProdRow A x i ≤ b i := (mem_crispFeasibleSet_iff.mp hx).2 i
  rw [lambdaRow_def, constraintBound_def, constraintInvTol_def]
  have hlin : 1 + b i / d i - 1 / d i * maxProdRow A x i =
      1 + (b i - maxProdRow A x i) / d i := by ring
  linarith [div_nonneg (sub_nonneg.mpr hrow) (le_of_lt hdi)]

end ConstraintViolations

section ObjectiveBenchmark

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Clamping identity $\mu_0(x) = \max(0, \min(1, \lambda_0(x)))$ for $d_0 > 0$. -/
theorem objMembership_eq_max_min_lambda0 {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {v d₀ : ℝ}
    (hd₀ : 0 < d₀) (x : J → ℝ) :
    objMembership A b c v d₀ x = max 0 (min 1 (lambda0 A b c v d₀ x)) := by
  rw [objMembership_def, rampMembership_eq_max_min hd₀, lambda0_def, objBound_def, invTol_def]

/-- At the best-case target objective value $z_0$, the objective ramp membership equals $1$. -/
lemma rampMembership_bestTargetObj_self (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) :
    rampMembership (bestTargetObj A b c v d₀) d₀ (bestTargetObj A b c v d₀) = 1 :=
  rampMembership_of_le le_rfl

/-- At the upper tolerance endpoint $z_0 + d_0$ ($d_0 > 0$), the objective ramp membership is $0$.
-/
lemma rampMembership_bestTargetObj_add (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v : ℝ)
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    rampMembership (bestTargetObj A b c v d₀) d₀ (bestTargetObj A b c v d₀ + d₀) = 0 :=
  rampMembership_of_ge_add hd₀ le_rfl

private lemma lambda0_eq_one_sub_sub_div {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {v d₀ : ℝ}
    (hd₀ : 0 < d₀) (x : J → ℝ) :
    lambda0 A b c v d₀ x = 1 - v - (c ⬝ᵥ x - c ⬝ᵥ crispOptSol A b c) / d₀ := by
  rw [lambda0_def, objBound_def, bestTargetObj_def, invTol_def]
  have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀
  field_simp [hd₀_ne]; ring

/-- At the crisp optimal solution $x^*$, $\lambda_0(x^*) = 1 - v$ whenever $d_0 > 0$. -/
theorem lambda0_crispOptSol (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v : ℝ) {d₀ : ℝ}
    (hd₀ : 0 < d₀) : lambda0 A b c v d₀ (crispOptSol A b c) = 1 - v := by
  rw [lambda0_eq_one_sub_sub_div hd₀]; ring

/-- At the crisp optimal solution $x^*$, $\mu_0(x^*) = 1 - v$ for $v \in (0, 1)$ and $d_0 > 0$. -/
theorem objMembership_crispOptSol (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) {v d₀ : ℝ}
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) :
    objMembership A b c v d₀ (crispOptSol A b c) = 1 - v := by
  rw [objMembership_eq_max_min_lambda0 hd₀, lambda0_crispOptSol A b c v hd₀,
    min_eq_right (by linarith [hv₀]), max_eq_right (by linarith [hv₁])]

end ObjectiveBenchmark

section EquivalenceAndSuperOptima

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The crisp optimal solution $x^*$ achieves full feasibility membership $\mu_F(x^*) = 1$. -/
theorem feasibilityMembership_crispOptSol {A : Matrix I J ℝ} {b d : I → ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i) (c : J → ℝ) :
    feasibilityMembership A b d (crispOptSol A b c) = 1 := by
  have hfeas := crispOptSol_mem_crispFeasibleSet hA hb c
  have hrow : ∀ i, constraintMembership A b d i (crispOptSol A b c) = 1 := fun i ↦
    (constraintMembership_eq_one_iff (hd i)).mpr ((mem_crispFeasibleSet_iff.mp hfeas).2 i)
  apply le_antisymm
  · obtain ⟨i₀⟩ := ‹Nonempty I›
    exact (feasibilityMembership_le A b d (crispOptSol A b c) i₀).trans_eq (hrow i₀)
  · rw [le_feasibilityMembership_iff]; exact fun i ↦ le_of_eq (hrow i).symm

/-- At the crisp optimal solution $x^*$, the minimax objective $\Lambda(x^*)$ equals $1 - v$. -/
theorem bigLambda_crispOptSol {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hd₀ : 0 < d₀) :
    bigLambda A b d c v d₀ (crispOptSol A b c) = 1 - v := by
  have hfeas := crispOptSol_mem_crispFeasibleSet hA hb c
  apply le_antisymm
  · exact (bigLambda_le_lambda0 A b d c v d₀ (crispOptSol A b c)).trans_eq
      (lambda0_crispOptSol A b c v hd₀)
  · rw [le_bigLambda_iff, lambda0_crispOptSol A b c v hd₀]
    exact ⟨le_rfl, fun i ↦ by linarith [one_le_lambdaRow_of_mem_crispFeasibleSet (hd i) hfeas, hv₀]⟩

/-- At the crisp optimal solution $x^*$, the total membership $\mu_T(x^*)$ equals $1 - v$. -/
theorem totalMembership_crispOptSol {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) :
    totalMembership A b d c v d₀ (crispOptSol A b c) = 1 - v := by
  rw [totalMembership_def, objMembership_crispOptSol A b c hv₀ hv₁ hd₀,
    feasibilityMembership_crispOptSol hA hb hd c]
  exact min_eq_left (by linarith [hv₀])

/-- For every point $x \in [0, 1]^J$, the minimax objective satisfies $\Lambda(x) < 1$: either $x$
is crisp-feasible so $\lambda_0(x) \le 1 - v < 1$, or some row violates $a_i \varphi x \le b_i$ so
$\lambda_i(x) < 1$. -/
theorem bigLambda_lt_one {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv : 0 < v) (hd₀ : 0 < d₀) {x : J → ℝ} (hx : x ∈ Set.Icc (0 : J → ℝ) 1) :
    bigLambda A b d c v d₀ x < 1 := by
  by_cases hfeas : x ∈ crispFeasibleSet A b
  · have hmin := isMinOn_iff.mp (crispOptSol_isMinOn hA hb c).2 x hfeas
    have hlam0 : lambda0 A b c v d₀ x < 1 := by
      rw [lambda0_eq_one_sub_sub_div hd₀]
      linarith [div_nonneg (sub_nonneg.mpr hmin) (le_of_lt hd₀)]
    exact lt_of_le_of_lt (bigLambda_le_lambda0 A b d c v d₀ x) hlam0
  · rw [mem_crispFeasibleSet_iff] at hfeas
    push Not at hfeas
    obtain ⟨i, hi⟩ := hfeas hx
    have hlamRow : lambdaRow A b d i x < 1 := by
      rw [lambdaRow_def, constraintBound_def, constraintInvTol_def]
      have hlin : 1 + b i / d i - 1 / d i * maxProdRow A x i =
          1 - (maxProdRow A x i - b i) / d i := by ring
      linarith [div_pos (sub_pos.mpr hi) (hd i)]
    exact lt_of_le_of_lt (bigLambda_le_lambdaRow A b d c v d₀ x i) hlamRow

/-- Because $\Lambda(x) < 1$ on $[0, 1]^J$, upper clamping at $1$ is inactive at the minimum and
$\mu_T(x) = \max(0, \Lambda(x))$ for all $x \in [0, 1]^J$. -/
theorem totalMembership_eq_max_zero_bigLambda {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ}
    {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv : 0 < v) (hd₀ : 0 < d₀) {x : J → ℝ} (hx : x ∈ Set.Icc (0 : J → ℝ) 1) :
    totalMembership A b d c v d₀ x = max 0 (bigLambda A b d c v d₀ x) := by
  have hlt1 : bigLambda A b d c v d₀ x < 1 := bigLambda_lt_one hA hb hd hv hd₀ hx
  apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ lambdaRow A b d i x)
    rw [bigLambda_def, hi₀]
    rcases le_total (lambda0 A b c v d₀ x) (lambdaRow A b d i₀ x) with hle | hle
    · rw [min_eq_left hle]
      have hlam0_lt1 : lambda0 A b c v d₀ x < 1 := by
        rwa [bigLambda_def, hi₀, min_eq_left hle] at hlt1
      rw [totalMembership_def, objMembership_eq_max_min_lambda0 hd₀,
        min_eq_right (le_of_lt hlam0_lt1)]
      exact min_le_left _ _
    · rw [min_eq_right hle]
      have hrow_lt1 : lambdaRow A b d i₀ x < 1 := by
        rwa [bigLambda_def, hi₀, min_eq_right hle] at hlt1
      have hcm : constraintMembership A b d i₀ x = max 0 (lambdaRow A b d i₀ x) := by
        rw [constraintMembership_eq_max_min_lambdaRow (hd i₀), min_eq_right (le_of_lt hrow_lt1)]
      rw [totalMembership_def, ← hcm]
      exact le_trans (min_le_right _ _) (feasibilityMembership_le A b d x i₀)
  · rw [max_le_iff, le_totalMembership_iff, le_totalMembership_iff]
    refine ⟨⟨?_, fun i ↦ constraintMembership_nonneg (hd i) x⟩, ⟨?_, fun i ↦ ?_⟩⟩
    · rw [objMembership_eq_max_min_lambda0 hd₀]; exact le_max_left 0 _
    · rw [objMembership_eq_max_min_lambda0 hd₀]
      exact le_trans (le_min (le_of_lt hlt1) (bigLambda_le_lambda0 A b d c v d₀ x))
        (le_max_right 0 _)
    · rw [constraintMembership_eq_max_min_lambdaRow (hd i)]
      exact le_trans (le_min (le_of_lt hlt1) (bigLambda_le_lambdaRow A b d c v d₀ x i))
        (le_max_right 0 _)

/-- Any maximizer $x^\star \in [0, 1]^J$ of $\Lambda$ over $[0, 1]^J$ satisfies
$1 - v \le \Lambda(x^\star)$. -/
lemma one_sub_le_bigLambda_of_isMaxOn {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hd₀ : 0 < d₀) {xStar : J → ℝ}
    (hMax : IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar) :
    1 - v ≤ bigLambda A b d c v d₀ xStar := by
  have hx₀ := (mem_crispFeasibleSet_iff.mp (crispOptSol_mem_crispFeasibleSet hA hb c)).1
  rw [← bigLambda_crispOptSol hA hb hd hv₀ hd₀]
  exact isMaxOn_iff.mp hMax (crispOptSol A b c) hx₀

/-- At any maximizer $x^\star \in [0, 1]^J$ of $\Lambda$ with $v \in (0, 1)$,
$\mu_T(x^\star) = \Lambda(x^\star)$. -/
lemma totalMembership_eq_bigLambda_of_isMaxOn {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ}
    {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) {xStar : J → ℝ}
    (hxStar : xStar ∈ Set.Icc (0 : J → ℝ) 1)
    (hMax : IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar) :
    totalMembership A b d c v d₀ xStar = bigLambda A b d c v d₀ xStar := by
  rw [totalMembership_eq_max_zero_bigLambda hA hb hd hv₀ hd₀ hxStar]
  exact max_eq_right (by linarith [one_sub_le_bigLambda_of_isMaxOn hA hb hd hv₀ hd₀ hMax, hv₁])

/-- Equivalence of maximizing total membership $\mu_T$ and maximizing $\Lambda$ over $[0, 1]^J$ for
$v \in (0, 1)$ and $d_0, d_i > 0$. -/
theorem isMaxOn_totalMembership_iff_isMaxOn_bigLambda {A : Matrix I J ℝ} {b d : I → ℝ}
    {c : J → ℝ} {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) {xStar : J → ℝ}
    (hxStar : xStar ∈ Set.Icc (0 : J → ℝ) 1) :
    IsMaxOn (totalMembership A b d c v d₀) (Set.Icc 0 1) xStar ↔
      IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar := by
  have hx₀ := (mem_crispFeasibleSet_iff.mp (crispOptSol_mem_crispFeasibleSet hA hb c)).1
  constructor
  · intro hMaxT
    have hge : 1 - v ≤ max 0 (bigLambda A b d c v d₀ xStar) := by
      rw [← totalMembership_eq_max_zero_bigLambda hA hb hd hv₀ hd₀ hxStar,
        ← totalMembership_crispOptSol hA hb hd hv₀ hv₁ hd₀]
      exact isMaxOn_iff.mp hMaxT (crispOptSol A b c) hx₀
    have hpos : 0 < bigLambda A b d c v d₀ xStar := by
      by_contra hle0
      rw [max_eq_left (not_lt.mp hle0)] at hge
      linarith [hv₁]
    have heqStar : totalMembership A b d c v d₀ xStar = bigLambda A b d c v d₀ xStar := by
      rw [totalMembership_eq_max_zero_bigLambda hA hb hd hv₀ hd₀ hxStar]
      exact max_eq_right (le_of_lt hpos)
    refine isMaxOn_iff.mpr fun y hy ↦ ?_
    calc
      bigLambda A b d c v d₀ y ≤ max 0 (bigLambda A b d c v d₀ y) := le_max_right 0 _
      _ = totalMembership A b d c v d₀ y :=
        (totalMembership_eq_max_zero_bigLambda hA hb hd hv₀ hd₀ hy).symm
      _ ≤ totalMembership A b d c v d₀ xStar := isMaxOn_iff.mp hMaxT y hy
      _ = bigLambda A b d c v d₀ xStar := heqStar
  · intro hMaxL
    refine isMaxOn_iff.mpr fun y hy ↦ ?_
    rw [totalMembership_eq_max_zero_bigLambda hA hb hd hv₀ hd₀ hy,
      totalMembership_eq_bigLambda_of_isMaxOn hA hb hd hv₀ hv₁ hd₀ hxStar hMaxL]
    exact max_le (by linarith [one_sub_le_bigLambda_of_isMaxOn hA hb hd hv₀ hd₀ hMaxL, hv₁])
      (isMaxOn_iff.mp hMaxL y hy)

/-- At every global maximizer $x^\star \in [0, 1]^J$ of $\Lambda$, the objective term is active:
$\lambda_0(x^\star) = \Lambda(x^\star)$. -/
theorem lambda0_eq_bigLambda_of_isMaxOn {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv : 0 < v) (hd₀ : 0 < d₀) {xStar : J → ℝ} (hxStar : xStar ∈ Set.Icc (0 : J → ℝ) 1)
    (hMax : IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar) :
    lambda0 A b c v d₀ xStar = bigLambda A b d c v d₀ xStar := by
  apply le_antisymm _ (bigLambda_le_lambda0 A b d c v d₀ xStar)
  by_contra hnot
  have hlt : bigLambda A b d c v d₀ xStar < lambda0 A b c v d₀ xStar := not_le.mp hnot
  set x₀ := crispOptSol A b c
  set L := bigLambda A b d c v d₀ xStar
  set α := lambda0 A b c v d₀ x₀
  set β := lambda0 A b c v d₀ xStar
  have hfeas₀ : x₀ ∈ crispFeasibleSet A b := crispOptSol_mem_crispFeasibleSet hA hb c
  have hx₀ : x₀ ∈ Set.Icc (0 : J → ℝ) 1 := (mem_crispFeasibleSet_iff.mp hfeas₀).1
  have hαL : α ≤ L := (lambda0_crispOptSol A b c v hd₀).trans_le
    (one_sub_le_bigLambda_of_isMaxOn hA hb hd hv hd₀ hMax)
  have hL1 : L < 1 := bigLambda_lt_one hA hb hd hv hd₀ hxStar
  have hβα : 0 < β - α := by linarith
  set m := (L + β) / 2
  set t := (m - α) / (β - α)
  have ht0 : 0 < t := div_pos (by dsimp [m]; linarith) hβα
  have h1t : 0 < 1 - t := sub_pos.mpr ((div_lt_one hβα).mpr (by dsimp [m]; linarith))
  set xt : J → ℝ := fun j ↦ (1 - t) * x₀ j + t * xStar j
  have hxt_mem : xt ∈ Set.Icc (0 : J → ℝ) 1 := ⟨fun j ↦ add_nonneg
    (mul_nonneg (le_of_lt h1t) (hx₀.1 j)) (mul_nonneg (le_of_lt ht0) (hxStar.1 j)), fun j ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hx₀.2 j) (le_of_lt h1t)
      have h2 := mul_le_mul_of_nonneg_left (hxStar.2 j) (le_of_lt ht0)
      dsimp only [xt]; linarith⟩
  have hlam0_xt : L < lambda0 A b c v d₀ xt := by
    have hxt_eq : xt = (1 - t) • x₀ + t • xStar := by ext j; simp [xt]
    have haff : lambda0 A b c v d₀ xt = (1 - t) * α + t * β := by
      dsimp only [α, β]
      rw [lambda0_def, lambda0_def, lambda0_def, hxt_eq, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hconv : (1 - t) * α + t * β = m := by
      dsimp only [t]; have hne : β - α ≠ 0 := ne_of_gt hβα; field_simp [hne]; ring
    dsimp only [m] at hconv; linarith
  have hlamRow_xt : ∀ i, L < lambdaRow A b d i xt := fun i ↦ by
    have hmax_le : maxProdRow A xt i ≤ (1 - t) * maxProdRow A x₀ i + t * maxProdRow A xStar i :=
      maxProdRow_le_iff.mpr fun j ↦ by
        have hsplit : A i j * xt j = (1 - t) * (A i j * x₀ j) + t * (A i j * xStar j) := by
          dsimp only [xt]; ring
        rw [hsplit]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (entry_mul_le_maxProdRow A x₀ i j) (le_of_lt h1t))
          (mul_le_mul_of_nonneg_left (entry_mul_le_maxProdRow A xStar i j) (le_of_lt ht0))
    have hinv : 0 < constraintInvTol d i := by
      rw [constraintInvTol_def]; exact one_div_pos.mpr (hd i)
    have hconc : (1 - t) * lambdaRow A b d i x₀ + t * lambdaRow A b d i xStar ≤
        lambdaRow A b d i xt := by
      rw [lambdaRow_def, lambdaRow_def, lambdaRow_def]
      linarith [mul_le_mul_of_nonneg_left hmax_le (le_of_lt hinv)]
    have hlt_part : (1 - t) * L < (1 - t) * lambdaRow A b d i x₀ :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hL1
        (one_le_lambdaRow_of_mem_crispFeasibleSet (hd i) hfeas₀)) h1t
    have hle_part := mul_le_mul_of_nonneg_left (bigLambda_le_lambdaRow A b d c v d₀ xStar i)
      (le_of_lt ht0)
    linarith
  have hgt_big : L < bigLambda A b d c v d₀ xt := by
    rw [bigLambda_def, lt_min_iff, Finset.lt_inf'_iff]; exact ⟨hlam0_xt, fun i _ ↦ hlamRow_xt i⟩
  exact not_lt_of_ge (isMaxOn_iff.mp hMax xt hxt_mem) hgt_big

/-- Every global maximizer $x^\star \in [0, 1]^J$ of $\Lambda$ satisfies $z_0 < c^\top x^\star$. -/
theorem bestTargetObj_lt_dotProduct_of_isMaxOn {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ}
    {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv : 0 < v) (hd₀ : 0 < d₀) {xStar : J → ℝ} (hxStar : xStar ∈ Set.Icc (0 : J → ℝ) 1)
    (hMax : IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar) :
    bestTargetObj A b c v d₀ < c ⬝ᵥ xStar := by
  have hlt1 : lambda0 A b c v d₀ xStar < 1 :=
    (lambda0_eq_bigLambda_of_isMaxOn hA hb hd hv hd₀ hxStar hMax).trans_lt
      (bigLambda_lt_one hA hb hd hv hd₀ hxStar)
  rw [lambda0_def, objBound_def, invTol_def] at hlt1
  have hlin : 1 + bestTargetObj A b c v d₀ / d₀ - 1 / d₀ * (c ⬝ᵥ xStar) =
      1 - (c ⬝ᵥ xStar - bestTargetObj A b c v d₀) / d₀ := by ring
  have hpos : 0 < (c ⬝ᵥ xStar - bestTargetObj A b c v d₀) / d₀ := by linarith
  linarith [(div_pos_iff_of_pos_right hd₀).mp hpos]

/-- Every super-optimum $x$ satisfies $c^\top x < c^\top x^*$. -/
theorem dotProduct_lt_crispOptSol_of_isSuperOptimum {A : Matrix I J ℝ} {b d : I → ℝ}
    {c : J → ℝ} {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) {x : J → ℝ}
    (hSup : IsSuperOptimum A b d c v d₀ x) :
    c ⬝ᵥ x < c ⬝ᵥ crispOptSol A b c := by
  rcases isSuperOptimum_iff.mp hSup with ⟨_, hgt⟩
  rw [totalMembership_crispOptSol hA hb hd hv₀ hv₁ hd₀] at hgt
  have hobj : 1 - v < max 0 (min 1 (lambda0 A b c v d₀ x)) := by
    rw [← objMembership_eq_max_min_lambda0 hd₀]
    exact lt_of_lt_of_le hgt (by rw [totalMembership_def]; exact min_le_left _ _)
  have hmin : 1 - v < min 1 (lambda0 A b c v d₀ x) :=
    (lt_max_iff.mp hobj).resolve_left (by linarith [hv₁])
  have hlam0 : 1 - v < lambda0 A b c v d₀ x := lt_of_lt_of_le hmin (min_le_right 1 _)
  rw [lambda0_eq_one_sub_sub_div hd₀] at hlam0
  by_contra hge
  linarith [div_nonneg (sub_nonneg.mpr (not_lt.mp hge)) (le_of_lt hd₀)]

/-- Every super-optimum $x$ satisfies $c^\top x < z_0 + d_0$. -/
theorem dotProduct_lt_bestTargetObj_add_of_isSuperOptimum {A : Matrix I J ℝ} {b d : I → ℝ}
    {c : J → ℝ} {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) {x : J → ℝ}
    (hSup : IsSuperOptimum A b d c v d₀ x) :
    c ⬝ᵥ x < bestTargetObj A b c v d₀ + d₀ := by
  rw [bestTargetObj_def]
  linarith [dotProduct_lt_crispOptSol_of_isSuperOptimum hA hb hd hv₀ hv₁ hd₀ hSup,
    mul_lt_mul_of_pos_right hv₁ hd₀]

/-- No super-optimum belongs to the crisp feasible region $S(A, b)$. -/
theorem notMem_crispFeasibleSet_of_isSuperOptimum {A : Matrix I J ℝ} {b d : I → ℝ}
    {c : J → ℝ} {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) {x : J → ℝ}
    (hSup : IsSuperOptimum A b d c v d₀ x) : x ∉ crispFeasibleSet A b := fun hfeas ↦
  not_lt_of_ge (isMinOn_iff.mp (crispOptSol_isMinOn hA hb c).2 x hfeas)
    (dotProduct_lt_crispOptSol_of_isSuperOptimum hA hb hd hv₀ hv₁ hd₀ hSup)

/-- Every super-optimum strictly violates at least one crisp max-product inequality. -/
theorem exists_crispViolation_pos_of_isSuperOptimum {A : Matrix I J ℝ} {b d : I → ℝ}
    {c : J → ℝ} {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) {x : J → ℝ}
    (hSup : IsSuperOptimum A b d c v d₀ x) : ∃ i, 0 < crispViolation A b x i := by
  have hx := (isSuperOptimum_iff.mp hSup).1
  have hnot := notMem_crispFeasibleSet_of_isSuperOptimum hA hb hd hv₀ hv₁ hd₀ hSup
  rw [mem_crispFeasibleSet_iff_crispViolation_eq_zero hx] at hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact ⟨i, lt_of_le_of_ne (crispViolation_nonneg A b x i) (Ne.symm hi)⟩

/-- Every super-optimum keeps all crisp violations strictly within $d_i$:
$\mathrm{CCV}(x)_i < d_i$. -/
theorem crispViolation_lt_of_isSuperOptimum {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ}
    {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) {x : J → ℝ}
    (hSup : IsSuperOptimum A b d c v d₀ x) (i : I) : crispViolation A b x i < d i := by
  rcases isSuperOptimum_iff.mp hSup with ⟨_, hgt⟩
  rw [totalMembership_crispOptSol hA hb hd hv₀ hv₁ hd₀] at hgt
  have hle : totalMembership A b d c v d₀ x ≤ constraintMembership A b d i x := by
    rw [totalMembership_def]; exact le_trans (min_le_right _ _) (feasibilityMembership_le A b d x i)
  exact (crispViolation_lt_iff_constraintMembership_pos (hd i)).mpr (by linarith [hv₁])

/-- Every super-optimum has zero fuzzy constraint violation across all rows:
$\mathrm{FCV}(x)_i = 0$. -/
theorem fuzzyViolation_eq_zero_of_isSuperOptimum {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ}
    {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) {x : J → ℝ}
    (hSup : IsSuperOptimum A b d c v d₀ x) (i : I) : fuzzyViolation A b d x i = 0 := by
  have hlt := crispViolation_lt_of_isSuperOptimum hA hb hd hv₀ hv₁ hd₀ hSup i
  rw [crispViolation_def] at hlt
  rw [fuzzyViolation_eq_zero_iff]
  linarith [le_max_right 0 (maxProdRow A x i - b i)]

end EquivalenceAndSuperOptima

section LinearizedEquivalence

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]

/-- Equivalence between the linear constraints $D_i a_{ij} x_j + \lambda \le B_i$ ($j \in J$) and
the nonlinear max-product constraint $D_i (a_i \varphi x) + \lambda \le B_i$ when $d_i > 0$. -/
theorem isLinearizedFeasible_iff_isNonlinearAuxFeasible {A : Matrix I J ℝ} {b d : I → ℝ}
    {c : J → ℝ} {v d₀ : ℝ} (hd : ∀ i, 0 < d i) {x : J → ℝ} {lam : ℝ} :
    IsLinearizedFeasible A b d c v d₀ x lam ↔ IsNonlinearAuxFeasible A b d c v d₀ x lam := by
  rw [isLinearizedFeasible_iff, isNonlinearAuxFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  have hDi : 0 < constraintInvTol d i := by rw [constraintInvTol_def]; exact one_div_pos.mpr (hd i)
  constructor
  · intro hall
    have hmax : maxProdRow A x i ≤ (constraintBound b d i - lam) / constraintInvTol d i :=
      maxProdRow_le_iff.mpr fun j ↦ (le_div_iff₀' hDi).mpr (by linarith [hall j])
    linarith [(le_div_iff₀' hDi).mp hmax]
  · intro hrow j
    linarith [mul_le_mul_of_nonneg_left (entry_mul_le_maxProdRow A x i j) (le_of_lt hDi)]

/-- Global optimality for the linearized programming problem is equivalent to global optimality for
the nonlinear auxiliary max-product problem when $d_i > 0$ for all $i \in I$. -/
theorem isLinearizedOptimal_iff_isNonlinearAuxOptimal {A : Matrix I J ℝ} {b d : I → ℝ}
    {c : J → ℝ} {v d₀ : ℝ} (hd : ∀ i, 0 < d i) {x : J → ℝ} {lam : ℝ} :
    IsLinearizedOptimal A b d c v d₀ x lam ↔ IsNonlinearAuxOptimal A b d c v d₀ x lam := by
  rw [isLinearizedOptimal_iff, isNonlinearAuxOptimal_iff,
    isLinearizedFeasible_iff_isNonlinearAuxFeasible hd]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    imp_congr_left (isLinearizedFeasible_iff_isNonlinearAuxFeasible hd)

end LinearizedEquivalence

private lemma continuous_dotProduct {J : Type*} [Fintype J] (c : J → ℝ) :
    Continuous (fun x : J → ℝ ↦ c ⬝ᵥ x) := by
  classical
  have hsum : ∀ s : Finset J, Continuous (fun x : J → ℝ ↦ ∑ j ∈ s, c j * x j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hj ih =>
      have hfn : (fun x : J → ℝ ↦ ∑ k ∈ insert j s, c k * x k) =
          fun x ↦ c j * x j + ∑ k ∈ s, c k * x k := by
        ext x; exact Finset.sum_insert hj
      rw [hfn]
      exact (continuous_const.mul (continuous_apply j)).add ih
  exact hsum Finset.univ

private lemma continuous_maxProdRow {I J : Type*} [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (i : I) : Continuous (fun x : J → ℝ ↦ maxProdRow A x i) := by
  have hfn : (fun x : J → ℝ ↦ maxProdRow A x i) =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j * x j) := by
    ext x; exact maxProdRow_def A x i
  rw [hfn]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
    continuous_const.mul (continuous_apply j)

private lemma continuous_lambda0 {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) :
    Continuous (lambda0 A b c v d₀) := by
  have hfn : lambda0 A b c v d₀ = fun x ↦ objBound A b c v d₀ - invTol d₀ * (c ⬝ᵥ x) := by
    ext x; exact lambda0_def A b c v d₀ x
  rw [hfn]
  exact continuous_const.sub (continuous_const.mul (continuous_dotProduct c))

private lemma continuous_lambdaRow {I J : Type*} [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (i : I) : Continuous (lambdaRow A b d i) := by
  have hfn : lambdaRow A b d i =
      fun x ↦ constraintBound b d i - constraintInvTol d i * maxProdRow A x i := by
    ext x; exact lambdaRow_def A b d i x
  rw [hfn]
  exact continuous_const.sub (continuous_const.mul (continuous_maxProdRow A i))

private lemma continuous_bigLambda {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) :
    Continuous (bigLambda A b d c v d₀) := by
  have hfn : bigLambda A b d c v d₀ = fun x ↦ min (lambda0 A b c v d₀ x)
      (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ lambdaRow A b d i x)) := by
    ext x; exact bigLambda_def A b d c v d₀ x
  rw [hfn]
  exact (continuous_lambda0 A b c v d₀).min
    (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ continuous_lambdaRow A b d i)

private lemma isCompact_unitCube {J : Type*} : IsCompact (Set.Icc (0 : J → ℝ) 1) := by
  have heq : Set.Icc (0 : J → ℝ) 1 = Set.univ.pi fun _ : J ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_Icc, Set.mem_univ_pi, Pi.le_def, Pi.zero_apply, Pi.one_apply,
      forall_and]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

section GlobalAttainment

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- A pair $(x, \lambda)$ is feasible for the nonlinear auxiliary model if and only if
$x \in [0, 1]^J$ and $\lambda \le \Lambda(x)$. -/
theorem isNonlinearAuxFeasible_iff_le_bigLambda {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ}
    {v d₀ : ℝ} {x : J → ℝ} {lam : ℝ} :
    IsNonlinearAuxFeasible A b d c v d₀ x lam ↔
      x ∈ Set.Icc (0 : J → ℝ) 1 ∧ lam ≤ bigLambda A b d c v d₀ x := by
  rw [isNonlinearAuxFeasible_iff, le_bigLambda_iff, lambda0_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hrows, hobj⟩ ↦ ⟨by linarith, fun i ↦ ?_⟩,
    fun ⟨hobj, hrows⟩ ↦ ⟨fun i ↦ ?_, by linarith⟩⟩
  · rw [lambdaRow_def]; linarith [hrows i]
  · have hi := hrows i; rw [lambdaRow_def] at hi; linarith

/-- A pair $(x^\star, \lambda^\star)$ is globally optimal for the nonlinear auxiliary problem iff
$x^\star$ maximizes $\Lambda$ on $[0, 1]^J$ and $\lambda^\star = \Lambda(x^\star)$. -/
theorem isNonlinearAuxOptimal_iff_isMaxOn_bigLambda {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ}
    {v d₀ : ℝ} {xStar : J → ℝ} {lamStar : ℝ} :
    IsNonlinearAuxOptimal A b d c v d₀ xStar lamStar ↔
      xStar ∈ Set.Icc (0 : J → ℝ) 1 ∧
        IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar ∧
        lamStar = bigLambda A b d c v d₀ xStar := by
  rw [isNonlinearAuxOptimal_iff, isNonlinearAuxFeasible_iff_le_bigLambda]
  constructor
  · rintro ⟨⟨hxStar, hle⟩, hopt⟩
    have hge : ∀ x' ∈ Set.Icc (0 : J → ℝ) 1, bigLambda A b d c v d₀ x' ≤ lamStar := fun x' hx' ↦
      hopt x' (bigLambda A b d c v d₀ x')
        (isNonlinearAuxFeasible_iff_le_bigLambda.mpr ⟨hx', le_rfl⟩)
    have heq : lamStar = bigLambda A b d c v d₀ xStar := le_antisymm hle (hge xStar hxStar)
    exact ⟨hxStar, isMaxOn_iff.mpr fun x' hx' ↦ (hge x' hx').trans_eq heq, heq⟩
  · rintro ⟨hxStar, hMax, rfl⟩
    refine ⟨⟨hxStar, le_rfl⟩, fun x' lam' hfeas' ↦ ?_⟩
    rcases isNonlinearAuxFeasible_iff_le_bigLambda.mp hfeas' with ⟨hx', hlam'⟩
    exact le_trans hlam' (isMaxOn_iff.mp hMax x' hx')

/-- A pair $(x^\star, \lambda^\star)$ is globally optimal for the linearized linear program iff
$x^\star$ maximizes $\Lambda$ on $[0, 1]^J$ and $\lambda^\star = \Lambda(x^\star)$. -/
theorem isLinearizedOptimal_iff_isMaxOn_bigLambda {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ}
    {v d₀ : ℝ} (hd : ∀ i, 0 < d i) {xStar : J → ℝ} {lamStar : ℝ} :
    IsLinearizedOptimal A b d c v d₀ xStar lamStar ↔
      xStar ∈ Set.Icc (0 : J → ℝ) 1 ∧
        IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar ∧
        lamStar = bigLambda A b d c v d₀ xStar :=
  (isLinearizedOptimal_iff_isNonlinearAuxOptimal hd).trans
    isNonlinearAuxOptimal_iff_isMaxOn_bigLambda

/-- Under $v \in (0, 1)$ and $d_0, d_i > 0$, $(x^\star, \lambda^\star)$ is globally optimal for the
linearized linear program iff $x^\star \in [0, 1]^J$ maximizes $\mu_T$ on $[0, 1]^J$ and
$\lambda^\star = \mu_T(x^\star)$. -/
theorem isLinearizedOptimal_iff_isMaxOn_totalMembership {A : Matrix I J ℝ} {b d : I → ℝ}
    {c : J → ℝ} {v d₀ : ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) {xStar : J → ℝ} {lamStar : ℝ} :
    IsLinearizedOptimal A b d c v d₀ xStar lamStar ↔
      xStar ∈ Set.Icc (0 : J → ℝ) 1 ∧
        IsMaxOn (totalMembership A b d c v d₀) (Set.Icc 0 1) xStar ∧
        lamStar = totalMembership A b d c v d₀ xStar := by
  rw [isLinearizedOptimal_iff_isMaxOn_bigLambda hd]
  refine ⟨fun ⟨hxStar, hMaxL, hlam⟩ ↦ ⟨hxStar,
      (isMaxOn_totalMembership_iff_isMaxOn_bigLambda hA hb hd hv₀ hv₁ hd₀ hxStar).mpr hMaxL,
      hlam.trans (totalMembership_eq_bigLambda_of_isMaxOn hA hb hd hv₀ hv₁ hd₀ hxStar hMaxL).symm⟩,
    fun ⟨hxStar, hMaxT, hlam⟩ ↦ ?_⟩
  have hMaxL :=
    (isMaxOn_totalMembership_iff_isMaxOn_bigLambda hA hb hd hv₀ hv₁ hd₀ hxStar).mp hMaxT
  exact ⟨hxStar, hMaxL,
    hlam.trans (totalMembership_eq_bigLambda_of_isMaxOn hA hb hd hv₀ hv₁ hd₀ hxStar hMaxL)⟩

/-- The continuous minimax objective $\Lambda$ attains a global maximum on $[0, 1]^J$. -/
theorem exists_isMaxOn_bigLambda (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) :
    ∃ xStar ∈ Set.Icc (0 : J → ℝ) 1, IsMaxOn (bigLambda A b d c v d₀) (Set.Icc 0 1) xStar :=
  isCompact_unitCube.exists_isMaxOn ⟨0, le_rfl, fun _ ↦ zero_le_one⟩
    (continuous_bigLambda A b d c v d₀).continuousOn

/-- Total membership $\mu_T$ attains a global maximum on $[0, 1]^J$ under $v \in (0, 1)$ and
$d_0, d_i > 0$. -/
theorem exists_isMaxOn_totalMembership {A : Matrix I J ℝ} {b d : I → ℝ} {c : J → ℝ} {v d₀ : ℝ}
    (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (hd : ∀ i, 0 < d i)
    (hv₀ : 0 < v) (hv₁ : v < 1) (hd₀ : 0 < d₀) :
    ∃ xStar ∈ Set.Icc (0 : J → ℝ) 1,
      IsMaxOn (totalMembership A b d c v d₀) (Set.Icc 0 1) xStar := by
  obtain ⟨xStar, hxStar, hMaxL⟩ := exists_isMaxOn_bigLambda A b d c v d₀
  exact ⟨xStar, hxStar,
    (isMaxOn_totalMembership_iff_isMaxOn_bigLambda hA hb hd hv₀ hv₁ hd₀ hxStar).mpr hMaxL⟩

/-- The nonlinear auxiliary problem admits a globally optimal pair $(x^\star, \lambda^\star)$. -/
theorem exists_isNonlinearAuxOptimal (A : Matrix I J ℝ) (b d : I → ℝ) (c : J → ℝ) (v d₀ : ℝ) :
    ∃ xStar lamStar, IsNonlinearAuxOptimal A b d c v d₀ xStar lamStar := by
  obtain ⟨xStar, hxStar, hMax⟩ := exists_isMaxOn_bigLambda A b d c v d₀
  exact ⟨xStar, bigLambda A b d c v d₀ xStar,
    isNonlinearAuxOptimal_iff_isMaxOn_bigLambda.mpr ⟨hxStar, hMax, rfl⟩⟩

/-- When $d_i > 0$ for all $i \in I$, the linearized linear program admits a globally optimal
solution $(x^\star, \lambda^\star)$. -/
theorem exists_isLinearizedOptimal {b d : I → ℝ} (A : Matrix I J ℝ) (c : J → ℝ) (v d₀ : ℝ)
    (hd : ∀ i, 0 < d i) :
    ∃ xStar lamStar, IsLinearizedOptimal A b d c v d₀ xStar lamStar := by
  obtain ⟨xStar, hxStar, hMax⟩ := exists_isMaxOn_bigLambda A b d c v d₀
  exact ⟨xStar, bigLambda A b d c v d₀ xStar,
    (isLinearizedOptimal_iff_isMaxOn_bigLambda hd).mpr ⟨hxStar, hMax, rfl⟩⟩

end GlobalAttainment

end Papers.arxiv_2309_05624
