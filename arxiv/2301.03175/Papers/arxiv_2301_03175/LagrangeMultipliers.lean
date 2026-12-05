module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoyong Gu and Junfeng Yang, "Tight Convergence Rate in Subgradient Norm of the Proximal Point
Algorithm", arXiv:2301.03175 (v1), https://arxiv.org/abs/2301.03175v1. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_03175/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Lagrange Multipliers, Separator Index, and Lagrangian Reduction

This module formalizes the step-size partial sums $\alpha_{i:j}$, the separator index $s$ dividing
cumulative step lengths, the seven nonnegative analytical dual multiplier families for the reduced
performance estimation problem, and the exact function-value cancellation reducing the Lagrangian
upper bound to $1 / \alpha_{1:N}^2 - A_3$ over an arbitrary real inner product space. The
sum-of-squares decompositions certifying $A_3 \ge 0$ and the resulting unit-radius subgradient norm
bound are formalized separately in `Papers/arxiv_2301_03175/SumOfSquares.lean`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2301_03175`:

- **Step-size partial sums**: `stepSum`, `stepSum_of_gt`, `stepSum_self`, `stepSum_pos`,
  `stepSum_pos_of_subinterval`, `stepSum_nonneg`, `stepSum_add_stepSum`, `stepSum_succ_right`,
  `stepSum_eq_add_stepSum_succ`, `stepSum_mono_right`, `stepSum_mono_left`.
- **Separator index**: `IsSeparator`, `IsSeparator.le_numSteps`,
  `existsUnique_isSeparator_mem_Icc`, `existsUnique_isSeparator`, `separator`,
  `separator_mem_Icc`, `isSeparator_separator`, `separator_gt`, `separator_le`,
  `eq_separator_iff`, `eq_separator_iff_of_pos`, `stepSum_gt_of_separator_le`,
  `stepSum_gt_of_separator_le_of_pos`, `stepSum_le_of_lt_separator`.
- **Analytical Lagrange multipliers**: `multInit`, `multOptBefore`, `multAdjBefore`,
  `multOptSep`, `multAdjDownAfter`, `multAdjUpAfter`, `multFinal`, together with their
  nonnegativity theorems on their active index ranges.
- **Lagrangian reduction**: `lagrangianA1`, `lagrangianA2`, `lagrangianA3`, `lagrangianA4`,
  `sum_Icc_sub_eq`, `lagrangian_rhs_eq_inv_sq_sub_lagrangianA3`,
  `norm_sub_div_sq_le_lagrangian_rhs`, `norm_sub_div_sq_le_inv_stepSum_sq_sub_lagrangianA3`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.03175v1`, Sections 3–4):
- Equation (3.1): `Papers.arxiv_2301_03175.stepSum` and
  interval-splitting lemmas.
- Subsection 3.1, Definition 3.1:
  `Papers.arxiv_2301_03175.IsSeparator`, `Papers.arxiv_2301_03175.separator`,
  `Papers.arxiv_2301_03175.existsUnique_isSeparator_mem_Icc`,
  `Papers.arxiv_2301_03175.existsUnique_isSeparator`,
  `Papers.arxiv_2301_03175.stepSum_gt_of_separator_le`,
  `Papers.arxiv_2301_03175.stepSum_le_of_lt_separator`.
- Subsection 3.1, analytical dual multipliers and nonnegativity:
  `Papers.arxiv_2301_03175.multInit` through `Papers.arxiv_2301_03175.multFinal` and their
  `*_nonneg` theorems.
- Section 4, Equation (4.1) and Equation (4.2):
  `Papers.arxiv_2301_03175.lagrangianA1`, `Papers.arxiv_2301_03175.lagrangianA2`,
  `Papers.arxiv_2301_03175.lagrangianA3`, `Papers.arxiv_2301_03175.lagrangianA4`,
  `Papers.arxiv_2301_03175.lagrangian_rhs_eq_inv_sq_sub_lagrangianA3`,
  `Papers.arxiv_2301_03175.norm_sub_div_sq_le_lagrangian_rhs`,
  `Papers.arxiv_2301_03175.norm_sub_div_sq_le_inv_stepSum_sq_sub_lagrangianA3`.
-/

public section

namespace Papers.arxiv_2301_03175

open scoped InnerProductSpace

/-! ### Step-size partial sums -/

section StepSum

/-- Sum $\alpha_{i:j} = \sum_{k=i}^j \alpha_k$ of step sizes over the closed integer interval
$[i, j]$, evaluating to $0$ when $j < i$. -/
def stepSum (α : ℕ → ℝ) (i j : ℕ) : ℝ := ∑ k ∈ Finset.Icc i j, α k
theorem stepSum_def (α : ℕ → ℝ) (i j : ℕ) : stepSum α i j = ∑ k ∈ Finset.Icc i j, α k := by rfl

@[simp, grind =] theorem stepSum_of_gt {α : ℕ → ℝ} {i j : ℕ} (h : j < i) : stepSum α i j = 0 := by
  rw [stepSum_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

@[simp, grind =] theorem stepSum_self (α : ℕ → ℝ) (i : ℕ) : stepSum α i i = α i := by
  rw [stepSum_def, Finset.Icc_self, Finset.sum_singleton]

/-- Strict positivity of `stepSum α i j` when $i \le j$ and all terms on $[i, j]$ are positive. -/
theorem stepSum_pos {α : ℕ → ℝ} {i j : ℕ} (hij : i ≤ j) (hα : ∀ k ∈ Finset.Icc i j, 0 < α k) :
    0 < stepSum α i j := by
  rw [stepSum_def]; exact Finset.sum_pos hα ⟨i, Finset.left_mem_Icc.mpr hij⟩

/-- Strict positivity of `stepSum α i j` on a nonempty subinterval $[i, j] \subseteq [1, N]$ when
all step sizes on $[1, N]$ are positive. -/
theorem stepSum_pos_of_subinterval {α : ℕ → ℝ} {N i j : ℕ}
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ N) :
    0 < stepSum α i j :=
  stepSum_pos hij (fun k hk ↦ hα k (by simp only [Finset.mem_Icc] at hk ⊢; omega))

/-- Nonnegativity of `stepSum α i j` when all terms on $[i, j]$ are nonnegative. -/
theorem stepSum_nonneg {α : ℕ → ℝ} {i j : ℕ} (hα : ∀ k ∈ Finset.Icc i j, 0 ≤ α k) :
    0 ≤ stepSum α i j := by
  rw [stepSum_def]; exact Finset.sum_nonneg hα

/-- Interval-splitting identity $\alpha_{i:k} + \alpha_{k+1:j} = \alpha_{i:j}$ for $i \le k + 1$
and $k \le j$. -/
theorem stepSum_add_stepSum {α : ℕ → ℝ} {i k j : ℕ} (hik : i ≤ k + 1) (hkj : k ≤ j) :
    stepSum α i k + stepSum α (k + 1) j = stepSum α i j := by
  rw [stepSum_def, stepSum_def, stepSum_def, ← Finset.sum_union]
  · congr 1; ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  · rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega

/-- Right-endpoint recurrence $\alpha_{i:j+1} = \alpha_{i:j} + \alpha_{j+1}$ for $i \le j + 1$. -/
theorem stepSum_succ_right {α : ℕ → ℝ} {i j : ℕ} (h : i ≤ j + 1) :
    stepSum α i (j + 1) = stepSum α i j + α (j + 1) := by
  rw [← stepSum_add_stepSum h (Nat.le_succ j), stepSum_self]

/-- Left-endpoint recurrence $\alpha_{i:j} = \alpha_i + \alpha_{i+1:j}$ for $i \le j$. -/
theorem stepSum_eq_add_stepSum_succ {α : ℕ → ℝ} {i j : ℕ} (h : i ≤ j) :
    stepSum α i j = α i + stepSum α (i + 1) j := by
  rw [← stepSum_add_stepSum (Nat.le_succ i) h, stepSum_self]

/-- Monotonicity of `stepSum` in the upper endpoint under nonnegativity on $[i, j_2]$. -/
theorem stepSum_mono_right {α : ℕ → ℝ} {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (hα : ∀ k ∈ Finset.Icc i j₂, 0 ≤ α k) :
    stepSum α i j₁ ≤ stepSum α i j₂ := by
  rw [stepSum_def, stepSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k hk _ ↦ hα k hk)
  simp only [Finset.mem_Icc] at hk ⊢; omega

/-- Antitonicity of `stepSum` in the lower endpoint under nonnegativity on $[i_1, j]$. -/
theorem stepSum_mono_left {α : ℕ → ℝ} {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂)
    (hα : ∀ k ∈ Finset.Icc i₁ j, 0 ≤ α k) :
    stepSum α i₂ j ≤ stepSum α i₁ j := by
  rw [stepSum_def, stepSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k hk _ ↦ hα k hk)
  simp only [Finset.mem_Icc] at hk ⊢; omega

end StepSum

/-! ### Separator index -/

section Separator

/-- Predicate characterizing $s \ge 1$ as the separator of step sizes $\alpha$ over horizon $N$:
$\alpha_{s+1:N} < \alpha_{1:s}$ and $\alpha_{1:s-1} \le \alpha_{s:N}$. -/
def IsSeparator (α : ℕ → ℝ) (N s : ℕ) : Prop :=
  1 ≤ s ∧ stepSum α (s + 1) N < stepSum α 1 s ∧ stepSum α 1 (s - 1) ≤ stepSum α s N

theorem isSeparator_def (α : ℕ → ℝ) (N s : ℕ) :
    IsSeparator α N s =
      (1 ≤ s ∧ stepSum α (s + 1) N < stepSum α 1 s ∧ stepSum α 1 (s - 1) ≤ stepSum α s N) := by
  rfl

@[simp, grind =]
theorem isSeparator_iff {α : ℕ → ℝ} {N s : ℕ} :
    IsSeparator α N s ↔
      1 ≤ s ∧ stepSum α (s + 1) N < stepSum α 1 s ∧ stepSum α 1 (s - 1) ≤ stepSum α s N :=
  Iff.rfl

/-- Any separator $s$ of a globally positive step-size sequence over horizon $N \ge 1$ satisfies
$s \le N$. -/
theorem IsSeparator.le_numSteps {α : ℕ → ℝ} {N s : ℕ} (hs : IsSeparator α N s) (hN : 1 ≤ N)
    (hα : ∀ k, 1 ≤ k → 0 < α k) :
    s ≤ N := by
  by_contra! hlt
  have hzero : stepSum α s N = 0 := stepSum_of_gt hlt
  have hpos : 0 < stepSum α 1 (s - 1) := by
    refine stepSum_pos (by omega) (fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk
    exact hα k hk.1
  linarith [hs.2.2]

private lemma isSeparator_le_of_mem_Icc {α : ℕ → ℝ} {N s₁ s₂ : ℕ}
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hs₁M : s₁ ∈ Finset.Icc 1 N) (hs₂M : s₂ ∈ Finset.Icc 1 N)
    (hs₁ : IsSeparator α N s₁) (hs₂ : IsSeparator α N s₂) :
    s₁ ≤ s₂ := by
  by_contra! hgt
  have hnonneg : ∀ k ∈ Finset.Icc 1 N, 0 ≤ α k := fun k hk ↦ (hα k hk).le
  simp only [Finset.mem_Icc] at hs₁M hs₂M
  have h1 : stepSum α 1 s₂ ≤ stepSum α 1 (s₁ - 1) :=
    stepSum_mono_right (by omega) (fun k hk ↦ hnonneg k (by
      simp only [Finset.mem_Icc] at hk ⊢; omega))
  have h2 : stepSum α s₁ N ≤ stepSum α (s₂ + 1) N :=
    stepSum_mono_left (by omega) (fun k hk ↦ hnonneg k (by
      simp only [Finset.mem_Icc] at hk ⊢; omega))
  linarith [hs₂.2.1, hs₁.2.2]

private lemma isSeparator_unique_on_Icc {α : ℕ → ℝ} {N s₁ s₂ : ℕ}
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hs₁M : s₁ ∈ Finset.Icc 1 N) (hs₂M : s₂ ∈ Finset.Icc 1 N)
    (hs₁ : IsSeparator α N s₁) (hs₂ : IsSeparator α N s₂) :
    s₁ = s₂ :=
  le_antisymm (isSeparator_le_of_mem_Icc hα hs₁M hs₂M hs₁ hs₂)
    (isSeparator_le_of_mem_Icc hα hs₂M hs₁M hs₂ hs₁)

/-- The separator index of step sizes $\alpha$ over horizon $N$, defined as the least
$i \in [1, N]$ satisfying $\alpha_{i+1:N} < \alpha_{1:i}$ (defaulting to $1$ when empty). -/
noncomputable def separator (α : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical
  exact if h : ({i ∈ Finset.Icc 1 N | stepSum α (i + 1) N < stepSum α 1 i}).Nonempty then
    ({i ∈ Finset.Icc 1 N | stepSum α (i + 1) N < stepSum α 1 i}).min' h
  else 1

theorem separator_def (α : ℕ → ℝ) (N : ℕ) :
    separator α N = by
      classical
      exact if h : ({i ∈ Finset.Icc 1 N | stepSum α (i + 1) N < stepSum α 1 i}).Nonempty then
        ({i ∈ Finset.Icc 1 N | stepSum α (i + 1) N < stepSum α 1 i}).min' h
      else 1 := by
  rfl

private lemma separator_mem_filter {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    separator α N ∈ Finset.Icc 1 N ∧
      stepSum α (separator α N + 1) N < stepSum α 1 (separator α N) ∧
      ∀ j ∈ Finset.Icc 1 N, stepSum α (j + 1) N < stepSum α 1 j → separator α N ≤ j := by
  classical
  have hne : ({i ∈ Finset.Icc 1 N | stepSum α (i + 1) N < stepSum α 1 i}).Nonempty := by
    refine ⟨N, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hN, le_rfl⟩, by rw [stepSum_of_gt (Nat.lt_succ_self N)]; exact stepSum_pos hN hα⟩
  have hsep : separator α N =
      ({i ∈ Finset.Icc 1 N | stepSum α (i + 1) N < stepSum α 1 i}).min' hne := by
    rw [separator_def]; simp only [hne, ↓reduceDIte]
  have hmem := Finset.min'_mem _ hne
  rw [← hsep] at hmem
  simp only [Finset.mem_filter] at hmem
  refine ⟨hmem.1, hmem.2, fun j hj1 hj2 ↦ ?_⟩
  rw [hsep]; exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj1, hj2⟩)

/-- For $N \ge 1$ and positive step sizes on $[1, N]$, the separator lies in $[1, N]$. -/
theorem separator_mem_Icc {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    separator α N ∈ Finset.Icc 1 N :=
  (separator_mem_filter hN hα).1

/-- Strict inequality $\alpha_{s+1:N} < \alpha_{1:s}$ at $s = \mathrm{separator}(\alpha, N)$. -/
theorem separator_gt {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    stepSum α (separator α N + 1) N < stepSum α 1 (separator α N) :=
  (separator_mem_filter hN hα).2.1

/-- For every $i < \mathrm{separator}(\alpha, N)$, the prefix sum $\alpha_{1:i}$ is at most the
suffix sum $\alpha_{i+1:N}$. -/
theorem stepSum_le_of_lt_separator {α : ℕ → ℝ} {N i : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hi : i < separator α N) :
    stepSum α 1 i ≤ stepSum α (i + 1) N := by
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [stepSum_of_gt (by omega)]; exact stepSum_nonneg (fun k hk ↦ (hα k hk).le)
  · obtain ⟨hsM, _, hmin⟩ := separator_mem_filter hN hα
    simp only [Finset.mem_Icc] at hsM
    by_contra! hlt
    have hle := hmin i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hlt
    omega

/-- Lower separator inequality $\alpha_{1:s-1} \le \alpha_{s:N}$ at
$s = \mathrm{separator}(\alpha, N)$. -/
theorem separator_le {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    stepSum α 1 (separator α N - 1) ≤ stepSum α (separator α N) N := by
  have hsM := Finset.mem_Icc.mp (separator_mem_Icc hN hα)
  have h := stepSum_le_of_lt_separator hN hα (i := separator α N - 1) (by omega)
  rwa [Nat.sub_add_cancel hsM.1] at h

/-- For $N \ge 1$ and positive step sizes on $[1, N]$, `separator α N` satisfies `IsSeparator`. -/
theorem isSeparator_separator {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    IsSeparator α N (separator α N) :=
  ⟨(Finset.mem_Icc.mp (separator_mem_Icc hN hα)).1, separator_gt hN hα, separator_le hN hα⟩

/-- Existence and uniqueness of a separator in $[1, N]$ for positive step sizes on $[1, N]$. -/
theorem existsUnique_isSeparator_mem_Icc {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    ∃! s, s ∈ Finset.Icc 1 N ∧ IsSeparator α N s := by
  refine ⟨separator α N, ⟨separator_mem_Icc hN hα, isSeparator_separator hN hα⟩, ?_⟩
  rintro s ⟨hsM, hs⟩
  exact isSeparator_unique_on_Icc hα hsM (separator_mem_Icc hN hα) hs (isSeparator_separator hN hα)

/-- Existence and uniqueness of a separator in $\mathbb{N}$ for a positive step-size sequence. -/
theorem existsUnique_isSeparator {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k, 1 ≤ k → 0 < α k) :
    ∃! s, IsSeparator α N s := by
  have hαIcc : ∀ k ∈ Finset.Icc 1 N, 0 < α k := fun k hk ↦ hα k (Finset.mem_Icc.mp hk).1
  refine ⟨separator α N, isSeparator_separator hN hαIcc, fun s hs ↦ ?_⟩
  have hsM : s ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hs.1, hs.le_numSteps hN hα⟩
  exact isSeparator_unique_on_Icc hαIcc hsM (separator_mem_Icc hN hαIcc)
    hs (isSeparator_separator hN hαIcc)

/-- Characterization of `separator α N` among indices $s \le N$. -/
theorem eq_separator_iff {α : ℕ → ℝ} {N s : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hsN : s ≤ N) :
    s = separator α N ↔ IsSeparator α N s := by
  refine ⟨fun h ↦ h ▸ isSeparator_separator hN hα, fun hs ↦ ?_⟩
  exact isSeparator_unique_on_Icc hα (Finset.mem_Icc.mpr ⟨hs.1, hsN⟩)
    (separator_mem_Icc hN hα) hs (isSeparator_separator hN hα)

/-- Characterization of `separator α N` over all $s \in \mathbb{N}$ when $\alpha_k > 0$ for all
$k \ge 1$. -/
theorem eq_separator_iff_of_pos {α : ℕ → ℝ} {N s : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k, 1 ≤ k → 0 < α k) :
    s = separator α N ↔ IsSeparator α N s := by
  have hαIcc : ∀ k ∈ Finset.Icc 1 N, 0 < α k := fun k hk ↦ hα k (Finset.mem_Icc.mp hk).1
  exact ⟨fun h ↦ h ▸ isSeparator_separator hN hαIcc,
    fun hs ↦ (eq_separator_iff hN hαIcc (hs.le_numSteps hN hα)).mpr hs⟩

/-- For every $i \in [\mathrm{separator}(\alpha, N), N]$, the prefix sum $\alpha_{1:i}$ strictly
exceeds the suffix sum $\alpha_{i+1:N}$. -/
theorem stepSum_gt_of_separator_le {α : ℕ → ℝ} {N i : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hsi : separator α N ≤ i) (hiN : i ≤ N) :
    stepSum α (i + 1) N < stepSum α 1 i := by
  have hnonneg : ∀ k ∈ Finset.Icc 1 N, 0 ≤ α k := fun k hk ↦ (hα k hk).le
  have hsM := Finset.mem_Icc.mp (separator_mem_Icc hN hα)
  have h1 : stepSum α (i + 1) N ≤ stepSum α (separator α N + 1) N :=
    stepSum_mono_left (by omega) (fun k hk ↦ hnonneg k (by
      simp only [Finset.mem_Icc] at hk ⊢; omega))
  have h2 : stepSum α 1 (separator α N) ≤ stepSum α 1 i :=
    stepSum_mono_right hsi (fun k hk ↦ hnonneg k (by
      simp only [Finset.mem_Icc] at hk ⊢; omega))
  linarith [separator_gt hN hα]

/-- For a globally positive step-size sequence and every $i \ge \mathrm{separator}(\alpha, N)$,
$\alpha_{i+1:N} < \alpha_{1:i}$. -/
theorem stepSum_gt_of_separator_le_of_pos {α : ℕ → ℝ} {N i : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k, 1 ≤ k → 0 < α k) (hsi : separator α N ≤ i) :
    stepSum α (i + 1) N < stepSum α 1 i := by
  have hαIcc : ∀ k ∈ Finset.Icc 1 N, 0 < α k := fun k hk ↦ hα k (Finset.mem_Icc.mp hk).1
  rcases le_or_gt i N with hiN | hgt
  · exact stepSum_gt_of_separator_le hN hαIcc hsi hiN
  · rw [stepSum_of_gt (by omega)]
    have hs1 := (Finset.mem_Icc.mp (separator_mem_Icc hN hαIcc)).1
    exact stepSum_pos (by omega) (fun k hk ↦ hα k (Finset.mem_Icc.mp hk).1)

end Separator

/-! ### Analytical Lagrange multipliers and nonnegativity -/

section Multipliers

/-- Lagrange multiplier $1 / \alpha_{1:N}^2$ associated with $\|x_0\|^2 \le 1$. -/
noncomputable def multInit (α : ℕ → ℝ) (N : ℕ) : ℝ := 1 / (stepSum α 1 N) ^ 2
theorem multInit_def (α : ℕ → ℝ) (N : ℕ) : multInit α N = 1 / (stepSum α 1 N) ^ 2 := by rfl

/-- Lagrange multiplier $2 \alpha_i / (\alpha_{i:N} \alpha_{i+1:N})$ associated with
$f_i + \langle \alpha_i^{-1}(x_{i-1} - x_i), -x_i \rangle \le 0$ for $1 \le i \le s - 1$. -/
noncomputable def multOptBefore (α : ℕ → ℝ) (N i : ℕ) : ℝ :=
  2 * α i / (stepSum α i N * stepSum α (i + 1) N)
theorem multOptBefore_def (α : ℕ → ℝ) (N i : ℕ) :
    multOptBefore α N i = 2 * α i / (stepSum α i N * stepSum α (i + 1) N) := by rfl

/-- Lagrange multiplier $2 \alpha_{1:i} / (\alpha_{1:N} \alpha_{i+1:N})$ associated with
$f_{i+1} + \langle \alpha_{i+1}^{-1}(x_i - x_{i+1}), x_i - x_{i+1} \rangle \le f_i$ for
$1 \le i \le s - 1$. -/
noncomputable def multAdjBefore (α : ℕ → ℝ) (N i : ℕ) : ℝ :=
  2 * stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N)
theorem multAdjBefore_def (α : ℕ → ℝ) (N i : ℕ) :
    multAdjBefore α N i = 2 * stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N) := by rfl

/-- Lagrange multiplier $2 (\alpha_{s:N} - \alpha_{1:s-1}) / (\alpha_{1:N} \alpha_{s:N})$ at the
separator $s = \mathrm{separator}(\alpha, N)$. -/
noncomputable def multOptSep (α : ℕ → ℝ) (N : ℕ) : ℝ :=
  2 * (stepSum α (separator α N) N - stepSum α 1 (separator α N - 1)) /
    (stepSum α 1 N * stepSum α (separator α N) N)
theorem multOptSep_def (α : ℕ → ℝ) (N : ℕ) :
    multOptSep α N = 2 * (stepSum α (separator α N) N - stepSum α 1 (separator α N - 1)) /
      (stepSum α 1 N * stepSum α (separator α N) N) := by rfl

/-- Lagrange multiplier $2 (\alpha_{1:i} - \alpha_{i+2:N}) / (\alpha_{1:N} \alpha_{i+1})$ associated
with $f_{i+1} + \langle \alpha_{i+1}^{-1}(x_i - x_{i+1}), x_i - x_{i+1} \rangle \le f_i$ for
$s \le i \le N - 1$. -/
noncomputable def multAdjDownAfter (α : ℕ → ℝ) (N i : ℕ) : ℝ :=
  2 * (stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1))
theorem multAdjDownAfter_def (α : ℕ → ℝ) (N i : ℕ) :
    multAdjDownAfter α N i =
      2 * (stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) := by rfl

/-- Lagrange multiplier $2 (\alpha_{1:i} - \alpha_{i+1:N}) / (\alpha_{1:N} \alpha_{i+1})$ associated
with $f_i + \langle \alpha_i^{-1}(x_{i-1} - x_i), x_{i+1} - x_i \rangle \le f_{i+1}$ for
$s \le i \le N - 1$. -/
noncomputable def multAdjUpAfter (α : ℕ → ℝ) (N i : ℕ) : ℝ :=
  2 * (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1))
theorem multAdjUpAfter_def (α : ℕ → ℝ) (N i : ℕ) :
    multAdjUpAfter α N i =
      2 * (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) := by rfl

/-- Lagrange multiplier $2 / \alpha_{1:N}$ associated with $f_N \ge 0$. -/
noncomputable def multFinal (α : ℕ → ℝ) (N : ℕ) : ℝ := 2 / stepSum α 1 N
theorem multFinal_def (α : ℕ → ℝ) (N : ℕ) : multFinal α N = 2 / stepSum α 1 N := by rfl

/-- Nonnegativity of the initial-radius multiplier `multInit α N`. -/
theorem multInit_nonneg (α : ℕ → ℝ) (N : ℕ) : 0 ≤ multInit α N := by
  rw [multInit_def]; positivity

/-- Strict positivity of `multInit α N` for $N \ge 1$ and positive step sizes on $[1, N]$. -/
theorem multInit_pos {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    0 < multInit α N := by
  rw [multInit_def]; have hsum : 0 < stepSum α 1 N := stepSum_pos hN hα; positivity

/-- Nonnegativity of `multOptBefore α N i` for $1 \le i \le \mathrm{separator}(\alpha, N) - 1$. -/
theorem multOptBefore_nonneg {α : ℕ → ℝ} {N i : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hi1 : 1 ≤ i) (his : i ≤ separator α N - 1) :
    0 ≤ multOptBefore α N i := by
  have hsM := Finset.mem_Icc.mp (separator_mem_Icc hN hα)
  have hαi : 0 < α i := hα i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
  have hs1 : 0 < stepSum α i N := stepSum_pos_of_subinterval hα hi1 (by omega) le_rfl
  have hs2 : 0 < stepSum α (i + 1) N := stepSum_pos_of_subinterval hα (by omega) (by omega) le_rfl
  rw [multOptBefore_def]; positivity

/-- Nonnegativity of `multAdjBefore α N i` for $1 \le i \le \mathrm{separator}(\alpha, N) - 1$. -/
theorem multAdjBefore_nonneg {α : ℕ → ℝ} {N i : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hi1 : 1 ≤ i) (his : i ≤ separator α N - 1) :
    0 ≤ multAdjBefore α N i := by
  have hsM := Finset.mem_Icc.mp (separator_mem_Icc hN hα)
  have hs0 : 0 < stepSum α 1 i := stepSum_pos_of_subinterval hα le_rfl hi1 (by omega)
  have hs1 : 0 < stepSum α 1 N := stepSum_pos hN hα
  have hs2 : 0 < stepSum α (i + 1) N := stepSum_pos_of_subinterval hα (by omega) (by omega) le_rfl
  rw [multAdjBefore_def]; positivity

/-- Nonnegativity of the separator multiplier `multOptSep α N`. -/
theorem multOptSep_nonneg {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    0 ≤ multOptSep α N := by
  have hsM := Finset.mem_Icc.mp (separator_mem_Icc hN hα)
  have hnum : 0 ≤ stepSum α (separator α N) N - stepSum α 1 (separator α N - 1) :=
    sub_nonneg.mpr (separator_le hN hα)
  have hs1 : 0 < stepSum α 1 N := stepSum_pos hN hα
  have hs2 : 0 < stepSum α (separator α N) N := stepSum_pos_of_subinterval hα hsM.1 hsM.2 le_rfl
  rw [multOptSep_def]; positivity

/-- Nonnegativity of `multAdjDownAfter α N i` for
$\mathrm{separator}(\alpha, N) \le i \le N - 1$. -/
theorem multAdjDownAfter_nonneg {α : ℕ → ℝ} {N i : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hsi : separator α N ≤ i) (hiN : i ≤ N - 1) :
    0 ≤ multAdjDownAfter α N i := by
  have hsM := Finset.mem_Icc.mp (separator_mem_Icc hN hα)
  have hgt : stepSum α (i + 1) N < stepSum α 1 i :=
    stepSum_gt_of_separator_le hN hα hsi (by omega)
  have hle : stepSum α (i + 2) N ≤ stepSum α (i + 1) N :=
    stepSum_mono_left (Nat.le_succ _) (fun k hk ↦ (hα k (by
      simp only [Finset.mem_Icc] at hk ⊢; omega)).le)
  have hnum : 0 ≤ stepSum α 1 i - stepSum α (i + 2) N := by linarith
  have hs1 : 0 < stepSum α 1 N := stepSum_pos hN hα
  have hαi : 0 < α (i + 1) := hα (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [multAdjDownAfter_def]; positivity

/-- Nonnegativity of `multAdjUpAfter α N i` for $\mathrm{separator}(\alpha, N) \le i \le N - 1$. -/
theorem multAdjUpAfter_nonneg {α : ℕ → ℝ} {N i : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hsi : separator α N ≤ i) (hiN : i ≤ N - 1) :
    0 ≤ multAdjUpAfter α N i := by
  have hsM := Finset.mem_Icc.mp (separator_mem_Icc hN hα)
  have hgt : stepSum α (i + 1) N < stepSum α 1 i :=
    stepSum_gt_of_separator_le hN hα hsi (by omega)
  have hnum : 0 ≤ stepSum α 1 i - stepSum α (i + 1) N := by linarith
  have hs1 : 0 < stepSum α 1 N := stepSum_pos hN hα
  have hαi : 0 < α (i + 1) := hα (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [multAdjUpAfter_def]; positivity

/-- Nonnegativity of `multFinal α N` for $N \ge 1$ and positive step sizes on $[1, N]$. -/
theorem multFinal_nonneg {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    0 ≤ multFinal α N := by
  have hs1 : 0 < stepSum α 1 N := stepSum_pos hN hα
  rw [multFinal_def]; positivity

end Multipliers

/-! ### Lagrangian quantities and function-value cancellation -/

section Lagrangian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pre-separator weighted interpolation sum $A_1$ over $1 \le i \le s - 1$, where
$s = \mathrm{separator}(\alpha, N)$. -/
noncomputable def lagrangianA1 (α : ℕ → ℝ) (N : ℕ) (fVal : ℕ → ℝ) (x : ℕ → H) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (separator α N - 1),
    (2 * α i / (stepSum α i N * stepSum α (i + 1) N) *
        (fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ) +
      2 * stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N) *
        (fVal (i + 1) - fVal i + ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ))

theorem lagrangianA1_def (α : ℕ → ℝ) (N : ℕ) (fVal : ℕ → ℝ) (x : ℕ → H) :
    lagrangianA1 α N fVal x =
      ∑ i ∈ Finset.Icc 1 (separator α N - 1),
        (2 * α i / (stepSum α i N * stepSum α (i + 1) N) *
            (fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ) +
          2 * stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N) *
            (fVal (i + 1) - fVal i +
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ)) := by
  rfl

/-- Post-separator weighted interpolation sum $A_2$ over $s \le i \le N - 1$, where
$s = \mathrm{separator}(\alpha, N)$. -/
noncomputable def lagrangianA2 (α : ℕ → ℝ) (N : ℕ) (fVal : ℕ → ℝ) (x : ℕ → H) : ℝ :=
  ∑ i ∈ Finset.Icc (separator α N) (N - 1),
    (2 * (stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
        (fVal (i + 1) - fVal i + ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ) +
      2 * (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
        (fVal i - fVal (i + 1) + ⟪(α i)⁻¹ • (x (i - 1) - x i), x (i + 1) - x i⟫_ℝ))

theorem lagrangianA2_def (α : ℕ → ℝ) (N : ℕ) (fVal : ℕ → ℝ) (x : ℕ → H) :
    lagrangianA2 α N fVal x =
      ∑ i ∈ Finset.Icc (separator α N) (N - 1),
        (2 * (stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
            (fVal (i + 1) - fVal i +
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ) +
          2 * (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
            (fVal i - fVal (i + 1) + ⟪(α i)⁻¹ • (x (i - 1) - x i), x (i + 1) - x i⟫_ℝ)) := by
  rfl

/-- Pure iterate quadratic form $A_3$ remaining after exact cancellation of $f_1, \dots, f_N$ in
the Lagrangian upper bound. -/
noncomputable def lagrangianA3 (α : ℕ → ℝ) (N : ℕ) (x : ℕ → H) : ℝ :=
  -‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 +
    1 / (stepSum α 1 N) ^ 2 * ‖x 0‖ ^ 2 +
    2 * (stepSum α (separator α N) N - stepSum α 1 (separator α N - 1)) /
      (stepSum α 1 N * stepSum α (separator α N) N) *
      ⟪(α (separator α N))⁻¹ • (x (separator α N - 1) - x (separator α N)),
        -x (separator α N)⟫_ℝ +
    2 * ∑ i ∈ Finset.Icc 1 (separator α N - 1),
      (α i / (stepSum α i N * stepSum α (i + 1) N) *
          ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ +
        stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N) *
          ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ) +
    2 * ∑ i ∈ Finset.Icc (separator α N) (N - 1),
      ((stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
          ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ +
        (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
          ⟪(α i)⁻¹ • (x (i - 1) - x i), x (i + 1) - x i⟫_ℝ)

theorem lagrangianA3_def (α : ℕ → ℝ) (N : ℕ) (x : ℕ → H) :
    lagrangianA3 α N x =
      -‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 +
        1 / (stepSum α 1 N) ^ 2 * ‖x 0‖ ^ 2 +
        2 * (stepSum α (separator α N) N - stepSum α 1 (separator α N - 1)) /
          (stepSum α 1 N * stepSum α (separator α N) N) *
          ⟪(α (separator α N))⁻¹ • (x (separator α N - 1) - x (separator α N)),
            -x (separator α N)⟫_ℝ +
        2 * ∑ i ∈ Finset.Icc 1 (separator α N - 1),
          (α i / (stepSum α i N * stepSum α (i + 1) N) *
              ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ +
            stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N) *
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ) +
        2 * ∑ i ∈ Finset.Icc (separator α N) (N - 1),
          ((stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ +
            (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
              ⟪(α i)⁻¹ • (x (i - 1) - x i), x (i + 1) - x i⟫_ℝ) := by
  rfl

/-- Auxiliary squared-norm quantity $A_4$ coupling $x_{s-1}, x_s, x_{s+1}$ in the interior
separator case $2 \le s \le N - 1$. -/
noncomputable def lagrangianA4 (α : ℕ → ℝ) (N s : ℕ) (x : ℕ → H) : ℝ :=
  ‖(stepSum α s N)⁻¹ • x (s - 1) -
    ((α (s + 1) * stepSum α 1 N + stepSum α s N * (stepSum α 1 s - stepSum α (s + 1) N)) /
      (α (s + 1) * (α s * stepSum α 1 N + 2 * stepSum α 1 (s - 1) * stepSum α (s + 1) N))) • x s +
    (stepSum α s N * (stepSum α 1 s - stepSum α (s + 1) N) /
      (α (s + 1) * (α s * stepSum α 1 N + 2 * stepSum α 1 (s - 1) * stepSum α (s + 1) N))) •
      x (s + 1)‖ ^ 2

theorem lagrangianA4_def (α : ℕ → ℝ) (N s : ℕ) (x : ℕ → H) :
    lagrangianA4 α N s x =
      ‖(stepSum α s N)⁻¹ • x (s - 1) -
        ((α (s + 1) * stepSum α 1 N + stepSum α s N * (stepSum α 1 s - stepSum α (s + 1) N)) /
          (α (s + 1) *
            (α s * stepSum α 1 N + 2 * stepSum α 1 (s - 1) * stepSum α (s + 1) N))) • x s +
        (stepSum α s N * (stepSum α 1 s - stepSum α (s + 1) N) /
          (α (s + 1) *
            (α s * stepSum α 1 N + 2 * stepSum α 1 (s - 1) * stepSum α (s + 1) N))) •
          x (s + 1)‖ ^ 2 := by
  rfl

/-- Telescoping sum identity $\sum_{i=a}^{b} (f(i+1) - f(i)) = f(b+1) - f(a)$ for
$a \le b + 1$. -/
theorem sum_Icc_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ i ∈ Finset.Icc a b, (f (i + 1) - f i) = f (b + 1) - f a := by
  induction b with
  | zero =>
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · simp
    · simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hmem : b + 1 ∉ Finset.Icc a b := by simp
      have hins : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert hmem, ih (by omega)]; ring

/-- Exact cancellation of all function values $f_1, \dots, f_N$ in the Lagrangian upper bound,
reducing the right-hand side to $1 / \alpha_{1:N}^2 - A_3$. -/
theorem lagrangian_rhs_eq_inv_sq_sub_lagrangianA3 {α : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (fVal : ℕ → ℝ) (x : ℕ → H) :
    ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 -
        1 / (stepSum α 1 N) ^ 2 * (‖x 0‖ ^ 2 - 1) -
        lagrangianA1 α N fVal x -
        2 * (stepSum α (separator α N) N - stepSum α 1 (separator α N - 1)) /
          (stepSum α 1 N * stepSum α (separator α N) N) *
          (fVal (separator α N) +
            ⟪(α (separator α N))⁻¹ • (x (separator α N - 1) - x (separator α N)),
              -x (separator α N)⟫_ℝ) -
        lagrangianA2 α N fVal x +
        2 / stepSum α 1 N * fVal N =
      1 / (stepSum α 1 N) ^ 2 - lagrangianA3 α N x := by
  have hsM := Finset.mem_Icc.mp (separator_mem_Icc hN hα)
  have hs1N : (stepSum α 1 N) ≠ 0 := (stepSum_pos hN hα).ne'
  have hssN : (stepSum α (separator α N) N) ≠ 0 :=
    (stepSum_pos_of_subinterval hα hsM.1 hsM.2 le_rfl).ne'
  let cF1 : ℕ → ℝ := fun i ↦ 2 * stepSum α 1 (i - 1) / (stepSum α 1 N * stepSum α i N) * fVal i
  have hA1 : lagrangianA1 α N fVal x =
      cF1 (separator α N) +
        2 * ∑ i ∈ Finset.Icc 1 (separator α N - 1),
          (α i / (stepSum α i N * stepSum α (i + 1) N) *
              ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ +
            stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N) *
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ) := by
    rw [lagrangianA1_def]
    have hcongr : ∀ i ∈ Finset.Icc 1 (separator α N - 1),
        2 * α i / (stepSum α i N * stepSum α (i + 1) N) *
            (fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ) +
          2 * stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N) *
            (fVal (i + 1) - fVal i +
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ) =
        (cF1 (i + 1) - cF1 i) +
          2 * (α i / (stepSum α i N * stepSum α (i + 1) N) *
              ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ +
            stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N) *
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ) := by
      intro i hi; simp only [Finset.mem_Icc] at hi
      have hsA : 0 ≤ stepSum α 1 (i - 1) :=
        stepSum_nonneg (fun k hk ↦ (hα k (by simp only [Finset.mem_Icc] at hk ⊢; omega)).le)
      have hαi : 0 < α i := hα i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
      have hsi1N : 0 < stepSum α (i + 1) N :=
        stepSum_pos_of_subinterval hα (by omega) (by omega) le_rfl
      have hsplit1 : stepSum α 1 i = stepSum α 1 (i - 1) + α i := by
        simpa [Nat.sub_add_cancel hi.1] using
          stepSum_succ_right (α := α) (i := 1) (j := i - 1) (by omega)
      have hsplit2 : stepSum α i N = α i + stepSum α (i + 1) N :=
        stepSum_eq_add_stepSum_succ (by omega)
      have hsplit3 : stepSum α 1 N = stepSum α 1 (i - 1) + α i + stepSum α (i + 1) N := by
        rw [← hsplit1, ← stepSum_add_stepSum (i := 1) (k := i) (j := N) (by omega) (by omega)]
      dsimp only [cF1]; rw [Nat.add_sub_cancel, hsplit3, hsplit1, hsplit2]; field_simp; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Icc_sub_eq cF1 (by omega), Nat.sub_add_cancel hsM.1]
    have hc1 : cF1 1 = 0 := by
      dsimp only [cF1]; rw [Nat.sub_self, stepSum_of_gt Nat.zero_lt_one]; ring
    rw [hc1, sub_zero]
  let cF2 : ℕ → ℝ := fun i ↦ 2 / stepSum α 1 N * fVal i
  have hA2 : lagrangianA2 α N fVal x =
      (cF2 N - cF2 (separator α N)) +
        2 * ∑ i ∈ Finset.Icc (separator α N) (N - 1),
          ((stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ +
            (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
              ⟪(α i)⁻¹ • (x (i - 1) - x i), x (i + 1) - x i⟫_ℝ) := by
    rw [lagrangianA2_def]
    have hcongr : ∀ i ∈ Finset.Icc (separator α N) (N - 1),
        2 * (stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
            (fVal (i + 1) - fVal i +
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ) +
          2 * (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
            (fVal i - fVal (i + 1) +
              ⟪(α i)⁻¹ • (x (i - 1) - x i), x (i + 1) - x i⟫_ℝ) =
        (cF2 (i + 1) - cF2 i) +
          2 * ((stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ +
            (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
              ⟪(α i)⁻¹ • (x (i - 1) - x i), x (i + 1) - x i⟫_ℝ) := by
      intro i hi; simp only [Finset.mem_Icc] at hi
      have hαi1 : α (i + 1) ≠ 0 := (hα (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
      have hsplit : stepSum α (i + 1) N = α (i + 1) + stepSum α (i + 2) N :=
        stepSum_eq_add_stepSum_succ (by omega)
      dsimp only [cF2]; rw [hsplit]; field_simp; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Icc_sub_eq cF2 (by omega), Nat.sub_add_cancel hN]
  rw [hA1, hA2, lagrangianA3_def]; dsimp only [cF1, cF2]; field_simp; ring

/-- Lagrangian upper bound on the squared final subgradient norm formed by combining the active
constraints with their nonnegative analytical dual multipliers. -/
theorem norm_sub_div_sq_le_lagrangian_rhs {α : ℕ → ℝ} {N : ℕ} {fVal : ℕ → ℝ} {x : ℕ → H}
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hx0 : ‖x 0‖ ^ 2 ≤ 1) (hfN : 0 ≤ fVal N)
    (hOpt : ∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0)
    (hInterp : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j) :
    ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 ≤
      ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 -
        1 / (stepSum α 1 N) ^ 2 * (‖x 0‖ ^ 2 - 1) -
        lagrangianA1 α N fVal x -
        2 * (stepSum α (separator α N) N - stepSum α 1 (separator α N - 1)) /
          (stepSum α 1 N * stepSum α (separator α N) N) *
          (fVal (separator α N) +
            ⟪(α (separator α N))⁻¹ • (x (separator α N - 1) - x (separator α N)),
              -x (separator α N)⟫_ℝ) -
        lagrangianA2 α N fVal x +
        2 / stepSum α 1 N * fVal N := by
  have hsMem := separator_mem_Icc hN hα
  have hsM := Finset.mem_Icc.mp hsMem
  have hterm0 : 1 / (stepSum α 1 N) ^ 2 * (‖x 0‖ ^ 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by rw [← multInit_def]; exact multInit_nonneg α N)
      (by linarith)
  have htermA1 : lagrangianA1 α N fVal x ≤ 0 := by
    rw [lagrangianA1_def]; refine Finset.sum_nonpos (fun i hi ↦ ?_)
    simp only [Finset.mem_Icc] at hi
    have hiMem : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hi.1, by omega⟩
    have hi1Mem : i + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm1 := multOptBefore_nonneg hN hα hi.1 hi.2
    have hm2 := multAdjBefore_nonneg hN hα hi.1 hi.2
    rw [multOptBefore_def] at hm1; rw [multAdjBefore_def] at hm2
    have hc1 := hOpt i hiMem
    have hc2 := hInterp (i + 1) hi1Mem i hiMem (by omega)
    rw [Nat.add_sub_cancel] at hc2
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hm1 hc1)
      (mul_nonpos_of_nonneg_of_nonpos hm2 (by linarith))
  have htermSep :
      2 * (stepSum α (separator α N) N - stepSum α 1 (separator α N - 1)) /
          (stepSum α 1 N * stepSum α (separator α N) N) *
          (fVal (separator α N) +
            ⟪(α (separator α N))⁻¹ • (x (separator α N - 1) - x (separator α N)),
              -x (separator α N)⟫_ℝ) ≤ 0 := by
    have hm := multOptSep_nonneg hN hα; rw [multOptSep_def] at hm
    exact mul_nonpos_of_nonneg_of_nonpos hm (hOpt (separator α N) hsMem)
  have htermA2 : lagrangianA2 α N fVal x ≤ 0 := by
    rw [lagrangianA2_def]; refine Finset.sum_nonpos (fun i hi ↦ ?_)
    simp only [Finset.mem_Icc] at hi
    have hiMem : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hi1Mem : i + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm1 := multAdjDownAfter_nonneg hN hα hi.1 hi.2
    have hm2 := multAdjUpAfter_nonneg hN hα hi.1 hi.2
    rw [multAdjDownAfter_def] at hm1; rw [multAdjUpAfter_def] at hm2
    have hc1 := hInterp (i + 1) hi1Mem i hiMem (by omega)
    rw [Nat.add_sub_cancel] at hc1
    have hc2 := hInterp i hiMem (i + 1) hi1Mem (by omega)
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hm1 (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos hm2 (by linarith))
  have htermN : 0 ≤ 2 / stepSum α 1 N * fVal N := by
    have hm := multFinal_nonneg hN hα; rw [multFinal_def] at hm; exact mul_nonneg hm hfN
  linarith

/-- Reduced Lagrangian bound $\|\alpha_N^{-1}(x_{N-1} - x_N)\|^2 \le 1 / \alpha_{1:N}^2 - A_3$
after eliminating all function values. -/
theorem norm_sub_div_sq_le_inv_stepSum_sq_sub_lagrangianA3
    {α : ℕ → ℝ} {N : ℕ} {fVal : ℕ → ℝ} {x : ℕ → H}
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hx0 : ‖x 0‖ ^ 2 ≤ 1) (hfN : 0 ≤ fVal N)
    (hOpt : ∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0)
    (hInterp : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j) :
    ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 ≤ 1 / (stepSum α 1 N) ^ 2 - lagrangianA3 α N x := by
  rw [← lagrangian_rhs_eq_inv_sq_sub_lagrangianA3 hN hα fVal x]
  exact norm_sub_div_sq_le_lagrangian_rhs hN hα hx0 hfN hOpt hInterp

end Lagrangian

end Papers.arxiv_2301_03175
