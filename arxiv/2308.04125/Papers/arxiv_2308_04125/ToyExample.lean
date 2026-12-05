

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Ming Yan, Junjie Yu, "Sorted
   L1/L2 Minimization for Sparse Signal Recovery", arXiv:2308.04125,
   https://arxiv.org/abs/2308.04125. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04125.SortedPenalty
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Toy Example Parameterization, Exponential Weights, and Model Comparisons

Formalizes Section 2.1 (`\label{toy example}`) of `main.tex`
together with its 1-based vs. two-sub-unit exponential weight erratum:

1. **Affine feasible parameterization (`toyMatrix`, `toyRHS`, `toyParamVec`)**:
   exact equivalence $A(a) x = b \iff \exists k, x = (-a k + 1, 2 k + 1, k, k)$, uniqueness
   of $(1, 1, 0, 0)$ as the sparsest feasible solution for $a \ne -2$, and sharpness at $a = -2$.
2. **Literal 1-based exponential weights vs. benchmark two-weight profile**:
   disproof of sparsest-solution optimality for literal 1-based `\eqref{eq:weight_vector}`
   (`expSortedWeight 4 2 5` at $a = 4$), and strict global optimality of $(1, 1, 0, 0)$ under
   `toyExpWeight = ![e^{-5}, e^{-5/2}, 1, 1]` across $a \in \{-3, 7/2, 4\}$.
3. **Comparisons with $L_1$, classical $L_1 / L_2$, and $L_1 - L_2$**:
   failure of $L_1$ at $a = -3$, uncountably many global $\ell_1$-minimizers along $k \in [0, 1/4]$
   at $a = 4$, optimality vs. failures of classical $L_1 / L_2$ across $a \in \{-3, 7/2, 4\}$, and
   failure of $L_1 - L_2$ for all three cases.

## Main declarations

* `Papers.arxiv_2308_04125.toyMatrix`, `Papers.arxiv_2308_04125.toyRHS`,
  `Papers.arxiv_2308_04125.toyParamVec`, `Papers.arxiv_2308_04125.toyMatrix_mul_eq_toyRHS_iff`,
  `Papers.arxiv_2308_04125.l0Norm_toyParamVec_zero`,
  `Papers.arxiv_2308_04125.two_le_l0Norm_of_toyMatrix_mul_eq`,
  `Papers.arxiv_2308_04125.toyMatrix_neg_two_multiple_sparsest`,
  `Papers.arxiv_2308_04125.not_zero_unique_min_of_expSortedWeight_4_2_5`,
  `Papers.arxiv_2308_04125.toyExpWeight`,
  `Papers.arxiv_2308_04125.isSortedWeight_toyExpWeight`,
  `Papers.arxiv_2308_04125.toy_sortedL1L2_strict_min`,
  `Papers.arxiv_2308_04125.toy_l1_fails_neg_three`,
  `Papers.arxiv_2308_04125.toy_l1_multiple_min_four`,
  `Papers.arxiv_2308_04125.toy_l1l2_min_neg_three`,
  `Papers.arxiv_2308_04125.toy_l1l2_fails_three_half`,
  `Papers.arxiv_2308_04125.toy_l1l2_fails_four`,
  `Papers.arxiv_2308_04125.toy_l1_sub_l2_fails`

## Source correspondence

Read against `main.tex`:

* `\label{toy example}` (lines 202–269):
  `Papers.arxiv_2308_04125.toyMatrix`..`Papers.arxiv_2308_04125.toy_l1_sub_l2_fails`.
-/

public section

namespace Papers.arxiv_2308_04125

section ToyExample

/-- Parameterized $3 \times 4$ underdetermined sensing matrix
$A(a) = \begin{bmatrix} 1 & 0 & a & 0 \\ 0 & 1 & -2 & 0 \\ 0 & 1 & 0 & -2 \end{bmatrix}$. -/
noncomputable def toyMatrix (a : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, a, 0], ![0, 1, -2, 0], ![0, 1, 0, -2]]

lemma toyMatrix_def (a : ℝ) :
    toyMatrix a = Matrix.of ![![1, 0, a, 0], ![0, 1, -2, 0], ![0, 1, 0, -2]] := by rw [toyMatrix]

/-- Constant measurement vector $b = (1, 1, 1)^\top \in \mathbb{R}^3$. -/
noncomputable def toyRHS : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]

lemma toyRHS_def : toyRHS = WithLp.toLp 2 ![1, 1, 1] := by rw [toyRHS]

/-- Every coordinate of `SortedL1L2.toyRHS` equals $1$. -/
@[simp, grind =] lemma toyRHS_apply (i : Fin 3) : toyRHS i = 1 := by
  rw [toyRHS_def]; fin_cases i <;> rfl

/-- Affine solution family $x(a, k) = (-a k + 1, 2 k + 1, k, k) \in \mathbb{R}^4$. -/
noncomputable def toyParamVec (a k : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![-a * k + 1, 2 * k + 1, k, k]

lemma toyParamVec_def (a k : ℝ) :
    toyParamVec a k = WithLp.toLp 2 ![-a * k + 1, 2 * k + 1, k, k] := by rw [toyParamVec]

@[simp, grind =] lemma toyParamVec_apply_zero (a k : ℝ) : toyParamVec a k 0 = -a * k + 1 := by
  rw [toyParamVec_def]; rfl
@[simp, grind =] lemma toyParamVec_apply_one (a k : ℝ) : toyParamVec a k 1 = 2 * k + 1 := by
  rw [toyParamVec_def]; rfl
@[simp, grind =] lemma toyParamVec_apply_two (a k : ℝ) : toyParamVec a k 2 = k := by
  rw [toyParamVec_def]; rfl
@[simp, grind =] lemma toyParamVec_apply_three (a k : ℝ) : toyParamVec a k 3 = k := by
  rw [toyParamVec_def]; rfl

private lemma toyMatrix_toEuclideanLin_coords (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (toyMatrix a).toEuclideanLin x 0 = x 0 + a * x 2 ∧
      (toyMatrix a).toEuclideanLin x 1 = x 1 - 2 * x 2 ∧
      (toyMatrix a).toEuclideanLin x 2 = x 1 - 2 * x 3 := by
  rw [toyMatrix_def]; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.of_apply, PiLp.toLp_apply, Fin.isValue]
  exact ⟨by change 1 * x 0 + 0 * x 1 + a * x 2 + 0 * x 3 = x 0 + a * x 2; ring,
    by change 0 * x 0 + 1 * x 1 + (-2) * x 2 + 0 * x 3 = x 1 - 2 * x 2; ring,
    by change 0 * x 0 + 1 * x 1 + 0 * x 2 + (-2) * x 3 = x 1 - 2 * x 3; ring⟩

/-- Exact parameterization of the feasible set $\{x \in \mathbb{R}^4 \mid A(a) x = b\}$ as the
affine line `SortedL1L2.toyParamVec a`. -/
theorem toyMatrix_mul_eq_toyRHS_iff (a : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (toyMatrix a).toEuclideanLin x = toyRHS ↔ ∃ k : ℝ, x = toyParamVec a k := by
  obtain ⟨h0, h1, h2⟩ := toyMatrix_toEuclideanLin_coords a x; constructor
  · intro hx
    have hr : ∀ j : Fin 3, (toyMatrix a).toEuclideanLin x j = 1 := fun j ↦ by rw [hx, toyRHS_apply]
    have hr0 := h0.symm.trans (hr 0); have hr1 := h1.symm.trans (hr 1)
    have hr2 := h2.symm.trans (hr 2); refine ⟨x 2, ?_⟩; ext i; fin_cases i
    · change x 0 = toyParamVec a (x 2) 0; rw [toyParamVec_apply_zero]; linarith
    · change x 1 = toyParamVec a (x 2) 1; rw [toyParamVec_apply_one]; linarith
    · change x 2 = toyParamVec a (x 2) 2; rw [toyParamVec_apply_two]
    · change x 3 = toyParamVec a (x 2) 3; rw [toyParamVec_apply_three]; linarith
  · rintro ⟨k, rfl⟩; have hc := toyMatrix_toEuclideanLin_coords a (toyParamVec a k)
    ext i; fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hc.1, toyRHS_apply]; simp
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hc.2.1, toyRHS_apply]; simp
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hc.2.2, toyRHS_apply]; simp

/-- At $k = 0$, `toyParamVec a 0 = (1, 1, 0, 0)` has $\ell_0$ support size $2$. -/
theorem l0Norm_toyParamVec_zero (a : ℝ) : (toyParamVec a 0).l0Norm = 2 := by
  classical
  rw [EuclideanSpace.l0Norm_def, show (Finset.univ.filter fun i : Fin 4 ↦ toyParamVec a 0 i ≠ 0) =
    ({0, 1} : Finset (Fin 4)) by ext i; fin_cases i <;> simp]; decide

private lemma toyParamVec_ne_zero {a k : ℝ} (hk : k ≠ 0) : toyParamVec a k ≠ 0 := fun h ↦
  hk (by have h2 := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) h; simpa using h2)

/-- For every $a \ne -2$, any solution to $A(a) x = b$ has $\|x\|_0 \ge 2$, and $\|x\|_0 = 2$
holds if and only if $x = (1, 1, 0, 0)$. -/
theorem two_le_l0Norm_of_toyMatrix_mul_eq {a : ℝ} (ha : a ≠ -2)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : (toyMatrix a).toEuclideanLin x = toyRHS) :
    2 ≤ x.l0Norm ∧ (x.l0Norm = 2 ↔ x = toyParamVec a 0) := by
  classical
  obtain ⟨k, rfl⟩ := (toyMatrix_mul_eq_toyRHS_iff a x).mp hx; by_cases hk : k = 0
  · subst hk; exact ⟨by rw [l0Norm_toyParamVec_zero], iff_of_true (l0Norm_toyParamVec_zero a) rfl⟩
  · have hgt2 : 2 < (toyParamVec a k).l0Norm := by
      have hex : (-a * k + 1 ≠ 0) ∨ (2 * k + 1 ≠ 0) := by
        by_contra h; push Not at h; have hk' : k = -1 / 2 := by linarith [h.2]
        rw [hk'] at h; apply ha; linarith [h.1]
      rw [EuclideanSpace.l0Norm_def]; rcases hex with h0 | h1
      · have h0' : -(a * k) + 1 ≠ 0 := by rwa [← neg_mul]
        refine (by decide : 2 < ({0, 2, 3} : Finset (Fin 4)).card).trans_le
          (Finset.card_le_card fun i _ ↦ ?_)
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; fin_cases i <;> simp_all
      · refine (by decide : 2 < ({1, 2, 3} : Finset (Fin 4)).card).trans_le
          (Finset.card_le_card fun i _ ↦ ?_)
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; fin_cases i <;> simp_all
    exact ⟨hgt2.le, iff_of_false hgt2.ne' fun heq ↦ hk <| by
      have h2 := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) heq; simpa using h2⟩

/-- Sharpness of $a \ne -2$: at $a = -2$, $k = -1/2$ yields a second feasible vector
$(0, 0, -1/2, -1/2)$ with $\|x\|_0 = 2$. -/
theorem toyMatrix_neg_two_multiple_sparsest :
    (toyMatrix (-2)).toEuclideanLin (toyParamVec (-2) (-1 / 2)) = toyRHS ∧
      (toyParamVec (-2) (-1 / 2)).l0Norm = 2 ∧
      toyParamVec (-2) (-1 / 2) ≠ toyParamVec (-2) 0 := by
  classical
  refine ⟨(toyMatrix_mul_eq_toyRHS_iff (-2) _).mpr ⟨-1 / 2, rfl⟩, ?_, fun heq ↦ ?_⟩
  · rw [EuclideanSpace.l0Norm_def, show (Finset.univ.filter fun i : Fin 4 ↦
        toyParamVec (-2) (-1 / 2) i ≠ 0) = ({2, 3} : Finset (Fin 4)) by
      ext i; fin_cases i <;> simp <;> norm_num]
    decide
  · have h2 := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) heq; norm_num at h2

private lemma antitone_fin4 {f : Fin 4 → ℝ} (h01 : f 1 ≤ f 0) (h12 : f 2 ≤ f 1)
    (h23 : f 3 ≤ f 2) : Antitone f := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide) | exact le_rfl | exact h01 | exact h12 | exact h23
    | exact h12.trans h01 | exact h23.trans h12 | exact (h23.trans h12).trans h01

private def perm1023 : Equiv.Perm (Fin 4) := ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩
private def perm0231 : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
private def perm2301 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

private lemma sortedAbs_fin4_of_perm (x : EuclideanSpace ℝ (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (h01 : |x (σ 1)| ≤ |x (σ 0)|) (h12 : |x (σ 2)| ≤ |x (σ 1)|)
    (h23 : |x (σ 3)| ≤ |x (σ 2)|) :
    sortedAbs x 0 = |x (σ 0)| ∧ sortedAbs x 1 = |x (σ 1)| ∧
      sortedAbs x 2 = |x (σ 2)| ∧ sortedAbs x 3 = |x (σ 3)| :=
  have ha : Antitone (fun i ↦ |x (σ i)|) := antitone_fin4 h01 h12 h23
  ⟨sortedAbs_eq_comp_of_antitone ha 0, sortedAbs_eq_comp_of_antitone ha 1,
    sortedAbs_eq_comp_of_antitone ha 2, sortedAbs_eq_comp_of_antitone ha 3⟩

private lemma toyParamVec_zero_antitone (a : ℝ) :
    Antitone (fun i : Fin 4 ↦ |toyParamVec a 0 i|) := antitone_fin4 (by simp) (by simp) (by simp)

private lemma fin4_l1Norm (x : EuclideanSpace ℝ (Fin 4)) :
    x.l1Norm = |x 0| + |x 1| + |x 2| + |x 3| := by rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_four]

private lemma fin4_norm_eq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ = Real.sqrt (|x 0| ^ 2 + |x 1| ^ 2 + |x 2| ^ 2 + |x 3| ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs, add_assoc]

private lemma fin4_l1Norm_toy (a k : ℝ) :
    (toyParamVec a k).l1Norm = |-a * k + 1| + |2 * k + 1| + |k| + |k| := by simp [fin4_l1Norm]

private lemma fin4_norm_toy (a k : ℝ) :
    ‖toyParamVec a k‖ = Real.sqrt (|-a * k + 1| ^ 2 + |2 * k + 1| ^ 2 + |k| ^ 2 + |k| ^ 2) := by
  simp [fin4_norm_eq]

private lemma toyParamVec_zero_l1Norm_norm (a : ℝ) :
    (toyParamVec a 0).l1Norm = 2 ∧ ‖toyParamVec a 0‖ = Real.sqrt 2 :=
  ⟨by rw [fin4_l1Norm_toy]; norm_num, by rw [fin4_norm_toy]; norm_num⟩

/-- Under `SortedL1L2.expSortedWeight 4 2 5 = ![e^{-5/2}, 1, 1, 1]` (which assigns only one
sub-unit weight), the non-sparse vector `toyParamVec 4 (-1 / 2)` achieves strictly smaller
sorted $L_1 / L_2$ value than the sparsest vector `toyParamVec 4 0`. -/
theorem not_zero_unique_min_of_expSortedWeight_4_2_5 :
    sortedL1L2 (expSortedWeight 4 2 5) (toyParamVec 4 (-1 / 2)) <
      sortedL1L2 (expSortedWeight 4 2 5) (toyParamVec 4 0) := by
  set ω := expSortedWeight 4 2 5; set x0 := toyParamVec 4 0; set xm := toyParamVec 4 (-1 / 2)
  have hω : ω 0 = Real.exp (-5 / 2) ∧ ω 1 = 1 ∧ ω 2 = 1 ∧ ω 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [show ω = expSortedWeight 4 2 5 from rfl, expSortedWeight_def]
    · rw [ite_eq_left (by decide)]; congr 1; simp only [Fin.val_zero, Nat.cast_zero]; norm_num
    · rw [ite_eq_left (by decide), show (-5 : ℝ) * ((2 : ℕ) - 1 - ((1 : Fin 4).1 : ℝ)) /
        (2 : ℕ) = 0 by simp only [Fin.val_one]; norm_num, Real.exp_zero]
    all_goals rw [ite_eq_right (by decide)]
  have hx0_ne : x0 ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) h; simp [x0] at h0
  have hxm_sort := sortedAbs_fin4_of_perm xm perm0231
    (by change |xm 2| ≤ |xm 0|; simp only [xm, Fin.isValue, toyParamVec_apply_two,
      toyParamVec_apply_zero]; norm_num)
    (by change |xm 3| ≤ |xm 2|; simp [xm])
    (by change |xm 1| ≤ |xm 3|; simp only [xm, Fin.isValue, toyParamVec_apply_one,
      toyParamVec_apply_three]; norm_num)
  have hexp_lt : Real.exp (-5 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hnum0 : sortedNumerator ω x0 = Real.exp (-5 / 2) + 1 := by
    rw [sortedNumerator_eq_sum_of_antitone ω (toyParamVec_zero_antitone 4), Fin.sum_univ_four]
    simp [hω]
  have hden0 : sortedDenom ω x0 = 1 - Real.exp (-5 / 2) := by
    rw [sortedDenom_eq_of_antitone ω (toyParamVec_zero_antitone 4), Fin.sum_univ_four,
      ← Real.sqrt_sq (sub_nonneg.mpr hexp_lt.le)]; congr 1; simp [hω]
  have hnumm : sortedNumerator ω xm = 3 * Real.exp (-5 / 2) + 1 := by
    rw [sortedNumerator_def, Fin.sum_univ_four, hxm_sort.1, hxm_sort.2.1, hxm_sort.2.2.1,
      hxm_sort.2.2.2]; change ω 0 * |xm 0| + ω 1 * |xm 2| + ω 2 * |xm 3| + ω 3 * |xm 1| = _
    simp only [xm, Fin.isValue, toyParamVec_apply_zero, toyParamVec_apply_one,
      toyParamVec_apply_two, toyParamVec_apply_three, hω]; norm_num; ring
  have hdenm : sortedDenom ω xm = 3 * (1 - Real.exp (-5 / 2)) := by
    rw [sortedDenom_def, Fin.sum_univ_four, hxm_sort.1, hxm_sort.2.1, hxm_sort.2.2.1,
      hxm_sort.2.2.2, ← Real.sqrt_sq (mul_nonneg (by norm_num) (sub_nonneg.mpr hexp_lt.le))]
    congr 1; change (1 - ω 0) ^ 2 * |xm 0| ^ 2 + (1 - ω 1) ^ 2 * |xm 2| ^ 2 +
      (1 - ω 2) ^ 2 * |xm 3| ^ 2 + (1 - ω 3) ^ 2 * |xm 1| ^ 2 = _
    simp only [xm, Fin.isValue, toyParamVec_apply_zero, toyParamVec_apply_one,
      toyParamVec_apply_two, toyParamVec_apply_three, hω]; norm_num; ring
  have hpos : 0 < 1 - Real.exp (-5 / 2) := sub_pos.mpr hexp_lt
  rw [sortedL1L2_eq_div ω (toyParamVec_ne_zero (by norm_num)), sortedL1L2_eq_div ω hx0_ne,
    hnumm, hdenm, hnum0, hden0, div_lt_div_iff₀ (mul_pos (by norm_num) hpos) hpos]; nlinarith

/-- Two-weight exponential weight vector `![e^{-5}, e^{-5/2}, 1, 1]` on `Fin 4`. -/
noncomputable def toyExpWeight : Fin 4 → ℝ := ![Real.exp (-5), Real.exp (-5 / 2), 1, 1]

lemma toyExpWeight_def : toyExpWeight = ![Real.exp (-5), Real.exp (-5 / 2), 1, 1] := by
  rw [toyExpWeight]

@[simp, grind =] lemma toyExpWeight_apply_zero : toyExpWeight 0 = Real.exp (-5) := by
  rw [toyExpWeight_def]; rfl
@[simp, grind =] lemma toyExpWeight_apply_one : toyExpWeight 1 = Real.exp (-5 / 2) := by
  rw [toyExpWeight_def]; rfl
@[simp, grind =] lemma toyExpWeight_apply_two : toyExpWeight 2 = 1 := by rw [toyExpWeight_def]; rfl
@[simp, grind =] lemma toyExpWeight_apply_three : toyExpWeight 3 = 1 := by
  rw [toyExpWeight_def]; rfl

/-- `SortedL1L2.toyExpWeight` is a valid sorted weight vector. -/
theorem isSortedWeight_toyExpWeight : IsSortedWeight toyExpWeight := by
  rw [isSortedWeight_iff]
  refine ⟨fun i ↦ by rw [toyExpWeight_def]; fin_cases i <;>
      first | exact Real.exp_pos _ | exact one_pos,
    (fun i j hij ↦ by
      rw [toyExpWeight_def]; fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide) | exact le_rfl
        | exact Real.exp_le_exp.mpr (by norm_num) | exact Real.exp_le_one_iff.mpr (by norm_num)),
    fun i ↦ by rw [toyExpWeight_def]; fin_cases i <;>
      first | exact le_rfl | exact Real.exp_le_one_iff.mpr (by norm_num),
    fun h ↦ by simpa using congr_fun h 0⟩

private lemma exp_neg_five_lt : Real.exp (-5) < 1 / 121 := by
  have h1 : Real.exp (-1) < 3 / 8 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  rw [show Real.exp (-5) = (Real.exp (-1)) ^ 5 by rw [← Real.exp_nat_mul]; ring_nf]
  exact (pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by decide)).trans (by norm_num)

private lemma exp_neg_five_halves_lt : Real.exp (-5 / 2) < 1 / 11 := by
  have hsq : (Real.exp (-5 / 2)) ^ 2 = Real.exp (-5) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlt : (Real.exp (-5 / 2)) ^ 2 < (1 / 11 : ℝ) ^ 2 := by
    rw [hsq]; exact exp_neg_five_lt.trans_le (by norm_num)
  nlinarith [Real.exp_pos (-5 / 2)]

private lemma sortedAbs_pair_dup_ordered (x : EuclideanSpace ℝ (Fin 4)) (h10 : |x 1| ≤ |x 0|)
    (hx23 : |x 2| = |x 3|) :
    (|x 2| ≤ |x 1| → sortedAbs x 0 = |x 0| ∧ sortedAbs x 1 = |x 1| ∧
      sortedAbs x 2 = |x 2| ∧ sortedAbs x 3 = |x 2|) ∧
    (|x 1| ≤ |x 2| ∧ |x 2| ≤ |x 0| → sortedAbs x 0 = |x 0| ∧ sortedAbs x 1 = |x 2| ∧
      sortedAbs x 2 = |x 2| ∧ sortedAbs x 3 = |x 1|) ∧
    (|x 0| ≤ |x 2| → sortedAbs x 0 = |x 2| ∧ sortedAbs x 1 = |x 2| ∧
      sortedAbs x 2 = |x 0| ∧ sortedAbs x 3 = |x 1|) := by
  refine ⟨fun h21 ↦ ?_, fun ⟨h12, h20⟩ ↦ ?_, fun h02 ↦ ?_⟩
  · obtain ⟨s0, s1, s2, s3⟩ := sortedAbs_fin4_of_perm x (Equiv.refl _) h10 h21 hx23.symm.le
    exact ⟨s0, s1, s2, s3.trans hx23.symm⟩
  · obtain ⟨s0, s1, s2, s3⟩ :=
      sortedAbs_fin4_of_perm x perm0231 h20 hx23.symm.le (by change |x 1| ≤ |x 3|; rwa [← hx23])
    exact ⟨s0, s1, s2.trans hx23.symm, s3⟩
  · obtain ⟨s0, s1, s2, s3⟩ :=
      sortedAbs_fin4_of_perm x perm2301 hx23.symm.le (by change |x 0| ≤ |x 3|; rwa [← hx23]) h10
    exact ⟨s0, s1.trans hx23.symm, s2, s3⟩

private lemma sortedAbs_pair_dup (x : EuclideanSpace ℝ (Fin 4)) (hx23 : |x 2| = |x 3|) :
    let M := max |x 0| |x 1|; let m := min |x 0| |x 1|; let c := |x 2|
    (c ≤ m → sortedAbs x 0 = M ∧ sortedAbs x 1 = m ∧ sortedAbs x 2 = c ∧ sortedAbs x 3 = c) ∧
    (m ≤ c ∧ c ≤ M →
      sortedAbs x 0 = M ∧ sortedAbs x 1 = c ∧ sortedAbs x 2 = c ∧ sortedAbs x 3 = m) ∧
    (M ≤ c →
      sortedAbs x 0 = c ∧ sortedAbs x 1 = c ∧ sortedAbs x 2 = M ∧ sortedAbs x 3 = m) := by
  intro M m c; rcases le_total |x 1| |x 0| with h | h
  · simpa [M, m, c, max_eq_left h, min_eq_right h] using sortedAbs_pair_dup_ordered x h hx23
  · set y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (x ∘ perm1023)
    have hsort : ∀ i, sortedAbs y i = sortedAbs x i := sortedAbs_comp_perm x perm1023
    have hy := sortedAbs_pair_dup_ordered y (by simpa [y, perm1023] using h)
      (by simpa [y, perm1023] using hx23)
    simp only [hsort] at hy
    simpa [M, m, c, y, perm1023, max_eq_right h, min_eq_left h] using hy

private lemma toyParamVec_zero_num_den (a : ℝ) :
    toyParamVec a 0 ≠ 0 ∧
      sortedNumerator toyExpWeight (toyParamVec a 0) = Real.exp (-5) + Real.exp (-5 / 2) ∧
      sortedDenom toyExpWeight (toyParamVec a 0) =
        Real.sqrt ((1 - Real.exp (-5)) ^ 2 + (1 - Real.exp (-5 / 2)) ^ 2) := by
  refine ⟨fun h ↦ by simpa using congr_arg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) h, ?_, ?_⟩
  · rw [sortedNumerator_eq_sum_of_antitone toyExpWeight (toyParamVec_zero_antitone a),
      Fin.sum_univ_four]; simp
  · rw [sortedDenom_eq_of_antitone toyExpWeight (toyParamVec_zero_antitone a),
      Fin.sum_univ_four]; simp

private lemma toy_sortedL1L2_at_zero_lt (a : ℝ) :
    sortedL1L2 toyExpWeight (toyParamVec a 0) < 1 / 10 := by
  obtain ⟨hx0_ne, hnum, hden⟩ := toyParamVec_zero_num_den a
  have hden_gt : 6 / 5 < sortedDenom toyExpWeight (toyParamVec a 0) := by
    rw [hden, Real.lt_sqrt (by norm_num)]; nlinarith [exp_neg_five_lt, exp_neg_five_halves_lt]
  rw [sortedL1L2_eq_div toyExpWeight hx0_ne,
    div_lt_iff₀ (sortedDenom_pos_of_ne_zero isSortedWeight_toyExpWeight hx0_ne), hnum]
  linarith [exp_neg_five_lt, exp_neg_five_halves_lt]

private lemma sortedDenom_toyExpWeight_sq_le (x : EuclideanSpace ℝ (Fin 4)) :
    (sortedDenom toyExpWeight x) ^ 2 ≤ sortedAbs x 0 ^ 2 + sortedAbs x 1 ^ 2 := by
  rw [sortedDenom_def, Fin.sum_univ_four, Real.sq_sqrt (by positivity)]
  have h0 : (1 - toyExpWeight 0) ^ 2 ≤ 1 := by
    rw [toyExpWeight_apply_zero]
    nlinarith [Real.exp_pos (-5), Real.exp_le_one_iff.mpr (by norm_num : (-5 : ℝ) ≤ 0)]
  have h1 : (1 - toyExpWeight 1) ^ 2 ≤ 1 := by
    rw [toyExpWeight_apply_one]
    nlinarith [Real.exp_pos (-5 / 2), Real.exp_le_one_iff.mpr (by norm_num : (-5 / 2 : ℝ) ≤ 0)]
  rw [toyExpWeight_apply_two, toyExpWeight_apply_three]
  nlinarith [sq_nonneg (sortedAbs x 0), sq_nonneg (sortedAbs x 1)]

private lemma sortedNumerator_toyExpWeight_eq (x : EuclideanSpace ℝ (Fin 4)) :
    sortedNumerator toyExpWeight x = Real.exp (-5) * sortedAbs x 0 +
      Real.exp (-5 / 2) * sortedAbs x 1 + sortedAbs x 2 + sortedAbs x 3 := by
  rw [sortedNumerator_def, Fin.sum_univ_four]; simp [add_assoc]

private lemma toyParamVec_coord_bounds {a : ℝ} (k : ℝ) (ha : |a| ≤ 4) :
    |toyParamVec a k 0| ≤ 1 + 4 * |k| ∧ |toyParamVec a k 1| ≤ 1 + 2 * |k| ∧
      1 - 4 * |k| ≤ |toyParamVec a k 0| ∧ 1 - 2 * |k| ≤ |toyParamVec a k 1| := by
  have hub : ∀ u : ℝ, |-u * k + 1| ≤ 1 + |u| * |k| := fun u ↦
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_neg, abs_one]; ring)
  have hlb : ∀ u : ℝ, 1 - |u| * |k| ≤ |-u * k + 1| := fun u ↦ by
    have h := abs_sub_abs_le_abs_sub (1 : ℝ) (u * k); rw [abs_one, abs_mul] at h
    rw [show -u * k + 1 = 1 - u * k by ring]; linarith
  have h1 := hub (-2); have h2 := hlb (-2)
  rw [show |(-2 : ℝ)| = 2 by norm_num, show -(-2 : ℝ) * k + 1 = 2 * k + 1 by ring] at h1 h2
  have ha0 : |a| * |k| ≤ 4 * |k| := mul_le_mul_of_nonneg_right ha (abs_nonneg k)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [toyParamVec_apply_zero, toyParamVec_apply_one] <;>
    linarith [hub a, hlb a, h1, h2]

private lemma toy_sortedL1L2_strict_min_small {a k : ℝ} (ha : |a| ≤ 4) (hk : k ≠ 0)
    (hk_small : |k| ≤ 1 / 6) :
    sortedL1L2 toyExpWeight (toyParamVec a 0) < sortedL1L2 toyExpWeight (toyParamVec a k) := by
  set x0 := toyParamVec a 0; set xk := toyParamVec a k
  obtain ⟨hx0_ne, hnum0, hden0⟩ := toyParamVec_zero_num_den a
  obtain ⟨hxk0_ub, _, hxk0_lb, _⟩ := toyParamVec_coord_bounds k ha
  have hxk_ne : xk ≠ 0 := toyParamVec_ne_zero hk; have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hsort := sortedAbs_pair_dup xk (by simp [xk]); dsimp only at hsort
  set M := max |xk 0| |xk 1|; set m := min |xk 0| |xk 1|; set c := |xk 2|
  have hc_eq : c = |k| := by simp [c, xk]
  have hm_lb : 1 - 4 * |k| ≤ m := le_min hxk0_lb (by linarith [abs_nonneg k])
  obtain ⟨hs0, hs1, hs2, hs3⟩ := hsort.1 (by rw [hc_eq]; linarith)
  have hD0_pos := sortedDenom_pos_of_ne_zero isSortedWeight_toyExpWeight hx0_ne
  have hDk_pos := sortedDenom_pos_of_ne_zero isSortedWeight_toyExpWeight hxk_ne
  have hden_ub : sortedDenom toyExpWeight xk ≤ (1 + 4 * |k|) * sortedDenom toyExpWeight x0 := by
    rw [sortedDenom_def, Fin.sum_univ_four, hs0, hs1, hs2, hs3, hden0,
      ← Real.sqrt_sq (by linarith [abs_nonneg k] : 0 ≤ 1 + 4 * |k|),
      ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    simp only [toyExpWeight_apply_zero, toyExpWeight_apply_one, toyExpWeight_apply_two,
      toyExpWeight_apply_three, sub_self, zero_pow two_ne_zero, zero_mul, add_zero]
    have hM_ub : M ≤ 1 + 4 * |k| := max_le hxk0_ub (by linarith [abs_nonneg k])
    have h0sq := sq_le_sq' (by linarith [abs_nonneg k, hm_lb, (min_le_max : m ≤ M)]) hM_ub
    have hmsq := sq_le_sq' (by linarith [abs_nonneg k, hm_lb]) ((min_le_max : m ≤ M).trans hM_ub)
    nlinarith [sq_nonneg (1 - Real.exp (-5)), sq_nonneg (1 - Real.exp (-5 / 2))]
  have hnum_lb : (1 - 4 * |k|) * (Real.exp (-5) + Real.exp (-5 / 2)) + 2 * |k| ≤
      sortedNumerator toyExpWeight xk := by
    rw [sortedNumerator_toyExpWeight_eq, hs0, hs1, hs2, hs3, hc_eq]
    nlinarith [Real.exp_pos (-5), Real.exp_pos (-5 / 2), hm_lb.trans (min_le_max : m ≤ M)]
  have he_sum : Real.exp (-5) + Real.exp (-5 / 2) < 1 / 4 := by
    linarith [exp_neg_five_lt, exp_neg_five_halves_lt]
  rw [sortedL1L2_eq_div toyExpWeight hx0_ne, sortedL1L2_eq_div toyExpWeight hxk_ne,
    div_lt_div_iff₀ hD0_pos hDk_pos]
  have hmid : sortedNumerator toyExpWeight x0 * sortedDenom toyExpWeight xk ≤
      ((1 + 4 * |k|) * (Real.exp (-5) + Real.exp (-5 / 2))) * sortedDenom toyExpWeight x0 := by
    rw [hnum0]; exact (mul_le_mul_of_nonneg_left hden_ub (by positivity)).trans_eq (by ring)
  exact hmid.trans_lt ((mul_lt_mul_of_pos_right (by nlinarith) hD0_pos).trans_le
    (mul_le_mul_of_nonneg_right hnum_lb hD0_pos.le))

private lemma toy_sortedL1L2_strict_min_large {a k : ℝ} (ha : a = -3 ∨ a = 7 / 2 ∨ a = 4)
    (hk : k ≠ 0) (hk_big : 1 / 6 < |k|) :
    sortedL1L2 toyExpWeight (toyParamVec a 0) < sortedL1L2 toyExpWeight (toyParamVec a k) := by
  refine lt_of_lt_of_le (toy_sortedL1L2_at_zero_lt a) ?_
  set xk := toyParamVec a k; have hxk_ne : xk ≠ 0 := toyParamVec_ne_zero hk
  have ha_abs : |a| ≤ 4 := by rcases ha with rfl | rfl | rfl <;> norm_num
  obtain ⟨hxk0_ub, hxk1_ub, hxk0_lb, hxk1_lb⟩ := toyParamVec_coord_bounds k ha_abs
  have hDk_pos := sortedDenom_pos_of_ne_zero isSortedWeight_toyExpWeight hxk_ne
  rw [sortedL1L2_eq_div toyExpWeight hxk_ne, le_div_iff₀ hDk_pos]
  suffices hsq : (sortedDenom toyExpWeight xk) ^ 2 ≤ (10 * sortedNumerator toyExpWeight xk) ^ 2 by
    linarith [(sq_le_sq₀ hDk_pos.le (mul_nonneg (by norm_num) (sortedNumerator_nonneg
      (fun i ↦ (isSortedWeight_toyExpWeight.pos i).le) xk))).mp hsq]
  have hden_sq_le := sortedDenom_toyExpWeight_sq_le xk
  have hsort := sortedAbs_pair_dup xk (by simp [xk]); dsimp only at hsort
  set M := max |xk 0| |xk 1|; set m := min |xk 0| |xk 1|; set c := |xk 2|
  have hc_eq : c = |k| := by simp [c, xk]
  have hp0 := mul_nonneg (Real.exp_pos (-5)).le (sortedAbs_nonneg xk 0)
  have hp1 := mul_nonneg (Real.exp_pos (-5 / 2)).le (sortedAbs_nonneg xk 1)
  rcases le_total c m with hcm | hmc
  · obtain ⟨hs0, hs1, hs2, hs3⟩ := hsort.1 hcm
    have hM_ub : M ≤ 10 * |k| := max_le (by linarith) (by linarith)
    have h0 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hM_ub
    have h1 := (sq_le_sq₀ (by positivity) (by positivity)).mpr ((min_le_max : m ≤ M).trans hM_ub)
    have hnum_lb : 2 * |k| ≤ sortedNumerator toyExpWeight xk := by
      rw [sortedNumerator_toyExpWeight_eq, hs2, hs3, hc_eq]; linarith
    rw [hs0, hs1] at hden_sq_le
    nlinarith [sq_nonneg |k|, mul_nonneg (by linarith : 0 ≤ 10 * sortedNumerator toyExpWeight xk -
      20 * |k|) (by linarith : 0 ≤ 10 * sortedNumerator toyExpWeight xk + 20 * |k|)]
  · rcases le_total c M with hcM | hMc
    · obtain ⟨hs0, hs1, hs2, _⟩ := hsort.2.1 ⟨hmc, hcM⟩
      have hk_ge_fifth : 1 ≤ 5 * |k| := by
        rcases min_le_iff.mp (hc_eq ▸ hmc) with h0 | h1 <;> linarith
      have hM9 : M ^ 2 ≤ (9 * |k|) ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr
        ((max_le hxk0_ub (hxk1_ub.trans (by linarith [abs_nonneg k]))).trans (by linarith))
      have hnum_lb : |k| ≤ sortedNumerator toyExpWeight xk := by
        rw [sortedNumerator_toyExpWeight_eq, hs2, hc_eq]; linarith [sortedAbs_nonneg xk 3]
      rw [hs0, hs1, hc_eq] at hden_sq_le
      nlinarith [sq_nonneg |k|, mul_nonneg (by linarith : 0 ≤ 10 * sortedNumerator toyExpWeight xk -
        10 * |k|) (by linarith : 0 ≤ 10 * sortedNumerator toyExpWeight xk + 10 * |k|)]
    · obtain ⟨hs0, hs1, hs2, _⟩ := hsort.2.2 hMc
      have hxk1_le : |2 * k + 1| ≤ |k| :=
        (show |2 * k + 1| = |xk 1| by simp [xk]).trans_le ((le_max_right _ _).trans (hc_eq ▸ hMc))
      have hk_le_one : |k| ≤ 1 := by
        have hsub := abs_sub_abs_le_abs_sub (2 * k) (2 * k + 1)
        rw [show 2 * k - (2 * k + 1) = -1 by ring, abs_neg, abs_one, abs_mul] at hsub
        norm_num at hsub; linarith
      have hk_neg : k < 0 := lt_of_not_ge fun hkn ↦ by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hkn] at hxk1_le; linarith
      have hxk0_ge : 1 / 5 ≤ M := by
        rcases ha with rfl | rfl | rfl
        · have h := abs_add_le (-2 * (3 * k + 1)) (3 * (2 * k + 1))
          rw [show (-2 : ℝ) * (3 * k + 1) + 3 * (2 * k + 1) = 1 by ring, abs_one, abs_mul,
            abs_mul] at h; norm_num at h
          linarith [(show |3 * k + 1| = |xk 0| by simp [xk]).trans_le
              (le_max_left _ |xk 1| : |xk 0| ≤ M),
            (show |2 * k + 1| = |xk 1| by simp [xk]).trans_le
              (le_max_right |xk 0| _ : |xk 1| ≤ M)]
        all_goals refine le_trans ?_ ((le_abs_self (xk 0)).trans (le_max_left _ _))
        all_goals (simp only [xk, Fin.isValue, toyParamVec_apply_zero]; nlinarith)
      have hksq : |k| ^ 2 ≤ 1 := by nlinarith [abs_nonneg k]
      rw [hs0, hs1, hc_eq] at hden_sq_le
      have hnum_lb : 1 / 5 ≤ sortedNumerator toyExpWeight xk := by
        rw [sortedNumerator_toyExpWeight_eq, hs2]; linarith [sortedAbs_nonneg xk 3]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 10 * sortedNumerator toyExpWeight xk - 2)
        (by linarith : 0 ≤ 10 * sortedNumerator toyExpWeight xk + 2)]

/-- For `SortedL1L2.toyExpWeight = ![e^{-5}, e^{-5/2}, 1, 1]`, $k = 0$ is the strict global
minimizer of $R_\omega$ along the feasible affine family `SortedL1L2.toyParamVec a` for every
$a \in \{-3, 7 / 2, 4\}$. -/
theorem toy_sortedL1L2_strict_min {a k : ℝ} (ha : a = -3 ∨ a = 7 / 2 ∨ a = 4) (hk : k ≠ 0) :
    sortedL1L2 toyExpWeight (toyParamVec a 0) < sortedL1L2 toyExpWeight (toyParamVec a k) := by
  by_cases hsmall : |k| ≤ 1 / 6
  · exact toy_sortedL1L2_strict_min_small (by rcases ha with rfl | rfl | rfl <;> norm_num) hk hsmall
  · exact toy_sortedL1L2_strict_min_large ha hk (lt_of_not_ge hsmall)

/-- For $a = -3$, $L_1$ minimization fails: $k = -1 / 2$ has strictly smaller $\ell_1$ norm than
$k = 0$. -/
theorem toy_l1_fails_neg_three :
    (toyParamVec (-3) (-1 / 2)).l1Norm < (toyParamVec (-3) 0).l1Norm := by
  rw [fin4_l1Norm_toy, fin4_l1Norm_toy]; norm_num

/-- For $a = 4$, every vector `toyParamVec 4 k` with $k \in [0, 1 / 4]$ is a global
$\ell_1$-minimizer of $A(4) x = b$ (attaining minimum objective $2$), `toyParamVec 4` is
injective (yielding infinitely many distinct global minimizers), and
`toyParamVec 4 (1 / 4) ≠ toyParamVec 4 0`. -/
theorem toy_l1_multiple_min_four :
    (∀ k ∈ Set.Icc (0 : ℝ) (1 / 4),
      (toyMatrix 4).toEuclideanLin (toyParamVec 4 k) = toyRHS ∧
      (toyParamVec 4 k).l1Norm = 2 ∧
      ∀ x : EuclideanSpace ℝ (Fin 4),
        (toyMatrix 4).toEuclideanLin x = toyRHS → (toyParamVec 4 k).l1Norm ≤ x.l1Norm) ∧
    Function.Injective (toyParamVec 4) ∧
    toyParamVec 4 (1 / 4) ≠ toyParamVec 4 0 := by
  have hmin_all : ∀ k : ℝ, 2 ≤ (toyParamVec 4 k).l1Norm := fun k ↦ by
    rw [fin4_l1Norm_toy]
    rcases le_total k 0 with hk0 | hk0
    · linarith [le_abs_self (-4 * k + 1), le_abs_self (2 * k + 1), neg_le_abs k]
    · rcases le_total k (1 / 4) with hk14 | hk14
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg hk0]; linarith
      · linarith [neg_le_abs (-4 * k + 1), le_abs_self (2 * k + 1), le_abs_self k]
  refine ⟨fun k hk ↦ ⟨(toyMatrix_mul_eq_toyRHS_iff 4 _).mpr ⟨k, rfl⟩, ?_, fun x hx ↦ ?_⟩,
    fun k₁ k₂ h ↦ ?_, fun heq ↦ ?_⟩
  · rw [fin4_l1Norm_toy, abs_of_nonneg (by linarith [hk.2]), abs_of_nonneg (by linarith [hk.1]),
      abs_of_nonneg hk.1]; ring
  · obtain ⟨k', rfl⟩ := (toyMatrix_mul_eq_toyRHS_iff 4 x).mp hx
    rw [fin4_l1Norm_toy, abs_of_nonneg (by linarith [hk.2]), abs_of_nonneg (by linarith [hk.1]),
      abs_of_nonneg hk.1]
    linarith [hmin_all k']
  · simpa using congr_arg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) h
  · have h2 := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) heq; norm_num at h2

/-- For $a = -3$, the classical $L_1 / L_2$ model ($\omega \equiv 1 / 2$) strictly attains its
unique global minimum at $k = 0$. -/
theorem toy_l1l2_min_neg_three {k : ℝ} (hk : k ≠ 0) :
    sortedL1L2 (fun _ : Fin 4 ↦ (1 : ℝ) / 2) (toyParamVec (-3) 0) <
      sortedL1L2 (fun _ : Fin 4 ↦ (1 : ℝ) / 2) (toyParamVec (-3) k) := by
  rw [sortedL1L2_const_half rfl, sortedL1L2_const_half rfl]
  set xk := toyParamVec (-3) k
  rw [(toyParamVec_zero_l1Norm_norm (-3)).1, (toyParamVec_zero_l1Norm_norm (-3)).2,
    div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (norm_pos_iff.mpr (toyParamVec_ne_zero hk))]
  have hsq : (2 * ‖xk‖) ^ 2 < (xk.l1Norm * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_four, fin4_l1Norm]
    simp only [xk, Fin.isValue, toyParamVec_apply_zero, toyParamVec_apply_one,
      toyParamVec_apply_two, toyParamVec_apply_three, neg_neg]
    rcases le_or_gt 0 k with hkn | hkn
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg hkn]
      nlinarith [lt_of_le_of_ne hkn (Ne.symm hk)]
    · rw [abs_of_neg hkn]; rcases le_or_gt (-1 / 3) k with hk13 | hk13
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; nlinarith
      · rw [abs_of_neg (by linarith)]; rcases le_or_gt (-1 / 2) k with hk12 | hk12
        · rw [abs_of_nonneg (by linarith)]
          nlinarith [show 0 < -(21 * k ^ 2 + 20 * k + 4) by nlinarith]
        · rw [abs_of_neg (by linarith)]; nlinarith
  exact (sq_lt_sq₀ (by positivity) (mul_nonneg (EuclideanSpace.l1Norm_nonneg xk)
    (Real.sqrt_nonneg 2))).mp hsq

/-- For $a = 7 / 2$, the classical $L_1 / L_2$ model ($\omega \equiv 1 / 2$) fails at
$k = 1 / 4$. -/
theorem toy_l1l2_fails_three_half :
    sortedL1L2 (fun _ : Fin 4 ↦ (1 : ℝ) / 2) (toyParamVec (7 / 2) (1 / 4)) <
      sortedL1L2 (fun _ : Fin 4 ↦ (1 : ℝ) / 2) (toyParamVec (7 / 2) 0) := by
  rw [sortedL1L2_const_half rfl, sortedL1L2_const_half rfl,
    show ‖toyParamVec (7 / 2) (1 / 4)‖ = Real.sqrt (153 / 64) by rw [fin4_norm_toy]; norm_num,
    show (toyParamVec (7 / 2) (1 / 4)).l1Norm = 17 / 8 by rw [fin4_l1Norm_toy]; norm_num,
    (toyParamVec_zero_l1Norm_norm (7 / 2)).1, (toyParamVec_zero_l1Norm_norm (7 / 2)).2,
    div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))]
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp
    (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)

/-- For $a = 4$, the classical $L_1 / L_2$ model ($\omega \equiv 1 / 2$) fails at $k = 1 / 4$. -/
theorem toy_l1l2_fails_four :
    sortedL1L2 (fun _ : Fin 4 ↦ (1 : ℝ) / 2) (toyParamVec 4 (1 / 4)) <
      sortedL1L2 (fun _ : Fin 4 ↦ (1 : ℝ) / 2) (toyParamVec 4 0) := by
  rw [sortedL1L2_const_half rfl, sortedL1L2_const_half rfl,
    show ‖toyParamVec 4 (1 / 4)‖ = Real.sqrt (19 / 8) by rw [fin4_norm_toy]; norm_num,
    show (toyParamVec 4 (1 / 4)).l1Norm = 2 by rw [fin4_l1Norm_toy]; norm_num,
    (toyParamVec_zero_l1Norm_norm 4).1, (toyParamVec_zero_l1Norm_norm 4).2,
    div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)

/-- The $L_1 - L_2$ model fails in all three toy-example cases $a \in \{-3, 7 / 2, 4\}$. -/
theorem toy_l1_sub_l2_fails :
    ((toyParamVec (-3) (-1 / 3)).l1Norm - ‖toyParamVec (-3) (-1 / 3)‖ <
      (toyParamVec (-3) 0).l1Norm - ‖toyParamVec (-3) 0‖) ∧
    ((toyParamVec (7 / 2) (1 / 4)).l1Norm - ‖toyParamVec (7 / 2) (1 / 4)‖ <
      (toyParamVec (7 / 2) 0).l1Norm - ‖toyParamVec (7 / 2) 0‖) ∧
    ((toyParamVec 4 (1 / 4)).l1Norm - ‖toyParamVec 4 (1 / 4)‖ <
      (toyParamVec 4 0).l1Norm - ‖toyParamVec 4 0‖) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (toyParamVec (-3) (-1 / 3)).l1Norm = 1 by rw [fin4_l1Norm_toy]; norm_num,
      show ‖toyParamVec (-3) (-1 / 3)‖ = Real.sqrt (1 / 3) by rw [fin4_norm_toy]; norm_num,
      (toyParamVec_zero_l1Norm_norm (-3)).1, (toyParamVec_zero_l1Norm_norm (-3)).2]
    have hlt : 1 / 3 < Real.sqrt (1 / 3) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hsq : Real.sqrt 2 < 1 + Real.sqrt (1 / 3) := (Real.sqrt_lt' (by positivity)).mpr
      (by rw [add_sq, one_pow, mul_one, Real.sq_sqrt (by norm_num)]; linarith [hlt])
    linarith
  · rw [show (toyParamVec (7 / 2) (1 / 4)).l1Norm = 17 / 8 by rw [fin4_l1Norm_toy]; norm_num,
      show ‖toyParamVec (7 / 2) (1 / 4)‖ = Real.sqrt (153 / 64) by rw [fin4_norm_toy]; norm_num,
      (toyParamVec_zero_l1Norm_norm (7 / 2)).1, (toyParamVec_zero_l1Norm_norm (7 / 2)).2]
    have h3 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsq : 1 / 8 + Real.sqrt 2 < Real.sqrt (153 / 64) := (Real.lt_sqrt (by positivity)).mpr
      (by rw [add_sq, Real.sq_sqrt (by norm_num)]; linarith)
    linarith
  · rw [show (toyParamVec 4 (1 / 4)).l1Norm = 2 by rw [fin4_l1Norm_toy]; norm_num,
      show ‖toyParamVec 4 (1 / 4)‖ = Real.sqrt (19 / 8) by rw [fin4_norm_toy]; norm_num,
      (toyParamVec_zero_l1Norm_norm 4).1, (toyParamVec_zero_l1Norm_norm 4).2]
    linarith [Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 19 / 8)]

end ToyExample

end Papers.arxiv_2308_04125

end
