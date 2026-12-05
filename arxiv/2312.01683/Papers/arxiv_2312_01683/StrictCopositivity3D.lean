module

public import Papers.arxiv_2312_01683.Defs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, Jinjie Liu, "Copositivity
   criteria of a class of fourth order 3-dimensional symmetric tensors", arXiv:2312.01683,
   https://arxiv.org/abs/2312.01683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Strict Copositivity Criteria for 4th-Order 3-Dimensional Symmetric Tensors (Section 3.1)

Formalizes Section 3.1 of `arXiv:2312.01683`:
- Corollary 3.2 (`\label{cor:32}`, `main.tex:350-356`) and Theorem 3.1 (`\label{thm:31}`,
  `main.tex:311-343`);
- Theorem 3.3 (`\label{thm:33}`, `main.tex:358-425`): both the paper's sufficiency theorem
  (`thm33_sufficiency`), the concrete counterexample (`cexThm33`, `thm33_counterexample`) showing
  that `t₁₁₂₂ = -1, t₁₁₃₃ = t₂₂₃₃ = 1` is also strictly copositive when
  `t₁₁₂₃ = t₁₂₂₃ = -1, t₁₂₃₃ = 1`, and the sharp repaired necessary and sufficient
  characterization (`thm33_iff_repaired`);
- Theorem 3.4 (`\label{thm:34}`, `main.tex:428-433`): both the paper's sufficiency theorem
  (`thm34_sufficiency`) and the complete sharp necessary and sufficient characterization
  (`thm34_iff_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2312_01683

open CubicTensor Matrix

/-! ### Section 3.1: Standing Hypotheses and Cubic Polynomial Helpers -/

/-- Standing assumptions of Section 3.1 (`main.tex:311, 358, 428`): a 4th-order 3-dimensional
symmetric tensor `T` with `|T idx| = 1`, `T ![i,i,i,i] = 1`, and `T ![i,i,i,j] = 1` for all
distinct `i, j ∈ {0, 1, 2}`. -/
def IsUnitDiag31 (T : CubicTensor 4 3 ℝ) : Prop :=
  T.IsSymmetric ∧
  (∀ idx : Fin 4 → Fin 3, |T idx| = 1) ∧
  (∀ i : Fin 3, T ![i, i, i, i] = 1) ∧
  (∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 1)

theorem isUnitDiag31_def (T : CubicTensor 4 3 ℝ) :
    IsUnitDiag31 T =
      (T.IsSymmetric ∧
        (∀ idx : Fin 4 → Fin 3, |T idx| = 1) ∧
        (∀ i : Fin 3, T ![i, i, i, i] = 1) ∧
        (∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 1)) := rfl

@[simp] theorem isUnitDiag31_iff (T : CubicTensor 4 3 ℝ) :
    IsUnitDiag31 T ↔
      T.IsSymmetric ∧
      (∀ idx : Fin 4 → Fin 3, |T idx| = 1) ∧
      (∀ i : Fin 3, T ![i, i, i, i] = 1) ∧
      (∀ i j : Fin 3, i ≠ j → T ![i, i, i, j] = 1) := Iff.rfl

private lemma IsSymmetric.apply_jiii {n : ℕ} {T : CubicTensor 4 n ℝ} (hT : T.IsSymmetric)
    (i j : Fin n) : T ![j, i, i, i] = T ![i, i, i, j] := by
  have h : (![j, i, i, i] : Fin 4 → Fin n) = ![i, i, i, j] ∘ Equiv.swap 0 3 := by
    funext k; fin_cases k <;> rfl
  rw [h, hT]

private lemma IsUnitDiag31.entry_eq_one_or_neg_one {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (idx : Fin 4 → Fin 3) : T idx = 1 ∨ T idx = -1 :=
  abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (h.2.1 idx)

private lemma IsUnitDiag31.neg_one_le {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (idx : Fin 4 → Fin 3) : -1 ≤ T idx :=
  (abs_le.mp (le_of_eq (h.2.1 idx))).1

private lemma IsUnitDiag31.jiii_eq_one {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (i j : Fin 3) (hij : i ≠ j) : T ![j, i, i, i] = 1 := by
  rw [IsSymmetric.apply_jiii h.1 i j]
  exact h.2.2.2 i j hij

private lemma cubic_sum_sub_add_two_cube (a b c : ℝ) :
    a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b ^ 2 - 3 * a * c ^ 2 +
      3 * a ^ 2 * b + 3 * a ^ 2 * c + 3 * b ^ 2 * c + 3 * b * c ^ 2 - 6 * a * b * c =
    a ^ 3 + (b + c) * ((b + c - (3 / 2 : ℝ) * a) ^ 2 + (3 / 4 : ℝ) * a ^ 2) := by
  ring

private lemma cubic_sum_sub_add_two_cube_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b ^ 2 - 3 * a * c ^ 2 +
      3 * a ^ 2 * b + 3 * a ^ 2 * c + 3 * b ^ 2 * c + 3 * b * c ^ 2 - 6 * a * b * c := by
  rw [cubic_sum_sub_add_two_cube]
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  have hrest : 0 ≤ (b + c) * ((b + c - (3 / 2 : ℝ) * a) ^ 2 + (3 / 4 : ℝ) * a ^ 2) :=
    mul_nonneg (add_nonneg hb hc)
      (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg a)))
  linarith

private lemma cubic_binary_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 < a ^ 3 + b ^ 3 - 3 * a * b ^ 2 + 3 * a ^ 2 * b := by
  have h := cubic_sum_sub_add_two_cube_pos ha hb le_rfl
  ring_nf at h ⊢
  exact h

/-! ### Section 3.1: Corollary 3.2 and Theorem 3.1 -/

/-- **Corollary 3.2 (`\label{cor:32}`, `main.tex:350-356`)**:
Let `T` be a 4th-order 3-dimensional symmetric tensor satisfying `T ![i,i,i,i] ≥ 1`,
`T ![i,i,i,j] ≥ 1`, and `T ![i,i,j,j] ≥ -1` for all `i ≠ j`. If at least two of
`{T ![0,0,1,2], T ![0,1,1,2], T ![0,1,2,2]}` are `≥ 1` and the third is `≥ -1`, then `T` is
strictly copositive. -/
theorem cor32_isStrictlyCopositive {T : CubicTensor 4 3 ℝ} (hT : T.IsSymmetric)
    (hiiii : ∀ i : Fin 3, 1 ≤ T ![i, i, i, i])
    (hiiij : ∀ i j : Fin 3, i ≠ j → 1 ≤ T ![i, i, i, j])
    (hiijj : ∀ i j : Fin 3, i ≠ j → -1 ≤ T ![i, i, j, j])
    (h123 :
      (-1 ≤ T ![0, 0, 1, 2] ∧ 1 ≤ T ![0, 1, 1, 2] ∧ 1 ≤ T ![0, 1, 2, 2]) ∨
      (1 ≤ T ![0, 0, 1, 2] ∧ -1 ≤ T ![0, 1, 1, 2] ∧ 1 ≤ T ![0, 1, 2, 2]) ∨
      (1 ≤ T ![0, 0, 1, 2] ∧ 1 ≤ T ![0, 1, 1, 2] ∧ -1 ≤ T ![0, 1, 2, 2])) :
    T.IsStrictlyCopositive := by
  rw [IsSymmetric.isStrictlyCopositive_iff_isStrictlySemipositive (by decide) hT]
  intro x hx0 hx_ne
  have h0000 := hiiii 0
  have h1111 := hiiii 1
  have h2222 := hiiii 2
  have h0001 := hiiij 0 1 (by decide)
  have h0002 := hiiij 0 2 (by decide)
  have h1112 := hiiij 1 2 (by decide)
  have h0111 : 1 ≤ T ![0, 1, 1, 1] := by
    rw [IsSymmetric.apply_jiii hT 1 0]; exact hiiij 1 0 (by decide)
  have h0222 : 1 ≤ T ![0, 2, 2, 2] := by
    rw [IsSymmetric.apply_jiii hT 2 0]; exact hiiij 2 0 (by decide)
  have h1222 : 1 ≤ T ![1, 2, 2, 2] := by
    rw [IsSymmetric.apply_jiii hT 2 1]; exact hiiij 2 1 (by decide)
  have h0011 := hiijj 0 1 (by decide)
  have h0022 := hiijj 0 2 (by decide)
  have h1122 := hiijj 1 2 (by decide)
  have hx0_0 := hx0 0
  have hx0_1 := hx0 1
  have hx0_2 := hx0 2
  rcases h123 with ⟨h0012, h0112, h0122⟩ | ⟨h0012, h0112, h0122⟩ | ⟨h0012, h0112, h0122⟩
  · by_cases hx0_pos : 0 < x 0
    · refine ⟨0, hx0_pos, ?_⟩
      rw [IsSymmetric.vecContract_four_three_zero hT x]
      have hpos := cubic_sum_sub_add_two_cube_pos hx0_pos hx0_1 hx0_2
      nlinarith [pow_nonneg hx0_0 3, pow_nonneg hx0_1 3, pow_nonneg hx0_2 3,
        mul_nonneg hx0_0 (sq_nonneg (x 1)), mul_nonneg hx0_0 (sq_nonneg (x 2)),
        mul_nonneg (sq_nonneg (x 0)) hx0_1, mul_nonneg (sq_nonneg (x 0)) hx0_2,
        mul_nonneg (sq_nonneg (x 1)) hx0_2, mul_nonneg hx0_1 (sq_nonneg (x 2)),
        mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
    · have hx0_eq : x 0 = 0 := le_antisymm (not_lt.mp hx0_pos) hx0_0
      by_cases hx1_pos : 0 < x 1
      · refine ⟨1, hx1_pos, ?_⟩
        rw [IsSymmetric.vecContract_four_three_one hT x, hx0_eq]
        have hpos := cubic_binary_pos hx1_pos hx0_2
        nlinarith [pow_nonneg hx0_1 3, pow_nonneg hx0_2 3,
          mul_nonneg hx0_1 (sq_nonneg (x 2)), mul_nonneg (sq_nonneg (x 1)) hx0_2]
      · have hx1_eq : x 1 = 0 := le_antisymm (not_lt.mp hx1_pos) hx0_1
        have hx2_pos : 0 < x 2 := by
          refine lt_of_le_of_ne hx0_2 (Ne.symm fun hx2_eq ↦ hx_ne ?_)
          ext i; fin_cases i <;> assumption
        refine ⟨2, hx2_pos, ?_⟩
        rw [IsSymmetric.vecContract_four_three_two hT x, hx0_eq, hx1_eq]
        ring_nf
        nlinarith only [h2222, pow_pos hx2_pos 3]
  · by_cases hx1_pos : 0 < x 1
    · refine ⟨1, hx1_pos, ?_⟩
      rw [IsSymmetric.vecContract_four_three_one hT x]
      have hpos := cubic_sum_sub_add_two_cube_pos hx1_pos hx0_0 hx0_2
      nlinarith [pow_nonneg hx0_0 3, pow_nonneg hx0_1 3, pow_nonneg hx0_2 3,
        mul_nonneg (sq_nonneg (x 0)) hx0_1, mul_nonneg hx0_1 (sq_nonneg (x 2)),
        mul_nonneg hx0_0 (sq_nonneg (x 1)), mul_nonneg (sq_nonneg (x 1)) hx0_2,
        mul_nonneg (sq_nonneg (x 0)) hx0_2, mul_nonneg hx0_0 (sq_nonneg (x 2)),
        mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
    · have hx1_eq : x 1 = 0 := le_antisymm (not_lt.mp hx1_pos) hx0_1
      by_cases hx0_pos : 0 < x 0
      · refine ⟨0, hx0_pos, ?_⟩
        rw [IsSymmetric.vecContract_four_three_zero hT x, hx1_eq]
        have hpos := cubic_binary_pos hx0_pos hx0_2
        nlinarith [pow_nonneg hx0_0 3, pow_nonneg hx0_2 3,
          mul_nonneg hx0_0 (sq_nonneg (x 2)), mul_nonneg (sq_nonneg (x 0)) hx0_2]
      · have hx0_eq : x 0 = 0 := le_antisymm (not_lt.mp hx0_pos) hx0_0
        have hx2_pos : 0 < x 2 := by
          refine lt_of_le_of_ne hx0_2 (Ne.symm fun hx2_eq ↦ hx_ne ?_)
          ext i; fin_cases i <;> assumption
        refine ⟨2, hx2_pos, ?_⟩
        rw [IsSymmetric.vecContract_four_three_two hT x, hx0_eq, hx1_eq]
        ring_nf
        nlinarith only [h2222, pow_pos hx2_pos 3]
  · by_cases hx2_pos : 0 < x 2
    · refine ⟨2, hx2_pos, ?_⟩
      rw [IsSymmetric.vecContract_four_three_two hT x]
      have hpos := cubic_sum_sub_add_two_cube_pos hx2_pos hx0_0 hx0_1
      nlinarith [pow_nonneg hx0_0 3, pow_nonneg hx0_1 3, pow_nonneg hx0_2 3,
        mul_nonneg (sq_nonneg (x 0)) hx0_2, mul_nonneg (sq_nonneg (x 1)) hx0_2,
        mul_nonneg hx0_0 (sq_nonneg (x 2)), mul_nonneg hx0_1 (sq_nonneg (x 2)),
        mul_nonneg (sq_nonneg (x 0)) hx0_1, mul_nonneg hx0_0 (sq_nonneg (x 1)),
        mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
    · have hx2_eq : x 2 = 0 := le_antisymm (not_lt.mp hx2_pos) hx0_2
      by_cases hx0_pos : 0 < x 0
      · refine ⟨0, hx0_pos, ?_⟩
        rw [IsSymmetric.vecContract_four_three_zero hT x, hx2_eq]
        have hpos := cubic_binary_pos hx0_pos hx0_1
        nlinarith [pow_nonneg hx0_0 3, pow_nonneg hx0_1 3,
          mul_nonneg hx0_0 (sq_nonneg (x 1)), mul_nonneg (sq_nonneg (x 0)) hx0_1]
      · have hx0_eq : x 0 = 0 := le_antisymm (not_lt.mp hx0_pos) hx0_0
        have hx1_pos : 0 < x 1 := by
          refine lt_of_le_of_ne hx0_1 (Ne.symm fun hx1_eq ↦ hx_ne ?_)
          ext i; fin_cases i <;> assumption
        refine ⟨1, hx1_pos, ?_⟩
        rw [IsSymmetric.vecContract_four_three_one hT x, hx0_eq, hx2_eq]
        ring_nf
        nlinarith only [h1111, pow_pos hx1_pos 3]

/-- **Theorem 3.1 (`\label{thm:31}`, `main.tex:311-343`)**:
Let `T` be a 4th-order 3-dimensional symmetric tensor with
`|T idx| = T ![i,i,i,i] = T ![i,i,i,j] = 1` for all `i ≠ j`. If at most one of
`{T ![0,0,1,2], T ![0,1,1,2], T ![0,1,2,2]}` is `-1`, then `T` is strictly copositive. -/
theorem thm31_isStrictlyCopositive {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (hatmost :
      (T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1)) :
    T.IsStrictlyCopositive := by
  refine cor32_isStrictlyCopositive h.1
    (fun i ↦ (h.2.2.1 i).ge)
    (fun i j hij ↦ (h.2.2.2 i j hij).ge)
    (fun i j _ ↦ h.neg_one_le ![i, i, j, j]) ?_
  rcases hatmost with ⟨h2, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h.neg_one_le ![0, 0, 1, 2], h2.ge, h3.ge⟩
  · exact Or.inr (Or.inl ⟨h1.ge, h.neg_one_le ![0, 1, 1, 2], h3.ge⟩)
  · exact Or.inr (Or.inr ⟨h1.ge, h2.ge, h.neg_one_le ![0, 1, 2, 2]⟩)

/-! ### Section 3.1: Theorem 3.3 (Sufficiency, Counterexample, and Repaired Iff) -/

private lemma thm33_vecContract_identity (a b c : ℝ) :
    a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b ^ 2 + 3 * a * c ^ 2 +
      3 * a ^ 2 * b + 3 * a ^ 2 * c - 3 * b ^ 2 * c - 3 * b * c ^ 2 - 6 * a * b * c =
    (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b ^ 2 - 3 * a * c ^ 2 +
      3 * a ^ 2 * b + 3 * a ^ 2 * c + 3 * b ^ 2 * c + 3 * b * c ^ 2 - 6 * a * b * c) +
    6 * b ^ 2 * (a - c) + 6 * c ^ 2 * (a - b) := by
  ring

private lemma thm33_case2_vec1_identity (a b c : ℝ) :
    a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b ^ 2 - 3 * a * c ^ 2 +
      3 * a ^ 2 * b + 3 * a ^ 2 * c - 3 * b ^ 2 * c + 3 * b * c ^ 2 - 6 * a * b * c =
    (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b ^ 2 - 3 * a * c ^ 2 +
      3 * a ^ 2 * b + 3 * a ^ 2 * c + 3 * b ^ 2 * c + 3 * b * c ^ 2 - 6 * a * b * c) +
    6 * b ^ 2 * (a - c) := by
  ring

private lemma thm33_case2_vec3_identity (a b c : ℝ) :
    a ^ 3 + b ^ 3 + c ^ 3 - 3 * a ^ 2 * c - 3 * b ^ 2 * c +
      3 * a * c ^ 2 + 3 * b * c ^ 2 - 3 * a ^ 2 * b - 3 * a * b ^ 2 + 6 * a * b * c =
    (c ^ 3 + a ^ 3 + b ^ 3 - 3 * c * a ^ 2 - 3 * c * b ^ 2 +
      3 * c ^ 2 * a + 3 * c ^ 2 * b + 3 * a ^ 2 * b + 3 * a * b ^ 2 - 6 * c * a * b) +
    6 * a * b * ((c - b) + (c - a)) := by
  ring

private lemma isUnitDiag31_vecContract_setup {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T) :
    T.IsSymmetric ∧
    T ![0, 0, 0, 0] = 1 ∧ T ![1, 1, 1, 1] = 1 ∧ T ![2, 2, 2, 2] = 1 ∧
    T ![0, 0, 0, 1] = 1 ∧ T ![0, 0, 0, 2] = 1 ∧ T ![1, 1, 1, 2] = 1 ∧
    T ![0, 1, 1, 1] = 1 ∧ T ![0, 2, 2, 2] = 1 ∧ T ![1, 2, 2, 2] = 1 :=
  ⟨h.1, h.2.2.1 0, h.2.2.1 1, h.2.2.1 2,
    h.2.2.2 0 1 (by decide), h.2.2.2 0 2 (by decide), h.2.2.2 1 2 (by decide),
    h.jiii_eq_one 1 0 (by decide), h.jiii_eq_one 2 0 (by decide), h.jiii_eq_one 2 1 (by decide)⟩

/-- **Theorem 3.3(1) Sufficiency (`\label{thm:33}`, `main.tex:383-403`)**:
Under `IsUnitDiag31 T`, if `T ![0,0,1,2] = T ![0,1,1,2] = T ![0,1,2,2] = -1` and
`T ![0,0,1,1] = T ![0,0,2,2] = T ![1,1,2,2] = 1`, then `T` is strictly copositive. -/
theorem thm33_sufficiency_case1 {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (h1122 : T ![0, 0, 1, 1] = 1) (h1133 : T ![0, 0, 2, 2] = 1) (h2233 : T ![1, 1, 2, 2] = 1) :
    T.IsStrictlyCopositive := by
  obtain ⟨hT, h0000, h1111, h2222, h0001, h0002, h1112, h0111, h0222, h1222⟩ :=
    isUnitDiag31_vecContract_setup h
  rw [IsSymmetric.isStrictlyCopositive_iff_isStrictlySemipositive (by decide) hT]
  intro x hx0 hx_ne
  have h0012 := h.neg_one_le ![0, 0, 1, 2]
  have h0112 := h.neg_one_le ![0, 1, 1, 2]
  have h0122 := h.neg_one_le ![0, 1, 2, 2]
  have hx0_0 := hx0 0
  have hx0_1 := hx0 1
  have hx0_2 := hx0 2
  by_cases hmax0 : x 1 ≤ x 0 ∧ x 2 ≤ x 0
  · have hx0_pos : 0 < x 0 := by
      refine lt_of_le_of_ne hx0_0 (Ne.symm fun h0 ↦ hx_ne ?_)
      have h1 : x 1 = 0 := le_antisymm (hmax0.1.trans_eq h0) hx0_1
      have h2 : x 2 = 0 := le_antisymm (hmax0.2.trans_eq h0) hx0_2
      ext i; fin_cases i <;> assumption
    refine ⟨0, hx0_pos, ?_⟩
    rw [IsSymmetric.vecContract_four_three_zero hT x,
      h0000, h0111, h0222, h1122, h1133, h0001, h0002]
    have hpos := cubic_sum_sub_add_two_cube_pos hx0_pos hx0_1 hx0_2
    have hid := thm33_vecContract_identity (x 0) (x 1) (x 2)
    have hd1 : 0 ≤ 6 * x 1 ^ 2 * (x 0 - x 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hmax0.2)
    have hd2 : 0 ≤ 6 * x 2 ^ 2 * (x 0 - x 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hmax0.1)
    nlinarith only [hpos, hid, hd1, hd2, h0112, h0122, h0012,
      mul_nonneg (sq_nonneg (x 1)) hx0_2, mul_nonneg hx0_1 (sq_nonneg (x 2)),
      mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
  · by_cases hmax1 : x 0 ≤ x 1 ∧ x 2 ≤ x 1
    · have hx1_pos : 0 < x 1 := by
        refine lt_of_le_of_ne hx0_1 (Ne.symm fun h1 ↦ hx_ne ?_)
        have h0 : x 0 = 0 := le_antisymm (hmax1.1.trans_eq h1) hx0_0
        have h2 : x 2 = 0 := le_antisymm (hmax1.2.trans_eq h1) hx0_2
        ext i; fin_cases i <;> assumption
      refine ⟨1, hx1_pos, ?_⟩
      rw [IsSymmetric.vecContract_four_three_one hT x,
        h0001, h1111, h1222, h1122, h2233, h0111, h1112]
      have hpos := cubic_sum_sub_add_two_cube_pos hx1_pos hx0_0 hx0_2
      have hid := thm33_vecContract_identity (x 1) (x 0) (x 2)
      have hd1 : 0 ≤ 6 * x 0 ^ 2 * (x 1 - x 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hmax1.2)
      have hd2 : 0 ≤ 6 * x 2 ^ 2 * (x 1 - x 0) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hmax1.1)
      nlinarith only [hpos, hid, hd1, hd2, h0012, h0122, h0112,
        mul_nonneg (sq_nonneg (x 0)) hx0_2, mul_nonneg hx0_0 (sq_nonneg (x 2)),
        mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
    · have hmax2 : x 0 ≤ x 2 ∧ x 1 ≤ x 2 := by
        constructor <;> by_contra hlt <;> push Not at hlt
        · by_cases h10 : x 1 ≤ x 0
          · exact hmax0 ⟨h10, hlt.le⟩
          · push Not at h10
            exact hmax1 ⟨h10.le, (hlt.trans h10).le⟩
        · by_cases h01 : x 0 ≤ x 1
          · exact hmax1 ⟨h01, hlt.le⟩
          · push Not at h01
            exact hmax0 ⟨h01.le, (hlt.trans h01).le⟩
      have hx2_pos : 0 < x 2 := by
        refine lt_of_le_of_ne hx0_2 (Ne.symm fun h2 ↦ hx_ne ?_)
        have h0 : x 0 = 0 := le_antisymm (hmax2.1.trans_eq h2) hx0_0
        have h1 : x 1 = 0 := le_antisymm (hmax2.2.trans_eq h2) hx0_1
        ext i; fin_cases i <;> assumption
      refine ⟨2, hx2_pos, ?_⟩
      rw [IsSymmetric.vecContract_four_three_two hT x,
        h0002, h1112, h2222, h1133, h2233, h0222, h1222]
      have hpos := cubic_sum_sub_add_two_cube_pos hx2_pos hx0_0 hx0_1
      have hid := thm33_vecContract_identity (x 2) (x 0) (x 1)
      have hd1 : 0 ≤ 6 * x 0 ^ 2 * (x 2 - x 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hmax2.2)
      have hd2 : 0 ≤ 6 * x 1 ^ 2 * (x 2 - x 0) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hmax2.1)
      nlinarith only [hpos, hid, hd1, hd2, h0012, h0112, h0122,
        mul_nonneg (sq_nonneg (x 0)) hx0_1, mul_nonneg hx0_0 (sq_nonneg (x 1)),
        mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]

private lemma thm33_sufficiency_case2_a {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (h1233 : T ![0, 1, 2, 2] = 1) (h1122' : T ![0, 0, 1, 1] = 1) :
    T.IsStrictlyCopositive := by
  obtain ⟨hT, h0000, h1111, h2222, h0001, h0002, h1112, h0111, h0222, h1222⟩ :=
    isUnitDiag31_vecContract_setup h
  rw [IsSymmetric.isStrictlyCopositive_iff_isStrictlySemipositive (by decide) hT]
  intro x hx0 hx_ne
  have h0022 := h.neg_one_le ![0, 0, 2, 2]
  have h1122 := h.neg_one_le ![1, 1, 2, 2]
  have h0012 := h.neg_one_le ![0, 0, 1, 2]
  have h0112 := h.neg_one_le ![0, 1, 1, 2]
  have hx0_0 := hx0 0
  have hx0_1 := hx0 1
  have hx0_2 := hx0 2
  by_cases hc0 : x 2 ≤ x 0 ∧ 0 < x 0
  · refine ⟨0, hc0.2, ?_⟩
    rw [IsSymmetric.vecContract_four_three_zero hT x,
      h0000, h0111, h0222, h1122', h0001, h0002, h1233]
    have hpos := cubic_sum_sub_add_two_cube_pos hc0.2 hx0_1 hx0_2
    have hid := thm33_case2_vec1_identity (x 0) (x 1) (x 2)
    have hd : 0 ≤ 6 * x 1 ^ 2 * (x 0 - x 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hc0.1)
    nlinarith only [hpos, hid, hd, h0022, h0112, h0012,
      mul_nonneg hx0_0 (sq_nonneg (x 2)), mul_nonneg (sq_nonneg (x 1)) hx0_2,
      mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
  · by_cases hc1 : x 2 ≤ x 1 ∧ 0 < x 1
    · refine ⟨1, hc1.2, ?_⟩
      rw [IsSymmetric.vecContract_four_three_one hT x,
        h0001, h1111, h1222, h1122', h0111, h1112, h1233]
      have hpos := cubic_sum_sub_add_two_cube_pos hc1.2 hx0_0 hx0_2
      have hid := thm33_case2_vec1_identity (x 1) (x 0) (x 2)
      have hd : 0 ≤ 6 * x 0 ^ 2 * (x 1 - x 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hc1.1)
      nlinarith only [hpos, hid, hd, h1122, h0012, h0112,
        mul_nonneg hx0_1 (sq_nonneg (x 2)), mul_nonneg (sq_nonneg (x 0)) hx0_2,
        mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
    · have hc2 : x 0 ≤ x 2 ∧ x 1 ≤ x 2 ∧ 0 < x 2 := by
        have h02 : x 0 ≤ x 2 := by
          by_contra hlt; push Not at hlt
          exact hc0 ⟨hlt.le, lt_of_le_of_lt hx0_2 hlt⟩
        have h12 : x 1 ≤ x 2 := by
          by_contra hlt; push Not at hlt
          exact hc1 ⟨hlt.le, lt_of_le_of_lt hx0_2 hlt⟩
        refine ⟨h02, h12, lt_of_le_of_ne hx0_2 (Ne.symm fun h2 ↦ hx_ne ?_)⟩
        have h0 : x 0 = 0 := le_antisymm (h02.trans_eq h2) hx0_0
        have h1 : x 1 = 0 := le_antisymm (h12.trans_eq h2) hx0_1
        ext i; fin_cases i <;> assumption
      refine ⟨2, hc2.2.2, ?_⟩
      rw [IsSymmetric.vecContract_four_three_two hT x,
        h0002, h1112, h2222, h0222, h1222, h1233]
      have hpos := cubic_sum_sub_add_two_cube_pos hc2.2.2 hx0_0 hx0_1
      have hid := thm33_case2_vec3_identity (x 0) (x 1) (x 2)
      have hd : 0 ≤ 6 * x 0 * x 1 * ((x 2 - x 1) + (x 2 - x 0)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0_0) hx0_1)
          (add_nonneg (sub_nonneg.mpr hc2.2.1) (sub_nonneg.mpr hc2.1))
      nlinarith only [hpos, hid, hd, h0022, h1122, h0012, h0112,
        mul_nonneg (sq_nonneg (x 0)) hx0_2, mul_nonneg (sq_nonneg (x 1)) hx0_2,
        mul_nonneg (sq_nonneg (x 0)) hx0_1, mul_nonneg hx0_0 (sq_nonneg (x 1))]

private lemma thm33_sufficiency_case2_b {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (h1223 : T ![0, 1, 1, 2] = 1) (h1133' : T ![0, 0, 2, 2] = 1) :
    T.IsStrictlyCopositive := by
  obtain ⟨hT, h0000, h1111, h2222, h0001, h0002, h1112, h0111, h0222, h1222⟩ :=
    isUnitDiag31_vecContract_setup h
  rw [IsSymmetric.isStrictlyCopositive_iff_isStrictlySemipositive (by decide) hT]
  intro x hx0 hx_ne
  have h0011 := h.neg_one_le ![0, 0, 1, 1]
  have h1122 := h.neg_one_le ![1, 1, 2, 2]
  have h0012 := h.neg_one_le ![0, 0, 1, 2]
  have h0122 := h.neg_one_le ![0, 1, 2, 2]
  have hx0_0 := hx0 0
  have hx0_1 := hx0 1
  have hx0_2 := hx0 2
  by_cases hc0 : x 1 ≤ x 0 ∧ 0 < x 0
  · refine ⟨0, hc0.2, ?_⟩
    rw [IsSymmetric.vecContract_four_three_zero hT x,
      h0000, h0111, h0222, h1133', h0001, h0002, h1223]
    have hpos := cubic_sum_sub_add_two_cube_pos hc0.2 hx0_2 hx0_1
    have hid := thm33_case2_vec1_identity (x 0) (x 2) (x 1)
    have hd : 0 ≤ 6 * x 2 ^ 2 * (x 0 - x 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hc0.1)
    nlinarith only [hpos, hid, hd, h0011, h0122, h0012,
      mul_nonneg hx0_0 (sq_nonneg (x 1)), mul_nonneg hx0_1 (sq_nonneg (x 2)),
      mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
  · by_cases hc2 : x 1 ≤ x 2 ∧ 0 < x 2
    · refine ⟨2, hc2.2, ?_⟩
      rw [IsSymmetric.vecContract_four_three_two hT x,
        h0002, h1112, h2222, h1133', h0222, h1222, h1223]
      have hpos := cubic_sum_sub_add_two_cube_pos hc2.2 hx0_0 hx0_1
      have hid := thm33_case2_vec1_identity (x 2) (x 0) (x 1)
      have hd : 0 ≤ 6 * x 0 ^ 2 * (x 2 - x 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hc2.1)
      nlinarith only [hpos, hid, hd, h1122, h0012, h0122,
        mul_nonneg (sq_nonneg (x 1)) hx0_2, mul_nonneg (sq_nonneg (x 0)) hx0_1,
        mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
    · have hc1 : x 0 ≤ x 1 ∧ x 2 ≤ x 1 ∧ 0 < x 1 := by
        have h01 : x 0 ≤ x 1 := by
          by_contra hlt; push Not at hlt
          exact hc0 ⟨hlt.le, lt_of_le_of_lt hx0_1 hlt⟩
        have h21 : x 2 ≤ x 1 := by
          by_contra hlt; push Not at hlt
          exact hc2 ⟨hlt.le, lt_of_le_of_lt hx0_1 hlt⟩
        refine ⟨h01, h21, lt_of_le_of_ne hx0_1 (Ne.symm fun h1 ↦ hx_ne ?_)⟩
        have h0 : x 0 = 0 := le_antisymm (h01.trans_eq h1) hx0_0
        have h2 : x 2 = 0 := le_antisymm (h21.trans_eq h1) hx0_2
        ext i; fin_cases i <;> assumption
      refine ⟨1, hc1.2.2, ?_⟩
      rw [IsSymmetric.vecContract_four_three_one hT x,
        h0001, h1111, h1222, h0111, h1112, h1223]
      have hpos := cubic_sum_sub_add_two_cube_pos hc1.2.2 hx0_0 hx0_2
      have hid := thm33_case2_vec3_identity (x 0) (x 2) (x 1)
      have hd : 0 ≤ 6 * x 0 * x 2 * ((x 1 - x 2) + (x 1 - x 0)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0_0) hx0_2)
          (add_nonneg (sub_nonneg.mpr hc1.2.1) (sub_nonneg.mpr hc1.1))
      nlinarith only [hpos, hid, hd, h0011, h1122, h0012, h0122,
        mul_nonneg (sq_nonneg (x 0)) hx0_1, mul_nonneg hx0_1 (sq_nonneg (x 2)),
        mul_nonneg (sq_nonneg (x 0)) hx0_2, mul_nonneg hx0_0 (sq_nonneg (x 2))]

private lemma thm33_sufficiency_case2_c {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (h1123 : T ![0, 0, 1, 2] = 1) (h2233' : T ![1, 1, 2, 2] = 1) :
    T.IsStrictlyCopositive := by
  obtain ⟨hT, h0000, h1111, h2222, h0001, h0002, h1112, h0111, h0222, h1222⟩ :=
    isUnitDiag31_vecContract_setup h
  rw [IsSymmetric.isStrictlyCopositive_iff_isStrictlySemipositive (by decide) hT]
  intro x hx0 hx_ne
  have h0011 := h.neg_one_le ![0, 0, 1, 1]
  have h0022 := h.neg_one_le ![0, 0, 2, 2]
  have h0112 := h.neg_one_le ![0, 1, 1, 2]
  have h0122 := h.neg_one_le ![0, 1, 2, 2]
  have hx0_0 := hx0 0
  have hx0_1 := hx0 1
  have hx0_2 := hx0 2
  by_cases hc1 : x 0 ≤ x 1 ∧ 0 < x 1
  · refine ⟨1, hc1.2, ?_⟩
    rw [IsSymmetric.vecContract_four_three_one hT x,
      h0001, h1111, h1222, h2233', h0111, h1112, h1123]
    have hpos := cubic_sum_sub_add_two_cube_pos hc1.2 hx0_2 hx0_0
    have hid := thm33_case2_vec1_identity (x 1) (x 2) (x 0)
    have hd : 0 ≤ 6 * x 2 ^ 2 * (x 1 - x 0) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hc1.1)
    nlinarith only [hpos, hid, hd, h0011, h0122, h0112,
      mul_nonneg (sq_nonneg (x 0)) hx0_1, mul_nonneg hx0_0 (sq_nonneg (x 2)),
      mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
  · by_cases hc2 : x 0 ≤ x 2 ∧ 0 < x 2
    · refine ⟨2, hc2.2, ?_⟩
      rw [IsSymmetric.vecContract_four_three_two hT x,
        h0002, h1112, h2222, h2233', h0222, h1222, h1123]
      have hpos := cubic_sum_sub_add_two_cube_pos hc2.2 hx0_1 hx0_0
      have hid := thm33_case2_vec1_identity (x 2) (x 1) (x 0)
      have hd : 0 ≤ 6 * x 1 ^ 2 * (x 2 - x 0) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hc2.1)
      nlinarith only [hpos, hid, hd, h0022, h0112, h0122,
        mul_nonneg (sq_nonneg (x 0)) hx0_2, mul_nonneg hx0_0 (sq_nonneg (x 1)),
        mul_nonneg (mul_nonneg hx0_0 hx0_1) hx0_2]
    · have hc0 : x 1 ≤ x 0 ∧ x 2 ≤ x 0 ∧ 0 < x 0 := by
        have h10 : x 1 ≤ x 0 := by
          by_contra hlt; push Not at hlt
          exact hc1 ⟨hlt.le, lt_of_le_of_lt hx0_0 hlt⟩
        have h20 : x 2 ≤ x 0 := by
          by_contra hlt; push Not at hlt
          exact hc2 ⟨hlt.le, lt_of_le_of_lt hx0_0 hlt⟩
        refine ⟨h10, h20, lt_of_le_of_ne hx0_0 (Ne.symm fun h0 ↦ hx_ne ?_)⟩
        have h1 : x 1 = 0 := le_antisymm (h10.trans_eq h0) hx0_1
        have h2 : x 2 = 0 := le_antisymm (h20.trans_eq h0) hx0_2
        ext i; fin_cases i <;> assumption
      refine ⟨0, hc0.2.2, ?_⟩
      rw [IsSymmetric.vecContract_four_three_zero hT x,
        h0000, h0111, h0222, h0001, h0002, h1123]
      have hpos := cubic_sum_sub_add_two_cube_pos hc0.2.2 hx0_1 hx0_2
      have hid := thm33_case2_vec3_identity (x 1) (x 2) (x 0)
      have hd : 0 ≤ 6 * x 1 * x 2 * ((x 0 - x 2) + (x 0 - x 1)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0_1) hx0_2)
          (add_nonneg (sub_nonneg.mpr hc0.2.1) (sub_nonneg.mpr hc0.1))
      nlinarith only [hpos, hid, hd, h0011, h0022, h0112, h0122,
        mul_nonneg hx0_0 (sq_nonneg (x 1)), mul_nonneg hx0_0 (sq_nonneg (x 2)),
        mul_nonneg (sq_nonneg (x 1)) hx0_2, mul_nonneg hx0_1 (sq_nonneg (x 2))]

/-- **Theorem 3.3(2) Sufficiency (`\label{thm:33}`, `main.tex:405-425`)**:
Under `IsUnitDiag31 T`, if two of `{T ![0,0,1,2], T ![0,1,1,2], T ![0,1,2,2]}` are `-1` and one is
`1`, and the matching `T ![i,i,j,j] = 1`, then `T` is strictly copositive. -/
theorem thm33_sufficiency_case2 {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (hcase :
      (T ![0, 1, 2, 2] = 1 ∧ T ![0, 0, 1, 1] = 1) ∨
      (T ![0, 1, 1, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![1, 1, 2, 2] = 1)) :
    T.IsStrictlyCopositive := by
  rcases hcase with ⟨h1233, h1122'⟩ | ⟨h1223, h1133'⟩ | ⟨h1123, h2233'⟩
  · exact thm33_sufficiency_case2_a h h1233 h1122'
  · exact thm33_sufficiency_case2_b h h1223 h1133'
  · exact thm33_sufficiency_case2_c h h1123 h2233'

/-- **Theorem 3.3 Sufficiency (`\label{thm:33}`, `main.tex:358-363, 383-425`)**:
Both conditions (1) and (2) of Theorem 3.3 are sufficient for `T.IsStrictlyCopositive`. -/
theorem thm33_sufficiency {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (hcond :
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
      ((T ![0, 1, 2, 2] = 1 ∧ T ![0, 0, 1, 1] = 1) ∨
       (T ![0, 1, 1, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
       (T ![0, 0, 1, 2] = 1 ∧ T ![1, 1, 2, 2] = 1))) :
    T.IsStrictlyCopositive := by
  rcases hcond with ⟨_, _, _, h1122, h1133, h2233⟩ | hcase2
  · exact thm33_sufficiency_case1 h h1122 h1133 h2233
  · exact thm33_sufficiency_case2 h hcase2

/-! ### Counterexample to Necessity in Theorem 3.3(2) / Theorem 3.4(2) and Repaired Iff -/

private lemma quartic_cex_sos_identity (a b c : ℝ) :
    a ^ 4 + b ^ 4 + c ^ 4 - 6 * a ^ 2 * b ^ 2 + 6 * a ^ 2 * c ^ 2 + 6 * b ^ 2 * c ^ 2 +
      4 * a ^ 3 * b + 4 * a ^ 3 * c + 4 * a * b ^ 3 + 4 * a * c ^ 3 +
      4 * b ^ 3 * c + 4 * b * c ^ 3 -
      12 * a ^ 2 * b * c - 12 * a * b ^ 2 * c + 12 * a * b * c ^ 2 =
    (a - b) ^ 4 + c ^ 4 + 6 * c ^ 2 * (a - b) ^ 2 + 4 * c ^ 3 * (a + b) +
      4 * c * (a + b) * (a - b) ^ 2 +
      a * b * (7 * (a - b) ^ 2 + (a + b - 4 * c) ^ 2 + 8 * c ^ 2) := by
  ring

private lemma quartic_cex_sos_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    0 < a ^ 4 + b ^ 4 + c ^ 4 - 6 * a ^ 2 * b ^ 2 + 6 * a ^ 2 * c ^ 2 + 6 * b ^ 2 * c ^ 2 +
      4 * a ^ 3 * b + 4 * a ^ 3 * c + 4 * a * b ^ 3 + 4 * a * c ^ 3 +
      4 * b ^ 3 * c + 4 * b * c ^ 3 -
      12 * a ^ 2 * b * c - 12 * a * b ^ 2 * c + 12 * a * b * c ^ 2 := by
  rw [quartic_cex_sos_identity]
  have ht1 : 0 ≤ (a - b) ^ 4 := by positivity
  have ht2 : 0 ≤ c ^ 4 := by positivity
  have ht3 : 0 ≤ 6 * c ^ 2 * (a - b) ^ 2 := by positivity
  have ht4 : 0 ≤ 4 * c ^ 3 * (a + b) := by positivity
  have ht5 : 0 ≤ 4 * c * (a + b) * (a - b) ^ 2 := by positivity
  have ht6 : 0 ≤ a * b * (7 * (a - b) ^ 2 + (a + b - 4 * c) ^ 2 + 8 * c ^ 2) :=
    mul_nonneg (mul_nonneg ha hb)
      (add_nonneg (add_nonneg (by positivity) (sq_nonneg _)) (by positivity))
  by_cases hc0 : c = 0
  · by_cases hab : a = b
    · have ha_ne : a ≠ 0 := fun ha0 ↦ hne ⟨ha0, hab.symm.trans ha0, hc0⟩
      have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_ne)
      have ht6_pos : 0 < a * b * (7 * (a - b) ^ 2 + (a + b - 4 * c) ^ 2 + 8 * c ^ 2) := by
        rw [← hab, hc0]
        have : a * a * (7 * (a - a) ^ 2 + (a + a - 4 * 0) ^ 2 + 8 * 0 ^ 2) = 4 * a ^ 4 := by ring
        rw [this]
        positivity
      linarith
    · have ht1_pos : 0 < (a - b) ^ 4 := Even.pow_pos (by decide) (sub_ne_zero.mpr hab)
      linarith
  · have ht2_pos : 0 < c ^ 4 := Even.pow_pos (by decide) hc0
    linarith

/-- Concrete 4th-order 3-dimensional symmetric tensor counterexample to the necessity of
`t₁₁₂₂ = 1` in Theorem 3.3(2) / Theorem 3.4(2) when `t₁₁₂₃ = t₁₂₂₃ = -1, t₁₂₃₃ = 1`:
here `t₁₁₂₂ = -1` and `t₁₁₃₃ = t₂₂₃₃ = 1` (`README.md#formalization-notes`). -/
def cexThm33 : CubicTensor 4 3 ℝ :=
  mkSymm4D3 1 1 1 (-1) 1 1 1 1 1 1 1 1 (-1) (-1) 1

theorem isUnitDiag31_cexThm33 : IsUnitDiag31 cexThm33 := by
  refine ⟨isSymmetric_mkSymm4D3 1 1 1 (-1) 1 1 1 1 1 1 1 1 (-1) (-1) 1, ?_, ?_, ?_⟩
  · intro idx
    have heq : idx = ![idx 0, idx 1, idx 2, idx 3] := funext fun k ↦ by fin_cases k <;> rfl
    rw [heq]
    generalize idx 0 = a; generalize idx 1 = b; generalize idx 2 = c; generalize idx 3 = d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact (by change |(1 : ℝ)| = 1; norm_num) | exact (by change |(-1 : ℝ)| = 1; norm_num)
  · intro i
    fin_cases i <;> rfl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- **Counterexample to Necessity in Theorem 3.3(2) / Theorem 3.4(2) (`thm33_counterexample`)**:
`cexThm33` satisfies all standing assumptions of Section 3.1 (`IsUnitDiag31 cexThm33`) with
`t₁₁₂₃ = t₁₂₂₃ = -1` and `t₁₂₃₃ = 1`, has `t₁₁₂₂ = -1 ≠ 1`, yet is strictly copositive. -/
theorem thm33_counterexample :
    IsUnitDiag31 cexThm33 ∧
    cexThm33 ![0, 0, 1, 2] = -1 ∧
    cexThm33 ![0, 1, 1, 2] = -1 ∧
    cexThm33 ![0, 1, 2, 2] = 1 ∧
    cexThm33 ![0, 0, 1, 1] = -1 ∧
    cexThm33.IsStrictlyCopositive := by
  refine ⟨isUnitDiag31_cexThm33, rfl, rfl, rfl, rfl, ?_⟩
  intro x hx0 hx_ne
  rw [IsSymmetric.homogForm_four_three isUnitDiag31_cexThm33.1 x]
  change 0 <
    1 * x 0 ^ 4 + 1 * x 1 ^ 4 + 1 * x 2 ^ 4 +
    6 * (-1) * x 0 ^ 2 * x 1 ^ 2 + 6 * 1 * x 0 ^ 2 * x 2 ^ 2 + 6 * 1 * x 1 ^ 2 * x 2 ^ 2 +
    4 * 1 * x 0 ^ 3 * x 1 + 4 * 1 * x 0 ^ 3 * x 2 + 4 * 1 * x 0 * x 1 ^ 3 +
    4 * 1 * x 0 * x 2 ^ 3 + 4 * 1 * x 1 ^ 3 * x 2 + 4 * 1 * x 1 * x 2 ^ 3 +
    12 * (-1) * x 0 ^ 2 * x 1 * x 2 + 12 * (-1) * x 0 * x 1 ^ 2 * x 2 +
    12 * 1 * x 0 * x 1 * x 2 ^ 2
  have hpos : 0 < x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 - 6 * x 0 ^ 2 * x 1 ^ 2 +
      6 * x 0 ^ 2 * x 2 ^ 2 + 6 * x 1 ^ 2 * x 2 ^ 2 +
      4 * x 0 ^ 3 * x 1 + 4 * x 0 ^ 3 * x 2 + 4 * x 0 * x 1 ^ 3 + 4 * x 0 * x 2 ^ 3 +
      4 * x 1 ^ 3 * x 2 + 4 * x 1 * x 2 ^ 3 -
      12 * x 0 ^ 2 * x 1 * x 2 - 12 * x 0 * x 1 ^ 2 * x 2 + 12 * x 0 * x 1 * x 2 ^ 2 := by
    refine quartic_cex_sos_pos (hx0 0) (hx0 1) (hx0 2) fun ⟨h0, h1, h2⟩ ↦ hx_ne ?_
    ext i; fin_cases i <;> assumption
  linarith

private lemma thm33_sufficiency_alt_pair {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (hcase :
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1 ∧
        T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1)) :
    T.IsStrictlyCopositive := by
  have hT := h.1
  intro x hx0 hx_ne
  rw [IsSymmetric.homogForm_four_three hT x]
  rw [h.2.2.1 0, h.2.2.1 1, h.2.2.1 2, h.2.2.2 0 1 (by decide), h.2.2.2 0 2 (by decide),
    h.2.2.2 1 2 (by decide)]
  have h0111 : T ![0, 1, 1, 1] = 1 := by
    rw [IsSymmetric.apply_jiii hT 1 0]; exact h.2.2.2 1 0 (by decide)
  have h0222 : T ![0, 2, 2, 2] = 1 := by
    rw [IsSymmetric.apply_jiii hT 2 0]; exact h.2.2.2 2 0 (by decide)
  have h1222 : T ![1, 2, 2, 2] = 1 := by
    rw [IsSymmetric.apply_jiii hT 2 1]; exact h.2.2.2 2 1 (by decide)
  rw [h0111, h0222, h1222]
  have h0011 := h.neg_one_le ![0, 0, 1, 1]
  have h0022 := h.neg_one_le ![0, 0, 2, 2]
  have h1122 := h.neg_one_le ![1, 1, 2, 2]
  rcases hcase with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · rw [h1, h2, h3, h4, h5]
    have hpos := quartic_cex_sos_pos (hx0 0) (hx0 1) (hx0 2) (fun ⟨e0, e1, e2⟩ ↦ hx_ne
      (funext fun i ↦ by fin_cases i <;> assumption))
    nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))]
  · rw [h1, h2, h3, h4, h5]
    have hpos := quartic_cex_sos_pos (hx0 0) (hx0 2) (hx0 1) (fun ⟨e0, e2, e1⟩ ↦ hx_ne
      (funext fun i ↦ by fin_cases i <;> assumption))
    nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 2))]
  · rw [h1, h2, h3, h4, h5]
    have hpos := quartic_cex_sos_pos (hx0 1) (hx0 2) (hx0 0) (fun ⟨e1, e2, e0⟩ ↦ hx_ne
      (funext fun i ↦ by fin_cases i <;> assumption))
    nlinarith [mul_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2))]

private lemma not_isStrictlyCopositive_of_eval_nonpos {T : CubicTensor 4 3 ℝ}
    {x : Fin 3 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0) (hle : T.homogForm x ≤ 0) :
    ¬ T.IsStrictlyCopositive :=
  fun hscop ↦ lt_irrefl 0 ((hscop x hx0 hx_ne).trans_le hle)

private lemma isUnitDiag31_homogForm {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (u v w : ℝ) :
    T.homogForm ![u, v, w] =
      1 * u ^ 4 + 1 * v ^ 4 + 1 * w ^ 4 +
      6 * T ![0, 0, 1, 1] * u ^ 2 * v ^ 2 +
      6 * T ![0, 0, 2, 2] * u ^ 2 * w ^ 2 +
      6 * T ![1, 1, 2, 2] * v ^ 2 * w ^ 2 +
      4 * 1 * u ^ 3 * v + 4 * 1 * u ^ 3 * w +
      4 * 1 * u * v ^ 3 + 4 * 1 * u * w ^ 3 +
      4 * 1 * v ^ 3 * w + 4 * 1 * v * w ^ 3 +
      12 * T ![0, 0, 1, 2] * u ^ 2 * v * w +
      12 * T ![0, 1, 1, 2] * u * v ^ 2 * w +
      12 * T ![0, 1, 2, 2] * u * v * w ^ 2 := by
  have hT := h.1
  have h0111 : T ![0, 1, 1, 1] = 1 := by
    rw [IsSymmetric.apply_jiii hT 1 0]; exact h.2.2.2 1 0 (by decide)
  have h0222 : T ![0, 2, 2, 2] = 1 := by
    rw [IsSymmetric.apply_jiii hT 2 0]; exact h.2.2.2 2 0 (by decide)
  have h1222 : T ![1, 2, 2, 2] = 1 := by
    rw [IsSymmetric.apply_jiii hT 2 1]; exact h.2.2.2 2 1 (by decide)
  rw [IsSymmetric.homogForm_four_three hT ![u, v, w], h.2.2.1 0, h.2.2.1 1, h.2.2.1 2,
    h.2.2.2 0 1 (by decide), h.2.2.2 0 2 (by decide), h.2.2.2 1 2 (by decide),
    h0111, h0222, h1222]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- **Theorem 3.3(1) Sharp Necessary and Sufficient Criterion (`\label{thm:33}`, `main.tex:360`)**:
When `T ![0,0,1,2] = T ![0,1,1,2] = T ![0,1,2,2] = -1`, `T` is strictly copositive if and only if
`T ![0,0,1,1] = 1 ∧ T ![0,0,2,2] = 1 ∧ T ![1,1,2,2] = 1`. -/
theorem thm33_case1_iff {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (h1 : T ![0, 0, 1, 2] = -1) (h2 : T ![0, 1, 1, 2] = -1) (h3 : T ![0, 1, 2, 2] = -1) :
    T.IsStrictlyCopositive ↔
      T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1 := by
  constructor
  · intro hscop
    have hq := hscop ![1, 1, 1] (fun i ↦ by fin_cases i <;> norm_num)
      (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
    rw [isUnitDiag31_homogForm h 1 1 1, h1, h2, h3] at hq
    rcases h.entry_eq_one_or_neg_one ![0, 0, 1, 1] with ha | ha <;>
      rcases h.entry_eq_one_or_neg_one ![0, 0, 2, 2] with hb | hb <;>
      rcases h.entry_eq_one_or_neg_one ![1, 1, 2, 2] with hc | hc
    · exact ⟨ha, hb, hc⟩
    all_goals
      rw [ha, hb, hc] at hq
      norm_num at hq
  · rintro ⟨ha, hb, hc⟩
    exact thm33_sufficiency_case1 h ha hb hc

/-- **Theorem 3.3(2) Repaired Necessary and Sufficient Criterion (`\label{thm:33}`,
`main.tex:361-381`, `README.md#formalization-notes`)**:
When two of `{T ![0,0,1,2], T ![0,1,1,2], T ![0,1,2,2]}` are `-1` and one is `1`, `T` is strictly
copositive if and only if either the matching `T ![i,i,j,j] = 1` or both remaining off-diagonal
even entries `T ![i,i,k,k] = 1 ∧ T ![j,j,k,k] = 1`. -/
theorem thm33_case2_iff_repaired {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (h1 : T ![0, 0, 1, 2] = -1) (h2 : T ![0, 1, 1, 2] = -1) (h3 : T ![0, 1, 2, 2] = 1) :
    T.IsStrictlyCopositive ↔
      T ![0, 0, 1, 1] = 1 ∨ (T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) := by
  constructor
  · intro hscop
    rcases h.entry_eq_one_or_neg_one ![0, 0, 1, 1] with ha | ha
    · exact Or.inl ha
    · right
      rcases h.entry_eq_one_or_neg_one ![0, 0, 2, 2] with hb | hb <;>
        rcases h.entry_eq_one_or_neg_one ![1, 1, 2, 2] with hc | hc
      · exact ⟨hb, hc⟩
      · have hq := hscop ![2, 21 / 10, 1] (fun i ↦ by fin_cases i <;> norm_num)
          (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        rw [isUnitDiag31_homogForm h 2 (21 / 10) 1, h1, h2, h3, ha, hb, hc] at hq
        norm_num at hq
      · have hq := hscop ![21 / 10, 2, 1] (fun i ↦ by fin_cases i <;> norm_num)
          (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        rw [isUnitDiag31_homogForm h (21 / 10) 2 1, h1, h2, h3, ha, hb, hc] at hq
        norm_num at hq
      · have hq := hscop ![1, 1, 1] (fun i ↦ by fin_cases i <;> norm_num)
          (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        rw [isUnitDiag31_homogForm h 1 1 1, h1, h2, h3, ha, hb, hc] at hq
        norm_num at hq
  · rintro (ha | ⟨hb, hc⟩)
    · exact thm33_sufficiency_case2 h (Or.inl ⟨h3, ha⟩)
    · exact thm33_sufficiency_alt_pair h (Or.inl ⟨h1, h2, h3, hb, hc⟩)

/-- Symmetric case `(-1, 1, -1)` of the repaired Theorem 3.3(2). -/
theorem thm33_case2b_iff_repaired {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (h1 : T ![0, 0, 1, 2] = -1) (h2 : T ![0, 1, 1, 2] = 1) (h3 : T ![0, 1, 2, 2] = -1) :
    T.IsStrictlyCopositive ↔
      T ![0, 0, 2, 2] = 1 ∨ (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1) := by
  constructor
  · intro hscop
    rcases h.entry_eq_one_or_neg_one ![0, 0, 2, 2] with hb | hb
    · exact Or.inl hb
    · right
      rcases h.entry_eq_one_or_neg_one ![0, 0, 1, 1] with ha | ha <;>
        rcases h.entry_eq_one_or_neg_one ![1, 1, 2, 2] with hc | hc
      · exact ⟨ha, hc⟩
      · have hq := hscop ![2, 1, 21 / 10] (fun i ↦ by fin_cases i <;> norm_num)
          (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        rw [isUnitDiag31_homogForm h 2 1 (21 / 10), h1, h2, h3, ha, hb, hc] at hq
        norm_num at hq
      · have hq := hscop ![21 / 10, 1, 2] (fun i ↦ by fin_cases i <;> norm_num)
          (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        rw [isUnitDiag31_homogForm h (21 / 10) 1 2, h1, h2, h3, ha, hb, hc] at hq
        norm_num at hq
      · have hq := hscop ![1, 1, 1] (fun i ↦ by fin_cases i <;> norm_num)
          (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        rw [isUnitDiag31_homogForm h 1 1 1, h1, h2, h3, ha, hb, hc] at hq
        norm_num at hq
  · rintro (hb | ⟨ha, hc⟩)
    · exact thm33_sufficiency_case2 h (Or.inr (Or.inl ⟨h2, hb⟩))
    · exact thm33_sufficiency_alt_pair h (Or.inr (Or.inl ⟨h1, h2, h3, ha, hc⟩))

/-- Symmetric case `(1, -1, -1)` of the repaired Theorem 3.3(2). -/
theorem thm33_case2c_iff_repaired {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (h1 : T ![0, 0, 1, 2] = 1) (h2 : T ![0, 1, 1, 2] = -1) (h3 : T ![0, 1, 2, 2] = -1) :
    T.IsStrictlyCopositive ↔
      T ![1, 1, 2, 2] = 1 ∨ (T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1) := by
  constructor
  · intro hscop
    rcases h.entry_eq_one_or_neg_one ![1, 1, 2, 2] with hc | hc
    · exact Or.inl hc
    · right
      rcases h.entry_eq_one_or_neg_one ![0, 0, 1, 1] with ha | ha <;>
        rcases h.entry_eq_one_or_neg_one ![0, 0, 2, 2] with hb | hb
      · exact ⟨ha, hb⟩
      · have hq := hscop ![1, 2, 21 / 10] (fun i ↦ by fin_cases i <;> norm_num)
          (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        rw [isUnitDiag31_homogForm h 1 2 (21 / 10), h1, h2, h3, ha, hb, hc] at hq
        norm_num at hq
      · have hq := hscop ![1, 21 / 10, 2] (fun i ↦ by fin_cases i <;> norm_num)
          (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        rw [isUnitDiag31_homogForm h 1 (21 / 10) 2, h1, h2, h3, ha, hb, hc] at hq
        norm_num at hq
      · have hq := hscop ![1, 1, 1] (fun i ↦ by fin_cases i <;> norm_num)
          (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        rw [isUnitDiag31_homogForm h 1 1 1, h1, h2, h3, ha, hb, hc] at hq
        norm_num at hq
  · rintro (hc | ⟨ha, hb⟩)
    · exact thm33_sufficiency_case2 h (Or.inr (Or.inr ⟨h1, hc⟩))
    · exact thm33_sufficiency_alt_pair h (Or.inr (Or.inr ⟨h1, h2, h3, ha, hb⟩))

/-- **Theorem 3.3 Repaired Necessary and Sufficient Characterization (`thm33_iff_repaired`)**:
Complete characterization when at least two of `{T ![0,0,1,2], T ![0,1,1,2], T ![0,1,2,2]}` are
`-1`. -/
theorem thm33_iff_repaired {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (htwo :
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1)) :
    T.IsStrictlyCopositive ↔
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1 ∧
        (T ![0, 0, 1, 1] = 1 ∨ (T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1))) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1 ∧
        (T ![0, 0, 2, 2] = 1 ∨ (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1))) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 ∧
        (T ![1, 1, 2, 2] = 1 ∨ (T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1))) := by
  have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
  have hne2 : (1 : ℝ) ≠ -1 := by norm_num
  rcases htwo with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [thm33_case1_iff h h1 h2 h3]
    simp [h1, h2, h3, hne1]
  · rw [thm33_case2_iff_repaired h h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · rw [thm33_case2b_iff_repaired h h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · rw [thm33_case2c_iff_repaired h h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]

/-! ### Section 3.1: Theorem 3.4 (Sufficiency and Complete Sharp Repaired Characterization) -/

/-- **Theorem 3.4 Sufficiency (`\label{thm:34}`, `main.tex:428-433`)**:
Under `IsUnitDiag31 T`, each of the paper's conditions (1), (2), and (3) is sufficient for `T` to
be strictly copositive. -/
theorem thm34_sufficiency {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T)
    (hcond :
      ((T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
       (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
       (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1)) ∨
      ((T ![0, 1, 2, 2] = 1 ∧ T ![0, 0, 1, 1] = 1) ∨
       (T ![0, 1, 1, 2] = 1 ∧ T ![0, 0, 2, 2] = 1) ∨
       (T ![0, 0, 1, 2] = 1 ∧ T ![1, 1, 2, 2] = 1)) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1)) :
    T.IsStrictlyCopositive := by
  rcases hcond with h1 | h2 | h3
  · exact thm31_isStrictlyCopositive h h1
  · exact thm33_sufficiency_case2 h h2
  · exact thm33_sufficiency_case1 h h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2

/-- **Theorem 3.4 Sharp Repaired Necessary and Sufficient Characterization (`\label{thm:34}`,
`main.tex:428-433`, `README.md#formalization-notes`)**:
For any 4th-order 3-dimensional symmetric tensor `T` satisfying `IsUnitDiag31 T`, `T` is strictly
copositive if and only if one of the following holds:
1. at most one of `{T ![0,0,1,2], T ![0,1,1,2], T ![0,1,2,2]}` is `-1`;
2. two of `{T ![0,0,1,2], T ![0,1,1,2], T ![0,1,2,2]}` are `-1`, one is `1`, and either the
   matching `T ![i,i,j,j] = 1` or both remaining `T ![i,i,k,k] = 1 ∧ T ![j,j,k,k] = 1`;
3. `T ![0,0,1,2] = T ![0,1,1,2] = T ![0,1,2,2] = -1` and
   `T ![0,0,1,1] = T ![0,0,2,2] = T ![1,1,2,2] = 1`. -/
theorem thm34_iff_repaired {T : CubicTensor 4 3 ℝ} (h : IsUnitDiag31 T) :
    T.IsStrictlyCopositive ↔
      ((T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
       (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = 1) ∨
       (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = 1)) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = 1 ∧
        (T ![0, 0, 1, 1] = 1 ∨ (T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1))) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = 1 ∧ T ![0, 1, 2, 2] = -1 ∧
        (T ![0, 0, 2, 2] = 1 ∨ (T ![0, 0, 1, 1] = 1 ∧ T ![1, 1, 2, 2] = 1))) ∨
      (T ![0, 0, 1, 2] = 1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 ∧
        (T ![1, 1, 2, 2] = 1 ∨ (T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1))) ∨
      (T ![0, 0, 1, 2] = -1 ∧ T ![0, 1, 1, 2] = -1 ∧ T ![0, 1, 2, 2] = -1 ∧
        T ![0, 0, 1, 1] = 1 ∧ T ![0, 0, 2, 2] = 1 ∧ T ![1, 1, 2, 2] = 1) := by
  have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
  have hne2 : (1 : ℝ) ≠ -1 := by norm_num
  rcases h.entry_eq_one_or_neg_one ![0, 0, 1, 2] with h1 | h1 <;>
    rcases h.entry_eq_one_or_neg_one ![0, 1, 1, 2] with h2 | h2 <;>
    rcases h.entry_eq_one_or_neg_one ![0, 1, 2, 2] with h3 | h3
  · exact iff_of_true (thm31_isStrictlyCopositive h (Or.inl ⟨h2, h3⟩))
      (Or.inl (Or.inl ⟨h2, h3⟩))
  · exact iff_of_true (thm31_isStrictlyCopositive h (Or.inr (Or.inr ⟨h1, h2⟩)))
      (Or.inl (Or.inr (Or.inr ⟨h1, h2⟩)))
  · exact iff_of_true (thm31_isStrictlyCopositive h (Or.inr (Or.inl ⟨h1, h3⟩)))
      (Or.inl (Or.inr (Or.inl ⟨h1, h3⟩)))
  · rw [thm33_case2c_iff_repaired h h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · exact iff_of_true (thm31_isStrictlyCopositive h (Or.inl ⟨h2, h3⟩))
      (Or.inl (Or.inl ⟨h2, h3⟩))
  · rw [thm33_case2b_iff_repaired h h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · rw [thm33_case2_iff_repaired h h1 h2 h3]
    simp [h1, h2, h3, hne1, hne2]
  · rw [thm33_case1_iff h h1 h2 h3]
    simp [h1, h2, h3, hne1]

end Papers.arxiv_2312_01683
