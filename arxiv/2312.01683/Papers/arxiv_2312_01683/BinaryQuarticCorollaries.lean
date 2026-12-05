module

public import Papers.arxiv_2312_01683.BinaryTensors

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
# Section 2 Corollaries, Diagonal Rescaling, and Theorem 1.3 Part 2 for 4th-Order 2D Tensors

Formalizes the remainder of Section 2 and Section 1 Theorem 1.3 Part 2 of `arXiv:2312.01683v1`:
- **Lemma 2.2 (`\label{lem:22}`)**: characterization of copositive and strictly copositive `±1`
  4th-order 2-dimensional symmetric tensors with unit diagonal entries (`main.tex:250-271`).
- **Corollary 2.1 (`\label{cor:1}`)**: sufficient entrywise lower-bound conditions for strict
  copositivity and copositivity when `t₁₁₁₁ ≥ 1` and `t₂₂₂₂ ≥ 1` (`main.tex:273-292`).
- **Diagonal rescaling (`rescale4D2`)** and **Corollary 2.2 (`\label{cor:2}`)**: analytic
  sufficient conditions for strict copositivity and copositivity of general 4th-order 2-dimensional
  symmetric tensors with positive diagonal entries (`main.tex:294-305`).
- **Theorem 1.3 Part 2 (`\label{thm:13}`)**: necessary and sufficient analytic conditions for
  copositivity of a general 4th-order 2-dimensional symmetric tensor (`main.tex:196-209`).
-/

@[expose] public section

namespace Papers.arxiv_2312_01683

open CubicTensor

/-! ### Section 2: Lemma 2.2 (`±1` 4th-Order 2-Dimensional Symmetric Tensors) -/

/-- **Lemma 2.2 (`\label{lem:22}`, `main.tex:250-271`)**:
Let `T` be a 4th-order 2-dimensional symmetric tensor with `|T idx| = 1` for all `idx` and
`T ![0, 0, 0, 0] = T ![1, 1, 1, 1] = 1`. Then `T` is copositive if and only if either
`T ![0, 0, 1, 1] = 1` or `T ![0, 0, 0, 1] = T ![0, 1, 1, 1] = 1`. -/
theorem IsSymmetric.isCopositive_four_two_pm_one_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (hpm : ∀ idx, |T idx| = 1) (h0 : T ![0, 0, 0, 0] = 1) (h1 : T ![1, 1, 1, 1] = 1) :
    T.IsCopositive ↔
      T ![0, 0, 1, 1] = 1 ∨ (T ![0, 0, 0, 1] = 1 ∧ T ![0, 1, 1, 1] = 1) := by
  have ha : T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 1] = -1 :=
    eq_or_eq_neg_of_abs_eq (hpm ![0, 0, 0, 1])
  have hb : T ![0, 0, 1, 1] = 1 ∨ T ![0, 0, 1, 1] = -1 :=
    eq_or_eq_neg_of_abs_eq (hpm ![0, 0, 1, 1])
  have hc : T ![0, 1, 1, 1] = 1 ∨ T ![0, 1, 1, 1] = -1 :=
    eq_or_eq_neg_of_abs_eq (hpm ![0, 1, 1, 1])
  rw [IsSymmetric.isCopositive_four_two_unit_iff hT h0 h1, quarticDiscPrime_def]
  rcases hb with hb1 | hbm1
  · refine ⟨fun _ ↦ Or.inl hb1, fun _ ↦ Or.inr (Or.inr ?_)⟩
    rcases ha with ha1 | ham1 <;> rcases hc with hc1 | hcm1
    · rw [hb1, ha1, hc1]
      refine ⟨by norm_num, ?_, Or.inl ⟨by norm_num, by norm_num⟩⟩
      simp
    · rw [hb1, ha1, hcm1]
      refine ⟨by norm_num, ?_, Or.inl ⟨by norm_num, by norm_num⟩⟩
      have h2 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
      rw [h2]
      exact Real.sqrt_le_sqrt (by norm_num)
    · rw [hb1, ham1, hc1]
      refine ⟨by norm_num, ?_, Or.inl ⟨by norm_num, by norm_num⟩⟩
      have h2 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
      rw [h2]
      exact Real.sqrt_le_sqrt (by norm_num)
    · rw [hb1, ham1, hcm1]
      refine ⟨by norm_num, ?_, Or.inl ⟨by norm_num, by norm_num⟩⟩
      simp
  · constructor
    · intro hcond
      right
      rcases ha with ha1 | ham1 <;> rcases hc with hc1 | hcm1
      · exact ⟨ha1, hc1⟩
      · exfalso
        rw [hbm1, ha1, hcm1] at hcond
        norm_num at hcond
      · exfalso
        rw [hbm1, ham1, hc1] at hcond
        norm_num at hcond
      · exfalso
        rw [hbm1, ham1, hcm1] at hcond
        norm_num at hcond
    · rintro (hb1 | ⟨ha1, hc1⟩)
      · linarith
      · left
        rw [hbm1, ha1, hc1]
        norm_num

/-- Strict copositivity companion to Lemma 2.2: for `|T idx| = 1` and
`T ![0, 0, 0, 0] = T ![1, 1, 1, 1] = 1`, `T` is strictly copositive if and only if either
(`T ![0, 0, 1, 1] = 1` and `T ![0, 0, 0, 1] + T ![0, 1, 1, 1] ≥ 0`) or
`T ![0, 0, 0, 1] = T ![0, 1, 1, 1] = 1`. -/
theorem IsSymmetric.isStrictlyCopositive_four_two_pm_one_iff {T : CubicTensor 4 2 ℝ}
    (hT : T.IsSymmetric) (hpm : ∀ idx, |T idx| = 1)
    (h0 : T ![0, 0, 0, 0] = 1) (h1 : T ![1, 1, 1, 1] = 1) :
    T.IsStrictlyCopositive ↔
      (T ![0, 0, 1, 1] = 1 ∧ 0 ≤ T ![0, 0, 0, 1] + T ![0, 1, 1, 1]) ∨
        (T ![0, 0, 0, 1] = 1 ∧ T ![0, 1, 1, 1] = 1) := by
  have ha : T ![0, 0, 0, 1] = 1 ∨ T ![0, 0, 0, 1] = -1 :=
    eq_or_eq_neg_of_abs_eq (hpm ![0, 0, 0, 1])
  have hb : T ![0, 0, 1, 1] = 1 ∨ T ![0, 0, 1, 1] = -1 :=
    eq_or_eq_neg_of_abs_eq (hpm ![0, 0, 1, 1])
  have hc : T ![0, 1, 1, 1] = 1 ∨ T ![0, 1, 1, 1] = -1 :=
    eq_or_eq_neg_of_abs_eq (hpm ![0, 1, 1, 1])
  constructor
  · intro hscop
    have h11 : 0 < T.homogForm ![1, 1] := by
      have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦
        (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h 0)
      exact hscop ![1, 1] (fun i ↦ by fin_cases i <;> norm_num) hne
    rw [IsSymmetric.homogForm_four_two hT, h0, h1] at h11
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h11
    rcases hb with hb1 | hbm1
    · left
      refine ⟨hb1, ?_⟩
      rcases ha with ha1 | ham1 <;> rcases hc with hc1 | hcm1 <;>
        rw [hb1] at h11 <;> linarith
    · right
      rcases ha with ha1 | ham1 <;> rcases hc with hc1 | hcm1
      · exact ⟨ha1, hc1⟩
      · exfalso; rw [hbm1, ha1, hcm1] at h11; norm_num at h11
      · exfalso; rw [hbm1, ham1, hc1] at h11; norm_num at h11
      · exfalso; rw [hbm1, ham1, hcm1] at h11; norm_num at h11
  · intro hcond x hx hne
    rw [IsSymmetric.homogForm_four_two hT, h0, h1]
    have hx0 : 0 ≤ x 0 := hx 0
    have hx1 : 0 ≤ x 1 := hx 1
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hx0_eq : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1_eq : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      apply hne
      ext i
      fin_cases i
      · exact hx0_eq
      · exact hx1_eq
    rcases hcond with ⟨hb1, hsum⟩ | ⟨ha1, hc1⟩
    · rw [hb1]
      rcases ha with ha1 | ham1 <;> rcases hc with hc1 | hcm1
      · rw [ha1, hc1]
        have : 1 * x 0 ^ 4 + 4 * 1 * x 0 ^ 3 * x 1 + 6 * 1 * x 0 ^ 2 * x 1 ^ 2 +
            4 * 1 * x 0 * x 1 ^ 3 + 1 * x 1 ^ 4 =
            (x 0 ^ 2 + x 1 ^ 2) ^ 2 +
              4 * x 0 * x 1 * (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) := by ring
        rw [this]; positivity
      · rw [ha1, hcm1]
        rcases eq_or_lt_of_le hx0 with hx0_eq | hx0_pos
        · rw [← hx0_eq]
          have : 0 < x 1 ^ 2 := by rw [← hx0_eq] at hsq_pos; linarith
          have : 1 * (0 : ℝ) ^ 4 + 4 * 1 * 0 ^ 3 * x 1 + 6 * 1 * 0 ^ 2 * x 1 ^ 2 +
              4 * (-1) * 0 * x 1 ^ 3 + 1 * x 1 ^ 4 = (x 1 ^ 2) ^ 2 := by ring
          rw [this]; positivity
        · rcases eq_or_lt_of_le hx1 with hx1_eq | hx1_pos
          · rw [← hx1_eq]
            have : 1 * x 0 ^ 4 + 4 * 1 * x 0 ^ 3 * 0 + 6 * 1 * x 0 ^ 2 * 0 ^ 2 +
                4 * (-1) * x 0 * 0 ^ 3 + 1 * 0 ^ 4 = (x 0 ^ 2) ^ 2 := by ring
            rw [this]; positivity
          · have : 1 * x 0 ^ 4 + 4 * 1 * x 0 ^ 3 * x 1 + 6 * 1 * x 0 ^ 2 * x 1 ^ 2 +
                4 * (-1) * x 0 * x 1 ^ 3 + 1 * x 1 ^ 4 =
                (x 0 - x 1) ^ 4 + 8 * x 0 ^ 3 * x 1 := by ring
            rw [this]; positivity
      · rw [ham1, hc1]
        rcases eq_or_lt_of_le hx0 with hx0_eq | hx0_pos
        · rw [← hx0_eq]
          have : 0 < x 1 ^ 2 := by rw [← hx0_eq] at hsq_pos; linarith
          have : 1 * (0 : ℝ) ^ 4 + 4 * (-1) * 0 ^ 3 * x 1 + 6 * 1 * 0 ^ 2 * x 1 ^ 2 +
              4 * 1 * 0 * x 1 ^ 3 + 1 * x 1 ^ 4 = (x 1 ^ 2) ^ 2 := by ring
          rw [this]; positivity
        · rcases eq_or_lt_of_le hx1 with hx1_eq | hx1_pos
          · rw [← hx1_eq]
            have : 1 * x 0 ^ 4 + 4 * (-1) * x 0 ^ 3 * 0 + 6 * 1 * x 0 ^ 2 * 0 ^ 2 +
                4 * 1 * x 0 * 0 ^ 3 + 1 * 0 ^ 4 = (x 0 ^ 2) ^ 2 := by ring
            rw [this]; positivity
          · have : 1 * x 0 ^ 4 + 4 * (-1) * x 0 ^ 3 * x 1 + 6 * 1 * x 0 ^ 2 * x 1 ^ 2 +
                4 * 1 * x 0 * x 1 ^ 3 + 1 * x 1 ^ 4 =
                (x 0 - x 1) ^ 4 + 8 * x 0 * x 1 ^ 3 := by ring
            rw [this]; positivity
      · exfalso; linarith
    · rw [ha1, hc1]
      rcases hb with hb1 | hbm1
      · rw [hb1]
        have : 1 * x 0 ^ 4 + 4 * 1 * x 0 ^ 3 * x 1 + 6 * 1 * x 0 ^ 2 * x 1 ^ 2 +
            4 * 1 * x 0 * x 1 ^ 3 + 1 * x 1 ^ 4 =
            (x 0 ^ 2 + x 1 ^ 2) ^ 2 +
              4 * x 0 * x 1 * (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) := by ring
        rw [this]; positivity
      · rw [hbm1]
        have : 1 * x 0 ^ 4 + 4 * 1 * x 0 ^ 3 * x 1 + 6 * (-1) * x 0 ^ 2 * x 1 ^ 2 +
            4 * 1 * x 0 * x 1 ^ 3 + 1 * x 1 ^ 4 =
            (x 0 ^ 2 + x 1 ^ 2) ^ 2 + 4 * x 0 * x 1 * (x 0 - x 1) ^ 2 := by ring
        rw [this]; positivity

/-! ### Section 2: Corollary 2.1 (`\label{cor:1}`, `main.tex:273-292`) -/

/-- **Corollary 2.1(1) (`\label{cor:1}`, `main.tex:273-275, 283-287`)**:
Let `T` be a 4th-order 2-dimensional symmetric tensor with `T ![0, 0, 0, 0] ≥ 1` and
`T ![1, 1, 1, 1] ≥ 1`. If `T ![0, 0, 0, 1] ≥ 1`, `T ![0, 1, 1, 1] ≥ 1`, and
`T ![0, 0, 1, 1] ≥ -1`, then `T` is strictly copositive. -/
theorem IsSymmetric.isStrictlyCopositive_four_two_of_ge_one {T : CubicTensor 4 2 ℝ}
    (hT : T.IsSymmetric) (h0000 : 1 ≤ T ![0, 0, 0, 0]) (h1111 : 1 ≤ T ![1, 1, 1, 1])
    (h0001 : 1 ≤ T ![0, 0, 0, 1]) (h0111 : 1 ≤ T ![0, 1, 1, 1]) (h0011 : -1 ≤ T ![0, 0, 1, 1]) :
    T.IsStrictlyCopositive := by
  intro x hx hne
  rw [IsSymmetric.homogForm_four_two hT]
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have hx0_eq : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1_eq : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hne
    ext i
    fin_cases i
    · exact hx0_eq
    · exact hx1_eq
  have hbase : 0 < (x 0 ^ 2 + x 1 ^ 2) ^ 2 + 4 * x 0 * x 1 * (x 0 - x 1) ^ 2 := by positivity
  have hdiff : T ![0, 0, 0, 0] * x 0 ^ 4 + 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
      6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
      T ![1, 1, 1, 1] * x 1 ^ 4 -
      ((x 0 ^ 2 + x 1 ^ 2) ^ 2 + 4 * x 0 * x 1 * (x 0 - x 1) ^ 2) =
      (T ![0, 0, 0, 0] - 1) * x 0 ^ 4 + 4 * (T ![0, 0, 0, 1] - 1) * x 0 ^ 3 * x 1 +
      6 * (T ![0, 0, 1, 1] + 1) * x 0 ^ 2 * x 1 ^ 2 +
      4 * (T ![0, 1, 1, 1] - 1) * x 0 * x 1 ^ 3 + (T ![1, 1, 1, 1] - 1) * x 1 ^ 4 := by ring
  have hge : 0 ≤ (T ![0, 0, 0, 0] - 1) * x 0 ^ 4 + 4 * (T ![0, 0, 0, 1] - 1) * x 0 ^ 3 * x 1 +
      6 * (T ![0, 0, 1, 1] + 1) * x 0 ^ 2 * x 1 ^ 2 +
      4 * (T ![0, 1, 1, 1] - 1) * x 0 * x 1 ^ 3 + (T ![1, 1, 1, 1] - 1) * x 1 ^ 4 := by
    have : 0 ≤ T ![0, 0, 0, 0] - 1 := by linarith
    have : 0 ≤ T ![0, 0, 0, 1] - 1 := by linarith
    have : 0 ≤ T ![0, 0, 1, 1] + 1 := by linarith
    have : 0 ≤ T ![0, 1, 1, 1] - 1 := by linarith
    have : 0 ≤ T ![1, 1, 1, 1] - 1 := by linarith
    positivity
  linarith

/-- **Corollary 2.1(2) (`\label{cor:1}`, `main.tex:276-278, 289-292`)**:
Let `T` be a 4th-order 2-dimensional symmetric tensor with `T ![0, 0, 0, 0] ≥ 1` and
`T ![1, 1, 1, 1] ≥ 1`. If `T ![0, 0, 0, 1] ≥ -1`, `T ![0, 1, 1, 1] ≥ -1`, and
`T ![0, 0, 1, 1] ≥ 1`, then `T` is copositive. -/
theorem IsSymmetric.isCopositive_four_two_of_ge_one {T : CubicTensor 4 2 ℝ}
    (hT : T.IsSymmetric) (h0000 : 1 ≤ T ![0, 0, 0, 0]) (h1111 : 1 ≤ T ![1, 1, 1, 1])
    (h0001 : -1 ≤ T ![0, 0, 0, 1]) (h0111 : -1 ≤ T ![0, 1, 1, 1]) (h0011 : 1 ≤ T ![0, 0, 1, 1]) :
    T.IsCopositive := by
  intro x hx
  rw [IsSymmetric.homogForm_four_two hT]
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hbase : 0 ≤ (x 0 - x 1) ^ 4 := by positivity
  have hdiff : T ![0, 0, 0, 0] * x 0 ^ 4 + 4 * T ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
      6 * T ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 4 * T ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
      T ![1, 1, 1, 1] * x 1 ^ 4 - (x 0 - x 1) ^ 4 =
      (T ![0, 0, 0, 0] - 1) * x 0 ^ 4 + 4 * (T ![0, 0, 0, 1] + 1) * x 0 ^ 3 * x 1 +
      6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
      4 * (T ![0, 1, 1, 1] + 1) * x 0 * x 1 ^ 3 + (T ![1, 1, 1, 1] - 1) * x 1 ^ 4 := by ring
  have hge : 0 ≤ (T ![0, 0, 0, 0] - 1) * x 0 ^ 4 + 4 * (T ![0, 0, 0, 1] + 1) * x 0 ^ 3 * x 1 +
      6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
      4 * (T ![0, 1, 1, 1] + 1) * x 0 * x 1 ^ 3 + (T ![1, 1, 1, 1] - 1) * x 1 ^ 4 := by
    have : 0 ≤ T ![0, 0, 0, 0] - 1 := by linarith
    have : 0 ≤ T ![0, 0, 0, 1] + 1 := by linarith
    have : 0 ≤ T ![0, 0, 1, 1] - 1 := by linarith
    have : 0 ≤ T ![0, 1, 1, 1] + 1 := by linarith
    have : 0 ≤ T ![1, 1, 1, 1] - 1 := by linarith
    positivity
  linarith

/-! ### Section 2: Diagonal Rescaling (`main.tex:294-298`), Corollary 2.2, and Theorem 1.3 Part 2 -/

/-- Diagonally rescaled unit-diagonal 4th-order 2-dimensional symmetric tensor (`main.tex:294`):
for `A` with `a₁₁₁₁ > 0` and `a₂₂₂₂ > 0`, sets `t₁₁₁₁ = t₂₂₂₂ = 1`,
`t₁₁₁₂ = a₁₁₁₂ a₁₁₁₁^{-3/4} a₂₂₂₂^{-1/4}`, `t₁₁₂₂ = a₁₁₂₂ a₁₁₁₁^{-1/2} a₂₂₂₂^{-1/2}`, and
`t₁₂₂₂ = a₁₂₂₂ a₁₁₁₁^{-1/4} a₂₂₂₂^{-3/4}`. -/
noncomputable def rescale4D2 (A : CubicTensor 4 2 ℝ) : CubicTensor 4 2 ℝ :=
  let r₀ := Real.sqrt (Real.sqrt (A ![0, 0, 0, 0]))
  let r₁ := Real.sqrt (Real.sqrt (A ![1, 1, 1, 1]))
  mkSymm4D2 1
    (A ![0, 0, 0, 1] / (r₀ ^ 3 * r₁))
    (A ![0, 0, 1, 1] / (r₀ ^ 2 * r₁ ^ 2))
    (A ![0, 1, 1, 1] / (r₀ * r₁ ^ 3))
    1

theorem isSymmetric_rescale4D2 (A : CubicTensor 4 2 ℝ) : (rescale4D2 A).IsSymmetric := by
  exact isSymmetric_mkSymm4D2 _ _ _ _ _

@[simp] theorem rescale4D2_0000 (A : CubicTensor 4 2 ℝ) :
    rescale4D2 A ![0, 0, 0, 0] = 1 := by
  rfl

@[simp] theorem rescale4D2_1111 (A : CubicTensor 4 2 ℝ) :
    rescale4D2 A ![1, 1, 1, 1] = 1 := by
  rfl

@[simp] theorem rescale4D2_0001 (A : CubicTensor 4 2 ℝ) :
    rescale4D2 A ![0, 0, 0, 1] =
      A ![0, 0, 0, 1] /
        (Real.sqrt (Real.sqrt (A ![0, 0, 0, 0])) ^ 3 *
          Real.sqrt (Real.sqrt (A ![1, 1, 1, 1]))) := by
  rfl

@[simp] theorem rescale4D2_0011 (A : CubicTensor 4 2 ℝ) :
    rescale4D2 A ![0, 0, 1, 1] =
      A ![0, 0, 1, 1] /
        (Real.sqrt (Real.sqrt (A ![0, 0, 0, 0])) ^ 2 *
          Real.sqrt (Real.sqrt (A ![1, 1, 1, 1])) ^ 2) := by
  rfl

@[simp] theorem rescale4D2_0111 (A : CubicTensor 4 2 ℝ) :
    rescale4D2 A ![0, 1, 1, 1] =
      A ![0, 1, 1, 1] /
        (Real.sqrt (Real.sqrt (A ![0, 0, 0, 0])) *
          Real.sqrt (Real.sqrt (A ![1, 1, 1, 1])) ^ 3) := by
  rfl

private lemma rpow_quarter_eq_sqrt_sqrt {u : ℝ} (hu : 0 ≤ u) :
    u ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt u) := by
  set r := Real.sqrt (Real.sqrt u)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr4 : r ^ (4 : ℕ) = u := by
    have hr2 : r ^ 2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg u)
    have : r ^ (4 : ℕ) = (r ^ 2) ^ 2 := by ring
    rw [this, hr2, Real.sq_sqrt hu]
  rw [← hr4, ← Real.rpow_natCast r 4, ← Real.rpow_mul hr]
  norm_num

private lemma rpow_three_quarters_eq_sqrt_sqrt_cube {u : ℝ} (hu : 0 ≤ u) :
    u ^ (3 / 4 : ℝ) = Real.sqrt (Real.sqrt u) ^ 3 := by
  set r := Real.sqrt (Real.sqrt u)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr4 : r ^ (4 : ℕ) = u := by
    have hr2 : r ^ 2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg u)
    have : r ^ (4 : ℕ) = (r ^ 2) ^ 2 := by ring
    rw [this, hr2, Real.sq_sqrt hu]
  rw [← hr4, ← Real.rpow_natCast r 4, ← Real.rpow_mul hr,
    show (4 : ℕ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Rescaling identity `A y⁴ = (rescale4D2 A) x⁴` where
`x = (a₁₁₁₁^{1/4} y₁, a₂₂₂₂^{1/4} y₂)` (`main.tex:295-297`). -/
theorem IsSymmetric.homogForm_eq_rescale4D2 {A : CubicTensor 4 2 ℝ} (hA : A.IsSymmetric)
    (h0 : 0 < A ![0, 0, 0, 0]) (h1 : 0 < A ![1, 1, 1, 1]) (y : Fin 2 → ℝ) :
    A.homogForm y =
      (rescale4D2 A).homogForm
        ![Real.sqrt (Real.sqrt (A ![0, 0, 0, 0])) * y 0,
          Real.sqrt (Real.sqrt (A ![1, 1, 1, 1])) * y 1] := by
  rw [IsSymmetric.homogForm_four_two hA,
    IsSymmetric.homogForm_four_two (isSymmetric_rescale4D2 A)]
  simp only [rescale4D2_0000, rescale4D2_1111, rescale4D2_0001, rescale4D2_0011, rescale4D2_0111,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  set r₀ := Real.sqrt (Real.sqrt (A ![0, 0, 0, 0]))
  set r₁ := Real.sqrt (Real.sqrt (A ![1, 1, 1, 1]))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h0)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1)
  have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
  have hr₁_ne : r₁ ≠ 0 := hr₁_pos.ne'
  have hr₀4 : r₀ ^ 4 = A ![0, 0, 0, 0] := by
    have hr₀2 : r₀ ^ 2 = Real.sqrt (A ![0, 0, 0, 0]) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc r₀ ^ 4 = (r₀ ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (A ![0, 0, 0, 0])) ^ 2 := by rw [hr₀2]
      _ = A ![0, 0, 0, 0] := Real.sq_sqrt h0.le
  have hr₁4 : r₁ ^ 4 = A ![1, 1, 1, 1] := by
    have hr₁2 : r₁ ^ 2 = Real.sqrt (A ![1, 1, 1, 1]) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc r₁ ^ 4 = (r₁ ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (A ![1, 1, 1, 1])) ^ 2 := by rw [hr₁2]
      _ = A ![1, 1, 1, 1] := Real.sq_sqrt h1.le
  rw [← hr₀4, ← hr₁4]
  field_simp

/-- Copositivity of `A` coincides with copositivity of `rescale4D2 A` (`main.tex:298`). -/
theorem IsSymmetric.isCopositive_iff_rescale4D2 {A : CubicTensor 4 2 ℝ} (hA : A.IsSymmetric)
    (h0 : 0 < A ![0, 0, 0, 0]) (h1 : 0 < A ![1, 1, 1, 1]) :
    A.IsCopositive ↔ (rescale4D2 A).IsCopositive := by
  set r₀ := Real.sqrt (Real.sqrt (A ![0, 0, 0, 0]))
  set r₁ := Real.sqrt (Real.sqrt (A ![1, 1, 1, 1]))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h0)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1)
  constructor
  · intro hcop x hx
    let y : Fin 2 → ℝ := ![x 0 / r₀, x 1 / r₁]
    have hy : ∀ i, 0 ≤ y i := fun i ↦ by
      fin_cases i
      · exact div_nonneg (hx 0) hr₀_pos.le
      · exact div_nonneg (hx 1) hr₁_pos.le
    have h := hcop y hy
    rw [IsSymmetric.homogForm_eq_rescale4D2 hA h0 h1 y] at h
    have hxy : (![r₀ * y 0, r₁ * y 1] : Fin 2 → ℝ) = x := by
      ext i
      fin_cases i
      · simp [y, mul_div_cancel₀ _ hr₀_pos.ne']
      · simp [y, mul_div_cancel₀ _ hr₁_pos.ne']
    rwa [hxy] at h
  · intro hcop y hy
    rw [IsSymmetric.homogForm_eq_rescale4D2 hA h0 h1 y]
    refine hcop _ fun i ↦ ?_
    fin_cases i
    · exact mul_nonneg hr₀_pos.le (hy 0)
    · exact mul_nonneg hr₁_pos.le (hy 1)

/-- Strict copositivity of `A` coincides with strict copositivity of `rescale4D2 A`
(`main.tex:298`). -/
theorem IsSymmetric.isStrictlyCopositive_iff_rescale4D2 {A : CubicTensor 4 2 ℝ}
    (hA : A.IsSymmetric) (h0 : 0 < A ![0, 0, 0, 0]) (h1 : 0 < A ![1, 1, 1, 1]) :
    A.IsStrictlyCopositive ↔ (rescale4D2 A).IsStrictlyCopositive := by
  set r₀ := Real.sqrt (Real.sqrt (A ![0, 0, 0, 0]))
  set r₁ := Real.sqrt (Real.sqrt (A ![1, 1, 1, 1]))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h0)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1)
  constructor
  · intro hscop x hx hne
    let y : Fin 2 → ℝ := ![x 0 / r₀, x 1 / r₁]
    have hxy : (![r₀ * y 0, r₁ * y 1] : Fin 2 → ℝ) = x := by
      ext i
      fin_cases i
      · simp [y, mul_div_cancel₀ _ hr₀_pos.ne']
      · simp [y, mul_div_cancel₀ _ hr₁_pos.ne']
    have hy : ∀ i, 0 ≤ y i := fun i ↦ by
      fin_cases i
      · exact div_nonneg (hx 0) hr₀_pos.le
      · exact div_nonneg (hx 1) hr₁_pos.le
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hne
      rw [← hxy, hy0]
      ext i; fin_cases i <;> simp
    have h := hscop y hy hy_ne
    rw [IsSymmetric.homogForm_eq_rescale4D2 hA h0 h1 y, hxy] at h
    exact h
  · intro hscop y hy hy_ne
    rw [IsSymmetric.homogForm_eq_rescale4D2 hA h0 h1 y]
    refine hscop _ (fun i ↦ ?_) ?_
    · fin_cases i
      · exact mul_nonneg hr₀_pos.le (hy 0)
      · exact mul_nonneg hr₁_pos.le (hy 1)
    · intro h0_vec
      apply hy_ne
      ext i
      fin_cases i
      · have h00 : r₀ * y 0 = 0 := by
          simpa only [Matrix.cons_val_zero, Pi.zero_apply] using congr_fun h0_vec 0
        exact (mul_eq_zero.mp h00).resolve_left hr₀_pos.ne'
      · have h01 : r₁ * y 1 = 0 := by
          simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] using
            congr_fun h0_vec 1
        exact (mul_eq_zero.mp h01).resolve_left hr₁_pos.ne'

/-- **Corollary 2.2(1) (`\label{cor:2}`, `main.tex:299-301`)**:
Let `A` be a 4th-order 2-dimensional symmetric tensor with `A ![0, 0, 0, 0] > 0` and
`A ![1, 1, 1, 1] > 0`. If
`A ![0, 0, 0, 1] ≥ A ![0, 0, 0, 0]^{3/4} A ![1, 1, 1, 1]^{1/4}`,
`A ![0, 0, 1, 1] ≥ -√(A ![0, 0, 0, 0] A ![1, 1, 1, 1])`, and
`A ![0, 1, 1, 1] ≥ A ![0, 0, 0, 0]^{1/4} A ![1, 1, 1, 1]^{3/4}`,
then `A` is strictly copositive. -/
theorem IsSymmetric.isStrictlyCopositive_four_two_of_bounds {A : CubicTensor 4 2 ℝ}
    (hA : A.IsSymmetric) (h0 : 0 < A ![0, 0, 0, 0]) (h1 : 0 < A ![1, 1, 1, 1])
    (h0001 : A ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * A ![1, 1, 1, 1] ^ (1 / 4 : ℝ) ≤ A ![0, 0, 0, 1])
    (h0011 : -Real.sqrt (A ![0, 0, 0, 0] * A ![1, 1, 1, 1]) ≤ A ![0, 0, 1, 1])
    (h0111 : A ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * A ![1, 1, 1, 1] ^ (3 / 4 : ℝ) ≤ A ![0, 1, 1, 1]) :
    A.IsStrictlyCopositive := by
  rw [IsSymmetric.isStrictlyCopositive_iff_rescale4D2 hA h0 h1]
  set r₀ := Real.sqrt (Real.sqrt (A ![0, 0, 0, 0]))
  set r₁ := Real.sqrt (Real.sqrt (A ![1, 1, 1, 1]))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h0)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1)
  have hr₀2 : r₀ ^ 2 = Real.sqrt (A ![0, 0, 0, 0]) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr₁2 : r₁ ^ 2 = Real.sqrt (A ![1, 1, 1, 1]) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsqrt_prod : Real.sqrt (A ![0, 0, 0, 0] * A ![1, 1, 1, 1]) = r₀ ^ 2 * r₁ ^ 2 := by
    rw [Real.sqrt_mul h0.le, ← hr₀2, ← hr₁2]
  rw [rpow_three_quarters_eq_sqrt_sqrt_cube h0.le, rpow_quarter_eq_sqrt_sqrt h1.le] at h0001
  rw [rpow_quarter_eq_sqrt_sqrt h0.le, rpow_three_quarters_eq_sqrt_sqrt_cube h1.le] at h0111
  rw [hsqrt_prod] at h0011
  refine IsSymmetric.isStrictlyCopositive_four_two_of_ge_one (isSymmetric_rescale4D2 A)
    (by simp) (by simp) ?_ ?_ ?_
  · rw [rescale4D2_0001, one_le_div (by positivity)]
    exact h0001
  · rw [rescale4D2_0111, one_le_div (by positivity)]
    exact h0111
  · rw [rescale4D2_0011, le_div_iff₀ (by positivity)]
    linarith

/-- **Corollary 2.2(2) (`\label{cor:2}`, `main.tex:302-304`)**:
Let `A` be a 4th-order 2-dimensional symmetric tensor with `A ![0, 0, 0, 0] > 0` and
`A ![1, 1, 1, 1] > 0`. If
`A ![0, 0, 0, 1] ≥ -A ![0, 0, 0, 0]^{3/4} A ![1, 1, 1, 1]^{1/4}`,
`A ![0, 0, 1, 1] ≥ √(A ![0, 0, 0, 0] A ![1, 1, 1, 1])`, and
`A ![0, 1, 1, 1] ≥ -A ![0, 0, 0, 0]^{1/4} A ![1, 1, 1, 1]^{3/4}`,
then `A` is copositive. -/
theorem IsSymmetric.isCopositive_four_two_of_bounds {A : CubicTensor 4 2 ℝ}
    (hA : A.IsSymmetric) (h0 : 0 < A ![0, 0, 0, 0]) (h1 : 0 < A ![1, 1, 1, 1])
    (h0001 : -(A ![0, 0, 0, 0] ^ (3 / 4 : ℝ) * A ![1, 1, 1, 1] ^ (1 / 4 : ℝ)) ≤ A ![0, 0, 0, 1])
    (h0011 : Real.sqrt (A ![0, 0, 0, 0] * A ![1, 1, 1, 1]) ≤ A ![0, 0, 1, 1])
    (h0111 : -(A ![0, 0, 0, 0] ^ (1 / 4 : ℝ) * A ![1, 1, 1, 1] ^ (3 / 4 : ℝ)) ≤ A ![0, 1, 1, 1]) :
    A.IsCopositive := by
  rw [IsSymmetric.isCopositive_iff_rescale4D2 hA h0 h1]
  set r₀ := Real.sqrt (Real.sqrt (A ![0, 0, 0, 0]))
  set r₁ := Real.sqrt (Real.sqrt (A ![1, 1, 1, 1]))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h0)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1)
  have hr₀2 : r₀ ^ 2 = Real.sqrt (A ![0, 0, 0, 0]) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr₁2 : r₁ ^ 2 = Real.sqrt (A ![1, 1, 1, 1]) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsqrt_prod : Real.sqrt (A ![0, 0, 0, 0] * A ![1, 1, 1, 1]) = r₀ ^ 2 * r₁ ^ 2 := by
    rw [Real.sqrt_mul h0.le, ← hr₀2, ← hr₁2]
  rw [rpow_three_quarters_eq_sqrt_sqrt_cube h0.le, rpow_quarter_eq_sqrt_sqrt h1.le] at h0001
  rw [rpow_quarter_eq_sqrt_sqrt h0.le, rpow_three_quarters_eq_sqrt_sqrt_cube h1.le] at h0111
  rw [hsqrt_prod] at h0011
  refine IsSymmetric.isCopositive_four_two_of_ge_one (isSymmetric_rescale4D2 A)
    (by simp) (by simp) ?_ ?_ ?_
  · rw [rescale4D2_0001, le_div_iff₀ (by positivity)]
    linarith
  · rw [rescale4D2_0111, le_div_iff₀ (by positivity)]
    linarith
  · rw [rescale4D2_0011, one_le_div (by positivity)]
    exact h0011

/-- Unnormalized quartic discriminant `\Delta` for a 4th-order 2-dimensional symmetric tensor from
Theorem 1.3 Part 2 (`main.tex:207-208`). -/
def disc42 (T : CubicTensor 4 2 ℝ) : ℝ :=
  4 * 12 ^ 3 *
    (T ![0, 0, 0, 0] * T ![1, 1, 1, 1] - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] +
      3 * T ![0, 0, 1, 1] ^ 2) ^ 3 -
  72 ^ 2 * 6 ^ 2 *
    (T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
      2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
      T ![0, 0, 1, 1] ^ 3 - T ![0, 0, 0, 1] ^ 2 * T ![1, 1, 1, 1] -
      T ![0, 0, 0, 0] * T ![0, 1, 1, 1] ^ 2) ^ 2

theorem disc42_def (T : CubicTensor 4 2 ℝ) :
    disc42 T =
      4 * 12 ^ 3 *
        (T ![0, 0, 0, 0] * T ![1, 1, 1, 1] - 4 * T ![0, 0, 0, 1] * T ![0, 1, 1, 1] +
          3 * T ![0, 0, 1, 1] ^ 2) ^ 3 -
      72 ^ 2 * 6 ^ 2 *
        (T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
          2 * T ![0, 0, 0, 1] * T ![0, 0, 1, 1] * T ![0, 1, 1, 1] -
          T ![0, 0, 1, 1] ^ 3 - T ![0, 0, 0, 1] ^ 2 * T ![1, 1, 1, 1] -
          T ![0, 0, 0, 0] * T ![0, 1, 1, 1] ^ 2) ^ 2 := by rfl

/-- **Theorem 1.3 Part 2 (`\label{thm:13}`, `main.tex:196-209`)**:
A 4th-order 2-dimensional symmetric tensor `T` with `T ![0, 0, 0, 0] > 0` and
`T ![1, 1, 1, 1] > 0` is copositive if and only if one of the three analytic conditions in
Theorem 1.3 holds. -/
theorem IsSymmetric.isCopositive_four_two_iff {T : CubicTensor 4 2 ℝ} (hT : T.IsSymmetric)
    (h0 : 0 < T ![0, 0, 0, 0]) (h1 : 0 < T ![1, 1, 1, 1]) :
    T.IsCopositive ↔
      (disc42 T ≤ 0 ∧
        0 < T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0]) +
          T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1])) ∨
      (0 ≤ T ![0, 1, 1, 1] ∧ 0 ≤ T ![0, 0, 0, 1] ∧
        0 ≤ 3 * T ![0, 0, 1, 1] + Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ∨
      (0 ≤ disc42 T ∧
        |T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) -
          T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0])| ≤
          Real.sqrt
            (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
              2 * T ![0, 0, 0, 0] * T ![1, 1, 1, 1] *
                Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ∧
        ((-Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) ≤ 3 * T ![0, 0, 1, 1] ∧
          3 * T ![0, 0, 1, 1] ≤ 3 * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ∨
        (Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) < T ![0, 0, 1, 1] ∧
          -Real.sqrt
            (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] -
              2 * T ![0, 0, 0, 0] * T ![1, 1, 1, 1] *
                Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ≤
            T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) +
              T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0])))) := by
  rw [IsSymmetric.isCopositive_iff_rescale4D2 hT h0 h1,
    IsSymmetric.isCopositive_four_two_unit_iff (isSymmetric_rescale4D2 T)
      (rescale4D2_0000 T) (rescale4D2_1111 T)]
  simp only [rescale4D2_0001, rescale4D2_0011, rescale4D2_0111]
  set r₀ := Real.sqrt (Real.sqrt (T ![0, 0, 0, 0]))
  set r₁ := Real.sqrt (Real.sqrt (T ![1, 1, 1, 1]))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h0)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1)
  have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
  have hr₁_ne : r₁ ≠ 0 := hr₁_pos.ne'
  have hr₀2 : r₀ ^ 2 = Real.sqrt (T ![0, 0, 0, 0]) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr₁2 : r₁ ^ 2 = Real.sqrt (T ![1, 1, 1, 1]) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr₀4 : r₀ ^ 4 = T ![0, 0, 0, 0] := by
    calc r₀ ^ 4 = (r₀ ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (T ![0, 0, 0, 0])) ^ 2 := by rw [hr₀2]
      _ = T ![0, 0, 0, 0] := Real.sq_sqrt h0.le
  have hr₁4 : r₁ ^ 4 = T ![1, 1, 1, 1] := by
    calc r₁ ^ 4 = (r₁ ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (T ![1, 1, 1, 1])) ^ 2 := by rw [hr₁2]
      _ = T ![1, 1, 1, 1] := Real.sq_sqrt h1.le
  have hsqrt_prod : Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) = r₀ ^ 2 * r₁ ^ 2 := by
    rw [Real.sqrt_mul h0.le, ← hr₀2, ← hr₁2]
  set a := T ![0, 0, 0, 1] / (r₀ ^ 3 * r₁)
  set b := T ![0, 0, 1, 1] / (r₀ ^ 2 * r₁ ^ 2)
  set c := T ![0, 1, 1, 1] / (r₀ * r₁ ^ 3)
  have hdisc_eq : disc42 T = 4 * 12 ^ 3 * r₀ ^ 12 * r₁ ^ 12 * quarticDiscPrime a b c := by
    rw [quarticDiscPrime_def]
    dsimp [disc42, a, b, c]
    rw [← hr₀4, ← hr₁4]
    field_simp
    ring
  have hscale_disc : 0 < 4 * 12 ^ 3 * r₀ ^ 12 * r₁ ^ 12 := by positivity
  have hdisc_nonpos : quarticDiscPrime a b c ≤ 0 ↔ disc42 T ≤ 0 := by
    rw [hdisc_eq]
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hscale_disc.le h,
      fun h ↦ nonpos_of_mul_nonpos_right h hscale_disc⟩
  have hdisc_nonneg : 0 ≤ quarticDiscPrime a b c ↔ 0 ≤ disc42 T := by
    rw [hdisc_eq]
    exact ⟨fun h ↦ mul_nonneg hscale_disc.le h,
      fun h ↦ nonneg_of_mul_nonneg_right h hscale_disc⟩
  have hsum_eq : r₀ ^ 3 * r₁ ^ 3 * (a + c) =
      T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) +
        T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0]) := by
    dsimp [a, c]
    rw [← hr₀2, ← hr₁2]
    field_simp
  have hdiff_eq : r₀ ^ 3 * r₁ ^ 3 * (a - c) =
      T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) -
        T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0]) := by
    dsimp [a, c]
    rw [← hr₀2, ← hr₁2]
    field_simp
  have h6b_plus : (r₀ ^ 3 * r₁ ^ 3) ^ 2 * (6 * b + 2) =
      6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
        2 * T ![0, 0, 0, 0] * T ![1, 1, 1, 1] *
          Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) := by
    dsimp [b]
    rw [hsqrt_prod, ← hr₀4, ← hr₁4]
    field_simp
  have h6b_minus : (r₀ ^ 3 * r₁ ^ 3) ^ 2 * (6 * b - 2) =
      6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] -
        2 * T ![0, 0, 0, 0] * T ![1, 1, 1, 1] *
          Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) := by
    dsimp [b]
    rw [hsqrt_prod, ← hr₀4, ← hr₁4]
    field_simp
  have hr33_pos : 0 < r₀ ^ 3 * r₁ ^ 3 := by positivity
  have hsqrt_plus : r₀ ^ 3 * r₁ ^ 3 * Real.sqrt (6 * b + 2) =
      Real.sqrt
        (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
          2 * T ![0, 0, 0, 0] * T ![1, 1, 1, 1] *
            Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) := by
    rw [← h6b_plus, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr33_pos.le]
  have hsqrt_minus : r₀ ^ 3 * r₁ ^ 3 * Real.sqrt (6 * b - 2) =
      Real.sqrt
        (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] -
          2 * T ![0, 0, 0, 0] * T ![1, 1, 1, 1] *
            Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) := by
    rw [← h6b_minus, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr33_pos.le]
  have hsum_pos : 0 < a + c ↔
      0 < T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0]) +
        T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) := by
    rw [add_comm (T ![0, 1, 1, 1] * _) _, ← hsum_eq]
    exact ⟨fun h ↦ mul_pos hr33_pos h, fun h ↦ pos_of_mul_pos_right h hr33_pos.le⟩
  have ha_nonneg : 0 ≤ a ↔ 0 ≤ T ![0, 0, 0, 1] := by
    refine ⟨fun h ↦ ?_, fun h ↦ div_nonneg h (by positivity)⟩
    have hmul : 0 ≤ a * (r₀ ^ 3 * r₁) := mul_nonneg h (by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at hmul
  have hc_nonneg : 0 ≤ c ↔ 0 ≤ T ![0, 1, 1, 1] := by
    refine ⟨fun h ↦ ?_, fun h ↦ div_nonneg h (by positivity)⟩
    have hmul : 0 ≤ c * (r₀ * r₁ ^ 3) := mul_nonneg h (by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at hmul
  have h3b_eq : r₀ ^ 2 * r₁ ^ 2 * (3 * b) = 3 * T ![0, 0, 1, 1] := by
    dsimp [b]; field_simp
  have hr22_pos : 0 < r₀ ^ 2 * r₁ ^ 2 := by positivity
  have h13b_nonneg : 0 ≤ 1 + 3 * b ↔
      0 ≤ 3 * T ![0, 0, 1, 1] + Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) := by
    have : r₀ ^ 2 * r₁ ^ 2 * (1 + 3 * b) =
        3 * T ![0, 0, 1, 1] + Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) := by
      rw [hsqrt_prod, ← h3b_eq]; ring
    rw [← this]
    exact ⟨fun h ↦ mul_nonneg hr22_pos.le h, fun h ↦ nonneg_of_mul_nonneg_right h hr22_pos⟩
  have habs_iff : |a - c| ≤ Real.sqrt (6 * b + 2) ↔
      |T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) -
        T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0])| ≤
        Real.sqrt
          (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] +
            2 * T ![0, 0, 0, 0] * T ![1, 1, 1, 1] *
              Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) := by
    rw [← hdiff_eq, ← hsqrt_plus, abs_mul, abs_of_pos hr33_pos,
      mul_le_mul_iff_right₀ hr33_pos]
  have h3b_ge_m1 : -1 ≤ 3 * b ↔
      -Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) ≤ 3 * T ![0, 0, 1, 1] := by
    rw [hsqrt_prod, ← h3b_eq]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by
      have : r₀ ^ 2 * r₁ ^ 2 * (-1) ≤ r₀ ^ 2 * r₁ ^ 2 * (3 * b) := by linarith
      exact le_of_mul_le_mul_left this hr22_pos⟩
  have h3b_le_3 : 3 * b ≤ 3 ↔
      3 * T ![0, 0, 1, 1] ≤ 3 * Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) := by
    rw [hsqrt_prod, ← h3b_eq]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by
      have : r₀ ^ 2 * r₁ ^ 2 * (3 * b) ≤ r₀ ^ 2 * r₁ ^ 2 * 3 := by linarith
      exact le_of_mul_le_mul_left this hr22_pos⟩
  have hb_gt_1 : 1 < b ↔ Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1]) < T ![0, 0, 1, 1] := by
    rw [hsqrt_prod]
    dsimp [b]
    rw [one_lt_div hr22_pos]
  have hsum_ge_minus : -Real.sqrt (6 * b - 2) ≤ a + c ↔
      -Real.sqrt
        (6 * T ![0, 0, 0, 0] * T ![0, 0, 1, 1] * T ![1, 1, 1, 1] -
          2 * T ![0, 0, 0, 0] * T ![1, 1, 1, 1] *
            Real.sqrt (T ![0, 0, 0, 0] * T ![1, 1, 1, 1])) ≤
        T ![0, 0, 0, 1] * Real.sqrt (T ![1, 1, 1, 1]) +
          T ![0, 1, 1, 1] * Real.sqrt (T ![0, 0, 0, 0]) := by
    rw [← hsum_eq, ← hsqrt_minus]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by
      have : r₀ ^ 3 * r₁ ^ 3 * (-Real.sqrt (6 * b - 2)) ≤ r₀ ^ 3 * r₁ ^ 3 * (a + c) := by
        linarith
      exact le_of_mul_le_mul_left this hr33_pos⟩
  rw [hdisc_nonpos, hsum_pos, ha_nonneg, hc_nonneg, h13b_nonneg, hdisc_nonneg, habs_iff,
    h3b_ge_m1, h3b_le_3, hb_gt_1, hsum_ge_minus,
    and_left_comm (a := 0 ≤ T ![0, 0, 0, 1]) (b := 0 ≤ T ![0, 1, 1, 1])]

end Papers.arxiv_2312_01683
