module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v1),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13887.PathSupport
public import Papers.arxiv_2308_13887.Periodicity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational

/-!
# Blow-Ups of Paths: `P_{11}`, Conjecture 1 Disproof, Remark 1, and Periodicity/PST (Section 8)

This module formalizes the second half of Section 8 of Bikash Bhattacharjya, Hermie Monterde, and
Hiranmoy Pal, *Quantum walks on blow-up graphs* (`arXiv:2308.13887v1`), under standard Lean axioms.

## Main declarations

- **`P_{11}` analysis and Conjecture 1 disproof**:
  `Papers.arxiv_2308_13887.linearIndependent_one_sqrt_two_sqrt_three_sqrt_six`,
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_eleven_of_mem`,
  `Papers.arxiv_2308_13887.hasPGST_blowUp_two_pathGraph_eleven_of_dvd_four`,
  `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_blowUp_two_pathGraph_eleven_iff`,
  `Papers.arxiv_2308_13887.PathBlowUpPGSTConjecture`,
  `Papers.arxiv_2308_13887.pathBlowUpPGSTConjecture_def`,
  `Papers.arxiv_2308_13887.pathBlowUpPGSTConjecture_nonvacuous`,
  `Papers.arxiv_2308_13887.not_pathBlowUpPGSTConjecture`.
- **Remark 1**:
  `Papers.arxiv_2308_13887.hasPrettyGoodStateTransfer_pathGraph_eleven_one_nine`,
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_eleven_one`.
- **Theorem 10 (`arXiv_Version_2.tex:469-475`)**:
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_pathGraph_forall_iff`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_pathGraph_two`,
  `Papers.arxiv_2308_13887.isLeast_period_blowUp_pathGraph_two`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_pathGraph_three`,
  `Papers.arxiv_2308_13887.isLeast_period_blowUp_pathGraph_three`,
  `Papers.arxiv_2308_13887.isPeriodicAt_blowUp_pathGraph_five_mid`,
  `Papers.arxiv_2308_13887.isLeast_period_blowUp_pathGraph_five_mid`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransfer_blowUp_two_pathGraph_iff`,
  `Papers.arxiv_2308_13887.isLeast_pstTime_blowUp_two_pathGraph_two`,
  `Papers.arxiv_2308_13887.isLeast_pstTime_blowUp_two_pathGraph_three`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v1`),
Section 8, lines 454–475 (`P_{11}` discussion, Conjecture `\label{con}`, Remark `\label{rem3}`,
and Theorem 10).

## Formalization Notes

- **`P_{11}` even vertices (`arXiv_Version_2.tex:454-456`) & Conjecture 1 (`\label{con}`,
  `arXiv_Version_2.tex:457-460`)**: The paper claims that `(0, u)` is not involved in PGST in
  `blowUp 2 (pathGraph 11)` for every 1-based even vertex `u ∈ {2, 4, 6, 8, 10}` (`u.val ∈
  {1, 3, 5, 7, 9}`), asserting `θ_9 ∈ σ_u(P_{11})`. In fact `12 ∣ 9 * 4` and `12 ∣ 9 * 8`, so
  `θ_8` (`-√2`, 1-based `θ_9`) and `θ_2` (`√2`) are absent from the support at `u.val ∈ {3, 7}`,
  and PGST **does** occur between `(0, u)` and `(1, u)` at `u.val = 3, 7` via Kronecker's theorem.
  This yields a refutation `not_pathBlowUpPGSTConjecture` at `t = 2, r = 3, u = 3` (1-based
  `4`). Note that Remark 1 remains valid for `u.val = 1` (1-based `2`) and `9`
  (1-based `10`).
-/

public section

open Filter SimpleGraph
open scoped Matrix Topology

namespace Papers.arxiv_2308_13887

/-! ### 1. Linear Independence of `{1, √2, √3, √6}` and Spectrum of `P_{11}` -/

section PathEleven

private lemma not_isSquare_two : ¬ IsSquare 2 := by
  rintro ⟨k, hk⟩
  have hk_le : k ≤ 2 := by nlinarith
  interval_cases k <;> omega

private lemma not_isSquare_three : ¬ IsSquare 3 := by
  rintro ⟨k, hk⟩
  have hk_le : k ≤ 2 := by nlinarith
  interval_cases k <;> omega

private lemma not_isSquare_six : ¬ IsSquare 6 := by
  rintro ⟨k, hk⟩
  have hk_le : k ≤ 3 := by nlinarith
  interval_cases k <;> omega

private lemma eq_zero_of_sq_eq_nat_mul_sq {d : ℕ} (hirr : Irrational (Real.sqrt d))
    {x y : ℚ} (h : x ^ 2 = (d : ℚ) * y ^ 2) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hy_ne
    have hq_sq : ((x / y : ℚ) : ℝ) ^ 2 = (d : ℝ) := by
      have hyr : (y : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hy_ne
      have hreal : (x : ℝ) ^ 2 = (d : ℝ) * (y : ℝ) ^ 2 := by exact_mod_cast h
      push_cast
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hyr)]
      exact hreal
    have hsqrt : Real.sqrt d = ((|x / y| : ℚ) : ℝ) := by
      rw [Rat.cast_abs]
      symm
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hq_sq]
    exact hirr ⟨|x / y|, hsqrt.symm⟩
  subst hy
  rw [zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff] at h
  exact ⟨h, rfl⟩

/-- The real numbers `1, √2, √3, √6` are `ℚ`-linearly independent. -/
theorem linearIndependent_one_sqrt_two_sqrt_three_sqrt_six :
    LinearIndependent ℚ ![1, Real.sqrt 2, Real.sqrt 3, Real.sqrt 6] := by
  have hirr2 : Irrational (Real.sqrt 2) := irrational_sqrt_natCast_iff.mpr not_isSquare_two
  have hirr3 : Irrational (Real.sqrt 3) := irrational_sqrt_natCast_iff.mpr not_isSquare_three
  have hirr6 : Irrational (Real.sqrt 6) := irrational_sqrt_natCast_iff.mpr not_isSquare_six
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_four] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.smul_def,
    mul_one] at hc
  set a : ℚ := c 0
  set b : ℚ := c 1
  set d : ℚ := c 2
  set e : ℚ := c 3
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul zero_le_two]
  have hlin : (a : ℝ) + (b : ℝ) * Real.sqrt 2 = -(((d : ℝ) + (e : ℝ) * Real.sqrt 2) *
      Real.sqrt 3) := by
    rw [h6] at hc
    linarith
  have hsq : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 =
      3 * ((d : ℝ) + (e : ℝ) * Real.sqrt 2) ^ 2 := by
    have h1 := congrArg (fun x : ℝ ↦ x ^ 2) hlin
    rw [neg_sq, mul_pow, Real.sq_sqrt (by positivity)] at h1
    linarith
  rw [add_sq, add_sq, mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at hsq
  have hrat2 : ((a ^ 2 + 2 * b ^ 2 - 3 * d ^ 2 - 6 * e ^ 2 : ℚ) : ℝ) =
      ((6 * d * e - 2 * a * b : ℚ) : ℝ) * Real.sqrt 2 := by
    push_cast; linarith
  have hB : 6 * d * e - 2 * a * b = 0 := by
    by_contra hne
    have hne_r : ((6 * d * e - 2 * a * b : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    refine hirr2 ⟨(a ^ 2 + 2 * b ^ 2 - 3 * d ^ 2 - 6 * e ^ 2) / (6 * d * e - 2 * a * b), ?_⟩
    push_cast at hne_r ⊢; rw [div_eq_iff hne_r]; linarith
  have hA : a ^ 2 + 2 * b ^ 2 - 3 * d ^ 2 - 6 * e ^ 2 = 0 := by
    rw [hB, Rat.cast_zero, zero_mul] at hrat2
    exact_mod_cast hrat2
  have hsq_diff : (a ^ 2 - 2 * b ^ 2) ^ 2 = (3 * (d ^ 2 - 2 * e ^ 2)) ^ 2 := by
    have hA' : a ^ 2 + 2 * b ^ 2 = 3 * (d ^ 2 + 2 * e ^ 2) := by linarith
    have hB' : a * b = 3 * d * e := by linarith
    calc (a ^ 2 - 2 * b ^ 2) ^ 2
        = (a ^ 2 + 2 * b ^ 2) ^ 2 - 8 * (a * b) ^ 2 := by ring
      _ = (3 * (d ^ 2 + 2 * e ^ 2)) ^ 2 - 8 * (3 * d * e) ^ 2 := by rw [hA', hB']
      _ = (3 * (d ^ 2 - 2 * e ^ 2)) ^ 2 := by ring
  have h0 : a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_diff with heq | heq
    · have had := eq_zero_of_sq_eq_nat_mul_sq hirr3 (show a ^ 2 = 3 * d ^ 2 by linarith)
      have hbe := eq_zero_of_sq_eq_nat_mul_sq hirr3 (show b ^ 2 = 3 * e ^ 2 by linarith)
      exact ⟨had.1, hbe.1, had.2, hbe.2⟩
    · have hae := eq_zero_of_sq_eq_nat_mul_sq hirr6 (show a ^ 2 = 6 * e ^ 2 by linarith)
      have hbd := eq_zero_of_sq_eq_nat_mul_sq hirr6 (show (2 * b) ^ 2 = 6 * d ^ 2 by linarith)
      exact ⟨hae.1, by linarith [hbd.1], hbd.2, hae.2⟩
  intro i
  fin_cases i
  · exact h0.1
  · exact h0.2.1
  · exact h0.2.2.1
  · exact h0.2.2.2

/-- The tuple `(1, √3, (√6 + √2) / 2, (√6 - √2) / 2)` is `ℚ`-linearly independent. -/
theorem linearIndependent_one_sqrt_three_sqrt_six_pm_two :
    LinearIndependent ℚ
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ))
        ![Real.sqrt 3, (Real.sqrt 6 + Real.sqrt 2) / 2, (Real.sqrt 6 - Real.sqrt 2) / 2]) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Fin.sum_univ_three] at hc
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Rat.smul_def, mul_one] at hc
  let coeff : Fin 4 → ℚ :=
    ![c (.inl ()), (c (.inr 1) - c (.inr 2)) / 2, c (.inr 0), (c (.inr 1) + c (.inr 2)) / 2]
  have hsum : ∑ i : Fin 4, coeff i • ![1, Real.sqrt 2, Real.sqrt 3, Real.sqrt 6] i = 0 := by
    rw [Fin.sum_univ_four]
    simp only [coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.smul_def,
      Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_ofNat]
    linear_combination hc
  have hz := (Fintype.linearIndependent_iff.mp
    linearIndependent_one_sqrt_two_sqrt_three_sqrt_six) coeff hsum
  have h0 : c (.inl ()) = 0 := by simpa [coeff] using hz 0
  have h1 : (c (.inr 1) - c (.inr 2)) / 2 = 0 := by simpa [coeff] using hz 1
  have h2 : c (.inr 0) = 0 := by simpa [coeff] using hz 2
  have h3 : (c (.inr 1) + c (.inr 2)) / 2 = 0 := by simpa [coeff] using hz 3
  rintro (_ | i)
  · exact h0
  · rcases i with ⟨i, hi⟩
    interval_cases i
    · exact h2
    · change c (.inr 1) = 0; linarith
    · change c (.inr 2) = 0; linarith

private lemma cos_pi_div_twelve :
    Real.cos (Real.pi / 12) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
  rw [show Real.pi / 12 = Real.pi / 4 - Real.pi / 6 by ring, Real.cos_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul zero_le_two]; norm_num
  nlinarith

private lemma cos_five_pi_div_twelve :
    Real.cos (5 * Real.pi / 12) = (Real.sqrt 6 - Real.sqrt 2) / 4 := by
  rw [show 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 by ring, Real.cos_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul zero_le_two]; norm_num
  nlinarith

private lemma pathAdjEigenvalue_eleven (j : Fin 11) :
    pathAdjEigenvalue 11 j =
      match j.val with
      | 0 => (Real.sqrt 6 + Real.sqrt 2) / 2
      | 1 => Real.sqrt 3
      | 2 => Real.sqrt 2
      | 3 => 1
      | 4 => (Real.sqrt 6 - Real.sqrt 2) / 2
      | 5 => 0
      | 6 => -((Real.sqrt 6 - Real.sqrt 2) / 2)
      | 7 => -1
      | 8 => -Real.sqrt 2
      | 9 => -Real.sqrt 3
      | _ => -((Real.sqrt 6 + Real.sqrt 2) / 2) := by
  rcases j with ⟨j, hj⟩
  interval_cases j <;> simp only [pathAdjEigenvalue_apply]
  · rw [show (((0 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) = Real.pi / 12 by
      norm_num, cos_pi_div_twelve]; ring
  · rw [show (((1 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) = Real.pi / 6 by
      norm_num; ring, Real.cos_pi_div_six]; ring
  · rw [show (((2 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) = Real.pi / 4 by
      norm_num; ring, Real.cos_pi_div_four]; ring
  · rw [show (((3 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) = Real.pi / 3 by
      norm_num; ring, Real.cos_pi_div_three]; ring
  · rw [show (((4 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) = 5 * Real.pi / 12 by
      norm_num, cos_five_pi_div_twelve]; ring
  · rw [show (((5 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) = Real.pi / 2 by
      norm_num; ring, Real.cos_pi_div_two]; ring
  · rw [show (((6 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) =
      Real.pi - 5 * Real.pi / 12 by norm_num; ring, Real.cos_pi_sub, cos_five_pi_div_twelve]; ring
  · rw [show (((7 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) =
      Real.pi - Real.pi / 3 by norm_num; ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  · rw [show (((8 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) =
      Real.pi - Real.pi / 4 by norm_num; ring, Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  · rw [show (((9 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) =
      Real.pi - Real.pi / 6 by norm_num; ring, Real.cos_pi_sub, Real.cos_pi_div_six]; ring
  · rw [show (((10 : ℕ) : ℝ) + 1) * Real.pi / (((11 : ℕ) : ℝ) + 1) =
      Real.pi - Real.pi / 12 by norm_num; ring, Real.cos_pi_sub, cos_pi_div_twelve]; ring

/-- For `u.val ∈ {1, 5, 9}` (1-based `2, 6, 10`), `θ_4, θ_8, θ_{10}` lie in
`(pathGraph 11).eigenvalueSupport u` and satisfy `θ_4 - θ_8 + θ_{10} = 0`, so `blowUp 2 P_{11}`
has no PGST between `(0, u)` and `(1, u)`. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_eleven_of_mem {u : Fin 11}
    (hu : u.val ∈ ({1, 5, 9} : Finset ℕ)) :
    ¬ (blowUp 2 (pathGraph 11)).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  let θ : Fin 3 → ℝ :=
    ![pathAdjEigenvalue 11 4, pathAdjEigenvalue 11 8, pathAdjEigenvalue 11 10]
  let m : Fin 3 → ℤ := ![1, -1, 1]
  refine not_hasPrettyGoodStateTransfer_blowUp_two_of_odd_int_relation (pathGraph 11) u θ m
    ?_ ?_ ⟨0, by simp [m, Fin.sum_univ_three]⟩
  · intro i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change pathAdjEigenvalue 11 4 ∈ (pathGraph 11).eigenvalueSupport u
      rw [eigenvalueSupport_pathGraph_iff]; rcases hu with h | h | h <;> simp [h]
    · change pathAdjEigenvalue 11 8 ∈ (pathGraph 11).eigenvalueSupport u
      rw [eigenvalueSupport_pathGraph_iff]; rcases hu with h | h | h <;> simp [h]
    · change pathAdjEigenvalue 11 10 ∈ (pathGraph 11).eigenvalueSupport u
      rw [eigenvalueSupport_pathGraph_iff]; rcases hu with h | h | h <;> simp [h]
  · rw [Fin.sum_univ_three]
    simp only [θ, m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pathAdjEigenvalue_eleven]
    norm_num; ring

/-- For `u.val = 3` or `u.val = 7` (1-based `4, 8`, i.e., `4 ∣ u.val + 1`), `θ_2, θ_5, θ_8`
drop from `(pathGraph 11).eigenvalueSupport u`, and Kronecker's theorem yields PGST between
`(0, u)` and `(1, u)` in `blowUp 2 (pathGraph 11)`. -/
theorem hasPGST_blowUp_two_pathGraph_eleven_of_dvd_four {u : Fin 11} (hu : 4 ∣ u.val + 1) :
    (blowUp 2 (pathGraph 11)).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  let β : Fin 3 → ℝ :=
    ![Real.sqrt 3, (Real.sqrt 6 + Real.sqrt 2) / 2, (Real.sqrt 6 - Real.sqrt 2) / 2]
  refine hasPGST_blowUp_two_of_pm_linearIndependent_add_rel (pathGraph 11) u β
    linearIndependent_one_sqrt_three_sqrt_six_pm_two 1 (fun _ ↦ 0) (by simp) ?_
  intro θ hθ
  obtain ⟨j, rfl, hdvd⟩ := (mem_eigenvalueSupport_pathGraph_iff_exists 11 u θ).mp hθ
  have hu37 : u.val = 3 ∨ u.val = 7 := by
    have := u.isLt
    obtain ⟨k, hk⟩ := hu
    omega
  rcases j with ⟨j, hj⟩
  interval_cases j
  · exact Or.inl ⟨1, Or.inl (by rw [pathAdjEigenvalue_eleven]; simp [β])⟩
  · exact Or.inl ⟨0, Or.inl (by rw [pathAdjEigenvalue_eleven]; simp [β])⟩
  · exfalso; apply hdvd; rcases hu37 with h | h <;> simp [h]
  · exact Or.inr (Or.inl (by rw [pathAdjEigenvalue_eleven]; rfl))
  · exact Or.inl ⟨2, Or.inl (by rw [pathAdjEigenvalue_eleven]; simp [β])⟩
  · exfalso; apply hdvd; rcases hu37 with h | h <;> simp [h]
  · exact Or.inl ⟨2, Or.inr (by rw [pathAdjEigenvalue_eleven]; simp [β])⟩
  · exact Or.inr (Or.inr (by rw [pathAdjEigenvalue_eleven]; rfl))
  · exfalso; apply hdvd; rcases hu37 with h | h <;> simp [h]
  · exact Or.inl ⟨0, Or.inr (by rw [pathAdjEigenvalue_eleven]; simp [β])⟩
  · exact Or.inl ⟨1, Or.inr (by rw [pathAdjEigenvalue_eleven]; simp [β])⟩

/-- Sharp characterization of PGST in `blowUp 2 (pathGraph 11)`: PGST occurs between `(0, u)`
and `(1, u)` if and only if `u.val = 3 ∨ u.val = 7` (1-based vertices `4` and `8`). -/
theorem hasPrettyGoodStateTransfer_blowUp_two_pathGraph_eleven_iff (u : Fin 11) :
    (blowUp 2 (pathGraph 11)).HasPrettyGoodStateTransfer (0, u) (1, u) ↔
      u.val = 3 ∨ u.val = 7 := by
  constructor
  · intro hpgst
    by_contra hnot
    have hu := u.isLt
    rcases Nat.even_or_odd u.val with hev | hodd
    · have h0 : (0 : ℝ) ∈ (pathGraph 11).eigenvalueSupport u :=
        (zero_mem_eigenvalueSupport_pathGraph_iff 11 u).mpr ⟨⟨5, rfl⟩, hev⟩
      exact not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem_support (pathGraph 11) h0 hpgst
    · have hmem : u.val ∈ ({1, 5, 9} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        obtain ⟨k, hk⟩ := hodd
        omega
      exact not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_eleven_of_mem hmem hpgst
  · rintro (h3 | h7)
    · exact hasPGST_blowUp_two_pathGraph_eleven_of_dvd_four (by rw [h3])
    · exact hasPGST_blowUp_two_pathGraph_eleven_of_dvd_four (by rw [h7]; norm_num)

/-- **Conjecture 1**: Let `n = 2^t * r - 1` with `t ≥ 2` and `r` an odd prime.
If `u` (1-based `u.val + 1`) is a multiple of `2^(t - 1)`, then PGST does not occur between
`(0, u)` and `(1, u)` in `blowUp 2 (pathGraph n)`. -/
def PathBlowUpPGSTConjecture : Prop :=
  ∀ (t r : ℕ), 2 ≤ t → Nat.Prime r → Odd r →
    ∀ u : Fin (2 ^ t * r - 1), 2 ^ (t - 1) ∣ u.val + 1 →
      ¬ (blowUp 2 (pathGraph (2 ^ t * r - 1))).HasPrettyGoodStateTransfer (0, u) (1, u)

/-- Definitional expansion of `PathBlowUpPGSTConjecture`. -/
theorem pathBlowUpPGSTConjecture_def :
    PathBlowUpPGSTConjecture ↔
      ∀ (t r : ℕ), 2 ≤ t → Nat.Prime r → Odd r →
        ∀ u : Fin (2 ^ t * r - 1), 2 ^ (t - 1) ∣ u.val + 1 →
          ¬ (blowUp 2 (pathGraph (2 ^ t * r - 1))).HasPrettyGoodStateTransfer (0, u) (1, u) :=
  Iff.rfl

/-- Non-vacuity of `PathBlowUpPGSTConjecture`: the hypotheses are jointly inhabited at
`t = 2`, `r = 3`, `u = 3`. -/
theorem pathBlowUpPGSTConjecture_nonvacuous :
    ∃ (t r : ℕ) (u : Fin (2 ^ t * r - 1)),
      2 ≤ t ∧ Nat.Prime r ∧ Odd r ∧ 2 ^ (t - 1) ∣ u.val + 1 :=
  ⟨2, 3, ⟨3, by norm_num⟩, le_rfl, Nat.prime_three, ⟨1, rfl⟩, by norm_num⟩

/-- **Disproof of Conjecture 1**: `PathBlowUpPGSTConjecture` is false,
witnessed by `t = 2`, `r = 3` (`n = 11`), and `u = 3` (1-based vertex `4`). -/
theorem not_pathBlowUpPGSTConjecture : ¬ PathBlowUpPGSTConjecture := by
  intro hconj
  have hbad := hconj 2 3 le_rfl Nat.prime_three ⟨1, rfl⟩ ⟨3, by norm_num⟩ (by norm_num)
  have hok : (blowUp 2 (pathGraph (2 ^ 2 * 3 - 1))).HasPrettyGoodStateTransfer
      (0, ⟨3, by norm_num⟩) (1, ⟨3, by norm_num⟩) :=
    hasPGST_blowUp_two_pathGraph_eleven_of_dvd_four (u := ⟨3, by norm_num⟩) (by norm_num)
  exact hbad hok

end PathEleven

/-! ### 2. Remark 1 — PGST in `P_{11}` vs. Failure in `blowUp 2 P_{11}` -/

section RemarkOne

private lemma pathSinVec_eleven_nine (j : Fin 11) :
    pathSinVec 11 j 9 = (-1 : ℝ) ^ j.val * pathSinVec 11 j 1 := by
  have hv9 : ((9 : Fin 11).val : ℝ) = 9 := by norm_num
  have hv1 : ((1 : Fin 11).val : ℝ) = 1 := by norm_num
  simp only [pathSinVec_apply, hv9, hv1, Nat.cast_ofNat]
  have harg : (9 + 1 : ℝ) * ((j.val : ℝ) + 1) * Real.pi / 12 =
      Real.pi - 2 * ((j.val : ℝ) + 1) * Real.pi / 12 + (j.val : ℝ) * Real.pi := by
    ring
  rw [show ((11 : ℝ) + 1) = 12 by ring, harg, Real.sin_add_nat_mul_pi, Real.sin_pi_sub]
  rw [mul_comm, show (1 + 1 : ℝ) * ((j.val : ℝ) + 1) * Real.pi / 12 =
    2 * ((j.val : ℝ) + 1) * Real.pi / 12 by ring]
  ring

private lemma spectralProj_pathGraph_eleven_one_nine (j : Fin 11) :
    (pathGraph 11).spectralProj (pathAdjEigenvalue 11 j) 1 9 =
      (-1 : ℝ) ^ j.val * (pathGraph 11).spectralProj (pathAdjEigenvalue 11 j) 1 1 := by
  rw [spectralProj_pathGraph_apply, spectralProj_pathGraph_apply, pathSinVec_eleven_nine]
  ring

/-- **Remark 1**: `pathGraph 11` exhibits PGST between `1` and `9` (1-based `2`
and `10 = 12 - 2`), even though `blowUp 2 (pathGraph 11)` has no PGST between `(0, 1)` and
`(1, 1)`. -/
theorem hasPrettyGoodStateTransfer_pathGraph_eleven_one_nine :
    (pathGraph 11).HasPrettyGoodStateTransfer 1 9 := by
  rw [SimpleGraph.hasPrettyGoodStateTransfer_iff_exists_phase_forall]
  refine ⟨by decide, 1, by simp, fun ε hε ↦ ?_⟩
  let β : Fin 3 → ℝ :=
    ![(Real.sqrt 6 + Real.sqrt 2) / 2, Real.sqrt 3, (Real.sqrt 6 - Real.sqrt 2) / 2]
  have hli : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) β) := by
    let e : Fin 3 ≃ Fin 3 :=
      ⟨![1, 0, 2], ![1, 0, 2], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    have hcomp : Sum.elim (fun _ : Unit ↦ (1 : ℝ)) β =
        Sum.elim (fun _ : Unit ↦ (1 : ℝ))
          ![Real.sqrt 3, (Real.sqrt 6 + Real.sqrt 2) / 2, (Real.sqrt 6 - Real.sqrt 2) / 2] ∘
          Sum.map id e := by
      ext (u | i)
      · rfl
      · fin_cases i <;> rfl
    rw [hcomp]
    exact linearIndependent_one_sqrt_three_sqrt_six_pm_two.comp _
      (Sum.map_injective.mpr ⟨Function.injective_id, e.injective⟩)
  let α : Fin 3 → ℝ := ![-(β 0 / 2), (1 - β 1) / 2, -(β 2 / 2)]
  let δ : ℝ := min (1 / 4) (ε / (8 * Real.pi))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨q, p, hp⟩ := kronecker_approx_of_linearIndependent β α hli hδ
  let τ : ℝ := (2 * (q : ℝ) + 1) * Real.pi
  refine ⟨τ, ?_⟩
  have hpi_gt : 0 < Real.pi := Real.pi_pos
  have hδ_le : 4 * δ * Real.pi ≤ ε / 2 := by
    have hδ2 : δ ≤ ε / (8 * Real.pi) := min_le_right _ _
    have h1 : 4 * δ * Real.pi ≤ 4 * (ε / (8 * Real.pi)) * Real.pi := by nlinarith
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2 : 4 * (ε / (8 * Real.pi)) * Real.pi = ε / 2 := by field_simp [hpi_ne]; ring
    linarith
  have hexp_even (m : ℤ) :
      Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi) by push_cast; ring,
      show Complex.I * ((m : ℂ) * (2 * Real.pi)) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hexp_odd (m : ℤ) :
      Complex.exp (Complex.I * (((2 * (m : ℝ) + 1) * Real.pi : ℝ) : ℂ)) = -1 := by
    rw [show (((2 * (m : ℝ) + 1) * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi) + Real.pi by push_cast; ring,
      mul_add, Complex.exp_add,
      show Complex.I * ((m : ℂ) * (2 * Real.pi)) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul,
      show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have hp0 : |τ * β 0 - 2 * (p 0 : ℝ) * Real.pi| ≤ ε / 4 := by
    have h := le_of_lt (hp 0)
    have hrew : τ * β 0 - 2 * (p 0 : ℝ) * Real.pi =
        2 * ((q : ℝ) * β 0 - (p 0 : ℝ) - α 0) * Real.pi := by
      dsimp [τ, α]; ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi_gt]
    nlinarith
  have hp1 : |τ * β 1 - (2 * (p 1 : ℝ) + 1) * Real.pi| ≤ ε / 4 := by
    have h := le_of_lt (hp 1)
    have hrew : τ * β 1 - (2 * (p 1 : ℝ) + 1) * Real.pi =
        2 * ((q : ℝ) * β 1 - (p 1 : ℝ) - α 1) * Real.pi := by
      dsimp [τ, α]; ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi_gt]
    nlinarith
  have hp2 : |τ * β 2 - 2 * (p 2 : ℝ) * Real.pi| ≤ ε / 4 := by
    have h := le_of_lt (hp 2)
    have hrew : τ * β 2 - 2 * (p 2 : ℝ) * Real.pi =
        2 * ((q : ℝ) * β 2 - (p 2 : ℝ) - α 2) * Real.pi := by
      dsimp [τ, α]; ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi_gt]
    nlinarith
  have hp_rt2 : |τ * Real.sqrt 2 - 2 * ((p 0 - p 2 : ℤ) : ℝ) * Real.pi| ≤ ε / 2 := by
    have hrt2 : Real.sqrt 2 = β 0 - β 2 := by dsimp [β]; ring
    rw [hrt2, Int.cast_sub]
    calc |τ * (β 0 - β 2) - 2 * ((p 0 : ℝ) - (p 2 : ℝ)) * Real.pi|
        = |(τ * β 0 - 2 * (p 0 : ℝ) * Real.pi) - (τ * β 2 - 2 * (p 2 : ℝ) * Real.pi)| := by
          congr 1; ring
      _ ≤ |τ * β 0 - 2 * (p 0 : ℝ) * Real.pi| + |τ * β 2 - 2 * (p 2 : ℝ) * Real.pi| :=
          abs_sub _ _
      _ ≤ ε / 2 := by linarith
  have hdiag_sum : ∑ θ ∈ (pathGraph 11).eigenvalueSupport 1,
      ((pathGraph 11).spectralProj θ 1 1 : ℂ) = 1 := by
    exact_mod_cast (pathGraph 11).sum_spectralProj_eigenvalueSupport_diag 1
  have hterm : ∀ θ ∈ (pathGraph 11).eigenvalueSupport 1,
      ‖Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) *
          ((pathGraph 11).spectralProj θ 1 9 : ℂ) -
        ((pathGraph 11).spectralProj θ 1 1 : ℂ)‖ ≤
      (ε / 2) * (pathGraph 11).spectralProj θ 1 1 := by
    intro θ hθ
    obtain ⟨j, rfl, hj_dvd⟩ := (mem_eigenvalueSupport_pathGraph_iff_exists 11 1 θ).mp hθ
    have hw_nn : 0 ≤ (pathGraph 11).spectralProj (pathAdjEigenvalue 11 j) 1 1 :=
      (pathGraph 11).spectralProj_diag_nonneg _ 1
    rw [spectralProj_pathGraph_eleven_one_nine j]
    push_cast
    rw [show Complex.exp (Complex.I * (τ : ℂ) * (pathAdjEigenvalue 11 j : ℂ)) *
          ((-1 : ℂ) ^ j.val * ((pathGraph 11).spectralProj (pathAdjEigenvalue 11 j) 1 1 : ℂ)) -
          ((pathGraph 11).spectralProj (pathAdjEigenvalue 11 j) 1 1 : ℂ) =
        (Complex.exp (Complex.I * (τ : ℂ) * (pathAdjEigenvalue 11 j : ℂ)) *
          (-1 : ℂ) ^ j.val - 1) *
          ((pathGraph 11).spectralProj (pathAdjEigenvalue 11 j) 1 1 : ℂ) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
    refine mul_le_mul_of_nonneg_right ?_ hw_nn
    have hbound_even (k : Fin 11) (hk : Even k.val) (m : ℤ)
        (hm : |τ * pathAdjEigenvalue 11 k - 2 * (m : ℝ) * Real.pi| ≤ ε / 2) :
        ‖Complex.exp (Complex.I * (τ : ℂ) * (pathAdjEigenvalue 11 k : ℂ)) *
            (-1 : ℂ) ^ k.val - 1‖ ≤ ε / 2 := by
      rw [hk.neg_one_pow, mul_one, show Complex.I * (τ : ℂ) * (pathAdjEigenvalue 11 k : ℂ) =
          Complex.I * ((τ * pathAdjEigenvalue 11 k : ℝ) : ℂ) by push_cast; ring,
        ← hexp_even m]
      exact (norm_exp_I_mul_sub_exp_I_mul_le _ _).trans hm
    have hbound_odd (k : Fin 11) (hk : Odd k.val) (m : ℤ)
        (hm : |τ * pathAdjEigenvalue 11 k - (2 * (m : ℝ) + 1) * Real.pi| ≤ ε / 2) :
        ‖Complex.exp (Complex.I * (τ : ℂ) * (pathAdjEigenvalue 11 k : ℂ)) *
            (-1 : ℂ) ^ k.val - 1‖ ≤ ε / 2 := by
      rw [hk.neg_one_pow, show Complex.exp (Complex.I * (τ : ℂ) * (pathAdjEigenvalue 11 k : ℂ)) *
            (-1) - 1 =
          -(Complex.exp (Complex.I * ((τ * pathAdjEigenvalue 11 k : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (((2 * (m : ℝ) + 1) * Real.pi : ℝ) : ℂ))) by
          rw [hexp_odd m]; push_cast; ring, norm_neg]
      exact (norm_exp_I_mul_sub_exp_I_mul_le _ _).trans hm
    rcases j with ⟨j, hj⟩
    interval_cases j
    · refine hbound_even ⟨0, by omega⟩ ⟨0, rfl⟩ (p 0) ?_
      rw [show pathAdjEigenvalue 11 ⟨0, by omega⟩ = (Real.sqrt 6 + Real.sqrt 2) / 2 by
        rw [pathAdjEigenvalue_eleven]; rfl]
      exact hp0.trans (by linarith)
    · refine hbound_odd ⟨1, by omega⟩ ⟨0, rfl⟩ (p 1) ?_
      rw [show pathAdjEigenvalue 11 ⟨1, by omega⟩ = Real.sqrt 3 by
        rw [pathAdjEigenvalue_eleven]; rfl]
      exact hp1.trans (by linarith)
    · refine hbound_even ⟨2, by omega⟩ ⟨1, rfl⟩ (p 0 - p 2) ?_
      rw [show pathAdjEigenvalue 11 ⟨2, by omega⟩ = Real.sqrt 2 by
        rw [pathAdjEigenvalue_eleven]; rfl]
      exact hp_rt2
    · refine hbound_odd ⟨3, by omega⟩ ⟨1, rfl⟩ q ?_
      rw [show pathAdjEigenvalue 11 ⟨3, by omega⟩ = 1 by rw [pathAdjEigenvalue_eleven]; rfl]
      have h : τ * 1 - (2 * (q : ℝ) + 1) * Real.pi = 0 := by dsimp [τ]; ring
      rw [h, abs_zero]; positivity
    · refine hbound_even ⟨4, by omega⟩ ⟨2, rfl⟩ (p 2) ?_
      rw [show pathAdjEigenvalue 11 ⟨4, by omega⟩ = (Real.sqrt 6 - Real.sqrt 2) / 2 by
        rw [pathAdjEigenvalue_eleven]; rfl]
      exact hp2.trans (by linarith)
    · exact absurd (by norm_num : 11 + 1 ∣ (1 + 1) * (5 + 1)) hj_dvd
    · refine hbound_even ⟨6, by omega⟩ ⟨3, rfl⟩ (-p 2) ?_
      rw [show pathAdjEigenvalue 11 ⟨6, by omega⟩ = -((Real.sqrt 6 - Real.sqrt 2) / 2) by
        rw [pathAdjEigenvalue_eleven]; rfl]
      have h : τ * -((Real.sqrt 6 - Real.sqrt 2) / 2) - 2 * ((-p 2 : ℤ) : ℝ) * Real.pi =
          -(τ * β 2 - 2 * (p 2 : ℝ) * Real.pi) := by
        dsimp [β]; push_cast; ring
      rw [h, abs_neg]; linarith
    · refine hbound_odd ⟨7, by omega⟩ ⟨3, rfl⟩ (-q - 1) ?_
      rw [show pathAdjEigenvalue 11 ⟨7, by omega⟩ = -1 by rw [pathAdjEigenvalue_eleven]; rfl]
      have h : τ * (-1 : ℝ) - (2 * ((-q - 1 : ℤ) : ℝ) + 1) * Real.pi = 0 := by
        push_cast; dsimp [τ]; ring
      rw [h, abs_zero]; positivity
    · refine hbound_even ⟨8, by omega⟩ ⟨4, rfl⟩ (-(p 0 - p 2)) ?_
      rw [show pathAdjEigenvalue 11 ⟨8, by omega⟩ = -Real.sqrt 2 by
        rw [pathAdjEigenvalue_eleven]; rfl]
      have h : τ * (-Real.sqrt 2) - 2 * ((-(p 0 - p 2) : ℤ) : ℝ) * Real.pi =
          -(τ * Real.sqrt 2 - 2 * ((p 0 - p 2 : ℤ) : ℝ) * Real.pi) := by
        push_cast; ring
      rw [h, abs_neg]; exact hp_rt2
    · refine hbound_odd ⟨9, by omega⟩ ⟨4, rfl⟩ (-p 1 - 1) ?_
      rw [show pathAdjEigenvalue 11 ⟨9, by omega⟩ = -Real.sqrt 3 by
        rw [pathAdjEigenvalue_eleven]; rfl]
      have h : τ * (-Real.sqrt 3) - (2 * ((-p 1 - 1 : ℤ) : ℝ) + 1) * Real.pi =
          -(τ * β 1 - (2 * (p 1 : ℝ) + 1) * Real.pi) := by
        dsimp [β]; push_cast; ring
      rw [h, abs_neg]; linarith
    · refine hbound_even ⟨10, by omega⟩ ⟨5, rfl⟩ (-p 0) ?_
      rw [show pathAdjEigenvalue 11 ⟨10, by omega⟩ = -((Real.sqrt 6 + Real.sqrt 2) / 2) by
        rw [pathAdjEigenvalue_eleven]; rfl]
      have h : τ * -((Real.sqrt 6 + Real.sqrt 2) / 2) - 2 * ((-p 0 : ℤ) : ℝ) * Real.pi =
          -(τ * β 0 - 2 * (p 0 : ℝ) * Real.pi) := by
        dsimp [β]; push_cast; ring
      rw [h, abs_neg]; linarith
  rw [(pathGraph 11).quantumWalk_apply_eq_sum_eigenvalueSupport, ← hdiag_sum,
    ← Finset.sum_sub_distrib]
  have hle : ‖∑ θ ∈ (pathGraph 11).eigenvalueSupport 1,
      (Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) *
          ((pathGraph 11).spectralProj θ 1 9 : ℂ) -
        ((pathGraph 11).spectralProj θ 1 1 : ℂ))‖ ≤ ε / 2 :=
    calc _ ≤ ∑ θ ∈ (pathGraph 11).eigenvalueSupport 1,
          ‖Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) *
              ((pathGraph 11).spectralProj θ 1 9 : ℂ) -
            ((pathGraph 11).spectralProj θ 1 1 : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ θ ∈ (pathGraph 11).eigenvalueSupport 1,
          (ε / 2) * (pathGraph 11).spectralProj θ 1 1 := Finset.sum_le_sum hterm
      _ = (ε / 2) * ∑ θ ∈ (pathGraph 11).eigenvalueSupport 1,
          (pathGraph 11).spectralProj θ 1 1 := (Finset.mul_sum _ _ _).symm
      _ = ε / 2 := by rw [(pathGraph 11).sum_spectralProj_eigenvalueSupport_diag 1, mul_one]
  linarith

/-- **Remark 1, non-preservation**: `(0, 1)` and `(1, 1)` have no PGST in
`blowUp 2 (pathGraph 11)`, contrasting with PGST between `1` and `9` in `pathGraph 11`. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_eleven_one :
    ¬ (blowUp 2 (pathGraph 11)).HasPrettyGoodStateTransfer (0, 1) (1, 1) :=
  not_hasPrettyGoodStateTransfer_blowUp_two_pathGraph_eleven_of_mem (by simp)

end RemarkOne

/-! ### 3. Theorem 10 (`arXiv_Version_2.tex:469-475`) — Periodicity and PST in Blow-Ups of `P_n` -/

section TheoremTen

private lemma exp_eq_one_of_sum_weighted_eq_one {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (φ : ι → ℝ) (hw_pos : ∀ i ∈ S, 0 < w i) (hw_sum : ∑ i ∈ S, w i = 1)
    (heq : ∑ i ∈ S, Complex.exp (Complex.I * (φ i : ℂ)) * (w i : ℂ) = 1) :
    ∀ i ∈ S, Complex.exp (Complex.I * (φ i : ℂ)) = 1 := by
  have hre := congrArg Complex.re heq
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.one_re] at hre
  have hcos_eq : ∀ i ∈ S, (Complex.exp (Complex.I * (φ i : ℂ))).re = Real.cos (φ i) := fun i _ ↦ by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hdiff : ∑ i ∈ S, (1 - Real.cos (φ i)) * w i = 0 := by
    have hsum1 : ∑ i ∈ S, (1 : ℝ) * w i = 1 := by simpa using hw_sum
    have hsum2 : ∑ i ∈ S, Real.cos (φ i) * w i = 1 := by
      rw [← hre]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hcos_eq i hi]
    calc ∑ i ∈ S, (1 - Real.cos (φ i)) * w i
        = ∑ i ∈ S, (1 * w i - Real.cos (φ i) * w i) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ i ∈ S, 1 * w i) - ∑ i ∈ S, Real.cos (φ i) * w i := Finset.sum_sub_distrib _ _
      _ = 1 - 1 := by rw [hsum1, hsum2]
      _ = 0 := sub_self 1
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (φ i))) (le_of_lt (hw_pos i hi))).mp hdiff
  intro i hi
  have hcos : Real.cos (φ i) = 1 := by
    rcases mul_eq_zero.mp (hzero i hi) with h1 | h2
    · linarith
    · exact absurd h2 (ne_of_gt (hw_pos i hi))
  have hsin : Real.sin (φ i) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq (φ i)
    rw [hcos, one_pow] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  rw [mul_comm, Complex.exp_ofReal_mul_I, hcos, hsin]
  norm_num

private lemma quantumWalk_diag_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (τ : ℝ) :
    G.quantumWalk τ u u = 1 ↔
      ∀ θ ∈ G.eigenvalueSupport u, Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = 1 := by
  constructor
  · intro hwalk
    rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport] at hwalk
    have hexp := exp_eq_one_of_sum_weighted_eq_one (G.eigenvalueSupport u)
      (fun θ ↦ G.spectralProj θ u u) (fun θ ↦ τ * θ)
      (fun θ hθ ↦ (G.mem_eigenvalueSupport_iff_spectralProj_diag_pos u θ).mp hθ)
      (G.sum_spectralProj_eigenvalueSupport_diag u)
      (by simpa [mul_assoc, Complex.ofReal_mul] using hwalk)
    intro θ hθ
    simpa [mul_assoc, Complex.ofReal_mul] using hexp θ hθ
  · intro hall
    rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport]
    have hcongr : ∑ θ ∈ G.eigenvalueSupport u,
        Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ) =
        ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) :=
      Finset.sum_congr rfl fun θ hθ ↦ by rw [hall θ hθ, one_mul]
    rw [hcongr]
    exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u

private lemma zero_head_mem_eigenvalueSupport_pathGraph {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    pathAdjEigenvalue n ⟨0, by omega⟩ ∈ (pathGraph n).eigenvalueSupport u := by
  rw [eigenvalueSupport_pathGraph_iff]
  intro hdvd
  have hle : n + 1 ≤ (u.val + 1) * (0 + 1) := Nat.le_of_dvd (by omega) hdvd
  have hu := u.isLt
  omega

private lemma isPeriodicAt_blowUp_pathGraph_of_theta0 {n m : ℕ} [NeZero m] (_hn : 2 ≤ n)
    (u : Fin n) (j : ZMod m) {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀)
    (hrep : ∀ θ ∈ (pathGraph n).eigenvalueSupport u, ∃ c : ℤ, θ = (c : ℝ) * θ₀) :
    (blowUp m (pathGraph n)).IsPeriodicAt (j, u) (2 * Real.pi / ((m : ℝ) * θ₀)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  let τ : ℝ := 2 * Real.pi / ((m : ℝ) * θ₀)
  have hτ_pos : 0 < τ := by positivity
  have hwalk : (pathGraph n).quantumWalk ((m : ℝ) * τ) u u = 1 := by
    rw [quantumWalk_diag_eq_one_iff]
    intro θ hθ
    obtain ⟨c, rfl⟩ := hrep θ hθ
    have hreal : (m : ℝ) * τ * ((c : ℝ) * θ₀) = (c : ℝ) * (2 * Real.pi) := by
      dsimp [τ]; field_simp [hm_pos.ne', hθ₀_pos.ne']
    have harg : Complex.I * (((m : ℝ) * τ : ℝ) : ℂ) * (((c : ℝ) * θ₀ : ℝ) : ℂ) =
        (c : ℂ) * (2 * Real.pi * Complex.I) := by
      have h1 := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
      push_cast at h1 ⊢; linear_combination h1
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  by_cases hm1 : m = 1
  · subst hm1
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    let e : blowUp 1 (pathGraph n) ≃g pathGraph n :=
      ⟨⟨Prod.snd, fun v ↦ (0, v), fun p ↦ Prod.ext (Subsingleton.elim 0 p.1) rfl, fun _ ↦ rfl⟩,
        Iff.rfl⟩
    rw [← e.isPeriodicAt_iff (0, u) τ]
    rw [Nat.cast_one, one_mul] at hwalk
    exact ((pathGraph n).isPeriodicAt_def u τ).mpr ⟨hτ_pos, 1, by simp,
      ((pathGraph n).quantumWalk_mulVec_single_eq_smul_iff τ u u 1).mpr ⟨hwalk, by simp⟩⟩
  · have hm2 : 2 ≤ m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
    exact (isPeriodicAt_blowUp_iff hm2 (pathGraph n) j u τ).mpr ⟨hτ_pos, hwalk⟩

private lemma ge_two_pi_div_of_quantumWalk_eq_one {n m : ℕ} [NeZero m] (u : Fin n)
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_mem : θ₀ ∈ (pathGraph n).eigenvalueSupport u)
    {τ : ℝ} (hτ_pos : 0 < τ) (hwalk : (pathGraph n).quantumWalk ((m : ℝ) * τ) u u = 1) :
    2 * Real.pi / ((m : ℝ) * θ₀) ≤ τ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hexp := (quantumWalk_diag_eq_one_iff (pathGraph n) u ((m : ℝ) * τ)).mp hwalk θ₀ hθ₀_mem
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat] at him
  have hprod : ((m : ℝ) * τ) * θ₀ = (k : ℝ) * (2 * Real.pi) := by linarith
  have hk_pos : (0 : ℝ) < k := by
    have hpos : 0 < ((m : ℝ) * τ) * θ₀ := mul_pos (mul_pos hm_pos hτ_pos) hθ₀_pos
    rw [hprod] at hpos
    exact pos_of_mul_pos_left hpos (by positivity)
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by exact_mod_cast hk_pos : (1 : ℤ) ≤ k)
  rw [div_le_iff₀ (mul_pos hm_pos hθ₀_pos)]
  nlinarith [Real.pi_pos]

private lemma eigenvalueSupport_pathGraph_two (u : Fin 2) :
    ∀ θ ∈ (pathGraph 2).eigenvalueSupport u, ∃ c : ℤ, θ = (c : ℝ) * 1 := by
  intro θ hθ
  obtain ⟨j, rfl, _⟩ := (mem_eigenvalueSupport_pathGraph_iff_exists 2 u θ).mp hθ
  rcases j with ⟨j, hj⟩
  interval_cases j
  · refine ⟨1, ?_⟩
    simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
    rw [show Real.pi / (2 + 1 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]; ring
  · refine ⟨-1, ?_⟩
    simp only [pathAdjEigenvalue_apply, Nat.cast_one, Nat.cast_ofNat]
    rw [show (1 + 1 : ℝ) * Real.pi / (2 + 1) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring

private lemma eigenvalueSupport_pathGraph_three (u : Fin 3) :
    ∀ θ ∈ (pathGraph 3).eigenvalueSupport u, ∃ c : ℤ, θ = (c : ℝ) * Real.sqrt 2 := by
  intro θ hθ
  obtain ⟨j, rfl, _⟩ := (mem_eigenvalueSupport_pathGraph_iff_exists 3 u θ).mp hθ
  rcases j with ⟨j, hj⟩
  interval_cases j
  · refine ⟨1, ?_⟩
    simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
    rw [show Real.pi / (3 + 1 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring
  · refine ⟨0, ?_⟩
    simp only [pathAdjEigenvalue_apply, Nat.cast_one, Nat.cast_ofNat]
    rw [show (1 + 1 : ℝ) * Real.pi / (3 + 1) = Real.pi / 2 by ring, Real.cos_pi_div_two]; ring
  · refine ⟨-1, ?_⟩
    simp only [pathAdjEigenvalue_apply, Nat.cast_ofNat]
    rw [show (2 + 1 : ℝ) * Real.pi / (3 + 1) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]; ring

private lemma eigenvalueSupport_pathGraph_five_mid :
    ∀ θ ∈ (pathGraph 5).eigenvalueSupport ⟨2, by omega⟩,
      ∃ c : ℤ, θ = (c : ℝ) * Real.sqrt 3 := by
  intro θ hθ
  obtain ⟨j, rfl, hdvd⟩ := (mem_eigenvalueSupport_pathGraph_iff_exists 5 ⟨2, by omega⟩ θ).mp hθ
  rcases j with ⟨j, hj⟩
  interval_cases j
  · refine ⟨1, ?_⟩
    simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
    rw [show Real.pi / (5 + 1 : ℝ) = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring
  · exact absurd (by norm_num : 5 + 1 ∣ (2 + 1) * (1 + 1)) hdvd
  · refine ⟨0, ?_⟩
    simp only [pathAdjEigenvalue_apply, Nat.cast_ofNat]
    rw [show (2 + 1 : ℝ) * Real.pi / (5 + 1) = Real.pi / 2 by ring, Real.cos_pi_div_two]; ring
  · exact absurd (by norm_num : 5 + 1 ∣ (2 + 1) * (3 + 1)) hdvd
  · refine ⟨-1, ?_⟩
    simp only [pathAdjEigenvalue_apply, Nat.cast_ofNat]
    rw [show (4 + 1 : ℝ) * Real.pi / (5 + 1) = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]; ring

/-- **Theorem 10(1) (`arXiv_Version_2.tex:472`), characterization**: For `n ≥ 2` and
`u : Fin n`, every `(j, u)` is periodic in `blowUp m (pathGraph n)` for all `m ≥ 1` (`[NeZero m]`)
if and only if `n = 2`, `n = 3`, or `n = 5 ∧ u.val = 2`. -/
theorem isPeriodicAt_blowUp_pathGraph_forall_iff {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    (∀ (m : ℕ) [NeZero m] (j : ZMod m), ∃ τ : ℝ, (blowUp m (pathGraph n)).IsPeriodicAt (j, u) τ) ↔
      n = 2 ∨ n = 3 ∨ (n = 5 ∧ u.val = 2) := by
  constructor
  · intro hall
    have hall2 : ∀ j : ZMod 2, ∃ τ : ℝ, (blowUp 2 (pathGraph n)).IsPeriodicAt (j, u) τ :=
      hall 2
    obtain ⟨Δ, hΔ, hrep⟩ := (isPeriodicAt_blowUp_forall_iff (le_rfl : 2 ≤ 2) (pathGraph n) u).mp
      hall2
    have hθ₀_mem := zero_head_mem_eigenvalueSupport_pathGraph hn u
    obtain ⟨b₀, hb₀⟩ := hrep (pathAdjEigenvalue n ⟨0, by omega⟩) hθ₀_mem
    have hb₀_sq : (pathAdjEigenvalue n ⟨0, by omega⟩) ^ 2 = ((b₀ ^ 2 * (Δ : ℤ) : ℤ) : ℝ) := by
      rw [hb₀, mul_pow]
      have hΔ_nn : (0 : ℝ) ≤ Δ := by positivity
      rw [Real.sq_sqrt hΔ_nn]; push_cast; ring
    have hn_le_5 : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
    rcases hn_le_5 with rfl | rfl | rfl | rfl | hn6
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have hlt1 : Real.sqrt 2 < pathAdjEigenvalue 4 ⟨0, by omega⟩ := by
        simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
        have hcos : Real.cos (Real.pi / 4) < Real.cos (Real.pi / (4 + 1 : ℝ)) :=
          Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩
            (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num))
        rw [Real.cos_pi_div_four] at hcos; linarith
      have hlt2 : pathAdjEigenvalue 4 ⟨0, by omega⟩ < Real.sqrt 3 := by
        simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
        have hcos : Real.cos (Real.pi / (4 + 1 : ℝ)) < Real.cos (Real.pi / 6) :=
          Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩
            (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num))
        rw [Real.cos_pi_div_six] at hcos; linarith
      have hsq1 : (2 : ℝ) < (pathAdjEigenvalue 4 ⟨0, by omega⟩) ^ 2 := by
        have := mul_self_lt_mul_self (by positivity) hlt1
        rwa [Real.mul_self_sqrt zero_le_two, ← sq] at this
      have hsq2 : (pathAdjEigenvalue 4 ⟨0, by omega⟩) ^ 2 < 3 := by
        have := mul_self_lt_mul_self (le_of_lt (lt_trans (by positivity) hlt1)) hlt2
        rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
      rw [hb₀_sq] at hsq1 hsq2
      have hz1 : (2 : ℤ) < b₀ ^ 2 * (Δ : ℤ) := by exact_mod_cast hsq1
      have hz2 : b₀ ^ 2 * (Δ : ℤ) < 3 := by exact_mod_cast hsq2
      omega
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      by_contra hu2
      have hθ₁_mem : pathAdjEigenvalue 5 ⟨1, by omega⟩ ∈ (pathGraph 5).eigenvalueSupport u := by
        rw [eigenvalueSupport_pathGraph_iff]
        rcases u with ⟨u, hu⟩
        interval_cases u <;> simp_all
      obtain ⟨b₁, hb₁⟩ := hrep (pathAdjEigenvalue 5 ⟨1, by omega⟩) hθ₁_mem
      have hθ₀_eq : pathAdjEigenvalue 5 ⟨0, by omega⟩ = Real.sqrt 3 := by
        simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
        rw [show Real.pi / (5 + 1 : ℝ) = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring
      have hθ₁_eq : pathAdjEigenvalue 5 ⟨1, by omega⟩ = 1 := by
        simp only [pathAdjEigenvalue_apply, Nat.cast_one, Nat.cast_ofNat]
        rw [show (1 + 1 : ℝ) * Real.pi / (5 + 1) = Real.pi / 3 by ring, Real.cos_pi_div_three]
        ring
      have hΔ1 : Δ = 1 := by
        have h1_sq : (1 : ℤ) = b₁ ^ 2 * (Δ : ℤ) := by
          have hsq1 : (pathAdjEigenvalue 5 ⟨1, by omega⟩) ^ 2 = ((b₁ ^ 2 * (Δ : ℤ) : ℤ) : ℝ) := by
            rw [hb₁, mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
          rw [hθ₁_eq, one_pow] at hsq1
          exact_mod_cast hsq1
        have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | ⟨h, _⟩ <;> omega
        have hb1_sq : 1 ≤ b₁ ^ 2 := by nlinarith
        nlinarith
      rw [hθ₀_eq, hΔ1, Nat.cast_one, Real.sqrt_one, mul_one] at hb₀
      exact (irrational_sqrt_natCast_iff.mpr not_isSquare_three) ⟨(b₀ : ℚ), by simp [hb₀]⟩
    · exfalso
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpi6 : Real.pi / ((n : ℝ) + 1) < Real.pi / 6 :=
        div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 6 < n + 1))
      have hpi0 : (0 : ℝ) < Real.pi / ((n : ℝ) + 1) := by positivity
      have hlt1 : Real.sqrt 3 < pathAdjEigenvalue n ⟨0, by omega⟩ := by
        simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul]
        have hcos : Real.cos (Real.pi / 6) < Real.cos (Real.pi / ((n : ℝ) + 1)) :=
          Real.strictAntiOn_cos ⟨hpi0.le, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hpi6
        rw [Real.cos_pi_div_six] at hcos; linarith
      have hlt2 : pathAdjEigenvalue n ⟨0, by omega⟩ < 2 := by
        simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul]
        have hcos : Real.cos (Real.pi / ((n : ℝ) + 1)) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨hpi0.le, by linarith [Real.pi_pos]⟩ hpi0
        rw [Real.cos_zero] at hcos; linarith
      have hsq1 : (3 : ℝ) < (pathAdjEigenvalue n ⟨0, by omega⟩) ^ 2 := by
        have := mul_self_lt_mul_self (by positivity) hlt1
        rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
      have hsq2 : (pathAdjEigenvalue n ⟨0, by omega⟩) ^ 2 < 4 := by
        have := mul_self_lt_mul_self (le_of_lt (lt_trans (by positivity) hlt1)) hlt2
        linarith
      rw [hb₀_sq] at hsq1 hsq2
      have hz1 : (3 : ℤ) < b₀ ^ 2 * (Δ : ℤ) := by exact_mod_cast hsq1
      have hz2 : b₀ ^ 2 * (Δ : ℤ) < 4 := by exact_mod_cast hsq2
      omega
  · rintro (rfl | rfl | ⟨rfl, hu2⟩) m _ j
    · refine ⟨2 * Real.pi / ((m : ℝ) * 1),
        isPeriodicAt_blowUp_pathGraph_of_theta0 hn u j one_pos (eigenvalueSupport_pathGraph_two u)⟩
    · refine ⟨2 * Real.pi / ((m : ℝ) * Real.sqrt 2),
        isPeriodicAt_blowUp_pathGraph_of_theta0 hn u j (by positivity)
          (eigenvalueSupport_pathGraph_three u)⟩
    · have hu_eq : u = ⟨2, by omega⟩ := Fin.ext hu2
      rw [hu_eq]
      exact ⟨2 * Real.pi / ((m : ℝ) * Real.sqrt 3),
        isPeriodicAt_blowUp_pathGraph_of_theta0 hn ⟨2, by omega⟩ j (by positivity)
          eigenvalueSupport_pathGraph_five_mid⟩

/-- **Theorem 10(1) (`P_2` explicit period)**: Every `(j, u)` in `blowUp m (pathGraph 2)` is
periodic at `2 * π / m`. -/
theorem isPeriodicAt_blowUp_pathGraph_two {m : ℕ} [NeZero m] (u : Fin 2) (j : ZMod m) :
    (blowUp m (pathGraph 2)).IsPeriodicAt (j, u) (2 * Real.pi / (m : ℝ)) := by
  simpa using isPeriodicAt_blowUp_pathGraph_of_theta0 (le_rfl : 2 ≤ 2) u j one_pos
    (eigenvalueSupport_pathGraph_two u)

/-- **Theorem 10(1) (`P_2` minimum period for `2 ≤ m`)**: The least period of `(j, u)` in
`blowUp m (pathGraph 2)` is `2 * π / m`. -/
theorem isLeast_period_blowUp_pathGraph_two {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (u : Fin 2) (j : ZMod m) :
    IsLeast {τ : ℝ | (blowUp m (pathGraph 2)).IsPeriodicAt (j, u) τ}
      (2 * Real.pi / (m : ℝ)) := by
  refine ⟨isPeriodicAt_blowUp_pathGraph_two u j, fun τ hτ ↦ ?_⟩
  obtain ⟨hτ_pos, hwalk⟩ := (isPeriodicAt_blowUp_iff hm (pathGraph 2) j u τ).mp hτ
  have h1_mem : (1 : ℝ) ∈ (pathGraph 2).eigenvalueSupport u := by
    have h0 := zero_head_mem_eigenvalueSupport_pathGraph (le_rfl : 2 ≤ 2) u
    have h1_eq : pathAdjEigenvalue 2 ⟨0, by omega⟩ = 1 := by
      simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
      rw [show Real.pi / (2 + 1 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]; ring
    rwa [h1_eq] at h0
  simpa using ge_two_pi_div_of_quantumWalk_eq_one u one_pos h1_mem hτ_pos hwalk

/-- **Theorem 10(1) (`P_3` explicit period)**: Every `(j, u)` in `blowUp m (pathGraph 3)` is
periodic at `2 * π / (√2 * m)`. -/
theorem isPeriodicAt_blowUp_pathGraph_three {m : ℕ} [NeZero m] (u : Fin 3) (j : ZMod m) :
    (blowUp m (pathGraph 3)).IsPeriodicAt (j, u) (2 * Real.pi / (Real.sqrt 2 * (m : ℝ))) := by
  simpa [mul_comm] using isPeriodicAt_blowUp_pathGraph_of_theta0 (by omega : 2 ≤ 3) u j
    (by positivity) (eigenvalueSupport_pathGraph_three u)

/-- **Theorem 10(1) (`P_3` minimum period for `2 ≤ m`)**: The least period of `(j, u)` in
`blowUp m (pathGraph 3)` is `2 * π / (√2 * m)`. -/
theorem isLeast_period_blowUp_pathGraph_three {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (u : Fin 3) (j : ZMod m) :
    IsLeast {τ : ℝ | (blowUp m (pathGraph 3)).IsPeriodicAt (j, u) τ}
      (2 * Real.pi / (Real.sqrt 2 * (m : ℝ))) := by
  refine ⟨isPeriodicAt_blowUp_pathGraph_three u j, fun τ hτ ↦ ?_⟩
  obtain ⟨hτ_pos, hwalk⟩ := (isPeriodicAt_blowUp_iff hm (pathGraph 3) j u τ).mp hτ
  have hmem : Real.sqrt 2 ∈ (pathGraph 3).eigenvalueSupport u := by
    have h0 := zero_head_mem_eigenvalueSupport_pathGraph (by omega : 2 ≤ 3) u
    have h_eq : pathAdjEigenvalue 3 ⟨0, by omega⟩ = Real.sqrt 2 := by
      simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
      rw [show Real.pi / (3 + 1 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring
    rwa [h_eq] at h0
  simpa [mul_comm] using ge_two_pi_div_of_quantumWalk_eq_one u (by positivity) hmem hτ_pos hwalk

/-- **Theorem 10(1) (`P_5` middle vertex explicit period)**: Every `(j, 2)` in
`blowUp m (pathGraph 5)` is periodic at `2 * π / (√3 * m)`. -/
theorem isPeriodicAt_blowUp_pathGraph_five_mid {m : ℕ} [NeZero m] (j : ZMod m) :
    (blowUp m (pathGraph 5)).IsPeriodicAt (j, ⟨2, by omega⟩)
      (2 * Real.pi / (Real.sqrt 3 * (m : ℝ))) := by
  simpa [mul_comm] using isPeriodicAt_blowUp_pathGraph_of_theta0 (by omega : 2 ≤ 5)
    ⟨2, by omega⟩ j (by positivity) eigenvalueSupport_pathGraph_five_mid

/-- **Theorem 10(1) (`P_5` middle vertex minimum period for all `m ≥ 1`)**: The least period of
`(j, 2)` in `blowUp m (pathGraph 5)` is `2 * π / (√3 * m)`. -/
theorem isLeast_period_blowUp_pathGraph_five_mid {m : ℕ} [NeZero m] (j : ZMod m) :
    IsLeast {τ : ℝ | (blowUp m (pathGraph 5)).IsPeriodicAt (j, ⟨2, by omega⟩) τ}
      (2 * Real.pi / (Real.sqrt 3 * (m : ℝ))) := by
  refine ⟨isPeriodicAt_blowUp_pathGraph_five_mid j, fun τ hτ ↦ ?_⟩
  have hrt3_mem : Real.sqrt 3 ∈ (pathGraph 5).eigenvalueSupport ⟨2, by omega⟩ := by
    have h0 := zero_head_mem_eigenvalueSupport_pathGraph (by omega : 2 ≤ 5) ⟨2, by omega⟩
    have h_eq : pathAdjEigenvalue 5 ⟨0, by omega⟩ = Real.sqrt 3 := by
      simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
      rw [show Real.pi / (5 + 1 : ℝ) = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring
    rwa [h_eq] at h0
  by_cases hm1 : m = 1
  · subst hm1
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    let e : blowUp 1 (pathGraph 5) ≃g pathGraph 5 :=
      ⟨⟨Prod.snd, fun v ↦ (0, v), fun p ↦ Prod.ext (Subsingleton.elim 0 p.1) rfl, fun _ ↦ rfl⟩,
        Iff.rfl⟩
    have hper : (pathGraph 5).IsPeriodicAt ⟨2, by omega⟩ τ :=
      (e.isPeriodicAt_iff (0, ⟨2, by omega⟩) τ).mpr hτ
    obtain ⟨hτ_pos, γ, _, hmul⟩ := ((pathGraph 5).isPeriodicAt_def _ τ).mp hper
    have hdiag := ((pathGraph 5).quantumWalk_mulVec_single_eq_smul_iff τ _ _ γ).mp hmul |>.1
    have h0_mem : (0 : ℝ) ∈ (pathGraph 5).eigenvalueSupport ⟨2, by omega⟩ :=
      (zero_mem_eigenvalueSupport_pathGraph_iff 5 ⟨2, by omega⟩).mpr ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩
    have hexp_diff := hper.exp_sub_eq_one hrt3_mem h0_mem
    rw [sub_zero] at hexp_diff
    have hwalk : (pathGraph 5).quantumWalk ((1 : ℕ) * τ) ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := by
      rw [Nat.cast_one, one_mul, quantumWalk_diag_eq_one_iff]
      intro θ hθ
      obtain ⟨c, rfl⟩ := eigenvalueSupport_pathGraph_five_mid θ hθ
      have hpow : Complex.exp (Complex.I * (τ : ℂ) * (((c : ℝ) * Real.sqrt 3 : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * (τ : ℂ) * (Real.sqrt 3 : ℂ))) ^ c := by
        rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
      rw [hpow, hexp_diff, one_zpow]
    simpa [mul_comm] using
      ge_two_pi_div_of_quantumWalk_eq_one ⟨2, by omega⟩ (by positivity) hrt3_mem hτ_pos hwalk
  · have hm2 : 2 ≤ m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
    obtain ⟨hτ_pos, hwalk⟩ := (isPeriodicAt_blowUp_iff hm2 (pathGraph 5) j ⟨2, by omega⟩ τ).mp hτ
    simpa [mul_comm] using
      ge_two_pi_div_of_quantumWalk_eq_one ⟨2, by omega⟩ (by positivity) hrt3_mem hτ_pos hwalk

private lemma hasPSTAt_blowUp_two_pathGraph_two (u : Fin 2) :
    (blowUp 2 (pathGraph 2)).HasPerfectStateTransferAt (0, u) (1, u) (Real.pi / 2) := by
  have h01 : ((0 : ZMod 2), u) ≠ (1, u) := fun h ↦ by cases h
  refine ((blowUp 2 (pathGraph 2)).hasPerfectStateTransferAt_def (0, u) (1, u)
    (Real.pi / 2)).mpr ⟨h01, by positivity, -1, by simp, ?_⟩
  refine ((blowUp 2 (pathGraph 2)).quantumWalk_mulVec_single_eq_smul_iff
    (Real.pi / 2) (0, u) (1, u) (-1)).mpr ⟨?_, by simp⟩
  rw [quantumWalk_blowUp_apply_of_ne (le_rfl : 2 ≤ 2) (pathGraph 2) (Real.pi / 2)
    (by decide : (0 : ZMod 2) ≠ 1) u]
  have hcongr : ∑ θ ∈ (pathGraph 2).eigenvalueSupport u,
      (Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (θ : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) - 1) *
        ((pathGraph 2).spectralProj θ u u : ℂ) =
      ∑ θ ∈ (pathGraph 2).eigenvalueSupport u,
        (-2 : ℂ) * ((pathGraph 2).spectralProj θ u u : ℂ) := by
    refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    obtain ⟨c, rfl⟩ := eigenvalueSupport_pathGraph_two u θ hθ
    have hc_odd : Odd c := by
      by_contra hev
      rw [Int.not_odd_iff_even] at hev
      obtain ⟨k, hk⟩ := hev
      have hnz : (c : ℝ) * 1 ≠ 0 := by
        intro h0
        have h0_mem : (0 : ℝ) ∈ (pathGraph 2).eigenvalueSupport u := h0 ▸ hθ
        have hodd2 := ((zero_mem_eigenvalueSupport_pathGraph_iff 2 u).mp h0_mem).1
        exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd2
      obtain ⟨j, hj, _⟩ := (mem_eigenvalueSupport_pathGraph_iff_exists 2 u ((c : ℝ) * 1)).mp hθ
      have hc_val : c = 1 ∨ c = -1 := by
        rcases j with ⟨j, hj_lt⟩
        interval_cases j
        · left
          have h1 : pathAdjEigenvalue 2 ⟨0, by omega⟩ = 1 := by
            simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
            rw [show Real.pi / (2 + 1 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]; ring
          rw [h1] at hj
          exact_mod_cast (by linarith : (c : ℝ) = (1 : ℝ))
        · right
          have hm1 : pathAdjEigenvalue 2 ⟨1, by omega⟩ = -1 := by
            simp only [pathAdjEigenvalue_apply, Nat.cast_one, Nat.cast_ofNat]
            rw [show (1 + 1 : ℝ) * Real.pi / (2 + 1) = Real.pi - Real.pi / 3 by ring,
              Real.cos_pi_sub, Real.cos_pi_div_three]; ring
          rw [hm1] at hj
          exact_mod_cast (by linarith : (c : ℝ) = (-1 : ℝ))
      rcases hc_val with rfl | rfl <;> omega
    obtain ⟨k, rfl⟩ := hc_odd
    set θ' : ℝ := ((2 * k + 1 : ℤ) : ℝ) * 1
    have hexp : Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (θ' : ℂ) *
        ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      rw [show Complex.I * ((2 : ℕ) : ℂ) * (θ' : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by
          dsimp [θ']; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
    change (Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (θ' : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) - 1) *
        ((pathGraph 2).spectralProj θ' u u : ℂ) =
      (-2 : ℂ) * ((pathGraph 2).spectralProj θ' u u : ℂ)
    rw [hexp]; ring
  have hsum : ∑ θ ∈ (pathGraph 2).eigenvalueSupport u,
      ((pathGraph 2).spectralProj θ u u : ℂ) = 1 := by
    exact_mod_cast (pathGraph 2).sum_spectralProj_eigenvalueSupport_diag u
  rw [hcongr, ← Finset.mul_sum, hsum, mul_one]; norm_num

private lemma hasPSTAt_blowUp_two_pathGraph_three :
    (blowUp 2 (pathGraph 3)).HasPerfectStateTransferAt (0, ⟨1, by omega⟩) (1, ⟨1, by omega⟩)
      (Real.pi / (2 * Real.sqrt 2)) := by
  have h01 : ((0 : ZMod 2), (⟨1, by omega⟩ : Fin 3)) ≠ (1, ⟨1, by omega⟩) := fun h ↦ by cases h
  refine ((blowUp 2 (pathGraph 3)).hasPerfectStateTransferAt_def (0, ⟨1, by omega⟩)
    (1, ⟨1, by omega⟩) (Real.pi / (2 * Real.sqrt 2))).mpr ⟨h01, by positivity, -1, by simp, ?_⟩
  refine ((blowUp 2 (pathGraph 3)).quantumWalk_mulVec_single_eq_smul_iff
    (Real.pi / (2 * Real.sqrt 2)) (0, ⟨1, by omega⟩) (1, ⟨1, by omega⟩) (-1)).mpr
    ⟨?_, by simp⟩
  rw [quantumWalk_blowUp_apply_of_ne (le_rfl : 2 ≤ 2) (pathGraph 3)
    (Real.pi / (2 * Real.sqrt 2)) (by decide : (0 : ZMod 2) ≠ 1) ⟨1, by omega⟩]
  have hcongr : ∑ θ ∈ (pathGraph 3).eigenvalueSupport ⟨1, by omega⟩,
      (Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (θ : ℂ) *
          ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) - 1) *
        ((pathGraph 3).spectralProj θ ⟨1, by omega⟩ ⟨1, by omega⟩ : ℂ) =
      ∑ θ ∈ (pathGraph 3).eigenvalueSupport ⟨1, by omega⟩,
        (-2 : ℂ) * ((pathGraph 3).spectralProj θ ⟨1, by omega⟩ ⟨1, by omega⟩ : ℂ) := by
    refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    obtain ⟨j, rfl, hdvd⟩ := (mem_eigenvalueSupport_pathGraph_iff_exists 3 ⟨1, by omega⟩ θ).mp hθ
    have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 2).ne'
    rcases j with ⟨j, hj_lt⟩
    interval_cases j
    · have hj0 : pathAdjEigenvalue 3 ⟨0, by omega⟩ = Real.sqrt 2 := by
        simp only [pathAdjEigenvalue_apply, Nat.cast_zero, zero_add, one_mul, Nat.cast_ofNat]
        rw [show Real.pi / (3 + 1 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring
      rw [hj0]
      have hexp : Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (Real.sqrt 2 : ℂ) *
          ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) = -1 := by
        rw [show Complex.I * ((2 : ℕ) : ℂ) * (Real.sqrt 2 : ℂ) *
            ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) = Real.pi * Complex.I by
            push_cast; field_simp [hsqrt2], Complex.exp_pi_mul_I]
      rw [hexp]; ring
    · exact absurd (by norm_num : 3 + 1 ∣ (1 + 1) * (1 + 1)) hdvd
    · have hj2 : pathAdjEigenvalue 3 ⟨2, by omega⟩ = -Real.sqrt 2 := by
        simp only [pathAdjEigenvalue_apply, Nat.cast_ofNat]
        rw [show (2 + 1 : ℝ) * Real.pi / (3 + 1) = Real.pi - Real.pi / 4 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_four]; ring
      rw [hj2]
      have hexp : Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * ((-Real.sqrt 2 : ℝ) : ℂ) *
          ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) = -1 := by
        rw [show Complex.I * ((2 : ℕ) : ℂ) * ((-Real.sqrt 2 : ℝ) : ℂ) *
            ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) = -(Real.pi * Complex.I) by
            push_cast; field_simp [hsqrt2], Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [hexp]; ring
  have hsum : ∑ θ ∈ (pathGraph 3).eigenvalueSupport ⟨1, by omega⟩,
      ((pathGraph 3).spectralProj θ ⟨1, by omega⟩ ⟨1, by omega⟩ : ℂ) = 1 := by
    exact_mod_cast (pathGraph 3).sum_spectralProj_eigenvalueSupport_diag ⟨1, by omega⟩
  rw [hcongr, ← Finset.mul_sum, hsum, mul_one]; norm_num

/-- **Theorem 10(2) (`arXiv_Version_2.tex:474`), PST characterization**: For `n ≥ 2` and
`u : Fin n`, `blowUp 2 (pathGraph n)` exhibits PST between `(0, u)` and `(1, u)` if and only if
`n = 2` or `(n = 3 ∧ u.val = 1)`. -/
theorem hasPerfectStateTransfer_blowUp_two_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    (blowUp 2 (pathGraph n)).HasPerfectStateTransfer (0, u) (1, u) ↔
      n = 2 ∨ (n = 3 ∧ u.val = 1) := by
  constructor
  · intro hpst
    obtain ⟨τ, hτ⟩ := ((blowUp 2 (pathGraph n)).hasPerfectStateTransfer_def (0, u) (1, u)).mp hpst
    have hper : (blowUp 2 (pathGraph n)).IsPeriodicAt (0, u) (2 * τ) := hτ.isPeriodicAt_two_mul
    have hall : ∀ (m : ℕ) [NeZero m] (j : ZMod m),
        ∃ τ' : ℝ, (blowUp m (pathGraph n)).IsPeriodicAt (j, u) τ' :=
      fun m _ j ↦ isPeriodicAt_blowUp_of_exists_two_le (le_rfl : 2 ≤ 2) (pathGraph n)
        ⟨0, 2 * τ, hper⟩ j
    have hsc := (areStronglyCospectral_blowUp_two_iff (pathGraph n) u).mp
      hpst.hasPrettyGoodStateTransfer.areStronglyCospectral
    rcases (isPeriodicAt_blowUp_pathGraph_forall_iff hn u).mp hall with rfl | rfl | ⟨rfl, hu2⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hu1
      have hev : Even u.val := by
        rcases u with ⟨u, hu⟩
        interval_cases u <;> simp_all
      exact hsc ((zero_mem_eigenvalueSupport_pathGraph_iff 3 u).mpr ⟨⟨1, rfl⟩, hev⟩)
    · exfalso
      exact hsc ((zero_mem_eigenvalueSupport_pathGraph_iff 5 u).mpr
        ⟨⟨2, rfl⟩, by rw [hu2]; exact ⟨1, rfl⟩⟩)
  · rintro (rfl | ⟨rfl, hu1⟩)
    · exact ((blowUp 2 (pathGraph 2)).hasPerfectStateTransfer_def (0, u) (1, u)).mpr
        ⟨Real.pi / 2, hasPSTAt_blowUp_two_pathGraph_two u⟩
    · have hu_eq : u = ⟨1, by omega⟩ := Fin.ext hu1
      rw [hu_eq]
      exact ((blowUp 2 (pathGraph 3)).hasPerfectStateTransfer_def
        (0, ⟨1, by omega⟩) (1, ⟨1, by omega⟩)).mpr
        ⟨Real.pi / (2 * Real.sqrt 2), hasPSTAt_blowUp_two_pathGraph_three⟩

/-- **Theorem 10(2) (`P_2` minimum PST time)**: The least PST time between `(0, u)` and `(1, u)`
in `blowUp 2 (pathGraph 2)` is `π / 2`. -/
theorem isLeast_pstTime_blowUp_two_pathGraph_two (u : Fin 2) :
    IsLeast {τ : ℝ | (blowUp 2 (pathGraph 2)).HasPerfectStateTransferAt (0, u) (1, u) τ}
      (Real.pi / 2) := by
  refine ⟨hasPSTAt_blowUp_two_pathGraph_two u, fun τ hτ ↦ ?_⟩
  have hle := (isLeast_period_blowUp_pathGraph_two (le_rfl : 2 ≤ 2) u 0).2
    hτ.isPeriodicAt_two_mul
  linarith

/-- **Theorem 10(2) (`P_3` minimum PST time)**: The least PST time between `(0, 1)` and `(1, 1)`
in `blowUp 2 (pathGraph 3)` is `π / (2 * √2)`. -/
theorem isLeast_pstTime_blowUp_two_pathGraph_three :
    IsLeast {τ : ℝ |
        (blowUp 2 (pathGraph 3)).HasPerfectStateTransferAt
          (0, ⟨1, by omega⟩) (1, ⟨1, by omega⟩) τ}
      (Real.pi / (2 * Real.sqrt 2)) := by
  refine ⟨hasPSTAt_blowUp_two_pathGraph_three, fun τ hτ ↦ ?_⟩
  have hle := (isLeast_period_blowUp_pathGraph_three (le_rfl : 2 ≤ 2) ⟨1, by omega⟩ 0).2
    hτ.isPeriodicAt_two_mul
  have heq : 2 * Real.pi / (Real.sqrt 2 * ((2 : ℕ) : ℝ)) = 2 * (Real.pi / (2 * Real.sqrt 2)) := by
    push_cast; ring
  rw [heq] at hle
  linarith

end TheoremTen

end Papers.arxiv_2308_13887

