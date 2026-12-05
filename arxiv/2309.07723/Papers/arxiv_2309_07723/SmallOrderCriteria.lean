module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaïmi, "On Salem numbers which are
   exceptional units", arXiv:2309.07723, https://arxiv.org/abs/2309.07723. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.SalemTrace
public import Papers.arxiv_2309_07723.CyclotomicTrace

import PaperLib.Algebra.Polynomial.JoukowskyLift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficient and Trace-Polynomial Criteria for Small Powers

This module formalizes the minimal-polynomial coefficient criteria and trace-polynomial
evaluation criteria for a Salem number $\alpha$ whose small power $\alpha^n - 1$ ($n \le 6$,
$n \ne 5$) is an algebraic unit, together with their Euclidean division consequences for
`Real.salemTracePoly α`, from Toufik Zaïmi's preprint *On Salem numbers which are exceptional
units* (`main.tex`, lines 174–177, 253–407, and 463–535).

## Main declarations

* **Trace-polynomial criteria (Proposition 2, Equations (11)–(14))**:
  `Real.IsSalem.isAlgebraicUnit_sub_one_iff_trace`,
  `Real.IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace`,
  `Real.IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_trace`, and
  `Real.IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_trace`.
* **Trace-polynomial criterion for $n = 6$ (Proposition 3, Equation (15))**:
  `Real.IsSalem.isAlgebraicUnit_pow_six_sub_one_iff_trace`.
* **Euclidean division and degree consequences**:
  `Real.IsSalem.five_le_half_deg_of_pow_six_sub_one_unit`,
  `Real.IsSalem.exists_factor_salemTracePoly_of_pow_six_sub_one_unit`,
  `Real.IsSalem.exists_factor_salemTracePoly_of_pow_one_or_three`,
  `Real.IsSalem.exists_factor_salemTracePoly_of_pow_two_or_four`, and
  `Real.IsSalem.odd_half_deg_of_even_pow_sub_one_unit`.
* **Minimal-polynomial coefficient criteria (Equations (2)–(3) and Proposition 1 (i)–(iii),
  Equations (4)–(9))**:
  `Real.IsSalem.isAlgebraicUnit_sub_one_iff_eval_one`,
  `Real.IsSalem.isAlgebraicUnit_sub_one_iff_coeff`,
  `Real.IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_coeff`,
  `Real.IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_coeff`, and
  `Real.IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_coeff`.

## Source correspondence

* `main.tex`:
  * Lines 174–177: `Real.IsSalem.odd_half_deg_of_even_pow_sub_one_unit`.
  * Lines 268–275 (Equations (2)–(3)): `Real.IsSalem.isAlgebraicUnit_sub_one_iff_eval_one`,
    `Real.IsSalem.isAlgebraicUnit_sub_one_iff_coeff`.
  * Lines 281–328 (Proposition 1 (i)–(iii), Equations (4)–(9)):
    `Real.IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_coeff`,
    `Real.IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_coeff`,
    `Real.IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_coeff`.
  * Lines 468–487 (Proposition 2, Equations (11)–(14)):
    `Real.IsSalem.isAlgebraicUnit_sub_one_iff_trace`,
    `Real.IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace`,
    `Real.IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_trace`,
    `Real.IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_trace`.
  * Lines 505–510 (Proposition 3, Equation (15)):
    `Real.IsSalem.isAlgebraicUnit_pow_six_sub_one_iff_trace`.
  * Lines 522–535: `Real.IsSalem.five_le_half_deg_of_pow_six_sub_one_unit`,
    `Real.IsSalem.exists_factor_salemTracePoly_of_pow_six_sub_one_unit`,
    `Real.IsSalem.exists_factor_salemTracePoly_of_pow_one_or_three`,
    `Real.IsSalem.exists_factor_salemTracePoly_of_pow_two_or_four`.
-/

@[expose] public section

namespace Papers.arxiv_2309_07723

open _root_.Polynomial _root_.Real IntermediateField

namespace Real

section NormAndTraceHelpers

private lemma isAlgebraicUnit_mul_iff {x y : ℝ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    IsAlgebraicUnit (x * y) ↔ IsAlgebraicUnit x ∧ IsAlgebraicUnit y := by
  refine ⟨fun ⟨hxy, hu⟩ ↦ ?_, fun ⟨hxU, hyU⟩ ↦ hxU.mul hyU⟩
  have heq : (⟨x * y, hxy⟩ : integralClosure ℤ ℝ) = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext rfl
  rw [heq, IsUnit.mul_iff] at hu
  exact ⟨⟨hx, hu.1⟩, ⟨hy, hu.2⟩⟩

private lemma isAlgebraicUnit_sq_sub_one_iff {α : ℝ} (hα : α.IsSalem) :
    IsAlgebraicUnit (α ^ 2 - 1) ↔ IsAlgebraicUnit (α - 1) ∧ IsAlgebraicUnit (α + 1) := by
  rw [show α ^ 2 - 1 = (α - 1) * (α + 1) by ring]
  exact isAlgebraicUnit_mul_iff (hα.isIntegral.sub isIntegral_one)
    (hα.isIntegral.add isIntegral_one)

private lemma isAlgebraicUnit_pow_four_sub_one_iff {α : ℝ} (hα : α.IsSalem) :
    IsAlgebraicUnit (α ^ 4 - 1) ↔
      IsAlgebraicUnit (α ^ 2 - 1) ∧ IsAlgebraicUnit (α ^ 2 + 1) := by
  rw [show α ^ 4 - 1 = (α ^ 2 - 1) * (α ^ 2 + 1) by ring]
  exact isAlgebraicUnit_mul_iff ((hα.isIntegral.pow 2).sub isIntegral_one)
    ((hα.isIntegral.pow 2).add isIntegral_one)

private lemma isAlgebraicUnit_sub_one_iff_eval_one_aux {α : ℝ} (hα : α.IsSalem) :
    IsAlgebraicUnit (α - 1) ↔ (minpoly ℤ α).eval 1 = -1 := by
  have h1 := hα.isAlgebraicUnit_pow_sub_one_iff_norm (by decide : 1 ≤ 1)
  simp only [pow_one] at h1
  rw [h1, hα.isIntegral.norm_rat_adjoin_sub_one_eq_eval_one hα.even_natDegree_minpoly_int]
  exact_mod_cast Iff.rfl

private lemma isAlgebraicUnit_add_one_iff_eval_neg_one_aux {α : ℝ} (hα : α.IsSalem) :
    IsAlgebraicUnit (α + 1) ↔ (minpoly ℤ α).eval (-1) = 1 := by
  have h1 := hα.isAlgebraicUnit_pow_add_one_iff_norm (by decide : 1 ≤ 1)
  simp only [pow_one] at h1
  rw [h1, hα.isIntegral.norm_rat_adjoin_add_one_eq_eval_neg_one hα.even_natDegree_minpoly_int]
  exact_mod_cast Iff.rfl

private lemma eval_map_intCast_apply (P : ℤ[X]) (n : ℤ) :
    (P.map (Int.castRingHom ℂ)).eval (n : ℂ) = ((P.eval n : ℤ) : ℂ) := by
  simp [eval_map]

private lemma eval_minpoly_complex_eq_mul_eval_trace {α : ℝ} (hα : α.IsSalem) {ζ : ℂ}
    (hζ : ζ ≠ 0) :
    ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval ζ =
      ζ ^ ((minpoly ℤ α).natDegree / 2) *
        ((salemTracePoly α).map (Int.castRingHom ℂ)).eval (ζ + ζ⁻¹) := by
  have hdeg : ((salemTracePoly α).map (Int.castRingHom ℂ)).natDegree ≤
      (minpoly ℤ α).natDegree / 2 :=
    natDegree_map_le.trans hα.natDegree_salemTracePoly.le
  have hL := Polynomial.eval_reciprocalLift hdeg hζ
  rwa [← Polynomial.reciprocalLift_map, hα.reciprocalLift_salemTracePoly] at hL

private lemma eval_minpoly_one_eq_eval_trace_two {α : ℝ} (hα : α.IsSalem) :
    (minpoly ℤ α).eval 1 = (salemTracePoly α).eval 2 := by
  apply Int.cast_injective (α := ℂ)
  have h := eval_minpoly_complex_eq_mul_eval_trace hα (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [show (1 : ℂ) + (1 : ℂ)⁻¹ = ((2 : ℤ) : ℂ) by norm_num, eval_map_intCast_apply,
    one_pow, one_mul] at h
  conv_lhs at h => rw [show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, eval_map_intCast_apply]
  exact h

private lemma eval_minpoly_neg_one_eq_eval_trace_neg_two {α : ℝ} (hα : α.IsSalem) :
    (minpoly ℤ α).eval (-1) =
      (-1 : ℤ) ^ ((minpoly ℤ α).natDegree / 2) * (salemTracePoly α).eval (-2) := by
  apply Int.cast_injective (α := ℂ)
  have h := eval_minpoly_complex_eq_mul_eval_trace hα (by norm_num : (-1 : ℂ) ≠ 0)
  rw [show (-1 : ℂ) + (-1 : ℂ)⁻¹ = ((-2 : ℤ) : ℂ) by norm_num, eval_map_intCast_apply] at h
  conv_lhs at h => rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, eval_map_intCast_apply]
  push_cast; exact h

private noncomputable def omega3 : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
private noncomputable def zeta6 : ℂ := (1 + Complex.I * Real.sqrt 3) / 2

private lemma sqrt_three_sq_complex : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma zeta6_sq_eq_omega3 : zeta6 ^ 2 = omega3 := by
  dsimp [zeta6, omega3]; ring_nf; rw [Complex.I_sq, sqrt_three_sq_complex]; ring

private lemma zeta6_cube_eq_neg_one : zeta6 ^ 3 = -1 := by
  calc zeta6 ^ 3 = zeta6 * zeta6 ^ 2 := by ring
    _ = zeta6 * omega3 := by rw [zeta6_sq_eq_omega3]
    _ = -1 := by dsimp [zeta6, omega3]; ring_nf; rw [Complex.I_sq, sqrt_three_sq_complex]; norm_num

private lemma omega3_cube_eq_one : omega3 ^ 3 = 1 := by
  rw [← zeta6_sq_eq_omega3, ← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul,
    zeta6_cube_eq_neg_one]; norm_num

private lemma omega3_sq_add_omega3_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  dsimp [omega3]; ring_nf; rw [Complex.I_sq, sqrt_three_sq_complex]; norm_num

private lemma zeta6_sixth_eq_one : zeta6 ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, zeta6_cube_eq_neg_one]; norm_num

private lemma omega3_ne_zero : omega3 ≠ 0 := fun h0 ↦ by
  have h1 := omega3_cube_eq_one; rw [h0, zero_pow (by decide)] at h1; exact zero_ne_one h1

private lemma zeta6_ne_zero : zeta6 ≠ 0 := fun h0 ↦ by
  have h1 := zeta6_sixth_eq_one; rw [h0, zero_pow (by decide)] at h1; exact zero_ne_one h1

private lemma omega3_inv_eq : omega3⁻¹ = (-1 - Complex.I * Real.sqrt 3) / 2 :=
  inv_eq_of_mul_eq_one_right (by
    dsimp [omega3]; ring_nf; rw [Complex.I_sq, sqrt_three_sq_complex]; norm_num)

private lemma zeta6_inv_eq : zeta6⁻¹ = (1 - Complex.I * Real.sqrt 3) / 2 :=
  inv_eq_of_mul_eq_one_right (by
    dsimp [zeta6]; ring_nf; rw [Complex.I_sq, sqrt_three_sq_complex]; norm_num)

private lemma omega3_add_inv : omega3 + omega3⁻¹ = -1 := by
  rw [omega3_inv_eq]; dsimp [omega3]; ring

private lemma zeta6_add_inv : zeta6 + zeta6⁻¹ = 1 := by
  rw [zeta6_inv_eq]; dsimp [zeta6]; ring

private lemma eval_minpoly_complex_pair_mul {α : ℝ} (hα : α.IsSalem) {ζ : ℂ} (hζ : ζ ≠ 0)
    {k : ℤ} (hsum : ζ + ζ⁻¹ = (k : ℂ)) :
    ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval ζ *
        ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval ζ⁻¹ =
      (((salemTracePoly α).eval k) ^ 2 : ℤ) := by
  have h1 := eval_minpoly_complex_eq_mul_eval_trace hα hζ
  have h2 := eval_minpoly_complex_eq_mul_eval_trace hα (inv_ne_zero hζ)
  have hsum' : ζ⁻¹ + (ζ⁻¹)⁻¹ = (k : ℂ) := by rw [inv_inv, add_comm, hsum]
  rw [hsum, eval_map_intCast_apply] at h1
  rw [hsum', eval_map_intCast_apply] at h2
  rw [h1, h2]
  have hprod : ζ ^ ((minpoly ℤ α).natDegree / 2) *
      (ζ⁻¹) ^ ((minpoly ℤ α).natDegree / 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hζ, one_pow]
  calc
    ζ ^ ((minpoly ℤ α).natDegree / 2) * (((salemTracePoly α).eval k : ℤ) : ℂ) *
        ((ζ⁻¹) ^ ((minpoly ℤ α).natDegree / 2) * (((salemTracePoly α).eval k : ℤ) : ℂ))
      = (ζ ^ ((minpoly ℤ α).natDegree / 2) * (ζ⁻¹) ^ ((minpoly ℤ α).natDegree / 2)) *
          (((salemTracePoly α).eval k : ℤ) : ℂ) ^ 2 := by ring
    _ = (((salemTracePoly α).eval k) ^ 2 : ℤ) := by rw [hprod, one_mul]; push_cast; rfl

private lemma roots_toFinset_X_pow_sub_one_eq {n : ℕ} (hn : 1 ≤ n) {s : Finset ℂ}
    (hcard : s.card = n) (hroot : ∀ ζ ∈ s, ζ ^ n = 1) :
    (X ^ n - 1 : ℂ[X]).roots.toFinset = s := by
  have hmon : (X ^ n - 1 : ℂ[X]).Monic := by rw [← C_1]; exact monic_X_pow_sub_C 1 (by omega)
  have hsep : (X ^ n - 1 : ℂ[X]).Separable := by
    rw [← C_1]
    exact separable_X_pow_sub_C (F := ℂ) (n := n) 1 (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
  have hsub : s ⊆ (X ^ n - 1 : ℂ[X]).roots.toFinset := fun ζ hζ ↦ by
    rw [Multiset.mem_toFinset, mem_roots hmon.ne_zero, IsRoot.def]; simp [hroot ζ hζ]
  have hcard_roots : (X ^ n - 1 : ℂ[X]).roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← (IsAlgClosed.splits (X ^ n - 1 : ℂ[X])).natDegree_eq_card_roots, ← C_1,
      natDegree_X_pow_sub_C]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma ne_of_im_ne {z w : ℂ} (h : z.im ≠ w.im) : ¬(z = w) :=
  fun hzw ↦ h (congrArg Complex.im hzw)

private lemma ne_of_re_ne {z w : ℂ} (h : z.re ≠ w.re) : ¬(z = w) :=
  fun hzw ↦ h (congrArg Complex.re hzw)

private lemma roots_toFinset_X_pow_three_sub_one :
    (X ^ 3 - 1 : ℂ[X]).roots.toFinset = {1, omega3, omega3⁻¹} := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
  refine roots_toFinset_X_pow_sub_one_eq (by decide) ?_ fun ζ hζ ↦ ?_
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact ne_of_im_ne (by rw [omega3_inv_eq]; simp [omega3]; linarith)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_im_ne (by simp [omega3]; linarith),
        ne_of_im_ne (by rw [omega3_inv_eq]; simp; linarith)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl
    · norm_num
    · exact omega3_cube_eq_one
    · rw [inv_pow, omega3_cube_eq_one, inv_one]

private lemma roots_toFinset_X_pow_four_sub_one :
    (X ^ 4 - 1 : ℂ[X]).roots.toFinset = {1, -1, Complex.I, -Complex.I} := by
  refine roots_toFinset_X_pow_sub_one_eq (by decide) ?_ ?_
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact ne_of_im_ne (by simp; norm_num)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_im_ne (by simp), ne_of_im_ne (by simp)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun (h : (1 : ℂ) = -1) ↦ by norm_num at h,
        ne_of_im_ne (by simp), ne_of_im_ne (by simp)⟩
  · intro ζ hζ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
    · rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, neg_sq, Complex.I_sq]; norm_num

private lemma roots_toFinset_X_pow_six_sub_one :
    (X ^ 6 - 1 : ℂ[X]).roots.toFinset = {1, -1, omega3, omega3⁻¹, zeta6, zeta6⁻¹} := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
  refine roots_toFinset_X_pow_sub_one_eq (by decide) ?_ fun ζ hζ ↦ ?_
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact ne_of_im_ne (by rw [zeta6_inv_eq]; simp [zeta6]; linarith)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_re_ne (by rw [omega3_inv_eq]; simp [zeta6]; linarith),
        ne_of_re_ne (by rw [omega3_inv_eq, zeta6_inv_eq]; simp; linarith)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_im_ne (by rw [omega3_inv_eq]; simp [omega3]; linarith),
        ne_of_re_ne (by simp [omega3, zeta6]; linarith),
        ne_of_im_ne (by rw [zeta6_inv_eq]; simp [omega3]; linarith)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_im_ne (by simp [omega3]; linarith),
        ne_of_im_ne (by rw [omega3_inv_eq]; simp; linarith),
        ne_of_im_ne (by simp [zeta6]; linarith),
        ne_of_im_ne (by rw [zeta6_inv_eq]; simp; linarith)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun (h : (1 : ℂ) = -1) ↦ by norm_num at h,
        ne_of_im_ne (by simp [omega3]; linarith),
        ne_of_im_ne (by rw [omega3_inv_eq]; simp; linarith),
        ne_of_im_ne (by simp [zeta6]; linarith),
        ne_of_im_ne (by rw [zeta6_inv_eq]; simp; linarith)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, omega3_cube_eq_one, one_pow]
    · rw [inv_pow, show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, omega3_cube_eq_one, one_pow,
        inv_one]
    · exact zeta6_sixth_eq_one
    · rw [inv_pow, zeta6_sixth_eq_one, inv_one]

private lemma norm_pow_three_sub_one_eq_trace {α : ℝ} (hα : α.IsSalem) :
    Algebra.norm ℚ ((AdjoinSimple.gen ℚ α) ^ 3 - 1) =
      (((salemTracePoly α).eval 2 * ((salemTracePoly α).eval (-1)) ^ 2 : ℤ) : ℚ) := by
  apply (algebraMap ℚ ℂ).injective
  have hres := congrArg (algebraMap ℚ ℂ) (hα.norm_pow_sub_one_eq_resultant (by decide : 1 ≤ 3))
  have hcast : algebraMap ℚ ℂ (((minpoly ℤ α).resultant (X ^ 3 - 1) : ℤ) : ℚ) =
      (((minpoly ℤ α).resultant (X ^ 3 - 1) : ℤ) : ℂ) := rfl
  rw [hres, hcast, hα.cast_resultant_X_pow_sub_one (by decide : 1 ≤ 3),
    roots_toFinset_X_pow_three_sub_one]
  have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hn1 : (1 : ℂ) ∉ ({omega3, omega3⁻¹} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_im_ne (by simp [omega3]; linarith),
      ne_of_im_ne (by rw [omega3_inv_eq]; simp; linarith)⟩
  have hn2 : omega3 ∉ ({omega3⁻¹} : Finset ℂ) := by
    simp only [Finset.mem_singleton]
    exact ne_of_im_ne (by rw [omega3_inv_eq]; simp [omega3]; linarith)
  rw [Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_singleton,
    eval_minpoly_complex_pair_mul hα omega3_ne_zero (k := -1) (by rw [omega3_add_inv]; norm_num)]
  have hev1 : ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval 1 =
      (((salemTracePoly α).eval 2 : ℤ) : ℂ) := by
    rw [← eval_minpoly_one_eq_eval_trace_two hα,
      show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, eval_map_intCast_apply]
  rw [hev1]; push_cast; rfl

private lemma norm_pow_two_add_one_eq_trace {α : ℝ} (hα : α.IsSalem) :
    Algebra.norm ℚ ((AdjoinSimple.gen ℚ α) ^ 2 + 1) =
      ((((salemTracePoly α).eval 0) ^ 2 : ℤ) : ℚ) := by
  apply (algebraMap ℚ ℂ).injective
  have h4 := congrArg (algebraMap ℚ ℂ) (hα.norm_pow_sub_one_eq_resultant (by decide : 1 ≤ 4))
  have hcast : algebraMap ℚ ℂ (((minpoly ℤ α).resultant (X ^ 4 - 1) : ℤ) : ℚ) =
      (((minpoly ℤ α).resultant (X ^ 4 - 1) : ℤ) : ℂ) := rfl
  rw [hcast, hα.cast_resultant_X_pow_sub_one (by decide : 1 ≤ 4),
    roots_toFinset_X_pow_four_sub_one] at h4
  have hn1 : (1 : ℂ) ∉ ({-1, Complex.I, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun (h : (1 : ℂ) = -1) ↦ by norm_num at h,
      ne_of_im_ne (by simp), ne_of_im_ne (by simp)⟩
  have hn2 : (-1 : ℂ) ∉ ({Complex.I, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_im_ne (by simp), ne_of_im_ne (by simp)⟩
  have hn3 : Complex.I ∉ ({-Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_singleton]; exact ne_of_im_ne (by simp; norm_num)
  have hI_inv : (Complex.I : ℂ)⁻¹ = -Complex.I :=
    inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, Complex.I_sq, neg_neg])
  have hI_pair := eval_minpoly_complex_pair_mul hα Complex.I_ne_zero (k := 0) (by simp)
  rw [hI_inv] at hI_pair
  rw [Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
    Finset.prod_singleton, ← mul_assoc, hI_pair] at h4
  have hev1 : ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval 1 =
      (((minpoly ℤ α).eval 1 : ℤ) : ℂ) := by
    rw [show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, eval_map_intCast_apply]
  have hevm1 : ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval (-1) =
      (((minpoly ℤ α).eval (-1) : ℤ) : ℂ) := by
    rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, eval_map_intCast_apply]
  rw [hev1, hevm1] at h4
  have hfac : Algebra.norm ℚ ((AdjoinSimple.gen ℚ α) ^ 4 - 1) =
      Algebra.norm ℚ ((AdjoinSimple.gen ℚ α) ^ 2 - 1) *
        Algebra.norm ℚ ((AdjoinSimple.gen ℚ α) ^ 2 + 1) := by
    rw [← map_mul]; congr 1; ring
  have h2_eq : Algebra.norm ℚ ((AdjoinSimple.gen ℚ α) ^ 2 - 1) =
      (((minpoly ℤ α).eval 1 : ℤ) : ℚ) * (((minpoly ℤ α).eval (-1) : ℤ) : ℚ) := by
    rw [show (AdjoinSimple.gen ℚ α) ^ 2 - 1 =
        (AdjoinSimple.gen ℚ α - 1) * (AdjoinSimple.gen ℚ α + 1) by ring,
      map_mul,
      hα.isIntegral.norm_rat_adjoin_sub_one_eq_eval_one hα.even_natDegree_minpoly_int,
      hα.isIntegral.norm_rat_adjoin_add_one_eq_eval_neg_one hα.even_natDegree_minpoly_int]
  have h2_ne : (algebraMap ℚ ℂ) (Algebra.norm ℚ ((AdjoinSimple.gen ℚ α) ^ 2 - 1)) ≠ 0 := by
    rw [_root_.map_ne_zero]; exact (hα.norm_pow_sub_one_neg (by decide : 1 ≤ 2)).ne
  have h2_c : (algebraMap ℚ ℂ) (Algebra.norm ℚ ((AdjoinSimple.gen ℚ α) ^ 2 - 1)) =
      (((minpoly ℤ α).eval 1 : ℤ) : ℂ) * (((minpoly ℤ α).eval (-1) : ℤ) : ℂ) := by
    rw [h2_eq]; push_cast; rfl
  rw [hfac, map_mul, h2_c] at h4
  exact mul_left_cancel₀ (h2_c ▸ h2_ne) (by simpa [mul_assoc] using h4)

private lemma norm_pow_six_sub_one_eq_trace {α : ℝ} (hα : α.IsSalem) :
    Algebra.norm ℚ ((AdjoinSimple.gen ℚ α) ^ 6 - 1) =
      (((salemTracePoly α).eval 2 *
        ((-1 : ℤ) ^ ((minpoly ℤ α).natDegree / 2) * (salemTracePoly α).eval (-2)) *
        ((salemTracePoly α).eval (-1)) ^ 2 * ((salemTracePoly α).eval 1) ^ 2 : ℤ) : ℚ) := by
  apply (algebraMap ℚ ℂ).injective
  have h6 := congrArg (algebraMap ℚ ℂ) (hα.norm_pow_sub_one_eq_resultant (by decide : 1 ≤ 6))
  have hcast : algebraMap ℚ ℂ (((minpoly ℤ α).resultant (X ^ 6 - 1) : ℤ) : ℚ) =
      (((minpoly ℤ α).resultant (X ^ 6 - 1) : ℤ) : ℂ) := rfl
  rw [h6, hcast, hα.cast_resultant_X_pow_sub_one (by decide : 1 ≤ 6),
    roots_toFinset_X_pow_six_sub_one]
  have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hn1 : (1 : ℂ) ∉ ({-1, omega3, omega3⁻¹, zeta6, zeta6⁻¹} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by norm_num, ne_of_im_ne (by simp [omega3]; linarith),
      ne_of_im_ne (by rw [omega3_inv_eq]; simp; linarith),
      ne_of_im_ne (by simp [zeta6]; linarith),
      ne_of_im_ne (by rw [zeta6_inv_eq]; simp; linarith)⟩
  have hn2 : (-1 : ℂ) ∉ ({omega3, omega3⁻¹, zeta6, zeta6⁻¹} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_im_ne (by simp [omega3]; linarith),
      ne_of_im_ne (by rw [omega3_inv_eq]; simp; linarith),
      ne_of_im_ne (by simp [zeta6]; linarith),
      ne_of_im_ne (by rw [zeta6_inv_eq]; simp; linarith)⟩
  have hn3 : omega3 ∉ ({omega3⁻¹, zeta6, zeta6⁻¹} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_im_ne (by rw [omega3_inv_eq]; simp [omega3]; linarith),
      ne_of_re_ne (by simp [omega3, zeta6]; linarith),
      ne_of_im_ne (by rw [zeta6_inv_eq]; simp [omega3]; linarith)⟩
  have hn4 : omega3⁻¹ ∉ ({zeta6, zeta6⁻¹} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_im_ne (by rw [omega3_inv_eq]; simp [zeta6]; linarith),
      ne_of_re_ne (by rw [omega3_inv_eq, zeta6_inv_eq]; simp; linarith)⟩
  have hn5 : zeta6 ∉ ({zeta6⁻¹} : Finset ℂ) := by
    simp only [Finset.mem_singleton]
    exact ne_of_im_ne (by rw [zeta6_inv_eq]; simp [zeta6]; linarith)
  rw [Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
    Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton]
  have h1_c : ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval 1 =
      (((salemTracePoly α).eval 2 : ℤ) : ℂ) := by
    rw [← eval_minpoly_one_eq_eval_trace_two hα,
      show (1 : ℂ) = ((1 : ℤ) : ℂ) by norm_num, eval_map_intCast_apply]
  have hm1_c : ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval (-1) =
      (((-1 : ℤ) ^ ((minpoly ℤ α).natDegree / 2) * (salemTracePoly α).eval (-2) : ℤ) : ℂ) := by
    rw [← eval_minpoly_neg_one_eq_eval_trace_neg_two hα,
      show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, eval_map_intCast_apply]
  rw [h1_c, hm1_c, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    eval_minpoly_complex_pair_mul hα zeta6_ne_zero (k := 1) (by rw [zeta6_add_inv]; norm_num)]
  have hgroup : (((salemTracePoly α).eval 2 : ℤ) : ℂ) *
      (((-1 : ℤ) ^ ((minpoly ℤ α).natDegree / 2) * (salemTracePoly α).eval (-2) : ℤ) : ℂ) *
      ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval omega3 *
      ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval omega3⁻¹ *
      (((salemTracePoly α).eval 1) ^ 2 : ℤ) =
    (((salemTracePoly α).eval 2 : ℤ) : ℂ) *
      (((-1 : ℤ) ^ ((minpoly ℤ α).natDegree / 2) * (salemTracePoly α).eval (-2) : ℤ) : ℂ) *
      (((minpoly ℤ α).map (Int.castRingHom ℂ)).eval omega3 *
        ((minpoly ℤ α).map (Int.castRingHom ℂ)).eval omega3⁻¹) *
      (((salemTracePoly α).eval 1) ^ 2 : ℤ) := by ring
  rw [hgroup, eval_minpoly_complex_pair_mul hα omega3_ne_zero (k := -1)
    (by rw [omega3_add_inv]; norm_num)]
  push_cast; rfl

private lemma three_dvd_eval_sub_eval_of_sub_dvd {a b : ℤ} (hab : (3 : ℤ) ∣ a - b) (P : ℤ[X]) :
    (3 : ℤ) ∣ P.eval a - P.eval b := hab.trans (Polynomial.sub_dvd_eval_sub a b P)

private lemma four_dvd_eval_two_sub_eval_neg_two (P : ℤ[X]) :
    (4 : ℤ) ∣ P.eval 2 - P.eval (-2) := by
  have h4 : (4 : ℤ) ∣ (2 : ℤ) - (-2) := ⟨1, by ring⟩
  exact h4.trans (Polynomial.sub_dvd_eval_sub 2 (-2) P)

private lemma eight_dvd_eval_two_add_eval_neg_two_sub_two_eval_zero (P : ℤ[X]) :
    (8 : ℤ) ∣ P.eval 2 + P.eval (-2) - 2 * P.eval 0 := by
  rw [eval_eq_sum_range, eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ ↦ ?_
  have hterm : P.coeff k * 2 ^ k + P.coeff k * (-2) ^ k - 2 * (P.coeff k * 0 ^ k) =
      P.coeff k * (2 ^ k + (-2) ^ k - 2 * (0 : ℤ) ^ k) := by ring
  rw [hterm]
  refine dvd_mul_of_dvd_right ?_ _
  rcases k with _ | _ | k
  · norm_num
  · norm_num
  · have h2 : (2 : ℤ) ∣ 2 ^ k + (-2) ^ k := by
      rcases k with _ | k
      · norm_num
      · exact dvd_add ⟨(2 : ℤ) ^ k, by ring⟩ ⟨-((-2 : ℤ) ^ k), by ring⟩
    obtain ⟨m, hm⟩ := h2
    exact ⟨m, by calc (2 : ℤ) ^ (k + 2) + (-2) ^ (k + 2) - 2 * (0 : ℤ) ^ (k + 2)
      = 4 * (2 ^ k + (-2) ^ k) := by ring
      _ = 8 * m := by linarith⟩

end NormAndTraceHelpers

section PropositionTwoAndThree

/-- **Proposition 2, Equation (11)**: for a Salem number `α`, `α - 1` is an algebraic unit if and
only if `(salemTracePoly α).eval 2 = -1`. -/
theorem IsSalem.isAlgebraicUnit_sub_one_iff_trace {α : ℝ} (hα : α.IsSalem) :
    IsAlgebraicUnit (α - 1) ↔ (salemTracePoly α).eval 2 = -1 := by
  rw [isAlgebraicUnit_sub_one_iff_eval_one_aux hα, eval_minpoly_one_eq_eval_trace_two hα]

/-- **Proposition 2, Equation (12)**: for a Salem number `α` of degree `2 * t`, `α ^ 2 - 1` is an
algebraic unit if and only if `Odd t`, `(salemTracePoly α).eval (-2) = -1`, and
`(salemTracePoly α).eval 2 = -1`. -/
theorem IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace {α : ℝ} (hα : α.IsSalem) :
    let t := (minpoly ℤ α).natDegree / 2
    IsAlgebraicUnit (α ^ 2 - 1) ↔
      Odd t ∧ (salemTracePoly α).eval (-2) = -1 ∧ (salemTracePoly α).eval 2 = -1 := by
  dsimp only
  set t := (minpoly ℤ α).natDegree / 2
  set T := salemTracePoly α
  rw [isAlgebraicUnit_sq_sub_one_iff hα, IsSalem.isAlgebraicUnit_sub_one_iff_trace hα,
    isAlgebraicUnit_add_one_iff_eval_neg_one_aux hα, eval_minpoly_neg_one_eq_eval_trace_neg_two hα]
  constructor
  · rintro ⟨hT2, hTm2⟩
    have hdvd := four_dvd_eval_two_sub_eval_neg_two T
    rw [hT2] at hdvd
    rcases Nat.even_or_odd t with hev | hodd
    · rw [hev.neg_one_pow, one_mul] at hTm2; rw [hTm2] at hdvd; exfalso; omega
    · rw [hodd.neg_one_pow, neg_one_mul, neg_eq_iff_eq_neg] at hTm2; exact ⟨hodd, hTm2, hT2⟩
  · rintro ⟨hodd, hTm2, hT2⟩
    exact ⟨hT2, by rw [hodd.neg_one_pow, hTm2]; norm_num⟩

/-- **Proposition 2, Equation (13)**: for a Salem number `α`, `α ^ 3 - 1` is an algebraic unit if
and only if `(salemTracePoly α).eval (-1) = -1` and `(salemTracePoly α).eval 2 = -1`. -/
theorem IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_trace {α : ℝ} (hα : α.IsSalem) :
    IsAlgebraicUnit (α ^ 3 - 1) ↔
      (salemTracePoly α).eval (-1) = -1 ∧ (salemTracePoly α).eval 2 = -1 := by
  set T := salemTracePoly α
  rw [hα.isAlgebraicUnit_pow_sub_one_iff_norm (by decide : 1 ≤ 3),
    norm_pow_three_sub_one_eq_trace hα]
  have hcast : (((T.eval 2 * (T.eval (-1)) ^ 2 : ℤ) : ℚ) = -1) ↔
      T.eval 2 * (T.eval (-1)) ^ 2 = -1 := by exact_mod_cast Iff.rfl
  rw [hcast]
  constructor
  · intro hprod
    have hne0 : T.eval (-1) ≠ 0 := fun h0 ↦ by rw [h0] at hprod; norm_num at hprod
    have hsq_pos : 0 < (T.eval (-1)) ^ 2 := sq_pos_of_ne_zero hne0
    rcases lt_trichotomy (T.eval 2) 0 with hlt | heq | hgt
    · have hsq_eq : (T.eval (-1)) ^ 2 = 1 := by nlinarith
      have hT2 : T.eval 2 = -1 := by nlinarith
      have hdvd := three_dvd_eval_sub_eval_of_sub_dvd (a := 2) (b := -1) ⟨1, by norm_num⟩ T
      rw [hT2] at hdvd
      rcases sq_eq_one_iff.mp hsq_eq with hTm1 | hTm1
      · exfalso; omega
      · exact ⟨hTm1, hT2⟩
    · rw [heq, zero_mul] at hprod; norm_num at hprod
    · have hpos : 0 < T.eval 2 * (T.eval (-1)) ^ 2 := mul_pos hgt hsq_pos
      linarith
  · rintro ⟨hTm1, hT2⟩; rw [hTm1, hT2]; norm_num

/-- **Proposition 2, Equation (14)**: for a Salem number `α` of degree `2 * t`, `α ^ 4 - 1` is an
algebraic unit if and only if `Odd t`, `(salemTracePoly α).eval (-2) = -1`,
`(salemTracePoly α).eval 0 = -1`, and `(salemTracePoly α).eval 2 = -1`. -/
theorem IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_trace {α : ℝ} (hα : α.IsSalem) :
    let t := (minpoly ℤ α).natDegree / 2
    IsAlgebraicUnit (α ^ 4 - 1) ↔
      Odd t ∧ (salemTracePoly α).eval (-2) = -1 ∧ (salemTracePoly α).eval 0 = -1 ∧
        (salemTracePoly α).eval 2 = -1 := by
  dsimp only
  set T := salemTracePoly α
  have h2 := IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace hα
  dsimp only at h2
  rw [isAlgebraicUnit_pow_four_sub_one_iff hα, h2,
    hα.isAlgebraicUnit_pow_add_one_iff_norm (by decide : 1 ≤ 2),
    norm_pow_two_add_one_eq_trace hα]
  have hcast : ((((T.eval 0) ^ 2 : ℤ) : ℚ) = 1) ↔ (T.eval 0) ^ 2 = 1 := by exact_mod_cast Iff.rfl
  rw [hcast]
  constructor
  · rintro ⟨⟨hodd, hTm2, hT2⟩, hT0_sq⟩
    have hdvd := eight_dvd_eval_two_add_eval_neg_two_sub_two_eval_zero T
    rw [hT2, hTm2] at hdvd
    rcases sq_eq_one_iff.mp hT0_sq with hT0 | hT0
    · exfalso; omega
    · exact ⟨hodd, hTm2, hT0, hT2⟩
  · rintro ⟨hodd, hTm2, hT0, hT2⟩
    exact ⟨⟨hodd, hTm2, hT2⟩, by rw [hT0]; norm_num⟩

/-- **Proposition 3, Equation (15)**: for a Salem number `α` of degree `2 * t`, `α ^ 6 - 1` is an
algebraic unit if and only if `Odd t` and `(salemTracePoly α).eval x = -1` for
`x ∈ {-2, -1, 1, 2}`. -/
theorem IsSalem.isAlgebraicUnit_pow_six_sub_one_iff_trace {α : ℝ} (hα : α.IsSalem) :
    let t := (minpoly ℤ α).natDegree / 2
    IsAlgebraicUnit (α ^ 6 - 1) ↔
      Odd t ∧ (salemTracePoly α).eval (-2) = -1 ∧ (salemTracePoly α).eval (-1) = -1 ∧
        (salemTracePoly α).eval 1 = -1 ∧ (salemTracePoly α).eval 2 = -1 := by
  dsimp only
  set T := salemTracePoly α
  constructor
  · intro hu6
    have hu2 := hu6.pow_sub_one_of_dvd hα.isIntegral (by decide : 2 ∣ 6)
    have hu3 := hu6.pow_sub_one_of_dvd hα.isIntegral (by decide : 3 ∣ 6)
    obtain ⟨hodd, hTm2, hT2⟩ := IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace hα |>.mp hu2
    obtain ⟨hTm1, _⟩ := IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_trace hα |>.mp hu3
    have hnorm := (hα.isAlgebraicUnit_pow_sub_one_iff_norm (by decide : 1 ≤ 6)).mp hu6
    rw [norm_pow_six_sub_one_eq_trace hα] at hnorm
    have hnorm' : T.eval 2 *
        ((-1 : ℤ) ^ ((minpoly ℤ α).natDegree / 2) * T.eval (-2)) *
        (T.eval (-1)) ^ 2 * (T.eval 1) ^ 2 = -1 := by exact_mod_cast hnorm
    rw [hT2, hodd.neg_one_pow, hTm2, hTm1] at hnorm'
    have hT1_sq : (T.eval 1) ^ 2 = 1 := by linarith
    have hdvd := three_dvd_eval_sub_eval_of_sub_dvd (a := 1) (b := -2) ⟨1, by norm_num⟩ T
    rw [hTm2] at hdvd
    rcases sq_eq_one_iff.mp hT1_sq with hT1 | hT1
    · exfalso; omega
    · exact ⟨hodd, hTm2, hTm1, hT1, hT2⟩
  · rintro ⟨hodd, hTm2, hTm1, hT1, hT2⟩
    rw [hα.isAlgebraicUnit_pow_sub_one_iff_norm (by decide : 1 ≤ 6),
      norm_pow_six_sub_one_eq_trace hα]
    have hnorm' : T.eval 2 *
        ((-1 : ℤ) ^ ((minpoly ℤ α).natDegree / 2) * T.eval (-2)) *
        (T.eval (-1)) ^ 2 * (T.eval 1) ^ 2 = -1 := by
      rw [hT2, hodd.neg_one_pow, hTm2, hTm1, hT1]; norm_num
    exact_mod_cast hnorm'

end PropositionTwoAndThree

section EuclideanConsequences

private lemma X_sub_C_dvd_of_eval_eq_zero {P : ℤ[X]} {a : ℤ} (ha : P.eval a = 0) :
    ∃ Q : ℤ[X], P = (X - C a) * Q := dvd_iff_isRoot.mpr ha

private lemma monic_salemTracePoly_add_one {α : ℝ} (hα : α.IsSalem) :
    (salemTracePoly α + 1).Monic :=
  hα.monic_salemTracePoly.add_of_left (by
    rw [degree_one]; exact Polynomial.natDegree_pos_iff_degree_pos.mp
      (by rw [hα.natDegree_salemTracePoly]; have := hα.four_le_natDegree_minpoly_int; omega))

private lemma natDegree_salemTracePoly_add_one {α : ℝ} (hα : α.IsSalem) :
    (salemTracePoly α + 1).natDegree = (minpoly ℤ α).natDegree / 2 := by
  have hdeg : (1 : ℤ[X]).natDegree < (salemTracePoly α).natDegree := by
    rw [natDegree_one, hα.natDegree_salemTracePoly]; have := hα.four_le_natDegree_minpoly_int; omega
  rw [natDegree_add_eq_left_of_natDegree_lt hdeg, hα.natDegree_salemTracePoly]

private lemma dvd_quot_of_mul_eval_eq_zero {P A Q : ℤ[X]} (a : ℤ) (hPAQ : P = A * Q)
    (ha : A.eval a ≠ 0) (hPa : P.eval a = 0) :
    ∃ Q' : ℤ[X], Q = (X - C a) * Q' :=
  X_sub_C_dvd_of_eval_eq_zero ((mul_eq_zero.mp (by rw [← hPa, hPAQ, eval_mul])).resolve_left ha)

private lemma cyclotomicTracePoly_six_mul_monic_deg :
    (Polynomial.cyclotomicTracePoly 6 * (X ^ 2 - 4)).Monic ∧
      (Polynomial.cyclotomicTracePoly 6 * (X ^ 2 - 4)).natDegree = 4 := by
  refine ⟨?_, by rw [Polynomial.cyclotomicTracePoly_six]; compute_degree!⟩
  rw [Polynomial.cyclotomicTracePoly_six, show (4 : ℤ[X]) = C 4 by simp,
    show (1 : ℤ[X]) = C 1 by simp]
  exact (monic_X_pow_sub_C 1 (by decide)).mul (monic_X_pow_sub_C 4 (by decide))

/-- **Consequence of Proposition 3 (`main.tex`, lines 524–528)**: if `α` is a Salem number such
that `α ^ 6 - 1` is an algebraic unit, then `salemTracePoly α = C_6(X) * (X ^ 2 - 4) * Q - 1`
for some monic polynomial `Q : ℤ[X]` of odd degree. -/
theorem IsSalem.exists_factor_salemTracePoly_of_pow_six_sub_one_unit {α : ℝ} (hα : α.IsSalem)
    (hu : IsAlgebraicUnit (α ^ 6 - 1)) :
    ∃ Q : ℤ[X], Q.Monic ∧ Odd Q.natDegree ∧
      salemTracePoly α = Polynomial.cyclotomicTracePoly 6 * (X ^ 2 - 4) * Q - 1 := by
  obtain ⟨hodd, hTm2, hTm1, hT1, hT2⟩ :=
    IsSalem.isAlgebraicUnit_pow_six_sub_one_iff_trace hα |>.mp hu
  set P := salemTracePoly α + 1
  have hP_mon : P.Monic := monic_salemTracePoly_add_one hα
  obtain ⟨Q1, hQ1⟩ := X_sub_C_dvd_of_eval_eq_zero (by simp [P, hT2] : P.eval 2 = 0)
  obtain ⟨Q2, hQ2⟩ := dvd_quot_of_mul_eval_eq_zero (-2) hQ1 (by simp) (by simp [P, hTm2])
  have h12 : P = ((X - C 2) * (X - C (-2))) * Q2 := by rw [hQ1, hQ2]; ring
  obtain ⟨Q3, hQ3⟩ := dvd_quot_of_mul_eval_eq_zero 1 h12 (by simp) (by simp [P, hT1])
  have h123 : P = ((X - C 2) * (X - C (-2)) * (X - C 1)) * Q3 := by rw [h12, hQ3]; ring
  obtain ⟨Q, hQ⟩ := dvd_quot_of_mul_eval_eq_zero (-1) h123 (by simp) (by simp [P, hTm1])
  have hP_eq : P = Polynomial.cyclotomicTracePoly 6 * (X ^ 2 - 4) * Q := by
    rw [h123, hQ, Polynomial.cyclotomicTracePoly_six]
    simp only [map_neg, map_one, map_ofNat]; ring
  obtain ⟨hD_mon, hD_deg⟩ := cyclotomicTracePoly_six_mul_monic_deg
  have hQ_mon := hD_mon.of_mul_monic_left (hP_eq ▸ hP_mon)
  have hdeg_P := congrArg natDegree hP_eq
  rw [natDegree_salemTracePoly_add_one hα, hD_mon.natDegree_mul hQ_mon, hD_deg] at hdeg_P
  obtain ⟨k, hk⟩ := hodd
  exact ⟨Q, hQ_mon, ⟨k - 2, by omega⟩, eq_sub_of_add_eq hP_eq⟩

/-- **Optimality of Theorem 1(ii) at $n = 6$ (`main.tex`, lines 522–523)**: if `α` is a Salem
number such that `α ^ 6 - 1` is an algebraic unit, then `5 ≤ (minpoly ℤ α).natDegree / 2`. -/
theorem IsSalem.five_le_half_deg_of_pow_six_sub_one_unit {α : ℝ} (hα : α.IsSalem)
    (hu : IsAlgebraicUnit (α ^ 6 - 1)) :
    5 ≤ (minpoly ℤ α).natDegree / 2 := by
  obtain ⟨Q, hQ_mon, ⟨k, hk⟩, hT⟩ :=
    IsSalem.exists_factor_salemTracePoly_of_pow_six_sub_one_unit hα hu
  obtain ⟨hD_mon, hD_deg⟩ := cyclotomicTracePoly_six_mul_monic_deg
  have hdeg_P := congrArg natDegree (add_eq_of_eq_sub hT)
  rw [natDegree_salemTracePoly_add_one hα, hD_mon.natDegree_mul hQ_mon, hD_deg] at hdeg_P
  omega

/-- **Consequence of Proposition 2 (`main.tex`, lines 530–535, odd case)**: if `α` is a Salem
number and `α ^ n - 1` is an algebraic unit for `n = 1` or `n = 3`, then
`salemTracePoly α = C_n(X) * (X - 2) * Q - 1` for some monic polynomial `Q : ℤ[X]`. -/
theorem IsSalem.exists_factor_salemTracePoly_of_pow_one_or_three {α : ℝ} (hα : α.IsSalem)
    {n : ℕ} (hn : n = 1 ∨ n = 3) (hu : IsAlgebraicUnit (α ^ n - 1)) :
    ∃ Q : ℤ[X], Q.Monic ∧
      salemTracePoly α = Polynomial.cyclotomicTracePoly n * (X - 2) * Q - 1 := by
  set P := salemTracePoly α + 1
  have hP_mon : P.Monic := monic_salemTracePoly_add_one hα
  rcases hn with rfl | rfl
  · rw [pow_one] at hu
    have hT2 := IsSalem.isAlgebraicUnit_sub_one_iff_trace hα |>.mp hu
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_of_eval_eq_zero (by simp [P, hT2] : P.eval 2 = 0)
    have hP_eq : P = Polynomial.cyclotomicTracePoly 1 * (X - 2) * Q := by
      rw [Polynomial.cyclotomicTracePoly_one, one_mul, show (2 : ℤ[X]) = C 2 by simp]; exact hQ
    have hD_mon : (Polynomial.cyclotomicTracePoly 1 * (X - 2)).Monic := by
      rw [Polynomial.cyclotomicTracePoly_one, one_mul, show (2 : ℤ[X]) = C 2 by simp]
      exact monic_X_sub_C 2
    exact ⟨Q, hD_mon.of_mul_monic_left (hP_eq ▸ hP_mon), eq_sub_of_add_eq hP_eq⟩
  · obtain ⟨hTm1, hT2⟩ := IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_trace hα |>.mp hu
    obtain ⟨Q1, hQ1⟩ := X_sub_C_dvd_of_eval_eq_zero (by simp [P, hTm1] : P.eval (-1) = 0)
    obtain ⟨Q, hQ⟩ := dvd_quot_of_mul_eval_eq_zero 2 hQ1 (by simp) (by simp [P, hT2])
    have hP_eq : P = Polynomial.cyclotomicTracePoly 3 * (X - 2) * Q := by
      rw [hQ1, hQ, Polynomial.cyclotomicTracePoly_three, show (C (2 : ℤ) : ℤ[X]) = 2 by rfl]
      simp only [map_neg, map_one]; ring
    have hD_mon : (Polynomial.cyclotomicTracePoly 3 * (X - 2)).Monic := by
      rw [Polynomial.cyclotomicTracePoly_three, show (1 : ℤ[X]) = C 1 by simp,
        show (2 : ℤ[X]) = C 2 by simp]
      exact (monic_X_add_C 1).mul (monic_X_sub_C 2)
    exact ⟨Q, hD_mon.of_mul_monic_left (hP_eq ▸ hP_mon), eq_sub_of_add_eq hP_eq⟩

/-- **Consequence of Proposition 2 (`main.tex`, lines 530–535, even case)**: if `α` is a Salem
number and `α ^ n - 1` is an algebraic unit for `n = 2` or `n = 4`, then
`salemTracePoly α = C_n(X) * (X ^ 2 - 4) * Q - 1` for some monic polynomial `Q : ℤ[X]` (of odd
degree when `n = 2` and even degree when `n = 4`). -/
theorem IsSalem.exists_factor_salemTracePoly_of_pow_two_or_four {α : ℝ} (hα : α.IsSalem)
    {n : ℕ} (hn : n = 2 ∨ n = 4) (hu : IsAlgebraicUnit (α ^ n - 1)) :
    ∃ Q : ℤ[X], Q.Monic ∧ (n = 2 → Odd Q.natDegree) ∧ (n = 4 → Even Q.natDegree) ∧
      salemTracePoly α = Polynomial.cyclotomicTracePoly n * (X ^ 2 - 4) * Q - 1 := by
  set P := salemTracePoly α + 1
  have hP_mon : P.Monic := monic_salemTracePoly_add_one hα
  rcases hn with rfl | rfl
  · obtain ⟨⟨k, hk⟩, hTm2, hT2⟩ := IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace hα |>.mp hu
    obtain ⟨Q1, hQ1⟩ := X_sub_C_dvd_of_eval_eq_zero (by simp [P, hT2] : P.eval 2 = 0)
    obtain ⟨Q, hQ⟩ := dvd_quot_of_mul_eval_eq_zero (-2) hQ1 (by simp) (by simp [P, hTm2])
    have hP_eq : P = Polynomial.cyclotomicTracePoly 2 * (X ^ 2 - 4) * Q := by
      rw [hQ1, hQ, Polynomial.cyclotomicTracePoly_two]; simp only [map_neg, map_ofNat]; ring
    have hD_mon : (Polynomial.cyclotomicTracePoly 2 * (X ^ 2 - 4)).Monic := by
      rw [Polynomial.cyclotomicTracePoly_two, one_mul, show (4 : ℤ[X]) = C 4 by simp]
      exact monic_X_pow_sub_C 4 (by decide)
    have hQ_mon := hD_mon.of_mul_monic_left (hP_eq ▸ hP_mon)
    have hD_deg : (Polynomial.cyclotomicTracePoly 2 * (X ^ 2 - 4)).natDegree = 2 := by
      rw [Polynomial.cyclotomicTracePoly_two]; compute_degree!
    have hdeg_P := congrArg natDegree hP_eq
    rw [natDegree_salemTracePoly_add_one hα, hD_mon.natDegree_mul hQ_mon, hD_deg] at hdeg_P
    exact ⟨Q, hQ_mon, fun _ ↦ ⟨k - 1, by omega⟩, fun h ↦ by omega, eq_sub_of_add_eq hP_eq⟩
  · obtain ⟨⟨k, hk⟩, hTm2, hT0, hT2⟩ :=
      IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_trace hα |>.mp hu
    obtain ⟨Q1, hQ1⟩ := X_sub_C_dvd_of_eval_eq_zero (by simp [P, hT2] : P.eval 2 = 0)
    obtain ⟨Q2, hQ2⟩ := dvd_quot_of_mul_eval_eq_zero (-2) hQ1 (by simp) (by simp [P, hTm2])
    have h12 : P = ((X - C 2) * (X - C (-2))) * Q2 := by rw [hQ1, hQ2]; ring
    obtain ⟨Q, hQ⟩ := dvd_quot_of_mul_eval_eq_zero 0 h12 (by simp) (by simp [P, hT0])
    have hP_eq : P = Polynomial.cyclotomicTracePoly 4 * (X ^ 2 - 4) * Q := by
      rw [h12, hQ, Polynomial.cyclotomicTracePoly_four]
      simp only [map_neg, map_zero]; rw [show (C (2 : ℤ) : ℤ[X]) = 2 by rfl]; ring
    have hD_mon : (Polynomial.cyclotomicTracePoly 4 * (X ^ 2 - 4)).Monic := by
      rw [Polynomial.cyclotomicTracePoly_four, show (4 : ℤ[X]) = C 4 by simp]
      exact monic_X.mul (monic_X_pow_sub_C 4 (by decide))
    have hQ_mon := hD_mon.of_mul_monic_left (hP_eq ▸ hP_mon)
    have hD_deg : (Polynomial.cyclotomicTracePoly 4 * (X ^ 2 - 4)).natDegree = 3 := by
      rw [Polynomial.cyclotomicTracePoly_four]; compute_degree!
    have hdeg_P := congrArg natDegree hP_eq
    rw [natDegree_salemTracePoly_add_one hα, hD_mon.natDegree_mul hQ_mon, hD_deg] at hdeg_P
    exact ⟨Q, hQ_mon, fun h ↦ by omega, fun _ ↦ ⟨k - 1, by omega⟩, eq_sub_of_add_eq hP_eq⟩

/-- **Even-power parity remark (`main.tex`, lines 174–177)**: if `α` is a Salem number of
degree `2 * t` and `α ^ n - 1` is an algebraic unit for some even natural number `n`, then
`t` is odd. -/
theorem IsSalem.odd_half_deg_of_even_pow_sub_one_unit {α : ℝ} (hα : α.IsSalem) {n : ℕ}
    (hn_even : Even n) (hu : IsAlgebraicUnit (α ^ n - 1)) :
    Odd ((minpoly ℤ α).natDegree / 2) :=
  (IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace hα |>.mp
    (hu.pow_sub_one_of_dvd hα.isIntegral (even_iff_two_dvd.mp hn_even))).1

end EuclideanConsequences

section PalindromicCoeffHelpers

private lemma half_natDegree_minpoly_pos_two {α : ℝ} (hα : α.IsSalem) :
    2 ≤ (minpoly ℤ α).natDegree / 2 := by
  have := hα.four_le_natDegree_minpoly_int; omega

private lemma natDegree_minpoly_eq_two_mul_half {α : ℝ} (hα : α.IsSalem) :
    (minpoly ℤ α).natDegree = 2 * ((minpoly ℤ α).natDegree / 2) := by
  obtain ⟨m, hm⟩ := hα.even_natDegree_minpoly_int; omega

private lemma eval_eq_palindromic_sum {R : Type*} [CommRing R] {S : ℤ[X]}
    (hmon : S.Monic) (hself : S.IsSelfReciprocal) {t : ℕ} (ht2 : 2 ≤ t)
    (hdeg : S.natDegree = 2 * t) (x : R) :
    (S.map (Int.castRingHom R)).eval x =
      1 + x ^ (2 * t) + (S.coeff t : R) * x ^ t +
        ∑ k ∈ Finset.Icc 1 (t - 1), (S.coeff k : R) * (x ^ k + x ^ (2 * t - k)) := by
  have hdegR : (S.map (Int.castRingHom R)).natDegree ≤ 2 * t := natDegree_map_le.trans hdeg.le
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdegR), Finset.sum_range_succ]
  simp only [coeff_map, eq_intCast]
  have hc2t : S.coeff (2 * t) = 1 := hdeg ▸ hmon.leadingCoeff
  rw [hc2t, Int.cast_one, one_mul, show 2 * t = (2 * t - 1) + 1 by omega, Finset.sum_range_succ']
  have hc0 : S.coeff 0 = 1 := hself.coeff_zero_eq_leadingCoeff.trans hmon.leadingCoeff
  rw [hc0, Int.cast_one, one_mul, pow_zero]
  have hsplit : 2 * t - 1 = (t - 1) + t := by omega
  rw [hsplit, Finset.sum_range_add]
  have hsum2 : ∑ k ∈ Finset.range t, (S.coeff (t - 1 + k + 1) : R) * x ^ (t - 1 + k + 1) =
      (∑ k ∈ Finset.range (t - 1),
        (S.coeff (t - 1 + (k + 1) + 1) : R) * x ^ (t - 1 + (k + 1) + 1)) +
        (S.coeff t : R) * x ^ t := by
    conv_lhs => enter [1]; rw [show t = (t - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
    exact congrArg (_ + ·)
      (congrArg (fun m ↦ (S.coeff m : R) * x ^ m) (by omega : t - 1 + 0 + 1 = t))
  rw [hsum2, ← Finset.sum_range_reflect
    (fun j ↦ (S.coeff (t - 1 + (j + 1) + 1) : R) * x ^ (t - 1 + (j + 1) + 1)) (t - 1)]
  have hrefl : ∑ i ∈ Finset.range (t - 1),
      (S.coeff (t - 1 + (t - 1 - 1 - i + 1) + 1) : R) *
        x ^ (t - 1 + (t - 1 - 1 - i + 1) + 1) =
      ∑ i ∈ Finset.range (t - 1), (S.coeff (i + 1) : R) * x ^ (2 * t - (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hidx : t - 1 + (t - 1 - 1 - i + 1) + 1 = 2 * t - (i + 1) := by omega
    have hself_i := hself.coeff_natDegree_sub (by omega : i + 1 ≤ S.natDegree)
    rw [hdeg] at hself_i
    rw [hidx, ← hself_i]
  rw [hrefl, show t - 1 + t + 1 = 2 * t by omega]
  have hIcc : ∑ k ∈ Finset.Icc 1 (t - 1), (S.coeff k : R) * (x ^ k + x ^ (2 * t - k)) =
      ∑ i ∈ Finset.range (t - 1),
        ((S.coeff (i + 1) : R) * x ^ (i + 1) +
          (S.coeff (i + 1) : R) * x ^ (2 * t - (i + 1))) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun b hb ↦ ?_) (fun _ _ ↦ by ring)
    · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hIcc, ← add_assoc, ← Finset.sum_add_distrib]; ring

private lemma map_intCast_id (S : ℤ[X]) : S.map (Int.castRingHom ℤ) = S := by ext; simp

private lemma eval_one_eq_palindromic_sum {S : ℤ[X]} (hmon : S.Monic)
    (hself : S.IsSelfReciprocal) {t : ℕ} (ht2 : 2 ≤ t) (hdeg : S.natDegree = 2 * t) :
    S.eval 1 = 2 + S.coeff t + 2 * ∑ k ∈ Finset.Icc 1 (t - 1), S.coeff k := by
  have h := eval_eq_palindromic_sum hmon hself ht2 hdeg (1 : ℤ)
  rw [map_intCast_id] at h
  simp only [Int.cast_id, one_pow, mul_one, one_add_one_eq_two] at h
  rw [h, ← Finset.sum_mul]; ring

private lemma eval_neg_one_eq_palindromic_sum {S : ℤ[X]} (hmon : S.Monic)
    (hself : S.IsSelfReciprocal) {t : ℕ} (ht2 : 2 ≤ t) (hdeg : S.natDegree = 2 * t) :
    S.eval (-1) = 2 + S.coeff t * (-1 : ℤ) ^ t +
      2 * ∑ k ∈ Finset.Icc 1 (t - 1), S.coeff k * (-1 : ℤ) ^ k := by
  have h := eval_eq_palindromic_sum hmon hself ht2 hdeg (-1 : ℤ)
  rw [map_intCast_id] at h
  simp only [Int.cast_id, Even.neg_one_pow (even_two_mul t)] at h
  have hsum : ∑ k ∈ Finset.Icc 1 (t - 1), S.coeff k * ((-1 : ℤ) ^ k + (-1 : ℤ) ^ (2 * t - k)) =
      2 * ∑ k ∈ Finset.Icc 1 (t - 1), S.coeff k * (-1 : ℤ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hpow : (-1 : ℤ) ^ (2 * t - k) = (-1 : ℤ) ^ k := by
      have hmul1 : (-1 : ℤ) ^ (2 * t - k) * (-1 : ℤ) ^ k = 1 := by
        rw [← pow_add, show 2 * t - k + k = 2 * t by omega, Even.neg_one_pow (even_two_mul t)]
      rcases neg_one_pow_eq_or ℤ (2 * t - k) with h1 | h1 <;>
        rcases neg_one_pow_eq_or ℤ k with h2 | h2 <;>
        rw [h1, h2] at hmul1 ⊢ <;> norm_num at hmul1
    rw [hpow]; ring
  rw [h, hsum]; ring

private lemma sum_Icc_split_parity {t : ℕ} (ht3 : 3 ≤ t) (hodd : Odd t) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.Icc 1 (t - 1), f k =
      (∑ k ∈ Finset.Icc 0 ((t - 3) / 2), f (2 * k + 1)) +
        (∑ k ∈ Finset.Icc 1 ((t - 3) / 2), f (2 * k)) + f (t - 1) := by
  set O := (Finset.Icc 0 ((t - 3) / 2)).image (fun k ↦ 2 * k + 1)
  set E₀ := (Finset.Icc 1 ((t - 3) / 2)).image (fun k ↦ 2 * k)
  set E := insert (t - 1) E₀
  have hdisj : Disjoint O E := by
    rw [Finset.disjoint_left]; intro x hxO hxE
    simp only [O, E, E₀, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hxO hxE
    obtain ⟨m, rfl⟩ := hodd; omega
  have hunion : O ∪ E = Finset.Icc 1 (t - 1) := by
    ext x
    simp only [O, E, E₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    obtain ⟨m, rfl⟩ := hodd
    refine ⟨by rintro (⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩) <;> omega, fun hx ↦ ?_⟩
    rcases Nat.even_or_odd x with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · right; by_cases hr : r = m
      · left; omega
      · right; exact ⟨r, by omega, by omega⟩
    · left; exact ⟨r, by omega, by omega⟩
  have hnotmem : t - 1 ∉ E₀ := by
    simp only [E₀, Finset.mem_image, Finset.mem_Icc]; obtain ⟨m, rfl⟩ := hodd; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_insert hnotmem,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  ring

private lemma mod_four_one_sums {t : ℕ} (ht3 : 3 ≤ t) (ht1 : t % 4 = 1) (a : ℕ → ℤ) :
    (∑ j ∈ Finset.Icc 0 ((t - 3) / 2), a (2 * j + 1) =
      (∑ r ∈ Finset.range ((t - 1) / 4), a (4 * r + 1)) +
        (∑ r ∈ Finset.range ((t - 5) / 4), a (4 * r + 3)) + a (t - 2)) ∧
    (∑ j ∈ Finset.Icc 0 ((t - 3) / 2), (-1 : ℤ) ^ j * a (2 * j + 1) =
      (∑ r ∈ Finset.range ((t - 1) / 4), a (4 * r + 1)) -
        (∑ r ∈ Finset.range ((t - 5) / 4), a (4 * r + 3)) - a (t - 2)) := by
  set E := (Finset.range ((t - 1) / 4)).image (fun r ↦ 2 * r)
  set O₀ := (Finset.range ((t - 5) / 4)).image (fun r ↦ 2 * r + 1)
  set O := insert ((t - 3) / 2) O₀
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]; intro x hxE hxO
    simp only [E, O, O₀, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hxE hxO; omega
  have hunion : E ∪ O = Finset.Icc 0 ((t - 3) / 2) := by
    ext x
    simp only [E, O, O₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Finset.mem_Icc]
    refine ⟨by rintro (⟨r, hr, rfl⟩ | rfl | ⟨r, hr, rfl⟩) <;> omega, fun hx ↦ ?_⟩
    rcases Nat.even_or_odd x with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left; exact ⟨r, by omega, by omega⟩
    · right; by_cases hxtop : 2 * r + 1 = (t - 3) / 2
      · left; omega
      · right; exact ⟨r, by omega, by omega⟩
  have hnotmem : (t - 3) / 2 ∉ O₀ := by
    simp only [O₀, Finset.mem_image, Finset.mem_range]; omega
  have htop_idx : 2 * ((t - 3) / 2) + 1 = t - 2 := by omega
  have htop_odd : Odd ((t - 3) / 2) := ⟨(t - 5) / 4, by omega⟩
  have split_fn : ∀ g : ℕ → ℤ, ∑ j ∈ Finset.Icc 0 ((t - 3) / 2), g j =
      (∑ r ∈ Finset.range ((t - 1) / 4), g (2 * r)) +
        (∑ r ∈ Finset.range ((t - 5) / 4), g (2 * r + 1)) + g ((t - 3) / 2) := fun g ↦ by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_insert hnotmem,
      Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    ring
  refine ⟨?_, ?_⟩
  · rw [split_fn (fun j ↦ a (2 * j + 1)), htop_idx]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ by rw [show 2 * (2 * r) + 1 = 4 * r + 1 by ring]
    · exact Finset.sum_congr rfl fun r _ ↦ by rw [show 2 * (2 * r + 1) + 1 = 4 * r + 3 by ring]
  · rw [split_fn (fun j ↦ (-1 : ℤ) ^ j * a (2 * j + 1)), htop_odd.neg_one_pow, neg_one_mul,
      htop_idx]
    have hev_s : ∑ r ∈ Finset.range ((t - 1) / 4), (-1 : ℤ) ^ (2 * r) * a (2 * (2 * r) + 1) =
        ∑ r ∈ Finset.range ((t - 1) / 4), a (4 * r + 1) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [(even_two_mul r).neg_one_pow, one_mul, show 2 * (2 * r) + 1 = 4 * r + 1 by ring]
    have hodd_s : ∑ r ∈ Finset.range ((t - 5) / 4),
        (-1 : ℤ) ^ (2 * r + 1) * a (2 * (2 * r + 1) + 1) =
        -∑ r ∈ Finset.range ((t - 5) / 4), a (4 * r + 3) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(Nat.odd_iff.mpr (by omega : (2 * r + 1) % 2 = 1)).neg_one_pow,
        show 2 * (2 * r + 1) + 1 = 4 * r + 3 by ring]; ring
    rw [hev_s, hodd_s]; ring

private lemma mod_four_three_sums {t : ℕ} (ht3 : 3 ≤ t) (ht3m : t % 4 = 3) (a : ℕ → ℤ) :
    (∑ j ∈ Finset.Icc 0 ((t - 3) / 2), a (2 * j + 1) =
      (∑ r ∈ Finset.range ((t - 3) / 4), a (4 * r + 1)) + a (t - 2) +
        (∑ r ∈ Finset.range ((t - 3) / 4), a (4 * r + 3))) ∧
    (∑ j ∈ Finset.Icc 0 ((t - 3) / 2), (-1 : ℤ) ^ j * a (2 * j + 1) =
      (∑ r ∈ Finset.range ((t - 3) / 4), a (4 * r + 1)) + a (t - 2) -
        (∑ r ∈ Finset.range ((t - 3) / 4), a (4 * r + 3))) := by
  set E₀ := (Finset.range ((t - 3) / 4)).image (fun r ↦ 2 * r)
  set E := insert ((t - 3) / 2) E₀
  set O := (Finset.range ((t - 3) / 4)).image (fun r ↦ 2 * r + 1)
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]; intro x hxE hxO
    simp only [E, E₀, O, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hxE hxO; omega
  have hunion : E ∪ O = Finset.Icc 0 ((t - 3) / 2) := by
    ext x
    simp only [E, E₀, O, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Finset.mem_Icc]
    refine ⟨by rintro ((rfl | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩) <;> omega, fun hx ↦ ?_⟩
    rcases Nat.even_or_odd x with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · left; by_cases hxtop : r + r = (t - 3) / 2
      · left; omega
      · right; exact ⟨r, by omega, by omega⟩
    · right; exact ⟨r, by omega, by omega⟩
  have hnotmem : (t - 3) / 2 ∉ E₀ := by
    simp only [E₀, Finset.mem_image, Finset.mem_range]; omega
  have htop_idx : 2 * ((t - 3) / 2) + 1 = t - 2 := by omega
  have htop_even : Even ((t - 3) / 2) := ⟨(t - 3) / 4, by omega⟩
  have split_fn : ∀ g : ℕ → ℤ, ∑ j ∈ Finset.Icc 0 ((t - 3) / 2), g j =
      (∑ r ∈ Finset.range ((t - 3) / 4), g (2 * r)) + g ((t - 3) / 2) +
        (∑ r ∈ Finset.range ((t - 3) / 4), g (2 * r + 1)) := fun g ↦ by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_insert hnotmem,
      Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    ring
  refine ⟨?_, ?_⟩
  · rw [split_fn (fun j ↦ a (2 * j + 1)), htop_idx]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by rw [show 2 * (2 * r) + 1 = 4 * r + 1 by ring]
    · exact Finset.sum_congr rfl fun r _ ↦ by rw [show 2 * (2 * r + 1) + 1 = 4 * r + 3 by ring]
  · rw [split_fn (fun j ↦ (-1 : ℤ) ^ j * a (2 * j + 1)), htop_even.neg_one_pow, one_mul,
      htop_idx]
    have hev_s : ∑ r ∈ Finset.range ((t - 3) / 4), (-1 : ℤ) ^ (2 * r) * a (2 * (2 * r) + 1) =
        ∑ r ∈ Finset.range ((t - 3) / 4), a (4 * r + 1) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [(even_two_mul r).neg_one_pow, one_mul, show 2 * (2 * r) + 1 = 4 * r + 1 by ring]
    have hodd_s : ∑ r ∈ Finset.range ((t - 3) / 4),
        (-1 : ℤ) ^ (2 * r + 1) * a (2 * (2 * r + 1) + 1) =
        -∑ r ∈ Finset.range ((t - 3) / 4), a (4 * r + 3) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(Nat.odd_iff.mpr (by omega : (2 * r + 1) % 2 = 1)).neg_one_pow,
        show 2 * (2 * r + 1) + 1 = 4 * r + 3 by ring]; ring
    rw [hev_s, hodd_s]; ring

private lemma eval_trace_zero_of_odd_half_deg {α : ℝ} (hα : α.IsSalem)
    (hodd : Odd ((minpoly ℤ α).natDegree / 2)) :
    let t := (minpoly ℤ α).natDegree / 2
    let a := fun k ↦ (minpoly ℤ α).coeff k
    (Complex.I ^ t) * (((salemTracePoly α).eval 0 : ℤ) : ℂ) =
      (a t : ℂ) * Complex.I ^ t +
        ((2 * ∑ j ∈ Finset.Icc 0 ((t - 3) / 2), (-1 : ℤ) ^ j * a (2 * j + 1) : ℤ) : ℂ) *
          Complex.I := by
  dsimp only
  set t := (minpoly ℤ α).natDegree / 2
  set a := fun k ↦ (minpoly ℤ α).coeff k
  have ht2 : 2 ≤ t := half_natDegree_minpoly_pos_two hα
  have ht3 : 3 ≤ t := by obtain ⟨m, hm⟩ := hodd; omega
  have hdeg : (minpoly ℤ α).natDegree = 2 * t := natDegree_minpoly_eq_two_mul_half hα
  have hL := eval_minpoly_complex_eq_mul_eval_trace hα Complex.I_ne_zero
  rw [show Complex.I + Complex.I⁻¹ = ((0 : ℤ) : ℂ) by simp, eval_map_intCast_apply] at hL
  rw [← hL,
    eval_eq_palindromic_sum (minpoly.monic hα.isIntegral) hα.isSelfReciprocal_minpoly_int ht2 hdeg,
    show Complex.I ^ (2 * t) = -1 by rw [pow_mul, Complex.I_sq, hodd.neg_one_pow],
    add_neg_cancel, zero_add]
  congr 1
  have hsum_split : ∑ k ∈ Finset.Icc 1 (t - 1),
      (a k : ℂ) * (Complex.I ^ k + Complex.I ^ (2 * t - k)) =
      (∑ j ∈ Finset.Icc 0 ((t - 3) / 2),
        (a (2 * j + 1) : ℂ) * (Complex.I ^ (2 * j + 1) + Complex.I ^ (2 * t - (2 * j + 1)))) +
      (∑ j ∈ Finset.Icc 1 ((t - 3) / 2),
        (a (2 * j) : ℂ) * (Complex.I ^ (2 * j) + Complex.I ^ (2 * t - 2 * j))) +
      (a (t - 1) : ℂ) * (Complex.I ^ (t - 1) + Complex.I ^ (2 * t - (t - 1))) := by
    set O := (Finset.Icc 0 ((t - 3) / 2)).image (fun k ↦ 2 * k + 1)
    set E₀ := (Finset.Icc 1 ((t - 3) / 2)).image (fun k ↦ 2 * k)
    set E := insert (t - 1) E₀
    have hdisj : Disjoint O E := by
      rw [Finset.disjoint_left]; intro x hxO hxE
      simp only [O, E, E₀, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hxO hxE
      obtain ⟨m, hm⟩ := hodd; omega
    have hunion : O ∪ E = Finset.Icc 1 (t - 1) := by
      ext x
      simp only [O, E, E₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
      obtain ⟨m, hm⟩ := hodd
      refine ⟨by rintro (⟨k, hk, rfl⟩ | rfl | ⟨k, hk, rfl⟩) <;> omega, fun hx ↦ ?_⟩
      rcases Nat.even_or_odd x with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · right; by_cases hr : r = m
        · left; omega
        · right; exact ⟨r, by omega, by omega⟩
      · left; exact ⟨r, by omega, by omega⟩
    have hnotmem : t - 1 ∉ E₀ := by
      simp only [E₀, Finset.mem_image, Finset.mem_Icc]; obtain ⟨m, hm⟩ := hodd; omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_insert hnotmem,
      Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    ring
  have heven_zero : ∀ r : ℕ, r ≤ t → Complex.I ^ (2 * r) + Complex.I ^ (2 * t - 2 * r) = 0 := by
    intro r hr
    rw [show 2 * t - 2 * r = 2 * (t - r) by omega, pow_mul, pow_mul, Complex.I_sq]
    obtain ⟨m, hm⟩ := hodd
    rcases Nat.even_or_odd r with hev_r | hodd_r
    · have hodd_tr : Odd (t - r) := by obtain ⟨q, hq⟩ := hev_r; exact ⟨m - q, by omega⟩
      rw [hev_r.neg_one_pow, hodd_tr.neg_one_pow]; ring
    · have hev_tr : Even (t - r) := by obtain ⟨q, hq⟩ := hodd_r; exact ⟨m - q, by omega⟩
      rw [hodd_r.neg_one_pow, hev_tr.neg_one_pow]; ring
  have hmid_zero : ∑ j ∈ Finset.Icc 1 ((t - 3) / 2),
      (a (2 * j) : ℂ) * (Complex.I ^ (2 * j) + Complex.I ^ (2 * t - 2 * j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [heven_zero j (by omega), mul_zero]
  have htop_zero : Complex.I ^ (t - 1) + Complex.I ^ (2 * t - (t - 1)) = 0 := by
    obtain ⟨m, hm⟩ := hodd
    have ht1 : t - 1 = 2 * m := by omega
    rw [ht1]; exact heven_zero m (by omega)
  have hodd_term : ∑ j ∈ Finset.Icc 0 ((t - 3) / 2),
      (a (2 * j + 1) : ℂ) * (Complex.I ^ (2 * j + 1) + Complex.I ^ (2 * t - (2 * j + 1))) =
      ((2 * ∑ j ∈ Finset.Icc 0 ((t - 3) / 2), (-1 : ℤ) ^ j * a (2 * j + 1) : ℤ) : ℂ) *
        Complex.I := by
    have hterm_j : ∀ j ∈ Finset.Icc 0 ((t - 3) / 2),
        Complex.I ^ (2 * j + 1) + Complex.I ^ (2 * t - (2 * j + 1)) =
          2 * ((-1 : ℤ) ^ j : ℂ) * Complex.I := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨m, hm⟩ := hodd
      have h4 : 2 * t - (2 * j + 1) = (2 * j + 1) + 4 * (m - j) := by omega
      have hI4 : Complex.I ^ (4 * (m - j)) = 1 := by
        rw [pow_mul, show (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
      rw [h4, pow_add Complex.I (2 * j + 1) (4 * (m - j)), hI4, mul_one, ← two_mul,
        pow_add, pow_one, pow_mul, Complex.I_sq]
      push_cast; ring
    have hsum_j : ∑ j ∈ Finset.Icc 0 ((t - 3) / 2),
        (a (2 * j + 1) : ℂ) * (Complex.I ^ (2 * j + 1) + Complex.I ^ (2 * t - (2 * j + 1))) =
        ∑ j ∈ Finset.Icc 0 ((t - 3) / 2),
          (a (2 * j + 1) : ℂ) * (2 * ((-1 : ℤ) ^ j : ℂ) * Complex.I) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hterm_j j hj]
    rw [hsum_j]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_split, hmid_zero, htop_zero, mul_zero, add_zero, add_zero, hodd_term]

private lemma omega3_pow_mod_three (m : ℕ) : omega3 ^ m = omega3 ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, omega3_cube_eq_one, one_pow, one_mul]

private lemma omega3_pow_add_of_mod {x y z : ℕ} (hx : x = 0 ∨ x = 1 ∨ x = 2)
    (hy : y = 0 ∨ y = 1 ∨ y = 2) (hz : z = (2 * y + (3 - x)) % 3) :
    omega3 ^ x + omega3 ^ z = ((if x = y then (2 : ℤ) else -1 : ℤ) : ℂ) * omega3 ^ y := by
  have hrom : omega3 ^ 2 + omega3 + 1 = 0 := omega3_sq_add_omega3_add_one
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    (subst hz; norm_num; first | done | (ring_nf; done) | linear_combination hrom)

private lemma omega3_pow_add_symm {t k : ℕ} (hk : k ≤ 2 * t) :
    omega3 ^ k + omega3 ^ (2 * t - k) =
      ((if k % 3 = t % 3 then (2 : ℤ) else -1 : ℤ) : ℂ) * omega3 ^ t := by
  rw [omega3_pow_mod_three k, omega3_pow_mod_three (2 * t - k), omega3_pow_mod_three t]
  exact omega3_pow_add_of_mod (by omega) (by omega) (by omega)

private lemma one_add_omega3_pow_two_mul (t : ℕ) :
    1 + omega3 ^ (2 * t) = ((if t % 3 = 0 then (2 : ℤ) else -1 : ℤ) : ℂ) * omega3 ^ t := by
  have hrom : omega3 ^ 2 + omega3 + 1 = 0 := omega3_sq_add_omega3_add_one
  rw [omega3_pow_mod_three (2 * t), omega3_pow_mod_three t]
  have hb : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hb with hb | hb | hb
  · have hm : (2 * t) % 3 = 0 := by omega
    simp [hb, hm]; norm_num
  · have hm : (2 * t) % 3 = 2 := by omega
    simp [hb, hm]; linear_combination hrom
  · have hm : (2 * t) % 3 = 1 := by omega
    simp [hb, hm]; linear_combination hrom

private lemma eval_trace_neg_one_eq_mod_three_sum {α : ℝ} (hα : α.IsSalem) :
    let t := (minpoly ℤ α).natDegree / 2
    let a := fun k ↦ (minpoly ℤ α).coeff k
    (salemTracePoly α).eval (-1) =
      (if t % 3 = 0 then (2 : ℤ) else -1) + a t +
        2 * ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3), a k -
        ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 ≠ t % 3), a k := by
  dsimp only
  set t := (minpoly ℤ α).natDegree / 2
  set a := fun k ↦ (minpoly ℤ α).coeff k
  have ht2 : 2 ≤ t := half_natDegree_minpoly_pos_two hα
  have hdeg : (minpoly ℤ α).natDegree = 2 * t := natDegree_minpoly_eq_two_mul_half hα
  apply Int.cast_injective (α := ℂ)
  apply mul_left_cancel₀ (pow_ne_zero t omega3_ne_zero)
  have hL := eval_minpoly_complex_eq_mul_eval_trace hα omega3_ne_zero
  rw [show omega3 + omega3⁻¹ = ((-1 : ℤ) : ℂ) by rw [omega3_add_inv]; norm_num,
    eval_map_intCast_apply] at hL
  rw [← hL,
    eval_eq_palindromic_sum (minpoly.monic hα.isIntegral) hα.isSelfReciprocal_minpoly_int ht2 hdeg,
    one_add_omega3_pow_two_mul t]
  have hsum : ∑ k ∈ Finset.Icc 1 (t - 1), (a k : ℂ) * (omega3 ^ k + omega3 ^ (2 * t - k)) =
      omega3 ^ t *
        (((2 * ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3), a k -
            ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 ≠ t % 3), a k : ℤ) : ℂ)) := by
    have h1 : ∑ k ∈ Finset.Icc 1 (t - 1), (a k : ℂ) * (omega3 ^ k + omega3 ^ (2 * t - k)) =
        omega3 ^ t *
          ∑ k ∈ Finset.Icc 1 (t - 1),
            (a k : ℂ) * ((if k % 3 = t % 3 then (2 : ℤ) else -1 : ℤ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk; rw [omega3_pow_add_symm (by omega)]; ring
    rw [h1]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (t - 1)) (fun k ↦ k % 3 = t % 3)]
    have hpos : ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3),
        (a k : ℂ) * ((if k % 3 = t % 3 then (2 : ℤ) else -1 : ℤ) : ℂ) =
        2 * ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3), (a k : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk; simp [hk.2]; ring
    have hneg : ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 ≠ t % 3),
        (a k : ℂ) * ((if k % 3 = t % 3 then (2 : ℤ) else -1 : ℤ) : ℂ) =
        -∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 ≠ t % 3), (a k : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk; simp [hk.2]
    rw [hpos, hneg]; push_cast; ring
  rw [hsum]; push_cast; ring

private lemma sum_filter_not_mod_three_of_eq {t r : ℕ} (ht2 : 2 ≤ t) (htr : t % 3 = r)
    (f : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 ≠ t % 3), f k =
      f (t - 1) + ∑ k ∈ (Finset.Icc 1 (t - 2)).filter (fun k ↦ k % 3 ≠ r), f k := by
  have heq : (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 ≠ t % 3) =
      insert (t - 1) ((Finset.Icc 1 (t - 2)).filter (fun k ↦ k % 3 ≠ r)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : t - 1 ∉ (Finset.Icc 1 (t - 2)).filter (fun k ↦ k % 3 ≠ r) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [heq, Finset.sum_insert hnotmem]

private lemma sum_filter_eq_mod_three_zero {t : ℕ} (ht2 : 2 ≤ t) (ht0 : t % 3 = 0) (f : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3), f k =
      ∑ k ∈ Finset.Icc 1 ((t - 3) / 3), f (3 * k) := by
  have heq : (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3) =
      (Finset.Icc 1 ((t - 3) / 3)).image (fun k ↦ 3 * k) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨x / 3, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨k, ⟨_, _⟩, hx⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
  rw [heq, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

private lemma sum_filter_eq_mod_three_one {t : ℕ} (ht2 : 2 ≤ t) (ht1 : t % 3 = 1) (f : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3), f k =
      ∑ k ∈ Finset.range ((t - 1) / 3), f (3 * k + 1) := by
  have heq : (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3) =
      (Finset.range ((t - 1) / 3)).image (fun k ↦ 3 * k + 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨x / 3, by omega, by omega⟩,
      fun ⟨k, _, hx⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
  rw [heq, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

private lemma sum_filter_eq_mod_three_two {t : ℕ} (ht2 : 2 ≤ t) (ht2m : t % 3 = 2) (f : ℕ → ℤ) :
    ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3), f k =
      ∑ k ∈ Finset.range ((t - 2) / 3), f (3 * k + 2) := by
  have heq : (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3) =
      (Finset.range ((t - 2) / 3)).image (fun k ↦ 3 * k + 2) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨x / 3, by omega, by omega⟩,
      fun ⟨k, _, hx⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
  rw [heq, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

end PalindromicCoeffHelpers

section EquationsTwoToNine

/-- **Equation (2)**: for a Salem number `α` with minimal polynomial `S = minpoly ℤ α`,
`α - 1` is an algebraic unit if and only if `S.eval 1 = -1`. -/
theorem IsSalem.isAlgebraicUnit_sub_one_iff_eval_one {α : ℝ} (hα : α.IsSalem) :
    IsAlgebraicUnit (α - 1) ↔ (minpoly ℤ α).eval 1 = -1 :=
  isAlgebraicUnit_sub_one_iff_eval_one_aux hα

/-- **Equation (3)**: for a Salem number `α` of degree `2 * t` with `a_k = (minpoly ℤ α).coeff k`,
`α - 1` is an algebraic unit if and only if `a_t = -3 - 2 * ∑_{k=1}^{t-1} a_k`. -/
theorem IsSalem.isAlgebraicUnit_sub_one_iff_coeff {α : ℝ} (hα : α.IsSalem) :
    let t := (minpoly ℤ α).natDegree / 2
    IsAlgebraicUnit (α - 1) ↔
      (minpoly ℤ α).coeff t = -3 - 2 * ∑ k ∈ Finset.Icc 1 (t - 1), (minpoly ℤ α).coeff k := by
  dsimp only
  set t := (minpoly ℤ α).natDegree / 2
  have hev1 : (minpoly ℤ α).eval 1 =
      2 + (minpoly ℤ α).coeff t + 2 * ∑ k ∈ Finset.Icc 1 (t - 1), (minpoly ℤ α).coeff k :=
    eval_one_eq_palindromic_sum (minpoly.monic hα.isIntegral) hα.isSelfReciprocal_minpoly_int
      (half_natDegree_minpoly_pos_two hα) (natDegree_minpoly_eq_two_mul_half hα)
  rw [IsSalem.isAlgebraicUnit_sub_one_iff_eval_one hα]
  change (minpoly ℤ α).eval 1 = -1 ↔
    (minpoly ℤ α).coeff t = -3 - 2 * ∑ k ∈ Finset.Icc 1 (t - 1), (minpoly ℤ α).coeff k
  clear_value t
  rw [hev1]
  omega

/-- **Proposition 1(i), Equation (4)**: for a Salem number `α` of degree `2 * t` with
`a_k = (minpoly ℤ α).coeff k`, `α ^ 2 - 1` is an algebraic unit if and only if `Odd t`,
`a_t = -1 - 2 * ∑_{k=0}^{(t-3)/2} a_{2k+1}`, and `a_{t-1} = -1 - ∑_{k=1}^{(t-3)/2} a_{2k}`. -/
theorem IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_coeff {α : ℝ} (hα : α.IsSalem) :
    let t := (minpoly ℤ α).natDegree / 2
    IsAlgebraicUnit (α ^ 2 - 1) ↔
      Odd t ∧
        (minpoly ℤ α).coeff t =
          -1 - 2 * ∑ k ∈ Finset.Icc 0 ((t - 3) / 2), (minpoly ℤ α).coeff (2 * k + 1) ∧
        (minpoly ℤ α).coeff (t - 1) =
          -1 - ∑ k ∈ Finset.Icc 1 ((t - 3) / 2), (minpoly ℤ α).coeff (2 * k) := by
  dsimp only
  set t := (minpoly ℤ α).natDegree / 2
  set a := fun k ↦ (minpoly ℤ α).coeff k
  have ht2 : 2 ≤ t := half_natDegree_minpoly_pos_two hα
  have hdeg : (minpoly ℤ α).natDegree = 2 * t := natDegree_minpoly_eq_two_mul_half hα
  have hev1 : (minpoly ℤ α).eval 1 = 2 + a t + 2 * ∑ k ∈ Finset.Icc 1 (t - 1), a k :=
    eval_one_eq_palindromic_sum (minpoly.monic hα.isIntegral)
      hα.isSelfReciprocal_minpoly_int ht2 hdeg
  have hevm1 : (minpoly ℤ α).eval (-1) =
      2 + a t * (-1 : ℤ) ^ t + 2 * ∑ k ∈ Finset.Icc 1 (t - 1), a k * (-1 : ℤ) ^ k :=
    eval_neg_one_eq_palindromic_sum (minpoly.monic hα.isIntegral)
      hα.isSelfReciprocal_minpoly_int ht2 hdeg
  rw [isAlgebraicUnit_sq_sub_one_iff hα, IsSalem.isAlgebraicUnit_sub_one_iff_eval_one hα,
    isAlgebraicUnit_add_one_iff_eval_neg_one_aux hα]
  change (minpoly ℤ α).eval 1 = -1 ∧ (minpoly ℤ α).eval (-1) = 1 ↔
    Odd t ∧ a t = -1 - 2 * ∑ k ∈ Finset.Icc 0 ((t - 3) / 2), a (2 * k + 1) ∧
      a (t - 1) = -1 - ∑ k ∈ Finset.Icc 1 ((t - 3) / 2), a (2 * k)
  clear_value t a
  have hparity_sums : ∀ (hodd : Odd t) (ht3 : 3 ≤ t),
      (∑ k ∈ Finset.Icc 1 (t - 1), a k =
        (∑ k ∈ Finset.Icc 0 ((t - 3) / 2), a (2 * k + 1)) +
          (∑ k ∈ Finset.Icc 1 ((t - 3) / 2), a (2 * k)) + a (t - 1)) ∧
      (∑ k ∈ Finset.Icc 1 (t - 1), a k * (-1 : ℤ) ^ k =
        -(∑ k ∈ Finset.Icc 0 ((t - 3) / 2), a (2 * k + 1)) +
          (∑ k ∈ Finset.Icc 1 ((t - 3) / 2), a (2 * k)) + a (t - 1)) := by
    intro hodd ht3
    refine ⟨sum_Icc_split_parity ht3 hodd a, ?_⟩
    have hspm1 := sum_Icc_split_parity ht3 hodd (fun k ↦ a k * (-1 : ℤ) ^ k)
    have hodd_neg : ∑ k ∈ Finset.Icc 0 ((t - 3) / 2), a (2 * k + 1) * (-1 : ℤ) ^ (2 * k + 1) =
        -∑ k ∈ Finset.Icc 0 ((t - 3) / 2), a (2 * k + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(Nat.odd_iff.mpr (by omega : (2 * k + 1) % 2 = 1)).neg_one_pow]; ring
    have hev_pos : ∑ k ∈ Finset.Icc 1 ((t - 3) / 2), a (2 * k) * (-1 : ℤ) ^ (2 * k) =
        ∑ k ∈ Finset.Icc 1 ((t - 3) / 2), a (2 * k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [(even_two_mul k).neg_one_pow, mul_one]
    have ht1_even : Even (t - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
    rwa [hodd_neg, hev_pos, ht1_even.neg_one_pow, mul_one] at hspm1
  constructor
  · rintro ⟨hS1, hSm1⟩
    have hodd : Odd t := by
      rcases Nat.even_or_odd t with hev | hod
      · exfalso
        rw [hev1] at hS1
        rw [hevm1, hev.neg_one_pow, mul_one] at hSm1
        have hdiff_even : Even (∑ k ∈ Finset.Icc 1 (t - 1), (a k - a k * (-1 : ℤ) ^ k)) := by
          refine Finset.sum_induction _ (fun x ↦ Even x)
            (fun _ _ ha hb ↦ ha.add hb) Even.zero fun k _ ↦ ?_
          rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h]
          · exact ⟨0, by ring⟩
          · exact ⟨a k, by ring⟩
        rw [Finset.sum_sub_distrib] at hdiff_even
        obtain ⟨m, hm⟩ := hdiff_even
        omega
      · exact hod
    have ht3 : 3 ≤ t := by obtain ⟨m, hm⟩ := hodd; omega
    obtain ⟨hsp1, hspm1⟩ := hparity_sums hodd ht3
    rw [hev1, hsp1] at hS1
    rw [hevm1, hodd.neg_one_pow, mul_neg_one, hspm1] at hSm1
    exact ⟨hodd, by omega, by omega⟩
  · rintro ⟨hodd, hat, hat1⟩
    have ht3 : 3 ≤ t := by obtain ⟨m, hm⟩ := hodd; omega
    obtain ⟨hsp1, hspm1⟩ := hparity_sums hodd ht3
    exact ⟨by rw [hev1, hsp1]; omega,
      by rw [hevm1, hodd.neg_one_pow, mul_neg_one, hspm1]; omega⟩

/-- **Proposition 1(ii), Equations (5)–(6)**: for a Salem number `α` of degree `2 * t` with
`a_k = (minpoly ℤ α).coeff k`, `α ^ 4 - 1` is an algebraic unit if and only if either `t ≡ 1`
or `t ≡ 3 (mod 4)` and `a_t`, `a_{t-1}`, `a_{t-2}` satisfy the corresponding alternating-sum
relations. -/
theorem IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_coeff {α : ℝ} (hα : α.IsSalem) :
    let t := (minpoly ℤ α).natDegree / 2
    let a := fun k ↦ (minpoly ℤ α).coeff k
    IsAlgebraicUnit (α ^ 4 - 1) ↔
      (t % 4 = 1 ∧
        a t = -1 - 2 * ∑ k ∈ Finset.range ((t - 1) / 4), a (4 * k + 1) ∧
        a (t - 1) = -1 - ∑ k ∈ Finset.Icc 1 ((t - 3) / 2), a (2 * k) ∧
        a (t - 2) = -∑ k ∈ Finset.range ((t - 5) / 4), a (4 * k + 3)) ∨
      (t % 4 = 3 ∧
        a t = -1 - 2 * ∑ k ∈ Finset.range ((t - 3) / 4), a (4 * k + 3) ∧
        a (t - 1) = -1 - ∑ k ∈ Finset.Icc 1 ((t - 3) / 2), a (2 * k) ∧
        a (t - 2) = -∑ k ∈ Finset.range ((t - 3) / 4), a (4 * k + 1)) := by
  dsimp only
  set t := (minpoly ℤ α).natDegree / 2
  set a := fun k ↦ (minpoly ℤ α).coeff k
  have ht2 : 2 ≤ t := half_natDegree_minpoly_pos_two hα
  have h4 := IsSalem.isAlgebraicUnit_pow_four_sub_one_iff_trace hα
  have h2 := IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_trace hα
  have h2c := IsSalem.isAlgebraicUnit_pow_two_sub_one_iff_coeff hα
  dsimp only at h4 h2 h2c
  have hbridge : IsAlgebraicUnit (α ^ 4 - 1) ↔
      IsAlgebraicUnit (α ^ 2 - 1) ∧ (salemTracePoly α).eval 0 = -1 := by
    rw [h4, h2]; tauto
  rw [hbridge, h2c]
  have hI_raw := eval_trace_zero_of_odd_half_deg hα
  change Odd t → Complex.I ^ t * (((salemTracePoly α).eval 0 : ℤ) : ℂ) =
    (a t : ℂ) * Complex.I ^ t +
      ((2 * ∑ j ∈ Finset.Icc 0 ((t - 3) / 2), (-1 : ℤ) ^ j * a (2 * j + 1) : ℤ) : ℂ) *
        Complex.I at hI_raw
  change (Odd t ∧ a t = -1 - 2 * ∑ k ∈ Finset.Icc 0 ((t - 3) / 2), a (2 * k + 1) ∧
      a (t - 1) = -1 - ∑ k ∈ Finset.Icc 1 ((t - 3) / 2), a (2 * k)) ∧
      (salemTracePoly α).eval 0 = -1 ↔
    (t % 4 = 1 ∧
      a t = -1 - 2 * ∑ k ∈ Finset.range ((t - 1) / 4), a (4 * k + 1) ∧
      a (t - 1) = -1 - ∑ k ∈ Finset.Icc 1 ((t - 3) / 2), a (2 * k) ∧
      a (t - 2) = -∑ k ∈ Finset.range ((t - 5) / 4), a (4 * k + 3)) ∨
    (t % 4 = 3 ∧
      a t = -1 - 2 * ∑ k ∈ Finset.range ((t - 3) / 4), a (4 * k + 3) ∧
      a (t - 1) = -1 - ∑ k ∈ Finset.Icc 1 ((t - 3) / 2), a (2 * k) ∧
      a (t - 2) = -∑ k ∈ Finset.range ((t - 3) / 4), a (4 * k + 1))
  clear_value t a
  have hIt_one : ∀ (ht1 : t % 4 = 1), Complex.I ^ t = Complex.I := fun ht1 ↦ by
    rw [show t = 4 * (t / 4) + 1 by omega, pow_add, pow_one, pow_mul,
      show (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
  have hIt_three : ∀ (ht3m : t % 4 = 3), Complex.I ^ t = -Complex.I := fun ht3m ↦ by
    rw [show t = 4 * (t / 4) + 3 by omega, pow_add, pow_mul,
      show (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq,
      show (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; norm_num
  constructor
  · rintro ⟨⟨hodd, hat, hat1⟩, hT0⟩
    obtain ⟨m, hm⟩ := hodd
    have ht3 : 3 ≤ t := by omega
    have hI := hI_raw ⟨m, hm⟩
    rw [hT0] at hI
    rcases (by omega : t % 4 = 1 ∨ t % 4 = 3) with ht1 | ht3m
    · left
      rw [hIt_one ht1, Int.cast_neg, Int.cast_one, mul_neg_one, ← add_mul] at hI
      have hZ : (-1 : ℤ) =
          a t + 2 * ∑ j ∈ Finset.Icc 0 ((t - 3) / 2), (-1 : ℤ) ^ j * a (2 * j + 1) := by
        apply Int.cast_injective (α := ℂ)
        refine mul_right_cancel₀ Complex.I_ne_zero ?_
        rw [Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_add]; exact hI
      obtain ⟨hsp1, hsp2⟩ := mod_four_one_sums ht3 ht1 a
      rw [hsp1] at hat; rw [hsp2] at hZ
      exact ⟨ht1, by omega, hat1, by omega⟩
    · right
      rw [hIt_three ht3m, Int.cast_neg, Int.cast_one] at hI
      have hZ : (1 : ℤ) =
          -a t + 2 * ∑ j ∈ Finset.Icc 0 ((t - 3) / 2), (-1 : ℤ) ^ j * a (2 * j + 1) := by
        apply Int.cast_injective (α := ℂ)
        refine mul_right_cancel₀ Complex.I_ne_zero ?_
        rw [Int.cast_one, one_mul, Int.cast_add, Int.cast_neg]; linear_combination hI
      obtain ⟨hsp1, hsp2⟩ := mod_four_three_sums ht3 ht3m a
      rw [hsp1] at hat; rw [hsp2] at hZ
      exact ⟨ht3m, by omega, hat1, by omega⟩
  · rintro (⟨ht1, hat, hat1, hat2⟩ | ⟨ht3m, hat, hat1, hat2⟩)
    · have hodd : Odd t := ⟨2 * (t / 4), by omega⟩
      obtain ⟨hsp1, hsp2⟩ := mod_four_one_sums (by omega) ht1 a
      refine ⟨⟨hodd, by rw [hsp1]; omega, hat1⟩, ?_⟩
      have hI := hI_raw hodd
      rw [hIt_one ht1, ← add_mul] at hI
      apply Int.cast_injective (α := ℂ)
      have hZ : a t + 2 * ∑ j ∈ Finset.Icc 0 ((t - 3) / 2), (-1 : ℤ) ^ j * a (2 * j + 1) = -1 := by
        rw [hsp2]; omega
      have hZc := congrArg (Int.cast : ℤ → ℂ) hZ
      rw [Int.cast_add, Int.cast_neg, Int.cast_one] at hZc
      exact mul_right_cancel₀ Complex.I_ne_zero
        (by rw [mul_comm, hI, hZc, Int.cast_neg, Int.cast_one, neg_one_mul])
    · have hodd : Odd t := ⟨2 * (t / 4) + 1, by omega⟩
      obtain ⟨hsp1, hsp2⟩ := mod_four_three_sums (by omega) ht3m a
      refine ⟨⟨hodd, by rw [hsp1]; omega, hat1⟩, ?_⟩
      have hI := hI_raw hodd
      rw [hIt_three ht3m] at hI
      apply Int.cast_injective (α := ℂ)
      have hZ : -a t + 2 * ∑ j ∈ Finset.Icc 0 ((t - 3) / 2), (-1 : ℤ) ^ j * a (2 * j + 1) = 1 := by
        rw [hsp2]; omega
      have hZc := congrArg (Int.cast : ℤ → ℂ) hZ
      rw [Int.cast_add, Int.cast_neg, Int.cast_one] at hZc
      exact mul_right_cancel₀ Complex.I_ne_zero
        (by linear_combination -hI - congrArg (· * Complex.I) hZc)

/-- **Proposition 1(iii), Equations (7)–(9)**: for a Salem number `α` of degree `2 * t` with
`a_k = (minpoly ℤ α).coeff k`, `α ^ 3 - 1` is an algebraic unit if and only if `t % 3 ∈ {0, 1, 2}`
and `a_t`, `a_{t-1}` satisfy the corresponding residue-class sum relations modulo `3`. -/
theorem IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_coeff {α : ℝ} (hα : α.IsSalem) :
    let t := (minpoly ℤ α).natDegree / 2
    let a := fun k ↦ (minpoly ℤ α).coeff k
    IsAlgebraicUnit (α ^ 3 - 1) ↔
      (t % 3 = 0 ∧
        a t = -3 - 2 * ∑ k ∈ Finset.Icc 1 ((t - 3) / 3), a (3 * k) ∧
        a (t - 1) = -∑ k ∈ (Finset.Icc 1 (t - 2)).filter (fun k ↦ k % 3 ≠ 0), a k) ∨
      (t % 3 = 1 ∧
        a t = -1 - 2 * ∑ k ∈ Finset.range ((t - 1) / 3), a (3 * k + 1) ∧
        a (t - 1) = -1 - ∑ k ∈ (Finset.Icc 1 (t - 2)).filter (fun k ↦ k % 3 ≠ 1), a k) ∨
      (t % 3 = 2 ∧
        a t = -1 - 2 * ∑ k ∈ Finset.range ((t - 2) / 3), a (3 * k + 2) ∧
        a (t - 1) = -1 - ∑ k ∈ (Finset.Icc 1 (t - 2)).filter (fun k ↦ k % 3 ≠ 2), a k) := by
  dsimp only
  set t := (minpoly ℤ α).natDegree / 2
  set a := fun k ↦ (minpoly ℤ α).coeff k
  have ht2 : 2 ≤ t := half_natDegree_minpoly_pos_two hα
  have hdeg : (minpoly ℤ α).natDegree = 2 * t := natDegree_minpoly_eq_two_mul_half hα
  rw [IsSalem.isAlgebraicUnit_pow_three_sub_one_iff_trace hα,
    ← eval_minpoly_one_eq_eval_trace_two hα, and_comm]
  have hev1 : (minpoly ℤ α).eval 1 = 2 + a t + 2 * ∑ k ∈ Finset.Icc 1 (t - 1), a k :=
    eval_one_eq_palindromic_sum (minpoly.monic hα.isIntegral)
      hα.isSelfReciprocal_minpoly_int ht2 hdeg
  have hevTm1 : (salemTracePoly α).eval (-1) =
      (if t % 3 = 0 then (2 : ℤ) else -1) + a t +
        2 * ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3), a k -
        ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 ≠ t % 3), a k :=
    eval_trace_neg_one_eq_mod_three_sum hα
  have hpart : ∑ k ∈ Finset.Icc 1 (t - 1), a k =
      (∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 = t % 3), a k) +
        ∑ k ∈ (Finset.Icc 1 (t - 1)).filter (fun k ↦ k % 3 ≠ t % 3), a k :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (t - 1)) (fun k ↦ k % 3 = t % 3) a).symm
  change (minpoly ℤ α).eval 1 = -1 ∧ (salemTracePoly α).eval (-1) = -1 ↔
    (t % 3 = 0 ∧
      a t = -3 - 2 * ∑ k ∈ Finset.Icc 1 ((t - 3) / 3), a (3 * k) ∧
      a (t - 1) = -∑ k ∈ (Finset.Icc 1 (t - 2)).filter (fun k ↦ k % 3 ≠ 0), a k) ∨
    (t % 3 = 1 ∧
      a t = -1 - 2 * ∑ k ∈ Finset.range ((t - 1) / 3), a (3 * k + 1) ∧
      a (t - 1) = -1 - ∑ k ∈ (Finset.Icc 1 (t - 2)).filter (fun k ↦ k % 3 ≠ 1), a k) ∨
    (t % 3 = 2 ∧
      a t = -1 - 2 * ∑ k ∈ Finset.range ((t - 2) / 3), a (3 * k + 2) ∧
      a (t - 1) = -1 - ∑ k ∈ (Finset.Icc 1 (t - 2)).filter (fun k ↦ k % 3 ≠ 2), a k)
  rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with ht0 | ht1 | ht2m
  · have hM := sum_filter_eq_mod_three_zero ht2 ht0 a
    have hN := sum_filter_not_mod_three_of_eq ht2 ht0 a
    have hif : (if t % 3 = 0 then (2 : ℤ) else -1) = 2 := ite_eq_left ht0
    clear_value t a
    rw [hev1, hpart, hM, hN, hevTm1, hM, hN, hif]
    exact ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨ht0, by omega, by omega⟩,
      by rintro (⟨_, hat, hat1⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;>
        [exact ⟨by omega, by omega⟩; omega; omega]⟩
  · have hM := sum_filter_eq_mod_three_one ht2 ht1 a
    have hN := sum_filter_not_mod_three_of_eq ht2 ht1 a
    have hif : (if t % 3 = 0 then (2 : ℤ) else -1) = -1 := ite_eq_right (by omega)
    clear_value t a
    rw [hev1, hpart, hM, hN, hevTm1, hM, hN, hif]
    exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr (Or.inl ⟨ht1, by omega, by omega⟩),
      by rintro (⟨h, _, _⟩ | ⟨_, hat, hat1⟩ | ⟨h, _, _⟩) <;>
        [omega; exact ⟨by omega, by omega⟩; omega]⟩
  · have hM := sum_filter_eq_mod_three_two ht2 ht2m a
    have hN := sum_filter_not_mod_three_of_eq ht2 ht2m a
    have hif : (if t % 3 = 0 then (2 : ℤ) else -1) = -1 := ite_eq_right (by omega)
    clear_value t a
    rw [hev1, hpart, hM, hN, hevTm1, hM, hN, hif]
    exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨ht2m, by omega, by omega⟩),
      by rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hat, hat1⟩) <;>
        [omega; omega; exact ⟨by omega, by omega⟩]⟩

end EquationsTwoToNine

end Real

end Papers.arxiv_2309_07723
