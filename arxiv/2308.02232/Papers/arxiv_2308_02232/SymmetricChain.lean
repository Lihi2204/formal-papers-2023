module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02232.QSeriesHelpers
public import Papers.arxiv_2308_02232.SpecialCorank
public import Papers.arxiv_2308_02232.SpectralMarkov
public import Papers.arxiv_2308_02232.UniformAsymptotics
public import Papers.arxiv_2308_02232.UniformChain
public import Papers.arxiv_2308_02232.WeightedL2

import Mathlib.Algebra.Polynomial.Roots

/-!
# Symmetric Random Matrix Markov Chain: Spectrum and Convergence Rate

This module formalizes the spectral part of Section 4.3 of Xu and Zhu (*Error term in the
Cohen-Lenstra heuristic via random matrix approach*, `arXiv:2308.02232`), establishing the
Hilbert--Schmidt spectral decomposition, point spectrum, and intermediate proof-step erratum
witness for `transSym` on `WeightedL2 (piSym_pos hq)` under standard Lean axioms.

## Main declarations

* **Markov properties & `symOp` (`1 < q`)**: `transSym_isAperiodicDiag`,
  `transSym_isMarkovMatrix`, `transSym_isIrreducible`, `transSym_isReversible`, `symOp`,
  `symOp_isSelfAdjoint`, `norm_symOp_le_one`.
* **Scaling vectors & polynomial eigenvectors**: `symScaleVecPos`, `symScaleVecNeg`,
  `linearIndependent_symScaleVecPos`, `linearIndependent_symScaleVecNeg`, `symEigenCoeffPos`,
  `symEigenCoeffNeg`, `symEigenvectorPos`, `symEigenvectorNeg`, `symEigenvectorNegSucc`,
  `eq_zero_of_symOp_eigenvector_apply_zero`, `finrank_eigenspace_symOp_le_one`.
* **Spectral decomposition**: `symEigenbasis`,
  `isHilbertSchmidtOp_symOp`, `transSym_isHilbertSchmidtMarkov`, `symOp_hilbertSchmidtNorm_sq_eq`,
  `symOp_isCompactOperator`, `hasEigenvalue_symOp_iff`, `pointSpectrum_symOp_eq`, `thm_sym_spec`.
* **Proof-step erratum witness**: `sym_spec_proof_even_part_erratum_counterexample`.

## Source correspondence

* `Error_term.tex` Section 4.3 (lines 936--1006):
  `\label{thm:sym_spec}` (lines 960--1006); see `SymmetricConvergence.lean` for moments and
  `\label{cor:sym_converg}` / `\label{rmk:explainFG15}` (lines 1011--1061).

## Formalization Notes

* Section 4.3 (`Error_term.tex` lines 994--996, inside the proof of `\label{thm:sym_spec}`):
  `sym_spec_proof_even_part_erratum_counterexample` shows that `μ_even ∈ ℓ²(π₀(q²))` annihilating
  `(q²)^{ki}` for all `k ≥ 1` need not be orthogonal to `V_{(q²)^{-1}}` or lie in `ℂ ∙ π₀(q²)`
  (witnessed for every `q > 1` by `i ↦ eulerB (q²) i`). Theorem `\label{thm:sym_spec}` itself
  holds unconditionally and is proved via `key_lemma_seq` with base `q²` and `m = -1/2, 1/2`.
-/

public section

namespace Papers.arxiv_2308_02232

open Filter Function Module.End
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

/-! ### Section 1: Markov Properties of `transSym` and Operator `symOp` -/

section SymMarkov

private lemma markovPow_step_pos_sym {I : Type*} {P : I → I → ℝ} (hP : IsMarkovMatrix P)
    {n : ℕ} {i k l : I} (hik : 0 < markovPow P n i k) (hkl : 0 < P k l) :
    0 < markovPow P (n + 1) i l := by
  have hPn := markovPow_isMarkovMatrix hP n
  have hs : Summable fun r ↦ markovPow P n i r * P r l :=
    Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (hPn.nonneg i r) (hP.nonneg r l))
      (fun r ↦ mul_le_of_le_one_right (hPn.nonneg i r) (hP.le_one r l)) (hPn.row_summable i)
  rw [markovPow_succ]
  exact lt_of_lt_of_le (mul_pos hik hkl)
    (hs.le_tsum k fun r _ ↦ mul_nonneg (hPn.nonneg i r) (hP.nonneg r l))

/-- The symmetric matrix corank transition kernel `transSym q` has positive diagonal entries. -/
theorem transSym_isAperiodicDiag {q : ℝ} (hq : 1 < q) : IsAperiodicDiag (transSym q) :=
  transSym_self_pos hq

/-- For `1 < q`, `transSym q` is a stochastic (Markov) transition matrix. -/
theorem transSym_isMarkovMatrix {q : ℝ} (hq : 1 < q) : IsMarkovMatrix (transSym q) :=
  ⟨transSym_nonneg hq, hasSum_transSym q⟩

/-- Every down-step entry `transSym q (i + 1) i` is strictly positive for `1 < q`. -/
theorem transSym_succ_left_pos {q : ℝ} (hq : 1 < q) (i : ℕ) : 0 < transSym q (i + 1) i := by
  rw [transSym_succ_left, zpow_neg, zpow_natCast]
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (Nat.succ_ne_zero i)))

/-- Every up-step entry `transSym q i (i + 1)` is strictly positive for `1 < q`. -/
theorem transSym_succ_right_pos {q : ℝ} (hq : 1 < q) (i : ℕ) : 0 < transSym q i (i + 1) := by
  rw [transSym_succ_right]; exact zpow_pos (zero_lt_one.trans hq) _

private lemma markovPow_transSym_add_pos {q : ℝ} (hq : 1 < q) :
    ∀ d i : ℕ, 0 < markovPow (transSym q) (d + 1) i (i + d + 1)
  | 0, i => by rw [zero_add, add_zero, markovPow_one]; exact transSym_succ_right_pos hq i
  | d + 1, i => by
    rw [show i + (d + 1) + 1 = (i + d + 1) + 1 by omega]
    exact markovPow_step_pos_sym (transSym_isMarkovMatrix hq)
      (markovPow_transSym_add_pos hq d i) (transSym_succ_right_pos hq (i + d + 1))

private lemma markovPow_transSym_sub_pos {q : ℝ} (hq : 1 < q) :
    ∀ d j : ℕ, 0 < markovPow (transSym q) (d + 1) (j + d + 1) j
  | 0, j => by rw [zero_add, add_zero, markovPow_one]; exact transSym_succ_left_pos hq j
  | d + 1, j => by
    have hP := transSym_isMarkovMatrix hq
    have hPd := markovPow_isMarkovMatrix hP (d + 1)
    have hP1 := markovPow_isMarkovMatrix hP 1
    have hfirst : 0 < markovPow (transSym q) 1 (j + (d + 1) + 1) (j + d + 1) := by
      rw [markovPow_one, show j + (d + 1) + 1 = (j + d + 1) + 1 by omega]
      exact transSym_succ_left_pos hq (j + d + 1)
    have hs : Summable fun k ↦ markovPow (transSym q) 1 (j + (d + 1) + 1) k *
        markovPow (transSym q) (d + 1) k j :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hP1.nonneg _ k) (hPd.nonneg k j))
        (fun k ↦ mul_le_of_le_one_right (hP1.nonneg _ k) (hPd.le_one k j)) (hP1.row_summable _)
    rw [show (d + 1) + 1 = 1 + (d + 1) by omega, markovPow_add hP]
    exact lt_of_lt_of_le (mul_pos hfirst (markovPow_transSym_sub_pos hq d j))
      (hs.le_tsum (j + d + 1) fun k _ ↦ mul_nonneg (hP1.nonneg _ k) (hPd.nonneg k j))

/-- For `1 < q`, `transSym q` is irreducible on `ℕ`. -/
theorem transSym_isIrreducible {q : ℝ} (hq : 1 < q) : IsIrreducible (transSym q) := fun i j ↦ by
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    exact ⟨d + 1, Nat.succ_pos d, markovPow_transSym_add_pos hq d i⟩
  · exact ⟨1, one_pos, by rw [markovPow_one]; exact transSym_self_pos hq i⟩
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
    exact ⟨d + 1, Nat.succ_pos d, markovPow_transSym_sub_pos hq d j⟩

private lemma piSym_succ_balance {q : ℝ} (hq : 1 < q) (i : ℕ) :
    piSym q i * transSym q i (i + 1) = piSym q (i + 1) * transSym q (i + 1) i := by
  have hqi_ne : q ^ (i + 1) ≠ 0 := pow_ne_zero (i + 1) (zero_lt_one.trans hq).ne'
  have hsub_ne : q ^ (i + 1) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero i)).ne'
  have hprod_ne : ∏ r ∈ Finset.range i, (q ^ (r + 1) - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero r)).ne'
  have hz1 : q ^ (-(i : ℤ) - 1) = (q ^ (i + 1))⁻¹ := by
    rw [show -(i : ℤ) - 1 = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  have hz2 : q ^ (-((i + 1 : ℕ) : ℤ)) = (q ^ (i + 1))⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [piSym_def, piSym_def, Finset.prod_range_succ, transSym_succ_right, transSym_succ_left,
    hz1, hz2]
  field_simp [hprod_ne, hsub_ne, hqi_ne]

/-- Detailed balance: `transSym q` is reversible with respect to `piSym q` for `1 < q`. -/
theorem transSym_isReversible {q : ℝ} (hq : 1 < q) :
    IsReversible (transSym q) (piSym q) := fun i j ↦ by
  by_cases h1 : j = i + 1; · subst h1; exact piSym_succ_balance hq i
  by_cases h2 : j = i; · subst h2; rfl
  by_cases h3 : i = j + 1; · subst h3; exact (piSym_succ_balance hq j).symm
  rcases lt_or_gt_of_ne h2 with hlt | hgt
  · rw [transSym_eq_zero_of_succ_lt q (by omega), transSym_eq_zero_of_lt_succ q (by omega),
      mul_zero, mul_zero]
  · rw [transSym_eq_zero_of_lt_succ q (by omega), transSym_eq_zero_of_succ_lt q (by omega),
      mul_zero, mul_zero]

/-- The bounded self-adjoint Markov operator `P_sym` on `WeightedL2 (piSym_pos hq)`. -/
def symOp {q : ℝ} (hq : 1 < q) : WeightedL2 (piSym_pos hq) →L[ℂ] WeightedL2 (piSym_pos hq) :=
  markovOp (piSym_pos hq) (transSym_isMarkovMatrix hq) (transSym_isReversible hq)

theorem symOp_def {q : ℝ} (hq : 1 < q) :
    symOp hq = markovOp (piSym_pos hq) (transSym_isMarkovMatrix hq) (transSym_isReversible hq) :=
  by unfold symOp; rfl

@[simp, grind =]
theorem symOp_apply {q : ℝ} (hq : 1 < q) (μ : WeightedL2 (piSym_pos hq)) (j : ℕ) :
    symOp hq μ j = ∑' i, μ i * (transSym q i j : ℂ) := markovOp_apply (piSym_pos hq) _ _ μ j

theorem symOp_isSymmetric {q : ℝ} (hq : 1 < q) :
    (symOp hq : WeightedL2 (piSym_pos hq) →ₗ[ℂ] _).IsSymmetric :=
  isSymmetric_markovOp (piSym_pos hq) _ _

theorem symOp_isSelfAdjoint {q : ℝ} (hq : 1 < q) : IsSelfAdjoint (symOp hq) :=
  isSelfAdjoint_markovOp (piSym_pos hq) _ _

theorem norm_symOp_le_one {q : ℝ} (hq : 1 < q) : ‖symOp hq‖ ≤ 1 :=
  norm_markovOp_le_one (piSym_pos hq) _ _

end SymMarkov

/-! ### Section 2: Scaling Vectors and Polynomial Eigenvectors via 2-Term Recurrences -/

section SymEigenvectors

/-- Summability of `‖(q : ℂ) ^ (k * l)‖ ^ 2 * piSym q l` for `1 < q`. -/
theorem summable_pow_sq_mul_piSym {q : ℝ} (hq : 1 < q) (k : ℕ) :
    Summable fun l : ℕ ↦ ‖(q : ℂ) ^ (k * l)‖ ^ 2 * piSym q l := by
  have hq0 : 0 < q := zero_lt_one.trans hq; let C : ℝ := alphaQ q / etaInf q
  have hC : 0 ≤ C := div_nonneg (alphaQ_pos hq).le (etaInf_pos hq).le
  refine (summable_nat_add_iff (4 * k + 1)).mp <| Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (piSym_pos hq _).le) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le)
      (inv_lt_one_of_one_lt₀ hq)).mul_left C)
  set l := j + (4 * k + 1)
  have hexp : 2 * (k * l) + j ≤ l * (l + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    have hl : 4 * k + 1 ≤ l := Nat.le_add_left _ _
    have hj : j ≤ l := Nat.le_add_right _ _
    nlinarith
  have hpow_le : q ^ (2 * (k * l)) / q ^ (l * (l + 1) / 2) ≤ (q⁻¹) ^ j := by
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _), one_mul,
      ← pow_add]
    exact pow_le_pow_right₀ hq.le hexp
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, ← pow_mul, mul_comm (k * l) 2]
  calc q ^ (2 * (k * l)) * piSym q l
      ≤ q ^ (2 * (k * l)) * (C / q ^ (l * (l + 1) / 2)) :=
        mul_le_mul_of_nonneg_left (piSym_le hq l) (pow_nonneg hq0.le _)
    _ = C * (q ^ (2 * (k * l)) / q ^ (l * (l + 1) / 2)) := by ring
    _ ≤ C * (q⁻¹) ^ j := mul_le_mul_of_nonneg_left hpow_le hC

/-- Summability of `‖(-1 : ℂ) ^ l * (q : ℂ) ^ (k * l)‖ ^ 2 * piSym q l` for `1 < q`. -/
theorem summable_neg_pow_sq_mul_piSym {q : ℝ} (hq : 1 < q) (k : ℕ) :
    Summable fun l : ℕ ↦ ‖(-1 : ℂ) ^ l * (q : ℂ) ^ (k * l)‖ ^ 2 * piSym q l :=
  (summable_pow_sq_mul_piSym hq k).congr fun l ↦ by
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Positive scaling vector `(π_sym ∘ q^k)(l) = π_sym(l) * q^{kl}` in
`WeightedL2 (piSym_pos hq)`. -/
def symScaleVecPos {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piSym_pos hq) :=
  piScale (piSym_pos hq) (fun l ↦ (q : ℂ) ^ (k * l)) (summable_pow_sq_mul_piSym hq k)

theorem symScaleVecPos_def {q : ℝ} (hq : 1 < q) (k : ℕ) : symScaleVecPos hq k =
    piScale (piSym_pos hq) (fun l ↦ (q : ℂ) ^ (k * l)) (summable_pow_sq_mul_piSym hq k) := by
  unfold symScaleVecPos; rfl

@[simp, grind =]
theorem symScaleVecPos_apply {q : ℝ} (hq : 1 < q) (k l : ℕ) :
    symScaleVecPos hq k l = (piSym q l : ℂ) * (q : ℂ) ^ (k * l) :=
  piScale_apply (piSym_pos hq) _ _ l

theorem symScaleVecPos_zero {q : ℝ} (hq : 1 < q) :
    symScaleVecPos hq 0 = piVec (piSym_pos hq) (summable_piSym hq) := by ext l; simp

/-- Alternating scaling vector `(π_sym ∘ (-q^k))(l) = π_sym(l) * (-1)^l * q^{kl}` in
`WeightedL2 (piSym_pos hq)`. -/
def symScaleVecNeg {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piSym_pos hq) :=
  piScale (piSym_pos hq) (fun l ↦ (-1 : ℂ) ^ l * (q : ℂ) ^ (k * l))
    (summable_neg_pow_sq_mul_piSym hq k)

theorem symScaleVecNeg_def {q : ℝ} (hq : 1 < q) (k : ℕ) :
    symScaleVecNeg hq k = piScale (piSym_pos hq) (fun l ↦ (-1 : ℂ) ^ l * (q : ℂ) ^ (k * l))
      (summable_neg_pow_sq_mul_piSym hq k) := by unfold symScaleVecNeg; rfl

@[simp, grind =]
theorem symScaleVecNeg_apply {q : ℝ} (hq : 1 < q) (k l : ℕ) :
    symScaleVecNeg hq k l = (piSym q l : ℂ) * ((-1 : ℂ) ^ l * (q : ℂ) ^ (k * l)) :=
  piScale_apply (piSym_pos hq) _ _ l

theorem symScaleVecNeg_apply_neg_pow {q : ℝ} (hq : 1 < q) (k l : ℕ) :
    symScaleVecNeg hq k l = (piSym q l : ℂ) * (-(q : ℂ) ^ k) ^ l := by
  rw [symScaleVecNeg_apply, pow_mul, ← mul_pow, neg_one_mul]

private lemma poly_eq_zero_of_eval_qpow {q : ℝ} (hq : 1 < q) (P : Polynomial ℂ)
    (hroot : ∀ l : ℕ, P.eval ((q : ℂ) ^ l) = 0) : P = 0 := by
  have hinj : Function.Injective (fun l : ℕ ↦ (q : ℂ) ^ l) := fun a b hab ↦ by
    have hnorm := congrArg norm hab
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hq).le] at hnorm
    exact StrictMono.injective (fun _ _ h ↦ pow_lt_pow_right₀ hq h) hnorm
  by_contra hne
  have hsub : (Finset.range (P.natDegree + 1)).image (fun l : ℕ ↦ (q : ℂ) ^ l) ⊆
      P.roots.toFinset := fun z hz ↦ by
    rw [Finset.mem_image] at hz; obtain ⟨l, _, rfl⟩ := hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]; exact hroot l
  have hle := Polynomial.card_roots' P
  have hcard := (Finset.card_range _).symm.trans_le
    ((Finset.card_image_of_injective _ hinj).symm.trans_le
      ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)))
  omega

private lemma linearIndependent_symScale_eps {q ε : ℝ} (hq : 1 < q) (hε : ε ≠ 0)
    (v : ℕ → WeightedL2 (piSym_pos hq))
    (hv : ∀ k l, v k l = (piSym q l : ℂ) * (ε : ℂ) ^ l * (q : ℂ) ^ (k * l)) :
    LinearIndependent ℂ v := by
  rw [linearIndependent_iff']; intro s c hsum
  let P : Polynomial ℂ := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i
  have hP0 : P = 0 := poly_eq_zero_of_eval_qpow hq P fun l ↦ by
    have hpt := congrFun (congrArg DFunLike.coe hsum) l
    simp only [WeightedL2.sum_apply, WeightedL2.smul_apply, hv, WeightedL2.zero_apply] at hpt
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hfac : (piSym q l : ℂ) * (ε : ℂ) ^ l ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (piSym_ne_zero hq l))
      (pow_ne_zero l (Complex.ofReal_ne_zero.mpr hε))
    refine mul_left_cancel₀ hfac ?_; rw [mul_zero, ← hpt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm l i]; ring
  intro i hi
  simpa [P, Polynomial.coeff_sum, Polynomial.coeff_C_mul_X_pow, hi] using
    congrArg (fun Q : Polynomial ℂ ↦ Q.coeff i) hP0

/-- The family `(symScaleVecPos hq k)_{k ∈ ℕ}` is linearly independent over `ℂ`. -/
theorem linearIndependent_symScaleVecPos {q : ℝ} (hq : 1 < q) :
    LinearIndependent ℂ (symScaleVecPos hq) :=
  linearIndependent_symScale_eps (ε := 1) hq one_ne_zero _ fun k l ↦ by simp

/-- The family `(symScaleVecNeg hq k)_{k ∈ ℕ}` is linearly independent over `ℂ`. -/
theorem linearIndependent_symScaleVecNeg {q : ℝ} (hq : 1 < q) :
    LinearIndependent ℂ (symScaleVecNeg hq) :=
  linearIndependent_symScale_eps (ε := -1) hq (by norm_num) _ fun k l ↦ by
    simp [mul_assoc]

/-- Off-diagonal coupling coefficient `-q^{-i} + (1 - q^{-1}) + q^{-1} q^i` for `symScaleVecPos`. -/
def symStepPos (q : ℝ) (i : ℕ) : ℝ := -q ^ (-(i : ℤ)) + (1 - q⁻¹) + q⁻¹ * q ^ i

theorem symStepPos_def (q : ℝ) (i : ℕ) :
    symStepPos q i = -q ^ (-(i : ℤ)) + (1 - q⁻¹) + q⁻¹ * q ^ i := by unfold symStepPos; rfl

/-- Off-diagonal coupling coefficient `q^{-i} + (1 - q^{-1}) - q^{-1} q^i` for `symScaleVecNeg`. -/
def symStepNeg (q : ℝ) (i : ℕ) : ℝ := q ^ (-(i : ℤ)) + (1 - q⁻¹) - q⁻¹ * q ^ i

theorem symStepNeg_def (q : ℝ) (i : ℕ) :
    symStepNeg q i = q ^ (-(i : ℤ)) + (1 - q⁻¹) - q⁻¹ * q ^ i := by unfold symStepNeg; rfl

private lemma symStepPos_one {q : ℝ} (hq : q ≠ 0) : symStepPos q 1 = 2 * (1 - q⁻¹) := by
  rw [symStepPos_def, Nat.cast_one, zpow_neg_one, pow_one, inv_mul_cancel₀ hq]; ring

private lemma symStepNeg_one {q : ℝ} (hq : q ≠ 0) : symStepNeg q 1 = 0 := by
  rw [symStepNeg_def, Nat.cast_one, zpow_neg_one, pow_one, inv_mul_cancel₀ hq]; ring

private lemma sum_transSym_mul_eps_qpow {q ε : ℝ} (hq : q ≠ 0) (hε : ε ^ 2 = 1) (i l : ℕ) :
    ∑ j ∈ Finset.range (l + 2), transSym q l j * (ε ^ j * q ^ (i * j)) =
      ε * q ^ (-(i : ℤ)) * (ε ^ l * q ^ (i * l)) +
        (-ε * q ^ (-(i : ℤ)) + (1 - q⁻¹) + q⁻¹ * ε * q ^ i) *
          (q ^ (-(l : ℤ)) * (ε ^ l * q ^ (i * l))) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  cases l with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, transSym_self, transSym_succ_right,
      Nat.cast_zero, neg_zero, zpow_zero, zero_sub, zpow_neg_one, pow_zero, mul_zero, mul_one,
      pow_one]; ring
  | succ r =>
    rw [Finset.sum_range_succ]
    have hz : ∑ j ∈ Finset.range r, transSym q (r + 1) j * (ε ^ j * q ^ (i * j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [transSym_eq_zero_of_succ_lt q (by have := Finset.mem_range.mp hj; omega), zero_mul]
    have hε_prev : ε ^ r = ε * ε ^ (r + 1) := by
      calc ε ^ r = 1 * ε ^ r := (one_mul _).symm
        _ = ε ^ 2 * ε ^ r := by rw [hε]
        _ = ε * ε ^ (r + 1) := by rw [pow_succ]; ring
    have hε_next : ε ^ (r + 1 + 1) = ε * ε ^ (r + 1) := by rw [pow_succ]; ring
    have hq_prev : q ^ (i * r) = q ^ (-(i : ℤ)) * q ^ (i * (r + 1)) := by
      rw [← zpow_natCast q (i * r), ← zpow_natCast q (i * (r + 1)), ← zpow_add₀ hq]
      congr 1; push_cast; ring
    have hq_next : q ^ (i * (r + 1 + 1)) = q ^ i * q ^ (i * (r + 1)) := by
      rw [← pow_add]; congr 1; ring
    have hz_sub : q ^ (-((r + 1 : ℕ) : ℤ) - 1) = q⁻¹ * q ^ (-((r + 1 : ℕ) : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ hq, zpow_neg_one, mul_comm]
    rw [hz, zero_add, transSym_succ_left, transSym_self, transSym_succ_right,
      hε_prev, hε_next, hq_prev, hq_next, hz_sub]; ring

private lemma symOp_piScale_eps_succ {q ε : ℝ} (hq : 1 < q) (hε : ε ^ 2 = 1) (i : ℕ)
    (hg1 : Summable fun l : ℕ ↦ ‖(ε : ℂ) ^ l * (q : ℂ) ^ ((i + 1) * l)‖ ^ 2 * piSym q l)
    (hg0 : Summable fun l : ℕ ↦ ‖(ε : ℂ) ^ l * (q : ℂ) ^ (i * l)‖ ^ 2 * piSym q l) :
    let v1 := piScale (piSym_pos hq) (fun r ↦ (ε : ℂ) ^ r * (q : ℂ) ^ ((i + 1) * r)) hg1
    let v0 := piScale (piSym_pos hq) (fun r ↦ (ε : ℂ) ^ r * (q : ℂ) ^ (i * r)) hg0
    symOp hq v1 = (ε * q ^ (-((i + 1 : ℕ) : ℤ)) : ℂ) • v1 +
      ((-ε * q ^ (-((i + 1 : ℕ) : ℤ)) + (1 - q⁻¹) + q⁻¹ * ε * q ^ (i + 1) : ℝ) : ℂ) • v0 := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'; ext l
  have hrev_term : ∀ j : ℕ,
      piScale (piSym_pos hq) (fun r ↦ (ε : ℂ) ^ r * (q : ℂ) ^ ((i + 1) * r)) hg1 j *
        (transSym q j l : ℂ) =
      (piSym q l : ℂ) * ((transSym q l j * (ε ^ j * q ^ ((i + 1) * j)) : ℝ) : ℂ) := fun j ↦ by
    have hrev : (piSym q j : ℂ) * (transSym q j l : ℂ) =
        (piSym q l : ℂ) * (transSym q l j : ℂ) := by
      exact_mod_cast transSym_isReversible hq j l
    rw [piScale_apply]; push_cast
    linear_combination ((ε : ℂ) ^ j * (q : ℂ) ^ ((i + 1) * j)) * hrev
  have hfin : ∑' j : ℕ, ((transSym q l j * (ε ^ j * q ^ ((i + 1) * j)) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (l + 2), ((transSym q l j * (ε ^ j * q ^ ((i + 1) * j)) : ℝ) : ℂ) := by
    refine tsum_eq_sum fun j hj ↦ ?_; rw [Finset.mem_range, not_lt] at hj
    rw [transSym_eq_zero_of_lt_succ q (by omega), zero_mul, Complex.ofReal_zero]
  rw [symOp_apply]; simp_rw [hrev_term, tsum_mul_left]
  rw [hfin, ← Complex.ofReal_sum, sum_transSym_mul_eps_qpow hq0 hε (i + 1) l]
  have hql : q ^ (-(l : ℤ)) * (ε ^ l * q ^ ((i + 1) * l)) = ε ^ l * q ^ (i * l) := by
    rw [mul_left_comm, ← zpow_natCast q ((i + 1) * l), ← zpow_natCast q (i * l), ← zpow_add₀ hq0]
    congr 2; push_cast; ring
  rw [hql, WeightedL2.add_apply, WeightedL2.smul_apply, WeightedL2.smul_apply, piScale_apply,
    piScale_apply]; push_cast; ring

/-- Exact action of `symOp hq` on `symScaleVecPos hq 0`: stationary vector with eigenvalue `1`. -/
theorem symOp_symScaleVecPos_zero {q : ℝ} (hq : 1 < q) :
    symOp hq (symScaleVecPos hq 0) = symScaleVecPos hq 0 := by
  rw [symScaleVecPos_zero, symOp_def, markovOp_piVec]

private lemma symOp_symScaleVecPos_succ {q : ℝ} (hq : 1 < q) (i : ℕ) :
    symOp hq (symScaleVecPos hq (i + 1)) =
      (q ^ (-((i + 1 : ℕ) : ℤ)) : ℂ) • symScaleVecPos hq (i + 1) +
        (symStepPos q (i + 1) : ℂ) • symScaleVecPos hq i := by
  have hg1 : Summable fun l : ℕ ↦ ‖((1 : ℝ) : ℂ) ^ l * (q : ℂ) ^ ((i + 1) * l)‖ ^ 2 * piSym q l :=
    by simpa using summable_pow_sq_mul_piSym hq (i + 1)
  have hg0 : Summable fun l : ℕ ↦ ‖((1 : ℝ) : ℂ) ^ l * (q : ℂ) ^ (i * l)‖ ^ 2 * piSym q l := by
    simpa using summable_pow_sq_mul_piSym hq i
  have h := symOp_piScale_eps_succ hq (one_pow 2) i hg1 hg0
  have h1 : symScaleVecPos hq (i + 1) = piScale (piSym_pos hq) _ hg1 := by ext r; simp
  have h0 : symScaleVecPos hq i = piScale (piSym_pos hq) _ hg0 := by ext r; simp
  rw [← h1, ← h0] at h; simpa [symStepPos_def] using h

private lemma symOp_symScaleVecNeg_succ {q : ℝ} (hq : 1 < q) (i : ℕ) :
    symOp hq (symScaleVecNeg hq (i + 1)) =
      (-(q ^ (-((i + 1 : ℕ) : ℤ)) : ℂ)) • symScaleVecNeg hq (i + 1) +
        (symStepNeg q (i + 1) : ℂ) • symScaleVecNeg hq i := by
  have hg1 : Summable fun l : ℕ ↦
      ‖((-1 : ℝ) : ℂ) ^ l * (q : ℂ) ^ ((i + 1) * l)‖ ^ 2 * piSym q l := by
    simpa using summable_neg_pow_sq_mul_piSym hq (i + 1)
  have hg0 : Summable fun l : ℕ ↦ ‖((-1 : ℝ) : ℂ) ^ l * (q : ℂ) ^ (i * l)‖ ^ 2 * piSym q l := by
    simpa using summable_neg_pow_sq_mul_piSym hq i
  have h := symOp_piScale_eps_succ hq neg_one_sq i hg1 hg0
  have h1 : symScaleVecNeg hq (i + 1) = piScale (piSym_pos hq) _ hg1 := by ext r; simp
  have h0 : symScaleVecNeg hq i = piScale (piSym_pos hq) _ hg0 := by ext r; simp
  rw [← h1, ← h0] at h; simpa [symStepNeg_def, sub_eq_add_neg, add_assoc] using h

/-- Backwards 2-term recurrence coefficients for the `q^{-k}`-eigenvector of `symOp`. -/
def symEigenCoeffPos (q : ℝ) (k i : ℕ) : ℝ :=
  if _h : i < k then
    -(symStepPos q (i + 1) * symEigenCoeffPos q k (i + 1)) / (q ^ (-(i : ℤ)) - q ^ (-(k : ℤ)))
  else if i = k then 1 else 0
termination_by k - i
decreasing_by omega

theorem symEigenCoeffPos_self (q : ℝ) (k : ℕ) : symEigenCoeffPos q k k = 1 := by
  rw [symEigenCoeffPos]; simp

theorem symEigenCoeffPos_of_lt (q : ℝ) {k i : ℕ} (hi : k < i) : symEigenCoeffPos q k i = 0 := by
  rw [symEigenCoeffPos]; split_ifs <;> first | rfl | omega

theorem symEigenCoeffPos_recurrence {q : ℝ} (hq : 1 < q) (k i : ℕ) (hi : i < k) :
    (q ^ (-(i : ℤ)) - q ^ (-(k : ℤ))) * symEigenCoeffPos q k i +
      symStepPos q (i + 1) * symEigenCoeffPos q k (i + 1) = 0 := by
  have hden : q ^ (-(i : ℤ)) - q ^ (-(k : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (zpow_lt_zpow_right₀ hq (Int.neg_lt_neg (Int.ofNat_lt.mpr hi))).ne'
  conv_lhs => rw [symEigenCoeffPos]
  simp only [hi, ↓reduceDIte]
  field_simp [hden]
  ring

theorem symEigenCoeffPos_one_zero {q : ℝ} (hq : 1 < q) : symEigenCoeffPos q 1 0 = -2 := by
  have hrec := symEigenCoeffPos_recurrence hq 1 0 zero_lt_one
  rw [symEigenCoeffPos_self, mul_one, symStepPos_one (zero_lt_one.trans hq).ne', Nat.cast_zero,
    neg_zero, zpow_zero, Nat.cast_one, zpow_neg_one] at hrec
  apply mul_left_cancel₀ (sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hq).ne')
  linear_combination hrec

/-- Backwards 2-term recurrence coefficients for the `-q^{-k}`-eigenvector (`k ≥ 1`) of `symOp`. -/
def symEigenCoeffNeg (q : ℝ) (k i : ℕ) : ℝ :=
  if i = 0 then 0
  else if _h : i < k then
    (symStepNeg q (i + 1) * symEigenCoeffNeg q k (i + 1)) / (q ^ (-(i : ℤ)) - q ^ (-(k : ℤ)))
  else if i = k then 1 else 0
termination_by k - i
decreasing_by omega

theorem symEigenCoeffNeg_zero_right (q : ℝ) (k : ℕ) : symEigenCoeffNeg q k 0 = 0 := by
  rw [symEigenCoeffNeg]; simp

theorem symEigenCoeffNeg_self (q : ℝ) {k : ℕ} (hk : 1 ≤ k) : symEigenCoeffNeg q k k = 1 := by
  rw [symEigenCoeffNeg]; simp [show k ≠ 0 by omega]

theorem symEigenCoeffNeg_of_lt (q : ℝ) {k i : ℕ} (hi : k < i) : symEigenCoeffNeg q k i = 0 := by
  rw [symEigenCoeffNeg]; split_ifs <;> first | rfl | omega

theorem symEigenCoeffNeg_recurrence {q : ℝ} (hq : 1 < q) {k i : ℕ} (hi1 : 1 ≤ i) (hik : i < k) :
    (q ^ (-(i : ℤ)) - q ^ (-(k : ℤ))) * symEigenCoeffNeg q k i -
      symStepNeg q (i + 1) * symEigenCoeffNeg q k (i + 1) = 0 := by
  have hi0 : i ≠ 0 := by omega
  have hden : q ^ (-(i : ℤ)) - q ^ (-(k : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (zpow_lt_zpow_right₀ hq (Int.neg_lt_neg (Int.ofNat_lt.mpr hik))).ne'
  conv_lhs => rw [symEigenCoeffNeg]
  simp only [hi0, hik, ↓reduceIte, ↓reduceDIte]; field_simp [hden]; ring

/-- Explicit eigenvector `∑ i ≤ k, aᵢ (π_sym ∘ q^i)` for eigenvalue `q^{-k}` (`k : ℕ`). -/
def symEigenvectorPos {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piSym_pos hq) :=
  ∑ i ∈ Finset.range (k + 1), (symEigenCoeffPos q k i : ℂ) • symScaleVecPos hq i

theorem symEigenvectorPos_def {q : ℝ} (hq : 1 < q) (k : ℕ) : symEigenvectorPos hq k =
    ∑ i ∈ Finset.range (k + 1), (symEigenCoeffPos q k i : ℂ) • symScaleVecPos hq i := by
  unfold symEigenvectorPos; rfl

theorem symEigenvectorPos_zero {q : ℝ} (hq : 1 < q) :
    symEigenvectorPos hq 0 = piVec (piSym_pos hq) (summable_piSym hq) := by
  rw [symEigenvectorPos_def, Finset.sum_range_one, symEigenCoeffPos_self, Complex.ofReal_one,
    one_smul, symScaleVecPos_zero]

theorem symEigenvectorPos_one {q : ℝ} (hq : 1 < q) :
    symEigenvectorPos hq 1 = (-2 : ℂ) • symScaleVecPos hq 0 + symScaleVecPos hq 1 := by
  rw [symEigenvectorPos_def, Finset.sum_range_succ, Finset.sum_range_one,
    symEigenCoeffPos_one_zero hq, symEigenCoeffPos_self]; simp

theorem symEigenvectorPos_ne_zero {q : ℝ} (hq : 1 < q) (k : ℕ) :
    symEigenvectorPos hq k ≠ 0 := fun h0 ↦ by
  have hli := (linearIndependent_iff'.mp (linearIndependent_symScaleVecPos hq))
    (Finset.range (k + 1)) (fun i ↦ (symEigenCoeffPos q k i : ℂ)) h0 k
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rw [symEigenCoeffPos_self, Complex.ofReal_one] at hli; exact one_ne_zero hli

private lemma bidiag_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) (S : ℕ → V) (a lam step : ℕ → ℝ) (m : ℕ)
    (ha0 : (a 0 : ℂ) • T (S 0) = ((a 0 * lam 0 : ℝ) : ℂ) • S 0)
    (hsucc : ∀ i : ℕ, T (S (i + 1)) = (lam (i + 1) : ℂ) • S (i + 1) + (step (i + 1) : ℂ) • S i)
    (hrec : ∀ i < m + 1, (lam i - lam (m + 1)) * a i + step (i + 1) * a (i + 1) = 0) :
    T (∑ i ∈ Finset.range (m + 2), (a i : ℂ) • S i) =
      (lam (m + 1) : ℂ) • ∑ i ∈ Finset.range (m + 2), (a i : ℂ) • S i := by
  rw [map_sum, Finset.smul_sum, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
  simp only [map_smul, ha0, hsucc, smul_add, smul_smul, Finset.sum_add_distrib]; rw [← sub_eq_zero]
  have h1 : ∑ i ∈ Finset.range (m + 1), ((a (i + 1) : ℂ) * (lam (i + 1) : ℂ)) • S (i + 1) -
      ∑ i ∈ Finset.range (m + 1), ((lam (m + 1) : ℂ) * (a (i + 1) : ℂ)) • S (i + 1) =
      ∑ i ∈ Finset.range m, (((lam (i + 1) - lam (m + 1)) * a (i + 1) : ℝ) : ℂ) • S (i + 1) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, mul_comm (a (m + 1) : ℂ), sub_self,
      add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul]; congr 1; push_cast; ring
  have h2 : ∑ i ∈ Finset.range (m + 1), ((a (i + 1) : ℂ) * (step (i + 1) : ℂ)) • S i =
      ((step 1 * a 1 : ℝ) : ℂ) • S 0 +
        ∑ i ∈ Finset.range m, ((step (i + 2) * a (i + 2) : ℝ) : ℂ) • S (i + 1) := by
    rw [Finset.sum_range_succ', add_comm]; congr 1
    · push_cast; ring_nf
    · exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf
  have h0 : ((a 0 * lam 0 : ℝ) : ℂ) • S 0 - ((lam (m + 1) : ℂ) * (a 0 : ℂ)) • S 0 +
      ((step 1 * a 1 : ℝ) : ℂ) • S 0 = 0 := by
    rw [← sub_smul, ← add_smul,
      show ((a 0 * lam 0 : ℝ) : ℂ) - (lam (m + 1) : ℂ) * (a 0 : ℂ) + ((step 1 * a 1 : ℝ) : ℂ) =
        (((lam 0 - lam (m + 1)) * a 0 + step 1 * a 1 : ℝ) : ℂ) from by push_cast; ring,
      hrec 0 (Nat.succ_pos m), Complex.ofReal_zero, zero_smul]
  have hm : ∑ i ∈ Finset.range m, (((lam (i + 1) - lam (m + 1)) * a (i + 1) : ℝ) : ℂ) • S (i + 1) +
      ∑ i ∈ Finset.range m, ((step (i + 2) * a (i + 2) : ℝ) : ℂ) • S (i + 1) = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun i hi ↦ by
      rw [← add_smul, ← Complex.ofReal_add,
        hrec (i + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hi)), Complex.ofReal_zero, zero_smul]
  linear_combination (norm := abel) h1 + h2 + h0 + hm

/-- `symEigenvectorPos hq k` is an eigenvector of `symOp hq` with eigenvalue `q^{-k}`. -/
theorem symOp_apply_eigenvectorPos {q : ℝ} (hq : 1 < q) (k : ℕ) :
    symOp hq (symEigenvectorPos hq k) = (q ^ (-(k : ℤ)) : ℂ) • symEigenvectorPos hq k := by
  cases k with
  | zero =>
    rw [symEigenvectorPos_zero, Nat.cast_zero, neg_zero, zpow_zero, one_smul, symOp_def,
      markovOp_piVec]
  | succ m =>
    rw [symEigenvectorPos_def, ← Complex.ofReal_zpow]
    exact bidiag_eigenvector (symOp hq : WeightedL2 (piSym_pos hq) →ₗ[ℂ] _)
      (symScaleVecPos hq) (symEigenCoeffPos q (m + 1)) (fun i ↦ q ^ (-(i : ℤ))) (symStepPos q) m
      (by simp [symOp_symScaleVecPos_zero hq])
      (fun i ↦ by rw [Complex.ofReal_zpow]; exact symOp_symScaleVecPos_succ hq i)
      (fun i hi ↦ symEigenCoeffPos_recurrence hq (m + 1) i hi)

theorem hasEigenvector_symEigenvectorPos {q : ℝ} (hq : 1 < q) (k : ℕ) :
    HasEigenvector (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq)))
      (q ^ (-(k : ℤ)) : ℂ) (symEigenvectorPos hq k) :=
  ⟨mem_eigenspace_iff.mpr (symOp_apply_eigenvectorPos hq k), symEigenvectorPos_ne_zero hq k⟩

/-- Explicit eigenvector `∑ 1 ≤ i ≤ k, bᵢ (π_sym ∘ (-q^i))` for eigenvalue `-q^{-k}` (`k ≥ 1`). -/
def symEigenvectorNeg {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piSym_pos hq) :=
  ∑ i ∈ Finset.range (k + 1), (symEigenCoeffNeg q k i : ℂ) • symScaleVecNeg hq i

theorem symEigenvectorNeg_def {q : ℝ} (hq : 1 < q) (k : ℕ) : symEigenvectorNeg hq k =
    ∑ i ∈ Finset.range (k + 1), (symEigenCoeffNeg q k i : ℂ) • symScaleVecNeg hq i := by
  unfold symEigenvectorNeg; rfl

/-- Shifted alias `symEigenvectorNegSucc hq m = symEigenvectorNeg hq (m + 1)` (`m : ℕ`). -/
def symEigenvectorNegSucc {q : ℝ} (hq : 1 < q) (m : ℕ) : WeightedL2 (piSym_pos hq) :=
  symEigenvectorNeg hq (m + 1)

theorem symEigenvectorNegSucc_def {q : ℝ} (hq : 1 < q) (m : ℕ) :
    symEigenvectorNegSucc hq m = symEigenvectorNeg hq (m + 1) := by
  unfold symEigenvectorNegSucc; rfl

theorem symEigenvectorNeg_one {q : ℝ} (hq : 1 < q) :
    symEigenvectorNeg hq 1 = symScaleVecNeg hq 1 := by
  rw [symEigenvectorNeg_def, Finset.sum_range_succ, Finset.sum_range_one,
    symEigenCoeffNeg_zero_right, symEigenCoeffNeg_self q le_rfl]; simp

theorem symEigenvectorNeg_ne_zero {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    symEigenvectorNeg hq k ≠ 0 := fun h0 ↦ by
  have hli := (linearIndependent_iff'.mp (linearIndependent_symScaleVecNeg hq))
    (Finset.range (k + 1)) (fun i ↦ (symEigenCoeffNeg q k i : ℂ)) h0 k
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rw [symEigenCoeffNeg_self q hk, Complex.ofReal_one] at hli; exact one_ne_zero hli

/-- For `1 ≤ k`, `symEigenvectorNeg hq k` is an eigenvector of `symOp hq` with eigenvalue
`-q^{-k}`. -/
theorem symOp_apply_eigenvectorNeg {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    symOp hq (symEigenvectorNeg hq k) = (-(q ^ (-(k : ℤ)) : ℂ)) • symEigenvectorNeg hq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [symEigenvectorNeg_def, ← Complex.ofReal_zpow, ← Complex.ofReal_neg]
  exact bidiag_eigenvector (symOp hq : WeightedL2 (piSym_pos hq) →ₗ[ℂ] _)
    (symScaleVecNeg hq) (symEigenCoeffNeg q (m + 1)) (fun i ↦ -(q ^ (-(i : ℤ)))) (symStepNeg q) m
    (by simp [symEigenCoeffNeg_zero_right])
    (fun i ↦ by rw [Complex.ofReal_neg, Complex.ofReal_zpow]; exact symOp_symScaleVecNeg_succ hq i)
    (fun i hi ↦ by
      cases i with
      | zero => simp [symEigenCoeffNeg_zero_right, symStepNeg_one (zero_lt_one.trans hq).ne']
      | succ r => linear_combination -(symEigenCoeffNeg_recurrence hq (Nat.succ_pos r) hi))

theorem hasEigenvector_symEigenvectorNeg {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    HasEigenvector (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq)))
      (-(q ^ (-(k : ℤ)) : ℂ)) (symEigenvectorNeg hq k) :=
  ⟨mem_eigenspace_iff.mpr (symOp_apply_eigenvectorNeg hq hk), symEigenvectorNeg_ne_zero hq hk⟩

private lemma span_triangular_Ici {V : Type*} [AddCommGroup V] [Module ℂ V] (a₀ : ℕ) (S E : ℕ → V)
    (hE_mem : ∀ k, a₀ ≤ k → E k ∈ Submodule.span ℂ (S '' Set.Icc a₀ k))
    (hS_sub : ∀ k, a₀ ≤ k → S k - E k ∈ Submodule.span ℂ (S '' Set.Ico a₀ k)) :
    Submodule.span ℂ (E '' Set.Ici a₀) = Submodule.span ℂ (S '' Set.Ici a₀) := by
  have hIcc : ∀ k : ℕ,
      Submodule.span ℂ (E '' Set.Icc a₀ k) = Submodule.span ℂ (S '' Set.Icc a₀ k) := fun k ↦ by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, hj, rfl⟩
      exact Submodule.span_mono (Set.image_mono (Set.Icc_subset_Icc_right hj.2)) (hE_mem j hj.1)
    · rintro _ ⟨j, hj, rfl⟩; rw [SetLike.mem_coe]
      induction j using Nat.strong_induction_on with
      | ind r ih =>
        have hsub : Submodule.span ℂ (S '' Set.Ico a₀ r) ≤ Submodule.span ℂ (E '' Set.Icc a₀ k) :=
          Submodule.span_le.mpr fun _ ⟨i, hi, hEq⟩ ↦ hEq ▸ ih i hi.2 ⟨hi.1, hi.2.le.trans hj.2⟩
        rw [show S r = E r + (S r - E r) by abel]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨r, hj, rfl⟩) (hsub (hS_sub r hj.1))
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, hk, rfl⟩
    refine Submodule.span_mono (Set.image_mono (s := Set.Icc a₀ k) fun _ hx ↦ hx.1) ?_
    rw [← hIcc k]; exact Submodule.subset_span ⟨k, ⟨hk, le_rfl⟩, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    refine Submodule.span_mono (Set.image_mono (s := Set.Icc a₀ k) fun _ hx ↦ hx.1) ?_
    rw [hIcc k]; exact Submodule.subset_span ⟨k, ⟨hk, le_rfl⟩, rfl⟩

/-- Triangular span equality for `symEigenvectorPos` and `symScaleVecPos`. -/
theorem span_symEigenvectorPos_eq_span_symScaleVecPos {q : ℝ} (hq : 1 < q) :
    Submodule.span ℂ (Set.range (symEigenvectorPos hq)) =
      Submodule.span ℂ (Set.range (symScaleVecPos hq)) := by
  have h := span_triangular_Ici 0 (symScaleVecPos hq) (symEigenvectorPos hq)
    (fun k _ ↦ by
      rw [symEigenvectorPos_def]
      exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨i, ⟨Nat.zero_le i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)⟩, rfl⟩))
    (fun k _ ↦ by
      rw [show symScaleVecPos hq k - symEigenvectorPos hq k =
          -∑ i ∈ Finset.range k, (symEigenCoeffPos q k i : ℂ) • symScaleVecPos hq i by
        rw [symEigenvectorPos_def, Finset.sum_range_succ, symEigenCoeffPos_self,
          Complex.ofReal_one, one_smul]; abel]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, ⟨Nat.zero_le i, Finset.mem_range.mp hi⟩, rfl⟩)))
  simpa [Set.Ici_zero_eq_univ] using h

/-- Triangular span equality for `{symEigenvectorNeg hq k | k ≥ 1}` and
`{symScaleVecNeg hq k | k ≥ 1}`. -/
theorem span_symEigenvectorNeg_eq_span_symScaleVecNeg {q : ℝ} (hq : 1 < q) :
    Submodule.span ℂ (symEigenvectorNeg hq '' Set.Ici 1) =
      Submodule.span ℂ (symScaleVecNeg hq '' Set.Ici 1) :=
  span_triangular_Ici 1 (symScaleVecNeg hq) (symEigenvectorNeg hq)
    (fun k _ ↦ by
      rw [symEigenvectorNeg_def, Finset.sum_range_succ' _ k, symEigenCoeffNeg_zero_right,
        Complex.ofReal_zero, zero_smul, add_zero]
      exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i + 1, ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩, rfl⟩))
    (fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [show symScaleVecNeg hq (m + 1) - symEigenvectorNeg hq (m + 1) =
          -∑ i ∈ Finset.range m,
            (symEigenCoeffNeg q (m + 1) (i + 1) : ℂ) • symScaleVecNeg hq (i + 1) by
        rw [symEigenvectorNeg_def, Finset.sum_range_succ, symEigenCoeffNeg_self q hk,
          Complex.ofReal_one, one_smul, Finset.sum_range_succ' _ m, symEigenCoeffNeg_zero_right,
          Complex.ofReal_zero, zero_smul, add_zero]; abel]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span
          ⟨i + 1, ⟨Nat.succ_pos i, Nat.succ_lt_succ (Finset.mem_range.mp hi)⟩, rfl⟩)))

/-- Any eigenvector of `symOp hq` vanishing at `0` vanishes identically. -/
theorem eq_zero_of_symOp_eigenvector_apply_zero {q : ℝ} (hq : 1 < q) {μ : ℂ}
    {v : WeightedL2 (piSym_pos hq)} (hv : symOp hq v = μ • v) (hv0 : v 0 = 0) : v = 0 := by
  refine WeightedL2.ext_apply fun i ↦ ?_; rw [WeightedL2.zero_apply]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact hv0
    | succ k =>
      have hk := congrFun (congrArg DFunLike.coe hv) k
      rw [symOp_apply, WeightedL2.smul_apply, ih k (Nat.lt_succ_self k), mul_zero,
        tsum_eq_sum (s := Finset.range (k + 2)) fun j hj ↦ by
          rw [Finset.mem_range, not_lt] at hj
          rw [transSym_eq_zero_of_succ_lt q (by omega), Complex.ofReal_zero, mul_zero],
        Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦
          by rw [ih j (Finset.mem_range.mp hj), zero_mul], zero_add] at hk
      exact (mul_eq_zero.mp hk).resolve_right
        (Complex.ofReal_ne_zero.mpr (transSym_succ_left_pos hq k).ne')

/-- Every eigenspace of `symOp hq` has dimension at most `1`: any `v` with `symOp hq v = μ • v`
is a scalar multiple of any nonzero `w` with `symOp hq w = μ • w`. -/
theorem eigenspace_symOp_subsingleton_or_dim_one {q : ℝ} (hq : 1 < q) (μ : ℂ)
    {v w : WeightedL2 (piSym_pos hq)} (hv : symOp hq v = μ • v) (hw : symOp hq w = μ • w)
    (hw_ne : w ≠ 0) : v = (v 0 / w 0) • w := by
  have hw0 : w 0 ≠ 0 := fun h0 ↦ hw_ne (eq_zero_of_symOp_eigenvector_apply_zero hq hw h0)
  refine sub_eq_zero.mp (eq_zero_of_symOp_eigenvector_apply_zero hq
    (by rw [map_sub, map_smul, hv, hw, smul_sub, smul_comm])
    (by rw [WeightedL2.sub_apply, WeightedL2.smul_apply, div_mul_cancel₀ _ hw0, sub_self]))

theorem finrank_eigenspace_symOp_le_one {q : ℝ} (hq : 1 < q) (μ : ℂ) :
    Module.finrank ℂ (eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq))) μ) ≤ 1 := by
  let ev : eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq))) μ →ₗ[ℂ] ℂ :=
    { toFun v := (v : WeightedL2 (piSym_pos hq)) 0
      map_add' _ _ := WeightedL2.add_apply _ _ 0
      map_smul' _ _ := WeightedL2.smul_apply _ _ 0 }
  refine (LinearMap.finrank_le_finrank_of_injective (f := ev) ?_).trans_eq (by simp)
  rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0; ext i
  rw [mem_eigenspace_iff] at hv; simp [eq_zero_of_symOp_eigenvector_apply_zero hq hv h0]

theorem eigenspace_symOp_pos_eq_span {q : ℝ} (hq : 1 < q) (k : ℕ) :
    eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq))) (q ^ (-(k : ℤ)) : ℂ) =
      ℂ ∙ symEigenvectorPos hq k := by
  refine le_antisymm (fun v hv ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hasEigenvector_symEigenvectorPos hq k).1)
  rw [eigenspace_symOp_subsingleton_or_dim_one hq _ (mem_eigenspace_iff.mp hv)
    (symOp_apply_eigenvectorPos hq k) (symEigenvectorPos_ne_zero hq k)]
  exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

theorem eigenspace_symOp_neg_eq_span {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq))) (-(q ^ (-(k : ℤ)) : ℂ)) =
      ℂ ∙ symEigenvectorNeg hq k := by
  refine le_antisymm (fun v hv ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hasEigenvector_symEigenvectorNeg hq hk).1)
  rw [eigenspace_symOp_subsingleton_or_dim_one hq _ (mem_eigenspace_iff.mp hv)
    (symOp_apply_eigenvectorNeg hq hk) (symEigenvectorNeg_ne_zero hq hk)]
  exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

end SymEigenvectors

/-! ### Section 3: Spectral Decomposition, Eigenbasis, and `thm:sym_spec` -/

section SymSpectral

private lemma sym_inner_scaleVecPos_eq_tsum {q : ℝ} (hq : 1 < q)
    (v : WeightedL2 (piSym_pos hq)) (k : ℕ) :
    ⟪symScaleVecPos hq k, v⟫_ℂ = ∑' l : ℕ, v l * (q ^ k : ℂ) ^ l := by
  rw [WeightedL2.inner_eq_tsum]
  refine tsum_congr fun l ↦ ?_
  rw [symScaleVecPos_apply, map_mul, starRingEnd_apply, RCLike.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_pow, Complex.conj_ofReal, Complex.ofReal_pow, pow_mul]
  field_simp [Complex.ofReal_ne_zero.mpr (piSym_ne_zero hq l)]

private lemma sym_inner_scaleVecNeg_eq_tsum {q : ℝ} (hq : 1 < q)
    (v : WeightedL2 (piSym_pos hq)) (k : ℕ) :
    ⟪symScaleVecNeg hq k, v⟫_ℂ = ∑' l : ℕ, v l * (-1 : ℂ) ^ l * (q ^ k : ℂ) ^ l := by
  rw [WeightedL2.inner_eq_tsum]
  refine tsum_congr fun l ↦ ?_
  rw [symScaleVecNeg_apply, map_mul, map_mul, starRingEnd_apply, RCLike.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_pow, Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_pow,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, pow_mul, mul_assoc,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (piSym_ne_zero hq l))]
  ring

private lemma summable_sym_mul_pow {q : ℝ} (hq : 1 < q) (v : WeightedL2 (piSym_pos hq)) (k : ℕ) :
    Summable fun l : ℕ ↦ v l * (q ^ k : ℂ) ^ l := by
  refine (WeightedL2.summable_mul_conj_div v (symScaleVecPos hq k)).congr fun l ↦ ?_
  rw [symScaleVecPos_apply, map_mul, starRingEnd_apply, RCLike.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_pow, Complex.conj_ofReal, Complex.ofReal_pow, pow_mul,
    mul_comm (piSym q l : ℂ), ← mul_assoc, mul_div_assoc,
    div_self (Complex.ofReal_ne_zero.mpr (piSym_ne_zero hq l)), mul_one]

private lemma summable_sym_mul_neg_pow {q : ℝ} (hq : 1 < q) (v : WeightedL2 (piSym_pos hq))
    (k : ℕ) : Summable fun l : ℕ ↦ v l * (-1 : ℂ) ^ l * (q ^ k : ℂ) ^ l := by
  refine (WeightedL2.summable_mul_conj_div v (symScaleVecNeg hq k)).congr fun l ↦ ?_
  rw [symScaleVecNeg_apply, map_mul, map_mul, starRingEnd_apply, RCLike.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_pow, Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_pow,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, pow_mul]
  field_simp [Complex.ofReal_ne_zero.mpr (piSym_ne_zero hq l)]

private lemma pow_le_const_inv_piSym {q : ℝ} (hq : 1 < q) (l : ℕ) :
    q ^ (l * (l + 1) / 2) ≤ (alphaQ q / etaInf q) * (piSym q l)⁻¹ := by
  set C := alphaQ q / etaInf q
  have hC : 0 < C := div_pos (alphaQ_pos hq) (etaInf_pos hq)
  have hinv : q ^ (l * (l + 1) / 2) / C ≤ (piSym q l)⁻¹ := by
    simpa only [inv_div] using inv_anti₀ (piSym_pos hq l) (piSym_le hq l)
  calc q ^ (l * (l + 1) / 2) = C * (q ^ (l * (l + 1) / 2) / C) := (mul_div_cancel₀ _ hC.ne').symm
    _ ≤ C * (piSym q l)⁻¹ := mul_le_mul_of_nonneg_left hinv hC.le

private lemma sym_l2_even_summable {q : ℝ} (hq : 1 < q) (v : WeightedL2 (piSym_pos hq)) :
    Summable fun i : ℕ ↦ ‖v (2 * i)‖ ^ 2 * (q ^ 2) ^ ((i : ℝ) ^ 2 + (1 / 2 : ℝ) * (i : ℝ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    ((v.summable_norm_sq_div.comp_injective (mul_right_injective₀ two_ne_zero)).mul_left
      (alphaQ q / etaInf q))
  have heven : (2 * i) * (2 * i + 1) / 2 = 2 * i * i + i := by
    rw [show (2 * i) * (2 * i + 1) = 2 * (2 * i * i + i) by ring, Nat.mul_div_cancel_left _ two_pos]
  have heq : (q ^ 2) ^ ((i : ℝ) ^ 2 + (1 / 2 : ℝ) * (i : ℝ)) = q ^ ((2 * i) * (2 * i + 1) / 2) := by
    rw [heven, ← Real.rpow_natCast q (2 * i * i + i), ← Real.rpow_two q, ← Real.rpow_mul hq0.le]
    congr 1; push_cast; ring
  have hmul := mul_le_mul_of_nonneg_left (heq.le.trans (pow_le_const_inv_piSym hq (2 * i)))
    (sq_nonneg ‖v (2 * i)‖)
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_left_comm, mul_assoc] using hmul

private lemma sym_l2_odd_summable {q : ℝ} (hq : 1 < q) (v : WeightedL2 (piSym_pos hq)) :
    Summable fun i : ℕ ↦
      ‖v (2 * i + 1) * (q ^ 2 : ℂ) ^ i‖ ^ 2 *
        (q ^ 2) ^ ((i : ℝ) ^ 2 + (-1 / 2 : ℝ) * (i : ℝ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    ((v.summable_norm_sq_div.comp_injective
      (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega)).mul_left
      (q⁻¹ * (alphaQ q / etaInf q)))
  have hodd : (2 * i + 1) * (2 * i + 1 + 1) / 2 = 2 * i * i + 3 * i + 1 := by
    rw [show (2 * i + 1) * (2 * i + 1 + 1) = 2 * (2 * i * i + 3 * i + 1) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  have hnorm : ‖v (2 * i + 1) * (q ^ 2 : ℂ) ^ i‖ ^ 2 = ‖v (2 * i + 1)‖ ^ 2 * q ^ (4 * i) := by
    rw [norm_mul, norm_pow, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hq0.le 2), mul_pow, ← pow_mul, ← pow_mul]
    congr 2; ring
  have hexp : q ^ (4 * i) * (q ^ 2) ^ ((i : ℝ) ^ 2 + (-1 / 2 : ℝ) * (i : ℝ)) =
      q⁻¹ * q ^ ((2 * i + 1) * (2 * i + 1 + 1) / 2) := by
    rw [hodd, ← Real.rpow_natCast q (4 * i), ← Real.rpow_natCast q (2 * i * i + 3 * i + 1),
      ← Real.rpow_two q, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0, ← Real.rpow_neg_one,
      ← Real.rpow_add hq0]
    congr 1; push_cast; ring
  rw [hnorm, mul_assoc, hexp]
  calc ‖v (2 * i + 1)‖ ^ 2 * (q⁻¹ * q ^ ((2 * i + 1) * (2 * i + 1 + 1) / 2))
      ≤ ‖v (2 * i + 1)‖ ^ 2 * (q⁻¹ * ((alphaQ q / etaInf q) * (piSym q (2 * i + 1))⁻¹)) := by
        gcongr; exact pow_le_const_inv_piSym hq (2 * i + 1)
    _ = q⁻¹ * (alphaQ q / etaInf q) * (‖v (2 * i + 1)‖ ^ 2 / piSym q (2 * i + 1)) := by
        rw [div_eq_mul_inv]; ring

private lemma tsum_even_add_odd_complex (f : ℕ → ℂ) (hf : Summable f) :
    (∑' i : ℕ, f (2 * i)) + ∑' i : ℕ, f (2 * i + 1) = ∑' l : ℕ, f l :=
  ((hf.comp_injective (mul_right_injective₀ two_ne_zero)).hasSum.even_add_odd
    (hf.comp_injective (fun _ _ h ↦ by omega)).hasSum).tsum_eq.symm

private lemma sym_even_odd_tsum_zero {q : ℝ} (hq : 1 < q) (v : WeightedL2 (piSym_pos hq))
    (k : ℕ) (hp : ⟪symScaleVecPos hq k, v⟫_ℂ = 0)
    (hn : ⟪symScaleVecNeg hq k, v⟫_ℂ = 0) :
    (∑' i : ℕ, v (2 * i) * ((q ^ 2 : ℂ) ^ k) ^ i = 0) ∧
      (∑' i : ℕ, v (2 * i + 1) * ((q ^ 2 : ℂ) ^ k) ^ i = 0) := by
  have hpe : ∀ i : ℕ, (q ^ k : ℂ) ^ (2 * i) = ((q ^ 2 : ℂ) ^ k) ^ i := fun i ↦ by
    rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hpo : ∀ i : ℕ, (q ^ k : ℂ) ^ (2 * i + 1) = (q ^ k : ℂ) * ((q ^ 2 : ℂ) ^ k) ^ i :=
    fun i ↦ by rw [pow_succ', ← hpe i]
  have hne : ∀ i : ℕ, (-1 : ℂ) ^ (2 * i) = 1 := fun i ↦ by rw [pow_mul, neg_one_sq, one_pow]
  let E : ℂ := ∑' i : ℕ, v (2 * i) * ((q ^ 2 : ℂ) ^ k) ^ i
  let O : ℂ := ∑' i : ℕ, v (2 * i + 1) * ((q ^ 2 : ℂ) ^ k) ^ i
  have hsplit_p : E + (q ^ k : ℂ) * O = 0 := by
    have hp0 := tsum_even_add_odd_complex (fun l ↦ v l * (q ^ k : ℂ) ^ l)
      (summable_sym_mul_pow hq v k)
    rw [← sym_inner_scaleVecPos_eq_tsum hq v k, hp] at hp0
    have h1 : ∑' i : ℕ, v (2 * i) * (q ^ k : ℂ) ^ (2 * i) = E :=
      tsum_congr fun i ↦ by rw [hpe]
    have h2 : ∑' i : ℕ, v (2 * i + 1) * (q ^ k : ℂ) ^ (2 * i + 1) = (q ^ k : ℂ) * O := by
      rw [← tsum_mul_left]; exact tsum_congr fun i ↦ by rw [hpo]; ring
    rwa [h1, h2] at hp0
  have hsplit_n : E - (q ^ k : ℂ) * O = 0 := by
    have hn0 := tsum_even_add_odd_complex (fun l ↦ v l * (-1 : ℂ) ^ l * (q ^ k : ℂ) ^ l)
      (summable_sym_mul_neg_pow hq v k)
    rw [← sym_inner_scaleVecNeg_eq_tsum hq v k, hn] at hn0
    have h1 : ∑' i : ℕ, v (2 * i) * (-1 : ℂ) ^ (2 * i) * (q ^ k : ℂ) ^ (2 * i) = E :=
      tsum_congr fun i ↦ by rw [hne, mul_one, hpe]
    have h2 : ∑' i : ℕ, v (2 * i + 1) * (-1 : ℂ) ^ (2 * i + 1) * (q ^ k : ℂ) ^ (2 * i + 1) =
        -((q ^ k : ℂ) * O) := by
      have hc : ∑' i : ℕ, v (2 * i + 1) * (-1 : ℂ) ^ (2 * i + 1) * (q ^ k : ℂ) ^ (2 * i + 1) =
          ∑' i : ℕ, -((q ^ k : ℂ) * (v (2 * i + 1) * ((q ^ 2 : ℂ) ^ k) ^ i)) :=
        tsum_congr fun i ↦ by rw [pow_succ, hne i, one_mul, hpo]; ring
      rw [hc, tsum_neg, tsum_mul_left]
    rw [h1, h2, ← sub_eq_add_neg] at hn0; exact hn0
  have hqk_ne : (q ^ k : ℂ) ≠ 0 :=
    pow_ne_zero k (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne')
  exact ⟨by linear_combination (hsplit_p + hsplit_n) / 2,
    (mul_eq_zero.mp (by linear_combination (hsplit_p - hsplit_n) / 2)).resolve_left hqk_ne⟩

/-- Orthogonality to `π_sym` and `{π_sym ∘ (±q^k) | k ≥ 1}` forces `v = 0`, proved via
`key_lemma_seq` with base `q^2` and parameters `m = -1/2` (odd indices) and `m = 1/2` (even
indices). -/
theorem eq_zero_of_inner_symScaleVec_eq_zero {q : ℝ} (hq : 1 < q)
    {v : WeightedL2 (piSym_pos hq)} (h0 : ⟪symScaleVecPos hq 0, v⟫_ℂ = 0)
    (hpos : ∀ k : ℕ, 1 ≤ k → ⟪symScaleVecPos hq k, v⟫_ℂ = 0)
    (hneg : ∀ k : ℕ, 1 ≤ k → ⟪symScaleVecNeg hq k, v⟫_ℂ = 0) : v = 0 := by
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  have hsum0 : ∑' l : ℕ, v l = 0 := by
    have hs := sym_inner_scaleVecPos_eq_tsum hq v 0
    simp only [pow_zero, mul_one, one_pow] at hs; rwa [← hs]
  have heven_odd_zero : ∀ k : ℕ, 1 ≤ k →
      (∑' i : ℕ, v (2 * i) * ((q ^ 2 : ℂ) ^ k) ^ i = 0) ∧
      (∑' i : ℕ, v (2 * i + 1) * ((q ^ 2 : ℂ) ^ k) ^ i = 0) := fun k hk ↦
    sym_even_odd_tsum_zero hq v k (hpos k hk) (hneg k hk)
  have hodd_zero : ∀ i : ℕ, v (2 * i + 1) = 0 := fun i ↦ by
    have hμ := key_lemma_seq hq2 (by norm_num : (-1 : ℝ) < -1 / 2) (sym_l2_odd_summable hq v)
      fun m ↦ by
        rw [← (heven_odd_zero (m + 1) (Nat.succ_pos m)).2]
        refine tsum_congr fun j ↦ ?_
        push_cast; rw [pow_succ', mul_pow, mul_assoc]; congr 1; ring
    exact (mul_eq_zero.mp (hμ i)).resolve_right
      (pow_ne_zero i (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne')))
  have heven0 : ∑' i : ℕ, v (2 * i) = 0 := by
    have hsplit0 := tsum_even_add_odd_complex (fun l ↦ v l)
      (summable_of_weightedL2 (summable_piSym hq) v)
    rw [hsum0, show ∑' i : ℕ, v (2 * i + 1) = 0 by simp [hodd_zero], add_zero] at hsplit0
    exact hsplit0
  have heven_zero : ∀ i : ℕ, v (2 * i) = 0 :=
    key_lemma_seq hq2 (by norm_num : (-1 : ℝ) < 1 / 2) (sym_l2_even_summable hq v) fun k ↦ by
      cases k with
      | zero => simpa using heven0
      | succ m => simpa only [Complex.ofReal_pow] using (heven_odd_zero (m + 1) (Nat.succ_pos m)).1
  ext l; rw [WeightedL2.zero_apply]
  rcases Nat.even_or_odd' l with ⟨i, rfl | rfl⟩
  · exact heven_zero i
  · exact hodd_zero i

/-- Indexing map of the orthonormal eigenbasis of `WeightedL2 (piSym_pos hq)`:
`0 ↦ symEigenvectorPos 0`, `2 * m + 1 ↦ symEigenvectorPos (m + 1)`, and
`2 * m + 2 ↦ symEigenvectorNeg (m + 1)`. -/
def symRawEigenvec {q : ℝ} (hq : 1 < q) : ℕ → WeightedL2 (piSym_pos hq)
  | 0 => symEigenvectorPos hq 0
  | n + 1 =>
    if n % 2 = 0 then symEigenvectorPos hq (n / 2 + 1) else symEigenvectorNeg hq (n / 2 + 1)

/-- Eigenvalue associated with `symRawEigenvec hq n`: `1`, `q^{-(m+1)}`, or `-q^{-(m+1)}`. -/
def symEigenvalue {q : ℝ} (_hq : 1 < q) : ℕ → ℝ
  | 0 => 1
  | n + 1 => if n % 2 = 0 then q ^ (-((n / 2 + 1 : ℕ) : ℤ)) else -(q ^ (-((n / 2 + 1 : ℕ) : ℤ)))

theorem symRawEigenvec_zero {q : ℝ} (hq : 1 < q) :
    symRawEigenvec hq 0 = symEigenvectorPos hq 0 := by unfold symRawEigenvec; rfl

theorem symRawEigenvec_two_mul_add_one {q : ℝ} (hq : 1 < q) (m : ℕ) :
    symRawEigenvec hq (2 * m + 1) = symEigenvectorPos hq (m + 1) := by simp [symRawEigenvec]

theorem symRawEigenvec_two_mul_add_two {q : ℝ} (hq : 1 < q) (m : ℕ) :
    symRawEigenvec hq (2 * m + 2) = symEigenvectorNeg hq (m + 1) := by
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [symRawEigenvec, h2]

theorem symEigenvalue_zero {q : ℝ} (hq : 1 < q) : symEigenvalue hq 0 = 1 := by
  unfold symEigenvalue; rfl

theorem symEigenvalue_two_mul_add_one {q : ℝ} (hq : 1 < q) (m : ℕ) :
    symEigenvalue hq (2 * m + 1) = q ^ (-((m + 1 : ℕ) : ℤ)) := by simp [symEigenvalue]

theorem symEigenvalue_two_mul_add_two {q : ℝ} (hq : 1 < q) (m : ℕ) :
    symEigenvalue hq (2 * m + 2) = -(q ^ (-((m + 1 : ℕ) : ℤ))) := by
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [symEigenvalue, h2]

theorem symEigenvalue_succ {q : ℝ} (hq : 1 < q) (r : ℕ) :
    symEigenvalue hq (r + 1) =
      if r % 2 = 0 then q ^ (-((r / 2 + 1 : ℕ) : ℤ)) else -(q ^ (-((r / 2 + 1 : ℕ) : ℤ))) := by
  unfold symEigenvalue; rfl

theorem symRawEigenvec_ne_zero {q : ℝ} (hq : 1 < q) (n : ℕ) : symRawEigenvec hq n ≠ 0 := by
  cases n with
  | zero => exact symEigenvectorPos_ne_zero hq 0
  | succ k =>
    dsimp only [symRawEigenvec]; split_ifs
    · exact symEigenvectorPos_ne_zero hq _
    · exact symEigenvectorNeg_ne_zero hq (Nat.succ_pos _)

theorem symOp_apply_symRawEigenvec {q : ℝ} (hq : 1 < q) (n : ℕ) :
    symOp hq (symRawEigenvec hq n) = (symEigenvalue hq n : ℂ) • symRawEigenvec hq n := by
  cases n with
  | zero => simpa [symRawEigenvec, symEigenvalue] using symOp_apply_eigenvectorPos hq 0
  | succ k =>
    dsimp only [symRawEigenvec, symEigenvalue]; split_ifs
    · rw [Complex.ofReal_zpow]; exact symOp_apply_eigenvectorPos hq (k / 2 + 1)
    · rw [Complex.ofReal_neg, Complex.ofReal_zpow]
      exact symOp_apply_eigenvectorNeg hq (Nat.succ_pos _)

theorem symEigenvalue_injective {q : ℝ} (hq : 1 < q) : Function.Injective (symEigenvalue hq) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpos_inj : StrictAnti (fun k : ℕ ↦ q ^ (-(k : ℤ))) := fun a b hab ↦
    zpow_lt_zpow_right₀ hq (Int.neg_lt_neg (Int.ofNat_lt.mpr hab))
  intro a b hab
  rcases a with _ | ka <;> rcases b with _ | kb
  · rfl
  · rw [symEigenvalue_zero] at hab; dsimp only [symEigenvalue] at hab; split_ifs at hab
    · have hlt : q ^ (-((kb / 2 + 1 : ℕ) : ℤ)) < 1 := by
        simpa using hpos_inj (Nat.succ_pos (kb / 2))
      exact absurd hab hlt.ne'
    · exact absurd hab (by linarith [zpow_pos hq0 (-((kb / 2 + 1 : ℕ) : ℤ))])
  · rw [symEigenvalue_zero] at hab; dsimp only [symEigenvalue] at hab; split_ifs at hab
    · have hlt : q ^ (-((ka / 2 + 1 : ℕ) : ℤ)) < 1 := by
        simpa using hpos_inj (Nat.succ_pos (ka / 2))
      exact absurd hab hlt.ne
    · exact absurd hab (by linarith [zpow_pos hq0 (-((ka / 2 + 1 : ℕ) : ℤ))])
  · dsimp only [symEigenvalue] at hab; split_ifs at hab with ha hb hb
    · have := hpos_inj.injective hab; omega
    · linarith [zpow_pos hq0 (-((ka / 2 + 1 : ℕ) : ℤ)), zpow_pos hq0 (-((kb / 2 + 1 : ℕ) : ℤ))]
    · linarith [zpow_pos hq0 (-((ka / 2 + 1 : ℕ) : ℤ)), zpow_pos hq0 (-((kb / 2 + 1 : ℕ) : ℤ))]
    · have := hpos_inj.injective (neg_inj.mp hab); omega

/-- Normalized eigenvector `n` in `WeightedL2 (piSym_pos hq)`. -/
def symEigenbasisVec {q : ℝ} (hq : 1 < q) (n : ℕ) : WeightedL2 (piSym_pos hq) :=
  (‖symRawEigenvec hq n‖ : ℂ)⁻¹ • symRawEigenvec hq n

theorem symEigenbasisVec_apply_op {q : ℝ} (hq : 1 < q) (n : ℕ) :
    symOp hq (symEigenbasisVec hq n) = (symEigenvalue hq n : ℂ) • symEigenbasisVec hq n := by
  rw [symEigenbasisVec, map_smul, symOp_apply_symRawEigenvec, smul_comm]

theorem symEigenbasisVec_orthonormal {q : ℝ} (hq : 1 < q) :
    Orthonormal ℂ (symEigenbasisVec hq) := by
  rw [orthonormal_iff_ite]; intro j k; by_cases hjk : j = k
  · subst hjk
    have hne := norm_ne_zero_iff.mpr (symRawEigenvec_ne_zero hq j)
    dsimp only [symEigenbasisVec]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
    field_simp [hne]; norm_cast
  · simp only [hjk, ↓reduceIte]
    have heig_ne : (symEigenvalue hq j : ℂ) ≠ (symEigenvalue hq k : ℂ) := fun heq ↦
      hjk (symEigenvalue_injective hq (Complex.ofReal_injective heq))
    have hsymm := symOp_isSymmetric hq (symEigenbasisVec hq j) (symEigenbasisVec hq k)
    change ⟪symOp hq (symEigenbasisVec hq j), symEigenbasisVec hq k⟫_ℂ =
      ⟪symEigenbasisVec hq j, symOp hq (symEigenbasisVec hq k)⟫_ℂ at hsymm
    rw [symEigenbasisVec_apply_op, symEigenbasisVec_apply_op, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal] at hsymm
    exact (mul_eq_zero.mp (by linear_combination hsymm :
      ((symEigenvalue hq j : ℂ) - (symEigenvalue hq k : ℂ)) *
        ⟪symEigenbasisVec hq j, symEigenbasisVec hq k⟫_ℂ = 0)).resolve_left
      (sub_ne_zero.mpr heig_ne)

private lemma orthogonal_symEigenbasisVec_eq_bot {q : ℝ} (hq : 1 < q) :
    (Submodule.span ℂ (Set.range (symEigenbasisVec hq)))ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  have hraw : ∀ n : ℕ, ⟪symRawEigenvec hq n, v⟫_ℂ = 0 := fun n ↦ by
    have hmem : symRawEigenvec hq n ∈ Submodule.span ℂ (Set.range (symEigenbasisVec hq)) := by
      have hne : (‖symRawEigenvec hq n‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (symRawEigenvec_ne_zero hq n))
      rw [show symRawEigenvec hq n = (‖symRawEigenvec hq n‖ : ℂ) • symEigenbasisVec hq n from by
        rw [symEigenbasisVec, smul_smul, mul_inv_cancel₀ hne, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [← inner_conj_symm, (Submodule.mem_orthogonal' _ _).mp hv _ hmem, map_zero]
  have hpos_ev : ∀ k : ℕ, ⟪symEigenvectorPos hq k, v⟫_ℂ = 0 := fun k ↦ by
    cases k with
    | zero => simpa only [symRawEigenvec_zero] using hraw 0
    | succ m => simpa only [symRawEigenvec_two_mul_add_one] using hraw (2 * m + 1)
  have hneg_ev : ∀ k : ℕ, 1 ≤ k → ⟪symEigenvectorNeg hq k, v⟫_ℂ = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa only [symRawEigenvec_two_mul_add_two] using hraw (2 * m + 2)
  have hpos_sc : ∀ k : ℕ, ⟪symScaleVecPos hq k, v⟫_ℂ = 0 := fun k ↦ by
    have hk : symScaleVecPos hq k ∈ Submodule.span ℂ (Set.range (symEigenvectorPos hq)) := by
      rw [span_symEigenvectorPos_eq_span_symScaleVecPos hq]; exact Submodule.subset_span ⟨k, rfl⟩
    exact Submodule.span_induction (by rintro _ ⟨r, rfl⟩; exact hpos_ev r) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hk
  have hneg_sc : ∀ k : ℕ, 1 ≤ k → ⟪symScaleVecNeg hq k, v⟫_ℂ = 0 := fun k hk ↦ by
    have hmem :
        symScaleVecNeg hq k ∈ Submodule.span ℂ (symEigenvectorNeg hq '' Set.Ici 1) := by
      rw [span_symEigenvectorNeg_eq_span_symScaleVecNeg hq]
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    exact Submodule.span_induction (by rintro _ ⟨r, hr, rfl⟩; exact hneg_ev r hr) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hmem
  rw [Submodule.mem_bot]
  exact eq_zero_of_inner_symScaleVec_eq_zero hq (hpos_sc 0) (fun k _ ↦ hpos_sc k) hneg_sc

/-- Orthonormal Hilbert basis of `WeightedL2 (piSym_pos hq)` consisting of eigenvectors of
`symOp hq` with eigenvalues `{1} ∪ {± q^{-(m+1)} | m : ℕ}`. -/
def symEigenbasis {q : ℝ} (hq : 1 < q) : HilbertBasis ℕ ℂ (WeightedL2 (piSym_pos hq)) :=
  HilbertBasis.mkOfOrthogonalEqBot (symEigenbasisVec_orthonormal hq)
    (orthogonal_symEigenbasisVec_eq_bot hq)

@[simp, grind =]
theorem symEigenbasis_apply {q : ℝ} (hq : 1 < q) (n : ℕ) :
    symEigenbasis hq n = symEigenbasisVec hq n := by
  rw [symEigenbasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem symOp_apply_symEigenbasis {q : ℝ} (hq : 1 < q) (n : ℕ) :
    symOp hq (symEigenbasis hq n) = (symEigenvalue hq n : ℂ) • symEigenbasis hq n := by
  rw [symEigenbasis_apply, symEigenbasisVec_apply_op]

theorem hasSum_norm_symOp_eigenbasis_sq {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦ ‖symOp hq (symEigenbasis hq n)‖ ^ 2) ((q ^ 2 + 1) / (q ^ 2 - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  have hlt : (q ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq2
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr (pow_nonneg hq0.le 2)) hlt).mul_left
    (q ^ 2)⁻¹
  have hev : HasSum (fun m : ℕ ↦ (q ^ 2)⁻¹ * ((q ^ 2)⁻¹) ^ ((2 * m) / 2))
      ((q ^ 2)⁻¹ * (1 - (q ^ 2)⁻¹)⁻¹) := by
    simpa [Nat.mul_div_cancel_left _ two_pos] using hg
  have hod : HasSum (fun m : ℕ ↦ (q ^ 2)⁻¹ * ((q ^ 2)⁻¹) ^ ((2 * m + 1) / 2))
      ((q ^ 2)⁻¹ * (1 - (q ^ 2)⁻¹)⁻¹) := by
    simpa [show ∀ m : ℕ, (2 * m + 1) / 2 = m from fun m ↦ by omega] using hg
  have hg_sum : HasSum (fun n : ℕ ↦ (q ^ 2)⁻¹ * ((q ^ 2)⁻¹) ^ (n / 2))
      ((q ^ 2)⁻¹ * (1 - (q ^ 2)⁻¹)⁻¹ + (q ^ 2)⁻¹ * (1 - (q ^ 2)⁻¹)⁻¹) := hev.even_add_odd hod
  have hfull : HasSum (fun n : ℕ ↦ ‖symOp hq (symEigenbasis hq n)‖ ^ 2)
      (1 + ((q ^ 2)⁻¹ * (1 - (q ^ 2)⁻¹)⁻¹ + (q ^ 2)⁻¹ * (1 - (q ^ 2)⁻¹)⁻¹)) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    have h0 : ‖symOp hq (symEigenbasis hq 0)‖ ^ 2 = 1 := by
      rw [symOp_apply_symEigenbasis, symEigenvalue_zero, Complex.ofReal_one, one_smul,
        (symEigenbasis hq).orthonormal.1 0, one_pow]
    rw [h0, add_sub_cancel_left]
    refine hg_sum.congr_fun fun n ↦ ?_
    rw [symOp_apply_symEigenbasis, norm_smul, (symEigenbasis hq).orthonormal.1 (n + 1), mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsq : (q ^ (-((n / 2 + 1 : ℕ) : ℤ))) ^ 2 = (q ^ 2)⁻¹ * ((q ^ 2)⁻¹) ^ (n / 2) := by
      rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul,
        show (n / 2 + 1) * 2 = 2 * (1 + n / 2) by ring, pow_mul, ← inv_pow, pow_add, pow_one]
    dsimp only [symEigenvalue]; split_ifs
    · exact hsq
    · rw [neg_sq]; exact hsq
  have hval : 1 + ((q ^ 2)⁻¹ * (1 - (q ^ 2)⁻¹)⁻¹ + (q ^ 2)⁻¹ * (1 - (q ^ 2)⁻¹)⁻¹) =
      (q ^ 2 + 1) / (q ^ 2 - 1) := by
    field_simp [(pow_pos hq0 2).ne', (sub_pos.mpr hlt).ne', (sub_pos.mpr hq2).ne']; ring
  rwa [hval] at hfull

/-- Exact Hilbert--Schmidt energy of `symOp hq` in `symEigenbasis hq`. -/
theorem symOp_hilbertSchmidtEnergy_eq {q : ℝ} (hq : 1 < q) :
    (symOp hq).hilbertSchmidtEnergy (symEigenbasis hq) =
      ENNReal.ofReal ((q ^ 2 + 1) / (q ^ 2 - 1)) := by
  have hs := hasSum_norm_symOp_eigenbasis_sq hq
  simp_rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← hs.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs.summable).symm

/-- `symOp hq` is Hilbert--Schmidt on `WeightedL2 (piSym_pos hq)`. -/
theorem isHilbertSchmidtOp_symOp {q : ℝ} (hq : 1 < q) : IsHilbertSchmidtOp (symOp hq) :=
  isHilbertSchmidtOp_of_hilbertBasis (symEigenbasis hq)
    ((symOp_hilbertSchmidtEnergy_eq hq) ▸ ENNReal.ofReal_ne_top)

/-- `transSym q` satisfies `IsHilbertSchmidtMarkov` for every `1 < q`. -/
theorem transSym_isHilbertSchmidtMarkov {q : ℝ} (hq : 1 < q) :
    IsHilbertSchmidtMarkov (piSym_pos hq) (transSym q)
      (transSym_isMarkovMatrix hq) (transSym_isReversible hq) :=
  ⟨transSym_isIrreducible hq, transSym_isAperiodicDiag hq, isHilbertSchmidtOp_symOp hq⟩

/-- Exact Hilbert--Schmidt norm squared `‖P_sym‖_HS^2 = (q^2 + 1) / (q^2 - 1)`. -/
theorem symOp_hilbertSchmidtNorm_sq_eq {q : ℝ} (hq : 1 < q) :
    (symOp hq).hilbertSchmidtNorm ^ 2 = (q ^ 2 + 1) / (q ^ 2 - 1) := by
  rw [(symOp hq).sq_hilbertSchmidtNorm (symEigenbasis hq), symOp_hilbertSchmidtEnergy_eq hq,
    ENNReal.toReal_ofReal
      (div_nonneg (by positivity) (sub_pos.mpr (one_lt_pow₀ hq two_ne_zero)).le)]

/-- `symOp hq` is a compact operator on `WeightedL2 (piSym_pos hq)`. -/
theorem symOp_isCompactOperator {q : ℝ} (hq : 1 < q) : IsCompactOperator (symOp hq) :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidtOp_symOp hq)

private lemma hasEigenvalue_symOp_iff_range {q : ℝ} (hq : 1 < q) (μ : ℂ) :
    HasEigenvalue (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq))) μ ↔
      μ ∈ Set.range (fun n : ℕ ↦ (symEigenvalue hq n : ℂ)) :=
  hasEigenvalue_iff_mem_range_of_hilbertBasis (symOp_isSelfAdjoint hq) (symEigenbasis hq)
    (symOp_apply_symEigenbasis hq)

/-- Complete eigenvalue classification for `symOp hq`: `μ` is an eigenvalue iff `μ = q^{-k}`
(`k : ℕ`) or `μ = -q^{-k}` (`k ≥ 1`). -/
theorem hasEigenvalue_symOp_iff {q : ℝ} (hq : 1 < q) (μ : ℂ) :
    HasEigenvalue (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq))) μ ↔
      (∃ k : ℕ, μ = (q ^ (-(k : ℤ)) : ℂ) ∨ μ = -(q ^ (-(k : ℤ)) : ℂ)) ∧ μ ≠ -1 := by
  rw [hasEigenvalue_symOp_iff_range hq]
  constructor
  · rintro ⟨n, rfl⟩; have hq0 : 0 < q := zero_lt_one.trans hq
    cases n with
    | zero =>
      refine ⟨⟨0, Or.inl (by simp [symEigenvalue_zero])⟩, ?_⟩
      dsimp only; rw [symEigenvalue_zero, Complex.ofReal_one]; norm_num
    | succ r =>
      dsimp only [symEigenvalue]; split_ifs
      · refine ⟨⟨r / 2 + 1, Or.inl (by rw [Complex.ofReal_zpow])⟩, fun h ↦ ?_⟩
        have hre : q ^ (-((r / 2 + 1 : ℕ) : ℤ)) = -1 := by exact_mod_cast h
        linarith [zpow_pos hq0 (-((r / 2 + 1 : ℕ) : ℤ))]
      · refine ⟨⟨r / 2 + 1, Or.inr (by rw [Complex.ofReal_neg, Complex.ofReal_zpow])⟩, fun h ↦ ?_⟩
        have hre : -(q ^ (-((r / 2 + 1 : ℕ) : ℤ))) = -1 := by exact_mod_cast h
        have hlt : q ^ (-((r / 2 + 1 : ℕ) : ℤ)) < 1 := by
          rw [zpow_neg, zpow_natCast]
          exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (Nat.succ_ne_zero _))
        linarith
  · rintro ⟨⟨k, rfl | rfl⟩, hne⟩
    · cases k with
      | zero => exact ⟨0, by simp [symEigenvalue_zero]⟩
      | succ m => exact ⟨2 * m + 1, by simp [symEigenvalue_two_mul_add_one]⟩
    · cases k with
      | zero => exact absurd (by simp) hne
      | succ m => exact ⟨2 * m + 2, by simp [symEigenvalue_two_mul_add_two]⟩

/-- Exact point spectrum `σ_p(P_sym) = {± q^{-k} : k ≥ 0} \ {-1}`. -/
theorem pointSpectrum_symOp_eq {q : ℝ} (hq : 1 < q) :
    pointSpectrum (symOp hq) =
      {μ : ℂ | (∃ k : ℕ, μ = (q ^ (-(k : ℤ)) : ℂ) ∨ μ = -(q ^ (-(k : ℤ)) : ℂ)) ∧ μ ≠ -1} := by
  ext μ; rw [mem_pointSpectrum_iff_hasEigenvalue, hasEigenvalue_symOp_iff hq μ]; rfl

/-- **Theorem**: for every real `q > 1`, `symOp hq` is Hilbert--Schmidt
(and compact) on `WeightedL2 (piSym_pos hq)` with Hilbert--Schmidt norm squared
`(q^2 + 1) / (q^2 - 1)` and point spectrum `{± q^{-k} : k ≥ 0} \ {-1}`. -/
theorem thm_sym_spec {q : ℝ} (hq : 1 < q) :
    IsHilbertSchmidtMarkov (piSym_pos hq) (transSym q)
        (transSym_isMarkovMatrix hq) (transSym_isReversible hq) ∧
      IsHilbertSchmidtOp (symOp hq) ∧ IsCompactOperator (symOp hq) ∧
      (symOp hq).hilbertSchmidtNorm ^ 2 = (q ^ 2 + 1) / (q ^ 2 - 1) ∧
      pointSpectrum (symOp hq) =
        {μ : ℂ | (∃ k : ℕ, μ = (q ^ (-(k : ℤ)) : ℂ) ∨ μ = -(q ^ (-(k : ℤ)) : ℂ)) ∧ μ ≠ -1} :=
  ⟨transSym_isHilbertSchmidtMarkov hq, isHilbertSchmidtOp_symOp hq, symOp_isCompactOperator hq,
    symOp_hilbertSchmidtNorm_sq_eq hq, pointSpectrum_symOp_eq hq⟩

end SymSpectral

/-! ### Section 4: Proof-Step Erratum Counterexample for Lines 994--996 -/

section SymProofErratum

/-- Summability of `‖(eulerB (q^2) i : ℂ)‖^2 / piUniform (q^2) 0 i` for `1 < q`. -/
theorem summable_eulerB_sq_div_piUniform_zero {q : ℝ} (hq : 1 < q) :
    Summable fun i : ℕ ↦ ‖(eulerB (q ^ 2) i : ℂ)‖ ^ 2 / piUniform (q ^ 2) 0 i := by
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  have hq2pos : 0 < q ^ 2 := zero_lt_one.trans hq2
  let C : ℝ := (thetaM (q ^ 2) 0)⁻¹ * (etaInf (q ^ 2) ^ 2)⁻¹
  refine Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg (sq_nonneg _) (piUniform_pos hq2 (by norm_num) _).le) (fun i ↦ ?_)
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hq2pos.le)
      (inv_lt_one_of_one_lt₀ hq2)).mul_left C)
  have hlow := le_piUniform hq2 (by norm_num : (-1 : ℝ) < 0) i
  have hinv := inv_anti₀ (div_pos (thetaM_pos hq2 (by norm_num))
    (Real.rpow_pos_of_pos hq2pos _)) hlow
  rw [inv_div, add_zero, ← Nat.cast_mul, Real.rpow_natCast] at hinv
  have hpow_div : (q ^ 2) ^ (i * i) / (q ^ 2) ^ (i * (i + 1)) = ((q ^ 2)⁻¹) ^ i := by
    rw [inv_pow, div_eq_iff (pow_ne_zero _ hq2pos.ne'),
      eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hq2pos.ne'), ← pow_add,
      show i + i * i = i * (i + 1) by ring]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_mul_inv]
  calc eulerB (q ^ 2) i ^ 2 * (piUniform (q ^ 2) 0 i)⁻¹
      ≤ ((etaInf (q ^ 2) ^ 2)⁻¹ / (q ^ 2) ^ (i * (i + 1))) *
          ((q ^ 2) ^ (i * i) / thetaM (q ^ 2) 0) :=
        mul_le_mul (eulerB_sq_le hq2 i) hinv
          (inv_nonneg.mpr (piUniform_pos hq2 (by norm_num) i).le) (by positivity)
    _ = C * ((q ^ 2) ^ (i * i) / (q ^ 2) ^ (i * (i + 1))) := by dsimp [C]; ring
    _ = C * ((q ^ 2)⁻¹) ^ i := by rw [hpow_div]

/-- **Proof-step erratum witness (`Error_term.tex` lines 994--996)**: for every `q > 1`, the Euler
sequence `v := (eulerB (q^2) i)_{i ∈ ℕ}` belongs to `ℓ²(π₀(q^2))` and satisfies
`∑' i, v i * ((q^2)^k)^i = 0` for all `k ≥ 1`, yet `⟪uniformEigenvector (hq^2) 1, v⟫_ℂ ≠ 0`
(so `v` is not orthogonal to `V_{(q^2)^{-1}}`) and `v ∉ ℂ ∙ π₀(q^2)`. -/
theorem sym_spec_proof_even_part_erratum_counterexample {q : ℝ} (hq : 1 < q) :
    let hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
    let hm0 : (-1 : ℝ) < 0 := by norm_num
    let v : WeightedL2 (piUniform_pos hq2 hm0) :=
      WeightedL2.ofSeq (fun i ↦ (eulerB (q ^ 2) i : ℂ)) (summable_eulerB_sq_div_piUniform_zero hq)
    (∀ k : ℕ, 1 ≤ k → ∑' i : ℕ, v i * ((q ^ 2) ^ k : ℂ) ^ i = 0) ∧
      ⟪uniformEigenvector hq2 hm0 1, v⟫_ℂ ≠ 0 ∧
      v ∉ ℂ ∙ piVec (piUniform_pos hq2 hm0) (summable_piUniform hq2 hm0) := by
  intro hq2 hm0 v
  have hzero : ∀ k : ℕ, 1 ≤ k → ∑' i : ℕ, v i * ((q ^ 2) ^ k : ℂ) ^ i = 0 := fun k hk ↦ by
    have hs := Complex.hasSum_ofReal.mpr (hasSum_eulerB_mul_pow hq2 hk)
    rw [Complex.ofReal_zero] at hs
    refine hs.tsum_eq.symm ▸ (tsum_congr fun i ↦ ?_).symm
    dsimp only [v]; simp [WeightedL2.ofSeq_apply]
  have hinner_pi : ⟪uniformScaleVec hq2 hm0 0, v⟫_ℂ = (etaInf (q ^ 2) : ℂ) := by
    have hs := Complex.hasSum_ofReal.mpr (hasSum_eulerB_one hq2)
    rw [uniformScaleVec_zero, inner_piVec_eq_dotOne, dotOne_def]
    simpa only [v, WeightedL2.ofSeq_apply] using hs.tsum_eq
  have hinner_q : ⟪uniformScaleVec hq2 hm0 1, v⟫_ℂ = 0 := by
    rw [WeightedL2.inner_eq_tsum, ← hzero 1 le_rfl]
    refine tsum_congr fun i ↦ ?_
    rw [uniformScaleVec_apply, one_mul, map_mul, starRingEnd_apply, RCLike.star_def,
      Complex.conj_ofReal, map_pow, Complex.conj_ofReal]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (piUniform_ne_zero hq2 hm0 i)]
  have hinner_ev : ⟪uniformEigenvector hq2 hm0 1, v⟫_ℂ ≠ 0 := by
    rw [uniformEigenvector_one, inner_add_left, inner_smul_left, hinner_pi, hinner_q, add_zero,
      show (-(1 + (q ^ 2) ^ (-0 : ℝ)) : ℝ) = -2 by norm_num]
    norm_num [etaInf_ne_zero hq2]
  have hnot_span : v ∉ ℂ ∙ piVec (piUniform_pos hq2 hm0) (summable_piUniform hq2 hm0) := by
    intro hmem; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hv0 : v 0 = a * piUniform (q ^ 2) 0 0 := by
      simpa only [v, WeightedL2.smul_apply, piVec_apply] using
        (congrFun (congrArg DFunLike.coe ha) 0).symm
    have hv1 : v 1 = a * piUniform (q ^ 2) 0 1 := by
      simpa only [v, WeightedL2.smul_apply, piVec_apply] using
        (congrFun (congrArg DFunLike.coe ha) 1).symm
    have hre := congrArg Complex.re (show v 1 * (piUniform (q ^ 2) 0 0 : ℂ) =
        v 0 * (piUniform (q ^ 2) 0 1 : ℂ) from by rw [hv0, hv1]; ring)
    have hpi0 : piUniform (q ^ 2) 0 0 = etaInf (q ^ 2) := by
      rw [piUniform_zero, show thetaM (q ^ 2) 0 = etaInf (q ^ 2) by
        simpa only [Nat.cast_zero, etaFin_zero, div_one] using thetaM_natCast hq2 0]
    have hpi1 : piUniform (q ^ 2) 0 1 = etaInf (q ^ 2) / (q ^ 2 * (1 - (q ^ 2)⁻¹) ^ 2) := by
      have hp := piUniform_natCast hq2 0 1
      simp only [Nat.cast_zero, add_zero, mul_one, pow_one, etaFin_one] at hp
      rw [hp, mul_assoc, ← sq]
    simp only [v, WeightedL2.ofSeq_apply, eulerB_zero, eulerB_succ, zero_add, pow_one,
      Complex.ofReal_one, one_mul, ← Complex.ofReal_mul, Complex.ofReal_re, hpi0, hpi1] at hre
    have hlhs : -1 / (q ^ 2 - 1) * etaInf (q ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hq2)) (etaInf_pos hq2)
    have hrhs : 0 < etaInf (q ^ 2) / (q ^ 2 * (1 - (q ^ 2)⁻¹) ^ 2) :=
      div_pos (etaInf_pos hq2) (mul_pos (zero_lt_one.trans hq2)
        (sq_pos_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq2))))
    linarith
  exact ⟨hzero, hinner_ev, hnot_span⟩

end SymProofErratum

end
end Papers.arxiv_2308_02232
