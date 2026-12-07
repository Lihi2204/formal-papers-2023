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

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2308_02232.FiniteFieldCorank
public import Papers.arxiv_2308_02232.QSeriesHelpers
public import Papers.arxiv_2308_02232.WeightedL2
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Uniform Random Matrix Markov Chain, Eigenbasis, and Uniqueness Lemma

This module formalizes the spectral analysis of the uniform random matrix corank Markov chain
$P_m$ on $\mathbb{Z}_{\ge 0}$ for real parameters $q > 1$ and $m > -1$, from Section 1.3 and
Section 3 of Xu and Zhu (*Error term in the Cohen-Lenstra heuristic via random matrix approach*,
`arXiv:2308.02232`).

## Main declarations

* **Markov chain properties and operator**: `transUniform_isAperiodicDiag`,
  `transUniform_isMarkovMatrix`, `transUniform_isIrreducible`, `transUniform_isReversible`, and
  `uniformOp` on `WeightedL2 (piUniform_pos hq hm)`.
* **Scaling vectors and polynomial eigenvectors**: `summable_pow_sq_mul_piUniform`,
  `uniformScaleVec`, `linearIndependent_uniformScaleVec`, `eigenCoeff`, `uniformEigenvector`,
  `uniformEigenvector_ne_zero`, `uniformOp_apply_eigenvector`.
* **One-dimensional eigenspaces and density**: `eq_zero_of_eigenvector_apply_zero`,
  `eigenspace_uniformOp_subsingleton_or_dim_one`, `finrank_eigenspace_uniformOp_le_one`,
  `eigenspace_uniformOp_eq_span`, `delta_zero_mem_closure_span_uniformScaleVec`,
  `delta_mem_closure_span_uniformScaleVec`, `span_uniformScaleVec_topologicalClosure`.
* **Eigenbasis, compactness, Hilbert–Schmidt energy, and point spectrum**: `uniformEigenbasis`,
  `hasEigenvalue_uniformOp_iff`, `uniformOp_hilbertSchmidtEnergy_eq`,
  `uniformOp_hilbertSchmidtNorm_sq_eq`, `uniformOp_isCompactOperator`, `main_thm_uniform`.
* **Key $q$-series uniqueness lemma and counterexample for $m < -1$**: `summable_seq_mul_pow`,
  `key_lemma_seq`, `key_lemma_powerSeries`, `key_lemma_counterexample_lt_neg_one`.

## Source correspondence

* `Error_term.tex`:
  - Section 1.3 (`thm:main_thm_uniform`, lines 327--332) and Section 3 (lines 565--695):
    `transUniform_isAperiodicDiag`, `transUniform_isMarkovMatrix`, `transUniform_isIrreducible`,
    `transUniform_isReversible`, `uniformOp`, `uniformScaleVec`, `uniformEigenvector`,
    `uniformEigenbasis`, `hasEigenvalue_uniformOp_iff`, `uniformOp_isCompactOperator`,
    `uniformOp_hilbertSchmidtNorm_sq_eq`, `main_thm_uniform`.
  - Section 3 (`lem:key_lemma`, lines 704--721): `key_lemma_seq`, `key_lemma_powerSeries`.
  - Section 3 (`rmk:conterexample` part (2), lines 726--730):
    `key_lemma_counterexample_lt_neg_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02232

open Filter Function
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

/-! ### Private algebraic and analytic helpers -/

section Helpers

private lemma rpow_neg_lt_one {q x : ℝ} (hq : 1 < q) (hx : x < 0) : q ^ x < 1 := by
  rw [← Real.rpow_zero q]; exact Real.rpow_lt_rpow_of_exponent_lt hq hx

private lemma summable_rpow_linear_sub_sq {q : ℝ} (hq : 1 < q) (c : ℝ) :
    Summable fun j : ℕ ↦ q ^ (c * (j : ℝ) - (j : ℝ) ^ 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; obtain ⟨J, hJ⟩ := exists_nat_ge (c + 1)
  refine (summable_nat_add_iff J).mp (Summable.of_nonneg_of_le
    (fun _ ↦ (Real.rpow_pos_of_pos hq0 _).le) (fun j ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)))
  have hexp : c * ((j + J : ℕ) : ℝ) - ((j + J : ℕ) : ℝ) ^ 2 ≤ -(j : ℝ) := by
    have h2 : ((j + J : ℕ) : ℝ) * (c - ((j + J : ℕ) : ℝ)) ≤ ((j + J : ℕ) : ℝ) * (-1) :=
      mul_le_mul_of_nonneg_left (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
        (Nat.cast_nonneg _)
    have h3 : ((j + J : ℕ) : ℝ) * (-1) ≤ -(j : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) J]
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le hq.le hexp).trans_eq
    (by rw [Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow])

private lemma markovPow_step_pos {I : Type*} {P : I → I → ℝ} (hP : IsMarkovMatrix P)
    {n : ℕ} {i k l : I} (hik : 0 < markovPow P n i k) (hkl : 0 < P k l) :
    0 < markovPow P (n + 1) i l := by
  have hPn := markovPow_isMarkovMatrix hP n; have hs : Summable fun r ↦ markovPow P n i r * P r l :=
    Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (hPn.nonneg i r) (hP.nonneg r l))
      (fun r ↦ mul_le_of_le_one_right (hPn.nonneg i r) (hP.le_one r l)) (hPn.row_summable i)
  rw [markovPow_succ]; exact lt_of_lt_of_le (mul_pos hik hkl)
    (hs.le_tsum k fun r _ ↦ mul_nonneg (hPn.nonneg i r) (hP.nonneg r l))

private lemma alternating_tsum_abs_le {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    (ha_anti : Antitone a) (ha_sum : Summable fun r ↦ (-1 : ℝ) ^ r * a r) :
    |∑' r : ℕ, (-1 : ℝ) ^ r * a r| ≤ a 0 := by
  let S : ℕ → ℝ := fun n ↦ ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * a r
  have h_even_nn : ∀ m : ℕ, 0 ≤ S (2 * m) := fun m ↦ by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      simp only [S, Nat.mul_add, Nat.mul_one, Finset.sum_range_succ, pow_add, pow_mul,
        neg_one_sq, one_pow, one_mul, pow_one, neg_mul] at ih ⊢
      linarith [sub_nonneg.mpr (ha_anti (Nat.le_succ (2 * m)))]
  have h_odd_le : ∀ m : ℕ, S (2 * m + 1) ≤ a 0 := fun m ↦ by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      simp only [S, Nat.mul_add, Nat.mul_one, Finset.sum_range_succ, pow_add, pow_mul,
        neg_one_sq, one_pow, one_mul, pow_one, neg_mul] at ih ⊢
      linarith [sub_nonneg.mpr (ha_anti (Nat.le_succ (2 * m + 1)))]
  have h_bounds : ∀ n : ℕ, 0 ≤ S n ∧ S n ≤ a 0 := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact ⟨h_even_nn m, (show S (2 * m) ≤ S (2 * m + 1) from by
        simp only [S, Finset.sum_range_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        linarith [ha_nn (2 * m)]).trans (h_odd_le m)⟩
    · have hge : S (2 * m + 2) ≤ S (2 * m + 1) := by
        simp only [S, show 2 * m + 2 = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_mul]
        linarith [ha_nn (2 * m + 1)]
      exact ⟨(h_even_nn (m + 1)).trans (by simpa only [Nat.mul_add] using hge), h_odd_le m⟩
  have ht := ha_sum.hasSum.tendsto_sum_nat; exact abs_le.mpr
    ⟨by linarith [ha_nn 0, ge_of_tendsto ht (Eventually.of_forall fun n ↦ (h_bounds n).1)],
     le_of_tendsto ht (Eventually.of_forall fun n ↦ (h_bounds n).2)⟩

private lemma prod_one_sub_shift_le {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i : ℕ) :
    0 < 1 - q ^ (-((i + 1 : ℕ) : ℝ)) ∧ 0 < 1 - q ^ (-m - ((i + 1 : ℕ) : ℝ)) := by
  have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos i)
  exact ⟨sub_pos.mpr (rpow_neg_lt_one hq (by linarith)),
    sub_pos.mpr (rpow_neg_lt_one hq (by linarith))⟩

private lemma nat_mul_succ_div_two_cast (k : ℕ) :
    ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  obtain ⟨d, hd⟩ := (Nat.even_mul_succ_self k).two_dvd; rw [hd, Nat.mul_div_cancel_left d two_pos]
  linarith [show (k : ℝ) * ((k : ℝ) + 1) = 2 * (d : ℝ) from by exact_mod_cast hd]

end Helpers

/-! ### Section 1: Markov Properties of `transUniform` and Operator `uniformOp` -/

section UniformMarkov

/-- The uniform random matrix transition matrix `transUniform q m` has strictly positive diagonal
entries for `1 < q` and `-1 < m`. -/
theorem transUniform_isAperiodicDiag {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    IsAperiodicDiag (transUniform q m) := transUniform_self_pos hq hm

/-- For `1 < q` and `-1 < m`, `transUniform q m` is a stochastic (Markov) transition matrix. -/
theorem transUniform_isMarkovMatrix {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    IsMarkovMatrix (transUniform q m) := by
  refine ⟨transUniform_nonneg hq hm, fun i ↦ ?_⟩; rw [← sum_transUniform_range_eq_one q m i]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj; exact transUniform_eq_zero_of_lt_succ q m (by omega)

/-- Every down-step entry `transUniform q m (i + 1) i` is strictly positive for `1 < q` and
`-1 < m`. -/
theorem transUniform_succ_left_pos {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i : ℕ) :
    0 < transUniform q m (i + 1) i := by
  rw [transUniform_succ_left]; exact mul_pos (prod_one_sub_shift_le hq hm i).1
    (prod_one_sub_shift_le hq hm i).2

/-- Every up-step entry `transUniform q m i (i + 1)` is strictly positive for `1 < q`. -/
theorem transUniform_succ_right_pos {q : ℝ} (hq : 1 < q) (m : ℝ) (i : ℕ) :
    0 < transUniform q m i (i + 1) := by
  rw [transUniform_succ_right]; exact Real.rpow_pos_of_pos (zero_lt_one.trans hq) _

private lemma markovPow_transUniform_add_pos {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    ∀ d i : ℕ, 0 < markovPow (transUniform q m) (d + 1) i (i + d + 1)
  | 0, i => by rw [zero_add, add_zero, markovPow_one]; exact transUniform_succ_right_pos hq m i
  | d + 1, i => by
    rw [show i + (d + 1) + 1 = (i + d + 1) + 1 by omega]
    exact markovPow_step_pos (transUniform_isMarkovMatrix hq hm)
      (markovPow_transUniform_add_pos hq hm d i) (transUniform_succ_right_pos hq m (i + d + 1))

private lemma markovPow_transUniform_sub_pos {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    ∀ d j : ℕ, 0 < markovPow (transUniform q m) (d + 1) (j + d + 1) j
  | 0, j => by rw [zero_add, add_zero, markovPow_one]; exact transUniform_succ_left_pos hq hm j
  | d + 1, j => by
    have hP := transUniform_isMarkovMatrix hq hm
    have hP1 := markovPow_isMarkovMatrix hP 1; have hPd := markovPow_isMarkovMatrix hP (d + 1)
    have hfirst : 0 < markovPow (transUniform q m) 1 (j + (d + 1) + 1) (j + d + 1) := by
      rw [markovPow_one, show j + (d + 1) + 1 = (j + d + 1) + 1 by omega]
      exact transUniform_succ_left_pos hq hm (j + d + 1)
    have hs : Summable fun k ↦ markovPow (transUniform q m) 1 (j + (d + 1) + 1) k *
        markovPow (transUniform q m) (d + 1) k j :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hP1.nonneg _ k) (hPd.nonneg k j))
        (fun k ↦ mul_le_of_le_one_right (hP1.nonneg _ k) (hPd.le_one k j)) (hP1.row_summable _)
    rw [show (d + 1) + 1 = 1 + (d + 1) by omega, markovPow_add hP]
    exact lt_of_lt_of_le (mul_pos hfirst (markovPow_transUniform_sub_pos hq hm d j))
      (hs.le_tsum (j + d + 1) fun k _ ↦ mul_nonneg (hP1.nonneg _ k) (hPd.nonneg k j))

/-- For `1 < q` and `-1 < m`, `transUniform q m` is irreducible on `ℕ`. -/
theorem transUniform_isIrreducible {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    IsIrreducible (transUniform q m) := fun i j ↦ by
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    exact ⟨d + 1, Nat.succ_pos d, markovPow_transUniform_add_pos hq hm d i⟩
  · exact ⟨1, one_pos, by rw [markovPow_one]; exact transUniform_self_pos hq hm i⟩
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
    exact ⟨d + 1, Nat.succ_pos d, markovPow_transUniform_sub_pos hq hm d j⟩

private lemma piUniform_succ_balance {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i : ℕ) :
    piUniform q m i * transUniform q m i (i + 1) =
      piUniform q m (i + 1) * transUniform q m (i + 1) i := by
  have hq0 : 0 < q := zero_lt_one.trans hq; obtain ⟨hd1, hd2⟩ := prod_one_sub_shift_le hq hm i
  rw [piUniform_def, piUniform_def, transUniform_succ_right, transUniform_succ_left]
  have hpow : q ^ (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) + m)) =
      q ^ ((i : ℝ) * ((i : ℝ) + m)) * (q ^ (-1 - 2 * (i : ℝ) - m))⁻¹ := by
    rw [← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]; congr 1; push_cast; ring
  have heta : etaFin (i + 1) q = etaFin i q * (1 - q ^ (-((i + 1 : ℕ) : ℝ))) := by
    rw [etaFin_succ]; congr 2; rw [← Real.rpow_intCast]; congr 1; push_cast; ring
  have hprod_ne : ∏ j ∈ Finset.range i, (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (prod_one_sub_shift_le hq hm j).2.ne'
  rw [hpow, heta, Finset.prod_range_succ _ i]
  field_simp [(Real.rpow_pos_of_pos hq0 _).ne', etaFin_ne_zero hq i, hprod_ne, hd1.ne', hd2.ne']

/-- Detailed balance: `transUniform q m` is reversible with respect to `piUniform q m` for
`1 < q` and `-1 < m`. -/
theorem transUniform_isReversible {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    IsReversible (transUniform q m) (piUniform q m) := fun i j ↦ by
  by_cases h1 : j = i + 1; · subst h1; exact piUniform_succ_balance hq hm i
  by_cases h2 : j = i; · subst h2; rfl
  by_cases h3 : i = j + 1; · subst h3; exact (piUniform_succ_balance hq hm j).symm
  rcases lt_or_gt_of_ne h2 with hlt | hgt
  · rw [transUniform_eq_zero_of_succ_lt q m (by omega),
      transUniform_eq_zero_of_lt_succ q m (by omega), mul_zero, mul_zero]
  · rw [transUniform_eq_zero_of_lt_succ q m (by omega),
      transUniform_eq_zero_of_succ_lt q m (by omega), mul_zero, mul_zero]

/-- The bounded self-adjoint Markov operator `P_m` acting on `WeightedL2 (piUniform_pos hq hm)`. -/
@[expose] def uniformOp {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    WeightedL2 (piUniform_pos hq hm) →L[ℂ] WeightedL2 (piUniform_pos hq hm) :=
  markovOp (piUniform_pos hq hm) (transUniform_isMarkovMatrix hq hm)
    (transUniform_isReversible hq hm)

theorem uniformOp_def {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    uniformOp hq hm = markovOp (piUniform_pos hq hm) (transUniform_isMarkovMatrix hq hm)
      (transUniform_isReversible hq hm) := rfl

@[simp, grind =]
theorem uniformOp_apply {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    (μ : WeightedL2 (piUniform_pos hq hm)) (j : ℕ) :
    uniformOp hq hm μ j = ∑' i, μ i * (transUniform q m i j : ℂ) :=
  markovOp_apply (piUniform_pos hq hm) _ _ μ j

theorem uniformOp_isSymmetric {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    (uniformOp hq hm : WeightedL2 (piUniform_pos hq hm) →ₗ[ℂ] _).IsSymmetric :=
  isSymmetric_markovOp (piUniform_pos hq hm) _ _

theorem uniformOp_isSelfAdjoint {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    IsSelfAdjoint (uniformOp hq hm) := isSelfAdjoint_markovOp (piUniform_pos hq hm) _ _

theorem norm_uniformOp_le_one {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    ‖uniformOp hq hm‖ ≤ 1 := norm_markovOp_le_one (piUniform_pos hq hm) _ _

end UniformMarkov

/-! ### Section 2: Vectors $\pi_m \circ q^k$ and Polynomial Eigenvectors -/

section PolynomialEigenvectors

/-- Summability of `‖(q : ℂ) ^ (k * l)‖ ^ 2 * piUniform q m l` via `piUniform_le`. -/
theorem summable_pow_sq_mul_piUniform {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    Summable fun l : ℕ ↦ ‖(q : ℂ) ^ (k * l)‖ ^ 2 * piUniform q m l := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (piUniform_pos hq hm _).le)
    (fun l ↦ ?_) ((summable_rpow_linear_sub_sq hq (2 * (k : ℝ) - m)).mul_left (etaInf q)⁻¹)
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, ← pow_mul, ← Real.rpow_natCast,
    show ((k * l * 2 : ℕ) : ℝ) = 2 * (k : ℝ) * (l : ℝ) by push_cast; ring]
  refine (mul_le_mul_of_nonneg_left (piUniform_le hq hm l)
    (Real.rpow_pos_of_pos hq0 _).le).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg hq0.le, mul_left_comm, ← Real.rpow_add hq0]; congr 2; ring

/-- Equivalent `rpow`-base form of `summable_pow_sq_mul_piUniform`. -/
theorem summable_rpow_sq_mul_piUniform {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    Summable fun l : ℕ ↦ ‖((q ^ (k : ℝ) : ℝ) : ℂ) ^ l‖ ^ 2 * piUniform q m l :=
  (summable_pow_sq_mul_piUniform hq hm k).congr fun l ↦ by
    rw [Real.rpow_natCast, Complex.ofReal_pow, ← pow_mul]

/-- The vector `(π_m ∘ q^k)(l) = π_m(l) * q^{kl}` in `WeightedL2 (piUniform_pos hq hm)`. -/
@[expose] def uniformScaleVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    WeightedL2 (piUniform_pos hq hm) :=
  piScale (piUniform_pos hq hm) (fun l ↦ (q : ℂ) ^ (k * l)) (summable_pow_sq_mul_piUniform hq hm k)

@[simp, grind =]
theorem uniformScaleVec_apply {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k l : ℕ) :
    uniformScaleVec hq hm k l = (piUniform q m l : ℂ) * (q : ℂ) ^ (k * l) :=
  piScale_apply (piUniform_pos hq hm) _ _ l

theorem uniformScaleVec_apply_pow {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k l : ℕ) :
    uniformScaleVec hq hm k l = (piUniform q m l : ℂ) * ((q : ℂ) ^ k) ^ l := by
  rw [uniformScaleVec_apply, pow_mul]

theorem uniformScaleVec_zero {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    uniformScaleVec hq hm 0 = piVec (piUniform_pos hq hm) (summable_piUniform hq hm) := by
  ext l; simp

/-- The family `(uniformScaleVec hq hm k)_{k ∈ ℕ}` is linearly independent over `ℂ`. -/
theorem linearIndependent_uniformScaleVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    LinearIndependent ℂ (uniformScaleVec hq hm) := by
  rw [linearIndependent_iff']; intro s c hsum
  let P : Polynomial ℂ := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i
  have hroot : ∀ l : ℕ, P.eval ((q : ℂ) ^ l) = 0 := fun l ↦ by
    have hpt := congrFun (congrArg DFunLike.coe hsum) l
    simp only [WeightedL2.sum_apply, WeightedL2.smul_apply, uniformScaleVec_apply,
      WeightedL2.zero_apply] at hpt
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (piUniform_ne_zero hq hm l)) ?_
    rw [mul_zero, ← hpt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm l i]; ring
  have hinj : Function.Injective (fun l : ℕ ↦ (q : ℂ) ^ l) := fun a b hab ↦ by
    have hnorm := congrArg norm hab
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hq).le] at hnorm
    exact StrictMono.injective (fun _ _ h ↦ pow_lt_pow_right₀ hq h) hnorm
  have hP0 : P = 0 := by
    by_contra hne
    have hsub : (Finset.range (P.natDegree + 1)).image (fun l : ℕ ↦ (q : ℂ) ^ l) ⊆
        P.roots.toFinset := fun z hz ↦ by
      rw [Finset.mem_image] at hz; obtain ⟨l, _, rfl⟩ := hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]; exact hroot l
    have hle := Polynomial.card_roots' P; have hcard := (Finset.card_range _).symm.trans_le
      ((Finset.card_image_of_injective _ hinj).symm.trans_le
        ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _))); omega
  intro i hi; simpa [P, Polynomial.coeff_sum, Polynomial.coeff_C_mul_X_pow, hi] using
    congrArg (fun Q : Polynomial ℂ ↦ Q.coeff i) hP0

/-- Backwards-recursive coefficients `a₀, ..., aₖ` constructing the `q^{-k}`-eigenvector of `P_m`.
-/
@[expose] def eigenCoeff (q m : ℝ) (k i : ℕ) : ℝ :=
  if h : i < k then
    ((1 + q ^ (-m)) * (q ^ (-1 - (i : ℝ)) - 1) * eigenCoeff q m k (i + 1) -
      (q ^ (-2 - (i : ℝ) - m) - q ^ (-m) + q ^ ((i : ℝ) + 1 - m) - q ^ (-1 - m)) *
        eigenCoeff q m k (i + 2)) / (q ^ (-(i : ℝ)) - q ^ (-(k : ℝ)))
  else if i = k then 1 else 0
termination_by k - i
decreasing_by all_goals omega

theorem eigenCoeff_self (q m : ℝ) (k : ℕ) : eigenCoeff q m k k = 1 := by rw [eigenCoeff]; simp

theorem eigenCoeff_of_lt (q m : ℝ) {k i : ℕ} (hi : k < i) : eigenCoeff q m k i = 0 := by
  rw [eigenCoeff]; split_ifs <;> first | rfl | omega

theorem eigenCoeff_one_zero {q m : ℝ} (hq : 1 < q) : eigenCoeff q m 1 0 = -(1 + q ^ (-m)) := by
  have hq1 : 1 - q ^ (-1 : ℝ) ≠ 0 := (sub_pos.mpr (rpow_neg_lt_one hq (by norm_num))).ne'
  rw [eigenCoeff]; simp only [zero_lt_one, ↓reduceDIte, Nat.cast_zero, neg_zero, Real.rpow_zero,
    Nat.cast_one, zero_add, eigenCoeff_self, eigenCoeff_of_lt q m (by omega : 1 < 2)]
  rw [mul_one, mul_zero, sub_zero, show q ^ (-1 - (0 : ℝ)) - 1 = -(1 - q ^ (-1 : ℝ)) from by
    rw [sub_zero]; ring]; field_simp [hq1]

theorem eigenCoeff_recurrence {q m : ℝ} (hq : 1 < q) (k i : ℕ) (hi : i ≤ k) :
    (q ^ (-(i : ℝ)) - q ^ (-(k : ℝ))) * eigenCoeff q m k i -
      (1 + q ^ (-m)) * (q ^ (-1 - (i : ℝ)) - 1) * eigenCoeff q m k (i + 1) +
      (q ^ (-2 - (i : ℝ) - m) - q ^ (-m) + q ^ ((i : ℝ) + 1 - m) - q ^ (-1 - m)) *
        eigenCoeff q m k (i + 2) = 0 := by
  rcases lt_or_eq_of_le hi with hik | rfl
  · have hlt : (-(k : ℤ) : ℤ) < -(i : ℤ) := Int.neg_lt_neg (Int.ofNat_lt.mpr hik)
    have hden : q ^ (-(i : ℝ)) - q ^ (-(k : ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.rpow_lt_rpow_of_exponent_lt hq (by exact_mod_cast hlt)))
    conv_lhs => rw [eigenCoeff]
    simp only [hik, ↓reduceDIte]; field_simp [hden]; ring
  · rw [eigenCoeff_of_lt q m (Nat.lt_succ_self i),
      eigenCoeff_of_lt q m (by omega : i < i + 2)]; ring

/-- Explicit eigenvector `∑ i ≤ k, aᵢ (π_m ∘ q^i)` associated with eigenvalue `q^{-k}`. -/
@[expose] def uniformEigenvector {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    WeightedL2 (piUniform_pos hq hm) :=
  ∑ i ∈ Finset.range (k + 1), (eigenCoeff q m k i : ℂ) • uniformScaleVec hq hm i

theorem uniformEigenvector_def {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    uniformEigenvector hq hm k =
      ∑ i ∈ Finset.range (k + 1), (eigenCoeff q m k i : ℂ) • uniformScaleVec hq hm i := rfl

theorem uniformEigenvector_one {q m : ℝ} (hq : 1 < q) (hm : -1 < m) : uniformEigenvector hq hm 1 =
      ((-(1 + q ^ (-m)) : ℝ) : ℂ) • uniformScaleVec hq hm 0 + uniformScaleVec hq hm 1 := by
  rw [uniformEigenvector_def, Finset.sum_range_succ, Finset.sum_range_one,
    eigenCoeff_one_zero hq, eigenCoeff_self, Complex.ofReal_one, one_smul]

theorem uniformEigenvector_ne_zero {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    uniformEigenvector hq hm k ≠ 0 := fun h0 ↦ by
  have hli := (linearIndependent_iff'.mp (linearIndependent_uniformScaleVec hq hm))
    (Finset.range (k + 1)) (fun i ↦ (eigenCoeff q m k i : ℂ)) h0 k
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rw [eigenCoeff_self, Complex.ofReal_one] at hli; exact one_ne_zero hli

private lemma sum_transUniform_mul_qpow {q m : ℝ} (hq : 1 < q) (i l : ℕ) :
    ∑ j ∈ Finset.range (l + 2), transUniform q m l j * q ^ (i * j) - q ^ (i * l) =
      ((1 - q ^ (-(l : ℝ))) * (1 - q ^ (-m - (l : ℝ))) * (q ^ (-(i : ℝ)) - 1) +
        q ^ (-1 - 2 * (l : ℝ) - m) * (q ^ (i : ℝ) - 1)) * q ^ (i * l) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; rw [Finset.sum_range_succ, Finset.sum_range_succ]
  cases l with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, transUniform_self,
      transUniform_succ_right, Nat.cast_zero, neg_zero, Real.rpow_zero, sub_self, zero_mul,
      sub_zero, mul_zero, mul_one]; rw [Real.rpow_natCast]; ring
  | succ r =>
    rw [Finset.sum_range_succ]
    have hz : ∑ j ∈ Finset.range r, transUniform q m (r + 1) j * q ^ (i * j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [transUniform_eq_zero_of_succ_lt q m (by have := Finset.mem_range.mp hj; omega),
          zero_mul]
    have hqm : q ^ (i * r) = q ^ (-(i : ℝ)) * q ^ (i * (r + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hq0]; congr 1; push_cast; ring
    have hqp : q ^ (i * (r + 1 + 1)) = q ^ (i : ℝ) * q ^ (i * (r + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hq0]; congr 1; push_cast; ring
    rw [hz, zero_add, transUniform_succ_left, transUniform_self, transUniform_succ_right,
      hqm, hqp]; ring

private lemma uniformOp_uniformScaleVec_apply {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i l : ℕ) :
    uniformOp hq hm (uniformScaleVec hq hm i) l = (piUniform q m l : ℂ) *
      (∑ j ∈ Finset.range (l + 2), transUniform q m l j * q ^ (i * j) : ℝ) := by
  have hrev_term : ∀ j : ℕ, uniformScaleVec hq hm i j * (transUniform q m j l : ℂ) =
      (piUniform q m l : ℂ) * ((transUniform q m l j * q ^ (i * j) : ℝ) : ℂ) := fun j ↦ by
    have hrev : (piUniform q m j : ℂ) * (transUniform q m j l : ℂ) =
        (piUniform q m l : ℂ) * (transUniform q m l j : ℂ) := by
      exact_mod_cast transUniform_isReversible hq hm j l
    rw [uniformScaleVec_apply]; push_cast; linear_combination ((q : ℂ) ^ (i * j)) * hrev
  rw [uniformOp_apply]; simp_rw [hrev_term, Complex.ofReal_sum, tsum_mul_left]; congr 1
  refine tsum_eq_sum fun j hj ↦ ?_; rw [Finset.mem_range, not_lt] at hj
  rw [transUniform_eq_zero_of_lt_succ q m (by omega), zero_mul, Complex.ofReal_zero]

/-- `uniformEigenvector hq hm k` is an eigenvector of `uniformOp hq hm` with eigenvalue `q^{-k}`. -/
theorem uniformOp_apply_eigenvector {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    uniformOp hq hm (uniformEigenvector hq hm k) =
      (q ^ (-(k : ℤ)) : ℂ) • uniformEigenvector hq hm k := by
  have hq0 : 0 < q := zero_lt_one.trans hq; ext l
  rw [uniformEigenvector_def, map_sum, WeightedL2.sum_apply, WeightedL2.smul_apply,
    WeightedL2.sum_apply]
  have hLHS : ∑ i ∈ Finset.range (k + 1),
      (uniformOp hq hm ((eigenCoeff q m k i : ℂ) • uniformScaleVec hq hm i)) l =
      (piUniform q m l : ℂ) * ((∑ i ∈ Finset.range (k + 1), eigenCoeff q m k i *
        (∑ j ∈ Finset.range (l + 2), transUniform q m l j * q ^ (i * j)) : ℝ) : ℂ) := by
    simp only [map_smul, WeightedL2.smul_apply, uniformOp_uniformScaleVec_apply]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.ofReal_mul]; ring
  have hRHS : (q ^ (-(k : ℤ)) : ℂ) * ∑ i ∈ Finset.range (k + 1),
      ((eigenCoeff q m k i : ℂ) • uniformScaleVec hq hm i) l =
      (piUniform q m l : ℂ) * ((∑ i ∈ Finset.range (k + 1),
        eigenCoeff q m k i * q ^ (-(k : ℝ)) * q ^ (i * l) : ℝ) : ℂ) := by
    simp only [WeightedL2.smul_apply, uniformScaleVec_apply, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Complex.ofReal_zpow, ← Real.rpow_intCast q (-(k : ℤ)), Int.cast_neg, Int.cast_natCast]
      push_cast; ring
  rw [hLHS, hRHS]; congr 1; congr 1; rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  let g₁ : ℕ → ℝ := fun i ↦
    q ^ (-(l : ℝ)) * (eigenCoeff q m k i * (q ^ (-(i : ℝ)) - 1) * q ^ (i * l))
  let g₂ : ℕ → ℝ := fun i ↦
    q ^ (-2 * (l : ℝ) - m) * (eigenCoeff q m k i * (q ^ (-(i : ℝ)) - 1 +
      q ^ (-1 : ℝ) * (q ^ (i : ℝ) - 1)) * q ^ (i * l))
  have hsplit : ∀ i ∈ Finset.range (k + 1),
      eigenCoeff q m k i * (∑ j ∈ Finset.range (l + 2), transUniform q m l j * q ^ (i * j)) -
        eigenCoeff q m k i * q ^ (-(k : ℝ)) * q ^ (i * l) =
      eigenCoeff q m k i * (q ^ (-(i : ℝ)) - q ^ (-(k : ℝ))) * q ^ (i * l) -
        (1 + q ^ (-m)) * g₁ i + g₂ i := fun i _ ↦ by
    have h1 : q ^ (-1 - 2 * (l : ℝ) - m) = q ^ (-2 * (l : ℝ) - m) * q ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hq0]; congr 1; ring
    have h3 : q ^ (-(l : ℝ)) * (q ^ (-m) * q ^ (-(l : ℝ))) = q ^ (-2 * (l : ℝ) - m) := by
      rw [mul_left_comm, ← Real.rpow_add hq0, ← Real.rpow_add hq0]; congr 1; ring
    have h2' : (1 - q ^ (-(l : ℝ))) * (1 - q ^ (-m - (l : ℝ))) =
        1 - (1 + q ^ (-m)) * q ^ (-(l : ℝ)) + q ^ (-2 * (l : ℝ) - m) := by
      rw [show q ^ (-m - (l : ℝ)) = q ^ (-m) * q ^ (-(l : ℝ)) from
        by rw [← Real.rpow_add hq0, sub_eq_add_neg]]; linear_combination h3
    calc
      eigenCoeff q m k i * (∑ j ∈ Finset.range (l + 2), transUniform q m l j * q ^ (i * j)) -
          eigenCoeff q m k i * q ^ (-(k : ℝ)) * q ^ (i * l)
        = eigenCoeff q m k i * (∑ j ∈ Finset.range (l + 2), transUniform q m l j * q ^ (i * j) -
            q ^ (i * l)) + eigenCoeff q m k i * (1 - q ^ (-(k : ℝ))) * q ^ (i * l) := by ring
      _ = _ := by rw [sum_transUniform_mul_qpow hq i l, h1, h2']; dsimp only [g₁, g₂]; ring
  have hshift₁ : ∑ i ∈ Finset.range (k + 1), g₁ i = ∑ i ∈ Finset.range (k + 1), g₁ (i + 1) := by
    rw [← add_zero (∑ i ∈ Finset.range (k + 1), g₁ i),
      ← (by simp [g₁, eigenCoeff_of_lt q m (Nat.lt_succ_self k)] : g₁ (k + 1) = 0),
      ← Finset.sum_range_succ, Finset.sum_range_succ']; simp [g₁]
  have hshift₂ : ∑ i ∈ Finset.range (k + 1), g₂ i = ∑ i ∈ Finset.range (k + 1), g₂ (i + 2) := by
    have hg₂_one : g₂ 1 = 0 := by
      have hz : q ^ (-((1 : ℕ) : ℝ)) - 1 + q ^ (-1 : ℝ) * (q ^ ((1 : ℕ) : ℝ) - 1) = 0 := by
        simp only [Nat.cast_one, Real.rpow_one, Real.rpow_neg_one]; field_simp [hq0.ne']; ring
      simp only [g₂]; rw [hz, mul_zero, zero_mul, mul_zero]
    rw [show ∑ i ∈ Finset.range (k + 1), g₂ i = ∑ i ∈ Finset.range (k + 3), g₂ i from by
        rw [Finset.sum_range_succ (n := k + 2), Finset.sum_range_succ (n := k + 1)]
        simp [g₂, eigenCoeff_of_lt q m (Nat.lt_succ_self k),
          eigenCoeff_of_lt q m (by omega : k < k + 2)],
      Finset.sum_range_succ', Finset.sum_range_succ', show g₂ 0 = 0 by simp [g₂], hg₂_one,
      add_zero, add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hshift₁, hshift₂, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hq_l1 : q ^ (-(l : ℝ)) * q ^ ((i + 1) * l) = q ^ (i * l) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hq0]; congr 1; push_cast; ring
  have hq_l2 : q ^ (-2 * (l : ℝ) - m) * q ^ ((i + 2) * l) = q ^ (-m) * q ^ (i * l) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    congr 1; push_cast; ring
  have ha : q ^ (-m) * q ^ (-((i + 2 : ℕ) : ℝ)) = q ^ (-2 - (i : ℝ) - m) := by
    rw [← Real.rpow_add hq0]; congr 1; push_cast; ring
  have hb : q ^ (-m) * (q ^ (-1 : ℝ) * q ^ ((i + 2 : ℕ) : ℝ)) = q ^ ((i : ℝ) + 1 - m) := by
    rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; congr 1; push_cast; ring
  have hc : q ^ (-m) * q ^ (-1 : ℝ) = q ^ (-1 - m) := by rw [← Real.rpow_add hq0]; congr 1; ring
  have hg1 : (1 + q ^ (-m)) * g₁ (i + 1) =
      (1 + q ^ (-m)) * (q ^ (-1 - (i : ℝ)) - 1) * eigenCoeff q m k (i + 1) * q ^ (i * l) := by
    dsimp [g₁]; rw [show -((i + 1 : ℕ) : ℝ) = -1 - (i : ℝ) by push_cast; ring]
    linear_combination (1 + q ^ (-m)) * eigenCoeff q m k (i + 1) * (q ^ (-1 - (i : ℝ)) - 1) * hq_l1
  have hg2 : g₂ (i + 2) =
      (q ^ (-2 - (i : ℝ) - m) - q ^ (-m) + q ^ ((i : ℝ) + 1 - m) - q ^ (-1 - m)) *
        eigenCoeff q m k (i + 2) * q ^ (i * l) := by
    dsimp [g₂]
    rw [show q ^ (-2 - (i : ℝ) - m) - q ^ (-m) + q ^ ((i : ℝ) + 1 - m) - q ^ (-1 - m) =
        q ^ (-m) * (q ^ (-((i + 2 : ℕ) : ℝ)) - 1 + q ^ (-1 : ℝ) *
          (q ^ ((i + 2 : ℕ) : ℝ) - 1)) from by linear_combination -(ha + hb - hc)]
    linear_combination eigenCoeff q m k (i + 2) *
      (q ^ (-((i + 2 : ℕ) : ℝ)) - 1 + q ^ (-1 : ℝ) * (q ^ ((i + 2 : ℕ) : ℝ) - 1)) * hq_l2
  rw [hg1, hg2]; linear_combination q ^ (i * l) * eigenCoeff_recurrence hq k i hi_le

theorem hasEigenvector_uniformEigenvector {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    Module.End.HasEigenvector
      (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm)))
      (q ^ (-(k : ℤ)) : ℂ) (uniformEigenvector hq hm k) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (uniformOp_apply_eigenvector hq hm k),
    uniformEigenvector_ne_zero hq hm k⟩

/-- For every `k`, the first `k + 1` polynomial eigenvectors and scaling vectors span the exact
same finite-dimensional subspace. -/
theorem span_uniformEigenvector_Iic_eq {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    Submodule.span ℂ (uniformEigenvector hq hm '' Set.Iic k) =
      Submodule.span ℂ (uniformScaleVec hq hm '' Set.Iic k) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, hj, rfl⟩; rw [SetLike.mem_coe, uniformEigenvector_def]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj, rfl⟩)
  · rintro _ ⟨j, hj, rfl⟩; rw [SetLike.mem_coe]
    induction j using Nat.strong_induction_on with
    | ind r ih =>
      rw [show uniformScaleVec hq hm r = uniformEigenvector hq hm r -
          ∑ i ∈ Finset.range r, (eigenCoeff q m r i : ℂ) • uniformScaleVec hq hm i from by
        rw [uniformEigenvector_def, Finset.sum_range_succ, eigenCoeff_self,
          Complex.ofReal_one, one_smul, add_sub_cancel_left]]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨r, hj, rfl⟩)
        (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
          (ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hj)))

theorem span_uniformEigenvector_eq_span_uniformScaleVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    Submodule.span ℂ (Set.range (uniformEigenvector hq hm)) =
      Submodule.span ℂ (Set.range (uniformScaleVec hq hm)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩; exact Submodule.span_mono (Set.image_subset_range _ _) (by
      rw [← span_uniformEigenvector_Iic_eq hq hm k]
      exact Submodule.subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩)
  · rintro _ ⟨k, rfl⟩; exact Submodule.span_mono (Set.image_subset_range _ _) (by
      rw [span_uniformEigenvector_Iic_eq hq hm k]
      exact Submodule.subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩)

end PolynomialEigenvectors

/-! ### Section 3: One-Dimensional Eigenspaces, Density, and Compactness -/

section SpectralAnalysis

/-- Any eigenvector of `uniformOp hq hm` vanishing at `0` vanishes identically. -/
theorem eq_zero_of_eigenvector_apply_zero {q m : ℝ} (hq : 1 < q) (hm : -1 < m) {μ : ℂ}
    {v : WeightedL2 (piUniform_pos hq hm)} (hv : uniformOp hq hm v = μ • v) (hv0 : v 0 = 0) :
    v = 0 := by
  refine WeightedL2.ext_apply fun i ↦ ?_; rw [WeightedL2.zero_apply]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact hv0
    | succ k =>
      have hk := congrFun (congrArg DFunLike.coe hv) k
      rw [uniformOp_apply, WeightedL2.smul_apply, ih k (Nat.lt_succ_self k), mul_zero,
        tsum_eq_sum (s := Finset.range (k + 2)) fun j hj ↦ by
          rw [Finset.mem_range, not_lt] at hj
          rw [transUniform_eq_zero_of_succ_lt q m (by omega), Complex.ofReal_zero, mul_zero],
        Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦
          by rw [ih j (Finset.mem_range.mp hj), zero_mul], zero_add] at hk
      exact (mul_eq_zero.mp hk).resolve_right
        (Complex.ofReal_ne_zero.mpr (transUniform_succ_left_pos hq hm k).ne')

/-- Every eigenspace of `uniformOp hq hm` is at most one-dimensional: any `v` with
`uniformOp v = μ • v` is a scalar multiple of any nonzero `w` with `uniformOp w = μ • w`. -/
theorem eigenspace_uniformOp_subsingleton_or_dim_one {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    (μ : ℂ) {v w : WeightedL2 (piUniform_pos hq hm)} (hv : uniformOp hq hm v = μ • v)
    (hw : uniformOp hq hm w = μ • w) (hw_ne : w ≠ 0) : v = (v 0 / w 0) • w := by
  have hw0 : w 0 ≠ 0 := fun h0 ↦ hw_ne (eq_zero_of_eigenvector_apply_zero hq hm hw h0)
  refine sub_eq_zero.mp (eq_zero_of_eigenvector_apply_zero hq hm
    (by rw [map_sub, map_smul, hv, hw, smul_sub, smul_comm])
    (by rw [WeightedL2.sub_apply, WeightedL2.smul_apply, div_mul_cancel₀ _ hw0, sub_self]))

theorem finrank_eigenspace_uniformOp_le_one {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace
      (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm))) μ) ≤ 1 := by
  let ev : Module.End.eigenspace
      (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm))) μ →ₗ[ℂ] ℂ :=
    { toFun v := (v : WeightedL2 (piUniform_pos hq hm)) 0
      map_add' _ _ := WeightedL2.add_apply _ _ 0
      map_smul' _ _ := WeightedL2.smul_apply _ _ 0 }
  refine LinearMap.finrank_le_finrank_of_injective (f := ev) ?_ |>.trans_eq (by simp)
  rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ h0; ext i
  rw [Module.End.mem_eigenspace_iff] at hv; simp [eq_zero_of_eigenvector_apply_zero hq hm hv h0]

theorem eigenspace_uniformOp_eq_span {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    Module.End.eigenspace
        (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm))) (q ^ (-(k : ℤ)) : ℂ) =
      Submodule.span ℂ {uniformEigenvector hq hm k} := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (hasEigenvector_uniformEigenvector hq hm k).1))
  rw [eigenspace_uniformOp_subsingleton_or_dim_one hq hm (q ^ (-(k : ℤ)) : ℂ)
    (Module.End.mem_eigenspace_iff.mp hv) (uniformOp_apply_eigenvector hq hm k)
    (uniformEigenvector_ne_zero hq hm k)]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private def tailPolyConst (q : ℝ) : ℝ := (etaInf q)⁻¹ * (2 / (1 - q ^ (-(1 / 2 : ℝ))))

private lemma sum_rpow_quad_half_le {q : ℝ} (hq : 1 < q) {i : ℕ} (s t : Finset ℕ) (f : ℕ → ℕ)
    (hf_mem : ∀ k ∈ s, f k ∈ t) (hf_inj : Set.InjOn f s)
    (hf_le : ∀ k ∈ s, ((f k : ℝ) ≤ ((k : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ) + 1))) :
    ∑ k ∈ s, q ^ (-(((k : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ) + 1) / 2)) ≤
      (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hr_lt : q ^ (-(1 / 2 : ℝ)) < 1 :=
    rpow_neg_lt_one hq (by norm_num)
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (((Finset.sum_image hf_inj).symm).trans_le
    ((Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
      rw [Finset.mem_image] at hr; obtain ⟨k, hk, rfl⟩ := hr; exact hf_mem k hk)
      fun _ _ _ ↦ by positivity).trans
      (((summable_geometric_of_lt_one (Real.rpow_pos_of_pos hq0 _).le hr_lt).sum_le_tsum t
        fun _ _ ↦ by positivity).trans_eq
          (tsum_geometric_of_lt_one (Real.rpow_pos_of_pos hq0 _).le hr_lt))))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
  exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith [hf_le k hk])

private lemma abs_sum_eulerB_mul_pow_le_poly {q : ℝ} (hq : 1 < q) (N i : ℕ) :
    |∑ k ∈ Finset.range (N + 1), eulerB q k * (q ^ i) ^ k| ≤
      tailPolyConst q * q ^ ((i : ℝ) * ((i : ℝ) - 1) / 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; let s₁ := (Finset.range (N + 1)).filter (· < i)
  let s₂ := (Finset.range (N + 1)).filter (i ≤ ·)
  let gfun : ℕ → ℝ := fun k ↦ q ^ (-(((k : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ) + 1) / 2))
  have hs₁ : ∑ k ∈ s₁, gfun k ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ := by
    refine sum_rpow_quad_half_le hq s₁ (Finset.range (i + 1)) (fun k ↦ i - 1 - k)
      (fun k hk ↦ by rw [Finset.mem_filter] at hk; rw [Finset.mem_range]; omega)
      (fun a ha b hb hab ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb; simp only at hab; omega) fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    rw [show ((k : ℝ) - (i : ℝ)) = -(((i - 1 - k : ℕ) : ℝ) + 1) from by
      linarith [show (k : ℝ) + ((i - 1 - k : ℕ) : ℝ) + 1 = (i : ℝ) from
        by exact_mod_cast (by omega : k + (i - 1 - k) + 1 = i)]]
    nlinarith [Nat.cast_nonneg (α := ℝ) (i - 1 - k)]
  have hs₂ : ∑ k ∈ s₂, gfun k ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ := by
    refine sum_rpow_quad_half_le hq s₂ (Finset.range (N + 1)) (fun k ↦ k - i)
      (fun k hk ↦ by rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega)
      (fun a ha b hb hab ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb; simp only at hab; omega) fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    rw [show ((k : ℝ) - (i : ℝ)) = ((k - i : ℕ) : ℝ) from by
      linarith [show (k : ℝ) = (i : ℝ) + ((k - i : ℕ) : ℝ) from
        by exact_mod_cast (by omega : k = i + (k - i))]]
    nlinarith [Nat.cast_nonneg (α := ℝ) (k - i)]
  have hsplit_s : ∑ k ∈ Finset.range (N + 1), gfun k = (∑ k ∈ s₁, gfun k) + ∑ k ∈ s₂, gfun k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (· < i)]; congr 2; ext k;
      simp [s₂]
  have hterm : ∀ k : ℕ, |eulerB q k * (q ^ i) ^ k| ≤
      (etaInf q)⁻¹ * q ^ ((i : ℝ) * ((i : ℝ) - 1) / 2) * gfun k := fun k ↦ by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (pow_nonneg hq0.le i) k)]
    have hpow : q ^ ((i : ℝ) * k) / q ^ (k * (k + 1) / 2) =
        q ^ ((i : ℝ) * ((i : ℝ) - 1) / 2) * gfun k := by
      dsimp [gfun]; rw [← Real.rpow_natCast q (k * (k + 1) / 2), nat_mul_succ_div_two_cast,
        div_eq_mul_inv, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
      congr 1; ring
    exact (mul_le_mul_of_nonneg_right (abs_eulerB_le hq k) (by positivity)).trans_eq (by
      rw [← pow_mul, ← Real.rpow_natCast q (i * k), Nat.cast_mul]
      linear_combination (etaInf q)⁻¹ * hpow)
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq
    (Finset.mul_sum _ _ _).symm)).trans ((mul_le_mul_of_nonneg_left (hsplit_s ▸ add_le_add hs₁ hs₂)
      (mul_nonneg (inv_nonneg.mpr (etaInf_pos hq).le) (Real.rpow_pos_of_pos hq0 _).le)).trans_eq
    (by dsimp [tailPolyConst]; rw [div_eq_mul_inv]; ring))

private lemma eulerB_tail_term_le_geom {q m : ℝ} (hq : 1 < q) (N k : ℕ) :
    q ^ (-((k : ℝ) ^ 2 + m * (k : ℝ))) *
        |∑ j ∈ Finset.range (N + 1), eulerB q j * (q ^ k) ^ j| ^ 2 ≤
      tailPolyConst q ^ 2 * q ^ (-(m + 1) * (k : ℝ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsq : (q ^ ((k : ℝ) * ((k : ℝ) - 1) / 2)) ^ 2 = q ^ ((k : ℝ) * ((k : ℝ) - 1)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hq0.le, div_mul_cancel₀ _ two_ne_zero]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (abs_sum_eulerB_mul_pow_le_poly hq N k) 2) (Real.rpow_pos_of_pos hq0 _).le).trans_eq ?_
  rw [mul_pow, hsq, mul_left_comm, ← Real.rpow_add hq0]; congr 2; ring

private lemma summable_eulerB_tail_term {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (N : ℕ) :
    Summable fun r : ℕ ↦
      q ^ (-(((r + 1 : ℕ) : ℝ) ^ 2 + m * ((r + 1 : ℕ) : ℝ))) *
        |∑ k ∈ Finset.range (N + 1), eulerB q k * (q ^ (r + 1)) ^ k| ^ 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hgeom0 : Summable fun r : ℕ ↦ (q ^ (-(m + 1))) ^ r :=
    summable_geometric_of_lt_one (Real.rpow_pos_of_pos hq0 _).le (rpow_neg_lt_one hq (by linarith))
  have hgeom : Summable fun r : ℕ ↦ tailPolyConst q ^ 2 * q ^ (-(m + 1) * ((r + 1 : ℕ) : ℝ)) :=
    (hgeom0.mul_left (tailPolyConst q ^ 2 * q ^ (-(m + 1)))).congr fun r ↦ by
      rw [show -(m + 1) * ((r + 1 : ℕ) : ℝ) = -(m + 1) + -(m + 1) * (r : ℝ) by push_cast; ring,
        Real.rpow_add hq0, Real.rpow_mul hq0.le, Real.rpow_natCast]; ring
  exact Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (Real.rpow_pos_of_pos hq0 _).le (sq_nonneg _))
    (fun r ↦ eulerB_tail_term_le_geom hq N (r + 1)) hgeom

private lemma eulerB_part1_bound {q m : ℝ} (hq : 1 < q) {N₀ N r : ℕ}
    (hN₀ : 1 ≤ q ^ N₀ * (q - 1)) (hNN₀ : N₀ ≤ N) (hrN : r < N) :
    q ^ (-(((r + 1 : ℕ) : ℝ) ^ 2 + m * ((r + 1 : ℕ) : ℝ))) *
        |∑ k ∈ Finset.range (N + 1), eulerB q k * (q ^ (r + 1)) ^ k| ^ 2 ≤
      (etaInf q)⁻¹ ^ 2 * (q ^ (-(m + 1))) ^ (N + 1) *
        q ^ (m * ((N - r : ℕ) : ℝ) - ((N - r : ℕ) : ℝ) ^ 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hs0 := hasSum_eulerB_mul_pow hq (Nat.succ_pos r)
  have hs_tail : Summable fun s : ℕ ↦ eulerB q (N + 1 + s) * (q ^ (r + 1)) ^ (N + 1 + s) :=
    ((summable_nat_add_iff (N + 1)).mpr hs0.summable).congr fun s ↦ by
      simp [add_comm (N + 1) s, Nat.succ_eq_add_one]
  have heq_neg : ∑ k ∈ Finset.range (N + 1), eulerB q k * (q ^ (r + 1)) ^ k =
      -∑' s : ℕ, eulerB q (N + 1 + s) * (q ^ (r + 1)) ^ (N + 1 + s) := by
    have hts : ∑' i : ℕ, eulerB q (i + (N + 1)) * (q ^ (r + 1)) ^ (i + (N + 1)) =
        ∑' s : ℕ, eulerB q (N + 1 + s) * (q ^ (r + 1)) ^ (N + 1 + s) :=
      tsum_congr fun s ↦ by rw [add_comm s (N + 1)]
    linarith [hs0.summable.sum_add_tsum_nat_add (N + 1), hts, show ∑' k : ℕ, eulerB q k *
      (q ^ (r + 1)) ^ k = 0 from by simpa only [Nat.succ_eq_add_one] using hs0.tsum_eq]
  let a : ℕ → ℝ := fun s ↦ |eulerB q (N + 1 + s)| * (q ^ (r + 1)) ^ (N + 1 + s)
  have ha_eq : ∀ s : ℕ, eulerB q (N + 1 + s) * (q ^ (r + 1)) ^ (N + 1 + s) =
      (-1 : ℝ) ^ (N + 1) * ((-1 : ℝ) ^ s * a s) := fun s ↦ by
    have hpos := Finset.prod_pos (s := Finset.range (N + 1 + s)) fun j _ ↦
      sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero j))
    dsimp [a]; rw [eulerB_def, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hpos,
      pow_add]; ring
  have ha_sum : Summable fun s : ℕ ↦ (-1 : ℝ) ^ s * a s :=
    (hs_tail.mul_left ((-1 : ℝ) ^ (N + 1))).congr fun s ↦ by
      rw [ha_eq s, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun s ↦ by
    have hden_pos : 0 < q ^ (N + 1 + s + 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero (N + 1 + s)))
    have hden_ge : q ^ (r + 1) ≤ q ^ (N + 1 + s + 1) - 1 := by
      have h1 := hN₀.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hq.le (by omega : N₀ ≤ N + 1 + s)) (by linarith))
      have h2 : q ^ (N + 1 + s) * (q - 1) = q ^ (N + 1 + s + 1) - q ^ (N + 1 + s) := by
        rw [pow_succ]; ring
      linarith [pow_le_pow_right₀ hq.le (by omega : r + 1 ≤ N + 1 + s)]
    change |eulerB q (N + 1 + (s + 1))| * (q ^ (r + 1)) ^ (N + 1 + (s + 1)) ≤
      |eulerB q (N + 1 + s)| * (q ^ (r + 1)) ^ (N + 1 + s)
    rw [show N + 1 + (s + 1) = (N + 1 + s) + 1 by omega, eulerB_succ, abs_div, abs_neg,
      abs_of_pos hden_pos, pow_succ (q ^ (r + 1)), show (|eulerB q (N + 1 + s)| /
        (q ^ (N + 1 + s + 1) - 1)) * ((q ^ (r + 1)) ^ (N + 1 + s) * q ^ (r + 1)) =
        (|eulerB q (N + 1 + s)| * (q ^ (r + 1)) ^ (N + 1 + s)) *
          (q ^ (r + 1) / (q ^ (N + 1 + s + 1) - 1)) by ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hden_pos).mpr hden_ge)
  have halt : |∑ k ∈ Finset.range (N + 1), eulerB q k * (q ^ (r + 1)) ^ k| ≤ a 0 := by
    rw [heq_neg, abs_neg, show (∑' s : ℕ, eulerB q (N + 1 + s) * (q ^ (r + 1)) ^ (N + 1 + s)) =
      (-1 : ℝ) ^ (N + 1) * ∑' s : ℕ, (-1 : ℝ) ^ s * a s from
        by rw [← ha_sum.tsum_mul_left]; exact tsum_congr ha_eq,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact alternating_tsum_abs_le (fun _ ↦ by dsimp [a]; positivity) ha_anti ha_sum
  have ha0_le : a 0 ≤ (etaInf q)⁻¹ *
      q ^ (-(((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1) / 2)) * (q ^ (r + 1)) ^ (N + 1) := by
    simp only [a, add_zero]; refine mul_le_mul_of_nonneg_right ((abs_eulerB_le hq (N + 1)).trans_eq
      (by rw [div_eq_mul_inv, ← Real.rpow_natCast q ((N + 1) * ((N + 1) + 1) / 2),
        nat_mul_succ_div_two_cast, ← Real.rpow_neg hq0.le])) (by positivity)
  have hsq_exp : (q ^ (-(((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1) / 2))) ^ 2 *
      ((q ^ (r + 1)) ^ (N + 1)) ^ 2 = q ^ (2 * ((N + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) -
        ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1)) := by
    rw [← Real.rpow_two (q ^ _), ← Real.rpow_mul hq0.le, neg_mul, div_mul_cancel₀ _ two_ne_zero,
      ← pow_mul, ← pow_mul, ← Real.rpow_natCast q, ← Real.rpow_add hq0]; congr 1; push_cast; ring
  have hexp : -(((r + 1 : ℕ) : ℝ) ^ 2 + m * ((r + 1 : ℕ) : ℝ)) +
      (2 * ((N + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) -
        ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1)) =
      -(m + 1) * ((N + 1 : ℕ) : ℝ) + (m * ((N - r : ℕ) : ℝ) - ((N - r : ℕ) : ℝ) ^ 2) := by
    rw [show ((N - r : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) from by
      linarith [show ((N - r : ℕ) : ℝ) + (r : ℝ) = (N : ℝ) from
        by exact_mod_cast Nat.sub_add_cancel hrN.le]]; push_cast; ring
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (halt.trans ha0_le) 2)
    (Real.rpow_pos_of_pos hq0 _).le).trans_eq ?_
  rw [mul_pow, mul_pow, mul_assoc _ ((q ^ (-(((N + 1 : ℕ) : ℝ) * _ / 2))) ^ 2) _, hsq_exp,
    mul_left_comm _ ((etaInf q)⁻¹ ^ 2), ← Real.rpow_add hq0, hexp, Real.rpow_add hq0,
    Real.rpow_mul hq0.le, Real.rpow_natCast]; ring

private lemma tendsto_tail_eulerB_sum {q m : ℝ} (hq : 1 < q) (hm : -1 < m) : Tendsto (fun N : ℕ ↦
      ∑' r : ℕ, q ^ (-(((r + 1 : ℕ) : ℝ) ^ 2 + m * ((r + 1 : ℕ) : ℝ))) *
        |∑ k ∈ Finset.range (N + 1), eulerB q k * (q ^ (r + 1)) ^ k| ^ 2)
      atTop (nhds 0) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hm1_lt : q ^ (-(m + 1)) < 1 :=
    rpow_neg_lt_one hq (by linarith)
  have hm1_nn : 0 ≤ q ^ (-(m + 1)) := (Real.rpow_pos_of_pos hq0 _).le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (((tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const
    (sub_pos.mpr hq)).eventually_ge_atTop 1)
  let Q : ℝ := ∑' j : ℕ, q ^ (m * (j : ℝ) - (j : ℝ) ^ 2)
  let B : ℝ := (etaInf q)⁻¹ ^ 2 * Q + tailPolyConst q ^ 2 * (1 - q ^ (-(m + 1)))⁻¹
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ B * (q ^ (-(m + 1))) ^ (N + 1)) ?_ (by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hm1_nn hm1_lt).comp
      (tendsto_add_atTop_nat 1)).const_mul B)
  rw [eventually_atTop]; refine ⟨N₀, fun N hNN₀ ↦ ?_⟩
  let f : ℕ → ℝ := fun r ↦ q ^ (-(((r + 1 : ℕ) : ℝ) ^ 2 + m * ((r + 1 : ℕ) : ℝ))) *
    |∑ k ∈ Finset.range (N + 1), eulerB q k * (q ^ (r + 1)) ^ k| ^ 2
  have hf_sum : Summable f := summable_eulerB_tail_term hq hm N
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity), ← hf_sum.sum_add_tsum_nat_add N]
  have hpart1 : ∑ r ∈ Finset.range N, f r ≤ (etaInf q)⁻¹ ^ 2 * Q * (q ^ (-(m + 1))) ^ (N + 1) := by
    have hsum1 := Finset.sum_le_sum fun r (hr : r ∈ Finset.range N) ↦
      eulerB_part1_bound (m := m) hq (hN₀ N₀ le_rfl) hNN₀ (Finset.mem_range.mp hr)
    rw [← Finset.mul_sum] at hsum1
    have hinj : Set.InjOn (fun r : ℕ ↦ N - r) (Finset.range N) := fun a ha b hb hab ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at ha hb; simp only at hab; omega
    have hsub : (Finset.range N).image (fun r : ℕ ↦ N - r) ⊆ Finset.range (N + 1) := fun j hj ↦ by
      rw [Finset.mem_image] at hj; obtain ⟨r, hr, rfl⟩ := hj
      rw [Finset.mem_range] at hr ⊢; omega
    exact (hsum1.trans (mul_le_mul_of_nonneg_left (((Finset.sum_image hinj).symm).trans_le
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        (Real.rpow_pos_of_pos hq0 _).le).trans ((summable_rpow_linear_sub_sq hq m).sum_le_tsum
          (Finset.range (N + 1)) fun _ _ ↦ (Real.rpow_pos_of_pos hq0 _).le)))
      (by positivity))).trans_eq (by ring)
  have hpart2 : ∑' r : ℕ, f (r + N) ≤
      tailPolyConst q ^ 2 * (1 - q ^ (-(m + 1)))⁻¹ * (q ^ (-(m + 1))) ^ (N + 1) := by
    rw [← show ∑' r : ℕ, tailPolyConst q ^ 2 * (q ^ (-(m + 1))) ^ (N + 1) * (q ^ (-(m + 1))) ^ r =
        tailPolyConst q ^ 2 * (1 - q ^ (-(m + 1)))⁻¹ * (q ^ (-(m + 1))) ^ (N + 1) from
      by rw [tsum_mul_left, tsum_geometric_of_lt_one hm1_nn hm1_lt]; ring]
    refine ((summable_nat_add_iff N).mpr hf_sum).tsum_le_tsum (fun r ↦
      (eulerB_tail_term_le_geom hq N (r + N + 1)).trans_eq (by
        rw [show -(m + 1) * ((r + N + 1 : ℕ) : ℝ) = -(m + 1) * ((N + 1 : ℕ) : ℝ) +
          -(m + 1) * (r : ℝ) by push_cast; ring, Real.rpow_add hq0, Real.rpow_mul hq0.le,
          Real.rpow_mul hq0.le, Real.rpow_natCast, Real.rpow_natCast]; ring))
      ((summable_geometric_of_lt_one hm1_nn hm1_lt).mul_left _)
  exact (add_le_add hpart1 hpart2).trans_eq (by dsimp [B]; ring)

/-- The point mass `δ₀` lies in the closed span of `{π_m ∘ q^k | k : ℕ}` in
`WeightedL2 (piUniform_pos hq hm)`. -/
theorem delta_zero_mem_closure_span_uniformScaleVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    delta (piUniform_pos hq hm) 0 ∈
      (Submodule.span ℂ (Set.range (uniformScaleVec hq hm))).topologicalClosure := by
  let c : ℕ → ℝ := fun k ↦ eulerB q k / (etaInf q * piUniform q m 0)
  let v : ℕ → WeightedL2 (piUniform_pos hq hm) := fun N ↦
    ∑ k ∈ Finset.range (N + 1), (c k : ℂ) • uniformScaleVec hq hm k
  have hpi0_pos := piUniform_pos hq hm 0; have heta_pos := etaInf_pos hq
  have hterm0 : Tendsto (fun N : ℕ ↦
      ‖v N 0 - delta (piUniform_pos hq hm) 0 0‖ ^ 2 / piUniform q m 0) atTop (nhds 0) := by
    rw [show (fun N : ℕ ↦ ‖v N 0 - delta (piUniform_pos hq hm) 0 0‖ ^ 2 / piUniform q m 0) =
        fun N : ℕ ↦ ((etaInf q)⁻¹ * (∑ k ∈ Finset.range (N + 1), eulerB q k) - 1) ^ 2 /
          piUniform q m 0 from funext fun N ↦ by
      rw [show v N 0 = (((etaInf q)⁻¹ * ∑ k ∈ Finset.range (N + 1), eulerB q k : ℝ) : ℂ) from by
        simp only [v, WeightedL2.sum_apply, WeightedL2.smul_apply, uniformScaleVec_apply, mul_zero,
          pow_zero, mul_one, c, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv,
          Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; field_simp [heta_pos.ne', hpi0_pos.ne']
        exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpi0_pos.ne'),
        delta_apply]; simp only [↓reduceIte, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]]
    simpa [inv_mul_cancel₀ heta_pos.ne'] using
      ((((hasSum_eulerB_one hq).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
        (etaInf q)⁻¹).sub_const 1).pow 2 |>.div_const (piUniform q m 0)
  have hterm_tail : Tendsto (fun N : ℕ ↦
      ∑' r : ℕ, ‖v N (r + 1) - delta (piUniform_pos hq hm) 0 (r + 1)‖ ^ 2 /
        piUniform q m (r + 1)) atTop (nhds 0) := by
    let K : ℝ := (etaInf q)⁻¹ * (etaInf q * piUniform q m 0)⁻¹ ^ 2
    refine squeeze_zero (fun N ↦ tsum_nonneg fun r ↦
      div_nonneg (sq_nonneg _) (piUniform_pos hq hm (r + 1)).le) (fun N ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_tail_eulerB_sum hq hm).const_mul K)
    have heq : (fun r : ℕ ↦ ‖v N (r + 1) - delta (piUniform_pos hq hm) 0 (r + 1)‖ ^ 2 /
        piUniform q m (r + 1)) = fun r : ℕ ↦ (etaInf q * piUniform q m 0)⁻¹ ^ 2 *
          piUniform q m (r + 1) *
            |∑ k ∈ Finset.range (N + 1), eulerB q k * (q ^ (r + 1)) ^ k| ^ 2 := funext fun r ↦ by
      rw [show v N (r + 1) - delta (piUniform_pos hq hm) 0 (r + 1) =
          (((etaInf q * piUniform q m 0)⁻¹ * piUniform q m (r + 1) *
            ∑ k ∈ Finset.range (N + 1), eulerB q k * (q ^ (r + 1)) ^ k : ℝ) : ℂ) from by
        rw [delta_apply]; simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, v,
          WeightedL2.sum_apply, WeightedL2.smul_apply, uniformScaleVec_apply, c, Complex.ofReal_mul,
          Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_pow, ← pow_mul,
          mul_comm (r + 1), Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_pos (piUniform_pos hq hm (r + 1)), mul_pow, mul_pow]
      field_simp [(piUniform_pos hq hm (r + 1)).ne']
    have hs_lhs : Summable fun r : ℕ ↦ ‖v N (r + 1) - delta (piUniform_pos hq hm) 0 (r + 1)‖ ^ 2 /
        piUniform q m (r + 1) := ((summable_nat_add_iff 1).mpr (WeightedL2.summable_norm_sq_div
      (v N - delta (piUniform_pos hq hm) 0))).congr fun r ↦ by
        simp [WeightedL2.sub_apply, add_comm r 1]
    rw [heq, ← tsum_mul_left]
    refine (heq ▸ hs_lhs).tsum_le_tsum (fun r ↦ ?_) ((summable_eulerB_tail_term hq hm N).mul_left K)
    have hpi := piUniform_le hq hm (r + 1)
    rw [div_eq_mul_inv, ← Real.rpow_neg (zero_lt_one.trans hq).le,
      show -(((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + m)) =
        -(((r + 1 : ℕ) : ℝ) ^ 2 + m * ((r + 1 : ℕ) : ℝ)) by ring] at hpi
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by positivity))
      (sq_nonneg _)).trans_eq ?_; dsimp [K]; ring
  have hnorm_sq :
      Tendsto (fun N : ℕ ↦ ‖v N - delta (piUniform_pos hq hm) 0‖ ^ 2) atTop (nhds 0) := by
    rw [show (fun N : ℕ ↦ ‖v N - delta (piUniform_pos hq hm) 0‖ ^ 2) = fun N : ℕ ↦
        ‖v N 0 - delta (piUniform_pos hq hm) 0 0‖ ^ 2 / piUniform q m 0 + ∑' r : ℕ,
          ‖v N (r + 1) - delta (piUniform_pos hq hm) 0 (r + 1)‖ ^ 2 / piUniform q m (r + 1) from by
      ext N; rw [WeightedL2.norm_sq_eq_tsum]; simpa [WeightedL2.sub_apply] using
        (WeightedL2.summable_norm_sq_div (v N - delta (piUniform_pos hq hm) 0)).tsum_eq_zero_add]
    simpa using hterm0.add hterm_tail
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hnorm_sq.sqrt)) (Eventually.of_forall fun N ↦
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

private lemma uniformOp_delta_eq {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (l : ℕ) :
    uniformOp hq hm (delta (piUniform_pos hq hm) l) =
      (if l = 0 then 0 else (transUniform q m l (l - 1) : ℂ) •
        delta (piUniform_pos hq hm) (l - 1)) +
        (transUniform q m l l : ℂ) • delta (piUniform_pos hq hm) l +
        (transUniform q m l (l + 1) : ℂ) • delta (piUniform_pos hq hm) (l + 1) := by
  ext j; rw [uniformOp_apply, WeightedL2.add_apply, WeightedL2.add_apply, WeightedL2.smul_apply,
    WeightedL2.smul_apply, tsum_eq_single l (fun i hi ↦ by simp [hi])]
  simp only [delta_apply, mul_one, mul_ite, mul_zero]; rcases eq_or_ne l 0 with rfl | hl
  · simp only [↓reduceIte, WeightedL2.zero_apply, zero_add]
    by_cases h0 : j = 0; · subst h0; simp
    by_cases h1 : j = 1; · subst h1; simp
    rw [transUniform_eq_zero_of_lt_succ q m (by omega)]; simp [h0, h1]
  · simp only [hl, ↓reduceIte, WeightedL2.smul_apply, delta_apply]
    by_cases hm1 : j = l - 1
    · subst hm1; simp [show ¬ l - 1 = l by omega, show ¬ l - 1 = l + 1 by omega]
    by_cases h0 : j = l; · subst h0; simp [hm1]
    by_cases hp1 : j = l + 1; · subst hp1; simp [hm1]
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · rw [transUniform_eq_zero_of_succ_lt q m (by omega)]; simp [hm1, h0, hp1]
    · rw [transUniform_eq_zero_of_lt_succ q m (by omega)]; simp [hm1, h0, hp1]

private lemma uniformOp_mem_closure_span {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    {v : WeightedL2 (piUniform_pos hq hm)}
    (hv : v ∈ (Submodule.span ℂ (Set.range (uniformScaleVec hq hm))).topologicalClosure) :
    uniformOp hq hm v ∈
      (Submodule.span ℂ (Set.range (uniformScaleVec hq hm))).topologicalClosure := by
  have hV_inv : ∀ w ∈ Submodule.span ℂ (Set.range (uniformScaleVec hq hm)),
      uniformOp hq hm w ∈ Submodule.span ℂ (Set.range (uniformScaleVec hq hm)) := fun w hw ↦ by
    rw [← span_uniformEigenvector_eq_span_uniformScaleVec hq hm] at hw ⊢
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hw
    rintro _ ⟨k, rfl⟩
    rw [uniformOp_apply_eigenvector]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hv ⊢
  exact (closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hV_inv w hw))
    (image_closure_subset_closure_image (uniformOp hq hm).continuous ⟨v, hv, rfl⟩)

/-- Every point mass `δₗ` lies in the closed span of `{π_m ∘ q^k | k : ℕ}`. -/
theorem delta_mem_closure_span_uniformScaleVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (l : ℕ) :
    delta (piUniform_pos hq hm) l ∈
      (Submodule.span ℂ (Set.range (uniformScaleVec hq hm))).topologicalClosure := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero => exact delta_zero_mem_closure_span_uniformScaleVec hq hm
    | succ k =>
      have hk := ih k (Nat.lt_succ_self k)
      have hprev : (if k = 0 then (0 : WeightedL2 (piUniform_pos hq hm))
          else (transUniform q m k (k - 1) : ℂ) • delta (piUniform_pos hq hm) (k - 1)) ∈
          (Submodule.span ℂ (Set.range (uniformScaleVec hq hm))).topologicalClosure := by
        by_cases hk0 : k = 0; · simp [hk0]
        · simp only [hk0, ↓reduceIte]; exact Submodule.smul_mem _ _ (ih (k - 1) (by omega))
      have hrem := Submodule.sub_mem _ (Submodule.sub_mem _
        (uniformOp_mem_closure_span hq hm hk) hprev)
        (Submodule.smul_mem _ (transUniform q m k k : ℂ) hk)
      rw [show uniformOp hq hm (delta (piUniform_pos hq hm) k) - (if k = 0 then 0 else
          (transUniform q m k (k - 1) : ℂ) • delta (piUniform_pos hq hm) (k - 1)) -
          (transUniform q m k k : ℂ) • delta (piUniform_pos hq hm) k =
          (transUniform q m k (k + 1) : ℂ) • delta (piUniform_pos hq hm) (k + 1) from by
        rw [uniformOp_delta_eq hq hm k]; abel] at hrem
      have hinv := Submodule.smul_mem _ (transUniform q m k (k + 1) : ℂ)⁻¹ hrem
      rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
        (transUniform_succ_right_pos hq m k).ne'), one_smul] at hinv

/-- The linear span of `{π_m ∘ q^k | k : ℕ}` is dense in `WeightedL2 (piUniform_pos hq hm)`. -/
theorem span_uniformScaleVec_topologicalClosure {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    (Submodule.span ℂ (Set.range (uniformScaleVec hq hm))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; intro μ _
  have hhas : HasSum (fun l : ℕ ↦ μ l • delta (piUniform_pos hq hm) l) μ := by
    refine (((WeightedL2.toLpEquiv (hπ := piUniform_pos hq hm)).symm.toContinuousLinearEquiv :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] WeightedL2 (piUniform_pos hq hm)).hasSum
      (lp.hasSum_single ENNReal.ofNat_ne_top μ.toLp)).congr_fun fun l ↦ ?_
    ext r; change (μ l • delta (piUniform_pos hq hm) l) r =
      ((WeightedL2.toLpEquiv (hπ := piUniform_pos hq hm)).symm (lp.single 2 l (μ.toLp l))) r
    conv_lhs => rw [WeightedL2.smul_apply, delta_apply]
    conv_rhs => rw [WeightedL2.toLpEquiv_symm_apply, WeightedL2.coe_apply]
    dsimp only; by_cases hrl : r = l
    · subst hrl; rw [lp.single_apply, Pi.single_eq_same, ← WeightedL2.coe_apply]; simp
    · rw [lp.single_apply, Pi.single_eq_of_ne hrl, mul_zero]; simp [hrl]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact isClosed_closure.mem_of_tendsto hhas (Eventually.of_forall fun s ↦ by
    rw [← Submodule.topologicalClosure_coe]; exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (delta_mem_closure_span_uniformScaleVec hq hm l))

private lemma eq_zero_of_inner_uniformScaleVec_eq_zero {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    {v : WeightedL2 (piUniform_pos hq hm)} (horth : ∀ k : ℕ, ⟪uniformScaleVec hq hm k, v⟫_ℂ = 0) :
    v = 0 := by
  have hclosed : IsClosed {w : WeightedL2 (piUniform_pos hq hm) | ⟪w, v⟫_ℂ = 0} :=
    isClosed_singleton.preimage (continuous_inner.comp (continuous_id.prodMk continuous_const))
  have htop : (⊤ : Submodule ℂ (WeightedL2 (piUniform_pos hq hm))) ≤ {w | ⟪w, v⟫_ℂ = 0} := by
    rw [← span_uniformScaleVec_topologicalClosure hq hm, Submodule.topologicalClosure_coe]
    exact hclosed.closure_subset_iff.mpr fun w hw ↦ show ⟪w, v⟫_ℂ = 0 from
      Submodule.span_induction (by rintro _ ⟨k, rfl⟩; exact horth k) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
  exact inner_self_eq_zero.mp (htop trivial)

/-- The closed span of the eigenspaces `E_{q^{-k}}` equals `WeightedL2 (piUniform_pos hq hm)`. -/
theorem iSup_eigenspace_uniformOp_topologicalClosure {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    (⨆ k : ℕ, Module.End.eigenspace
      (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm)))
      (q ^ (-(k : ℤ)) : ℂ)).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← span_uniformScaleVec_topologicalClosure hq hm,
    ← span_uniformEigenvector_eq_span_uniformScaleVec hq hm]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩; exact Submodule.mem_iSup_of_mem k (hasEigenvector_uniformEigenvector hq hm k).1

/-- Normalized polynomial eigenvector `k` in `WeightedL2 (piUniform_pos hq hm)`. -/
@[expose] def uniformEigenbasisVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    WeightedL2 (piUniform_pos hq hm) :=
  (‖uniformEigenvector hq hm k‖ : ℂ)⁻¹ • uniformEigenvector hq hm k

theorem uniformEigenbasisVec_apply_op {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    uniformOp hq hm (uniformEigenbasisVec hq hm k) =
      (q ^ (-(k : ℤ)) : ℂ) • uniformEigenbasisVec hq hm k := by
  rw [uniformEigenbasisVec, map_smul, uniformOp_apply_eigenvector, smul_comm]

theorem uniformEigenbasisVec_orthonormal {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    Orthonormal ℂ (uniformEigenbasisVec hq hm) := by
  rw [orthonormal_iff_ite]; intro j k; by_cases hjk : j = k
  · subst hjk; have hne := norm_ne_zero_iff.mpr (uniformEigenvector_ne_zero hq hm j)
    dsimp only [uniformEigenbasisVec]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]; field_simp [hne]; norm_cast
  · simp only [hjk, ↓reduceIte]
    have heig_ne : (q ^ (-(j : ℤ)) : ℂ) ≠ (q ^ (-(k : ℤ)) : ℂ) := fun heq ↦ hjk <| by
      have hre : q ^ (-(j : ℤ)) = q ^ (-(k : ℤ)) := by exact_mod_cast heq
      have := StrictMono.injective (fun _ _ (h : _ < _) ↦ zpow_lt_zpow_right₀ hq h) hre; omega
    have hsymm := uniformOp_isSymmetric hq hm (uniformEigenbasisVec hq hm j)
      (uniformEigenbasisVec hq hm k)
    change ⟪uniformOp hq hm (uniformEigenbasisVec hq hm j), uniformEigenbasisVec hq hm k⟫_ℂ =
      ⟪uniformEigenbasisVec hq hm j, uniformOp hq hm (uniformEigenbasisVec hq hm k)⟫_ℂ at hsymm
    rw [uniformEigenbasisVec_apply_op, uniformEigenbasisVec_apply_op, inner_smul_left,
      inner_smul_right, ← Complex.ofReal_zpow, Complex.conj_ofReal, Complex.ofReal_zpow] at hsymm
    exact (mul_eq_zero.mp (by linear_combination hsymm :
      ((q ^ (-(j : ℤ)) : ℂ) - (q ^ (-(k : ℤ)) : ℂ)) *
        ⟪uniformEigenbasisVec hq hm j, uniformEigenbasisVec hq hm k⟫_ℂ = 0)).resolve_left
      (sub_ne_zero.mpr heig_ne)

theorem uniformEigenbasisVec_dense_span {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    (Submodule.span ℂ (Set.range (uniformEigenbasisVec hq hm))).topologicalClosure = ⊤ := by
  have hsp : Submodule.span ℂ (Set.range (uniformEigenbasisVec hq hm)) =
      Submodule.span ℂ (Set.range (uniformEigenvector hq hm)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      have hne : (‖uniformEigenvector hq hm k‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (uniformEigenvector_ne_zero hq hm k))
      rw [show uniformEigenvector hq hm k =
          (‖uniformEigenvector hq hm k‖ : ℂ) • uniformEigenbasisVec hq hm k from
        by rw [uniformEigenbasisVec, smul_smul, mul_inv_cancel₀ hne, one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [hsp, span_uniformEigenvector_eq_span_uniformScaleVec hq hm,
    span_uniformScaleVec_topologicalClosure hq hm]

/-- Orthonormal Hilbert basis of `WeightedL2 (piUniform_pos hq hm)` consisting of eigenvectors of
`uniformOp hq hm` with eigenvalues `q^{-k}` (`k : ℕ`). -/
@[expose] def uniformEigenbasis {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    HilbertBasis ℕ ℂ (WeightedL2 (piUniform_pos hq hm)) :=
  HilbertBasis.mk (uniformEigenbasisVec_orthonormal hq hm)
    (uniformEigenbasisVec_dense_span hq hm).ge

@[simp, grind =]
theorem uniformEigenbasis_apply {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    uniformEigenbasis hq hm k = uniformEigenbasisVec hq hm k := by
  rw [uniformEigenbasis, HilbertBasis.coe_mk]

theorem uniformOp_apply_uniformEigenbasis {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    uniformOp hq hm (uniformEigenbasis hq hm k) =
      (q ^ (-(k : ℤ)) : ℂ) • uniformEigenbasis hq hm k := by
  rw [uniformEigenbasis_apply, uniformEigenbasisVec_apply_op]

/-- Complete point-spectrum classification: `μ : ℂ` is an eigenvalue of `uniformOp hq hm` if and
only if `μ = q^{-k}` for some `k : ℕ`. -/
theorem hasEigenvalue_uniformOp_iff {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (μ : ℂ) :
    Module.End.HasEigenvalue
        (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm))) μ ↔
      ∃ k : ℕ, μ = (q ^ (-(k : ℤ)) : ℂ) := by
  refine ⟨fun hμ ↦ ?_, fun ⟨k, hk⟩ ↦
    hk ▸ Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_uniformEigenvector hq hm k)⟩
  by_contra hnone; push Not at hnone; obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hconj := (uniformOp_isSymmetric hq hm).conj_eigenvalue_eq_self hμ
  have horth_ev : ∀ k : ℕ, ⟪uniformEigenvector hq hm k, v⟫_ℂ = 0 := fun k ↦ by
    have hsymm := uniformOp_isSymmetric hq hm v (uniformEigenvector hq hm k)
    change ⟪(uniformOp hq hm : Module.End ℂ _) v, uniformEigenvector hq hm k⟫_ℂ =
      ⟪v, (uniformOp hq hm : Module.End ℂ _) (uniformEigenvector hq hm k)⟫_ℂ at hsymm
    have hev : (uniformOp hq hm : Module.End ℂ _) (uniformEigenvector hq hm k) =
        (q ^ (-(k : ℤ)) : ℂ) • uniformEigenvector hq hm k := uniformOp_apply_eigenvector hq hm k
    rw [hv_mem, hev, inner_smul_left, inner_smul_right, hconj] at hsymm
    rw [← inner_conj_symm, (mul_eq_zero.mp (by linear_combination hsymm :
      (μ - (q ^ (-(k : ℤ)) : ℂ)) * ⟪v, uniformEigenvector hq hm k⟫_ℂ = 0)).resolve_left
      (sub_ne_zero.mpr (hnone k)), map_zero]
  refine hv_ne (eq_zero_of_inner_uniformScaleVec_eq_zero hq hm fun k ↦ ?_)
  have hk : uniformScaleVec hq hm k ∈ Submodule.span ℂ (Set.range (uniformEigenvector hq hm)) := by
    rw [span_uniformEigenvector_eq_span_uniformScaleVec hq hm]; exact Submodule.subset_span ⟨k, rfl⟩
  exact Submodule.span_induction (by rintro _ ⟨r, rfl⟩; exact horth_ev r) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hk

private lemma hasSum_norm_uniformOp_eigenbasis_sq {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    HasSum (fun k : ℕ ↦ ‖uniformOp hq hm (uniformEigenbasis hq hm k)‖ ^ 2)
      (1 - q ^ (-2 : ℤ))⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hlt : q ^ (-2 : ℤ) < 1 := by
    rw [zpow_neg, zpow_two, ← sq]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq two_ne_zero)
  refine (hasSum_geometric_of_lt_one (zpow_nonneg hq0.le _) hlt).congr_fun fun k ↦ ?_
  rw [uniformOp_apply_uniformEigenbasis, norm_smul, (uniformEigenbasis hq hm).orthonormal.1 k,
    mul_one, ← Complex.ofReal_zpow, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hq0.le _),
    sq, ← zpow_add₀ hq0.ne', ← zpow_natCast _ k, ← zpow_mul]; congr 2; omega

/-- The Hilbert–Schmidt energy of `uniformOp hq hm` in `uniformEigenbasis hq hm` equals
`ENNReal.ofReal ((1 - q ^ (-2 : ℤ))⁻¹)`. -/
theorem uniformOp_hilbertSchmidtEnergy_eq {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    (uniformOp hq hm).hilbertSchmidtEnergy (uniformEigenbasis hq hm) =
      ENNReal.ofReal (1 - q ^ (-2 : ℤ))⁻¹ := by
  have hs := hasSum_norm_uniformOp_eigenbasis_sq hq hm
  simp_rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← hs.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs.summable).symm

theorem uniformOp_hilbertSchmidtEnergy_ne_top {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    (uniformOp hq hm).hilbertSchmidtEnergy (uniformEigenbasis hq hm) ≠ ⊤ :=
  (uniformOp_hilbertSchmidtEnergy_eq hq hm) ▸ ENNReal.ofReal_ne_top

/-- Exact Hilbert–Schmidt norm squared `‖P_m‖_HS^2 = (1 - q^{-2})^{-1}`. -/
theorem uniformOp_hilbertSchmidtNorm_sq_eq {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    (uniformOp hq hm).hilbertSchmidtNorm ^ 2 = (1 - q ^ (-2 : ℤ))⁻¹ := by
  have hlt : q ^ (-2 : ℤ) < 1 := by
    rw [zpow_neg, zpow_two, ← sq]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq two_ne_zero)
  rw [(uniformOp hq hm).sq_hilbertSchmidtNorm (uniformEigenbasis hq hm),
    uniformOp_hilbertSchmidtEnergy_eq hq hm,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr hlt).le)]

/-- `uniformOp hq hm` is a compact operator on `WeightedL2 (piUniform_pos hq hm)`. -/
theorem uniformOp_isCompactOperator {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    IsCompactOperator (uniformOp hq hm) :=
  ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (uniformOp_hilbertSchmidtEnergy_ne_top hq hm)

/-- Nonzero elements of `spectrum ℂ (uniformOp hq hm)` are precisely `q^{-k}` (`k : ℕ`). -/
theorem mem_spectrum_uniformOp_iff_of_ne_zero {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ (uniformOp hq hm) ↔ ∃ k : ℕ, μ = (q ^ (-(k : ℤ)) : ℂ) :=
  ((uniformOp_isCompactOperator hq hm).hasEigenvalue_iff_mem_spectrum hμ).symm.trans
    (hasEigenvalue_uniformOp_iff hq hm μ)

/-- Spectral theorem for the uniform random matrix Markov operator `P_m` (real `q > 1`,
`m > -1`): `uniformOp hq hm` is compact on `WeightedL2 (piUniform_pos hq hm)`, has finite
Hilbert–Schmidt norm squared `(1 - q ^ (-2 : ℤ))⁻¹`, and has eigenvalues `{q^{-k} | k : ℕ}`. -/
theorem main_thm_uniform {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    IsCompactOperator (uniformOp hq hm) ∧ (uniformOp hq hm).hilbertSchmidtNorm ^ 2 =
      (1 - q ^ (-2 : ℤ))⁻¹ ∧ ∀ μ : ℂ, Module.End.HasEigenvalue
        (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm))) μ ↔
          ∃ k : ℕ, μ = (q ^ (-(k : ℤ)) : ℂ) :=
  ⟨uniformOp_isCompactOperator hq hm, uniformOp_hilbertSchmidtNorm_sq_eq hq hm,
    hasEigenvalue_uniformOp_iff hq hm⟩

end SpectralAnalysis

/-! ### Section 4: Key $q$-Series Uniqueness Lemma and Counterexample for $m < -1$ -/

section KeyLemma

private lemma summable_norm_sq_div_piUniform {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    {μ : ℕ → ℂ} (hμ : Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 * q ^ ((i : ℝ) ^ 2 + m * (i : ℝ))) :
    Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 / piUniform q m i := by
  refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (sq_nonneg _) (piUniform_pos hq hm _).le)
    (fun i ↦ ?_) (hμ.mul_left (thetaM q m)⁻¹)
  have hpow_pos := Real.rpow_pos_of_pos (zero_lt_one.trans hq) ((i : ℝ) * ((i : ℝ) + m))
  have hinv : (piUniform q m i)⁻¹ ≤ q ^ ((i : ℝ) * ((i : ℝ) + m)) / thetaM q m := by
    simpa only [inv_div] using
      inv_anti₀ (div_pos (thetaM_pos hq hm) hpow_pos) (le_piUniform hq hm i)
  rw [div_eq_mul_inv]; refine (mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖μ i‖)).trans_eq ?_
  rw [show (i : ℝ) * ((i : ℝ) + m) = (i : ℝ) ^ 2 + m * (i : ℝ) by ring, div_eq_mul_inv]; ring

private lemma ofSeq_conj_scaleVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) {μ : ℕ → ℂ}
    (hμ : Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 * q ^ ((i : ℝ) ^ 2 + m * (i : ℝ))) (k i : ℕ) :
    conj (uniformScaleVec hq hm k i) * WeightedL2.ofSeq (hπ := piUniform_pos hq hm) μ
        (summable_norm_sq_div_piUniform hq hm hμ) i / (piUniform q m i : ℂ) =
      μ i * (q ^ k : ℂ) ^ i := by
  rw [WeightedL2.ofSeq_apply, uniformScaleVec_apply, map_mul, starRingEnd_apply, RCLike.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_pow, Complex.conj_ofReal, Complex.ofReal_pow, pow_mul]
  field_simp [Complex.ofReal_ne_zero.mpr (piUniform_ne_zero hq hm i)]

/-- Any sequence `μ : ℕ → ℂ` satisfying `∑' i, ‖μ i‖^2 q^{i^2 + m i} < ∞` pairs summably with
`(q^k)^i` for every `k : ℕ`. -/
theorem summable_seq_mul_pow {q m : ℝ} (hq : 1 < q) (hm : -1 < m) {μ : ℕ → ℂ}
    (hμ : Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 * q ^ ((i : ℝ) ^ 2 + m * (i : ℝ))) (k : ℕ) :
    Summable fun i : ℕ ↦ μ i * (q ^ k : ℂ) ^ i :=
  (WeightedL2.summable_mul_conj_div (WeightedL2.ofSeq (hπ := piUniform_pos hq hm) μ
    (summable_norm_sq_div_piUniform hq hm hμ)) (uniformScaleVec hq hm k)).congr
      fun i ↦ by rw [mul_comm (WeightedL2.ofSeq _ _ i) _]; exact ofSeq_conj_scaleVec hq hm hμ k i

/-- **Key lemma (sequence form)**: for `1 < q` and `-1 < m`, if `μ : ℕ → ℂ` satisfies
`Summable fun i ↦ ‖μ i‖ ^ 2 * q ^ ((i : ℝ) ^ 2 + m * i)` and `∑' i, μ i * (q ^ k : ℂ) ^ i = 0`
for all `k : ℕ`, then `μ i = 0` for all `i : ℕ`. -/
theorem key_lemma_seq {q m : ℝ} (hq : 1 < q) (hm : -1 < m) {μ : ℕ → ℂ}
    (hμ : Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 * q ^ ((i : ℝ) ^ 2 + m * (i : ℝ)))
    (hzero : ∀ k : ℕ, ∑' i : ℕ, μ i * (q ^ k : ℂ) ^ i = 0) : ∀ i : ℕ, μ i = 0 := fun i ↦ by
  let v := WeightedL2.ofSeq (hπ := piUniform_pos hq hm) μ (summable_norm_sq_div_piUniform hq hm hμ)
  have hv0 := eq_zero_of_inner_uniformScaleVec_eq_zero hq hm fun k ↦ by
    rw [WeightedL2.inner_eq_tsum, tsum_congr (ofSeq_conj_scaleVec hq hm hμ k), hzero k]
  rw [← WeightedL2.ofSeq_apply (hπ := piUniform_pos hq hm) μ
    (summable_norm_sq_div_piUniform hq hm hμ) i]
  exact (congrFun (congrArg DFunLike.coe hv0) i).trans (WeightedL2.zero_apply i)

/-- **Key lemma (formal power series form)**: for `1 < q`, `-1 < m`, and `f : PowerSeries ℂ`,
if `Summable fun i ↦ ‖f.coeff i‖ ^ 2 * q ^ ((i : ℝ) ^ 2 + m * i)` and
`∀ k : ℕ, ∑' i, f.coeff i * (q ^ k : ℂ) ^ i = 0`, then `f = 0`. -/
theorem key_lemma_powerSeries {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (f : PowerSeries ℂ)
    (hf : Summable fun i : ℕ ↦ ‖f.coeff i‖ ^ 2 * q ^ ((i : ℝ) ^ 2 + m * (i : ℝ)))
    (hzero : ∀ k : ℕ, ∑' i : ℕ, f.coeff i * (q ^ k : ℂ) ^ i = 0) : f = 0 :=
  PowerSeries.ext fun i ↦ by rw [map_zero]; exact key_lemma_seq hq hm hf hzero i

/-- Counterexample showing sharpness of `m > -1` in the key lemma: for `1 < q` and `m < -1`,
`μ i := (eulerB q i * q ^ i : ℂ)` satisfies `Summable fun i ↦ ‖μ i‖ ^ 2 * q ^ ((i : ℝ) ^ 2 + m * i)`
and `HasSum (fun i ↦ μ i * (q ^ k : ℂ) ^ i) 0` for all `k : ℕ`, yet `μ 0 = 1 ≠ 0`. -/
theorem key_lemma_counterexample_lt_neg_one {q m : ℝ} (hq : 1 < q) (hm : m < -1) :
    let μ : ℕ → ℂ := fun i ↦ ((eulerB q i * q ^ i : ℝ) : ℂ)
    (Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 * q ^ ((i : ℝ) ^ 2 + m * (i : ℝ))) ∧
      (∀ k : ℕ, HasSum (fun i : ℕ ↦ μ i * (q ^ k : ℂ) ^ i) 0) ∧ μ 0 = 1 ∧ μ 0 ≠ 0 := by
  intro μ; have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    ((summable_geometric_of_lt_one (Real.rpow_pos_of_pos hq0 (m + 1)).le
      (rpow_neg_lt_one (x := m + 1) hq (by linarith))).mul_left (etaInf q ^ 2)⁻¹),
    fun k ↦ ?_, by simp [μ], by simp [μ]⟩
  · dsimp [μ]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul,
      ← Real.rpow_natCast q (i * 2), Nat.cast_mul, Nat.cast_ofNat, mul_comm (i : ℝ) 2, mul_assoc]
    refine (mul_le_mul_of_nonneg_right (eulerB_sq_le hq i) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_natCast q (i * (i + 1)), ← Real.rpow_neg hq0.le,
      mul_assoc, ← Real.rpow_add hq0, ← Real.rpow_add hq0, show -((i * (i + 1) : ℕ) : ℝ) +
        (2 * (i : ℝ) + ((i : ℝ) ^ 2 + m * (i : ℝ))) = (m + 1) * (i : ℝ) by push_cast; ring,
      Real.rpow_mul hq0.le, Real.rpow_natCast]
  · have hs := Complex.hasSum_ofReal.mpr (hasSum_eulerB_mul_pow hq (Nat.succ_pos k))
    rw [Complex.ofReal_zero] at hs; exact hs.congr_fun fun i ↦ by
      dsimp [μ]; push_cast; rw [mul_assoc, pow_add, pow_one, mul_pow]; ring

end KeyLemma

end
end Papers.arxiv_2308_02232
