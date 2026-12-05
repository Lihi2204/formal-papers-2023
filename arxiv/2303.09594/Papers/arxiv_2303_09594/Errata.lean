module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Deanna
   Needell, Mojtaba Soltanalian, "One-Bit Quadratic Compressed Sensing: From Sample Abundance to
   Linear Feasibility", arXiv:2303.09594 (v1), https://arxiv.org/abs/2303.09594. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Optimization.Convex.HoffmanConstant
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2303_09594.BlockSKM
public import Papers.arxiv_2303_09594.Convergence
public import Papers.arxiv_2303_09594.GaussianMaximum
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Repaired Convergence Bounds (`arXiv:2303.09594v1`)

This module proves genuine-carrier counterexamples to the four mathematical errors in
`ISIT2023_version.tex` (`arXiv:2303.09594v1`), together with the
corresponding sharp repairs under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Erratum 1 (`\eqref{eq:150}`, Section IV-A)**: The bound
   `𝔼[‖x_i - x*‖₂²] ≤ (1 - (2λ_i - λ_i²) / κ²(B))^i ‖x_0 - x*‖₂²` with
   `κ(B) = ‖B‖_F ‖B†‖_2` is false for general linear inequality systems `B *ᵥ x ≤ b`
   (`counterexample_eq150_skm_inequality`). It holds for consistent **equality** systems `B *ᵥ x*
   = b` with full column rank (`rk_equality_expected_contraction`,
   `rk_equality_iterates_contraction`), and repairs for general inequalities `B *ᵥ x ≤ b` by
   replacing `‖B†‖₂` with the Hoffman constant `LinearProgramming.hoffmanConstant B`
   (`skm_inequality_hoffman_contraction`, `rk_inequality_hoffman_iterates_contraction`).
2. **Erratum 2 (`\eqref{St_12}`–`\eqref{St_1200}`, Section IV-C)**: Because the Motzkin row
   index `j*(G)` depends on the Gaussian sketch matrix `G`, the identity
   `𝔼_G[‖(Gᵀ * Bhat)_{j*(G)}‖₂²] = ‖Bhat‖_F²` fails (`counterexample_st12_motzkin_row_norm_sq`);
   only the upper bound `k' * ‖Bhat‖_F²` (`integral_sketched_random_row_norm_sq_le`) holds.
3. **Erratum 3 (`\eqref{NegA}`, Section IV-C)**: Under `Sᵀ * B * x* ≤ Sᵀ * b ≤ Sᵀ * B * x_i`,
   the `ℓ_∞` inequality reverses (`negA_linfty_reversal`, `counterexample_negA_linfty_reversal`).
4. **Erratum 4 (`\eqref{St_16}`–`\eqref{St_17}`, Section IV-C)**: Omitting `1 / k'` and leaving
   `c > 0` unnormalized can make `1 - c * σ_min(Bhat)² * log k' / ‖Bhat‖_F² < 0`
   (`counterexample_st16_st17_negative_factor`).

## Main declarations

- `Papers.arxiv_2303_09594.rkStep`, `Papers.arxiv_2303_09594.frobRowProb`,
  `Papers.arxiv_2303_09594.rk_equality_expected_contraction`,
  `Papers.arxiv_2303_09594.rk_equality_iterates_contraction`.
- `Papers.arxiv_2303_09594.skm_inequality_hoffman_contraction`,
  `Papers.arxiv_2303_09594.rk_inequality_hoffman_iterates_contraction`.
- `Papers.arxiv_2303_09594.counterexample_eq150_skm_inequality`.
- `Papers.arxiv_2303_09594.counterexample_st12_motzkin_row_norm_sq`.
- `Papers.arxiv_2303_09594.negA_linfty_reversal`,
  `Papers.arxiv_2303_09594.counterexample_negA_linfty_reversal`.
- `Papers.arxiv_2303_09594.counterexample_st16_st17_negative_factor`.

## Source correspondence

`ISIT2023_version.tex`:
- Section IV-A `\eqref{eq:150}` (lines 279–283): `counterexample_eq150_skm_inequality`,
  `rk_equality_expected_contraction`, `skm_inequality_hoffman_contraction`.
- Section IV-C `\eqref{St_12}`–`\eqref{St_1200}` (lines 366–386):
  `counterexample_st12_motzkin_row_norm_sq`.
- Section IV-C `\eqref{NegA}` (lines 394–398):
  `negA_linfty_reversal`, `counterexample_negA_linfty_reversal`.
- Section IV-C `\eqref{St_16}`–`\eqref{St_17}` (lines 422–434):
  `counterexample_st16_st17_negative_factor`.
-/

public section

namespace Papers.arxiv_2303_09594

open MeasureTheory Matrix
open TauCeti.Probability (stdGaussianMatrix)
open scoped BigOperators

/-! ### 1. Repaired Contraction on Consistent Equalities (`\eqref{eq:150}`) -/

section EqualityAndHoffmanRepairs

/-- Relaxed single-row Kaczmarz step `x - (lam * (B j ⬝ᵥ x - b j) / ‖B j‖₂²) • B j` for an
equality system `B *ᵥ x = b`. -/
noncomputable def rkStep {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ)
    (j : Fin M) (x : Fin n → ℝ) : Fin n → ℝ :=
  x - (lam * (B j ⬝ᵥ x - b j) / (B j ⬝ᵥ B j)) • B j

theorem rkStep_def {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ)
    (j : Fin M) (x : Fin n → ℝ) :
    rkStep B b lam j x = x - (lam * (B j ⬝ᵥ x - b j) / (B j ⬝ᵥ B j)) • B j := by
  rw [rkStep]

/-- Frobenius row-selection probability `‖B j‖₂² / ‖B‖_F²`. -/
noncomputable def frobRowProb {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (j : Fin M) : ℝ :=
  (B j ⬝ᵥ B j) / ∑ i : Fin M, B i ⬝ᵥ B i

theorem frobRowProb_def {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (j : Fin M) :
    frobRowProb B j = (B j ⬝ᵥ B j) / ∑ i : Fin M, B i ⬝ᵥ B i := by
  rw [frobRowProb]

theorem frobRowProb_nonneg {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (j : Fin M) :
    0 ≤ frobRowProb B j :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

theorem sum_frobRowProb_eq_one {M n : ℕ} {B : Matrix (Fin M) (Fin n) ℝ} (hB : B ≠ 0) :
    ∑ j : Fin M, frobRowProb B j = 1 := by
  obtain ⟨i₀, k₀, hB0⟩ : ∃ i₀ k₀, B i₀ k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hB (Matrix.ext h)
  have hden_pos : 0 < ∑ i : Fin M, B i ⬝ᵥ B i :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨k₀, Finset.mem_univ _, mul_self_pos.mpr hB0⟩⟩
  simp_rw [frobRowProb_def, ← Finset.sum_div, div_self hden_pos.ne']

/-- Sequence of iterates produced by `K` Kaczmarz equality steps `rkStep`. -/
noncomputable def rkEqIterates {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ)
    (x₀ : Fin n → ℝ) : (K : ℕ) → (Fin K → Fin M) → Fin n → ℝ
  | 0, _ => x₀
  | K + 1, js => rkStep B b lam (js (Fin.last K))
      (rkEqIterates B b lam x₀ K (fun t ↦ js t.castSucc))

@[simp]
theorem rkEqIterates_zero {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ)
    (x₀ : Fin n → ℝ) (js : Fin 0 → Fin M) :
    rkEqIterates B b lam x₀ 0 js = x₀ := by rw [rkEqIterates]

@[simp]
theorem rkEqIterates_succ {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ)
    (x₀ : Fin n → ℝ) (K : ℕ) (js : Fin (K + 1) → Fin M) :
    rkEqIterates B b lam x₀ (K + 1) js =
      rkStep B b lam (js (Fin.last K))
        (rkEqIterates B b lam x₀ K (fun t ↦ js t.castSucc)) := by rw [rkEqIterates]

section L2OpBounds
open scoped Matrix.Norms.L2Operator

private lemma pinv_mul_eq_one_of_mulVec_injective {M n : ℕ} {B : Matrix (Fin M) (Fin n) ℝ}
    (hB : Function.Injective B.mulVec) :
    B.pinv * B = 1 := by
  have hunit : IsUnit (Bᴴ * B) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B).mpr hB
  rw [Matrix.pinv_eq_of_mulVec_injective hB, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (Bᴴ * B) ((isUnit_iff_isUnit_det _).mp hunit)

private lemma dotProduct_le_opNorm_pinv_sq_mul {M n : ℕ} {B : Matrix (Fin M) (Fin n) ℝ}
    (hB : Function.Injective B.mulVec) (u : Fin n → ℝ) :
    u ⬝ᵥ u ≤ ‖B.pinv‖ ^ 2 * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) := by
  have hpinv : B.pinv * B = 1 := pinv_mul_eq_one_of_mulVec_injective hB
  have hu : u = B.pinv *ᵥ (B *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, hpinv, one_mulVec]
  have hnorm := B.pinv.l2_opNorm_mulVec (WithLp.toLp 2 (B *ᵥ u))
  have hlhs : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (B.pinv *ᵥ B *ᵥ u)‖ ^ 2 = u ⬝ᵥ u := by
    rw [← hu]
    change ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hrhs : ‖WithLp.toLp 2 (B *ᵥ u)‖ ^ 2 = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [hlhs, mul_pow, hrhs] at hsq
  exact hsq

private lemma sum_frob_mul_opNorm_pinv_sq_ge_one {M n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin M) (Fin n) ℝ} (hB : Function.Injective B.mulVec) :
    1 ≤ (∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) * ‖B.pinv‖ ^ 2 := by
  let k₀ : Fin n := ⟨0, hn⟩
  let u : Fin n → ℝ := Pi.single k₀ 1
  have hu : u ⬝ᵥ u = 1 := by
    rw [dotProduct, Finset.sum_eq_single k₀]
    · simp [u]
    · intro b _ hb; simp [u, hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hle := dotProduct_le_opNorm_pinv_sq_mul hB u
  rw [hu] at hle
  have hBu : (B *ᵥ u) ⬝ᵥ (B *ᵥ u) = ∑ i : Fin M, B i k₀ ^ 2 := by
    have hmul : B *ᵥ u = fun i : Fin M ↦ B i k₀ := by
      ext i; simp [u, Matrix.mulVec_single]
    rw [hmul]; simp [dotProduct, sq]
  rw [hBu] at hle
  have hFrob : ∑ i : Fin M, B i k₀ ^ 2 ≤ ∑ i : Fin M, ∑ k : Fin n, B i k ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (B i k)) (Finset.mem_univ k₀)
  have hmul := mul_le_mul_of_nonneg_left hFrob (sq_nonneg ‖B.pinv‖)
  linarith

/-- **Repaired `\eqref{eq:150}` on consistent linear equalities (`B *ᵥ x* = b`)**:
for any full-column-rank matrix `B : Matrix (Fin M) (Fin n) ℝ` (`0 < n`,
`Function.Injective B.mulVec`), target `x*` with `B *ᵥ x* = b`, and `0 ≤ lam ≤ 2`, a single
Frobenius-weighted randomized Kaczmarz step contracts squared distance by at most
`1 - lam * (2 - lam) / (‖B‖_F² * ‖B.pinv‖²) ∈ [0, 1]`. -/
theorem rk_equality_expected_contraction {M n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin M) (Fin n) ℝ} (hB : Function.Injective B.mulVec) (b : Fin M → ℝ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (x xStar : Fin n → ℝ)
    (hxStar : B *ᵥ xStar = b) :
    ∑ j : Fin M, frobRowProb B j * ((rkStep B b lam j x - xStar) ⬝ᵥ (rkStep B b lam j x - xStar)) ≤
      (1 - lam * (2 - lam) / ((∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) * ‖B.pinv‖ ^ 2)) *
        ((x - xStar) ⬝ᵥ (x - xStar)) := by
  let u : Fin n → ℝ := x - xStar
  let F : ℝ := ∑ i : Fin M, B i ⬝ᵥ B i
  have hF_eq : F = ∑ i : Fin M, ∑ k : Fin n, B i k ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [dotProduct, sq]
  have hB_ne : B ≠ 0 := by
    intro h0
    have heq := hB (show B *ᵥ Pi.single ⟨0, hn⟩ (1 : ℝ) = B *ᵥ 0 by
      rw [h0, Matrix.zero_mulVec, Matrix.zero_mulVec])
    exact absurd (congrFun heq ⟨0, hn⟩) (by simp)
  obtain ⟨i₀, k₀, hB0⟩ : ∃ i₀ k₀, B i₀ k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hB_ne (Matrix.ext h)
  have hF_pos : 0 < F :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨k₀, Finset.mem_univ _, mul_self_pos.mpr hB0⟩⟩
  have hrow_id : ∀ j : Fin M,
      frobRowProb B j * ((rkStep B b lam j x - xStar) ⬝ᵥ (rkStep B b lam j x - xStar)) =
        frobRowProb B j * (u ⬝ᵥ u) - lam * (2 - lam) * (B j ⬝ᵥ u) ^ 2 / F := by
    intro j
    have hbj : b j = B j ⬝ᵥ xStar := (congrFun hxStar j).symm
    have hres : B j ⬝ᵥ x - b j = B j ⬝ᵥ u := by rw [hbj, dotProduct_sub]
    by_cases hj : B j = 0
    · simp [frobRowProb_def, rkStep_def, hj]
    · have hjj_pos : 0 < B j ⬝ᵥ B j := by
        simpa using dotProduct_star_self_pos_iff.mpr hj
      set c : ℝ := lam * (B j ⬝ᵥ u) / (B j ⬝ᵥ B j)
      have hdiff : rkStep B b lam j x - xStar = u - c • B j := by
        simp only [rkStep_def, u, hres, c]; abel
      have hnorm : (rkStep B b lam j x - xStar) ⬝ᵥ (rkStep B b lam j x - xStar) =
          u ⬝ᵥ u - lam * (2 - lam) * (B j ⬝ᵥ u) ^ 2 / (B j ⬝ᵥ B j) := by
        rw [hdiff, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        dsimp only [c]
        rw [dotProduct_comm (B j) u]
        field_simp [hjj_pos.ne']
        ring
      rw [hnorm, frobRowProb_def]
      change ((B j ⬝ᵥ B j) / F) * _ = ((B j ⬝ᵥ B j) / F) * (u ⬝ᵥ u) - _
      field_simp [hF_pos.ne', hjj_pos.ne']
  simp_rw [hrow_id, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_frobRowProb_eq_one hB_ne, one_mul,
    ← Finset.sum_div, ← Finset.mul_sum]
  have hBu_sum : ∑ j : Fin M, (B j ⬝ᵥ u) ^ 2 = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
    simp [Matrix.mulVec, dotProduct, sq]
  rw [hBu_sum, hF_eq]
  have hpinv_le := dotProduct_le_opNorm_pinv_sq_mul hB u
  have hge1 := sum_frob_mul_opNorm_pinv_sq_ge_one hn hB
  have hpinv_pos : 0 < ‖B.pinv‖ := by
    by_contra h0
    have hz : ‖B.pinv‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    simp [hz] at hge1
    linarith
  have hdiv_pinv : (u ⬝ᵥ u) / ‖B.pinv‖ ^ 2 ≤ (B *ᵥ u) ⬝ᵥ (B *ᵥ u) :=
    (div_le_iff₀ (sq_pos_of_ne_zero hpinv_pos.ne')).mpr (by linarith)
  have hlam_nonneg : 0 ≤ lam * (2 - lam) := mul_nonneg hlam0 (sub_nonneg.mpr hlam2)
  have hF_pos' : 0 < ∑ i : Fin M, ∑ k : Fin n, B i k ^ 2 := by rwa [← hF_eq]
  have hsub : lam * (2 - lam) * ((u ⬝ᵥ u) / ‖B.pinv‖ ^ 2) /
        (∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) ≤
      lam * (2 - lam) * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) / (∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_pinv hlam_nonneg) hF_pos'.le
  have halg :
      lam * (2 - lam) * ((u ⬝ᵥ u) / ‖B.pinv‖ ^ 2) / (∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) =
        lam * (2 - lam) / ((∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) * ‖B.pinv‖ ^ 2) * (u ⬝ᵥ u) := by
    ring
  rw [halg] at hsub
  rw [sub_mul, one_mul]
  exact sub_le_sub_left hsub (u ⬝ᵥ u)

private def finSnocEquiv (M K : ℕ) : (Fin M × (Fin K → Fin M)) ≃ (Fin (K + 1) → Fin M) where
  toFun p := Fin.snoc p.2 p.1
  invFun f := (f (Fin.last K), fun t : Fin K ↦ f t.castSucc)
  left_inv p := by ext <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  right_inv f := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp

/-- **Repaired $K$-step geometric contraction for `\eqref{eq:150}` on consistent equalities
`B *ᵥ x* = b`**. -/
theorem rk_equality_iterates_contraction {M n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin M) (Fin n) ℝ} (hB : Function.Injective B.mulVec) (b : Fin M → ℝ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (x₀ xStar : Fin n → ℝ)
    (hxStar : B *ᵥ xStar = b) (K : ℕ) :
    ∑ js : Fin K → Fin M,
        (∏ t : Fin K, frobRowProb B (js t)) *
          ((rkEqIterates B b lam x₀ K js - xStar) ⬝ᵥ
            (rkEqIterates B b lam x₀ K js - xStar)) ≤
      (1 - lam * (2 - lam) / ((∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) * ‖B.pinv‖ ^ 2)) ^ K *
        ((x₀ - xStar) ⬝ᵥ (x₀ - xStar)) := by
  let ρ : ℝ := 1 - lam * (2 - lam) / ((∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) * ‖B.pinv‖ ^ 2)
  have hge1 := sum_frob_mul_opNorm_pinv_sq_ge_one hn hB
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp only [ρ]
    rw [sub_nonneg, div_le_one (by linarith)]
    have hlam_le : lam * (2 - lam) ≤ 1 := by nlinarith [sq_nonneg (lam - 1)]
    exact hlam_le.trans hge1
  induction K with
  | zero => simp
  | succ K ih =>
    let e := finSnocEquiv M K
    rw [← Fintype.sum_equiv e (fun p : Fin M × (Fin K → Fin M) ↦
      (∏ t : Fin (K + 1), frobRowProb B (e p t)) *
        ((rkEqIterates B b lam x₀ (K + 1) (e p) - xStar) ⬝ᵥ
          (rkEqIterates B b lam x₀ (K + 1) (e p) - xStar))) _ (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ (prev : Fin K → Fin M) (j : Fin M),
        (∏ t : Fin (K + 1), frobRowProb B (e (j, prev) t)) *
            ((rkEqIterates B b lam x₀ (K + 1) (e (j, prev)) - xStar) ⬝ᵥ
              (rkEqIterates B b lam x₀ (K + 1) (e (j, prev)) - xStar)) =
          (∏ t : Fin K, frobRowProb B (prev t)) *
            (frobRowProb B j *
              ((rkStep B b lam j (rkEqIterates B b lam x₀ K prev) - xStar) ⬝ᵥ
                (rkStep B b lam j (rkEqIterates B b lam x₀ K prev) - xStar))) := by
      intro prev j
      have hlast : e (j, prev) (Fin.last K) = j := by simp [e, finSnocEquiv]
      have hcast : (fun t : Fin K ↦ e (j, prev) t.castSucc) = prev := by
        ext t; simp [e, finSnocEquiv]
      have hprod : ∏ t : Fin (K + 1), frobRowProb B (e (j, prev) t) =
          frobRowProb B j * ∏ t : Fin K, frobRowProb B (prev t) := by
        rw [Fin.prod_univ_castSucc, hlast, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have := congrFun hcast t
        rw [this]
      rw [rkEqIterates_succ, hlast, hcast, hprod]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    calc
      ∑ prev : Fin K → Fin M, (∏ t : Fin K, frobRowProb B (prev t)) *
          ∑ j : Fin M, frobRowProb B j *
            ((rkStep B b lam j (rkEqIterates B b lam x₀ K prev) - xStar) ⬝ᵥ
              (rkStep B b lam j (rkEqIterates B b lam x₀ K prev) - xStar))
        ≤ ∑ prev : Fin K → Fin M, (∏ t : Fin K, frobRowProb B (prev t)) *
            (ρ * ((rkEqIterates B b lam x₀ K prev - xStar) ⬝ᵥ
              (rkEqIterates B b lam x₀ K prev - xStar))) := by
            refine Finset.sum_le_sum fun prev _ ↦ mul_le_mul_of_nonneg_left
              (rk_equality_expected_contraction hn hB b hlam0 hlam2 _ xStar hxStar)
              (Finset.prod_nonneg fun t _ ↦ frobRowProb_nonneg B (prev t))
      _ = ρ * ∑ prev : Fin K → Fin M, (∏ t : Fin K, frobRowProb B (prev t)) *
            ((rkEqIterates B b lam x₀ K prev - xStar) ⬝ᵥ
              (rkEqIterates B b lam x₀ K prev - xStar)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun prev _ ↦ by ring
      _ ≤ ρ * (ρ ^ K * ((x₀ - xStar) ⬝ᵥ (x₀ - xStar))) :=
            mul_le_mul_of_nonneg_left ih hρ_nonneg
      _ = ρ ^ (K + 1) * ((x₀ - xStar) ⬝ᵥ (x₀ - xStar)) := by rw [pow_succ']; ring

end L2OpBounds

/-! ### 2. Repaired Inequality Contraction via Hoffman Constant (`\eqref{eq:150}`) -/

/-- Sequence of iterates produced by `K` relaxed single-row SKM steps `skmSingleStep`. -/
noncomputable def rkIneqIterates {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ)
    (lam : ℝ) (x₀ : Fin n → ℝ) : (K : ℕ) → (Fin K → Fin M) → Fin n → ℝ
  | 0, _ => x₀
  | K + 1, js => skmSingleStep B b lam (js (Fin.last K))
      (rkIneqIterates B b lam x₀ K (fun t ↦ js t.castSucc))

@[simp]
theorem rkIneqIterates_zero {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ)
    (x₀ : Fin n → ℝ) (js : Fin 0 → Fin M) :
    rkIneqIterates B b lam x₀ 0 js = x₀ := by rw [rkIneqIterates]

@[simp]
theorem rkIneqIterates_succ {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ)
    (x₀ : Fin n → ℝ) (K : ℕ) (js : Fin (K + 1) → Fin M) :
    rkIneqIterates B b lam x₀ (K + 1) js =
      skmSingleStep B b lam (js (Fin.last K))
        (rkIneqIterates B b lam x₀ K (fun t ↦ js t.castSucc)) := by rw [rkIneqIterates]

private lemma one_le_frob_mul_hoffmanConstant_sq {M n : ℕ} {B : Matrix (Fin M) (Fin n) ℝ}
    (hB : B ≠ 0) :
    1 ≤ (∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) * LinearProgramming.hoffmanConstant B ^ 2 := by
  obtain ⟨i₀, k₀, hB0⟩ : ∃ i₀ k₀, B i₀ k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hB (Matrix.ext h)
  have hrow_ne : B i₀ ≠ 0 := fun h0 ↦ hB0 (congrFun h0 k₀)
  have hsurj : LinearProgramming.IsHoffmanSurjectiveIndexSet B {i₀} :=
    (LinearProgramming.isHoffmanSurjectiveIndexSet_singleton_iff B i₀).mpr hrow_ne
  have hinv := LinearProgramming.inv_hoffmanSubsetModulus_le_hoffmanConstant B
    (Finset.singleton_nonempty i₀) hsurj
  rw [LinearProgramming.hoffmanSubsetModulus_singleton] at hinv
  have hrow_pos : 0 < ∑ k : Fin n, B i₀ k ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ _, sq_pos_of_ne_zero hB0⟩
  have hsqrt_pos : 0 < Real.sqrt (∑ k : Fin n, B i₀ k ^ 2) := Real.sqrt_pos.mpr hrow_pos
  have h1 : 1 ≤ Real.sqrt (∑ k : Fin n, B i₀ k ^ 2) * LinearProgramming.hoffmanConstant B := by
    calc (1 : ℝ) = Real.sqrt (∑ k : Fin n, B i₀ k ^ 2) *
          (Real.sqrt (∑ k : Fin n, B i₀ k ^ 2))⁻¹ := (mul_inv_cancel₀ hsqrt_pos.ne').symm
      _ ≤ Real.sqrt (∑ k : Fin n, B i₀ k ^ 2) * LinearProgramming.hoffmanConstant B :=
          mul_le_mul_of_nonneg_left hinv hsqrt_pos.le
  have hsq : 1 ≤ (∑ k : Fin n, B i₀ k ^ 2) * LinearProgramming.hoffmanConstant B ^ 2 := by
    have := pow_le_pow_left₀ zero_le_one h1 2
    rwa [one_pow, mul_pow, Real.sq_sqrt hrow_pos.le] at this
  have hFrob : ∑ k : Fin n, B i₀ k ^ 2 ≤ ∑ i : Fin M, ∑ k : Fin n, B i k ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  exact hsq.trans (mul_le_mul_of_nonneg_right hFrob (sq_nonneg _))

/-- **Repaired `\eqref{eq:150}` for general linear inequality systems `B *ᵥ x ≤ b`**:
replacing the pseudoinverse norm `‖B†‖₂` with the Hoffman constant
`LinearProgramming.hoffmanConstant B` yields the valid contraction bound
`1 - lam * (2 - lam) / (‖B‖_F² * hoffmanConstant B ^ 2)` in `[0, 1]`. -/
theorem skm_inequality_hoffman_contraction {M n : ℕ} {B : Matrix (Fin M) (Fin n) ℝ}
    (hB : B ≠ 0) (b : Fin M → ℝ) (hne : (B.halfspacePolyhedron b).Nonempty)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (x : Fin n → ℝ) :
    ∑ j : Fin M, frobRowProb B j *
        distSetSq (B.halfspacePolyhedron b) (skmSingleStep B b lam j x) ≤
      (1 - lam * (2 - lam) /
          ((∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) * LinearProgramming.hoffmanConstant B ^ 2)) *
        distSetSq (B.halfspacePolyhedron b) x := by
  let P : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | ∀ j : Fin M, inner ℝ ((WithLp.equiv 2 (Fin n → ℝ)).symm (B j)) z ≤ b j}
  have hP_iff : ∀ z : EuclideanSpace ℝ (Fin n), z ∈ P ↔ z.ofLp ∈ B.halfspacePolyhedron b := by
    intro z
    simp only [P, Set.mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec]
    refine forall_congr' fun j ↦ ?_
    simp [dotProduct, mul_comm]
  have hP_ne : P.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨(WithLp.equiv 2 (Fin n → ℝ)).symm x₀, (hP_iff _).mpr hx₀⟩
  have hP_poly : TauCeti.IsConvexPolyhedron P :=
    TauCeti.isConvexPolyhedron_halfspaceInter
      (fun j ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (B j)) b
  let p : EuclideanSpace ℝ (Fin n) :=
    GameTheory.hilbertProjection P hP_ne hP_poly.isClosed.isComplete hP_poly.convex
      (WithLp.toLp 2 x)
  have hp_mem : p.ofLp ∈ B.halfspacePolyhedron b :=
    (hP_iff p).mp (GameTheory.hilbertProjection_mem P hP_ne hP_poly.isClosed.isComplete
      hP_poly.convex (WithLp.toLp 2 x))
  let xStar : Fin n → ℝ := p.ofLp
  have hxStar_mem : B *ᵥ xStar ≤ b := Matrix.mem_halfspacePolyhedron_iff.mp hp_mem
  have hdist_eq : distSetSq (B.halfspacePolyhedron b) x = (x - xStar) ⬝ᵥ (x - xStar) := by
    refine le_antisymm (distSetSq_le_of_mem hp_mem x) ?_
    rw [distSetSq_def]
    have hinf_le : ‖WithLp.toLp 2 x - p‖ ≤
        Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' B.halfspacePolyhedron b) := by
      have hp_norm := GameTheory.norm_sub_hilbertProjection_eq_iInf P hP_ne
        hP_poly.isClosed.isComplete hP_poly.convex (WithLp.toLp 2 x)
      rw [hp_norm, Metric.infDist_eq_iInf]
      have hne_im : (WithLp.toLp 2 '' B.halfspacePolyhedron b).Nonempty := by
        obtain ⟨z₀, hz₀⟩ := hne; exact ⟨WithLp.toLp 2 z₀, z₀, hz₀, rfl⟩
      have : Nonempty (WithLp.toLp 2 '' B.halfspacePolyhedron b) := hne_im.to_subtype
      refine le_ciInf fun ⟨y, z, hz, hy⟩ ↦ ?_
      have hzp : WithLp.toLp 2 z ∈ P := (hP_iff _).mpr hz
      have hbdd : BddBelow (Set.range fun w : P ↦ ‖WithLp.toLp 2 x - w.1‖) :=
        ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      have hle := ciInf_le hbdd ⟨WithLp.toLp 2 z, hzp⟩
      simpa [dist_eq_norm, ← hy] using hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hinf_le 2
    have hnorm_sq : ‖WithLp.toLp 2 x - p‖ ^ 2 = (x - xStar) ⬝ᵥ (x - xStar) := by
      have hsub : WithLp.toLp 2 x - p = WithLp.toLp 2 (x - xStar) := rfl
      rw [hsub, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rwa [hnorm_sq] at hsq
  obtain ⟨zHof, hzHof_mem, hzHof_bd⟩ := LinearProgramming.hoffman_error_bound B b hne x
  have hz_dist : (x - xStar) ⬝ᵥ (x - xStar) ≤ (zHof - x) ⬝ᵥ (zHof - x) := by
    rw [← hdist_eq]
    have hsym : (zHof - x) ⬝ᵥ (zHof - x) = (x - zHof) ⬝ᵥ (x - zHof) := by
      rw [show zHof - x = -(x - zHof) by abel, neg_dotProduct, dotProduct_neg, neg_neg]
    rw [hsym]
    exact distSetSq_le_of_mem hzHof_mem x
  have hhof_sq :
      (x - xStar) ⬝ᵥ (x - xStar) ≤
        LinearProgramming.hoffmanConstant B ^ 2 *
          ∑ j : Fin M, (max ((B *ᵥ x) j - b j) 0) ^ 2 := by
    have hnonneg : 0 ≤ LinearProgramming.hoffmanConstant B *
        Real.sqrt (∑ j : Fin M, (max 0 ((B *ᵥ x) j - b j)) ^ 2) :=
      mul_nonneg (LinearProgramming.hoffmanConstant_nonneg B) (Real.sqrt_nonneg _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hzHof_bd 2
    have hsum_nn : 0 ≤ ∑ j : Fin M, (max 0 ((B *ᵥ x) j - b j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      Real.sq_sqrt hsum_nn] at hsq
    have hz_dot : (zHof - x) ⬝ᵥ (zHof - x) = ∑ k : Fin n, (zHof k - x k) ^ 2 := by
      simp [dotProduct, sq]
    have hmax_comm :
        ∑ j : Fin M, (max 0 ((B *ᵥ x) j - b j)) ^ 2 =
          ∑ j : Fin M, (max ((B *ᵥ x) j - b j) 0) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [max_comm]
    rw [← hz_dot, hmax_comm] at hsq
    exact hz_dist.trans hsq
  obtain ⟨i₀, k₀, hB0⟩ : ∃ i₀ k₀, B i₀ k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hB (Matrix.ext h)
  let F : ℝ := ∑ i : Fin M, B i ⬝ᵥ B i
  have hF_eq : F = ∑ i : Fin M, ∑ k : Fin n, B i k ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [dotProduct, sq]
  have hF_pos : 0 < F :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨k₀, Finset.mem_univ _, mul_self_pos.mpr hB0⟩⟩
  have hrow_step : ∀ j : Fin M,
      frobRowProb B j * distSetSq (B.halfspacePolyhedron b) (skmSingleStep B b lam j x) ≤
        frobRowProb B j * ((x - xStar) ⬝ᵥ (x - xStar)) -
          lam * (2 - lam) * (max ((B *ᵥ x) j - b j) 0) ^ 2 / F := by
    intro j
    have hdist_j :
        distSetSq (B.halfspacePolyhedron b) (skmSingleStep B b lam j x) ≤
          (skmSingleStep B b lam j x - xStar) ⬝ᵥ (skmSingleStep B b lam j x - xStar) :=
      distSetSq_le_of_mem hp_mem _
    have hle_j :
        frobRowProb B j *
            distSetSq (B.halfspacePolyhedron b) (skmSingleStep B b lam j x) ≤
          frobRowProb B j *
            ((skmSingleStep B b lam j x - xStar) ⬝ᵥ (skmSingleStep B b lam j x - xStar)) :=
      mul_le_mul_of_nonneg_left hdist_j (frobRowProb_nonneg B j)
    refine hle_j.trans ?_
    by_cases hviol : B j ⬝ᵥ x ≤ b j
    · have hmax0 : max ((B *ᵥ x) j - b j) 0 = 0 := by
        rw [max_eq_right]; exact sub_nonpos.mpr hviol
      rw [skmSingleStep_of_le B b lam hviol, hmax0, sq, zero_mul, mul_zero, zero_div, sub_zero]
    · have hBj_ne : B j ≠ 0 := by
        intro h0
        have hxS : B j ⬝ᵥ xStar ≤ b j := hxStar_mem j
        simp [h0] at hviol hxS
        linarith
      have hjj_pos : 0 < B j ⬝ᵥ B j := by
        simpa using dotProduct_star_self_pos_iff.mpr hBj_ne
      set rPos : ℝ := max (B j ⬝ᵥ x - b j) 0
      set c : ℝ := lam * rPos / (B j ⬝ᵥ B j)
      have hdiff : skmSingleStep B b lam j x - xStar = (x - xStar) - c • B j := by
        simp only [skmSingleStep_def, rPos, c]; abel
      have hnorm :
          (skmSingleStep B b lam j x - xStar) ⬝ᵥ (skmSingleStep B b lam j x - xStar) =
            (x - xStar) ⬝ᵥ (x - xStar) - 2 * c * (B j ⬝ᵥ (x - xStar)) +
              c ^ 2 * (B j ⬝ᵥ B j) := by
        rw [hdiff, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm (B j) (x - xStar)]
        ring
      have hrPos_nn : 0 ≤ rPos := le_max_right _ 0
      have hrPos_le : rPos ≤ B j ⬝ᵥ (x - xStar) := by
        have hxStar_j : B j ⬝ᵥ xStar ≤ b j := hxStar_mem j
        rw [dotProduct_sub]
        exact max_le (sub_le_sub_left hxStar_j _) (by linarith)
      have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hlam0 hrPos_nn) hjj_pos.le
      have h2c : 2 * c * rPos ≤ 2 * c * (B j ⬝ᵥ (x - xStar)) :=
        mul_le_mul_of_nonneg_left hrPos_le (mul_nonneg zero_le_two hc_nn)
      have halg : 2 * c * rPos - c ^ 2 * (B j ⬝ᵥ B j) =
          lam * (2 - lam) * rPos ^ 2 / (B j ⬝ᵥ B j) := by
        dsimp only [c]; field_simp [hjj_pos.ne']
      have hstep_le :
          (skmSingleStep B b lam j x - xStar) ⬝ᵥ (skmSingleStep B b lam j x - xStar) ≤
            (x - xStar) ⬝ᵥ (x - xStar) - lam * (2 - lam) * rPos ^ 2 / (B j ⬝ᵥ B j) := by
        rw [hnorm]; linarith
      have hmul := mul_le_mul_of_nonneg_left hstep_le (frobRowProb_nonneg B j)
      have hprod_eq :
          frobRowProb B j *
              ((x - xStar) ⬝ᵥ (x - xStar) - lam * (2 - lam) * rPos ^ 2 / (B j ⬝ᵥ B j)) =
            frobRowProb B j * ((x - xStar) ⬝ᵥ (x - xStar)) -
              lam * (2 - lam) * (max ((B *ᵥ x) j - b j) 0) ^ 2 / F := by
        rw [frobRowProb_def]
        change ((B j ⬝ᵥ B j) / F) * _ = ((B j ⬝ᵥ B j) / F) * _ - _
        have hr_eq : (B *ᵥ x) j - b j = B j ⬝ᵥ x - b j := rfl
        rw [hr_eq]
        field_simp [hF_pos.ne', hjj_pos.ne']
        ring
      rwa [hprod_eq] at hmul
  calc
    ∑ j : Fin M, frobRowProb B j *
        distSetSq (B.halfspacePolyhedron b) (skmSingleStep B b lam j x)
      ≤ ∑ j : Fin M, (frobRowProb B j * ((x - xStar) ⬝ᵥ (x - xStar)) -
          lam * (2 - lam) * (max ((B *ᵥ x) j - b j) 0) ^ 2 / F) := Finset.sum_le_sum fun j _ ↦
            hrow_step j
    _ = ((x - xStar) ⬝ᵥ (x - xStar)) -
          lam * (2 - lam) * (∑ j : Fin M, (max ((B *ᵥ x) j - b j) 0) ^ 2) / F := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_frobRowProb_eq_one hB, one_mul,
            ← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ (1 - lam * (2 - lam) /
          ((∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) * LinearProgramming.hoffmanConstant B ^ 2)) *
          distSetSq (B.halfspacePolyhedron b) x := by
          rw [hdist_eq, sub_mul, one_mul]
          refine sub_le_sub_left ?_ ((x - xStar) ⬝ᵥ (x - xStar))
          have hH_pos : 0 < LinearProgramming.hoffmanConstant B :=
            LinearProgramming.hoffmanConstant_pos_of_ne_zero hB
          have hdiv_res :
              ((x - xStar) ⬝ᵥ (x - xStar)) / LinearProgramming.hoffmanConstant B ^ 2 ≤
                ∑ j : Fin M, (max ((B *ᵥ x) j - b j) 0) ^ 2 :=
            (div_le_iff₀ (sq_pos_of_ne_zero hH_pos.ne')).mpr (by linarith [hhof_sq])
          have hlam_nn : 0 ≤ lam * (2 - lam) := mul_nonneg hlam0 (sub_nonneg.mpr hlam2)
          have h1 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv_res hlam_nn) hF_pos.le
          have halg :
              lam * (2 - lam) *
                  (((x - xStar) ⬝ᵥ (x - xStar)) / LinearProgramming.hoffmanConstant B ^ 2) / F =
                lam * (2 - lam) /
                  ((∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) *
                    LinearProgramming.hoffmanConstant B ^ 2) * ((x - xStar) ⬝ᵥ (x - xStar)) := by
            rw [hF_eq]; ring
          rwa [halg] at h1

/-- **Repaired $K$-step geometric contraction for general inequalities via Hoffman constant**. -/
theorem rk_inequality_hoffman_iterates_contraction {M n : ℕ} {B : Matrix (Fin M) (Fin n) ℝ}
    (hB : B ≠ 0) (b : Fin M → ℝ) (hne : (B.halfspacePolyhedron b).Nonempty)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (x₀ : Fin n → ℝ) (K : ℕ) :
    ∑ js : Fin K → Fin M,
        (∏ t : Fin K, frobRowProb B (js t)) *
          distSetSq (B.halfspacePolyhedron b) (rkIneqIterates B b lam x₀ K js) ≤
      (1 - lam * (2 - lam) /
          ((∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) * LinearProgramming.hoffmanConstant B ^ 2)) ^ K *
        distSetSq (B.halfspacePolyhedron b) x₀ := by
  let ρ : ℝ := 1 - lam * (2 - lam) /
    ((∑ i : Fin M, ∑ k : Fin n, B i k ^ 2) * LinearProgramming.hoffmanConstant B ^ 2)
  have hge1 := one_le_frob_mul_hoffmanConstant_sq hB
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp only [ρ]
    rw [sub_nonneg, div_le_one (by linarith)]
    have hlam_le : lam * (2 - lam) ≤ 1 := by nlinarith [sq_nonneg (lam - 1)]
    exact hlam_le.trans hge1
  induction K with
  | zero => simp
  | succ K ih =>
    let e := finSnocEquiv M K
    rw [← Fintype.sum_equiv e (fun p : Fin M × (Fin K → Fin M) ↦
      (∏ t : Fin (K + 1), frobRowProb B (e p t)) *
        distSetSq (B.halfspacePolyhedron b) (rkIneqIterates B b lam x₀ (K + 1) (e p)))
      _ (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ (prev : Fin K → Fin M) (j : Fin M),
        (∏ t : Fin (K + 1), frobRowProb B (e (j, prev) t)) *
            distSetSq (B.halfspacePolyhedron b) (rkIneqIterates B b lam x₀ (K + 1) (e (j, prev))) =
          (∏ t : Fin K, frobRowProb B (prev t)) *
            (frobRowProb B j *
              distSetSq (B.halfspacePolyhedron b)
                (skmSingleStep B b lam j (rkIneqIterates B b lam x₀ K prev))) := by
      intro prev j
      have hlast : e (j, prev) (Fin.last K) = j := by simp [e, finSnocEquiv]
      have hcast : (fun t : Fin K ↦ e (j, prev) t.castSucc) = prev := by
        ext t; simp [e, finSnocEquiv]
      have hprod : ∏ t : Fin (K + 1), frobRowProb B (e (j, prev) t) =
          frobRowProb B j * ∏ t : Fin K, frobRowProb B (prev t) := by
        rw [Fin.prod_univ_castSucc, hlast, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have := congrFun hcast t; rw [this]
      rw [rkIneqIterates_succ, hlast, hcast, hprod]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    calc
      ∑ prev : Fin K → Fin M, (∏ t : Fin K, frobRowProb B (prev t)) *
          ∑ j : Fin M, frobRowProb B j *
            distSetSq (B.halfspacePolyhedron b)
              (skmSingleStep B b lam j (rkIneqIterates B b lam x₀ K prev))
        ≤ ∑ prev : Fin K → Fin M, (∏ t : Fin K, frobRowProb B (prev t)) *
            (ρ * distSetSq (B.halfspacePolyhedron b) (rkIneqIterates B b lam x₀ K prev)) := by
            refine Finset.sum_le_sum fun prev _ ↦ mul_le_mul_of_nonneg_left
              (skm_inequality_hoffman_contraction hB b hne hlam0 hlam2 _)
              (Finset.prod_nonneg fun t _ ↦ frobRowProb_nonneg B (prev t))
      _ = ρ * ∑ prev : Fin K → Fin M, (∏ t : Fin K, frobRowProb B (prev t)) *
            distSetSq (B.halfspacePolyhedron b) (rkIneqIterates B b lam x₀ K prev) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun prev _ ↦ by ring
      _ ≤ ρ * (ρ ^ K * distSetSq (B.halfspacePolyhedron b) x₀) :=
            mul_le_mul_of_nonneg_left ih hρ_nonneg
      _ = ρ ^ (K + 1) * distSetSq (B.halfspacePolyhedron b) x₀ := by rw [pow_succ']; ring

end EqualityAndHoffmanRepairs

/-! ### 3. Counterexample 1: `\eqref{eq:150}` Fails for General Inequalities -/

section CounterexampleEq150

open scoped Matrix.Norms.L2Operator in
/-- **Erratum 1 (`\eqref{eq:150}`, Section IV-A, lines 279–283)**:
the bound `𝔼[‖x_1 - x*‖₂²] ≤ (1 - (2λ - λ²) / (‖B‖_F² ‖B†‖₂²)) ‖x_0 - x*‖₂²` fails on
consistent linear inequality systems `B *ᵥ x ≤ b`: for the `4 × 2` system below with `λ = 1`,
`xStar = ![0, 0]` is the exact Euclidean projection of `x₀ = ![0, 1]` onto the feasible
polyhedron `{x | B *ᵥ x ≤ b}`, `‖B‖_F² = 401 / 100`, `‖B.pinv‖ ≤ 1` (so the RHS bound is at
most `301 / 401`), yet for *every* row `j : Fin 4`,
`(skmSingleStep B b 1 j x₀ - xStar) ⬝ᵥ (skmSingleStep B b 1 j x₀ - xStar) ≥ 100 / 101 > 301 / 401`.
-/
theorem counterexample_eq150_skm_inequality :
    let B : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun (i : Fin 4) (k : Fin 2) ↦
        match i.val, k.val with
        | 0, 0 => 1
        | 1, 0 => -1
        | 1, 1 => (1 / 10 : ℝ)
        | 2, 0 => -1
        | 3, 1 => 1
        | _, _ => 0
    let b : Fin 4 → ℝ := ![0, 0, 0, 1]
    let x₀ : Fin 2 → ℝ := ![0, 1]
    let xStar : Fin 2 → ℝ := ![0, 0]
    B *ᵥ xStar ≤ b ∧
      (∀ z : Fin 2 → ℝ, B *ᵥ z ≤ b → (x₀ - xStar) ⬝ᵥ (x₀ - xStar) ≤ (x₀ - z) ⬝ᵥ (x₀ - z)) ∧
      Function.Injective B.mulVec ∧
      ∑ i : Fin 4, ∑ k : Fin 2, B i k ^ 2 = (401 / 100 : ℝ) ∧
      ‖B.pinv‖ ≤ 1 ∧
      0 < ‖B.pinv‖ ∧
      (1 - (2 * (1 : ℝ) - 1 ^ 2) / ((∑ i : Fin 4, ∑ k : Fin 2, B i k ^ 2) * ‖B.pinv‖ ^ 2)) *
          ((x₀ - xStar) ⬝ᵥ (x₀ - xStar)) ≤ (301 / 401 : ℝ) ∧
      (∀ j : Fin 4,
        (100 / 101 : ℝ) ≤
          (skmSingleStep B b 1 j x₀ - xStar) ⬝ᵥ (skmSingleStep B b 1 j x₀ - xStar)) ∧
      (∀ (T : Finset (Fin 4)) (jStar : Fin 4),
        motzkinMaxResidual B b T x₀ jStar →
        (1 - (2 * (1 : ℝ) - 1 ^ 2) / ((∑ i : Fin 4, ∑ k : Fin 2, B i k ^ 2) * ‖B.pinv‖ ^ 2)) *
            ((x₀ - xStar) ⬝ᵥ (x₀ - xStar)) <
          (skmSingleStep B b 1 jStar x₀ - xStar) ⬝ᵥ (skmSingleStep B b 1 jStar x₀ - xStar)) := by
  intro B b x₀ xStar
  have hxStar : B *ᵥ xStar ≤ b := by
    intro i; fin_cases i <;> simp [B, b, xStar, Matrix.mulVec, dotProduct]
  have hproj : ∀ z : Fin 2 → ℝ, B *ᵥ z ≤ b →
      (x₀ - xStar) ⬝ᵥ (x₀ - xStar) ≤ (x₀ - z) ⬝ᵥ (x₀ - z) := by
    intro z hz
    have hz0a : z 0 ≤ 0 := by
      simpa [B, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hz 0
    have hz1 : -z 0 + (1 / 10 : ℝ) * z 1 ≤ 0 := by
      simpa [B, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hz 1
    have hz0b : -z 0 ≤ 0 := by
      simpa [B, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hz 2
    have hz0_eq : z 0 = 0 := by linarith
    have hz1_le : z 1 ≤ 0 := by linarith
    have hlhs : (x₀ - xStar) ⬝ᵥ (x₀ - xStar) = 1 := by
      simp [x₀, xStar, dotProduct, Fin.sum_univ_two]
    have hrhs : (x₀ - z) ⬝ᵥ (x₀ - z) = (z 0) ^ 2 + (1 - z 1) ^ 2 := by
      simp [x₀, dotProduct, Fin.sum_univ_two]; ring
    rw [hlhs, hrhs, hz0_eq]
    nlinarith [sq_nonneg (z 1)]
  have hinj : Function.Injective B.mulVec := by
    intro u v huv
    have h0 : (B *ᵥ u) 0 = (B *ᵥ v) 0 := congrFun huv 0
    have h3 : (B *ᵥ u) 3 = (B *ᵥ v) 3 := congrFun huv 3
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h3
    ext k; fin_cases k <;> assumption
  have hFrob : ∑ i : Fin 4, ∑ k : Fin 2, B i k ^ 2 = (401 / 100 : ℝ) := by
    simp [B, Fin.sum_univ_four, Fin.sum_univ_two]; norm_num
  have hB_lb : ∀ u : Fin 2 → ℝ, u ⬝ᵥ u ≤ (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
    intro u
    have h0 : (B *ᵥ u) 0 = u 0 := by
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h3 : (B *ᵥ u) 3 = u 1 := by
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hsum : (B *ᵥ u) ⬝ᵥ (B *ᵥ u) =
        (B *ᵥ u) 0 ^ 2 + (B *ᵥ u) 1 ^ 2 + (B *ᵥ u) 2 ^ 2 + (B *ᵥ u) 3 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_four, sq]
    have hudot : u ⬝ᵥ u = u 0 ^ 2 + u 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, sq]
    rw [hudot, hsum, h0, h3]
    nlinarith [sq_nonneg ((B *ᵥ u) 1), sq_nonneg ((B *ᵥ u) 2)]
  have hpinv_le : ‖B.pinv‖ ≤ 1 := by
    rw [B.pinv.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hLHS : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B.pinv) y‖ ^ 2 =
        (B.pinv *ᵥ y.ofLp) ⬝ᵥ (B.pinv *ᵥ y.ofLp) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    have hRHS : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hLHS, hRHS]
    have h1 : (B.pinv *ᵥ y.ofLp) ⬝ᵥ (B.pinv *ᵥ y.ofLp) ≤
        (B *ᵥ (B.pinv *ᵥ y.ofLp)) ⬝ᵥ (B *ᵥ (B.pinv *ᵥ y.ofLp)) := hB_lb _
    let P : Matrix (Fin 4) (Fin 4) ℝ := B * B.pinv
    have hP_symm : Pᵀ = P := (Matrix.isHermitian_mul_pinv B).eq
    have hP_idem : P * P = P := by
      calc P * P = (B * B.pinv * B) * B.pinv := by simp only [P, Matrix.mul_assoc]
        _ = P := by rw [Matrix.mul_pinv_mul_self]
    have hpyth : (P *ᵥ y.ofLp) ⬝ᵥ (P *ᵥ y.ofLp) ≤ y.ofLp ⬝ᵥ y.ofLp := by
      have horth : (P *ᵥ y.ofLp) ⬝ᵥ (y.ofLp - P *ᵥ y.ofLp) = 0 := by
        rw [dotProduct_sub]
        have hself : (P *ᵥ y.ofLp) ⬝ᵥ (P *ᵥ y.ofLp) = (P *ᵥ y.ofLp) ⬝ᵥ y.ofLp := by
          calc (P *ᵥ y.ofLp) ⬝ᵥ (P *ᵥ y.ofLp)
              = (y.ofLp ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ y.ofLp) := by rw [vecMul_transpose]
            _ = y.ofLp ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ y.ofLp)) := (dotProduct_mulVec _ _ _).symm
            _ = y.ofLp ⬝ᵥ ((P * P) *ᵥ y.ofLp) := by rw [hP_symm, Matrix.mulVec_mulVec]
            _ = y.ofLp ⬝ᵥ (P *ᵥ y.ofLp) := by rw [hP_idem]
            _ = (P *ᵥ y.ofLp) ⬝ᵥ y.ofLp := dotProduct_comm _ _
        linarith
      have hsplit : y.ofLp ⬝ᵥ y.ofLp =
          (P *ᵥ y.ofLp) ⬝ᵥ (P *ᵥ y.ofLp) +
            (y.ofLp - P *ᵥ y.ofLp) ⬝ᵥ (y.ofLp - P *ᵥ y.ofLp) := by
        have hy_eq : y.ofLp = P *ᵥ y.ofLp + (y.ofLp - P *ᵥ y.ofLp) := by abel
        conv_lhs => rw [hy_eq]
        rw [add_dotProduct, dotProduct_add, dotProduct_add,
          dotProduct_comm (y.ofLp - P *ᵥ y.ofLp) (P *ᵥ y.ofLp), horth]
        ring
      have hnn : 0 ≤ (y.ofLp - P *ᵥ y.ofLp) ⬝ᵥ (y.ofLp - P *ᵥ y.ofLp) :=
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      linarith
    have hmul_eq : B *ᵥ (B.pinv *ᵥ y.ofLp) = P *ᵥ y.ofLp := by rw [Matrix.mulVec_mulVec]
    rw [hmul_eq] at h1
    exact h1.trans hpyth
  have hge1 := sum_frob_mul_opNorm_pinv_sq_ge_one (by decide : 0 < 2) hinj
  have hpinv_pos : 0 < ‖B.pinv‖ := by
    by_contra h0
    have hz : ‖B.pinv‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    simp [hz] at hge1
    linarith
  have hbound : (1 - (2 * (1 : ℝ) - 1 ^ 2) /
      ((∑ i : Fin 4, ∑ k : Fin 2, B i k ^ 2) * ‖B.pinv‖ ^ 2)) *
        ((x₀ - xStar) ⬝ᵥ (x₀ - xStar)) ≤ (301 / 401 : ℝ) := by
    have hdot0 : (x₀ - xStar) ⬝ᵥ (x₀ - xStar) = 1 := by
      simp [x₀, xStar, dotProduct, Fin.sum_univ_two]
    rw [hFrob, hdot0, mul_one]
    have hpinv_sq : ‖B.pinv‖ ^ 2 ≤ 1 := by nlinarith
    have hden_le : (401 / 100 : ℝ) * ‖B.pinv‖ ^ 2 ≤ (401 / 100 : ℝ) := by linarith
    have hden_pos : 0 < (401 / 100 : ℝ) * ‖B.pinv‖ ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero hpinv_pos.ne')
    have hfrac : (100 / 401 : ℝ) ≤ (2 * (1 : ℝ) - 1 ^ 2) / ((401 / 100 : ℝ) * ‖B.pinv‖ ^ 2) := by
      rw [show (2 * (1 : ℝ) - 1 ^ 2) = 1 by ring,
        show (100 / 401 : ℝ) = 1 / (401 / 100 : ℝ) by norm_num]
      exact div_le_div_of_nonneg_left zero_le_one hden_pos hden_le
    linarith
  have hstep_lb : ∀ j : Fin 4,
      (100 / 101 : ℝ) ≤
        (skmSingleStep B b 1 j x₀ - xStar) ⬝ᵥ (skmSingleStep B b 1 j x₀ - xStar) := by
    intro j
    fin_cases j
    · change (100 / 101 : ℝ) ≤
          (skmSingleStep B b 1 0 x₀ - xStar) ⬝ᵥ (skmSingleStep B b 1 0 x₀ - xStar)
      have h0 : B 0 ⬝ᵥ x₀ ≤ b 0 := by simp [B, b, x₀, dotProduct, Fin.sum_univ_two]
      rw [skmSingleStep_of_le B b 1 h0]
      simp [x₀, xStar, dotProduct, Fin.sum_univ_two]; norm_num
    · change (100 / 101 : ℝ) ≤
          (skmSingleStep B b 1 1 x₀ - xStar) ⬝ᵥ (skmSingleStep B b 1 1 x₀ - xStar)
      have hstep1 : skmSingleStep B b 1 1 x₀ - xStar =
          fun k : Fin 2 ↦ if k.val = 0 then (10 / 101 : ℝ) else (100 / 101 : ℝ) := by
        ext k
        fin_cases k
        · simp only [skmSingleStep_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
            Fin.sum_univ_two, B, b, x₀, xStar, Matrix.of_apply]
          norm_num
        · simp only [skmSingleStep_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
            Fin.sum_univ_two, B, b, x₀, xStar, Matrix.of_apply]
          norm_num
      rw [hstep1]
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    · change (100 / 101 : ℝ) ≤
          (skmSingleStep B b 1 2 x₀ - xStar) ⬝ᵥ (skmSingleStep B b 1 2 x₀ - xStar)
      have h2 : B 2 ⬝ᵥ x₀ ≤ b 2 := by simp [B, b, x₀, dotProduct, Fin.sum_univ_two]
      rw [skmSingleStep_of_le B b 1 h2]
      simp [x₀, xStar, dotProduct, Fin.sum_univ_two]; norm_num
    · change (100 / 101 : ℝ) ≤
          (skmSingleStep B b 1 3 x₀ - xStar) ⬝ᵥ (skmSingleStep B b 1 3 x₀ - xStar)
      have h3 : B 3 ⬝ᵥ x₀ ≤ b 3 := by simp [B, b, x₀, dotProduct, Fin.sum_univ_two]
      rw [skmSingleStep_of_le B b 1 h3]
      simp [x₀, xStar, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨hxStar, hproj, hinj, hFrob, hpinv_le, hpinv_pos, hbound, hstep_lb, ?_⟩
  intro T jStar _
  exact lt_of_le_of_lt hbound (lt_of_lt_of_le (by norm_num : (301 / 401 : ℝ) < 100 / 101)
    (hstep_lb jStar))

end CounterexampleEq150

/-! ### 4. Counterexample 2: `\eqref{St_12}`–`\eqref{St_1200}` Fails for Motzkin Row Selection -/

section CounterexampleSt12

/-- **Erratum 2 (`\eqref{St_12}`–`\eqref{St_1200}`, Section IV-C, lines 366–386)**:
with `k' = 150`, `n = 1`, `Bhat = e₀` (`‖Bhat‖_F² = 1`), and `x = ![1]`, the expected squared
norm of the Motzkin-selected row `(Gᵀ * Bhat)_{j*(G)}` exceeds `8 / 3 > 1 = ‖Bhat‖_F²`, both for
`detMotzkinIndex` and for any measurable Motzkin selector `jSel`. -/
theorem counterexample_st12_motzkin_row_norm_sq :
    let k' : ℕ := 150
    let hk' : 0 < k' := by decide
    let Bhat : Matrix (Fin k') (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let x : Fin 1 → ℝ := ![1]
    (∑ i₁ : Fin k', ∑ i₂ : Fin 1, Bhat i₁ i₂ ^ 2 = 1) ∧
      ((8 / 3 : ℝ) ≤
        ∫ G : Matrix (Fin k') (Fin k') ℝ,
          ∑ i₂ : Fin 1,
            ((Gᵀ * Bhat) (detMotzkinIndex hk' ((Gᵀ * Bhat) *ᵥ x - 0)) i₂) ^ 2
          ∂(stdGaussianMatrix k' k')) ∧
      (∀ (jSel : Matrix (Fin k') (Fin k') ℝ → Fin k'),
        Measurable jSel →
        (∀ G, motzkinMaxResidual (Gᵀ * Bhat) 0 Finset.univ x (jSel G)) →
        (8 / 3 : ℝ) ≤
          ∫ G : Matrix (Fin k') (Fin k') ℝ,
            ∑ i₂ : Fin 1, ((Gᵀ * Bhat) (jSel G) i₂) ^ 2
            ∂(stdGaussianMatrix k' k')) := by
  intro k' hk' Bhat x
  have hFrob : ∑ i₁ : Fin k', ∑ i₂ : Fin 1, Bhat i₁ i₂ ^ 2 = 1 := by
    simp [Bhat]
  have hne : (Finset.univ : Finset (Fin k')).Nonempty := ⟨⟨0, hk'⟩, Finset.mem_univ _⟩
  have hQ2_lb : (2 / 135 : ℝ) < ProbabilityTheory.gaussianQ 2 := by
    have hbirn := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 2
    have hpi : Real.sqrt (2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_four]
    have hexp2 : Real.exp 2 < 9 := by
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ < 3 ^ 2 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
        _ = 9 := by norm_num
    have hpdf : (1 / 27 : ℝ) < ProbabilityTheory.gaussianPDFReal 0 1 2 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        show -((2 : ℝ) ^ 2 / 2) = -(2 : ℝ) by norm_num, Real.exp_neg]
      have h1 : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ :=
        lt_inv_of_lt_inv₀ (Real.sqrt_pos.mpr (by positivity)) (by linarith)
      have h2 : (1 / 9 : ℝ) < (Real.exp 2)⁻¹ :=
        lt_inv_of_lt_inv₀ (Real.exp_pos 2) (by linarith)
      nlinarith
    have hsqrt8 : Real.sqrt ((2 : ℝ) ^ 2 + 4) + 2 < 5 := by
      have hs : Real.sqrt ((2 : ℝ) ^ 2 + 4) < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hfrac : (2 / 135 : ℝ) < 2 * ProbabilityTheory.gaussianPDFReal 0 1 2 /
        (Real.sqrt ((2 : ℝ) ^ 2 + 4) + 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hnum : (2 / 135 : ℝ) * (Real.sqrt ((2 : ℝ) ^ 2 + 4) + 2) < 2 / 27 := by
        calc
          (2 / 135 : ℝ) * (Real.sqrt ((2 : ℝ) ^ 2 + 4) + 2) < (2 / 135 : ℝ) * 5 :=
            mul_lt_mul_of_pos_left hsqrt8 (by norm_num)
          _ = 2 / 27 := by norm_num
      linarith
    exact hfrac.trans hbirn
  have htail : (20 / 29 : ℝ) ≤
      (stdGaussianMatrix k' k').real
        {G : Matrix (Fin k') (Fin k') ℝ | 2 < Finset.univ.sup' hne (fun t : Fin k' ↦ G 0 t)} := by
    have ht := tail_sup'_stdGaussianMatrix_row (k' := k') (0 : Fin k') hne 2
    have hprod : (20 / 9 : ℝ) ≤ (k' : ℝ) * ProbabilityTheory.gaussianQ 2 := by
      have hk_val : (k' : ℝ) = 150 := by norm_num [k']
      rw [hk_val]; linarith
    have hexp : Real.exp (-(k' : ℝ) * ProbabilityTheory.gaussianQ 2) ≤ 9 / 29 := by
      rw [show -(k' : ℝ) * ProbabilityTheory.gaussianQ 2 =
        -((k' : ℝ) * ProbabilityTheory.gaussianQ 2) by ring, Real.exp_neg]
      have hge : (29 / 9 : ℝ) ≤ Real.exp ((k' : ℝ) * ProbabilityTheory.gaussianQ 2) := by
        have hexp1 := Real.add_one_le_exp ((k' : ℝ) * ProbabilityTheory.gaussianQ 2)
        have h29 : (29 / 9 : ℝ) ≤ (k' : ℝ) * ProbabilityTheory.gaussianQ 2 + 1 := by
          linarith [hprod]
        exact h29.trans hexp1
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num at hge ⊢; exact hge)
    calc
      (20 / 29 : ℝ) = 1 - 9 / 29 := by norm_num
      _ ≤ 1 - Real.exp (-(k' : ℝ) * ProbabilityTheory.gaussianQ 2) := sub_le_sub_left hexp 1
      _ ≤ _ := ht
  have hentry_eq : ∀ (G : Matrix (Fin k') (Fin k') ℝ) (j : Fin k'),
      (Gᵀ * Bhat) j 0 = G 0 j := by
    intro G j
    simp [Bhat, Matrix.mul_apply, Matrix.transpose_apply]
  have hsel_lb : ∀ (jSel : Matrix (Fin k') (Fin k') ℝ → Fin k'),
      Measurable jSel →
      (∀ G, motzkinMaxResidual (Gᵀ * Bhat) 0 Finset.univ x (jSel G)) →
      (8 / 3 : ℝ) ≤
        ∫ G : Matrix (Fin k') (Fin k') ℝ,
          ∑ i₂ : Fin 1, ((Gᵀ * Bhat) (jSel G) i₂) ^ 2
          ∂(stdGaussianMatrix k' k') := by
    intro jSel hjSel_meas hMotz
    let f : Matrix (Fin k') (Fin k') ℝ → ℝ :=
      fun G ↦ ∑ i₂ : Fin 1, ((Gᵀ * Bhat) (jSel G) i₂) ^ 2
    have hf_eq : ∀ G, f G = (G 0 (jSel G)) ^ 2 := by
      intro G
      simp [f, hentry_eq]
    have hf_meas : Measurable f := by
      have hrew : f = fun G ↦ (∑ t : Fin k', if jSel G = t then G 0 t else 0) ^ 2 := by
        ext G; rw [hf_eq G]; simp
      rw [hrew]
      refine (Finset.measurable_sum Finset.univ fun t _ ↦ ?_).pow_const 2
      exact Measurable.ite (hjSel_meas (measurableSet_singleton t))
        (Matrix.measurable_apply (i := 0) (j := t)) measurable_const
    have hf_int : Integrable f (stdGaussianMatrix k' k') := by
      have hH_int : Integrable
          (fun G : Matrix (Fin k') (Fin k') ℝ ↦
            ∑ t : Fin k', ∑ i₂ : Fin 1, ((Gᵀ * Bhat) t i₂) ^ 2)
          (stdGaussianMatrix k' k') :=
        integrable_finsetSum _ fun t _ ↦
          integrable_finsetSum _ fun i₂ _ ↦ integrable_sketched_entry_sq Bhat t i₂
      refine hH_int.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (jSel G))
    have hsub :
        {G : Matrix (Fin k') (Fin k') ℝ | 2 < Finset.univ.sup' hne (fun t : Fin k' ↦ G 0 t)} ⊆
          {G : Matrix (Fin k') (Fin k') ℝ | (4 : ℝ) ≤ f G} := by
      intro G hG
      obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_sup' hne (fun t : Fin k' ↦ G 0 t)
      have h2t₀ : 2 < G 0 t₀ := ht₀ ▸ hG
      have hmax := (motzkinMaxResidual_iff.mp (hMotz G)).2 t₀ (Finset.mem_univ t₀)
      have hdot_eq : ∀ j : Fin k', (Gᵀ * Bhat) j ⬝ᵥ x - (0 : Fin k' → ℝ) j = G 0 j := by
        intro j
        simp [dotProduct, x, hentry_eq]
      rw [hdot_eq t₀, hdot_eq (jSel G)] at hmax
      have hgt2 : 2 < max (G 0 (jSel G)) 0 := lt_of_lt_of_le (h2t₀.trans_le (le_max_left _ 0)) hmax
      have hpos : 2 < G 0 (jSel G) := by
        rcases le_total (G 0 (jSel G)) 0 with hle | _
        · rw [max_eq_right hle] at hgt2; linarith
        · rwa [max_eq_left ‹_›] at hgt2
      change 4 ≤ f G
      rw [hf_eq G]
      nlinarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun G ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hf_int (4 : ℝ)
    have hmeas_le :
        (stdGaussianMatrix k' k').real
            {G : Matrix (Fin k') (Fin k') ℝ |
              2 < Finset.univ.sup' hne (fun t : Fin k' ↦ G 0 t)} ≤
          (stdGaussianMatrix k' k').real {G : Matrix (Fin k') (Fin k') ℝ | (4 : ℝ) ≤ f G} :=
      measureReal_mono hsub (measure_ne_top (stdGaussianMatrix k' k') _)
    have h83 : (8 / 3 : ℝ) ≤ 4 * (20 / 29 : ℝ) := by norm_num
    exact h83.trans ((mul_le_mul_of_nonneg_left (htail.trans hmeas_le) (by norm_num)).trans hmarkov)
  refine ⟨hFrob, ?_, hsel_lb⟩
  have hres_meas : ∀ j : Fin k',
      Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ ((Gᵀ * Bhat) *ᵥ x - 0) j) := by
    intro j
    have hrew : (fun G : Matrix (Fin k') (Fin k') ℝ ↦ ((Gᵀ * Bhat) *ᵥ x - 0) j) =
        fun G ↦ G 0 j := by
      ext G
      simp [Matrix.mulVec, dotProduct, x, hentry_eq]
    rw [hrew]
    exact Matrix.measurable_apply (i := 0) (j := j)
  have hdet_meas : Measurable
      (fun G : Matrix (Fin k') (Fin k') ℝ ↦ detMotzkinIndex hk' ((Gᵀ * Bhat) *ᵥ x - 0)) :=
    measurable_detMotzkinIndex hk' hres_meas
  have hdet_motz : ∀ G : Matrix (Fin k') (Fin k') ℝ,
      motzkinMaxResidual (Gᵀ * Bhat) 0 Finset.univ x
        (detMotzkinIndex hk' ((Gᵀ * Bhat) *ᵥ x - 0)) := by
    intro G
    rw [motzkinMaxResidual_iff]
    refine ⟨Finset.mem_univ _, fun j _ ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct] using
      max_res_le_detMotzkinIndex hk' ((Gᵀ * Bhat) *ᵥ x - 0) j
  exact hsel_lb _ hdet_meas hdet_motz

end CounterexampleSt12

/-! ### 5. Counterexample 3: `\eqref{NegA}` Reverses Direction -/

section CounterexampleNegA

/-- **Erratum 3 (`\eqref{NegA}`, Section IV-C, lines 394–398)**:
from `(Sᵀ * B) *ᵥ x* ≤ Sᵀ *ᵥ b` and `Sᵀ *ᵥ b ≤ (Sᵀ * B) *ᵥ x`, the `ℓ_∞` inequality actually
satisfies `‖(Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b‖_∞ ≤ ‖(Sᵀ * B) *ᵥ x - (Sᵀ * B) *ᵥ x*‖_∞`, the reverse of
`\eqref{NegA}`. -/
theorem negA_linfty_reversal {M k' n : ℕ} (hk' : 0 < k')
    (S : Matrix (Fin M) (Fin k') ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (b : Fin M → ℝ) (x xStar : Fin n → ℝ)
    (hxStar : (Sᵀ * B) *ᵥ xStar ≤ Sᵀ *ᵥ b)
    (hx : Sᵀ *ᵥ b ≤ (Sᵀ * B) *ᵥ x) :
    let hne : (Finset.univ : Finset (Fin k')).Nonempty := ⟨⟨0, hk'⟩, Finset.mem_univ _⟩
    Finset.univ.sup' hne (fun t ↦ |((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b) t|) ≤
      Finset.univ.sup' hne (fun t ↦ |((Sᵀ * B) *ᵥ x - (Sᵀ * B) *ᵥ xStar) t|) := by
  intro hne
  refine Finset.sup'_le hne _ fun t _ ↦ ?_
  have ht1 : (Sᵀ *ᵥ b) t ≤ ((Sᵀ * B) *ᵥ x) t := hx t
  have ht2 : ((Sᵀ * B) *ᵥ xStar) t ≤ (Sᵀ *ᵥ b) t := hxStar t
  have habs1 : |((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b) t| = ((Sᵀ * B) *ᵥ x) t - (Sᵀ *ᵥ b) t :=
    abs_of_nonneg (sub_nonneg.mpr ht1)
  have habs2 : |((Sᵀ * B) *ᵥ x - (Sᵀ * B) *ᵥ xStar) t| =
      ((Sᵀ * B) *ᵥ x) t - ((Sᵀ * B) *ᵥ xStar) t :=
    abs_of_nonneg (sub_nonneg.mpr (ht2.trans ht1))
  calc
    |((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b) t|
      = ((Sᵀ * B) *ᵥ x) t - (Sᵀ *ᵥ b) t := habs1
    _ ≤ ((Sᵀ * B) *ᵥ x) t - ((Sᵀ * B) *ᵥ xStar) t := sub_le_sub_left ht2 _
    _ = |((Sᵀ * B) *ᵥ x - (Sᵀ * B) *ᵥ xStar) t| := habs2.symm
    _ ≤ Finset.univ.sup' hne (fun s ↦ |((Sᵀ * B) *ᵥ x - (Sᵀ * B) *ᵥ xStar) s|) :=
        Finset.le_sup' (fun s ↦ |((Sᵀ * B) *ᵥ x - (Sᵀ * B) *ᵥ xStar) s|) (Finset.mem_univ t)

/-- Concrete `2 × 2` strict counterexample showing `\eqref{NegA}` is false as stated. -/
theorem counterexample_negA_linfty_reversal :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![2, 2]
    let xStar : Fin 2 → ℝ := ![0, 0]
    let hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
    (Sᵀ * B) *ᵥ xStar ≤ Sᵀ *ᵥ b ∧
      Sᵀ *ᵥ b ≤ (Sᵀ * B) *ᵥ x ∧
      Finset.univ.sup' hne (fun t ↦ |((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b) t|) <
        Finset.univ.sup' hne (fun t ↦ |((Sᵀ * B) *ᵥ x - (Sᵀ * B) *ᵥ xStar) t|) := by
  intro S B b x xStar hne
  refine ⟨?_, ?_, ?_⟩
  · intro t; fin_cases t <;> simp [S, B, b, xStar]
  · intro t; fin_cases t <;> simp [S, B, b, x]
  · have h1 : Finset.univ.sup' hne (fun t ↦ |((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b) t|) = 1 := by
      refine le_antisymm (Finset.sup'_le hne _ fun t _ ↦ ?_) ?_
      · fin_cases t <;> norm_num [S, B, b, x]
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
        norm_num [S, B, b, x]
    have h2 : Finset.univ.sup' hne (fun t ↦ |((Sᵀ * B) *ᵥ x - (Sᵀ * B) *ᵥ xStar) t|) = 2 := by
      refine le_antisymm (Finset.sup'_le hne _ fun t _ ↦ ?_) ?_
      · fin_cases t <;> norm_num [S, B, x, xStar]
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
        norm_num [S, B, x, xStar]
    rw [h1, h2]
    norm_num

end CounterexampleNegA

/-! ### 6. Counterexample 4: `\eqref{St_16}`–`\eqref{St_17}` Negative Factor Without `1 / k'` -/

section CounterexampleSt16St17

/-- **Erratum 4 (`\eqref{St_16}`–`\eqref{St_17}`, Section IV-C, lines 422–434)**:
without the `1 / k'` factor and constant normalization `c ≤ 1`, for *every* `c > 0` there exist
`2 ≤ k'`, `Bhat : Matrix (Fin k') (Fin 1) ℝ`, and `x₀ ≠ xStar` with `Bhat.minSingularValue = 1`,
`‖Bhat‖_F² = 1`, and the unadjusted `\eqref{St_16}`–`\eqref{St_17}` factor
`1 - c * σ_min(Bhat)² * log k' / ‖Bhat‖_F²` is strictly negative (`≤ -1 < 0`), contradicting
nonnegativity of `𝔼[‖x_K - x*‖₂²]` for odd `K` (including `K = 1`). -/
theorem counterexample_st16_st17_negative_factor :
    ∀ c : ℝ, 0 < c →
      ∃ (k' : ℕ), 2 ≤ k' ∧
        let Bhat : Matrix (Fin k') (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.val = 0 then 1 else 0
        Bhat.minSingularValue = 1 ∧
          ∑ i₁ : Fin k', ∑ i₂ : Fin 1, Bhat i₁ i₂ ^ 2 = 1 ∧
          1 - c * Bhat.minSingularValue ^ 2 * Real.log k' /
              (∑ i₁ : Fin k', ∑ i₂ : Fin 1, Bhat i₁ i₂ ^ 2) < 0 ∧
          (∀ K : ℕ, Odd K → ∀ (M p : ℕ) (hk' : 0 < k') (B : Matrix (Fin M) (Fin 1) ℝ)
              (b : Fin M → ℝ) (lam : ℝ) (x₀ xStar : Fin 1 → ℝ),
            x₀ ≠ xStar →
            (1 - c * Bhat.minSingularValue ^ 2 * Real.log k' /
                (∑ i₁ : Fin k', ∑ i₂ : Fin 1, Bhat i₁ i₂ ^ 2)) ^ K *
                ((x₀ - xStar) ⬝ᵥ (x₀ - xStar)) <
              ∫ Gs : Fin K → Matrix (Fin k') (Fin k') ℝ,
                (gaussianSketchIterates hk' p B b lam x₀ K Gs - xStar) ⬝ᵥ
                  (gaussianSketchIterates hk' p B b lam x₀ K Gs - xStar)
                ∂(Measure.pi fun _ : Fin K ↦ stdGaussianMatrix k' k')) := by
  intro c hc
  let k' : ℕ := Nat.ceil (Real.exp (2 / c)) + 2
  refine ⟨k', by omega, ?_⟩
  intro Bhat
  have hk'_ge2 : 2 ≤ k' := by omega
  have hFrob : ∑ i₁ : Fin k', ∑ i₂ : Fin 1, Bhat i₁ i₂ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (0 : Fin k')]
    · simp [Bhat]
    · intro i _ hi
      simp [Bhat, hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hσ : Bhat.minSingularValue = 1 := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have he₀ : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [e₀]
    have hsing := LinearMap.singularValues_eq_single_of_finrank_eq_one Bhat.toEuclideanLin hE he₀
    have hnorm : ‖Bhat.toEuclideanLin e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hmul : ∑ i : Fin k', ‖(Bhat.toEuclideanLin e₀) i‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single (0 : Fin k')]
        · simp [Bhat, e₀, Matrix.mulVec, dotProduct]
        · intro i _ hi
          simp [Bhat, e₀, Matrix.mulVec, dotProduct, hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hmul, Real.sqrt_one]
    rw [hsing, hnorm]
    simp
  have hlog : 2 / c ≤ Real.log (k' : ℝ) := by
    have hexp_le : Real.exp (2 / c) ≤ (k' : ℝ) := by
      have h1 : Real.exp (2 / c) ≤ (Nat.ceil (Real.exp (2 / c)) : ℝ) := Nat.le_ceil _
      have hcast : (k' : ℝ) = (Nat.ceil (Real.exp (2 / c)) : ℝ) + 2 := by
        dsimp only [k']; push_cast; rfl
      linarith
    have hle := Real.log_le_log (Real.exp_pos (2 / c)) hexp_le
    rwa [Real.log_exp] at hle
  have hneg : 1 - c * Bhat.minSingularValue ^ 2 * Real.log (k' : ℝ) /
      (∑ i₁ : Fin k', ∑ i₂ : Fin 1, Bhat i₁ i₂ ^ 2) < 0 := by
    rw [hσ, hFrob, one_pow, mul_one, div_one]
    have hc_log : 2 ≤ c * Real.log (k' : ℝ) := by
      calc (2 : ℝ) = c * (2 / c) := by field_simp [hc.ne']
        _ ≤ c * Real.log (k' : ℝ) := mul_le_mul_of_nonneg_left hlog hc.le
    linarith
  refine ⟨hσ, hFrob, hneg, fun K hK M p hk' B b lam x₀ xStar hne ↦ ?_⟩
  have hpow_neg :
      (1 - c * Bhat.minSingularValue ^ 2 * Real.log (k' : ℝ) /
          (∑ i₁ : Fin k', ∑ i₂ : Fin 1, Bhat i₁ i₂ ^ 2)) ^ K < 0 :=
    (hK.pow_neg_iff).mpr hneg
  have hdot_pos : 0 < (x₀ - xStar) ⬝ᵥ (x₀ - xStar) := by
    have hsub_ne : x₀ - xStar ≠ 0 := sub_ne_zero.mpr hne
    simpa using dotProduct_star_self_pos_iff.mpr hsub_ne
  have hlhs_neg :
      (1 - c * Bhat.minSingularValue ^ 2 * Real.log (k' : ℝ) /
          (∑ i₁ : Fin k', ∑ i₂ : Fin 1, Bhat i₁ i₂ ^ 2)) ^ K *
          ((x₀ - xStar) ⬝ᵥ (x₀ - xStar)) < 0 :=
    mul_neg_of_neg_of_pos hpow_neg hdot_pos
  have hint_nonneg : 0 ≤
      ∫ Gs : Fin K → Matrix (Fin k') (Fin k') ℝ,
        (gaussianSketchIterates hk' p B b lam x₀ K Gs - xStar) ⬝ᵥ
          (gaussianSketchIterates hk' p B b lam x₀ K Gs - xStar)
        ∂(Measure.pi fun _ : Fin K ↦ stdGaussianMatrix k' k') :=
    integral_nonneg fun Gs ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact hlhs_neg.trans_le hint_nonneg

end CounterexampleSt16St17

end Papers.arxiv_2303_09594
