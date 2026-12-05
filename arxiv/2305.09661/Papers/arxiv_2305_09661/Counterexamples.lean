module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Santiago Grijalva,
   "Phase Retrieval via Model-Free Power Flow Jacobian Recovery", arXiv:2305.09661 (v1),
   https://arxiv.org/abs/2305.09661. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2305_09661.PowerFlow

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Counterexamples to Literal Statement Discrepancies in Power Flow Jacobian Phase Retrieval

This module formalizes explicit counterexamples on genuine symmetric AC power networks with
strictly positive bus voltage magnitudes (`∀ i, 0 < v i`) and proper nonempty PQ bus subsets
(`Bset.Nonempty ∧ Bset ≠ Finset.univ`) refuting six literal statement discrepancies in
`arXiv:2305.09661v1`, together with a joint standing-hypothesis non-vacuity witness, all
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2305_09661.paperPhaselessDpdth`,
  `Papers.arxiv_2305_09661.paperPhaselessDpdth_def`,
  `Papers.arxiv_2305_09661.paperPhaselessDpdth_apply`,
  `Papers.arxiv_2305_09661.paperPhaselessDqdth`,
  `Papers.arxiv_2305_09661.paperPhaselessDqdth_def`,
  `Papers.arxiv_2305_09661.paperPhaselessDqdth_apply`.
- `Papers.arxiv_2305_09661.paperPhaselessDpdthSub`,
  `Papers.arxiv_2305_09661.paperPhaselessDpdthSub_def`,
  `Papers.arxiv_2305_09661.paperPhaselessDpdthSub_apply`,
  `Papers.arxiv_2305_09661.paperPhaselessDpdthSub_eq_sub`,
  `Papers.arxiv_2305_09661.paperPhaselessDqdthSub`,
  `Papers.arxiv_2305_09661.paperPhaselessDqdthSub_def`,
  `Papers.arxiv_2305_09661.paperPhaselessDqdthSub_apply`,
  `Papers.arxiv_2305_09661.paperPhaselessDqdthSub_eq_sub`.
- `Papers.arxiv_2305_09661.erratum1_dpdth_leftDiag_false`,
  `Papers.arxiv_2305_09661.erratum1_dqdth_leftDiag_false`.
- `Papers.arxiv_2305_09661.erratum2a_thm1_q_minus_false`,
  `Papers.arxiv_2305_09661.erratum2a_thm1_p_minus_false`.
- `Papers.arxiv_2305_09661.erratum2b_thm1_q_innerOr_false`,
  `Papers.arxiv_2305_09661.erratum2b_thm1_p_innerOr_false`.
- `Papers.arxiv_2305_09661.erratum3a_thm2_leftDiag_row_false`,
  `Papers.arxiv_2305_09661.erratum3b_thm2_swappedInv_false`.
- `Papers.arxiv_2305_09661.erratum4_thm2_subset_heredity_false`.
- `Papers.arxiv_2305_09661.standing_hypotheses_nonvacuity`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2305.09661v1`):
  - Section 3.1 (`\eqref{eq:augmented-phase-sensitivities}`): `paperPhaselessDpdth`,
    `paperPhaselessDqdth`, `erratum1_dpdth_leftDiag_false`, `erratum1_dqdth_leftDiag_false`.
  - Section 3.3.1 (`\ref{thm:disc-delta-theta}`, `\eqref{eq:thm1:q-conditions}`,
    `\eqref{eq:thm1:p-conditions}`, Appendix `\ref{apdx:thm1-proof}`):
    `erratum2a_thm1_q_minus_false`, `erratum2a_thm1_p_minus_false`,
    `erratum2b_thm1_q_innerOr_false`, `erratum2b_thm1_p_innerOr_false`.
  - Section 3.3.2 (`\ref{thm:disc}`, `\ref{assum:full-rank-diagonal-blocks}`,
    `\eqref{eq:thm2_row_offdiag}`, `\eqref{eq:thm2_column_offdiag}`,
    Appendix `\ref{apdx:thm2-proof}`, `\eqref{eq:jac-submatrix-products}`):
    `paperPhaselessDpdthSub`, `paperPhaselessDqdthSub`,
    `erratum3a_thm2_leftDiag_row_false`, `erratum3b_thm2_swappedInv_false`,
    `erratum4_thm2_subset_heredity_false`.

## Formalization Notes

Six literal statement discrepancies are refuted here: (1) left-multiplication by `diag(v)` in
`\eqref{eq:augmented-phase-sensitivities}` instead of right-multiplication; (2a) minus signs
instead of plus signs in `\eqref{eq:thm1:q-conditions}` and `\eqref{eq:thm1:p-conditions}`;
(2b) an inner row-or-column disjunction inside `∀ i ∈ B` in Theorem `\ref{thm:disc-delta-theta}`
rather than an outer disjunction over all `i ∈ B`; (3a) failure of `\eqref{eq:thm2_row_offdiag}`
under the literal left-multiplied formulas `\eqref{eq:augmented-phase-sensitivities}`; (3b)
swapped inverse multiplication sides in `\eqref{eq:thm2_column_offdiag}`; and (4) failure of
strict-subset heredity for Theorem `\ref{thm:disc}` in Appendix `\ref{apdx:thm2-proof}`
(`\eqref{eq:jac-submatrix-products}`).
-/

public section

namespace Papers.arxiv_2305_09661

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Literal phaseless sensitivity formulas from Section 3.1 -/

/-- Literal phaseless `∂p/∂θ` expression `diag(v) * dqdvMat - 2 • diag(q)` using left
multiplication by `diag(v)`. -/
noncomputable def paperPhaselessDpdth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dqdvMat : Matrix ι ι ℝ) (v q : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal v * dqdvMat - 2 • Matrix.diagonal q

/-- Definitional expansion of `paperPhaselessDpdth`. -/
theorem paperPhaselessDpdth_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dqdvMat : Matrix ι ι ℝ) (v q : ι → ℝ) :
    paperPhaselessDpdth dqdvMat v q = Matrix.diagonal v * dqdvMat - 2 • Matrix.diagonal q := by
  rfl

/-- Entrywise evaluation of `paperPhaselessDpdth`. -/
theorem paperPhaselessDpdth_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dqdvMat : Matrix ι ι ℝ) (v q : ι → ℝ) (i k : ι) :
    paperPhaselessDpdth dqdvMat v q i k =
      (Matrix.diagonal v * dqdvMat - 2 • Matrix.diagonal q) i k := by
  rfl

/-- Literal phaseless `∂q/∂θ` expression `-(diag(v) * dpdvMat) + 2 • diag(p)` using left
multiplication by `diag(v)`. -/
noncomputable def paperPhaselessDqdth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dpdvMat : Matrix ι ι ℝ) (v p : ι → ℝ) : Matrix ι ι ℝ :=
  -(Matrix.diagonal v * dpdvMat) + 2 • Matrix.diagonal p

/-- Definitional expansion of `paperPhaselessDqdth`. -/
theorem paperPhaselessDqdth_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dpdvMat : Matrix ι ι ℝ) (v p : ι → ℝ) :
    paperPhaselessDqdth dpdvMat v p = -(Matrix.diagonal v * dpdvMat) + 2 • Matrix.diagonal p := by
  rfl

/-- Entrywise evaluation of `paperPhaselessDqdth`. -/
theorem paperPhaselessDqdth_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dpdvMat : Matrix ι ι ℝ) (v p : ι → ℝ) (i k : ι) :
    paperPhaselessDqdth dpdvMat v p i k =
      (-(Matrix.diagonal v * dpdvMat) + 2 • Matrix.diagonal p) i k := by
  rfl

/-- Principal submatrix of `paperPhaselessDpdth` on a PQ bus subset `Bset`. -/
noncomputable def paperPhaselessDpdthSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) : Matrix ↥Bset ↥Bset ℝ :=
  (paperPhaselessDpdth (dqdv G B θ v) v (reactivePower G B θ v)).submatrix
    Subtype.val Subtype.val

/-- Definitional expansion of `paperPhaselessDpdthSub`. -/
theorem paperPhaselessDpdthSub_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    paperPhaselessDpdthSub G B θ v Bset =
      (paperPhaselessDpdth (dqdv G B θ v) v (reactivePower G B θ v)).submatrix
        Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `paperPhaselessDpdthSub`. -/
@[simp] theorem paperPhaselessDpdthSub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (i k : ↥Bset) :
    paperPhaselessDpdthSub G B θ v Bset i k =
      paperPhaselessDpdth (dqdv G B θ v) v (reactivePower G B θ v) i k := by
  rfl

/-- Principal submatrix of `paperPhaselessDqdth` on a PQ bus subset `Bset`. -/
noncomputable def paperPhaselessDqdthSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) : Matrix ↥Bset ↥Bset ℝ :=
  (paperPhaselessDqdth (dpdv G B θ v) v (activePower G B θ v)).submatrix
    Subtype.val Subtype.val

/-- Definitional expansion of `paperPhaselessDqdthSub`. -/
theorem paperPhaselessDqdthSub_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    paperPhaselessDqdthSub G B θ v Bset =
      (paperPhaselessDqdth (dpdv G B θ v) v (activePower G B θ v)).submatrix
        Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `paperPhaselessDqdthSub`. -/
@[simp] theorem paperPhaselessDqdthSub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (i k : ↥Bset) :
    paperPhaselessDqdthSub G B θ v Bset i k =
      paperPhaselessDqdth (dpdv G B θ v) v (activePower G B θ v) i k := by
  rfl

private lemma paperPhaselessDpdth_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dqdvMat : Matrix ι ι ℝ) (v q : ι → ℝ) (i k : ι) :
    paperPhaselessDpdth dqdvMat v q i k =
      v i * dqdvMat i k - if i = k then 2 * q i else 0 := by
  rw [paperPhaselessDpdth_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.diagonal_apply, nsmul_eq_mul]
  split_ifs <;> ring

private lemma paperPhaselessDqdth_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dpdvMat : Matrix ι ι ℝ) (v p : ι → ℝ) (i k : ι) :
    paperPhaselessDqdth dpdvMat v p i k =
      -(v i * dpdvMat i k) + if i = k then 2 * p i else 0 := by
  rw [paperPhaselessDqdth_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.diagonal_apply, nsmul_eq_mul]
  split_ifs <;> ring

/-- `paperPhaselessDpdthSub` equals `paperPhaselessDpdth` evaluated on `dqdvSub` and the
restricted vectors `v ∘ Subtype.val` and `reactivePower G B θ v ∘ Subtype.val`. -/
theorem paperPhaselessDpdthSub_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    paperPhaselessDpdthSub G B θ v Bset =
      paperPhaselessDpdth (dqdvSub G B θ v Bset)
        (v ∘ Subtype.val) (reactivePower G B θ v ∘ Subtype.val) := by
  ext i k
  rw [paperPhaselessDpdthSub_apply, paperPhaselessDpdth_entry, paperPhaselessDpdth_entry,
    dqdvSub_apply]
  simp only [Function.comp_apply, Subtype.val_inj]

/-- `paperPhaselessDqdthSub` equals `paperPhaselessDqdth` evaluated on `dpdvSub` and the
restricted vectors `v ∘ Subtype.val` and `activePower G B θ v ∘ Subtype.val`. -/
theorem paperPhaselessDqdthSub_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    paperPhaselessDqdthSub G B θ v Bset =
      paperPhaselessDqdth (dpdvSub G B θ v Bset)
        (v ∘ Subtype.val) (activePower G B θ v ∘ Subtype.val) := by
  ext i k
  rw [paperPhaselessDqdthSub_apply, paperPhaselessDqdth_entry, paperPhaselessDqdth_entry,
    dpdvSub_apply]
  simp only [Function.comp_apply, Subtype.val_inj]

/-! ### Private algebraic and spectral-norm helpers -/

private lemma sum_erase_eq_sub_univ {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (i : α) :
    (∑ j ∈ Finset.univ.erase i, f j) = (∑ j : α, f j) - f i :=
  eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i))

private lemma sum_erase_singleton {ι : Type*} [DecidableEq ι] (a : ι)
    (g : ↥({a} : Finset ι) → ℝ) (i : ↥({a} : Finset ι)) :
    (∑ k ∈ Finset.univ.erase i, g k) = 0 := by
  have hempty : (Finset.univ.erase i : Finset ↥({a} : Finset ι)) = ∅ := by
    ext ⟨x, hx⟩; rcases i with ⟨y, hy⟩
    simp only [Finset.mem_singleton] at hx hy; simp [hx, hy]
  rw [hempty, Finset.sum_empty]

private lemma univ_eq_singleton_fin2 :
    (Finset.univ : Finset ↥({1} : Finset (Fin 2))) = {⟨1, by simp⟩} := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff] at hx ⊢
  exact Subtype.ext hx

private lemma singleton_fin2_ne_univ : ({1} : Finset (Fin 2)) ≠ Finset.univ := by
  intro h; have h0 : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := h ▸ Finset.mem_univ 0; simp at h0

private lemma pair_fin3_ne_univ : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by
  intro h; have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := h ▸ Finset.mem_univ 2; simp at h2

private lemma univ_eq_pair_fin3 :
    (Finset.univ : Finset ↥({0, 1} : Finset (Fin 3))) = {⟨0, by simp⟩, ⟨1, by simp⟩} := by
  ext ⟨x, hx⟩; fin_cases x <;> simp_all

private lemma sum_univ_pair_fin3 (g : ↥({0, 1} : Finset (Fin 3)) → ℝ) :
    (∑ k : ↥({0, 1} : Finset (Fin 3)), g k) = g ⟨0, by simp⟩ + g ⟨1, by simp⟩ := by
  rw [univ_eq_pair_fin3, Finset.sum_pair]; simp

private lemma matrix_pair_ext
    {A B : Matrix ↥({0, 1} : Finset (Fin 3)) ↥({0, 1} : Finset (Fin 3)) ℝ}
    (h00 : A ⟨0, by simp⟩ ⟨0, by simp⟩ = B ⟨0, by simp⟩ ⟨0, by simp⟩)
    (h01 : A ⟨0, by simp⟩ ⟨1, by simp⟩ = B ⟨0, by simp⟩ ⟨1, by simp⟩)
    (h10 : A ⟨1, by simp⟩ ⟨0, by simp⟩ = B ⟨1, by simp⟩ ⟨0, by simp⟩)
    (h11 : A ⟨1, by simp⟩ ⟨1, by simp⟩ = B ⟨1, by simp⟩ ⟨1, by simp⟩) :
    A = B := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp_all) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp_all) with rfl | rfl <;>
    first | exact h00 | exact h01 | exact h10 | exact h11

private lemma sum_sq_pair_fin3
    (M : Matrix ↥({0, 1} : Finset (Fin 3)) ↥({0, 1} : Finset (Fin 3)) ℝ) :
    (∑ i : ↥({0, 1} : Finset (Fin 3)), ∑ j : ↥({0, 1} : Finset (Fin 3)), (M i j) ^ 2) =
      M ⟨0, by simp⟩ ⟨0, by simp⟩ ^ 2 + M ⟨0, by simp⟩ ⟨1, by simp⟩ ^ 2 +
        (M ⟨1, by simp⟩ ⟨0, by simp⟩ ^ 2 + M ⟨1, by simp⟩ ⟨1, by simp⟩ ^ 2) := by
  rw [sum_univ_pair_fin3, sum_univ_pair_fin3, sum_univ_pair_fin3]

private lemma not_isUnit_of_mulVec_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} {w : α → ℝ} (hw : A *ᵥ w = 0) (hne : w ≠ 0) :
    ¬ IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro hinj
  exact hne (hinj (by rw [hw, Matrix.mulVec_zero]))

private lemma isUnit_and_inv_eq_of_mul_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (hAB : A * B = 1) :
    IsUnit A ∧ A⁻¹ = B := by
  have hmul : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact ⟨A.isUnit_iff_isUnit_det.mpr (left_ne_zero_of_mul_eq_one hmul).isUnit,
    Matrix.inv_eq_right_inv hAB⟩

private lemma l2_opNorm_le_of_sum_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hM : ∑ i : α, ∑ j : α, (M i j) ^ 2 ≤ r ^ 2) :
    ‖M‖ ≤ r := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg x))).mp ?_
  have hrow : ∀ i : α,
      ‖(Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) M x).ofLp i‖ ^ 2 ≤
        (∑ j : α, (M i j) ^ 2) * ‖x‖ ^ 2 := by
    intro i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs,
      EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) (fun j ↦ x.ofLp j)
  have hsum : ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) M x‖ ^ 2 ≤
      (∑ i : α, ∑ j : α, (M i j) ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hrow i
  calc
    ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) M x‖ ^ 2
        ≤ (∑ i : α, ∑ j : α, (M i j) ^ 2) * ‖x‖ ^ 2 := hsum
    _ ≤ r ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
    _ = (r * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm

private lemma univ_eq_singleton_fin3 :
    (Finset.univ : Finset ↥({0} : Finset (Fin 3))) = {⟨0, by simp⟩} := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff] at hx ⊢
  exact Subtype.ext hx

private lemma matrix_singleton_ext
    {A B : Matrix ↥({0} : Finset (Fin 3)) ↥({0} : Finset (Fin 3)) ℝ}
    (h00 : A ⟨0, by simp⟩ ⟨0, by simp⟩ = B ⟨0, by simp⟩ ⟨0, by simp⟩) :
    A = B := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Finset.mem_singleton] at hi hj
  subst hi hj
  exact h00

private lemma norm_entry_le_l2_opNorm {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (i j : α) :
    |M i j| ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ α := (EuclideanSpace.equiv α ℝ).symm (Pi.single j (1 : ℝ))
  have he : ‖e‖ = 1 := by
    have hesq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e]
    nlinarith [norm_nonneg e]
  have hmv : |M i j| ≤ ‖(EuclideanSpace.equiv α ℝ).symm (M *ᵥ e.ofLp)‖ := by
    have hle := PiLp.norm_apply_le ((EuclideanSpace.equiv α ℝ).symm (M *ᵥ e.ofLp)) i
    simpa [e, Matrix.mulVec, dotProduct] using hle
  have hmul := Matrix.l2_opNorm_mulVec M e
  rw [he, mul_one] at hmul
  exact hmv.trans hmul

/-! ### Erratum 1: Left vs. right `diag(v)` in the phaseless symmetry formulas -/

/-- Counterexample showing that `diag(v) * ∂q/∂v - 2 • diag(q)` disagrees with the true active
power phase-angle sensitivity matrix `∂p/∂θ` when bus voltage magnitudes differ (`v 0 ≠ v 1`). -/
theorem erratum1_dpdth_leftDiag_false :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (θ v : Fin 2 → ℝ),
      G.IsSymm ∧ B.IsSymm ∧ (∀ i, 0 < v i) ∧
        paperPhaselessDpdth (dqdv G B θ v) v (reactivePower G B θ v) ≠ dpdth G B θ v := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let θ : Fin 2 → ℝ := ![0, 0]
  let v : Fin 2 → ℝ := ![1, 2]
  have hG : G.IsSymm := by ext i j; simp [G]
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  refine ⟨G, B, θ, v, hG, hB, hv, fun h ↦ ?_⟩
  have h01 := congrFun₂ h 0 1
  rw [paperPhaselessDpdth_entry, dqdv_apply, dpdth_apply] at h01
  simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false] at h01
  simp [G, B, θ, v] at h01

/-- Counterexample showing that `-(diag(v) * ∂p/∂v) + 2 • diag(p)` disagrees with the true
reactive power phase-angle sensitivity matrix `∂q/∂θ` when bus voltage magnitudes differ. -/
theorem erratum1_dqdth_leftDiag_false :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (θ v : Fin 2 → ℝ),
      G.IsSymm ∧ B.IsSymm ∧ (∀ i, 0 < v i) ∧
        paperPhaselessDqdth (dpdv G B θ v) v (activePower G B θ v) ≠ dqdth G B θ v := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 0
  let θ : Fin 2 → ℝ := ![0, 0]
  let v : Fin 2 → ℝ := ![1, 2]
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; simp [B]
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  refine ⟨G, B, θ, v, hG, hB, hv, fun h ↦ ?_⟩
  have h01 := congrFun₂ h 0 1
  rw [paperPhaselessDqdth_entry, dpdv_apply, dqdth_apply] at h01
  simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false] at h01
  simp [G, B, θ, v] at h01

/-! ### Erratum 2a: Wrong minus sign in the Gershgorin phase-angle recovery conditions -/

/-- Counterexample showing that the literal minus-sign reactive-power Gershgorin conditions fail to
imply invertibility of the active-power phase-angle sensitivity block `∂p/∂θ`. -/
theorem erratum2a_thm1_q_minus_false :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (θ v : Fin 2 → ℝ) (Bset : Finset (Fin 2)),
      G.IsSymm ∧ B.IsSymm ∧ Bset.Nonempty ∧ Bset ≠ Finset.univ ∧ (∀ i, 0 < v i) ∧
        (∀ i : ↥Bset,
          |reactivePower G B θ v i| >
            (1 / 2 : ℝ) * v i *
              ((∑ k ∈ Finset.univ.erase i, |dqdvSub G B θ v Bset k i|) -
                |dqdvSub G B θ v Bset i i|) ∧
          |reactivePower G B θ v i| >
            (1 / 2 : ℝ) *
              ((∑ k ∈ Finset.univ.erase i, v k * |dqdvSub G B θ v Bset i k|) -
                v i * |dqdvSub G B θ v Bset i i|)) ∧
        ¬ IsUnit (dpdthSub G B θ v Bset) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, -1]]
  let θ : Fin 2 → ℝ := ![0, 0]
  let v : Fin 2 → ℝ := ![1, 1]
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hq1 : reactivePower G B θ v 1 = 1 := by
    rw [reactivePower_apply, Fin.sum_univ_two]; simp [G, B, θ, v]
  have hdq1 : dqdv G B θ v 1 1 = 2 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_two]; simp [G, B, θ, v]
  have hcond : ∀ i : ↥({1} : Finset (Fin 2)),
      |reactivePower G B θ v i| >
        (1 / 2 : ℝ) * v i *
          ((∑ k ∈ Finset.univ.erase i, |dqdvSub G B θ v {1} k i|) -
            |dqdvSub G B θ v {1} i i|) ∧
      |reactivePower G B θ v i| >
        (1 / 2 : ℝ) *
          ((∑ k ∈ Finset.univ.erase i, v k * |dqdvSub G B θ v {1} i k|) -
            v i * |dqdvSub G B θ v {1} i i|) := by
    rintro ⟨i, hi⟩; simp only [Finset.mem_singleton] at hi; subst hi
    rw [sum_erase_singleton 1, sum_erase_singleton 1, dqdvSub_apply]
    change |reactivePower G B θ v 1| > _ ∧ |reactivePower G B θ v 1| > _
    rw [hq1, hdq1]; simp only [v, Matrix.cons_val_one]; norm_num
  have hsing : ¬ IsUnit (dpdthSub G B θ v {1}) := by
    refine not_isUnit_of_mulVec_eq_zero (w := fun _ ↦ (1 : ℝ)) ?_ ?_
    · ext ⟨i, hi⟩; simp only [Finset.mem_singleton] at hi; subst hi
      rw [Matrix.mulVec, dotProduct, univ_eq_singleton_fin2, Finset.sum_singleton, dpdthSub_apply]
      change dpdth G B θ v 1 1 * 1 = 0
      rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_two]; simp [G, B, θ, v]
    · intro h0; have h1 := congrFun h0 ⟨1, by simp⟩; norm_num at h1
  exact ⟨G, B, θ, v, {1}, hG, hB, ⟨1, by simp⟩, singleton_fin2_ne_univ, hv, hcond, hsing⟩

/-- Counterexample showing that the literal minus-sign active-power Gershgorin conditions fail to
imply invertibility of the reactive-power phase-angle sensitivity block `∂q/∂θ`. -/
theorem erratum2a_thm1_p_minus_false :
    ∃ (G B : Matrix (Fin 2) (Fin 2) ℝ) (θ v : Fin 2 → ℝ) (Bset : Finset (Fin 2)),
      G.IsSymm ∧ B.IsSymm ∧ Bset.Nonempty ∧ Bset ≠ Finset.univ ∧ (∀ i, 0 < v i) ∧
        (∀ i : ↥Bset,
          |activePower G B θ v i| >
            (1 / 2 : ℝ) * v i *
              ((∑ k ∈ Finset.univ.erase i, |dpdvSub G B θ v Bset k i|) -
                |dpdvSub G B θ v Bset i i|) ∧
          |activePower G B θ v i| >
            (1 / 2 : ℝ) *
              ((∑ k ∈ Finset.univ.erase i, v k * |dpdvSub G B θ v Bset i k|) -
                v i * |dpdvSub G B θ v Bset i i|)) ∧
        ¬ IsUnit (dqdthSub G B θ v Bset) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let θ : Fin 2 → ℝ := ![0, 0]
  let v : Fin 2 → ℝ := ![1, 1]
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hp1 : activePower G B θ v 1 = 1 := by
    rw [activePower_apply, Fin.sum_univ_two]; simp [G, B, θ, v]
  have hdp1 : dpdv G B θ v 1 1 = 2 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_two]; simp [G, B, θ, v]
  have hcond : ∀ i : ↥({1} : Finset (Fin 2)),
      |activePower G B θ v i| >
        (1 / 2 : ℝ) * v i *
          ((∑ k ∈ Finset.univ.erase i, |dpdvSub G B θ v {1} k i|) -
            |dpdvSub G B θ v {1} i i|) ∧
      |activePower G B θ v i| >
        (1 / 2 : ℝ) *
          ((∑ k ∈ Finset.univ.erase i, v k * |dpdvSub G B θ v {1} i k|) -
            v i * |dpdvSub G B θ v {1} i i|) := by
    rintro ⟨i, hi⟩; simp only [Finset.mem_singleton] at hi; subst hi
    rw [sum_erase_singleton 1, sum_erase_singleton 1, dpdvSub_apply]
    change |activePower G B θ v 1| > _ ∧ |activePower G B θ v 1| > _
    rw [hp1, hdp1]; simp only [v, Matrix.cons_val_one]; norm_num
  have hsing : ¬ IsUnit (dqdthSub G B θ v {1}) := by
    refine not_isUnit_of_mulVec_eq_zero (w := fun _ ↦ (1 : ℝ)) ?_ ?_
    · ext ⟨i, hi⟩; simp only [Finset.mem_singleton] at hi; subst hi
      rw [Matrix.mulVec, dotProduct, univ_eq_singleton_fin2, Finset.sum_singleton, dqdthSub_apply]
      change dqdth G B θ v 1 1 * 1 = 0
      rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_two]; simp [G, B, θ, v]
    · intro h0; have h1 := congrFun h0 ⟨1, by simp⟩; norm_num at h1
  exact ⟨G, B, θ, v, {1}, hG, hB, ⟨1, by simp⟩, singleton_fin2_ne_univ, hv, hcond, hsing⟩

/-! ### Erratum 2b: Inner row-or-column disjunction even with repaired plus signs -/

/-- Counterexample showing that even after replacing the minus sign by a plus sign in the
reactive-power Gershgorin conditions, quantifying `∀ i ∈ Bset, col_i ∨ row_i` fails to ensure
invertibility of `∂p/∂θ`. -/
theorem erratum2b_thm1_q_innerOr_false :
    ∃ (G B : Matrix (Fin 3) (Fin 3) ℝ) (θ v : Fin 3 → ℝ) (Bset : Finset (Fin 3)),
      G.IsSymm ∧ B.IsSymm ∧ Bset.Nonempty ∧ Bset ≠ Finset.univ ∧ (∀ i, 0 < v i) ∧
        (∀ i : ↥Bset,
          |reactivePower G B θ v i| >
            (1 / 2 : ℝ) * v i *
              ((∑ k ∈ Finset.univ.erase i, |dqdvSub G B θ v Bset k i|) +
                |dqdvSub G B θ v Bset i i|) ∨
          |reactivePower G B θ v i| >
            (1 / 2 : ℝ) *
              ((∑ k ∈ Finset.univ.erase i, v k * |dqdvSub G B θ v Bset i k|) +
                v i * |dqdvSub G B θ v Bset i i|)) ∧
        ¬ IsUnit (dpdthSub G B θ v Bset) := by
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 5 / 4, -5], ![5 / 4, 0, 0], ![-5, 0, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-(1 / 2), -(25 / 16), 0], ![-(25 / 16), -(1 / 2), 3 / 2], ![0, 3 / 2, 0]]
  let α : ℝ := Real.arcsin (3 / 5 : ℝ)
  let θ : Fin 3 → ℝ := ![α, 0, 0]
  let v : Fin 3 → ℝ := ![1, 1, 1]
  have hsin : Real.sin α = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos : Real.cos α = 4 / 5 := by
    rw [show α = Real.arcsin (3 / 5 : ℝ) from rfl, Real.cos_arcsin,
      show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hq0 : reactivePower G B θ v 0 = -(1 / 2) := by
    rw [reactivePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v, hsin, hcos]; norm_num
  have hq1 : reactivePower G B θ v 1 = -(1 / 2) := by
    rw [reactivePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdq00 : dqdv G B θ v 0 0 = 0 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]
    simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdq10 : dqdv G B θ v 1 0 = 1 / 2 := by
    rw [dqdv_apply]; simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdq11 : dqdv G B θ v 1 1 = 0 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]
    simp [G, B, θ, v, hsin, hcos]; norm_num
  have hcond : ∀ i : ↥({0, 1} : Finset (Fin 3)),
      |reactivePower G B θ v i| >
        (1 / 2 : ℝ) * v i *
          ((∑ k ∈ Finset.univ.erase i, |dqdvSub G B θ v {0, 1} k i|) +
            |dqdvSub G B θ v {0, 1} i i|) ∨
      |reactivePower G B θ v i| >
        (1 / 2 : ℝ) *
          ((∑ k ∈ Finset.univ.erase i, v k * |dqdvSub G B θ v {0, 1} i k|) +
            v i * |dqdvSub G B θ v {0, 1} i i|) := by
    rintro ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp_all) with rfl | rfl
    · left; rw [sum_erase_eq_sub_univ, sum_univ_pair_fin3]; simp only [dqdvSub_apply]
      rw [hq0, hdq00, hdq10]; simp only [v, Matrix.cons_val_zero]; norm_num
    · right; rw [sum_erase_eq_sub_univ, sum_univ_pair_fin3]; simp only [dqdvSub_apply]
      rw [hq1, hdq10, hdq11]; simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hdp00 : dpdth G B θ v 0 0 = 1 := by
    rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]
    simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdp01 : dpdth G B θ v 0 1 = 2 := by
    rw [dpdth_apply]; simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdp10 : dpdth G B θ v 1 0 = 1 / 2 := by
    rw [dpdth_apply]; simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdp11 : dpdth G B θ v 1 1 = 1 := by
    rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]
    simp [G, B, θ, v, hsin, hcos]; norm_num
  have hsing : ¬ IsUnit (dpdthSub G B θ v {0, 1}) := by
    let w : ↥({0, 1} : Finset (Fin 3)) → ℝ := fun k ↦ if k.1 = 0 then 2 else -1
    refine not_isUnit_of_mulVec_eq_zero (w := w) ?_ ?_
    · ext ⟨i, hi⟩; rw [Matrix.mulVec, dotProduct, sum_univ_pair_fin3]
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp_all) with rfl | rfl
      · simp only [dpdthSub_apply, w]
        change dpdth G B θ v 0 0 * 2 + dpdth G B θ v 0 1 * -1 = 0; rw [hdp00, hdp01]; norm_num
      · simp only [dpdthSub_apply, w]
        change dpdth G B θ v 1 0 * 2 + dpdth G B θ v 1 1 * -1 = 0; rw [hdp10, hdp11]; norm_num
    · intro h0; have hval := congrFun h0 ⟨0, by simp⟩; simp [w] at hval
  exact ⟨G, B, θ, v, {0, 1}, hG, hB, ⟨0, by simp⟩, pair_fin3_ne_univ, hv, hcond, hsing⟩

/-- Counterexample showing that even after replacing the minus sign by a plus sign in the
active-power Gershgorin conditions, quantifying `∀ i ∈ Bset, col_i ∨ row_i` fails to ensure
invertibility of `∂q/∂θ`. -/
theorem erratum2b_thm1_p_innerOr_false :
    ∃ (G B : Matrix (Fin 3) (Fin 3) ℝ) (θ v : Fin 3 → ℝ) (Bset : Finset (Fin 3)),
      G.IsSymm ∧ B.IsSymm ∧ Bset.Nonempty ∧ Bset ≠ Finset.univ ∧ (∀ i, 0 < v i) ∧
        (∀ i : ↥Bset,
          |activePower G B θ v i| >
            (1 / 2 : ℝ) * v i *
              ((∑ k ∈ Finset.univ.erase i, |dpdvSub G B θ v Bset k i|) +
                |dpdvSub G B θ v Bset i i|) ∨
          |activePower G B θ v i| >
            (1 / 2 : ℝ) *
              ((∑ k ∈ Finset.univ.erase i, v k * |dpdvSub G B θ v Bset i k|) +
                v i * |dpdvSub G B θ v Bset i i|)) ∧
        ¬ IsUnit (dqdthSub G B θ v Bset) := by
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-(1 / 2), -(25 / 16), 0], ![-(25 / 16), -(1 / 2), 3 / 2], ![0, 3 / 2, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, -(5 / 4), 5], ![-(5 / 4), 0, 0], ![5, 0, 0]]
  let α : ℝ := Real.arcsin (3 / 5 : ℝ)
  let θ : Fin 3 → ℝ := ![α, 0, 0]
  let v : Fin 3 → ℝ := ![1, 1, 1]
  have hsin : Real.sin α = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos : Real.cos α = 4 / 5 := by
    rw [show α = Real.arcsin (3 / 5 : ℝ) from rfl, Real.cos_arcsin,
      show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hp0 : activePower G B θ v 0 = 1 / 2 := by
    rw [activePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v, hsin, hcos]; norm_num
  have hp1 : activePower G B θ v 1 = 1 / 2 := by
    rw [activePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdp00 : dpdv G B θ v 0 0 = 0 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]
    simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdp10 : dpdv G B θ v 1 0 = -(1 / 2) := by
    rw [dpdv_apply]; simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdp11 : dpdv G B θ v 1 1 = 0 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]
    simp [G, B, θ, v, hsin, hcos]; norm_num
  have hcond : ∀ i : ↥({0, 1} : Finset (Fin 3)),
      |activePower G B θ v i| >
        (1 / 2 : ℝ) * v i *
          ((∑ k ∈ Finset.univ.erase i, |dpdvSub G B θ v {0, 1} k i|) +
            |dpdvSub G B θ v {0, 1} i i|) ∨
      |activePower G B θ v i| >
        (1 / 2 : ℝ) *
          ((∑ k ∈ Finset.univ.erase i, v k * |dpdvSub G B θ v {0, 1} i k|) +
            v i * |dpdvSub G B θ v {0, 1} i i|) := by
    rintro ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp_all) with rfl | rfl
    · left; rw [sum_erase_eq_sub_univ, sum_univ_pair_fin3]; simp only [dpdvSub_apply]
      rw [hp0, hdp00, hdp10]; simp only [v, Matrix.cons_val_zero]; norm_num
    · right; rw [sum_erase_eq_sub_univ, sum_univ_pair_fin3]; simp only [dpdvSub_apply]
      rw [hp1, hdp10, hdp11]; simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hdq00 : dqdth G B θ v 0 0 = 1 := by
    rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]
    simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdq01 : dqdth G B θ v 0 1 = 2 := by
    rw [dqdth_apply]; simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdq10 : dqdth G B θ v 1 0 = 1 / 2 := by
    rw [dqdth_apply]; simp [G, B, θ, v, hsin, hcos]; norm_num
  have hdq11 : dqdth G B θ v 1 1 = 1 := by
    rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]
    simp [G, B, θ, v, hsin, hcos]; norm_num
  have hsing : ¬ IsUnit (dqdthSub G B θ v {0, 1}) := by
    let w : ↥({0, 1} : Finset (Fin 3)) → ℝ := fun k ↦ if k.1 = 0 then 2 else -1
    refine not_isUnit_of_mulVec_eq_zero (w := w) ?_ ?_
    · ext ⟨i, hi⟩; rw [Matrix.mulVec, dotProduct, sum_univ_pair_fin3]
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp_all) with rfl | rfl
      · simp only [dqdthSub_apply, w]
        change dqdth G B θ v 0 0 * 2 + dqdth G B θ v 0 1 * -1 = 0; rw [hdq00, hdq01]; norm_num
      · simp only [dqdthSub_apply, w]
        change dqdth G B θ v 1 0 * 2 + dqdth G B θ v 1 1 * -1 = 0; rw [hdq10, hdq11]; norm_num
    · intro h0; have hval := congrFun h0 ⟨0, by simp⟩; simp [w] at hval
  exact ⟨G, B, θ, v, {0, 1}, hG, hB, ⟨0, by simp⟩, pair_fin3_ne_univ, hv, hcond, hsing⟩

/-! ### Errata 3a and 3b: Block-Gershgorin Jacobian invertibility failures -/

/-- Counterexample showing that under the literal left-multiplied phaseless formulas
`paperPhaselessDpdthSub` and `paperPhaselessDqdthSub`, the first spectral-norm block condition
can hold while `powerFlowJacobian` is singular. -/
theorem erratum3a_thm2_leftDiag_row_false :
    ∃ (G B : Matrix (Fin 3) (Fin 3) ℝ) (θ v : Fin 3 → ℝ) (Bset : Finset (Fin 3)),
      G.IsSymm ∧ B.IsSymm ∧ Bset.Nonempty ∧ Bset ≠ Finset.univ ∧ (∀ i, 0 < v i) ∧
        IsUnit (paperPhaselessDpdthSub G B θ v Bset) ∧
        IsUnit (dqdvSub G B θ v Bset) ∧
        ‖(paperPhaselessDpdthSub G B θ v Bset)⁻¹ * dpdvSub G B θ v Bset‖ < 1 ∧
        ‖(dqdvSub G B θ v Bset)⁻¹ * paperPhaselessDqdthSub G B θ v Bset‖ < 1 ∧
        ¬ IsUnit (powerFlowJacobian G B θ v Bset) := by
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 0, -2], ![0, 0, 4], ![-2, 4, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-(17 / 4), 1, -1], ![1, -3, 4], ![-1, 4, 0]]
  let θ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
  let v : Fin 3 → ℝ := ![4, 1, 1]
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hp0 : activePower G B θ v 0 = 0 := by
    rw [activePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hp1 : activePower G B θ v 1 = 0 := by
    rw [activePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hq0 : reactivePower G B θ v 0 = 60 := by
    rw [reactivePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hq1 : reactivePower G B θ v 1 = -1 := by
    rw [reactivePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdp00 : dpdv G B θ v 0 0 = 0 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdp01 : dpdv G B θ v 0 1 = 4 := by rw [dpdv_apply]; simp [G, B, θ, v]
  have hdp10 : dpdv G B θ v 1 0 = -1 := by rw [dpdv_apply]; simp [G, B, θ, v]
  have hdp11 : dpdv G B θ v 1 1 = 0 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdq00 : dqdv G B θ v 0 0 = 32 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdq01 : dqdv G B θ v 0 1 = 0 := by rw [dqdv_apply]; simp [G, B, θ, v]
  have hdq10 : dqdv G B θ v 1 0 = 0 := by rw [dqdv_apply]; simp [G, B, θ, v]
  have hdq11 : dqdv G B θ v 1 1 = 2 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hpap00 : paperPhaselessDpdth (dqdv G B θ v) v (reactivePower G B θ v) 0 0 = 8 := by
    rw [paperPhaselessDpdth_entry, hdq00, hq0]; simp [v]; norm_num
  have hpap01 : paperPhaselessDpdth (dqdv G B θ v) v (reactivePower G B θ v) 0 1 = 0 := by
    rw [paperPhaselessDpdth_entry, hdq01]; simp [show (0 : Fin 3) ≠ 1 by decide]
  have hpap10 : paperPhaselessDpdth (dqdv G B θ v) v (reactivePower G B θ v) 1 0 = 0 := by
    rw [paperPhaselessDpdth_entry, hdq10]; simp [show (1 : Fin 3) ≠ 0 by decide]
  have hpap11 : paperPhaselessDpdth (dqdv G B θ v) v (reactivePower G B θ v) 1 1 = 4 := by
    rw [paperPhaselessDpdth_entry, hdq11, hq1]; simp [v]; norm_num
  let invA11 : Matrix ↥({0, 1} : Finset (Fin 3)) ↥({0, 1} : Finset (Fin 3)) ℝ :=
    Matrix.diagonal fun k ↦ if k.1 = 0 then (1 / 8 : ℝ) else (1 / 4 : ℝ)
  have hA11_mul : paperPhaselessDpdthSub G B θ v {0, 1} * invA11 = 1 := by
    refine matrix_pair_ext ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, paperPhaselessDpdthSub_apply, hpap00,
        paperPhaselessDpdthSub_apply, hpap01]
      simp [invA11]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, paperPhaselessDpdthSub_apply, hpap00,
        paperPhaselessDpdthSub_apply, hpap01]
      simp [invA11]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, paperPhaselessDpdthSub_apply, hpap10,
        paperPhaselessDpdthSub_apply, hpap11]
      simp [invA11]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, paperPhaselessDpdthSub_apply, hpap10,
        paperPhaselessDpdthSub_apply, hpap11]
      simp [invA11]
  obtain ⟨hA11_unit, hA11_inv⟩ := isUnit_and_inv_eq_of_mul_eq_one hA11_mul
  let invA22 : Matrix ↥({0, 1} : Finset (Fin 3)) ↥({0, 1} : Finset (Fin 3)) ℝ :=
    Matrix.diagonal fun k ↦ if k.1 = 0 then (1 / 32 : ℝ) else (1 / 2 : ℝ)
  have hA22_mul : dqdvSub G B θ v {0, 1} * invA22 = 1 := by
    refine matrix_pair_ext ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq00, dqdvSub_apply, hdq01]
      simp [invA22]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq00, dqdvSub_apply, hdq01]
      simp [invA22]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq10, dqdvSub_apply, hdq11]
      simp [invA22]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq10, dqdvSub_apply, hdq11]
      simp [invA22]
  obtain ⟨hA22_unit, hA22_inv⟩ := isUnit_and_inv_eq_of_mul_eq_one hA22_mul
  have hnorm1 : ‖(paperPhaselessDpdthSub G B θ v {0, 1})⁻¹ * dpdvSub G B θ v {0, 1}‖ < 1 := by
    have hle :
        ‖(paperPhaselessDpdthSub G B θ v {0, 1})⁻¹ * dpdvSub G B θ v {0, 1}‖ ≤ (3 / 4 : ℝ) := by
      refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
      rw [hA11_inv, sum_sq_pair_fin3]
      simp only [Matrix.mul_apply, sum_univ_pair_fin3, dpdvSub_apply, invA11]
      simp [hdp00, hdp01, hdp10, hdp11]; norm_num
    linarith
  have hpapQ00 : paperPhaselessDqdth (dpdv G B θ v) v (activePower G B θ v) 0 0 = 0 := by
    rw [paperPhaselessDqdth_entry, hdp00, hp0]; simp
  have hpapQ01 : paperPhaselessDqdth (dpdv G B θ v) v (activePower G B θ v) 0 1 = -16 := by
    rw [paperPhaselessDqdth_entry, hdp01]; simp [v, show (0 : Fin 3) ≠ 1 by decide]; norm_num
  have hpapQ10 : paperPhaselessDqdth (dpdv G B θ v) v (activePower G B θ v) 1 0 = 1 := by
    rw [paperPhaselessDqdth_entry, hdp10]; simp [v, show (1 : Fin 3) ≠ 0 by decide]
  have hpapQ11 : paperPhaselessDqdth (dpdv G B θ v) v (activePower G B θ v) 1 1 = 0 := by
    rw [paperPhaselessDqdth_entry, hdp11, hp1]; simp
  have hnorm2 :
      ‖(dqdvSub G B θ v {0, 1})⁻¹ * paperPhaselessDqdthSub G B θ v {0, 1}‖ < 1 := by
    have hle :
        ‖(dqdvSub G B θ v {0, 1})⁻¹ * paperPhaselessDqdthSub G B θ v {0, 1}‖ ≤ (3 / 4 : ℝ) := by
      refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
      rw [hA22_inv, sum_sq_pair_fin3]
      simp only [Matrix.mul_apply, sum_univ_pair_fin3, paperPhaselessDqdthSub_apply, invA22]
      simp [hpapQ00, hpapQ01, hpapQ10, hpapQ11]; norm_num
    linarith
  have hsing : ¬ IsUnit (powerFlowJacobian G B θ v {0, 1}) := by
    have hdpth00 : dpdth G B θ v 0 0 = 8 := by
      rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
    have hdpth01 : dpdth G B θ v 0 1 = 0 := by rw [dpdth_apply]; simp [G, B, θ, v]
    have hdpth10 : dpdth G B θ v 1 0 = 0 := by rw [dpdth_apply]; simp [G, B, θ, v]
    have hdpth11 : dpdth G B θ v 1 1 = 4 := by
      rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
    have hdqth00 : dqdth G B θ v 0 0 = 0 := by
      rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
    have hdqth01 : dqdth G B θ v 0 1 = -4 := by rw [dqdth_apply]; simp [G, B, θ, v]
    have hdqth10 : dqdth G B θ v 1 0 = 4 := by rw [dqdth_apply]; simp [G, B, θ, v]
    have hdqth11 : dqdth G B θ v 1 1 = 0 := by
      rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
    let w : ↥({0, 1} : Finset (Fin 3)) ⊕ ↥({0, 1} : Finset (Fin 3)) → ℝ :=
      Sum.elim (fun k ↦ if k.1 = 0 then 1 else 0) (fun k ↦ if k.1 = 0 then 0 else -2)
    refine not_isUnit_of_mulVec_eq_zero (w := w) ?_ ?_
    · ext p
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_univ_pair_fin3, sum_univ_pair_fin3]
      rcases p with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp_all) with rfl | rfl
      · simp only [powerFlowJacobian_apply₁₁, powerFlowJacobian_apply₁₂, w]
        change dpdth G B θ v 0 0 * 1 + dpdth G B θ v 0 1 * 0 +
          (dpdv G B θ v 0 0 * 0 + dpdv G B θ v 0 1 * -2) = 0
        rw [hdpth00, hdpth01, hdp00, hdp01]; norm_num
      · simp only [powerFlowJacobian_apply₁₁, powerFlowJacobian_apply₁₂, w]
        change dpdth G B θ v 1 0 * 1 + dpdth G B θ v 1 1 * 0 +
          (dpdv G B θ v 1 0 * 0 + dpdv G B θ v 1 1 * -2) = 0
        rw [hdpth10, hdpth11, hdp10, hdp11]; norm_num
      · simp only [powerFlowJacobian_apply₂₁, powerFlowJacobian_apply₂₂, w]
        change dqdth G B θ v 0 0 * 1 + dqdth G B θ v 0 1 * 0 +
          (dqdv G B θ v 0 0 * 0 + dqdv G B θ v 0 1 * -2) = 0
        rw [hdqth00, hdqth01, hdq00, hdq01]; norm_num
      · simp only [powerFlowJacobian_apply₂₁, powerFlowJacobian_apply₂₂, w]
        change dqdth G B θ v 1 0 * 1 + dqdth G B θ v 1 1 * 0 +
          (dqdv G B θ v 1 0 * 0 + dqdv G B θ v 1 1 * -2) = 0
        rw [hdqth10, hdqth11, hdq10, hdq11]; norm_num
    · intro h0; have hval := congrFun h0 (Sum.inl ⟨0, by simp⟩); simp [w] at hval
  exact ⟨G, B, θ, v, {0, 1}, hG, hB, ⟨0, by simp⟩, pair_fin3_ne_univ, hv,
    hA11_unit, hA22_unit, hnorm1, hnorm2, hsing⟩

/-- Counterexample showing that even with the exact `∂p/∂θ` and `∂q/∂θ` blocks (after repairing
left-to-right `diag(v)` multiplication), swapping the inverse side to `(∂p/∂θ)⁻¹ * ∂q/∂θ` and
`(∂q/∂v)⁻¹ * ∂p/∂v` fails to imply nonsingularity of `powerFlowJacobian`. -/
theorem erratum3b_thm2_swappedInv_false :
    ∃ (G B : Matrix (Fin 3) (Fin 3) ℝ) (θ v : Fin 3 → ℝ) (Bset : Finset (Fin 3)),
      G.IsSymm ∧ B.IsSymm ∧ Bset.Nonempty ∧ Bset ≠ Finset.univ ∧ (∀ i, 0 < v i) ∧
        IsUnit (dpdthSub G B θ v Bset) ∧
        IsUnit (dqdvSub G B θ v Bset) ∧
        ‖(dpdthSub G B θ v Bset)⁻¹ * dqdthSub G B θ v Bset‖ < 1 ∧
        ‖(dqdvSub G B θ v Bset)⁻¹ * dpdvSub G B θ v Bset‖ < 1 ∧
        ¬ IsUnit (powerFlowJacobian G B θ v Bset) := by
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 4, 1, -1], ![1, 1, -2], ![-1, -2, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 0, 0], ![0, 0, -4], ![0, -4, 0]]
  let θ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
  let v : Fin 3 → ℝ := ![4, 1, 1]
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hdpth00 : dpdth G B θ v 0 0 = 0 := by
    rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdpth01 : dpdth G B θ v 0 1 = 4 := by rw [dpdth_apply]; simp [G, B, θ, v]
  have hdpth10 : dpdth G B θ v 1 0 = -4 := by rw [dpdth_apply]; simp [G, B, θ, v]
  have hdpth11 : dpdth G B θ v 1 1 = 0 := by
    rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdq00 : dqdv G B θ v 0 0 = 0 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdq01 : dqdv G B θ v 0 1 = 4 := by rw [dqdv_apply]; simp [G, B, θ, v]
  have hdq10 : dqdv G B θ v 1 0 = -1 := by rw [dqdv_apply]; simp [G, B, θ, v]
  have hdq11 : dqdv G B θ v 1 1 = 0 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdp00 : dpdv G B θ v 0 0 = 2 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdp01 : dpdv G B θ v 0 1 = 0 := by rw [dpdv_apply]; simp [G, B, θ, v]
  have hdp10 : dpdv G B θ v 1 0 = 0 := by rw [dpdv_apply]; simp [G, B, θ, v]
  have hdp11 : dpdv G B θ v 1 1 = 0 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdqth00 : dqdth G B θ v 0 0 = 0 := by
    rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdqth01 : dqdth G B θ v 0 1 = 0 := by rw [dqdth_apply]; simp [G, B, θ, v]
  have hdqth10 : dqdth G B θ v 1 0 = 0 := by rw [dqdth_apply]; simp [G, B, θ, v]
  have hdqth11 : dqdth G B θ v 1 1 = -2 := by
    rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  let invA11 : Matrix ↥({0, 1} : Finset (Fin 3)) ↥({0, 1} : Finset (Fin 3)) ℝ :=
    Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 1 then -(1 / 4 : ℝ)
      else if i.1 = 1 ∧ j.1 = 0 then (1 / 4 : ℝ) else 0
  have hA11_mul : dpdthSub G B θ v {0, 1} * invA11 = 1 := by
    refine matrix_pair_ext ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dpdthSub_apply, hdpth00, dpdthSub_apply, hdpth01]
      simp [invA11]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dpdthSub_apply, hdpth00, dpdthSub_apply, hdpth01]
      simp [invA11]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dpdthSub_apply, hdpth10, dpdthSub_apply, hdpth11]
      simp [invA11]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dpdthSub_apply, hdpth10, dpdthSub_apply, hdpth11]
      simp [invA11]
  obtain ⟨hA11_unit, hA11_inv⟩ := isUnit_and_inv_eq_of_mul_eq_one hA11_mul
  let invA22 : Matrix ↥({0, 1} : Finset (Fin 3)) ↥({0, 1} : Finset (Fin 3)) ℝ :=
    Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 1 then -(1 : ℝ)
      else if i.1 = 1 ∧ j.1 = 0 then (1 / 4 : ℝ) else 0
  have hA22_mul : dqdvSub G B θ v {0, 1} * invA22 = 1 := by
    refine matrix_pair_ext ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq00, dqdvSub_apply, hdq01]
      simp [invA22]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq00, dqdvSub_apply, hdq01]
      simp [invA22]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq10, dqdvSub_apply, hdq11]
      simp [invA22]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq10, dqdvSub_apply, hdq11]
      simp [invA22]
  obtain ⟨hA22_unit, hA22_inv⟩ := isUnit_and_inv_eq_of_mul_eq_one hA22_mul
  have hnorm1 : ‖(dpdthSub G B θ v {0, 1})⁻¹ * dqdthSub G B θ v {0, 1}‖ < 1 := by
    have hle : ‖(dpdthSub G B θ v {0, 1})⁻¹ * dqdthSub G B θ v {0, 1}‖ ≤ (3 / 4 : ℝ) := by
      refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
      rw [hA11_inv, sum_sq_pair_fin3]
      simp only [Matrix.mul_apply, sum_univ_pair_fin3, dqdthSub_apply, invA11]
      simp [hdqth00, hdqth01, hdqth10, hdqth11]; norm_num
    linarith
  have hnorm2 : ‖(dqdvSub G B θ v {0, 1})⁻¹ * dpdvSub G B θ v {0, 1}‖ < 1 := by
    have hle : ‖(dqdvSub G B θ v {0, 1})⁻¹ * dpdvSub G B θ v {0, 1}‖ ≤ (3 / 4 : ℝ) := by
      refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
      rw [hA22_inv, sum_sq_pair_fin3]
      simp only [Matrix.mul_apply, sum_univ_pair_fin3, dpdvSub_apply, invA22]
      simp [hdp00, hdp01, hdp10, hdp11]; norm_num
    linarith
  have hsing : ¬ IsUnit (powerFlowJacobian G B θ v {0, 1}) := by
    let w : ↥({0, 1} : Finset (Fin 3)) ⊕ ↥({0, 1} : Finset (Fin 3)) → ℝ :=
      Sum.elim (fun k ↦ if k.1 = 0 then 0 else -1) (fun k ↦ if k.1 = 0 then 2 else 0)
    refine not_isUnit_of_mulVec_eq_zero (w := w) ?_ ?_
    · ext p
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_univ_pair_fin3, sum_univ_pair_fin3]
      rcases p with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp_all) with rfl | rfl
      · simp only [powerFlowJacobian_apply₁₁, powerFlowJacobian_apply₁₂, w]
        change dpdth G B θ v 0 0 * 0 + dpdth G B θ v 0 1 * -1 +
          (dpdv G B θ v 0 0 * 2 + dpdv G B θ v 0 1 * 0) = 0
        rw [hdpth00, hdpth01, hdp00, hdp01]; norm_num
      · simp only [powerFlowJacobian_apply₁₁, powerFlowJacobian_apply₁₂, w]
        change dpdth G B θ v 1 0 * 0 + dpdth G B θ v 1 1 * -1 +
          (dpdv G B θ v 1 0 * 2 + dpdv G B θ v 1 1 * 0) = 0
        rw [hdpth10, hdpth11, hdp10, hdp11]; norm_num
      · simp only [powerFlowJacobian_apply₂₁, powerFlowJacobian_apply₂₂, w]
        change dqdth G B θ v 0 0 * 0 + dqdth G B θ v 0 1 * -1 +
          (dqdv G B θ v 0 0 * 2 + dqdv G B θ v 0 1 * 0) = 0
        rw [hdqth00, hdqth01, hdq00, hdq01]; norm_num
      · simp only [powerFlowJacobian_apply₂₁, powerFlowJacobian_apply₂₂, w]
        change dqdth G B θ v 1 0 * 0 + dqdth G B θ v 1 1 * -1 +
          (dqdv G B θ v 1 0 * 2 + dqdv G B θ v 1 1 * 0) = 0
        rw [hdqth10, hdqth11, hdq10, hdq11]; norm_num
    · intro h0; have hval := congrFun h0 (Sum.inr ⟨0, by simp⟩); simp [w] at hval
  exact ⟨G, B, θ, v, {0, 1}, hG, hB, ⟨0, by simp⟩, pair_fin3_ne_univ, hv,
    hA11_unit, hA22_unit, hnorm1, hnorm2, hsing⟩

/-! ### Erratum 4: Failure of subset heredity in Theorem 2 -/

/-- Counterexample showing that even for the repaired Theorem 2 spectral-norm conditions on a
proper nonempty PQ bus subset `Bset`, the conditions need not be inherited by a strict nonempty
subset `Bsub ⊂ Bset`, and `powerFlowJacobian` on `Bsub` can be singular. -/
theorem erratum4_thm2_subset_heredity_false :
    ∃ (G B : Matrix (Fin 3) (Fin 3) ℝ) (θ v : Fin 3 → ℝ) (Bset Bsub : Finset (Fin 3)),
      G.IsSymm ∧ B.IsSymm ∧ Bsub.Nonempty ∧ Bsub ⊂ Bset ∧ Bset ≠ Finset.univ ∧
        (∀ i, 0 < v i) ∧
        IsUnit (dpdthSub G B θ v Bset) ∧
        IsUnit (dqdvSub G B θ v Bset) ∧
        ‖(dpdthSub G B θ v Bset)⁻¹ * dpdvSub G B θ v Bset‖ < 1 ∧
        ‖(dqdvSub G B θ v Bset)⁻¹ * dqdthSub G B θ v Bset‖ < 1 ∧
        1 ≤ ‖(dpdthSub G B θ v Bsub)⁻¹ * dpdvSub G B θ v Bsub‖ ∧
        ¬ IsUnit (powerFlowJacobian G B θ v Bsub) := by
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 0, 2], ![0, 0, 0], ![2, 0, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-(5 / 2), -4, 5], ![-4, -50, 5], ![5, 5, 0]]
  let θ : Fin 3 → ℝ := ![0, 0, 0]
  let v : Fin 3 → ℝ := ![1, 1, 1]
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hdpth00 : dpdth G B θ v 0 0 = 1 := by
    rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdpth01 : dpdth G B θ v 0 1 = 4 := by rw [dpdth_apply]; simp [G, B, θ, v]
  have hdpth10 : dpdth G B θ v 1 0 = 4 := by rw [dpdth_apply]; simp [G, B, θ, v]
  have hdpth11 : dpdth G B θ v 1 1 = 1 := by
    rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdp00 : dpdv G B θ v 0 0 = 2 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdp01 : dpdv G B θ v 0 1 = 0 := by rw [dpdv_apply]; simp [G, B, θ, v]
  have hdp10 : dpdv G B θ v 1 0 = 0 := by rw [dpdv_apply]; simp [G, B, θ, v]
  have hdp11 : dpdv G B θ v 1 1 = 0 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdqth00 : dqdth G B θ v 0 0 = 2 := by
    rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdqth01 : dqdth G B θ v 0 1 = 0 := by rw [dqdth_apply]; simp [G, B, θ, v]
  have hdqth10 : dqdth G B θ v 1 0 = 0 := by rw [dqdth_apply]; simp [G, B, θ, v]
  have hdqth11 : dqdth G B θ v 1 1 = 0 := by
    rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]
  have hdq00 : dqdv G B θ v 0 0 = 4 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdq01 : dqdv G B θ v 0 1 = 4 := by rw [dqdv_apply]; simp [G, B, θ, v]
  have hdq10 : dqdv G B θ v 1 0 = 4 := by rw [dqdv_apply]; simp [G, B, θ, v]
  have hdq11 : dqdv G B θ v 1 1 = 99 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  let invA11 : Matrix ↥({0, 1} : Finset (Fin 3)) ↥({0, 1} : Finset (Fin 3)) ℝ :=
    Matrix.of fun i j ↦
      if i.1 = j.1 then -(1 / 15 : ℝ) else (4 / 15 : ℝ)
  have hA11_mul : dpdthSub G B θ v {0, 1} * invA11 = 1 := by
    refine matrix_pair_ext ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dpdthSub_apply, hdpth00, dpdthSub_apply, hdpth01]
      simp [invA11]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dpdthSub_apply, hdpth00, dpdthSub_apply, hdpth01]
      simp [invA11]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dpdthSub_apply, hdpth10, dpdthSub_apply, hdpth11]
      simp [invA11]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dpdthSub_apply, hdpth10, dpdthSub_apply, hdpth11]
      simp [invA11]; norm_num
  obtain ⟨hA11_unit, hA11_inv⟩ := isUnit_and_inv_eq_of_mul_eq_one hA11_mul
  let invA22 : Matrix ↥({0, 1} : Finset (Fin 3)) ↥({0, 1} : Finset (Fin 3)) ℝ :=
    Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then (99 / 380 : ℝ)
      else if i.1 = 1 ∧ j.1 = 1 then (4 / 380 : ℝ)
      else -(4 / 380 : ℝ)
  have hA22_mul : dqdvSub G B θ v {0, 1} * invA22 = 1 := by
    refine matrix_pair_ext ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq00, dqdvSub_apply, hdq01]
      simp [invA22]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq00, dqdvSub_apply, hdq01]
      simp [invA22]
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq10, dqdvSub_apply, hdq11]
      simp [invA22]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3, dqdvSub_apply, hdq10, dqdvSub_apply, hdq11]
      simp [invA22]; norm_num
  obtain ⟨hA22_unit, hA22_inv⟩ := isUnit_and_inv_eq_of_mul_eq_one hA22_mul
  have hnorm1 : ‖(dpdthSub G B θ v {0, 1})⁻¹ * dpdvSub G B θ v {0, 1}‖ < 1 := by
    have hle : ‖(dpdthSub G B θ v {0, 1})⁻¹ * dpdvSub G B θ v {0, 1}‖ ≤ (3 / 4 : ℝ) := by
      refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
      rw [hA11_inv, sum_sq_pair_fin3]
      simp only [Matrix.mul_apply, sum_univ_pair_fin3, dpdvSub_apply, invA11]
      simp [hdp00, hdp01, hdp10, hdp11]; norm_num
    linarith
  have hnorm2 : ‖(dqdvSub G B θ v {0, 1})⁻¹ * dqdthSub G B θ v {0, 1}‖ < 1 := by
    have hle : ‖(dqdvSub G B θ v {0, 1})⁻¹ * dqdthSub G B θ v {0, 1}‖ ≤ (3 / 4 : ℝ) := by
      refine l2_opNorm_le_of_sum_sq_le _ (by norm_num) ?_
      rw [hA22_inv, sum_sq_pair_fin3]
      simp only [Matrix.mul_apply, sum_univ_pair_fin3, dqdthSub_apply, invA22]
      simp [hdqth00, hdqth01, hdqth10, hdqth11]; norm_num
    linarith
  have hsub_inv : (dpdthSub G B θ v {0})⁻¹ = 1 := by
    have hmul :
        dpdthSub G B θ v {0} *
          (1 : Matrix ↥({0} : Finset (Fin 3)) ↥({0} : Finset (Fin 3)) ℝ) = 1 := by
      refine matrix_singleton_ext ?_
      rw [Matrix.mul_one, dpdthSub_apply, hdpth00, Matrix.one_apply_eq]
    exact (isUnit_and_inv_eq_of_mul_eq_one hmul).2
  have hsub_norm : 1 ≤ ‖(dpdthSub G B θ v {0})⁻¹ * dpdvSub G B θ v {0}‖ := by
    have hentry :
        ((dpdthSub G B θ v {0})⁻¹ * dpdvSub G B θ v {0}) ⟨0, by simp⟩ ⟨0, by simp⟩ = 2 := by
      rw [hsub_inv, Matrix.one_mul, dpdvSub_apply, hdp00]
    have hle := norm_entry_le_l2_opNorm ((dpdthSub G B θ v {0})⁻¹ * dpdvSub G B θ v {0})
      ⟨0, by simp⟩ ⟨0, by simp⟩
    rw [hentry] at hle
    linarith [show (1 : ℝ) ≤ |2| by norm_num]
  have hsing : ¬ IsUnit (powerFlowJacobian G B θ v {0}) := by
    let w : ↥({0} : Finset (Fin 3)) ⊕ ↥({0} : Finset (Fin 3)) → ℝ :=
      Sum.elim (fun _ ↦ 2) (fun _ ↦ -1)
    refine not_isUnit_of_mulVec_eq_zero (w := w) ?_ ?_
    · ext p
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, univ_eq_singleton_fin3,
        Finset.sum_singleton, Finset.sum_singleton]
      rcases p with ⟨i, hi⟩ | ⟨i, hi⟩
      · simp only [Finset.mem_singleton] at hi; subst hi
        simp only [powerFlowJacobian_apply₁₁, powerFlowJacobian_apply₁₂, w,
          Sum.elim_inl, Sum.elim_inr]
        change dpdth G B θ v 0 0 * 2 + dpdv G B θ v 0 0 * -1 = 0
        rw [hdpth00, hdp00]; norm_num
      · simp only [Finset.mem_singleton] at hi; subst hi
        simp only [powerFlowJacobian_apply₂₁, powerFlowJacobian_apply₂₂, w,
          Sum.elim_inl, Sum.elim_inr]
        change dqdth G B θ v 0 0 * 2 + dqdv G B θ v 0 0 * -1 = 0
        rw [hdqth00, hdq00]; norm_num
    · intro h0; have hval := congrFun h0 (Sum.inl ⟨0, by simp⟩); simp [w] at hval
  exact ⟨G, B, θ, v, {0, 1}, {0}, hG, hB, by decide, by decide, pair_fin3_ne_univ, hv,
    hA11_unit, hA22_unit, hnorm1, hnorm2, hsub_norm, hsing⟩

/-! ### Joint standing-hypothesis non-vacuity witness -/

/-- Joint non-vacuity witness for the standing AC power-network hypotheses: there exist symmetric
conductance and susceptance matrices `G, B` (with nonzero off-diagonals), a proper nonempty PQ
bus subset `Bset`, and positive voltage magnitudes `v` whose `powerFlowJacobian` is invertible. -/
theorem standing_hypotheses_nonvacuity :
    ∃ (G B : Matrix (Fin 3) (Fin 3) ℝ) (θ v : Fin 3 → ℝ) (Bset : Finset (Fin 3)),
      G.IsSymm ∧ B.IsSymm ∧ Bset.Nonempty ∧ Bset ≠ Finset.univ ∧ (∀ i, 0 < v i) ∧
        IsUnit (powerFlowJacobian G B θ v Bset) := by
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-4, 1, -6], ![1, -4, -6], ![-6, -6, 0]]
  let θ : Fin 3 → ℝ := ![0, 0, 0]
  let v : Fin 3 → ℝ := ![1, 1, 1]
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hdpth00 : dpdth G B θ v 0 0 = -5 := by
    rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdpth01 : dpdth G B θ v 0 1 = -1 := by rw [dpdth_apply]; simp [G, B, θ, v]
  have hdpth10 : dpdth G B θ v 1 0 = -1 := by rw [dpdth_apply]; simp [G, B, θ, v]
  have hdpth11 : dpdth G B θ v 1 1 = -5 := by
    rw [dpdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdp00 : dpdv G B θ v 0 0 = 3 / 2 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdp01 : dpdv G B θ v 0 1 = 1 / 4 := by rw [dpdv_apply]; simp [G, B, θ, v]
  have hdp10 : dpdv G B θ v 1 0 = 1 / 4 := by rw [dpdv_apply]; simp [G, B, θ, v]
  have hdp11 : dpdv G B θ v 1 1 = 3 / 2 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdqth00 : dqdth G B θ v 0 0 = 1 / 2 := by
    rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdqth01 : dqdth G B θ v 0 1 = -(1 / 4) := by rw [dqdth_apply]; simp [G, B, θ, v]
  have hdqth10 : dqdth G B θ v 1 0 = -(1 / 4) := by rw [dqdth_apply]; simp [G, B, θ, v]
  have hdqth11 : dqdth G B θ v 1 1 = 1 / 2 := by
    rw [dqdth_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdq00 : dqdv G B θ v 0 0 = 13 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdq01 : dqdv G B θ v 0 1 = -1 := by rw [dqdv_apply]; simp [G, B, θ, v]
  have hdq10 : dqdv G B θ v 1 0 = -1 := by rw [dqdv_apply]; simp [G, B, θ, v]
  have hdq11 : dqdv G B θ v 1 1 = 13 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdom : (powerFlowJacobian G B θ v {0, 1}).IsStrictlyRowDiagDominant := by
    intro p
    rw [Matrix.offDiagRowSum_def, sum_erase_eq_sub_univ, Fintype.sum_sum_type,
      sum_univ_pair_fin3, sum_univ_pair_fin3]
    rcases p with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp_all) with rfl | rfl
    · simp only [powerFlowJacobian_apply₁₁, powerFlowJacobian_apply₁₂]
      rw [hdpth00, hdpth01, hdp00, hdp01]; norm_num
    · simp only [powerFlowJacobian_apply₁₁, powerFlowJacobian_apply₁₂]
      rw [hdpth10, hdpth11, hdp10, hdp11]; norm_num
    · simp only [powerFlowJacobian_apply₂₁, powerFlowJacobian_apply₂₂]
      rw [hdqth00, hdqth01, hdq00, hdq01]; norm_num
    · simp only [powerFlowJacobian_apply₂₁, powerFlowJacobian_apply₂₂]
      rw [hdqth10, hdqth11, hdq10, hdq11]; norm_num
  exact ⟨G, B, θ, v, {0, 1}, hG, hB, ⟨0, by simp⟩, pair_fin3_ne_univ, hv, hdom.isUnit⟩

end Papers.arxiv_2305_09661
