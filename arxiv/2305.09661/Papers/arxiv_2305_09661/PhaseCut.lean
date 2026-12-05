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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Conic.RankOneHermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.PseudoinverseProjectors

/-!
# Classical Phase Retrieval and the PhaseCut Semidefinite Lifting

This module formalizes the classical least-squares phase retrieval formulation and the PhaseCut
semidefinite lifting framework reviewed in `arXiv:2305.09661v1`, verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2305_09661.phaseRetrievalLeastSquares`,
  `Papers.arxiv_2305_09661.phaseRetrievalLeastSquares_def`,
  `Papers.arxiv_2305_09661.phaseRetrievalLeastSquares_apply`,
  `Papers.arxiv_2305_09661.phaseRetrievalLeastSquares_eq_normalInv`.
- `Papers.arxiv_2305_09661.liftedConstraint_equiv_unitCircle`,
  `Papers.arxiv_2305_09661.norm_eq_one_iff_re_sq_add_im_sq`,
  `Papers.arxiv_2305_09661.phaseRetrieval_lifted_image_eq`.
- `Papers.arxiv_2305_09661.sum_norm_sq_mulVec_sub_eq`,
  `Papers.arxiv_2305_09661.sum_norm_sq_le_of_phaseRetrievalLeastSquares`,
  `Papers.arxiv_2305_09661.eq_phaseRetrievalLeastSquares_of_eq_min`.
- `Papers.arxiv_2305_09661.phaseCutMatrix`,
  `Papers.arxiv_2305_09661.phaseCutMatrix_def`,
  `Papers.arxiv_2305_09661.phaseCutMatrix_apply`,
  `Papers.arxiv_2305_09661.phaseCutMatrix_isHermitian`,
  `Papers.arxiv_2305_09661.phaseCutMatrix_posSemidef`,
  `Papers.arxiv_2305_09661.phaseCut_quadratic_eq`.
- `Papers.arxiv_2305_09661.phaseCutLift`,
  `Papers.arxiv_2305_09661.phaseCutLift_def`,
  `Papers.arxiv_2305_09661.phaseCutLift_apply`,
  `Papers.arxiv_2305_09661.phaseCutLift_isHermitian`,
  `Papers.arxiv_2305_09661.phaseCutLift_posSemidef`,
  `Papers.arxiv_2305_09661.phaseCutLift_rank_eq_one`,
  `Papers.arxiv_2305_09661.phaseCutLift_diag_eq_one`,
  `Papers.arxiv_2305_09661.phaseCutLift_feasible_iff`,
  `Papers.arxiv_2305_09661.trace_phaseCutLift_mul_phaseCutMatrix`,
  `Papers.arxiv_2305_09661.hermTraceInner_phaseCutMatrix_phaseCutLift`,
  `Papers.arxiv_2305_09661.phaseCut_rankOne_feasible_objective_eq`,
  `Papers.arxiv_2305_09661.sInf_phaseCut_sdr_le_sInf_phaseRetrieval`.
- `Papers.arxiv_2305_09661.phaseCut_nonvacuity_fin_two`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2305.09661v1`), Section 2.2:
  - Subsection `\label{sec:phase_retrieval}` (`\eqref{eq:basic_ph_retr_prob}`,
    `\eqref{eq:basic-ph-retr-prob-fixed-phase}`, `\eqref{eq:generalized-high-level-phir}`):
    `phaseRetrievalLeastSquares`, `phaseRetrievalLeastSquares_eq_normalInv`,
    `liftedConstraint_equiv_unitCircle`, `norm_eq_one_iff_re_sq_add_im_sq`,
    `phaseRetrieval_lifted_image_eq`, `sum_norm_sq_mulVec_sub_eq`,
    `sum_norm_sq_le_of_phaseRetrievalLeastSquares`, `eq_phaseRetrievalLeastSquares_of_eq_min`,
    `phaseCutMatrix`, `phaseCutMatrix_posSemidef`, `phaseCut_quadratic_eq`.
  - Subsection `\label{sec:phasecut-review}` (`\eqref{eq:semidefinite_relaxed_phase_retrieval}`):
    `phaseCutLift`, `phaseCutLift_posSemidef`, `phaseCutLift_rank_eq_one`,
    `phaseCutLift_diag_eq_one`, `phaseCutLift_feasible_iff`,
    `trace_phaseCutLift_mul_phaseCutMatrix`, `hermTraceInner_phaseCutMatrix_phaseCutLift`,
    `phaseCut_rankOne_feasible_objective_eq`, `sInf_phaseCut_sdr_le_sInf_phaseRetrieval`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_09661

open scoped ComplexOrder Matrix

/-! ### Least-squares signal recovery and unit-circle lifting -/

/-- Least-squares estimate `A.pinv *ᵥ (diag(b) *ᵥ u)` of the complex signal given magnitude
measurements `b` and unit-modulus phase estimate `u`. -/
noncomputable def phaseRetrievalLeastSquares {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ) : n → ℂ :=
  A.pinv *ᵥ (Matrix.diagonal (fun i ↦ (b i : ℂ)) *ᵥ u)

/-- Definitional expansion of `phaseRetrievalLeastSquares`. -/
theorem phaseRetrievalLeastSquares_def {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ) :
    phaseRetrievalLeastSquares A b u =
      A.pinv *ᵥ (Matrix.diagonal (fun i ↦ (b i : ℂ)) *ᵥ u) := by
  rfl

/-- Coordinatewise evaluation of `phaseRetrievalLeastSquares`. -/
@[simp] theorem phaseRetrievalLeastSquares_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ) (j : n) :
    phaseRetrievalLeastSquares A b u j =
      (A.pinv *ᵥ (Matrix.diagonal (fun i ↦ (b i : ℂ)) *ᵥ u)) j := by
  rfl

/-- When `A.mulVec` is injective (full column rank), `phaseRetrievalLeastSquares` coincides with
the normal-equations formula `(Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ (diag(b) *ᵥ u))`. -/
theorem phaseRetrievalLeastSquares_eq_normalInv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ)
    (hA : Function.Injective A.mulVec) :
    phaseRetrievalLeastSquares A b u =
      (Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ (Matrix.diagonal (fun i ↦ (b i : ℂ)) *ᵥ u)) := by
  rw [phaseRetrievalLeastSquares_def, Matrix.pinv_eq_of_mulVec_injective hA,
    ← Matrix.mulVec_mulVec]

/-- For nonnegative measurements `b`, a complex vector `y` satisfies `‖y i‖ = b i` for all `i`
if and only if `y = diag(b) *ᵥ u` for some unit-modulus phase vector `u`. -/
theorem liftedConstraint_equiv_unitCircle {m : Type*} [Fintype m] [DecidableEq m]
    {b : m → ℝ} (hb : ∀ i, 0 ≤ b i) (y : m → ℂ) :
    (∀ i, ‖y i‖ = b i) ↔
      ∃ u : m → ℂ, (∀ i, ‖u i‖ = 1) ∧ y = Matrix.diagonal (fun i ↦ (b i : ℂ)) *ᵥ u := by
  refine ⟨fun hy ↦ ?_, fun ⟨u, hu, hy⟩ i ↦ ?_⟩
  · refine ⟨fun i ↦ if b i = 0 then 1 else y i / (b i : ℂ), fun i ↦ ?_, funext fun i ↦ ?_⟩
    · dsimp only
      split_ifs with hbi
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hb i), hy i, div_self hbi]
    · rw [Matrix.mulVec_diagonal]
      split_ifs with hbi
      · have hy0 : ‖y i‖ = 0 := by rw [hy i, hbi]
        rw [hbi, Complex.ofReal_zero, zero_mul, norm_eq_zero.mp hy0]
      · have hbc : (b i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbi
        rw [mul_div_cancel₀ _ hbc]
  · rw [hy, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb i),
      hu i, mul_one]

/-- Unit-modulus characterization `‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1` in `ℂ`. -/
theorem norm_eq_one_iff_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  refine ⟨fun h ↦ by rw [← hsq, h, one_pow], fun h ↦ ?_⟩
  rw [← hsq] at h
  nlinarith [norm_nonneg z]

/-- Under `∀ i, 0 ≤ b i`, the lifted phase-retrieval feasible objective set over `(x, y)` with
`‖y i‖ = b i` equals the unit-modulus feasible objective set over `(x, u)` with `‖u i‖ = 1`. -/
theorem phaseRetrieval_lifted_image_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℂ) {b : m → ℝ} (hb : ∀ i, 0 ≤ b i) :
    {r : ℝ | ∃ (x : n → ℂ) (y : m → ℂ), (∀ i, ‖y i‖ = b i) ∧
        r = ∑ i, ‖(A *ᵥ x - y) i‖ ^ 2} =
      {r : ℝ | ∃ (x : n → ℂ) (u : m → ℂ), (∀ i, ‖u i‖ = 1) ∧
        r = ∑ i, ‖(A *ᵥ x - Matrix.diagonal (fun i ↦ (b i : ℂ)) *ᵥ u) i‖ ^ 2} := by
  ext r
  constructor
  · rintro ⟨x, y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (liftedConstraint_equiv_unitCircle hb y).mp hy
    exact ⟨x, u, hu, rfl⟩
  · rintro ⟨x, u, hu, rfl⟩
    refine ⟨x, Matrix.diagonal (fun i ↦ (b i : ℂ)) *ᵥ u, ?_, rfl⟩
    exact (liftedConstraint_equiv_unitCircle hb _).mpr ⟨u, hu, rfl⟩

private lemma norm_sq_add_complex_eq (a c : ℂ) :
    ‖a + c‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 + 2 * (star a * c).re := by
  have hmul : ‖a + c‖ ^ 2 = ((a + c) * star (a + c)).re := by
    rw [← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  have ha : ‖a‖ ^ 2 = (a * star a).re := by
    rw [← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hc : ‖c‖ ^ 2 = (c * star c).re := by
    rw [← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hre : (a * star c).re = (star a * c).re := by
    have hconj : star (star a * c) = a * star c := by simp [mul_comm]
    rw [← hconj, RCLike.star_def, Complex.conj_re]
  rw [hmul, ha, hc, star_add]
  have hexp : ((a + c) * (star a + star c)).re =
      (a * star a).re + (c * star c).re + (a * star c).re + (star a * c).re := by
    have heq : (a + c) * (star a + star c) =
        a * star a + c * star c + a * star c + star a * c := by ring
    rw [heq]
    simp only [Complex.add_re]
  rw [hexp, hre]
  ring

private lemma star_dotProduct_mulVec_phaseRetrievalResidual {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ) (z : n → ℂ) :
    star (A *ᵥ z) ⬝ᵥ
        (A *ᵥ phaseRetrievalLeastSquares A b u -
          Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u) = 0 := by
  let y : m → ℂ := Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u
  have hres : A *ᵥ phaseRetrievalLeastSquares A b u - y = -((1 - A * A.pinv) *ᵥ y) := by
    rw [phaseRetrievalLeastSquares_def, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, neg_sub]
  rw [hres, dotProduct_neg, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.conjTranspose_mul_one_sub_mul_pinv, Matrix.zero_mulVec,
    dotProduct_zero, neg_zero]

/-- Orthogonal decomposition (Pythagorean identity) around `phaseRetrievalLeastSquares`:
for any `x : n → ℂ`, the squared `ℓ₂` residual splits into the squared norm of `A *ᵥ (x - xHat)`
plus the optimal residual at `xHat = phaseRetrievalLeastSquares A b u`. -/
theorem sum_norm_sq_mulVec_sub_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ) (x : n → ℂ) :
    ∑ i, ‖(A *ᵥ x - Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u) i‖ ^ 2 =
      ∑ i, ‖(A *ᵥ (x - phaseRetrievalLeastSquares A b u)) i‖ ^ 2 +
        ∑ i, ‖(A *ᵥ phaseRetrievalLeastSquares A b u -
          Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u) i‖ ^ 2 := by
  let xHat := phaseRetrievalLeastSquares A b u
  let y := Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u
  let p := A *ᵥ (x - xHat)
  let q := A *ᵥ xHat - y
  have hsplit : A *ᵥ x - y = p + q := by
    change A *ᵥ x - y = A *ᵥ (x - xHat) + (A *ᵥ xHat - y)
    rw [Matrix.mulVec_sub]
    ext i
    simp [Pi.add_apply, Pi.sub_apply]
  have hsum : ∑ i, ‖(A *ᵥ x - y) i‖ ^ 2 =
      ∑ i, ‖p i‖ ^ 2 + ∑ i, ‖q i‖ ^ 2 + 2 * (star p ⬝ᵥ q).re := by
    have hcongr : ∀ i, ‖(A *ᵥ x - y) i‖ ^ 2 =
        ‖p i‖ ^ 2 + ‖q i‖ ^ 2 + 2 * (star (p i) * q i).re := by
      intro i
      have hi : (A *ᵥ x - y) i = p i + q i := congrFun hsplit i
      rw [hi, norm_sq_add_complex_eq]
    simp_rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
    rfl
  have horth : star p ⬝ᵥ q = 0 :=
    star_dotProduct_mulVec_phaseRetrievalResidual A b u (x - xHat)
  rw [hsum, horth, Complex.zero_re, mul_zero, add_zero]

/-- Global optimality of `phaseRetrievalLeastSquares`: `xHat = phaseRetrievalLeastSquares A b u`
minimizes `x ↦ ∑ i, ‖(A *ᵥ x - diag(b) *ᵥ u) i‖ ^ 2` over all `x : n → ℂ`. -/
theorem sum_norm_sq_le_of_phaseRetrievalLeastSquares {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ) (x : n → ℂ) :
    ∑ i, ‖(A *ᵥ phaseRetrievalLeastSquares A b u -
        Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u) i‖ ^ 2 ≤
      ∑ i, ‖(A *ᵥ x - Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u) i‖ ^ 2 := by
  rw [sum_norm_sq_mulVec_sub_eq A b u x]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦
    sq_nonneg ‖(A *ᵥ (x - phaseRetrievalLeastSquares A b u)) i‖)

/-- Uniqueness of the least-squares minimizer under full column rank
(`Function.Injective A.mulVec`). -/
theorem eq_phaseRetrievalLeastSquares_of_eq_min {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ)
    (hA : Function.Injective A.mulVec) (x : n → ℂ)
    (hx : ∑ i, ‖(A *ᵥ x - Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u) i‖ ^ 2 =
      ∑ i, ‖(A *ᵥ phaseRetrievalLeastSquares A b u -
        Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u) i‖ ^ 2) :
    x = phaseRetrievalLeastSquares A b u := by
  rw [sum_norm_sq_mulVec_sub_eq] at hx
  have hzero : ∑ i, ‖(A *ᵥ (x - phaseRetrievalLeastSquares A b u)) i‖ ^ 2 = 0 := by
    linarith
  have hterm : ∀ i, ‖(A *ᵥ (x - phaseRetrievalLeastSquares A b u)) i‖ ^ 2 = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hzero i
      (Finset.mem_univ i)
  have hmul : A *ᵥ x = A *ᵥ phaseRetrievalLeastSquares A b u := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub]
    ext i
    have hi : ‖(A *ᵥ (x - phaseRetrievalLeastSquares A b u)) i‖ = 0 :=
      sq_eq_zero_iff.mp (hterm i)
    exact norm_eq_zero.mp hi
  exact hA hmul

/-! ### PhaseCut Hermitian PSD matrix and quadratic objective -/

/-- PhaseCut objective matrix `M = diag(b) * (1 - A * A.pinv) * diag(b)`. -/
noncomputable def phaseCutMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℂ) (b : m → ℝ) : Matrix m m ℂ :=
  Matrix.diagonal (fun i ↦ (b i : ℂ)) * (1 - A * A.pinv) *
    Matrix.diagonal (fun i ↦ (b i : ℂ))

/-- Definitional expansion of `phaseCutMatrix`. -/
theorem phaseCutMatrix_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℂ) (b : m → ℝ) :
    phaseCutMatrix A b =
      Matrix.diagonal (fun i ↦ (b i : ℂ)) * (1 - A * A.pinv) *
        Matrix.diagonal (fun i ↦ (b i : ℂ)) := by
  rfl

/-- Entrywise evaluation of `phaseCutMatrix`. -/
@[simp] theorem phaseCutMatrix_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℂ) (b : m → ℝ) (i j : m) :
    phaseCutMatrix A b i j = (b i : ℂ) * (1 - A * A.pinv : Matrix m m ℂ) i j * (b j : ℂ) := by
  rw [phaseCutMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma isHermitian_diagonal_ofReal {m : Type*} [DecidableEq m] (b : m → ℝ) :
    (Matrix.diagonal (fun i ↦ (b i : ℂ))).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]

/-- `phaseCutMatrix A b` is Hermitian. -/
theorem phaseCutMatrix_isHermitian {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℂ) (b : m → ℝ) :
    (phaseCutMatrix A b).IsHermitian := by
  let P : Matrix m m ℂ := 1 - A * A.pinv
  let D : Matrix m m ℂ := Matrix.diagonal (fun i ↦ (b i : ℂ))
  have hD : Dᴴ = D := (isHermitian_diagonal_ofReal b).eq
  have hP : Pᴴ = P := (Matrix.isHermitian_one_sub_mul_pinv A).eq
  rw [phaseCutMatrix_def]
  change (D * P * D)ᴴ = D * P * D
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD, hP, Matrix.mul_assoc]

/-- `phaseCutMatrix A b` is positive semidefinite (`M ⪰ 0`). -/
theorem phaseCutMatrix_posSemidef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℂ) (b : m → ℝ) :
    (phaseCutMatrix A b).PosSemidef := by
  let P : Matrix m m ℂ := 1 - A * A.pinv
  let D : Matrix m m ℂ := Matrix.diagonal (fun i ↦ (b i : ℂ))
  have hP_herm : P.IsHermitian := Matrix.isHermitian_one_sub_mul_pinv A
  have hP_idem : IsIdempotentElem P := Matrix.isIdempotentElem_one_sub_mul_pinv A
  have hP_psd : P.PosSemidef := by
    have h1 := (Matrix.PosSemidef.one (n := m) (R := ℂ)).conjTranspose_mul_mul_same P
    rwa [Matrix.mul_one, hP_herm.eq, hP_idem.eq] at h1
  have hD_herm : D.IsHermitian := isHermitian_diagonal_ofReal b
  have hM : phaseCutMatrix A b = Dᴴ * P * D := by
    rw [phaseCutMatrix_def, hD_herm.eq]
  rw [hM]
  exact hP_psd.conjTranspose_mul_mul_same D

/-- Quadratic form identity for the PhaseCut objective:
`star u ⬝ᵥ (phaseCutMatrix A b *ᵥ u)` equals the optimal least-squares residual sum
`∑ i, ‖(A *ᵥ phaseRetrievalLeastSquares A b u - diag(b) *ᵥ u) i‖ ^ 2`. -/
theorem phaseCut_quadratic_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ) :
    star u ⬝ᵥ (phaseCutMatrix A b *ᵥ u) =
      ((∑ i, ‖(A *ᵥ phaseRetrievalLeastSquares A b u -
        Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) := by
  let P : Matrix m m ℂ := 1 - A * A.pinv
  let D : Matrix m m ℂ := Matrix.diagonal (fun k ↦ (b k : ℂ))
  let y : m → ℂ := D *ᵥ u
  have hP_herm : P.IsHermitian := Matrix.isHermitian_one_sub_mul_pinv A
  have hP_idem : IsIdempotentElem P := Matrix.isIdempotentElem_one_sub_mul_pinv A
  have hD_herm : D.IsHermitian := isHermitian_diagonal_ofReal b
  have hres : A *ᵥ phaseRetrievalLeastSquares A b u - y = -(P *ᵥ y) := by
    rw [phaseRetrievalLeastSquares_def, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, neg_sub]
  have hsum : ((∑ i, ‖(A *ᵥ phaseRetrievalLeastSquares A b u - y) i‖ ^ 2 : ℝ) : ℂ) =
      star (P *ᵥ y) ⬝ᵥ (P *ᵥ y) := by
    rw [hres, Complex.ofReal_sum]
    simp only [Pi.neg_apply, norm_neg, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← RCLike.star_def, mul_comm]
  rw [hsum]
  calc star u ⬝ᵥ (phaseCutMatrix A b *ᵥ u)
      = star u ⬝ᵥ ((D * P * D) *ᵥ u) := by rw [phaseCutMatrix_def]
    _ = star u ⬝ᵥ (D *ᵥ (P *ᵥ (D *ᵥ u))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (star u ᵥ* D) ⬝ᵥ (P *ᵥ y) := by rw [Matrix.dotProduct_mulVec]
    _ = star (D *ᵥ u) ⬝ᵥ (P *ᵥ y) := by
          have hDu : star (D *ᵥ u) = star u ᵥ* D := by rw [Matrix.star_mulVec, hD_herm.eq]
          rw [hDu]
    _ = star y ⬝ᵥ ((P * P) *ᵥ y) := by rw [hP_idem.eq]
    _ = star y ⬝ᵥ (P *ᵥ (P *ᵥ y)) := by rw [← Matrix.mulVec_mulVec]
    _ = (star y ᵥ* P) ⬝ᵥ (P *ᵥ y) := by rw [Matrix.dotProduct_mulVec]
    _ = star (P *ᵥ y) ⬝ᵥ (P *ᵥ y) := by
          have hPy : star (P *ᵥ y) = star y ᵥ* P := by rw [Matrix.star_mulVec, hP_herm.eq]
          rw [hPy]

/-! ### PhaseCut rank-one lifting and semidefinite relaxation -/

/-- Rank-one Hermitian lifting `X = u * uᴴ` (`Matrix.vecMulVec u (star u)`) used in PhaseCut. -/
def phaseCutLift {m : Type*} (u : m → ℂ) : Matrix m m ℂ :=
  Matrix.vecMulVec u (star u)

/-- Definitional expansion of `phaseCutLift`. -/
theorem phaseCutLift_def {m : Type*} (u : m → ℂ) :
    phaseCutLift u = Matrix.vecMulVec u (star u) := by
  rfl

/-- Entrywise evaluation of `phaseCutLift`. -/
@[simp] theorem phaseCutLift_apply {m : Type*} (u : m → ℂ) (i j : m) :
    phaseCutLift u i j = u i * star (u j) := by
  rfl

/-- `phaseCutLift u` is Hermitian. -/
theorem phaseCutLift_isHermitian {m : Type*} (u : m → ℂ) :
    (phaseCutLift u).IsHermitian := by
  rw [phaseCutLift_def]
  exact PaperLib.Matrix.isHermitian_vecMulVec_self u

/-- `phaseCutLift u` is positive semidefinite. -/
theorem phaseCutLift_posSemidef {m : Type*} [Finite m] (u : m → ℂ) :
    (phaseCutLift u).PosSemidef := by
  rw [phaseCutLift_def]
  exact Matrix.posSemidef_vecMulVec_self_star u

/-- Every diagonal entry of `phaseCutLift u` equals `1` when `u` is unit-modulus. -/
theorem phaseCutLift_diag_eq_one {m : Type*} {u : m → ℂ} (hu : ∀ i, ‖u i‖ = 1) (i : m) :
    phaseCutLift u i i = 1 := by
  rw [phaseCutLift_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hu i, one_pow, Complex.ofReal_one]

/-- For nonempty finite `m` and unit-modulus `u`, `phaseCutLift u` has rank `1`. -/
theorem phaseCutLift_rank_eq_one {m : Type*} [Fintype m] [Nonempty m] {u : m → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) :
    (phaseCutLift u).rank = 1 := by
  rw [phaseCutLift_def]
  exact (PaperLib.Matrix.posSemidef_rank_one_diag_one_iff_unit_modulus.mpr ⟨u, hu, rfl⟩).2.1

/-- Rank-one PhaseCut SDP feasibility equivalence: for nonempty finite `m`, `X : Matrix m m ℂ`
is positive semidefinite of rank `1` with all diagonal entries `1` if and only if
`X = phaseCutLift u` for some unit-modulus vector `u : m → ℂ`. -/
theorem phaseCutLift_feasible_iff {m : Type*} [Fintype m] [Nonempty m] (X : Matrix m m ℂ) :
    X.PosSemidef ∧ X.rank = 1 ∧ (∀ i, X i i = 1) ↔
      ∃ u : m → ℂ, (∀ i, ‖u i‖ = 1) ∧ X = phaseCutLift u := by
  simp_rw [phaseCutLift_def]
  exact PaperLib.Matrix.posSemidef_rank_one_diag_one_iff_unit_modulus

/-- Complex trace lifting identity `(phaseCutLift u * phaseCutMatrix A b).trace =
star u ⬝ᵥ (phaseCutMatrix A b *ᵥ u)`. -/
theorem trace_phaseCutLift_mul_phaseCutMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ) :
    (phaseCutLift u * phaseCutMatrix A b).trace =
      star u ⬝ᵥ (phaseCutMatrix A b *ᵥ u) := by
  rw [phaseCutLift_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Real Frobenius trace lifting identity `hermTraceInner (phaseCutMatrix A b) (phaseCutLift u) =
(star u ⬝ᵥ (phaseCutMatrix A b *ᵥ u)).re`. -/
theorem hermTraceInner_phaseCutMatrix_phaseCutLift {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) (u : m → ℂ) :
    Matrix.hermTraceInner (phaseCutMatrix A b) (phaseCutLift u) =
      (star u ⬝ᵥ (phaseCutMatrix A b *ᵥ u)).re := by
  rw [phaseCutLift_def]
  exact PaperLib.Matrix.hermTraceInner_vecMulVec_self_right (phaseCutMatrix A b) u

/-- Full PhaseCut rank-one lifting correspondence: every rank-one unit-diagonal PSD matrix
`X` factors as `phaseCutLift u` with unit-modulus `u` and achieves objective equal to the
optimal least-squares residual sum at `u`. -/
theorem phaseCut_rankOne_feasible_objective_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [Nonempty m] (A : Matrix m n ℂ) (b : m → ℝ)
    (X : Matrix m m ℂ) (hX : X.PosSemidef ∧ X.rank = 1 ∧ ∀ i, X i i = 1) :
    ∃ u : m → ℂ, (∀ i, ‖u i‖ = 1) ∧ X = phaseCutLift u ∧
      Matrix.hermTraceInner (phaseCutMatrix A b) X =
        ∑ i, ‖(A *ᵥ phaseRetrievalLeastSquares A b u -
          Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u) i‖ ^ 2 := by
  obtain ⟨u, hu, rfl⟩ := (phaseCutLift_feasible_iff X).mp hX
  refine ⟨u, hu, rfl, ?_⟩
  rw [hermTraceInner_phaseCutMatrix_phaseCutLift, phaseCut_quadratic_eq, Complex.ofReal_re]

/-- Semidefinite relaxation lower bound: dropping the `rank(X) = 1` constraint yields a lower
bound on the infimum of the unit-modulus least-squares phase-retrieval objective. -/
theorem sInf_phaseCut_sdr_le_sInf_phaseRetrieval {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (b : m → ℝ) :
    sInf {r : ℝ | ∃ X : Matrix m m ℂ,
        X.PosSemidef ∧ (∀ i, X i i = 1) ∧ r = Matrix.hermTraceInner (phaseCutMatrix A b) X} ≤
      sInf {r : ℝ | ∃ u : m → ℂ, (∀ i, ‖u i‖ = 1) ∧
        r = ∑ i, ‖(A *ᵥ phaseRetrievalLeastSquares A b u -
          Matrix.diagonal (fun k ↦ (b k : ℂ)) *ᵥ u) i‖ ^ 2} := by
  refine csInf_le_csInf ?_ ?_ ?_
  · refine ⟨0, ?_⟩
    rintro r ⟨X, hX, _, rfl⟩
    exact (phaseCutMatrix_posSemidef A b).hermTraceInner_nonneg hX
  · refine ⟨_, fun _ ↦ (1 : ℂ), fun _ ↦ norm_one, rfl⟩
  · rintro r ⟨u, hu, rfl⟩
    refine ⟨phaseCutLift u, phaseCutLift_posSemidef u, phaseCutLift_diag_eq_one hu, ?_⟩
    rw [hermTraceInner_phaseCutMatrix_phaseCutLift, phaseCut_quadratic_eq, Complex.ofReal_re]

/-! ### Non-vacuity witness -/

/-- Concrete `Fin 2 × Fin 1` non-vacuity witness establishing joint satisfiability of injectivity
of `A.mulVec`, positive magnitudes `b`, nontrivial unit-modulus phases `u`, PSD `phaseCutMatrix`,
rank-one unit-diagonal PSD `phaseCutLift`, and strictly positive objective value `1 / 2`. -/
theorem phaseCut_nonvacuity_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℂ) (b : Fin 2 → ℝ) (u : Fin 2 → ℂ),
      Function.Injective A.mulVec ∧
      (∀ i, 0 < b i) ∧
      (∀ i, ‖u i‖ = 1) ∧
      (phaseCutMatrix A b).PosSemidef ∧
      (phaseCutLift u).PosSemidef ∧
      (phaseCutLift u).rank = 1 ∧
      (∀ i, phaseCutLift u i i = 1) ∧
      Matrix.hermTraceInner (phaseCutMatrix A b) (phaseCutLift u) = 1 / 2 := by
  let A : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![Complex.I]]
  let b : Fin 2 → ℝ := ![1, 2]
  let u : Fin 2 → ℂ := ![1, Complex.I]
  have hA : Function.Injective A.mulVec := by
    intro x y hxy
    ext j
    fin_cases j
    have h0 := congrFun hxy 0
    simpa [A, Matrix.mulVec, dotProduct] using h0
  have hb : ∀ i, 0 < b i := fun i ↦ by fin_cases i <;> norm_num [b]
  have hu : ∀ i, ‖u i‖ = 1 := fun i ↦ by fin_cases i <;> simp [u]
  have hpinv : A.pinv = Matrix.of ![![(1 / 2 : ℂ), -(Complex.I / 2)]] := by
    have hAA : Aᴴ * A = Matrix.of ![![(2 : ℂ)]] := by
      ext i j
      fin_cases i; fin_cases j
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      ring
    have hinv : (Aᴴ * A)⁻¹ = Matrix.of ![![(1 / 2 : ℂ)]] := by
      rw [hAA]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
    rw [Matrix.pinv_eq_of_mulVec_injective hA, hinv]
    ext i j
    fin_cases i
    fin_cases j <;> simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply]
    ring
  have hM : phaseCutMatrix A b = Matrix.of ![![(1 / 2 : ℂ), Complex.I], ![-Complex.I, 2]] := by
    ext i j
    rw [phaseCutMatrix_apply, hpinv]
    fin_cases i <;> fin_cases j <;> simp [b, A] <;> ring_nf
    rw [Complex.I_sq]
    norm_num
  have htr : Matrix.hermTraceInner (phaseCutMatrix A b) (phaseCutLift u) = 1 / 2 := by
    rw [hermTraceInner_phaseCutMatrix_phaseCutLift, hM]
    have hdot : star u ⬝ᵥ (Matrix.of ![![(1 / 2 : ℂ), Complex.I], ![-Complex.I, 2]] *ᵥ u) =
        (1 / 2 : ℂ) := by
      simp [u, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hdot]
    norm_num
  exact ⟨A, b, u, hA, hb, hu, phaseCutMatrix_posSemidef A b, phaseCutLift_posSemidef u,
    phaseCutLift_rank_eq_one hu, phaseCutLift_diag_eq_one hu, htr⟩

end Papers.arxiv_2305_09661
