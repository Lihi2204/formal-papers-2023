module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Guo, Shanhui Fan, "Winding number
   criterion for the origin to belong to the numerical range of a matrix on a loop of matrices",
   arXiv:2311.00849, https://arxiv.org/abs/2311.00849. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00849.NumericalRangeProps
public import Papers.arxiv_2311_00849.WindingNumber

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Singular Matrix Criterion, Case I (`α(A) = id`), Lemma, and Sharpness Family

This module formalizes three core components of Cheng Guo and Shanhui Fan,
*Winding number criterion for the origin to belong to the numerical range of a matrix on a loop
of matrices* (`arXiv:2311.00849v1`):

1. **Singular Matrix Criterion** (Section 1, Eqs. (7)–(8)): if `det A(φ) = 0` for some
   `φ ∈ [0, 1]`, then `0 ∈ W(A(φ))`.
2. **Case I and the Contrapositive Lemma** (Section 3, Eqs. (15)–(26) and `\label{lemma}`):
   for a continuous loop `A : [0, 1] → GL(n, ℂ)` whose continuous eigenvalue branches satisfy
   `λ_j(1) = λ_j(0)` (`α(A) = id`), if `n ∤ wn(A)` then `0 ∈ conv λ(A(φ)) ⊆ W(A(φ))` for some
   `φ ∈ [0, 1]`; contrapositively, if `α(A) = id` and `0 ∉ conv λ(A(t))` for all `t ∈ [0, 1]`,
   then `n ∣ wn(A)`.
3. **Non-Necessity / Sharpness Family** (Section 1, Eqs. (11)–(14)): for any `k ∈ ℤ` and
   `A₀ ∈ GL(n, ℂ)`, the phase-scaled loop `A_k(t) = exp(2πi k t) A₀` has winding number `n k`
   (divisible by `n`), while `0 ∈ W(A_k(t)) ↔ 0 ∈ W(A₀)` for all `t ∈ [0, 1]`, demonstrated
   explicitly on `Fin 2` by `diag(1, -1)` and `I₂`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2311_00849

/-! ### Section 1: Singular Matrix Criterion -/

section SingularCriterion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If a square complex matrix `M` is singular (`M.det = 0`), then `0 ∈ M.numericalRange`
(Section 1, Eqs. (7)–(8) of `arXiv:2311.00849v1`). -/
theorem zero_mem_numericalRange_of_det_eq_zero {M : Matrix n n ℂ} (hdet : M.det = 0) :
    (0 : ℂ) ∈ M.numericalRange := by
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  let x : EuclideanSpace ℂ n := (‖w‖⁻¹ : ℂ) • w
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ hnorm_ne]
  rw [numericalRange_eq_quadForm]
  refine ⟨x, hx_norm, ?_⟩
  have hx_mul : M *ᵥ x.ofLp = 0 := by
    change M *ᵥ ((‖w‖⁻¹ : ℂ) • v) = 0
    rw [Matrix.mulVec_smul, hMv, smul_zero]
  rw [hx_mul, dotProduct_zero]

/-- If `det A(φ) = 0` at some parameter `φ ∈ [0, 1]`, then `0 ∈ W(A(φ))`
(Section 1, Eqs. (7)–(8)). -/
theorem exists_zero_mem_numericalRange_of_exists_det_eq_zero (A : ℝ → Matrix n n ℂ)
    (h : ∃ φ ∈ Set.Icc (0 : ℝ) 1, (A φ).det = 0) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, (0 : ℂ) ∈ (A φ).numericalRange := by
  obtain ⟨φ, hφ, hdet⟩ := h
  exact ⟨φ, hφ, zero_mem_numericalRange_of_det_eq_zero hdet⟩

end SingularCriterion

/-! ### Section 3: Case I (`α(A) = id`) and Contrapositive Lemma -/

section CaseOne

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- When `(A t).charpoly = ∏ j : n, (X - C (lam j t))`, the determinant factors pointwise as
`(A t).det = ∏ j : n, lam j t`. -/
theorem det_eq_prod_of_charpoly_eq_prod (M : Matrix n n ℂ) (lam : n → ℂ)
    (hchar : M.charpoly = ∏ j : n, (X - C (lam j))) :
    M.det = ∏ j : n, lam j := by
  have heval0 : M.charpoly.eval 0 = (∏ j : n, (X - C (lam j))).eval 0 := by
    rw [hchar]
  have hlhs : M.charpoly.eval 0 = (-1 : ℂ) ^ Fintype.card n * M.det := by
    change (Polynomial.evalRingHom 0) M.charpoly = _
    rw [Matrix.charpoly, Matrix.charmatrix, RingHom.map_det]
    have hmat : (Polynomial.evalRingHom 0).mapMatrix
        ((Matrix.scalar n) X - C.mapMatrix M) = -M := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hmat, Matrix.det_neg]
  have hrhs : (∏ j : n, (X - C (lam j))).eval 0 = (-1 : ℂ) ^ Fintype.card n * ∏ j : n, lam j := by
    rw [Polynomial.eval_prod]
    calc (∏ j : n, (X - C (lam j)).eval 0)
        = ∏ j : n, (-lam j) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp
      _ = (-1) ^ Fintype.card n * ∏ j : n, lam j := by
          rw [Finset.prod_neg, Finset.card_univ]
  rw [hlhs, hrhs] at heval0
  have hsign_ne : ((-1 : ℂ) ^ Fintype.card n) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_left_cancel₀ hsign_ne heval0

/-- Additivity of the matrix loop winding number across closed continuous eigenvalue branches
(`α(A) = id`, Section 3, Eq. (20)): `wn(A) = ∑ j : n, wn(λ_j)`. -/
theorem matrixLoopWinding_eq_sum_of_closed_eigenvalues {A : ℝ → Matrix n n ℂ} {lam : n → ℝ → ℂ}
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t))
    (hlam_cont : ∀ j : n, ContinuousOn (lam j) (Set.Icc (0 : ℝ) 1))
    (hlam_closed : ∀ j : n, lam j 1 = lam j 0)
    (hchar : ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t).charpoly = ∏ j : n, (X - C (lam j t))) :
    matrixLoopWinding A 0 1 = ∑ j : n, loopWinding (lam j) 0 1 := by
  have hdet_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t).det = ∏ j : n, lam j t := fun t ht ↦
    det_eq_prod_of_charpoly_eq_prod (A t) (fun j ↦ lam j t) (hchar t ht)
  have hlam_ne : ∀ j : n, ∀ t ∈ Set.Icc (0 : ℝ) 1, lam j t ≠ 0 := by
    intro j t ht h0
    have hdet_ne : (A t).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (A t)).mp (hunit t ht)).ne_zero
    rw [hdet_eq t ht] at hdet_ne
    exact hdet_ne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  rw [matrixLoopWinding_def, loopWinding_congr zero_le_one hdet_eq]
  exact loopWinding_finset_prod Finset.univ lam zero_le_one
    (fun j _ ↦ (hlam_closed j).symm) (fun j _ ↦ hlam_cont j) (fun j _ ↦ hlam_ne j)

omit [DecidableEq n] in
/-- Pigeonhole principle on winding numbers (Section 3, Eqs. (20)–(21)): if
`n ∤ ∑ j : n, w j`, then there exist `j ≠ k` with `w j ≠ w k`. -/
theorem exists_ne_winding_of_not_dvd_sum {w : n → ℤ}
    (hndvd : ¬ ((Fintype.card n : ℤ) ∣ ∑ j : n, w j)) :
    ∃ j k : n, j ≠ k ∧ w j ≠ w k := by
  by_contra hall
  push Not at hall
  have hnonempty : Nonempty n := by
    by_contra hemp
    have hcard : Fintype.card n = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hemp)
    have hsum0 : ∑ j : n, w j = 0 := Finset.sum_eq_zero fun j _ ↦ False.elim (hemp ⟨j⟩)
    exact hndvd ⟨0, by simp [hsum0]⟩
  obtain ⟨j₀⟩ := hnonempty
  have heq : ∀ j : n, w j = w j₀ := by
    intro j
    by_cases hjj₀ : j = j₀
    · rw [hjj₀]
    · exact hall j j₀ hjj₀
  have hsum : ∑ j : n, w j = (Fintype.card n : ℤ) * w j₀ := by
    simp [heq]
  exact hndvd ⟨w j₀, hsum⟩

/-- **Case I of the Main Theorem** (Section 3, Eqs. (15)–(26) of `arXiv:2311.00849v1`):
if `A : [0, 1] → GL(n, ℂ)` has continuous closed eigenvalue branches `λ_j(1) = λ_j(0)`
(`α(A) = id`) and `n ∤ wn(A)`, then there exists `φ ∈ [0, 1]` such that
`0 ∈ conv λ(A(φ))` (and hence `0 ∈ eigenvalueConvexHull (A φ)` and `0 ∈ W(A(φ))`). -/
theorem exists_zero_mem_tuple_convexHull_of_closed_eigenvalues {A : ℝ → Matrix n n ℂ}
    {lam : n → ℝ → ℂ}
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t))
    (hlam_cont : ∀ j : n, ContinuousOn (lam j) (Set.Icc (0 : ℝ) 1))
    (hlam_closed : ∀ j : n, lam j 1 = lam j 0)
    (hchar : ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t).charpoly = ∏ j : n, (X - C (lam j t)))
    (hndvd : ¬ ((Fintype.card n : ℤ) ∣ matrixLoopWinding A 0 1)) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, (0 : ℂ) ∈ convexHull ℝ (Set.range fun j ↦ lam j φ) := by
  have hsum := matrixLoopWinding_eq_sum_of_closed_eigenvalues hunit hlam_cont hlam_closed hchar
  rw [hsum] at hndvd
  obtain ⟨j, k, _, hjk_wn⟩ := exists_ne_winding_of_not_dvd_sum hndvd
  have hdet_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t).det = ∏ i : n, lam i t := fun t ht ↦
    det_eq_prod_of_charpoly_eq_prod (A t) (fun i ↦ lam i t) (hchar t ht)
  have hlam_ne : ∀ i : n, ∀ t ∈ Set.Icc (0 : ℝ) 1, lam i t ≠ 0 := by
    intro i t ht h0
    have hdet_ne : (A t).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (A t)).mp (hunit t ht)).ne_zero
    rw [hdet_eq t ht] at hdet_ne
    exact hdet_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  obtain ⟨sj, hsj⟩ := exists_isPolarLift zero_le_one (hlam_cont j) (hlam_ne j)
  obtain ⟨sk, hsk⟩ := exists_isPolarLift zero_le_one (hlam_cont k) (hlam_ne k)
  have hwn_j := hsj.sub_eq_loopWinding zero_le_one (hlam_closed j).symm (hlam_cont j) (hlam_ne j)
  have hwn_k := hsk.sub_eq_loopWinding zero_le_one (hlam_closed k).symm (hlam_cont k) (hlam_ne k)
  let ν : ℤ := loopWinding (lam j) 0 1 - loopWinding (lam k) 0 1
  have hν_ne : ν ≠ 0 := sub_ne_zero.mpr hjk_wn
  have hν_eq : (sj 1 - sk 1) - (sj 0 - sk 0) = (ν : ℝ) := by
    dsimp [ν]
    push_cast
    linarith
  obtain ⟨φ, hφ, l, hl⟩ := exists_phase_diff_odd_pi hsj.1 hsk.1 ⟨ν, hν_ne, hν_eq⟩
  have h0_seg : (0 : ℂ) ∈ segment ℝ (lam j φ) (lam k φ) :=
    zero_mem_segment_of_polar_phase_half
      (norm_pos_iff.mpr (hlam_ne j φ hφ))
      (norm_pos_iff.mpr (hlam_ne k φ hφ))
      (hsj.2 φ hφ) (hsk.2 φ hφ) ⟨l, hl⟩
  have hseg_sub :
      segment ℝ (lam j φ) (lam k φ) ⊆ convexHull ℝ (Set.range fun i ↦ lam i φ) :=
    segment_subset_convexHull (Set.mem_range_self j) (Set.mem_range_self k)
  exact ⟨φ, hφ, hseg_sub h0_seg⟩

/-- **Contrapositive Lemma of Section 3 (`\label{lemma}` of `arXiv:2311.00849v1`)**:
let `A : [0, 1] → GL(n, ℂ)` be continuous with `A(0) = A(1)` and continuous eigenvalue
parameterization `λ_1(t), ..., λ_n(t)`. If `α(A) = id` (`λ_j(1) = λ_j(0)`) and
`0 ∉ conv λ(A(t))` for all `t ∈ [0, 1]`, then `n ∣ wn(A)`. -/
theorem dvd_matrixLoopWinding_of_closed_eigenvalues_zero_not_mem_convexHull
    {A : ℝ → Matrix n n ℂ} {lam : n → ℝ → ℂ}
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (A t))
    (hlam_cont : ∀ j : n, ContinuousOn (lam j) (Set.Icc (0 : ℝ) 1))
    (hlam_closed : ∀ j : n, lam j 1 = lam j 0)
    (hchar : ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t).charpoly = ∏ j : n, (X - C (lam j t)))
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, (0 : ℂ) ∉ convexHull ℝ (Set.range fun j ↦ lam j t)) :
    (Fintype.card n : ℤ) ∣ matrixLoopWinding A 0 1 := by
  by_contra hndvd
  obtain ⟨φ, hφ, h0⟩ :=
    exists_zero_mem_tuple_convexHull_of_closed_eigenvalues hunit hlam_cont hlam_closed hchar hndvd
  exact havoid φ hφ h0

end CaseOne

/-! ### Section 1: Non-Necessity / Sharpness Family `A_k(t) = e^{2πi k t} A₀` -/

section SharpnessFamily

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The phase-scaled matrix loop `A_k(t) = exp(2πi k t) A₀` (Section 1, Eq. (11) of
`arXiv:2311.00849v1`). -/
def phaseScaledLoop (k : ℤ) (A₀ : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) • A₀

omit [Fintype n] [DecidableEq n] in
theorem phaseScaledLoop_periodic (k : ℤ) (A₀ : Matrix n n ℂ) :
    phaseScaledLoop k A₀ 0 = phaseScaledLoop k A₀ 1 := by
  dsimp [phaseScaledLoop]
  simp only [mul_zero, Complex.exp_zero, one_smul, mul_one]
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, one_smul]

omit [Fintype n] [DecidableEq n] in
theorem continuous_phaseScaledLoop (k : ℤ) (A₀ : Matrix n n ℂ) :
    Continuous (phaseScaledLoop k A₀) := by
  unfold phaseScaledLoop
  fun_prop

theorem isUnit_phaseScaledLoop (k : ℤ) {A₀ : Matrix n n ℂ} (hA₀ : IsUnit A₀) (t : ℝ) :
    IsUnit (phaseScaledLoop k A₀ t) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hA₀ ⊢
  dsimp [phaseScaledLoop]
  rw [Matrix.det_smul]
  exact isUnit_iff_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) hA₀.ne_zero)

/-- For any `k ∈ ℤ` and invertible `A₀ : Matrix n n ℂ`, `wn(A_k) = n * k`, so
`n ∣ wn(A_k)` (Section 1, Eqs. (13)–(14)). -/
theorem matrixLoopWinding_phaseScaledLoop (k : ℤ) {A₀ : Matrix n n ℂ} (hA₀ : IsUnit A₀) :
    matrixLoopWinding (phaseScaledLoop k A₀) 0 1 = (Fintype.card n : ℤ) * k := by
  let e : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
  have he_closed : e 0 = e 1 := by
    dsimp [e]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have he_cont : ContinuousOn e (Set.Icc (0 : ℝ) 1) := by
    dsimp [e]
    fun_prop
  have he_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, e t ≠ 0 := fun _ _ ↦ Complex.exp_ne_zero _
  have hdetA₀ : A₀.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A₀).mp hA₀).ne_zero
  have hdet_eq : ∀ t : ℝ, (phaseScaledLoop k A₀ t).det = (∏ _ : n, e t) * A₀.det := by
    intro t
    dsimp [phaseScaledLoop, e]
    rw [Matrix.det_smul, Finset.prod_const, Finset.card_univ]
  have hwn_congr :
      loopWinding (fun t ↦ (phaseScaledLoop k A₀ t).det) 0 1 =
        loopWinding (fun t ↦ (∏ _ : n, e t) * A₀.det) 0 1 := by
    simp only [hdet_eq]
  have hprod_cont : ContinuousOn (fun t ↦ ∏ _ : n, e t) (Set.Icc (0 : ℝ) 1) :=
    (he_cont.pow (Fintype.card n)).congr fun _ _ ↦ by simp
  rw [matrixLoopWinding_def, hwn_congr,
    loopWinding_mul zero_le_one (by rw [he_closed]) rfl
      hprod_cont continuousOn_const
      (fun t ht ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ he_ne t ht)
      (fun _ _ ↦ hdetA₀),
    loopWinding_const zero_le_one hdetA₀, add_zero,
    loopWinding_finset_prod Finset.univ (fun _ : n ↦ e) zero_le_one
      (fun _ _ ↦ he_closed) (fun _ _ ↦ he_cont) (fun _ _ ↦ he_ne),
    loopWinding_exp_two_pi_mul_I_mul_int k]
  simp

theorem dvd_matrixLoopWinding_phaseScaledLoop (k : ℤ) {A₀ : Matrix n n ℂ} (hA₀ : IsUnit A₀) :
    (Fintype.card n : ℤ) ∣ matrixLoopWinding (phaseScaledLoop k A₀) 0 1 :=
  ⟨k, matrixLoopWinding_phaseScaledLoop k hA₀⟩

/-- Origin containment in `W(A_k(t))` is independent of `t` and identical to `0 ∈ W(A₀)`
(Section 1, Eq. (14)). -/
theorem zero_mem_numericalRange_phaseScaledLoop_iff (k : ℤ) (A₀ : Matrix n n ℂ) (t : ℝ) :
    (0 : ℂ) ∈ (phaseScaledLoop k A₀ t).numericalRange ↔ (0 : ℂ) ∈ A₀.numericalRange := by
  rw [numericalRange_eq_quadForm, numericalRange_eq_quadForm]
  dsimp [phaseScaledLoop]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    mul_eq_zero_iff_left (Complex.exp_ne_zero _)]

/-- Concrete `Fin 2` non-necessity pair: for any `k ∈ ℤ`, both `phaseScaledLoop k diag(1, -1)`
and `phaseScaledLoop k I₂` have winding number `2k` (divisible by `2`), yet `0` lies in the
numerical range of the first for every `t` and in the numerical range of the second for no `t`. -/
theorem sharpness_witness_fin_two (k : ℤ) :
    let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
    let B₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
    (2 : ℤ) ∣ matrixLoopWinding (phaseScaledLoop k A₀) 0 1 ∧
      (2 : ℤ) ∣ matrixLoopWinding (phaseScaledLoop k B₀) 0 1 ∧
      (∀ t : ℝ, (0 : ℂ) ∈ (phaseScaledLoop k A₀ t).numericalRange) ∧
      (∀ t : ℝ, (0 : ℂ) ∉ (phaseScaledLoop k B₀ t).numericalRange) := by
  dsimp only
  have hA₀_unit : IsUnit (Matrix.diagonal ![(1 : ℂ), -1]) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_two]
  have hB₀_unit : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ) := isUnit_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using dvd_matrixLoopWinding_phaseScaledLoop k hA₀_unit
  · simpa using dvd_matrixLoopWinding_phaseScaledLoop k hB₀_unit
  · intro t
    rw [zero_mem_numericalRange_phaseScaledLoop_iff]
    exact Classical.not_not.mp not_isSectorialMatrix_diag_one_neg_one
  · intro t
    rw [zero_mem_numericalRange_phaseScaledLoop_iff]
    exact isSectorialMatrix_one_fin_two

end SharpnessFamily

end Papers.arxiv_2311_00849
