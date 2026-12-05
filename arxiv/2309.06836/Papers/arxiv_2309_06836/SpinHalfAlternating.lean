module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Umekawa, Jaeha Lee, Naomichi Hatano,
   "Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for
   finite-state quantum systems", arXiv:2309.06836 (v1), https://arxiv.org/abs/2309.06836, DOI:
   https://doi.org/10.1093/ptep/ptae005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06836.BlochSphere

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Alternating Unitary Spin-1/2 Quasi-Classicalizations and Kirkwood-Dirac Uniqueness

This module formalizes the alternating unitary product families `T1`–`T4` and the Kirkwood-Dirac
support uniqueness theorem from Subsection 3.4 of Shun Umekawa, Jaeha Lee, and Naomichi Hatano,
*Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for finite-state
quantum systems* (`arXiv:2309.06836v1`), under standard Lean axioms.

## Main declarations

- **Alternating unitary product families**: `unitaryExp_spinHalf_zero_exp`,
  `unitaryExp_spinHalf_one_exp`, `unitaryExp_spinHalf_mem_specialUnitaryGroup`,
  `spinHalfHashedOpT1`, `spinHalfHashedOpT2`, `spinHalfHashedOpT3`, `spinHalfHashedOpT4`, together
  with continuity, `SU(2)` membership, admissibility, marginal consistency, and finite plane-wave
  decompositions for `T1`–`T4`.
- **Kirkwood-Dirac uniqueness for possible-value support**:
  `kirkwoodDirac_unique_of_dsupport_subset_spinHalfPossibleValues` and its specializations to
  `spinHalfHashedOpT1`–`spinHalfHashedOpT4`.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`),
Subsection 3.4 (`\label{Other Quasi-Classicalizations}`, lines 816–864):
- Alternating `SU(2)` hashed operators (`\label{＃T1}`, lines 820–864).

## Formalization notes

In Subsection 3.4, Equations (75)–(77) (lines 825–836) swap the parameters `(s, t)` relative to
`(J₁, J₂)` in the trailing factors of `T2`, in every factor of `T3`, and in the prefix factors of
`T4`. `spinHalfHashedOpT2`–`T4` keep `s` paired with `a_k J₁` and `t` paired with `b_k J₂`
throughout so that `HasStandardMarginals2 (spinHalf 0) (spinHalf 1)` holds
(`hasStandardMarginals2_spinHalfHashedOpT2`–`T4`) and matches line 863.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06836

open Complex Filter MeasureTheory Set
open scoped ComplexOrder FourierTransform InnerProductSpace Matrix SchwartzMap Topology

/-! ### 1. Alternating Unitary Product Families `T1`–`T4` (Equations 74–79) -/

private lemma exp_neg_I_half_eq (θ : ℝ) :
    Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
  have h := Complex.exp_mul_I (-((θ / 2 : ℝ) : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  calc Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
      = Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) := by congr 1; ring
    _ = (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by rw [h]; ring

private lemma exp_pos_I_half_eq (θ : ℝ) :
    Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
  have h := Complex.exp_mul_I ((θ / 2 : ℝ) : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  calc Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by congr 1; ring
    _ = (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by rw [h]; ring

/-- Exponential plane-wave decomposition of `unitaryExp (spinHalf 0) θ` in terms of
`exp(±i θ / 2)`. -/
theorem unitaryExp_spinHalf_zero_exp (θ : ℝ) :
    unitaryExp (spinHalf 0) θ =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.of ![![Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)),
            Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))],
          ![Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)),
            Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))]] := by
  rw [unitaryExp_spinHalf_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, exp_neg_I_half_eq,
        exp_pos_I_half_eq]
      push_cast; ring

/-- Exponential plane-wave decomposition of `unitaryExp (spinHalf 1) θ` in terms of
`exp(±i θ / 2)`. -/
theorem unitaryExp_spinHalf_one_exp (θ : ℝ) :
    unitaryExp (spinHalf 1) θ =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.of ![![Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)),
            -Complex.I * (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)))],
          ![Complex.I * (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))),
            Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))]] := by
  rw [unitaryExp_spinHalf_one]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, exp_neg_I_half_eq,
      exp_pos_I_half_eq]
    push_cast; ring
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, exp_neg_I_half_eq,
      exp_pos_I_half_eq]
    have hsub : ((Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) -
        ((Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ))) =
      -2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by ring
    rw [hsub, show -Complex.I * (-2 * Complex.I * (Real.sin (θ / 2) : ℂ)) =
      2 * (Complex.I * Complex.I) * (Real.sin (θ / 2) : ℂ) by ring, Complex.I_mul_I]
    push_cast; ring
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, exp_neg_I_half_eq,
      exp_pos_I_half_eq]
    have hsub : ((Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) -
        ((Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ))) =
      -2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by ring
    rw [hsub, show Complex.I * (-2 * Complex.I * (Real.sin (θ / 2) : ℂ)) =
      -2 * (Complex.I * Complex.I) * (Real.sin (θ / 2) : ℂ) by ring, Complex.I_mul_I]
    push_cast; ring
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, exp_neg_I_half_eq,
      exp_pos_I_half_eq]
    push_cast; ring

/-- Every spin-1/2 generator exponential `unitaryExp (spinHalf i) θ` belongs to `SU(2)`. -/
theorem unitaryExp_spinHalf_mem_specialUnitaryGroup (i : Fin 3) (θ : ℝ) :
    unitaryExp (spinHalf i) θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨unitaryExp_mem_unitaryGroup (isHermitian_spinHalf i) θ, ?_⟩
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  fin_cases i
  · change (unitaryExp (spinHalf 0) θ).det = 1
    rw [unitaryExp_spinHalf_zero, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination htrig - ((Real.sin (θ / 2) : ℂ) ^ 2) * Complex.I_sq
  · change (unitaryExp (spinHalf 1) θ).det = 1
    rw [unitaryExp_spinHalf_one, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination htrig
  · change (unitaryExp (spinHalf 2) θ).det = 1
    rw [unitaryExp_spinHalf_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
      ← Complex.exp_add]
    have hsum : -Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
    rw [hsum, Complex.exp_zero]

/-- Alternating unitary product hashed operator of the first type:
`∏_{k=1}^n (e^{-i a_k s J_1} e^{-i b_k t J_2})`. -/
def spinHalfHashedOpT1 (n : ℕ) (a b : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun k : Fin n ↦
    unitaryExp (spinHalf 0) (a k * p.ofLp 0) * unitaryExp (spinHalf 1) (b k * p.ofLp 1)).prod

@[simp]
theorem spinHalfHashedOpT1_apply (n : ℕ) (a b : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    spinHalfHashedOpT1 n a b p =
      (List.ofFn fun k : Fin n ↦
        unitaryExp (spinHalf 0) (a k * p.ofLp 0) *
          unitaryExp (spinHalf 1) (b k * p.ofLp 1)).prod := by rfl

/-- Alternating unitary product hashed operator of the second type:
`spinHalfHashedOpT1` followed by a trailing `e^{-i a_{n+1} s J_1}` factor. -/
def spinHalfHashedOpT2 (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinHalfHashedOpT1 n (fun k ↦ a k.castSucc) b p *
    unitaryExp (spinHalf 0) (a (Fin.last n) * p.ofLp 0)

@[simp]
theorem spinHalfHashedOpT2_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spinHalfHashedOpT2 n a b p =
      spinHalfHashedOpT1 n (fun k ↦ a k.castSucc) b p *
        unitaryExp (spinHalf 0) (a (Fin.last n) * p.ofLp 0) := by rfl

/-- Alternating unitary product hashed operator of the third type:
`∏_{k=1}^n (e^{-i b_k t J_2} e^{-i a_k s J_1})`. -/
def spinHalfHashedOpT3 (n : ℕ) (a b : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun k : Fin n ↦
    unitaryExp (spinHalf 1) (b k * p.ofLp 1) * unitaryExp (spinHalf 0) (a k * p.ofLp 0)).prod

@[simp]
theorem spinHalfHashedOpT3_apply (n : ℕ) (a b : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    spinHalfHashedOpT3 n a b p =
      (List.ofFn fun k : Fin n ↦
        unitaryExp (spinHalf 1) (b k * p.ofLp 1) *
          unitaryExp (spinHalf 0) (a k * p.ofLp 0)).prod := by rfl

/-- Alternating unitary product hashed operator of the fourth type:
`spinHalfHashedOpT3` followed by a trailing `e^{-i b_{n+1} t J_2}` factor. -/
def spinHalfHashedOpT4 (n : ℕ) (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinHalfHashedOpT3 n a (fun k ↦ b k.castSucc) p *
    unitaryExp (spinHalf 1) (b (Fin.last n) * p.ofLp 1)

@[simp]
theorem spinHalfHashedOpT4_apply (n : ℕ) (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spinHalfHashedOpT4 n a b p =
      spinHalfHashedOpT3 n a (fun k ↦ b k.castSucc) p *
        unitaryExp (spinHalf 1) (b (Fin.last n) * p.ofLp 1) := by rfl

private lemma continuous_list_ofFn_prod {n : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ k, Continuous (f k)) :
    Continuous fun p ↦ (List.ofFn fun k : Fin n ↦ f k p).prod := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
      simp_rw [List.ofFn_succ, List.prod_cons]
      exact (hf 0).mul (ih (fun k ↦ f k.succ) fun k ↦ hf k.succ)

private lemma continuous_unitaryExp_coord (i : Fin 3) (c : ℝ) (j : Fin 2) :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ unitaryExp (spinHalf i) (c * p.ofLp j) :=
  (continuous_unitaryExp (spinHalf i)).comp
    (continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)))

/-- Continuity of `spinHalfHashedOpT1 n a b`. -/
theorem continuous_spinHalfHashedOpT1 (n : ℕ) (a b : Fin n → ℝ) :
    Continuous (spinHalfHashedOpT1 n a b) :=
  continuous_list_ofFn_prod _ fun k ↦
    (continuous_unitaryExp_coord 0 (a k) 0).mul (continuous_unitaryExp_coord 1 (b k) 1)

/-- Continuity of `spinHalfHashedOpT2 n a b`. -/
theorem continuous_spinHalfHashedOpT2 (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    Continuous (spinHalfHashedOpT2 n a b) :=
  (continuous_spinHalfHashedOpT1 n _ b).mul (continuous_unitaryExp_coord 0 (a (Fin.last n)) 0)

/-- Continuity of `spinHalfHashedOpT3 n a b`. -/
theorem continuous_spinHalfHashedOpT3 (n : ℕ) (a b : Fin n → ℝ) :
    Continuous (spinHalfHashedOpT3 n a b) :=
  continuous_list_ofFn_prod _ fun k ↦
    (continuous_unitaryExp_coord 1 (b k) 1).mul (continuous_unitaryExp_coord 0 (a k) 0)

/-- Continuity of `spinHalfHashedOpT4 n a b`. -/
theorem continuous_spinHalfHashedOpT4 (n : ℕ) (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ) :
    Continuous (spinHalfHashedOpT4 n a b) :=
  (continuous_spinHalfHashedOpT3 n a _).mul (continuous_unitaryExp_coord 1 (b (Fin.last n)) 1)

/-- Every value `spinHalfHashedOpT1 n a b p` lies in `SU(2)`. -/
theorem spinHalfHashedOpT1_mem_specialUnitaryGroup (n : ℕ) (a b : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spinHalfHashedOpT1 n a b p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [spinHalfHashedOpT1_apply]
  refine Submonoid.list_prod_mem _ fun x hx ↦ ?_
  rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
  exact Submonoid.mul_mem _ (unitaryExp_spinHalf_mem_specialUnitaryGroup 0 _)
    (unitaryExp_spinHalf_mem_specialUnitaryGroup 1 _)

/-- Every value `spinHalfHashedOpT2 n a b p` lies in `SU(2)`. -/
theorem spinHalfHashedOpT2_mem_specialUnitaryGroup (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spinHalfHashedOpT2 n a b p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ (spinHalfHashedOpT1_mem_specialUnitaryGroup n _ b p)
    (unitaryExp_spinHalf_mem_specialUnitaryGroup 0 _)

/-- Every value `spinHalfHashedOpT3 n a b p` lies in `SU(2)`. -/
theorem spinHalfHashedOpT3_mem_specialUnitaryGroup (n : ℕ) (a b : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spinHalfHashedOpT3 n a b p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [spinHalfHashedOpT3_apply]
  refine Submonoid.list_prod_mem _ fun x hx ↦ ?_
  rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
  exact Submonoid.mul_mem _ (unitaryExp_spinHalf_mem_specialUnitaryGroup 1 _)
    (unitaryExp_spinHalf_mem_specialUnitaryGroup 0 _)

/-- Every value `spinHalfHashedOpT4 n a b p` lies in `SU(2)`. -/
theorem spinHalfHashedOpT4_mem_specialUnitaryGroup (n : ℕ) (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spinHalfHashedOpT4 n a b p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ (spinHalfHashedOpT3_mem_specialUnitaryGroup n a _ p)
    (unitaryExp_spinHalf_mem_specialUnitaryGroup 1 _)

/-- Admissibility of `spinHalfHashedOpT1 n a b`. -/
theorem isAdmissibleHashedOp_spinHalfHashedOpT1 (n : ℕ) (a b : Fin n → ℝ) :
    IsAdmissibleHashedOp (spinHalfHashedOpT1 n a b) :=
  isAdmissibleHashedOp_of_unitary (continuous_spinHalfHashedOpT1 n a b) fun p ↦
    (Matrix.mem_specialUnitaryGroup_iff.mp (spinHalfHashedOpT1_mem_specialUnitaryGroup n a b p)).1

/-- Admissibility of `spinHalfHashedOpT2 n a b`. -/
theorem isAdmissibleHashedOp_spinHalfHashedOpT2 (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    IsAdmissibleHashedOp (spinHalfHashedOpT2 n a b) :=
  isAdmissibleHashedOp_of_unitary (continuous_spinHalfHashedOpT2 n a b) fun p ↦
    (Matrix.mem_specialUnitaryGroup_iff.mp (spinHalfHashedOpT2_mem_specialUnitaryGroup n a b p)).1

/-- Admissibility of `spinHalfHashedOpT3 n a b`. -/
theorem isAdmissibleHashedOp_spinHalfHashedOpT3 (n : ℕ) (a b : Fin n → ℝ) :
    IsAdmissibleHashedOp (spinHalfHashedOpT3 n a b) :=
  isAdmissibleHashedOp_of_unitary (continuous_spinHalfHashedOpT3 n a b) fun p ↦
    (Matrix.mem_specialUnitaryGroup_iff.mp (spinHalfHashedOpT3_mem_specialUnitaryGroup n a b p)).1

/-- Admissibility of `spinHalfHashedOpT4 n a b`. -/
theorem isAdmissibleHashedOp_spinHalfHashedOpT4 (n : ℕ) (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ) :
    IsAdmissibleHashedOp (spinHalfHashedOpT4 n a b) :=
  isAdmissibleHashedOp_of_unitary (continuous_spinHalfHashedOpT4 n a b) fun p ↦
    (Matrix.mem_specialUnitaryGroup_iff.mp (spinHalfHashedOpT4_mem_specialUnitaryGroup n a b p)).1

private lemma list_ofFn_unitaryExp_prod (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (n : ℕ) (f : Fin n → ℝ),
      (List.ofFn fun k : Fin n ↦ unitaryExp A (f k)).prod = unitaryExp A (∑ k : Fin n, f k)
  | 0, _ => by simp
  | n + 1, f => by
      rw [List.ofFn_succ, List.prod_cons, list_ofFn_unitaryExp_prod A n, ← unitaryExp_add,
        Fin.sum_univ_succ]

/-- Marginal consistency of `spinHalfHashedOpT1 n a b` when `∑ k, a k = 1` and `∑ k, b k = 1`. -/
theorem hasStandardMarginals2_spinHalfHashedOpT1 {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∑ k : Fin n, a k = 1) (hb : ∑ k : Fin n, b k = 1) :
    HasStandardMarginals2 (spinHalf 0) (spinHalf 1) (spinHalfHashedOpT1 n a b) := by
  rw [hasStandardMarginals2_iff]
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩
  · simp only [spinHalfHashedOpT1_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, mul_zero,
      unitaryExp_zero, Matrix.mul_one, list_ofFn_unitaryExp_prod, ← Finset.sum_mul, ha, one_mul]
  · simp only [spinHalfHashedOpT1_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, mul_zero,
      unitaryExp_zero, list_ofFn_unitaryExp_prod, ← Finset.sum_mul, hb, one_mul]

/-- Marginal consistency of `spinHalfHashedOpT2 n a b` when `∑ k, a k = 1` and `∑ k, b k = 1`. -/
theorem hasStandardMarginals2_spinHalfHashedOpT2 {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (ha : ∑ k : Fin (n + 1), a k = 1) (hb : ∑ k : Fin n, b k = 1) :
    HasStandardMarginals2 (spinHalf 0) (spinHalf 1) (spinHalfHashedOpT2 n a b) := by
  rw [hasStandardMarginals2_iff]
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩
  · simp only [spinHalfHashedOpT2_apply, spinHalfHashedOpT1_apply, phaseVec2_ofLp_zero,
      phaseVec2_ofLp_one, mul_zero, unitaryExp_zero, Matrix.mul_one, list_ofFn_unitaryExp_prod,
      ← unitaryExp_add, ← Finset.sum_mul, ← add_mul, ← Fin.sum_univ_castSucc, ha, one_mul]
  · simp only [spinHalfHashedOpT2_apply, spinHalfHashedOpT1_apply, phaseVec2_ofLp_zero,
      phaseVec2_ofLp_one, mul_zero, unitaryExp_zero, Matrix.mul_one,
      list_ofFn_unitaryExp_prod, ← Finset.sum_mul, hb, one_mul]

/-- Marginal consistency of `spinHalfHashedOpT3 n a b` when `∑ k, a k = 1` and `∑ k, b k = 1`. -/
theorem hasStandardMarginals2_spinHalfHashedOpT3 {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∑ k : Fin n, a k = 1) (hb : ∑ k : Fin n, b k = 1) :
    HasStandardMarginals2 (spinHalf 0) (spinHalf 1) (spinHalfHashedOpT3 n a b) := by
  rw [hasStandardMarginals2_iff]
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩
  · simp only [spinHalfHashedOpT3_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, mul_zero,
      unitaryExp_zero, list_ofFn_unitaryExp_prod, ← Finset.sum_mul, ha, one_mul]
  · simp only [spinHalfHashedOpT3_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, mul_zero,
      unitaryExp_zero, Matrix.mul_one, list_ofFn_unitaryExp_prod, ← Finset.sum_mul, hb, one_mul]

/-- Marginal consistency of `spinHalfHashedOpT4 n a b` when `∑ k, a k = 1` and `∑ k, b k = 1`. -/
theorem hasStandardMarginals2_spinHalfHashedOpT4 {n : ℕ} {a : Fin n → ℝ} {b : Fin (n + 1) → ℝ}
    (ha : ∑ k : Fin n, a k = 1) (hb : ∑ k : Fin (n + 1), b k = 1) :
    HasStandardMarginals2 (spinHalf 0) (spinHalf 1) (spinHalfHashedOpT4 n a b) := by
  rw [hasStandardMarginals2_iff]
  refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩
  · simp only [spinHalfHashedOpT4_apply, spinHalfHashedOpT3_apply, phaseVec2_ofLp_zero,
      phaseVec2_ofLp_one, mul_zero, unitaryExp_zero, Matrix.mul_one,
      list_ofFn_unitaryExp_prod, ← Finset.sum_mul, ha, one_mul]
  · simp only [spinHalfHashedOpT4_apply, spinHalfHashedOpT3_apply, phaseVec2_ofLp_zero,
      phaseVec2_ofLp_one, mul_zero, unitaryExp_zero, Matrix.mul_one, list_ofFn_unitaryExp_prod,
      ← unitaryExp_add, ← Finset.sum_mul, ← add_mul, ← Fin.sum_univ_castSucc, hb, one_mul]

private lemma exists_planeWave_sum_add
    {H₁ H₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, H₁ p = ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α)
    (h₂ : ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, H₂ p = ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, H₁ p + H₂ p = ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α := by
  classical
  rcases h₁ with ⟨S₁, M₁, hM₁⟩
  rcases h₂ with ⟨S₂, M₂, hM₂⟩
  refine ⟨S₁ ∪ S₂, fun α ↦ (if α ∈ S₁ then M₁ α else 0) + (if α ∈ S₂ then M₂ α else 0),
    fun p ↦ ?_⟩
  simp_rw [smul_add, Finset.sum_add_distrib]
  have heq₁ : (∑ α ∈ S₁ ∪ S₂,
      Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • (if α ∈ S₁ then M₁ α else 0)) = H₁ p := by
    rw [hM₁ p, ← Finset.sum_subset Finset.subset_union_left]
    · exact Finset.sum_congr rfl fun α hα ↦ by simp [hα]
    · intro α _ hα; simp [hα]
  have heq₂ : (∑ α ∈ S₁ ∪ S₂,
      Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • (if α ∈ S₂ then M₂ α else 0)) = H₂ p := by
    rw [hM₂ p, ← Finset.sum_subset Finset.subset_union_right]
    · exact Finset.sum_congr rfl fun α hα ↦ by simp [hα]
    · intro α _ hα; simp [hα]
  rw [heq₁, heq₂]

private lemma exists_planeWave_sum_mul
    {H₁ H₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, H₁ p = ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α)
    (h₂ : ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, H₂ p = ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, H₁ p * H₂ p = ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α := by
  classical
  rcases h₁ with ⟨S₁, M₁, hM₁⟩
  rcases h₂ with ⟨S₂, M₂, hM₂⟩
  suffices hrec : ∀ T : Finset (EuclideanSpace ℝ (Fin 2)),
      ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
        (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
        ∀ p, (∑ α ∈ T, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M₁ α) * H₂ p =
          ∑ γ ∈ S, Complex.exp (-Complex.I * ⟪p, γ⟫_ℝ) • M γ by
    rcases hrec S₁ with ⟨S, M, hM⟩
    exact ⟨S, M, fun p ↦ by rw [hM₁ p, hM p]⟩
  intro T
  induction T using Finset.cons_induction with
  | empty => exact ⟨∅, fun _ ↦ 0, fun _ ↦ by simp⟩
  | cons α T _ ih =>
      have hhead : ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
          (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
          ∀ p, (Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M₁ α) * H₂ p =
            ∑ γ ∈ S, Complex.exp (-Complex.I * ⟪p, γ⟫_ℝ) • M γ := by
        refine ⟨S₂.image (fun β ↦ α + β), fun γ ↦ M₁ α * M₂ (γ - α), fun p ↦ ?_⟩
        rw [hM₂ p, Matrix.mul_sum, Finset.sum_image fun _ _ _ _ h ↦ add_left_cancel h]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        dsimp only
        rw [add_sub_cancel_left, smul_mul_smul_comm, ← Complex.exp_add, inner_add_right]
        congr 2; push_cast; ring
      rcases exists_planeWave_sum_add hhead ih with ⟨S, M, hM⟩
      exact ⟨S, M, fun p ↦ by rw [Finset.sum_cons, add_mul, hM p]⟩

private lemma exists_planeWave_sum_unitaryExp_coord (i : Fin 3) (c : ℝ) (j : Fin 2) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p : EuclideanSpace ℝ (Fin 2),
        unitaryExp (spinHalf i) (c * p.ofLp j) =
          ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α := by
  let hH := isHermitian_spinHalf i
  let v (μ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    if j = 0 then phaseVec2 (c * μ) 0 else phaseVec2 0 (c * μ)
  have hv (p : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) : ⟪p, v μ⟫_ℝ = (c * p.ofLp j) * μ := by
    fin_cases j
    · change ⟪p, phaseVec2 (c * μ) 0⟫_ℝ = (c * p.ofLp 0) * μ
      conv_lhs => rw [← phaseVec2_eta p]
      rw [inner_phaseVec2]; ring
    · change ⟪p, phaseVec2 0 (c * μ)⟫_ℝ = (c * p.ofLp 1) * μ
      conv_lhs => rw [← phaseVec2_eta p]
      rw [inner_phaseVec2]; ring
  have hsingle (μ : ℝ) : ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * ((c * p.ofLp j : ℝ) : ℂ) * (μ : ℂ)) • hH.eigenvalueProj μ =
          ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α := by
    refine ⟨{v μ}, fun _ ↦ hH.eigenvalueProj μ, fun p ↦ ?_⟩
    rw [Finset.sum_singleton, hv p μ]
    congr 2; push_cast; ring
  rcases exists_planeWave_sum_add (hsingle (1 / 2)) (hsingle (-1 / 2)) with ⟨S, M, hM⟩
  refine ⟨S, M, fun p ↦ ?_⟩
  rw [unitaryExp_eq_sum_eigenvalueProj hH, eigenvalueFinset_spinHalf i,
    Finset.sum_pair (by norm_num : (1 / 2 : ℝ) ≠ -1 / 2), ← hM p]

private lemma exists_planeWave_sum_list_ofFn_prod :
    ∀ {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
        (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
        ∀ p, f k p = ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α) →
      ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
        (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
        ∀ p, (List.ofFn fun k : Fin n ↦ f k p).prod =
          ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α
  | 0, _, _ => ⟨{0}, fun _ ↦ 1, fun _ ↦ by simp⟩
  | _ + 1, f, hf => by
      rcases exists_planeWave_sum_mul (hf 0)
        (exists_planeWave_sum_list_ofFn_prod (fun k ↦ f k.succ) fun k ↦ hf k.succ) with ⟨S, M, hM⟩
      exact ⟨S, M, fun p ↦ by rw [List.ofFn_succ, List.prod_cons, hM p]⟩

/-- Finite plane-wave decomposition of `spinHalfHashedOpT1 n a b`. -/
theorem exists_planeWave_sum_spinHalfHashedOpT1 (n : ℕ) (a b : Fin n → ℝ) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, spinHalfHashedOpT1 n a b p =
        ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α :=
  exists_planeWave_sum_list_ofFn_prod _ fun k ↦
    exists_planeWave_sum_mul (exists_planeWave_sum_unitaryExp_coord 0 (a k) 0)
      (exists_planeWave_sum_unitaryExp_coord 1 (b k) 1)

/-- Finite plane-wave decomposition of `spinHalfHashedOpT2 n a b`. -/
theorem exists_planeWave_sum_spinHalfHashedOpT2 (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, spinHalfHashedOpT2 n a b p =
        ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α :=
  exists_planeWave_sum_mul (exists_planeWave_sum_spinHalfHashedOpT1 n _ b)
    (exists_planeWave_sum_unitaryExp_coord 0 (a (Fin.last n)) 0)

/-- Finite plane-wave decomposition of `spinHalfHashedOpT3 n a b`. -/
theorem exists_planeWave_sum_spinHalfHashedOpT3 (n : ℕ) (a b : Fin n → ℝ) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, spinHalfHashedOpT3 n a b p =
        ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α :=
  exists_planeWave_sum_list_ofFn_prod _ fun k ↦
    exists_planeWave_sum_mul (exists_planeWave_sum_unitaryExp_coord 1 (b k) 1)
      (exists_planeWave_sum_unitaryExp_coord 0 (a k) 0)

/-- Finite plane-wave decomposition of `spinHalfHashedOpT4 n a b`. -/
theorem exists_planeWave_sum_spinHalfHashedOpT4 (n : ℕ) (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, spinHalfHashedOpT4 n a b p =
        ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α :=
  exists_planeWave_sum_mul (exists_planeWave_sum_spinHalfHashedOpT3 n a _)
    (exists_planeWave_sum_unitaryExp_coord 1 (b (Fin.last n)) 1)

/-! ### 2. Kirkwood-Dirac Uniqueness for Possible-Value Support (lines 842–864) -/

private def rhoSuperpos (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ψ : Fin 2 → ℂ := ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), c * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]
  Matrix.vecMulVec ψ (star ψ)

private lemma isDensityMatrix_rhoSuperpos {c : ℂ} (hc : c * star c = 1) :
    (rhoSuperpos c).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  have hsq : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [rhoSuperpos, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal]
  have hcc : c * (starRingEnd ℂ) c = 1 := hc
  calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((starRingEnd ℂ) c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
      = (1 + c * (starRingEnd ℂ) c) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
    _ = 1 := by rw [hcc, hsq]; norm_num

private lemma eq_zero_of_trace_mul_density_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix → (A * ρ).trace = 0) :
    A = 0 := by
  have hsq : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hz1 := h rhoZPlus isDensityMatrix_rhoZPlus
  have hz2 := h rhoZMinus isDensityMatrix_rhoZMinus
  have hx := h (rhoSuperpos 1) (isDensityMatrix_rhoSuperpos (by simp))
  have hy := h (rhoSuperpos Complex.I) (isDensityMatrix_rhoSuperpos (by simp))
  rw [rhoZPlus_eq, Matrix.trace] at hz1
  simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at hz1
  rw [rhoZMinus_eq, Matrix.trace] at hz2
  simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at hz2
  rw [rhoSuperpos, Matrix.trace] at hx hy
  simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, map_mul,
    RCLike.star_def, map_inv₀, Complex.conj_ofReal, Complex.conj_I, hz1, hz2, zero_mul, zero_add,
    add_zero] at hx hy
  have hx' : A 0 1 + A 1 0 = 0 := by
    have hx2 : (A 0 1 + A 1 0) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 0 := by
      linear_combination hx
    rw [hsq] at hx2; linear_combination 2 * hx2
  have hy' : A 0 1 - A 1 0 = 0 := by
    have hy2 : Complex.I * (A 0 1 - A 1 0) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 0 := by
      linear_combination hy
    rw [hsq] at hy2
    have hy3 : Complex.I * (Complex.I * (A 0 1 - A 1 0)) = 0 := by
      linear_combination (2 * Complex.I) * hy2
    rwa [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_eq_zero] at hy3
  have h01 : A 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * (hx' + hy')
  have h10 : A 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * (hx' - hy')
  ext i j; fin_cases i <;> fin_cases j <;> simp [hz1, hz2, h01, h10]

private lemma sum_spinHalfPossibleValues {V : Type*} [AddCommMonoid V]
    (g : EuclideanSpace ℝ (Fin 2) → V) :
    ∑ α ∈ spinHalfPossibleValues, g α =
      g (phaseVec2 (1 / 2) (1 / 2)) + g (phaseVec2 (1 / 2) (-1 / 2)) +
        g (phaseVec2 (-1 / 2) (1 / 2)) + g (phaseVec2 (-1 / 2) (-1 / 2)) := by
  classical
  let s : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {phaseVec2 (1 / 2) (1 / 2), phaseVec2 (1 / 2) (-1 / 2),
      phaseVec2 (-1 / 2) (1 / 2), phaseVec2 (-1 / 2) (-1 / 2)}
  have hset : spinHalfPossibleValues = s := by
    rw [← possibleValueFinset_spinHalf_xy]
    ext p
    rw [mem_possibleValueFinset_iff, isPossibleValue_iff]
    have h0 := eigenvalueFinset_spinHalf 0
    have h1 := eigenvalueFinset_spinHalf 1
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      have hp0 : p.ofLp 0 = 1 / 2 ∨ p.ofLp 0 = -1 / 2 := by
        have := hp 0; dsimp only [Matrix.cons_val_zero] at this
        rwa [h0, Finset.mem_insert, Finset.mem_singleton] at this
      have hp1 : p.ofLp 1 = 1 / 2 ∨ p.ofLp 1 = -1 / 2 := by
        have := hp 1; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
        rwa [h1, Finset.mem_insert, Finset.mem_singleton] at this
      rw [← phaseVec2_eta p]
      rcases hp0 with h0' | h0' <;> rcases hp1 with h1' | h1' <;> simp [h0', h1']
    · rintro (rfl | rfl | rfl | rfl) k <;> fin_cases k <;> dsimp only <;> simp [h0, h1]
  have h1 : phaseVec2 (1 / 2) (1 / 2) ∉ ({phaseVec2 (1 / 2) (-1 / 2),
      phaseVec2 (-1 / 2) (1 / 2), phaseVec2 (-1 / 2) (-1 / 2)} : Finset _) := by
    simp [phaseVec2_inj]; norm_num
  have h2 : phaseVec2 (1 / 2) (-1 / 2) ∉ ({phaseVec2 (-1 / 2) (1 / 2),
      phaseVec2 (-1 / 2) (-1 / 2)} : Finset _) := by
    simp [phaseVec2_inj]; norm_num
  have h3 : phaseVec2 (-1 / 2) (1 / 2) ≠ phaseVec2 (-1 / 2) (-1 / 2) := by
    simp [phaseVec2_inj]; norm_num
  rw [hset]
  change (∑ α ∈ insert (phaseVec2 (1 / 2) (1 / 2)) {phaseVec2 (1 / 2) (-1 / 2),
      phaseVec2 (-1 / 2) (1 / 2), phaseVec2 (-1 / 2) (-1 / 2)}, g α) = _
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3, add_assoc, add_assoc]

private lemma kirkwoodDirac2_eq_sum_spinHalfPossibleValues (p : EuclideanSpace ℝ (Fin 2)) :
    kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) p =
      ∑ α ∈ spinHalfPossibleValues,
        Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) •
          ((isHermitian_spinHalf 0).eigenvalueProj (α.ofLp 0) *
            (isHermitian_spinHalf 1).eigenvalueProj (α.ofLp 1)) := by
  rw [kirkwoodDiracHashedOp2_apply, unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinHalf 0),
    unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinHalf 1), eigenvalueFinset_spinHalf 0,
    eigenvalueFinset_spinHalf 1, Finset.sum_pair (by norm_num : (1 / 2 : ℝ) ≠ -1 / 2),
    Finset.sum_pair (by norm_num : (1 / 2 : ℝ) ≠ -1 / 2), sum_spinHalfPossibleValues]
  have hinner (x y : ℝ) :
      -Complex.I * (p.ofLp 0 : ℂ) * (x : ℂ) + -Complex.I * (p.ofLp 1 : ℂ) * (y : ℂ) =
        -Complex.I * (⟪p, phaseVec2 x y⟫_ℝ : ℂ) := by
    conv_rhs => rw [← phaseVec2_eta p, inner_phaseVec2]
    push_cast; ring
  simp only [phaseVec2_ofLp_zero, phaseVec2_ofLp_one, add_mul, mul_add, smul_mul_smul_comm,
    ← Complex.exp_add, hinner]
  abel

private lemma revKirkwoodDirac2_eq_sum_spinHalfPossibleValues (p : EuclideanSpace ℝ (Fin 2)) :
    unitaryExp (spinHalf 1) (p.ofLp 1) * unitaryExp (spinHalf 0) (p.ofLp 0) =
      ∑ α ∈ spinHalfPossibleValues,
        Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) •
          ((isHermitian_spinHalf 1).eigenvalueProj (α.ofLp 1) *
            (isHermitian_spinHalf 0).eigenvalueProj (α.ofLp 0)) := by
  rw [unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinHalf 1),
    unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinHalf 0), eigenvalueFinset_spinHalf 1,
    eigenvalueFinset_spinHalf 0, Finset.sum_pair (by norm_num : (1 / 2 : ℝ) ≠ -1 / 2),
    Finset.sum_pair (by norm_num : (1 / 2 : ℝ) ≠ -1 / 2), sum_spinHalfPossibleValues]
  have hinner (x y : ℝ) :
      -Complex.I * (p.ofLp 1 : ℂ) * (y : ℂ) + -Complex.I * (p.ofLp 0 : ℂ) * (x : ℂ) =
        -Complex.I * (⟪p, phaseVec2 x y⟫_ℝ : ℂ) := by
    conv_rhs => rw [← phaseVec2_eta p, inner_phaseVec2]
    push_cast; ring
  simp only [phaseVec2_ofLp_zero, phaseVec2_ofLp_one, add_mul, mul_add, smul_mul_smul_comm,
    ← Complex.exp_add, hinner]
  abel

private lemma sum_spinHalfPossibleValues_trig_basis
    (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ C₀₀ C₁₀ C₀₁ C₁₁ : Matrix (Fin 2) (Fin 2) ℂ,
      ∀ s t : ℝ,
        (∑ α ∈ spinHalfPossibleValues,
            Complex.exp (-Complex.I * ⟪phaseVec2 s t, α⟫_ℝ) • M α) =
          ((Real.cos (s / 2) * Real.cos (t / 2) : ℝ) : ℂ) • C₀₀ +
            ((Real.sin (s / 2) * Real.cos (t / 2) : ℝ) : ℂ) • C₁₀ +
            ((Real.cos (s / 2) * Real.sin (t / 2) : ℝ) : ℂ) • C₀₁ +
            ((Real.sin (s / 2) * Real.sin (t / 2) : ℝ) : ℂ) • C₁₁ := by
  let p00 := phaseVec2 (1 / 2) (1 / 2)
  let p01 := phaseVec2 (1 / 2) (-1 / 2)
  let p10 := phaseVec2 (-1 / 2) (1 / 2)
  let p11 := phaseVec2 (-1 / 2) (-1 / 2)
  refine ⟨M p00 + M p01 + M p10 + M p11,
    (-Complex.I) • (M p00 + M p01 - M p10 - M p11),
    (-Complex.I) • (M p00 - M p01 + M p10 - M p11),
    -(M p00 - M p01 - M p10 + M p11), fun s t ↦ ?_⟩
  rw [sum_spinHalfPossibleValues]
  have hexp (u : ℝ) : Complex.exp (-Complex.I * (u : ℂ)) =
      (Real.cos u : ℂ) - Complex.I * (Real.sin u : ℂ) := by
    have h := Complex.exp_mul_I (-(u : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    calc Complex.exp (-Complex.I * (u : ℂ))
        = Complex.exp (-(u : ℂ) * Complex.I) := by congr 1; ring
      _ = (Real.cos u : ℂ) - Complex.I * (Real.sin u : ℂ) := by rw [h]; ring
  have hinner (x y : ℝ) : -Complex.I * (⟪phaseVec2 s t, phaseVec2 x y⟫_ℝ : ℂ) =
      -Complex.I * ((s * x : ℝ) : ℂ) + -Complex.I * ((t * y : ℝ) : ℂ) := by
    rw [inner_phaseVec2]; push_cast; ring
  simp only [p00, p01, p10, p11, hinner, Complex.exp_add, hexp]
  have hs1 : s * (1 / 2 : ℝ) = s / 2 := by ring
  have hs2 : s * (-1 / 2 : ℝ) = -(s / 2) := by ring
  have ht1 : t * (1 / 2 : ℝ) = t / 2 := by ring
  have ht2 : t * (-1 / 2 : ℝ) = -(t / 2) := by ring
  rw [hs1, hs2, ht1, ht2, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf; rw [Complex.I_sq]; ring

private lemma pauli_mul_eq_conjTranspose_mul {P A : Matrix (Fin 2) (Fin 2) ℂ}
    (hPH : P.IsHermitian) (hP2 : P * P = 1) (hAhA : Aᴴ * A = 1)
    (hU : (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (-Complex.I • P + A)) ∈
      Matrix.unitaryGroup (Fin 2) ℂ) :
    P * A = Aᴴ * P := by
  have hsqrt : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = 1 / 2 := by
    calc (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ)
        = Real.sqrt 2 * Real.sqrt 2 / 4 := by ring
      _ = 1 / 2 := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hU_eq :
      ((((Real.sqrt 2 / 2 : ℝ) : ℂ) • (-Complex.I • P + A))ᴴ *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (-Complex.I • P + A))) = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
  have hstar_negI : star (-Complex.I : ℂ) = Complex.I := by simp
  rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
    ← Complex.ofReal_mul, hsqrt, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPH.eq,
    hstar_negI] at hU_eq
  have hmul :
      ((Complex.I • P + Aᴴ) * (-Complex.I • P + A)) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) + Aᴴ * A + Complex.I • (P * A - Aᴴ * P) := by
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, hP2]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, Fin.sum_univ_two]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hmul, hAhA] at hU_eq
  ext i j
  have hij := congrFun (congrFun hU_eq i) j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul] at hij
  push_cast at hij
  have hdiff : Complex.I * ((P * A) i j - (Aᴴ * P) i j) = 0 := by linear_combination 2 * hij
  rcases mul_eq_zero.mp hdiff with hI | hsub
  · exact absurd hI Complex.I_ne_zero
  · exact sub_eq_zero.mp hsub

private lemma corner_matrix_eq_pm_I_pauliMat_two {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ s t : ℝ,
      (((Real.cos (s / 2) * Real.cos (t / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((Real.sin (s / 2) * Real.cos (t / 2) : ℝ) : ℂ) • (-Complex.I • pauliMat 0) +
          ((Real.cos (s / 2) * Real.sin (t / 2) : ℝ) : ℂ) • (-Complex.I • pauliMat 1) +
          ((Real.sin (s / 2) * Real.sin (t / 2) : ℝ) : ℂ) • A) ∈
        Matrix.unitaryGroup (Fin 2) ℂ) :
    A = -Complex.I • pauliMat 2 ∨ A = Complex.I • pauliMat 2 := by
  have hp0 := pauliMat_entries.1
  have hp1 := pauliMat_entries.2.1
  have hp2 := pauliMat_entries.2.2
  have hpi2 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hsqrt : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = 1 / 2 := by
    calc (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ)
        = Real.sqrt 2 * Real.sqrt 2 / 4 := by ring
      _ = 1 / 2 := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hA_unit : A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using hU Real.pi Real.pi
  have hAhA : Aᴴ * A = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hA_unit
  have hp0_sq : pauliMat 0 * pauliMat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hp0, Matrix.mul_apply, Fin.sum_univ_two]
  have hp1_sq : pauliMat 1 * pauliMat 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hp1, Matrix.mul_apply, Fin.sum_univ_two]
  have hU1 : (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (-Complex.I • pauliMat 0 + A)) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
    have h := hU Real.pi (Real.pi / 2)
    rw [hpi2, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at h
    simpa [smul_add] using h
  have hU2 : (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (-Complex.I • pauliMat 1 + A)) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
    have h := hU (Real.pi / 2) Real.pi
    rw [hpi2, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at h
    simpa [smul_add] using h
  have hx_comm := pauli_mul_eq_conjTranspose_mul (isHermitian_pauliMat 0) hp0_sq hAhA hU1
  have hy_comm := pauli_mul_eq_conjTranspose_mul (isHermitian_pauliMat 1) hp1_sq hAhA hU2
  have hx00 : A 1 0 = star (A 1 0) := by
    simpa [hp0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using
      congrFun (congrFun hx_comm 0) 0
  have hx01 : A 1 1 = star (A 0 0) := by
    simpa [hp0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using
      congrFun (congrFun hx_comm 0) 1
  have hx11 : A 0 1 = star (A 0 1) := by
    simpa [hp0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using
      congrFun (congrFun hx_comm 1) 1
  have hy00' : A 1 0 = -star (A 1 0) := by
    have hy00 : -Complex.I * A 1 0 = star (A 1 0) * Complex.I := by
      simpa [hp1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using
        congrFun (congrFun hy_comm 0) 0
    have h := congrArg (Complex.I * ·) hy00
    ring_nf at h; rw [Complex.I_sq] at h; linear_combination h
  have hy11' : A 0 1 = -star (A 0 1) := by
    have hy11 : Complex.I * A 0 1 = star (A 0 1) * -Complex.I := by
      simpa [hp1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using
        congrFun (congrFun hy_comm 1) 1
    have h := congrArg (Complex.I * ·) hy11
    ring_nf at h; rw [Complex.I_sq] at h; linear_combination -h
  have hA10 : A 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * (hx00 + hy00')
  have hA01 : A 0 1 = 0 := by linear_combination (1 / 2 : ℂ) * (hx11 + hy11')
  have hnorm00 : star (A 0 0) * A 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hA10] using
      congrFun (congrFun hAhA 0) 0
  have hU3 := hU (Real.pi / 2) (Real.pi / 2)
  rw [hpi2, Real.cos_pi_div_four, Real.sin_pi_div_four, hsqrt] at hU3
  let M3 := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((1 / 2 : ℝ) : ℂ) • (-Complex.I • pauliMat 0) +
    ((1 / 2 : ℝ) : ℂ) • (-Complex.I • pauliMat 1) +
    ((1 / 2 : ℝ) : ℂ) • A
  have hM3_unit : M3 * M3ᴴ = 1 := by
    simpa [M3, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU3
  have hrow0 := congrFun (congrFun hM3_unit 0) 0
  have hM3_00 : M3 0 0 = (1 + A 0 0) / 2 := by
    simp only [M3, hp0, hp1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, ↓reduceIte, smul_eq_mul]
    push_cast; ring
  have hM3_01 : M3 0 1 = (-1 - Complex.I) / 2 := by
    simp only [M3, hp0, hp1, hA01, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one,
      ↓reduceIte, smul_eq_mul]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply,
    ↓reduceIte, hM3_00, hM3_01] at hrow0
  have hre0 : (A 0 0).re = 0 := by
    have hsum_star : A 0 0 + star (A 0 0) = 0 := by
      simp only [star_div₀, star_add, star_one, star_sub, star_neg] at hrow0
      have hstarI : star (Complex.I : ℂ) = -Complex.I := by simp
      have hstar2 : star (2 : ℂ) = 2 := by simp
      rw [hstarI, hstar2] at hrow0
      have hrow4 : (1 + A 0 0) * (1 + star (A 0 0)) + (-1 - Complex.I) * (-1 + Complex.I) = 4 := by
        linear_combination 4 * hrow0
      have hexp4 : (1 + A 0 0) * (1 + star (A 0 0)) =
          1 + (A 0 0 + star (A 0 0)) + star (A 0 0) * A 0 0 := by ring
      have hI2 : (-1 - Complex.I) * (-1 + Complex.I) = 2 := by ring_nf; rw [Complex.I_sq]; ring
      rw [hexp4, hnorm00, hI2] at hrow4
      linear_combination hrow4
    have hre := congrArg Complex.re hsum_star
    simp only [RCLike.star_def, Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
    linarith
  have him_cases : (A 0 0).im = -1 ∨ (A 0 0).im = 1 := by
    have hre := congrArg Complex.re hnorm00
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, hre0, mul_zero,
      zero_sub, Complex.one_re] at hre
    have hfac : ((A 0 0).im + 1) * ((A 0 0).im - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  rcases him_cases with him | him
  · left
    have hA00 : A 0 0 = -Complex.I := Complex.ext (by simp [hre0]) (by simp [him])
    have hA11 : A 1 1 = Complex.I := by rw [hx01, hA00]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [hp2, hA00, hA01, hA10, hA11]
  · right
    have hA00 : A 0 0 = Complex.I := Complex.ext (by simp [hre0]) (by simp [him])
    have hA11 : A 1 1 = -Complex.I := by rw [hx01, hA00]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [hp2, hA00, hA01, hA10, hA11]

/-- Among all unitary finite plane-wave hashed operators for `(J₁, J₂)` with standard marginals,
the Kirkwood-Dirac operators `e^{-i s J₁} e^{-i t J₂}` and `e^{-i t J₂} e^{-i s J₁}` are the
unique choices whose quasi-joint-probability distributions are supported inside the four-element
possible-value set `spinHalfPossibleValues` for every density matrix. -/
theorem kirkwoodDirac_unique_of_dsupport_subset_spinHalfPossibleValues
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hPW : ∃ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ p, H p = ∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α)
    (hMarg : HasStandardMarginals2 (spinHalf 0) (spinHalf 1) H)
    (hUnit : ∀ p, H p ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix →
      Distribution.dsupport (qjpd H ρ) ⊆
        (spinHalfPossibleValues : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      (H = kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) ∨
        H = fun p ↦ unitaryExp (spinHalf 1) (p.ofLp 1) * unitaryExp (spinHalf 0) (p.ofLp 0)) := by
  constructor
  · intro hSupp
    classical
    rcases hPW with ⟨S, M, hM⟩
    have hzero : ∀ α ∈ S, α ∉ spinHalfPossibleValues → M α = 0 := fun α hαS hαNot ↦ by
      refine eq_zero_of_trace_mul_density_eq_zero fun ρ hρ ↦ ?_
      by_contra htr
      have hds := qjpd_eq_sum_delta_of_planeWave_sum S M hM ρ
      have hmem : α ∈ Distribution.dsupport (qjpd H ρ) := by
        rw [hds, TemperedDistribution.dsupport_coe_sum_smul_delta]
        exact ⟨hαS, htr⟩
      exact hαNot (hSupp ρ hρ hmem)
    let M' : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun α ↦ if α ∈ S then M α else 0
    have hH4 : ∀ p, H p = ∑ α ∈ spinHalfPossibleValues,
        Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M' α := fun p ↦ by
      rw [hM p]
      have h1 : (∑ α ∈ S, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α) =
          ∑ α ∈ S ∩ spinHalfPossibleValues, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun α hαS hαI ↦ ?_
        have hnot : α ∉ spinHalfPossibleValues := fun h ↦ hαI (Finset.mem_inter.mpr ⟨hαS, h⟩)
        simp [hzero α hαS hnot]
      have h2 : (∑ α ∈ spinHalfPossibleValues, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M' α) =
          ∑ α ∈ S ∩ spinHalfPossibleValues, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • M α := by
        rw [← Finset.sum_subset Finset.inter_subset_right]
        · exact Finset.sum_congr rfl fun α hα ↦ by simp [M', (Finset.mem_inter.mp hα).1]
        · intro α hαV hαI
          have hnotS : α ∉ S := fun hS ↦ hαI (Finset.mem_inter.mpr ⟨hS, hαV⟩)
          simp [M', hnotS]
      rw [h1, h2]
    rcases sum_spinHalfPossibleValues_trig_basis M' with ⟨C₀₀, C₁₀, C₀₁, C₁₁, htrig⟩
    have hH_trig : ∀ s t : ℝ, H (phaseVec2 s t) =
        ((Real.cos (s / 2) * Real.cos (t / 2) : ℝ) : ℂ) • C₀₀ +
          ((Real.sin (s / 2) * Real.cos (t / 2) : ℝ) : ℂ) • C₁₀ +
          ((Real.cos (s / 2) * Real.sin (t / 2) : ℝ) : ℂ) • C₀₁ +
          ((Real.sin (s / 2) * Real.sin (t / 2) : ℝ) : ℂ) • C₁₁ :=
      fun s t ↦ (hH4 (phaseVec2 s t)).trans (htrig s t)
    have hC00 : C₀₀ = 1 := by
      have h := (hMarg.left 0).symm.trans (hH_trig 0 0)
      simpa using h.symm
    have hC10 : C₁₀ = -Complex.I • pauliMat 0 := by
      have h := (hMarg.left Real.pi).symm.trans (hH_trig Real.pi 0)
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, unitaryExp_spinHalf_zero,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at h
      simp only [zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
        Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, zero_add, add_zero] at h
      rw [← h, pauliMat_entries.1]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hC01 : C₀₁ = -Complex.I • pauliMat 1 := by
      have h := (hMarg.right Real.pi).symm.trans (hH_trig 0 Real.pi)
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, unitaryExp_spinHalf_one,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at h
      simp only [zero_div, Real.cos_zero, Real.sin_zero, zero_mul, one_mul, mul_zero,
        Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, zero_add, add_zero] at h
      rw [← h, pauliMat_entries.2.1]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hform : ∀ s t : ℝ, H (phaseVec2 s t) =
        ((Real.cos (s / 2) * Real.cos (t / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((Real.sin (s / 2) * Real.cos (t / 2) : ℝ) : ℂ) • (-Complex.I • pauliMat 0) +
          ((Real.cos (s / 2) * Real.sin (t / 2) : ℝ) : ℂ) • (-Complex.I • pauliMat 1) +
          ((Real.sin (s / 2) * Real.sin (t / 2) : ℝ) : ℂ) • C₁₁ := fun s t ↦ by
      rw [hH_trig s t, hC00, hC10, hC01]
    rcases corner_matrix_eq_pm_I_pauliMat_two
      (fun s t ↦ by rw [← hform s t]; exact hUnit (phaseVec2 s t)) with hC11 | hC11
    · left
      ext p i j
      conv_lhs => rw [← phaseVec2_eta p]
      rw [hform, hC11, kirkwoodDiracHashedOp2_apply, unitaryExp_spinHalf_zero,
        unitaryExp_spinHalf_one, pauliMat_entries.1, pauliMat_entries.2.1, pauliMat_entries.2.2]
      fin_cases i <;> fin_cases j <;>
        (dsimp
         simp only [Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one, one_ne_zero,
           ↓reduceIte, Complex.ofReal_mul, div_eq_mul_inv])
      · ring
      · linear_combination
          ((Real.cos (p.ofLp 0 * 2⁻¹) : ℂ) * (Real.sin (p.ofLp 1 * 2⁻¹) : ℂ)) * Complex.I_sq
      · linear_combination
          (-(Real.cos (p.ofLp 0 * 2⁻¹) : ℂ) * (Real.sin (p.ofLp 1 * 2⁻¹) : ℂ)) * Complex.I_sq
      · ring
    · right
      ext p i j
      conv_lhs => rw [← phaseVec2_eta p]
      rw [hform, hC11, unitaryExp_spinHalf_one, unitaryExp_spinHalf_zero,
        pauliMat_entries.1, pauliMat_entries.2.1, pauliMat_entries.2.2]
      fin_cases i <;> fin_cases j <;>
        (dsimp
         simp only [Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one, one_ne_zero,
           ↓reduceIte, Complex.ofReal_mul, div_eq_mul_inv])
      · ring
      · linear_combination
          ((Real.cos (p.ofLp 0 * 2⁻¹) : ℂ) * (Real.sin (p.ofLp 1 * 2⁻¹) : ℂ)) * Complex.I_sq
      · linear_combination
          (-(Real.cos (p.ofLp 0 * 2⁻¹) : ℂ) * (Real.sin (p.ofLp 1 * 2⁻¹) : ℂ)) * Complex.I_sq
      · ring
  · rintro (rfl | rfl) ρ _
    · rw [qjpd_eq_sum_delta_of_planeWave_sum spinHalfPossibleValues _
        kirkwoodDirac2_eq_sum_spinHalfPossibleValues]
      exact TemperedDistribution.dsupport_coe_sum_smul_delta_subset _ _
    · rw [qjpd_eq_sum_delta_of_planeWave_sum spinHalfPossibleValues _
        revKirkwoodDirac2_eq_sum_spinHalfPossibleValues]
      exact TemperedDistribution.dsupport_coe_sum_smul_delta_subset _ _

/-- Possible-value support uniqueness for the alternating family `spinHalfHashedOpT1`. -/
theorem spinHalfHashedOpT1_dsupport_subset_spinHalfPossibleValues_iff
    {n : ℕ} {a b : Fin n → ℝ} (ha : ∑ k : Fin n, a k = 1) (hb : ∑ k : Fin n, b k = 1) :
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix →
      Distribution.dsupport (qjpd (spinHalfHashedOpT1 n a b) ρ) ⊆
        (spinHalfPossibleValues : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      (spinHalfHashedOpT1 n a b = kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) ∨
        spinHalfHashedOpT1 n a b =
          fun p ↦ unitaryExp (spinHalf 1) (p.ofLp 1) * unitaryExp (spinHalf 0) (p.ofLp 0)) :=
  kirkwoodDirac_unique_of_dsupport_subset_spinHalfPossibleValues
    (exists_planeWave_sum_spinHalfHashedOpT1 n a b)
    (hasStandardMarginals2_spinHalfHashedOpT1 ha hb)
    fun p ↦ (Matrix.mem_specialUnitaryGroup_iff.mp
      (spinHalfHashedOpT1_mem_specialUnitaryGroup n a b p)).1

/-- Possible-value support uniqueness for the alternating family `spinHalfHashedOpT2`. -/
theorem spinHalfHashedOpT2_dsupport_subset_spinHalfPossibleValues_iff
    {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (ha : ∑ k : Fin (n + 1), a k = 1) (hb : ∑ k : Fin n, b k = 1) :
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix →
      Distribution.dsupport (qjpd (spinHalfHashedOpT2 n a b) ρ) ⊆
        (spinHalfPossibleValues : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      (spinHalfHashedOpT2 n a b = kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) ∨
        spinHalfHashedOpT2 n a b =
          fun p ↦ unitaryExp (spinHalf 1) (p.ofLp 1) * unitaryExp (spinHalf 0) (p.ofLp 0)) :=
  kirkwoodDirac_unique_of_dsupport_subset_spinHalfPossibleValues
    (exists_planeWave_sum_spinHalfHashedOpT2 n a b)
    (hasStandardMarginals2_spinHalfHashedOpT2 ha hb)
    fun p ↦ (Matrix.mem_specialUnitaryGroup_iff.mp
      (spinHalfHashedOpT2_mem_specialUnitaryGroup n a b p)).1

/-- Possible-value support uniqueness for the alternating family `spinHalfHashedOpT3`. -/
theorem spinHalfHashedOpT3_dsupport_subset_spinHalfPossibleValues_iff
    {n : ℕ} {a b : Fin n → ℝ} (ha : ∑ k : Fin n, a k = 1) (hb : ∑ k : Fin n, b k = 1) :
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix →
      Distribution.dsupport (qjpd (spinHalfHashedOpT3 n a b) ρ) ⊆
        (spinHalfPossibleValues : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      (spinHalfHashedOpT3 n a b = kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) ∨
        spinHalfHashedOpT3 n a b =
          fun p ↦ unitaryExp (spinHalf 1) (p.ofLp 1) * unitaryExp (spinHalf 0) (p.ofLp 0)) :=
  kirkwoodDirac_unique_of_dsupport_subset_spinHalfPossibleValues
    (exists_planeWave_sum_spinHalfHashedOpT3 n a b)
    (hasStandardMarginals2_spinHalfHashedOpT3 ha hb)
    fun p ↦ (Matrix.mem_specialUnitaryGroup_iff.mp
      (spinHalfHashedOpT3_mem_specialUnitaryGroup n a b p)).1

/-- Possible-value support uniqueness for the alternating family `spinHalfHashedOpT4`. -/
theorem spinHalfHashedOpT4_dsupport_subset_spinHalfPossibleValues_iff
    {n : ℕ} {a : Fin n → ℝ} {b : Fin (n + 1) → ℝ}
    (ha : ∑ k : Fin n, a k = 1) (hb : ∑ k : Fin (n + 1), b k = 1) :
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix →
      Distribution.dsupport (qjpd (spinHalfHashedOpT4 n a b) ρ) ⊆
        (spinHalfPossibleValues : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      (spinHalfHashedOpT4 n a b = kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) ∨
        spinHalfHashedOpT4 n a b =
          fun p ↦ unitaryExp (spinHalf 1) (p.ofLp 1) * unitaryExp (spinHalf 0) (p.ofLp 0)) :=
  kirkwoodDirac_unique_of_dsupport_subset_spinHalfPossibleValues
    (exists_planeWave_sum_spinHalfHashedOpT4 n a b)
    (hasStandardMarginals2_spinHalfHashedOpT4 ha hb)
    fun p ↦ (Matrix.mem_specialUnitaryGroup_iff.mp
      (spinHalfHashedOpT4_mem_specialUnitaryGroup n a b p)).1

end Papers.arxiv_2309_06836
