module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Real.SupergoldenRatio
public import TauCeti.NumberTheory.Height.Absolute

import PaperLib.NumberTheory.Height.PolyEval

/-!
# Narayana's Cows Sequence, Binet Formulas, and Height of the Leading Coefficient

This module formalizes the theory of Narayana's cows sequence `{N_m}_{m ≥ 0}` from Section 2.2
of Tripathy and Patel (arXiv:2307.03919), built on the supergolden ratio `Real.supergoldenRatio`
(`α ≈ 1.46557`), its complex conjugate `Complex.supergoldenConj` (`β`), and `starRingEnd ℂ β`
(`δ`), the three roots of `X ^ 3 - X ^ 2 - 1`.

## Main declarations

* `Papers.arxiv_2307_03919.narayana`, `Papers.arxiv_2307_03919.narayana_zero`,
  `Papers.arxiv_2307_03919.narayana_one`, `Papers.arxiv_2307_03919.narayana_two`,
  `Papers.arxiv_2307_03919.narayana_add_three`: Narayana's cows sequence `N_0 = N_1 = N_2 = 1`,
  `N_{m + 3} = N_{m + 2} + N_m`.
* `Papers.arxiv_2307_03919.narayana_pos`, `Papers.arxiv_2307_03919.narayana_mono`,
  `Papers.arxiv_2307_03919.narayana_strictMono_of_two_le`,
  `Papers.arxiv_2307_03919.isSolution_narayanaRec_narayana`: positivity, monotonicity, strict
  monotonicity from index `2`, and recurrence membership in `LinearRecurrence.narayanaRec ℝ`.
* `Papers.arxiv_2307_03919.narayana_growth_bounds`,
  `Papers.arxiv_2307_03919.pow_sub_two_le_narayana`,
  `Papers.arxiv_2307_03919.narayana_le_pow_sub_one`: exponential bounds
  `α ^ (m - 2) ≤ N_m ≤ α ^ (m - 1)` for `m ≥ 1`.
* `Papers.arxiv_2307_03919.cNarayana`, `Papers.arxiv_2307_03919.cAlpha`,
  `Papers.arxiv_2307_03919.cBeta`, `Papers.arxiv_2307_03919.cDelta`,
  `Papers.arxiv_2307_03919.cAlphaReal`, `Papers.arxiv_2307_03919.pNarayana`,
  `Papers.arxiv_2307_03919.qNarayana`, `Papers.arxiv_2307_03919.rNarayana`,
  `Papers.arxiv_2307_03919.narayana_binet_complex`,
  `Papers.arxiv_2307_03919.narayana_binet_pqr`,
  `Papers.arxiv_2307_03919.narayana_binet_real`: Binet coefficients, algebraic relations
  `p = C_α α ^ 2`, `q = C_β β ^ 2`, `r = C_δ δ ^ 2`, and exact repaired Binet formulas for all
  `m : ℕ`.
* `Papers.arxiv_2307_03919.norm_cBeta`,
  `Papers.arxiv_2307_03919.two_lt_norm_supergoldenConj_cube_add_two`,
  `Papers.arxiv_2307_03919.norm_narayana_subdominant_lt_half`,
  `Papers.arxiv_2307_03919.abs_sub_cAlphaReal_mul_pow_lt_half`,
  `Papers.arxiv_2307_03919.one_sixth_lt_cAlphaReal`,
  `Papers.arxiv_2307_03919.cAlphaReal_lt_one_fifth`: subdominant conjugate error bounds `< 1 / 2`
  and sharp rational bounds on `cAlphaReal`.
* `Papers.arxiv_2307_03919.cAlphaInvPoly`,
  `Papers.arxiv_2307_03919.irreducible_cAlphaInvPoly_rat`,
  `Papers.arxiv_2307_03919.one_lt_norm_of_aeval_cAlphaInvPoly_eq_zero`,
  `Papers.arxiv_2307_03919.mahlerMeasure_cAlphaReal_inv`,
  `Papers.arxiv_2307_03919.absLogHeight₁_cAlphaReal`,
  `Papers.arxiv_2307_03919.not_isIntegral_cAlphaReal`: minimal polynomial of `cAlphaReal⁻¹`,
  Mahler measure `31`, absolute logarithmic height `Real.log 31 / 3`, and non-integrality of
  `cAlphaReal`.

## Source correspondence

* Section 2.2 of Tripathy and Patel (arXiv:2307.03919):
  - Recurrence, growth bounds, Binet coefficients, subdominant estimates, minimal polynomial of
    `C_α⁻¹`, and `h(C_α) = (log 31) / 3`.

## Formalization Notes

1. In Section 2.2 of `arXiv:2307.03919`, the Binet formulas for `N_m` with initial values
   `N_0 = N_1 = N_2 = 1` are written with exponents `m` and `m + 2` rather than `m + 1` and
   `m + 3`; at `m = 0`, the unshifted expressions equal `0 ≠ 1 = N_0`
   (`narayana_binet_pqr_unshifted_ne_zero`, `narayana_binet_complex_unshifted_ne_zero`).
2. In Section 3.2 of `arXiv:2307.03919`, the proof that `Λ₁ ≠ 0` claims `c_α` is an algebraic
   integer; in fact `minpoly ℚ cAlphaReal = X ^ 3 - X ^ 2 + (10 / 31) * X - 1 / 31` has
   non-integer rational coefficients, so `¬ IsIntegral ℤ cAlphaReal` (`not_isIntegral_cAlphaReal`).
-/

public section

namespace Papers.arxiv_2307_03919

open Polynomial
open scoped IntermediateField

/-! ### 1. Narayana's cows sequence, monotonicity, and recurrence -/

/-- Narayana's cows sequence `N_m`, defined by `N_0 = N_1 = N_2 = 1` and
`N_{m + 3} = N_{m + 2} + N_m` for all `m : ℕ`. -/
@[expose] def narayana : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | m + 3 => narayana (m + 2) + narayana m

/-- Base value `narayana 0 = 1`. -/
@[simp] theorem narayana_zero : narayana 0 = 1 := rfl

/-- Base value `narayana 1 = 1`. -/
@[simp] theorem narayana_one : narayana 1 = 1 := rfl

/-- Base value `narayana 2 = 1`. -/
@[simp] theorem narayana_two : narayana 2 = 1 := rfl

/-- Recurrence relation `narayana (m + 3) = narayana (m + 2) + narayana m`. -/
@[simp] theorem narayana_add_three (m : ℕ) :
    narayana (m + 3) = narayana (m + 2) + narayana m := rfl

/-- Value `narayana 3 = 2`. -/
theorem narayana_three : narayana 3 = 2 := rfl

/-- Value `narayana 4 = 3`. -/
theorem narayana_four : narayana 4 = 3 := rfl

/-- Every term of Narayana's cows sequence is strictly positive. -/
theorem narayana_pos (m : ℕ) : 0 < narayana m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | k
    · exact Nat.one_pos
    · exact Nat.one_pos
    · exact Nat.one_pos
    · exact Nat.add_pos_left (ih (k + 2) (by omega)) _

/-- Every term of Narayana's cows sequence is nonzero. -/
theorem narayana_ne_zero (m : ℕ) : narayana m ≠ 0 :=
  (narayana_pos m).ne'

/-- Single-step monotonicity `narayana m ≤ narayana (m + 1)` for all `m : ℕ`. -/
theorem narayana_le_succ (m : ℕ) : narayana m ≤ narayana (m + 1) := by
  rcases m with _ | _ | k
  · decide
  · decide
  · exact Nat.le_add_right _ _

/-- Monotonicity of Narayana's cows sequence: `m ≤ n → narayana m ≤ narayana n`. -/
theorem narayana_mono {m n : ℕ} (h : m ≤ n) : narayana m ≤ narayana n :=
  monotone_nat_of_le_succ narayana_le_succ h

/-- Strict single-step growth `narayana m < narayana (m + 1)` for all `m ≥ 2`. -/
theorem narayana_lt_succ {m : ℕ} (hm : 2 ≤ m) : narayana m < narayana (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show k + 2 + 1 = k + 3 from rfl, narayana_add_three]
  exact Nat.lt_add_of_pos_right (narayana_pos k)

/-- Strict monotonicity of Narayana's cows sequence for `2 ≤ m < n`. -/
theorem narayana_strictMono_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    narayana m < narayana n := by
  induction hmn with
  | refl => exact narayana_lt_succ hm
  | @step k hmk ih =>
    exact ih.trans (narayana_lt_succ (hm.trans (Nat.le_of_lt hmk)))

/-- `narayana` is strictly monotone on `Set.Ici 2`. -/
theorem strictMonoOn_narayana_Ici_two : StrictMonoOn narayana (Set.Ici 2) :=
  fun _ hm _ _ hmn ↦ narayana_strictMono_of_two_le hm hmn

/-- The real sequence `m ↦ (narayana m : ℝ)` solves `LinearRecurrence.narayanaRec ℝ`. -/
theorem isSolution_narayanaRec_narayana :
    (LinearRecurrence.narayanaRec ℝ).IsSolution (fun m : ℕ ↦ (narayana m : ℝ)) := by
  rw [LinearRecurrence.isSolution_narayanaRec_iff]
  intro n
  exact_mod_cast narayana_add_three n

/-! ### 2. Exponential growth bounds -/

private lemma pow_le_narayana_add_two (k : ℕ) :
    Real.supergoldenRatio ^ k ≤ (narayana (k + 2) : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | j
    · simp
    · rw [show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 2 = 3 from rfl, pow_one, narayana_three,
        Nat.cast_ofNat]
      exact Real.supergoldenRatio_lt_two.le
    · rw [show (0 : ℕ) + 1 + 1 = 2 from rfl, show (2 : ℕ) + 2 = 4 from rfl, narayana_four,
        Nat.cast_ofNat]
      have hlt := Real.supergoldenRatio_lt_three_halves
      have hpos := Real.supergoldenRatio_pos
      nlinarith
    · rw [Real.supergoldenRatio_pow_add_three, show j + 3 + 2 = j + 5 from rfl,
        narayana_add_three, Nat.cast_add]
      exact add_le_add (ih (j + 2) (by omega)) (ih j (by omega))

private lemma narayana_add_one_le_pow (k : ℕ) :
    (narayana (k + 1) : ℝ) ≤ Real.supergoldenRatio ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | j
    · simp
    · rw [show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl, narayana_two,
        Nat.cast_one, pow_one]
      exact Real.one_lt_supergoldenRatio.le
    · rw [show (0 : ℕ) + 1 + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl, narayana_three,
        Nat.cast_ofNat]
      have h13 : (13 : ℝ) / 9 < Real.supergoldenRatio :=
        Real.lt_supergoldenRatio_iff.mpr (by norm_num)
      nlinarith
    · rw [show j + 3 + 1 = j + 4 from rfl, narayana_add_three, Nat.cast_add,
        Real.supergoldenRatio_pow_add_three]
      exact add_le_add (ih (j + 2) (by omega)) (ih j (by omega))

/-- Natural-exponent lower bound `Real.supergoldenRatio ^ (m - 2) ≤ narayana m` for `m ≥ 2`. -/
theorem pow_sub_two_le_narayana {m : ℕ} (hm : 2 ≤ m) :
    Real.supergoldenRatio ^ (m - 2) ≤ (narayana m : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [add_tsub_cancel_right]
  exact pow_le_narayana_add_two k

/-- Base-index lower bound `1 ≤ Real.supergoldenRatio * narayana 1` (equivalently
`Real.supergoldenRatio⁻¹ ≤ narayana 1`). -/
theorem one_le_supergoldenRatio_mul_narayana_one :
    1 ≤ Real.supergoldenRatio * (narayana 1 : ℝ) := by
  rw [narayana_one, Nat.cast_one, mul_one]
  exact Real.one_lt_supergoldenRatio.le

/-- Natural-exponent upper bound `narayana m ≤ Real.supergoldenRatio ^ (m - 1)` for `m ≥ 1`. -/
theorem narayana_le_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (narayana m : ℝ) ≤ Real.supergoldenRatio ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [add_tsub_cancel_right]
  exact narayana_add_one_le_pow k

/-- Two-sided exponential bounds `α ^ ((m : ℝ) - 2) ≤ narayana m ≤ α ^ ((m : ℝ) - 1)` for all
integers `m ≥ 1`, where `α = Real.supergoldenRatio`. -/
theorem narayana_growth_bounds {m : ℕ} (hm : 1 ≤ m) :
    Real.supergoldenRatio ^ ((m : ℝ) - 2) ≤ (narayana m : ℝ) ∧
      (narayana m : ℝ) ≤ Real.supergoldenRatio ^ ((m : ℝ) - 1) := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [Nat.cast_one, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, narayana_one,
        Nat.cast_one]
      exact (inv_lt_one_of_one_lt₀ Real.one_lt_supergoldenRatio).le
    · have hnat := pow_sub_two_le_narayana hm2
      rw [← Real.rpow_natCast, Nat.cast_sub hm2] at hnat
      norm_num at hnat
      exact hnat
  · have hnat := narayana_le_pow_sub_one hm
    rw [← Real.rpow_natCast, Nat.cast_sub hm] at hnat
    norm_num at hnat
    exact hnat

/-! ### 3. Binet coefficients, exact Binet formulas, and unshifted counterexamples -/

/-- Binet denominator rational function `C_x = 1 / (x ^ 3 + 2)` on `ℂ`. -/
@[expose] noncomputable def cNarayana (x : ℂ) : ℂ := 1 / (x ^ 3 + 2)

/-- Definitional expansion of `cNarayana`. -/
theorem cNarayana_def (x : ℂ) : cNarayana x = 1 / (x ^ 3 + 2) := rfl

/-- Complex Binet coefficient `cAlpha = 1 / (α ^ 3 + 2)` at `α = Real.supergoldenRatio`. -/
@[expose] noncomputable def cAlpha : ℂ := cNarayana Real.supergoldenRatio

/-- Definitional expansion of `cAlpha`. -/
theorem cAlpha_def : cAlpha = cNarayana Real.supergoldenRatio := rfl

/-- Complex Binet coefficient `cBeta = 1 / (β ^ 3 + 2)` at `β = Complex.supergoldenConj`. -/
@[expose] noncomputable def cBeta : ℂ := cNarayana Complex.supergoldenConj

/-- Definitional expansion of `cBeta`. -/
theorem cBeta_def : cBeta = cNarayana Complex.supergoldenConj := rfl

/-- Complex Binet coefficient `cDelta = 1 / (δ ^ 3 + 2)` at
`δ = starRingEnd ℂ Complex.supergoldenConj`. -/
@[expose] noncomputable def cDelta : ℂ := cNarayana (starRingEnd ℂ Complex.supergoldenConj)

/-- Definitional expansion of `cDelta`. -/
theorem cDelta_def : cDelta = cNarayana (starRingEnd ℂ Complex.supergoldenConj) := rfl

/-- Real Binet leading coefficient `cAlphaReal = 1 / (Real.supergoldenRatio ^ 3 + 2)`. -/
@[expose] noncomputable def cAlphaReal : ℝ := 1 / (Real.supergoldenRatio ^ 3 + 2)

/-- Definitional expansion of `cAlphaReal`. -/
theorem cAlphaReal_def : cAlphaReal = 1 / (Real.supergoldenRatio ^ 3 + 2) := rfl

/-- Lagrange-interpolation Binet coefficient `p` at `Real.supergoldenRatio`. -/
@[expose] noncomputable def pNarayana : ℂ :=
  Real.supergoldenRatio /
    ((Real.supergoldenRatio - Complex.supergoldenConj) *
      (Real.supergoldenRatio - starRingEnd ℂ Complex.supergoldenConj))

/-- Definitional expansion of `pNarayana`. -/
theorem pNarayana_def :
    pNarayana = Real.supergoldenRatio /
      ((Real.supergoldenRatio - Complex.supergoldenConj) *
        (Real.supergoldenRatio - starRingEnd ℂ Complex.supergoldenConj)) := rfl

/-- Lagrange-interpolation Binet coefficient `q` at `Complex.supergoldenConj`. -/
@[expose] noncomputable def qNarayana : ℂ :=
  Complex.supergoldenConj /
    ((Complex.supergoldenConj - Real.supergoldenRatio) *
      (Complex.supergoldenConj - starRingEnd ℂ Complex.supergoldenConj))

/-- Definitional expansion of `qNarayana`. -/
theorem qNarayana_def :
    qNarayana = Complex.supergoldenConj /
      ((Complex.supergoldenConj - Real.supergoldenRatio) *
        (Complex.supergoldenConj - starRingEnd ℂ Complex.supergoldenConj)) := rfl

/-- Lagrange-interpolation Binet coefficient `r` at
`starRingEnd ℂ Complex.supergoldenConj`. -/
@[expose] noncomputable def rNarayana : ℂ :=
  starRingEnd ℂ Complex.supergoldenConj /
    ((starRingEnd ℂ Complex.supergoldenConj - Real.supergoldenRatio) *
      (starRingEnd ℂ Complex.supergoldenConj - Complex.supergoldenConj))

/-- Definitional expansion of `rNarayana`. -/
theorem rNarayana_def :
    rNarayana = starRingEnd ℂ Complex.supergoldenConj /
      ((starRingEnd ℂ Complex.supergoldenConj - Real.supergoldenRatio) *
        (starRingEnd ℂ Complex.supergoldenConj - Complex.supergoldenConj)) := rfl

private lemma alpha_ne_beta_complex :
    (Real.supergoldenRatio : ℂ) ≠ Complex.supergoldenConj :=
  (Complex.supergoldenConj_ne_ofReal Real.supergoldenRatio).symm

private lemma alpha_ne_delta_complex :
    (Real.supergoldenRatio : ℂ) ≠ starRingEnd ℂ Complex.supergoldenConj := by
  intro h
  have hconj := congrArg (starRingEnd ℂ) h
  rw [Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
  exact alpha_ne_beta_complex hconj

private lemma beta_ne_delta_complex :
    Complex.supergoldenConj ≠ starRingEnd ℂ Complex.supergoldenConj :=
  Complex.supergoldenConj_ne_conj

private lemma factor_supergolden_complex :
    (X - C (Real.supergoldenRatio : ℂ)) * (X - C Complex.supergoldenConj) *
        (X - C (starRingEnd ℂ Complex.supergoldenConj)) =
      (X ^ 3 - X ^ 2 - 1 : ℂ[X]) := by
  have h := Polynomial.supergoldenPoly_map_complex_eq_mul_linear.symm
  simp only [Polynomial.supergoldenPoly_def, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one] at h
  exact h

private lemma root_triple_identities {x y z : ℂ}
    (hpoly : (X - C x) * (X - C y) * (X - C z) = (X ^ 3 - X ^ 2 - 1 : ℂ[X]))
    (hxy : x ≠ y) (hxz : x ≠ z) :
    x ^ 3 = x ^ 2 + 1 ∧ x + y + z = 1 ∧ x * y * z = 1 ∧
      x / ((x - y) * (x - z)) = (1 / (x ^ 3 + 2)) * x ^ 2 := by
  have hx_eval : (0 : ℂ) = x ^ 3 - x ^ 2 - 1 := by
    simpa using congrArg (Polynomial.eval x) hpoly
  have hx3 : x ^ 3 = x ^ 2 + 1 := by linear_combination -hx_eval
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx3
    norm_num at hx3
  have h0_eval : (-x) * (-y) * (-z) = -1 := by
    simpa using congrArg (Polynomial.eval 0) hpoly
  have hprod : x * y * z = 1 := by linear_combination -h0_eval
  have h1_eval : (1 - x) * (1 - y) * (1 - z) = -1 := by
    simpa using congrArg (Polynomial.eval 1) hpoly
  have hm1_eval : (-1 - x) * (-1 - y) * (-1 - z) = -3 := by
    have h := congrArg (Polynomial.eval (-1)) hpoly
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_one] at h
    norm_num at h
    exact h
  have hsum : x + y + z = 1 := by
    have h2 : -2 * (x + y + z - 1) = 0 := by
      linear_combination h1_eval + hm1_eval - 2 * h0_eval
    linear_combination -h2 / 2
  have hfac : x * ((x - y) * (x - z)) = x ^ 3 + 2 := by
    linear_combination -x ^ 2 * hsum + hprod + hx3
  have hden_ne : (x - y) * (x - z) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)
  refine ⟨hx3, hsum, hprod, ?_⟩
  rw [← hfac]
  field_simp [hx0, hden_ne]

private lemma factor_supergolden_beta :
    (X - C Complex.supergoldenConj) * (X - C (Real.supergoldenRatio : ℂ)) *
        (X - C (starRingEnd ℂ Complex.supergoldenConj)) =
      (X ^ 3 - X ^ 2 - 1 : ℂ[X]) := by
  rw [mul_comm (X - C Complex.supergoldenConj) (X - C (Real.supergoldenRatio : ℂ))]
  exact factor_supergolden_complex

/-- Algebraic identity `pNarayana = cAlpha * (Real.supergoldenRatio : ℂ) ^ 2`. -/
theorem pNarayana_eq : pNarayana = cAlpha * (Real.supergoldenRatio : ℂ) ^ 2 := by
  rw [pNarayana_def, cAlpha_def, cNarayana_def]
  exact (root_triple_identities factor_supergolden_complex
    alpha_ne_beta_complex alpha_ne_delta_complex).2.2.2

/-- Algebraic identity `qNarayana = cBeta * Complex.supergoldenConj ^ 2`. -/
theorem qNarayana_eq : qNarayana = cBeta * Complex.supergoldenConj ^ 2 := by
  rw [qNarayana_def, cBeta_def, cNarayana_def]
  exact (root_triple_identities factor_supergolden_beta
    alpha_ne_beta_complex.symm beta_ne_delta_complex).2.2.2

/-- Algebraic identity `rNarayana = cDelta * (starRingEnd ℂ Complex.supergoldenConj) ^ 2`. -/
theorem rNarayana_eq : rNarayana = cDelta * (starRingEnd ℂ Complex.supergoldenConj) ^ 2 := by
  have hpoly : (X - C (starRingEnd ℂ Complex.supergoldenConj)) *
      (X - C (Real.supergoldenRatio : ℂ)) * (X - C Complex.supergoldenConj) =
      (X ^ 3 - X ^ 2 - 1 : ℂ[X]) := by
    rw [show (X - C (starRingEnd ℂ Complex.supergoldenConj)) *
          (X - C (Real.supergoldenRatio : ℂ)) * (X - C Complex.supergoldenConj) =
        (X - C (Real.supergoldenRatio : ℂ)) * (X - C Complex.supergoldenConj) *
          (X - C (starRingEnd ℂ Complex.supergoldenConj)) by ring]
    exact factor_supergolden_complex
  rw [rNarayana_def, cDelta_def, cNarayana_def]
  exact (root_triple_identities hpoly
    alpha_ne_delta_complex.symm beta_ne_delta_complex.symm).2.2.2

private noncomputable def binetPqrSeq (k : ℕ) : ℂ :=
  pNarayana * (Real.supergoldenRatio : ℂ) ^ k +
    qNarayana * Complex.supergoldenConj ^ k +
    rNarayana * (starRingEnd ℂ Complex.supergoldenConj) ^ k

private lemma alpha_cube_complex :
    (Real.supergoldenRatio : ℂ) ^ 3 = (Real.supergoldenRatio : ℂ) ^ 2 + 1 := by
  exact_mod_cast Real.supergoldenRatio_cube

private lemma beta_cube_complex :
    Complex.supergoldenConj ^ 3 = Complex.supergoldenConj ^ 2 + 1 :=
  (root_triple_identities factor_supergolden_beta
    alpha_ne_beta_complex.symm beta_ne_delta_complex).1

private lemma delta_cube_complex :
    (starRingEnd ℂ Complex.supergoldenConj) ^ 3 =
      (starRingEnd ℂ Complex.supergoldenConj) ^ 2 + 1 := by
  simpa only [map_pow, map_add, map_one] using congrArg (starRingEnd ℂ) beta_cube_complex

private lemma binetPqrSeq_mul_denom (k : ℕ) :
    binetPqrSeq k *
        (((Real.supergoldenRatio : ℂ) - Complex.supergoldenConj) *
          ((Real.supergoldenRatio : ℂ) - starRingEnd ℂ Complex.supergoldenConj) *
          (Complex.supergoldenConj - starRingEnd ℂ Complex.supergoldenConj)) =
      (Real.supergoldenRatio : ℂ) ^ (k + 1) *
          (Complex.supergoldenConj - starRingEnd ℂ Complex.supergoldenConj) -
        Complex.supergoldenConj ^ (k + 1) *
          ((Real.supergoldenRatio : ℂ) - starRingEnd ℂ Complex.supergoldenConj) +
        (starRingEnd ℂ Complex.supergoldenConj) ^ (k + 1) *
          ((Real.supergoldenRatio : ℂ) - Complex.supergoldenConj) := by
  rw [binetPqrSeq, pNarayana_def, qNarayana_def, rNarayana_def]
  set α : ℂ := (Real.supergoldenRatio : ℂ)
  set β : ℂ := Complex.supergoldenConj
  set δ : ℂ := starRingEnd ℂ Complex.supergoldenConj
  have hαβ : α - β ≠ 0 := sub_ne_zero.mpr alpha_ne_beta_complex
  have hαδ : α - δ ≠ 0 := sub_ne_zero.mpr alpha_ne_delta_complex
  have hβδ : β - δ ≠ 0 := sub_ne_zero.mpr beta_ne_delta_complex
  rw [show β - α = -(α - β) by ring, show δ - α = -(α - δ) by ring,
    show δ - β = -(β - δ) by ring]
  field_simp [hαβ, hαδ, hβδ]
  ring

private lemma binetPqrSeq_denom_ne_zero :
    ((Real.supergoldenRatio : ℂ) - Complex.supergoldenConj) *
      ((Real.supergoldenRatio : ℂ) - starRingEnd ℂ Complex.supergoldenConj) *
      (Complex.supergoldenConj - starRingEnd ℂ Complex.supergoldenConj) ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr alpha_ne_beta_complex)
      (sub_ne_zero.mpr alpha_ne_delta_complex))
    (sub_ne_zero.mpr beta_ne_delta_complex)

private lemma binetPqrSeq_zero : binetPqrSeq 0 = 0 := by
  have h := binetPqrSeq_mul_denom 0
  rw [zero_add, pow_one, pow_one, pow_one, show (Real.supergoldenRatio : ℂ) *
      (Complex.supergoldenConj - starRingEnd ℂ Complex.supergoldenConj) -
    Complex.supergoldenConj *
      ((Real.supergoldenRatio : ℂ) - starRingEnd ℂ Complex.supergoldenConj) +
    starRingEnd ℂ Complex.supergoldenConj *
      ((Real.supergoldenRatio : ℂ) - Complex.supergoldenConj) = 0 by ring, mul_eq_zero] at h
  exact h.resolve_right binetPqrSeq_denom_ne_zero

private lemma binetPqrSeq_one : binetPqrSeq 1 = 1 := by
  have h := binetPqrSeq_mul_denom 1
  have hnum : (Real.supergoldenRatio : ℂ) ^ 2 *
        (Complex.supergoldenConj - starRingEnd ℂ Complex.supergoldenConj) -
      Complex.supergoldenConj ^ 2 *
        ((Real.supergoldenRatio : ℂ) - starRingEnd ℂ Complex.supergoldenConj) +
      (starRingEnd ℂ Complex.supergoldenConj) ^ 2 *
        ((Real.supergoldenRatio : ℂ) - Complex.supergoldenConj) =
      ((Real.supergoldenRatio : ℂ) - Complex.supergoldenConj) *
        ((Real.supergoldenRatio : ℂ) - starRingEnd ℂ Complex.supergoldenConj) *
        (Complex.supergoldenConj - starRingEnd ℂ Complex.supergoldenConj) := by ring
  exact mul_right_cancel₀ binetPqrSeq_denom_ne_zero (by simpa [hnum] using h)

private lemma binetPqrSeq_two : binetPqrSeq 2 = 1 := by
  have h := binetPqrSeq_mul_denom 2
  set α : ℂ := (Real.supergoldenRatio : ℂ)
  set β : ℂ := Complex.supergoldenConj
  set δ : ℂ := starRingEnd ℂ Complex.supergoldenConj
  have hnum : α ^ 3 * (β - δ) - β ^ 3 * (α - δ) + δ ^ 3 * (α - β) =
      (α - β) * (α - δ) * (β - δ) := by
    linear_combination (β - δ) * alpha_cube_complex - (α - δ) * beta_cube_complex +
      (α - β) * delta_cube_complex
  exact mul_right_cancel₀ binetPqrSeq_denom_ne_zero (by simpa [hnum] using h)

private lemma binetPqrSeq_add_three (k : ℕ) :
    binetPqrSeq (k + 3) = binetPqrSeq (k + 2) + binetPqrSeq k := by
  simp only [binetPqrSeq]
  linear_combination pNarayana * (Real.supergoldenRatio : ℂ) ^ k * alpha_cube_complex +
    qNarayana * Complex.supergoldenConj ^ k * beta_cube_complex +
    rNarayana * (starRingEnd ℂ Complex.supergoldenConj) ^ k * delta_cube_complex

private lemma binetPqrSeq_three : binetPqrSeq 3 = 1 := by
  rw [show (3 : ℕ) = 0 + 3 from rfl, binetPqrSeq_add_three, binetPqrSeq_two, binetPqrSeq_zero,
    add_zero]

/-- Exact Binet formula for Narayana's cows sequence in `(p, q, r)` form (shifted by `+1`
relative to `N_0 = N_1 = N_2 = 1`). -/
theorem narayana_binet_pqr (m : ℕ) :
    (narayana m : ℂ) =
      pNarayana * (Real.supergoldenRatio : ℂ) ^ (m + 1) +
        qNarayana * Complex.supergoldenConj ^ (m + 1) +
        rNarayana * (starRingEnd ℂ Complex.supergoldenConj) ^ (m + 1) := by
  change (narayana m : ℂ) = binetPqrSeq (m + 1)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | k
    · simp [binetPqrSeq_one]
    · simp [binetPqrSeq_two]
    · simp [binetPqrSeq_three]
    · rw [narayana_add_three, Nat.cast_add, ih (k + 2) (by omega), ih k (by omega)]
      rw [show k + 2 + 1 = k + 3 from rfl, show k + 3 + 1 = (k + 1) + 3 from rfl,
        binetPqrSeq_add_three (k + 1), show k + 1 + 2 = k + 3 from rfl]

/-- Exact complex Binet formula for Narayana's cows sequence:
`N_m = C_α α ^ (m + 3) + C_β β ^ (m + 3) + C_δ δ ^ (m + 3)` for all `m : ℕ`. -/
theorem narayana_binet_complex (m : ℕ) :
    (narayana m : ℂ) =
      cAlpha * (Real.supergoldenRatio : ℂ) ^ (m + 3) +
        cBeta * Complex.supergoldenConj ^ (m + 3) +
        cDelta * (starRingEnd ℂ Complex.supergoldenConj) ^ (m + 3) := by
  rw [narayana_binet_pqr m, pNarayana_eq, qNarayana_eq, rNarayana_eq]
  simp only [mul_assoc, ← pow_add]
  rw [show 2 + (m + 1) = m + 3 from by omega]

private lemma cAlpha_eq_ofReal : cAlpha = (cAlphaReal : ℂ) := by
  rw [cAlpha_def, cNarayana_def, cAlphaReal_def]
  push_cast
  rfl

/-- Exact real Binet formula for Narayana's cows sequence:
`N_m = cAlphaReal * α ^ (m + 3) + Re(C_β β ^ (m + 3) + C_δ δ ^ (m + 3))` for all `m : ℕ`. -/
theorem narayana_binet_real (m : ℕ) :
    (narayana m : ℝ) =
      cAlphaReal * Real.supergoldenRatio ^ (m + 3) +
        (cBeta * Complex.supergoldenConj ^ (m + 3) +
          cDelta * (starRingEnd ℂ Complex.supergoldenConj) ^ (m + 3)).re := by
  have h := congrArg Complex.re (narayana_binet_complex m)
  rw [Complex.natCast_re, add_assoc, Complex.add_re, cAlpha_eq_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h
  exact h

/-- Relation between `Real.supergoldenCoeff` of `(narayana · : ℝ)` and `cAlphaReal`:
`Real.supergoldenCoeff (fun m : ℕ ↦ (narayana m : ℝ)) = cAlphaReal * Real.supergoldenRatio ^ 3`. -/
theorem supergoldenCoeff_narayana :
    Real.supergoldenCoeff (fun m : ℕ ↦ (narayana m : ℝ)) =
      cAlphaReal * Real.supergoldenRatio ^ 3 := by
  rw [Real.supergoldenCoeff_def, cAlphaReal_def]
  simp only [narayana_zero, narayana_one, narayana_two, Nat.cast_one, mul_one]
  have hpos : (0 : ℝ) < 3 * Real.supergoldenRatio ^ 2 - 2 * Real.supergoldenRatio := by
    nlinarith [Real.one_lt_supergoldenRatio]
  have hden : Real.supergoldenRatio ^ 3 + 2 ≠ 0 := by positivity [Real.supergoldenRatio_pos]
  rw [one_div_mul_eq_div, div_eq_div_iff hpos.ne' hden]
  linear_combination -2 * Real.supergoldenRatio ^ 2 * Real.supergoldenRatio_cube

/-- Erratum counterexample at `m = 0` for the unshifted `(p, q, r)` Binet expression:
`p α ^ 0 + q β ^ 0 + r δ ^ 0 = 0`. -/
theorem narayana_binet_pqr_unshifted_zero :
    pNarayana * (Real.supergoldenRatio : ℂ) ^ 0 +
      qNarayana * Complex.supergoldenConj ^ 0 +
      rNarayana * (starRingEnd ℂ Complex.supergoldenConj) ^ 0 = 0 := by
  change binetPqrSeq 0 = 0
  exact binetPqrSeq_zero

/-- Erratum counterexample at `m = 0`: the unshifted `(p, q, r)` expression does not equal
`narayana 0 = 1`. -/
theorem narayana_binet_pqr_unshifted_ne_zero :
    pNarayana * (Real.supergoldenRatio : ℂ) ^ 0 +
      qNarayana * Complex.supergoldenConj ^ 0 +
      rNarayana * (starRingEnd ℂ Complex.supergoldenConj) ^ 0 ≠ (narayana 0 : ℂ) := by
  rw [narayana_binet_pqr_unshifted_zero, narayana_zero, Nat.cast_one]
  exact zero_ne_one

/-- Erratum counterexample at `m = 0` for the unshifted `(C_α, C_β, C_δ)` Binet expression:
`C_α α ^ 2 + C_β β ^ 2 + C_δ δ ^ 2 = 0`. -/
theorem narayana_binet_complex_unshifted_zero :
    cAlpha * (Real.supergoldenRatio : ℂ) ^ 2 +
      cBeta * Complex.supergoldenConj ^ 2 +
      cDelta * (starRingEnd ℂ Complex.supergoldenConj) ^ 2 = 0 := by
  rw [← pNarayana_eq, ← qNarayana_eq, ← rNarayana_eq]
  simpa only [pow_zero, mul_one] using narayana_binet_pqr_unshifted_zero

/-- Erratum counterexample at `m = 0`: the unshifted `(C_α, C_β, C_δ)` expression does not
equal `narayana 0 = 1`. -/
theorem narayana_binet_complex_unshifted_ne_zero :
    cAlpha * (Real.supergoldenRatio : ℂ) ^ 2 +
      cBeta * Complex.supergoldenConj ^ 2 +
      cDelta * (starRingEnd ℂ Complex.supergoldenConj) ^ 2 ≠ (narayana 0 : ℂ) := by
  rw [narayana_binet_complex_unshifted_zero, narayana_zero, Nat.cast_one]
  exact zero_ne_one

/-! ### 4. Subdominant conjugate error bounds and sharp bounds on `cAlphaReal` -/

private lemma cDelta_eq_conj_cBeta : cDelta = starRingEnd ℂ cBeta := by
  rw [cDelta_def, cBeta_def, cNarayana_def, cNarayana_def]
  simp only [map_div₀, map_one, map_add, map_pow, map_ofNat]

/-- The conjugate Binet coefficients `cDelta` and `cBeta` have equal modulus. -/
theorem norm_cDelta : ‖cDelta‖ = ‖cBeta‖ := by
  rw [cDelta_eq_conj_cBeta, Complex.norm_conj]

private lemma prod_cube_add_two_complex :
    ((Real.supergoldenRatio : ℂ) ^ 3 + 2) *
      (Complex.supergoldenConj ^ 3 + 2) *
      ((starRingEnd ℂ Complex.supergoldenConj) ^ 3 + 2) = 31 := by
  have h1 := root_triple_identities factor_supergolden_complex
    alpha_ne_beta_complex alpha_ne_delta_complex
  rw [alpha_cube_complex, beta_cube_complex, delta_cube_complex]
  set α : ℂ := (Real.supergoldenRatio : ℂ)
  set β : ℂ := Complex.supergoldenConj
  set δ : ℂ := starRingEnd ℂ Complex.supergoldenConj
  have hsum : α + β + δ = 1 := h1.2.1
  have hprod : α * β * δ = 1 := h1.2.2.1
  have hpair : α * β + β * δ + δ * α = 0 := by
    have hev : (1 - α) * (1 - β) * (1 - δ) = -1 := by
      simpa using congrArg (Polynomial.eval 1) factor_supergolden_complex
    linear_combination hev + hsum + hprod
  calc (α ^ 2 + 1 + 2) * (β ^ 2 + 1 + 2) * (δ ^ 2 + 1 + 2)
      = (α * β * δ) ^ 2 +
          3 * ((α * β + β * δ + δ * α) ^ 2 - 2 * (α + β + δ) * (α * β * δ)) +
          9 * ((α + β + δ) ^ 2 - 2 * (α * β + β * δ + δ * α)) + 27 := by ring
    _ = 31 := by rw [hsum, hpair, hprod]; norm_num

/-- Product of the three Binet coefficients: `cAlpha * cBeta * cDelta = 1 / 31`. -/
theorem cAlpha_mul_cBeta_mul_cDelta : cAlpha * cBeta * cDelta = 1 / 31 := by
  rw [cAlpha_def, cBeta_def, cDelta_def, cNarayana_def, cNarayana_def, cNarayana_def,
    div_mul_div_comm, div_mul_div_comm, mul_one, mul_one, prod_cube_add_two_complex]

/-- Exact squared modulus of `Complex.supergoldenConj ^ 3 + 2`:
`Complex.normSq (Complex.supergoldenConj ^ 3 + 2) = 31 / (Real.supergoldenRatio ^ 3 + 2)`. -/
theorem normSq_supergoldenConj_cube_add_two :
    Complex.normSq (Complex.supergoldenConj ^ 3 + 2) =
      31 / (Real.supergoldenRatio ^ 3 + 2) := by
  have hprod := prod_cube_add_two_complex
  have hconj : (starRingEnd ℂ Complex.supergoldenConj) ^ 3 + 2 =
      starRingEnd ℂ (Complex.supergoldenConj ^ 3 + 2) := by
    simp only [map_add, map_pow, map_ofNat]
  rw [hconj, mul_assoc, Complex.mul_conj] at hprod
  have hreal : ((Real.supergoldenRatio ^ 3 + 2) *
      Complex.normSq (Complex.supergoldenConj ^ 3 + 2) : ℝ) = 31 := by exact_mod_cast hprod
  have hpos : (0 : ℝ) < Real.supergoldenRatio ^ 3 + 2 := by positivity [Real.supergoldenRatio_pos]
  exact eq_div_of_mul_eq hpos.ne' (by linarith)

/-- Exact modulus of `Complex.supergoldenConj ^ 3 + 2`. -/
theorem norm_supergoldenConj_cube_add_two :
    ‖Complex.supergoldenConj ^ 3 + 2‖ = √(31 / (Real.supergoldenRatio ^ 3 + 2)) := by
  have hsq : ‖Complex.supergoldenConj ^ 3 + 2‖ ^ 2 = 31 / (Real.supergoldenRatio ^ 3 + 2) := by
    rw [← Complex.normSq_eq_norm_sq, normSq_supergoldenConj_cube_add_two]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Lower bound `2 < ‖Complex.supergoldenConj ^ 3 + 2‖`. -/
theorem two_lt_norm_supergoldenConj_cube_add_two :
    2 < ‖Complex.supergoldenConj ^ 3 + 2‖ := by
  have hpos : 0 < Real.supergoldenRatio ^ 3 + 2 := by positivity [Real.supergoldenRatio_pos]
  have hcube : Real.supergoldenRatio ^ 3 < (3 / 2) ^ 3 :=
    pow_lt_pow_left₀ Real.supergoldenRatio_lt_three_halves
      Real.supergoldenRatio_pos.le (by norm_num)
  have hlt : Real.supergoldenRatio ^ 3 + 2 < 43 / 8 := by linarith
  have hsq : 4 < ‖Complex.supergoldenConj ^ 3 + 2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_supergoldenConj_cube_add_two, lt_div_iff₀ hpos]
    linarith
  nlinarith [norm_nonneg (Complex.supergoldenConj ^ 3 + 2)]

/-- Exact modulus of the conjugate Binet coefficient `cBeta`:
`‖cBeta‖ = √((Real.supergoldenRatio ^ 3 + 2) / 31)`. -/
theorem norm_cBeta : ‖cBeta‖ = √((Real.supergoldenRatio ^ 3 + 2) / 31) := by
  rw [cBeta_def, cNarayana_def, norm_div, norm_one, norm_supergoldenConj_cube_add_two,
    one_div, ← Real.sqrt_inv, inv_div]

/-- Upper bound `‖cBeta‖ < 1 / 2`. -/
theorem norm_cBeta_lt_half : ‖cBeta‖ < 1 / 2 := by
  rw [cBeta_def, cNarayana_def, norm_div, norm_one, one_div]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith [two_lt_norm_supergoldenConj_cube_add_two])

/-- Subdominant conjugate remainder bound `< 1 / 2` for all `m : ℕ`:
`‖cBeta * β ^ (m + 3) + cDelta * δ ^ (m + 3)‖ < 1 / 2`. -/
theorem norm_narayana_subdominant_lt_half (m : ℕ) :
    ‖cBeta * Complex.supergoldenConj ^ (m + 3) +
        cDelta * (starRingEnd ℂ Complex.supergoldenConj) ^ (m + 3)‖ < 1 / 2 := by
  set β : ℂ := Complex.supergoldenConj
  set δ : ℂ := starRingEnd ℂ Complex.supergoldenConj
  have hβ_lt : ‖β‖ < 1 := Complex.norm_supergoldenConj_lt_one
  have hβ_nn : 0 ≤ ‖β‖ := norm_nonneg β
  have hpow_le : ‖β‖ ^ (m + 3) ≤ ‖β‖ ^ 3 := by
    rw [add_comm m 3, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hβ_nn 3) (pow_le_one₀ hβ_nn hβ_lt.le)
  have htri : ‖cBeta * β ^ (m + 3) + cDelta * δ ^ (m + 3)‖ ≤ 2 * ‖cBeta‖ * ‖β‖ ^ 3 := by
    calc ‖cBeta * β ^ (m + 3) + cDelta * δ ^ (m + 3)‖
        ≤ ‖cBeta * β ^ (m + 3)‖ + ‖cDelta * δ ^ (m + 3)‖ := norm_add_le _ _
      _ = 2 * ‖cBeta‖ * ‖β‖ ^ (m + 3) := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_cDelta, Complex.norm_conj]; ring
      _ ≤ 2 * ‖cBeta‖ * ‖β‖ ^ 3 := by gcongr
  set S : ℝ := 2 * ‖cBeta‖ * ‖β‖ ^ 3
  have hS_nn : 0 ≤ S := by positivity
  have hα_pos : 0 < Real.supergoldenRatio := Real.supergoldenRatio_pos
  have hcBeta_sq : ‖cBeta‖ ^ 2 = (Real.supergoldenRatio ^ 3 + 2) / 31 := by
    rw [norm_cBeta, Real.sq_sqrt (by positivity)]
  have hβ_sq : ‖β‖ ^ 2 = Real.supergoldenRatio⁻¹ := by
    rw [Complex.norm_supergoldenConj, div_pow, one_pow, Real.sq_sqrt hα_pos.le, one_div]
  have hS_sq : S ^ 2 < 1 / 4 := by
    calc S ^ 2 = 4 * ‖cBeta‖ ^ 2 * (‖β‖ ^ 2) ^ 3 := by ring
      _ = 4 * (Real.supergoldenRatio ^ 3 + 2) / (31 * Real.supergoldenRatio ^ 3) := by
          rw [hcBeta_sq, hβ_sq]; ring
      _ < 1 / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hcube : ((7 : ℝ) / 5) ^ 3 < Real.supergoldenRatio ^ 3 :=
            pow_lt_pow_left₀ Real.seven_fifths_lt_supergoldenRatio (by norm_num) (by norm_num)
          linarith
  have hS_lt : S < 1 / 2 := by nlinarith
  exact htri.trans_lt hS_lt

/-- Subdominant conjugate remainder bound `< 1 / 2` in `(m + 2)`-exponent form for `m ≥ 1`. -/
theorem norm_narayana_subdominant_add_two_lt_half {m : ℕ} (hm : 1 ≤ m) :
    ‖cBeta * Complex.supergoldenConj ^ (m + 2) +
        cDelta * (starRingEnd ℂ Complex.supergoldenConj) ^ (m + 2)‖ < 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show k + 1 + 2 = k + 3 from rfl]
  exact norm_narayana_subdominant_lt_half k

/-- Binet approximation error bound `|(narayana m : ℝ) - cAlphaReal * α ^ (m + 3)| < 1 / 2`
for all `m : ℕ`. -/
theorem abs_sub_cAlphaReal_mul_pow_lt_half (m : ℕ) :
    |(narayana m : ℝ) - cAlphaReal * Real.supergoldenRatio ^ (m + 3)| < 1 / 2 := by
  have hsub : (narayana m : ℝ) - cAlphaReal * Real.supergoldenRatio ^ (m + 3) =
      (cBeta * Complex.supergoldenConj ^ (m + 3) +
        cDelta * (starRingEnd ℂ Complex.supergoldenConj) ^ (m + 3)).re := by
    linarith [narayana_binet_real m]
  rw [hsub]
  exact (Complex.abs_re_le_norm _).trans_lt (norm_narayana_subdominant_lt_half m)

private lemma cAlphaReal_eq_inv_sq_add_three :
    cAlphaReal = 1 / (Real.supergoldenRatio ^ 2 + 3) := by
  rw [cAlphaReal_def, Real.supergoldenRatio_cube]; ring

/-- Sharp rational lower bound `4 / 21 < cAlphaReal`. -/
theorem four_div_twentyone_lt_cAlphaReal : (4 : ℝ) / 21 < cAlphaReal := by
  rw [cAlphaReal_eq_inv_sq_add_three, one_div]
  have h32 := Real.supergoldenRatio_lt_three_halves
  have h0 := Real.supergoldenRatio_pos
  have hinv := (inv_lt_inv₀ (by norm_num) (by positivity)).mpr (by nlinarith :
    Real.supergoldenRatio ^ 2 + 3 < 21 / 4)
  linarith

/-- Sharp rational upper bound `cAlphaReal < 25 / 124`. -/
theorem cAlphaReal_lt_twentyfive_div_124 : cAlphaReal < 25 / 124 := by
  rw [cAlphaReal_eq_inv_sq_add_three, one_div]
  have h75 := Real.seven_fifths_lt_supergoldenRatio
  have hinv := (inv_lt_inv₀ (by positivity) (by norm_num)).mpr (by nlinarith :
    (124 : ℝ) / 25 < Real.supergoldenRatio ^ 2 + 3)
  linarith

/-- Rational lower bound `1 / 6 < cAlphaReal`. -/
theorem one_sixth_lt_cAlphaReal : (1 : ℝ) / 6 < cAlphaReal := by
  linarith [four_div_twentyone_lt_cAlphaReal]

/-- Rational upper bound `cAlphaReal < 1 / 5` (via `13 / 9 < Real.supergoldenRatio`). -/
theorem cAlphaReal_lt_one_fifth : cAlphaReal < 1 / 5 := by
  rw [cAlphaReal_eq_inv_sq_add_three, one_div]
  have h13 : (13 : ℝ) / 9 < Real.supergoldenRatio :=
    Real.lt_supergoldenRatio_iff.mpr (by norm_num)
  have hinv := (inv_lt_inv₀ (by positivity) (by norm_num)).mpr (by nlinarith :
    (5 : ℝ) < Real.supergoldenRatio ^ 2 + 3)
  linarith

/-! ### 5. Minimal polynomial, Mahler measure, and logarithmic height of `cAlphaReal` -/

/-- The monic integer cubic `X ^ 3 - 10 * X ^ 2 + 31 * X - 31`, which is the minimal polynomial
of `cAlphaReal⁻¹ = Real.supergoldenRatio ^ 3 + 2`. -/
@[expose] noncomputable def cAlphaInvPoly : ℤ[X] :=
  X ^ 3 - 10 * X ^ 2 + 31 * X - 31

/-- Definitional expansion of `cAlphaInvPoly`. -/
theorem cAlphaInvPoly_def : cAlphaInvPoly = X ^ 3 - 10 * X ^ 2 + 31 * X - 31 := rfl

private lemma monic_cAlphaInvPoly : cAlphaInvPoly.Monic := by
  rw [cAlphaInvPoly_def]; monicity!

private lemma natDegree_cAlphaInvPoly : cAlphaInvPoly.natDegree = 3 := by
  rw [cAlphaInvPoly_def]; compute_degree!

private lemma cAlphaReal_inv_eq : cAlphaReal⁻¹ = Real.supergoldenRatio ^ 3 + 2 := by
  rw [cAlphaReal_def, one_div, inv_inv]

private lemma cAlphaReal_inv_sub_three : cAlphaReal⁻¹ - 3 = Real.supergoldenRatio ^ 2 := by
  rw [cAlphaReal_inv_eq, Real.supergoldenRatio_cube]; ring

private lemma cAlphaReal_inv_sub_two : cAlphaReal⁻¹ - 2 = Real.supergoldenRatio ^ 3 := by
  rw [cAlphaReal_inv_eq]; ring

/-- `cAlphaReal⁻¹` is a root of `cAlphaInvPoly`. -/
theorem aeval_cAlphaReal_inv_cAlphaInvPoly :
    Polynomial.aeval cAlphaReal⁻¹ cAlphaInvPoly = 0 := by
  rw [cAlphaInvPoly_def]
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
  calc cAlphaReal⁻¹ ^ 3 - 10 * cAlphaReal⁻¹ ^ 2 + 31 * cAlphaReal⁻¹ - 31
      = (cAlphaReal⁻¹ - 3) ^ 3 - (cAlphaReal⁻¹ - 2) ^ 2 := by ring
    _ = (Real.supergoldenRatio ^ 2) ^ 3 - (Real.supergoldenRatio ^ 3) ^ 2 := by
        rw [cAlphaReal_inv_sub_three, cAlphaReal_inv_sub_two]
    _ = 0 := by ring

private lemma isIntegral_cAlphaReal_inv : IsIntegral ℤ cAlphaReal⁻¹ :=
  ⟨cAlphaInvPoly, monic_cAlphaInvPoly, aeval_cAlphaReal_inv_cAlphaInvPoly⟩

/-- Minimal polynomial of `cAlphaReal⁻¹` over `ℚ`:
`minpoly ℚ cAlphaReal⁻¹ = cAlphaInvPoly.map (Int.castRingHom ℚ)`. -/
theorem minpoly_rat_cAlphaReal_inv :
    minpoly ℚ cAlphaReal⁻¹ = cAlphaInvPoly.map (Int.castRingHom ℚ) := by
  have hint_inv : IsIntegral ℚ cAlphaReal⁻¹ := isIntegral_cAlphaReal_inv.tower_top
  have hint_α : IsIntegral ℚ Real.supergoldenRatio :=
    Real.isIntegral_supergoldenRatio.tower_top
  have hα_eq : Real.supergoldenRatio = (cAlphaReal⁻¹ - 2) / (cAlphaReal⁻¹ - 3) := by
    rw [cAlphaReal_inv_sub_two, cAlphaReal_inv_sub_three, pow_succ,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 Real.supergoldenRatio_ne_zero)]
  have hmem : Real.supergoldenRatio ∈ ℚ⟮cAlphaReal⁻¹⟯ := by
    rw [hα_eq]
    exact div_mem
      (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ cAlphaReal⁻¹)
        (IntermediateField.algebraMap_mem _ 2))
      (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ cAlphaReal⁻¹)
        (IntermediateField.algebraMap_mem _ 3))
  have hle_field : ℚ⟮Real.supergoldenRatio⟯ ≤ ℚ⟮cAlphaReal⁻¹⟯ :=
    IntermediateField.adjoin_simple_le_iff.mpr hmem
  have hfd : FiniteDimensional ℚ ℚ⟮cAlphaReal⁻¹⟯ :=
    IntermediateField.adjoin.finiteDimensional hint_inv
  have hfin_le : Module.finrank ℚ ℚ⟮Real.supergoldenRatio⟯ ≤
      Module.finrank ℚ ℚ⟮cAlphaReal⁻¹⟯ :=
    Submodule.finrank_mono (show ℚ⟮Real.supergoldenRatio⟯.toSubalgebra.toSubmodule ≤
      ℚ⟮cAlphaReal⁻¹⟯.toSubalgebra.toSubmodule from hle_field)
  rw [IntermediateField.adjoin.finrank hint_α, Real.minpoly_rat_supergoldenRatio,
    Polynomial.monic_supergoldenPoly.natDegree_map, Polynomial.natDegree_supergoldenPoly,
    IntermediateField.adjoin.finrank hint_inv] at hfin_le
  have hdvd : minpoly ℚ cAlphaReal⁻¹ ∣ cAlphaInvPoly.map (Int.castRingHom ℚ) :=
    minpoly.dvd ℚ cAlphaReal⁻¹ (by
      rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact aeval_cAlphaReal_inv_cAlphaInvPoly)
  have hmon_map : (cAlphaInvPoly.map (Int.castRingHom ℚ)).Monic :=
    monic_cAlphaInvPoly.map (Int.castRingHom ℚ)
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hint_inv) hmon_map hdvd (by
      rw [monic_cAlphaInvPoly.natDegree_map, natDegree_cAlphaInvPoly]; exact hfin_le)).symm

/-- Irreducibility over `ℚ` of `cAlphaInvPoly.map (Int.castRingHom ℚ)`. -/
theorem irreducible_cAlphaInvPoly_rat :
    Irreducible (cAlphaInvPoly.map (Int.castRingHom ℚ)) :=
  minpoly_rat_cAlphaReal_inv ▸ minpoly.irreducible isIntegral_cAlphaReal_inv.tower_top

/-- Minimal polynomial of `cAlphaReal⁻¹` over `ℤ` is `cAlphaInvPoly`. -/
theorem minpoly_int_cAlphaReal_inv : minpoly ℤ cAlphaReal⁻¹ = cAlphaInvPoly :=
  minpoly_int_eq_of_irreducible_rat monic_cAlphaInvPoly irreducible_cAlphaInvPoly_rat
    aeval_cAlphaReal_inv_cAlphaInvPoly

/-- Every complex root `z : ℂ` of `cAlphaInvPoly` lies strictly outside the closed unit disk
(`1 < ‖z‖`). -/
theorem one_lt_norm_of_aeval_cAlphaInvPoly_eq_zero {z : ℂ}
    (hz : Polynomial.aeval z cAlphaInvPoly = 0) : 1 < ‖z‖ := by
  by_contra! hle
  rw [cAlphaInvPoly_def] at hz
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat] at hz
  have h1 : (31 : ℂ) * (1 - z) = z ^ 2 * (z - 10) := by linear_combination -hz
  have hnorm1 : 31 * ‖1 - z‖ ≤ 11 := by
    calc 31 * ‖1 - z‖
        = ‖(31 : ℂ) * (1 - z)‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ = ‖z ^ 2 * (z - 10)‖ := by rw [h1]
      _ = ‖z‖ ^ 2 * ‖z - 10‖ := by rw [norm_mul, norm_pow]
      _ ≤ 1 ^ 2 * (‖z‖ + ‖(10 : ℂ)‖) := by gcongr; exact norm_sub_le z 10
      _ ≤ 1 ^ 2 * (1 + 10) := by rw [Complex.norm_ofNat]; gcongr
      _ = 11 := by norm_num
  have hlt : ‖1 - z‖ < 1 / 2 := by linarith
  have h2 : (1 - z) ^ 3 + 7 * (1 - z) ^ 2 + 14 * (1 - z) + 9 = 0 := by linear_combination -hz
  have h9 : (9 : ℝ) = ‖(1 - z) ^ 3 + 7 * (1 - z) ^ 2 + 14 * (1 - z)‖ := by
    rw [show (1 - z) ^ 3 + 7 * (1 - z) ^ 2 + 14 * (1 - z) = (-9 : ℂ) by
      linear_combination h2, norm_neg, Complex.norm_ofNat]
  have hnn : 0 ≤ ‖1 - z‖ := norm_nonneg _
  have hp3 : ‖1 - z‖ ^ 3 < (1 / 2) ^ 3 := pow_lt_pow_left₀ hlt hnn (by norm_num)
  have hp2 : ‖1 - z‖ ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hlt hnn (by norm_num)
  have hbound : ‖(1 - z) ^ 3 + 7 * (1 - z) ^ 2 + 14 * (1 - z)‖ < 9 := by
    calc ‖(1 - z) ^ 3 + 7 * (1 - z) ^ 2 + 14 * (1 - z)‖
        ≤ ‖(1 - z) ^ 3 + 7 * (1 - z) ^ 2‖ + ‖14 * (1 - z)‖ := norm_add_le _ _
      _ ≤ (‖(1 - z) ^ 3‖ + ‖7 * (1 - z) ^ 2‖) + ‖14 * (1 - z)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖1 - z‖ ^ 3 + 7 * ‖1 - z‖ ^ 2 + 14 * ‖1 - z‖ := by
          rw [norm_pow, norm_mul, Complex.norm_ofNat, norm_pow, norm_mul, Complex.norm_ofNat]
      _ < (1 / 2) ^ 3 + 7 * (1 / 2) ^ 2 + 14 * (1 / 2) := by linarith
      _ < 9 := by norm_num
  linarith

private lemma multiset_prod_norm (s : Multiset ℂ) : (s.map norm).prod = ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma eval_zero_multiset_prod (s : Multiset ℂ) :
    (s.map fun z ↦ Polynomial.X - Polynomial.C z).prod.eval 0 = (s.map fun z ↦ -z).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- The Mahler measure of `cAlphaReal⁻¹` equals `31`. -/
theorem mahlerMeasure_cAlphaReal_inv : TauCeti.mahlerMeasure cAlphaReal⁻¹ = 31 := by
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod,
    TauCeti.primitiveMinpoly_eq_minpoly_int isIntegral_cAlphaReal_inv,
    minpoly_int_cAlphaReal_inv, monic_cAlphaInvPoly.leadingCoeff, Int.cast_one, one_mul]
  set roots := (minpoly ℚ cAlphaReal⁻¹).aroots ℂ
  have hmax : (roots.map fun z ↦ max 1 ‖z‖).prod = (roots.map fun z ↦ ‖z‖).prod := by
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun z hz ↦ ?_)
    have hroot : Polynomial.aeval z cAlphaInvPoly = 0 := by
      have haev := (Polynomial.mem_aroots.mp hz).2
      rwa [minpoly_rat_cAlphaReal_inv, ← algebraMap_int_eq, aeval_map_algebraMap] at haev
    exact max_eq_right (one_lt_norm_of_aeval_cAlphaInvPoly_eq_zero hroot).le
  rw [hmax, multiset_prod_norm]
  have hmon : ((minpoly ℚ cAlphaReal⁻¹).map (algebraMap ℚ ℂ)).Monic :=
    (minpoly.monic isIntegral_cAlphaReal_inv.tower_top).map _
  have hsplit : ((minpoly ℚ cAlphaReal⁻¹).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hprod_eq : (minpoly ℚ cAlphaReal⁻¹).map (algebraMap ℚ ℂ) =
      (roots.map fun z ↦ Polynomial.X - Polynomial.C z).prod :=
    hsplit.eq_prod_roots_of_monic hmon
  have heval0 : ((minpoly ℚ cAlphaReal⁻¹).map (algebraMap ℚ ℂ)).eval 0 =
      (roots.map fun z ↦ -z).prod := by
    rw [← eval_zero_multiset_prod]; exact congrArg (Polynomial.eval 0) hprod_eq
  have hlhs0 : ((minpoly ℚ cAlphaReal⁻¹).map (algebraMap ℚ ℂ)).eval 0 = -31 := by
    rw [minpoly_rat_cAlphaReal_inv, Polynomial.map_map]
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hcomp, cAlphaInvPoly_def]; simp
  have hnorm_neg : ‖(roots.map fun z ↦ -z).prod‖ = ‖roots.prod‖ := by
    rw [← multiset_prod_norm, Multiset.map_map]; simp_rw [Function.comp_def, norm_neg]
    exact multiset_prod_norm roots
  rw [← hnorm_neg, ← heval0, hlhs0, norm_neg, Complex.norm_ofNat]

/-- Exact absolute logarithmic height of the leading Binet coefficient:
`NumberField.absLogHeight₁ cAlphaReal = Real.log 31 / 3`. -/
theorem absLogHeight₁_cAlphaReal :
    NumberField.absLogHeight₁ cAlphaReal = Real.log 31 / 3 := by
  rw [← NumberField.absLogHeight₁_inv]
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ cAlphaReal⁻¹
  rw [mahlerMeasure_cAlphaReal_inv, minpoly_rat_cAlphaReal_inv,
    monic_cAlphaInvPoly.natDegree_map, natDegree_cAlphaInvPoly, Nat.cast_ofNat] at hlog
  linarith

/-- Minimal polynomial of `cAlphaReal` over `ℚ`:
`minpoly ℚ cAlphaReal = X ^ 3 - X ^ 2 + C (10 / 31) * X - C (1 / 31)`. -/
theorem minpoly_rat_cAlphaReal :
    minpoly ℚ cAlphaReal =
      Polynomial.X ^ 3 - Polynomial.X ^ 2 +
        Polynomial.C (10 / 31 : ℚ) * Polynomial.X - Polynomial.C (1 / 31 : ℚ) := by
  set Q : ℚ[X] := Polynomial.X ^ 3 - Polynomial.X ^ 2 +
    Polynomial.C (10 / 31 : ℚ) * Polynomial.X - Polynomial.C (1 / 31 : ℚ)
  have hQ_monic : Q.Monic := by dsimp [Q]; monicity!
  have hQ_deg : Q.natDegree = 3 := by dsimp [Q]; compute_degree!
  have hc_pos : 0 < cAlphaReal := by
    rw [cAlphaReal_def]; positivity [Real.supergoldenRatio_pos]
  have hc_ne : cAlphaReal ≠ 0 := hc_pos.ne'
  have hQ_aeval : Polynomial.aeval cAlphaReal Q = 0 := by
    have hinv := aeval_cAlphaReal_inv_cAlphaInvPoly
    rw [cAlphaInvPoly_def] at hinv
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat] at hinv
    field_simp [hc_ne] at hinv
    dsimp [Q]
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      eq_ratCast]
    push_cast; field_simp [hc_ne]; linear_combination -hinv
  have hint : IsIntegral ℚ cAlphaReal := ⟨Q, hQ_monic, hQ_aeval⟩
  have hdvd : minpoly ℚ cAlphaReal ∣ Q := minpoly.dvd ℚ cAlphaReal hQ_aeval
  have hmem1 : cAlphaReal ∈ ℚ⟮cAlphaReal⁻¹⟯ := by
    have h := inv_mem (IntermediateField.mem_adjoin_simple_self ℚ cAlphaReal⁻¹); rwa [inv_inv] at h
  have hmem2 : cAlphaReal⁻¹ ∈ ℚ⟮cAlphaReal⟯ :=
    inv_mem (IntermediateField.mem_adjoin_simple_self ℚ cAlphaReal)
  have hadj_eq : ℚ⟮cAlphaReal⟯ = ℚ⟮cAlphaReal⁻¹⟯ :=
    le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hmem1)
      (IntermediateField.adjoin_simple_le_iff.mpr hmem2)
  have hdeg_eq : (minpoly ℚ cAlphaReal).natDegree = 3 := by
    rw [← IntermediateField.adjoin.finrank hint, hadj_eq,
      IntermediateField.adjoin.finrank isIntegral_cAlphaReal_inv.tower_top,
      minpoly_rat_cAlphaReal_inv, monic_cAlphaInvPoly.natDegree_map, natDegree_cAlphaInvPoly]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hint) hQ_monic hdvd (hQ_deg ▸ hdeg_eq.ge)).symm

/-- Erratum counterexample for the integrality claim in Section 3.2 of `arXiv:2307.03919`:
`cAlphaReal` is not an algebraic integer (`¬ IsIntegral ℤ cAlphaReal`), since its rational
minimal polynomial `X ^ 3 - X ^ 2 + (10 / 31) * X - 1 / 31` has non-integer coefficients. -/
theorem not_isIntegral_cAlphaReal : ¬ IsIntegral ℤ cAlphaReal := by
  intro hint
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have h0 : (minpoly ℚ cAlphaReal).coeff 0 = -1 / 31 := by
    rw [minpoly_rat_cAlphaReal]; simp; norm_num
  have hcoeff := congrArg (fun P : ℚ[X] ↦ P.coeff 0) hmap
  rw [h0, Polynomial.coeff_map, algebraMap_int_eq, eq_intCast] at hcoeff
  set k : ℤ := (minpoly ℤ cAlphaReal).coeff 0
  have hk : (31 * k : ℚ) = -1 := by rw [← hcoeff]; ring
  have hkZ : (31 : ℤ) * k = -1 := by exact_mod_cast hk
  omega

end Papers.arxiv_2307_03919
