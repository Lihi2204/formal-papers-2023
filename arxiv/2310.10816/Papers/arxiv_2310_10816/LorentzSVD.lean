module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergei Drozdov, "Egan conjecture holds",
arXiv:2310.10816 (arXiv:2310.10816v1, 2023-10-16), https://arxiv.org/abs/2310.10816v1.
Original paper copyright © 2023 Sergei Drozdov, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see Section 5
of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author or licensor is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Sided Lorentz Singular Value Decomposition and Lorentz Cone Reduction

This module formalizes the hyperbolic singular-value factorization and Lorentz cone reduction from
Sergei Drozdov's proof of Egan's conjecture (`arXiv:2310.10816v1`, Section 2, Steps 2–4):

1. **Two-by-two hyperbolic boosts (`lorentzBoost2`, `lorentzDiag2`, `lorentzJ2`)**:
   group law, Lorentz signature preservation, and the counterexample showing that
   `![![0, 1], ![1, 0]]` admits no real two-sided Lorentz singular value decomposition
   (`not_exists_lorentzSVD2_swap`).
2. **Two-sided `2 × 2` Lorentz singular value decomposition (`exists_lorentzSVD2`)**:
   explicit factorization into `lorentzBoost2 t * lorentzDiag2 K L * lorentzBoost2 s` with
   `0 < L < K` and `K - L = √((X - T)² - (Z - Y)²)` when `|Z - Y| < X - T`, `|Z + Y| < X + T`, and
   `0 < X * T - Z * Y`, together with `exists_lorentzSVD2_strict` and the spherical-corner
   specialization `exists_lorentzSVD2_sphericalCorner`.
3. **`n × n` Lorentz block matrices and cone reduction (`lorentzConeReduction`)**:
   block-lifted signature, scaling, rotation, boost, and singular-value matrices reducing two polar
   Lorentz cones to a single shared cone while preserving top-row positivity.

## Main declarations (in namespace `Papers.arxiv_2310_10816`)

* `lorentzBoost2`, `lorentzDiag2`, `lorentzJ2`, `not_exists_lorentzSVD2_swap`.
* `exists_lorentzSVD2`, `exists_lorentzSVD2_strict`, `sphericalCorner_radicand_pos`,
  `exists_lorentzSVD2_sphericalCorner`, `sphericalCorner_offDiag_sum_eq_zero`.
* `lorentzSignDiag`, `lorentzScaleFirst`, `lorentzRotFirstTwo`, `lorentzBoostBlock`,
  `lorentzSingularDiag`, `lorentzInvSqrtDiag`, `lorentzScaleFirst_mul_rot_mul_scale_eq`,
  `trace_lorentzSignDiag_mul_lorentzSingularDiag`, `lorentzConeReduction`.

## Source correspondence

* Section 2, Step 2 (`\eqref{eq:polarity}`, `\eqref{eq:pause}`): `lorentzSignDiag`,
  `lorentzScaleFirst`, `lorentzRotFirstTwo`.
* Section 2, Step 3 (`\eqref{eq:sqrts}`, `\eqref{eq:arcsinh}`, `\eqref{eq:sinh}`,
  `\eqref{eq:cosh}`): `lorentzBoost2`, `not_exists_lorentzSVD2_swap`, `exists_lorentzSVD2`,
  `exists_lorentzSVD2_strict`, `exists_lorentzSVD2_sphericalCorner`.
* Section 2, Step 4: `lorentzBoostBlock`, `lorentzSingularDiag`, `lorentzInvSqrtDiag`,
  `lorentzScaleFirst_mul_rot_mul_scale_eq`, `lorentzConeReduction`.

## Formalization Notes

* In `arXiv:2310.10816v1`, Section 2, Step 3, the `2 × 2` Lorentz SVD lemma states strict
  positivity assumptions `|Z - Y| > 0` and `|Z + Y| > 0` and asserts `|Z - Y| > |Z + Y|` for
  `Y = c sin α`, `Z = -b sin α`. When `b = c` (symmetric radii) one has `|Z + Y| = 0`, and when
  `α = 0` (concentric spheres) both `|Z - Y| = 0` and `|Z + Y| = 0`
  (`sphericalCorner_offDiag_sum_eq_zero`). Because `Real.arsinh 0 = 0`, the proof only uses
  `|Z - Y| < X - T` and `|Z + Y| < X + T`; `exists_lorentzSVD2` proves this sharp form while
  `exists_lorentzSVD2_strict` retains the verbatim strict hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2310_10816

open Matrix

/-! ### 1. Two-by-two hyperbolic boosts and negative witness -/

/-- Two-by-two hyperbolic boost matrix `![![cosh t, sinh t], ![sinh t, cosh t]]`. -/
noncomputable def lorentzBoost2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]]

/-- Definitional unfolding of `lorentzBoost2`. -/
theorem lorentzBoost2_def (t : ℝ) :
    lorentzBoost2 t = Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]] := rfl

@[simp, grind =] theorem lorentzBoost2_apply_zero_zero (t : ℝ) :
    lorentzBoost2 t 0 0 = Real.cosh t := rfl

@[simp, grind =] theorem lorentzBoost2_apply_zero_one (t : ℝ) :
    lorentzBoost2 t 0 1 = Real.sinh t := rfl

@[simp, grind =] theorem lorentzBoost2_apply_one_zero (t : ℝ) :
    lorentzBoost2 t 1 0 = Real.sinh t := rfl

@[simp, grind =] theorem lorentzBoost2_apply_one_one (t : ℝ) :
    lorentzBoost2 t 1 1 = Real.cosh t := rfl

/-- Two-by-two diagonal singular-value matrix `diagonal ![K, L]`. -/
def lorentzDiag2 (K L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![K, L]

/-- Definitional unfolding of `lorentzDiag2`. -/
theorem lorentzDiag2_def (K L : ℝ) : lorentzDiag2 K L = Matrix.diagonal ![K, L] := rfl

@[simp, grind =] theorem lorentzDiag2_apply_zero_zero (K L : ℝ) : lorentzDiag2 K L 0 0 = K := rfl
@[simp, grind =] theorem lorentzDiag2_apply_zero_one (K L : ℝ) : lorentzDiag2 K L 0 1 = 0 := rfl
@[simp, grind =] theorem lorentzDiag2_apply_one_zero (K L : ℝ) : lorentzDiag2 K L 1 0 = 0 := rfl
@[simp, grind =] theorem lorentzDiag2_apply_one_one (K L : ℝ) : lorentzDiag2 K L 1 1 = L := rfl

@[simp]
theorem lorentzDiag2_transpose (K L : ℝ) : (lorentzDiag2 K L)ᵀ = lorentzDiag2 K L := by
  rw [lorentzDiag2, diagonal_transpose]

/-- Two-by-two Lorentz signature matrix `diagonal ![1, -1]`. -/
def lorentzJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- Definitional unfolding of `lorentzJ2`. -/
theorem lorentzJ2_def : lorentzJ2 = Matrix.diagonal ![1, -1] := rfl

@[simp, grind =] theorem lorentzJ2_apply_zero_zero : lorentzJ2 0 0 = 1 := rfl
@[simp, grind =] theorem lorentzJ2_apply_zero_one : lorentzJ2 0 1 = 0 := rfl
@[simp, grind =] theorem lorentzJ2_apply_one_zero : lorentzJ2 1 0 = 0 := rfl
@[simp, grind =] theorem lorentzJ2_apply_one_one : lorentzJ2 1 1 = -1 := rfl

@[simp]
theorem lorentzBoost2_zero : lorentzBoost2 0 = 1 :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

/-- Addition law `R_{t + s} = R_t * R_s` for two-by-two hyperbolic boosts. -/
@[simp]
theorem lorentzBoost2_add (t s : ℝ) :
    lorentzBoost2 (t + s) = lorentzBoost2 t * lorentzBoost2 s :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        Real.cosh_add, Real.sinh_add] <;>
      ring

@[simp]
theorem lorentzBoost2_neg_mul (t : ℝ) : lorentzBoost2 (-t) * lorentzBoost2 t = 1 := by
  rw [← lorentzBoost2_add, neg_add_cancel, lorentzBoost2_zero]

@[simp]
theorem mul_lorentzBoost2_neg (t : ℝ) : lorentzBoost2 t * lorentzBoost2 (-t) = 1 := by
  rw [← lorentzBoost2_add, add_neg_cancel, lorentzBoost2_zero]

@[simp]
theorem lorentzBoost2_transpose (t : ℝ) : (lorentzBoost2 t)ᵀ = lorentzBoost2 t :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem det_lorentzBoost2 (t : ℝ) : (lorentzBoost2 t).det = 1 := by
  rw [det_fin_two]; simpa [sq] using Real.cosh_sq_sub_sinh_sq t

/-- Two-by-two hyperbolic boosts preserve the Lorentz signature `lorentzJ2`. -/
@[simp]
theorem lorentzBoost2_mul_lorentzJ2_mul (t : ℝ) :
    lorentzBoost2 t * lorentzJ2 * lorentzBoost2 t = lorentzJ2 := by
  have h := Real.cosh_sq_sub_sinh_sq t
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      lorentzBoost2_apply_zero_zero, lorentzBoost2_apply_zero_one, lorentzBoost2_apply_one_zero,
      lorentzBoost2_apply_one_one, lorentzJ2_apply_zero_zero, lorentzJ2_apply_zero_one,
      lorentzJ2_apply_one_zero, lorentzJ2_apply_one_one]
  · linear_combination h
  · ring
  · ring
  · linear_combination -h

/-- The two-by-two coordinate-swap matrix `![![0, 1], ![1, 0]]` admits no real two-sided Lorentz
singular value decomposition `lorentzBoost2 τ * lorentzDiag2 A B * lorentzBoost2 σ`. -/
theorem not_exists_lorentzSVD2_swap :
    ¬ ∃ τ A B σ : ℝ,
      Matrix.of ![![(0 : ℝ), 1], ![1, 0]] =
        lorentzBoost2 τ * lorentzDiag2 A B * lorentzBoost2 σ := by
  rintro ⟨τ, A, B, σ, h⟩
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hdiag : lorentzBoost2 (-τ) * S * lorentzBoost2 (-σ) = lorentzDiag2 A B := by
    dsimp only [S]
    rw [h]
    calc
      lorentzBoost2 (-τ) * (lorentzBoost2 τ * lorentzDiag2 A B * lorentzBoost2 σ) *
          lorentzBoost2 (-σ)
          = (lorentzBoost2 (-τ) * lorentzBoost2 τ) * lorentzDiag2 A B *
              (lorentzBoost2 σ * lorentzBoost2 (-σ)) := by simp only [Matrix.mul_assoc]
      _ = lorentzDiag2 A B := by simp
  have h01 := congr_fun (congr_fun hdiag 0) 1
  simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, lorentzBoost2_apply_zero_zero,
    lorentzBoost2_apply_zero_one, lorentzBoost2_apply_one_one, lorentzDiag2_apply_zero_one,
    of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cosh_neg, Real.sinh_neg] at h01
  have hcosh : Real.cosh (τ + σ) = 0 := by rw [Real.cosh_add]; linear_combination h01
  exact (Real.cosh_pos (τ + σ)).ne' hcosh

/-! ### 2. Two-sided `2 × 2` Lorentz singular value decomposition -/

private lemma exists_lorentzSVD2_aux {X Y Z T : ℝ}
    (hXT_pos : 0 < X - T) (h1 : |Z - Y| < X - T)
    (hXT_add_pos : 0 < X + T) (h2 : |Z + Y| < X + T)
    (hdet : 0 < X * T - Z * Y) :
    ∃ K L t s : ℝ,
      Matrix.of ![![X, Y], ![Z, T]] = lorentzBoost2 t * lorentzDiag2 K L * lorentzBoost2 s ∧
      K - L = Real.sqrt ((X - T) ^ 2 - (Z - Y) ^ 2) ∧
      0 < L ∧ L < K := by
  have hv_rad : 0 < (X - T) ^ 2 - (Z - Y) ^ 2 := by
    have hsq := pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
    rw [sq_abs] at hsq; linarith
  have hu_rad : 0 < (X + T) ^ 2 - (Z + Y) ^ 2 := by
    have hsq := pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
    rw [sq_abs] at hsq; linarith
  let u := Real.sqrt ((X + T) ^ 2 - (Z + Y) ^ 2)
  let v := Real.sqrt ((X - T) ^ 2 - (Z - Y) ^ 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hu_rad
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hv_rad
  have hu_sq : u ^ 2 = (X + T) ^ 2 - (Z + Y) ^ 2 := Real.sq_sqrt hu_rad.le
  have hv_sq : v ^ 2 = (X - T) ^ 2 - (Z - Y) ^ 2 := Real.sq_sqrt hv_rad.le
  let K := (u + v) / 2
  let L := (u - v) / 2
  have hKL_sub : K - L = v := by dsimp only [K, L]; ring
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  have hLK : L < K := by linarith
  have hKL_mul : K * L = X * T - Z * Y := by
    have h4 : 4 * (K * L) = u ^ 2 - v ^ 2 := by dsimp only [K, L]; ring
    rw [hu_sq, hv_sq] at h4; linarith
  have hL_pos : 0 < L := by nlinarith
  let p := Real.arsinh ((Z + Y) / u)
  let q := Real.arsinh ((Z - Y) / v)
  let t := (p + q) / 2
  let s := (p - q) / 2
  have hts_add : t + s = p := by dsimp only [t, s]; ring
  have hts_sub : t - s = q := by dsimp only [t, s]; ring
  have hsinh_p : Real.sinh p * u = Z + Y := by
    rw [Real.sinh_arsinh, div_mul_cancel₀ _ hu_pos.ne']
  have hsinh_q : Real.sinh q * v = Z - Y := by
    rw [Real.sinh_arsinh, div_mul_cancel₀ _ hv_pos.ne']
  have hcosh_p : Real.cosh p * u = X + T := by
    have hsq : (Real.cosh p * u) ^ 2 = (X + T) ^ 2 := by
      linear_combination
        u ^ 2 * Real.cosh_sq_sub_sinh_sq p + (Real.sinh p * u + (Z + Y)) * hsinh_p + hu_sq
    exact (sq_eq_sq₀ (mul_nonneg (Real.cosh_pos p).le hu_pos.le) hXT_add_pos.le).mp hsq
  have hcosh_q : Real.cosh q * v = X - T := by
    have hsq : (Real.cosh q * v) ^ 2 = (X - T) ^ 2 := by
      linear_combination
        v ^ 2 * Real.cosh_sq_sub_sinh_sq q + (Real.sinh q * v + (Z - Y)) * hsinh_q + hv_sq
    exact (sq_eq_sq₀ (mul_nonneg (Real.cosh_pos q).le hv_pos.le) hXT_pos.le).mp hsq
  have hc_add : Real.cosh t * Real.cosh s + Real.sinh t * Real.sinh s = Real.cosh p := by
    rw [← hts_add, Real.cosh_add]
  have hc_sub : Real.cosh t * Real.cosh s - Real.sinh t * Real.sinh s = Real.cosh q := by
    symm; rw [← hts_sub, sub_eq_add_neg, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]; ring
  have hs_add : Real.sinh t * Real.cosh s + Real.cosh t * Real.sinh s = Real.sinh p := by
    rw [← hts_add, Real.sinh_add]
  have hs_sub : Real.sinh t * Real.cosh s - Real.cosh t * Real.sinh s = Real.sinh q := by
    symm; rw [← hts_sub, sub_eq_add_neg, Real.sinh_add, Real.cosh_neg, Real.sinh_neg]; ring
  refine ⟨K, L, t, s, Matrix.ext fun i j ↦ ?_, hKL_sub, hL_pos, hLK⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      lorentzBoost2_apply_zero_zero, lorentzBoost2_apply_zero_one, lorentzBoost2_apply_one_zero,
      lorentzBoost2_apply_one_one, lorentzDiag2_apply_zero_zero, lorentzDiag2_apply_zero_one,
      lorentzDiag2_apply_one_zero, lorentzDiag2_apply_one_one, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, K, L]
  · linear_combination -((u / 2) * hc_add + (v / 2) * hc_sub + hcosh_p / 2 + hcosh_q / 2)
  · linear_combination -((u / 2) * hs_add - (v / 2) * hs_sub + hsinh_p / 2 - hsinh_q / 2)
  · linear_combination -((u / 2) * hs_add + (v / 2) * hs_sub + hsinh_p / 2 + hsinh_q / 2)
  · linear_combination -((u / 2) * hc_add - (v / 2) * hc_sub + hcosh_p / 2 - hcosh_q / 2)

/-- Two-sided `2 × 2` Lorentz singular value decomposition: every real `2 × 2` matrix
`![![X, Y], ![Z, T]]` satisfying `|Z - Y| < X - T`, `|Z + Y| < X + T`, and `0 < X * T - Z * Y`
factors as `lorentzBoost2 t * lorentzDiag2 K L * lorentzBoost2 s` with `0 < L < K` and
`K - L = √((X - T)² - (Z - Y)²)`. -/
theorem exists_lorentzSVD2 {X Y Z T : ℝ}
    (h1 : |Z - Y| < X - T) (h2 : |Z + Y| < X + T) (hdet : 0 < X * T - Z * Y) :
    ∃ K L t s : ℝ,
      Matrix.of ![![X, Y], ![Z, T]] = lorentzBoost2 t * lorentzDiag2 K L * lorentzBoost2 s ∧
      K - L = Real.sqrt ((X - T) ^ 2 - (Z - Y) ^ 2) ∧
      0 < L ∧ L < K :=
  exists_lorentzSVD2_aux (lt_of_le_of_lt (abs_nonneg _) h1) h1
    (lt_of_le_of_lt (abs_nonneg _) h2) h2 hdet

/-- Two-sided `2 × 2` Lorentz singular value decomposition under the strict off-diagonal bounds
`0 < |Z - Y| < X - T`, `0 < |Z + Y| < X + T`, and `0 < X * T - Z * Y`. -/
theorem exists_lorentzSVD2_strict {X Y Z T : ℝ}
    (h10 : 0 < |Z - Y|) (h1 : |Z - Y| < X - T)
    (h20 : 0 < |Z + Y|) (h2 : |Z + Y| < X + T)
    (hdet : 0 < X * T - Z * Y) :
    ∃ K L t s : ℝ,
      Matrix.of ![![X, Y], ![Z, T]] = lorentzBoost2 t * lorentzDiag2 K L * lorentzBoost2 s ∧
      K - L = Real.sqrt ((X - T) ^ 2 - (Z - Y) ^ 2) ∧
      0 < L ∧ L < K :=
  exists_lorentzSVD2_aux (h10.trans h1) h1 (h20.trans h2) h2 hdet

/-- Positivity of the Lorentz singular-value discriminant
`(b * c - 1)² * cos² α - (b + c)² * sin² α` in the spherical-simplex regime `0 < b`, `0 < c`,
`0 ≤ α < π / 2`, and `(b + c) * sin α < (b * c - 1) * cos α`. -/
theorem sphericalCorner_radicand_pos {b c α : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hα0 : 0 ≤ α) (hα : α < Real.pi / 2)
    (hineq : (b + c) * Real.sin α < (b * c - 1) * Real.cos α) :
    0 < (b * c - 1) ^ 2 * Real.cos α ^ 2 - (b + c) ^ 2 * Real.sin α ^ 2 := by
  have hsin : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hsq := pow_lt_pow_left₀ hineq (mul_nonneg (by linarith) hsin) two_ne_zero
  linarith

/-- Two-sided `2 × 2` Lorentz singular value decomposition for the spherical-simplex corner matrix
`![![b * c * cos α, c * sin α], ![-b * sin α, cos α]]`. -/
theorem exists_lorentzSVD2_sphericalCorner {b c α : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hα0 : 0 ≤ α) (hα : α < Real.pi / 2)
    (hineq : (b + c) * Real.sin α < (b * c - 1) * Real.cos α) :
    ∃ K L t s : ℝ,
      Matrix.of ![![b * c * Real.cos α, c * Real.sin α], ![-b * Real.sin α, Real.cos α]] =
        lorentzBoost2 t * lorentzDiag2 K L * lorentzBoost2 s ∧
      K - L = Real.sqrt ((b * c - 1) ^ 2 * Real.cos α ^ 2 - (b + c) ^ 2 * Real.sin α ^ 2) ∧
      0 < L ∧ L < K := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have hsin : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have h1 : |-b * Real.sin α - c * Real.sin α| < b * c * Real.cos α - Real.cos α := by
    have heq : -b * Real.sin α - c * Real.sin α = -((b + c) * Real.sin α) := by ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hsin)]; linarith
  have h2 : |-b * Real.sin α + c * Real.sin α| < b * c * Real.cos α + Real.cos α := by
    have heq : -b * Real.sin α + c * Real.sin α = (c - b) * Real.sin α := by ring
    rw [heq, abs_mul, abs_of_nonneg hsin]
    have hle := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩ : |c - b| ≤ b + c)
      hsin
    linarith
  have hdet : 0 < b * c * Real.cos α * Real.cos α - (-b * Real.sin α) * (c * Real.sin α) := by
    have heq :
        b * c * Real.cos α * Real.cos α - (-b * Real.sin α) * (c * Real.sin α) =
          b * c * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
    rw [heq, Real.cos_sq_add_sin_sq, mul_one]; exact mul_pos hb hc
  obtain ⟨K, L, t, s, hM, hKL, hL, hLK⟩ := exists_lorentzSVD2 h1 h2 hdet
  refine ⟨K, L, t, s, hM, ?_, hL, hLK⟩
  have hrad :
      (b * c * Real.cos α - Real.cos α) ^ 2 - (-b * Real.sin α - c * Real.sin α) ^ 2 =
        (b * c - 1) ^ 2 * Real.cos α ^ 2 - (b + c) ^ 2 * Real.sin α ^ 2 := by ring
  rw [hKL, hrad]

/-- For the spherical-simplex corner entries `Y = c * sin α` and `Z = -b * sin α`, concentric
spheres (`α = 0`) satisfy `|Z - Y| = 0` and `|Z + Y| = 0`, and equal circumradii (`b = c`) satisfy
`|Z + Y| = 0`. -/
theorem sphericalCorner_offDiag_sum_eq_zero (b c α : ℝ) :
    (α = 0 → |-b * Real.sin α - c * Real.sin α| = 0 ∧
      |-b * Real.sin α + c * Real.sin α| = 0) ∧
    (b = c → |-b * Real.sin α + c * Real.sin α| = 0) :=
  ⟨fun hα ↦ by subst hα; simp, fun hbc ↦ by subst hbc; simp⟩

/-! ### 3. `n × n` Lorentz block matrices and cone reduction -/

/-- The `n × n` Lorentz signature diagonal matrix `diagonal (1, -1, ..., -1)`. -/
def lorentzSignDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then (1 : ℝ) else -1

/-- Definitional unfolding of `lorentzSignDiag`. -/
theorem lorentzSignDiag_def (n : ℕ) :
    lorentzSignDiag n = Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then (1 : ℝ) else -1 := rfl

@[simp, grind =]
theorem lorentzSignDiag_apply (n : ℕ) (i j : Fin n) :
    lorentzSignDiag n i j = if i = j then (if i.1 = 0 then 1 else -1) else 0 := by
  rw [lorentzSignDiag, diagonal_apply]

/-- The `n × n` diagonal matrix scaling the first coordinate by `b` and fixing all remaining
coordinates. -/
def lorentzScaleFirst (n : ℕ) (b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then b else 1

/-- Definitional unfolding of `lorentzScaleFirst`. -/
theorem lorentzScaleFirst_def (n : ℕ) (b : ℝ) :
    lorentzScaleFirst n b = Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then b else 1 := rfl

@[simp, grind =]
theorem lorentzScaleFirst_apply (n : ℕ) (b : ℝ) (i j : Fin n) :
    lorentzScaleFirst n b i j = if i = j then (if i.1 = 0 then b else 1) else 0 := by
  rw [lorentzScaleFirst, diagonal_apply]

@[simp]
theorem lorentzScaleFirst_transpose (n : ℕ) (b : ℝ) :
    (lorentzScaleFirst n b)ᵀ = lorentzScaleFirst n b := by
  rw [lorentzScaleFirst, diagonal_transpose]

/-- The `n × n` orthogonal rotation by angle `α` in the `(0, 1)` coordinate plane. -/
noncomputable def lorentzRotFirstTwo (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i.1 = 0 ∧ j.1 = 0 then Real.cos α
    else if i.1 = 0 ∧ j.1 = 1 then Real.sin α
    else if i.1 = 1 ∧ j.1 = 0 then -Real.sin α
    else if i.1 = 1 ∧ j.1 = 1 then Real.cos α
    else if i = j then 1 else 0

/-- Definitional unfolding of `lorentzRotFirstTwo`. -/
theorem lorentzRotFirstTwo_def (n : ℕ) (α : ℝ) :
    lorentzRotFirstTwo n α =
      Matrix.of fun i j : Fin n ↦
        if i.1 = 0 ∧ j.1 = 0 then Real.cos α
        else if i.1 = 0 ∧ j.1 = 1 then Real.sin α
        else if i.1 = 1 ∧ j.1 = 0 then -Real.sin α
        else if i.1 = 1 ∧ j.1 = 1 then Real.cos α
        else if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem lorentzRotFirstTwo_apply (n : ℕ) (α : ℝ) (i j : Fin n) :
    lorentzRotFirstTwo n α i j =
      if i.1 = 0 ∧ j.1 = 0 then Real.cos α
      else if i.1 = 0 ∧ j.1 = 1 then Real.sin α
      else if i.1 = 1 ∧ j.1 = 0 then -Real.sin α
      else if i.1 = 1 ∧ j.1 = 1 then Real.cos α
      else if i = j then 1 else 0 := rfl

/-- The `n × n` hyperbolic boost of rapidity `x` in the `(0, 1)` coordinate plane. -/
noncomputable def lorentzBoostBlock (n : ℕ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i.1 = 0 ∧ j.1 = 0 then Real.cosh x
    else if i.1 = 0 ∧ j.1 = 1 then Real.sinh x
    else if i.1 = 1 ∧ j.1 = 0 then Real.sinh x
    else if i.1 = 1 ∧ j.1 = 1 then Real.cosh x
    else if i = j then 1 else 0

/-- Definitional unfolding of `lorentzBoostBlock`. -/
theorem lorentzBoostBlock_def (n : ℕ) (x : ℝ) :
    lorentzBoostBlock n x =
      Matrix.of fun i j : Fin n ↦
        if i.1 = 0 ∧ j.1 = 0 then Real.cosh x
        else if i.1 = 0 ∧ j.1 = 1 then Real.sinh x
        else if i.1 = 1 ∧ j.1 = 0 then Real.sinh x
        else if i.1 = 1 ∧ j.1 = 1 then Real.cosh x
        else if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem lorentzBoostBlock_apply (n : ℕ) (x : ℝ) (i j : Fin n) :
    lorentzBoostBlock n x i j =
      if i.1 = 0 ∧ j.1 = 0 then Real.cosh x
      else if i.1 = 0 ∧ j.1 = 1 then Real.sinh x
      else if i.1 = 1 ∧ j.1 = 0 then Real.sinh x
      else if i.1 = 1 ∧ j.1 = 1 then Real.cosh x
      else if i = j then 1 else 0 := rfl

/-- The `n × n` diagonal singular-value matrix `diagonal (K, L, 1, ..., 1)`. -/
def lorentzSingularDiag (n : ℕ) (K L : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then K else if i.1 = 1 then L else 1

/-- Definitional unfolding of `lorentzSingularDiag`. -/
theorem lorentzSingularDiag_def (n : ℕ) (K L : ℝ) :
    lorentzSingularDiag n K L =
      Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then K else if i.1 = 1 then L else 1 := rfl

@[simp, grind =]
theorem lorentzSingularDiag_apply (n : ℕ) (K L : ℝ) (i j : Fin n) :
    lorentzSingularDiag n K L i j =
      if i = j then (if i.1 = 0 then K else if i.1 = 1 then L else 1) else 0 := by
  rw [lorentzSingularDiag, diagonal_apply]

@[simp]
theorem lorentzSingularDiag_transpose (n : ℕ) (K L : ℝ) :
    (lorentzSingularDiag n K L)ᵀ = lorentzSingularDiag n K L := by
  rw [lorentzSingularDiag, diagonal_transpose]

/-- The `n × n` inverse square-root diagonal matrix `diagonal ((√K)⁻¹, (√L)⁻¹, 1, ..., 1)`. -/
noncomputable def lorentzInvSqrtDiag (n : ℕ) (K L : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    if i.1 = 0 then (Real.sqrt K)⁻¹ else if i.1 = 1 then (Real.sqrt L)⁻¹ else 1

/-- Definitional unfolding of `lorentzInvSqrtDiag`. -/
theorem lorentzInvSqrtDiag_def (n : ℕ) (K L : ℝ) :
    lorentzInvSqrtDiag n K L =
      Matrix.diagonal fun i : Fin n ↦
        if i.1 = 0 then (Real.sqrt K)⁻¹ else if i.1 = 1 then (Real.sqrt L)⁻¹ else 1 := rfl

@[simp, grind =]
theorem lorentzInvSqrtDiag_apply (n : ℕ) (K L : ℝ) (i j : Fin n) :
    lorentzInvSqrtDiag n K L i j =
      if i = j then
        (if i.1 = 0 then (Real.sqrt K)⁻¹ else if i.1 = 1 then (Real.sqrt L)⁻¹ else 1)
      else 0 := by
  rw [lorentzInvSqrtDiag, diagonal_apply]

@[simp]
theorem lorentzInvSqrtDiag_transpose (n : ℕ) (K L : ℝ) :
    (lorentzInvSqrtDiag n K L)ᵀ = lorentzInvSqrtDiag n K L := by
  rw [lorentzInvSqrtDiag, diagonal_transpose]

/-- Embeds a `2 × 2` matrix into the top-left `(0, 1)` block of an `n × n` identity matrix. -/
private def cornerBlock (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i.1 = 0 ∧ j.1 = 0 then M 0 0
    else if i.1 = 0 ∧ j.1 = 1 then M 0 1
    else if i.1 = 1 ∧ j.1 = 0 then M 1 0
    else if i.1 = 1 ∧ j.1 = 1 then M 1 1
    else if i = j then 1 else 0

private lemma cornerBlock_one (n : ℕ) : cornerBlock n 1 = 1 :=
  Matrix.ext fun i j ↦ by
    simp only [cornerBlock, of_apply, Matrix.one_apply, Fin.ext_iff]
    grind

private lemma cornerBlock_transpose (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (cornerBlock n M)ᵀ = cornerBlock n Mᵀ :=
  Matrix.ext fun i j ↦ by
    simp only [cornerBlock, transpose_apply, of_apply, eq_comm]
    grind

private lemma cornerBlock_mul {n : ℕ} (hn : 2 ≤ n) (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    cornerBlock n M * cornerBlock n N = cornerBlock n (M * N) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply]
  by_cases hi : i = i₀ ∨ i = i₁
  · have hsub :
        ∑ k : Fin n, cornerBlock n M i k * cornerBlock n N k j =
          cornerBlock n M i i₀ * cornerBlock n N i₀ j +
            cornerBlock n M i i₁ * cornerBlock n N i₁ j := by
      refine Eq.trans (Finset.sum_subset (Finset.subset_univ {i₀, i₁}) fun k _ hk ↦ ?_).symm
        (Finset.sum_pair h01)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
      have hk1 : k.1 ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
      have hik : i ≠ k := by rintro rfl; rcases hi with rfl | rfl <;> tauto
      simp [cornerBlock, hk0, hk1, hik]
    rw [hsub]
    by_cases hj : j = i₀ ∨ j = i₁
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp [cornerBlock, i₀, i₁, Matrix.mul_apply, Fin.sum_univ_two]
    · push Not at hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
      have hj1 : j.1 ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
      rcases hi with rfl | rfl <;>
        simp [cornerBlock, i₀, i₁, hj0, hj1, hj.1.symm, hj.2.symm]
  · push Not at hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have hi1 : i.1 ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
    rw [Finset.sum_eq_single i]
    · simp [cornerBlock, hi0, hi1]
    · intro k _ hki; simp [cornerBlock, hi0, hi1, hki.symm]
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem

private lemma diagonal_two_eq_cornerBlock (n : ℕ) (a b : ℝ) :
    Matrix.diagonal (fun i : Fin n ↦ if i.1 = 0 then a else if i.1 = 1 then b else 1) =
      cornerBlock n (lorentzDiag2 a b) :=
  Matrix.ext fun i j ↦ by
    simp only [diagonal_apply, cornerBlock, of_apply, lorentzDiag2_apply_zero_zero,
      lorentzDiag2_apply_zero_one, lorentzDiag2_apply_one_zero, lorentzDiag2_apply_one_one,
      Fin.ext_iff]
    grind

private lemma lorentzScaleFirst_eq_cornerBlock (n : ℕ) (b : ℝ) :
    lorentzScaleFirst n b = cornerBlock n (lorentzDiag2 b 1) := by
  rw [lorentzScaleFirst]
  simpa only [ite_self] using diagonal_two_eq_cornerBlock n b 1

private lemma lorentzSingularDiag_eq_cornerBlock (n : ℕ) (K L : ℝ) :
    lorentzSingularDiag n K L = cornerBlock n (lorentzDiag2 K L) :=
  diagonal_two_eq_cornerBlock n K L

private lemma lorentzInvSqrtDiag_eq_cornerBlock (n : ℕ) (K L : ℝ) :
    lorentzInvSqrtDiag n K L = cornerBlock n (lorentzDiag2 (Real.sqrt K)⁻¹ (Real.sqrt L)⁻¹) :=
  diagonal_two_eq_cornerBlock n (Real.sqrt K)⁻¹ (Real.sqrt L)⁻¹

private lemma lorentzBoostBlock_eq_cornerBlock (n : ℕ) (x : ℝ) :
    lorentzBoostBlock n x = cornerBlock n (lorentzBoost2 x) := rfl

private lemma lorentzRotFirstTwo_eq_cornerBlock (n : ℕ) (α : ℝ) :
    lorentzRotFirstTwo n α =
      cornerBlock n (Matrix.of ![![Real.cos α, Real.sin α], ![-Real.sin α, Real.cos α]]) := rfl

private lemma lorentzSignDiag_eq_neg_cornerBlock (n : ℕ) :
    lorentzSignDiag n = -cornerBlock n (-lorentzJ2) :=
  Matrix.ext fun i j ↦ by
    simp only [lorentzSignDiag_apply, Matrix.neg_apply, cornerBlock, of_apply,
      lorentzJ2_apply_zero_zero, lorentzJ2_apply_zero_one, lorentzJ2_apply_one_zero,
      lorentzJ2_apply_one_one, Fin.ext_iff]
    grind

/-- Orthogonality `(lorentzRotFirstTwo n α)ᵀ * lorentzRotFirstTwo n α = 1` for `2 ≤ n`. -/
@[simp]
theorem lorentzRotFirstTwo_transpose_mul_self {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    (lorentzRotFirstTwo n α)ᵀ * lorentzRotFirstTwo n α = 1 := by
  rw [lorentzRotFirstTwo_eq_cornerBlock, cornerBlock_transpose, cornerBlock_mul hn,
    ← cornerBlock_one]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      transpose_apply, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
      one_ne_zero, zero_ne_one, ↓reduceIte]
  · linear_combination Real.cos_sq_add_sin_sq α
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq α

/-- Orthogonality `lorentzRotFirstTwo n α * (lorentzRotFirstTwo n α)ᵀ = 1` for `2 ≤ n`. -/
@[simp]
theorem lorentzRotFirstTwo_mul_transpose_self {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    lorentzRotFirstTwo n α * (lorentzRotFirstTwo n α)ᵀ = 1 :=
  mul_eq_one_comm.mp (lorentzRotFirstTwo_transpose_mul_self hn α)

/-- Left inverse identity `lorentzBoostBlock n (-x) * lorentzBoostBlock n x = 1` for `2 ≤ n`. -/
@[simp]
theorem lorentzBoostBlock_neg_mul {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    lorentzBoostBlock n (-x) * lorentzBoostBlock n x = 1 := by
  rw [lorentzBoostBlock_eq_cornerBlock, lorentzBoostBlock_eq_cornerBlock, cornerBlock_mul hn,
    lorentzBoost2_neg_mul, cornerBlock_one]

/-- Right inverse identity `lorentzBoostBlock n x * lorentzBoostBlock n (-x) = 1` for `2 ≤ n`. -/
@[simp]
theorem mul_lorentzBoostBlock_neg {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    lorentzBoostBlock n x * lorentzBoostBlock n (-x) = 1 := by
  rw [lorentzBoostBlock_eq_cornerBlock, lorentzBoostBlock_eq_cornerBlock, cornerBlock_mul hn,
    mul_lorentzBoost2_neg, cornerBlock_one]

/-- Symmetry `(lorentzBoostBlock n x)ᵀ = lorentzBoostBlock n x`. -/
@[simp]
theorem lorentzBoostBlock_transpose (n : ℕ) (x : ℝ) :
    (lorentzBoostBlock n x)ᵀ = lorentzBoostBlock n x := by
  rw [lorentzBoostBlock_eq_cornerBlock, cornerBlock_transpose, lorentzBoost2_transpose]

/-- Block hyperbolic boosts preserve the `n × n` Lorentz signature `lorentzSignDiag n` for
`2 ≤ n`. -/
@[simp]
theorem lorentzBoostBlock_mul_lorentzSignDiag_mul {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    lorentzBoostBlock n x * lorentzSignDiag n * lorentzBoostBlock n x = lorentzSignDiag n := by
  rw [lorentzSignDiag_eq_neg_cornerBlock, lorentzBoostBlock_eq_cornerBlock]
  simp only [mul_neg, neg_mul, cornerBlock_mul hn, lorentzBoost2_mul_lorentzJ2_mul]

/-- Lifts a `2 × 2` Lorentz singular value decomposition of the spherical-simplex corner matrix to
the `n × n` block identity `C * A * B = R_t * D * R_s` for `2 ≤ n`. -/
theorem lorentzScaleFirst_mul_rot_mul_scale_eq {n : ℕ} (hn : 2 ≤ n)
    {b c α K L t s : ℝ}
    (h2 : Matrix.of ![![b * c * Real.cos α, c * Real.sin α], ![-b * Real.sin α, Real.cos α]] =
      lorentzBoost2 t * lorentzDiag2 K L * lorentzBoost2 s) :
    lorentzScaleFirst n c * lorentzRotFirstTwo n α * lorentzScaleFirst n b =
      lorentzBoostBlock n t * lorentzSingularDiag n K L * lorentzBoostBlock n s := by
  rw [lorentzScaleFirst_eq_cornerBlock, lorentzRotFirstTwo_eq_cornerBlock,
    lorentzScaleFirst_eq_cornerBlock, lorentzBoostBlock_eq_cornerBlock,
    lorentzSingularDiag_eq_cornerBlock, lorentzBoostBlock_eq_cornerBlock]
  simp only [cornerBlock_mul hn, ← h2]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Trace of the reduced Lorentz signature matrix `J * D` equals `K - L - (n - 2)` for `2 ≤ n`. -/
theorem trace_lorentzSignDiag_mul_lorentzSingularDiag {n : ℕ} (hn : 2 ≤ n) (K L : ℝ) :
    (lorentzSignDiag n * lorentzSingularDiag n K L).trace = K - L - (n - 2 : ℝ) := by
  rw [lorentzSignDiag, lorentzSingularDiag, diagonal_mul_diagonal, trace_diagonal]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
  have hrest :
      ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
          (if x.1 = 0 then (1 : ℝ) else -1) * (if x.1 = 0 then K else if x.1 = 1 then L else 1) =
        -((n - 2 : ℕ) : ℝ) := by
    have hconst :
        ∀ x ∈ (Finset.univ.erase i₀).erase i₁,
          (if x.1 = 0 then (1 : ℝ) else -1) *
            (if x.1 = 0 then K else if x.1 = 1 then L else 1) = -1 := by
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      have hx0 : x.1 ≠ 0 := fun h ↦ hx.2 (Fin.ext h)
      have hx1 : x.1 ≠ 1 := fun h ↦ hx.1 (Fin.ext h)
      simp [hx0, hx1]
    have hcard : ((Finset.univ.erase i₀).erase i₁).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard]
    simp
  rw [hrest, Nat.cast_sub hn]
  simp only [i₀, i₁, one_ne_zero, ↓reduceIte]; ring

/-- Top-row positivity for the Lorentz cone-reduction transformation
`U' = lorentzInvSqrtDiag n K L * lorentzBoostBlock n x * lorentzScaleFirst n b * U`. -/
theorem lorentzConeReduction_topRow_pos {n : ℕ} (hn : 2 ≤ n)
    {b x K L : ℝ} {U : Matrix (Fin n) (Fin n) ℝ} {j : Fin n}
    (hK : 0 < K)
    (hbU : 0 < b * U ⟨0, by omega⟩ j)
    (hU1 : |U ⟨1, by omega⟩ j| ≤ b * U ⟨0, by omega⟩ j) :
    0 < (lorentzInvSqrtDiag n K L * lorentzBoostBlock n x * lorentzScaleFirst n b * U)
      ⟨0, by omega⟩ j := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let P := lorentzDiag2 (Real.sqrt K)⁻¹ (Real.sqrt L)⁻¹ * lorentzBoost2 x * lorentzDiag2 b 1
  have hM : lorentzInvSqrtDiag n K L * lorentzBoostBlock n x * lorentzScaleFirst n b =
      cornerBlock n P := by
    rw [lorentzInvSqrtDiag_eq_cornerBlock, lorentzBoostBlock_eq_cornerBlock,
      lorentzScaleFirst_eq_cornerBlock, cornerBlock_mul hn, cornerBlock_mul hn]
  rw [hM]
  change 0 < ∑ k : Fin n, cornerBlock n P i₀ k * U k j
  have hsum :
      (∑ k : Fin n, cornerBlock n P i₀ k * U k j) =
        (Real.sqrt K)⁻¹ * (Real.cosh x * (b * U i₀ j) + Real.sinh x * U i₁ j) := by
    trans ∑ k ∈ ({i₀, i₁} : Finset (Fin n)), cornerBlock n P i₀ k * U k j
    · refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
      have hk1 : k.1 ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
      simp [cornerBlock, i₀, hk0, hk1, Ne.symm hk.1]
    · rw [Finset.sum_pair h01]
      simp only [cornerBlock, P, i₀, i₁, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, of_apply,
        lorentzDiag2_apply_zero_zero, lorentzDiag2_apply_zero_one, lorentzDiag2_apply_one_zero,
        lorentzDiag2_apply_one_one, lorentzBoost2_apply_zero_zero, lorentzBoost2_apply_zero_one,
        and_self, ↓reduceIte, one_ne_zero, true_and]
      ring
  rw [hsum]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hK)) ?_
  have hcs : |Real.sinh x| < Real.cosh x := by
    have hsq : |Real.sinh x| ^ 2 < Real.cosh x ^ 2 := by
      rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq x]
    nlinarith [Real.cosh_pos x, abs_nonneg (Real.sinh x)]
  have hprod : |Real.sinh x * U i₁ j| < Real.cosh x * (b * U i₀ j) := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hU1 (abs_nonneg _))
      (mul_lt_mul_of_pos_right hcs hbU)
  linarith [(abs_lt.mp hprod).1]

private lemma lorentzScaleFirst_inv_mul (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    lorentzScaleFirst n x⁻¹ * lorentzScaleFirst n x = 1 := by
  rw [lorentzScaleFirst, lorentzScaleFirst, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; by_cases h : i.1 = 0 <;> simp [h, hx]

private lemma lorentzRotFirstTwo_transpose_eq_of_cab {n : ℕ} (hn : 2 ≤ n)
    {b c α K L t s : ℝ} (hb : 0 < b) (hc : 0 < c) (hK : 0 < K) (hL : 0 < L)
    (hCAB : lorentzScaleFirst n c * lorentzRotFirstTwo n α * lorentzScaleFirst n b =
      lorentzBoostBlock n t * lorentzSingularDiag n K L * lorentzBoostBlock n s) :
    (lorentzRotFirstTwo n α)ᵀ =
      lorentzScaleFirst n b * lorentzBoostBlock n (-s) * lorentzInvSqrtDiag n K L *
        lorentzInvSqrtDiag n K L * lorentzBoostBlock n (-t) * lorentzScaleFirst n c := by
  have hDinv :
      lorentzSingularDiag n K L * (lorentzInvSqrtDiag n K L * lorentzInvSqrtDiag n K L) = 1 := by
    rw [lorentzSingularDiag, lorentzInvSqrtDiag, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; ext i
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, ← mul_inv, Real.mul_self_sqrt hK.le, mul_inv_cancel₀ hK.ne']
    · by_cases hi1 : i.1 = 1
      · simp only [hi1, one_ne_zero, ↓reduceIte, ← mul_inv, Real.mul_self_sqrt hL.le,
          mul_inv_cancel₀ hL.ne']
      · simp [hi0, hi1]
  have hBinv := lorentzScaleFirst_inv_mul n hb.ne'
  have hBinv' := mul_eq_one_comm.mp hBinv
  have hCinv := lorentzScaleFirst_inv_mul n hc.ne'
  let W := lorentzScaleFirst n b * lorentzBoostBlock n (-s) * lorentzInvSqrtDiag n K L *
    lorentzInvSqrtDiag n K L * lorentzBoostBlock n (-t) * lorentzScaleFirst n c
  have hA : lorentzRotFirstTwo n α =
      lorentzScaleFirst n c⁻¹ *
        (lorentzBoostBlock n t * lorentzSingularDiag n K L * lorentzBoostBlock n s) *
        lorentzScaleFirst n b⁻¹ := by
    calc
      lorentzRotFirstTwo n α
          = lorentzScaleFirst n c⁻¹ *
              (lorentzScaleFirst n c * lorentzRotFirstTwo n α * lorentzScaleFirst n b) *
              lorentzScaleFirst n b⁻¹ := by
            simp only [← Matrix.mul_assoc, hCinv, Matrix.one_mul]
            rw [Matrix.mul_assoc, hBinv', Matrix.mul_one]
      _ = _ := by rw [hCAB]
  have hAW : lorentzRotFirstTwo n α * W = 1 := by
    rw [hA]
    dsimp only [W]
    calc
      lorentzScaleFirst n c⁻¹ *
          (lorentzBoostBlock n t * lorentzSingularDiag n K L * lorentzBoostBlock n s) *
          lorentzScaleFirst n b⁻¹ *
          (lorentzScaleFirst n b * lorentzBoostBlock n (-s) * lorentzInvSqrtDiag n K L *
            lorentzInvSqrtDiag n K L * lorentzBoostBlock n (-t) * lorentzScaleFirst n c)
          = lorentzScaleFirst n c⁻¹ *
              (lorentzBoostBlock n t * lorentzSingularDiag n K L *
                (lorentzBoostBlock n s * (lorentzScaleFirst n b⁻¹ * lorentzScaleFirst n b) *
                  lorentzBoostBlock n (-s)) *
                (lorentzInvSqrtDiag n K L * lorentzInvSqrtDiag n K L) *
                lorentzBoostBlock n (-t)) * lorentzScaleFirst n c := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [hBinv, Matrix.mul_one, mul_lorentzBoostBlock_neg hn, Matrix.mul_one,
              Matrix.mul_assoc (lorentzBoostBlock n t), hDinv, Matrix.mul_one,
              mul_lorentzBoostBlock_neg hn, Matrix.mul_one, hCinv]
  calc
    (lorentzRotFirstTwo n α)ᵀ = (lorentzRotFirstTwo n α)ᵀ * (lorentzRotFirstTwo n α * W) := by
      rw [hAW, Matrix.mul_one]
    _ = W := by rw [← Matrix.mul_assoc, lorentzRotFirstTwo_transpose_mul_self hn, Matrix.one_mul]

private lemma lorentzConeReduction_quad_aux {n : ℕ} (hn : 2 ≤ n)
    {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (x y : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Mᵀ * (lorentzSignDiag n * lorentzScaleFirst n x * lorentzScaleFirst n x) * M =
      (lorentzInvSqrtDiag n K L * lorentzBoostBlock n y * lorentzScaleFirst n x * M)ᵀ *
        (lorentzSignDiag n * lorentzSingularDiag n K L) *
        (lorentzInvSqrtDiag n K L * lorentzBoostBlock n y * lorentzScaleFirst n x * M) := by
  have hJD_sqrt :
      lorentzInvSqrtDiag n K L * (lorentzSignDiag n * lorentzSingularDiag n K L) *
        lorentzInvSqrtDiag n K L = lorentzSignDiag n := by
    rw [lorentzInvSqrtDiag, lorentzSignDiag, lorentzSingularDiag, diagonal_mul_diagonal,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, one_mul]
      rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hK.le, inv_mul_cancel₀ hK.ne']
    · by_cases hi1 : i.1 = 1
      · simp only [hi1, one_ne_zero, ↓reduceIte, mul_neg, neg_mul, neg_inj, one_mul]
        rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hL.le, inv_mul_cancel₀ hL.ne']
      · simp [hi0, hi1]
  have hJB_comm :
      lorentzSignDiag n * lorentzScaleFirst n x * lorentzScaleFirst n x =
        lorentzScaleFirst n x * lorentzSignDiag n * lorentzScaleFirst n x := by
    rw [lorentzSignDiag, lorentzScaleFirst, diagonal_mul_diagonal, diagonal_mul_diagonal,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i; by_cases hi0 : i.1 = 0 <;> simp [hi0, mul_comm]
  simp only [transpose_mul, lorentzInvSqrtDiag_transpose, lorentzBoostBlock_transpose,
    lorentzScaleFirst_transpose]
  calc
    Mᵀ * (lorentzSignDiag n * lorentzScaleFirst n x * lorentzScaleFirst n x) * M
        = Mᵀ * lorentzScaleFirst n x *
            (lorentzBoostBlock n y * lorentzSignDiag n * lorentzBoostBlock n y) *
            lorentzScaleFirst n x * M := by
          rw [hJB_comm, lorentzBoostBlock_mul_lorentzSignDiag_mul hn]; simp only [Matrix.mul_assoc]
    _ = Mᵀ * lorentzScaleFirst n x * lorentzBoostBlock n y *
          (lorentzInvSqrtDiag n K L * (lorentzSignDiag n * lorentzSingularDiag n K L) *
            lorentzInvSqrtDiag n K L) *
          lorentzBoostBlock n y * lorentzScaleFirst n x * M := by
          rw [hJD_sqrt]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Simultaneous Lorentz cone reduction: given `C * A * B = R_t * D * R_s` with `0 < b`, `0 < c`,
`0 < K`, `0 < L`, and `2 ≤ n`, setting `U' = √D⁻¹ * R_{-s} * B * U` and
`V' = √D⁻¹ * R_{-t} * C * V` transforms `Uᵀ * Aᵀ * V` into `U'ᵀ * V'`, unifies both polar Lorentz
cones into the single cone `J * D` of trace `K - L - (n - 2)`, and preserves top-row positivity. -/
theorem lorentzConeReduction {n : ℕ} (hn : 2 ≤ n)
    {b c α K L t s : ℝ} (hb : 0 < b) (hc : 0 < c) (hK : 0 < K) (hL : 0 < L)
    (hCAB : lorentzScaleFirst n c * lorentzRotFirstTwo n α * lorentzScaleFirst n b =
      lorentzBoostBlock n t * lorentzSingularDiag n K L * lorentzBoostBlock n s)
    (U V : Matrix (Fin n) (Fin n) ℝ) :
    let U' := lorentzInvSqrtDiag n K L * lorentzBoostBlock n (-s) * lorentzScaleFirst n b * U
    let V' := lorentzInvSqrtDiag n K L * lorentzBoostBlock n (-t) * lorentzScaleFirst n c * V
    Uᵀ * (lorentzRotFirstTwo n α)ᵀ * V = U'ᵀ * V' ∧
      Uᵀ * (lorentzSignDiag n * lorentzScaleFirst n b * lorentzScaleFirst n b) * U =
        U'ᵀ * (lorentzSignDiag n * lorentzSingularDiag n K L) * U' ∧
      Vᵀ * (lorentzSignDiag n * lorentzScaleFirst n c * lorentzScaleFirst n c) * V =
        V'ᵀ * (lorentzSignDiag n * lorentzSingularDiag n K L) * V' ∧
      (lorentzSignDiag n * lorentzSingularDiag n K L).trace = K - L - (n - 2 : ℝ) ∧
      (∀ j : Fin n, 0 < b * U ⟨0, by omega⟩ j →
        |U ⟨1, by omega⟩ j| ≤ b * U ⟨0, by omega⟩ j → 0 < U' ⟨0, by omega⟩ j) ∧
      (∀ j : Fin n, 0 < c * V ⟨0, by omega⟩ j →
        |V ⟨1, by omega⟩ j| ≤ c * V ⟨0, by omega⟩ j → 0 < V' ⟨0, by omega⟩ j) := by
  intro U' V'
  refine ⟨?_, lorentzConeReduction_quad_aux hn hK hL b (-s) U,
    lorentzConeReduction_quad_aux hn hK hL c (-t) V,
    trace_lorentzSignDiag_mul_lorentzSingularDiag hn K L,
    fun j hbU hU1 ↦ lorentzConeReduction_topRow_pos hn hK hbU hU1,
    fun j hcV hV1 ↦ lorentzConeReduction_topRow_pos hn hK hcV hV1⟩
  dsimp only [U', V']
  rw [lorentzRotFirstTwo_transpose_eq_of_cab hn hb hc hK hL hCAB]
  simp only [transpose_mul, lorentzInvSqrtDiag_transpose, lorentzBoostBlock_transpose,
    lorentzScaleFirst_transpose, Matrix.mul_assoc]

end Papers.arxiv_2310_10816
