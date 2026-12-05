module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa Ibrahim, Bruno Salvy, "Positivity
   certificates for linear recurrences", arXiv:2306.05930, https://arxiv.org/abs/2306.05930.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2306_05930.Birkhoff
public import Papers.arxiv_2306_05930.Defs
public import Papers.arxiv_2306_05930.ProjectiveContraction
public import Papers.arxiv_2306_05930.SpectralReduction

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Friedland's Convergence Theorem, Counterexamples, and Genericity

Formalizes Friedland's theorem (`thm:Friedland`, `main.tex:243-249`) together with:
1. Counterexamples showing why the literal unnormalized complex/negative-eigenvalue statement in
   `main.tex:244-247` requires phase/sign normalization (`friedland_counterexample_neg_eigenvalue`
   and `friedland_counterexample_complex_phase`).
2. Sharp complex projective (`friedland_theorem_complex`), real positive-eigenvalue exact
   (`friedland_theorem_real_pos_of_eigvec`), and real signed (`friedland_theorem_real`) versions
   valid for any matrix norm `N : Seminorm 𝕜 (Matrix (Fin d) (Fin d) 𝕜)` with `N M = 0 → M = 0`.
3. Genericity and Hilbert-metric directional convergence (`tendsto_hilbertDist_of_generic_pos`,
   `exists_not_vecNonneg_of_generic_neg_dot`, `exists_not_vecNonneg_of_generic_neg_eig`).

## Main definitions

- `Papers.arxiv_2306_05930.matrixMaxSeminorm`

## Main results

- `Papers.arxiv_2306_05930.friedland_counterexample_neg_eigenvalue`
- `Papers.arxiv_2306_05930.friedland_counterexample_complex_phase`
- `Papers.arxiv_2306_05930.friedland_theorem_complex`
- `Papers.arxiv_2306_05930.friedland_theorem_real_pos_of_eigvec`
- `Papers.arxiv_2306_05930.friedland_theorem_real`
- `Papers.arxiv_2306_05930.tendsto_hilbertDist_of_generic_pos`
- `Papers.arxiv_2306_05930.exists_not_vecNonneg_of_generic_neg_dot`
- `Papers.arxiv_2306_05930.exists_not_vecNonneg_of_generic_neg_eig`
-/

public section

namespace Papers.arxiv_2306_05930

open scoped BigOperators
open Filter Matrix Polynomial Topology

/-! ### 0. Matrix Norms via `Seminorm` -/

/-- Canonical entrywise max norm on `Matrix (Fin d) (Fin d) 𝕜` as a `Seminorm`, avoiding
typeclass diamonds on `Matrix` while allowing any positive-definite matrix norm in theorems. -/
noncomputable def matrixMaxSeminorm (𝕜 : Type*) [NormedField 𝕜] (d : ℕ) :
    Seminorm 𝕜 (Matrix (Fin d) (Fin d) 𝕜) where
  toFun M := ‖fun i j ↦ M i j‖
  map_zero' := by
    have h : (fun i j : Fin d ↦ (0 : Matrix (Fin d) (Fin d) 𝕜) i j) = 0 := rfl
    rw [h, norm_zero]
  add_le' M₁ M₂ := by
    have h : (fun i j : Fin d ↦ (M₁ + M₂) i j) =
        (fun i j ↦ M₁ i j) + (fun i j ↦ M₂ i j) := rfl
    rw [h]
    exact norm_add_le _ _
  neg' M := by
    have h : (fun i j : Fin d ↦ (-M) i j) = -(fun i j ↦ M i j) := rfl
    rw [h]
    exact norm_neg _
  smul' c M := by
    have h : (fun i j : Fin d ↦ (c • M) i j) = c • (fun i j ↦ M i j) := rfl
    rw [h]
    exact norm_smul c _

/-- Positive-definiteness of `matrixMaxSeminorm`. -/
theorem matrixMaxSeminorm_eq_zero {𝕜 : Type*} [NormedField 𝕜] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) 𝕜} (h : matrixMaxSeminorm 𝕜 d M = 0) : M = 0 := by
  have h0 : (fun i j ↦ M i j) = 0 := norm_eq_zero.mp h
  ext i j
  exact congrFun (congrFun h0 i) j

private theorem seminorm_pos {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {N : Seminorm 𝕜 E} (hN : ∀ x, N x = 0 → x = 0) {x : E} (hx : x ≠ 0) : 0 < N x :=
  lt_of_le_of_ne (apply_nonneg N x) (fun h ↦ hx (hN x h.symm))

private theorem seminorm_sub_le_add {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (N : Seminorm 𝕜 E) (x y : E) : N x - N y ≤ N (x + y) := by
  have h1 : N x ≤ N (x + y) + N (-y) := by
    simpa [add_neg_cancel_right] using map_add_le_add N (x + y) (-y)
  rw [map_neg_eq_map] at h1
  linarith

private theorem isUnit_smul_matrix {𝕜 : Type*} [Field 𝕜] {d : ℕ} {c : 𝕜}
    {M : Matrix (Fin d) (Fin d) 𝕜} (hc : c ≠ 0) (hM : IsUnit M) : IsUnit (c • M) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
  rw [Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.mpr hc).pow _).mul hM

private theorem seminorm_continuous_matrix {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {d : ℕ} (N : Seminorm 𝕜 (Matrix (Fin d) (Fin d) 𝕜)) : Continuous N :=
  N.continuous_of_finiteDimensional

/-! ### 1. Counterexamples to the Literal Unnormalized Statement of `thm:Friedland` -/

/-- **Counterexample 1 (`main.tex:244-247`)**: for the real diagonal matrix
`A(n) = diag(-2, 1) ∈ GL_2(ℝ) ⊂ GL_2(ℂ)` with unique simple dominant eigenvalue `λ = -2`, the
unnormalized ratio `(A(n) ⋯ A(0)) / N(A(n) ⋯ A(0))` alternates sign and does not converge in ANY
matrix norm `N`. -/
theorem friedland_counterexample_neg_eigenvalue
    (N : Seminorm ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (hN : ∀ M, N M = 0 → M = 0) :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-2, 1]
    (∀ n, IsUnit (A n)) ∧
    IsPoincareType A (Matrix.diagonal ![-2, 1]) ∧
    HasUniqueSimpleDominantEigenvalue (Matrix.diagonal ![-2, 1]) (-2) ∧
    ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      Tendsto (fun n ↦ (N (matProd A (n + 1)))⁻¹ • matProd A (n + 1)) atTop (𝓝 L) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, 1]
  have hunit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_two]
  have hchar : (D.map Complex.ofReal).charpoly =
      (X - C ((-2 : ℝ) : ℂ)) * (X - C (1 : ℂ)) := by
    have hdiag : D.map Complex.ofReal = Matrix.diagonal ![-2, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    rw [hdiag, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    simp [Matrix.diagonal]
  have hdom : HasUniqueSimpleDominantEigenvalue D (-2) := by
    rw [hasUniqueSimpleDominantEigenvalue_iff, isUniqueSimpleDominantEigenvalue_iff]
    refine ⟨?_, by norm_num, ?_⟩
    · rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C_self,
        Polynomial.rootMultiplicity_X_sub_C]
      norm_num
    · intro ν hν hne
      rw [hchar, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero, sub_eq_zero] at hν
      rcases hν with rfl | rfl
      · exact absurd rfl hne
      · norm_num
  refine ⟨fun _ ↦ hunit, isPoincareType_iff.mpr tendsto_const_nhds, hdom, ?_⟩
  rintro ⟨L, hL⟩
  have hprod : ∀ n : ℕ, matProd (fun _ ↦ D) n = Matrix.diagonal ![(-2 : ℝ) ^ n, 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [matProd_succ, ih, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']
  let E₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let E₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hE₀_ne : E₀ ≠ 0 := by
    intro h0; have := congrFun (congrFun h0 0) 0; simp [E₀] at this
  have hE₀_pos : 0 < N E₀ := seminorm_pos hN hE₀_ne
  have hdecomp : ∀ n : ℕ, matProd (fun _ ↦ D) n = (-2 : ℝ) ^ n • E₀ + E₁ := by
    intro n; rw [hprod]; ext i j; fin_cases i <;> fin_cases j <;> simp [E₀, E₁]
  have hnorm_tend : Tendsto (fun n : ℕ ↦ N (matProd (fun _ ↦ D) (n + 1)) / (2 : ℝ) ^ (n + 1))
      atTop (𝓝 (N E₀)) := by
    have hsplit : ∀ n : ℕ,
        N (matProd (fun _ ↦ D) (n + 1)) / (2 : ℝ) ^ (n + 1) =
        N (((-1 : ℝ) ^ (n + 1)) • E₀ + ((2 : ℝ) ^ (n + 1))⁻¹ • E₁) := by
      intro n
      have hp : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hsc : ((2 : ℝ) ^ (n + 1))⁻¹ • matProd (fun _ ↦ D) (n + 1) =
          ((-1 : ℝ) ^ (n + 1)) • E₀ + ((2 : ℝ) ^ (n + 1))⁻¹ • E₁ := by
        rw [hdecomp, smul_add, smul_smul]
        congr 2
        have hpow : (-2 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) := by
          rw [← mul_pow]; norm_num
        rw [hpow, ← mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1))⁻¹, mul_assoc,
          inv_mul_cancel₀ (ne_of_gt hp), mul_one]
      rw [← hsc, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp)),
        div_eq_inv_mul]
    have hneg1 : ∀ n : ℕ, N (((-1 : ℝ) ^ (n + 1)) • E₀) = N E₀ := fun n ↦ by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hlo : ∀ n : ℕ, N E₀ - ((2 : ℝ) ^ (n + 1))⁻¹ * N E₁ ≤
        N (matProd (fun _ ↦ D) (n + 1)) / (2 : ℝ) ^ (n + 1) := by
      intro n
      rw [hsplit n]
      have h1 := seminorm_sub_le_add N (((-1 : ℝ) ^ (n + 1)) • E₀) (((2 : ℝ) ^ (n + 1))⁻¹ • E₁)
      rw [hneg1, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at h1
      exact h1
    have hhi : ∀ n : ℕ, N (matProd (fun _ ↦ D) (n + 1)) / (2 : ℝ) ^ (n + 1) ≤
        N E₀ + ((2 : ℝ) ^ (n + 1))⁻¹ * N E₁ := by
      intro n
      rw [hsplit n]
      calc N (((-1 : ℝ) ^ (n + 1)) • E₀ + ((2 : ℝ) ^ (n + 1))⁻¹ • E₁)
          ≤ N (((-1 : ℝ) ^ (n + 1)) • E₀) + N (((2 : ℝ) ^ (n + 1))⁻¹ • E₁) := map_add_le_add N _ _
        _ = N E₀ + ((2 : ℝ) ^ (n + 1))⁻¹ * N E₁ := by
            rw [hneg1, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    have hinv_tend : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (n + 1))⁻¹ * N E₁) atTop (𝓝 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have h2 := (h1.comp (tendsto_add_atTop_nat 1)).mul_const (N E₁)
      simpa [one_div, inv_pow] using h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hinv_tend)
      (by simpa using tendsto_const_nhds.add hinv_tend) hlo hhi
  have h00_tend : Tendsto
      (fun n ↦ (N (matProd (fun _ ↦ D) (n + 1)))⁻¹ * (-2 : ℝ) ^ (n + 1)) atTop (𝓝 (L 0 0)) := by
    have h : Tendsto
        (fun n ↦ ((N (matProd (fun _ ↦ D) (n + 1)))⁻¹ • matProd (fun _ ↦ D) (n + 1)) 0 0)
        atTop (𝓝 (L 0 0)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hL) 0)) 0
    refine h.congr fun n ↦ ?_
    have h00 : matProd (fun _ ↦ D) (n + 1) 0 0 = (-2 : ℝ) ^ (n + 1) := by
      rw [hprod]; simp
    change (N (matProd (fun _ ↦ D) (n + 1)))⁻¹ * matProd (fun _ ↦ D) (n + 1) 0 0 = _
    rw [h00]
  have hev_mono : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 1 by omega) tendsto_id
  have hod_mono : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k by omega) tendsto_id
  have heven_tend : Tendsto
      (fun k : ℕ ↦ (N (matProd (fun _ ↦ D) (2 * k + 2)))⁻¹ * (-2 : ℝ) ^ (2 * k + 2))
      atTop (𝓝 (N E₀)⁻¹) := by
    have hsub := (hnorm_tend.comp hev_mono).inv₀ (ne_of_gt hE₀_pos)
    refine hsub.congr fun k ↦ ?_
    have hpow : (-2 : ℝ) ^ (2 * k + 2) = (2 : ℝ) ^ (2 * k + 2) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, neg_sq, ← pow_mul]
    simp only [Function.comp_apply, show 2 * k + 1 + 1 = 2 * k + 2 by omega, hpow,
      div_eq_inv_mul, mul_inv, inv_inv]
    ring
  have hodd_tend : Tendsto
      (fun k : ℕ ↦ (N (matProd (fun _ ↦ D) (2 * k + 1)))⁻¹ * (-2 : ℝ) ^ (2 * k + 1))
      atTop (𝓝 (-(N E₀)⁻¹)) := by
    have hsub := ((hnorm_tend.comp hod_mono).inv₀ (ne_of_gt hE₀_pos)).neg
    refine hsub.congr fun k ↦ ?_
    have hpow : (-2 : ℝ) ^ (2 * k + 1) = -((2 : ℝ) ^ (2 * k + 1)) := by
      rw [pow_succ', pow_mul, neg_sq, ← pow_mul]; ring
    simp only [Function.comp_apply, hpow, div_eq_inv_mul, mul_inv, inv_inv]
    ring
  have h1 : L 0 0 = (N E₀)⁻¹ := tendsto_nhds_unique (h00_tend.comp hev_mono) heven_tend
  have h2 : L 0 0 = -(N E₀)⁻¹ := tendsto_nhds_unique (h00_tend.comp hod_mono) hodd_tend
  have hinv_pos : 0 < (N E₀)⁻¹ := inv_pos.mpr hE₀_pos
  linarith

/-- **Counterexample 2 (`main.tex:244-247`)**: even with a positive simple dominant eigenvalue
`λ = 2 > 0`, for the complex diagonal sequence
`A(n) = diag(2 exp(i π (√(n+1) - √n)), 1) ∈ GL_2(ℂ)` tending to `diag(2, 1)`, the unnormalized
ratio `(A(n) ⋯ A(0)) / N(A(n) ⋯ A(0))` accumulates at both `+E₀/N(E₀)` and `-E₀/N(E₀)` and does
not converge in ANY complex matrix norm `N`. -/
theorem friedland_counterexample_complex_phase
    (N : Seminorm ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (hN : ∀ M, N M = 0 → M = 0) :
    let α : ℕ → ℝ := fun n ↦ Real.pi * (Real.sqrt (n + 1 : ℕ) - Real.sqrt (n : ℕ))
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun n ↦ Matrix.diagonal ![2 * Complex.exp (Complex.I * (α n : ℂ)), 1]
    let A_lim : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
    (∀ n, IsUnit (A n)) ∧
    IsPoincareType A A_lim ∧
    IsUniqueSimpleDominantEigenvalue A_lim 2 ∧
    ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto (fun n ↦ ((N (matProd A (n + 1)) : ℂ)⁻¹) • matProd A (n + 1)) atTop (𝓝 L) := by
  let α : ℕ → ℝ := fun n ↦ Real.pi * (Real.sqrt (n + 1 : ℕ) - Real.sqrt (n : ℕ))
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun n ↦ Matrix.diagonal ![2 * Complex.exp (Complex.I * (α n : ℂ)), 1]
  let A_lim : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
  have hunit : ∀ n, IsUnit (A n) := fun n ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    simp [Fin.prod_univ_two, Complex.exp_ne_zero]
  have hα_tend : Tendsto α atTop (𝓝 0) := by
    have hdiff : ∀ n : ℕ, 0 ≤ Real.sqrt (n + 1 : ℕ) - Real.sqrt (n : ℕ) ∧
        Real.sqrt (n + 1 : ℕ) - Real.sqrt (n : ℕ) ≤ (Real.sqrt (n + 1 : ℕ))⁻¹ := by
      intro n
      have hsq : Real.sqrt (n : ℕ) ≤ Real.sqrt (n + 1 : ℕ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
      have hpos : 0 < Real.sqrt (n + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
      have hprod : (Real.sqrt (n + 1 : ℕ) - Real.sqrt (n : ℕ)) *
          (Real.sqrt (n + 1 : ℕ) + Real.sqrt (n : ℕ)) = 1 := by
        have h1 : Real.sqrt (n + 1 : ℕ) ^ 2 = (n + 1 : ℝ) := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
        have h2 : Real.sqrt (n : ℕ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      refine ⟨sub_nonneg.mpr hsq, ?_⟩
      rw [eq_inv_of_mul_eq_one_left hprod]
      exact inv_anti₀ hpos (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℕ))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℕ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact tendsto_inv_atTop_zero.comp h1
    have hsub0 : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℕ) - Real.sqrt (n : ℕ)) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (hdiff n).1) (fun n ↦ (hdiff n).2) hinv_sqrt
    simpa [α] using hsub0.const_mul Real.pi
  have hpoinc : IsPoincareType A A_lim := by
    rw [isPoincareType_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · have hexp : Tendsto (fun n ↦ 2 * Complex.exp (Complex.I * (α n : ℂ))) atTop
          (𝓝 (2 * Complex.exp (Complex.I * (0 : ℂ)))) :=
        tendsto_const_nhds.mul
          (Complex.continuous_exp.tendsto _ |>.comp
            (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 0).comp hα_tend)))
      simpa [A, A_lim] using hexp
    · simp [A, A_lim]
    · simp [A, A_lim]
    · simp [A, A_lim]
  have hdom : IsUniqueSimpleDominantEigenvalue A_lim 2 := by
    have hchar : A_lim.charpoly = (X - C (2 : ℂ)) * (X - C (1 : ℂ)) := by
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
      simp [A_lim, Matrix.diagonal]
    rw [isUniqueSimpleDominantEigenvalue_iff]
    refine ⟨?_, by norm_num, ?_⟩
    · rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C_self,
        Polynomial.rootMultiplicity_X_sub_C]
      norm_num
    · intro ν hν hne
      rw [hchar, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero, sub_eq_zero] at hν
      rcases hν with rfl | rfl
      · exact absurd rfl hne
      · norm_num
  refine ⟨hunit, hpoinc, hdom, ?_⟩
  rintro ⟨L, hL⟩
  have hprod : ∀ n : ℕ, matProd A n =
      Matrix.diagonal
        ![(2 : ℂ) ^ n * Complex.exp (Complex.I * ((Real.pi * Real.sqrt n : ℝ) : ℂ)), 1] := by
    intro n
    induction n with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [matProd_succ, ih, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j
      · change 2 * Complex.exp (Complex.I * (α n : ℂ)) *
            ((2 : ℂ) ^ n * Complex.exp (Complex.I * ((Real.pi * Real.sqrt n : ℝ) : ℂ))) =
            (2 : ℂ) ^ (n + 1) *
              Complex.exp (Complex.I * ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ))
        have hsum : Complex.I * (α n : ℂ) + Complex.I * ((Real.pi * Real.sqrt n : ℝ) : ℂ) =
            Complex.I * ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) := by
          simp only [α, Complex.ofReal_mul, Complex.ofReal_sub]
          ring
        rw [pow_succ']
        calc 2 * Complex.exp (Complex.I * (α n : ℂ)) *
              ((2 : ℂ) ^ n * Complex.exp (Complex.I * ((Real.pi * Real.sqrt n : ℝ) : ℂ)))
            = 2 * (2 : ℂ) ^ n * (Complex.exp (Complex.I * (α n : ℂ)) *
                Complex.exp (Complex.I * ((Real.pi * Real.sqrt n : ℝ) : ℂ))) := by ring
          _ = 2 * (2 : ℂ) ^ n * Complex.exp (Complex.I * (α n : ℂ) +
                Complex.I * ((Real.pi * Real.sqrt n : ℝ) : ℂ)) := by rw [← Complex.exp_add]
          _ = 2 * (2 : ℂ) ^ n *
                Complex.exp (Complex.I * ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ)) := by
                rw [hsum]
      · simp
      · simp
      · simp
  let E₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let E₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  have hE₀_ne : E₀ ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0; simp [E₀] at this
  have hE₀_pos : 0 < N E₀ := seminorm_pos hN hE₀_ne
  have hnorm_tend : Tendsto (fun n : ℕ ↦ N (matProd A (n + 1)) / (2 : ℝ) ^ (n + 1))
      atTop (𝓝 (N E₀)) := by
    have hsplit : ∀ n : ℕ,
        N (matProd A (n + 1)) / (2 : ℝ) ^ (n + 1) =
        N (Complex.exp (Complex.I * ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ)) • E₀ +
          ((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) • E₁) := by
      intro n
      have hp : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hdecomp : matProd A (n + 1) =
          ((2 : ℂ) ^ (n + 1) * Complex.exp (Complex.I *
            ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ))) • E₀ + E₁ := by
        rw [hprod]; ext i j; fin_cases i <;> fin_cases j <;> simp [E₀, E₁]
      have hsc : ((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) • matProd A (n + 1) =
          Complex.exp (Complex.I * ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ)) • E₀ +
          ((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) • E₁ := by
        rw [hdecomp, smul_add, smul_smul]
        congr 2
        have hcast : ((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) * (2 : ℂ) ^ (n + 1) = 1 := by
          push_cast; exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
        rw [← mul_assoc, hcast, one_mul]
      rw [← hsc, map_smul_eq_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp)), div_eq_inv_mul]
    have hexp_norm : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x ↦ by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
    have hlo : ∀ n : ℕ, N E₀ - ((2 : ℝ) ^ (n + 1))⁻¹ * N E₁ ≤
        N (matProd A (n + 1)) / (2 : ℝ) ^ (n + 1) := by
      intro n
      rw [hsplit n]
      have h1 := seminorm_sub_le_add N
        (Complex.exp (Complex.I * ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ)) • E₀)
        (((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) • E₁)
      rw [map_smul_eq_mul, map_smul_eq_mul, hexp_norm, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at h1
      exact h1
    have hhi : ∀ n : ℕ, N (matProd A (n + 1)) / (2 : ℝ) ^ (n + 1) ≤
        N E₀ + ((2 : ℝ) ^ (n + 1))⁻¹ * N E₁ := by
      intro n
      rw [hsplit n]
      calc N (Complex.exp (Complex.I * ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ)) • E₀ +
              ((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) • E₁)
          ≤ N (Complex.exp (Complex.I * ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ)) • E₀) +
              N (((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) • E₁) := map_add_le_add N _ _
        _ = N E₀ + ((2 : ℝ) ^ (n + 1))⁻¹ * N E₁ := by
            rw [map_smul_eq_mul, map_smul_eq_mul, hexp_norm, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
    have hinv_tend : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (n + 1))⁻¹ * N E₁) atTop (𝓝 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa [one_div, inv_pow] using (h1.comp (tendsto_add_atTop_nat 1)).mul_const (N E₁)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hinv_tend)
      (by simpa using tendsto_const_nhds.add hinv_tend) hlo hhi
  have h00_tend : Tendsto
      (fun n : ℕ ↦ ((N (matProd A (n + 1)) : ℂ)⁻¹) *
        ((2 : ℂ) ^ (n + 1) * Complex.exp (Complex.I *
          ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ))))
      atTop (𝓝 (L 0 0)) := by
    have h := ((continuous_apply_apply (0 : Fin 2) (0 : Fin 2)).tendsto L).comp hL
    refine h.congr fun n ↦ ?_
    have h00 : matProd A (n + 1) 0 0 =
        (2 : ℂ) ^ (n + 1) * Complex.exp (Complex.I *
          ((Real.pi * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ)) := by
      rw [hprod]; simp
    change ((N (matProd A (n + 1)) : ℂ)⁻¹) * matProd A (n + 1) 0 0 = _
    rw [h00]
  -- Subsequence `n = (2k + 2)^2 - 1` has `exp(i π (2k + 2)) = 1`.
  let evIdx : ℕ → ℕ := fun k ↦ (2 * k + 2) ^ 2 - 1
  have hev_idx : Tendsto evIdx atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ ↦ by
      change k ≤ (2 * k + 2) ^ 2 - 1
      have h1 : k + 1 ≤ (2 * k + 2) ^ 2 := by rw [sq]; nlinarith
      omega) tendsto_id
  have hev_tend : Tendsto
      (fun k : ℕ ↦ ((N (matProd A (evIdx k + 1)) : ℂ)⁻¹) *
        ((2 : ℂ) ^ (evIdx k + 1) * Complex.exp (Complex.I *
          ((Real.pi * Real.sqrt (evIdx k + 1 : ℕ) : ℝ) : ℂ))))
      atTop (𝓝 (((N E₀)⁻¹ : ℝ) : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto _).comp
      ((hnorm_tend.comp hev_idx).inv₀ (ne_of_gt hE₀_pos))
    refine h1.congr fun k ↦ ?_
    have hsq : evIdx k + 1 = (2 * k + 2) ^ 2 := by
      dsimp only [evIdx]; have : 1 ≤ (2 * k + 2) ^ 2 := by rw [sq]; nlinarith
      omega
    have hrt : Real.sqrt (evIdx k + 1 : ℕ) = (2 * k + 2 : ℕ) := by
      rw [hsq, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
    have hexp1 : Complex.exp (Complex.I * ((Real.pi * Real.sqrt (evIdx k + 1 : ℕ) : ℝ) : ℂ)) =
        1 := by
      rw [hrt]
      have harg : Complex.I * ((Real.pi * ((2 * k + 2 : ℕ) : ℝ) : ℝ) : ℂ) =
          ((k + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I (k + 1)
    simp only [Function.comp_apply, hexp1, mul_one, div_eq_inv_mul, mul_inv, inv_inv]
    push_cast
    ring
  -- Subsequence `n = (2k + 1)^2 - 1` has `exp(i π (2k + 1)) = -1`.
  let odIdx : ℕ → ℕ := fun k ↦ (2 * k + 1) ^ 2 - 1
  have hod_idx : Tendsto odIdx atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ ↦ by
      change k ≤ (2 * k + 1) ^ 2 - 1
      have h1 : k + 1 ≤ (2 * k + 1) ^ 2 := by rw [sq]; nlinarith
      omega) tendsto_id
  have hod_tend : Tendsto
      (fun k : ℕ ↦ ((N (matProd A (odIdx k + 1)) : ℂ)⁻¹) *
        ((2 : ℂ) ^ (odIdx k + 1) * Complex.exp (Complex.I *
          ((Real.pi * Real.sqrt (odIdx k + 1 : ℕ) : ℝ) : ℂ))))
      atTop (𝓝 (-(((N E₀)⁻¹ : ℝ) : ℂ))) := by
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp
      ((hnorm_tend.comp hod_idx).inv₀ (ne_of_gt hE₀_pos))).neg
    refine h1.congr fun k ↦ ?_
    have hsq : odIdx k + 1 = (2 * k + 1) ^ 2 := by
      dsimp only [odIdx]; have : 1 ≤ (2 * k + 1) ^ 2 := by rw [sq]; nlinarith
      omega
    have hrt : Real.sqrt (odIdx k + 1 : ℕ) = (2 * k + 1 : ℕ) := by
      rw [hsq, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
    have hexpm1 : Complex.exp (Complex.I * ((Real.pi * Real.sqrt (odIdx k + 1 : ℕ) : ℝ) : ℂ)) =
        -1 := by
      rw [hrt]
      have harg : Complex.I * ((Real.pi * ((2 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I k, one_mul,
        Complex.exp_pi_mul_I]
    simp only [Function.comp_apply, hexpm1, mul_neg_one, div_eq_inv_mul, mul_inv, inv_inv]
    push_cast
    ring
  have h1 : L 0 0 = (((N E₀)⁻¹ : ℝ) : ℂ) := tendsto_nhds_unique (h00_tend.comp hev_idx) hev_tend
  have h2 : L 0 0 = -(((N E₀)⁻¹ : ℝ) : ℂ) := tendsto_nhds_unique (h00_tend.comp hod_idx) hod_tend
  have hre : (N E₀)⁻¹ = -(N E₀)⁻¹ := by
    have := congrArg Complex.re (h1.symm.trans h2)
    simpa using this
  have hinv_pos : 0 < (N E₀)⁻¹ := inv_pos.mpr hE₀_pos
  linarith

/-! ### 2. Shared Algebraic Pullback and Friedland's Convergence Theorems (`thm:Friedland`) -/

/-- Shared algebraic pullback for Friedland's theorem over any topological field `𝕜` (`ℝ` or `ℂ`):
pulls back projective tail convergence of `Q * (lam⁻¹ • A n) * Q⁻¹` to rank-one convergence of
`(scale n)⁻¹ • matProd A (n + 1)`. -/
private theorem pullback_rankOne_limit {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] {m : ℕ}
    {A : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {lam : 𝕜} (hlam_ne : lam ≠ 0)
    (Q : GL (Fin (m + 1)) 𝕜) (u : Fin (m + 1) → 𝕜)
    (hQu : (Q⁻¹ : GL (Fin (m + 1)) 𝕜).val *ᵥ Pi.single 0 1 = u)
    {N₀ : ℕ} {s_inf : Fin m → 𝕜}
    (M : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
    (hM : ∀ k, M k = Q.val * (lam⁻¹ • A k) * (Q⁻¹ : GL (Fin (m + 1)) 𝕜).val)
    (P₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
    (hP₀ : P₀ = Q.val * matProd (fun n ↦ lam⁻¹ • A n) N₀)
    (w : Fin (m + 1) → 𝕜) (hw : w = P₀ᵀ *ᵥ Fin.cons 1 s_inf)
    (scale : ℕ → 𝕜)
    (hscale : ∀ n, N₀ ≤ n → scale n = lam ^ (n + 1) * matStepProd M N₀ (n - N₀ + 1) 0 0)
    (hR_tend : Tendsto (fun n ↦ (matStepProd M N₀ (n + 1) 0 0)⁻¹ • matStepProd M N₀ (n + 1))
      atTop (𝓝 (Matrix.vecMulVec (Pi.single 0 1) (Fin.cons 1 s_inf)))) :
    Tendsto (fun n ↦ (scale n)⁻¹ • matProd A (n + 1)) atTop (𝓝 (Matrix.vecMulVec u w)) := by
  let Qmat : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Q
  let Qinv : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := (Q⁻¹ : GL (Fin (m + 1)) 𝕜)
  have hQQinv : Qmat * Qinv = 1 := Units.mul_inv Q
  have hQinvQ : Qinv * Qmat = 1 := Units.inv_mul Q
  let As : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := fun n ↦ lam⁻¹ • A n
  have hA_eq_smul : ∀ k, A k = lam • As k := fun k ↦ by
    dsimp only [As]; rw [smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
  have hprod_scale : ∀ k : ℕ, matProd A k = (lam ^ k) • matProd As k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [matProd_succ, matProd_succ, ih, pow_succ']
      calc A k * (lam ^ k • matProd As k) = (lam • As k) * (lam ^ k • matProd As k) := by
              rw [hA_eq_smul k]
        _ = (lam * lam ^ k) • (As k * matProd As k) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hstep_conj : ∀ k : ℕ, matStepProd M N₀ k = Qmat * matStepProd As N₀ k * Qinv := by
    intro k
    induction k with
    | zero => simp [hQQinv]
    | succ k ih =>
      rw [matStepProd_succ, matStepProd_succ, ih, hM (N₀ + k)]
      calc (Qmat * As (N₀ + k) * Qinv) * (Qmat * matStepProd As N₀ k * Qinv)
          = Qmat * As (N₀ + k) * (Qinv * Qmat) * matStepProd As N₀ k * Qinv := by
              simp [Matrix.mul_assoc]
        _ = Qmat * (As (N₀ + k) * matStepProd As N₀ k) * Qinv := by
              rw [hQinvQ]; simp [Matrix.mul_assoc]
  have htarget : Qinv * Matrix.vecMulVec (Pi.single 0 1) (Fin.cons 1 s_inf) * P₀ =
      Matrix.vecMulVec u w := by
    subst hw
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    have hcol : ∀ k : Fin (m + 1),
        Qinv i k * (Pi.single 0 (1 : 𝕜) : Fin (m + 1) → 𝕜) k =
        if k = 0 then u i else 0 := by
      intro k
      by_cases hk : k = 0
      · subst hk
        have hi := congrFun hQu i
        rw [Matrix.mulVec_single] at hi
        simpa [Qinv] using hi
      · simp [hk]
    have h1 : ∑ l : Fin (m + 1),
          (∑ k : Fin (m + 1), Qinv i k *
            ((Pi.single 0 (1 : 𝕜) : Fin (m + 1) → 𝕜) k *
              (Fin.cons (α := fun _ ↦ 𝕜) (1 : 𝕜) s_inf) l)) * P₀ l j =
        ∑ l : Fin (m + 1), (u i * (Fin.cons (α := fun _ ↦ 𝕜) (1 : 𝕜) s_inf) l) * P₀ l j := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      have hinner : ∑ k : Fin (m + 1),
            Qinv i k * ((Pi.single 0 (1 : 𝕜) : Fin (m + 1) → 𝕜) k *
              (Fin.cons (α := fun _ ↦ 𝕜) (1 : 𝕜) s_inf) l) =
          ∑ k : Fin (m + 1),
            (if k = 0 then u i * (Fin.cons (α := fun _ ↦ 𝕜) (1 : 𝕜) s_inf) l else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, hcol k]
        split_ifs <;> ring
      rw [hinner, Finset.sum_ite_eq']
      simp
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hshift_tend : Tendsto
      (fun k ↦ Qinv * ((matStepProd M N₀ (k + 1) 0 0)⁻¹ • matStepProd M N₀ (k + 1)) * P₀)
      atTop (𝓝 (Matrix.vecMulVec u w)) := by
    rw [← htarget]
    exact (tendsto_const_nhds.mul hR_tend).mul tendsto_const_nhds
  have hcongr : (fun n ↦ (scale n)⁻¹ • matProd A (n + 1)) =ᶠ[atTop]
      fun n ↦ Qinv * ((matStepProd M N₀ (n - N₀ + 1) 0 0)⁻¹ •
        matStepProd M N₀ (n - N₀ + 1)) * P₀ := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hadd : N₀ + (n - N₀ + 1) = n + 1 := by omega
    rw [hscale n hn, mul_inv, hprod_scale (n + 1), smul_smul]
    have hsc : (lam ^ (n + 1))⁻¹ * (matStepProd M N₀ (n - N₀ + 1) 0 0)⁻¹ * lam ^ (n + 1) =
        (matStepProd M N₀ (n - N₀ + 1) 0 0)⁻¹ := by
      rw [mul_comm (lam ^ (n + 1))⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hlam_ne),
        mul_one]
    rw [hsc, ← hadd, matProd_add_eq_matStepProd_mul_matProd As N₀ (n - N₀ + 1),
      hstep_conj (n - N₀ + 1), mul_smul_comm, smul_mul_assoc]
    congr 1
    calc matStepProd As N₀ (n - N₀ + 1) * matProd As N₀
        = (Qinv * Qmat) * matStepProd As N₀ (n - N₀ + 1) * (Qinv * Qmat) * matProd As N₀ := by
            rw [hQinvQ, one_mul, Matrix.mul_assoc, one_mul]
      _ = Qinv * (Qmat * matStepProd As N₀ (n - N₀ + 1) * Qinv) * P₀ := by
            rw [hP₀]; simp [Qmat, As, Matrix.mul_assoc]
  rw [tendsto_congr' hcongr]
  exact hshift_tend.comp (tendsto_sub_atTop_nat N₀)

/-- Auxiliary spectral reduction for a complex matrix with a unique simple dominant eigenvalue
`lam`: produces a block-diagonalizing change of basis `Q` for `lam⁻¹ • A_lim` with strictly
sub-unit complementary block `B'`. -/
private theorem scaled_block_spec_complex {m : ℕ}
    {A_lim : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : ℂ}
    (hdom : IsUniqueSimpleDominantEigenvalue A_lim lam) :
    let Alim_s : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := lam⁻¹ • A_lim
    ∃ (Q : GL (Fin (m + 1)) ℂ) (u : Fin (m + 1) → ℂ) (B' : Matrix (Fin m) (Fin m) ℂ),
      u ≠ 0 ∧ A_lim *ᵥ u = lam • u ∧
      (Q⁻¹ : GL (Fin (m + 1)) ℂ).val *ᵥ Pi.single 0 1 = u ∧
      Q.val * Alim_s * (Q⁻¹ : GL (Fin (m + 1)) ℂ).val =
        Matrix.of (fun i j : Fin (m + 1) ↦
          Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0) j)
            (fun i' ↦ Fin.cases 0 (fun j' ↦ B' i' j') j) i) ∧
      (∀ μ : ℂ, B'.charpoly.IsRoot μ → ‖μ‖ < 1) := by
  have hlam_ne : lam ≠ 0 := hdom.ne_zero
  let Alim_s : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := lam⁻¹ • A_lim
  have hAlim_s_mult : Alim_s.charpoly.rootMultiplicity 1 = 1 := by
    have hgen_eq : Module.End.maxGenEigenspace Alim_s.toLin' 1 =
        Module.End.maxGenEigenspace A_lim.toLin' lam := by
      ext z
      simp only [Module.End.mem_maxGenEigenspace]
      constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
      · have h1 : A_lim.toLin' - lam • 1 = lam • (Alim_s.toLin' - (1 : ℂ) • 1) := by
          ext x; simp [Alim_s, smul_sub, smul_smul, mul_inv_cancel₀ hlam_ne]
        rw [h1, smul_pow, LinearMap.smul_apply, hk, smul_zero]
      · have h1 : Alim_s.toLin' - (1 : ℂ) • 1 = lam⁻¹ • (A_lim.toLin' - lam • 1) := by
          ext x; simp [Alim_s, smul_sub, smul_smul, inv_mul_cancel₀ hlam_ne]
        rw [h1, smul_pow, LinearMap.smul_apply, hk, smul_zero]
    rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hgen_eq,
      LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hdom.rootMultiplicity]
  obtain ⟨Q, u, B', hu_ne, hAu_s, hQu, hM00, hM0j, hMi0, hMij, hchar_s⟩ :=
    exists_blockDiag_of_simple_eigenvalue Alim_s 1 hAlim_s_mult
  refine ⟨Q, u, B', hu_ne, ?_, hQu, ?_, ?_⟩
  · calc A_lim *ᵥ u = lam • (Alim_s *ᵥ u) := by
          rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
      _ = lam • u := by rw [hAu_s, one_smul]
  · ext i j
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases (by simp only [Matrix.of_apply, Fin.cases_zero]; exact hM00)
        (fun j' ↦ by simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]; exact hM0j j') j
    · intro i'
      refine Fin.cases
        (by simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]; exact hMi0 i')
        (fun j' ↦ by simp only [Matrix.of_apply, Fin.cases_succ]; exact hMij i' j') j
  · intro μ hμ
    have hμ_ne1 : μ ≠ 1 := by
      intro hEq; subst hEq
      have hdvd : (X - C (1 : ℂ)) ^ 2 ∣ Alim_s.charpoly := by
        rw [hchar_s, sq]; exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.mpr hμ)
      have h2le : 2 ≤ Alim_s.charpoly.rootMultiplicity 1 :=
        (Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic _).ne_zero).mpr hdvd
      omega
    have hroot_s : Alim_s.charpoly.IsRoot μ := by
      rw [hchar_s, Polynomial.IsRoot, Polynomial.eval_mul, hμ, mul_zero]
    have hroot_A : A_lim.charpoly.IsRoot (lam * μ) := by
      rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      have hs : Module.End.HasEigenvalue Alim_s.toLin' μ :=
        (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr (by rwa [Matrix.charpoly_toLin'])
      obtain ⟨z, hz, hzne⟩ := hs.exists_hasEigenvector
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hzne⟩
      simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hz ⊢
      calc A_lim *ᵥ z = lam • (Alim_s *ᵥ z) := by
            rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
        _ = (lam * μ) • z := by rw [hz, smul_smul]
    have hne_lam : lam * μ ≠ lam := fun h ↦
      hμ_ne1 (mul_left_cancel₀ hlam_ne (by simpa using h))
    have hlt := hdom.norm_lt hroot_A hne_lam
    rw [norm_mul] at hlt
    exact (mul_lt_iff_lt_one_right (norm_pos_iff.mpr hlam_ne)).mp hlt

private theorem unit_transpose_mulVec_cons_ne_zero {𝕜 : Type*} [Field 𝕜] {m : ℕ}
    {P₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hP₀ : IsUnit P₀) (s : Fin m → 𝕜) :
    P₀ᵀ *ᵥ Fin.cons (1 : 𝕜) s ≠ 0 := by
  intro h0
  have hP₀T_unit : IsUnit P₀ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hP₀
  obtain ⟨U, hU⟩ := hP₀T_unit
  have h1 := congrArg ((U⁻¹ : GL (Fin (m + 1)) 𝕜).val *ᵥ ·) h0
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← hU, Units.inv_mul, Matrix.one_mulVec] at h1
  have h00 := congrFun h1 0
  simp at h00

private theorem tendsto_finset_sum' {ι α 𝕜 : Type*} [TopologicalSpace 𝕜] [AddCommMonoid 𝕜]
    [ContinuousAdd 𝕜] {l : Filter α} (s : Finset ι) (f : ι → α → 𝕜) (a : ι → 𝕜)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem tendsto_conj_smul {𝕜 : Type*} [TopologicalSpace 𝕜] [CommRing 𝕜]
    [ContinuousAdd 𝕜] [ContinuousMul 𝕜] {m : ℕ}
    (Q Qinv : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (c : 𝕜)
    {A : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {A_lim : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    (hlim : Tendsto A atTop (𝓝 A_lim)) :
    Tendsto (fun n ↦ Q * (c • A n) * Qinv) atTop (𝓝 (Q * (c • A_lim) * Qinv)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  refine tendsto_finset_sum' Finset.univ _ _ fun k _ ↦ ?_
  refine (tendsto_finset_sum' Finset.univ _ _ fun l _ ↦ ?_).mul tendsto_const_nhds
  exact tendsto_const_nhds.mul
    (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) l)) k))

private theorem isUnit_gl_mul {𝕜 : Type*} [Field 𝕜] {m : ℕ}
    (Q : GL (Fin (m + 1)) 𝕜) {B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hB : IsUnit B) :
    IsUnit (Q.val * B) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul]
  have hQdet : Q.val.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det (Units.mul_inv Q)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  exact (isUnit_iff_ne_zero.mpr hQdet).mul ((Matrix.isUnit_iff_isUnit_det B).mp hB)

private theorem smul_vec_ne_zero {𝕜 : Type*} [Field 𝕜] {d : ℕ} {c : 𝕜} {u : Fin d → 𝕜}
    (hc : c ≠ 0) (hu : u ≠ 0) : c • u ≠ 0 := by
  intro h0
  exact hu (funext fun i ↦ (mul_eq_zero.mp (congrFun h0 i)).resolve_left hc)

private theorem vecMulVec_ne_zero_of_ne {𝕜 : Type*} [Field 𝕜] {d : ℕ}
    {u w : Fin d → 𝕜} (hu : u ≠ 0) (hw : w ≠ 0) : Matrix.vecMulVec u w ≠ 0 := by
  intro h0
  have hexu : ∃ i, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  have hexw : ∃ j, w j ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  obtain ⟨i, hi⟩ := hexu; obtain ⟨j, hj⟩ := hexw
  exact mul_ne_zero hi hj (congrFun (congrFun h0 i) j)

private theorem isUnit_matrix_ne_zero {𝕜 : Type*} [Field 𝕜] {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hM : IsUnit M) : M ≠ 0 := by
  intro h0
  rw [h0] at hM
  obtain ⟨U, hU⟩ := hM
  have h1 := Units.mul_inv U
  rw [hU, zero_mul] at h1
  have h00 := congrFun (congrFun h1.symm 0) 0
  simp at h00

private theorem normalize_rankOne_complex {m : ℕ}
    (N : Seminorm ℂ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) (hN : ∀ M, N M = 0 → M = 0)
    {P : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {scale : ℕ → ℂ}
    {u w : Fin (m + 1) → ℂ} (hP : ∀ n, P n ≠ 0) (hscale : ∀ n, scale n ≠ 0)
    (hu : u ≠ 0) (hw : w ≠ 0)
    (htend : Tendsto (fun n ↦ (scale n)⁻¹ • P n) atTop (𝓝 (Matrix.vecMulVec u w))) :
    Tendsto
      (fun n ↦ (((‖scale n‖ : ℂ) / scale n) / (N (P n) : ℂ)) • P n)
      atTop (𝓝 (Matrix.vecMulVec (((N (Matrix.vecMulVec u w) : ℂ)⁻¹) • u) w)) := by
  have hnorm_uw : 0 < N (Matrix.vecMulVec u w) := seminorm_pos hN (vecMulVec_ne_zero_of_ne hu hw)
  have hnorm_tend : Tendsto (fun n ↦ N ((scale n)⁻¹ • P n)) atTop (𝓝 (N (Matrix.vecMulVec u w))) :=
    ((seminorm_continuous_matrix N).tendsto _).comp htend
  have hdiv_tend : Tendsto
      (fun n ↦ ((N ((scale n)⁻¹ • P n) : ℂ)⁻¹) • ((scale n)⁻¹ • P n))
      atTop (𝓝 (((N (Matrix.vecMulVec u w) : ℂ)⁻¹) • Matrix.vecMulVec u w)) :=
    ((Complex.continuous_ofReal.tendsto _ |>.comp hnorm_tend).inv₀
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_uw))).smul htend
  have htarget_v : ((N (Matrix.vecMulVec u w) : ℂ)⁻¹) • Matrix.vecMulVec u w =
      Matrix.vecMulVec (((N (Matrix.vecMulVec u w) : ℂ)⁻¹) • u) w := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [htarget_v] at hdiv_tend
  refine hdiv_tend.congr fun n ↦ ?_
  have hnormP_ne : (N (P n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (seminorm_pos hN (hP n)))
  have hs_ne : scale n ≠ 0 := hscale n
  have hns_ne : (‖scale n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs_ne)
  rw [smul_smul, map_smul_eq_mul, norm_inv]
  congr 1
  push_cast
  field_simp [hnormP_ne, hs_ne, hns_ne]

/-- **Friedland's Theorem (`thm:Friedland`, `main.tex:243-249`), complex projective version**:
for `A(n) ∈ GL_d(ℂ)` tending to `A_lim` with unique simple dominant eigenvalue `lam ≠ 0`, and any
positive-definite matrix norm `N`, there exist nonzero `v, w ∈ ℂ^d` with `A_lim v = lam v` and
unit phases `θ(n) ∈ S¹` such that `θ(n) (A(n) ⋯ A(0)) / N(A(n) ⋯ A(0)) → v wᵀ`. -/
theorem friedland_theorem_complex {d : ℕ} [NeZero d]
    (N : Seminorm ℂ (Matrix (Fin d) (Fin d) ℂ)) (hN : ∀ M, N M = 0 → M = 0)
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {A_lim : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ}
    (hunit : ∀ n, IsUnit (A n)) (hlim : IsPoincareType A A_lim)
    (hdom : IsUniqueSimpleDominantEigenvalue A_lim lam) :
    ∃ (v w : Fin d → ℂ) (θ : ℕ → ℂ),
      v ≠ 0 ∧ w ≠ 0 ∧ A_lim *ᵥ v = lam • v ∧ (∀ n, ‖θ n‖ = 1) ∧
      Tendsto (fun n ↦ (θ n / (N (matProd A (n + 1)) : ℂ)) • matProd A (n + 1)) atTop
        (𝓝 (Matrix.vecMulVec v w)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hlam_ne : lam ≠ 0 := hdom.ne_zero
  obtain ⟨Q, u, B', hu_ne, hAu, hQu, hlim_eq, hB'_spec⟩ := scaled_block_spec_complex hdom
  let As : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun n ↦ lam⁻¹ • A n
  let M : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun n ↦ Q.val * As n * (Q⁻¹ : GL (Fin (m + 1)) ℂ).val
  have hM_lim : Tendsto M atTop (𝓝 (Matrix.of fun i j : Fin (m + 1) ↦
      Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ B' i' j') j) i)) := by
    rw [← hlim_eq]
    exact tendsto_conj_smul Q.val (Q⁻¹ : GL (Fin (m + 1)) ℂ).val lam⁻¹ hlim.tendsto
  obtain ⟨N₀, s_inf, hR00_ne, _, hR_tend⟩ := moebius_contraction_limit M B' hB'_spec hM_lim
  let P₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Q.val * matProd As N₀
  have hAs_unit : ∀ k, IsUnit (As k) := fun k ↦ isUnit_smul_matrix (inv_ne_zero hlam_ne) (hunit k)
  have hprod_unit : IsUnit (matProd As N₀) := isUnit_matProd hAs_unit N₀
  have hP₀_unit : IsUnit P₀ := isUnit_gl_mul Q hprod_unit
  let w : Fin (m + 1) → ℂ := P₀ᵀ *ᵥ Fin.cons 1 s_inf
  have hw_ne : w ≠ 0 := unit_transpose_mulVec_cons_ne_zero hP₀_unit s_inf
  have hnorm_uw : 0 < N (Matrix.vecMulVec u w) :=
    seminorm_pos hN (vecMulVec_ne_zero_of_ne hu_ne hw_ne)
  let scale : ℕ → ℂ := fun n ↦
    if N₀ ≤ n then lam ^ (n + 1) * matStepProd M N₀ (n - N₀ + 1) 0 0 else 1
  have hscale_ne : ∀ n, scale n ≠ 0 := fun n ↦ by
    dsimp only [scale]; split_ifs
    · exact mul_ne_zero (pow_ne_zero _ hlam_ne) (hR00_ne _)
    · exact one_ne_zero
  have hscaled_tend : Tendsto (fun n ↦ (scale n)⁻¹ • matProd A (n + 1)) atTop
      (𝓝 (Matrix.vecMulVec u w)) :=
    pullback_rankOne_limit hlam_ne Q u hQu M (fun _ ↦ rfl) P₀ rfl w rfl scale
      (fun n hn ↦ by simp [scale, hn]) hR_tend
  let v : Fin (m + 1) → ℂ := ((N (Matrix.vecMulVec u w) : ℂ)⁻¹) • u
  let θ : ℕ → ℂ := fun n ↦ (‖scale n‖ : ℂ) / scale n
  have hv_ne : v ≠ 0 :=
    smul_vec_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_uw))) hu_ne
  have hAv : A_lim *ᵥ v = lam • v := by
    dsimp only [v]
    rw [Matrix.mulVec_smul, hAu, smul_comm]
  have hθ_norm : ∀ n, ‖θ n‖ = 1 := fun n ↦ by
    dsimp only [θ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hscale_ne n))]
  have htend : Tendsto (fun n ↦ (θ n / (N (matProd A (n + 1)) : ℂ)) • matProd A (n + 1)) atTop
      (𝓝 (Matrix.vecMulVec v w)) :=
    normalize_rankOne_complex N hN (fun n ↦ isUnit_matrix_ne_zero (isUnit_matProd hunit (n + 1)))
      hscale_ne hu_ne hw_ne hscaled_tend
  exact ⟨v, w, θ, hv_ne, hw_ne, hAv, hθ_norm, htend⟩

/-- Auxiliary real spectral reduction for a matrix with unique simple dominant eigenvalue
`lam > 0` and prescribed eigenvector `e ≠ 0`. -/
private theorem scaled_block_spec_real {m : ℕ}
    {A_lim : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam : ℝ} {e : Fin (m + 1) → ℝ}
    (hdom : HasUniqueSimpleDominantEigenvalue A_lim lam) (hlam : 0 < lam)
    (he_ne : e ≠ 0) (he_eig : A_lim *ᵥ e = lam • e) :
    let Alim_s : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := lam⁻¹ • A_lim
    ∃ (Q : GL (Fin (m + 1)) ℝ) (u : Fin (m + 1) → ℝ) (α : ℝ) (B' : Matrix (Fin m) (Fin m) ℝ),
      u ≠ 0 ∧ α ≠ 0 ∧ u = α • e ∧
      (Q⁻¹ : GL (Fin (m + 1)) ℝ).val *ᵥ Pi.single 0 1 = u ∧
      (Q.val * Alim_s * (Q⁻¹ : GL (Fin (m + 1)) ℝ).val).map
        Complex.ofReal =
        Matrix.of (fun i j : Fin (m + 1) ↦
          Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0) j)
            (fun i' ↦ Fin.cases 0 (fun j' ↦ (B'.map Complex.ofReal) i' j') j) i) ∧
      (∀ μ : ℂ, (B'.map Complex.ofReal).charpoly.IsRoot μ → ‖μ‖ < 1) := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  let Alim_s : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := lam⁻¹ • A_lim
  have hmultR : A_lim.charpoly.rootMultiplicity lam = 1 := by
    have h1 : (A_lim.map Complex.ofRealHom).charpoly.rootMultiplicity (lam : ℂ) = 1 :=
      hdom.rootMultiplicity
    rw [Matrix.charpoly_map A_lim Complex.ofRealHom, rootMultiplicity_map_ofReal] at h1
    exact h1
  have hAlim_s_mult : Alim_s.charpoly.rootMultiplicity 1 = 1 := by
    have hgen_eq : Module.End.maxGenEigenspace Alim_s.toLin' 1 =
        Module.End.maxGenEigenspace A_lim.toLin' lam := by
      ext z
      simp only [Module.End.mem_maxGenEigenspace]
      constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
      · have h1 : A_lim.toLin' - lam • 1 = lam • (Alim_s.toLin' - (1 : ℝ) • 1) := by
          ext x; simp [Alim_s, smul_sub, smul_smul, mul_inv_cancel₀ hlam_ne]
        rw [h1, smul_pow, LinearMap.smul_apply, hk, smul_zero]
      · have h1 : Alim_s.toLin' - (1 : ℝ) • 1 = lam⁻¹ • (A_lim.toLin' - lam • 1) := by
          ext x; simp [Alim_s, smul_sub, smul_smul, inv_mul_cancel₀ hlam_ne]
        rw [h1, smul_pow, LinearMap.smul_apply, hk, smul_zero]
    rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hgen_eq,
      LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hmultR]
  obtain ⟨Q, u, B', hu_ne, hAu_s, hQu, hM00, hM0j, hMi0, hMij, hchar_s⟩ :=
    exists_blockDiag_of_simple_eigenvalue Alim_s 1 hAlim_s_mult
  have hAu : A_lim *ᵥ u = lam • u := by
    calc A_lim *ᵥ u = lam • (Alim_s *ᵥ u) := by
          rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
      _ = lam • u := by rw [hAu_s, one_smul]
  have hu_smul_e : ∃ α : ℝ, α ≠ 0 ∧ u = α • e := by
    have hker_le : Module.finrank ℝ (Module.End.eigenspace A_lim.toLin' lam) ≤ 1 :=
      (LinearMap.finrank_eigenspace_le _ _).trans (by rw [Matrix.charpoly_toLin', hmultR])
    have he_mem : e ∈ Module.End.eigenspace A_lim.toLin' lam := by
      simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using he_eig
    have hu_mem : u ∈ Module.End.eigenspace A_lim.toLin' lam := by
      simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hAu
    have hnot_ind : ¬ LinearIndependent ℝ ![
        (⟨e, he_mem⟩ : Module.End.eigenspace A_lim.toLin' lam), ⟨u, hu_mem⟩] := by
      intro hind
      have h2le : 2 ≤ Module.finrank ℝ (Module.End.eigenspace A_lim.toLin' lam) := by
        simpa using hind.fintype_card_le_finrank
      omega
    rw [Fintype.linearIndependent_iff] at hnot_ind
    push Not at hnot_ind
    obtain ⟨g, hg, i, hgi⟩ := hnot_ind
    have hval : g 0 • e + g 1 • u = 0 := by
      simpa [Fin.sum_univ_two] using congrArg Subtype.val hg
    have hg1 : g 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero] at hval
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hval).resolve_right he_ne
      fin_cases i
      · exact hgi hg0
      · exact hgi h1
    refine ⟨-(g 0 / g 1), ?_, ?_⟩
    · intro h0
      have hg0 : g 0 = 0 := (div_eq_zero_iff.mp (neg_eq_zero.mp h0)).resolve_right hg1
      rw [hg0, zero_smul, zero_add] at hval
      exact hu_ne ((smul_eq_zero.mp hval).resolve_left hg1)
    · have h1 : g 1 • u = (-g 0) • e := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hval
      calc u = (g 1)⁻¹ • (g 1 • u) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
        _ = (-(g 0 / g 1)) • e := by rw [h1, smul_smul]; congr 1; ring
  obtain ⟨α, hα_ne, hu_eq⟩ := hu_smul_e
  refine ⟨Q, u, α, B', hu_ne, hα_ne, hu_eq, hQu, ?_, ?_⟩
  · ext i j
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · simp only [Matrix.map_apply, Matrix.of_apply, Fin.cases_zero]
        exact congrArg Complex.ofReal hM00
      · intro j'
        simp only [Matrix.map_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
        exact congrArg Complex.ofReal (hM0j j')
    · intro i'
      refine Fin.cases ?_ ?_ j
      · simp only [Matrix.map_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
        exact congrArg Complex.ofReal (hMi0 i')
      · intro j'
        simp only [Matrix.map_apply, Matrix.of_apply, Fin.cases_succ]
        exact congrArg Complex.ofReal (hMij i' j')
  · intro μ hμ
    have hchar_C : (Alim_s.map Complex.ofReal).charpoly =
        (X - C (1 : ℂ)) * (B'.map Complex.ofReal).charpoly := by
      change (Alim_s.map Complex.ofRealHom).charpoly =
        (X - C (1 : ℂ)) * (B'.map Complex.ofRealHom).charpoly
      rw [Matrix.charpoly_map Alim_s Complex.ofRealHom, hchar_s, Polynomial.map_mul,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_one,
        ← Matrix.charpoly_map B' Complex.ofRealHom]
    have hmult_sC : (Alim_s.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
      have hmap : (Alim_s.map Complex.ofReal).charpoly = Alim_s.charpoly.map Complex.ofRealHom :=
        Matrix.charpoly_map Alim_s Complex.ofRealHom
      rw [hmap, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, rootMultiplicity_map_ofReal, hAlim_s_mult]
    have hμ_ne1 : μ ≠ 1 := by
      intro hEq; subst hEq
      have hdvd : (X - C (1 : ℂ)) ^ 2 ∣ (Alim_s.map Complex.ofReal).charpoly := by
        rw [hchar_C, sq]; exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.mpr hμ)
      have h2le : 2 ≤ (Alim_s.map Complex.ofReal).charpoly.rootMultiplicity 1 :=
        (Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic _).ne_zero).mpr hdvd
      omega
    have hroot_s : (Alim_s.map Complex.ofReal).charpoly.IsRoot μ := by
      rw [hchar_C, Polynomial.IsRoot, Polynomial.eval_mul, hμ, mul_zero]
    have hroot_A : (A_lim.map Complex.ofReal).charpoly.IsRoot ((lam : ℂ) * μ) := by
      rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      have hs : Module.End.HasEigenvalue (Alim_s.map Complex.ofReal).toLin' μ :=
        (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr (by rwa [Matrix.charpoly_toLin'])
      obtain ⟨z, hz, hzne⟩ := hs.exists_hasEigenvector
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hzne⟩
      simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hz ⊢
      have hAlim_eq : Alim_s.map Complex.ofReal = (lam : ℂ)⁻¹ • (A_lim.map Complex.ofReal) := by
        ext i j; simp [Alim_s]
      rw [hAlim_eq, Matrix.smul_mulVec] at hz
      calc (A_lim.map Complex.ofReal) *ᵥ z
          = (lam : ℂ) • ((lam : ℂ)⁻¹ • ((A_lim.map Complex.ofReal) *ᵥ z)) := by
              rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlam_ne), one_smul]
        _ = ((lam : ℂ) * μ) • z := by rw [hz, smul_smul]
    have hne_lam : (lam : ℂ) * μ ≠ (lam : ℂ) := fun h ↦
      hμ_ne1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hlam_ne) (by simpa using h))
    have hlt := hdom.norm_lt hroot_A hne_lam
    rw [norm_mul] at hlt
    exact (mul_lt_iff_lt_one_right (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hlam_ne))).mp hlt

private theorem normalize_rankOne_real {m : ℕ}
    (N : Seminorm ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) (hN : ∀ M, N M = 0 → M = 0)
    {P : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {scale : ℕ → ℝ}
    {u e w₀ : Fin (m + 1) → ℝ} {α : ℝ}
    (hscale : ∀ n, 0 < scale n) (hu : u ≠ 0) (hw₀ : w₀ ≠ 0) (hu_eq : u = α • e)
    (htend : Tendsto (fun n ↦ (scale n)⁻¹ • P n) atTop (𝓝 (Matrix.vecMulVec u w₀))) :
    Tendsto (fun n ↦ (N (P n))⁻¹ • P n) atTop
      (𝓝 (Matrix.vecMulVec ((N (Matrix.vecMulVec u w₀))⁻¹ • e) (α • w₀))) := by
  have hnorm_pos : 0 < N (Matrix.vecMulVec u w₀) := seminorm_pos hN (vecMulVec_ne_zero_of_ne hu hw₀)
  have hnorm_tend : Tendsto (fun n ↦ N ((scale n)⁻¹ • P n)) atTop (𝓝 (N (Matrix.vecMulVec u w₀))) :=
    ((seminorm_continuous_matrix N).tendsto _).comp htend
  have hdiv : Tendsto
      (fun n ↦ (N ((scale n)⁻¹ • P n))⁻¹ • ((scale n)⁻¹ • P n))
      atTop (𝓝 ((N (Matrix.vecMulVec u w₀))⁻¹ • Matrix.vecMulVec u w₀)) :=
    (hnorm_tend.inv₀ (ne_of_gt hnorm_pos)).smul htend
  have htarget : (N (Matrix.vecMulVec u w₀))⁻¹ • Matrix.vecMulVec u w₀ =
      Matrix.vecMulVec ((N (Matrix.vecMulVec u w₀))⁻¹ • e) (α • w₀) := by
    ext i j; simp [hu_eq, Matrix.vecMulVec_apply]; ring
  rw [htarget] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [smul_smul, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (hscale n))),
    mul_inv, inv_inv]
  congr 1
  have hs_ne : scale n ≠ 0 := ne_of_gt (hscale n)
  field_simp [hs_ne]

private theorem real_moebius_limit {m : ℕ}
    {Mr : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {B' : Matrix (Fin m) (Fin m) ℝ}
    (hB'C_spec : ∀ μ : ℂ, (B'.map Complex.ofReal).charpoly.IsRoot μ → ‖μ‖ < 1)
    (hMr_lim : Tendsto (fun n ↦ (Mr n).map Complex.ofReal) atTop
      (𝓝 (Matrix.of fun i j : Fin (m + 1) ↦
      Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ (B'.map Complex.ofReal) i' j') j) i))) :
    ∃ (N₀ : ℕ) (s_inf : Fin m → ℝ),
      (∀ n, 0 < matStepProd Mr N₀ (n + 1) 0 0) ∧
      Tendsto (fun n ↦ (matStepProd Mr N₀ (n + 1) 0 0)⁻¹ • matStepProd Mr N₀ (n + 1))
        atTop (𝓝 (Matrix.vecMulVec (Pi.single 0 1) (Fin.cons 1 s_inf))) := by
  let Mc : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun n ↦ (Mr n).map Complex.ofReal
  obtain ⟨N₀, s_infC, _, hreal_res, hRc_tend⟩ :=
    moebius_contraction_limit Mc (B'.map Complex.ofReal) hB'C_spec hMr_lim
  obtain ⟨hR00_pos, _⟩ := hreal_res (fun _ _ _ ↦ rfl)
  have hstep_map : ∀ k : ℕ, matStepProd Mc N₀ k = (matStepProd Mr N₀ k).map Complex.ofReal := by
    intro k
    induction k with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ k ih =>
      rw [matStepProd_succ, matStepProd_succ, ih]
      ext i j; simp [Mc, Matrix.mul_apply]
  let s_inf : Fin m → ℝ := fun i ↦ (s_infC i).re
  refine ⟨N₀, s_inf, fun n ↦ ?_, ?_⟩
  · have h1 := (hR00_pos n).1; rw [hstep_map] at h1; simpa using h1
  · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hij : Tendsto
        (fun n ↦ (((matStepProd Mc N₀ (n + 1) 0 0)⁻¹ • matStepProd Mc N₀ (n + 1)) i j).re)
        atTop (𝓝 (((Matrix.vecMulVec (Pi.single 0 1) (Fin.cons 1 s_infC) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i j).re)) :=
      (Complex.continuous_re.tendsto _).comp
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hRc_tend) i)) j)
    have htarget : ((Matrix.vecMulVec (Pi.single 0 1) (Fin.cons 1 s_infC) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i j).re =
        Matrix.vecMulVec (Pi.single 0 1) (Fin.cons 1 s_inf) i j := by
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp [Matrix.vecMulVec_apply]
        · intro j'; simp [Matrix.vecMulVec_apply, s_inf]
      · intro i'; simp [Matrix.vecMulVec_apply]
    rw [htarget] at hij
    refine hij.congr fun n ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, hstep_map, Matrix.map_apply]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Friedland's Theorem (`thm:Friedland`, `main.tex:243-249`), real positive-eigenvalue version**:
for real invertible matrices `A(n) ∈ GL_d(ℝ)` tending to `A` with unique simple dominant
eigenvalue `lam > 0` and prescribed real eigenvector `e ≠ 0` (`A e = lam e`), the **literal**
unadjusted ratio `(A(n) ⋯ A(0)) / N(A(n) ⋯ A(0))` converges to `(c • e) wᵀ` with `c > 0` and
`w ≠ 0` in every positive-definite real matrix norm `N`. -/
theorem friedland_theorem_real_pos_of_eigvec {d : ℕ} [NeZero d]
    (N : Seminorm ℝ (Matrix (Fin d) (Fin d) ℝ)) (hN : ∀ M, N M = 0 → M = 0)
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {A_lim : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    {e : Fin d → ℝ}
    (hunit : ∀ n, IsUnit (A n)) (hlim : IsPoincareType A A_lim)
    (hdom : HasUniqueSimpleDominantEigenvalue A_lim lam) (hlam : 0 < lam)
    (he_ne : e ≠ 0) (he_eig : A_lim *ᵥ e = lam • e) :
    ∃ (c : ℝ) (w : Fin d → ℝ),
      0 < c ∧ w ≠ 0 ∧
      Tendsto (fun n ↦ (N (matProd A (n + 1)))⁻¹ • matProd A (n + 1)) atTop
        (𝓝 (Matrix.vecMulVec (c • e) w)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  obtain ⟨Q, u, α, B', hu_ne, hα_ne, hu_eq, hQu, hlim_eq, hB'C_spec⟩ :=
    scaled_block_spec_real hdom hlam he_ne he_eig
  let As : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun n ↦ lam⁻¹ • A n
  let Mr : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun n ↦ Q.val * As n * (Q⁻¹ : GL (Fin (m + 1)) ℝ).val
  have hMc_lim : Tendsto (fun n ↦ (Mr n).map Complex.ofReal) atTop
      (𝓝 (Matrix.of fun i j : Fin (m + 1) ↦
        Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0) j)
          (fun i' ↦ Fin.cases 0 (fun j' ↦ (B'.map Complex.ofReal) i' j') j) i)) := by
    have hMr_lim :
        Tendsto Mr atTop (𝓝 (Q.val * (lam⁻¹ • A_lim) * (Q⁻¹ : GL (Fin (m + 1)) ℝ).val)) :=
      tendsto_conj_smul Q.val (Q⁻¹ : GL (Fin (m + 1)) ℝ).val lam⁻¹ hlim.tendsto
    rw [← hlim_eq]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    exact (Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hMr_lim) i)) j)
  obtain ⟨N₀, s_inf, hR00_re_pos, hRr_tend⟩ := real_moebius_limit hB'C_spec hMc_lim
  let P₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Q.val * matProd As N₀
  have hAs_unit : ∀ k, IsUnit (As k) := fun k ↦ isUnit_smul_matrix (inv_ne_zero hlam_ne) (hunit k)
  have hprod_unit : IsUnit (matProd As N₀) := isUnit_matProd hAs_unit N₀
  have hP₀_unit : IsUnit P₀ := isUnit_gl_mul Q hprod_unit
  let w₀ : Fin (m + 1) → ℝ := P₀ᵀ *ᵥ Fin.cons 1 s_inf
  have hw₀_ne : w₀ ≠ 0 := unit_transpose_mulVec_cons_ne_zero hP₀_unit s_inf
  let scale : ℕ → ℝ := fun n ↦
    if N₀ ≤ n then lam ^ (n + 1) * matStepProd Mr N₀ (n - N₀ + 1) 0 0 else 1
  have hscale_pos : ∀ n, 0 < scale n := fun n ↦ by
    dsimp only [scale]; split_ifs
    · exact mul_pos (pow_pos hlam _) (hR00_re_pos _)
    · exact zero_lt_one
  have hscaled_tend : Tendsto (fun n ↦ (scale n)⁻¹ • matProd A (n + 1)) atTop
      (𝓝 (Matrix.vecMulVec u w₀)) :=
    pullback_rankOne_limit hlam_ne Q u hQu Mr (fun _ ↦ rfl) P₀ rfl w₀ rfl scale
      (fun n hn ↦ by simp [scale, hn]) hRr_tend
  have hnorm_pos : 0 < N (Matrix.vecMulVec u w₀) :=
    seminorm_pos hN (vecMulVec_ne_zero_of_ne hu_ne hw₀_ne)
  let c : ℝ := (N (Matrix.vecMulVec u w₀))⁻¹
  let w : Fin (m + 1) → ℝ := α • w₀
  have hc_pos : 0 < c := inv_pos.mpr hnorm_pos
  have hw_ne : w ≠ 0 := smul_vec_ne_zero hα_ne hw₀_ne
  have htend : Tendsto (fun n ↦ (N (matProd A (n + 1)))⁻¹ • matProd A (n + 1)) atTop
      (𝓝 (Matrix.vecMulVec (c • e) w)) :=
    normalize_rankOne_real N hN hscale_pos hu_ne hw₀_ne hu_eq hscaled_tend
  exact ⟨c, w, hc_pos, hw_ne, htend⟩

/-- **Friedland's Theorem (`thm:Friedland`, `main.tex:243-249`), real signed version**: for real
invertible matrices `A(n) ∈ GL_d(ℝ)` tending to `A` with unique simple dominant eigenvalue
`lam ≠ 0` and right eigenvector `e`, the sign-adjusted ratio
`(sgn lam)^{n+1} (A(n) ⋯ A(0)) / N(A(n) ⋯ A(0))` converges to `(c • e) wᵀ` with `c > 0` and
`w ≠ 0` in every positive-definite real matrix norm `N`. -/
theorem friedland_theorem_real {d : ℕ} [NeZero d]
    (N : Seminorm ℝ (Matrix (Fin d) (Fin d) ℝ)) (hN : ∀ M, N M = 0 → M = 0)
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {A_lim : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    {e : Fin d → ℝ}
    (hunit : ∀ n, IsUnit (A n)) (hlim : IsPoincareType A A_lim)
    (hdom : HasUniqueSimpleDominantEigenvalue A_lim lam)
    (he_ne : e ≠ 0) (he_eig : A_lim *ᵥ e = lam • e) :
    ∃ (c : ℝ) (w : Fin d → ℝ),
      0 < c ∧ w ≠ 0 ∧
      Tendsto (fun n ↦
        ((if 0 < lam then (1 : ℝ) else -1) ^ (n + 1) / N (matProd A (n + 1))) • matProd A (n + 1))
        atTop (𝓝 (Matrix.vecMulVec (c • e) w)) := by
  have hlam_ne : lam ≠ 0 := hdom.ne_zero
  rcases lt_or_gt_of_ne hlam_ne with hneg | hpos
  · -- Apply the positive-eigenvalue theorem to `-A(n) → -A_lim` with dominant `-lam > 0`.
    let An : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n ↦ -A n
    have hAn_unit : ∀ n, IsUnit (An n) := fun n ↦ (hunit n).neg
    have hAn_lim : IsPoincareType An (-A_lim) := isPoincareType_iff.mpr hlim.tendsto.neg
    have hAn_dom : HasUniqueSimpleDominantEigenvalue (-A_lim) (-lam) := by
      have hgen_eq :
          Module.End.maxGenEigenspace ((-A_lim).map Complex.ofReal).toLin' ((-lam : ℝ) : ℂ) =
          Module.End.maxGenEigenspace (A_lim.map Complex.ofReal).toLin' (lam : ℂ) := by
        ext z
        simp only [Module.End.mem_maxGenEigenspace]
        have hneg_map : (-A_lim).map Complex.ofReal = -(A_lim.map Complex.ofReal) := by
          ext i j; simp
        have h1 : ((-A_lim).map Complex.ofReal).toLin' - ((-lam : ℝ) : ℂ) • 1 =
            (-1 : ℂ) • ((A_lim.map Complex.ofReal).toLin' - (lam : ℂ) • 1) := by
          ext x; simp [hneg_map, sub_eq_add_neg]
        constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
        · rw [h1, smul_pow, LinearMap.smul_apply] at hk
          exact (smul_eq_zero.mp hk).resolve_left (pow_ne_zero k (by norm_num))
        · rw [h1, smul_pow, LinearMap.smul_apply, hk, smul_zero]
      rw [hasUniqueSimpleDominantEigenvalue_iff, isUniqueSimpleDominantEigenvalue_iff]
      refine ⟨?_, Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hlam_ne), ?_⟩
      · rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hgen_eq,
          LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hdom.rootMultiplicity]
      · intro ν hν hne
        have hroot_neg : (A_lim.map Complex.ofReal).charpoly.IsRoot (-ν) := by
          rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
          have h1 : Module.End.HasEigenvalue ((-A_lim).map Complex.ofReal).toLin' ν :=
            (Module.End.hasEigenvalue_iff_isRoot_charpoly _ ν).mpr (by rwa [Matrix.charpoly_toLin'])
          obtain ⟨z, hz, hzne⟩ := h1.exists_hasEigenvector
          refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hzne⟩
          simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hz ⊢
          have hneg_map : (-A_lim).map Complex.ofReal = -(A_lim.map Complex.ofReal) := by
            ext i j; simp
          rw [hneg_map, Matrix.neg_mulVec] at hz
          rw [neg_smul, ← hz, neg_neg]
        have hne_lam : -ν ≠ (lam : ℂ) := fun h ↦ hne (by
          rw [Complex.ofReal_neg, ← h, neg_neg])
        have hlt := hdom.norm_lt hroot_neg hne_lam
        simpa [norm_neg] using hlt
    have hAn_eig : (-A_lim) *ᵥ e = (-lam) • e := by
      rw [Matrix.neg_mulVec, he_eig, neg_smul]
    obtain ⟨c, w, hc, hw, htend⟩ :=
      friedland_theorem_real_pos_of_eigvec N hN hAn_unit hAn_lim hAn_dom
        (neg_pos.mpr hneg) he_ne hAn_eig
    have hprod_neg : ∀ k : ℕ, matProd An k = (-1 : ℝ) ^ k • matProd A k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [matProd_succ, matProd_succ, ih, pow_succ']
        calc An k * ((-1 : ℝ) ^ k • matProd A k)
            = ((-1 : ℝ) • A k) * ((-1 : ℝ) ^ k • matProd A k) := by simp [An]
          _ = ((-1 : ℝ) * (-1 : ℝ) ^ k) • (A k * matProd A k) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    refine ⟨c, w, hc, hw, ?_⟩
    have hnot : ¬ (0 < lam) := not_lt.mpr (le_of_lt hneg)
    simp only [hnot, ↓reduceIte]
    refine htend.congr fun n ↦ ?_
    rw [hprod_neg (n + 1), map_smul_eq_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, smul_smul, div_eq_mul_inv, mul_comm]
  · obtain ⟨c, w, hc, hw, htend⟩ :=
      friedland_theorem_real_pos_of_eigvec N hN hunit hlim hdom hpos he_ne he_eig
    refine ⟨c, w, hc, hw, ?_⟩
    simp only [hpos, ↓reduceIte, one_pow, one_div]
    exact htend

/-! ### 3. Genericity and Directional Convergence (`main.tex:248, 494, 512`) -/

/-- For a real recurrence with unique simple dominant eigenvalue `lam > 0`, positive eigenvector
`e > 0`, and Friedland limit vector `w` (`(N (matProd A (n+1)))⁻¹ • matProd A (n+1) → (c • e) wᵀ`),
any initial condition `U₀` with `w ⬝ᵥ U₀ > 0` satisfies `T U_n > 0` eventually and
`d_H(T U_n, T e) → 0` for every matrix `T` with `T e > 0` (`main.tex:512`). -/
theorem tendsto_hilbertDist_of_generic_pos {d : ℕ} [NeZero d]
    (N : Seminorm ℝ (Matrix (Fin d) (Fin d) ℝ))
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {U₀ e w : Fin d → ℝ} {c : ℝ}
    (hc : 0 < c) (hlim : Tendsto (fun n ↦ (N (matProd A (n + 1)))⁻¹ • matProd A (n + 1)) atTop
      (𝓝 (Matrix.vecMulVec (c • e) w)))
    (hwU : 0 < w ⬝ᵥ U₀) (T : Matrix (Fin d) (Fin d) ℝ) (hTe : VecPos (T *ᵥ e)) :
    (∀ᶠ n in atTop, VecPos (T *ᵥ matRecSeq A U₀ n)) ∧
    Tendsto (fun n ↦ hilbertDist (T *ᵥ matRecSeq A U₀ n) (T *ᵥ e)) atTop (𝓝 0) := by
  have hvec_tend : Tendsto
      (fun n ↦ (N (matProd A (n + 1)))⁻¹ • (T *ᵥ matRecSeq A U₀ (n + 1))) atTop
      (𝓝 ((c * (w ⬝ᵥ U₀)) • (T *ᵥ e))) := by
    have hmul : Tendsto (fun n ↦ T *ᵥ (((N (matProd A (n + 1)))⁻¹ • matProd A (n + 1)) *ᵥ U₀))
        atTop (𝓝 (T *ᵥ (Matrix.vecMulVec (c • e) w *ᵥ U₀))) :=
      ((Continuous.matrix_mulVec continuous_const
        (Continuous.matrix_mulVec continuous_id continuous_const)).tendsto _).comp hlim
    have htarget : T *ᵥ (Matrix.vecMulVec (c • e) w *ᵥ U₀) = (c * (w ⬝ᵥ U₀)) • (T *ᵥ e) := by
      have h1 : Matrix.vecMulVec (c • e) w *ᵥ U₀ = (c * (w ⬝ᵥ U₀)) • e := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, Matrix.mulVec_smul]
    rw [htarget] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [matRecSeq_eq_matProd_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]
  have hpos_lim : VecPos ((c * (w ⬝ᵥ U₀)) • (T *ᵥ e)) := hTe.smul (mul_pos hc hwU)
  have hev_scaled : ∀ᶠ n in atTop,
      VecPos ((N (matProd A (n + 1)))⁻¹ • (T *ᵥ matRecSeq A U₀ (n + 1))) :=
    hvec_tend.eventually (isOpen_vecPos.mem_nhds hpos_lim)
  have hnorm_pos_ev : ∀ᶠ n in atTop, 0 < N (matProd A (n + 1)) := by
    filter_upwards [hev_scaled] with n hn
    by_contra hle
    have h0 : N (matProd A (n + 1)) = 0 := le_antisymm (not_lt.mp hle) (apply_nonneg N _)
    have hpos0 : 0 < ((N (matProd A (n + 1)))⁻¹ • (T *ᵥ matRecSeq A U₀ (n + 1))) 0 := hn.apply 0
    rw [h0, _root_.inv_zero, zero_smul, Pi.zero_apply] at hpos0
    exact lt_irrefl (0 : ℝ) hpos0
  have hev_succ : ∀ᶠ n in atTop, VecPos (T *ᵥ matRecSeq A U₀ (n + 1)) := by
    filter_upwards [hev_scaled, hnorm_pos_ev] with n hn hnp
    have h1 := hn.smul hnp
    simpa only [smul_smul, mul_inv_cancel₀ (ne_of_gt hnp), one_smul] using h1
  have hev_pos : ∀ᶠ n in atTop, VecPos (T *ᵥ matRecSeq A U₀ n) := by
    rw [Filter.eventually_atTop] at hev_succ ⊢
    obtain ⟨K, hK⟩ := hev_succ
    exact ⟨K + 1, fun n hn ↦ by
      have : n = (n - 1) + 1 := by omega
      rw [this]; exact hK (n - 1) (by omega)⟩
  have hdist_succ : Tendsto (fun n ↦ hilbertDist (T *ᵥ matRecSeq A U₀ (n + 1)) (T *ᵥ e))
      atTop (𝓝 0) := by
    have h1 := tendsto_hilbertDist hvec_tend tendsto_const_nhds hpos_lim hTe
    have hzero : hilbertDist ((c * (w ⬝ᵥ U₀)) • (T *ᵥ e)) (T *ᵥ e) = 0 :=
      (TauCeti.hilbertProjectiveDist_smul_left (ne_of_gt (mul_pos hc hwU)) _ _).trans
        (TauCeti.hilbertProjectiveDist_self _)
    rw [hzero] at h1
    refine h1.congr' ?_
    filter_upwards [hnorm_pos_ev] with n hnp
    exact TauCeti.hilbertProjectiveDist_smul_left (inv_ne_zero (ne_of_gt hnp)) _ _
  have hdist : Tendsto (fun n ↦ hilbertDist (T *ᵥ matRecSeq A U₀ n) (T *ᵥ e)) atTop (𝓝 0) := by
    rwa [← Filter.tendsto_add_atTop_iff_nat 1]
  exact ⟨hev_pos, hdist⟩

/-- If `lam > 0`, `e > 0`, and `w ⬝ᵥ U₀ < 0`, then `U_n` eventually has negative coordinates, so
the sequence is not nonnegative (`main.tex:512`). -/
theorem exists_not_vecNonneg_of_generic_neg_dot {d : ℕ} [NeZero d]
    (N : Seminorm ℝ (Matrix (Fin d) (Fin d) ℝ))
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {U₀ e w : Fin d → ℝ} {c : ℝ}
    (hc : 0 < c) (he : VecPos e)
    (hlim : Tendsto (fun n ↦ (N (matProd A (n + 1)))⁻¹ • matProd A (n + 1)) atTop
      (𝓝 (Matrix.vecMulVec (c • e) w)))
    (hwU : w ⬝ᵥ U₀ < 0) :
    ∃ n : ℕ, ¬ VecNonneg (matRecSeq A U₀ n) := by
  have hvec_tend : Tendsto
      (fun n ↦ (((N (matProd A (n + 1)))⁻¹ • matProd A (n + 1)) *ᵥ U₀) 0) atTop
      (𝓝 (c * (w ⬝ᵥ U₀) * e 0)) := by
    have h1 : Tendsto (fun n ↦ (((N (matProd A (n + 1)))⁻¹ • matProd A (n + 1)) *ᵥ U₀) 0) atTop
        (𝓝 ((Matrix.vecMulVec (c • e) w *ᵥ U₀) 0)) :=
      ((continuous_apply (0 : Fin d)).comp
        (Continuous.matrix_mulVec continuous_id continuous_const) |>.tendsto _).comp hlim
    have hval : (Matrix.vecMulVec (c • e) w *ᵥ U₀) 0 = c * (w ⬝ᵥ U₀) * e 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hval] at h1
  have hneg : c * (w ⬝ᵥ U₀) * e 0 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hwU) (he.apply 0)
  obtain ⟨n, hn⟩ := (hvec_tend.eventually (gt_mem_nhds hneg)).exists
  refine ⟨n + 1, fun hnn ↦ ?_⟩
  have hcoord : 0 ≤ matRecSeq A U₀ (n + 1) 0 := hnn.apply 0
  rw [matRecSeq_eq_matProd_mulVec] at hcoord
  have hge : 0 ≤ (N (matProd A (n + 1)))⁻¹ * (matProd A (n + 1) *ᵥ U₀) 0 :=
    mul_nonneg (inv_nonneg.mpr (apply_nonneg N _)) hcoord
  rw [Matrix.smul_mulVec] at hn
  simp only [Pi.smul_apply, smul_eq_mul] at hn
  linarith

/-- If `lam < 0`, `e > 0`, and `U₀` is generic (`w ⬝ᵥ U₀ ≠ 0`), then `U_n` alternates sign and
therefore cannot stay nonnegative (`main.tex:494`). -/
theorem exists_not_vecNonneg_of_generic_neg_eig {d : ℕ} [NeZero d]
    (N : Seminorm ℝ (Matrix (Fin d) (Fin d) ℝ))
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {U₀ e w : Fin d → ℝ} {c : ℝ}
    (hc : 0 < c) (he : VecPos e)
    (hlim : Tendsto
      (fun n ↦ ((-1 : ℝ) ^ (n + 1) / N (matProd A (n + 1))) • matProd A (n + 1)) atTop
      (𝓝 (Matrix.vecMulVec (c • e) w)))
    (hwU : w ⬝ᵥ U₀ ≠ 0) :
    ∃ n : ℕ, ¬ VecNonneg (matRecSeq A U₀ n) := by
  have hvec_tend : Tendsto
      (fun n ↦ ((((-1 : ℝ) ^ (n + 1) / N (matProd A (n + 1))) • matProd A (n + 1)) *ᵥ U₀) 0) atTop
      (𝓝 (c * (w ⬝ᵥ U₀) * e 0)) := by
    have h1 : Tendsto
        (fun n ↦ ((((-1 : ℝ) ^ (n + 1) / N (matProd A (n + 1))) • matProd A (n + 1)) *ᵥ U₀) 0)
        atTop (𝓝 ((Matrix.vecMulVec (c • e) w *ᵥ U₀) 0)) :=
      ((continuous_apply (0 : Fin d)).comp
        (Continuous.matrix_mulVec continuous_id continuous_const) |>.tendsto _).comp hlim
    have hval : (Matrix.vecMulVec (c • e) w *ᵥ U₀) 0 = c * (w ⬝ᵥ U₀) * e 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hval] at h1
  rcases lt_or_gt_of_ne hwU with hneg | hpos
  · have hlim_neg : c * (w ⬝ᵥ U₀) * e 0 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hneg) (he.apply 0)
    have hev := hvec_tend.eventually (gt_mem_nhds hlim_neg)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    let n := 2 * K + 1
    have hn := hK n (by omega)
    have hsign : (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [show n + 1 = 2 * (K + 1) by omega, pow_mul]; norm_num
    rw [hsign, one_div, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hn
    refine ⟨n + 1, fun hnn ↦ ?_⟩
    have hcoord := hnn.apply 0
    rw [matRecSeq_eq_matProd_mulVec] at hcoord
    have hge : 0 ≤ (N (matProd A (n + 1)))⁻¹ * (matProd A (n + 1) *ᵥ U₀) 0 :=
      mul_nonneg (inv_nonneg.mpr (apply_nonneg N _)) hcoord
    linarith
  · have hlim_pos : 0 < c * (w ⬝ᵥ U₀) * e 0 := mul_pos (mul_pos hc hpos) (he.apply 0)
    have hev := hvec_tend.eventually (lt_mem_nhds hlim_pos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    let n := 2 * K
    have hn := hK n (by omega)
    have hsign : (-1 : ℝ) ^ (n + 1) = -1 := by
      rw [show n + 1 = 2 * K + 1 by omega, pow_succ', pow_mul]; norm_num
    rw [hsign, neg_div, one_div, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, neg_mul] at hn
    refine ⟨n + 1, fun hnn ↦ ?_⟩
    have hcoord := hnn.apply 0
    rw [matRecSeq_eq_matProd_mulVec] at hcoord
    have hge : 0 ≤ (N (matProd A (n + 1)))⁻¹ * (matProd A (n + 1) *ᵥ U₀) 0 :=
      mul_nonneg (inv_nonneg.mpr (apply_nonneg N _)) hcoord
    linarith

end Papers.arxiv_2306_05930
