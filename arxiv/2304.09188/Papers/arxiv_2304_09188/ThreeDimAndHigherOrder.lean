module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Stålhammar, Cristiane Morais Smith,
   "Fractal Nodal Band Structures", arXiv:2304.09188 (v4), https://arxiv.org/abs/2304.09188v4,
   DOI: https://doi.org/10.1103/PhysRevResearch.5.043043. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2304_09188.MultibrotLemniscate
public import Papers.arxiv_2304_09188.SymmetriesAndTwoBand

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# 3D Fractal Nodal Contours, Higher-Order Exceptional Points, and Exceptional Surfaces

This module formalizes Sections 3 and 4 of Stålhammar and Morais Smith (`arXiv:2304.09188v4`),
covering:

* **Generic 3D non-Hermitian two-band models** (`genericTwoBandHam`, `genericFractalHam3D`,
  Eqs. (6)–(7)): squared-energy decomposition $\mathrm{Re}(E^2) = \mathbf{d}_R^2 - \mathbf{d}_I^2$
  and $\mathrm{Im}(E^2) = 2 \mathbf{d}_R \cdot \mathbf{d}_I$, defective order-2 exceptional
  contours (`EP2`) along $g(k_z) = 0$ and $|F_n(k_x + i k_y, d)|^2 = r^2$, Fermi surface
  ($\mathrm{Im}(E^2) = 0 \wedge \mathrm{Re}(E^2) < 0$), and $C^m$ regularity.
* **3D $\mathcal{PT}$-symmetric three-band model and `EP3` fractal contours** (`ptThreeBandHam`,
  `ptThreeBandFractalHam`, Eqs. (8)–(9)): exact characteristic polynomial, full algebraic
  classification of $\mathrm{charpoly} = X^3$ (identifying $f_1 = f_2 = 0$, the extra plane
  $f_1 = 0, f_2 = -\Lambda$, and the branch $\beta f_2 = \alpha \Lambda$), nilpotency index 3
  (`IsExceptionalPoint3`, single $3 \times 3$ Jordan block and 1D coalescent eigenspace) at
  $f_1 = f_2 = 0$ for $\alpha, \Lambda \ne 0$, and exact bounded-$f_2$ / large-$|\Lambda|$
  uniqueness theorems.
* **3D $\mathcal{PT}$-symmetric Hermitian two-band model and ordinary nodal points (`ONP`)**
  (`ptHermitianTwoBandHam`, `ptHermitianFractalHam3D`, Eq. (10)): Hermiticity, real
  $\mathcal{PT}$ symmetry, absence of exceptional points, and nondefective nodal fractal contours.
* **3D $\mathcal{PT}$-symmetric surfaces of `EP2`s and nondefective intersection points**
  (`ptSurfaceLinearHam3D`, `ptSurfacePeriodicHam3D`, Fig. 3(b)–(c)): unbounded extension in $k_z$
  for the linear model, bounded momentum cross-sections and $2\pi$-periodicity for the $\sin k_z$
  model, and nondefective intersection points at the origin and $(0, 0, \pi)$.

## Source correspondence

* `Main_Resub.tex` (`arXiv:2304.09188v4`):
  - Section 3, Eq. (6) -> `genericTwoBandHam`, `genericTwoBandHam_sq`,
    `genericTwoBandHam_sq_eq_zero_iff`, `isExceptionalPoint2_genericTwoBandHam_iff`
  - Section 3, Eq. (7) -> `genericFractalHam3D`, `isExceptionalPoint2_genericFractalHam3D_iff`,
    `genericFractalHam3D_fermiSurface_iff`, `contDiff_genericFractalHam3D`
  - Section 4, Eqs. (8)–(9) -> `ptThreeBandHam`, `ptThreeBandHam_charpoly`,
    `ptThreeBandHam_threefold_iff`, `ptThreeBandHam_charpoly_eq_X_pow_three_iff_branches`,
    `isExceptionalPoint3_ptThreeBandHam_zero_iff`,
    `ptThreeBandHam_charpoly_eq_X_pow_three_iff_zero_of_bound`,
    `ptThreeBandHam_charpoly_eq_X_pow_three_iff_zero_of_lower_bound`, `ptThreeBandFractalHam`
  - Section 4, Eq. (10) -> `ptHermitianTwoBandHam`, `isHermitian_ptHermitianTwoBandHam`,
    `not_isExceptionalPoint2_ptHermitianTwoBandHam`, `ptHermitianFractalHam3D`
  - Section 4, Fig. 3(b)–(c) -> `ptSurfaceHam3D`, `ptSurfaceLinearHam3D`,
    `ptSurfacePeriodicHam3D`, `ptSurfaceLinearHam3D_exists_slice`,
    `ptSurfacePeriodicHam3D_bounded_momentum`, `ptSurfaceLinear_inter_periodic_eq_zero`

## Formalization Notes

* In Section 4 (`Eqs. (8)–(9)`), `ptThreeBandHam_charpoly_eq_X_pow_three_iff_branches` and
  `ptThreeBandHam_charpoly_eq_X_pow_three_neg_Lambda` prove that $(f_1, f_2) = (0, -\Lambda)$
  always satisfies `charpoly = X ^ 3` (and an additional $f_1 \ne 0$ branch exists when
  $\beta \ne 0$). Consequently, the paper's informal "for $|\Lambda|$ sufficiently large, the
  solutions are given by $f_1 = f_2 = 0$" is formalized with explicit bounds on $|g(k_z)|$
  relative to $|\Lambda|$ and $\alpha \ne 0$ (`ptThreeBandFractalHam_ep3_iff_of_bound`,
  `ptThreeBandFractalHam_ep3_iff_of_lower_bound`, and
  `ptThreeBandFractalHam_ep3_iff_of_large_Lambda`); genuine `EP3` defectiveness at
  $f_1 = f_2 = 0$ also requires $\alpha \ne 0$ and $\Lambda \ne 0$
  (`isExceptionalPoint3_ptThreeBandHam_zero_iff`).
-/

public section

namespace Papers.arxiv_2304_09188

open scoped ContDiff

/-! ### Algebraic Helpers & Exceptional Point Predicates -/

private theorem ofReal_add_I_mul_ofReal_eq_zero_iff (a b : ℝ) :
    (a : ℂ) + Complex.I * (b : ℂ) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hre := congr_arg Complex.re h
    have him := congr_arg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
    exact ⟨hre, him⟩
  · rintro ⟨rfl, rfl⟩
    simp

private theorem sum_sq_eq_zero_iff (a b : ℝ) : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  · rintro ⟨rfl, rfl⟩
    ring

private theorem multibrotIter_eq_zero_of_normSq {d n : ℕ} {c : ℂ}
    (h : (multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 = 0) :
    multibrotIter d n c = 0 := by
  rcases (sum_sq_eq_zero_iff _ _).mp h with ⟨hre, him⟩
  exact Complex.ext hre him

private theorem charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (M.trace) * Polynomial.X +
        Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  change M.charmatrix.det = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, zero_sub, map_add, map_sub, map_mul, Matrix.trace,
    Matrix.diag_apply, Fin.sum_univ_two]
  ring

private theorem coeff_one_charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.charpoly.coeff 1 = -M.trace := by
  rw [charpoly_fin_two]
  simp [Polynomial.coeff_X_pow]

private theorem eq_of_charpoly_fin_two {M : Matrix (Fin 2) (Fin 2) ℂ}
    {lam : ℂ} (hpoly : M.charpoly = (Polynomial.X - Polynomial.C lam) ^ 2) :
    2 * lam = M.trace := by
  have h1 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 1) hpoly
  rw [coeff_one_charpoly_fin_two] at h1
  have hsq : (Polynomial.X - Polynomial.C lam) ^ 2 =
      Polynomial.X ^ 2 - Polynomial.C (2 * lam) * Polynomial.X + Polynomial.C (lam ^ 2) := by
    simp only [map_mul, map_ofNat, map_pow]; ring
  rw [hsq] at h1
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h1
  norm_num at h1
  linear_combination -h1

/-- Characterization of `IsExceptionalPoint2` via the squared characteristic polynomial
$(X - \lambda)^2$ and defectiveness $M - \lambda I_2 \ne 0$. -/
theorem isExceptionalPoint2_iff_charpoly_sq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsExceptionalPoint2 M ↔
      ∃ lam : ℂ, M.charpoly = (Polynomial.X - Polynomial.C lam) ^ 2 ∧ M - lam • 1 ≠ 0 := by
  rw [isExceptionalPoint2_iff]
  constructor
  · rintro ⟨hH, hne⟩
    exact ⟨M.trace / 2, charpoly_eq_sq_of_hasRepeatedEigenvalue2 hH, hne⟩
  · rintro ⟨lam, hpoly, hne⟩
    have h2lam : 2 * lam = M.trace := eq_of_charpoly_fin_two hpoly
    have hlam : lam = M.trace / 2 := by linear_combination h2lam / 2
    subst hlam
    exact ⟨(hasRepeatedEigenvalue2_iff_charpoly M).mpr ⟨M.trace / 2, hpoly⟩, hne⟩

/-- By Cayley–Hamilton, an `EP2` matrix `M` has `(M - lam • 1) ^ 2 = 0` at its repeated
eigenvalue `lam`. -/
theorem IsExceptionalPoint2.exists_nilpotent_sq {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsExceptionalPoint2 M) :
    ∃ lam : ℂ, M.charpoly = (Polynomial.X - Polynomial.C lam) ^ 2 ∧
      (M - lam • 1) ^ 2 = 0 ∧ M - lam • 1 ≠ 0 := by
  rcases (isExceptionalPoint2_iff_charpoly_sq M).mp hM with ⟨lam, hpoly, hne⟩
  refine ⟨lam, hpoly, ?_, hne⟩
  have hch := Matrix.aeval_self_charpoly M
  rw [hpoly, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] at hch
  exact hch

/-- For a traceless $2 \times 2$ complex matrix, `IsExceptionalPoint2` holds if and only if
`M.charpoly = X ^ 2` and `M ≠ 0`. -/
theorem isExceptionalPoint2_iff_sq_eq_zero_of_trace_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : M.trace = 0) :
    IsExceptionalPoint2 M ↔ M.charpoly = Polynomial.X ^ 2 ∧ M ≠ 0 := by
  rw [isExceptionalPoint2_iff_charpoly_sq]
  constructor
  · rintro ⟨lam, hpoly, hne⟩
    have hlam : lam = 0 := by
      have h2 := eq_of_charpoly_fin_two hpoly
      rw [htr] at h2
      linear_combination h2 / 2
    subst hlam
    simp only [map_zero, sub_zero] at hpoly
    exact ⟨hpoly, by simpa using hne⟩
  · rintro ⟨hpoly, hne⟩
    refine ⟨0, ?_, ?_⟩
    · simp [hpoly]
    · simpa using hne

/-- No $2 \times 2$ Hermitian matrix can host an order-2 exceptional point (`EP2`). -/
theorem isHermitian_not_isExceptionalPoint2 {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : M.IsHermitian) : ¬ IsExceptionalPoint2 M := by
  intro hM
  rcases hM.exists_nilpotent_sq with ⟨lam, hpoly, hsq, hne⟩
  have h2lam : 2 * lam = M.trace := eq_of_charpoly_fin_two hpoly
  have h00 := congr_fun (congr_fun hH.eq 0) 0
  have h01 := congr_fun (congr_fun hH.eq 0) 1
  have h10 := congr_fun (congr_fun hH.eq 1) 0
  have h11 := congr_fun (congr_fun hH.eq 1) 1
  simp only [Matrix.conjTranspose_apply] at h00 h01 h10 h11
  have hstar_tr : star M.trace = M.trace := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h00, h11]
  have hstar_lam : star lam = lam := by
    have hs := congr_arg star h2lam
    rw [star_mul, hstar_tr, show star (2 : ℂ) = 2 by simp, ← h2lam] at hs
    linear_combination hs / 2
  set N : Matrix (Fin 2) (Fin 2) ℂ := M - lam • 1
  have hNH : N.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.conjTranspose_apply, hstar_lam, h00, h01, h10, h11]
  have hNN : N.conjTranspose * N = 0 := by rw [hNH.eq]; simpa [N, sq] using hsq
  apply hne
  ext i j
  have hdiag := congr_arg Complex.re (congr_fun (congr_fun hNN j) j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, Complex.zero_re,
    Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hdiag
  have hs0 : (N 0 j).re ^ 2 + (N 0 j).im ^ 2 + ((N 1 j).re ^ 2 + (N 1 j).im ^ 2) = 0 := by
    linear_combination hdiag
  have hs1 : (N 0 j).re ^ 2 + (N 0 j).im ^ 2 = 0 := by
    nlinarith [sq_nonneg (N 0 j).re, sq_nonneg (N 0 j).im,
      sq_nonneg (N 1 j).re, sq_nonneg (N 1 j).im]
  have hs2 : (N 1 j).re ^ 2 + (N 1 j).im ^ 2 = 0 := by
    nlinarith [sq_nonneg (N 0 j).re, sq_nonneg (N 0 j).im,
      sq_nonneg (N 1 j).re, sq_nonneg (N 1 j).im]
  rcases (sum_sq_eq_zero_iff _ _).mp hs1 with ⟨hre0, him0⟩
  rcases (sum_sq_eq_zero_iff _ _).mp hs2 with ⟨hre1, him1⟩
  fin_cases i
  · exact Complex.ext hre0 him0
  · exact Complex.ext hre1 him1

/-- A $3 \times 3$ complex matrix `M` hosts an order-3 exceptional point (`EP3`) if it has a
threefold repeated eigenvalue $\lambda_0$ with `(M - lam • 1) ^ 3 = 0` and
`(M - lam • 1) ^ 2 ≠ 0`, i.e. a single $3 \times 3$ Jordan block. -/
@[expose] def IsExceptionalPoint3 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ lam : ℂ, M.charpoly = (Polynomial.X - Polynomial.C lam) ^ 3 ∧
    (M - lam • 1) ^ 3 = 0 ∧ (M - lam • 1) ^ 2 ≠ 0

theorem isExceptionalPoint3_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    IsExceptionalPoint3 M ↔
      ∃ lam : ℂ, M.charpoly = (Polynomial.X - Polynomial.C lam) ^ 3 ∧
        (M - lam • 1) ^ 3 = 0 ∧ (M - lam • 1) ^ 2 ≠ 0 :=
  Iff.rfl

private theorem coeff_two_charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M.charpoly.coeff 2 = -M.trace := by
  change M.charmatrix.det.coeff 2 = -M.trace
  rw [Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, Fin.reduceEq, one_ne_zero, zero_sub, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_three]
  have hexp :
      (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) *
          (Polynomial.X - Polynomial.C (M 2 2)) -
        (Polynomial.X - Polynomial.C (M 0 0)) * (-Polynomial.C (M 1 2)) * (-Polynomial.C (M 2 1)) -
        (-Polynomial.C (M 0 1)) * (-Polynomial.C (M 1 0)) * (Polynomial.X - Polynomial.C (M 2 2)) +
        (-Polynomial.C (M 0 1)) * (-Polynomial.C (M 1 2)) * (-Polynomial.C (M 2 0)) +
        (-Polynomial.C (M 0 2)) * (-Polynomial.C (M 1 0)) * (-Polynomial.C (M 2 1)) -
        (-Polynomial.C (M 0 2)) * (Polynomial.X - Polynomial.C (M 1 1)) * (-Polynomial.C (M 2 0)) =
      Polynomial.X ^ 3 - Polynomial.C (M 0 0 + M 1 1 + M 2 2) * Polynomial.X ^ 2 +
        Polynomial.C (M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
          M 1 2 * M 2 1 - M 0 1 * M 1 0 - M 0 2 * M 2 0) * Polynomial.X +
        Polynomial.C (-(M 0 0 * M 1 1 * M 2 2) + M 0 0 * M 1 2 * M 2 1 +
          M 0 1 * M 1 0 * M 2 2 - M 0 1 * M 1 2 * M 2 0 -
          M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0) := by
    simp only [map_add, map_sub, map_mul, map_neg]; ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

private theorem eq_zero_of_charpoly_fin_three {M : Matrix (Fin 3) (Fin 3) ℂ} (htr : M.trace = 0)
    {lam : ℂ} (hpoly : M.charpoly = (Polynomial.X - Polynomial.C lam) ^ 3) : lam = 0 := by
  have h2 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 2) hpoly
  rw [coeff_two_charpoly_fin_three, htr, neg_zero] at h2
  have hcube : (Polynomial.X - Polynomial.C lam) ^ 3 =
      Polynomial.X ^ 3 - Polynomial.C (3 * lam) * Polynomial.X ^ 2 +
        Polynomial.C (3 * lam ^ 2) * Polynomial.X - Polynomial.C (lam ^ 3) := by
    simp only [map_mul, map_ofNat, map_pow]; ring
  rw [hcube] at h2
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h2
  norm_num at h2
  exact h2

/-- For a traceless $3 \times 3$ complex matrix, `IsExceptionalPoint3` simplifies to
`M.charpoly = X ^ 3 ∧ M ^ 2 ≠ 0` (since `M ^ 3 = 0` follows from Cayley–Hamilton). -/
theorem isExceptionalPoint3_iff_of_trace_eq_zero {M : Matrix (Fin 3) (Fin 3) ℂ}
    (htr : M.trace = 0) :
    IsExceptionalPoint3 M ↔ M.charpoly = Polynomial.X ^ 3 ∧ M ^ 2 ≠ 0 := by
  constructor
  · rintro ⟨lam, hpoly, _, hsq⟩
    have hlam : lam = 0 := eq_zero_of_charpoly_fin_three htr hpoly
    subst hlam
    simp only [map_zero, sub_zero] at hpoly
    exact ⟨hpoly, by simpa using hsq⟩
  · rintro ⟨hpoly, hsq⟩
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [hpoly]
    · have hch := Matrix.aeval_self_charpoly M
      rw [hpoly, map_pow, Polynomial.aeval_X] at hch
      simpa using hch
    · simpa using hsq

/-! ### Section 3: Generic 3D Two-Band Non-Hermitian Model and Embedded Fractal Contours -/

/-- Standard Euclidean inner product on $\mathbb{R}^3$. -/
@[expose] def dotReal3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem dotReal3_def (u v : Fin 3 → ℝ) :
    dotReal3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := rfl

@[simp]
theorem dotReal3_apply (u v : Fin 3 → ℝ) :
    dotReal3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := rfl

theorem dotReal3_comm (u v : Fin 3 → ℝ) : dotReal3 u v = dotReal3 v u := by
  simp only [dotReal3_apply]; ring

/-- Squared Euclidean norm on $\mathbb{R}^3$. -/
@[expose] def normSqReal3 (u : Fin 3 → ℝ) : ℝ :=
  dotReal3 u u

theorem normSqReal3_def (u : Fin 3 → ℝ) : normSqReal3 u = dotReal3 u u := rfl

@[simp]
theorem normSqReal3_apply (u : Fin 3 → ℝ) :
    normSqReal3 u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  simp only [normSqReal3, dotReal3_apply]; ring

theorem normSqReal3_nonneg (u : Fin 3 → ℝ) : 0 ≤ normSqReal3 u := by
  rw [normSqReal3_apply]; positivity

theorem normSqReal3_eq_zero_iff (u : Fin 3 → ℝ) : normSqReal3 u = 0 ↔ u = 0 := by
  rw [normSqReal3_apply]
  constructor
  · intro h
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    ext i
    fin_cases i <;> simpa using ‹_›
  · rintro rfl; simp

/-- Generic two-band non-Hermitian Bloch Hamiltonian
$\mathcal{H}^{2b} = \mathbf{d}_R \cdot \boldsymbol{\sigma}
+ i \mathbf{d}_I \cdot \boldsymbol{\sigma}$ (`Eq. (6)`). -/
@[expose] def genericTwoBandHam (dR dI : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.pauliVec fun i ↦ (dR i : ℂ) + Complex.I * (dI i : ℂ)

theorem genericTwoBandHam_def (dR dI : Fin 3 → ℝ) :
    genericTwoBandHam dR dI =
      Matrix.pauliVec fun i ↦ (dR i : ℂ) + Complex.I * (dI i : ℂ) := rfl

@[simp]
theorem genericTwoBandHam_apply (dR dI : Fin 3 → ℝ) (i j : Fin 2) :
    genericTwoBandHam dR dI i j =
      Matrix.pauliVec (fun m ↦ (dR m : ℂ) + Complex.I * (dI m : ℂ)) i j := rfl

@[simp]
theorem trace_genericTwoBandHam (dR dI : Fin 3 → ℝ) :
    (genericTwoBandHam dR dI).trace = 0 := by
  rw [genericTwoBandHam_def, Matrix.trace_pauliVec]

private theorem complex_dot_sq_eq (dR dI : Fin 3 → ℝ) :
    ((dR 0 : ℂ) + Complex.I * (dI 0 : ℂ)) ^ 2 +
        ((dR 1 : ℂ) + Complex.I * (dI 1 : ℂ)) ^ 2 +
        ((dR 2 : ℂ) + Complex.I * (dI 2 : ℂ)) ^ 2 =
      ((normSqReal3 dR - normSqReal3 dI : ℝ) : ℂ) +
        Complex.I * ((2 * dotReal3 dR dI : ℝ) : ℂ) := by
  simp only [normSqReal3_apply, dotReal3_apply, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination ((dI 0 : ℂ) ^ 2 + (dI 1 : ℂ) ^ 2 + (dI 2 : ℂ) ^ 2) * Complex.I_sq

/-- Squared-energy identity (`Eq. (6)`):
$(\mathcal{H}^{2b})^2 = [(\mathbf{d}_R^2 - \mathbf{d}_I^2)
+ 2 i (\mathbf{d}_R \cdot \mathbf{d}_I)] I_2$. -/
theorem genericTwoBandHam_sq (dR dI : Fin 3 → ℝ) :
    genericTwoBandHam dR dI ^ 2 =
      (((normSqReal3 dR - normSqReal3 dI : ℝ) : ℂ) +
        Complex.I * ((2 * dotReal3 dR dI : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [genericTwoBandHam_def, sq, Matrix.pauliVec_sq, complex_dot_sq_eq]

/-- Characteristic polynomial of `genericTwoBandHam dR dI`. -/
theorem genericTwoBandHam_charpoly (dR dI : Fin 3 → ℝ) :
    (genericTwoBandHam dR dI).charpoly =
      Polynomial.X ^ 2 -
        Polynomial.C (((normSqReal3 dR - normSqReal3 dI : ℝ) : ℂ) +
          Complex.I * ((2 * dotReal3 dR dI : ℝ) : ℂ)) := by
  rw [genericTwoBandHam_def, Matrix.charpoly_pauliVec, complex_dot_sq_eq]

/-- Spectral degeneracy / nilpotency condition (`Eq. (6)`): $(\mathcal{H}^{2b})^2 = 0$ iff
$\mathbf{d}_R^2 = \mathbf{d}_I^2$ and $\mathbf{d}_R \cdot \mathbf{d}_I = 0$. -/
theorem genericTwoBandHam_sq_eq_zero_iff (dR dI : Fin 3 → ℝ) :
    genericTwoBandHam dR dI ^ 2 = 0 ↔
      normSqReal3 dR = normSqReal3 dI ∧ dotReal3 dR dI = 0 := by
  rw [genericTwoBandHam_def, sq, Matrix.pauliVec_sq_eq_zero_iff, complex_dot_sq_eq,
    ofReal_add_I_mul_ofReal_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨sub_eq_zero.mp h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨sub_eq_zero.mpr h1, by linarith⟩

theorem genericTwoBandHam_charpoly_eq_X_sq_iff (dR dI : Fin 3 → ℝ) :
    (genericTwoBandHam dR dI).charpoly = Polynomial.X ^ 2 ↔
      normSqReal3 dR = normSqReal3 dI ∧ dotReal3 dR dI = 0 := by
  rw [genericTwoBandHam_charpoly, sub_eq_self, map_eq_zero, ofReal_add_I_mul_ofReal_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨sub_eq_zero.mp h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨sub_eq_zero.mpr h1, by linarith⟩

/-- `genericTwoBandHam dR dI = 0` if and only if both `dR = 0` and `dI = 0`. -/
theorem genericTwoBandHam_eq_zero_iff (dR dI : Fin 3 → ℝ) :
    genericTwoBandHam dR dI = 0 ↔ dR = 0 ∧ dI = 0 := by
  rw [genericTwoBandHam_def, Matrix.pauliVec_eq_zero_iff]
  simp only [ofReal_add_I_mul_ofReal_eq_zero_iff]
  constructor
  · rintro ⟨⟨hr0, hi0⟩, ⟨hr1, hi1⟩, ⟨hr2, hi2⟩⟩
    constructor <;> ext i <;> fin_cases i <;> assumption
  · rintro ⟨rfl, rfl⟩; simp

/-- On the degeneracy locus $\mathbf{d}_R^2 = \mathbf{d}_I^2$, `genericTwoBandHam dR dI ≠ 0`
if and only if `dR ≠ 0`. -/
theorem genericTwoBandHam_ne_zero_of_sq_eq_zero {dR dI : Fin 3 → ℝ}
    (hn : normSqReal3 dR = normSqReal3 dI) :
    genericTwoBandHam dR dI ≠ 0 ↔ dR ≠ 0 := by
  rw [ne_eq, genericTwoBandHam_eq_zero_iff, not_and]
  constructor
  · intro h hR
    apply h hR
    rw [← normSqReal3_eq_zero_iff, ← hn, hR]
    simp [normSqReal3_apply]
  · intro hR hR0 _; exact hR hR0

theorem isExceptionalPoint2_genericTwoBandHam_iff (dR dI : Fin 3 → ℝ) :
    IsExceptionalPoint2 (genericTwoBandHam dR dI) ↔
      normSqReal3 dR = normSqReal3 dI ∧ dotReal3 dR dI = 0 ∧ dR ≠ 0 := by
  rw [isExceptionalPoint2_iff_sq_eq_zero_of_trace_eq_zero (trace_genericTwoBandHam dR dI),
    genericTwoBandHam_charpoly_eq_X_sq_iff]
  constructor
  · rintro ⟨⟨hn, hd⟩, hne⟩
    exact ⟨hn, hd, (genericTwoBandHam_ne_zero_of_sq_eq_zero hn).mp hne⟩
  · rintro ⟨hn, hd, hne⟩
    exact ⟨⟨hn, hd⟩, (genericTwoBandHam_ne_zero_of_sq_eq_zero hn).mpr hne⟩

/-- Concrete 3D generic two-band fractal Hamiltonian (`Eq. (7)`):
$\mathbf{d}_R = [\mathrm{Re}(F_n(k_x+ik_y, d)), \mathrm{Im}(F_n(k_x+ik_y, d)), g(k_z)]$ and
$\mathbf{d}_I = (0, 0, r)$. -/
@[expose] def genericFractalHam3D (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := (k 0 : ℂ) + Complex.I * (k 1 : ℂ)
  genericTwoBandHam
    ![(multibrotIter d n c).re, (multibrotIter d n c).im, g (k 2)]
    ![0, 0, r]

theorem genericFractalHam3D_def (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ) :
    genericFractalHam3D d n r g k =
      genericTwoBandHam
        ![(multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re,
          (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im, g (k 2)]
        ![0, 0, r] := rfl

theorem genericFractalHam3D_sq (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ) :
    genericFractalHam3D d n r g k ^ 2 =
      ((((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
          (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 +
          g (k 2) ^ 2 - r ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * (g (k 2) * r) : ℝ) : ℂ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [genericFractalHam3D_def, genericTwoBandHam_sq]
  simp only [normSqReal3_apply, dotReal3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring_nf

theorem genericFractalHam3D_charpoly (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ) :
    (genericFractalHam3D d n r g k).charpoly =
      Polynomial.X ^ 2 -
        Polynomial.C
          ((((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
              (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 +
              g (k 2) ^ 2 - r ^ 2 : ℝ) : ℂ) +
            Complex.I * ((2 * (g (k 2) * r) : ℝ) : ℂ)) := by
  rw [genericFractalHam3D_def, genericTwoBandHam_charpoly]
  simp only [normSqReal3_apply, dotReal3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring_nf

/-- For $r \ne 0$, $(\mathcal{H}^{2b})^2 = 0$ for `genericFractalHam3D` iff $g(k_z) = 0$ and
$k_x + i k_y \in \mathrm{multibrotLemniscate}\ d\ n\ r$. -/
theorem genericFractalHam3D_sq_eq_zero_iff (d n : ℕ) {r : ℝ} (hr : r ≠ 0) (g : ℝ → ℝ)
    (k : Fin 3 → ℝ) :
    genericFractalHam3D d n r g k ^ 2 = 0 ↔
      g (k 2) = 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n r := by
  rw [genericFractalHam3D_def, genericTwoBandHam_sq_eq_zero_iff]
  simp only [normSqReal3_apply, dotReal3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, zero_add, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mem_multibrotLemniscate_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hg : g (k 2) = 0 := (mul_eq_zero.mp h2).resolve_right hr
    rw [hg] at h1
    exact ⟨hg, by linarith⟩
  · rintro ⟨hg, hlem⟩
    rw [hg]
    exact ⟨by linarith, by simp⟩

/-- For $r \ne 0$, every point on $g(k_z) = 0$ and the Multibrot lemniscate is an authentic
non-zero defective `EP2` of `genericFractalHam3D` (`IsExceptionalPoint2`). -/
theorem isExceptionalPoint2_genericFractalHam3D_iff (d n : ℕ) {r : ℝ} (hr : r ≠ 0) (g : ℝ → ℝ)
    (k : Fin 3 → ℝ) :
    IsExceptionalPoint2 (genericFractalHam3D d n r g k) ↔
      g (k 2) = 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n r := by
  have htr : (genericFractalHam3D d n r g k).trace = 0 := by
    rw [genericFractalHam3D_def, trace_genericTwoBandHam]
  rw [isExceptionalPoint2_iff_sq_eq_zero_of_trace_eq_zero htr]
  have hchar_sq :
      (genericFractalHam3D d n r g k).charpoly = Polynomial.X ^ 2 ↔
        genericFractalHam3D d n r g k ^ 2 = 0 := by
    rw [genericFractalHam3D_def, genericTwoBandHam_charpoly_eq_X_sq_iff,
      ← genericTwoBandHam_sq_eq_zero_iff]
  rw [hchar_sq, genericFractalHam3D_sq_eq_zero_iff d n hr g k]
  refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun h0 ↦ ?_⟩⟩
  rw [genericFractalHam3D_def, genericTwoBandHam_eq_zero_iff] at h0
  have hI2 := congr_fun h0.2 2
  simp only [Matrix.cons_val, Pi.zero_apply] at hI2
  exact hr hI2

theorem genericFractalHam3D_ep2_ne_zero_iff (d n : ℕ) {r : ℝ} (hr : r ≠ 0) (g : ℝ → ℝ)
    (k : Fin 3 → ℝ) :
    (genericFractalHam3D d n r g k ^ 2 = 0 ∧ genericFractalHam3D d n r g k ≠ 0) ↔
      g (k 2) = 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n r := by
  have htr : (genericFractalHam3D d n r g k).trace = 0 := by
    rw [genericFractalHam3D_def, trace_genericTwoBandHam]
  have hep := isExceptionalPoint2_genericFractalHam3D_iff d n hr g k
  rw [isExceptionalPoint2_iff_sq_eq_zero_of_trace_eq_zero htr] at hep
  have hchar_sq :
      (genericFractalHam3D d n r g k).charpoly = Polynomial.X ^ 2 ↔
        genericFractalHam3D d n r g k ^ 2 = 0 := by
    rw [genericFractalHam3D_def, genericTwoBandHam_charpoly_eq_X_sq_iff,
      ← genericTwoBandHam_sq_eq_zero_iff]
  simpa [hchar_sq] using hep

/-- Fermi surface characterization for `genericFractalHam3D` ($r \ne 0$):
$\mathrm{Im}(E^2) = 0$ and $\mathrm{Re}(E^2) < 0$ iff $g(k_z) = 0$ and
$k_x + i k_y \in \mathrm{multibrotInterior}\ d\ n\ r$. -/
theorem genericFractalHam3D_fermiSurface_iff (d n : ℕ) {r : ℝ} (hr : r ≠ 0) (g : ℝ → ℝ)
    (k : Fin 3 → ℝ) :
    (∃ eSq : ℂ,
      genericFractalHam3D d n r g k ^ 2 = eSq • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
        eSq.im = 0 ∧ eSq.re < 0) ↔
      g (k 2) = 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotInterior d n r := by
  have hsmul : ∀ (a b : ℂ),
      a • (1 : Matrix (Fin 2) (Fin 2) ℂ) = b • (1 : Matrix (Fin 2) (Fin 2) ℂ) → a = b := by
    intro a b hab
    simpa using congr_fun (congr_fun hab 0) 0
  rw [genericFractalHam3D_sq]
  constructor
  · rintro ⟨eSq, heq, him, hre⟩
    have he := hsmul _ _ heq
    rw [← he] at him hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add, Complex.add_re, Complex.mul_re,
      sub_zero] at him hre
    have hg : g (k 2) = 0 := (mul_eq_zero.mp (by linarith : g (k 2) * r = 0)).resolve_right hr
    rw [hg] at hre
    exact ⟨hg, by rw [mem_multibrotInterior_iff]; linarith⟩
  · rintro ⟨hg, hint⟩
    rw [mem_multibrotInterior_iff] at hint
    refine ⟨(((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
        (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 - r ^ 2 : ℝ) : ℂ),
      ?_, by simp only [Complex.ofReal_im], by simp only [Complex.ofReal_re]; linarith⟩
    simp [hg]

/-- On the $g(k_z) = 0$ plane, the Fermi surface condition $\mathrm{Re}(E^2) < 0$ is the
Multibrot interior `multibrotInterior d n r`. -/
theorem genericFractalHam3D_fermiSurface_on_plane_iff (d n : ℕ) (r : ℝ) (g : ℝ → ℝ)
    {k : Fin 3 → ℝ} (hg : g (k 2) = 0) :
    (∃ eSq : ℝ, eSq < 0 ∧
      genericFractalHam3D d n r g k ^ 2 = (eSq : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotInterior d n r := by
  have hsmul : ∀ (a b : ℂ),
      a • (1 : Matrix (Fin 2) (Fin 2) ℂ) = b • (1 : Matrix (Fin 2) (Fin 2) ℂ) → a = b := by
    intro a b hab
    simpa using congr_fun (congr_fun hab 0) 0
  rw [genericFractalHam3D_sq, hg]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul,
    mul_zero, Complex.ofReal_zero, mem_multibrotInterior_iff]
  constructor
  · rintro ⟨eSq, hlt, heq⟩
    have hre := congr_arg Complex.re (hsmul _ _ heq)
    simp only [Complex.ofReal_re] at hre
    linarith
  · intro hint
    refine ⟨(multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
        (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 - r ^ 2,
      by linarith, rfl⟩

private theorem contDiff_multibrotIter (d n : ℕ) (m : ℕ∞ω) :
    ContDiff ℝ m (fun c : ℂ ↦ multibrotIter d n c) := by
  induction n with
  | zero => simp only [multibrotIter_zero_step]; exact contDiff_const
  | succ n ih => exact (ih.pow d).add contDiff_id

/-- If $g : \mathbb{R} \to \mathbb{R}$ is $C^m$ (e.g. $C^1$ or $C^\infty$, `m = (∞ : ℕ∞)`),
every matrix entry of `genericFractalHam3D d n r g` is $C^m$ on $\mathbb{R}^3$. -/
theorem contDiff_genericFractalHam3D (d n : ℕ) (r : ℝ) {g : ℝ → ℝ} {m : ℕ∞ω}
    (hg : ContDiff ℝ m g) (i j : Fin 2) :
    ContDiff ℝ m (fun k : Fin 3 → ℝ ↦ genericFractalHam3D d n r g k i j) := by
  have hc : ContDiff ℝ m (fun k : Fin 3 → ℝ ↦ (k 0 : ℂ) + Complex.I * (k 1 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)).add
      (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1)))
  have hF : ContDiff ℝ m
      (fun k : Fin 3 → ℝ ↦ multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))) :=
    (contDiff_multibrotIter d n m).comp hc
  have hRe : ContDiff ℝ m (fun k : Fin 3 → ℝ ↦
      ((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hF)
  have hIm : ContDiff ℝ m (fun k : Fin 3 → ℝ ↦
      ((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hF)
  have h2 : ContDiff ℝ m (fun k : Fin 3 → ℝ ↦ (g (k 2) : ℂ) + Complex.I * (r : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (hg.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2))).add
      contDiff_const
  fin_cases i <;> fin_cases j
  · convert h2 using 1
    ext k; simp [genericFractalHam3D_def, genericTwoBandHam_apply]
  · convert hRe.sub ((contDiff_const (c := Complex.I)).mul hIm) using 1
    ext k; simp [genericFractalHam3D_def, genericTwoBandHam_apply]; ring
  · convert hF using 1
    ext k
    simp [genericFractalHam3D_def, genericTwoBandHam_apply]
  · convert h2.neg using 1
    ext k; simp [genericFractalHam3D_def, genericTwoBandHam_apply]

/-! ### Section 4 (Part 1): 3D $\mathcal{PT}$-Symmetric Three-Band Model and EP3 Contours -/

/-- $\mathcal{PT}$-symmetric three-band Hamiltonian $\mathcal{H}_{\mathcal{PT}}^{3b}$
(`Eq. (8)`). -/
@[expose] def ptThreeBandHam (α β Λ f₁ f₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(f₂ : ℂ), 0, (Λ : ℂ)], ![(α : ℂ), 0, (β : ℂ)], ![(f₂ : ℂ), (f₁ : ℂ), -(f₂ : ℂ)]]

theorem ptThreeBandHam_def (α β Λ f₁ f₂ : ℝ) :
    ptThreeBandHam α β Λ f₁ f₂ =
      Matrix.of
        ![![(f₂ : ℂ), 0, (Λ : ℂ)], ![(α : ℂ), 0, (β : ℂ)], ![(f₂ : ℂ), (f₁ : ℂ), -(f₂ : ℂ)]] :=
  rfl

@[simp]
theorem ptThreeBandHam_apply (α β Λ f₁ f₂ : ℝ) (i j : Fin 3) :
    ptThreeBandHam α β Λ f₁ f₂ i j =
      (![![(f₂ : ℂ), 0, (Λ : ℂ)], ![(α : ℂ), 0, (β : ℂ)], ![(f₂ : ℂ), (f₁ : ℂ), -(f₂ : ℂ)]])
        i j := rfl

@[simp]
theorem trace_ptThreeBandHam (α β Λ f₁ f₂ : ℝ) :
    (ptThreeBandHam α β Λ f₁ f₂).trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]

/-- $\mathcal{PT}$ symmetry of `ptThreeBandHam` with $U_{\mathcal{PT}} = I_3$: all matrix
entries are real (`H.map star = H`). -/
theorem map_star_ptThreeBandHam (α β Λ f₁ f₂ : ℝ) :
    (ptThreeBandHam α β Λ f₁ f₂).map star = ptThreeBandHam α β Λ f₁ f₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact characteristic polynomial of $\mathcal{H}_{\mathcal{PT}}^{3b}$ (`Eq. (9)`):
$\det(X I_3 - \mathcal{H}_{\mathcal{PT}}^{3b}) = X^3 - (f_2^2 + \Lambda f_2 + \beta f_1) X
- f_1 (\alpha \Lambda - \beta f_2)$. -/
theorem ptThreeBandHam_charpoly (α β Λ f₁ f₂ : ℝ) :
    (ptThreeBandHam α β Λ f₁ f₂).charpoly =
      Polynomial.X ^ 3 -
        Polynomial.C ((f₂ ^ 2 + Λ * f₂ + β * f₁ : ℝ) : ℂ) * Polynomial.X -
        Polynomial.C ((f₁ * (α * Λ - β * f₂) : ℝ) : ℂ) := by
  change (ptThreeBandHam α β Λ f₁ f₂).charmatrix.det = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, ptThreeBandHam_apply, Fin.isValue,
    ↓reduceIte, zero_ne_one, Fin.reduceEq, one_ne_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, map_zero, sub_zero, zero_sub, zero_mul, add_zero,
    map_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    map_add, map_sub, map_mul, map_pow]
  ring

/-- Evaluating `-charpoly` at `lam : ℂ` recovers the exact polynomial of `Eq. (9)`. -/
theorem ptThreeBandHam_charpoly_eval (α β Λ f₁ f₂ : ℝ) (lam : ℂ) :
    -(ptThreeBandHam α β Λ f₁ f₂).charpoly.eval lam =
      ((f₁ * (α * Λ - β * f₂) : ℝ) : ℂ) +
        lam * ((f₂ ^ 2 + Λ * f₂ + β * f₁ : ℝ) : ℂ) - lam ^ 3 := by
  rw [ptThreeBandHam_charpoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  ring

/-- Any threefold repeated eigenvalue of `ptThreeBandHam` must be $\lambda_0 = 0$. -/
theorem ptThreeBandHam_threefold_iff (α β Λ f₁ f₂ : ℝ) :
    (∃ lam : ℂ, (ptThreeBandHam α β Λ f₁ f₂).charpoly = (Polynomial.X - Polynomial.C lam) ^ 3) ↔
      (ptThreeBandHam α β Λ f₁ f₂).charpoly = Polynomial.X ^ 3 := by
  constructor
  · rintro ⟨lam, hpoly⟩
    have hlam : lam = 0 := eq_zero_of_charpoly_fin_three (trace_ptThreeBandHam α β Λ f₁ f₂) hpoly
    subst hlam
    simpa using hpoly
  · intro hpoly
    exact ⟨0, by simpa using hpoly⟩

theorem ptThreeBandHam_charpoly_eq_X_pow_three_iff (α β Λ f₁ f₂ : ℝ) :
    (ptThreeBandHam α β Λ f₁ f₂).charpoly = Polynomial.X ^ 3 ↔
      f₁ * (α * Λ - β * f₂) = 0 ∧ f₂ ^ 2 + Λ * f₂ + β * f₁ = 0 := by
  rw [ptThreeBandHam_charpoly]
  constructor
  · intro hpoly
    have h0 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 0) hpoly
    have h1 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 1) hpoly
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
      ↓reduceIte, zero_sub, sub_zero] at h0 h1
    exact ⟨Complex.ofReal_eq_zero.mp (neg_eq_zero.mp h0),
      Complex.ofReal_eq_zero.mp (neg_eq_zero.mp h1)⟩
  · rintro ⟨hc0, hc1⟩
    simp [hc0, hc1]

/-- Complete algebraic classification of all $(f_1, f_2) \in \mathbb{R}^2$ where
$\mathrm{charpoly}(\mathcal{H}_{\mathcal{PT}}^{3b}) = X^3$:
(1) $f_1 = 0, f_2 = 0$; (2) $f_1 = 0, f_2 = -\Lambda$;
(3) $f_1 \ne 0, \beta f_2 = \alpha \Lambda, f_2^2 + \Lambda f_2 + \beta f_1 = 0$. -/
theorem ptThreeBandHam_charpoly_eq_X_pow_three_iff_branches (α β Λ f₁ f₂ : ℝ) :
    (ptThreeBandHam α β Λ f₁ f₂).charpoly = Polynomial.X ^ 3 ↔
      (f₁ = 0 ∧ (f₂ = 0 ∨ f₂ = -Λ)) ∨
        (f₁ ≠ 0 ∧ β * f₂ = α * Λ ∧ f₂ ^ 2 + Λ * f₂ + β * f₁ = 0) := by
  rw [ptThreeBandHam_charpoly_eq_X_pow_three_iff]
  constructor
  · rintro ⟨hc0, hc1⟩
    by_cases hf1 : f₁ = 0
    · left
      refine ⟨hf1, ?_⟩
      rw [hf1, mul_zero, add_zero] at hc1
      have hfac : f₂ * (f₂ + Λ) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hf2 | hf2
      · exact Or.inl hf2
      · exact Or.inr (by linarith)
    · right
      have hlin : α * Λ - β * f₂ = 0 := (mul_eq_zero.mp hc0).resolve_left hf1
      exact ⟨hf1, by linarith, hc1⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨_, hlin, hquad⟩)
    · simp
    · constructor <;> ring
    · exact ⟨by rw [show α * Λ - β * f₂ = 0 by linarith, mul_zero], hquad⟩

/-- For all $\alpha, \beta, \Lambda \in \mathbb{R}$, the secondary line $(f_1, f_2) = (0, -\Lambda)$
always satisfies `charpoly = X ^ 3`. -/
theorem ptThreeBandHam_charpoly_eq_X_pow_three_neg_Lambda (α β Λ : ℝ) :
    (ptThreeBandHam α β Λ 0 (-Λ)).charpoly = Polynomial.X ^ 3 := by
  rw [ptThreeBandHam_charpoly_eq_X_pow_three_iff_branches]
  exact Or.inl ⟨rfl, Or.inr rfl⟩

/-- Exact branch classification when $\beta = 0$. -/
theorem ptThreeBandHam_charpoly_eq_X_pow_three_beta_zero_iff (α Λ f₁ f₂ : ℝ) :
    (ptThreeBandHam α 0 Λ f₁ f₂).charpoly = Polynomial.X ^ 3 ↔
      (f₂ = 0 ∨ f₂ = -Λ) ∧ (f₁ = 0 ∨ α * Λ = 0) := by
  rw [ptThreeBandHam_charpoly_eq_X_pow_three_iff]
  have hfac : f₂ ^ 2 + Λ * f₂ + 0 * f₁ = f₂ * (f₂ + Λ) := by ring
  rw [hfac, zero_mul, sub_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.mp h2 with hf2 | hf2
      · exact Or.inl hf2
      · exact Or.inr (by linarith)
    · simpa [mul_assoc] using mul_eq_zero.mp h1
  · rintro ⟨hf2, hf1⟩
    constructor
    · rcases hf1 with hf1 | hαΛ
      · simp [hf1]
      · simp [hαΛ]
    · rcases hf2 with rfl | rfl <;> ring

private theorem solve_second_branch {α β Λ f₁ f₂ : ℝ} (hβ : β ≠ 0) (hlin : β * f₂ = α * Λ)
    (hquad : f₂ ^ 2 + Λ * f₂ + β * f₁ = 0) :
    f₂ = (α / β) * Λ ∧ f₁ = -(α * (α + β) / β ^ 3) * Λ ^ 2 := by
  have hf2 : f₂ = (α / β) * Λ := mul_left_cancel₀ hβ (by
    rw [hlin, ← mul_assoc, mul_div_cancel₀ _ hβ])
  have h3 : (β * f₂) ^ 2 + β * Λ * (β * f₂) + β ^ 3 * f₁ = 0 := by linear_combination β ^ 2 * hquad
  rw [hlin] at h3
  have h4 : β ^ 3 * f₁ = -(α * (α + β)) * Λ ^ 2 := by linear_combination h3
  have hβ3 : β ^ 3 ≠ 0 := pow_ne_zero 3 hβ
  have hf1 : f₁ = -(α * (α + β) / β ^ 3) * Λ ^ 2 := mul_left_cancel₀ hβ3 (by
    rw [h4]; field_simp [hβ3])
  exact ⟨hf2, hf1⟩

/-- Exact branch classification when $\beta \ne 0$: the $f_1 \ne 0$ branch is explicitly
$f_2 = \frac{\alpha}{\beta}\Lambda$ and $f_1 = -\frac{\alpha(\alpha + \beta)}{\beta^3}\Lambda^2$. -/
theorem ptThreeBandHam_charpoly_eq_X_pow_three_beta_ne_zero_iff (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (Λ f₁ f₂ : ℝ) :
    (ptThreeBandHam α β Λ f₁ f₂).charpoly = Polynomial.X ^ 3 ↔
      (f₁ = 0 ∧ (f₂ = 0 ∨ f₂ = -Λ)) ∨
        (f₁ ≠ 0 ∧ f₂ = (α / β) * Λ ∧ f₁ = -(α * (α + β) / β ^ 3) * Λ ^ 2) := by
  rw [ptThreeBandHam_charpoly_eq_X_pow_three_iff_branches]
  constructor
  · rintro (hA | ⟨hf1, hlin, hquad⟩)
    · exact Or.inl hA
    · rcases solve_second_branch hβ hlin hquad with ⟨hf2, hf1eq⟩
      exact Or.inr ⟨hf1, hf2, hf1eq⟩
  · rintro (hA | ⟨hf1, rfl, rfl⟩)
    · exact Or.inl hA
    · right
      refine ⟨hf1, ?_, ?_⟩
      · field_simp [hβ]
      · field_simp [hβ]; ring

/-- Explicit square of `ptThreeBandHam` at $f_1 = f_2 = 0$: only the $(1, 2)$ entry
$\alpha \Lambda$ can be non-zero. -/
theorem ptThreeBandHam_zero_sq (α β Λ : ℝ) :
    (ptThreeBandHam α β Λ 0 0) ^ 2 =
      Matrix.of ![![0, 0, 0], ![0, 0, ((α * Λ : ℝ) : ℂ)], ![0, 0, 0]] := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Explicit cube of `ptThreeBandHam` at $f_1 = f_2 = 0$: $H^3 = 0$. -/
theorem ptThreeBandHam_zero_cube (α β Λ : ℝ) :
    (ptThreeBandHam α β Λ 0 0) ^ 3 = 0 := by
  rw [pow_succ, ptThreeBandHam_zero_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- At $f_1 = f_2 = 0$, `ptThreeBandHam α β Λ 0 0` is an authentic order-3 exceptional point
(`EP3`, single $3 \times 3$ Jordan block) if and only if $\alpha \ne 0$ and $\Lambda \ne 0$. -/
theorem isExceptionalPoint3_ptThreeBandHam_zero_iff (α β Λ : ℝ) :
    IsExceptionalPoint3 (ptThreeBandHam α β Λ 0 0) ↔ α ≠ 0 ∧ Λ ≠ 0 := by
  rw [isExceptionalPoint3_iff_of_trace_eq_zero (trace_ptThreeBandHam α β Λ 0 0)]
  have hchar : (ptThreeBandHam α β Λ 0 0).charpoly = Polynomial.X ^ 3 := by
    rw [ptThreeBandHam_charpoly_eq_X_pow_three_iff]; simp
  rw [and_iff_right hchar, ptThreeBandHam_zero_sq]
  constructor
  · intro hne
    by_contra h
    rw [not_and_or, not_not, not_not] at h
    apply hne
    rcases h with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨hα, hΛ⟩ heq
    have h12 := congr_fun (congr_fun heq 1) 2
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val, Matrix.zero_apply,
      Complex.ofReal_eq_zero, mul_eq_zero] at h12
    exact h12.elim hα hΛ

/-- Coalescence of eigenvectors at the `EP3` $f_1 = f_2 = 0$ ($\alpha \ne 0, \Lambda \ne 0$):
the kernel of `ptThreeBandHam α β Λ 0 0` is the 1-dimensional subspace spanned by $(0, 1, 0)^T$. -/
theorem ptThreeBandHam_zero_mulVec_eq_zero_iff {α : ℝ} (hα : α ≠ 0) (β : ℝ) {Λ : ℝ}
    (hΛ : Λ ≠ 0) (v : Fin 3 → ℂ) :
    (ptThreeBandHam α β Λ 0 0).mulVec v = 0 ↔ v 0 = 0 ∧ v 2 = 0 := by
  constructor
  · intro hv
    have h0 := congr_fun hv 0
    have h1 := congr_fun hv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ptThreeBandHam_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_zero, zero_mul,
      zero_add, Pi.zero_apply] at h0 h1
    have hv2 : v 2 = 0 := (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hΛ)
    simp only [hv2, mul_zero, add_zero] at h1
    exact ⟨(mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hα), hv2⟩
  · rintro ⟨hv0, hv2⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0, hv2]

/-- Explicit square of `ptThreeBandHam` at the extra root $(f_1, f_2) = (0, -\Lambda)$. -/
theorem ptThreeBandHam_neg_Lambda_sq (α β Λ : ℝ) :
    (ptThreeBandHam α β Λ 0 (-Λ)) ^ 2 =
      Matrix.of
        ![![0, 0, 0],
          ![((-((α + β) * Λ) : ℝ) : ℂ), 0, (((α + β) * Λ : ℝ) : ℂ)],
          ![0, 0, 0]] := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- At the extra root $(f_1, f_2) = (0, -\Lambda)$, `ptThreeBandHam` is an `EP3` if and only
if $\alpha + \beta \ne 0$ and $\Lambda \ne 0$. -/
theorem isExceptionalPoint3_ptThreeBandHam_neg_Lambda_iff (α β Λ : ℝ) :
    IsExceptionalPoint3 (ptThreeBandHam α β Λ 0 (-Λ)) ↔ α + β ≠ 0 ∧ Λ ≠ 0 := by
  rw [isExceptionalPoint3_iff_of_trace_eq_zero (trace_ptThreeBandHam α β Λ 0 (-Λ)),
    and_iff_right (ptThreeBandHam_charpoly_eq_X_pow_three_neg_Lambda α β Λ),
    ptThreeBandHam_neg_Lambda_sq]
  constructor
  · intro hne
    by_contra h
    rw [not_and_or, not_not, not_not] at h
    apply hne
    rcases h with hαβ | rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hαβ]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨hαβ, hΛ⟩ heq
    have h12 := congr_fun (congr_fun heq 1) 2
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val, Matrix.zero_apply,
      Complex.ofReal_eq_zero, mul_eq_zero] at h12
    exact h12.elim hαβ hΛ

/-- On the $f_1 \ne 0$ branch with $\Lambda \ne 0$, $(H^2)_{0, 1} = \Lambda f_1 \ne 0$, so every
such point is also an `EP3`. -/
theorem isExceptionalPoint3_ptThreeBandHam_of_ne_zero {α β Λ f₁ f₂ : ℝ}
    (hchar : (ptThreeBandHam α β Λ f₁ f₂).charpoly = Polynomial.X ^ 3)
    (hΛ : Λ ≠ 0) (hf1 : f₁ ≠ 0) :
    IsExceptionalPoint3 (ptThreeBandHam α β Λ f₁ f₂) := by
  rw [isExceptionalPoint3_iff_of_trace_eq_zero (trace_ptThreeBandHam α β Λ f₁ f₂)]
  refine ⟨hchar, fun heq ↦ ?_⟩
  have h01 := congr_fun (congr_fun heq 0) 1
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, ptThreeBandHam_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add, Matrix.zero_apply,
    Complex.ofReal_eq_zero, mul_eq_zero] at h01
  exact h01.elim hΛ hf1

/-- Exact bounded-$f_2$ / large-$|\Lambda|$ uniqueness theorem for `Eq. (9)` (no sign assumption
on $\alpha, \beta$ required): whenever $|f_2| \le M$, $|\Lambda| > M$, and
$|\beta| M < |\alpha| |\Lambda|$, the unique threefold degeneracy locus is
$f_1 = 0 \wedge f_2 = 0$. -/
theorem ptThreeBandHam_charpoly_eq_X_pow_three_iff_zero_of_bound {α β Λ f₁ f₂ M : ℝ}
    (hf2 : |f₂| ≤ M) (hΛM : M < |Λ|) (hΛα : |β| * M < |α| * |Λ|) :
    (ptThreeBandHam α β Λ f₁ f₂).charpoly = Polynomial.X ^ 3 ↔ f₁ = 0 ∧ f₂ = 0 := by
  rw [ptThreeBandHam_charpoly_eq_X_pow_three_iff_branches]
  constructor
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨_, hlin, _⟩)
    · exact ⟨rfl, rfl⟩
    · exfalso
      have habs : |Λ| ≤ M := by simpa [abs_neg] using hf2
      linarith
    · exfalso
      have habs : |α| * |Λ| = |β| * |f₂| := by rw [← abs_mul, ← abs_mul, hlin]
      have hmul : |β| * |f₂| ≤ |β| * M :=
        mul_le_mul_of_nonneg_left hf2 (abs_nonneg β)
      linarith
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, Or.inl rfl⟩

/-- Large-$|\Lambda|$ uniqueness theorem for `Eq. (9)` using a lower bound $-B \le f_1$
(such as $f_1 = |F|^2 - r^2 \ge -r^2$) together with $|f_2| < |\Lambda|$. -/
theorem ptThreeBandHam_charpoly_eq_X_pow_three_iff_zero_of_lower_bound {α β Λ f₁ f₂ B : ℝ}
    (hf2 : |f₂| < |Λ|)
    (hcase : (β = 0 ∧ α ≠ 0) ∨ (α = 0 ∧ β ≠ 0) ∨
      (β ≠ 0 ∧ 0 < α * (α + β) / β ^ 3 ∧ -B ≤ f₁ ∧ B < (α * (α + β) / β ^ 3) * Λ ^ 2)) :
    (ptThreeBandHam α β Λ f₁ f₂).charpoly = Polynomial.X ^ 3 ↔ f₁ = 0 ∧ f₂ = 0 := by
  rw [ptThreeBandHam_charpoly_eq_X_pow_three_iff_branches]
  constructor
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨hf1, hlin, hquad⟩)
    · exact ⟨rfl, rfl⟩
    · exfalso; rw [abs_neg] at hf2; exact lt_irrefl |Λ| hf2
    · exfalso
      rcases hcase with ⟨rfl, hα⟩ | ⟨rfl, hβ⟩ | ⟨hβ, _, hf1B, hB⟩
      · rw [zero_mul] at hlin
        rcases mul_eq_zero.mp hlin.symm with hα0 | hΛ0
        · exact hα hα0
        · rw [hΛ0, abs_zero] at hf2; linarith [abs_nonneg f₂]
      · rw [zero_mul] at hlin
        have hf20 : f₂ = 0 := (mul_eq_zero.mp hlin).resolve_left hβ
        rw [hf20] at hquad
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero, zero_add, mul_eq_zero] at hquad
        exact hf1 (hquad.resolve_left hβ)
      · rcases solve_second_branch hβ hlin hquad with ⟨_, hf1eq⟩
        linarith
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, Or.inl rfl⟩

/-- Concrete 3D $\mathcal{PT}$-symmetric three-band fractal model with
$f_1 = |F_n(k_x + i k_y, d)|^2 - r^2$ and $f_2 = g(k_z)$ (Section 4, lines 207–208). -/
@[expose] def ptThreeBandFractalHam (α β Λ : ℝ) (d n : ℕ) (r : ℝ) (g : ℝ → ℝ)
    (k : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let c : ℂ := (k 0 : ℂ) + Complex.I * (k 1 : ℂ)
  ptThreeBandHam α β Λ ((multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 - r ^ 2)
    (g (k 2))

theorem ptThreeBandFractalHam_def (α β Λ : ℝ) (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ) :
    ptThreeBandFractalHam α β Λ d n r g k =
      ptThreeBandHam α β Λ
        ((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
          (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 - r ^ 2)
        (g (k 2)) := rfl

theorem map_star_ptThreeBandFractalHam (α β Λ : ℝ) (d n : ℕ) (r : ℝ) (g : ℝ → ℝ)
    (k : Fin 3 → ℝ) :
    (ptThreeBandFractalHam α β Λ d n r g k).map star =
      ptThreeBandFractalHam α β Λ d n r g k := by
  rw [ptThreeBandFractalHam_def, map_star_ptThreeBandHam]

private theorem ptThreeBandFractalHam_ep3_of_equiv {α β Λ : ℝ} (hα : α ≠ 0) (hΛ : Λ ≠ 0)
    (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ)
    (hchar : (ptThreeBandHam α β Λ
        ((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
          (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 - r ^ 2)
        (g (k 2))).charpoly = Polynomial.X ^ 3 ↔
      ((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
        (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 - r ^ 2 = 0 ∧
        g (k 2) = 0)) :
    IsExceptionalPoint3 (ptThreeBandFractalHam α β Λ d n r g k) ↔
      g (k 2) = 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n r := by
  rw [ptThreeBandFractalHam_def]
  constructor
  · intro hep
    rw [isExceptionalPoint3_iff_of_trace_eq_zero (trace_ptThreeBandHam _ _ _ _ _)] at hep
    rcases hchar.mp hep.1 with ⟨hf1, hf2⟩
    exact ⟨hf2, by rw [mem_multibrotLemniscate_iff]; linarith⟩
  · rintro ⟨hf2, hlem⟩
    rw [mem_multibrotLemniscate_iff] at hlem
    rw [show (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
        (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 - r ^ 2 = 0 by linarith,
      hf2]
    exact (isExceptionalPoint3_ptThreeBandHam_zero_iff α β Λ).mpr ⟨hα, hΛ⟩

/-- Under $|g(k_z)| \le M < |\Lambda|$ and $|\beta| M < |\alpha| |\Lambda|$, the `EP3` locus
of `ptThreeBandFractalHam` is the embedded Multibrot lemniscate on $g(k_z) = 0$. -/
theorem ptThreeBandFractalHam_ep3_iff_of_bound {α β Λ M : ℝ} (d n : ℕ) (r : ℝ) {g : ℝ → ℝ}
    {k : Fin 3 → ℝ} (hg : |g (k 2)| ≤ M) (hΛM : M < |Λ|) (hΛα : |β| * M < |α| * |Λ|) :
    IsExceptionalPoint3 (ptThreeBandFractalHam α β Λ d n r g k) ↔
      g (k 2) = 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n r := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hg
  have hα : α ≠ 0 := fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hΛα; nlinarith [abs_nonneg β]
  have hΛ : Λ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hΛM; linarith
  exact ptThreeBandFractalHam_ep3_of_equiv hα hΛ d n r g k
    (ptThreeBandHam_charpoly_eq_X_pow_three_iff_zero_of_bound hg hΛM hΛα)

/-- Under $|g(k_z)| < |\Lambda|$, $\alpha \ne 0, \beta \ne 0$,
$0 < \alpha (\alpha + \beta)/\beta^3$, and $r^2 < (\alpha (\alpha + \beta)/\beta^3)\Lambda^2$,
the lower bound $f_1 \ge -r^2$ rules out the second branch, so `EP3` coincides with
$g(k_z) = 0$ and the Multibrot lemniscate. -/
theorem ptThreeBandFractalHam_ep3_iff_of_lower_bound {α β Λ : ℝ} (d n : ℕ) (r : ℝ)
    {g : ℝ → ℝ} {k : Fin 3 → ℝ} (hg : |g (k 2)| < |Λ|) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hpos : 0 < α * (α + β) / β ^ 3) (hrΛ : r ^ 2 < (α * (α + β) / β ^ 3) * Λ ^ 2) :
    IsExceptionalPoint3 (ptThreeBandFractalHam α β Λ d n r g k) ↔
      g (k 2) = 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n r := by
  have hΛ : Λ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hg; linarith [abs_nonneg (g (k 2))]
  have hf1_ge : -(r ^ 2) ≤
      (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
        (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 - r ^ 2 := by
    nlinarith [sq_nonneg (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re,
      sq_nonneg (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im]
  exact ptThreeBandFractalHam_ep3_of_equiv hα hΛ d n r g k
    (ptThreeBandHam_charpoly_eq_X_pow_three_iff_zero_of_lower_bound hg
      (Or.inr (Or.inr ⟨hβ, hpos, hf1_ge, hrΛ⟩)))

/-- Existential large-$|\Lambda|$ theorem for globally bounded $g$: whenever $|g(k_z)| \le M$
everywhere and $\alpha \ne 0$, for all sufficiently large $|\Lambda|$ the `EP3` locus of
`ptThreeBandFractalHam` coincides with $g(k_z) = 0$ and the Multibrot lemniscate. -/
theorem ptThreeBandFractalHam_ep3_iff_of_large_Lambda {α β M : ℝ} (hα : α ≠ 0) (d n : ℕ)
    (r : ℝ) {g : ℝ → ℝ} (hg : ∀ kz : ℝ, |g kz| ≤ M) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ |Λ| → ∀ k : Fin 3 → ℝ,
      IsExceptionalPoint3 (ptThreeBandFractalHam α β Λ d n r g k) ↔
        g (k 2) = 0 ∧ ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n r := by
  let M' : ℝ := max M 0
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  refine ⟨max (M' + 1) ((|β| * M' + 1) / |α|), by positivity, fun Λ hΛ k ↦ ?_⟩
  have hM' : |g (k 2)| ≤ M' := le_trans (hg (k 2)) (le_max_left M 0)
  have hΛM : M' < |Λ| := lt_of_lt_of_le (lt_add_one M') (le_trans (le_max_left _ _) hΛ)
  have hdiv : (|β| * M' + 1) / |α| ≤ |Λ| := le_trans (le_max_right _ _) hΛ
  have hΛα : |β| * M' < |α| * |Λ| := by
    have := (div_le_iff₀' hα_pos).mp hdiv
    linarith
  exact ptThreeBandFractalHam_ep3_iff_of_bound d n r hM' hΛM hΛα

/-! ### Section 4 (Part 2): 3D $\mathcal{PT}$-Symmetric Hermitian Model and ONP Contours -/

/-- $\mathcal{PT}$-symmetric Hermitian two-band Hamiltonian
$\mathcal{H}_{\mathcal{PT}, H}^{2b} = d_x \sigma^x + d_z \sigma^z$ (`Eq. (10)`). -/
@[expose] def ptHermitianTwoBandHam (dx dz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (dx : ℂ) • Matrix.pauliXFin ℂ + (dz : ℂ) • Matrix.pauliZFin ℂ

theorem ptHermitianTwoBandHam_def (dx dz : ℝ) :
    ptHermitianTwoBandHam dx dz =
      (dx : ℂ) • Matrix.pauliXFin ℂ + (dz : ℂ) • Matrix.pauliZFin ℂ := rfl

theorem ptHermitianTwoBandHam_eq_pauliVec (dx dz : ℝ) :
    ptHermitianTwoBandHam dx dz = Matrix.pauliVec ![(dx : ℂ), 0, (dz : ℂ)] := by
  rw [ptHermitianTwoBandHam_def, Matrix.pauliVec_def]; simp

theorem isHermitian_ptHermitianTwoBandHam (dx dz : ℝ) :
    (ptHermitianTwoBandHam dx dz).IsHermitian := by
  rw [ptHermitianTwoBandHam_eq_pauliVec, Matrix.isHermitian_pauliVec_iff]; simp

theorem map_star_ptHermitianTwoBandHam (dx dz : ℝ) :
    (ptHermitianTwoBandHam dx dz).map star = ptHermitianTwoBandHam dx dz := by
  rw [ptHermitianTwoBandHam_eq_pauliVec, Matrix.map_star_pauliVec]; simp

theorem ptHermitianTwoBandHam_sq (dx dz : ℝ) :
    ptHermitianTwoBandHam dx dz ^ 2 =
      ((dx ^ 2 + dz ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [ptHermitianTwoBandHam_eq_pauliVec, sq, Matrix.pauliVec_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Complex.ofReal_add,
    Complex.ofReal_pow]

theorem ptHermitianTwoBandHam_charpoly (dx dz : ℝ) :
    (ptHermitianTwoBandHam dx dz).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((dx ^ 2 + dz ^ 2 : ℝ) : ℂ) := by
  rw [ptHermitianTwoBandHam_eq_pauliVec, Matrix.charpoly_pauliVec]; simp

theorem ptHermitianTwoBandHam_eq_zero_iff (dx dz : ℝ) :
    ptHermitianTwoBandHam dx dz = 0 ↔ dx = 0 ∧ dz = 0 := by
  rw [ptHermitianTwoBandHam_eq_pauliVec, Matrix.pauliVec_eq_zero_iff]; simp

theorem ptHermitianTwoBandHam_degeneracy_iff (dx dz : ℝ) :
    (∃ lam : ℂ, (ptHermitianTwoBandHam dx dz).charpoly = (Polynomial.X - Polynomial.C lam) ^ 2) ↔
      dx = 0 ∧ dz = 0 := by
  have htr : (ptHermitianTwoBandHam dx dz).trace = 0 := by
    rw [ptHermitianTwoBandHam_eq_pauliVec, Matrix.trace_pauliVec]
  constructor
  · rintro ⟨lam, hpoly⟩
    have hlam : lam = 0 := by
      have h2 := eq_of_charpoly_fin_two hpoly
      rw [htr] at h2
      linear_combination h2 / 2
    subst hlam
    simp only [map_zero, sub_zero] at hpoly
    rw [ptHermitianTwoBandHam_charpoly, sub_eq_self, map_eq_zero] at hpoly
    exact (sum_sq_eq_zero_iff dx dz).mp (Complex.ofReal_eq_zero.mp hpoly)
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, by simp [ptHermitianTwoBandHam_charpoly]⟩

/-- `ptHermitianTwoBandHam dx dz` never hosts an exceptional point (`EP2`); all eigenvalue
degeneracies are ordinary nondefective nodal points (`ONP`). -/
theorem not_isExceptionalPoint2_ptHermitianTwoBandHam (dx dz : ℝ) :
    ¬ IsExceptionalPoint2 (ptHermitianTwoBandHam dx dz) :=
  isHermitian_not_isExceptionalPoint2 (isHermitian_ptHermitianTwoBandHam dx dz)

/-- Concrete 3D $\mathcal{PT}$-symmetric Hermitian two-band fractal model (`Eq. (10)`):
$d_x = |F_n(k_x + i k_y, d)|^2 - r^2$ and $d_z = g(k_z)$. -/
@[expose] def ptHermitianFractalHam3D (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := (k 0 : ℂ) + Complex.I * (k 1 : ℂ)
  ptHermitianTwoBandHam
    ((multibrotIter d n c).re ^ 2 + (multibrotIter d n c).im ^ 2 - r ^ 2)
    (g (k 2))

theorem ptHermitianFractalHam3D_def (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ) :
    ptHermitianFractalHam3D d n r g k =
      ptHermitianTwoBandHam
        ((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
          (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 - r ^ 2)
        (g (k 2)) := rfl

theorem isHermitian_ptHermitianFractalHam3D (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ) :
    (ptHermitianFractalHam3D d n r g k).IsHermitian := by
  rw [ptHermitianFractalHam3D_def]; exact isHermitian_ptHermitianTwoBandHam _ _

theorem not_isExceptionalPoint2_ptHermitianFractalHam3D (d n : ℕ) (r : ℝ) (g : ℝ → ℝ)
    (k : Fin 3 → ℝ) :
    ¬ IsExceptionalPoint2 (ptHermitianFractalHam3D d n r g k) :=
  isHermitian_not_isExceptionalPoint2 (isHermitian_ptHermitianFractalHam3D d n r g k)

/-- Ordinary nodal contour (`ONP`) characterization for `ptHermitianFractalHam3D`. -/
theorem ptHermitianFractalHam3D_degeneracy_iff (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ) :
    (∃ lam : ℂ,
      (ptHermitianFractalHam3D d n r g k).charpoly = (Polynomial.X - Polynomial.C lam) ^ 2) ↔
      g (k 2) = 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n r := by
  rw [ptHermitianFractalHam3D_def, ptHermitianTwoBandHam_degeneracy_iff,
    mem_multibrotLemniscate_iff]
  exact ⟨fun ⟨hdx, hdz⟩ ↦ ⟨hdz, by linarith⟩, fun ⟨hg, hlem⟩ ↦ ⟨by linarith, hg⟩⟩

theorem ptHermitianFractalHam3D_eq_zero_iff (d n : ℕ) (r : ℝ) (g : ℝ → ℝ) (k : Fin 3 → ℝ) :
    ptHermitianFractalHam3D d n r g k = 0 ↔
      g (k 2) = 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n r := by
  rw [ptHermitianFractalHam3D_def, ptHermitianTwoBandHam_eq_zero_iff,
    mem_multibrotLemniscate_iff]
  exact ⟨fun ⟨hdx, hdz⟩ ↦ ⟨hdz, by linarith⟩, fun ⟨hg, hlem⟩ ↦ ⟨by linarith, hg⟩⟩

/-- Direct `IsNondefectiveDegeneracy2` (`ONP`) characterization for `ptHermitianFractalHam3D`. -/
theorem isNondefectiveDegeneracy2_ptHermitianFractalHam3D_iff (d n : ℕ) (r : ℝ) (g : ℝ → ℝ)
    (k : Fin 3 → ℝ) :
    IsNondefectiveDegeneracy2 (ptHermitianFractalHam3D d n r g k) ↔
      g (k 2) = 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n r := by
  rw [ptHermitianFractalHam3D_def, ptHermitianTwoBandHam_eq_pauliVec,
    isNondefectiveDegeneracy2_pauliVec_iff, ← ptHermitianTwoBandHam_eq_pauliVec,
    ← ptHermitianFractalHam3D_def, ptHermitianFractalHam3D_eq_zero_iff]

/-! ### Section 4 (Part 3): 3D $\mathcal{PT}$-Symmetric Surfaces of EP2s and Intersections -/

/-- General 3D $\mathcal{PT}$-symmetric two-band model replacing $r$ with $h(k_z)$
(Section 4, `Fig. 3(b)–(c)`). -/
@[expose] def ptSurfaceHam3D (d n : ℕ) (h : ℝ → ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := (k 0 : ℂ) + Complex.I * (k 1 : ℂ)
  genericTwoBandHam ![(multibrotIter d n c).re, 0, (multibrotIter d n c).im] ![0, h (k 2), 0]

theorem ptSurfaceHam3D_def (d n : ℕ) (h : ℝ → ℝ) (k : Fin 3 → ℝ) :
    ptSurfaceHam3D d n h k =
      genericTwoBandHam
        ![(multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re, 0,
          (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im]
        ![0, h (k 2), 0] := rfl

theorem ptSurfaceHam3D_eq_pauliVec (d n : ℕ) (h : ℝ → ℝ) (k : Fin 3 → ℝ) :
    ptSurfaceHam3D d n h k =
      Matrix.pauliVec
        ![((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re : ℂ),
          Complex.I * (h (k 2) : ℂ),
          ((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im : ℂ)] := by
  rw [ptSurfaceHam3D_def, genericTwoBandHam_def]
  congr 1; ext i; fin_cases i <;> simp

@[simp]
theorem trace_ptSurfaceHam3D (d n : ℕ) (h : ℝ → ℝ) (k : Fin 3 → ℝ) :
    (ptSurfaceHam3D d n h k).trace = 0 := by
  rw [ptSurfaceHam3D_def, trace_genericTwoBandHam]

/-- $\mathcal{PT}$ symmetry of `ptSurfaceHam3D` with $U_{\mathcal{PT}} = I_2$: all entries
are real. -/
theorem map_star_ptSurfaceHam3D (d n : ℕ) (h : ℝ → ℝ) (k : Fin 3 → ℝ) :
    (ptSurfaceHam3D d n h k).map star = ptSurfaceHam3D d n h k := by
  rw [ptSurfaceHam3D_eq_pauliVec, Matrix.map_star_pauliVec]; simp

theorem ptSurfaceHam3D_sq (d n : ℕ) (h : ℝ → ℝ) (k : Fin 3 → ℝ) :
    ptSurfaceHam3D d n h k ^ 2 =
      (((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
          (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 -
          h (k 2) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [ptSurfaceHam3D_def, genericTwoBandHam_sq]
  simp only [normSqReal3_apply, dotReal3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Complex.ofReal_zero]

theorem ptSurfaceHam3D_charpoly (d n : ℕ) (h : ℝ → ℝ) (k : Fin 3 → ℝ) :
    (ptSurfaceHam3D d n h k).charpoly =
      Polynomial.X ^ 2 -
        Polynomial.C
          (((multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
              (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 -
              h (k 2) ^ 2 : ℝ) : ℂ) := by
  rw [ptSurfaceHam3D_def, genericTwoBandHam_charpoly]
  simp only [normSqReal3_apply, dotReal3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Complex.ofReal_zero]

theorem ptSurfaceHam3D_charpoly_eq_X_sq_iff (d n : ℕ) (h : ℝ → ℝ) (k : Fin 3 → ℝ) :
    (ptSurfaceHam3D d n h k).charpoly = Polynomial.X ^ 2 ↔
      ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n (h (k 2)) := by
  rw [ptSurfaceHam3D_charpoly, sub_eq_self, map_eq_zero, Complex.ofReal_eq_zero,
    mem_multibrotLemniscate_iff]
  exact sub_eq_zero

theorem ptSurfaceHam3D_eq_zero_iff (d n : ℕ) (h : ℝ → ℝ) (k : Fin 3 → ℝ) :
    ptSurfaceHam3D d n h k = 0 ↔
      h (k 2) = 0 ∧ multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) = 0 := by
  rw [ptSurfaceHam3D_def, genericTwoBandHam_eq_zero_iff]
  constructor
  · rintro ⟨hR, hI⟩
    exact ⟨by simpa using congr_fun hI 1,
      Complex.ext (by simpa using congr_fun hR 0) (by simpa using congr_fun hR 2)⟩
  · rintro ⟨hh, hF⟩
    constructor <;> ext i <;> fin_cases i <;> simp [hh, hF]

theorem isExceptionalPoint2_ptSurfaceHam3D_iff (d n : ℕ) (h : ℝ → ℝ) (k : Fin 3 → ℝ) :
    IsExceptionalPoint2 (ptSurfaceHam3D d n h k) ↔
      h (k 2) ≠ 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n (h (k 2)) := by
  rw [isExceptionalPoint2_iff_sq_eq_zero_of_trace_eq_zero (trace_ptSurfaceHam3D d n h k),
    ptSurfaceHam3D_charpoly_eq_X_sq_iff, ne_eq, ptSurfaceHam3D_eq_zero_iff]
  constructor
  · rintro ⟨hlem, hne⟩
    refine ⟨fun hh ↦ hne ⟨hh, ?_⟩, hlem⟩
    simp only [mem_multibrotLemniscate_iff, hh, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hlem
    exact multibrotIter_eq_zero_of_normSq hlem
  · rintro ⟨hh, hlem⟩
    exact ⟨hlem, fun ⟨h0, _⟩ ↦ hh h0⟩

/-- Linear 3D $\mathcal{PT}$-symmetric EP2-surface Hamiltonian replacing $r$ with $k_z$
(`Fig. 3(b)`). -/
@[expose] def ptSurfaceLinearHam3D (d n : ℕ) (k : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ptSurfaceHam3D d n id k

theorem ptSurfaceLinearHam3D_def (d n : ℕ) (k : Fin 3 → ℝ) :
    ptSurfaceLinearHam3D d n k = ptSurfaceHam3D d n id k := rfl

theorem ptSurfaceLinearHam3D_charpoly_eq_X_sq_iff (d n : ℕ) (k : Fin 3 → ℝ) :
    (ptSurfaceLinearHam3D d n k).charpoly = Polynomial.X ^ 2 ↔
      ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n (k 2) :=
  ptSurfaceHam3D_charpoly_eq_X_sq_iff d n id k

theorem isExceptionalPoint2_ptSurfaceLinearHam3D_iff (d n : ℕ) (k : Fin 3 → ℝ) :
    IsExceptionalPoint2 (ptSurfaceLinearHam3D d n k) ↔
      k 2 ≠ 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n (k 2) :=
  isExceptionalPoint2_ptSurfaceHam3D_iff d n id k

/-- Periodic 3D $\mathcal{PT}$-symmetric EP2-surface Hamiltonian replacing $r$ with $\sin k_z$
(`Fig. 3(c)`). -/
@[expose] noncomputable def ptSurfacePeriodicHam3D (d n : ℕ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ptSurfaceHam3D d n Real.sin k

theorem ptSurfacePeriodicHam3D_def (d n : ℕ) (k : Fin 3 → ℝ) :
    ptSurfacePeriodicHam3D d n k = ptSurfaceHam3D d n Real.sin k := rfl

theorem ptSurfacePeriodicHam3D_charpoly_eq_X_sq_iff (d n : ℕ) (k : Fin 3 → ℝ) :
    (ptSurfacePeriodicHam3D d n k).charpoly = Polynomial.X ^ 2 ↔
      ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n (Real.sin (k 2)) :=
  ptSurfaceHam3D_charpoly_eq_X_sq_iff d n Real.sin k

theorem isExceptionalPoint2_ptSurfacePeriodicHam3D_iff (d n : ℕ) (k : Fin 3 → ℝ) :
    IsExceptionalPoint2 (ptSurfacePeriodicHam3D d n k) ↔
      Real.sin (k 2) ≠ 0 ∧
        ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) ∈ multibrotLemniscate d n (Real.sin (k 2)) :=
  isExceptionalPoint2_ptSurfaceHam3D_iff d n Real.sin k

private theorem continuous_multibrotIter (d n : ℕ) :
    Continuous (fun c : ℂ ↦ multibrotIter d n c) := by
  induction n with
  | zero => simp only [multibrotIter_zero_step]; exact continuous_const
  | succ n ih => exact Continuous.add (ih.pow d) continuous_id

private theorem multibrotIter_ofReal_ge {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ x : ℝ, R ≤ x ∧ multibrotIter d n (R : ℂ) = (x : ℂ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨R, le_rfl, by rw [multibrotIter_one_step hd]⟩
    · rcases ih hn_pos with ⟨x, hxR, hFx⟩
      refine ⟨x ^ d + R, by linarith [pow_nonneg (le_trans hR hxR) d], ?_⟩
      simp only [multibrotIter_succ_step, hFx, ← Complex.ofReal_pow, ← Complex.ofReal_add]

private theorem exists_multibrotIter_normSq_eq {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (t : ℝ) :
    ∃ kx ∈ Set.Icc (0 : ℝ) |t|,
      (multibrotIter d n (kx : ℂ)).re ^ 2 + (multibrotIter d n (kx : ℂ)).im ^ 2 = t ^ 2 := by
  let φ : ℝ → ℝ := fun x ↦
    (multibrotIter d n (x : ℂ)).re ^ 2 + (multibrotIter d n (x : ℂ)).im ^ 2
  have hcont : Continuous φ := by
    have hcomp : Continuous (fun x : ℝ ↦ multibrotIter d n (x : ℂ)) :=
      (continuous_multibrotIter d n).comp Complex.continuous_ofReal
    exact ((Complex.continuous_re.comp hcomp).pow 2).add
      ((Complex.continuous_im.comp hcomp).pow 2)
  have h0 : φ 0 = 0 := by simp [φ, multibrotIter_zero hd n]
  rcases multibrotIter_ofReal_ge hd hn (abs_nonneg t) with ⟨x, hx_ge, hFx⟩
  have htop : t ^ 2 ≤ φ |t| := by
    have hre : (multibrotIter d n ((|t| : ℝ) : ℂ)).re = x := by rw [hFx]; simp
    have him : (multibrotIter d n ((|t| : ℝ) : ℂ)).im = 0 := by rw [hFx]; simp
    dsimp [φ]
    rw [hre, him]
    have hsq : |t| ^ 2 ≤ x ^ 2 := by nlinarith [abs_nonneg t]
    simpa [sq_abs] using hsq
  exact intermediate_value_Icc (abs_nonneg t) hcont.continuousOn ⟨by rw [h0]; positivity, htop⟩

/-- Every $k_z$-slice of `ptSurfaceLinearHam3D` ($d \ge 1, n \ge 1$) is non-empty. -/
theorem ptSurfaceLinearHam3D_exists_slice {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (kz : ℝ) :
    ∃ kx ∈ Set.Icc (0 : ℝ) |kz|,
      (ptSurfaceLinearHam3D d n ![kx, 0, kz]).charpoly = Polynomial.X ^ 2 := by
  rcases exists_multibrotIter_normSq_eq hd hn kz with ⟨kx, hkx, hnorm⟩
  refine ⟨kx, hkx, ?_⟩
  rw [ptSurfaceLinearHam3D_charpoly_eq_X_sq_iff, mem_multibrotLemniscate_iff]
  simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hnorm

/-- The `EP2` surface of `ptSurfaceLinearHam3D` ($d \ge 1, n \ge 1$) extends unboundedly to
infinity in $|k_z|$. -/
theorem ptSurfaceLinearHam3D_unbounded {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (R : ℝ) :
    ∃ k : Fin 3 → ℝ, R < |k 2| ∧ IsExceptionalPoint2 (ptSurfaceLinearHam3D d n k) := by
  let kz : ℝ := max (|R| + 1) 1
  have hkz_ne : kz ≠ 0 := by positivity
  rcases exists_multibrotIter_normSq_eq hd hn kz with ⟨kx, _, hnorm⟩
  refine ⟨![kx, 0, kz], ?_, ?_⟩
  · have h1 : |R| + 1 ≤ kz := le_max_left _ _
    have h2 : R ≤ |R| := le_abs_self R
    have h3 : kz ≤ |kz| := le_abs_self kz
    simp only [Matrix.cons_val]; linarith
  · rw [isExceptionalPoint2_ptSurfaceLinearHam3D_iff, mem_multibrotLemniscate_iff]
    refine ⟨by simpa using hkz_ne, ?_⟩
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hnorm

/-- At the origin $\mathbf{k} = (0, 0, 0)$ ($d \ge 1$), `ptSurfaceLinearHam3D` vanishes
identically (`= 0`), forming a nondefective intersection between the $k_z > 0$ and $k_z < 0$
sheets. -/
theorem ptSurfaceLinearHam3D_origin {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ptSurfaceLinearHam3D d n ![0, 0, 0] = 0 := by
  rw [ptSurfaceLinearHam3D_def, ptSurfaceHam3D_eq_zero_iff]; simp [multibrotIter_zero hd n]

/-- $2\pi$-periodicity of `ptSurfacePeriodicHam3D` in $k_z$. -/
theorem ptSurfacePeriodicHam3D_periodic (d n : ℕ) (k : Fin 3 → ℝ) :
    ptSurfacePeriodicHam3D d n (fun i ↦ if i = 2 then k 2 + 2 * Real.pi else k i) =
      ptSurfacePeriodicHam3D d n k := by
  rw [ptSurfacePeriodicHam3D_def, ptSurfaceHam3D_def, ptSurfacePeriodicHam3D_def,
    ptSurfaceHam3D_def]
  simp [Real.sin_add_two_pi]

/-- Every $k_z$-slice of `ptSurfacePeriodicHam3D` ($d \ge 1, n \ge 1$) is non-empty. -/
theorem ptSurfacePeriodicHam3D_exists_slice {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (kz : ℝ) :
    ∃ kx ∈ Set.Icc (0 : ℝ) |Real.sin kz|,
      (ptSurfacePeriodicHam3D d n ![kx, 0, kz]).charpoly = Polynomial.X ^ 2 := by
  rcases exists_multibrotIter_normSq_eq hd hn (Real.sin kz) with ⟨kx, hkx, hnorm⟩
  refine ⟨kx, hkx, ?_⟩
  rw [ptSurfacePeriodicHam3D_charpoly_eq_X_sq_iff, mem_multibrotLemniscate_iff]
  simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hnorm

/-- On the degeneracy surface of `ptSurfacePeriodicHam3D`, $|F_n(k_x + i k_y, d)|^2 \le 1$. -/
theorem ptSurfacePeriodicHam3D_bounded_iter {d n : ℕ} {k : Fin 3 → ℝ}
    (hk : (ptSurfacePeriodicHam3D d n k).charpoly = Polynomial.X ^ 2) :
    (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).re ^ 2 +
        (multibrotIter d n ((k 0 : ℂ) + Complex.I * (k 1 : ℂ))).im ^ 2 ≤ 1 := by
  rw [ptSurfacePeriodicHam3D_charpoly_eq_X_sq_iff, mem_multibrotLemniscate_iff] at hk
  rw [hk]
  exact Real.sin_sq_le_one (k 2)

private theorem norm_multibrotIter_ge_of_two_lt {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : 2 < ‖c‖) : ∀ {n : ℕ}, 1 ≤ n → ‖c‖ ≤ ‖multibrotIter d n c‖
  | 0, hn => by omega
  | 1, _ => by rw [multibrotIter_one_step (by omega : 1 ≤ d)]
  | n + 2, _ => by
    have hih := norm_multibrotIter_ge_of_two_lt hd hc (by omega : 1 ≤ n + 1)
    set z := multibrotIter d (n + 1) c
    have hz2 : 2 < ‖z‖ := lt_of_lt_of_le hc hih
    have hpow : ‖z‖ ^ 2 ≤ ‖z‖ ^ d := pow_le_pow_right₀ (by linarith) hd
    have hstep : ‖z‖ ≤ ‖z ^ d‖ - ‖c‖ := by
      have h1 : ‖z‖ ≤ ‖z‖ ^ 2 - ‖z‖ := by nlinarith
      rw [norm_pow]; linarith
    have htri : ‖z ^ d‖ - ‖c‖ ≤ ‖z ^ d + c‖ := by
      have hadd := norm_add_le (z ^ d + c) (-c)
      simp only [add_neg_cancel_right, norm_neg] at hadd; linarith
    simpa [multibrotIter_succ_step, z] using le_trans hih (le_trans hstep htri)

/-- For $d \ge 2$ and $n \ge 1$, the $(k_x, k_y)$ cross-sections of the periodic `EP2` surface
are uniformly bounded inside the escape disk $k_x^2 + k_y^2 \le 4$. -/
theorem ptSurfacePeriodicHam3D_bounded_momentum {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {k : Fin 3 → ℝ} (hk : (ptSurfacePeriodicHam3D d n k).charpoly = Polynomial.X ^ 2) :
    k 0 ^ 2 + k 1 ^ 2 ≤ 4 := by
  have hiter := ptSurfacePeriodicHam3D_bounded_iter hk
  set c : ℂ := (k 0 : ℂ) + Complex.I * (k 1 : ℂ)
  have hc_norm : ‖multibrotIter d n c‖ ≤ 1 := by
    have hsq : ‖multibrotIter d n c‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg (multibrotIter d n c)]
  have hc2 : ‖c‖ ≤ 2 := by
    by_contra hgt; push Not at hgt
    have := norm_multibrotIter_ge_of_two_lt hd hgt hn; linarith
  have hcsq : ‖c‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg c]
  rw [Complex.sq_norm, Complex.normSq_apply] at hcsq
  have hre : c.re = k 0 := by simp [c]
  have him : c.im = k 1 := by simp [c]
  rw [hre, him] at hcsq; linarith

/-- At $\mathbf{k} = (0, 0, 0)$ ($d \ge 1$), `ptSurfacePeriodicHam3D` vanishes identically
(`= 0`), giving a nondefective intersection point. -/
theorem ptSurfacePeriodicHam3D_origin {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ptSurfacePeriodicHam3D d n ![0, 0, 0] = 0 := by
  rw [ptSurfacePeriodicHam3D_def, ptSurfaceHam3D_eq_zero_iff]; simp [multibrotIter_zero hd n]

/-- At $\mathbf{k} = (0, 0, \pi)$ ($d \ge 1$), `ptSurfacePeriodicHam3D` vanishes identically
(`= 0`), giving a second nondefective intersection point (`Fig. 3(c)`). -/
theorem ptSurfacePeriodicHam3D_pi {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ptSurfacePeriodicHam3D d n ![0, 0, Real.pi] = 0 := by
  rw [ptSurfacePeriodicHam3D_def, ptSurfaceHam3D_eq_zero_iff]
  simp [multibrotIter_zero hd n, Real.sin_pi]

/-- More generally, at $\mathbf{k} = (0, 0, m \pi)$ for any $m \in \mathbb{Z}$ ($d \ge 1$),
`ptSurfacePeriodicHam3D` vanishes identically (`= 0`). -/
theorem ptSurfacePeriodicHam3D_int_mul_pi {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (m : ℤ) :
    ptSurfacePeriodicHam3D d n ![0, 0, (m : ℝ) * Real.pi] = 0 := by
  rw [ptSurfacePeriodicHam3D_def, ptSurfaceHam3D_eq_zero_iff]
  simp [multibrotIter_zero hd n, Real.sin_int_mul_pi]

/-- Every intersection point between the linear `EP2` surface (`Fig. 3(b)`) and the periodic
`EP2` surface (`Fig. 3(c)`) lies on the $k_z = 0$ plane with $F_n(k_x + i k_y, d) = 0$, so both
Hamiltonians vanish identically (`= 0`) and the intersection is nondefective. -/
theorem ptSurfaceLinear_inter_periodic_eq_zero {d n : ℕ} {k : Fin 3 → ℝ}
    (hlin : (ptSurfaceLinearHam3D d n k).charpoly = Polynomial.X ^ 2)
    (hper : (ptSurfacePeriodicHam3D d n k).charpoly = Polynomial.X ^ 2) :
    k 2 = 0 ∧ ptSurfaceLinearHam3D d n k = 0 ∧ ptSurfacePeriodicHam3D d n k = 0 := by
  rw [ptSurfaceLinearHam3D_charpoly_eq_X_sq_iff, mem_multibrotLemniscate_iff] at hlin
  rw [ptSurfacePeriodicHam3D_charpoly_eq_X_sq_iff, mem_multibrotLemniscate_iff] at hper
  have hkz : k 2 = 0 := by
    by_contra hne
    have hlt : Real.sin (k 2) ^ 2 < k 2 ^ 2 := Real.sin_sq_lt_sq hne
    linarith
  simp only [hkz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hlin
  have hF0 := multibrotIter_eq_zero_of_normSq hlin
  refine ⟨hkz, ?_, ?_⟩
  · rw [ptSurfaceLinearHam3D_def, ptSurfaceHam3D_eq_zero_iff]; exact ⟨hkz, hF0⟩
  · rw [ptSurfacePeriodicHam3D_def, ptSurfaceHam3D_eq_zero_iff]; exact ⟨by simp [hkz], hF0⟩

end Papers.arxiv_2304_09188
