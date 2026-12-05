module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Khrapov and Nikita Volkov, "Comparative analysis of Jacobi and Gauss-Seidel iterative
methods", arXiv:2307.09809, https://arxiv.org/abs/2307.09809. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2307_09809.Criteria

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Jacobi and Gauss–Seidel Convergence for `2 × 2` Linear Systems (`arXiv:2307.09809`)

This module formalizes Section 3 (`\label{Two unknowns}`, Eqs. (4)–(9)) of Pavel Khrapov and
Nikita Volkov, *Comparative analysis of Jacobi and Gauss-Seidel iterative methods*
(`arXiv:2307.09809`):

1. **Jacobi method for `2 × 2` systems (Section 3.1, Eqs. (4)–(7))**:
   explicit determinant formula `λ ^ 2 * a₁₁ * a₂₂ - a₁₂ * a₂₁ = 0`, polar Vieta
   parametrization `(λ - r₁ e^{i φ₁})(λ - r₂ e^{i φ₂}) = 0` yielding `r₁ = r₂` and
   `r₁ * r₂ = ‖a₁₂ * a₂₁ / (a₁₁ * a₂₂)‖ < 1`, and the exact convergence equivalence
   `ConvergesJacobi A ↔ ‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖`.
2. **Gauss–Seidel method for `2 × 2` systems (Section 3.2, Eqs. (8)–(9))**:
   explicit determinant formula `λ ^ 2 * a₁₁ * a₂₂ - λ * a₁₂ * a₂₁ = 0` with roots `λ₁ = 0` and
   `λ₂ = (a₁₂ * a₂₁) / (a₁₁ * a₂₂)`, reduced determinant `λ * a₁₁ * a₂₂ - a₁₂ * a₂₁`, and the
   exact convergence equivalence `ConvergesGaussSeidel A ↔ ‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖`.
3. **Exact `2 × 2` equivalence**:
   `ConvergesJacobi A ↔ ConvergesGaussSeidel A` for every `2 × 2` complex matrix `A`, together with
   the real specialization `|A 0 1 * A 1 0| < |A 0 0 * A 1 1|`.

## Main declarations

- `Papers.arxiv_2307_09809.jacobiDetMatrix_fin_two_det`,
  `Papers.arxiv_2307_09809.jacobiDetPoly_fin_two`,
  `Papers.arxiv_2307_09809.fin_two_polar_vieta`,
  `Papers.arxiv_2307_09809.jacobiDetMatrix_fin_two_roots_iff`,
  `Papers.arxiv_2307_09809.convergesJacobi_fin_two_iff`,
  `Papers.arxiv_2307_09809.convergesJacobi_map_ofReal_fin_two_iff`.
- `Papers.arxiv_2307_09809.gaussSeidelDetMatrix_fin_two_det`,
  `Papers.arxiv_2307_09809.gaussSeidelDetPoly_fin_two`,
  `Papers.arxiv_2307_09809.gaussSeidelReducedDetMatrix_fin_two_det`,
  `Papers.arxiv_2307_09809.gaussSeidelDetMatrix_fin_two_root_iff`,
  `Papers.arxiv_2307_09809.gaussSeidelDetMatrix_fin_two_roots_iff`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_fin_two_iff`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_map_ofReal_fin_two_iff`.
- `Papers.arxiv_2307_09809.convergesJacobi_fin_two_iff_convergesGaussSeidel`,
  `Papers.arxiv_2307_09809.convergesJacobi_map_ofReal_fin_two_iff_convergesGaussSeidel`.

## Source correspondence

Coverage in `KhrapovVolkovComparativeAnalysis.tex`
(`arXiv:2307.09809`):
- Section 3.1 (`\label{Two unknowns}`, lines 131–166):
  - `\label{4}` (lines 133–139): `Papers.arxiv_2307_09809.jacobiDetMatrix_fin_two_det`,
    `Papers.arxiv_2307_09809.jacobiDetPoly_fin_two`.
  - `\label{5}`–`\label{6}` (lines 141–162): `Papers.arxiv_2307_09809.fin_two_polar_vieta`.
  - `\label{7}` (lines 163–166): `Papers.arxiv_2307_09809.jacobiDetMatrix_fin_two_roots_iff`,
    `Papers.arxiv_2307_09809.convergesJacobi_fin_two_iff`,
    `Papers.arxiv_2307_09809.convergesJacobi_map_ofReal_fin_two_iff`.
- Section 3.2 (lines 167–189):
  - `\label{8}` (lines 169–182): `Papers.arxiv_2307_09809.gaussSeidelDetMatrix_fin_two_det`,
    `Papers.arxiv_2307_09809.gaussSeidelDetPoly_fin_two`,
    `Papers.arxiv_2307_09809.gaussSeidelReducedDetMatrix_fin_two_det`,
    `Papers.arxiv_2307_09809.gaussSeidelDetMatrix_fin_two_root_iff`,
    `Papers.arxiv_2307_09809.gaussSeidelDetMatrix_fin_two_roots_iff`.
  - `\label{9}` and equivalence conclusion (lines 183–188):
    `Papers.arxiv_2307_09809.convergesGaussSeidel_fin_two_iff`,
    `Papers.arxiv_2307_09809.convergesGaussSeidel_map_ofReal_fin_two_iff`,
    `Papers.arxiv_2307_09809.convergesJacobi_fin_two_iff_convergesGaussSeidel`,
    `Papers.arxiv_2307_09809.convergesJacobi_map_ofReal_fin_two_iff_convergesGaussSeidel`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2307_09809

/-! ### 1. Jacobi Convergence for `2 × 2` Systems (Eqs. (4)–(7)) -/

/-- Explicit determinant formula (Eq. `(4)`) for the `2 × 2` Jacobi pencil:
`(jacobiDetMatrix A lam).det = lam ^ 2 * (A 0 0 * A 1 1) - A 0 1 * A 1 0`. -/
theorem jacobiDetMatrix_fin_two_det (A : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) :
    (jacobiDetMatrix A lam).det = lam ^ 2 * (A 0 0 * A 1 1) - A 0 1 * A 1 0 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Explicit polynomial formula (Eq. `(4)`) for the `2 × 2` Jacobi determinant polynomial:
`jacobiDetPoly A = C (A 0 0 * A 1 1) * X ^ 2 - C (A 0 1 * A 1 0)`. -/
theorem jacobiDetPoly_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    jacobiDetPoly A = C (A 0 0 * A 1 1) * X ^ 2 - C (A 0 1 * A 1 0) := by
  apply Polynomial.funext; intro lam
  rw [jacobiDetPoly_eval, jacobiDetMatrix_fin_two_det]; simp; ring

/-- Polar Vieta derivation (Eqs. `(5)`–`(6)`): when two polar roots `r₁ e^{i φ₁}` and `r₂ e^{i φ₂}`
(`0 ≤ r₁, r₂`) satisfy Vieta's relations `r₁ e^{i φ₁} + r₂ e^{i φ₂} = 0` and
`r₁ r₂ e^{i (φ₁ + φ₂)} = -(a₁₂ * a₂₁) / (a₁₁ * a₂₂)`, one has `r₁ = r₂`,
`r₁ * r₂ = r₁ ^ 2 = ‖(A 0 1 * A 1 0) / (A 0 0 * A 1 1)‖`, and `r₁ < 1 ∧ r₂ < 1` iff
`‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖` (given `A 0 0 * A 1 1 ≠ 0`). -/
theorem fin_two_polar_vieta {A : Matrix (Fin 2) (Fin 2) ℂ} (hdiag : A 0 0 * A 1 1 ≠ 0)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (φ₁ φ₂ : ℝ)
    (hsum : (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) +
      (r₂ : ℂ) * Complex.exp (Complex.I * φ₂) = 0)
    (hprod : (r₁ : ℂ) * (r₂ : ℂ) * Complex.exp (Complex.I * (φ₁ + φ₂)) =
      -(A 0 1 * A 1 0) / (A 0 0 * A 1 1)) :
    r₁ = r₂ ∧ r₁ * r₂ = r₁ ^ 2 ∧
      r₁ ^ 2 = ‖(A 0 1 * A 1 0) / (A 0 0 * A 1 1)‖ ∧
      ((r₁ < 1 ∧ r₂ < 1) ↔ ‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖) := by
  have hn1 : ‖Complex.exp (Complex.I * φ₁)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ₁
  have hn2 : ‖Complex.exp (Complex.I * φ₂)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ₂
  have hn12 : ‖Complex.exp (Complex.I * (φ₁ + φ₂))‖ = 1 := by
    rw [mul_comm, ← Complex.ofReal_add]; exact Complex.norm_exp_ofReal_mul_I (φ₁ + φ₂)
  have heq_neg : (r₁ : ℂ) * Complex.exp (Complex.I * φ₁) =
      -((r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) := eq_neg_of_add_eq_zero_left hsum
  have hr12 : r₁ = r₂ := by
    have hn := congrArg norm heq_neg
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hn1, hn2, mul_one,
      abs_of_nonneg hr₁, abs_of_nonneg hr₂] at hn
    exact hn
  have hsq_eq : r₁ ^ 2 = ‖(A 0 1 * A 1 0) / (A 0 0 * A 1 1)‖ := by
    have hn := congrArg norm hprod
    rw [norm_mul, norm_mul, hn12, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr₁, abs_of_nonneg hr₂, ← hr12, ← sq,
      neg_div, norm_neg] at hn
    exact hn
  refine ⟨hr12, by rw [hr12, sq], hsq_eq, ?_⟩
  rw [← hr12, and_self, ← sq_lt_one_iff₀ hr₁, hsq_eq, norm_div, div_lt_one (norm_pos_iff.mpr hdiag)]

/-- Determinant-root characterization (Eq. `(7)`) for `2 × 2` Jacobi convergence: when
`∀ i : Fin 2, A i i ≠ 0`, every root of `(jacobiDetMatrix A lam).det = 0` has `‖lam‖ < 1` if and
only if `‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖`. -/
theorem jacobiDetMatrix_fin_two_roots_iff {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdiag : ∀ i : Fin 2, A i i ≠ 0) :
    (∀ lam : ℂ, (jacobiDetMatrix A lam).det = 0 → ‖lam‖ < 1) ↔
      ‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖ := by
  have hprod_ne : A 0 0 * A 1 1 ≠ 0 := mul_ne_zero (hdiag 0) (hdiag 1)
  have hnorm_pos : 0 < ‖A 0 0 * A 1 1‖ := norm_pos_iff.mpr hprod_ne
  constructor
  · intro hroots
    obtain ⟨lam, hlam⟩ :=
      IsAlgClosed.exists_pow_nat_eq ((A 0 1 * A 1 0) / (A 0 0 * A 1 1)) two_pos
    have hlam2 : lam ^ 2 = (A 0 1 * A 1 0) / (A 0 0 * A 1 1) := by simpa using hlam
    have hdet0 : (jacobiDetMatrix A lam).det = 0 := by
      rw [jacobiDetMatrix_fin_two_det, hlam2, div_mul_cancel₀ _ hprod_ne, sub_self]
    have hlt := hroots lam hdet0
    have hsq : ‖lam‖ ^ 2 < 1 := by nlinarith [norm_nonneg lam]
    rw [← norm_pow, hlam2, norm_div, div_lt_one hnorm_pos] at hsq
    exact hsq
  · intro hlt lam hdet0
    rw [jacobiDetMatrix_fin_two_det, sub_eq_zero] at hdet0
    have hnorm := congrArg norm hdet0
    rw [norm_mul, norm_pow] at hnorm
    have hsq : ‖lam‖ ^ 2 < 1 := by
      have : ‖lam‖ ^ 2 * ‖A 0 0 * A 1 1‖ < 1 * ‖A 0 0 * A 1 1‖ := by
        rw [hnorm, one_mul]; exact hlt
      exact lt_of_mul_lt_mul_right this hnorm_pos.le
    nlinarith [norm_nonneg lam]

/-- Strict inequality `‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖` automatically implies nonzero diagonal
entries and nonsingularity `A.det ≠ 0` for `2 × 2` matrices. -/
theorem det_ne_zero_of_norm_offDiag_lt_diag_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hlt : ‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖) :
    A.det ≠ 0 ∧ ∀ i : Fin 2, A i i ≠ 0 := by
  have hprod : A 0 0 * A 1 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlt
    exact (norm_nonneg _).not_gt hlt
  have hdiag : ∀ i : Fin 2, A i i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact left_ne_zero_of_mul hprod
    · exact right_ne_zero_of_mul hprod
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    intro h0
    have heq : A 0 0 * A 1 1 = A 0 1 * A 1 0 := sub_eq_zero.mp h0
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hdet, hdiag⟩

/-- **Section 3.1 main theorem (Eq. `(7)`)**: a `2 × 2` complex matrix `A` converges under the
Jacobi method if and only if `‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖`. -/
theorem convergesJacobi_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ConvergesJacobi A ↔ ‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖ := by
  constructor
  · intro hJ
    exact (jacobiDetMatrix_fin_two_roots_iff hJ.diag_ne_zero).mp
      ((convergesJacobi_iff_forall_det_eq_zero_norm_lt_one hJ.det_ne_zero hJ.diag_ne_zero).mp hJ)
  · intro hlt
    obtain ⟨hdet, hdiag⟩ := det_ne_zero_of_norm_offDiag_lt_diag_fin_two hlt
    exact (convergesJacobi_iff_forall_det_eq_zero_norm_lt_one hdet hdiag).mpr
      ((jacobiDetMatrix_fin_two_roots_iff hdiag).mpr hlt)

/-- Real specialization of `Papers.arxiv_2307_09809.convergesJacobi_fin_two_iff`: for a
real `2 × 2` matrix `A`, `ConvergesJacobi (A.map Complex.ofRealHom)` holds iff
`|A 0 1 * A 1 0| < |A 0 0 * A 1 1|`. -/
theorem convergesJacobi_map_ofReal_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ConvergesJacobi (A.map Complex.ofRealHom) ↔ |A 0 1 * A 1 0| < |A 0 0 * A 1 1| := by
  rw [convergesJacobi_fin_two_iff]
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-! ### 2. Gauss–Seidel Convergence and Equivalence for `2 × 2` Systems (Eqs. (8)–(9)) -/

/-- Explicit determinant formula (Eq. `(8)`) for the `2 × 2` Gauss–Seidel pencil:
`(gaussSeidelDetMatrix A lam).det = lam ^ 2 * (A 0 0 * A 1 1) - lam * (A 0 1 * A 1 0)`. -/
theorem gaussSeidelDetMatrix_fin_two_det (A : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) :
    (gaussSeidelDetMatrix A lam).det = lam ^ 2 * (A 0 0 * A 1 1) - lam * (A 0 1 * A 1 0) := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Explicit polynomial formula (Eq. `(8)`) for the `2 × 2` Gauss–Seidel determinant polynomial:
`gaussSeidelDetPoly A = C (A 0 0 * A 1 1) * X ^ 2 - C (A 0 1 * A 1 0) * X`. -/
theorem gaussSeidelDetPoly_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    gaussSeidelDetPoly A = C (A 0 0 * A 1 1) * X ^ 2 - C (A 0 1 * A 1 0) * X := by
  apply Polynomial.funext; intro lam
  rw [gaussSeidelDetPoly_eval, gaussSeidelDetMatrix_fin_two_det]; simp; ring

/-- Explicit reduced Gauss–Seidel determinant (factoring `lam` out of Eq. `(8)`):
`(gaussSeidelReducedDetMatrix A lam).det = lam * (A 0 0 * A 1 1) - A 0 1 * A 1 0`. -/
theorem gaussSeidelReducedDetMatrix_fin_two_det (A : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ) :
    (gaussSeidelReducedDetMatrix A lam).det = lam * (A 0 0 * A 1 1) - A 0 1 * A 1 0 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Explicit roots `λ₁ = 0` and `λ₂ = (A 0 1 * A 1 0) / (A 0 0 * A 1 1)` of Eq. `(8)`:
when `A 0 0 * A 1 1 ≠ 0`, `(gaussSeidelDetMatrix A lam).det = 0` iff `lam = 0` or
`lam = (A 0 1 * A 1 0) / (A 0 0 * A 1 1)`. -/
theorem gaussSeidelDetMatrix_fin_two_root_iff {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdiag : A 0 0 * A 1 1 ≠ 0) (lam : ℂ) :
    (gaussSeidelDetMatrix A lam).det = 0 ↔
      lam = 0 ∨ lam = (A 0 1 * A 1 0) / (A 0 0 * A 1 1) := by
  rw [gaussSeidelDetMatrix_fin_two_det]
  have hfac : lam ^ 2 * (A 0 0 * A 1 1) - lam * (A 0 1 * A 1 0) =
      lam * (A 0 0 * A 1 1) * (lam - (A 0 1 * A 1 0) / (A 0 0 * A 1 1)) := by
    have hdiv : lam * (A 0 0 * A 1 1) * ((A 0 1 * A 1 0) / (A 0 0 * A 1 1)) =
        lam * (A 0 1 * A 1 0) := by rw [mul_assoc, mul_div_cancel₀ _ hdiag]
    rw [mul_sub, hdiv]
    ring
  rw [hfac, mul_eq_zero, mul_eq_zero, or_iff_left hdiag, sub_eq_zero]

/-- Determinant-root characterization (Eq. `(9)`) for `2 × 2` Gauss–Seidel convergence: when
`∀ i : Fin 2, A i i ≠ 0`, every root of `(gaussSeidelDetMatrix A lam).det = 0` satisfies
`‖lam‖ < 1` if and only if `‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖`. -/
theorem gaussSeidelDetMatrix_fin_two_roots_iff {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdiag : ∀ i : Fin 2, A i i ≠ 0) :
    (∀ lam : ℂ, (gaussSeidelDetMatrix A lam).det = 0 → ‖lam‖ < 1) ↔
      ‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖ := by
  have hprod_ne : A 0 0 * A 1 1 ≠ 0 := mul_ne_zero (hdiag 0) (hdiag 1)
  have hnorm_pos : 0 < ‖A 0 0 * A 1 1‖ := norm_pos_iff.mpr hprod_ne
  simp_rw [gaussSeidelDetMatrix_fin_two_root_iff hprod_ne]
  constructor
  · intro h
    have hlt := h _ (Or.inr rfl)
    rwa [norm_div, div_lt_one hnorm_pos] at hlt
  · intro hlt lam hlam
    rcases hlam with rfl | rfl
    · simp
    · rwa [norm_div, div_lt_one hnorm_pos]

/-- **Section 3.2 main theorem (Eq. `(9)`)**: a `2 × 2` complex matrix `A` converges under the
Gauss–Seidel method if and only if `‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖`. -/
theorem convergesGaussSeidel_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ConvergesGaussSeidel A ↔ ‖A 0 1 * A 1 0‖ < ‖A 0 0 * A 1 1‖ := by
  constructor
  · intro hGS
    exact (gaussSeidelDetMatrix_fin_two_roots_iff hGS.diag_ne_zero).mp
      ((convergesGaussSeidel_iff_forall_det_eq_zero_norm_lt_one hGS.det_ne_zero
        hGS.diag_ne_zero).mp hGS)
  · intro hlt
    obtain ⟨hdet, hdiag⟩ := det_ne_zero_of_norm_offDiag_lt_diag_fin_two hlt
    exact (convergesGaussSeidel_iff_forall_det_eq_zero_norm_lt_one hdet hdiag).mpr
      ((gaussSeidelDetMatrix_fin_two_roots_iff hdiag).mpr hlt)

/-- Real specialization of `Papers.arxiv_2307_09809.convergesGaussSeidel_fin_two_iff`: for a
real `2 × 2` matrix `A`, `ConvergesGaussSeidel (A.map Complex.ofRealHom)` holds iff
`|A 0 1 * A 1 0| < |A 0 0 * A 1 1|`. -/
theorem convergesGaussSeidel_map_ofReal_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ConvergesGaussSeidel (A.map Complex.ofRealHom) ↔ |A 0 1 * A 1 0| < |A 0 0 * A 1 1| := by
  rw [convergesGaussSeidel_fin_two_iff]
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-- **Section 3 equivalence theorem**: for every `2 × 2` complex matrix `A`, the Jacobi method and
the Gauss–Seidel method have identical convergence ranges:
`ConvergesJacobi A ↔ ConvergesGaussSeidel A`. -/
theorem convergesJacobi_fin_two_iff_convergesGaussSeidel (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ConvergesJacobi A ↔ ConvergesGaussSeidel A := by
  rw [convergesJacobi_fin_two_iff, convergesGaussSeidel_fin_two_iff]

/-- Real specialization of
`Papers.arxiv_2307_09809.convergesJacobi_fin_two_iff_convergesGaussSeidel`: for every real
`2 × 2` matrix `A`, `ConvergesJacobi (A.map Complex.ofRealHom) ↔
ConvergesGaussSeidel (A.map Complex.ofRealHom)`. -/
theorem convergesJacobi_map_ofReal_fin_two_iff_convergesGaussSeidel
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ConvergesJacobi (A.map Complex.ofRealHom) ↔
      ConvergesGaussSeidel (A.map Complex.ofRealHom) :=
  convergesJacobi_fin_two_iff_convergesGaussSeidel (A.map Complex.ofRealHom)

end Papers.arxiv_2307_09809
end
