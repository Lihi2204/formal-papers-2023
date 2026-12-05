module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Laplagne, "Sum of squares
   decomposition of positive polynomials with rational coefficients", arXiv:2312.16801,
   https://arxiv.org/abs/2312.16801v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Santiago Laplagne, "Sum of squares decomposition of positive polynomials with rational
coefficients", arXiv:2312.16801 (arXiv:2312.16801v1; Journal of Pure and Applied Algebra,
2024, https://doi.org/10.1016/j.jpaa.2024.107631), https://arxiv.org/abs/2312.16801v1.
Copyright © 2023–2024 Santiago Laplagne. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see
Section 5 of CC BY 4.0). This Lean 4 formalization is an AI-generated adaptation of the
source preprint; no endorsement by the author is implied.
-/

public import PaperLib.Optimization.SumOfSquares.RationalGram
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Papers.arxiv_2312_16801.Block1
public import Papers.arxiv_2312_16801.Block2
public import Papers.arxiv_2312_16801.Nonsingular

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strictly Positive Rational Quartic That Is $\mathbb{R}$-SOS but Not $\mathbb{Q}$-SOS

This module formalizes Section 2, Section 3.3, and the headline theorems of Sections 3–4 of
Santiago Laplagne, *"Sum of squares decomposition of positive polynomials with rational
coefficients"* (`arXiv:2312.16801v1`). It combines the boundary rational-Gram criterion from
Hillar's theorem with the glued octonary quartic `hPoly = f(x) + g(y) + (x₂² - y₂²)²` to
simultaneously answer both open questions of Scheiderer (`Section 5.1`, questions 2 and 3).

## Main declarations

- **Cone of sums of squares & Hillar's theorem**:
  `LaplagneSOS.posSemidef_and_isUnit_det_iff_posDef`,
  `LaplagneSOS.hillar_rational_gram_of_real_posDef`,
  `LaplagneSOS.hillar_rational_bounded_gram_of_real_posDef`,
  `LaplagneSOS.not_exists_invertible_real_gram_of_not_isSumSq_rat`.
- **Glued quartic, positivity, and $\mathbb{Q}(\sqrt[3]{2})$ SOS decomposition**:
  `LaplagneSOS.embedX`, `LaplagneSOS.embedY`, `LaplagneSOS.rPoly`,
  `LaplagneSOS.hPoly_eq_fPoly_add_gPoly_add_rPoly_sq`, `LaplagneSOS.hPoly_isHomogeneous`,
  `LaplagneSOS.hPoly_nonneg`, `LaplagneSOS.hPoly_eval_eq_zero_iff`,
  `LaplagneSOS.hPoly_strictly_positive`, `LaplagneSOS.qCbrt2`,
  `LaplagneSOS.hPoly_eq_sum_eight_sq_qAlpha`, `LaplagneSOS.hPoly_isSumSq_qAlpha`,
  `LaplagneSOS.hPoly_isSumSq_real`.
- **Dual functional & rational SOS obstruction**:
  `LaplagneSOS.ellXYCoeff`, `LaplagneSOS.ellXY`, `LaplagneSOS.ellXY_embedX`,
  `LaplagneSOS.ellXY_embedY`, `LaplagneSOS.ellXY_embedX_mul_embedY_of_hom2`,
  `LaplagneSOS.ellXY_rPoly_sq_eq_zero`, `LaplagneSOS.ellXY_hPoly_eq_zero`,
  `LaplagneSOS.ellXY_sq_nonneg`, `LaplagneSOS.ellXY_sq_eq_zero_iff`,
  `LaplagneSOS.hPoly_not_isSumSq_rat`, `LaplagneSOS.hPoly_gram_not_isUnit`.
- **Headline theorems**:
  `LaplagneSOS.hPoly_main_theorem`,
  `LaplagneSOS.exists_strictly_positive_nonsingular_real_sos_not_rat_sos`.

## Source correspondence

- `\label{section:sos}` (`arXiv:2312.16801v1`, Section 2, lines 128–145):
  `posSemidef_and_isUnit_det_iff_posDef`, `hillar_rational_gram_of_real_posDef`,
  `hillar_rational_bounded_gram_of_real_posDef`,
  `not_exists_invertible_real_gram_of_not_isSumSq_rat`.
- Section 3.3 (`arXiv:2312.16801v1`, lines 298–335): `embedX`, `embedY`, `rPoly`,
  `hPoly_eq_fPoly_add_gPoly_add_rPoly_sq`, `hPoly_isHomogeneous`, `hPoly_nonneg`,
  `hPoly_eval_eq_zero_iff`, `hPoly_strictly_positive`, `qCbrt2`,
  `hPoly_eq_sum_eight_sq_qAlpha`, `hPoly_isSumSq_qAlpha`, `hPoly_isSumSq_real`,
  `ellXY`, `ellXY_sq_nonneg`, `ellXY_sq_eq_zero_iff`, `hPoly_not_isSumSq_rat`,
  `hPoly_main_theorem`.
- `\label{section:hyper}` & `\label{section:introduction}` (`arXiv:2312.16801v1`, Sections 1
  and 4): `exists_strictly_positive_nonsingular_real_sos_not_rat_sos`, `hPoly_gram_not_isUnit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace LaplagneSOS

open MvPolynomial Matrix Optimization.SumOfSquares

/-! ### Section 2: Cone of sums of squares and Hillar's theorem -/

section Section2

/-- Over any partially ordered star-ordered field `K`, a matrix `A : Matrix ι ι K` is positive
definite if and only if it is positive semidefinite and invertible (`IsUnit A.det`). -/
theorem posSemidef_and_isUnit_det_iff_posDef {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K] (A : Matrix ι ι K) :
    A.PosSemidef ∧ IsUnit A.det ↔ A.PosDef := by
  constructor
  · rintro ⟨hA, hdet⟩
    exact hA.posDef_iff_det_ne_zero.mpr (isUnit_iff_ne_zero.mp hdet)
  · intro hA
    exact ⟨hA.posSemidef, isUnit_iff_ne_zero.mpr (hA.posSemidef.posDef_iff_det_ne_zero.mp hA)⟩

/-- Hillar's Rational Gram Matrix Theorem (homogeneous form): if `f : MvPolynomial σ ℚ` admits an
invertible real positive semidefinite homogeneous Gram matrix `A` on `HomogeneousIndex σ d`, then
`f` admits a rational positive definite (hence invertible positive semidefinite) homogeneous Gram
matrix `Q` and satisfies `IsSumSq f` in `MvPolynomial σ ℚ`. -/
theorem hillar_rational_gram_of_real_posDef {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}
    {f : MvPolynomial σ ℚ}
    {A : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) ℝ}
    (hA : A.PosSemidef) (hA_unit : IsUnit A.det)
    (hAf : homGramPolyOver ℝ A = f.map (algebraMap ℚ ℝ)) :
    (∃ Q : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) ℚ,
      Q.PosDef ∧ Q.PosSemidef ∧ IsUnit Q.det ∧ homGramPolyOver ℚ Q = f) ∧ IsSumSq f := by
  have hA_pd : A.PosDef := (posSemidef_and_isUnit_det_iff_posDef A).mp ⟨hA, hA_unit⟩
  obtain ⟨Q, hQ_pd, hQf⟩ := exists_rat_posDef_homGramPolyOver_of_real_posDef hA_pd hAf
  have ⟨hQ_psd, hQ_unit⟩ := (posSemidef_and_isUnit_det_iff_posDef Q).mpr hQ_pd
  exact ⟨⟨Q, hQ_pd, hQ_psd, hQ_unit, hQf⟩,
    isSumSq_of_exists_rat_posDef_homGramPolyOver ⟨Q, hQ_pd, hQf⟩⟩

/-- Hillar's Rational Gram Matrix Theorem (bounded-degree form): if `f : MvPolynomial σ ℚ` admits
an invertible real positive semidefinite Gram matrix `A` on `BoundedDegreeIndex σ d`, then `f`
admits a rational positive definite Gram matrix `Q` and satisfies `IsSumSq f` in
`MvPolynomial σ ℚ`. -/
theorem hillar_rational_bounded_gram_of_real_posDef {σ : Type*} [Fintype σ] [DecidableEq σ]
    {d : ℕ} {f : MvPolynomial σ ℚ}
    {A : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ}
    (hA : A.PosSemidef) (hA_unit : IsUnit A.det)
    (hAf : gramPolyOver ℝ A = f.map (algebraMap ℚ ℝ)) :
    (∃ Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℚ,
      Q.PosDef ∧ Q.PosSemidef ∧ IsUnit Q.det ∧ gramPolyOver ℚ Q = f) ∧ IsSumSq f := by
  have hA_pd : A.PosDef := (posSemidef_and_isUnit_det_iff_posDef A).mp ⟨hA, hA_unit⟩
  obtain ⟨Q, hQ_pd, hQf⟩ := exists_rat_posDef_gramPolyOver_of_real_posDef hA_pd hAf
  have ⟨hQ_psd, hQ_unit⟩ := (posSemidef_and_isUnit_det_iff_posDef Q).mpr hQ_pd
  exact ⟨⟨Q, hQ_pd, hQ_psd, hQ_unit, hQf⟩,
    isSumSq_of_exists_rat_posDef_gramPolyOver ⟨Q, hQ_pd, hQf⟩⟩

/-- Boundary corollary: if `f : MvPolynomial σ ℚ` is not a sum of squares over `ℚ`, then every
real positive semidefinite homogeneous Gram matrix `A` representing `f` is singular
(`¬ IsUnit A.det`). -/
theorem not_exists_invertible_real_gram_of_not_isSumSq_rat
    {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ} {f : MvPolynomial σ ℚ} (hf : ¬ IsSumSq f)
    (A : Matrix (HomogeneousIndex σ d) (HomogeneousIndex σ d) ℝ)
    (hA : A.PosSemidef) (hAf : homGramPolyOver ℝ A = f.map (algebraMap ℚ ℝ)) :
    ¬ IsUnit A.det :=
  fun hunit ↦ hf (hillar_rational_gram_of_real_posDef hA hunit hAf).2

end Section2

/-! ### Section 3.3: Gluing `f`, `g`, and `r = x₂² - y₂²` into `hPoly` -/

section Gluing

/-- Variable-inclusion algebra homomorphism embedding `R[x₀, x₁, x₂, x₃]` into
`R[x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃]` on coordinates `0..3`. -/
noncomputable def embedX (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 8) R :=
  MvPolynomial.rename (Fin.castAdd 4)

/-- Definitional formula for `embedX`. -/
theorem embedX_def (R : Type*) [CommSemiring R] :
    embedX R = MvPolynomial.rename (Fin.castAdd 4) := rfl

/-- Variable-inclusion algebra homomorphism embedding `R[y₀, y₁, y₂, y₃]` into
`R[x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃]` on coordinates `4..7`. -/
noncomputable def embedY (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 8) R :=
  MvPolynomial.rename (Fin.natAdd 4)

/-- Definitional formula for `embedY`. -/
theorem embedY_def (R : Type*) [CommSemiring R] :
    embedY R = MvPolynomial.rename (Fin.natAdd 4) := rfl

@[simp]
lemma embedX_X (R : Type*) [CommSemiring R] (i : Fin 4) :
    embedX R (X i) = X (Fin.castAdd 4 i) := by
  rw [embedX_def, rename_X]

@[simp]
lemma embedY_X (R : Type*) [CommSemiring R] (i : Fin 4) :
    embedY R (X i) = X (Fin.natAdd 4 i) := by
  rw [embedY_def, rename_X]

@[simp]
lemma eval_embedX {R : Type*} [CommSemiring R] (z : Fin 8 → R) (p : MvPolynomial (Fin 4) R) :
    eval z (embedX R p) = eval (fun i ↦ z (Fin.castAdd 4 i)) p := by
  rw [embedX_def, eval_rename]; rfl

@[simp]
lemma eval_embedY {R : Type*} [CommSemiring R] (z : Fin 8 → R) (p : MvPolynomial (Fin 4) R) :
    eval z (embedY R p) = eval (fun i ↦ z (Fin.natAdd 4 i)) p := by
  rw [embedY_def, eval_rename]; rfl

/-- Scalar coefficient mapping commutes with `embedX`. -/
lemma map_embedX {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial (Fin 4) R) : (embedX R p).map φ = embedX S (p.map φ) := by
  rw [embedX_def, embedX_def, map_rename]

/-- Scalar coefficient mapping commutes with `embedY`. -/
lemma map_embedY {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial (Fin 4) R) : (embedY R p).map φ = embedY S (p.map φ) := by
  rw [embedY_def, embedY_def, map_rename]

/-- Embedding `x`-block polynomials into `8` variables via `embedX` preserves homogeneity. -/
lemma embedX_isHomogeneous {R : Type*} [CommSemiring R] {d : ℕ} {p : MvPolynomial (Fin 4) R}
    (hp : p.IsHomogeneous d) : (embedX R p).IsHomogeneous d := by
  rw [embedX_def]; exact hp.rename_isHomogeneous

/-- Embedding `y`-block polynomials into `8` variables via `embedY` preserves homogeneity. -/
lemma embedY_isHomogeneous {R : Type*} [CommSemiring R] {d : ℕ} {p : MvPolynomial (Fin 4) R}
    (hp : p.IsHomogeneous d) : (embedY R p).IsHomogeneous d := by
  rw [embedY_def]; exact hp.rename_isHomogeneous

/-- The gluing quadratic polynomial `r = x₂² - y₂²` in `ℚ[x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃]`. -/
noncomputable def rPoly : MvPolynomial (Fin 8) ℚ := X 2 ^ 2 - X 6 ^ 2

/-- Definitional formula for `rPoly`. -/
theorem rPoly_def : rPoly = (X 2 ^ 2 - X 6 ^ 2 : MvPolynomial (Fin 8) ℚ) := rfl

/-- `rPoly` is homogeneous of degree `2`. -/
theorem rPoly_isHomogeneous : rPoly.IsHomogeneous 2 := by
  rw [rPoly_def]
  exact (isHomogeneous_X_pow 2 2).sub (isHomogeneous_X_pow 6 2)

private lemma fPoly_eq_expr :
    fPoly = 40 * X 0 ^ 4 + 8 * X 0 ^ 2 * X 1 ^ 2 + 32 * X 0 ^ 2 * X 1 * X 2 +
      64 * X 0 ^ 2 * X 1 * X 3 + 16 * X 0 ^ 2 * X 2 ^ 2 + 16 * X 0 ^ 2 * X 2 * X 3 +
      32 * X 0 ^ 2 * X 3 ^ 2 + 2 * X 1 ^ 4 + 8 * X 1 ^ 2 * X 2 ^ 2 +
      8 * X 1 ^ 2 * X 2 * X 3 + 16 * X 1 * X 2 * X 3 ^ 2 + 8 * X 2 ^ 2 * X 3 ^ 2 +
      8 * X 3 ^ 4 := rfl

private lemma gPoly_eq_expr :
    gPoly = q1Poly ^ 2 + q2Poly ^ 2 + q3Poly ^ 2 + q4Poly ^ 2 := rfl

private lemma q1Poly_eq_expr : q1Poly = X 0 ^ 2 - X 3 ^ 2 := rfl
private lemma q2Poly_eq_expr : q2Poly = X 1 ^ 2 - X 3 ^ 2 := rfl
private lemma q3Poly_eq_expr : q3Poly = X 2 ^ 2 - X 3 ^ 2 := rfl
private lemma q4Poly_eq_expr :
    q4Poly = -(X 0 ^ 2) - X 0 * X 1 - X 0 * X 2 + X 0 * X 3 - X 1 * X 2 + X 1 * X 3 + X 2 * X 3 :=
  rfl

/-- Exact block-gluing decomposition `hPoly = embedX ℚ fPoly + embedY ℚ gPoly + rPoly²`. -/
theorem hPoly_eq_fPoly_add_gPoly_add_rPoly_sq :
    hPoly = embedX ℚ fPoly + embedY ℚ gPoly + rPoly ^ 2 := by
  rw [hPoly_def, fPoly_eq_expr, gPoly_eq_expr, q1Poly_eq_expr, q2Poly_eq_expr,
    q3Poly_eq_expr, q4Poly_eq_expr, rPoly_def]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, embedX_X, embedY_X]
  rfl

/-- `hPoly` is homogeneous of degree `4`. -/
theorem hPoly_isHomogeneous : hPoly.IsHomogeneous 4 := by
  rw [hPoly_eq_fPoly_add_gPoly_add_rPoly_sq]
  exact ((embedX_isHomogeneous fPoly_isHomogeneous).add
    (embedY_isHomogeneous gPoly_isHomogeneous)).add (rPoly_isHomogeneous.pow 2)

private lemma eval_hPoly_decomp (z : Fin 8 → ℝ) :
    eval z (hPoly.map (algebraMap ℚ ℝ)) =
      eval (fun i ↦ z (Fin.castAdd 4 i)) (fPoly.map (algebraMap ℚ ℝ)) +
      eval (fun i ↦ z (Fin.natAdd 4 i)) (gPoly.map (algebraMap ℚ ℝ)) +
      (z 2 ^ 2 - z 6 ^ 2) ^ 2 := by
  rw [hPoly_eq_fPoly_add_gPoly_add_rPoly_sq]
  simp only [map_add, map_pow, map_embedX, map_embedY, eval_embedX, eval_embedY]
  rw [rPoly_def]
  simp only [map_sub, map_pow, map_X, eval_X]

/-- `hPoly` is everywhere nonnegative on `ℝ⁸`. -/
theorem hPoly_nonneg (z : Fin 8 → ℝ) : 0 ≤ eval z (hPoly.map (algebraMap ℚ ℝ)) := by
  rw [eval_hPoly_decomp]
  have hf := isSumSq_eval_nonneg fPoly_isSumSq_real (fun i ↦ z (Fin.castAdd 4 i))
  have hg := gPoly_nonneg (fun i ↦ z (Fin.natAdd 4 i))
  have hr : 0 ≤ (z 2 ^ 2 - z 6 ^ 2) ^ 2 := sq_nonneg _
  linarith

/-- `h(z) = 0` for `z ∈ ℝ⁸` if and only if `z = 0`. -/
theorem hPoly_eval_eq_zero_iff (z : Fin 8 → ℝ) :
    eval z (hPoly.map (algebraMap ℚ ℝ)) = 0 ↔ z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, eval_hPoly]; norm_num⟩
  rw [eval_hPoly_decomp] at h0
  let x : Fin 4 → ℝ := fun i ↦ z (Fin.castAdd 4 i)
  let y : Fin 4 → ℝ := fun i ↦ z (Fin.natAdd 4 i)
  have hf_nn : 0 ≤ eval x (fPoly.map (algebraMap ℚ ℝ)) :=
    isSumSq_eval_nonneg fPoly_isSumSq_real x
  have hg_nn : 0 ≤ eval y (gPoly.map (algebraMap ℚ ℝ)) := gPoly_nonneg y
  have hr_nn : 0 ≤ (z 2 ^ 2 - z 6 ^ 2) ^ 2 := sq_nonneg _
  have hf0 : eval x (fPoly.map (algebraMap ℚ ℝ)) = 0 := by linarith
  have hg0 : eval y (gPoly.map (algebraMap ℚ ℝ)) = 0 := by linarith
  have hr0 : (z 2 ^ 2 - z 6 ^ 2) ^ 2 = 0 := by linarith
  have hy : y = 0 := (gPoly_eq_zero_iff y).mp hg0
  have hz6 : z 6 = 0 := by simpa [y] using congrFun hy 2
  have hz2 : z 2 = 0 := by
    have : z 2 ^ 2 - z 6 ^ 2 = 0 := sq_eq_zero_iff.mp hr0
    rw [hz6] at this
    nlinarith
  have hx : x = 0 := fPoly_no_real_root_with_x2_zero x (by simpa [x] using hz2) hf0
  ext k
  fin_cases k
  · exact congrFun hx 0
  · exact congrFun hx 1
  · exact hz2
  · exact congrFun hx 3
  · exact congrFun hy 0
  · exact congrFun hy 1
  · exact hz6
  · exact congrFun hy 3

/-- `hPoly` is strictly positive on `ℝ⁸ \ {0}`. -/
theorem hPoly_strictly_positive (z : Fin 8 → ℝ) (hz : z ≠ 0) :
    0 < eval z (hPoly.map (algebraMap ℚ ℝ)) :=
  lt_of_le_of_ne (hPoly_nonneg z) (Ne.symm (mt (hPoly_eval_eq_zero_iff z).mp hz))

/-! ### Sum-of-squares decomposition over `ℚ(∛2)[x, y]` and `ℝ[x, y]` -/

/-- The cubic number field `ℚ(∛2) ⊂ ℝ` generated by `alpha`. -/
noncomputable abbrev qCbrt2 : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({alpha} : Set ℝ)

private lemma p1Poly_eq_expr :
    p1Poly = C (-4 * alpha ^ 2 + 4 * alpha - 2) * X 0 ^ 2 + X 1 ^ 2 -
      2 * X 1 * X 2 + 2 * X 2 * X 3 - 2 * X 3 ^ 2 := rfl

private lemma p2Poly_eq_expr :
    p2Poly = C (-4 * alpha ^ 2 - 4 * alpha + 6) * X 0 ^ 2 + X 1 ^ 2 +
      2 * X 1 * X 2 + 2 * X 2 * X 3 + 2 * X 3 ^ 2 := rfl

private lemma p3Poly_eq_expr :
    p3Poly = C (4 * alpha) * X 0 * X 1 + 4 * X 0 * X 2 + C (4 * alpha ^ 2) * X 0 * X 3 := rfl

private lemma isHomogeneous_X_mul_X_qAlpha (i j : Fin 4) :
    (X i * X j : MvPolynomial (Fin 4) ↥qCbrt2).IsHomogeneous 2 :=
  (isHomogeneous_X _ i).mul (isHomogeneous_X _ j)

private lemma isHomogeneous_X_sq_qAlpha (i : Fin 4) :
    (X i ^ 2 : MvPolynomial (Fin 4) ↥qCbrt2).IsHomogeneous 2 :=
  isHomogeneous_X_pow i 2

/-- Over `ℚ(∛2)[x, y]`, `hPoly` decomposes explicitly as a sum of eight squares of homogeneous
degree-`2` polynomials. -/
theorem hPoly_eq_sum_eight_sq_qAlpha :
    ∃ p₁ p₂ p₃ q₁ q₂ q₃ q₄ r : MvPolynomial (Fin 8) ↥qCbrt2,
      p₁.IsHomogeneous 2 ∧ p₂.IsHomogeneous 2 ∧ p₃.IsHomogeneous 2 ∧
      q₁.IsHomogeneous 2 ∧ q₂.IsHomogeneous 2 ∧ q₃.IsHomogeneous 2 ∧ q₄.IsHomogeneous 2 ∧
      r.IsHomogeneous 2 ∧
      hPoly.map (algebraMap ℚ ↥qCbrt2) =
        p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 + q₄ ^ 2 + r ^ 2 := by
  let a : ↥qCbrt2 := ⟨alpha, IntermediateField.mem_adjoin_simple_self ℚ alpha⟩
  let p1Q : MvPolynomial (Fin 4) ↥qCbrt2 :=
    C (-4 * a ^ 2 + 4 * a - 2) * X 0 ^ 2 + X 1 ^ 2 -
      C 2 * (X 1 * X 2) + C 2 * (X 2 * X 3) - C 2 * X 3 ^ 2
  let p2Q : MvPolynomial (Fin 4) ↥qCbrt2 :=
    C (-4 * a ^ 2 - 4 * a + 6) * X 0 ^ 2 + X 1 ^ 2 +
      C 2 * (X 1 * X 2) + C 2 * (X 2 * X 3) + C 2 * X 3 ^ 2
  let p3Q : MvPolynomial (Fin 4) ↥qCbrt2 :=
    C (4 * a) * (X 0 * X 1) + C 4 * (X 0 * X 2) + C (4 * a ^ 2) * (X 0 * X 3)
  have hp1_hom : p1Q.IsHomogeneous 2 :=
    ((((((isHomogeneous_X_sq_qAlpha 0).C_mul _).add (isHomogeneous_X_sq_qAlpha 1)).sub
      ((isHomogeneous_X_mul_X_qAlpha 1 2).C_mul 2)).add
      ((isHomogeneous_X_mul_X_qAlpha 2 3).C_mul 2)).sub
      ((isHomogeneous_X_sq_qAlpha 3).C_mul 2))
  have hp2_hom : p2Q.IsHomogeneous 2 :=
    ((((((isHomogeneous_X_sq_qAlpha 0).C_mul _).add (isHomogeneous_X_sq_qAlpha 1)).add
      ((isHomogeneous_X_mul_X_qAlpha 1 2).C_mul 2)).add
      ((isHomogeneous_X_mul_X_qAlpha 2 3).C_mul 2)).add
      ((isHomogeneous_X_sq_qAlpha 3).C_mul 2))
  have hp3_hom : p3Q.IsHomogeneous 2 :=
    (((isHomogeneous_X_mul_X_qAlpha 0 1).C_mul (4 * a)).add
      ((isHomogeneous_X_mul_X_qAlpha 0 2).C_mul 4)).add
      ((isHomogeneous_X_mul_X_qAlpha 0 3).C_mul (4 * a ^ 2))
  have hf_eq : fPoly.map (algebraMap ℚ ↥qCbrt2) = p1Q ^ 2 + p2Q ^ 2 + p3Q ^ 2 := by
    apply MvPolynomial.map_injective (algebraMap ↥qCbrt2 ℝ) (algebraMap ↥qCbrt2 ℝ).injective
    have ha_coe : algebraMap ↥qCbrt2 ℝ a = alpha := rfl
    have hcomp : ((fPoly.map (algebraMap ℚ ↥qCbrt2)).map (algebraMap ↥qCbrt2 ℝ)) =
        fPoly.map (algebraMap ℚ ℝ) := by
      rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [hcomp, fPoly_map_real_eq_sum_sq, p1Poly_eq_expr, p2Poly_eq_expr, p3Poly_eq_expr]
    simp only [p1Q, p2Q, p3Q, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
      MvPolynomial.map_C, MvPolynomial.map_X, ha_coe]
    ring
  refine ⟨embedX ↥qCbrt2 p1Q, embedX ↥qCbrt2 p2Q, embedX ↥qCbrt2 p3Q,
    embedY ↥qCbrt2 (q1Poly.map (algebraMap ℚ ↥qCbrt2)),
    embedY ↥qCbrt2 (q2Poly.map (algebraMap ℚ ↥qCbrt2)),
    embedY ↥qCbrt2 (q3Poly.map (algebraMap ℚ ↥qCbrt2)),
    embedY ↥qCbrt2 (q4Poly.map (algebraMap ℚ ↥qCbrt2)),
    rPoly.map (algebraMap ℚ ↥qCbrt2),
    embedX_isHomogeneous hp1_hom, embedX_isHomogeneous hp2_hom, embedX_isHomogeneous hp3_hom,
    embedY_isHomogeneous (q1Poly_isHomogeneous.map _),
    embedY_isHomogeneous (q2Poly_isHomogeneous.map _),
    embedY_isHomogeneous (q3Poly_isHomogeneous.map _),
    embedY_isHomogeneous (q4Poly_isHomogeneous.map _),
    rPoly_isHomogeneous.map _, ?_⟩
  rw [hPoly_eq_fPoly_add_gPoly_add_rPoly_sq, map_add, map_add, map_pow,
    map_embedX, map_embedY, hf_eq, gPoly_eq_expr]
  simp only [map_add, map_pow]
  ring

/-- `hPoly` is a sum of squares over `ℚ(∛2)[x, y]`. -/
theorem hPoly_isSumSq_qAlpha : IsSumSq (hPoly.map (algebraMap ℚ ↥qCbrt2)) := by
  obtain ⟨p₁, p₂, p₃, q₁, q₂, q₃, q₄, r, _, _, _, _, _, _, _, _, heq⟩ :=
    hPoly_eq_sum_eight_sq_qAlpha
  rw [heq]
  exact (((((((IsSquare.sq p₁).isSumSq.add (IsSquare.sq p₂).isSumSq).add
    (IsSquare.sq p₃).isSumSq).add (IsSquare.sq q₁).isSumSq).add
    (IsSquare.sq q₂).isSumSq).add (IsSquare.sq q₃).isSumSq).add
    (IsSquare.sq q₄).isSumSq).add (IsSquare.sq r).isSumSq

/-- `hPoly` is a sum of squares over `ℝ[x, y]`. -/
theorem hPoly_isSumSq_real : IsSumSq (hPoly.map (algebraMap ℚ ℝ)) := by
  obtain ⟨p₁, p₂, p₃, q₁, q₂, q₃, q₄, r, _, _, _, _, _, _, _, _, heq⟩ :=
    hPoly_eq_sum_eight_sq_qAlpha
  have hcomp : hPoly.map (algebraMap ℚ ℝ) =
      (hPoly.map (algebraMap ℚ ↥qCbrt2)).map (algebraMap ↥qCbrt2 ℝ) := by
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
  rw [hcomp, heq]
  simp only [map_add, map_pow]
  exact (((((((IsSquare.sq _).isSumSq.add (IsSquare.sq _).isSumSq).add
    (IsSquare.sq _).isSumSq).add (IsSquare.sq _).isSumSq).add
    (IsSquare.sq _).isSumSq).add (IsSquare.sq _).isSumSq).add
    (IsSquare.sq _).isSumSq).add (IsSquare.sq _).isSumSq

end Gluing

/-! ### Section 3.3: Dual functional `ellXY` and nonexistence of a `ℚ`-SOS decomposition -/

section DualFunctional

private noncomputable def splitExpX (e : Fin 8 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castAdd 4 i)

private noncomputable def splitExpY (e : Fin 8 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.natAdd 4 j)

@[simp]
private lemma splitExpX_apply (e : Fin 8 →₀ ℕ) (i : Fin 4) :
    splitExpX e i = e (Fin.castAdd 4 i) := rfl

@[simp]
private lemma splitExpY_apply (e : Fin 8 →₀ ℕ) (j : Fin 4) :
    splitExpY e j = e (Fin.natAdd 4 j) := rfl

private lemma finsupp_degree_fin8 (e : Fin 8 →₀ ℕ) :
    e.degree = (splitExpX e).degree + (splitExpY e).degree := by
  have h8 : e.degree = ∑ k : Fin 8, e k := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun _ _ hk ↦ Finsupp.notMem_support_iff.mp hk
  have hx : (splitExpX e).degree = ∑ i : Fin 4, e (Fin.castAdd 4 i) := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi
  have hy : (splitExpY e).degree = ∑ j : Fin 4, e (Fin.natAdd 4 j) := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun _ _ hj ↦ Finsupp.notMem_support_iff.mp hj
  rw [h8, hx, hy, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
  have ha0 : e (Fin.castAdd 4 (0 : Fin 4)) = e 0 := rfl
  have ha1 : e (Fin.castAdd 4 (1 : Fin 4)) = e 1 := rfl
  have ha2 : e (Fin.castAdd 4 (2 : Fin 4)) = e 2 := rfl
  have ha3 : e (Fin.castAdd 4 (3 : Fin 4)) = e 3 := rfl
  have hb0 : e (Fin.natAdd 4 (0 : Fin 4)) = e 4 := rfl
  have hb1 : e (Fin.natAdd 4 (1 : Fin 4)) = e 5 := rfl
  have hb2 : e (Fin.natAdd 4 (2 : Fin 4)) = e 6 := rfl
  have hb3 : e (Fin.natAdd 4 (3 : Fin 4)) = e 7 := rfl
  rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
  omega

private lemma splitExpX_add (e₁ e₂ : Fin 8 →₀ ℕ) :
    splitExpX (e₁ + e₂) = splitExpX e₁ + splitExpX e₂ := by
  ext i; simp

private lemma splitExpY_add (e₁ e₂ : Fin 8 →₀ ℕ) :
    splitExpY (e₁ + e₂) = splitExpY e₁ + splitExpY e₂ := by
  ext j; simp

private lemma splitExpX_mapDomain_castAdd (eX : Fin 4 →₀ ℕ) :
    splitExpX (eX.mapDomain (Fin.castAdd 4)) = eX := by
  ext i
  exact Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective 4 4) eX i

private lemma splitExpY_mapDomain_castAdd (eX : Fin 4 →₀ ℕ) :
    splitExpY (eX.mapDomain (Fin.castAdd 4)) = 0 := by
  ext j
  rw [splitExpY_apply, Finsupp.coe_zero, Pi.zero_apply]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp at this; omega

private lemma splitExpX_mapDomain_natAdd (eY : Fin 4 →₀ ℕ) :
    splitExpX (eY.mapDomain (Fin.natAdd 4)) = 0 := by
  ext i
  rw [splitExpX_apply, Finsupp.coe_zero, Pi.zero_apply]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨j, hj⟩
  have := congrArg Fin.val hj
  simp at this; omega

private lemma splitExpY_mapDomain_natAdd (eY : Fin 4 →₀ ℕ) :
    splitExpY (eY.mapDomain (Fin.natAdd 4)) = eY := by
  ext j
  exact Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective 4 4) eY j

private lemma exp8_eq_add_splitExp (e : Fin 8 →₀ ℕ) :
    e = (splitExpX e).mapDomain (Fin.castAdd 4) + (splitExpY e).mapDomain (Fin.natAdd 4) := by
  ext k
  rw [Finsupp.add_apply]
  have hcx (i : Fin 4) :
      ((splitExpX e).mapDomain (Fin.castAdd 4) + (splitExpY e).mapDomain (Fin.natAdd 4))
        (Fin.castAdd 4 i) = e (Fin.castAdd 4 i) := by
    rw [Finsupp.add_apply]
    have h1 : (Finsupp.mapDomain (Fin.castAdd 4) (splitExpX e)) (Fin.castAdd 4 i) =
        e (Fin.castAdd 4 i) := by
      simpa [splitExpX_apply] using
        congrFun (DFunLike.coe_injective.eq_iff.mpr (splitExpX_mapDomain_castAdd (splitExpX e))) i
    have h2 : (Finsupp.mapDomain (Fin.natAdd 4) (splitExpY e)) (Fin.castAdd 4 i) = 0 := by
      simpa [splitExpX_apply] using
        congrFun (DFunLike.coe_injective.eq_iff.mpr (splitExpX_mapDomain_natAdd (splitExpY e))) i
    rw [h1, h2, add_zero]
  have hcy (j : Fin 4) :
      ((splitExpX e).mapDomain (Fin.castAdd 4) + (splitExpY e).mapDomain (Fin.natAdd 4))
        (Fin.natAdd 4 j) = e (Fin.natAdd 4 j) := by
    rw [Finsupp.add_apply]
    have h1 : (Finsupp.mapDomain (Fin.castAdd 4) (splitExpX e)) (Fin.natAdd 4 j) = 0 := by
      simpa [splitExpY_apply] using
        congrFun (DFunLike.coe_injective.eq_iff.mpr (splitExpY_mapDomain_castAdd (splitExpX e))) j
    have h2 : (Finsupp.mapDomain (Fin.natAdd 4) (splitExpY e)) (Fin.natAdd 4 j) =
        e (Fin.natAdd 4 j) := by
      simpa [splitExpY_apply] using
        congrFun (DFunLike.coe_injective.eq_iff.mpr (splitExpY_mapDomain_natAdd (splitExpY e))) j
    rw [h1, h2, zero_add]
  fin_cases k
  · exact (hcx 0).symm
  · exact (hcx 1).symm
  · exact (hcx 2).symm
  · exact (hcx 3).symm
  · exact (hcy 0).symm
  · exact (hcy 1).symm
  · exact (hcy 2).symm
  · exact (hcy 3).symm

/-- Monomial value of the glued dual linear functional `ellXY` on `X^e` for `e : Fin 8 →₀ ℕ`. -/
noncomputable def ellXYCoeff (e : Fin 8 →₀ ℕ) : ℝ :=
  let eX : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ e (Fin.castAdd 4 i)
  let eY : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (Fin.natAdd 4 j)
  if eX.degree = 4 ∧ eY.degree = 0 then ellX (monomial eX 1)
  else if eX.degree = 0 ∧ eY.degree = 4 then 20 * ellY (monomial eY 1)
  else if eX.degree = 2 ∧ eY.degree = 2 then
    (1 / 6 : ℝ) * ellX (monomial eX 1 * X 2 ^ 2) * ellY (monomial eY 1 * X 2 ^ 2)
  else 0

private lemma ellXYCoeff_eq_split (e : Fin 8 →₀ ℕ) :
    ellXYCoeff e =
      let eX := splitExpX e
      let eY := splitExpY e
      if eX.degree = 4 ∧ eY.degree = 0 then ellX (monomial eX 1)
      else if eX.degree = 0 ∧ eY.degree = 4 then 20 * ellY (monomial eY 1)
      else if eX.degree = 2 ∧ eY.degree = 2 then
        (1 / 6 : ℝ) * ellX (monomial eX 1 * X 2 ^ 2) * ellY (monomial eY 1 * X 2 ^ 2)
      else 0 := rfl

/-- Exact dual linear functional $\ell_{\mathbf{xy}} : \mathbb{R}[\mathbf{x}, \mathbf{y}] \to
\mathbb{R}$ gluing `ellX` and `20 • ellY` across `x₂² y₂²` via the $4 \times 4$ blocks
`matAX` and `matAY`. -/
noncomputable def ellXY : MvPolynomial (Fin 8) ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials (Fin 8) ℝ).constr ℝ ellXYCoeff

@[simp]
lemma ellXY_monomial (e : Fin 8 →₀ ℕ) (r : ℝ) :
    ellXY (monomial e r) = r * ellXYCoeff e := by
  have h1 : monomial e r = r • MvPolynomial.basisMonomials (Fin 8) ℝ e := by
    simp [MvPolynomial.coe_basisMonomials, smul_monomial]
  rw [h1, map_smul, ellXY, Module.Basis.constr_basis, smul_eq_mul]

private lemma ellXCoeff_eq_def (e : Fin 4 →₀ ℕ) :
    ellXCoeff e =
      let t := ellXCoeffTuple (e 0) (e 1) (e 2) (e 3)
      (t.1 : ℝ) + t.2.1 * alpha + t.2.2.1 * alpha ^ 2 +
        t.2.2.2.1 * beta + t.2.2.2.2.1 * alpha * beta + t.2.2.2.2.2 * alpha ^ 2 * beta := rfl

private lemma ellXCoeffTuple_fin5_zero (a b c d : Fin 5)
    (h : a.1 + b.1 + c.1 + d.1 ≠ 4) : ellXCoeffTuple a.1 b.1 c.1 d.1 = (0, 0, 0, 0, 0, 0) := by
  fin_cases a <;> revert b c d h <;> decide

private lemma ellXCoeffTuple_eq_zero_of_sum_ne_four (a b c d : ℕ) (h : a + b + c + d ≠ 4) :
    ellXCoeffTuple a b c d = (0, 0, 0, 0, 0, 0) := by
  rcases lt_or_ge a 5 with ha | ha
  · rcases lt_or_ge b 5 with hb | hb
    · rcases lt_or_ge c 5 with hc | hc
      · rcases lt_or_ge d 5 with hd | hd
        · exact ellXCoeffTuple_fin5_zero ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ h
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
          interval_cases a <;> interval_cases b <;> interval_cases c <;> rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
        interval_cases a <;> interval_cases b <;> rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
      interval_cases a <;> rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
    rfl

private lemma ellX_monomial_of_degree_ne_four {e : Fin 4 →₀ ℕ} (he : e.degree ≠ 4) :
    ellX (monomial e 1) = 0 := by
  have hdeg : e.degree = e 0 + e 1 + e 2 + e 3 := by
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi,
      Fin.sum_univ_four]
  rw [ellX_monomial, one_mul, ellXCoeff_eq_def,
    ellXCoeffTuple_eq_zero_of_sum_ne_four (e 0) (e 1) (e 2) (e 3) (by omega)]
  norm_num

private lemma ellYCoeff_eq_ite (e : Fin 4 →₀ ℕ) :
    ellYCoeff e =
      if e.degree = 4 then
        if Even (e 0) ∧ Even (e 1) ∧ Even (e 2) ∧ Even (e 3) then 6
        else if Odd (e 3) then 1 else -1
      else 0 := rfl

private lemma ellY_monomial_of_degree_ne_four {e : Fin 4 →₀ ℕ} (he : e.degree ≠ 4) :
    ellY (monomial e 1) = 0 := by
  rw [ellY_monomial, one_mul, ellYCoeff_eq_ite, ite_eq_right he]

/-- Restriction of `ellXY` to `x`-polynomials equals `ellX`. -/
@[simp]
theorem ellXY_embedX (p : MvPolynomial (Fin 4) ℝ) : ellXY (embedX ℝ p) = ellX p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [embedX_def, rename_monomial, ellXY_monomial, ellX_monomial]
    have h1 : ellXCoeff e = ellX (monomial e 1) := by rw [ellX_monomial, one_mul]
    rw [h1, ellXYCoeff_eq_split]
    dsimp only
    rw [splitExpX_mapDomain_castAdd, splitExpY_mapDomain_castAdd, map_zero]
    by_cases hdeg : e.degree = 4
    · simp [hdeg]
    · simp [hdeg, ellX_monomial_of_degree_ne_four hdeg]
  | add p q hp hq =>
    simp only [map_add, hp, hq]

/-- Restriction of `ellXY` to `y`-polynomials equals `20 * ellY`. -/
@[simp]
theorem ellXY_embedY (p : MvPolynomial (Fin 4) ℝ) : ellXY (embedY ℝ p) = 20 * ellY p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [embedY_def, rename_monomial, ellXY_monomial, ellY_monomial]
    have h1 : ellYCoeff e = ellY (monomial e 1) := by rw [ellY_monomial, one_mul]
    rw [h1, ellXYCoeff_eq_split]
    dsimp only
    rw [splitExpX_mapDomain_natAdd, splitExpY_mapDomain_natAdd, map_zero]
    by_cases hdeg : e.degree = 4
    · simp [hdeg]; ring
    · simp [hdeg, ellY_monomial_of_degree_ne_four hdeg]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add]

private lemma ellXY_embedX_mul_embedY_monomial (eX eY : Fin 4 →₀ ℕ) :
    ellXY (embedX ℝ (monomial eX 1) * embedY ℝ (monomial eY 1)) =
      ellXYCoeff (eX.mapDomain (Fin.castAdd 4) + eY.mapDomain (Fin.natAdd 4)) := by
  rw [embedX_def, embedY_def, rename_monomial, rename_monomial, monomial_mul_monomial, mul_one,
    ellXY_monomial, one_mul]

private lemma monomial_eq_smul_one {σ R : Type*} [CommSemiring R] (e : σ →₀ ℕ) (r : R) :
    monomial e r = r • monomial e 1 := by
  simp [smul_monomial]

/-- Mixed `(2, 2)` product formula for `ellXY`: for homogeneous degree-`2` polynomials
`p, q ∈ ℝ[Fin 4]`,
`ellXY (embedX ℝ p * embedY ℝ q) = (1/6) * ellX (p * X 2 ^ 2) * ellY (q * X 2 ^ 2)`. -/
theorem ellXY_embedX_mul_embedY_of_hom2 {p q : MvPolynomial (Fin 4) ℝ}
    (hp : p.IsHomogeneous 2) (hq : q.IsHomogeneous 2) :
    ellXY (embedX ℝ p * embedY ℝ q) =
      (1 / 6 : ℝ) * ellX (p * X 2 ^ 2) * ellY (q * X 2 ^ 2) := by
  have hlhs : ellXY (embedX ℝ p * embedY ℝ q) =
      ∑ eX ∈ p.support, ∑ eY ∈ q.support,
        p.coeff eX * (q.coeff eY *
          ellXY (embedX ℝ (monomial eX 1) * embedY ℝ (monomial eY 1))) := by
    conv_lhs => rw [p.as_sum, q.as_sum, map_sum, map_sum, Finset.sum_mul]
    rw [map_sum]
    refine Finset.sum_congr rfl fun eX _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun eY _ ↦ ?_
    rw [monomial_eq_smul_one eX, monomial_eq_smul_one eY, map_smul, map_smul,
      smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hrhs : (1 / 6 : ℝ) * ellX (p * X 2 ^ 2) * ellY (q * X 2 ^ 2) =
      ∑ eX ∈ p.support, ∑ eY ∈ q.support,
        p.coeff eX * (q.coeff eY *
          ((1 / 6 : ℝ) * ellX (monomial eX 1 * X 2 ^ 2) * ellY (monomial eY 1 * X 2 ^ 2))) := by
    conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul, map_sum, Finset.sum_mul, map_sum]
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun eX _ ↦ ?_
    conv_lhs => rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun eY _ ↦ ?_
    rw [monomial_eq_smul_one eX, monomial_eq_smul_one eY, smul_mul_assoc, smul_mul_assoc,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun eX heX ↦ Finset.sum_congr rfl fun eY heY ↦ ?_
  have hdX : eX.degree = 2 := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp heX)
  have hdY : eY.degree = 2 := by
    rw [Finsupp.degree_eq_weight_one]; exact hq (mem_support_iff.mp heY)
  have hsplitX : splitExpX (eX.mapDomain (Fin.castAdd 4) + eY.mapDomain (Fin.natAdd 4)) = eX := by
    rw [splitExpX_add, splitExpX_mapDomain_castAdd, splitExpX_mapDomain_natAdd, add_zero]
  have hsplitY : splitExpY (eX.mapDomain (Fin.castAdd 4) + eY.mapDomain (Fin.natAdd 4)) = eY := by
    rw [splitExpY_add, splitExpY_mapDomain_castAdd, splitExpY_mapDomain_natAdd, zero_add]
  rw [ellXY_embedX_mul_embedY_monomial, ellXYCoeff_eq_split]
  dsimp only
  rw [hsplitX, hsplitY, hdX, hdY]
  norm_num

private lemma ellXY_embedX_mul_embedY_eq_zero_of_deg {dX dY : ℕ}
    {p q : MvPolynomial (Fin 4) ℝ} (hp : p.IsHomogeneous dX) (hq : q.IsHomogeneous dY)
    (hne : (dX, dY) ≠ (4, 0) ∧ (dX, dY) ≠ (0, 4) ∧ (dX, dY) ≠ (2, 2)) :
    ellXY (embedX ℝ p * embedY ℝ q) = 0 := by
  conv_lhs => rw [p.as_sum, q.as_sum, map_sum, map_sum, Finset.sum_mul]
  rw [map_sum]
  refine Finset.sum_eq_zero fun eX heX ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun eY heY ↦ ?_
  rw [monomial_eq_smul_one eX, monomial_eq_smul_one eY, map_smul, map_smul,
    smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hdX : eX.degree = dX := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp heX)
  have hdY : eY.degree = dY := by
    rw [Finsupp.degree_eq_weight_one]; exact hq (mem_support_iff.mp heY)
  have hsplitX : splitExpX (eX.mapDomain (Fin.castAdd 4) + eY.mapDomain (Fin.natAdd 4)) = eX := by
    rw [splitExpX_add, splitExpX_mapDomain_castAdd, splitExpX_mapDomain_natAdd, add_zero]
  have hsplitY : splitExpY (eX.mapDomain (Fin.castAdd 4) + eY.mapDomain (Fin.natAdd 4)) = eY := by
    rw [splitExpY_add, splitExpY_mapDomain_castAdd, splitExpY_mapDomain_natAdd, zero_add]
  rw [ellXY_embedX_mul_embedY_monomial, ellXYCoeff_eq_split]
  dsimp only
  rw [hsplitX, hsplitY, hdX, hdY]
  have h1 : ¬ (dX = 4 ∧ dY = 0) := fun h ↦ hne.1 (Prod.ext h.1 h.2)
  have h2 : ¬ (dX = 0 ∧ dY = 4) := fun h ↦ hne.2.1 (Prod.ext h.1 h.2)
  have h3 : ¬ (dX = 2 ∧ dY = 2) := fun h ↦ hne.2.2 (Prod.ext h.1 h.2)
  simp [h1, h2, h3]

/-- `ellXY` vanishes on the square of `r = x₂² - y₂²`. -/
theorem ellXY_rPoly_sq_eq_zero : ellXY ((rPoly.map (algebraMap ℚ ℝ)) ^ 2) = 0 := by
  have hr : rPoly.map (algebraMap ℚ ℝ) =
      embedX ℝ (X 2 ^ 2) - embedY ℝ (X 2 ^ 2) := by
    rw [rPoly_def]; simp
  have hsq : (rPoly.map (algebraMap ℚ ℝ)) ^ 2 =
      embedX ℝ (X 2 ^ 4) - 2 • (embedX ℝ (X 2 ^ 2) * embedY ℝ (X 2 ^ 2)) +
        embedY ℝ (X 2 ^ 4) := by
    rw [hr]; simp only [map_pow]; ring
  rw [hsq, map_add, map_sub, map_nsmul, ellXY_embedX, ellXY_embedY,
    ellXY_embedX_mul_embedY_of_hom2 (isHomogeneous_X_pow 2 2) (isHomogeneous_X_pow 2 2)]
  have h22 : (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2 * X 2 ^ 2 = X 2 ^ 4 := by ring
  rw [h22, ellX_x2_pow4, ellY_y2_pow4]
  norm_num

/-- `ellXY` vanishes on `hPoly`. -/
theorem ellXY_hPoly_eq_zero : ellXY (hPoly.map (algebraMap ℚ ℝ)) = 0 := by
  rw [hPoly_eq_fPoly_add_gPoly_add_rPoly_sq]
  simp only [map_add, map_pow, map_embedX, map_embedY, ellXY_embedX, ellXY_embedY,
    ellX_fPoly_eq_zero, ellY_gPoly_eq_zero, ellXY_rPoly_sq_eq_zero]
  norm_num

/-! ### Decomposition of `H_{8,2}`, positivity of `ellXY (p²)`, and kernel -/

private noncomputable def pureXPart (p : MvPolynomial (Fin 8) ℝ) : MvPolynomial (Fin 4) ℝ :=
  ∑ eX : HomogeneousIndex (Fin 4) 2,
    C (p.coeff (eX.1.mapDomain (Fin.castAdd 4))) * monomial eX.1 1

private noncomputable def pureYPart (p : MvPolynomial (Fin 8) ℝ) : MvPolynomial (Fin 4) ℝ :=
  ∑ eY : HomogeneousIndex (Fin 4) 2,
    C (p.coeff (eY.1.mapDomain (Fin.natAdd 4))) * monomial eY.1 1

private noncomputable def mixedMat (p : MvPolynomial (Fin 8) ℝ) (i j : Fin 4) : ℝ :=
  p.coeff (Finsupp.single (Fin.castAdd 4 i) 1 + Finsupp.single (Fin.natAdd 4 j) 1)

private noncomputable def mixedPoly (M : Fin 4 → Fin 4 → ℝ) : MvPolynomial (Fin 8) ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, C (M i j) * X (Fin.castAdd 4 i) * X (Fin.natAdd 4 j)

private lemma pureXPart_isHomogeneous (p : MvPolynomial (Fin 8) ℝ) :
    (pureXPart p).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ _ fun eX _ ↦ ?_
  rw [C_mul_monomial, mul_one]
  exact isHomogeneous_monomial _ eX.2

private lemma pureYPart_isHomogeneous (p : MvPolynomial (Fin 8) ℝ) :
    (pureYPart p).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ _ fun eY _ ↦ ?_
  rw [C_mul_monomial, mul_one]
  exact isHomogeneous_monomial _ eY.2

private lemma mixedPoly_isHomogeneous (M : Fin 4 → Fin 4 → ℝ) :
    (mixedPoly M).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  rw [mul_assoc]
  exact ((isHomogeneous_X ℝ (Fin.castAdd 4 i)).mul (isHomogeneous_X ℝ (Fin.natAdd 4 j))).C_mul _

private lemma coeff_pureXPart (p : MvPolynomial (Fin 8) ℝ) {eX : Fin 4 →₀ ℕ} (heX : eX.degree = 2) :
    (pureXPart p).coeff eX = p.coeff (eX.mapDomain (Fin.castAdd 4)) := by
  classical
  simp only [pureXPart, coeff_sum, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_eq_single ⟨eX, heX⟩]
  · simp
  · intro b _ hb
    exact ite_eq_right fun h ↦ hb (Subtype.ext h)
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma coeff_pureYPart (p : MvPolynomial (Fin 8) ℝ) {eY : Fin 4 →₀ ℕ} (heY : eY.degree = 2) :
    (pureYPart p).coeff eY = p.coeff (eY.mapDomain (Fin.natAdd 4)) := by
  classical
  simp only [pureYPart, coeff_sum, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_eq_single ⟨eY, heY⟩]
  · simp
  · intro b _ hb
    exact ite_eq_right fun h ↦ hb (Subtype.ext h)
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma fin4_eq_zero_of_degree_eq_zero {e : Fin 4 →₀ ℕ} (he : e.degree = 0) : e = 0 := by
  have hsum : e 0 + e 1 + e 2 + e 3 = 0 := by
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi,
      Fin.sum_univ_four] at he
    exact he
  ext i
  fin_cases i
  · change e 0 = 0; omega
  · change e 1 = 0; omega
  · change e 2 = 0; omega
  · change e 3 = 0; omega

private lemma fin4_single_of_degree_one {e : Fin 4 →₀ ℕ} (he : e.degree = 1) :
    ∃ i : Fin 4, e = Finsupp.single i 1 := by
  have hsum : e 0 + e 1 + e 2 + e 3 = 1 := by
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi,
      Fin.sum_univ_four] at he
    exact he
  rcases (show (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0) ∨
      (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 0 ∧ e 3 = 0) ∨
      (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 1 ∧ e 3 = 0) ∨
      (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 1) by omega) with
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact ⟨0, by ext k; fin_cases k <;> simp [h0, h1, h2, h3]⟩
  · exact ⟨1, by ext k; fin_cases k <;> simp [h0, h1, h2, h3]⟩
  · exact ⟨2, by ext k; fin_cases k <;> simp [h0, h1, h2, h3]⟩
  · exact ⟨3, by ext k; fin_cases k <;> simp [h0, h1, h2, h3]⟩

private lemma coeff_embedX_monomial (p : MvPolynomial (Fin 4) ℝ) (e : Fin 8 →₀ ℕ) :
    (embedX ℝ p).coeff e =
      if splitExpY e = 0 then p.coeff (splitExpX e) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [embedX_def, rename_monomial, coeff_monomial, coeff_monomial]
    by_cases hy : splitExpY e = 0
    · simp only [hy, ↓reduceIte]
      have hiff : d.mapDomain (Fin.castAdd 4) = e ↔ d = splitExpX e :=
        ⟨fun h ↦ by rw [← h, splitExpX_mapDomain_castAdd],
         fun h ↦ by rw [exp8_eq_add_splitExp e, hy, Finsupp.mapDomain_zero, add_zero, h]⟩
      simp only [hiff]
    · simp only [hy, ↓reduceIte]
      have hne : d.mapDomain (Fin.castAdd 4) ≠ e :=
        fun h ↦ hy (by rw [← h, splitExpY_mapDomain_castAdd])
      rw [ite_eq_right hne]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> ring

private lemma coeff_embedY_monomial (p : MvPolynomial (Fin 4) ℝ) (e : Fin 8 →₀ ℕ) :
    (embedY ℝ p).coeff e =
      if splitExpX e = 0 then p.coeff (splitExpY e) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [embedY_def, rename_monomial, coeff_monomial, coeff_monomial]
    by_cases hx : splitExpX e = 0
    · simp only [hx, ↓reduceIte]
      have hiff : d.mapDomain (Fin.natAdd 4) = e ↔ d = splitExpY e :=
        ⟨fun h ↦ by rw [← h, splitExpY_mapDomain_natAdd],
         fun h ↦ by rw [exp8_eq_add_splitExp e, hx, Finsupp.mapDomain_zero, zero_add, h]⟩
      simp only [hiff]
    · simp only [hx, ↓reduceIte]
      have hne : d.mapDomain (Fin.natAdd 4) ≠ e :=
        fun h ↦ hx (by rw [← h, splitExpX_mapDomain_natAdd])
      rw [ite_eq_right hne]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> ring

private lemma mixedPoly_coeff (M : Fin 4 → Fin 4 → ℝ) (e : Fin 8 →₀ ℕ) :
    (mixedPoly M).coeff e =
      ∑ i : Fin 4, ∑ j : Fin 4,
        if Finsupp.single (Fin.castAdd 4 i) 1 + Finsupp.single (Fin.natAdd 4 j) 1 = e
        then M i j else 0 := by
  simp only [mixedPoly, coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hm : C (M i j) * X (Fin.castAdd 4 i) * X (Fin.natAdd 4 j) =
      monomial
        (Finsupp.single (Fin.castAdd 4 i) 1 + Finsupp.single (Fin.natAdd 4 j) 1) (M i j) := by
    rw [X, X, C_mul_monomial, mul_one, monomial_mul_monomial, mul_one]
  rw [hm, coeff_monomial]

private lemma splitExpX_single_mixed (i j : Fin 4) :
    splitExpX (Finsupp.single (Fin.castAdd 4 i) 1 + Finsupp.single (Fin.natAdd 4 j) 1) =
      Finsupp.single i 1 := by
  ext k
  rw [splitExpX_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  have hne : Fin.natAdd 4 j ≠ Fin.castAdd 4 k := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hiff : Fin.castAdd 4 i = Fin.castAdd 4 k ↔ i = k := (Fin.castAdd_injective 4 4).eq_iff
  simp only [ite_eq_right hne, add_zero, hiff]

private lemma splitExpY_single_mixed (i j : Fin 4) :
    splitExpY (Finsupp.single (Fin.castAdd 4 i) 1 + Finsupp.single (Fin.natAdd 4 j) 1) =
      Finsupp.single j 1 := by
  ext k
  rw [splitExpY_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  have hne : Fin.castAdd 4 i ≠ Fin.natAdd 4 k := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hiff : Fin.natAdd 4 j = Fin.natAdd 4 k ↔ j = k := (Fin.natAdd_injective 4 4).eq_iff
  simp only [ite_eq_right hne, zero_add, hiff]

private lemma hom2_decomp {p : MvPolynomial (Fin 8) ℝ} (hp : p.IsHomogeneous 2) :
    p = embedX ℝ (pureXPart p) + embedY ℝ (pureYPart p) + mixedPoly (mixedMat p) := by
  classical
  ext e
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  by_cases he : e.degree = 2
  · have hsum : (splitExpX e).degree + (splitExpY e).degree = 2 := by
      rw [← finsupp_degree_fin8 e, he]
    rcases (show ((splitExpX e).degree = 2 ∧ (splitExpY e).degree = 0) ∨
        ((splitExpX e).degree = 0 ∧ (splitExpY e).degree = 2) ∨
        ((splitExpX e).degree = 1 ∧ (splitExpY e).degree = 1) by omega) with
      ⟨hx2, hy0⟩ | ⟨hx0, hy2⟩ | ⟨hx1, hy1⟩
    · have hyz : splitExpY e = 0 := fin4_eq_zero_of_degree_eq_zero hy0
      have hneX : splitExpX e ≠ 0 := fun h ↦ by simp [h] at hx2
      have hmx : (mixedPoly (mixedMat p)).coeff e = 0 := by
        rw [mixedPoly_coeff]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun h ↦ ?_
        have h1 : splitExpY (Finsupp.single (Fin.castAdd 4 i) 1 +
            Finsupp.single (Fin.natAdd 4 j) 1) = Finsupp.single j 1 := splitExpY_single_mixed i j
        rw [h, hyz] at h1
        exact Finsupp.single_ne_zero.mpr one_ne_zero h1.symm
      rw [coeff_embedX_monomial, coeff_embedY_monomial, ite_eq_left hyz, ite_eq_right hneX,
        coeff_pureXPart p hx2, hmx, add_zero, add_zero]
      conv_lhs => rw [exp8_eq_add_splitExp e, hyz, Finsupp.mapDomain_zero, add_zero]
    · have hxz : splitExpX e = 0 := fin4_eq_zero_of_degree_eq_zero hx0
      have hneY : splitExpY e ≠ 0 := fun h ↦ by simp [h] at hy2
      have hmx : (mixedPoly (mixedMat p)).coeff e = 0 := by
        rw [mixedPoly_coeff]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          ite_eq_right fun h ↦ ?_
        have h1 : splitExpX (Finsupp.single (Fin.castAdd 4 i) 1 +
            Finsupp.single (Fin.natAdd 4 j) 1) = Finsupp.single i 1 := splitExpX_single_mixed i j
        rw [h, hxz] at h1
        exact Finsupp.single_ne_zero.mpr one_ne_zero h1.symm
      rw [coeff_embedX_monomial, coeff_embedY_monomial, ite_eq_right hneY, ite_eq_left hxz,
        coeff_pureYPart p hy2, hmx, zero_add, add_zero]
      conv_lhs => rw [exp8_eq_add_splitExp e, hxz, Finsupp.mapDomain_zero, zero_add]
    · have hneX : splitExpX e ≠ 0 := fun h ↦ by simp [h] at hx1
      have hneY : splitExpY e ≠ 0 := fun h ↦ by simp [h] at hy1
      obtain ⟨i₀, hi₀⟩ := fin4_single_of_degree_one hx1
      obtain ⟨j₀, hj₀⟩ := fin4_single_of_degree_one hy1
      have he_eq :
          e = Finsupp.single (Fin.castAdd 4 i₀) 1 + Finsupp.single (Fin.natAdd 4 j₀) 1 := by
        rw [exp8_eq_add_splitExp e, hi₀, hj₀, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      have hmx : (mixedPoly (mixedMat p)).coeff e = p.coeff e := by
        rw [mixedPoly_coeff, Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · rw [ite_eq_left he_eq.symm, mixedMat, ← he_eq]
          · intro j _ hj
            refine ite_eq_right fun h ↦ hj ?_
            have h0 := congrArg splitExpY h
            rw [splitExpY_single_mixed i₀ j, hj₀] at h0
            exact Finsupp.single_left_injective one_ne_zero h0
          · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi ?_
          have h0 := congrArg splitExpX h
          rw [splitExpX_single_mixed i j, hi₀] at h0
          exact Finsupp.single_left_injective one_ne_zero h0
        · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
      rw [coeff_embedX_monomial, coeff_embedY_monomial, ite_eq_right hneY, ite_eq_right hneX,
        hmx, zero_add, zero_add]
  · rw [hp.coeff_eq_zero he,
      (embedX_isHomogeneous (pureXPart_isHomogeneous p)).coeff_eq_zero he,
      (embedY_isHomogeneous (pureYPart_isHomogeneous p)).coeff_eq_zero he,
      (mixedPoly_isHomogeneous (mixedMat p)).coeff_eq_zero he]
    ring

private lemma matAY_quadratic_split (u w : Fin 4 → ℝ) :
    ∑ j : Fin 4, ∑ l : Fin 4, u j * w l * matAY j l =
      3 * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3) +
        (u 0 - u 1) * (w 0 - w 1) + (u 0 - u 2) * (w 0 - w 2) +
        (u 0 + u 3) * (w 0 + w 3) + (u 1 - u 2) * (w 1 - w 2) +
        (u 1 + u 3) * (w 1 + w 3) + (u 2 + u 3) * (w 2 + w 3) := by
  simp only [Fin.sum_univ_four, matAY_eq_explicit]
  norm_num; ring

private lemma ellXY_mixedPoly_sq_eq (M : Fin 4 → Fin 4 → ℝ) :
    ellXY (mixedPoly M ^ 2) =
      (1 / 6 : ℝ) *
        (3 * ∑ j : Fin 4, (fun i ↦ M i j) ⬝ᵥ (matAX *ᵥ (fun i ↦ M i j)) +
          (fun i ↦ M i 0 - M i 1) ⬝ᵥ (matAX *ᵥ (fun i ↦ M i 0 - M i 1)) +
          (fun i ↦ M i 0 - M i 2) ⬝ᵥ (matAX *ᵥ (fun i ↦ M i 0 - M i 2)) +
          (fun i ↦ M i 0 + M i 3) ⬝ᵥ (matAX *ᵥ (fun i ↦ M i 0 + M i 3)) +
          (fun i ↦ M i 1 - M i 2) ⬝ᵥ (matAX *ᵥ (fun i ↦ M i 1 - M i 2)) +
          (fun i ↦ M i 1 + M i 3) ⬝ᵥ (matAX *ᵥ (fun i ↦ M i 1 + M i 3)) +
          (fun i ↦ M i 2 + M i 3) ⬝ᵥ (matAX *ᵥ (fun i ↦ M i 2 + M i 3))) := by
  have hsq : mixedPoly M ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (M i j * M k l) • (embedX ℝ (X i * X k) * embedY ℝ (X j * X l)) := by
    rw [mixedPoly, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [smul_eq_C_mul, map_mul, embedX_X, embedY_X]
    ring
  rw [hsq, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  have hterm (i j k l : Fin 4) :
      ellXY (embedX ℝ (X i * X k) * embedY ℝ (X j * X l)) =
        (1 / 6 : ℝ) * matAX i k * matAY j l := by
    rw [ellXY_embedX_mul_embedY_of_hom2
      ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ k))
      ((isHomogeneous_X ℝ j).mul (isHomogeneous_X ℝ l)),
      matAX_apply, matAY_apply]
  simp_rw [hterm]
  have hsum :
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        M i j * M k l * ((1 / 6 : ℝ) * matAX i k * matAY j l) =
      (1 / 6 : ℝ) * ∑ i : Fin 4, ∑ k : Fin 4,
        matAX i k * (∑ j : Fin 4, ∑ l : Fin 4, M i j * M k l * matAY j l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    calc
      ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          M i j * M k l * ((1 / 6 : ℝ) * matAX i k * matAY j l)
        = ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
            M i j * M k l * ((1 / 6 : ℝ) * matAX i k * matAY j l) := Finset.sum_comm
      _ = ∑ k : Fin 4, (1 / 6 : ℝ) *
            (matAX i k * ∑ j : Fin 4, ∑ l : Fin 4, M i j * M k l * matAY j l) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  congr 1
  simp_rw [matAY_quadratic_split]
  simp only [dotProduct, mulVec, Fin.sum_univ_four]
  ring

private lemma ellXY_mixedPoly_sq_nonneg (M : Fin 4 → Fin 4 → ℝ) :
    0 ≤ ellXY (mixedPoly M ^ 2) := by
  rw [ellXY_mixedPoly_sq_eq]
  have hax (v : Fin 4 → ℝ) : 0 ≤ v ⬝ᵥ (matAX *ᵥ v) := by
    simpa [star_trivial] using matAX_posDef.posSemidef.dotProduct_mulVec_nonneg v
  have hsum : 0 ≤ ∑ j : Fin 4, (fun i ↦ M i j) ⬝ᵥ (matAX *ᵥ (fun i ↦ M i j)) :=
    Finset.sum_nonneg fun j _ ↦ hax _
  linarith [hax (fun i ↦ M i 0 - M i 1), hax (fun i ↦ M i 0 - M i 2),
    hax (fun i ↦ M i 0 + M i 3), hax (fun i ↦ M i 1 - M i 2),
    hax (fun i ↦ M i 1 + M i 3), hax (fun i ↦ M i 2 + M i 3)]

private lemma ellXY_mixedPoly_sq_eq_zero_imp (M : Fin 4 → Fin 4 → ℝ)
    (h0 : ellXY (mixedPoly M ^ 2) = 0) : M = 0 := by
  rw [ellXY_mixedPoly_sq_eq] at h0
  have hax (v : Fin 4 → ℝ) : 0 ≤ v ⬝ᵥ (matAX *ᵥ v) := by
    simpa [star_trivial] using matAX_posDef.posSemidef.dotProduct_mulVec_nonneg v
  have hsum0 : ∑ j : Fin 4, (fun i ↦ M i j) ⬝ᵥ (matAX *ᵥ (fun i ↦ M i j)) = 0 := by
    have hge : 0 ≤ ∑ j : Fin 4, (fun i ↦ M i j) ⬝ᵥ (matAX *ᵥ (fun i ↦ M i j)) :=
      Finset.sum_nonneg fun j _ ↦ hax _
    linarith [hax (fun i ↦ M i 0 - M i 1), hax (fun i ↦ M i 0 - M i 2),
      hax (fun i ↦ M i 0 + M i 3), hax (fun i ↦ M i 1 - M i 2),
      hax (fun i ↦ M i 1 + M i 3), hax (fun i ↦ M i 2 + M i 3)]
  ext i j
  have hj : (fun k ↦ M k j) ⬝ᵥ (matAX *ᵥ (fun k ↦ M k j)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hax _).mp hsum0 j (Finset.mem_univ j)
  have hcol : (fun k ↦ M k j) = 0 := by
    by_contra hne
    have hpos : 0 < (fun k ↦ M k j) ⬝ᵥ (matAX *ᵥ (fun k ↦ M k j)) := by
      simpa [star_trivial] using matAX_posDef.dotProduct_mulVec_pos hne
    linarith
  exact congrFun hcol i

private lemma ellXY_sq_decomp_formula {p : MvPolynomial (Fin 8) ℝ} (hp : p.IsHomogeneous 2) :
    let pX := pureXPart p
    let pY := pureYPart p
    let cX := ellX (pX * X 2 ^ 2) / 120
    let cY := ellY (pY * X 2 ^ 2) / 6
    ellXY (p ^ 2) =
      ellX ((pX - C cX * X 2 ^ 2) ^ 2) +
      20 * ellY ((pY - C cY * X 2 ^ 2) ^ 2) +
      120 * (cX + cY) ^ 2 +
      ellXY (mixedPoly (mixedMat p) ^ 2) := by
  intro pX pY cX cY
  have hpX : pX.IsHomogeneous 2 := pureXPart_isHomogeneous p
  have hpY : pY.IsHomogeneous 2 := pureYPart_isHomogeneous p
  have hdec : p = embedX ℝ pX + embedY ℝ pY + mixedPoly (mixedMat p) := hom2_decomp hp
  have hsq : p ^ 2 =
      embedX ℝ (pX ^ 2) + 2 • (embedX ℝ pX * embedY ℝ pY) + embedY ℝ (pY ^ 2) +
        2 • ((embedX ℝ pX + embedY ℝ pY) * mixedPoly (mixedMat p)) +
        mixedPoly (mixedMat p) ^ 2 := by
    conv_lhs => rw [hdec]
    simp only [map_pow]
    ring
  have hcross : ellXY ((embedX ℝ pX + embedY ℝ pY) * mixedPoly (mixedMat p)) = 0 := by
    have hexp : (embedX ℝ pX + embedY ℝ pY) * mixedPoly (mixedMat p) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          mixedMat p i j • (embedX ℝ (pX * X i) * embedY ℝ (X j) +
            embedX ℝ (X i) * embedY ℝ (pY * X j)) := by
      simp only [mixedPoly, Finset.mul_sum, smul_eq_C_mul, map_mul, embedX_X, embedY_X]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexp, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, map_add, smul_eq_mul,
      ellXY_embedX_mul_embedY_eq_zero_of_deg (hpX.mul (isHomogeneous_X ℝ i))
        (isHomogeneous_X ℝ j) (by decide),
      ellXY_embedX_mul_embedY_eq_zero_of_deg (isHomogeneous_X ℝ i)
        (hpY.mul (isHomogeneous_X ℝ j)) (by decide),
      add_zero, mul_zero]
  have hcompX : ellX ((pX - C cX * X 2 ^ 2) ^ 2) =
      ellX (pX ^ 2) - 2 * cX * ellX (pX * X 2 ^ 2) + 120 * cX ^ 2 := by
    have hpoly : (pX - C cX * X 2 ^ 2) ^ 2 =
        pX ^ 2 - (2 * cX) • (pX * X 2 ^ 2) + (cX ^ 2) • (X 2 ^ 4) := by
      simp only [smul_eq_C_mul, map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ellX_x2_pow4]
    ring
  have hcompY : ellY ((pY - C cY * X 2 ^ 2) ^ 2) =
      ellY (pY ^ 2) - 2 * cY * ellY (pY * X 2 ^ 2) + 6 * cY ^ 2 := by
    have hpoly : (pY - C cY * X 2 ^ 2) ^ 2 =
        pY ^ 2 - (2 * cY) • (pY * X 2 ^ 2) + (cY ^ 2) • (X 2 ^ 4) := by
      simp only [smul_eq_C_mul, map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ellY_y2_pow4]
    ring
  rw [hsq, map_add, map_add, map_add, map_add, map_nsmul, map_nsmul,
    ellXY_embedX, ellXY_embedY, ellXY_embedX_mul_embedY_of_hom2 hpX hpY, hcross,
    smul_zero, add_zero, hcompX, hcompY]
  have hxrel : ellX (pX * X 2 ^ 2) = 120 * cX := by dsimp [cX]; ring
  have hyrel : ellY (pY * X 2 ^ 2) = 6 * cY := by dsimp [cY]; ring
  rw [hxrel, hyrel]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Nonnegativity of the glued quadratic form: `0 ≤ ellXY (p²)` for every homogeneous degree-`2`
polynomial `p ∈ ℝ[x, y]`. -/
theorem ellXY_sq_nonneg {p : MvPolynomial (Fin 8) ℝ} (hp : p.IsHomogeneous 2) :
    0 ≤ ellXY (p ^ 2) := by
  rw [ellXY_sq_decomp_formula hp]
  have hx : 0 ≤ ellX ((pureXPart p - C (ellX (pureXPart p * X 2 ^ 2) / 120) * X 2 ^ 2) ^ 2) :=
    ellX_sq_nonneg _ ((pureXPart_isHomogeneous p).sub ((isHomogeneous_X_pow 2 2).C_mul _))
  have hy : 0 ≤ ellY ((pureYPart p - C (ellY (pureYPart p * X 2 ^ 2) / 6) * X 2 ^ 2) ^ 2) :=
    ellY_sq_nonneg ((pureYPart_isHomogeneous p).sub ((isHomogeneous_X_pow 2 2).C_mul _))
  have hm := ellXY_mixedPoly_sq_nonneg (mixedMat p)
  have hs : 0 ≤ 120 * (ellX (pureXPart p * X 2 ^ 2) / 120 +
      ellY (pureYPart p * X 2 ^ 2) / 6) ^ 2 := by positivity
  linarith

private lemma monomialBasisX_seven :
    monomialBasisX 7 = (X 2 ^ 2 : MvPolynomial (Fin 4) ℝ) := rfl

private lemma ellX_mul_x2_sq_eq_zero_of_mem_span {p : MvPolynomial (Fin 4) ℝ}
    (hp : p.IsHomogeneous 2) (hmem : coordVecX p ∈ Submodule.span ℝ (Set.range uVec)) :
    ellX (p * X 2 ^ 2) = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hp_eq : p = ∑ k : Fin 6, c k • polyOfCoordX (uVec k) := by
    rw [← polyOfCoordX_coordVecX hp, ← hc, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
  rw [hp_eq, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, ← monomialBasisX_seven, ellX_uPoly_mul_eq_zero,
    mul_zero]

/-- Exact kernel characterization on `H_{8,2}`: `ellXY (p²) = 0` if and only if
`p = embedX ℝ pX + embedY ℝ pY + c • rPoly.map _` with `pX ∈ ker(ellX)` and `pY ∈ ker(ellY)`. -/
theorem ellXY_sq_eq_zero_iff {p : MvPolynomial (Fin 8) ℝ} (hp : p.IsHomogeneous 2) :
    ellXY (p ^ 2) = 0 ↔
      ∃ (pX pY : MvPolynomial (Fin 4) ℝ) (c : ℝ),
        pX.IsHomogeneous 2 ∧ pY.IsHomogeneous 2 ∧
        coordVecX pX ∈ Submodule.span ℝ (Set.range uVec) ∧
        pY ∈ Submodule.span ℝ
          ({q1Poly.map (algebraMap ℚ ℝ), q2Poly.map (algebraMap ℚ ℝ),
            q3Poly.map (algebraMap ℚ ℝ), q4Poly.map (algebraMap ℚ ℝ)} :
              Set (MvPolynomial (Fin 4) ℝ)) ∧
        p = embedX ℝ pX + embedY ℝ pY + c • rPoly.map (algebraMap ℚ ℝ) := by
  constructor
  · intro h0
    rw [ellXY_sq_decomp_formula hp] at h0
    set cX := ellX (pureXPart p * X 2 ^ 2) / 120
    set cY := ellY (pureYPart p * X 2 ^ 2) / 6
    set pX₀ := pureXPart p - C cX * X 2 ^ 2
    set pY₀ := pureYPart p - C cY * X 2 ^ 2
    have hpX₀ : pX₀.IsHomogeneous 2 :=
      (pureXPart_isHomogeneous p).sub ((isHomogeneous_X_pow 2 2).C_mul _)
    have hpY₀ : pY₀.IsHomogeneous 2 :=
      (pureYPart_isHomogeneous p).sub ((isHomogeneous_X_pow 2 2).C_mul _)
    have hx_nn := ellX_sq_nonneg pX₀ hpX₀
    have hy_nn := ellY_sq_nonneg hpY₀
    have hs_nn : 0 ≤ 120 * (cX + cY) ^ 2 := by positivity
    have hm_nn := ellXY_mixedPoly_sq_nonneg (mixedMat p)
    have hx0 : ellX (pX₀ ^ 2) = 0 := by linarith
    have hy0 : ellY (pY₀ ^ 2) = 0 := by linarith
    have hs0 : (cX + cY) ^ 2 = 0 := by
      have : 120 * (cX + cY) ^ 2 = 0 := by linarith
      linarith
    have hm0 : ellXY (mixedPoly (mixedMat p) ^ 2) = 0 := by linarith
    have hM : mixedMat p = 0 := ellXY_mixedPoly_sq_eq_zero_imp (mixedMat p) hm0
    have hcY : cY = -cX := by linarith [sq_eq_zero_iff.mp hs0]
    refine ⟨pX₀, pY₀, cX, hpX₀, hpY₀, (ellX_sq_eq_zero_iff pX₀ hpX₀).mp hx0,
      (ellY_sq_eq_zero_iff hpY₀).mp hy0, ?_⟩
    conv_lhs => rw [hom2_decomp hp]
    have hm_zero : mixedPoly (mixedMat p) = 0 := by simp [mixedPoly, hM]
    have hr_eq : rPoly.map (algebraMap ℚ ℝ) = embedX ℝ (X 2 ^ 2) - embedY ℝ (X 2 ^ 2) := by
      rw [rPoly_def]; simp
    rw [hm_zero, add_zero, hr_eq]
    simp only [pX₀, pY₀, hcY, map_sub, map_mul, map_pow, embedX_X, embedY_X, smul_sub,
      smul_eq_C_mul]
    have hcx_comm : embedX ℝ (C cX) = C cX := AlgHom.commutes (embedX ℝ) cX
    have hcy_comm : embedY ℝ (C (-cX)) = C (-cX) := AlgHom.commutes (embedY ℝ) (-cX)
    rw [hcx_comm, hcy_comm, map_neg]
    ring
  · rintro ⟨pX, pY, c, hpX, hpY, hx_mem, hy_mem, rfl⟩
    have hr_eq : rPoly.map (algebraMap ℚ ℝ) = embedX ℝ (X 2 ^ 2) - embedY ℝ (X 2 ^ 2) := by
      rw [rPoly_def]; simp
    let qX := pX + C c * X 2 ^ 2
    let qY := pY - C c * X 2 ^ 2
    have hqX : qX.IsHomogeneous 2 := hpX.add ((isHomogeneous_X_pow 2 2).C_mul c)
    have hqY : qY.IsHomogeneous 2 := hpY.sub ((isHomogeneous_X_pow 2 2).C_mul c)
    have hrew : embedX ℝ pX + embedY ℝ pY + c • rPoly.map (algebraMap ℚ ℝ) =
        embedX ℝ qX + embedY ℝ qY := by
      rw [hr_eq]
      simp only [qX, qY, map_add, map_sub, map_mul, map_pow, embedX_X, embedY_X, smul_sub,
        smul_eq_C_mul]
      have hx_c : embedX ℝ (C c) = C c := AlgHom.commutes (embedX ℝ) c
      have hy_c : embedY ℝ (C c) = C c := AlgHom.commutes (embedY ℝ) c
      rw [hx_c, hy_c]
      ring
    have h22 : (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2 * X 2 ^ 2 = X 2 ^ 4 := by ring
    have hcX : ellX (qX * X 2 ^ 2) / 120 = c := by
      have hmul : qX * X 2 ^ 2 = pX * X 2 ^ 2 + c • (X 2 ^ 4) := by
        simp only [qX, add_mul, smul_eq_C_mul, mul_assoc, h22]
      rw [hmul, map_add, map_smul, smul_eq_mul, ellX_x2_pow4,
        ellX_mul_x2_sq_eq_zero_of_mem_span hpX hx_mem]
      norm_num
    have hcY : ellY (qY * X 2 ^ 2) / 6 = -c := by
      have hmul : qY * X 2 ^ 2 = pY * X 2 ^ 2 - c • (X 2 ^ 4) := by
        simp only [qY, sub_mul, smul_eq_C_mul, mul_assoc, h22]
      have hy_sq0 : ellY (pY ^ 2) = 0 := (ellY_sq_eq_zero_iff hpY).mpr hy_mem
      have hy_mul0 : ellY (pY * X 2 ^ 2) = 0 :=
        ellY_mul_eq_zero_of_sq_eq_zero hpY (isHomogeneous_X_pow 2 2) hy_sq0
      rw [hmul, map_sub, map_smul, smul_eq_mul, ellY_y2_pow4, hy_mul0]
      ring
    have hexp : (embedX ℝ qX + embedY ℝ qY) ^ 2 =
        embedX ℝ (qX ^ 2) + 2 • (embedX ℝ qX * embedY ℝ qY) + embedY ℝ (qY ^ 2) := by
      simp only [map_pow]; ring
    rw [hrew, hexp, map_add, map_add, map_nsmul, ellXY_embedX, ellXY_embedY,
      ellXY_embedX_mul_embedY_of_hom2 hqX hqY]
    have hqX_eq : ellX (qX ^ 2) = 120 * c ^ 2 := by
      have hpx0 : ellX (pX ^ 2) = 0 := (ellX_sq_eq_zero_iff pX hpX).mpr hx_mem
      have hsq : qX ^ 2 = pX ^ 2 + (2 * c) • (pX * X 2 ^ 2) + (c ^ 2) • (X 2 ^ 4) := by
        simp only [qX, smul_eq_C_mul, map_mul, map_pow, map_ofNat]
        linear_combination (C c ^ 2) * h22
      rw [hsq, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpx0,
        ellX_mul_x2_sq_eq_zero_of_mem_span hpX hx_mem, ellX_x2_pow4]
      ring
    have hqY_eq : ellY (qY ^ 2) = 6 * c ^ 2 := by
      have hpy0 : ellY (pY ^ 2) = 0 := (ellY_sq_eq_zero_iff hpY).mpr hy_mem
      have hpym0 : ellY (pY * X 2 ^ 2) = 0 :=
        ellY_mul_eq_zero_of_sq_eq_zero hpY (isHomogeneous_X_pow 2 2) hpy0
      have hsq : qY ^ 2 = pY ^ 2 - (2 * c) • (pY * X 2 ^ 2) + (c ^ 2) • (X 2 ^ 4) := by
        simp only [qY, smul_eq_C_mul, map_mul, map_pow, map_ofNat]
        linear_combination (C c ^ 2) * h22
      rw [hsq, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpy0, hpym0,
        ellY_y2_pow4]
      ring
    have hqx_m : ellX (qX * X 2 ^ 2) = 120 * c := by linarith
    have hqy_m : ellY (qY * X 2 ^ 2) = -6 * c := by linarith
    rw [hqX_eq, hqY_eq, hqx_m, hqy_m]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring

private lemma exists_fin_sum_sq_of_isSumSq {R : Type*} [CommSemiring R] {x : R}
    (hx : IsSumSq x) : ∃ (n : ℕ) (q : Fin n → R), x = ∑ i : Fin n, q i ^ 2 := by
  induction hx with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | sq_add a _ ih =>
    rcases ih with ⟨n, q, hq⟩
    refine ⟨n + 1, Fin.cons a q, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp [Fin.cons_succ, sq, hq]

private lemma monomialExpX_eq (j : Fin 10) :
    monomialExpX j =
      ![exp4 2 0 0 0, exp4 1 1 0 0, exp4 1 0 1 0, exp4 1 0 0 1,
        exp4 0 2 0 0, exp4 0 1 1 0, exp4 0 1 0 1, exp4 0 0 2 0, exp4 0 0 1 1, exp4 0 0 0 2] j :=
  rfl

private lemma monomialExpX_degree (j : Fin 10) : (monomialExpX j).degree = 2 := by
  rw [monomialExpX_eq]
  fin_cases j <;>
    (rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi,
      Fin.sum_univ_four]; simp)

private lemma monomialExpX_injective : Function.Injective monomialExpX := by
  intro i j hij
  rw [monomialExpX_eq, monomialExpX_eq] at hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       have h0 := DFunLike.congr_fun hij 0; have h1 := DFunLike.congr_fun hij 1
       have h2 := DFunLike.congr_fun hij 2; have h3 := DFunLike.congr_fun hij 3
       simp at h0 h1 h2 h3)

/-- The rational quartic `hPoly` cannot be decomposed as a sum of squares in `ℚ[x, y]`. -/
theorem hPoly_not_isSumSq_rat : ¬ IsSumSq hPoly := by
  intro h
  obtain ⟨m, P, hP⟩ := exists_fin_sum_sq_of_isSumSq h
  have hhom : ∀ k : Fin m, (P k).IsHomogeneous 2 := fun k ↦
    isHomogeneous_of_sum_sq_eq_homogeneous hPoly_isHomogeneous hP k (Finset.mem_univ k)
  have hmap : hPoly.map (algebraMap ℚ ℝ) = ∑ k : Fin m, (P k).map (algebraMap ℚ ℝ) ^ 2 := by
    rw [hP, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_pow]
  have hell : ∑ k : Fin m, ellXY ((P k).map (algebraMap ℚ ℝ) ^ 2) = 0 := by
    rw [← map_sum, ← hmap, ellXY_hPoly_eq_zero]
  have hP0_zero : ∀ k : Fin m, (P k).coeff (Finsupp.single 0 2) = 0 := by
    intro k
    have hk_hom : ((P k).map (algebraMap ℚ ℝ)).IsHomogeneous 2 := (hhom k).map _
    have hk0 : ellXY ((P k).map (algebraMap ℚ ℝ) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ellXY_sq_nonneg ((hhom j).map _))).mp
        hell k (Finset.mem_univ k)
    rw [ellXY_sq_decomp_formula hk_hom] at hk0
    set PR := (P k).map (algebraMap ℚ ℝ)
    set cX := ellX (pureXPart PR * X 2 ^ 2) / 120
    set cY := ellY (pureYPart PR * X 2 ^ 2) / 6
    set q := pureXPart PR - C cX * X 2 ^ 2
    have hq_hom : q.IsHomogeneous 2 :=
      (pureXPart_isHomogeneous PR).sub ((isHomogeneous_X_pow 2 2).C_mul _)
    have hq_nn := ellX_sq_nonneg q hq_hom
    have hy_nn :=
      ellY_sq_nonneg ((pureYPart_isHomogeneous PR).sub ((isHomogeneous_X_pow 2 2).C_mul cY))
    have hs_nn : 0 ≤ 120 * (cX + cY) ^ 2 := by positivity
    have hm_nn := ellXY_mixedPoly_sq_nonneg (mixedMat PR)
    have hq_ell0 : ellX (q ^ 2) = 0 := by linarith
    have hmem : coordVecX q ∈ Submodule.span ℝ (Set.range uVec) :=
      (ellX_sq_eq_zero_iff q hq_hom).mp hq_ell0
    have hcoord7 : coordVecX q 7 = 0 := by
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have h7 := congrFun hc 7
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, uVec_x2_sq_eq_zero, mul_zero,
        Finset.sum_const_zero] at h7
      exact h7.symm
    have hx2_sq_mon :
        (X (2 : Fin 4) ^ 2 : MvPolynomial (Fin 4) ℝ) = monomial (monomialExpX 7) 1 := by
      rw [monomialExpX_eq, X_pow_eq_monomial]
      exact congrArg (fun d ↦ monomial d (1 : ℝ)) (by ext i; fin_cases i <;> simp)
    have hq_sub (j : Fin 10) :
        coordVecX q j =
          ((P k).coeff ((monomialExpX j).mapDomain (Fin.castAdd 4)) : ℝ) -
            if monomialExpX 7 = monomialExpX j then cX else 0 := by
      rw [coordVecX_apply]
      have hsub : q.coeff (monomialExpX j) =
          (pureXPart PR).coeff (monomialExpX j) -
            (C cX * X (2 : Fin 4) ^ 2 : MvPolynomial (Fin 4) ℝ).coeff (monomialExpX j) := by
        simp [q]
      rw [hsub, coeff_pureXPart PR (monomialExpX_degree j), hx2_sq_mon, C_mul_monomial, mul_one,
        coeff_monomial]
      simp [PR, MvPolynomial.coeff_map]
    have hq7 : coordVecX q 7 =
        ((P k).coeff ((monomialExpX 7).mapDomain (Fin.castAdd 4)) : ℝ) - cX := by
      simpa using hq_sub 7
    have hcX_eq : cX = ((P k).coeff ((monomialExpX 7).mapDomain (Fin.castAdd 4)) : ℝ) := by
      linarith
    let cXQ : ℚ := (P k).coeff ((monomialExpX 7).mapDomain (Fin.castAdd 4))
    let v : Fin 10 → ℚ := fun j ↦
      (P k).coeff ((monomialExpX j).mapDomain (Fin.castAdd 4)) - if j = 7 then cXQ else 0
    have hv_eq : (fun j ↦ (v j : ℝ)) = coordVecX q := by
      ext j
      rw [hq_sub j]
      by_cases hj : j = 7
      · subst hj; simp [v, hcX_eq, cXQ]
      · have hne : monomialExpX 7 ≠ monomialExpX j := fun h ↦ hj (monomialExpX_injective h).symm
        simp [v, hj, hne]
    have hv0 : v = 0 := span_uVec_inter_rat_eq_zero v (hv_eq.symm ▸ hmem)
    have h0' := congrFun hv0 0
    have hmap0 : (monomialExpX 0).mapDomain (Fin.castAdd 4) = Finsupp.single 0 2 := by
      rw [monomialExpX_eq]
      have hdom : exp4 2 0 0 0 = Finsupp.single (0 : Fin 4) 2 := by
        ext t; fin_cases t <;> simp
      dsimp only [Matrix.cons_val_zero]
      rw [hdom, Finsupp.mapDomain_single]
      rfl
    simpa [v, hmap0] using h0'
  have hev_P : ∀ k : Fin m, eval (![1, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℚ) (P k) = 0 := by
    intro k
    rw [(P k).as_sum, map_sum]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    by_cases he0 : e = Finsupp.single 0 2
    · subst he0
      simp [hP0_zero k]
    · have hdeg : e.degree = 2 := by
        rw [Finsupp.degree_eq_weight_one]
        exact hhom k (mem_support_iff.mp he)
      have h8 : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 = 2 := by
        rw [Finsupp.degree_apply,
          Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi,
          Fin.sum_univ_eight] at hdeg
        exact hdeg
      have hex : ∃ i : Fin 8, i ≠ 0 ∧ e i ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply he0
        ext i
        fin_cases i
        · have h1 := hnone 1 (by decide); have h2 := hnone 2 (by decide)
          have h3 := hnone 3 (by decide); have h4 := hnone 4 (by decide)
          have h5 := hnone 5 (by decide); have h6 := hnone 6 (by decide)
          have h7 := hnone 7 (by decide)
          have hs0 : (Finsupp.single (0 : Fin 8) 2) 0 = 2 := Finsupp.single_eq_same
          change e 0 = (Finsupp.single (0 : Fin 8) 2) 0
          omega
        · simpa using hnone 1 (by decide)
        · simpa using hnone 2 (by decide)
        · simpa using hnone 3 (by decide)
        · simpa using hnone 4 (by decide)
        · simpa using hnone 5 (by decide)
        · simpa using hnone 6 (by decide)
        · simpa using hnone 7 (by decide)
      obtain ⟨i, hi0, hei⟩ := hex
      rw [eval_monomial]
      refine mul_eq_zero_of_right _ ?_
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hei) ?_
      have hval : (![1, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℚ) i = 0 := by fin_cases i <;> simp_all
      rw [hval, zero_pow hei]
  have hev_h : eval (![1, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℚ) hPoly = 0 := by
    rw [hP, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [map_pow, hev_P k, zero_pow two_ne_zero]
  have hev_40 : eval (![1, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℚ) hPoly = 40 := by
    have hr := eval_hPoly (K := ℚ) ![1, 0, 0, 0, 0, 0, 0, 0]
    simpa [Algebra.algebraMap_self, RingHom.id_apply] using hr
  linarith

/-- Boundary property for `hPoly`: every real positive semidefinite homogeneous Gram matrix `A`
representing `hPoly` is singular (`¬ IsUnit A.det`). -/
theorem hPoly_gram_not_isUnit
    (A : Matrix (HomogeneousIndex (Fin 8) 2) (HomogeneousIndex (Fin 8) 2) ℝ)
    (hA : A.PosSemidef) (hgram : homGramPolyOver ℝ A = hPoly.map (algebraMap ℚ ℝ)) :
    ¬ IsUnit A.det :=
  not_exists_invertible_real_gram_of_not_isSumSq_rat hPoly_not_isSumSq_rat A hA hgram

end DualFunctional

/-! ### Headline Theorems (Theorem 3.3 and Section 4) -/

/-- The homogeneous rational quartic `hPoly ∈ ℚ[x₀, …, y₃]` is strictly positive on `ℝ⁸ \ {0}`,
decomposes as a sum of squares over `ℚ(∛2)[x, y]` (and hence over `ℝ[x, y]`), and admits no
sum-of-squares decomposition over `ℚ[x, y]`. -/
theorem hPoly_main_theorem :
    hPoly.IsHomogeneous 4 ∧
    (∀ z : Fin 8 → ℝ, z ≠ 0 → 0 < eval z (hPoly.map (algebraMap ℚ ℝ))) ∧
    IsSumSq (hPoly.map (algebraMap ℚ ↥qCbrt2)) ∧
    IsSumSq (hPoly.map (algebraMap ℚ ℝ)) ∧
    ¬ IsSumSq hPoly :=
  ⟨hPoly_isHomogeneous, hPoly_strictly_positive, hPoly_isSumSq_qAlpha, hPoly_isSumSq_real,
    hPoly_not_isSumSq_rat⟩

/-- Simultaneous positive answer to Scheiderer's Open Questions 5.1(2) and 5.1(3): there exists a
homogeneous rational quartic `h ∈ ℚ[Fin 8]` that is strictly positive on `ℝ⁸ \ {0}`, is a sum of
squares over `ℝ`, is not a sum of squares over `ℚ`, and defines a nonsingular projective
hypersurface `{h = 0} ⊂ ℙ⁷(ℂ)`. -/
theorem exists_strictly_positive_nonsingular_real_sos_not_rat_sos :
    ∃ h : MvPolynomial (Fin 8) ℚ,
      h.IsHomogeneous 4 ∧
      (∀ z : Fin 8 → ℝ, z ≠ 0 → 0 < eval z (h.map (algebraMap ℚ ℝ))) ∧
      IsSumSq (h.map (algebraMap ℚ ℝ)) ∧
      ¬ IsSumSq h ∧
      (∀ z : Fin 8 → ℂ, (∀ i : Fin 8, eval z (pderiv i (h.map (algebraMap ℚ ℂ))) = 0) → z = 0) :=
  ⟨hPoly, hPoly_isHomogeneous, hPoly_strictly_positive, hPoly_isSumSq_real,
    hPoly_not_isSumSq_rat, hPoly_nonsingular_complex⟩

end LaplagneSOS
