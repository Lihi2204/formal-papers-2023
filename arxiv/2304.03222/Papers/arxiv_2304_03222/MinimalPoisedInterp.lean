module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Warren Hare, Gabriel Jarry-Bolduc, and Chayne Planiden, "A matrix algebra approach to approximate
Hessians", arXiv:2304.03222, https://arxiv.org/abs/2304.03222 (DOI: 10.1093/imanum/drad056, IMA
Journal of Numerical Analysis, 2023). Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_03222/README.md. -/

public import Papers.arxiv_2304_03222.MinimalPoised

/-!
# Poisedness for Quadratic Interpolation and Explicit Coefficient Formulae

This module proves that every minimal poised set for the generalized simplex Hessian (GSH) of the
structured form `\mathcal{M}(x₀; S, U_ℓ)` (`S` full rank, `U_ℓ = S E_ℓ`) is poised for quadratic
interpolation (Proposition 5.4), proves exact recovery of symmetric quadratic Hessians by the
uniform GSH and hence equality of the uniform GSH with the quadratic interpolation Hessian on any
poised GSH sample set, and establishes the closed-form formulae for all parameters `(α₀, α, H)` of
the quadratic interpolation model `Q_f(x₀; S, U_ℓ)`, following Hare, Jarry-Bolduc, and Planiden,
*A matrix algebra approach to approximate Hessians* (`arXiv:2304.03222`).

## Main declarations

- **Poisedness for quadratic interpolation (Proposition 5.4)**:
  `isPoisedQuadraticInterp_gshSampleSet_one_one`,
  `isPoisedQuadraticInterp_gshSampleSet_minimalDirMatrix`, and
  `isPoisedQuadraticInterp_gshSampleSet_canonicalMinMatrix`.
- **Exactness of the uniform GSH on quadratic models and equality with `quadInterpHess`**:
  `simplexHessianUnif_quadraticEval_of_isSymm_eq_proj`,
  `simplexHessianUnif_quadraticEval_of_isSymm`,
  `simplexHessianUnif_eq_quadInterpHess_of_isPoised`,
  `simplexHessianUnif_minimalDirMatrix_eq_quadInterpHess`, and
  `isSymm_simplexHessianUnif_minimalDirMatrix`.
- **Explicit parameter formulae for `Q_f(x₀; S, U_ℓ)` (Section 5 unlabeled proposition)**:
  `quadInterpHatHess`, `quadInterpHatHess_def`, `quadInterpHatHess_apply`,
  `quadInterpHatHess_some_eq_none`, `isSymm_quadInterpHatHess`,
  `quadInterpHatHess_some_apply_right`, `quadInterpHatHess_some_apply_left`,
  `quadInterpHatHess_some_apply_diag`, `quadInterpHatHess_some_apply_self`,
  `quadInterpHatHess_some_apply_off`, `quadInterpHatHess_none_apply_diag`,
  `quadInterpHatHess_none_apply`, `quadInterpBarLin`, `quadInterpBarLin_def`,
  `quadInterpBarLin_apply`, `quadInterpHess_gshSampleSet_minimalDirMatrix`,
  `quadInterpLin_gshSampleSet_minimalDirMatrix`, `quadInterpConst_gshSampleSet_minimalDirMatrix`,
  `quadInterpBarLin_apply_eq_quadInterpHess`, and `simplexHessianUnif_minimalDirMatrix_eq_explicit`.

## Source correspondence

From `main.tex`, Section `\label{sec:qishc}` (lines 925–1089):
- Proposition `\label{prop:minimalsetispoisedforqi}` (lines 925–979):
  `isPoisedQuadraticInterp_gshSampleSet_minimalDirMatrix`,
  `isPoisedQuadraticInterp_gshSampleSet_canonicalMinMatrix`.
- Equality of the GSH with the quadratic interpolation Hessian (lines 981, 1089, 1102):
  `simplexHessianUnif_quadraticEval_of_isSymm`, `simplexHessianUnif_eq_quadInterpHess_of_isPoised`,
  `simplexHessianUnif_minimalDirMatrix_eq_quadInterpHess`,
  `isSymm_simplexHessianUnif_minimalDirMatrix`.
- Unlabeled proposition for explicit coefficients `(α₀, α, H)` of `Q_f(x⁰; S, U_ℓ)`
  (lines 1011–1087): `quadInterpHatHess`, `quadInterpHatHess_some_apply_right`,
  `quadInterpHatHess_some_apply_diag`, `quadInterpHatHess_some_apply_self`,
  `quadInterpHatHess_some_apply_off`, `quadInterpHatHess_none_apply_diag`,
  `quadInterpHatHess_none_apply`, `quadInterpBarLin`, `quadInterpBarLin_apply`,
  `quadInterpHess_gshSampleSet_minimalDirMatrix`, `quadInterpLin_gshSampleSet_minimalDirMatrix`,
  `quadInterpConst_gshSampleSet_minimalDirMatrix`, and
  `simplexHessianUnif_minimalDirMatrix_eq_explicit`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2304_03222

/-! ### Shared bilinear evaluation helper -/

private lemma dotProduct_colVec_mulVec_colVec {n m k : ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (Tbar : Matrix (Fin n) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    (colVec S i).ofLp ⬝ᵥ (H *ᵥ (colVec Tbar j).ofLp) = (Sᵀ * H * Tbar) i j := by
  simp only [Matrix.mulVec, dotProduct, ofLp_colVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma inner_toEuclideanCLM_symm' {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H u, v⟫_ℝ =
      ⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H v⟫_ℝ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, hH.dotProduct_mulVec_comm,
    ← Matrix.inner_toEuclideanCLM]

/-! ### 1. Proposition 5.4: Minimal poised sets `\mathcal{M}(x₀; S, U_ℓ)` are poised for QI -/

section PoisedForQI

/-- The `0`-th canonical minimal poised set `gshSampleSet 0 1 1` at the origin is poised for
quadratic interpolation in `ℝⁿ`. -/
theorem isPoisedQuadraticInterp_gshSampleSet_one_one (n : ℕ) :
    IsPoisedQuadraticInterp
      (gshSampleSet (0 : EuclideanSpace ℝ (Fin n))
        (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [isPoisedQuadraticInterp_iff]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by simp
  have hcard :
      (gshSampleSet (0 : EuclideanSpace ℝ (Fin n))
        (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)).card =
      (n + 1) * (n + 2) / 2 := by
    simpa [minimalDirMatrix_none] using
      card_gshSampleSet_minimalDirMatrix_eq (0 : EuclideanSpace ℝ (Fin n)) h1 none
  refine ⟨hcard, fun α₀ α H hH hzero ↦ ?_⟩
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hα₀ : α₀ = 0 := by
    simpa [quadraticEval_zero_right] using hzero 0 (self_mem_gshSampleSet 0 I I)
  have hH0 : H = 0 := by
    ext i j
    have hdiff := quadraticEval_second_diff_eq_dotProduct_of_isSymm (α₀ := α₀) (α := α) hH
      (0 : EuclideanSpace ℝ (Fin n)) (colVec I i) (colVec I j)
    rw [hzero _ (add_colVec_add_colVec_mem_gshSampleSet 0 I I i j),
      hzero _ (add_colVec_left_mem_gshSampleSet 0 I I i),
      hzero _ (add_colVec_right_mem_gshSampleSet 0 I I j),
      hzero _ (self_mem_gshSampleSet 0 I I),
      dotProduct_colVec_mulVec_colVec] at hdiff
    simpa [I] using hdiff.symm
  have hα : α = 0 := by
    ext i
    have hi := hzero (0 + colVec I i) (add_colVec_left_mem_gshSampleSet 0 I I i)
    rw [hα₀, hH0, zero_add, quadraticEval_affine, zero_add, inner_colVec_right] at hi
    simpa [I] using hi
  exact ⟨hα₀, hα, hH0⟩

/-- **Poisedness for quadratic interpolation of structured minimal poised GSH sets**: if
`S ∈ ℝ^{n × n}` has full rank `n`, then for every base point `x₀` and every index
`ℓ : Option (Fin n)`, `gshSampleSet x₀ S (minimalDirMatrix S ℓ)` is poised for quadratic
interpolation. -/
theorem isPoisedQuadraticInterp_gshSampleSet_minimalDirMatrix {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n)
    (ℓ : Option (Fin n)) :
    IsPoisedQuadraticInterp (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) := by
  have hbase : ∀ y₀ : EuclideanSpace ℝ (Fin n), IsPoisedQuadraticInterp (gshSampleSet y₀ S S) := by
    intro y₀
    rw [gshSampleSet_eq_image_add, isPoisedQuadraticInterp_translate_iff]
    have himg : gshSampleSet 0 S S =
        (gshSampleSet 0 (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)).image
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S) := by
      simpa [Matrix.mul_one] using
        gshSampleSet_zero_mul_left S (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
    rw [himg, isPoisedQuadraticInterp_map_isUnit_iff ((isUnit_iff_rank_eq_fin S).mpr hS)]
    exact isPoisedQuadraticInterp_gshSampleSet_one_one n
  cases ℓ with
  | none => rw [minimalDirMatrix_none]; exact hbase x₀
  | some l => rw [gshSampleSet_minimalDirMatrix_some]; exact hbase (x₀ - colVec S l)

/-- Every `ℓ`-th canonical minimal poised set `gshSampleSet x₀ 1 (canonicalMinMatrix ℓ)` is poised
for quadratic interpolation. -/
theorem isPoisedQuadraticInterp_gshSampleSet_canonicalMinMatrix {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : Option (Fin n)) :
    IsPoisedQuadraticInterp
      (gshSampleSet x₀ (1 : Matrix (Fin n) (Fin n) ℝ) (canonicalMinMatrix ℓ)) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by simp
  simpa [minimalDirMatrix_def, Matrix.one_mul] using
    isPoisedQuadraticInterp_gshSampleSet_minimalDirMatrix x₀ h1 ℓ

end PoisedForQI

/-! ### 2. Exactness of the uniform GSH on quadratic models and equality with `quadInterpHess` -/

section GSHQuadraticExactness

/-- On any quadratic function with symmetric matrix `H`, the uniform generalized simplex Hessian
recovers the subspace-pair projection `projSubspacePairUnif S Tbar H`. -/
theorem simplexHessianUnif_quadraticEval_of_isSymm_eq_proj {n m k : ℕ}
    (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin m) ℝ)
    (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    simplexHessianUnif (quadraticEval α₀ α H) x₀ S Tbar = projSubspacePairUnif S Tbar H := by
  rw [simplexHessianUnif_eq_pinv_mul_pinv, projSubspacePairUnif_def]
  have hmat :
      Matrix.of (fun i j ↦
        quadraticEval α₀ α H (x₀ + colVec S i + colVec Tbar j) -
          quadraticEval α₀ α H (x₀ + colVec S i) -
          quadraticEval α₀ α H (x₀ + colVec Tbar j) +
          quadraticEval α₀ α H x₀) = Sᵀ * H * Tbar := by
    ext i j
    rw [Matrix.of_apply, quadraticEval_second_diff_eq_dotProduct_of_isSymm hH,
      dotProduct_colVec_mulVec_colVec]
  rw [hmat]
  simp only [Matrix.mul_assoc]

/-- Exactness of the uniform GSH on quadratic functions: whenever `S` and `Tbar` have full row
rank `n`, `simplexHessianUnif (quadraticEval α₀ α H) x₀ S Tbar = H` for every symmetric `H`. -/
theorem simplexHessianUnif_quadraticEval_of_isSymm {n m k : ℕ}
    (α₀ : ℝ) (α : EuclideanSpace ℝ (Fin n)) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (x₀ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin m) ℝ}
    {Tbar : Matrix (Fin n) (Fin k) ℝ} (hS : S.rank = n) (hTbar : Tbar.rank = n) :
    simplexHessianUnif (quadraticEval α₀ α H) x₀ S Tbar = H := by
  rw [simplexHessianUnif_quadraticEval_of_isSymm_eq_proj α₀ α hH x₀ S Tbar,
    projSubspacePairUnif_eq_self_of_rank_eq hS hTbar H]

/-- Equality of the uniform GSH and the quadratic interpolation Hessian: whenever `S` and `Tbar`
have full row rank `n` and `gshSampleSet x₀ S Tbar` is poised for quadratic interpolation,
`simplexHessianUnif f x₀ S Tbar = quadInterpHess (gshSampleSet x₀ S Tbar) f`. -/
theorem simplexHessianUnif_eq_quadInterpHess_of_isPoised {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin m) ℝ} {Tbar : Matrix (Fin n) (Fin k) ℝ}
    (hS : S.rank = n) (hTbar : Tbar.rank = n)
    (hpoised : IsPoisedQuadraticInterp (gshSampleSet x₀ S Tbar)) :
    simplexHessianUnif f x₀ S Tbar = quadInterpHess (gshSampleSet x₀ S Tbar) f := by
  let Y := gshSampleSet x₀ S Tbar
  have hcongr : ∀ y ∈ Y, f y = quadInterpFun Y f y := fun y hy ↦
    (quadInterpFun_apply_of_mem hpoised f hy).symm
  have hfun : quadInterpFun Y f =
      quadraticEval (quadInterpConst Y f) (quadInterpLin Y f) (quadInterpHess Y f) :=
    funext (quadInterpFun_def Y f)
  rw [simplexHessianUnif_congr_on_gshSampleSet hcongr, hfun,
    simplexHessianUnif_quadraticEval_of_isSymm _ _ (isSymm_quadInterpHess hpoised f) x₀ hS hTbar]

/-- On any structured minimal poised set `gshSampleSet x₀ S (minimalDirMatrix S ℓ)` with full-rank
`S`, the uniform GSH equals the Hessian of the quadratic interpolation model `Q_f(x₀; S, U_ℓ)`. -/
theorem simplexHessianUnif_minimalDirMatrix_eq_quadInterpHess {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n) (ℓ : Option (Fin n)) :
    simplexHessianUnif f x₀ S (minimalDirMatrix S ℓ) =
      quadInterpHess (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f :=
  simplexHessianUnif_eq_quadInterpHess_of_isPoised f x₀ hS
    ((rank_minimalDirMatrix S ℓ).trans hS)
    (isPoisedQuadraticInterp_gshSampleSet_minimalDirMatrix x₀ hS ℓ)

/-- Corollary: on a structured minimal poised set with full-rank `S`, the uniform GSH is symmetric.
-/
theorem isSymm_simplexHessianUnif_minimalDirMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n) (ℓ : Option (Fin n)) :
    (simplexHessianUnif f x₀ S (minimalDirMatrix S ℓ)).IsSymm := by
  rw [simplexHessianUnif_minimalDirMatrix_eq_quadInterpHess f x₀ hS ℓ]
  exact isSymm_quadInterpHess (isPoisedQuadraticInterp_gshSampleSet_minimalDirMatrix x₀ hS ℓ) f

end GSHQuadraticExactness

/-! ### 3. Explicit parameter formulae for `Q_f(x₀; S, U_ℓ)` (Section 5 unlabeled proposition) -/

section ExplicitQuadInterpFormulas

/-- The symmetric second-difference matrix `\widehat{\mathbf{H}} ∈ ℝ^{n × n}` appearing in the
explicit Hessian formula `\mathbf{H} = S^{-\top} \widehat{\mathbf{H}} S^{-1}` of the quadratic
interpolation function `Q_f(x₀; S, U_ℓ)`. -/
def quadInterpHatHess {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let y₀ : EuclideanSpace ℝ (Fin n) := ℓ.elim x₀ (fun l ↦ x₀ - colVec S l)
  Matrix.of fun i j ↦
    f (y₀ + colVec S i + colVec S j) - f (y₀ + colVec S i) - f (y₀ + colVec S j) + f y₀

/-- Definitional unfolding of `quadInterpHatHess`. -/
theorem quadInterpHatHess_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n)) :
    quadInterpHatHess f x₀ S ℓ =
      let y₀ : EuclideanSpace ℝ (Fin n) := ℓ.elim x₀ (fun l ↦ x₀ - colVec S l)
      Matrix.of fun i j ↦
        f (y₀ + colVec S i + colVec S j) - f (y₀ + colVec S i) - f (y₀ + colVec S j) + f y₀ := by
  rfl

/-- Entrywise evaluation of `quadInterpHatHess`. -/
@[simp, grind =]
theorem quadInterpHatHess_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n))
    (i j : Fin n) :
    quadInterpHatHess f x₀ S ℓ i j =
      f (ℓ.elim x₀ (fun l ↦ x₀ - colVec S l) + colVec S i + colVec S j) -
        f (ℓ.elim x₀ (fun l ↦ x₀ - colVec S l) + colVec S i) -
        f (ℓ.elim x₀ (fun l ↦ x₀ - colVec S l) + colVec S j) +
        f (ℓ.elim x₀ (fun l ↦ x₀ - colVec S l)) := by
  rfl

/-- Shift relation: `quadInterpHatHess f x₀ S (some l)` equals the `none` table evaluated at
`x₀ - colVec S l`. -/
theorem quadInterpHatHess_some_eq_none {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    quadInterpHatHess f x₀ S (some l) = quadInterpHatHess f (x₀ - colVec S l) S none := by
  ext i j
  simp only [quadInterpHatHess_apply, Option.elim_some, Option.elim_none]

/-- The explicit difference matrix `quadInterpHatHess f x₀ S ℓ` is symmetric. -/
theorem isSymm_quadInterpHatHess {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n)) :
    (quadInterpHatHess f x₀ S ℓ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, quadInterpHatHess_apply, quadInterpHatHess_apply,
    show ℓ.elim x₀ (fun l ↦ x₀ - colVec S l) + colVec S j + colVec S i =
      ℓ.elim x₀ (fun l ↦ x₀ - colVec S l) + colVec S i + colVec S j by abel]
  ring

/-- Explicit `(i, l)` entry of `quadInterpHatHess f x₀ S (some l)` matching line 1013 of the paper:
`\widehat{H}_{i, l} = -f(x₀ + sⁱ - sˡ) + f(x₀ + sⁱ) + f(x₀ - sˡ) - f(x₀)`. -/
theorem quadInterpHatHess_some_apply_right {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (l i : Fin n) :
    quadInterpHatHess f x₀ S (some l) i l =
      -f (x₀ + colVec S i - colVec S l) + f (x₀ + colVec S i) + f (x₀ - colVec S l) - f x₀ := by
  rw [quadInterpHatHess_apply]
  simp only [Option.elim_some]
  rw [show x₀ - colVec S l + colVec S i + colVec S l = x₀ + colVec S i by abel,
    show x₀ - colVec S l + colVec S i = x₀ + colVec S i - colVec S l by abel,
    show x₀ - colVec S l + colVec S l = x₀ by abel]
  ring

/-- Explicit `(l, j)` entry of `quadInterpHatHess f x₀ S (some l)` by symmetry. -/
theorem quadInterpHatHess_some_apply_left {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (l j : Fin n) :
    quadInterpHatHess f x₀ S (some l) l j =
      -f (x₀ + colVec S j - colVec S l) + f (x₀ + colVec S j) + f (x₀ - colVec S l) - f x₀ := by
  rw [← (isSymm_quadInterpHatHess f x₀ S (some l)).apply l j,
    quadInterpHatHess_some_apply_right]

/-- Explicit diagonal `(i, i)` entry of `quadInterpHatHess f x₀ S (some l)` matching line 1014 of
the paper: `\widehat{H}_{i, i} = f(x₀ + 2 sⁱ - sˡ) - 2 f(x₀ + sⁱ - sˡ) + f(x₀ - sˡ)`. -/
theorem quadInterpHatHess_some_apply_diag {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (l i : Fin n) :
    quadInterpHatHess f x₀ S (some l) i i =
      f (x₀ + (2 : ℝ) • colVec S i - colVec S l) -
        2 * f (x₀ + colVec S i - colVec S l) + f (x₀ - colVec S l) := by
  rw [quadInterpHatHess_apply]
  simp only [Option.elim_some]
  rw [show x₀ - colVec S l + colVec S i + colVec S i = x₀ + (2 : ℝ) • colVec S i - colVec S l by
      rw [two_smul]; abel,
    show x₀ - colVec S l + colVec S i = x₀ + colVec S i - colVec S l by abel]
  ring

/-- Explicit `(l, l)` entry of `quadInterpHatHess f x₀ S (some l)` matching line 1015 of the paper:
`\widehat{H}_{l, l} = f(x₀ + sˡ) + f(x₀ - sˡ) - 2 f(x₀)`. -/
theorem quadInterpHatHess_some_apply_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    quadInterpHatHess f x₀ S (some l) l l =
      f (x₀ + colVec S l) + f (x₀ - colVec S l) - 2 * f x₀ := by
  rw [quadInterpHatHess_apply]
  simp only [Option.elim_some]
  rw [show x₀ - colVec S l + colVec S l + colVec S l = x₀ + colVec S l by abel,
    show x₀ - colVec S l + colVec S l = x₀ by abel]
  ring

/-- Explicit general `(i, j)` entry of `quadInterpHatHess f x₀ S (some l)` matching line 1016 of
the paper:
`\widehat{H}_{i, j} = f(x₀ + sⁱ + sʲ - sˡ) - f(x₀ + sⁱ - sˡ) - f(x₀ + sʲ - sˡ) + f(x₀ - sˡ)`. -/
theorem quadInterpHatHess_some_apply_off {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (l i j : Fin n) :
    quadInterpHatHess f x₀ S (some l) i j =
      f (x₀ + colVec S i + colVec S j - colVec S l) -
        f (x₀ + colVec S i - colVec S l) -
        f (x₀ + colVec S j - colVec S l) + f (x₀ - colVec S l) := by
  rw [quadInterpHatHess_apply]
  simp only [Option.elim_some]
  rw [show x₀ - colVec S l + colVec S i + colVec S j =
        x₀ + colVec S i + colVec S j - colVec S l by abel,
    show x₀ - colVec S l + colVec S i = x₀ + colVec S i - colVec S l by abel,
    show x₀ - colVec S l + colVec S j = x₀ + colVec S j - colVec S l by abel]

/-- Explicit diagonal `(i, i)` entry of `quadInterpHatHess f x₀ S none` matching line 1020 of the
paper: `\widehat{H}_{i, i} = f(x₀ + 2 sⁱ) - 2 f(x₀ + sⁱ) + f(x₀)`. -/
theorem quadInterpHatHess_none_apply_diag {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    quadInterpHatHess f x₀ S none i i =
      f (x₀ + (2 : ℝ) • colVec S i) - 2 * f (x₀ + colVec S i) + f x₀ := by
  rw [quadInterpHatHess_apply]
  simp only [Option.elim_none]
  rw [show x₀ + colVec S i + colVec S i = x₀ + (2 : ℝ) • colVec S i by rw [two_smul]; abel]
  ring

/-- Explicit `(i, j)` entry of `quadInterpHatHess f x₀ S none` matching line 1021 of the paper:
`\widehat{H}_{i, j} = f(x₀ + sⁱ + sʲ) - f(x₀ + sⁱ) - f(x₀ + sʲ) + f(x₀)`. -/
theorem quadInterpHatHess_none_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    quadInterpHatHess f x₀ S none i j =
      f (x₀ + colVec S i + colVec S j) - f (x₀ + colVec S i) - f (x₀ + colVec S j) + f x₀ := by
  rw [quadInterpHatHess_apply]
  simp only [Option.elim_none]

/-- The auxiliary vector `\overline{\alpha} ∈ ℝⁿ` (line 1025 of the paper) appearing in the
explicit linear-term formula `\alpha = S^{-\top} \overline{\alpha}` of `Q_f(x₀; S, U_ℓ)`. -/
noncomputable def quadInterpBarLin {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let H : Matrix (Fin n) (Fin n) ℝ := (Sᵀ)⁻¹ * quadInterpHatHess f x₀ S ℓ * S⁻¹
  WithLp.toLp 2 fun i ↦
    f (x₀ + colVec S i) - f x₀ - (1 / 2 : ℝ) * quadInterpHatHess f x₀ S ℓ i i -
      ⟪x₀, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H (colVec S i)⟫_ℝ

/-- Definitional unfolding of `quadInterpBarLin`. -/
theorem quadInterpBarLin_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n)) :
    quadInterpBarLin f x₀ S ℓ =
      let H : Matrix (Fin n) (Fin n) ℝ := (Sᵀ)⁻¹ * quadInterpHatHess f x₀ S ℓ * S⁻¹
      WithLp.toLp 2 fun i ↦
        f (x₀ + colVec S i) - f x₀ - (1 / 2 : ℝ) * quadInterpHatHess f x₀ S ℓ i i -
          ⟪x₀, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H (colVec S i)⟫_ℝ := by
  rfl

/-- Coordinate formula for `quadInterpBarLin f x₀ S ℓ` (line 1025 of the paper). -/
@[simp, grind =]
theorem quadInterpBarLin_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n))
    (i : Fin n) :
    quadInterpBarLin f x₀ S ℓ i =
      f (x₀ + colVec S i) - f x₀ - (1 / 2 : ℝ) * quadInterpHatHess f x₀ S ℓ i i -
        ⟪x₀, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          ((Sᵀ)⁻¹ * quadInterpHatHess f x₀ S ℓ * S⁻¹) (colVec S i)⟫_ℝ := by
  rfl

private lemma quadInterp_gshSampleSet_minimalDirMatrix_triple {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n) (ℓ : Option (Fin n)) :
    let H : Matrix (Fin n) (Fin n) ℝ := (Sᵀ)⁻¹ * quadInterpHatHess f x₀ S ℓ * S⁻¹
    let α : EuclideanSpace ℝ (Fin n) :=
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Sᵀ)⁻¹ (quadInterpBarLin f x₀ S ℓ)
    let α₀ : ℝ :=
      f x₀ - ⟪α, x₀⟫_ℝ - (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H x₀, x₀⟫_ℝ
    α₀ = quadInterpConst (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f ∧
      α = quadInterpLin (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f ∧
      H = quadInterpHess (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f := by
  intro H α α₀
  have hSdet : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_iff_rank_eq_fin S).mpr hS)
  have hSTdet : IsUnit Sᵀ.det := by rwa [Matrix.det_transpose]
  have hHsymm : H.IsSymm := by
    dsimp only [H]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      (isSymm_quadInterpHatHess f x₀ S ℓ).eq, Matrix.mul_assoc]
  have hSHS : Sᵀ * H * S = quadInterpHatHess f x₀ S ℓ := by
    dsimp only [H]
    calc Sᵀ * ((Sᵀ)⁻¹ * quadInterpHatHess f x₀ S ℓ * S⁻¹) * S
        = (Sᵀ * (Sᵀ)⁻¹) * quadInterpHatHess f x₀ S ℓ * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = quadInterpHatHess f x₀ S ℓ := by
          rw [Matrix.mul_nonsing_inv _ hSTdet, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul,
            Matrix.mul_one]
  have hHcol : ∀ i j : Fin n,
      ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H (colVec S j), colVec S i⟫_ℝ =
        quadInterpHatHess f x₀ S ℓ i j := fun i j ↦ by
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM, dotProduct_colVec_mulVec_colVec, hSHS]
  have hαcol : ∀ i : Fin n, ⟪α, colVec S i⟫_ℝ = quadInterpBarLin f x₀ S ℓ i := fun i ↦ by
    rw [inner_colVec_right]
    dsimp only [α]
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSTdet,
      Matrix.one_mulVec]
  have hQx₀ : quadraticEval α₀ α H x₀ = f x₀ := by
    dsimp only [α₀]
    rw [quadraticEval_apply]
    ring
  have hQstep : ∀ i : Fin n, quadraticEval α₀ α H (x₀ + colVec S i) = f (x₀ + colVec S i) := by
    intro i
    rw [quadraticEval_add_of_isSymm hHsymm x₀ (colVec S i), quadraticEval_apply, hQx₀,
      inner_add_left, hαcol i, inner_toEuclideanCLM_symm' hHsymm, hHcol i i,
      quadInterpBarLin_apply]
    dsimp only [H]
    ring
  let y₀ : EuclideanSpace ℝ (Fin n) := ℓ.elim x₀ (fun l ↦ x₀ - colVec S l)
  have hQy₀ : quadraticEval α₀ α H y₀ = f y₀ := by
    cases ℓ with
    | none => exact hQx₀
    | some l =>
      change quadraticEval α₀ α H (x₀ - colVec S l) = f (x₀ - colVec S l)
      conv_lhs => rw [sub_eq_add_neg]
      rw [quadraticEval_add_of_isSymm hHsymm x₀ (-colVec S l), quadraticEval_apply,
        hQx₀, inner_add_left, inner_neg_right, inner_neg_right, map_neg, inner_neg_left,
        inner_neg_right, neg_neg, hαcol l, inner_toEuclideanCLM_symm' hHsymm, hHcol l l,
        quadInterpBarLin_apply, quadInterpHatHess_some_apply_self]
      dsimp only [H]
      ring
  have hQy₀_step : ∀ i : Fin n, quadraticEval α₀ α H (y₀ + colVec S i) = f (y₀ + colVec S i) := by
    intro i
    cases ℓ with
    | none => exact hQstep i
    | some l =>
      change quadraticEval α₀ α H (x₀ - colVec S l + colVec S i) = f (x₀ - colVec S l + colVec S i)
      have hdiff := quadraticEval_second_diff_of_isSymm (α₀ := α₀) (α := α) hHsymm
        (x₀ - colVec S l) (colVec S i) (colVec S l)
      rw [show x₀ - colVec S l + colVec S i + colVec S l = x₀ + colVec S i by abel,
        show x₀ - colVec S l + colVec S l = x₀ by abel, hQstep i, hQx₀,
        show quadraticEval α₀ α H (x₀ - colVec S l) = f (x₀ - colVec S l) from hQy₀,
        hHcol i l, quadInterpHatHess_some_apply_right,
        show x₀ + colVec S i - colVec S l = x₀ - colVec S l + colVec S i by abel] at hdiff
      linarith
  have hQy₀_double : ∀ i j : Fin n,
      quadraticEval α₀ α H (y₀ + colVec S i + colVec S j) = f (y₀ + colVec S i + colVec S j) := by
    intro i j
    have hdiff := quadraticEval_second_diff_of_isSymm (α₀ := α₀) (α := α) hHsymm
      y₀ (colVec S i) (colVec S j)
    rw [hQy₀_step i, hQy₀_step j, hQy₀, hHcol i j, quadInterpHatHess_apply] at hdiff
    change _ = _ at hdiff
    linarith
  have hset : gshSampleSet x₀ S (minimalDirMatrix S ℓ) = gshSampleSet y₀ S S := by
    cases ℓ with
    | none => simp [y₀]
    | some l => exact gshSampleSet_minimalDirMatrix_some x₀ S l
  refine eq_quadInterp_of_isSymm_of_forall_mem
    (isPoisedQuadraticInterp_gshSampleSet_minimalDirMatrix x₀ hS ℓ) hHsymm fun y hy ↦ ?_
  rw [hset, mem_gshSampleSet_iff] at hy
  rcases hy with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩
  · exact hQy₀
  · exact hQy₀_step i
  · exact hQy₀_step j
  · exact hQy₀_double i j

/-- **Explicit Hessian formula on structured minimal poised sets**: when `S` has full rank `n`, the
Hessian matrix of the quadratic interpolation function over
`gshSampleSet x₀ S (minimalDirMatrix S ℓ)` equals `(Sᵀ)⁻¹ * quadInterpHatHess f x₀ S ℓ * S⁻¹`. -/
theorem quadInterpHess_gshSampleSet_minimalDirMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n) (ℓ : Option (Fin n)) :
    quadInterpHess (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f =
      (Sᵀ)⁻¹ * quadInterpHatHess f x₀ S ℓ * S⁻¹ :=
  (quadInterp_gshSampleSet_minimalDirMatrix_triple f x₀ hS ℓ).2.2.symm

/-- **Explicit linear-term formula on structured minimal poised sets**: when `S` has full rank `n`,
the linear coefficient vector of the quadratic interpolation function over
`gshSampleSet x₀ S (minimalDirMatrix S ℓ)` equals
`Matrix.toEuclideanCLM (Sᵀ)⁻¹ (quadInterpBarLin f x₀ S ℓ)`. -/
theorem quadInterpLin_gshSampleSet_minimalDirMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n) (ℓ : Option (Fin n)) :
    quadInterpLin (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Sᵀ)⁻¹ (quadInterpBarLin f x₀ S ℓ) :=
  (quadInterp_gshSampleSet_minimalDirMatrix_triple f x₀ hS ℓ).2.1.symm

/-- **Explicit constant-term formula on structured minimal poised sets**: when `S` has full rank
`n`, the constant term of the quadratic interpolation function over
`gshSampleSet x₀ S (minimalDirMatrix S ℓ)` equals
`f x₀ - ⟪α, x₀⟫_ℝ - (1 / 2) * ⟪Matrix.toEuclideanCLM H x₀, x₀⟫_ℝ`. -/
theorem quadInterpConst_gshSampleSet_minimalDirMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n) (ℓ : Option (Fin n)) :
    quadInterpConst (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f =
      f x₀ - ⟪quadInterpLin (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f, x₀⟫_ℝ -
        (1 / 2 : ℝ) *
          ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (quadInterpHess (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f) x₀, x₀⟫_ℝ := by
  obtain ⟨hα₀, hα, hH⟩ := quadInterp_gshSampleSet_minimalDirMatrix_triple f x₀ hS ℓ
  rw [← hα₀, ← hα, ← hH]

/-- Coordinate formula for `quadInterpBarLin f x₀ S ℓ` written directly in terms of
`quadInterpHess (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f`. -/
theorem quadInterpBarLin_apply_eq_quadInterpHess {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n) (ℓ : Option (Fin n)) (i : Fin n) :
    quadInterpBarLin f x₀ S ℓ i =
      f (x₀ + colVec S i) - f x₀ - (1 / 2 : ℝ) * quadInterpHatHess f x₀ S ℓ i i -
        ⟪x₀, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (quadInterpHess (gshSampleSet x₀ S (minimalDirMatrix S ℓ)) f) (colVec S i)⟫_ℝ := by
  rw [quadInterpBarLin_apply, quadInterpHess_gshSampleSet_minimalDirMatrix f x₀ hS ℓ]

/-- Closed-form congruence expression `(Sᵀ)⁻¹ * quadInterpHatHess f x₀ S ℓ * S⁻¹` for the uniform
generalized simplex Hessian `simplexHessianUnif f x₀ S (minimalDirMatrix S ℓ)` when `S` has full
rank `n`. -/
theorem simplexHessianUnif_minimalDirMatrix_eq_explicit {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n) (ℓ : Option (Fin n)) :
    simplexHessianUnif f x₀ S (minimalDirMatrix S ℓ) =
      (Sᵀ)⁻¹ * quadInterpHatHess f x₀ S ℓ * S⁻¹ := by
  rw [simplexHessianUnif_minimalDirMatrix_eq_quadInterpHess f x₀ hS ℓ,
    quadInterpHess_gshSampleSet_minimalDirMatrix f x₀ hS ℓ]

end ExplicitQuadInterpFormulas

end Papers.arxiv_2304_03222
