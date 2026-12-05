module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaerdan Shataer, Amos S. Lawless, Nancy K.
   Nichols, "The Conditioning of Hybrid Variational Data Assimilation", arXiv:2306.11869,
   https://arxiv.org/abs/2306.11869. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.HessianConditioning
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConditionBound
public import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Inequalities and Condition Number Bounds for Symmetric Matrices

Extreme eigenvalues, spectral condition numbers, Rayleigh quotient characterizations, Weyl's
additive eigenvalue bounds, Wang--Zhang product eigenvalue bounds, and rectangular congruence bounds
for real symmetric matrices on canonical `PaperLib` and `TauCeti` carriers
(`Matrix.IsHermitian.maxEigenvalue`, `Matrix.IsHermitian.minEigenvalue`, `Matrix.l2CondNumber`,
and `CFC.sqrt`).

## Main declarations

* Condition number and extreme eigenvalues: `condNumber_eq_div`, `one_le_condNumber`,
  `condNumber_pos`, `condNumber_smul_of_pos`, `condNumber_inv`,
  `condNumber_one_add_of_minEigenvalue_eq_zero`, `maxEigenvalue_inv`, `minEigenvalue_inv`,
  `minEigenvalue_eq_zero_of_rank_lt`, `minEigenvalue_eq_zero_of_not_injective`.
* Rayleigh quotient bounds and attainment: `dotProduct_mulVec_le_maxEigenvalue`,
  `minEigenvalue_mul_dotProduct_le`, `exists_unit_vec_maxEigenvalue`,
  `exists_unit_vec_minEigenvalue`, `maxEigenvalue_le_of_forall`, `le_minEigenvalue_of_forall`.
* Weyl additive inequalities: `weyl_eigenvalues₀_bounds`, `weyl_maxEigenvalue_le`,
  `weyl_le_maxEigenvalue`, `weyl_minEigenvalue_ge`, `weyl_le_minEigenvalue`.
* Wang--Zhang product and rectangular congruence bounds: `wangZhang_maxEigenvalue_le`,
  `wangZhang_le_maxEigenvalue`, `maxEigenvalue_transpose_mul_mul_eq`,
  `maxEigenvalue_transpose_mul_mul_le`, `maxEigenvalue_transpose_mul_mul_ge`.

## Source correspondence

Formalizes Section 3.1 of Shaerdan Shataer, Amos S. Lawless, and Nancy K. Nichols,
*"The Conditioning of Hybrid Variational Data Assimilation"* (`arXiv:2306.11869v1`): Section 3.1
condition-number definition (`condNumber_*`), Theorem 1 (`\label{thm ineq sum}`,
Eq. `(\ref{ineq sum})`: `weyl_*`), and Theorem 2 (`\label{thm ineq product}`,
Eq. `(\ref{ineq product})`: `wangZhang_*`, `maxEigenvalue_transpose_mul_mul_*`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_11869

open Matrix

section ConditionAndExtremeEigenvalues

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- The smallest eigenvalue of a symmetric positive definite matrix is strictly positive. -/
theorem minEigenvalue_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos

/-- The largest eigenvalue of a symmetric positive definite matrix is strictly positive. -/
theorem maxEigenvalue_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    0 < hA.isHermitian.maxEigenvalue :=
  hA.minEigenvalue_pos.trans_le hA.isHermitian.minEigenvalue_le_maxEigenvalue

/-- The smallest eigenvalue of a symmetric positive semidefinite matrix is nonnegative. -/
theorem minEigenvalue_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 ≤ hA.isHermitian.minEigenvalue :=
  hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA

/-- The largest eigenvalue of a symmetric positive semidefinite matrix is nonnegative. -/
theorem maxEigenvalue_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 ≤ hA.isHermitian.maxEigenvalue :=
  (minEigenvalue_nonneg hA).trans hA.isHermitian.minEigenvalue_le_maxEigenvalue

/-- Scaling a symmetric matrix by `c ≥ 0` scales its largest eigenvalue by `c`. -/
theorem maxEigenvalue_smul_of_nonneg {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) (hcA : (c • A).IsHermitian := hA.smul (star_trivial c)) :
    hcA.maxEigenvalue = c * hA.maxEigenvalue := by
  simpa using hA.maxEigenvalue_smul_of_nonneg hc

/-- Scaling a symmetric matrix by `c ≥ 0` scales its smallest eigenvalue by `c`. -/
theorem minEigenvalue_smul_of_nonneg {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) (hcA : (c • A).IsHermitian := hA.smul (star_trivial c)) :
    hcA.minEigenvalue = c * hA.minEigenvalue := by
  simpa using hA.minEigenvalue_smul_of_nonneg hc

/-- The spectral condition number of a symmetric positive definite matrix equals `λ₁(A) / λₙ(A)`. -/
theorem condNumber_eq_div {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.l2CondNumber = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue :=
  hA.l2CondNumber_eq_div_eigenvalues

/-- The spectral condition number of any symmetric positive definite matrix is at least `1`. -/
theorem one_le_condNumber {A : Matrix ι ι ℝ} (hA : A.PosDef) : 1 ≤ A.l2CondNumber :=
  hA.one_le_l2CondNumber

/-- The spectral condition number of any symmetric positive definite matrix is positive. -/
theorem condNumber_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < A.l2CondNumber :=
  zero_lt_one.trans_le (one_le_condNumber hA)

omit [Nonempty ι] in
/-- Positive scalar multiples leave the spectral condition number invariant. -/
theorem condNumber_smul_of_pos {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) :
    (c • A).l2CondNumber = A.l2CondNumber := Matrix.l2CondNumber_smul_of_ne_zero A hc.ne'

omit [Nonempty ι] in
/-- The spectral condition number of `A⁻¹` equals the spectral condition number of `A`. -/
theorem condNumber_inv {A : Matrix ι ι ℝ} : A⁻¹.l2CondNumber = A.l2CondNumber :=
  Matrix.l2CondNumber_inv A

/-- For symmetric positive semidefinite `M` with `λₙ(M) = 0`, `κ(I + M) = 1 + λ₁(M)`. -/
theorem condNumber_one_add_of_minEigenvalue_eq_zero {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hmin : hM.isHermitian.minEigenvalue = 0) :
    (1 + M).l2CondNumber = 1 + hM.isHermitian.maxEigenvalue :=
  hM.l2CondNumber_one_add_of_minEigenvalue_eq_zero hmin

/-- The largest eigenvalue of `A⁻¹` for symmetric positive definite `A` equals `λₙ(A)⁻¹`. -/
theorem maxEigenvalue_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    hA.inv.isHermitian.maxEigenvalue = hA.isHermitian.minEigenvalue⁻¹ := hA.maxEigenvalue_inv

/-- The smallest eigenvalue of `A⁻¹` for symmetric positive definite `A` equals `λ₁(A)⁻¹`. -/
theorem minEigenvalue_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    hA.inv.isHermitian.minEigenvalue = hA.isHermitian.maxEigenvalue⁻¹ := hA.minEigenvalue_inv

/-- A rank-deficient positive semidefinite matrix (`A.rank < card ι`) has `λₙ(A) = 0`. -/
theorem minEigenvalue_eq_zero_of_rank_lt {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hrank : A.rank < Fintype.card ι) :
    hA.isHermitian.minEigenvalue = 0 := hA.minEigenvalue_eq_zero_of_rank_lt hrank

/-- A positive semidefinite matrix with non-injective `mulVec` has `λₙ(A) = 0`. -/
theorem minEigenvalue_eq_zero_of_not_injective {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hinj : ¬ Function.Injective A.mulVec) :
    hA.isHermitian.minEigenvalue = 0 := hA.minEigenvalue_eq_zero_of_not_injective hinj

end ConditionAndExtremeEigenvalues

section RayleighQuotient

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Rayleigh quotient upper bound: `vᵀ A v ≤ λ₁(A) (vᵀ v)`. -/
theorem dotProduct_mulVec_le_maxEigenvalue {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (v : ι → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ hA.maxEigenvalue * (v ⬝ᵥ v) :=
  hA.dotProduct_le_maxEigenvalue_mul v

/-- Rayleigh quotient lower bound: `λₙ(A) (vᵀ v) ≤ vᵀ A v`. -/
theorem minEigenvalue_mul_dotProduct_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (v : ι → ℝ) : hA.minEigenvalue * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) :=
  hA.minEigenvalue_mul_dotProduct_le v

omit [Nonempty ι] in
private lemma exists_unit_vec_eigenvalue {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    ∃ u : ι → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ (A *ᵥ u) = hA.eigenvalues i := by
  let v : EuclideanSpace ℝ ι := hA.eigenvectorBasis i
  refine ⟨v.ofLp, ?_, ?_⟩
  · have hnorm := congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one i)
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hnorm
    simpa [v] using hnorm
  · simpa [v, star_trivial] using (hA.eigenvalues_eq i).symm

/-- Attainment of `maxEigenvalue` by a unit eigenvector. -/
theorem exists_unit_vec_maxEigenvalue {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ u : ι → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ (A *ᵥ u) = hA.maxEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨u, hu1, huA⟩ := exists_unit_vec_eigenvalue hA i
  exact ⟨u, hu1, huA.trans hi⟩

/-- Attainment of `minEigenvalue` by a unit eigenvector. -/
theorem exists_unit_vec_minEigenvalue {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ u : ι → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ (A *ᵥ u) = hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨u, hu1, huA⟩ := exists_unit_vec_eigenvalue hA i
  exact ⟨u, hu1, huA.trans hi⟩

/-- Any global Rayleigh quotient upper bound `vᵀ A v ≤ c (vᵀ v)` implies `λ₁(A) ≤ c`. -/
theorem maxEigenvalue_le_of_forall {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ v : ι → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ c * (v ⬝ᵥ v)) : hA.maxEigenvalue ≤ c := by
  obtain ⟨u, hu1, huA⟩ := exists_unit_vec_maxEigenvalue hA
  have h := hc u
  rwa [hu1, huA, mul_one] at h

/-- Any global Rayleigh quotient lower bound `c (vᵀ v) ≤ vᵀ A v` implies `c ≤ λₙ(A)`. -/
theorem le_minEigenvalue_of_forall {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) : c ≤ hA.minEigenvalue := by
  obtain ⟨u, hu1, huA⟩ := exists_unit_vec_minEigenvalue hA
  have h := hc u
  rwa [hu1, huA, mul_one] at h

end RayleighQuotient

section WeylInequalities

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Weyl's indexwise eigenvalue bounds for a sum of real symmetric matrices
(`\label{thm ineq sum}`, Eq. `(\ref{ineq sum})`):
`λ_k(A₁) + λₙ(A₂) ≤ λ_k(A₁ + A₂) ≤ λ_k(A₁) + λ₁(A₂)`. -/
theorem weyl_eigenvalues₀_bounds {A₁ A₂ : Matrix ι ι ℝ} (hA₁ : A₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) (k : Fin (Fintype.card ι)) :
    hA₁.eigenvalues₀ k + hA₂.minEigenvalue ≤ (hA₁.add hA₂).eigenvalues₀ k ∧
      (hA₁.add hA₂).eigenvalues₀ k ≤ hA₁.eigenvalues₀ k + hA₂.maxEigenvalue := by
  refine ⟨?_, hA₁.eigenvalues₀_add_le_add_maxEigenvalue hA₂ k⟩
  rw [hA₂.minEigenvalue_eq_eigenvalues₀_last]
  exact hA₁.le_eigenvalues₀_add hA₂ (by dsimp; have := Fintype.card_pos (α := ι); omega)

/-- Weyl's upper bound: `λ₁(A₁ + A₂) ≤ λ₁(A₁) + λ₁(A₂)`. -/
theorem weyl_maxEigenvalue_le {A₁ A₂ : Matrix ι ι ℝ} (hA₁ : A₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) :
    (hA₁.add hA₂).maxEigenvalue ≤ hA₁.maxEigenvalue + hA₂.maxEigenvalue :=
  hA₁.maxEigenvalue_add_le hA₂

/-- Weyl's lower bound on `λ₁`: `max (λ₁(A₁) + λₙ(A₂)) (λₙ(A₁) + λ₁(A₂)) ≤ λ₁(A₁ + A₂)`. -/
theorem weyl_le_maxEigenvalue {A₁ A₂ : Matrix ι ι ℝ} (hA₁ : A₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) :
    max (hA₁.maxEigenvalue + hA₂.minEigenvalue) (hA₁.minEigenvalue + hA₂.maxEigenvalue) ≤
      (hA₁.add hA₂).maxEigenvalue :=
  hA₁.maxEigenvalue_add_ge_max hA₂

/-- Weyl's lower bound: `λₙ(A₁) + λₙ(A₂) ≤ λₙ(A₁ + A₂)`. -/
theorem weyl_minEigenvalue_ge {A₁ A₂ : Matrix ι ι ℝ} (hA₁ : A₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) :
    hA₁.minEigenvalue + hA₂.minEigenvalue ≤ (hA₁.add hA₂).minEigenvalue :=
  hA₁.le_minEigenvalue_add hA₂

/-- Weyl's upper bound on `λₙ`: `λₙ(A₁ + A₂) ≤ min (λₙ(A₁) + λ₁(A₂)) (λ₁(A₁) + λₙ(A₂))`. -/
theorem weyl_le_minEigenvalue {A₁ A₂ : Matrix ι ι ℝ} (hA₁ : A₁.IsHermitian)
    (hA₂ : A₂.IsHermitian) :
    (hA₁.add hA₂).minEigenvalue ≤
      min (hA₁.minEigenvalue + hA₂.maxEigenvalue) (hA₁.maxEigenvalue + hA₂.minEigenvalue) :=
  hA₁.minEigenvalue_add_le_min hA₂

end WeylInequalities

section WangZhangAndCongruence

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Wang--Zhang upper bound:
`λ₁(A₁^{1/2} A₂ A₁^{1/2}) ≤ λ₁(A₁) λ₁(A₂)`. -/
theorem wangZhang_maxEigenvalue_le {A₁ A₂ : Matrix ι ι ℝ} (hA₁ : A₁.PosSemidef)
    (hA₂ : A₂.PosSemidef) :
    (isHermitian_sqrt_mul_mul_sqrt A₁ hA₂.isHermitian).maxEigenvalue ≤
      hA₁.isHermitian.maxEigenvalue * hA₂.isHermitian.maxEigenvalue :=
  hA₁.maxEigenvalue_sqrt_mul_mul_sqrt_le hA₂

/-- Wang--Zhang lower bound:
`max (λ₁(A₁) λₙ(A₂)) (λₙ(A₁) λ₁(A₂)) ≤ λ₁(A₁^{1/2} A₂ A₁^{1/2})`. -/
theorem wangZhang_le_maxEigenvalue {A₁ A₂ : Matrix ι ι ℝ} (hA₁ : A₁.PosSemidef)
    (hA₂ : A₂.PosSemidef) :
    max (hA₁.isHermitian.maxEigenvalue * hA₂.isHermitian.minEigenvalue)
        (hA₁.isHermitian.minEigenvalue * hA₂.isHermitian.maxEigenvalue) ≤
      (isHermitian_sqrt_mul_mul_sqrt A₁ hA₂.isHermitian).maxEigenvalue :=
  hA₁.le_maxEigenvalue_sqrt_mul_mul_sqrt hA₂

/-- Congruence spectral equivalence: `λ₁(Uᵀ K U) = λ₁((U Uᵀ)^{1/2} K (U Uᵀ)^{1/2})`. -/
theorem maxEigenvalue_transpose_mul_mul_eq {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (U : Matrix ι κ ℝ) :
    (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue =
      (isHermitian_sqrt_mul_mul_sqrt (U * Uᴴ) hK.isHermitian).maxEigenvalue :=
  hK.maxEigenvalue_conjTranspose_mul_mul_eq U

/-- Rectangular congruence upper bound: `λ₁(Uᵀ K U) ≤ λ₁(U Uᵀ) λ₁(K)`. -/
theorem maxEigenvalue_transpose_mul_mul_le {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (U : Matrix ι κ ℝ) :
    (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue ≤
      (Matrix.posSemidef_self_mul_conjTranspose U).isHermitian.maxEigenvalue *
        hK.isHermitian.maxEigenvalue :=
  hK.maxEigenvalue_conjTranspose_mul_mul_le U

/-- Rectangular congruence lower bound: `max (λ₁(U Uᵀ) λₙ(K)) (λₙ(U Uᵀ) λ₁(K)) ≤ λ₁(Uᵀ K U)`. -/
theorem maxEigenvalue_transpose_mul_mul_ge {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (U : Matrix ι κ ℝ) :
    max ((Matrix.posSemidef_self_mul_conjTranspose U).isHermitian.maxEigenvalue *
          hK.isHermitian.minEigenvalue)
        ((Matrix.posSemidef_self_mul_conjTranspose U).isHermitian.minEigenvalue *
          hK.isHermitian.maxEigenvalue) ≤
      (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue :=
  hK.maxEigenvalue_conjTranspose_mul_mul_ge U

end WangZhangAndCongruence

end Papers.arxiv_2306_11869
