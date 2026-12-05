module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import Papers.arxiv_2312_11253.Defs

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Central Path, Frobenius Neighborhood, and Zhang Symmetrization

Formalizes the central path, Frobenius neighborhood, unsymmetrized Newton system, Zhang
symmetrization, and Monteiro–Zhang search directions from Section 2.1 (`\label{s:CentralPath}`,
lines 394–496) of Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`),
*Quantum Computing Inspired Iterative Refinement for Semidefinite Optimization*.

## Main declarations

- **Positive-definite square-root helpers**: `trace_mul_pos_of_posDef`, `posDef_cfcSqrt_props`.
- **Central path and Frobenius neighborhood**: `IsSdoCentralPath`,
  `trace_mul_eq_of_isSdoCentralPath`, `pos_of_isSdoCentralPath`, `isSdoCentralPath_unique`,
  `sdoCentralityMatrix`, `isSymm_sdoCentralityMatrix`,
  `sdoCentralityMatrix_eq_zero_of_mul_eq_smul_one`, `IsInFrobeniusNeighborhood`,
  `IsSdoCentralPath.isInFrobeniusNeighborhood`, `matrixFrobNorm_sdoCentralityMatrix_comm`.
- **Unsymmetrized Newton system, Zhang symmetrization, and Monteiro–Zhang directions**:
  `IsUnsymmSdoNewtonStep`, `exists_unsymmSdoNewtonStep_not_isSymm_fin_two`, `zhangTransform`,
  `isSymm_zhangTransform`, `zhangTransform_add`, `zhangTransform_smul`, `zhangTransform_smul_one`,
  `trace_zhangTransform`, `zhangTransform_mul_eq_smul_one_iff`, `IsSymmSdoNewtonStep`,
  `isSymm_deltaS_of_isSymmSdoNewtonStep`, `trace_mul_eq_zero_of_isSymmSdoNewtonStep`,
  `trace_update_mul_of_isSymmSdoNewtonStep`.

## Source correspondence

`sn-article.tex`, Section 2.1:
- `\label{e:CP}`, `\label{e:CP2}` (lines 419–440): central path uniqueness and Frobenius
  neighborhood symmetry.
- `\label{e:KP}` (lines 446–457): unsymmetrized Newton system and non-existence of symmetric
  solutions (`exists_unsymmSdoNewtonStep_not_isSymm_fin_two`).
- `\label{e:tranP}` (lines 459–496): Zhang's Proposition and Monteiro–Zhang search-direction
  orthogonality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Positive-Definite Square-Root Helpers -/

section PosDefHelpers
open scoped MatrixOrder

/-- For positive definite `X` and `S` on a nonempty finite index type, `0 < (X * S).trace`. -/
theorem trace_mul_pos_of_posDef {n : Type*} [Fintype n] [Nonempty n] {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) : 0 < (X * S).trace := by
  classical
  let R : Matrix n n ℝ := CFC.sqrt X
  have hR_unit : IsUnit R := hX.isStrictlyPositive.isUnit_cfcSqrt X
  have hR_star : star R = R := by
    rw [Matrix.star_eq_conjTranspose, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)).isHermitian.eq]
  have hRSR : (R * S * R).PosDef := by
    have hp := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := S) hR_unit).mpr hS
    rwa [hR_star] at hp
  rw [trace_mul_comm X S, ← hX.posSemidef.trace_sqrt_mul_mul_sqrt S]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have he : (Pi.single i (1 : ℝ) : n → ℝ) ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h0 i)
  have hq := (posDef_iff_dotProduct_mulVec.mp hRSR).2 he
  simpa [R, dotProduct, mulVec, Pi.single_apply] using hq

/-- Basic symmetry, square, invertibility, and inverse-factorization properties of `CFC.sqrt X` for
positive definite `X`. -/
theorem posDef_cfcSqrt_props {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}
    (hX : X.PosDef) :
    (CFC.sqrt X).IsSymm ∧ CFC.sqrt X * CFC.sqrt X = X ∧ IsUnit (CFC.sqrt X).det ∧
      ((CFC.sqrt X)⁻¹).IsSymm ∧ X⁻¹ = (CFC.sqrt X)⁻¹ * (CFC.sqrt X)⁻¹ := by
  set Q : Matrix n n ℝ := CFC.sqrt X
  have hQs : Q.IsSymm :=
    isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)).isHermitian
  have hQsq : Q * Q = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hQdet : IsUnit Q.det :=
    (isUnit_iff_isUnit_det Q).mp (hX.isStrictlyPositive.isUnit_cfcSqrt X)
  have hQinv_s : Q⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hQs.eq]
  refine ⟨hQs, hQsq, hQdet, hQinv_s, Matrix.inv_eq_right_inv ?_⟩
  calc X * (Q⁻¹ * Q⁻¹) = Q * (Q * Q⁻¹) * Q⁻¹ := by rw [← hQsq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv Q hQdet, Matrix.mul_one, mul_nonsing_inv Q hQdet]

end PosDefHelpers

/-! ### 2. Central Path Uniqueness and Frobenius Neighborhood -/

section CentralPathAndFrobenius
open scoped MatrixOrder
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- Membership $(X, y, S)$ on the SDO central path at barrier parameter $\mu$:
$X \in \mathcal{P}^\circ$, $(y, S) \in \mathcal{D}^\circ$, and $X S = \mu I$. -/
def IsSdoCentralPath (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (μ : ℝ)
    (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) : Prop :=
  IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧ X * S = μ • (1 : Matrix n n ℝ)

lemma isSdoCentralPath_def (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) (μ : ℝ)
    (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) :
    IsSdoCentralPath A b C μ X y S =
      (IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧
        X * S = μ • (1 : Matrix n n ℝ)) := by rfl

@[simp, grind =] lemma isSdoCentralPath_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {μ : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} :
    IsSdoCentralPath A b C μ X y S ↔
      IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧
        X * S = μ • (1 : Matrix n n ℝ) := by rfl

/-- Along the central path at parameter $\mu$, $\mathrm{tr}(X S) = |n| \mu$. -/
theorem trace_mul_eq_of_isSdoCentralPath {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {μ : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdoCentralPath A b C μ X y S) :
    (X * S).trace = (Fintype.card n : ℝ) * μ := by
  rw [(isSdoCentralPath_iff.mp h).2.2, trace_smul, trace_one, smul_eq_mul, mul_comm]

/-- On any nonempty index type `n`, every central-path point forces `0 < μ`. -/
theorem pos_of_isSdoCentralPath [Nonempty n] {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {μ : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdoCentralPath A b C μ X y S) : 0 < μ := by
  rcases isSdoCentralPath_iff.mp h with ⟨hp, hd, _⟩
  have htr : 0 < (X * S).trace :=
    trace_mul_pos_of_posDef (isSdoPrimalInterior_iff.mp hp).1 (isSdoDualInterior_iff.mp hd).2
  rw [trace_mul_eq_of_isSdoCentralPath h] at htr
  exact pos_of_mul_pos_right htr (Nat.cast_pos.mpr Fintype.card_pos).le

private lemma trace_sub_mul_inv_sub_eq_neg_frob_sq {X₁ X₂ : Matrix n n ℝ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) :
    ((X₁ - X₂) * (X₁⁻¹ - X₂⁻¹)).trace =
      -matrixFrobNorm (CFC.sqrt X₁ * (CFC.sqrt X₂)⁻¹ - (CFC.sqrt X₁)⁻¹ * CFC.sqrt X₂) ^ 2 := by
  obtain ⟨hQ₁s, hQ₁sq, hQ₁det, hQ₁invs, hX₁inv⟩ := posDef_cfcSqrt_props hX₁
  obtain ⟨hQ₂s, hQ₂sq, hQ₂det, hQ₂invs, hX₂inv⟩ := posDef_cfcSqrt_props hX₂
  set Q₁ := CFC.sqrt X₁; set Q₂ := CFC.sqrt X₂
  have hX₁_det : IsUnit X₁.det := (isUnit_iff_isUnit_det X₁).mp hX₁.isUnit
  have hX₂_det : IsUnit X₂.det := (isUnit_iff_isUnit_det X₂).mp hX₂.isUnit
  set M : Matrix n n ℝ := Q₁ * Q₂⁻¹ - Q₁⁻¹ * Q₂
  have hM_sq : matrixFrobNorm M ^ 2 = (Mᵀ * M).trace := by
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      RCLike.re_to_real]
  have hprod : Mᵀ * M = Q₂⁻¹ * X₁ * Q₂⁻¹ - 1 - 1 + Q₂ * X₁⁻¹ * Q₂ := by
    have hMT : Mᵀ = Q₂⁻¹ * Q₁ - Q₂ * Q₁⁻¹ := by
      simp only [M, transpose_sub, transpose_mul, hQ₁s.eq, hQ₂s.eq, hQ₁invs.eq, hQ₂invs.eq]
    rw [hMT]; simp only [M, Matrix.sub_mul, Matrix.mul_sub]
    have t1 : (Q₂⁻¹ * Q₁) * (Q₁ * Q₂⁻¹) = Q₂⁻¹ * X₁ * Q₂⁻¹ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ Q₁, hQ₁sq, ← Matrix.mul_assoc]
    have t2 : (Q₂⁻¹ * Q₁) * (Q₁⁻¹ * Q₂) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ Q₁⁻¹, mul_nonsing_inv Q₁ hQ₁det, Matrix.one_mul,
        nonsing_inv_mul Q₂ hQ₂det]
    have t3 : (Q₂ * Q₁⁻¹) * (Q₁ * Q₂⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₁⁻¹ Q₁, nonsing_inv_mul Q₁ hQ₁det, Matrix.one_mul,
        mul_nonsing_inv Q₂ hQ₂det]
    have t4 : (Q₂ * Q₁⁻¹) * (Q₁⁻¹ * Q₂) = Q₂ * X₁⁻¹ * Q₂ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₁⁻¹ Q₁⁻¹, ← hX₁inv, ← Matrix.mul_assoc]
    rw [t1, t2, t3, t4]; abel
  have htr1 : (Q₂⁻¹ * X₁ * Q₂⁻¹).trace = (X₁ * X₂⁻¹).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm Q₂⁻¹ (X₁ * Q₂⁻¹), Matrix.mul_assoc, ← hX₂inv]
  have htr4 : (Q₂ * X₁⁻¹ * Q₂).trace = (X₂ * X₁⁻¹).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm Q₂ (X₁⁻¹ * Q₂), Matrix.mul_assoc, hQ₂sq,
      trace_mul_comm X₁⁻¹ X₂]
  have hlhs : ((X₁ - X₂) * (X₁⁻¹ - X₂⁻¹)).trace =
      (1 : Matrix n n ℝ).trace - (X₁ * X₂⁻¹).trace - (X₂ * X₁⁻¹).trace +
        (1 : Matrix n n ℝ).trace := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, mul_nonsing_inv X₁ hX₁_det,
      mul_nonsing_inv X₂ hX₂_det, trace_sub]; ring
  rw [hM_sq, hprod, trace_add, trace_sub, trace_sub, htr1, htr4, hlhs]; ring

/-- **Uniqueness of the SDO central path**: under `LinearIndependent ℝ A` and `0 < μ`, any two
central-path triples `(X₁, y₁, S₁)` and `(X₂, y₂, S₂)` coincide. -/
theorem isSdoCentralPath_unique {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ}
    {μ : ℝ} {X₁ X₂ : Matrix n n ℝ} {y₁ y₂ : m → ℝ} {S₁ S₂ : Matrix n n ℝ}
    (hA : LinearIndependent ℝ A) (hμ : 0 < μ)
    (h₁ : IsSdoCentralPath A b C μ X₁ y₁ S₁) (h₂ : IsSdoCentralPath A b C μ X₂ y₂ S₂) :
    X₁ = X₂ ∧ y₁ = y₂ ∧ S₁ = S₂ := by
  rcases isSdoCentralPath_iff.mp h₁ with ⟨hp₁, hd₁, hXS₁⟩
  rcases isSdoCentralPath_iff.mp h₂ with ⟨hp₂, hd₂, hXS₂⟩
  rcases isSdoPrimalInterior_iff.mp hp₁ with ⟨hX₁p, hAx₁⟩
  rcases isSdoPrimalInterior_iff.mp hp₂ with ⟨hX₂p, hAx₂⟩
  rcases isSdoDualInterior_iff.mp hd₁ with ⟨hS₁d, _⟩
  rcases isSdoDualInterior_iff.mp hd₂ with ⟨hS₂d, _⟩
  have inv_eq : ∀ {X S : Matrix n n ℝ}, X.PosDef → X * S = μ • 1 → S = μ • X⁻¹ :=
    fun {X S} hXp hXS ↦ by
      have hd : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hXp.isUnit
      rw [← one_mul S, ← nonsing_inv_mul X hd, Matrix.mul_assoc, hXS, Matrix.mul_smul,
        Matrix.mul_one]
  have hS₁_eq := inv_eq hX₁p hXS₁; have hS₂_eq := inv_eq hX₂p hXS₂
  have hS_sub : S₁ - S₂ = -∑ i : m, (y₁ i - y₂ i) • A i := by
    rw [hS₁d, hS₂d, sdoDualSlack_def, sdoDualSlack_def]; ext j k
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib]; ring
  have horth : ((X₁ - X₂) * (S₁ - S₂)).trace = 0 := by
    rw [trace_mul_comm, hS_sub, Matrix.neg_mul, trace_neg, Matrix.sum_mul, trace_sum,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Matrix.smul_mul, trace_smul, Matrix.mul_sub, trace_sub, hAx₁ i, hAx₂ i, sub_self,
          smul_zero], neg_zero]
  have htr_inv0 : ((X₁ - X₂) * (X₁⁻¹ - X₂⁻¹)).trace = 0 := by
    rw [hS₁_eq, hS₂_eq, ← smul_sub, Matrix.mul_smul, trace_smul, smul_eq_mul] at horth
    exact (mul_eq_zero.mp horth).resolve_left hμ.ne'
  have hQ_eq : CFC.sqrt X₁ * (CFC.sqrt X₂)⁻¹ = (CFC.sqrt X₁)⁻¹ * CFC.sqrt X₂ := by
    have hsq := trace_sub_mul_inv_sub_eq_neg_frob_sq hX₁p hX₂p; rw [htr_inv0] at hsq
    exact sub_eq_zero.mp (matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linarith)))
  obtain ⟨-, hQ₁sq, hQ₁det, -, -⟩ := posDef_cfcSqrt_props hX₁p
  obtain ⟨-, hQ₂sq, hQ₂det, -, -⟩ := posDef_cfcSqrt_props hX₂p
  have hX_eq : X₁ = X₂ := by
    calc X₁ = CFC.sqrt X₁ * CFC.sqrt X₁ * ((CFC.sqrt X₂)⁻¹ * CFC.sqrt X₂) := by
          rw [hQ₁sq, nonsing_inv_mul _ hQ₂det, Matrix.mul_one]
      _ = CFC.sqrt X₁ * (CFC.sqrt X₁ * (CFC.sqrt X₂)⁻¹) * CFC.sqrt X₂ := by
          simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt X₁ * (CFC.sqrt X₁)⁻¹) * (CFC.sqrt X₂ * CFC.sqrt X₂) := by
          rw [hQ_eq]; simp only [Matrix.mul_assoc]
      _ = X₂ := by rw [mul_nonsing_inv _ hQ₁det, Matrix.one_mul, hQ₂sq]
  have hS_eq : S₁ = S₂ := by rw [hS₁_eq, hS₂_eq, hX_eq]
  have hy_eq : y₁ = y₂ := by
    have hsum : ∑ i : m, (y₁ i - y₂ i) • A i = 0 :=
      neg_eq_zero.mp (((sub_eq_zero.mpr hS_eq).symm.trans hS_sub).symm)
    ext i; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hA (y₁ - y₂) hsum i)
  exact ⟨hX_eq, hy_eq, hS_eq⟩

/-- Symmetric centrality matrix $X^{1/2} S X^{1/2} - \mu I$ measuring Frobenius distance to the
central path. -/
noncomputable def sdoCentralityMatrix (X S : Matrix n n ℝ) (μ : ℝ) : Matrix n n ℝ :=
  CFC.sqrt X * S * CFC.sqrt X - μ • (1 : Matrix n n ℝ)

lemma sdoCentralityMatrix_def (X S : Matrix n n ℝ) (μ : ℝ) :
    sdoCentralityMatrix X S μ = CFC.sqrt X * S * CFC.sqrt X - μ • (1 : Matrix n n ℝ) := by rfl

/-- `sdoCentralityMatrix X S μ` is symmetric whenever `S` is symmetric. -/
theorem isSymm_sdoCentralityMatrix (X : Matrix n n ℝ) {S : Matrix n n ℝ} (hS : S.IsSymm)
    (μ : ℝ) : (sdoCentralityMatrix X S μ).IsSymm := by
  have hQ : (CFC.sqrt X).IsSymm :=
    isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)).isHermitian
  rw [sdoCentralityMatrix_def]; refine IsSymm.sub ?_ (isSymm_one.smul μ)
  rw [IsSymm, transpose_mul, transpose_mul, hQ.eq, hS.eq, Matrix.mul_assoc]

/-- When `X.PosDef` and `X * S = μ • 1`, `sdoCentralityMatrix X S μ` vanishes identically. -/
theorem sdoCentralityMatrix_eq_zero_of_mul_eq_smul_one {X S : Matrix n n ℝ} {μ : ℝ}
    (hX : X.PosDef) (hXS : X * S = μ • (1 : Matrix n n ℝ)) :
    sdoCentralityMatrix X S μ = 0 := by
  obtain ⟨-, hQsq, hQdet, -, -⟩ := posDef_cfcSqrt_props hX
  set Q := CFC.sqrt X
  have hQSQ : Q * S * Q = μ • (1 : Matrix n n ℝ) := by
    calc Q * S * Q = Q⁻¹ * ((Q * Q) * S) * Q := by
          rw [← Matrix.mul_assoc Q⁻¹ (Q * Q), ← Matrix.mul_assoc Q⁻¹ Q Q,
            nonsing_inv_mul Q hQdet, Matrix.one_mul]
      _ = Q⁻¹ * (μ • 1) * Q := by rw [hQsq, hXS]
      _ = μ • (1 : Matrix n n ℝ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, nonsing_inv_mul Q hQdet]
  rw [sdoCentralityMatrix_def, hQSQ, sub_self]

/-- Frobenius (narrow) neighborhood $\mathcal{N}_F(\gamma)$ of the SDO central path. -/
def IsInFrobeniusNeighborhood (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ)
    (γ : ℝ) (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) : Prop :=
  IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧
    ∃ μ > 0, (X * S).trace = (Fintype.card n : ℝ) * μ ∧
      matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ

lemma isInFrobeniusNeighborhood_def (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ)
    (γ : ℝ) (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) :
    IsInFrobeniusNeighborhood A b C γ X y S =
      (IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧
        ∃ μ > 0, (X * S).trace = (Fintype.card n : ℝ) * μ ∧
          matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ) := by rfl

@[simp, grind =] lemma isInFrobeniusNeighborhood_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {γ : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} :
    IsInFrobeniusNeighborhood A b C γ X y S ↔
      IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧
        ∃ μ > 0, (X * S).trace = (Fintype.card n : ℝ) * μ ∧
          matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ := by rfl

/-- Every central-path point with `0 < μ` belongs to `IsInFrobeniusNeighborhood A b C γ` for
`0 ≤ γ`. -/
theorem IsSdoCentralPath.isInFrobeniusNeighborhood {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {μ γ : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdoCentralPath A b C μ X y S) (hμ : 0 < μ) (hγ : 0 ≤ γ) :
    IsInFrobeniusNeighborhood A b C γ X y S := by
  rcases isSdoCentralPath_iff.mp h with ⟨hp, hd, hXS⟩
  refine isInFrobeniusNeighborhood_iff.mpr ⟨hp, hd, μ, hμ, trace_mul_eq_of_isSdoCentralPath h, ?_⟩
  rw [sdoCentralityMatrix_eq_zero_of_mul_eq_smul_one (isSdoPrimalInterior_iff.mp hp).1 hXS,
    matrixFrobNorm_zero]
  exact mul_nonneg hγ hμ.le

/-- **Primal–dual symmetry invariance of the Frobenius centrality measure**: for positive definite
`X` and `S`, $\|S^{1/2} X S^{1/2} - \mu I\|_F = \|X^{1/2} S X^{1/2} - \mu I\|_F$. -/
theorem matrixFrobNorm_sdoCentralityMatrix_comm {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) (μ : ℝ) :
    matrixFrobNorm (CFC.sqrt S * X * CFC.sqrt S - μ • (1 : Matrix n n ℝ)) =
      matrixFrobNorm (sdoCentralityMatrix X S μ) := by
  have hXs : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hSs : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  change matrixFrobNorm (sdoCentralityMatrix S X μ) = matrixFrobNorm (sdoCentralityMatrix X S μ)
  rw [← sq_eq_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)]
  have hsq : ∀ {A B : Matrix n n ℝ}, A.PosSemidef → B.IsSymm →
      matrixFrobNorm (sdoCentralityMatrix A B μ) ^ 2 =
        (A * B * (A * B)).trace - 2 * μ * (A * B).trace +
          μ ^ 2 * (1 : Matrix n n ℝ).trace := by
    intro A B hAp hBs
    have hQQ : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hAp.nonneg
    have hCsymm : (sdoCentralityMatrix A B μ).IsSymm := isSymm_sdoCentralityMatrix A hBs μ
    have htr1 : (CFC.sqrt A * B * CFC.sqrt A).trace = (A * B).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm (CFC.sqrt A) (B * CFC.sqrt A),
        Matrix.mul_assoc B (CFC.sqrt A) (CFC.sqrt A), hQQ, trace_mul_comm B A]
    have htr2 : ((CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A * B * CFC.sqrt A)).trace =
        (A * B * (A * B)).trace := by
      have hmid : (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A * B * CFC.sqrt A) =
          CFC.sqrt A * (B * A * B * CFC.sqrt A) := by
        calc (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A * B * CFC.sqrt A)
          _ = CFC.sqrt A * B * (CFC.sqrt A * CFC.sqrt A) * B * CFC.sqrt A := by
              simp only [Matrix.mul_assoc]
          _ = CFC.sqrt A * (B * A * B * CFC.sqrt A) := by rw [hQQ]; simp only [Matrix.mul_assoc]
      rw [hmid, trace_mul_comm (CFC.sqrt A) (B * A * B * CFC.sqrt A),
        Matrix.mul_assoc (B * A * B) (CFC.sqrt A) (CFC.sqrt A), hQQ]
      calc (B * A * B * A).trace = (B * (A * B * A)).trace := by simp only [Matrix.mul_assoc]
        _ = (A * B * (A * B)).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      RCLike.re_to_real, hCsymm.eq, sdoCentralityMatrix_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul]; rw [htr1, htr2]; ring
  rw [hsq hS.posSemidef hXs, hsq hX.posSemidef hSs, trace_mul_comm S X]
  have hquad : (S * X * (S * X)).trace = (X * S * (X * S)).trace := by
    calc (S * X * (S * X)).trace = (S * (X * S * X)).trace := by simp only [Matrix.mul_assoc]
      _ = (X * S * (X * S)).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [hquad]

end CentralPathAndFrobenius

/-! ### 3. Unsymmetrized Newton System, Zhang Symmetrization, and Monteiro–Zhang Directions -/

section NewtonAndSymmetrization

section UnsymmNewton
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- The unsymmetrized SDO Newton linear system: $\mathrm{tr}(A_i \Delta X) = 0$,
$\sum_{i \in m} \Delta y_i A_i + \Delta S = 0$, and $\Delta X S + X \Delta S = \mu I - X S$. -/
def IsUnsymmSdoNewtonStep (A : m → Matrix n n ℝ) (X S : Matrix n n ℝ) (μ : ℝ)
    (ΔX : Matrix n n ℝ) (Δy : m → ℝ) (ΔS : Matrix n n ℝ) : Prop :=
  (∀ i : m, (A i * ΔX).trace = 0) ∧ (∑ i : m, Δy i • A i) + ΔS = 0 ∧
    ΔX * S + X * ΔS = μ • (1 : Matrix n n ℝ) - X * S

lemma isUnsymmSdoNewtonStep_def (A : m → Matrix n n ℝ) (X S : Matrix n n ℝ) (μ : ℝ)
    (ΔX : Matrix n n ℝ) (Δy : m → ℝ) (ΔS : Matrix n n ℝ) :
    IsUnsymmSdoNewtonStep A X S μ ΔX Δy ΔS =
      ((∀ i : m, (A i * ΔX).trace = 0) ∧ (∑ i : m, Δy i • A i) + ΔS = 0 ∧
        ΔX * S + X * ΔS = μ • (1 : Matrix n n ℝ) - X * S) := by rfl

@[simp, grind =] lemma isUnsymmSdoNewtonStep_iff {A : m → Matrix n n ℝ} {X S : Matrix n n ℝ}
    {μ : ℝ} {ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ} :
    IsUnsymmSdoNewtonStep A X S μ ΔX Δy ΔS ↔
      (∀ i : m, (A i * ΔX).trace = 0) ∧ (∑ i : m, Δy i • A i) + ΔS = 0 ∧
        ΔX * S + X * ΔS = μ • (1 : Matrix n n ℝ) - X * S := by rfl

end UnsymmNewton

/-- **Non-symmetry of the unsymmetrized SDO Newton step**: there exists a concrete `Fin 2`
strictly feasible SDO instance `(A, b, C, X, y, S, μ)` (`0 < μ`) admitting an unsymmetrized
Newton step `(ΔX, Δy, ΔS)` with `¬ ΔX.IsSymm`, and admitting no symmetric primal step `ΔX'`
whatsoever. -/
theorem exists_unsymmSdoNewtonStep_not_isSymm_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ)
      (C X S : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 1 → ℝ) (μ : ℝ)
      (ΔX : Matrix (Fin 2) (Fin 2) ℝ) (Δy : Fin 1 → ℝ) (ΔS : Matrix (Fin 2) (Fin 2) ℝ),
      0 < μ ∧ IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧
      IsUnsymmSdoNewtonStep A X S μ ΔX Δy ΔS ∧ ¬ ΔX.IsSymm ∧
      ∀ ΔX' Δy' ΔS', IsUnsymmSdoNewtonStep A X S μ ΔX' Δy' ΔS' → ¬ ΔX'.IsSymm := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 4
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ if i = 0 then 1 else 2
  let Δy : Fin 1 → ℝ := fun _ ↦ 1 / 3
  let ΔS : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 3 : ℝ) • 1
  let ΔX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 / 3 else if i = 0 ∧ j = 1 then -5 / 6 else -2 / 3
  have hX_pd : X.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) fun v hv ↦ ?_
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h0; exact hv (funext fun i ↦ by fin_cases i <;> simp [h0])
    have hquad : star v ⬝ᵥ (X *ᵥ v) = 2 * v 0 ^ 2 + 2 * v 0 * v 1 + 2 * v 1 ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, X, of_apply, Fin.isValue]
      norm_num; ring
    rw [hquad]
    rcases hv01 with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hS_pd : S.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hprim : IsSdoPrimalInterior A b X :=
    isSdoPrimalInterior_iff.mpr ⟨hX_pd, fun i ↦ by fin_cases i; simp [A, b, X, trace]; norm_num⟩
  have hdual : IsSdoDualInterior A S 0 S := isSdoDualInterior_iff.mpr ⟨by simp, hS_pd⟩
  have hstep : IsUnsymmSdoNewtonStep A X S 2 ΔX Δy ΔS := by
    refine isUnsymmSdoNewtonStep_iff.mpr ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i; simp [A, ΔX, trace]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Δy, ΔS] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [X, S, ΔX, ΔS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hns : ¬ ΔX.IsSymm := fun hs ↦ by
    have h01 : ΔX 1 0 = ΔX 0 1 := congrFun (congrFun hs 0) 1
    norm_num [ΔX] at h01
  refine ⟨A, b, S, X, S, 0, 2, ΔX, Δy, ΔS, zero_lt_two, hprim, hdual, hstep, hns,
    fun ΔX' Δy' ΔS' h' hsymm ↦ ?_⟩
  rcases isUnsymmSdoNewtonStep_iff.mp h' with ⟨hAx', hΔS', heq'⟩
  have hS'01 : ΔS' 0 1 = 0 := by simpa [A] using congrFun (congrFun hΔS' 0) 1
  have hS'10 : ΔS' 1 0 = 0 := by simpa [A] using congrFun (congrFun hΔS' 1) 0
  have hS'diag : ΔS' 0 0 = ΔS' 1 1 := by
    have h0 := congrFun (congrFun hΔS' 0) 0
    have h1 := congrFun (congrFun hΔS' 1) 1
    simp [A] at h0 h1; linarith
  have he00 := congrFun (congrFun heq' 0) 0
  have he11 := congrFun (congrFun heq' 1) 1
  have he01 := congrFun (congrFun heq' 0) 1
  have he10 := congrFun (congrFun heq' 1) 0
  have htr := hAx' 0
  have hsym01 : ΔX' 1 0 = ΔX' 0 1 := congrFun (congrFun hsymm 0) 1
  simp only [A, Matrix.one_mul, trace, diag_apply, Fin.sum_univ_two, Fin.isValue] at htr
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, X, S,
    diagonal_apply, of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    zero_ne_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hS'01, hS'10]
    at he00 he11 he01 he10
  linarith

section ZhangTransform
open scoped MatrixOrder
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- Zhang's linear symmetrization transformation
$H_P(M) = \frac{1}{2}(P M P^{-1} + P^{-\top} M^\top P^\top)$. -/
noncomputable def zhangTransform (P M : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (P * M * P⁻¹ + P⁻¹ᵀ * Mᵀ * Pᵀ)

lemma zhangTransform_def (P M : Matrix n n ℝ) :
    zhangTransform P M = (1 / 2 : ℝ) • (P * M * P⁻¹ + P⁻¹ᵀ * Mᵀ * Pᵀ) := by rfl

/-- `zhangTransform P M` is unconditionally symmetric. -/
theorem isSymm_zhangTransform (P M : Matrix n n ℝ) : (zhangTransform P M).IsSymm := by
  have htrans : (P * M * P⁻¹)ᵀ = P⁻¹ᵀ * Mᵀ * Pᵀ := by
    rw [transpose_mul, transpose_mul, Matrix.mul_assoc]
  rw [IsSymm, zhangTransform_def, ← htrans, transpose_smul, transpose_add, transpose_transpose,
    add_comm]

/-- Additivity of `zhangTransform P` in `M`. -/
theorem zhangTransform_add (P M₁ M₂ : Matrix n n ℝ) :
    zhangTransform P (M₁ + M₂) = zhangTransform P M₁ + zhangTransform P M₂ := by
  simp only [zhangTransform_def, Matrix.mul_add, Matrix.add_mul, transpose_add, smul_add]; abel

/-- Real scalar homogeneity of `zhangTransform P` in `M`. -/
theorem zhangTransform_smul (P : Matrix n n ℝ) (c : ℝ) (M : Matrix n n ℝ) :
    zhangTransform P (c • M) = c • zhangTransform P M := by
  simp only [zhangTransform_def, Matrix.mul_smul, Matrix.smul_mul, transpose_smul, ← smul_add,
    smul_comm (1 / 2 : ℝ) c]

/-- For nonsingular `P`, `zhangTransform P (μ • 1) = μ • 1`. -/
theorem zhangTransform_smul_one {P : Matrix n n ℝ} (hP : IsUnit P) (μ : ℝ) :
    zhangTransform P (μ • (1 : Matrix n n ℝ)) = μ • (1 : Matrix n n ℝ) := by
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP)
  have hPPt : P⁻¹ᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPP, transpose_one]
  rw [zhangTransform_smul, zhangTransform_def, Matrix.mul_one, transpose_one, Matrix.mul_one,
    hPP, hPPt, ← two_smul ℝ (1 : Matrix n n ℝ), smul_smul, smul_smul]; congr 1; ring

/-- For nonsingular `P`, `zhangTransform P M` preserves matrix trace. -/
theorem trace_zhangTransform {P : Matrix n n ℝ} (hP : IsUnit P) (M : Matrix n n ℝ) :
    (zhangTransform P M).trace = M.trace := by
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have htr1 : (P * M * P⁻¹).trace = M.trace := by
    rw [Matrix.mul_assoc, trace_mul_comm P (M * P⁻¹), Matrix.mul_assoc,
      nonsing_inv_mul P hdet, Matrix.mul_one]
  have htr2 : (P⁻¹ᵀ * Mᵀ * Pᵀ).trace = M.trace := by
    rw [← (by rw [transpose_mul, transpose_mul, Matrix.mul_assoc] :
      (P * M * P⁻¹)ᵀ = P⁻¹ᵀ * Mᵀ * Pᵀ), trace_transpose, htr1]
  rw [zhangTransform_def, trace_smul, trace_add, htr1, htr2, smul_eq_mul]; ring

/-- **Zhang's Proposition (1998)**: for positive definite `X`, positive definite `S`, and
nonsingular `P`, $H_P(X S) = \mu I$ holds if and only if $X S = \mu I$. -/
theorem zhangTransform_mul_eq_smul_one_iff {P X S : Matrix n n ℝ} {μ : ℝ}
    (hX : X.PosDef) (hS : S.PosDef) (hP : IsUnit P) :
    zhangTransform P (X * S) = μ • (1 : Matrix n n ℝ) ↔ X * S = μ • (1 : Matrix n n ℝ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zhangTransform_smul_one hP]⟩
  obtain ⟨_, hQ_sq, hQ_det, _, _⟩ := posDef_cfcSqrt_props hX
  set Q : Matrix n n ℝ := CFC.sqrt X; set U : Matrix n n ℝ := P * Q
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hU_det : IsUnit U.det := by rw [det_mul]; exact hP_det.mul hQ_det
  have hU_inv : U⁻¹ = Q⁻¹ * P⁻¹ := Matrix.inv_eq_right_inv <| by
    calc (P * Q) * (Q⁻¹ * P⁻¹) = P * (Q * Q⁻¹) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv Q hQ_det, Matrix.mul_one, mul_nonsing_inv P hP_det]
  set H : Matrix n n ℝ := Q * S * Q - μ • (1 : Matrix n n ℝ)
  have hH_symm : H.IsSymm := isSymm_sdoCentralityMatrix X hS_symm μ
  have hUH_t : (U * H)ᵀ = H * Uᵀ := by rw [transpose_mul (M := U) (N := H), hH_symm.eq]
  set K : Matrix n n ℝ := P * (X * S - μ • (1 : Matrix n n ℝ)) * P⁻¹
  have hK_eq : K = U * H * U⁻¹ := by
    rw [hU_inv]
    simp only [U, H, K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    congr 1
    · calc P * (X * S) * P⁻¹ = P * (Q * Q * S * (Q * Q⁻¹)) * P⁻¹ := by
            rw [hQ_sq, mul_nonsing_inv Q hQ_det, Matrix.mul_one]
        _ = P * Q * (Q * S * Q) * (Q⁻¹ * P⁻¹) := by simp only [Matrix.mul_assoc]
    · congr 1
      calc P * P⁻¹ = P * (Q * Q⁻¹) * P⁻¹ := by rw [mul_nonsing_inv Q hQ_det, Matrix.mul_one]
        _ = P * Q * (Q⁻¹ * P⁻¹) := by simp only [Matrix.mul_assoc]
  have hK_skew : K + Kᵀ = 0 := by
    have hz : zhangTransform P (X * S - μ • (1 : Matrix n n ℝ)) = 0 := by
      rw [show X * S - μ • (1 : Matrix n n ℝ) = X * S + (-μ) • 1 by rw [neg_smul, sub_eq_add_neg],
        zhangTransform_add, zhangTransform_smul_one hP, h, neg_smul, add_neg_cancel]
    rw [zhangTransform_def, ← (by simp only [K, transpose_mul, Matrix.mul_assoc] :
      Kᵀ = P⁻¹ᵀ * (X * S - μ • 1)ᵀ * Pᵀ)] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hKT_eq : Kᵀ = U⁻¹ᵀ * H * Uᵀ := by
    rw [hK_eq, transpose_mul (M := U * H) (N := U⁻¹), hUH_t, Matrix.mul_assoc]
  have hquad0 : Uᵀ * K * (U * H) + Uᵀ * Kᵀ * (U * H) = 0 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hK_skew, Matrix.mul_zero, Matrix.zero_mul]
  rw [hKT_eq, hK_eq] at hquad0
  have ht1 : Uᵀ * (U * H * U⁻¹) * (U * H) = Uᵀ * U * H * H := by
    calc Uᵀ * (U * H * U⁻¹) * (U * H)
      _ = Uᵀ * U * H * (U⁻¹ * U) * H := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * U * H * H := by rw [nonsing_inv_mul U hU_det, Matrix.mul_one]
  have ht2 : Uᵀ * (U⁻¹ᵀ * H * Uᵀ) * (U * H) = (U * H)ᵀ * (U * H) := by
    have hUU : Uᵀ * U⁻¹ᵀ = 1 := by
      rw [← transpose_mul (M := U⁻¹) (N := U), nonsing_inv_mul U hU_det, transpose_one]
    calc Uᵀ * (U⁻¹ᵀ * H * Uᵀ) * (U * H) = (Uᵀ * U⁻¹ᵀ) * H * Uᵀ * U * H := by
          simp only [Matrix.mul_assoc]
      _ = (U * H)ᵀ * (U * H) := by rw [hUU, Matrix.one_mul, hUH_t]; simp only [Matrix.mul_assoc]
  rw [ht1, ht2] at hquad0
  have htr_eq : (Uᵀ * U * H * H).trace = ((U * H)ᵀ * (U * H)).trace := by
    calc (Uᵀ * U * H * H).trace = (Uᵀ * (U * H * H)).trace := by simp only [Matrix.mul_assoc]
      _ = (U * H * (H * Uᵀ)).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ((U * H)ᵀ * (U * H)).trace := by rw [← hUH_t, trace_mul_comm]
  have htr0 : ((U * H)ᵀ * (U * H)).trace = 0 := by
    have htr_sum : (Uᵀ * U * H * H + (U * H)ᵀ * (U * H)).trace = 0 := by rw [hquad0, trace_zero]
    rw [trace_add, htr_eq] at htr_sum; linarith
  have hUH0 : U * H = 0 := matrixFrobNorm_eq_zero_iff.mp <| sq_eq_zero_iff.mp <| by
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      RCLike.re_to_real, htr0]
  have hH0 : H = 0 := by
    rw [← Matrix.one_mul H, ← nonsing_inv_mul U hU_det, Matrix.mul_assoc, hUH0, Matrix.mul_zero]
  have hK0 : K = 0 := by rw [hK_eq, hH0, Matrix.mul_zero, Matrix.zero_mul]
  refine sub_eq_zero.mp ?_
  calc X * S - μ • (1 : Matrix n n ℝ)
    _ = (P⁻¹ * P) * (X * S - μ • (1 : Matrix n n ℝ)) * (P⁻¹ * P) := by
        rw [nonsing_inv_mul P hP_det, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by
        simp only [Matrix.mul_assoc] at *
        rw [show P⁻¹ * (P * ((X * S - μ • 1) * (P⁻¹ * P))) = P⁻¹ * K * P by
          simp only [K, Matrix.mul_assoc], hK0, Matrix.mul_zero, Matrix.zero_mul]

/-- Symmetrized Monteiro–Zhang SDO Newton linear system. -/
def IsSymmSdoNewtonStep (A : m → Matrix n n ℝ) (P X S : Matrix n n ℝ) (σ μ : ℝ)
    (ΔX : Matrix n n ℝ) (Δy : m → ℝ) (ΔS : Matrix n n ℝ) : Prop :=
  ΔX.IsSymm ∧ (∀ i : m, (A i * ΔX).trace = 0) ∧ (∑ i : m, Δy i • A i) + ΔS = 0 ∧
    zhangTransform P (X * ΔS + ΔX * S) = (σ * μ) • (1 : Matrix n n ℝ) - zhangTransform P (X * S)

lemma isSymmSdoNewtonStep_def (A : m → Matrix n n ℝ) (P X S : Matrix n n ℝ) (σ μ : ℝ)
    (ΔX : Matrix n n ℝ) (Δy : m → ℝ) (ΔS : Matrix n n ℝ) :
    IsSymmSdoNewtonStep A P X S σ μ ΔX Δy ΔS =
      (ΔX.IsSymm ∧ (∀ i : m, (A i * ΔX).trace = 0) ∧ (∑ i : m, Δy i • A i) + ΔS = 0 ∧
        zhangTransform P (X * ΔS + ΔX * S) =
          (σ * μ) • (1 : Matrix n n ℝ) - zhangTransform P (X * S)) := by rfl

@[simp, grind =] lemma isSymmSdoNewtonStep_iff {A : m → Matrix n n ℝ} {P X S : Matrix n n ℝ}
    {σ μ : ℝ} {ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ} :
    IsSymmSdoNewtonStep A P X S σ μ ΔX Δy ΔS ↔
      ΔX.IsSymm ∧ (∀ i : m, (A i * ΔX).trace = 0) ∧ (∑ i : m, Δy i • A i) + ΔS = 0 ∧
        zhangTransform P (X * ΔS + ΔX * S) =
          (σ * μ) • (1 : Matrix n n ℝ) - zhangTransform P (X * S) := by rfl

/-- Whenever every `A i` is symmetric, the dual step `ΔS` of any `IsSymmSdoNewtonStep` is
symmetric. -/
theorem isSymm_deltaS_of_isSymmSdoNewtonStep {A : m → Matrix n n ℝ} {P X S : Matrix n n ℝ}
    {σ μ : ℝ} {ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (h : IsSymmSdoNewtonStep A P X S σ μ ΔX Δy ΔS) : ΔS.IsSymm := by
  rw [eq_neg_of_add_eq_zero_right (isSymmSdoNewtonStep_iff.mp h).2.2.1]; refine IsSymm.neg ?_
  rw [IsSymm, transpose_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_smul, (hA i).eq]

/-- **Search-direction trace orthogonality**: every Monteiro–Zhang Newton step satisfies
$\mathrm{tr}(\Delta X \Delta S) = 0$. -/
theorem trace_mul_eq_zero_of_isSymmSdoNewtonStep {A : m → Matrix n n ℝ}
    {P X S : Matrix n n ℝ} {σ μ : ℝ} {ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ}
    (h : IsSymmSdoNewtonStep A P X S σ μ ΔX Δy ΔS) : (ΔX * ΔS).trace = 0 := by
  rcases isSymmSdoNewtonStep_iff.mp h with ⟨_, hAx, hΔS, _⟩
  rw [trace_mul_comm, eq_neg_of_add_eq_zero_right hΔS, Matrix.neg_mul, trace_neg,
    Matrix.sum_mul, trace_sum, Finset.sum_eq_zero fun i _ ↦ by
      rw [Matrix.smul_mul, trace_smul, hAx i, smul_zero], neg_zero]

/-- Exact complementarity reduction along a Monteiro–Zhang step: when `IsUnit P` and
`(X * S).trace = |n| * μ`, any step size `α` yields
`((X + α • ΔX) * (S + α • ΔS)).trace = (1 - α * (1 - σ)) * (X * S).trace`. -/
theorem trace_update_mul_of_isSymmSdoNewtonStep {A : m → Matrix n n ℝ}
    {P X S : Matrix n n ℝ} {σ μ α : ℝ} {ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ}
    (hP : IsUnit P) (hμ : (X * S).trace = (Fintype.card n : ℝ) * μ)
    (h : IsSymmSdoNewtonStep A P X S σ μ ΔX Δy ΔS) :
    ((X + α • ΔX) * (S + α • ΔS)).trace = (1 - α * (1 - σ)) * (X * S).trace := by
  have hlin : (X * ΔS + ΔX * S).trace = (σ - 1) * (X * S).trace := by
    have htr := congrArg Matrix.trace (isSymmSdoNewtonStep_iff.mp h).2.2.2
    rw [trace_zhangTransform hP, trace_sub, trace_smul, trace_one, smul_eq_mul,
      trace_zhangTransform hP, hμ] at htr
    rw [htr, hμ]; ring
  have horth : (ΔX * ΔS).trace = 0 := trace_mul_eq_zero_of_isSymmSdoNewtonStep h
  have hexp : (X + α • ΔX) * (S + α • ΔS) =
      X * S + α • (X * ΔS + ΔX * S) + (α * α) • (ΔX * ΔS) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul]; abel
  rw [hexp, trace_add, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, hlin, horth]
  ring

end ZhangTransform

end NewtonAndSymmetrization

end Papers.arxiv_2312_11253
