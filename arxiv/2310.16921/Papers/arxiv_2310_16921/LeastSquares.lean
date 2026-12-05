module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihui Zhu, Joseph M. Lukens, Brian T.
   Kirby, "On the connection between least squares, regularization, and classical shadows",
   arXiv:2310.16921 (v2), https://arxiv.org/abs/2310.16921, DOI:
   https://doi.org/10.22331/q-2024-08-29-1455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2310_16921.Defs
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Least Squares, Lemma 1, and Regularized Least Squares Shadows

Formalization of Section 2.2 (`LS Estimation`) and Section 3.1 (`sec:RLS`) of
Zhihui Zhu, Joseph M. Lukens, and Brian T. Kirby, *On the connection between least squares,
regularization, and classical shadows* (`arXiv:2310.16921v2`, *Quantum* 8, 1455 (2024)).

## Main declarations

- `lsEstimatorOfVec`, `lsEstimator`, `lsShadow`, `mean_lsShadow_eq_lsEstimator`: the minimum-norm
  least-squares (LS) estimator `(A† A)⁺ A†(p̂)` and LS shadow decomposition (`Eqs. 7–10`).
- `ensembleGramOp_lsEstimator`, `norm_sub_ensembleOp_lsEstimator_le`,
  `norm_lsEstimator_le_of_isLeastSquares`, `lsEstimator_eq_of_isInformationallyComplete`:
  normal equation (`Eq. 8`), variational least-squares and minimum-norm optimality (`Eq. 7`),
  and simplification to `(A† A)⁻¹ A†(p̂)` under informational completeness.
- `isHermitian_lsEstimator`, `trace_lsEstimator_eq_one_of_mem_range`,
  `trace_lsEstimator_empiricalFreq_eq_one`: **Lemma 1** (`\label{lemma:1}`), proving that the
  LS estimator is always Hermitian and has trace `1` when normalized `p̂` lies in the range of `A`.
- `rlsGramOpVec`, `rlsGramOp`, `isUnit_rlsGramOpVec`, `isUnit_rlsGramOp`, `rlsGramEquiv`,
  `rlsEstimator`, `rlsShadow`, `mean_rlsShadow_eq_rlsEstimator`: regularized least-squares (RLS)
  operator `A† A + μ I`, its inverse for `0 < μ`, and RLS shadow decomposition (`Eq. 12`).
- `rlsObjective`, `rlsObjective_sub_rlsEstimator`, `rlsEstimator_isLeast_rlsObjective`,
  `isHermitian_rlsEstimator`, `finrank_matVecSpace`, `gramEigenvalues`, `gramEigenvalues_def`,
  `hasEigenvalue_gramEigenvalues`, `exists_gramEigenvalues_eq`, `rlsGramEigenvalues`,
  `rlsGramEigenvalues_def`, `rlsConditionNumber`, `rlsConditionNumber_def`,
  `rlsConditionNumber_anti`, `rlsConditionNumber_strictAnti`, `rlsGramEquiv_symm_ensembleGramOp`,
  `tendsto_rlsEstimator_nhdsWithin_zero`: Tikhonov optimality for `0 < μ`, Hermitianness,
  spectral condition-number monotonicity and strict decrease in `μ`, regularization shrinkage
  identity, and convergence to `lsEstimator` as `μ → 0⁺`.

## Source correspondence

- `\label{eq:ls-problem}`: `norm_sub_ensembleOp_lsEstimator_le`,
  `norm_lsEstimator_le_of_isLeastSquares`.
- `\label{eq:shadow-v1}`: `lsEstimator`, `lsShadow`, `mean_lsShadow_eq_lsEstimator`.
- `\label{lemma:1}`: `isHermitian_lsEstimator`, `trace_lsEstimator_eq_one_of_mem_range`,
  `trace_lsEstimator_empiricalFreq_eq_one`.
- `\label{eq:shadow-v2}`: `rlsEstimator`, `rlsShadow`, `mean_rlsShadow_eq_rlsEstimator`,
  `rlsEstimator_isLeast_rlsObjective`, `rlsConditionNumber_anti`,
  `rlsConditionNumber_strictAnti`, `rlsGramEquiv_symm_ensembleGramOp`.

## Formalization notes

- Eq. (12) in Section 3.1 writes `μ ≥ 0` in `wh ρ = (A† A + μ I)⁻¹ A†(p̂)`, whereas `A† A + μ I`
  is only guaranteed invertible for `μ > 0` (at `μ = 0` in the underdetermined regime `A† A` is
  singular and the regularized minimization has infinitely many solutions). Our RLS theorems
  enforce `0 < μ` (and recover `lsEstimator` in the limit `μ → 0⁺`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Module
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2310_16921

section MoorePenroseAlgebra

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private lemma moorePenroseInverse_smul (T : E →ₗ[ℂ] F) {c : ℂ} (hc : c ≠ 0) :
    (c • T).moorePenroseInverse = c⁻¹ • T.moorePenroseInverse := by
  refine ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp ?_).symm
  have h := T.isMoorePenroseInverse_moorePenroseInverse
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
    have hmul : c * c⁻¹ * c = c := by rw [mul_inv_cancel₀ hc, one_mul]
    rw [hmul, h.apply_apply_apply]
  · refine LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
    have hmul : c⁻¹ * c * c⁻¹ = c⁻¹ := by rw [inv_mul_cancel₀ hc, one_mul]
    rw [hmul, h.apply_apply_apply']
  · have hcomp : (c • T) ∘ₗ (c⁻¹ • T.moorePenroseInverse) = T ∘ₗ T.moorePenroseInverse := by
      refine LinearMap.ext fun y ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
      rw [inv_mul_cancel₀ hc, one_smul]
    rw [hcomp]
    exact h.isSymmetric_comp
  · have hcomp : (c⁻¹ • T.moorePenroseInverse) ∘ₗ (c • T) = T.moorePenroseInverse ∘ₗ T := by
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
      rw [mul_inv_cancel₀ hc, one_smul]
    rw [hcomp]
    exact h.isSymmetric_comp'

private lemma moorePenroseInverse_adjoint_comp_self (T : E →ₗ[ℂ] F) :
    (T.adjoint ∘ₗ T).moorePenroseInverse =
      T.moorePenroseInverse ∘ₗ T.moorePenroseInverse.adjoint := by
  refine ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp ?_).symm
  set P := T.moorePenroseInverse
  have h := T.isMoorePenroseInverse_moorePenroseInverse
  have hTP : P.adjoint ∘ₗ T.adjoint = T ∘ₗ P := by
    rw [← LinearMap.adjoint_comp, h.isSymmetric_comp.adjoint_eq]
  have hPT : T.adjoint ∘ₗ P.adjoint = P ∘ₗ T := by
    rw [← LinearMap.adjoint_comp, h.isSymmetric_comp'.adjoint_eq]
  have hleft : (T.adjoint ∘ₗ T) ∘ₗ (P ∘ₗ P.adjoint) = P ∘ₗ T := by
    calc (T.adjoint ∘ₗ T) ∘ₗ (P ∘ₗ P.adjoint)
        = T.adjoint ∘ₗ (T ∘ₗ P) ∘ₗ P.adjoint := by simp only [LinearMap.comp_assoc]
      _ = (T.adjoint ∘ₗ P.adjoint) ∘ₗ (T.adjoint ∘ₗ P.adjoint) := by
          rw [← hTP]; simp only [LinearMap.comp_assoc]
      _ = (P ∘ₗ T) ∘ₗ (P ∘ₗ T) := by rw [hPT]
      _ = P ∘ₗ (T ∘ₗ P ∘ₗ T) := by simp only [LinearMap.comp_assoc]
      _ = P ∘ₗ T := by rw [h.comp_comp_self]
  have hright : (P ∘ₗ P.adjoint) ∘ₗ (T.adjoint ∘ₗ T) = P ∘ₗ T := by
    calc (P ∘ₗ P.adjoint) ∘ₗ (T.adjoint ∘ₗ T)
        = P ∘ₗ (P.adjoint ∘ₗ T.adjoint) ∘ₗ T := by simp only [LinearMap.comp_assoc]
      _ = P ∘ₗ (T ∘ₗ P) ∘ₗ T := by rw [hTP]
      _ = P ∘ₗ (T ∘ₗ P ∘ₗ T) := by simp only [LinearMap.comp_assoc]
      _ = P ∘ₗ T := by rw [h.comp_comp_self]
  refine ⟨?_, ?_, hleft ▸ h.isSymmetric_comp', hright ▸ h.isSymmetric_comp'⟩
  · calc (T.adjoint ∘ₗ T) ∘ₗ (P ∘ₗ P.adjoint) ∘ₗ (T.adjoint ∘ₗ T)
        = ((T.adjoint ∘ₗ T) ∘ₗ (P ∘ₗ P.adjoint)) ∘ₗ (T.adjoint ∘ₗ T) := by
            simp only [LinearMap.comp_assoc]
      _ = (P ∘ₗ T) ∘ₗ (T.adjoint ∘ₗ T) := by rw [hleft]
      _ = (T.adjoint ∘ₗ P.adjoint) ∘ₗ (T.adjoint ∘ₗ T) := by rw [← hPT]
      _ = T.adjoint ∘ₗ (P.adjoint ∘ₗ T.adjoint) ∘ₗ T := by simp only [LinearMap.comp_assoc]
      _ = T.adjoint ∘ₗ (T ∘ₗ P ∘ₗ T) := by rw [hTP]; simp only [LinearMap.comp_assoc]
      _ = T.adjoint ∘ₗ T := by rw [h.comp_comp_self]
  · calc (P ∘ₗ P.adjoint) ∘ₗ (T.adjoint ∘ₗ T) ∘ₗ (P ∘ₗ P.adjoint)
        = ((P ∘ₗ P.adjoint) ∘ₗ (T.adjoint ∘ₗ T)) ∘ₗ (P ∘ₗ P.adjoint) := by
            simp only [LinearMap.comp_assoc]
      _ = (P ∘ₗ T) ∘ₗ (P ∘ₗ P.adjoint) := by rw [hright]
      _ = (P ∘ₗ T ∘ₗ P) ∘ₗ P.adjoint := by simp only [LinearMap.comp_assoc]
      _ = P ∘ₗ P.adjoint := by rw [h.comp_comp_self']

private lemma moorePenroseInverse_adjoint_comp_self_comp_adjoint (T : E →ₗ[ℂ] F) :
    (T.adjoint ∘ₗ T).moorePenroseInverse ∘ₗ T.adjoint = T.moorePenroseInverse := by
  have h := T.isMoorePenroseInverse_moorePenroseInverse
  have hTP : T.moorePenroseInverse.adjoint ∘ₗ T.adjoint = T ∘ₗ T.moorePenroseInverse := by
    rw [← LinearMap.adjoint_comp, h.isSymmetric_comp.adjoint_eq]
  rw [moorePenroseInverse_adjoint_comp_self, LinearMap.comp_assoc, hTP, h.comp_comp_self']

private lemma adjoint_comp_moorePenroseInverse_self_comp_adjoint (T : E →ₗ[ℂ] F) :
    T.adjoint ∘ₗ (T ∘ₗ T.adjoint).moorePenroseInverse = T.moorePenroseInverse := by
  have h1 := moorePenroseInverse_adjoint_comp_self_comp_adjoint T.adjoint
  rw [LinearMap.adjoint_adjoint] at h1
  have h2 := congrArg LinearMap.adjoint h1
  rw [LinearMap.adjoint_comp] at h2
  have hsym : (T ∘ₗ T.adjoint).moorePenroseInverse.adjoint =
      (T ∘ₗ T.adjoint).moorePenroseInverse := by
    rw [← LinearMap.moorePenroseInverse_adjoint, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  rw [hsym, LinearMap.moorePenroseInverse_adjoint, LinearMap.adjoint_adjoint] at h2
  exact h2

private lemma adjoint_comp_self_comp_moorePenroseInverse (T : E →ₗ[ℂ] F) :
    (T.adjoint ∘ₗ T) ∘ₗ T.moorePenroseInverse = T.adjoint := by
  have h := T.isMoorePenroseInverse_moorePenroseInverse
  have hTP : T.moorePenroseInverse.adjoint ∘ₗ T.adjoint = T ∘ₗ T.moorePenroseInverse := by
    rw [← LinearMap.adjoint_comp, h.isSymmetric_comp.adjoint_eq]
  calc (T.adjoint ∘ₗ T) ∘ₗ T.moorePenroseInverse
      = T.adjoint ∘ₗ (T ∘ₗ T.moorePenroseInverse) := by simp only [LinearMap.comp_assoc]
    _ = T.adjoint ∘ₗ (T.moorePenroseInverse.adjoint ∘ₗ T.adjoint) := by rw [hTP]
    _ = (T ∘ₗ T.moorePenroseInverse ∘ₗ T).adjoint := by
        simp only [LinearMap.adjoint_comp, LinearMap.comp_assoc]
    _ = T.adjoint := by rw [h.comp_comp_self]

end MoorePenroseAlgebra

section ConjugationInvariance

variable {d κ ι : Type*}

/-- Entrywise complex conjugation on `EuclideanSpace ℂ α`. -/
def conjVec {α : Type*} (y : EuclideanSpace ℂ α) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun i ↦ star (y i))

/-- Definitional unfolding of `conjVec`. -/
theorem conjVec_def {α : Type*} (y : EuclideanSpace ℂ α) :
    conjVec y = WithLp.toLp 2 (fun i ↦ star (y i)) := by rfl

/-- Coordinate evaluation of `conjVec`. -/
@[simp, grind =]
theorem conjVec_apply {α : Type*} (y : EuclideanSpace ℂ α) (i : α) :
    conjVec y i = star (y i) := by rfl

/-- `conjVec` is an involution. -/
@[simp]
theorem conjVec_conjVec {α : Type*} (y : EuclideanSpace ℂ α) :
    conjVec (conjVec y) = y := by
  ext i; simp

/-- `conjVec` fixes `realVecToC v`. -/
@[simp]
theorem conjVec_realVecToC {α : Type*} (v : α → ℝ) :
    conjVec (realVecToC v) = realVecToC v := by
  ext i; simp

/-- `conjVec` fixes `realEnsembleVecToC p`. -/
@[simp]
theorem conjVec_realEnsembleVecToC (p : ι → κ → ℝ) :
    conjVec (realEnsembleVecToC p) = realEnsembleVecToC p := by
  ext mk; simp

/-- `conjVec y = y` if and only if `y` is the real-vector lift `realVecToC q` for some `q`. -/
theorem conjVec_eq_self_iff_exists_realVecToC {α : Type*} (y : EuclideanSpace ℂ α) :
    conjVec y = y ↔ ∃ q : α → ℝ, y = realVecToC q := by
  refine ⟨fun hy ↦ ⟨fun i ↦ (y i).re, ?_⟩, fun ⟨q, hq⟩ ↦ by subst hq; simp⟩
  ext i
  have hi : star (y i) = y i := congrArg (fun z : EuclideanSpace ℂ α ↦ z i) hy
  change y i = realVecToC (fun j ↦ (y j).re) i
  rw [realVecToC_apply]
  exact (Complex.conj_eq_iff_re.mp hi).symm

/-- `conjVec` preserves addition. -/
@[simp]
theorem conjVec_add {α : Type*} (u v : EuclideanSpace ℂ α) :
    conjVec (u + v) = conjVec u + conjVec v := by
  ext i; simp

/-- `conjVec` is anti-linear with respect to scalar multiplication. -/
@[simp]
theorem conjVec_smul {α : Type*} (c : ℂ) (y : EuclideanSpace ℂ α) :
    conjVec (c • y) = star c • conjVec y := by
  ext i; simp

/-- `conjVec` preserves the inner product up to complex conjugation. -/
theorem inner_conjVec {α : Type*} [Fintype α] (u v : EuclideanSpace ℂ α) :
    ⟪conjVec u, conjVec v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', conjVec_apply, RCLike.star_def,
    map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Vectorized Hermitian conjugate `v ↦ vec ((vec⁻¹ v)ᴴ)` on `EuclideanSpace ℂ (d × d)`. -/
def conjMatVec (v : EuclideanSpace ℂ (d × d)) : EuclideanSpace ℂ (d × d) :=
  matVecEquiv d (((matVecEquiv d).symm v)ᴴ)

/-- Coordinate evaluation of `conjMatVec`. -/
@[simp, grind =]
theorem conjMatVec_apply (v : EuclideanSpace ℂ (d × d)) (ij : d × d) :
    conjMatVec v ij = star (v (ij.2, ij.1)) := by
  simp [conjMatVec]

/-- `conjMatVec` is an involution. -/
@[simp]
theorem conjMatVec_conjMatVec (v : EuclideanSpace ℂ (d × d)) :
    conjMatVec (conjMatVec v) = v := by
  ext ij; simp

/-- `conjMatVec` preserves the inner product up to complex conjugation. -/
theorem inner_conjMatVec [Fintype d] (u v : EuclideanSpace ℂ (d × d)) :
    ⟪conjMatVec u, conjMatVec v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', conjMatVec_apply, Fintype.sum_prod_type,
    RCLike.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]

/-- Applying `ensembleOp A` to `Xᴴ` yields `conjVec (ensembleOp A X)` when all `A m k` are
Hermitian. -/
theorem ensembleOp_conjTranspose [Fintype d] {A : ι → κ → Matrix d d ℂ}
    (hA : ∀ m k, (A m k).IsHermitian) (X : Matrix d d ℂ) :
    ensembleOp A Xᴴ = conjVec (ensembleOp A X) := by
  ext mk
  rw [ensembleOp_apply, conjVec_apply, ensembleOp_apply, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, (hA mk.1 mk.2).eq, Matrix.trace_mul_comm]

/-- Applying `ensembleOpVec A` to `conjMatVec v` yields `conjVec (ensembleOpVec A v)`. -/
theorem ensembleOpVec_conjMatVec [Fintype d] {A : ι → κ → Matrix d d ℂ}
    (hA : ∀ m k, (A m k).IsHermitian) (v : EuclideanSpace ℂ (d × d)) :
    ensembleOpVec A (conjMatVec v) = conjVec (ensembleOpVec A v) := by
  have h1 := ensembleOp_conjTranspose hA ((matVecEquiv d).symm v)
  simpa [ensembleOp_def, conjMatVec] using h1

/-- Applying `(ensembleOpVec A).adjoint` to `conjVec y` yields
`conjMatVec ((ensembleOpVec A).adjoint y)`. -/
theorem ensembleOpVec_adjoint_conjVec [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian)
    (y : EuclideanSpace ℂ (ι × κ)) :
    (ensembleOpVec A).adjoint (conjVec y) = conjMatVec ((ensembleOpVec A).adjoint y) := by
  refine ext_inner_right ℂ fun v ↦ ?_
  calc ⟪(ensembleOpVec A).adjoint (conjVec y), v⟫_ℂ
      = ⟪conjVec y, ensembleOpVec A v⟫_ℂ := LinearMap.adjoint_inner_left _ _ _
    _ = ⟪conjVec y, conjVec (ensembleOpVec A (conjMatVec v))⟫_ℂ := by
        rw [ensembleOpVec_conjMatVec hA, conjVec_conjVec]
    _ = star ⟪y, ensembleOpVec A (conjMatVec v)⟫_ℂ := inner_conjVec _ _
    _ = star ⟪(ensembleOpVec A).adjoint y, conjMatVec v⟫_ℂ := by
        rw [LinearMap.adjoint_inner_left]
    _ = ⟪conjMatVec ((ensembleOpVec A).adjoint y), conjMatVec (conjMatVec v)⟫_ℂ :=
        (inner_conjMatVec _ _).symm
    _ = ⟪conjMatVec ((ensembleOpVec A).adjoint y), v⟫_ℂ := by rw [conjMatVec_conjMatVec]

/-- Realness of `(A A†)⁺ p̂` from the proof of Lemma 1 (`\label{lemma:1}`): entrywise
conjugation commutes with `(A A†)⁺`. -/
theorem conjVec_moorePenroseInverse_self_comp_adjoint [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian)
    (y : EuclideanSpace ℂ (ι × κ)) :
    let S := ensembleOpVec A ∘ₗ (ensembleOpVec A).adjoint
    conjVec (S.moorePenroseInverse y) = S.moorePenroseInverse (conjVec y) := by
  intro S
  set B : EuclideanSpace ℂ (ι × κ) →ₗ[ℂ] EuclideanSpace ℂ (ι × κ) :=
    { toFun := fun z ↦ conjVec (S.moorePenroseInverse (conjVec z))
      map_add' := fun u v ↦ by simp only [conjVec_add, map_add]
      map_smul' := fun c z ↦ by
        simp only [conjVec_smul, map_smul, star_star, RingHom.id_apply] }
  have hS : ∀ z, conjVec (S z) = S (conjVec z) := fun z ↦ by
    dsimp [S]
    rw [← ensembleOpVec_conjMatVec hA, ← ensembleOpVec_adjoint_conjVec hA]
  have hB : LinearMap.IsMoorePenroseInverse S B := by
    have hMP := S.isMoorePenroseInverse_moorePenroseInverse
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun z ↦ ?_
      simp only [LinearMap.comp_apply, B, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hS, hS z, hMP.apply_apply_apply, ← hS z, conjVec_conjVec]
    · refine LinearMap.ext fun z ↦ ?_
      simp only [LinearMap.comp_apply, B, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hS, conjVec_conjVec, hMP.apply_apply_apply']
    · intro u v
      simp only [LinearMap.comp_apply, B, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hS]
      calc ⟪conjVec (S (S.moorePenroseInverse (conjVec u))), v⟫_ℂ
          = ⟪conjVec (S (S.moorePenroseInverse (conjVec u))), conjVec (conjVec v)⟫_ℂ := by
              rw [conjVec_conjVec]
        _ = star ⟪S (S.moorePenroseInverse (conjVec u)), conjVec v⟫_ℂ := inner_conjVec _ _
        _ = star ⟪conjVec u, S (S.moorePenroseInverse (conjVec v))⟫_ℂ := by
              simpa [LinearMap.comp_apply] using
                congrArg star (hMP.isSymmetric_comp (conjVec u) (conjVec v))
        _ = ⟪conjVec (conjVec u), conjVec (S (S.moorePenroseInverse (conjVec v)))⟫_ℂ :=
              (inner_conjVec _ _).symm
        _ = ⟪u, S (conjVec (S.moorePenroseInverse (conjVec v)))⟫_ℂ := by
              rw [conjVec_conjVec, hS]
    · intro u v
      simp only [LinearMap.comp_apply, B, LinearMap.coe_mk, AddHom.coe_mk]
      calc ⟪conjVec (S.moorePenroseInverse (conjVec (S u))), v⟫_ℂ
          = ⟪conjVec (S.moorePenroseInverse (conjVec (S u))), conjVec (conjVec v)⟫_ℂ := by
              rw [conjVec_conjVec]
        _ = star ⟪S.moorePenroseInverse (S (conjVec u)), conjVec v⟫_ℂ := by
              rw [hS, inner_conjVec]
        _ = star ⟪conjVec u, S.moorePenroseInverse (S (conjVec v))⟫_ℂ := by
              simpa [LinearMap.comp_apply] using
                congrArg star (hMP.isSymmetric_comp' (conjVec u) (conjVec v))
        _ = ⟪conjVec (conjVec u), conjVec (S.moorePenroseInverse (S (conjVec v)))⟫_ℂ :=
              (inner_conjVec _ _).symm
        _ = ⟪u, conjVec (S.moorePenroseInverse (conjVec (S v)))⟫_ℂ := by
              rw [conjVec_conjVec, hS]
  have hBeq := ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse S).mp hB).symm
  have hpt := (LinearMap.congr_fun hBeq (conjVec y)).symm
  simp only [B, LinearMap.coe_mk, AddHom.coe_mk, conjVec_conjVec] at hpt
  exact hpt

end ConjugationInvariance

section LSOperatorAndShadows

variable {d κ ι : Type*}

private lemma matVecEquiv_ensembleAdjoint [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (y : EuclideanSpace ℂ (ι × κ)) :
    matVecEquiv d (ensembleAdjoint A y) = (ensembleOpVec A).adjoint y := by
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [← (matVecEquiv d).apply_symm_apply v, inner_matVecEquiv, inner_ensembleAdjoint_left,
    (matVecEquiv d).apply_symm_apply, LinearMap.adjoint_inner_left, ensembleOp_def,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, (matVecEquiv d).apply_symm_apply]

private lemma ensembleAdjoint_eq_symm_adjoint [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (y : EuclideanSpace ℂ (ι × κ)) :
    ensembleAdjoint A y = (matVecEquiv d).symm ((ensembleOpVec A).adjoint y) := by
  rw [← matVecEquiv_ensembleAdjoint, (matVecEquiv d).symm_apply_apply]

/-- Minimum-norm least-squares estimator `(A† A)⁺ A† y = A⁺ y` on a general vector
`y : EuclideanSpace ℂ (ι × κ)`. -/
def lsEstimatorOfVec [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ)
    (y : EuclideanSpace ℂ (ι × κ)) : Matrix d d ℂ :=
  (matVecEquiv d).symm ((ensembleOpVec A).moorePenroseInverse y)

/-- Definitional unfolding of `lsEstimatorOfVec`. -/
theorem lsEstimatorOfVec_def [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ)
    (y : EuclideanSpace ℂ (ι × κ)) :
    lsEstimatorOfVec A y = (matVecEquiv d).symm ((ensembleOpVec A).moorePenroseInverse y) := by
  rfl

/-- Minimum-norm least-squares estimator `wh ρ = A⁺ p̂ = (A† A)⁺ A†(p̂)` (`Eqs. 7, 10`). -/
def lsEstimator [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ)
    (p : ι → κ → ℝ) : Matrix d d ℂ :=
  lsEstimatorOfVec A (realEnsembleVecToC p)

/-- Definitional unfolding of `lsEstimator`. -/
theorem lsEstimator_def [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ)
    (p : ι → κ → ℝ) :
    lsEstimator A p = lsEstimatorOfVec A (realEnsembleVecToC p) := by rfl

/-- The `m`-th LS shadow `((1/M) A† A)⁺ (A_m†(p_m))` (`Eq. 10`, `\label{eq:shadow-v1}`),
where `M = Fintype.card ι`. -/
def lsShadow [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ)
    (m : ι) (p_m : κ → ℝ) : Matrix d d ℂ :=
  (matVecEquiv d).symm
    ((((Fintype.card ι : ℂ)⁻¹ • ensembleGramOpVec A).moorePenroseInverse)
      (matVecEquiv d (povmAdjoint (A m) (realVecToC p_m))))

/-- Definitional unfolding of `lsShadow`. -/
theorem lsShadow_def [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ)
    (m : ι) (p_m : κ → ℝ) :
    lsShadow A m p_m = (matVecEquiv d).symm
      ((((Fintype.card ι : ℂ)⁻¹ • ensembleGramOpVec A).moorePenroseInverse)
        (matVecEquiv d (povmAdjoint (A m) (realVecToC p_m)))) := by rfl

/-- Sum of per-POVM adjoints equals the ensemble adjoint on real frequency vectors. -/
theorem sum_povmAdjoint_realVecToC [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) (p : ι → κ → ℝ) :
    ∑ m : ι, povmAdjoint (A m) (realVecToC (p m)) =
      ensembleAdjoint A (realEnsembleVecToC p) := by
  rw [ensembleAdjoint_realEnsembleVecToC hA]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact povmAdjoint_realVecToC (hA m) (p m)

/-- **Eq. (10)** (`\label{eq:shadow-v1}`): the LS estimator is the average of the `M` LS shadows,
`wh ρ = (1/M) ∑_m ((1/M) A† A)⁺ (A_m†(p̂_m))`. -/
theorem mean_lsShadow_eq_lsEstimator [Fintype d] [Fintype ι] [Fintype κ] [Nonempty ι]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) (p : ι → κ → ℝ) :
    ((Fintype.card ι : ℂ)⁻¹ • ∑ m : ι, lsShadow A m (p m)) = lsEstimator A p := by
  have hM : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hMinv : (Fintype.card ι : ℂ)⁻¹ ≠ 0 := inv_ne_zero hM
  simp only [lsShadow_def, lsEstimator_def, lsEstimatorOfVec_def]
  rw [← map_sum (matVecEquiv d).symm, ← map_smul (matVecEquiv d).symm]
  congr 1
  rw [moorePenroseInverse_smul _ hMinv, inv_inv]
  simp only [LinearMap.smul_apply, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hM, one_smul,
    ← map_sum]
  have hadj : matVecEquiv d (∑ m : ι, povmAdjoint (A m) (realVecToC (p m))) =
      (ensembleOpVec A).adjoint (realEnsembleVecToC p) := by
    rw [sum_povmAdjoint_realVecToC hA p, matVecEquiv_ensembleAdjoint]
  rw [hadj, ensembleGramOpVec_def, ← LinearMap.comp_apply,
    moorePenroseInverse_adjoint_comp_self_comp_adjoint]

/-- **Eq. (8)**: `lsEstimatorOfVec A y` satisfies the normal equation
`A† A(wh ρ) = A†(y)`. -/
theorem ensembleGramOp_lsEstimatorOfVec [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (y : EuclideanSpace ℂ (ι × κ)) :
    ensembleGramOp A (lsEstimatorOfVec A y) = ensembleAdjoint A y := by
  apply (matVecEquiv d).injective
  rw [matVecEquiv_ensembleGramOp, lsEstimatorOfVec_def, (matVecEquiv d).apply_symm_apply,
    ensembleGramOpVec_def, ← LinearMap.comp_apply,
    adjoint_comp_self_comp_moorePenroseInverse, matVecEquiv_ensembleAdjoint]

/-- **Eq. (8)** on real frequency vectors: `A† A(lsEstimator A p) = A†(p̂)`. -/
theorem ensembleGramOp_lsEstimator [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (p : ι → κ → ℝ) :
    ensembleGramOp A (lsEstimator A p) = ensembleAdjoint A (realEnsembleVecToC p) :=
  ensembleGramOp_lsEstimatorOfVec A (realEnsembleVecToC p)

/-- Pythagorean residual decomposition around `lsEstimatorOfVec A y`. -/
theorem norm_sub_ensembleOp_sq_eq [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (y : EuclideanSpace ℂ (ι × κ)) (ρ' : Matrix d d ℂ) :
    ‖y - ensembleOp A ρ'‖ ^ 2 =
      ‖y - ensembleOp A (lsEstimatorOfVec A y)‖ ^ 2 +
        ‖ensembleOp A (lsEstimatorOfVec A y - ρ')‖ ^ 2 := by
  set ρ₀ := lsEstimatorOfVec A y
  have horth : ⟪y - ensembleOp A ρ₀, ensembleOp A (ρ₀ - ρ')⟫_ℂ = 0 := by
    have hnorm : (ensembleOpVec A).adjoint (y - ensembleOp A ρ₀) = 0 := by
      rw [map_sub, ensembleOp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      dsimp only [ρ₀]
      rw [lsEstimatorOfVec_def, (matVecEquiv d).apply_symm_apply, ← LinearMap.comp_apply,
        ← LinearMap.comp_apply]
      have h1 := adjoint_comp_self_comp_moorePenroseInverse (ensembleOpVec A)
      have h2 := LinearMap.congr_fun h1 y
      simpa only [LinearMap.comp_apply, sub_self] using sub_eq_zero.mpr h2.symm
    have hRhs : ensembleOp A (ρ₀ - ρ') = ensembleOpVec A (matVecEquiv d (ρ₀ - ρ')) := by
      rw [ensembleOp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hRhs, ← LinearMap.adjoint_inner_left, hnorm, inner_zero_left]
  have hsplit : y - ensembleOp A ρ' = (y - ensembleOp A ρ₀) + ensembleOp A (ρ₀ - ρ') := by
    rw [map_sub]; abel
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth,
    ← sq, ← sq]

/-- **Eq. (7)** (`\label{eq:ls-problem}`): `lsEstimator A p` minimizes the least-squares residual
`‖p̂ - A(ρ')‖₂` over all `ρ' : Matrix d d ℂ`. -/
theorem norm_sub_ensembleOp_lsEstimator_le [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (p : ι → κ → ℝ) (ρ' : Matrix d d ℂ) :
    ‖realEnsembleVecToC p - ensembleOp A (lsEstimator A p)‖ ≤
      ‖realEnsembleVecToC p - ensembleOp A ρ'‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lsEstimator_def, norm_sub_ensembleOp_sq_eq A (realEnsembleVecToC p) ρ']
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Pythagorean minimum-norm identity: every least-squares minimizer `ρ'` satisfies
`‖ρ'‖² = ‖lsEstimatorOfVec A y‖² + ‖ρ' - lsEstimatorOfVec A y‖²`. -/
theorem norm_sq_eq_norm_lsEstimatorOfVec_sq_add [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} {y : EuclideanSpace ℂ (ι × κ)} {ρ' : Matrix d d ℂ}
    (hmin : ∀ σ : Matrix d d ℂ, ‖y - ensembleOp A ρ'‖ ≤ ‖y - ensembleOp A σ‖) :
    ‖ρ'‖ ^ 2 = ‖lsEstimatorOfVec A y‖ ^ 2 + ‖ρ' - lsEstimatorOfVec A y‖ ^ 2 := by
  set ρ₀ := lsEstimatorOfVec A y
  have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin ρ₀)
  rw [norm_sub_ensembleOp_sq_eq A y ρ'] at hle
  have hT0 : ensembleOp A (ρ₀ - ρ') = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖ensembleOp A (ρ₀ - ρ')‖]))
  have horth : ⟪ρ₀, ρ' - ρ₀⟫_ℂ = 0 := by
    have hfact := adjoint_comp_moorePenroseInverse_self_comp_adjoint (ensembleOpVec A)
    have hρ₀ : matVecEquiv d ρ₀ =
        (ensembleOpVec A).adjoint
          (((ensembleOpVec A ∘ₗ (ensembleOpVec A).adjoint).moorePenroseInverse) y) := by
      dsimp only [ρ₀]
      rw [lsEstimatorOfVec_def, (matVecEquiv d).apply_symm_apply, ← LinearMap.congr_fun hfact y,
        LinearMap.comp_apply]
    rw [← inner_matVecEquiv, hρ₀, LinearMap.adjoint_inner_left]
    have hdiff : ensembleOpVec A (matVecEquiv d (ρ' - ρ₀)) = 0 := by
      simpa only [ensembleOp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ← neg_sub ρ' ρ₀, map_neg, neg_eq_zero] using hT0
    rw [hdiff, inner_zero_right]
  have hsplit : ρ' = ρ₀ + (ρ' - ρ₀) := (add_sub_cancel ρ₀ ρ').symm
  conv_lhs => rw [hsplit]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth, ← sq, ← sq]

/-- `lsEstimator A p` has minimum Frobenius norm among all least-squares minimizers of
`‖p̂ - A(ρ')‖₂`. -/
theorem norm_lsEstimator_le_of_isLeastSquares [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} {p : ι → κ → ℝ} {ρ' : Matrix d d ℂ}
    (hmin : ∀ σ : Matrix d d ℂ,
      ‖realEnsembleVecToC p - ensembleOp A ρ'‖ ≤ ‖realEnsembleVecToC p - ensembleOp A σ‖) :
    ‖lsEstimator A p‖ ≤ ‖ρ'‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lsEstimator_def, norm_sq_eq_norm_lsEstimatorOfVec_sq_add hmin]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Uniqueness of the minimum-norm LS estimator. -/
theorem eq_lsEstimator_of_isLeastSquares_of_norm_le [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} {p : ι → κ → ℝ} {ρ' : Matrix d d ℂ}
    (hmin : ∀ σ : Matrix d d ℂ,
      ‖realEnsembleVecToC p - ensembleOp A ρ'‖ ≤ ‖realEnsembleVecToC p - ensembleOp A σ‖)
    (hnorm : ‖ρ'‖ ≤ ‖lsEstimator A p‖) :
    ρ' = lsEstimator A p := by
  have hsq := norm_sq_eq_norm_lsEstimatorOfVec_sq_add hmin
  rw [← lsEstimator_def] at hsq
  have hle : ‖ρ'‖ ^ 2 ≤ ‖lsEstimator A p‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  have h0 : ‖ρ' - lsEstimator A p‖ = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖ρ' - lsEstimator A p‖])
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- When `A` is informationally complete, `lsEstimator A p` is the unique solution of the
normal equation `A† A(wh ρ) = A†(p̂)`, agreeing with `(A† A)⁻¹ A†(p̂)`. -/
theorem lsEstimator_eq_of_isInformationallyComplete [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hIC : IsInformationallyComplete A) (p : ι → κ → ℝ)
    {ρ' : Matrix d d ℂ}
    (hnorm : ensembleGramOp A ρ' = ensembleAdjoint A (realEnsembleVecToC p)) :
    ρ' = lsEstimator A p := by
  have hunit := (isInformationallyComplete_iff_isUnit_ensembleGramOp A).mp hIC
  have hinj : Function.Injective (ensembleGramOp A) := ((Module.End.isUnit_iff _).mp hunit).1
  exact hinj (hnorm.trans (ensembleGramOp_lsEstimator A p).symm)

/-- Factorization `lsEstimator A p = A† ((A A†)⁺ p̂)` from the proof of Lemma 1. -/
theorem lsEstimator_eq_ensembleAdjoint_pinv [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (p : ι → κ → ℝ) :
    lsEstimator A p =
      ensembleAdjoint A
        ((ensembleOpVec A ∘ₗ (ensembleOpVec A).adjoint).moorePenroseInverse
          (realEnsembleVecToC p)) := by
  have hfact := adjoint_comp_moorePenroseInverse_self_comp_adjoint (ensembleOpVec A)
  rw [lsEstimator_def, lsEstimatorOfVec_def, ensembleAdjoint_eq_symm_adjoint,
    ← LinearMap.comp_apply, hfact]

/-- **Lemma 1, Part 1** (`\label{lemma:1}`): the LS estimator `wh ρ` is always Hermitian when
the POVM elements `A m k` are Hermitian. -/
theorem isHermitian_lsEstimator [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) (p : ι → κ → ℝ) :
    (lsEstimator A p).IsHermitian := by
  set y := (ensembleOpVec A ∘ₗ (ensembleOpVec A).adjoint).moorePenroseInverse
    (realEnsembleVecToC p)
  have hy : conjVec y = y := by
    dsimp [y]
    rw [conjVec_moorePenroseInverse_self_comp_adjoint hA, conjVec_realEnsembleVecToC]
  obtain ⟨q, hq⟩ := (conjVec_eq_self_iff_exists_realVecToC y).mp hy
  have hreal : realVecToC q = realEnsembleVecToC (Function.curry q) := by
    ext mk; simp
  rw [lsEstimator_eq_ensembleAdjoint_pinv]
  change (ensembleAdjoint A y).IsHermitian
  rw [hq, hreal]
  exact isHermitian_ensembleAdjoint_realEnsembleVecToC hA (Function.curry q)

/-- **Lemma 1, Part 2** (`\label{lemma:1}`): if `p̂` is normalized (`∑ m, ∑ k, p m k = M` with
`M > 0`) and lies in the range of `A`, then `lsEstimator A p` has trace `1`. -/
theorem trace_lsEstimator_eq_one_of_mem_range [Fintype d] [Fintype ι] [Fintype κ] [Nonempty ι]
    [DecidableEq d] {A : ι → κ → Matrix d d ℂ} (hA : ∀ m, Matrix.IsPOVM (A m))
    {p : ι → κ → ℝ} (hp : ∑ m : ι, ∑ k : κ, p m k = (Fintype.card ι : ℝ))
    (hrange : realEnsembleVecToC p ∈ LinearMap.range (ensembleOp A)) :
    (lsEstimator A p).trace = 1 := by
  obtain ⟨X, hX⟩ := hrange
  have hres0 : ‖realEnsembleVecToC p - ensembleOp A (lsEstimator A p)‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    calc ‖realEnsembleVecToC p - ensembleOp A (lsEstimator A p)‖
        ≤ ‖realEnsembleVecToC p - ensembleOp A X‖ :=
          norm_sub_ensembleOp_lsEstimator_le A p X
      _ = 0 := by rw [hX, sub_self, norm_zero]
  have heq : ensembleOp A (lsEstimator A p) = realEnsembleVecToC p :=
    (sub_eq_zero.mp (norm_eq_zero.mp hres0)).symm
  have hsum_lhs : ∑ m : ι, ∑ k : κ, ensembleOp A (lsEstimator A p) (m, k) =
      (Fintype.card ι : ℂ) * (lsEstimator A p).trace := by
    simp only [ensembleOp_apply]
    have hsum1 : ∀ m : ι, ∑ k : κ, (A m k * lsEstimator A p).trace = (lsEstimator A p).trace :=
      fun m ↦ by
        rw [← Matrix.trace_sum, ← Finset.sum_mul, (hA m).2, Matrix.one_mul]
    simp_rw [hsum1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_rhs : ∑ m : ι, ∑ k : κ, realEnsembleVecToC p (m, k) = (Fintype.card ι : ℂ) := by
    simp only [realEnsembleVecToC_apply]
    exact_mod_cast hp
  have hmul : (Fintype.card ι : ℂ) * (lsEstimator A p).trace = (Fintype.card ι : ℂ) := by
    calc (Fintype.card ι : ℂ) * (lsEstimator A p).trace
        = ∑ m : ι, ∑ k : κ, ensembleOp A (lsEstimator A p) (m, k) := hsum_lhs.symm
      _ = ∑ m : ι, ∑ k : κ, realEnsembleVecToC p (m, k) := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [heq]
      _ = (Fintype.card ι : ℂ) := hsum_rhs
  have hM : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_left_cancel₀ hM (hmul.trans (mul_one _).symm)

/-- Specialization of Lemma 1 (`\label{lemma:1}`) to empirical shot-count frequencies
`empiricalFreq L (f m)` with `0 < L` and `∑ k, f m k = L`. -/
theorem trace_lsEstimator_empiricalFreq_eq_one [Fintype d] [Fintype ι] [Fintype κ] [Nonempty ι]
    [DecidableEq d] {A : ι → κ → Matrix d d ℂ} (hA : ∀ m, Matrix.IsPOVM (A m))
    {L : ℕ} (hL : 0 < L) {f : ι → κ → ℕ} (hf : ∀ m : ι, ∑ k : κ, f m k = L)
    (hrange : realEnsembleVecToC (fun m ↦ empiricalFreq L (f m)) ∈
      LinearMap.range (ensembleOp A)) :
    (lsEstimator A (fun m ↦ empiricalFreq L (f m))).trace = 1 := by
  refine trace_lsEstimator_eq_one_of_mem_range hA ?_ hrange
  simp only [sum_empiricalFreq_eq_one hL (hf _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

end LSOperatorAndShadows

section RLSOperatorAndShadows

variable {d κ ι : Type*}

/-- Vectorized regularized Gram operator `A† A + μ I` on `EuclideanSpace ℂ (d × d)`
(`Eq. 12`). -/
def rlsGramOpVec [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ) (μ : ℝ) :
    EuclideanSpace ℂ (d × d) →ₗ[ℂ] EuclideanSpace ℂ (d × d) :=
  ensembleGramOpVec A + (μ : ℂ) • LinearMap.id

/-- Definitional unfolding of `rlsGramOpVec`. -/
theorem rlsGramOpVec_def [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ)
    (μ : ℝ) :
    rlsGramOpVec A μ = ensembleGramOpVec A + (μ : ℂ) • LinearMap.id := by rfl

/-- Regularized Gram operator `A† A + μ I` on `Matrix d d ℂ` (`Eq. 12`). -/
def rlsGramOp [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ) (μ : ℝ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  ensembleGramOp A + (μ : ℂ) • LinearMap.id

/-- Definitional unfolding of `rlsGramOp`. -/
theorem rlsGramOp_def [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ) (μ : ℝ) :
    rlsGramOp A μ = ensembleGramOp A + (μ : ℂ) • LinearMap.id := by rfl

/-- Conjugation relation between `rlsGramOp` and `rlsGramOpVec`. -/
theorem matVecEquiv_rlsGramOp [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) (X : Matrix d d ℂ) :
    matVecEquiv d (rlsGramOp A μ X) = rlsGramOpVec A μ (matVecEquiv d X) := by
  simp only [rlsGramOp_def, rlsGramOpVec_def, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul, matVecEquiv_ensembleGramOp]

/-- `rlsGramOpVec A μ` is self-adjoint (`LinearMap.IsSymmetric`) for every `μ : ℝ`. -/
theorem isSymmetric_rlsGramOpVec [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) : (rlsGramOpVec A μ).IsSymmetric := by
  intro u v
  simp only [rlsGramOpVec_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [isSymmetric_ensembleGramOpVec A u v]

/-- Quadratic form of `rlsGramOpVec A μ`:
`⟪v, rlsGramOpVec A μ v⟫_ℂ = ‖ensembleOpVec A v‖² + μ ‖v‖²`. -/
theorem inner_rlsGramOpVec_self [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) (v : EuclideanSpace ℂ (d × d)) :
    ⟪v, rlsGramOpVec A μ v⟫_ℂ = ((‖ensembleOpVec A v‖ ^ 2 + μ * ‖v‖ ^ 2 : ℝ) : ℂ) := by
  simp only [rlsGramOpVec_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_add_right, inner_smul_right]
  have h1 : ⟪v, ensembleGramOpVec A v⟫_ℂ = ((‖ensembleOpVec A v‖ ^ 2 : ℝ) : ℂ) := by
    rw [ensembleGramOpVec_def, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 : (μ : ℂ) * ⟪v, v⟫_ℂ = ((μ * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h1, h2, Complex.ofReal_add]

/-- For `0 < μ`, `rlsGramOpVec A μ` is injective. -/
theorem injective_rlsGramOpVec [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) :
    Function.Injective (rlsGramOpVec A μ) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  have h0 : ((‖ensembleOpVec A v‖ ^ 2 + μ * ‖v‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [← inner_rlsGramOpVec_self A μ v, hv, inner_zero_right]
  have hreal : ‖ensembleOpVec A v‖ ^ 2 + μ * ‖v‖ ^ 2 = 0 := Complex.ofReal_injective h0
  have h1 : 0 ≤ ‖ensembleOpVec A v‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))

/-- For `0 < μ`, `rlsGramOpVec A μ` is bijective and hence a unit in `End`. -/
theorem isUnit_rlsGramOpVec [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (rlsGramOpVec A μ) := by
  rw [Module.End.isUnit_iff]
  have hinj := injective_rlsGramOpVec A hμ
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- For `0 < μ`, `rlsGramOp A μ` is injective. -/
theorem injective_rlsGramOp [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) :
    Function.Injective (rlsGramOp A μ) := by
  intro X Y hXY
  apply (matVecEquiv d).injective
  apply injective_rlsGramOpVec A hμ
  rw [← matVecEquiv_rlsGramOp, ← matVecEquiv_rlsGramOp, hXY]

/-- For `0 < μ`, `rlsGramOp A μ` is bijective and hence invertible (`IsUnit`). -/
theorem isUnit_rlsGramOp [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (rlsGramOp A μ) := by
  rw [Module.End.isUnit_iff]
  have hinj := injective_rlsGramOp A hμ
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Invertible linear equivalence `A† A + μ I : Matrix d d ℂ ≃ₗ[ℂ] Matrix d d ℂ` for `0 < μ`. -/
def rlsGramEquiv [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) :
    Matrix d d ℂ ≃ₗ[ℂ] Matrix d d ℂ :=
  LinearEquiv.ofBijective (rlsGramOp A μ) ((Module.End.isUnit_iff _).mp (isUnit_rlsGramOp A hμ))

/-- Forward evaluation of `rlsGramEquiv`. -/
@[simp]
theorem rlsGramEquiv_apply [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (X : Matrix d d ℂ) :
    rlsGramEquiv A hμ X = rlsGramOp A μ X := by rfl

/-- Vectorized invertible linear equivalence `A† A + μ I` on `EuclideanSpace ℂ (d × d)` for
`0 < μ`. -/
def rlsGramEquivVec [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) :
    EuclideanSpace ℂ (d × d) ≃ₗ[ℂ] EuclideanSpace ℂ (d × d) :=
  LinearEquiv.ofBijective (rlsGramOpVec A μ)
    ((Module.End.isUnit_iff _).mp (isUnit_rlsGramOpVec A hμ))

/-- Forward evaluation of `rlsGramEquivVec`. -/
@[simp]
theorem rlsGramEquivVec_apply [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℂ (d × d)) :
    rlsGramEquivVec A hμ v = rlsGramOpVec A μ v := by rfl

/-- Intertwining between `(rlsGramEquiv A hμ).symm` and `(rlsGramEquivVec A hμ).symm`. -/
theorem matVecEquiv_rlsGramEquiv_symm [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (X : Matrix d d ℂ) :
    matVecEquiv d ((rlsGramEquiv A hμ).symm X) =
      (rlsGramEquivVec A hμ).symm (matVecEquiv d X) := by
  apply (rlsGramEquivVec A hμ).injective
  rw [(rlsGramEquivVec A hμ).apply_symm_apply, rlsGramEquivVec_apply, ← matVecEquiv_rlsGramOp,
    ← rlsGramEquiv_apply A hμ, (rlsGramEquiv A hμ).apply_symm_apply]

/-- Regularized least-squares (RLS) estimator `(A† A + μ I)⁻¹ A†(p̂)` (`Eq. 12`) for `0 < μ`. -/
def rlsEstimator [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (p : ι → κ → ℝ) : Matrix d d ℂ :=
  (rlsGramEquiv A hμ).symm (ensembleAdjoint A (realEnsembleVecToC p))

/-- Definitional unfolding of `rlsEstimator`. -/
theorem rlsEstimator_def [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (p : ι → κ → ℝ) :
    rlsEstimator A hμ p = (rlsGramEquiv A hμ).symm (ensembleAdjoint A (realEnsembleVecToC p)) := by
  rfl

/-- The `m`-th RLS shadow `((1/M)(A† A + μ I))⁻¹ A_m†(p_m)` (`Eq. 12`, `\label{eq:shadow-v2}`). -/
def rlsShadow [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (m : ι) (p_m : κ → ℝ) : Matrix d d ℂ :=
  (Fintype.card ι : ℂ) • (rlsGramEquiv A hμ).symm (povmAdjoint (A m) (realVecToC p_m))

/-- Definitional unfolding of `rlsShadow`. -/
theorem rlsShadow_def [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (m : ι) (p_m : κ → ℝ) :
    rlsShadow A hμ m p_m =
      (Fintype.card ι : ℂ) • (rlsGramEquiv A hμ).symm (povmAdjoint (A m) (realVecToC p_m)) := by
  rfl

/-- `rlsShadow A hμ m p_m` is the unique solution to
`((1/M) (A† A + μ I)) (wh ρ_m) = A_m†(p_m)`. -/
theorem inv_card_smul_rlsGramOp_rlsShadow [Fintype d] [Fintype ι] [Fintype κ] [Nonempty ι]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (m : ι) (p_m : κ → ℝ) :
    ((Fintype.card ι : ℂ)⁻¹ • rlsGramOp A μ) (rlsShadow A hμ m p_m) =
      povmAdjoint (A m) (realVecToC p_m) := by
  have hM : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [rlsShadow_def, LinearMap.smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hM,
    one_smul, ← rlsGramEquiv_apply A hμ, (rlsGramEquiv A hμ).apply_symm_apply]

/-- **Eq. (12)** (`\label{eq:shadow-v2}`): the RLS estimator is the average of the `M` RLS
shadows, `wh ρ = (1/M) ∑_m rlsShadow A hμ m (p m)`. -/
theorem mean_rlsShadow_eq_rlsEstimator [Fintype d] [Fintype ι] [Fintype κ] [Nonempty ι]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) {μ : ℝ} (hμ : 0 < μ)
    (p : ι → κ → ℝ) :
    ((Fintype.card ι : ℂ)⁻¹ • ∑ m : ι, rlsShadow A hμ m (p m)) = rlsEstimator A hμ p := by
  have hM : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [rlsShadow_def, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hM, one_smul,
    ← map_sum, sum_povmAdjoint_realVecToC hA p, rlsEstimator_def]

/-- Tikhonov / ridge-regression objective `‖p̂ - A(ρ')‖₂² + μ ‖ρ'‖_F²` (`Eq. 12`). -/
def rlsObjective [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) (p : ι → κ → ℝ) (ρ' : Matrix d d ℂ) : ℝ :=
  ‖realEnsembleVecToC p - ensembleOp A ρ'‖ ^ 2 + μ * ‖ρ'‖ ^ 2

/-- Definitional unfolding of `rlsObjective`. -/
theorem rlsObjective_def [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) (p : ι → κ → ℝ) (ρ' : Matrix d d ℂ) :
    rlsObjective A μ p ρ' = ‖realEnsembleVecToC p - ensembleOp A ρ'‖ ^ 2 + μ * ‖ρ'‖ ^ 2 := by
  rfl

/-- Exact quadratic excess identity for `rlsObjective` around `rlsEstimator A hμ p`. -/
theorem rlsObjective_sub_rlsEstimator [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (p : ι → κ → ℝ) (ρ' : Matrix d d ℂ) :
    rlsObjective A μ p ρ' - rlsObjective A μ p (rlsEstimator A hμ p) =
      ‖ensembleOp A (ρ' - rlsEstimator A hμ p)‖ ^ 2 + μ * ‖ρ' - rlsEstimator A hμ p‖ ^ 2 := by
  set ρ₁ := rlsEstimator A hμ p
  set y := realEnsembleVecToC p
  set δ := ρ' - ρ₁
  have hρ' : ρ' = ρ₁ + δ := (add_sub_cancel ρ₁ ρ').symm
  have hstat : ensembleGramOp A ρ₁ + (μ : ℂ) • ρ₁ = ensembleAdjoint A y := by
    have h := (rlsGramEquiv A hμ).apply_symm_apply (ensembleAdjoint A y)
    rw [rlsGramEquiv_apply, rlsGramOp_def, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, ← rlsEstimator_def A hμ p] at h
    exact h
  have hre : (⟪ensembleOp A ρ₁ - y, ensembleOp A δ⟫_ℂ).re + μ * (⟪ρ₁, δ⟫_ℂ).re = 0 := by
    have h0 : ⟪ensembleGramOp A ρ₁ + (μ : ℂ) • ρ₁ - ensembleAdjoint A y, δ⟫_ℂ = 0 := by
      rw [hstat, sub_self, inner_zero_left]
    have hG : ⟪ensembleGramOp A ρ₁, δ⟫_ℂ = ⟪ensembleOp A ρ₁, ensembleOp A δ⟫_ℂ := by
      rw [ensembleGramOp_def, LinearMap.comp_apply, inner_ensembleAdjoint_left]
    rw [inner_sub_left, inner_add_left, Matrix.frobenius_inner_smul_left, Complex.conj_ofReal,
      inner_ensembleAdjoint_left, hG, add_sub_right_comm, ← inner_sub_left] at h0
    have h0re := congrArg Complex.re h0
    simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h0re
  have h1 : ‖y - ensembleOp A ρ'‖ ^ 2 =
      ‖y - ensembleOp A ρ₁‖ ^ 2 + 2 * (⟪ensembleOp A ρ₁ - y, ensembleOp A δ⟫_ℂ).re +
        ‖ensembleOp A δ‖ ^ 2 := by
    have hsplit : y - ensembleOp A ρ' = (y - ensembleOp A ρ₁) - ensembleOp A δ := by
      rw [hρ', map_add]; abel
    have hinner : (⟪y - ensembleOp A ρ₁, ensembleOp A δ⟫_ℂ).re =
        -(⟪ensembleOp A ρ₁ - y, ensembleOp A δ⟫_ℂ).re := by
      rw [← neg_sub (ensembleOp A ρ₁) y, inner_neg_left, Complex.neg_re]
    rw [hsplit, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hinner]
    ring
  have h2 : ‖ρ'‖ ^ 2 = ‖ρ₁‖ ^ 2 + 2 * (⟪ρ₁, δ⟫_ℂ).re + ‖δ‖ ^ 2 := by
    conv_lhs => rw [hρ']
    simpa [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) ρ₁ δ
  dsimp only [rlsObjective]
  rw [h1, h2]
  linarith

/-- **Eq. (12)** (`\label{eq:shadow-v2}`): for `0 < μ`, `rlsEstimator A hμ p` is the unique global
minimizer of `rlsObjective A μ p`. -/
theorem rlsEstimator_isLeast_rlsObjective [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (p : ι → κ → ℝ) :
    IsLeast (Set.range (rlsObjective A μ p)) (rlsObjective A μ p (rlsEstimator A hμ p)) := by
  refine ⟨⟨rlsEstimator A hμ p, rfl⟩, ?_⟩
  rintro _ ⟨ρ', rfl⟩
  have hid := rlsObjective_sub_rlsEstimator A hμ p ρ'
  have hnn : 0 ≤ ‖ensembleOp A (ρ' - rlsEstimator A hμ p)‖ ^ 2 +
      μ * ‖ρ' - rlsEstimator A hμ p‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the Tikhonov RLS minimizer for `0 < μ`. -/
theorem eq_rlsEstimator_of_rlsObjective_le [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (p : ι → κ → ℝ) {ρ' : Matrix d d ℂ}
    (hle : rlsObjective A μ p ρ' ≤ rlsObjective A μ p (rlsEstimator A hμ p)) :
    ρ' = rlsEstimator A hμ p := by
  have hid := rlsObjective_sub_rlsEstimator A hμ p ρ'
  have h1 : 0 ≤ ‖ensembleOp A (ρ' - rlsEstimator A hμ p)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖ρ' - rlsEstimator A hμ p‖ ^ 2 := sq_nonneg _
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

/-- For `0 < μ`, the RLS estimator `rlsEstimator A hμ p` is Hermitian whenever every `A m k` is
Hermitian. -/
theorem isHermitian_rlsEstimator [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) {μ : ℝ} (hμ : 0 < μ)
    (p : ι → κ → ℝ) :
    (rlsEstimator A hμ p).IsHermitian := by
  set ρ₁ := rlsEstimator A hμ p
  have hconjOp : rlsGramOp A μ ρ₁ᴴ = (rlsGramOp A μ ρ₁)ᴴ := by
    simp only [rlsGramOp_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      ensembleGramOp_conjTranspose hA]
  have hrhs : rlsGramOp A μ ρ₁ = ensembleAdjoint A (realEnsembleVecToC p) := by
    dsimp only [ρ₁]
    rw [rlsEstimator_def, ← rlsGramEquiv_apply A hμ]
    exact (rlsGramEquiv A hμ).apply_symm_apply _
  have hhermRhs : (ensembleAdjoint A (realEnsembleVecToC p)).IsHermitian :=
    isHermitian_ensembleAdjoint_realEnsembleVecToC hA p
  have hHermEq : rlsGramOp A μ ρ₁ᴴ = rlsGramOp A μ ρ₁ := by
    rw [hconjOp, hrhs, hhermRhs.eq]
  exact injective_rlsGramOp A hμ hHermEq

/-- Complex dimension of vectorized `d × d` matrix space `EuclideanSpace ℂ (d × d)`. -/
theorem finrank_matVecSpace [Fintype d] :
    Module.finrank ℂ (EuclideanSpace ℂ (d × d)) = Fintype.card d ^ 2 := by
  rw [finrank_euclideanSpace, Fintype.card_prod, sq]

/-- Ordered real eigenvalues `λ₁ ≥ ⋯ ≥ λ_{D²} ≥ 0` of the normal operator
`ensembleGramOpVec A = A† A`. -/
def gramEigenvalues [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ) :
    Fin (Fintype.card d ^ 2) → ℝ :=
  (isSymmetric_ensembleGramOpVec A).eigenvalues finrank_matVecSpace

/-- Definitional unfolding of `gramEigenvalues`. -/
theorem gramEigenvalues_def [Fintype d] [Fintype ι] [Fintype κ] (A : ι → κ → Matrix d d ℂ) :
    gramEigenvalues A = (isSymmetric_ensembleGramOpVec A).eigenvalues finrank_matVecSpace := by
  rfl

/-- Ordered real eigenvalues `ν₁ ≥ ⋯ ≥ ν_{D²}` of the regularized operator
`rlsGramOpVec A μ = A† A + μ I`. -/
def rlsGramEigenvalues [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) :
    Fin (Fintype.card d ^ 2) → ℝ :=
  (isSymmetric_rlsGramOpVec A μ).eigenvalues finrank_matVecSpace

/-- Definitional unfolding of `rlsGramEigenvalues`. -/
theorem rlsGramEigenvalues_def [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) :
    rlsGramEigenvalues A μ =
      (isSymmetric_rlsGramOpVec A μ).eigenvalues finrank_matVecSpace := by
  rfl

/-- Every `gramEigenvalues A i` is an eigenvalue (`Module.End.HasEigenvalue`) of
`ensembleGramOpVec A`. -/
theorem hasEigenvalue_gramEigenvalues [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (i : Fin (Fintype.card d ^ 2)) :
    Module.End.HasEigenvalue (ensembleGramOpVec A) (gramEigenvalues A i : ℂ) :=
  (isSymmetric_ensembleGramOpVec A).hasEigenvalue_eigenvalues finrank_matVecSpace i

/-- Every eigenvalue of `ensembleGramOpVec A` appears among `gramEigenvalues A`. -/
theorem exists_gramEigenvalues_eq [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (ensembleGramOpVec A) μ) :
    ∃ i : Fin (Fintype.card d ^ 2), (gramEigenvalues A i : ℂ) = μ :=
  (isSymmetric_ensembleGramOpVec A).exists_eigenvalues_eq finrank_matVecSpace hμ

/-- Every eigenvalue of `A† A` is nonnegative. -/
theorem gramEigenvalues_nonneg [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (i : Fin (Fintype.card d ^ 2)) :
    0 ≤ gramEigenvalues A i := by
  refine eigenvalue_nonneg_of_nonneg (hasEigenvalue_gramEigenvalues A i) fun v ↦ ?_
  have hq : ⟪v, ensembleGramOpVec A v⟫_ℂ = ((‖ensembleOpVec A v‖ ^ 2 : ℝ) : ℂ) := by
    rw [ensembleGramOpVec_def, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hq, RCLike.re_to_complex, Complex.ofReal_re]
  positivity

/-- `gramEigenvalues A` is ordered nonincreasing (`λ_0 ≥ ⋯ ≥ λ_{D^2 - 1}`). -/
theorem gramEigenvalues_antitone [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) : Antitone (gramEigenvalues A) :=
  (isSymmetric_ensembleGramOpVec A).eigenvalues_antitone finrank_matVecSpace

/-- Exact eigenvalue shift: the eigenvalues of `A† A + μ I` are `gramEigenvalues A i + μ`. -/
theorem rlsGramEigenvalues_eq [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) (i : Fin (Fintype.card d ^ 2)) :
    rlsGramEigenvalues A μ i = gramEigenvalues A i + μ := by
  let hG := isSymmetric_ensembleGramOpVec A
  let b := (hG.eigenvectorBasis finrank_matVecSpace).toBasis
  have hmat : (rlsGramOpVec A μ).toMatrix b b =
      Matrix.diagonal (RCLike.ofReal ∘ fun j ↦ gramEigenvalues A j + μ) := by
    rw [rlsGramOpVec_def, map_add, map_smul, LinearMap.toMatrix_id,
      hG.toMatrix_eigenvectorBasis finrank_matVecSpace]
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [gramEigenvalues]
    · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]
  have hchar : (rlsGramOpVec A μ).charpoly =
      ∏ j, (Polynomial.X - Polynomial.C (RCLike.ofReal (gramEigenvalues A j + μ))) := by
    rw [← LinearMap.charpoly_toMatrix _ b, hmat, Matrix.charpoly_diagonal]
    rfl
  have hroots : (rlsGramOpVec A μ).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ fun j ↦ gramEigenvalues A j + μ) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton Finset.univ.val (RCLike.ofReal ∘ fun j ↦ gramEigenvalues A j + μ)
  have hsortR : ((rlsGramOpVec A μ).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn (fun j ↦ gramEigenvalues A j + μ) := by
    rw [hroots, Multiset.map_map]
    have hreComp : (@RCLike.re ℂ _ ∘ (@RCLike.ofReal ℂ _ ∘ fun j ↦ gramEigenvalues A j + μ)) =
        fun j ↦ gramEigenvalues A j + μ := by
      ext j
      exact RCLike.ofReal_re _
    rw [hreComp, Fin.univ_val_map, Multiset.coe_sort]
    refine List.mergeSort_of_pairwise ?_
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    have hanti : Antitone (fun j ↦ gramEigenvalues A j + μ) :=
      fun _ _ hjk ↦ add_le_add_left (gramEigenvalues_antitone A hjk) μ
    exact hanti.sortedGE_ofFn
  have hsortL :=
    (isSymmetric_rlsGramOpVec A μ).sort_roots_charpoly_eq_eigenvalues finrank_matVecSpace
  have hlist : List.ofFn (rlsGramEigenvalues A μ) = List.ofFn (fun j ↦ gramEigenvalues A j + μ) :=
    hsortL.symm.trans hsortR
  exact congrFun (List.ofFn_inj.mp hlist) i

/-- Spectral condition number `κ(A† A + μ I) = λ_max(A† A + μ I) / λ_min(A† A + μ I)`
for a nonempty Hilbert space dimension `d`. -/
def rlsConditionNumber [Fintype d] [Fintype ι] [Fintype κ] [Nonempty d]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) : ℝ :=
  rlsGramEigenvalues A μ ⟨0, sq_pos_of_pos Fintype.card_pos⟩ /
    rlsGramEigenvalues A μ ⟨Fintype.card d ^ 2 - 1,
      Nat.sub_lt (sq_pos_of_pos Fintype.card_pos) Nat.one_pos⟩

/-- Definitional unfolding of `rlsConditionNumber`. -/
theorem rlsConditionNumber_def [Fintype d] [Fintype ι] [Fintype κ] [Nonempty d]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) :
    rlsConditionNumber A μ =
      rlsGramEigenvalues A μ ⟨0, sq_pos_of_pos Fintype.card_pos⟩ /
        rlsGramEigenvalues A μ ⟨Fintype.card d ^ 2 - 1,
          Nat.sub_lt (sq_pos_of_pos Fintype.card_pos) Nat.one_pos⟩ := by
  rfl

/-- Explicit expression `κ(A† A + μ I) = (λ_max(A† A) + μ) / (λ_min(A† A) + μ)`. -/
theorem rlsConditionNumber_eq [Fintype d] [Fintype ι] [Fintype κ] [Nonempty d]
    (A : ι → κ → Matrix d d ℂ) (μ : ℝ) :
    rlsConditionNumber A μ =
      (gramEigenvalues A ⟨0, sq_pos_of_pos Fintype.card_pos⟩ + μ) /
        (gramEigenvalues A ⟨Fintype.card d ^ 2 - 1,
          Nat.sub_lt (sq_pos_of_pos Fintype.card_pos) Nat.one_pos⟩ + μ) := by
  simp [rlsConditionNumber, rlsGramEigenvalues_eq]

/-- Eigenvalue condition number `(λ_max + μ) / (λ_min + μ)` of `rlsGramOpVec A μ` is
monotone nonincreasing in `μ > 0`, formalizing the stabilizing condition-number decrease in
Section 3.1. -/
theorem rlsConditionNumber_anti [Fintype d] [Fintype ι] [Fintype κ] [Nonempty d]
    (A : ι → κ → Matrix d d ℂ) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) :
    rlsConditionNumber A μ₂ ≤ rlsConditionNumber A μ₁ := by
  rw [rlsConditionNumber_eq, rlsConditionNumber_eq]
  set i₀ : Fin (Fintype.card d ^ 2) := ⟨0, sq_pos_of_pos Fintype.card_pos⟩
  set i₁ : Fin (Fintype.card d ^ 2) :=
    ⟨Fintype.card d ^ 2 - 1, Nat.sub_lt (sq_pos_of_pos Fintype.card_pos) Nat.one_pos⟩
  have h0 : 0 ≤ gramEigenvalues A i₁ := gramEigenvalues_nonneg A i₁
  have hle : gramEigenvalues A i₁ ≤ gramEigenvalues A i₀ :=
    gramEigenvalues_antitone A (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hd₁ : 0 < gramEigenvalues A i₁ + μ₁ := by linarith
  have hd₂ : 0 < gramEigenvalues A i₁ + μ₂ := by linarith
  rw [div_le_div_iff₀ hd₂ hd₁]
  nlinarith

/-- Strict decrease of the condition number `rlsConditionNumber A μ` when `A† A` is not scalar
(`λ_min < λ_max`) and `0 < μ₁ < μ₂`. -/
theorem rlsConditionNumber_strictAnti [Fintype d] [Fintype ι] [Fintype κ] [Nonempty d]
    (A : ι → κ → Matrix d d ℂ)
    (hlt : gramEigenvalues A ⟨Fintype.card d ^ 2 - 1,
        Nat.sub_lt (sq_pos_of_pos Fintype.card_pos) Nat.one_pos⟩ <
      gramEigenvalues A ⟨0, sq_pos_of_pos Fintype.card_pos⟩)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) :
    rlsConditionNumber A μ₂ < rlsConditionNumber A μ₁ := by
  rw [rlsConditionNumber_eq, rlsConditionNumber_eq]
  set i₀ : Fin (Fintype.card d ^ 2) := ⟨0, sq_pos_of_pos Fintype.card_pos⟩
  set i₁ : Fin (Fintype.card d ^ 2) :=
    ⟨Fintype.card d ^ 2 - 1, Nat.sub_lt (sq_pos_of_pos Fintype.card_pos) Nat.one_pos⟩
  have h0 : 0 ≤ gramEigenvalues A i₁ := gramEigenvalues_nonneg A i₁
  have hd₁ : 0 < gramEigenvalues A i₁ + μ₁ := by linarith
  have hd₂ : 0 < gramEigenvalues A i₁ + μ₂ := by linarith
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith

/-- Explicit regularization bias decomposition:
`(A† A + μ I)⁻¹ (A† A X) = X - μ • (A† A + μ I)⁻¹ X` (`Section 3.1`). -/
theorem rlsGramEquiv_symm_ensembleGramOp [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ : ℝ} (hμ : 0 < μ) (X : Matrix d d ℂ) :
    (rlsGramEquiv A hμ).symm (ensembleGramOp A X) =
      X - (μ : ℂ) • (rlsGramEquiv A hμ).symm X := by
  apply (rlsGramEquiv A hμ).injective
  rw [(rlsGramEquiv A hμ).apply_symm_apply, map_sub, map_smul,
    (rlsGramEquiv A hμ).apply_symm_apply, rlsGramEquiv_apply, rlsGramOp_def,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_sub_cancel_right]


/-- Zero-regularization limit: as `μ → 0⁺`, the RLS estimator `rlsEstimator A hμ p` converges to
the minimum-norm LS estimator `lsEstimator A p`. -/
theorem tendsto_rlsEstimator_nhdsWithin_zero [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) (p : ι → κ → ℝ) :
    Tendsto
      (fun μ : ℝ ↦ if hμ : 0 < μ then rlsEstimator A hμ p else lsEstimator A p)
      (𝓝[>] (0 : ℝ)) (𝓝 (lsEstimator A p)) := by
  let T := ensembleOpVec A
  let y := realEnsembleVecToC p
  let v := T.rightSingularBasis
  let g : Fin (finrank ℂ (EuclideanSpace ℂ (d × d))) → ℝ → ℂ := fun i μ ↦
    if T.singularValues i = 0 then 0 else ((T.singularValues i ^ 2 + μ : ℝ) : ℂ)⁻¹
  have hformula : ∀ {μ : ℝ} (hμ : 0 < μ),
      matVecEquiv d (rlsEstimator A hμ p) =
        ∑ i : Fin (finrank ℂ (EuclideanSpace ℂ (d × d))),
          g i μ • ⟪T (v i), y⟫_ℂ • v i := by
    intro μ hμ
    rw [rlsEstimator_def, matVecEquiv_rlsGramEquiv_symm, matVecEquiv_ensembleAdjoint]
    apply (rlsGramEquivVec A hμ).injective
    rw [(rlsGramEquivVec A hμ).apply_symm_apply, rlsGramEquivVec_apply, rlsGramOpVec_def]
    simp only [map_sum, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hterm : ∀ i : Fin (finrank ℂ (EuclideanSpace ℂ (d × d))),
        g i μ • ⟪T (v i), y⟫_ℂ •
          (ensembleGramOpVec A (v i) + (μ : ℂ) • v i) =
          ⟪v i, T.adjoint y⟫_ℂ • v i := fun i ↦ by
      have heig : ensembleGramOpVec A (v i) = ((T.singularValues i ^ 2 : ℝ) : ℂ) • v i := by
        simpa [ensembleGramOpVec_def, v] using T.adjoint_comp_self_rightSingularBasis i
      rw [heig, ← add_smul, smul_smul, smul_smul, LinearMap.adjoint_inner_right]
      by_cases hσ : T.singularValues i = 0
      · have hTv0 : T (v i) = 0 := T.apply_rightSingularBasis_eq_zero_iff.mpr hσ
        simp [g, hσ, hTv0]
      · have hpos : (T.singularValues i ^ 2 + μ : ℝ) ≠ 0 := by positivity
        have hposC : ((T.singularValues i ^ 2 + μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos
        simp only [g, hσ, ↓reduceIte, ← Complex.ofReal_add]
        rw [mul_right_comm _ (⟪T (v i), y⟫_ℂ), inv_mul_cancel₀ hposC, one_mul]
    have hsum :
        ∑ i : Fin (finrank ℂ (EuclideanSpace ℂ (d × d))),
          g i μ • ⟪T (v i), y⟫_ℂ •
            (ensembleGramOpVec A (v i) + (μ : ℂ) • v i) =
          ∑ i : Fin (finrank ℂ (EuclideanSpace ℂ (d × d))), ⟪v i, T.adjoint y⟫_ℂ • v i :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    exact (hsum.trans (v.sum_repr' (T.adjoint y))).symm
  have hls : matVecEquiv d (lsEstimator A p) =
      ∑ i : Fin (finrank ℂ (EuclideanSpace ℂ (d × d))),
        (if T.singularValues i = 0 then (0 : ℂ) else ((T.singularValues i ^ 2 : ℝ) : ℂ)⁻¹) •
          ⟪T (v i), y⟫_ℂ • v i := by
    rw [lsEstimator_def, lsEstimatorOfVec_def, (matVecEquiv d).apply_symm_apply,
      T.moorePenroseInverse_apply y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hσ : T.singularValues i = 0
    · have hTv0 : T (v i) = 0 := T.apply_rightSingularBasis_eq_zero_iff.mpr hσ
      simp [hσ, hTv0]
    · dsimp only [v]
      simp [hσ]
  have hvec : Tendsto
      (fun μ : ℝ ↦ if hμ : 0 < μ then matVecEquiv d (rlsEstimator A hμ p)
        else matVecEquiv d (lsEstimator A p))
      (𝓝[>] (0 : ℝ)) (𝓝 (matVecEquiv d (lsEstimator A p))) := by
    have hfn : (fun μ : ℝ ↦ if hμ : 0 < μ then matVecEquiv d (rlsEstimator A hμ p)
        else matVecEquiv d (lsEstimator A p)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun μ : ℝ ↦ ∑ i : Fin (finrank ℂ (EuclideanSpace ℂ (d × d))),
          g i μ • ⟪T (v i), y⟫_ℂ • v i) := by
      refine eventually_nhdsWithin_of_forall fun μ (hμ : 0 < μ) ↦ ?_
      dsimp only
      split_ifs
      exact hformula hμ
    rw [tendsto_congr' hfn, hls]
    have htermTendsto : ∀ i : Fin (finrank ℂ (EuclideanSpace ℂ (d × d))),
        Tendsto (fun μ : ℝ ↦ g i μ • ⟪T (v i), y⟫_ℂ • v i) (𝓝[>] (0 : ℝ))
          (𝓝 ((if T.singularValues i = 0 then (0 : ℂ) else
            ((T.singularValues i ^ 2 : ℝ) : ℂ)⁻¹) • ⟪T (v i), y⟫_ℂ • v i)) := by
      intro i
      refine Tendsto.smul ?_ tendsto_const_nhds
      by_cases hσ : T.singularValues i = 0
      · simp [g, hσ]
      · simp only [g, hσ, ↓reduceIte]
        have hne : ((T.singularValues i ^ 2 + 0 : ℝ) : ℂ) ≠ 0 := by
          simpa [sq_eq_zero_iff] using hσ
        have hcont : ContinuousAt
            (fun μ : ℝ ↦ ((T.singularValues i ^ 2 + μ : ℝ) : ℂ)⁻¹) 0 :=
          ContinuousAt.inv₀ ((Complex.continuous_ofReal.comp
            (continuous_const.add continuous_id)).continuousAt) hne
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hsumTendsto : ∀ s : Finset (Fin (finrank ℂ (EuclideanSpace ℂ (d × d)))),
        Tendsto (fun μ : ℝ ↦ ∑ i ∈ s, g i μ • ⟪T (v i), y⟫_ℂ • v i) (𝓝[>] (0 : ℝ))
          (𝓝 (∑ i ∈ s, (if T.singularValues i = 0 then (0 : ℂ) else
            ((T.singularValues i ^ 2 : ℝ) : ℂ)⁻¹) • ⟪T (v i), y⟫_ℂ • v i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (htermTendsto a).add ih
    exact hsumTendsto Finset.univ
  have hmap : (fun μ : ℝ ↦ if hμ : 0 < μ then rlsEstimator A hμ p else lsEstimator A p) =
      (fun z : EuclideanSpace ℂ (d × d) ↦ (matVecEquiv d).symm z) ∘
        (fun μ ↦ if hμ : 0 < μ then matVecEquiv d (rlsEstimator A hμ p)
          else matVecEquiv d (lsEstimator A p)) := by
    refine funext fun μ ↦ ?_
    change _ = (matVecEquiv d).symm _
    by_cases hμ : 0 < μ <;> simp [hμ]
  rw [hmap]
  have hcontSymm : Continuous (fun z : EuclideanSpace ℂ (d × d) ↦ (matVecEquiv d).symm z) :=
    (matVecEquiv d).symm.toLinearMap.continuous_of_finiteDimensional
  have hgoal := (hcontSymm.tendsto (matVecEquiv d (lsEstimator A p))).comp hvec
  simpa only [(matVecEquiv d).symm_apply_apply] using hgoal

end RLSOperatorAndShadows

end Papers.arxiv_2310_16921
