module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam Burke, Stefan Güttel, "Krylov Subspace
   Recycling with Randomized Sketching for Matrix Functions", arXiv:2308.02290v2,
   https://arxiv.org/abs/2308.02290v2, DOI: https://doi.org/10.1137/23m1595904. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Papers.arxiv_2308_02290.Defs

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Randomized Sketching, Basis Whitening, and Sketched Rayleigh–Ritz Updates

This module formalizes Section 3 of Burke and Güttel (2024), *Krylov Subspace Recycling with
Randomized Sketching for Matrix Functions* (`arXiv:2308.02290`), covering:

1. **Subspace embeddings and approximate inner-product equivalence**: equivalence between the
   Euclidean norm-distortion condition for an `ε`-subspace embedding and approximate inner-product
   preservation over `𝕜 ∈ {ℝ, ℂ}` (with its real two-sided specialization), together with
   full-column-rank preservation, nonsingularity of the sketched Gram matrix, and the closed-form
   Moore–Penrose pseudoinverse of `S * V` for non-orthogonal bases `V`.
2. **Sketched augmented FOM, basis whitening, and sketched GMRES-type approximants**: thin-QR
   pseudoinverse identity `(S * V).pinv = R⁻¹ * Qᴴ`, spectral similarity and exact algebraic
   equality between `sketchedFOMApprox` and `whitenedSketchedFOMApprox`, right basis-change
   invariance under invertible `T`, reduction to `augmentedFOMApprox` for isometric sketches
   `Sᴴ * S = 1`, and the corresponding isometry reduction and basis-change invariance for the
   closed-form sketched GMRES-type approximant `sketchedGMRESTypeApprox`.
3. **Sketched Rayleigh–Ritz (sRR) subspace updating and Algorithm 2 (`srFOM`)**: Frobenius
   least-squares optimality and unique minimum-Frobenius-norm characterization of
   `M_hat = (S * V).pinv * (S * A * V)`, uniqueness under injective `(S * V).mulVec` (in
   particular under an `ε`-subspace embedding), thin-QR whitened representation, partial Schur
   update identities, exact sketched Petrov–Galerkin orthogonality of the partial Schur residual,
   and equivalence between the unwhitened and whitened partial Schur equations.
4. **Intended-domain non-vacuity witness**: an explicit witness on `Fin 3`, `Fin 2`, `Fin 2`, and
   `Fin 1` over `ℂ` exhibiting a dense `(1/2)`-subspace embedding `S`, a non-orthogonal
   full-column-rank basis `V`, a nontrivial thin QR factorization `S * V = Q * R`, a non-diagonal
   matrix `A`, a proper open spectral neighborhood `U`, and a nontrivial partial Schur update
   `(X, T)` jointly satisfying the whitening and sRR hypotheses.

## Main declarations

- `isSubspaceEmbedding_iff_norm_inner_sub_le`, `isSubspaceEmbedding_iff_real_inner_bounds`,
  `subspaceEmbedding_mulVec_injective`, `subspaceEmbedding_isUnit_sketchedGram`,
  `subspaceEmbedding_pinv_mul_eq`, `subspaceEmbedding_pinv_mul_self`:
  `ε`-subspace embedding equivalences and full-column-rank sketched Gram identities.
- `pinv_eq_inv_mul_conjTranspose_of_qr`, `spectrum_whitenedSketchedFOM_eq`,
  `sketchedFOMApprox_eq_whitenedSketchedFOMApprox`, `pinv_mul_unit_of_mulVec_injective`,
  `spectrum_sketchedFOM_right_mul_unit`, `sketchedFOMApprox_right_mul_unit`,
  `pinv_isometry_mul`, `sketchedFOMApprox_eq_augmentedFOMApprox_of_isometry`:
  whitening equivalence, basis invariance, and isometric reduction of sketched augmented FOM.
- `sketchedGMRESTypeApprox_eq_bubnovGalerkin_of_isometry`,
  `spectrum_sketchedGMRESType_right_mul_unit`, `sketchedGMRESTypeApprox_right_mul_unit`:
  isometric reduction and basis invariance of the sketched GMRES-type approximant.
- `srr_leastSquares_minimizer`, `srr_leastSquares_min_frobenius_norm_sq`,
  `srr_leastSquares_min_frobenius_norm`, `srr_leastSquares_unique_of_mulVec_injective`,
  `srr_leastSquares_existsUnique_of_subspaceEmbedding`, `srr_matrix_eq_whitened`,
  `srr_update_sketch`, `srr_update_sketch_mul_eq`, `srr_partial_schur_residual_orthog`,
  `srr_update_whitened_schur`, `srr_update_pinv_iff_whitened_schur`,
  `srr_update_sketch_orthonormal_of_qr`:
  sRR Frobenius least-squares optimality, minimum-norm uniqueness, and partial Schur updates.
- `exists_intended_domain_whitening_and_srr_witness`:
  concrete `Fin 3`/`Fin 2`/`Fin 1` intended-domain non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2308.02290`):
  - Section 3 (`\label{sec:sketch}`), `\label{eq:sketch}` (`main.tex:415`--`418`),
    `\label{eq:sketch_innerproduct}` (`main.tex:420`--`425`):
    `isSubspaceEmbedding_iff_norm_inner_sub_le`, `isSubspaceEmbedding_iff_real_inner_bounds`,
    `subspaceEmbedding_mulVec_injective`, `subspaceEmbedding_isUnit_sketchedGram`,
    `subspaceEmbedding_pinv_mul_eq`.
  - `\label{eq:afom2sketch}` (`main.tex:429`--`432`), `\label{eq:afom2sketchwhite}`
    (`main.tex:433`--`437`): `pinv_eq_inv_mul_conjTranspose_of_qr`,
    `spectrum_whitenedSketchedFOM_eq`, `sketchedFOMApprox_eq_whitenedSketchedFOMApprox`,
    `sketchedFOMApprox_right_mul_unit`, `sketchedFOMApprox_eq_augmentedFOMApprox_of_isometry`.
  - Remark (`\label{eq:sgmres}`, `main.tex:441`--`449`):
    `sketchedGMRESTypeApprox_eq_bubnovGalerkin_of_isometry`,
    `sketchedGMRESTypeApprox_right_mul_unit`.
  - Section 3.1 (`\label{sec:sRR}`), `\label{eq:srr}` (`main.tex:455`--`462`),
    partial Schur update (`main.tex:463`--`471`), Algorithm `\label{alg:srFOM}`
    (`main.tex:475`--`495`): `srr_leastSquares_minimizer`, `srr_leastSquares_min_frobenius_norm`,
    `srr_leastSquares_unique_of_mulVec_injective`, `srr_matrix_eq_whitened`,
    `srr_update_sketch`, `srr_update_sketch_mul_eq`, `srr_partial_schur_residual_orthog`,
    `srr_update_whitened_schur`, `srr_update_pinv_iff_whitened_schur`.
-/

public section

namespace Papers.arxiv_2308_02290

open Complex Matrix TauCeti TauCeti.HolomorphicFunctions TopologicalSpace
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Part A: `ε`-Subspace Embeddings and Inner-Product Equivalence -/

section SubspaceEmbeddingEquiv

/-- An `ε`-subspace embedding for a subspace `Y` over `𝕜 ∈ {ℝ, ℂ}` is equivalent to `0 ≤ ε < 1`
together with approximate preservation of all Euclidean inner products on `Y`:
`‖⟪u, v⟫_𝕜 - ⟪S u, S v⟫_𝕜‖ ≤ ε * ‖u‖ * ‖v‖` for all `u, v ∈ Y`. -/
theorem isSubspaceEmbedding_iff_norm_inner_sub_le
    {s N 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype N] [DecidableEq N]
    (S : Matrix s N 𝕜) (Y : Submodule 𝕜 (EuclideanSpace 𝕜 N)) (ε : ℝ) :
    S.IsSubspaceEmbedding Y ε ↔
      0 ≤ ε ∧ ε < 1 ∧ ∀ u ∈ Y, ∀ v ∈ Y,
        ‖⟪u, v⟫_𝕜 - ⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_𝕜‖ ≤ ε * ‖u‖ * ‖v‖ := by
  refine ⟨fun hS ↦ ⟨hS.nonneg, hS.lt_one, fun u hu v hv ↦ hS.norm_inner_sub_le hu hv⟩, ?_⟩
  rintro ⟨h0, h1, hinner⟩
  refine Matrix.isSubspaceEmbedding_iff.mpr ⟨h0, h1, fun y hy ↦ ?_⟩
  have hyy := hinner y hy y hy
  have hdiff :
      ⟪y, y⟫_𝕜 - ⟪S.toEuclideanLin y, S.toEuclideanLin y⟫_𝕜 =
        ((‖y‖ ^ 2 - ‖S.toEuclideanLin y‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_sub]
  rw [hdiff, RCLike.norm_ofReal] at hyy
  have habs := abs_le.mp hyy
  exact ⟨by nlinarith, by nlinarith⟩

/-- Real specialization of `isSubspaceEmbedding_iff_norm_inner_sub_le`: a real matrix
`S : Matrix s N ℝ` is an `ε`-subspace embedding for `Y` if and only if `0 ≤ ε < 1` and
`⟪u, v⟫_ℝ - ε * ‖u‖ * ‖v‖ ≤ ⟪S u, S v⟫_ℝ ≤ ⟪u, v⟫_ℝ + ε * ‖u‖ * ‖v‖` for all `u, v ∈ Y`. -/
theorem isSubspaceEmbedding_iff_real_inner_bounds
    {s N : Type*} [Fintype s] [Fintype N] [DecidableEq N]
    (S : Matrix s N ℝ) (Y : Submodule ℝ (EuclideanSpace ℝ N)) (ε : ℝ) :
    S.IsSubspaceEmbedding Y ε ↔
      0 ≤ ε ∧ ε < 1 ∧ ∀ u ∈ Y, ∀ v ∈ Y,
        ⟪u, v⟫_ℝ - ε * ‖u‖ * ‖v‖ ≤ ⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_ℝ ∧
          ⟪S.toEuclideanLin u, S.toEuclideanLin v⟫_ℝ ≤ ⟪u, v⟫_ℝ + ε * ‖u‖ * ‖v‖ := by
  rw [isSubspaceEmbedding_iff_norm_inner_sub_le]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- If `S` is an `ε`-subspace embedding for the column space of a full-column-rank (possibly
non-orthogonal) basis matrix `V`, then `S * V` also has injective `mulVec`. -/
theorem subspaceEmbedding_mulVec_injective
    {s N d 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    {S : Matrix s N 𝕜} {V : Matrix N d 𝕜} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε)
    (hV : Function.Injective V.mulVec) :
    Function.Injective (S * V).mulVec := by
  intro x y hxy
  have hcomp :
      S.toEuclideanLin (V.toEuclideanLin (WithLp.toLp 2 x)) =
        S.toEuclideanLin (V.toEuclideanLin (WithLp.toLp 2 y)) := by
    apply WithLp.ofLp_injective 2
    simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, ← mulVec_mulVec] using hxy
  have hVx : V.toEuclideanLin (WithLp.toLp 2 x) = V.toEuclideanLin (WithLp.toLp 2 y) :=
    hS.injOn ⟨WithLp.toLp 2 x, rfl⟩ ⟨WithLp.toLp 2 y, rfl⟩ hcomp
  apply hV
  simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp] using congrArg WithLp.ofLp hVx

/-- If `S` is an `ε`-subspace embedding for the column space of a full-column-rank matrix `V`,
then the sketched Gram matrix `(S * V)ᴴ * (S * V)` is invertible (`IsUnit`). -/
theorem subspaceEmbedding_isUnit_sketchedGram
    {s N d 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    {S : Matrix s N 𝕜} {V : Matrix N d 𝕜} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε)
    (hV : Function.Injective V.mulVec) :
    IsUnit ((S * V)ᴴ * (S * V)) :=
  (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (S * V)).mpr
    (subspaceEmbedding_mulVec_injective hS hV)

/-- If `S` is an `ε`-subspace embedding for the column space of a full-column-rank matrix `V`,
then `(S * V).pinv = ((S * V)ᴴ * (S * V))⁻¹ * (S * V)ᴴ`. -/
theorem subspaceEmbedding_pinv_mul_eq
    {s N d 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    {S : Matrix s N 𝕜} {V : Matrix N d 𝕜} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε)
    (hV : Function.Injective V.mulVec) :
    (S * V).pinv = ((S * V)ᴴ * (S * V))⁻¹ * (S * V)ᴴ :=
  Matrix.pinv_eq_of_mulVec_injective (subspaceEmbedding_mulVec_injective hS hV)

/-- If `S` is an `ε`-subspace embedding for the column space of a full-column-rank matrix `V`,
then `(S * V).pinv` is a left inverse of `S * V`. -/
theorem subspaceEmbedding_pinv_mul_self
    {s N d 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    {S : Matrix s N 𝕜} {V : Matrix N d 𝕜} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε)
    (hV : Function.Injective V.mulVec) :
    (S * V).pinv * (S * V) = 1 := by
  have hdet : IsUnit ((S * V)ᴴ * (S * V)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (subspaceEmbedding_isUnit_sketchedGram hS hV)
  rw [subspaceEmbedding_pinv_mul_eq hS hV, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet]

end SubspaceEmbeddingEquiv

/-! ### Part B: Sketched Augmented FOM, Basis Whitening, and Sketched GMRES-Type -/

section SketchedFOMAndGMRES

private lemma pinv_mul_self_of_mulVec_injective {s d 𝕜 : Type*} [RCLike 𝕜]
    [Fintype s] [Fintype d] [DecidableEq d]
    {M : Matrix s d 𝕜} (hM : Function.Injective M.mulVec) :
    M.pinv * M = 1 := by
  have hdet : IsUnit (Mᴴ * M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hM)
  rw [Matrix.pinv_eq_of_mulVec_injective hM, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

private lemma inv_conjTranspose_mul_mul {d 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [DecidableEq d]
    {T M : Matrix d d 𝕜} (hT : IsUnit T) (hM : IsUnit M) :
    (Tᴴ * M * T)⁻¹ = T⁻¹ * M⁻¹ * (Tᴴ)⁻¹ := by
  have hdetT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdetTH : IsUnit Tᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hdetT.map (starRingEnd 𝕜)
  refine Matrix.inv_eq_right_inv ?_
  calc (Tᴴ * M * T) * (T⁻¹ * M⁻¹ * (Tᴴ)⁻¹)
      = Tᴴ * M * (T * T⁻¹) * M⁻¹ * (Tᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Tᴴ * (M * M⁻¹) * (Tᴴ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv T hdetT, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = Tᴴ * (Tᴴ)⁻¹ := by rw [Matrix.mul_nonsing_inv M hdetM, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv Tᴴ hdetTH

/-- **Thin-QR pseudoinverse formula**: if `S * V = Q * R` with orthonormal columns `Qᴴ * Q = 1`
and invertible square factor `IsUnit R`, then `(S * V).pinv = R⁻¹ * Qᴴ`. -/
theorem pinv_eq_inv_mul_conjTranspose_of_qr
    {N d s 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d] [DecidableEq d] [Fintype s]
    {S : Matrix s N 𝕜} {V : Matrix N d 𝕜} {Q : Matrix s d 𝕜} {R : Matrix d d 𝕜}
    (hQR : S * V = Q * R) (hQ : Qᴴ * Q = 1) (hR : IsUnit R) :
    (S * V).pinv = R⁻¹ * Qᴴ := by
  rw [hQR, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hAG : (Q * R) * (R⁻¹ * Qᴴ) = Q * Qᴴ := by
    calc (Q * R) * (R⁻¹ * Qᴴ)
        = Q * (R * R⁻¹) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᴴ := by rw [Matrix.mul_nonsing_inv R hdet, Matrix.mul_one]
  have hGA : (R⁻¹ * Qᴴ) * (Q * R) = 1 := by
    calc (R⁻¹ * Qᴴ) * (Q * R)
        = R⁻¹ * (Qᴴ * Q) * R := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * R := by rw [hQ, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul R hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hGA, Matrix.mul_one]
  · rw [hGA, Matrix.one_mul]
  · rw [hAG]
    exact Matrix.isHermitian_mul_conjTranspose_self Q
  · rw [hGA]
    exact Matrix.isHermitian_one

/-- Under a thin QR factorization `S * V = Q * R` (`Qᴴ * Q = 1`, `IsUnit R`), the whitened reduced
matrix `Qᴴ * (S * A * V) * R⁻¹` is similar to `(S * V).pinv * (S * A * V)` via `R`, and hence has
the exact same complex spectrum. -/
theorem spectrum_whitenedSketchedFOM_eq
    {N d s : Type*} [Fintype N] [Fintype d] [DecidableEq d] [Fintype s]
    {A : Matrix N N ℂ} {V : Matrix N d ℂ} {S : Matrix s N ℂ}
    {Q : Matrix s d ℂ} {R : Matrix d d ℂ}
    (hQR : S * V = Q * R) (hQ : Qᴴ * Q = 1) (hR : IsUnit R) :
    spectrum ℂ (Qᴴ * (S * A * V) * R⁻¹) = spectrum ℂ ((S * V).pinv * (S * A * V)) := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hsim : (S * V).pinv * (S * A * V) = R⁻¹ * (Qᴴ * (S * A * V) * R⁻¹) * R := by
    calc (S * V).pinv * (S * A * V)
        = R⁻¹ * Qᴴ * (S * A * V) := by rw [pinv_eq_inv_mul_conjTranspose_of_qr hQR hQ hR]
      _ = R⁻¹ * Qᴴ * (S * A * V) * (R⁻¹ * R) := by
            rw [Matrix.nonsing_inv_mul R hdet, Matrix.mul_one]
      _ = R⁻¹ * (Qᴴ * (S * A * V) * R⁻¹) * R := by simp only [Matrix.mul_assoc]
  rw [hsim, spectrum_inv_mul_mul_eq _ hR]

/-- **Basis whitening equivalence for sketched augmented FOM**: under a thin QR factorization
`S * V = Q * R` with `Qᴴ * Q = 1` and `IsUnit R`, the unwhitened sketched FOM approximant equals
the whitened sketched FOM approximant. -/
theorem sketchedFOMApprox_eq_whitenedSketchedFOMApprox
    {N d s : Type*} [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (Q : Matrix s d ℂ) (R : Matrix d d ℂ) (b : EuclideanSpace ℂ N)
    (hQR : S * V = Q * R) (hQ : Qᴴ * Q = 1) (hR : IsUnit R)
    (hspec : spectrum ℂ ((S * V).pinv * (S * A * V)) ⊆ U)
    (hspec' : spectrum ℂ (Qᴴ * (S * A * V) * R⁻¹) ⊆ U := by
      rwa [spectrum_whitenedSketchedFOM_eq hQR hQ hR]) :
    sketchedFOMApprox U f A V S b hspec =
      whitenedSketchedFOMApprox U f A V S Q R b hspec' := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hpinv : (S * V).pinv = R⁻¹ * Qᴴ := pinv_eq_inv_mul_conjTranspose_of_qr hQR hQ hR
  have hsim : (S * V).pinv * (S * A * V) = R⁻¹ * (Qᴴ * (S * A * V) * R⁻¹) * R := by
    calc (S * V).pinv * (S * A * V)
        = R⁻¹ * Qᴴ * (S * A * V) := by rw [hpinv]
      _ = R⁻¹ * Qᴴ * (S * A * V) * (R⁻¹ * R) := by
            rw [Matrix.nonsing_inv_mul R hdet, Matrix.mul_one]
      _ = R⁻¹ * (Qᴴ * (S * A * V) * R⁻¹) * R := by simp only [Matrix.mul_assoc]
  have hspecConj : spectrum ℂ (R⁻¹ * (Qᴴ * (S * A * V) * R⁻¹) * R) ⊆ U := by
    rwa [← hsim]
  have hfun :
      holoMatrixFun U f ((S * V).pinv * (S * A * V)) hspec =
        R⁻¹ * holoMatrixFun U f (Qᴴ * (S * A * V) * R⁻¹) hspec' * R := by
    rw [holoMatrixFun_congr_matrix U f hsim hspec hspecConj,
      holoMatrixFun_conj U f (Qᴴ * (S * A * V) * R⁻¹) hR hspec' hspecConj]
  rw [sketchedFOMApprox_def, whitenedSketchedFOMApprox_def]
  congr 2
  calc V * holoMatrixFun U f ((S * V).pinv * (S * A * V)) hspec * (S * V).pinv * S
      = V * (R⁻¹ * holoMatrixFun U f (Qᴴ * (S * A * V) * R⁻¹) hspec' * R) *
          (R⁻¹ * Qᴴ) * S := by rw [hfun, hpinv]
    _ = V * (R⁻¹ * holoMatrixFun U f (Qᴴ * (S * A * V) * R⁻¹) hspec' *
          (R * R⁻¹) * Qᴴ * S) := by simp only [Matrix.mul_assoc]
    _ = V * (R⁻¹ * holoMatrixFun U f (Qᴴ * (S * A * V) * R⁻¹) hspec' * Qᴴ * S) := by
          rw [Matrix.mul_nonsing_inv R hdet, Matrix.mul_one]

/-- Right multiplication of a full-column-rank matrix `M` by an invertible matrix `T` satisfies
`(M * T).pinv = T⁻¹ * M.pinv`. -/
theorem pinv_mul_unit_of_mulVec_injective
    {s d 𝕜 : Type*} [RCLike 𝕜] [Fintype s] [Fintype d] [DecidableEq d]
    {M : Matrix s d 𝕜} {T : Matrix d d 𝕜}
    (hM : Function.Injective M.mulVec) (hT : IsUnit T) :
    (M * T).pinv = T⁻¹ * M.pinv := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hAG : (M * T) * (T⁻¹ * M.pinv) = M * M.pinv := by
    calc (M * T) * (T⁻¹ * M.pinv)
        = M * (T * T⁻¹) * M.pinv := by simp only [Matrix.mul_assoc]
      _ = M * M.pinv := by rw [Matrix.mul_nonsing_inv T hdet, Matrix.mul_one]
  have hGA : (T⁻¹ * M.pinv) * (M * T) = 1 := by
    calc (T⁻¹ * M.pinv) * (M * T)
        = T⁻¹ * (M.pinv * M) * T := by simp only [Matrix.mul_assoc]
      _ = T⁻¹ * T := by rw [pinv_mul_self_of_mulVec_injective hM, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul T hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hGA, Matrix.mul_one]
  · rw [hGA, Matrix.one_mul]
  · rw [hAG]
    exact Matrix.isHermitian_mul_pinv M
  · rw [hGA]
    exact Matrix.isHermitian_one

/-- When `S * V` has full column rank, changing the basis `V ↦ V * T` by an invertible matrix `T`
leaves the spectrum of the sketched reduced matrix `(S * V).pinv * (S * A * V)` unchanged. -/
theorem spectrum_sketchedFOM_right_mul_unit
    {N d s : Type*} [Fintype N] [Fintype d] [DecidableEq d] [Fintype s]
    {A : Matrix N N ℂ} {V : Matrix N d ℂ} {S : Matrix s N ℂ} {T : Matrix d d ℂ}
    (hSV : Function.Injective (S * V).mulVec) (hT : IsUnit T) :
    spectrum ℂ ((S * (V * T)).pinv * (S * A * (V * T))) =
      spectrum ℂ ((S * V).pinv * (S * A * V)) := by
  have hsim :
      (S * (V * T)).pinv * (S * A * (V * T)) = T⁻¹ * ((S * V).pinv * (S * A * V)) * T := by
    calc (S * (V * T)).pinv * (S * A * (V * T))
        = ((S * V) * T).pinv * ((S * A * V) * T) := by simp only [Matrix.mul_assoc]
      _ = (T⁻¹ * (S * V).pinv) * ((S * A * V) * T) := by
            rw [pinv_mul_unit_of_mulVec_injective hSV hT]
      _ = T⁻¹ * ((S * V).pinv * (S * A * V)) * T := by simp only [Matrix.mul_assoc]
  rw [hsim, spectrum_inv_mul_mul_eq _ hT]

/-- **Basis-change invariance of sketched augmented FOM**: when `S * V` has full column rank and
`T` is invertible, replacing `V` by `V * T` leaves `sketchedFOMApprox` invariant. -/
theorem sketchedFOMApprox_right_mul_unit
    {N d s : Type*} [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ) (T : Matrix d d ℂ)
    (b : EuclideanSpace ℂ N)
    (hSV : Function.Injective (S * V).mulVec) (hT : IsUnit T)
    (hspec : spectrum ℂ ((S * V).pinv * (S * A * V)) ⊆ U)
    (hspecT : spectrum ℂ ((S * (V * T)).pinv * (S * A * (V * T))) ⊆ U := by
      rwa [spectrum_sketchedFOM_right_mul_unit hSV hT]) :
    sketchedFOMApprox U f A (V * T) S b hspecT = sketchedFOMApprox U f A V S b hspec := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hpinv : (S * (V * T)).pinv = T⁻¹ * (S * V).pinv := by
    rw [← Matrix.mul_assoc, pinv_mul_unit_of_mulVec_injective hSV hT]
  have hsim :
      (S * (V * T)).pinv * (S * A * (V * T)) = T⁻¹ * ((S * V).pinv * (S * A * V)) * T := by
    rw [hpinv]
    simp only [Matrix.mul_assoc]
  have hspecConj : spectrum ℂ (T⁻¹ * ((S * V).pinv * (S * A * V)) * T) ⊆ U := by
    rwa [← hsim]
  have hfun :
      holoMatrixFun U f ((S * (V * T)).pinv * (S * A * (V * T))) hspecT =
        T⁻¹ * holoMatrixFun U f ((S * V).pinv * (S * A * V)) hspec * T := by
    rw [holoMatrixFun_congr_matrix U f hsim hspecT hspecConj,
      holoMatrixFun_conj U f ((S * V).pinv * (S * A * V)) hT hspec hspecConj]
  rw [sketchedFOMApprox_def, sketchedFOMApprox_def]
  congr 2
  calc (V * T) * holoMatrixFun U f ((S * (V * T)).pinv * (S * A * (V * T))) hspecT *
          (S * (V * T)).pinv * S
      = (V * T) * (T⁻¹ * holoMatrixFun U f ((S * V).pinv * (S * A * V)) hspec * T) *
          (T⁻¹ * (S * V).pinv) * S := by rw [hfun, hpinv]
    _ = V * (T * T⁻¹) * holoMatrixFun U f ((S * V).pinv * (S * A * V)) hspec *
          (T * T⁻¹) * (S * V).pinv * S := by simp only [Matrix.mul_assoc]
    _ = V * holoMatrixFun U f ((S * V).pinv * (S * A * V)) hspec * (S * V).pinv * S := by
          rw [Matrix.mul_nonsing_inv T hdet, Matrix.mul_one, Matrix.mul_one]

/-- Left multiplication by an isometric matrix `S` (`Sᴴ * S = 1`) satisfies
`(S * V).pinv = V.pinv * Sᴴ` for every matrix `V`. -/
theorem pinv_isometry_mul
    {N d s 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [DecidableEq N] [Fintype d] [Fintype s]
    {S : Matrix s N 𝕜} {V : Matrix N d 𝕜} (hS : Sᴴ * S = 1) :
    (S * V).pinv = V.pinv * Sᴴ := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hGA : (V.pinv * Sᴴ) * (S * V) = V.pinv * V := by
    calc (V.pinv * Sᴴ) * (S * V)
        = V.pinv * (Sᴴ * S) * V := by simp only [Matrix.mul_assoc]
      _ = V.pinv * V := by rw [hS, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (S * V) * (V.pinv * Sᴴ) * (S * V)
        = (S * V) * ((V.pinv * Sᴴ) * (S * V)) := Matrix.mul_assoc _ _ _
      _ = S * (V * V.pinv * V) := by rw [hGA]; simp only [Matrix.mul_assoc]
      _ = S * V := by rw [Matrix.mul_pinv_mul_self]
  · calc (V.pinv * Sᴴ) * (S * V) * (V.pinv * Sᴴ)
        = (V.pinv * V * V.pinv) * Sᴴ := by rw [hGA]; simp only [Matrix.mul_assoc]
      _ = V.pinv * Sᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · have hAG : (S * V) * (V.pinv * Sᴴ) = S * (V * V.pinv) * Sᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hAG]
    exact Matrix.isHermitian_mul_mul_conjTranspose S (Matrix.isHermitian_mul_pinv V)
  · rw [hGA]
    exact Matrix.isHermitian_pinv_mul V

/-- When the sketching matrix `S` is an isometry (`Sᴴ * S = 1`), the sketched augmented FOM
approximant reduces identically to the exact `augmentedFOMApprox`. -/
theorem sketchedFOMApprox_eq_augmentedFOMApprox_of_isometry
    {N d s : Type*} [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ) (b : EuclideanSpace ℂ N)
    (hS : Sᴴ * S = 1)
    (hspec : spectrum ℂ ((S * V).pinv * (S * A * V)) ⊆ U)
    (hspec' : spectrum ℂ (V.pinv * A * V) ⊆ U := by
      have hred : (S * V).pinv * (S * A * V) = V.pinv * A * V := by
        rw [pinv_isometry_mul hS]
        calc V.pinv * Sᴴ * (S * A * V)
            = V.pinv * (Sᴴ * S) * A * V := by simp only [Matrix.mul_assoc]
          _ = V.pinv * A * V := by rw [hS, Matrix.mul_one]
      rwa [← hred]) :
    sketchedFOMApprox U f A V S b hspec = augmentedFOMApprox U f A V b hspec' := by
  have hpinv : (S * V).pinv = V.pinv * Sᴴ := pinv_isometry_mul hS
  have hred : (S * V).pinv * (S * A * V) = V.pinv * A * V := by
    rw [hpinv]
    calc V.pinv * Sᴴ * (S * A * V)
        = V.pinv * (Sᴴ * S) * A * V := by simp only [Matrix.mul_assoc]
      _ = V.pinv * A * V := by rw [hS, Matrix.mul_one]
  have hps : (S * V).pinv * S = V.pinv := by
    rw [hpinv, Matrix.mul_assoc, hS, Matrix.mul_one]
  rw [sketchedFOMApprox_def, augmentedFOMApprox_def]
  congr 1
  rw [holoMatrixFun_congr_matrix U f hred hspec hspec', Matrix.mul_assoc _ (S * V).pinv S, hps]

/-- When `S` is an isometry (`Sᴴ * S = 1`) and `W = A * V`, the closed-form sketched GMRES-type
approximant `sketchedGMRESTypeApprox` reduces identically to the Bubnov–Galerkin harmonic
approximant `bubnovGalerkinApprox` with test basis `A * V`. -/
theorem sketchedGMRESTypeApprox_eq_bubnovGalerkin_of_isometry
    {N d s : Type*} [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ) (b : EuclideanSpace ℂ N)
    (hS : Sᴴ * S = 1)
    (hspec : spectrum ℂ
      (((S * (A * V))ᴴ * (S * V))⁻¹ * ((S * (A * V))ᴴ * (S * (A * V)))) ⊆ U)
    (hspec' : spectrum ℂ (bubnovGalerkinReduced A V (A * V)) ⊆ U := by
      have h1 : (S * (A * V))ᴴ * (S * V) = (A * V)ᴴ * V := by
        calc (S * (A * V))ᴴ * (S * V)
            = (A * V)ᴴ * (Sᴴ * S) * V := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = (A * V)ᴴ * V := by rw [hS, Matrix.mul_one]
      have h2 : (S * (A * V))ᴴ * (S * (A * V)) = (A * V)ᴴ * (A * V) := by
        calc (S * (A * V))ᴴ * (S * (A * V))
            = (A * V)ᴴ * (Sᴴ * S) * (A * V) := by
                rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = (A * V)ᴴ * (A * V) := by rw [hS, Matrix.mul_one]
      have hred :
          ((S * (A * V))ᴴ * (S * V))⁻¹ * ((S * (A * V))ᴴ * (S * (A * V))) =
            bubnovGalerkinReduced A V (A * V) := by
        rw [h1, h2, bubnovGalerkinReduced_def]
        simp only [Matrix.mul_assoc]
      rwa [← hred]) :
    sketchedGMRESTypeApprox U f V (A * V) S b hspec =
      bubnovGalerkinApprox U f A V (A * V) b hspec' := by
  have h1 : (S * (A * V))ᴴ * (S * V) = (A * V)ᴴ * V := by
    calc (S * (A * V))ᴴ * (S * V)
        = (A * V)ᴴ * (Sᴴ * S) * V := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (A * V)ᴴ * V := by rw [hS, Matrix.mul_one]
  have h2 : (S * (A * V))ᴴ * (S * (A * V)) = (A * V)ᴴ * (A * V) := by
    calc (S * (A * V))ᴴ * (S * (A * V))
        = (A * V)ᴴ * (Sᴴ * S) * (A * V) := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (A * V)ᴴ * (A * V) := by rw [hS, Matrix.mul_one]
  have h3 : (S * (A * V))ᴴ * S = (A * V)ᴴ := by
    calc (S * (A * V))ᴴ * S
        = (A * V)ᴴ * (Sᴴ * S) := by rw [conjTranspose_mul, Matrix.mul_assoc]
      _ = (A * V)ᴴ := by rw [hS, Matrix.mul_one]
  have hred :
      ((S * (A * V))ᴴ * (S * V))⁻¹ * ((S * (A * V))ᴴ * (S * (A * V))) =
        bubnovGalerkinReduced A V (A * V) := by
    rw [h1, h2, bubnovGalerkinReduced_def]
    simp only [Matrix.mul_assoc]
  rw [sketchedGMRESTypeApprox_def, bubnovGalerkinApprox_def]
  congr 1
  rw [holoMatrixFun_congr_matrix U f hred hspec hspec', h1,
    Matrix.mul_assoc _ (S * (A * V))ᴴ S, h3]

/-- Simultaneous right basis change `(V, W) ↦ (V * T, W * T)` by an invertible matrix `T` preserves
the spectrum of the sketched GMRES-type reduced matrix whenever `(S * W)ᴴ * (S * V)` is
invertible. -/
theorem spectrum_sketchedGMRESType_right_mul_unit
    {N d s : Type*} [Fintype N] [Fintype d] [DecidableEq d] [Fintype s]
    {V W : Matrix N d ℂ} {S : Matrix s N ℂ} {T : Matrix d d ℂ}
    (hT : IsUnit T) (hSWV : IsUnit ((S * W)ᴴ * (S * V))) :
    spectrum ℂ (((S * (W * T))ᴴ * (S * (V * T)))⁻¹ * ((S * (W * T))ᴴ * (S * (W * T)))) =
      spectrum ℂ (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) := by
  have hdetT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hdetTH : IsUnit Tᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hdetT.map (starRingEnd ℂ)
  have hSV' : (S * (W * T))ᴴ * (S * (V * T)) = Tᴴ * ((S * W)ᴴ * (S * V)) * T := by
    rw [← Matrix.mul_assoc S W T, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hSW' : (S * (W * T))ᴴ * (S * (W * T)) = Tᴴ * ((S * W)ᴴ * (S * W)) * T := by
    rw [← Matrix.mul_assoc S W T, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsim :
      ((S * (W * T))ᴴ * (S * (V * T)))⁻¹ * ((S * (W * T))ᴴ * (S * (W * T))) =
        T⁻¹ * (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) * T := by
    rw [hSV', hSW', inv_conjTranspose_mul_mul hT hSWV]
    calc T⁻¹ * ((S * W)ᴴ * (S * V))⁻¹ * (Tᴴ)⁻¹ * (Tᴴ * ((S * W)ᴴ * (S * W)) * T)
        = T⁻¹ * ((S * W)ᴴ * (S * V))⁻¹ * ((Tᴴ)⁻¹ * Tᴴ) * ((S * W)ᴴ * (S * W)) * T := by
            simp only [Matrix.mul_assoc]
      _ = T⁻¹ * (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) * T := by
            rw [Matrix.nonsing_inv_mul Tᴴ hdetTH, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hsim, spectrum_inv_mul_mul_eq _ hT]

/-- **Basis-change invariance of the sketched GMRES-type approximant**: for invertible `T` and
invertible `(S * W)ᴴ * (S * V)`, replacing `(V, W)` by `(V * T, W * T)` leaves
`sketchedGMRESTypeApprox` unchanged. -/
theorem sketchedGMRESTypeApprox_right_mul_unit
    {N d s : Type*} [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (V W : Matrix N d ℂ) (S : Matrix s N ℂ) (T : Matrix d d ℂ) (b : EuclideanSpace ℂ N)
    (hT : IsUnit T) (hSWV : IsUnit ((S * W)ᴴ * (S * V)))
    (hspec : spectrum ℂ (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) ⊆ U)
    (hspecT : spectrum ℂ
      (((S * (W * T))ᴴ * (S * (V * T)))⁻¹ * ((S * (W * T))ᴴ * (S * (W * T)))) ⊆ U := by
        rwa [spectrum_sketchedGMRESType_right_mul_unit hT hSWV]) :
    sketchedGMRESTypeApprox U f (V * T) (W * T) S b hspecT =
      sketchedGMRESTypeApprox U f V W S b hspec := by
  have hdetT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hdetTH : IsUnit Tᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hdetT.map (starRingEnd ℂ)
  have hSV' : (S * (W * T))ᴴ * (S * (V * T)) = Tᴴ * ((S * W)ᴴ * (S * V)) * T := by
    rw [← Matrix.mul_assoc S W T, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hSW' : (S * (W * T))ᴴ * (S * (W * T)) = Tᴴ * ((S * W)ᴴ * (S * W)) * T := by
    rw [← Matrix.mul_assoc S W T, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hinv' :
      ((S * (W * T))ᴴ * (S * (V * T)))⁻¹ = T⁻¹ * ((S * W)ᴴ * (S * V))⁻¹ * (Tᴴ)⁻¹ := by
    rw [hSV', inv_conjTranspose_mul_mul hT hSWV]
  have hsim :
      ((S * (W * T))ᴴ * (S * (V * T)))⁻¹ * ((S * (W * T))ᴴ * (S * (W * T))) =
        T⁻¹ * (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) * T := by
    rw [hinv', hSW']
    calc T⁻¹ * ((S * W)ᴴ * (S * V))⁻¹ * (Tᴴ)⁻¹ * (Tᴴ * ((S * W)ᴴ * (S * W)) * T)
        = T⁻¹ * ((S * W)ᴴ * (S * V))⁻¹ * ((Tᴴ)⁻¹ * Tᴴ) * ((S * W)ᴴ * (S * W)) * T := by
            simp only [Matrix.mul_assoc]
      _ = T⁻¹ * (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) * T := by
            rw [Matrix.nonsing_inv_mul Tᴴ hdetTH, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hspecConj :
      spectrum ℂ (T⁻¹ * (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) * T) ⊆ U := by
    rwa [← hsim]
  have hfun :
      holoMatrixFun U f
          (((S * (W * T))ᴴ * (S * (V * T)))⁻¹ * ((S * (W * T))ᴴ * (S * (W * T)))) hspecT =
        T⁻¹ * holoMatrixFun U f (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) hspec * T := by
    rw [holoMatrixFun_congr_matrix U f hsim hspecT hspecConj,
      holoMatrixFun_conj U f _ hT hspec hspecConj]
  rw [sketchedGMRESTypeApprox_def, sketchedGMRESTypeApprox_def]
  congr 2
  have hSWT : (S * (W * T))ᴴ = Tᴴ * (S * W)ᴴ := by
    rw [← Matrix.mul_assoc, conjTranspose_mul]
  calc (V * T) *
        holoMatrixFun U f
          (((S * (W * T))ᴴ * (S * (V * T)))⁻¹ * ((S * (W * T))ᴴ * (S * (W * T)))) hspecT *
        ((S * (W * T))ᴴ * (S * (V * T)))⁻¹ * (S * (W * T))ᴴ * S
      = (V * T) *
          (T⁻¹ * holoMatrixFun U f (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) hspec * T) *
          (T⁻¹ * ((S * W)ᴴ * (S * V))⁻¹ * (Tᴴ)⁻¹) * (Tᴴ * (S * W)ᴴ) * S := by
            rw [hfun, hinv', hSWT]
    _ = V * (T * T⁻¹) *
          holoMatrixFun U f (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) hspec *
          (T * T⁻¹) * ((S * W)ᴴ * (S * V))⁻¹ * ((Tᴴ)⁻¹ * Tᴴ) * (S * W)ᴴ * S := by
            simp only [Matrix.mul_assoc]
    _ = V * holoMatrixFun U f (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) hspec *
          ((S * W)ᴴ * (S * V))⁻¹ * (S * W)ᴴ * S := by
            rw [Matrix.mul_nonsing_inv T hdetT, Matrix.nonsing_inv_mul Tᴴ hdetTH,
              Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]

end SketchedFOMAndGMRES

/-! ### Part C: Sketched Rayleigh–Ritz (sRR) Subspace Update and Algorithm 2 -/

section SketchedRayleighRitz

open scoped Matrix.Norms.Frobenius in
/-- **Sketched Rayleigh–Ritz (sRR) Frobenius least-squares optimality**: the pseudoinverse matrix
`M_hat = (S * V).pinv * (S * A * V)` minimizes `‖S * A * V - S * V * M‖` over all square matrices
`M`. -/
theorem srr_leastSquares_minimizer
    {N d s 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d] [Fintype s]
    (S : Matrix s N 𝕜) (A : Matrix N N 𝕜) (V : Matrix N d 𝕜) (M : Matrix d d 𝕜) :
    ‖S * A * V - S * V * ((S * V).pinv * (S * A * V))‖ ≤ ‖S * A * V - S * V * M‖ := by
  rw [norm_sub_rev (S * A * V), norm_sub_rev (S * A * V)]
  exact Matrix.frobenius_norm_mul_pinv_mul_sub_le (S * V) (S * A * V) M

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean minimum-norm splitting for sRR minimizers**: every Frobenius least-squares
minimizer `M` of `‖S * A * V - S * V * M‖` satisfies
`‖M‖ ^ 2 = ‖M_hat‖ ^ 2 + ‖M - M_hat‖ ^ 2` where `M_hat = (S * V).pinv * (S * A * V)`. -/
theorem srr_leastSquares_min_frobenius_norm_sq
    {N d s 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d] [Fintype s]
    {S : Matrix s N 𝕜} {A : Matrix N N 𝕜} {V : Matrix N d 𝕜} {M : Matrix d d 𝕜}
    (hmin : ‖S * A * V - S * V * M‖ = ‖S * A * V - S * V * ((S * V).pinv * (S * A * V))‖) :
    ‖M‖ ^ 2 =
      ‖(S * V).pinv * (S * A * V)‖ ^ 2 + ‖M - (S * V).pinv * (S * A * V)‖ ^ 2 := by
  let M_hat : Matrix d d 𝕜 := (S * V).pinv * (S * A * V)
  have hsq := Matrix.frobenius_norm_mul_sub_sq_eq_pinv (S * V) (S * A * V) M
  rw [norm_sub_rev (S * V * M), norm_sub_rev (S * V * M_hat), hmin] at hsq
  have hker_norm : ‖(S * V) * (M - M_hat)‖ = 0 := sq_eq_zero_iff.mp (by linarith)
  have hker : (S * V) * (M - M_hat) = 0 := norm_eq_zero.mp hker_norm
  have hproj : ((S * V).pinv * (S * V)) * M_hat = M_hat := by
    dsimp [M_hat]
    rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  have hprojH : M_hatᴴ * ((S * V).pinv * (S * V)) = M_hatᴴ := by
    have h := congrArg conjTranspose hproj
    rwa [conjTranspose_mul, (Matrix.isHermitian_pinv_mul (S * V)).eq] at h
  have hmul0 : M_hatᴴ * (M - M_hat) = 0 := by
    calc M_hatᴴ * (M - M_hat)
        = (M_hatᴴ * ((S * V).pinv * (S * V))) * (M - M_hat) := by rw [hprojH]
      _ = M_hatᴴ * (S * V).pinv * ((S * V) * (M - M_hat)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hker, Matrix.mul_zero]
  have horth : ⟪M_hat, M - M_hat⟫_𝕜 = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hmul0, Matrix.trace_zero]
  have hdecomp : M = M_hat + (M - M_hat) := by abel
  conv_lhs => rw [hdecomp]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth, ← sq, ← sq]

open scoped Matrix.Norms.Frobenius in
/-- **Minimum Frobenius norm property of the sRR solution**: among all matrices `M` minimizing
`‖S * A * V - S * V * M‖`, `M_hat = (S * V).pinv * (S * A * V)` has the unique minimum Frobenius
norm: `‖M_hat‖ ≤ ‖M‖`, with equality if and only if `M = M_hat`. -/
theorem srr_leastSquares_min_frobenius_norm
    {N d s 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d] [Fintype s]
    {S : Matrix s N 𝕜} {A : Matrix N N 𝕜} {V : Matrix N d 𝕜} {M : Matrix d d 𝕜}
    (hmin : ‖S * A * V - S * V * M‖ = ‖S * A * V - S * V * ((S * V).pinv * (S * A * V))‖) :
    ‖(S * V).pinv * (S * A * V)‖ ≤ ‖M‖ ∧
      (‖M‖ = ‖(S * V).pinv * (S * A * V)‖ ↔ M = (S * V).pinv * (S * A * V)) := by
  have hsq := srr_leastSquares_min_frobenius_norm_sq hmin
  have hnonneg : 0 ≤ ‖M - (S * V).pinv * (S * A * V)‖ ^ 2 := sq_nonneg _
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith),
    ⟨fun heq ↦ ?_, fun hM ↦ by rw [hM]⟩⟩
  rw [heq] at hsq
  have hdiff0 : ‖M - (S * V).pinv * (S * A * V)‖ = 0 := sq_eq_zero_iff.mp (by linarith)
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff0)

open scoped Matrix.Norms.Frobenius in
/-- **Uniqueness of the sRR least-squares minimizer under full column rank**: when `(S * V).mulVec`
is injective, `M = (S * V).pinv * (S * A * V)` is the unique minimizer of
`‖S * A * V - S * V * M‖`. -/
theorem srr_leastSquares_unique_of_mulVec_injective
    {N d s 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d] [Fintype s]
    {S : Matrix s N 𝕜} {A : Matrix N N 𝕜} {V : Matrix N d 𝕜}
    (hSV : Function.Injective (S * V).mulVec) (M : Matrix d d 𝕜) :
    ‖S * A * V - S * V * M‖ = ‖S * A * V - S * V * ((S * V).pinv * (S * A * V))‖ ↔
      M = (S * V).pinv * (S * A * V) := by
  refine ⟨fun hmin ↦ ?_, fun hM ↦ by rw [hM]⟩
  classical
  let M_hat : Matrix d d 𝕜 := (S * V).pinv * (S * A * V)
  have hsq := Matrix.frobenius_norm_mul_sub_sq_eq_pinv (S * V) (S * A * V) M
  rw [norm_sub_rev (S * V * M), norm_sub_rev (S * V * M_hat), hmin] at hsq
  have hker : (S * V) * (M - M_hat) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  refine sub_eq_zero.mp ?_
  calc M - M_hat
      = ((S * V).pinv * (S * V)) * (M - M_hat) := by
          rw [pinv_mul_self_of_mulVec_injective hSV, Matrix.one_mul]
    _ = (S * V).pinv * ((S * V) * (M - M_hat)) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hker, Matrix.mul_zero]

open scoped Matrix.Norms.Frobenius in
/-- When `S` is an `ε`-subspace embedding for the column space of a full-column-rank matrix `V`,
there exists a unique global Frobenius minimizer of `M ↦ ‖S * A * V - S * V * M‖`. -/
theorem srr_leastSquares_existsUnique_of_subspaceEmbedding
    {N d s 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d]
    [Fintype s]
    {S : Matrix s N 𝕜} {V : Matrix N d 𝕜} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε)
    (hV : Function.Injective V.mulVec) (A : Matrix N N 𝕜) :
    ∃! M₀ : Matrix d d 𝕜, ∀ M : Matrix d d 𝕜,
      ‖S * A * V - S * V * M₀‖ ≤ ‖S * A * V - S * V * M‖ := by
  have hSV := subspaceEmbedding_mulVec_injective hS hV
  refine ⟨(S * V).pinv * (S * A * V), srr_leastSquares_minimizer S A V, fun M hM ↦ ?_⟩
  exact (srr_leastSquares_unique_of_mulVec_injective hSV M).mp
    (le_antisymm (hM _) (srr_leastSquares_minimizer S A V M))

/-- **Whitened sRR formula**: under a thin QR factorization `S * V = Q * R` (`Qᴴ * Q = 1`,
`IsUnit R`), the sRR reduced matrix satisfies
`(S * V).pinv * (S * A * V) = R⁻¹ * Qᴴ * (S * A * V)`. -/
theorem srr_matrix_eq_whitened
    {N d s 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d] [DecidableEq d] [Fintype s]
    {S : Matrix s N 𝕜} {A : Matrix N N 𝕜} {V : Matrix N d 𝕜}
    {Q : Matrix s d 𝕜} {R : Matrix d d 𝕜}
    (hQR : S * V = Q * R) (hQ : Qᴴ * Q = 1) (hR : IsUnit R) :
    (S * V).pinv * (S * A * V) = R⁻¹ * Qᴴ * (S * A * V) := by
  rw [pinv_eq_inv_mul_conjTranspose_of_qr hQR hQ hR]

/-- **Sketched augmentation-basis update**: setting `U_new := V * X`, the sketch of the updated
augmentation basis is computed directly from the existing sketch via `S * (V * X) = (S * V) * X`. -/
theorem srr_update_sketch
    {N d s k 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d]
    (S : Matrix s N 𝕜) (V : Matrix N d 𝕜) (X : Matrix d k 𝕜) :
    S * (V * X) = (S * V) * X :=
  (Matrix.mul_assoc S V X).symm

/-- **Fixed-matrix sketch reuse**: when `A` is unchanged between consecutive problems, the sketch
`S * A * (V * X)` of `A` applied to the updated basis `V * X` equals `(S * A * V) * X`, requiring
no additional matrix-vector products with `A` or applications of `S`. -/
theorem srr_update_sketch_mul_eq
    {N d s k 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d]
    (S : Matrix s N 𝕜) (A : Matrix N N 𝕜) (V : Matrix N d 𝕜) (X : Matrix d k 𝕜) :
    S * A * (V * X) = (S * A * V) * X :=
  (Matrix.mul_assoc (S * A) V X).symm

/-- **Exact sketched Petrov–Galerkin orthogonality of the sRR partial Schur residual**: if `(X, T)`
is a partial Schur decomposition `((S * V).pinv * (S * A * V)) * X = X * T` of the sRR matrix, then
the updated basis `U_new = V * X` satisfies `(S * V)ᴴ * (S * A * U_new - S * U_new * T) = 0`. -/
theorem srr_partial_schur_residual_orthog
    {N d s k 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d] [Fintype s] [Fintype k]
    {S : Matrix s N 𝕜} {A : Matrix N N 𝕜} {V : Matrix N d 𝕜}
    {X : Matrix d k 𝕜} {T : Matrix k k 𝕜}
    (hSchur : ((S * V).pinv * (S * A * V)) * X = X * T) :
    (S * V)ᴴ * (S * A * (V * X) - S * (V * X) * T) = 0 := by
  calc (S * V)ᴴ * (S * A * (V * X) - S * (V * X) * T)
      = (S * V)ᴴ * ((S * A * V) * X - (S * V) * (X * T)) := by
          simp only [Matrix.mul_assoc]
    _ = (S * V)ᴴ * ((S * A * V) * X - (S * V) * (((S * V).pinv * (S * A * V)) * X)) := by
          rw [hSchur]
    _ = (S * V)ᴴ * (S * A * V) * X -
          ((S * V)ᴴ * (S * V) * (S * V).pinv) * (S * A * V) * X := by
          rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
    _ = (S * V)ᴴ * (S * A * V) * X - (S * V)ᴴ * (S * A * V) * X := by
          rw [Matrix.conjTranspose_mul_self_mul_pinv]
    _ = 0 := sub_self _

/-- **Whitened partial Schur equivalence**: for any invertible `R`, a partial Schur form
`(R⁻¹ * Qᴴ * (S * A * V)) * X = X * T` of the unwhitened sRR matrix is equivalent to the partial
Schur form `(Qᴴ * (S * A * V) * R⁻¹) * (R * X) = (R * X) * T` of the whitened matrix from
Algorithm 2. -/
theorem srr_update_whitened_schur
    {N d s k 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d] [DecidableEq d] [Fintype s] [Fintype k]
    {S : Matrix s N 𝕜} {A : Matrix N N 𝕜} {V : Matrix N d 𝕜}
    {Q : Matrix s d 𝕜} {R : Matrix d d 𝕜} {X : Matrix d k 𝕜} {T : Matrix k k 𝕜}
    (hR : IsUnit R) :
    (R⁻¹ * Qᴴ * (S * A * V)) * X = X * T ↔
      (Qᴴ * (S * A * V) * R⁻¹) * (R * X) = (R * X) * T := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hcancel : (Qᴴ * (S * A * V) * R⁻¹) * (R * X) = Qᴴ * (S * A * V) * X := by
    calc (Qᴴ * (S * A * V) * R⁻¹) * (R * X)
        = Qᴴ * (S * A * V) * (R⁻¹ * R) * X := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * (S * A * V) * X := by rw [Matrix.nonsing_inv_mul R hdet, Matrix.mul_one]
  rw [hcancel]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (R * ·) h
    calc Qᴴ * (S * A * V) * X
        = (R * R⁻¹) * Qᴴ * (S * A * V) * X := by
            rw [Matrix.mul_nonsing_inv R hdet, Matrix.one_mul]
      _ = R * ((R⁻¹ * Qᴴ * (S * A * V)) * X) := by simp only [Matrix.mul_assoc]
      _ = R * (X * T) := hmul
      _ = (R * X) * T := (Matrix.mul_assoc R X T).symm
  · have hmul := congrArg (R⁻¹ * ·) h
    calc (R⁻¹ * Qᴴ * (S * A * V)) * X
        = R⁻¹ * (Qᴴ * (S * A * V) * X) := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * ((R * X) * T) := hmul
      _ = (R⁻¹ * R) * X * T := by simp only [Matrix.mul_assoc]
      _ = X * T := by rw [Matrix.nonsing_inv_mul R hdet, Matrix.one_mul]

/-- Combining the thin-QR sRR identity with `srr_update_whitened_schur`: under `S * V = Q * R`
(`Qᴴ * Q = 1`, `IsUnit R`), the partial Schur equation for `(S * V).pinv * (S * A * V)` is
equivalent to the partial Schur equation for the whitened operator `Qᴴ * (S * A * V) * R⁻¹` on
`R * X`. -/
theorem srr_update_pinv_iff_whitened_schur
    {N d s k 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d] [DecidableEq d] [Fintype s] [Fintype k]
    {S : Matrix s N 𝕜} {A : Matrix N N 𝕜} {V : Matrix N d 𝕜}
    {Q : Matrix s d 𝕜} {R : Matrix d d 𝕜} {X : Matrix d k 𝕜} {T : Matrix k k 𝕜}
    (hQR : S * V = Q * R) (hQ : Qᴴ * Q = 1) (hR : IsUnit R) :
    ((S * V).pinv * (S * A * V)) * X = X * T ↔
      (Qᴴ * (S * A * V) * R⁻¹) * (R * X) = (R * X) * T := by
  rw [srr_matrix_eq_whitened hQR hQ hR, srr_update_whitened_schur hR]

/-- Under a thin QR factorization `S * V = Q * R` (`Qᴴ * Q = 1`), choosing `X` so that `R * X`
has orthonormal columns (as in a partial Schur form of the whitened matrix) produces an updated
augmentation basis `V * X` whose sketch `S * (V * X)` also has orthonormal columns. -/
theorem srr_update_sketch_orthonormal_of_qr
    {N d s k 𝕜 : Type*} [RCLike 𝕜] [Fintype N] [Fintype d] [DecidableEq d] [Fintype s]
    [DecidableEq k]
    {S : Matrix s N 𝕜} {V : Matrix N d 𝕜} {Q : Matrix s d 𝕜} {R : Matrix d d 𝕜}
    {X : Matrix d k 𝕜}
    (hQR : S * V = Q * R) (hQ : Qᴴ * Q = 1) (hRX : (R * X)ᴴ * (R * X) = 1) :
    (S * (V * X))ᴴ * (S * (V * X)) = 1 := by
  have hSVX : S * (V * X) = Q * (R * X) := by
    rw [← Matrix.mul_assoc, hQR, Matrix.mul_assoc]
  rw [hSVX, conjTranspose_mul]
  calc (R * X)ᴴ * Qᴴ * (Q * (R * X))
      = (R * X)ᴴ * (Qᴴ * Q) * (R * X) := by simp only [Matrix.mul_assoc]
    _ = (R * X)ᴴ * (R * X) := by rw [hQ, Matrix.mul_one]
    _ = 1 := hRX

end SketchedRayleighRitz

/-! ### Intended-Domain Non-Vacuity Witness on `Fin 3`, `Fin 2`, `Fin 1` -/

section NonVacuityWitness

private noncomputable def witnessQ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(3 / 5 : ℂ), -(4 / 5 : ℂ)], ![(4 / 5 : ℂ), (3 / 5 : ℂ)]]

private noncomputable def witnessR : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), (1 : ℂ)], ![0, (1 : ℂ)]]

private noncomputable def witnessRInv : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), -(1 : ℂ)], ![0, (1 : ℂ)]]

private noncomputable def witnessS0 : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of ![![(1 : ℂ), 0, 0], ![0, (1 / 2 : ℂ), (1 / 2 : ℂ)]]

private noncomputable def witnessV : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), (1 : ℂ)], ![0, (1 : ℂ)], ![0, (1 : ℂ)]]

private noncomputable def witnessA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(2 : ℂ), (1 : ℂ), 0], ![0, (3 : ℂ), 0], ![0, 0, (5 : ℂ)]]

private noncomputable def witnessX : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of ![![(1 : ℂ)], ![-(2 : ℂ)]]

private noncomputable def witnessT : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of ![![(4 : ℂ)]]

private lemma witnessQ_orthonormal : witnessQᴴ * witnessQ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessQ, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat] <;> norm_num

private lemma witnessR_mul_inv : witnessR * witnessRInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessR, witnessRInv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma witnessR_isUnit : IsUnit witnessR := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : witnessR.det = 1 := by simp [witnessR, Matrix.det_fin_two]
  rw [hdet]
  exact isUnit_one

private lemma witnessR_inv_eq : witnessR⁻¹ = witnessRInv :=
  Matrix.inv_eq_right_inv witnessR_mul_inv

private lemma witnessS0_mul_V : witnessS0 * witnessV = witnessR := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessS0, witnessV, witnessR, Matrix.mul_apply, Fin.sum_univ_three]; norm_num

private lemma witnessV_mulVec_injective : Function.Injective witnessV.mulVec := by
  intro x y hxy
  have h0 := congrFun hxy 0
  have h1 := congrFun hxy 1
  simp only [witnessV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul,
    zero_add] at h0 h1
  ext i
  fin_cases i
  · exact add_right_cancel (h1 ▸ h0)
  · exact h1

private lemma witnessS_isSubspaceEmbedding :
    (witnessQ * witnessS0).IsSubspaceEmbedding
      (LinearMap.range witnessV.toEuclideanLin) (1 / 2) := by
  refine Matrix.isSubspaceEmbedding_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hQ_norm : ∀ w : EuclideanSpace ℂ (Fin 2), ‖witnessQ.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
    intro w
    have hinner := witnessQ.inner_toEuclideanLin_toEuclideanLin 1 w
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      witnessQ_orthonormal] at hinner
    have hre := congrArg RCLike.re hinner
    simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] using hre
  have hcomp :
      (witnessQ * witnessS0).toEuclideanLin (witnessV.toEuclideanLin x) =
        witnessQ.toEuclideanLin ((witnessS0 * witnessV).toEuclideanLin x) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [hcomp, hQ_norm, witnessS0_mul_V]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  have hv0 : (witnessV.toEuclideanLin x) 0 = x 0 + x 1 := by
    simp [witnessV, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hv1 : (witnessV.toEuclideanLin x) 1 = x 1 := by
    simp [witnessV, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hv2 : (witnessV.toEuclideanLin x) 2 = x 1 := by
    simp [witnessV, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hr0 : (witnessR.toEuclideanLin x) 0 = x 0 + x 1 := by
    simp [witnessR, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hr1 : (witnessR.toEuclideanLin x) 1 = x 1 := by
    simp [witnessR, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
  rw [hv0, hv1, hv2, hr0, hr1]
  constructor <;> nlinarith [sq_nonneg ‖x 0 + x 1‖, sq_nonneg ‖x 1‖]

/-- **Intended-domain non-vacuity witness on `Fin 3`, `Fin 2`, `Fin 1` over `ℂ`**: there exist a
dense `(1/2)`-subspace embedding `S : Matrix (Fin 2) (Fin 3) ℂ`, a non-orthogonal full-column-rank
basis `V : Matrix (Fin 3) (Fin 2) ℂ`, a nontrivial thin QR factorization `S * V = Q * R`, a
non-diagonal matrix `A : Matrix (Fin 3) (Fin 3) ℂ`, a proper open spectral neighborhood `U`, and a
nontrivial partial Schur pair `(X, T)` jointly satisfying the whitening, sRR, and sketched
Petrov–Galerkin orthogonality hypotheses. -/
theorem exists_intended_domain_whitening_and_srr_witness :
    ∃ (S : Matrix (Fin 2) (Fin 3) ℂ) (V : Matrix (Fin 3) (Fin 2) ℂ)
      (Q R : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ)
      (X : Matrix (Fin 2) (Fin 1) ℂ) (T : Matrix (Fin 1) (Fin 1) ℂ)
      (ε : ℝ) (U : Opens ℂ),
      0 < ε ∧ ε < 1 ∧
      S.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε ∧
      Function.Injective V.mulVec ∧ Vᴴ * V ≠ 1 ∧
      S * V = Q * R ∧ Qᴴ * Q = 1 ∧ Q ≠ 1 ∧ IsUnit R ∧ R ≠ 1 ∧
      A ≠ 0 ∧ A ≠ 1 ∧ X ≠ 0 ∧
      ((S * V).pinv * (S * A * V)) * X = X * T ∧
      (S * V)ᴴ * (S * A * (V * X) - S * (V * X) * T) = 0 ∧
      ∃ (hspec : spectrum ℂ ((S * V).pinv * (S * A * V)) ⊆ U)
        (hspec' : spectrum ℂ (Qᴴ * (S * A * V) * R⁻¹) ⊆ U),
        ∀ (f : holomorphicFunctions U) (b : EuclideanSpace ℂ (Fin 3)),
          sketchedFOMApprox U f A V S b hspec =
            whitenedSketchedFOMApprox U f A V S Q R b hspec' := by
  let S : Matrix (Fin 2) (Fin 3) ℂ := witnessQ * witnessS0
  let U : Opens ℂ := ⟨{z : ℂ | 0 < z.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  have hQR : S * witnessV = witnessQ * witnessR := by
    rw [Matrix.mul_assoc, witnessS0_mul_V]
  have hSAV : witnessQᴴ * (S * witnessA * witnessV) =
      Matrix.of ![![(2 : ℂ), (3 : ℂ)], ![0, (4 : ℂ)]] := by
    have hmul : witnessQᴴ * (S * witnessA * witnessV) = witnessS0 * witnessA * witnessV := by
      calc witnessQᴴ * (S * witnessA * witnessV)
          = (witnessQᴴ * witnessQ) * (witnessS0 * witnessA * witnessV) := by
              simp only [S, Matrix.mul_assoc]
        _ = witnessS0 * witnessA * witnessV := by rw [witnessQ_orthonormal, Matrix.one_mul]
    rw [hmul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessS0, witnessA, witnessV, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hMhat : (S * witnessV).pinv * (S * witnessA * witnessV) =
      Matrix.of ![![(2 : ℂ), -(1 : ℂ)], ![0, (4 : ℂ)]] := by
    rw [srr_matrix_eq_whitened hQR witnessQ_orthonormal witnessR_isUnit, Matrix.mul_assoc, hSAV,
      witnessR_inv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessRInv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hMw : witnessQᴴ * (S * witnessA * witnessV) * witnessR⁻¹ =
      Matrix.of ![![(2 : ℂ), (1 : ℂ)], ![0, (4 : ℂ)]] := by
    rw [hSAV, witnessR_inv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessRInv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hSchur : ((S * witnessV).pinv * (S * witnessA * witnessV)) * witnessX =
      witnessX * witnessT := by
    rw [hMhat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessX, witnessT, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hspec' : spectrum ℂ (witnessQᴴ * (S * witnessA * witnessV) * witnessR⁻¹) ⊆ U := by
    intro z hz
    rw [hMw, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hz
    have hdet0 : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Matrix.of ![![(2 : ℂ), (1 : ℂ)], ![0, (4 : ℂ)]]).det = 0 := by
      by_contra hne
      exact hz (isUnit_iff_ne_zero.mpr hne)
    have hprod : (z - 2) * (z - 4) = 0 := by
      simpa [Matrix.det_fin_two] using hdet0
    rcases mul_eq_zero.mp hprod with hz2 | hz4
    · have hz' : z = 2 := sub_eq_zero.mp hz2
      change 0 < z.re
      rw [hz']
      norm_num
    · have hz' : z = 4 := sub_eq_zero.mp hz4
      change 0 < z.re
      rw [hz']
      norm_num
  have hspec : spectrum ℂ ((S * witnessV).pinv * (S * witnessA * witnessV)) ⊆ U := by
    rwa [← spectrum_whitenedSketchedFOM_eq hQR witnessQ_orthonormal witnessR_isUnit]
  refine ⟨S, witnessV, witnessQ, witnessR, witnessA, witnessX, witnessT, 1 / 2, U,
    by norm_num, by norm_num, witnessS_isSubspaceEmbedding, witnessV_mulVec_injective, ?_,
    hQR, witnessQ_orthonormal, ?_, witnessR_isUnit, ?_, ?_, ?_, ?_, hSchur,
    srr_partial_schur_residual_orthog hSchur, hspec, hspec', fun f b ↦
      sketchedFOMApprox_eq_whitenedSketchedFOMApprox U f witnessA witnessV S witnessQ witnessR b
        hQR witnessQ_orthonormal witnessR_isUnit hspec hspec'⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp [witnessV, Matrix.mul_apply, Fin.sum_univ_three] at h01
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [witnessQ] at h00
    norm_num at h00
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp [witnessR] at h01
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
    simp [witnessA] at h00
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) h
    simp [witnessA] at h01
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℂ ↦ M 0 0) h
    simp [witnessX] at h00

end NonVacuityWitness

end Papers.arxiv_2308_02290
