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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.IncompleteOrthogonalization
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2308_02290.Defs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# SVD Stabilization, Sketched Arnoldi Complexity, and A-Posteriori Error Estimation

This module formalizes Section 4 of Burke and Güttel (2024), *Krylov Subspace Recycling with
Randomized Sketching for Matrix Functions* (`arXiv:2308.02290`), covering:

1. **SVD-based stabilization for sketched FOM and QZ subspace updates (Section 4.1)**:
   - Derivation of the stabilized sketched FOM approximant `stabilizedSketchedFOMApprox`
     (`eq:afom2sketchwhitestab`) by substituting truncated SVD factors `(L, Σ, J)` into
     `sketchedFOMApprox` (`eq:afom2sketch`).
   - Exact pseudoinverse, spectral similarity, and algebraic equivalence between
     `stabilizedSketchedFOMApprox` and `sketchedFOMApprox` in the untruncated full-rank SVD case
     (`ℓ = d`).
    - Ordered QZ generalized eigenvalue similarity
      `T_A * T_B⁻¹ = Q * (Lᴴ * S * A * V * J * Σ⁻¹) * Q⁻¹` and deflating-subspace recycling
      update `U_new = V * J * Z_k`.
2. **Stabilized sketched GMRES-type approximant (Remark 4.1)**:
   - Substitution derivation of `stabilizedSketchedGMRESTypeApprox` from a truncated SVD of `S * W`
     and exact spectral and algebraic equivalence with `sketchedGMRESTypeApprox` when `ℓ = d`.
3. **Sketched Arnoldi relations and `t`-truncated Arnoldi complexity (Section 4.2)**:
   - Sketched Arnoldi identity `S * A * V_m = (S * V_m) * H_m + h_sub (S *ᵥ v_next) e_{m-1}ᵀ`
     and block-augmented extension `V_aug = [U, V_m]` requiring only `m` new vector sketches.
   - `t`-truncated Arnoldi banded Hessenberg structure (`Matrix.IsIOMDecomp`), linear inner-product
     bound `Matrix.iomInnerProdCount t m ≤ m * t`, strict reduction below full Arnoldi
     `Matrix.fullArnoldiInnerProdCount m` for `t < m`, and a concrete `Fin 2` witness documenting
     the self-referential `w_j := A v_{j+1}` typo in `main.tex:547`.
4. **A-posteriori sketched error estimation (Section 4.3)**:
   - Two-sided Euclidean error sandwich (`eq:sketched_err_est1`) when `S` is an `ε`-subspace
     embedding for a subspace containing both `f_hat_m` and `f_hat_{m+d}`.
   - Zero-padded short coefficient vector form `y_{m+d} - [y_m; 0_d]` (`main.tex:578-581`) avoiding
     explicit reconstruction of `N`-dimensional vectors.
   - Concrete `Fin 2` counterexample showing that if `S` is an `ε`-subspace embedding only for
     `span(V_m)` (as written in `main.tex:572`) and not `span(V_{m+d})`, the upper bound fails.
5. **Intended-domain non-vacuity witness**:
   - Concrete `Fin 3` / `Fin 2` witness over `ℂ` jointly instantiating the untruncated SVD
     stabilization equivalence, sketched Arnoldi identity, and zero-padded error bound.

## Main declarations

- `pinv_eq_conjTranspose_of_conjTranspose_mul_self`,
  `stabilizedSketchedFOMApprox_of_svd_substitution`, `pinv_eq_of_svd`,
  `spectrum_stabilizedSketchedFOM_eq`, `stabilizedSketchedFOMApprox_eq_sketchedFOMApprox`:
  SVD stabilization derivation and untruncated equivalence for sketched FOM.
- `qz_pencil_mul_inv_eq`, `spectrum_qz_pencil_eq`, `qz_right_deflating_subspace`,
  `qz_ordered_triangular_subspace_update`:
  ordered QZ generalized eigenvalue identity and deflating-subspace recycling update.
- `stabilizedSketchedGMRESTypeApprox_of_svd_substitution`,
  `sketchedGMRESType_reduced_eq_conj_of_svd`, `spectrum_stabilizedSketchedGMRESType_eq`,
  `stabilizedSketchedGMRESTypeApprox_eq_sketchedGMRESTypeApprox`:
  Remark 4.1 stabilized sketched GMRES-type derivation and untruncated equivalence.
- `sketched_arnoldi_relation`, `sketched_augmented_arnoldi_relation`,
  `truncated_arnoldi_sketched_relation`, `truncated_arnoldi_innerProdCount_le_mul`,
  `truncated_arnoldi_innerProdCount_lt_full`,
  `truncated_arnoldi_self_referential_typo_inconsistent`:
  sketched Arnoldi identities, `t`-truncated inner-product complexity, and typo witness.
- `sketched_error_est_two_sided`, `sketched_error_est_range_two_sided`, `zeroPadVec`,
  `fromCols_toEuclideanLin_zeroPadVec`, `sketched_diff_eq_zeroPadVec`,
  `sketched_error_est_zeroPad_upper`, `sketched_error_est_zeroPad_two_sided`,
  `not_sketched_error_est_of_only_smaller_subspace`:
  two-sided sketched error bounds, zero-padded coefficient evaluation, and subspace-hypothesis
  counterexample.
- `exists_intended_domain_stabilization_arnoldi_error_witness`:
  concrete `Fin 3` / `Fin 2` intended-domain non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2308.02290`):
  - Section 4.1 (`\label{sec:stabilized_sRR}`), `\label{eq:afom2sketchwhitestab}`
    (`main.tex:501`--`517`): `pinv_eq_conjTranspose_of_conjTranspose_mul_self`,
    `stabilizedSketchedFOMApprox_of_svd_substitution`, `pinv_eq_of_svd`,
    `spectrum_stabilizedSketchedFOM_eq`, `stabilizedSketchedFOMApprox_eq_sketchedFOMApprox`.
  - Ordered QZ recycling update (`main.tex:518`--`522`): `qz_pencil_mul_inv_eq`,
    `spectrum_qz_pencil_eq`, `qz_right_deflating_subspace`,
    `qz_ordered_triangular_subspace_update`.
  - Remark 4.1 (`main.tex:524`--`536`):
    `stabilizedSketchedGMRESTypeApprox_of_svd_substitution`,
    `sketchedGMRESType_reduced_eq_conj_of_svd`, `spectrum_stabilizedSketchedGMRESType_eq`,
    `stabilizedSketchedGMRESTypeApprox_eq_sketchedGMRESTypeApprox`.
  - Section 4.2 (`main.tex:538`--`561`): `sketched_arnoldi_relation`,
    `sketched_augmented_arnoldi_relation`, `truncated_arnoldi_sketched_relation`,
    `truncated_arnoldi_innerProdCount_le_mul`, `truncated_arnoldi_innerProdCount_lt_full`,
    `truncated_arnoldi_self_referential_typo_inconsistent`.
  - Section 4.3 (`\label{sec:error_estimate}`), `\label{eq:sketched_err_est1}`
    (`main.tex:563`--`582`): `sketched_error_est_two_sided`,
    `sketched_error_est_range_two_sided`, `zeroPadVec`, `fromCols_toEuclideanLin_zeroPadVec`,
    `sketched_diff_eq_zeroPadVec`, `sketched_error_est_zeroPad_upper`,
    `sketched_error_est_zeroPad_two_sided`, `not_sketched_error_est_of_only_smaller_subspace`.

## Formalization notes

- `main.tex:547` writes `w_j := A v_{j+1}` prior to defining `v_{j+1} := \hat{w}_j / \|\hat{w}_j\|`
  (a self-referential typo for `w_j := A v_j`), formalized in
  `truncated_arnoldi_self_referential_typo_inconsistent`.
- `main.tex:572` states that `S` is an `ε`-subspace embedding for `span(V_m)` rather than for a
  subspace containing both `f_hat_m` and `f_hat_{m+d}` (such as `span(V_{m+d})`);
  `not_sketched_error_est_of_only_smaller_subspace` constructs an explicit counterexample when `S`
  only embeds `span(V_m)`.
-/

public section

namespace Papers.arxiv_2308_02290

open Complex Matrix TauCeti TauCeti.HolomorphicFunctions TopologicalSpace
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Part A: SVD-Based Stabilization for Sketched FOM (Section 4.1) -/

section SVDStabilizationFOM

/-- A matrix `L : Matrix s ℓ ℂ` with orthonormal columns (`Lᴴ * L = 1`) has Moore–Penrose
pseudoinverse `L.pinv = Lᴴ`. -/
theorem pinv_eq_conjTranspose_of_conjTranspose_mul_self {s ℓ : Type*} [Fintype s]
    [Fintype ℓ] [DecidableEq ℓ] {L : Matrix s ℓ ℂ} (hL : Lᴴ * L = 1) :
    L.pinv = Lᴴ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hL, Matrix.mul_one]
  · rw [hL, Matrix.one_mul]
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_mul]
  · rw [hL]
    exact Matrix.isHermitian_one

/-- **Truncated-SVD substitution derivation (`eq:afom2sketchwhitestab`, `main.tex:508-516`)**:
when `Lᴴ * L = 1` (so `L.pinv = Lᴴ`), substituting `S * V ↦ L`,
`S * A * V ↦ S * A * V * J * Sig⁻¹`, and `V ↦ V * J * Sig⁻¹` into `sketchedFOMApprox`
(`eq:afom2sketch`) yields `stabilizedSketchedFOMApprox`. -/
theorem stabilizedSketchedFOMApprox_of_svd_substitution {N d s ℓ : Type*}
    [Fintype N] [DecidableEq N] [Fintype d]
    [Fintype s] [Fintype ℓ] [DecidableEq ℓ]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s ℓ ℂ) (Sig : Matrix ℓ ℓ ℂ) (J : Matrix d ℓ ℂ) (b : EuclideanSpace ℂ N)
    (hL : Lᴴ * L = 1)
    (hspec : spectrum ℂ (Lᴴ * (S * A * V) * J * Sig⁻¹) ⊆ U)
    (hspec' : spectrum ℂ (L.pinv * (S * A * V * J * Sig⁻¹)) ⊆ U := by
      have hL' := pinv_eq_conjTranspose_of_conjTranspose_mul_self hL
      simpa only [hL', Matrix.mul_assoc] using hspec) :
    ((V * J * Sig⁻¹) * holoMatrixFun U f (L.pinv * (S * A * V * J * Sig⁻¹)) hspec' *
      L.pinv * S).toEuclideanLin b =
    stabilizedSketchedFOMApprox U f A V S L Sig J b hspec := by
  have hpinv : L.pinv = Lᴴ := pinv_eq_conjTranspose_of_conjTranspose_mul_self hL
  have harg : L.pinv * (S * A * V * J * Sig⁻¹) = Lᴴ * (S * A * V) * J * Sig⁻¹ := by
    rw [hpinv]
    simp only [Matrix.mul_assoc]
  rw [stabilizedSketchedFOMApprox_def]
  congr 2
  rw [holoMatrixFun_congr_matrix U f harg hspec' hspec]
  simp only [hpinv, Matrix.mul_assoc]

/-- **Pseudoinverse from an economic SVD**: if `S * V = L * Sig * Jᴴ` with `Lᴴ * L = 1`,
`Jᴴ * J = 1`, and `IsUnit Sig`, then `(S * V).pinv = J * Sig⁻¹ * Lᴴ`. -/
theorem pinv_eq_of_svd {N d s ℓ : Type*} [Fintype N] [Fintype d]
    [Fintype s] [Fintype ℓ] [DecidableEq ℓ]
    {S : Matrix s N ℂ} {V : Matrix N d ℂ}
    {L : Matrix s ℓ ℂ} {Sig : Matrix ℓ ℓ ℂ} {J : Matrix d ℓ ℂ}
    (hSVD : S * V = L * Sig * Jᴴ) (hL : Lᴴ * L = 1) (hJ : Jᴴ * J = 1) (hSig : IsUnit Sig) :
    (S * V).pinv = J * Sig⁻¹ * Lᴴ := by
  have hdet : IsUnit Sig.det := (Matrix.isUnit_iff_isUnit_det Sig).mp hSig
  have hSig1 : Sig * Sig⁻¹ = 1 := mul_nonsing_inv Sig hdet
  have hSig2 : Sig⁻¹ * Sig = 1 := nonsing_inv_mul Sig hdet
  rw [hSVD]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (L * Sig * Jᴴ) * (J * Sig⁻¹ * Lᴴ) * (L * Sig * Jᴴ)
        = L * (Sig * ((Jᴴ * J) * Sig⁻¹)) * ((Lᴴ * L) * Sig * Jᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = L * Sig * Jᴴ := by
            rw [hJ, Matrix.one_mul, hSig1, Matrix.mul_one, hL, Matrix.one_mul, Matrix.mul_assoc]
  · calc (J * Sig⁻¹ * Lᴴ) * (L * Sig * Jᴴ) * (J * Sig⁻¹ * Lᴴ)
        = J * (Sig⁻¹ * ((Lᴴ * L) * Sig)) * ((Jᴴ * J) * Sig⁻¹ * Lᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = J * Sig⁻¹ * Lᴴ := by
            rw [hL, Matrix.one_mul, hSig2, Matrix.mul_one, hJ, Matrix.one_mul, Matrix.mul_assoc]
  · have hprod : (L * Sig * Jᴴ) * (J * Sig⁻¹ * Lᴴ) = L * Lᴴ := by
      calc (L * Sig * Jᴴ) * (J * Sig⁻¹ * Lᴴ)
          = L * (Sig * ((Jᴴ * J) * Sig⁻¹)) * Lᴴ := by simp only [Matrix.mul_assoc]
        _ = L * Lᴴ := by rw [hJ, Matrix.one_mul, hSig1, Matrix.mul_one]
    rw [hprod]
    simp [Matrix.IsHermitian, Matrix.conjTranspose_mul]
  · have hprod : (J * Sig⁻¹ * Lᴴ) * (L * Sig * Jᴴ) = J * Jᴴ := by
      calc (J * Sig⁻¹ * Lᴴ) * (L * Sig * Jᴴ)
          = J * (Sig⁻¹ * ((Lᴴ * L) * Sig)) * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = J * Jᴴ := by rw [hL, Matrix.one_mul, hSig2, Matrix.mul_one]
    rw [hprod]
    simp [Matrix.IsHermitian, Matrix.conjTranspose_mul]

private lemma isUnit_of_conjTranspose_mul_self_sq {d : Type*} [Fintype d] [DecidableEq d]
    {J : Matrix d d ℂ} (hJ : Jᴴ * J = 1) : IsUnit J := by
  have hdet : Jᴴ.det * J.det = 1 := by rw [← Matrix.det_mul, hJ, Matrix.det_one]
  rw [Matrix.isUnit_iff_isUnit_det]
  exact ⟨⟨J.det, Jᴴ.det, by rwa [mul_comm], hdet⟩, rfl⟩

private lemma inv_eq_conjTranspose_of_conjTranspose_mul_self {d : Type*} [Fintype d] [DecidableEq d]
    {J : Matrix d d ℂ} (hJ : Jᴴ * J = 1) : J⁻¹ = Jᴴ := by
  have hdet : IsUnit J.det :=
    (Matrix.isUnit_iff_isUnit_det J).mp (isUnit_of_conjTranspose_mul_self_sq hJ)
  calc J⁻¹
      = (Jᴴ * J) * J⁻¹ := by rw [hJ, Matrix.one_mul]
    _ = Jᴴ * (J * J⁻¹) := Matrix.mul_assoc Jᴴ J J⁻¹
    _ = Jᴴ := by rw [mul_nonsing_inv J hdet, Matrix.mul_one]

private lemma mul_conjTranspose_of_conjTranspose_mul_self {d : Type*} [Fintype d] [DecidableEq d]
    {J : Matrix d d ℂ} (hJ : Jᴴ * J = 1) : J * Jᴴ = 1 := by
  have hdet : IsUnit J.det :=
    (Matrix.isUnit_iff_isUnit_det J).mp (isUnit_of_conjTranspose_mul_self_sq hJ)
  rw [← inv_eq_conjTranspose_of_conjTranspose_mul_self hJ, mul_nonsing_inv J hdet]

/-- In the untruncated full-rank SVD case (`ℓ = d`), `J * Sig⁻¹` is invertible with inverse
`Sig * Jᴴ`. -/
theorem isUnit_mul_inv_of_svd {d : Type*} [Fintype d] [DecidableEq d]
    {Sig J : Matrix d d ℂ} (hJ : Jᴴ * J = 1) (hSig : IsUnit Sig) :
    IsUnit (J * Sig⁻¹) ∧ (J * Sig⁻¹)⁻¹ = Sig * Jᴴ := by
  have hdetS : IsUnit Sig.det := (Matrix.isUnit_iff_isUnit_det Sig).mp hSig
  have hSinv : IsUnit Sig⁻¹ := (Matrix.isUnit_iff_isUnit_det Sig⁻¹).mpr (by
    rw [det_nonsing_inv]; exact hdetS.ringInverse)
  have hJu : IsUnit J := isUnit_of_conjTranspose_mul_self_sq hJ
  have hprod : IsUnit (J * Sig⁻¹) := hJu.mul hSinv
  refine ⟨hprod, Matrix.inv_eq_right_inv ?_⟩
  calc (J * Sig⁻¹) * (Sig * Jᴴ)
      = J * (Sig⁻¹ * Sig) * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [nonsing_inv_mul Sig hdetS, Matrix.mul_one,
          mul_conjTranspose_of_conjTranspose_mul_self hJ]

/-- **Similarity of unstabilized and stabilized reduced matrices (`ℓ = d`)**:
when `S * V = L * Sig * Jᴴ` with `Lᴴ * L = 1`, `Jᴴ * J = 1`, and `IsUnit Sig`, the reduced
matrix `(S * V).pinv * (S * A * V)` is conjugate via `J * Sig⁻¹` to
`Lᴴ * (S * A * V) * J * Sig⁻¹`. -/
theorem pinv_mul_eq_conj_of_svd {N d s : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    [Fintype s]
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    {L : Matrix s d ℂ} {Sig J : Matrix d d ℂ}
    (hSVD : S * V = L * Sig * Jᴴ) (hL : Lᴴ * L = 1) (hJ : Jᴴ * J = 1) (hSig : IsUnit Sig) :
    (S * V).pinv * (S * A * V) =
      (J * Sig⁻¹) * (Lᴴ * (S * A * V) * J * Sig⁻¹) * (J * Sig⁻¹)⁻¹ := by
  have hpinv : (S * V).pinv = J * Sig⁻¹ * Lᴴ := pinv_eq_of_svd hSVD hL hJ hSig
  obtain ⟨hR, _⟩ := isUnit_mul_inv_of_svd hJ hSig
  have hdetR : IsUnit (J * Sig⁻¹).det := (Matrix.isUnit_iff_isUnit_det _).mp hR
  calc (S * V).pinv * (S * A * V)
      = (J * Sig⁻¹) * (Lᴴ * (S * A * V)) * 1 := by
          rw [hpinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (J * Sig⁻¹) * (Lᴴ * (S * A * V)) * ((J * Sig⁻¹) * (J * Sig⁻¹)⁻¹) := by
          rw [mul_nonsing_inv (J * Sig⁻¹) hdetR]
    _ = (J * Sig⁻¹) * (Lᴴ * (S * A * V) * J * Sig⁻¹) * (J * Sig⁻¹)⁻¹ := by
          simp only [Matrix.mul_assoc]

/-- **Spectral equivalence for untruncated SVD stabilization (`ℓ = d`)**:
`Lᴴ * (S * A * V) * J * Sig⁻¹` and `(S * V).pinv * (S * A * V)` have the same complex
spectrum. -/
theorem spectrum_stabilizedSketchedFOM_eq {N d s : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    [Fintype s]
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    {L : Matrix s d ℂ} {Sig J : Matrix d d ℂ}
    (hSVD : S * V = L * Sig * Jᴴ) (hL : Lᴴ * L = 1) (hJ : Jᴴ * J = 1) (hSig : IsUnit Sig) :
    spectrum ℂ (Lᴴ * (S * A * V) * J * Sig⁻¹) =
      spectrum ℂ ((S * V).pinv * (S * A * V)) := by
  obtain ⟨hR, -⟩ := isUnit_mul_inv_of_svd hJ hSig
  rw [pinv_mul_eq_conj_of_svd A V S hSVD hL hJ hSig,
    spectrum_mul_mul_inv_eq (Lᴴ * (S * A * V) * J * Sig⁻¹) hR]

/-- **Untruncated SVD equivalence (`ℓ = d`)**: when no singular values are truncated
(`S * V = L * Sig * Jᴴ` with `Lᴴ * L = 1`, `Jᴴ * J = 1`, and `IsUnit Sig`),
`stabilizedSketchedFOMApprox` (`eq:afom2sketchwhitestab`) coincides identically with
`sketchedFOMApprox` (`eq:afom2sketch`). -/
theorem stabilizedSketchedFOMApprox_eq_sketchedFOMApprox {N d s : Type*}
    [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s d ℂ) (Sig J : Matrix d d ℂ) (b : EuclideanSpace ℂ N)
    (hSVD : S * V = L * Sig * Jᴴ) (hL : Lᴴ * L = 1) (hJ : Jᴴ * J = 1) (hSig : IsUnit Sig)
    (hspec : spectrum ℂ ((S * V).pinv * (S * A * V)) ⊆ U)
    (hspec' : spectrum ℂ (Lᴴ * (S * A * V) * J * Sig⁻¹) ⊆ U := by
      rwa [spectrum_stabilizedSketchedFOM_eq A V S hSVD hL hJ hSig]) :
    stabilizedSketchedFOMApprox U f A V S L Sig J b hspec' =
      sketchedFOMApprox U f A V S b hspec := by
  have hpinv : (S * V).pinv = J * Sig⁻¹ * Lᴴ := pinv_eq_of_svd hSVD hL hJ hSig
  have hconj := pinv_mul_eq_conj_of_svd A V S hSVD hL hJ hSig
  obtain ⟨hR, hRinv⟩ := isUnit_mul_inv_of_svd hJ hSig
  have hdetS : IsUnit Sig.det := (Matrix.isUnit_iff_isUnit_det Sig).mp hSig
  have hspec_conj :
      spectrum ℂ ((J * Sig⁻¹) * (Lᴴ * (S * A * V) * J * Sig⁻¹) * (J * Sig⁻¹)⁻¹) ⊆ U := by
    rwa [← hconj]
  have hf :
      holoMatrixFun U f ((S * V).pinv * (S * A * V)) hspec =
        (J * Sig⁻¹) * holoMatrixFun U f (Lᴴ * (S * A * V) * J * Sig⁻¹) hspec' * (Sig * Jᴴ) := by
    rw [holoMatrixFun_congr_matrix U f hconj hspec hspec_conj,
      holoMatrixFun_conj' U f (Lᴴ * (S * A * V) * J * Sig⁻¹) hR hspec' hspec_conj, hRinv]
  rw [stabilizedSketchedFOMApprox_def, sketchedFOMApprox_def]
  congr 2
  rw [hf, hpinv]
  calc V * (J * Sig⁻¹ * holoMatrixFun U f (Lᴴ * (S * A * V) * J * Sig⁻¹) hspec' * Lᴴ * S)
      = V * (J * Sig⁻¹ * holoMatrixFun U f (Lᴴ * (S * A * V) * J * Sig⁻¹) hspec' *
          (Sig * ((Jᴴ * J) * Sig⁻¹)) * Lᴴ * S) := by
          rw [hJ, Matrix.one_mul, mul_nonsing_inv Sig hdetS, Matrix.mul_one]
    _ = V * ((J * Sig⁻¹) * holoMatrixFun U f (Lᴴ * (S * A * V) * J * Sig⁻¹) hspec' *
          (Sig * Jᴴ)) * (J * Sig⁻¹ * Lᴴ) * S := by simp only [Matrix.mul_assoc]

end SVDStabilizationFOM

/-! ### Part B: Ordered QZ Generalized Eigenvalue and Subspace Update (`main.tex:518-522`) -/

section OrderedQZUpdate

private lemma inv_mul_mul_eq_of_units {ℓ : Type*} [Fintype ℓ] [DecidableEq ℓ]
    {Q Sig Z T_B : Matrix ℓ ℓ ℂ}
    (hQ : IsUnit Q) (hSig : IsUnit Sig) (hZ : IsUnit Z) (hTB : Q * Sig * Z = T_B) :
    IsUnit T_B ∧ T_B⁻¹ = Z⁻¹ * Sig⁻¹ * Q⁻¹ := by
  have hTBu : IsUnit T_B := by rw [← hTB]; exact (hQ.mul hSig).mul hZ
  have hdetQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hdetS : IsUnit Sig.det := (Matrix.isUnit_iff_isUnit_det Sig).mp hSig
  have hdetZ : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  refine ⟨hTBu, Matrix.inv_eq_right_inv ?_⟩
  calc T_B * (Z⁻¹ * Sig⁻¹ * Q⁻¹)
      = Q * Sig * (Z * Z⁻¹) * Sig⁻¹ * Q⁻¹ := by rw [← hTB]; simp only [Matrix.mul_assoc]
    _ = Q * (Sig * Sig⁻¹) * Q⁻¹ := by
        rw [mul_nonsing_inv Z hdetZ, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [mul_nonsing_inv Sig hdetS, Matrix.mul_one, mul_nonsing_inv Q hdetQ]

/-- **QZ pencil reduction (`main.tex:518-522`)**: if invertible `Q, Z : Matrix ℓ ℓ ℂ` reduce the
matrix pencil `(Lᴴ * (S * A * V) * J, Sig)` to `(T_A, T_B)` via
`Q * (Lᴴ * (S * A * V) * J) * Z = T_A` and `Q * Sig * Z = T_B` with `IsUnit Sig`, then `T_B` is
invertible and `T_A * T_B⁻¹ = Q * (Lᴴ * (S * A * V) * J * Sig⁻¹) * Q⁻¹`. -/
theorem qz_pencil_mul_inv_eq {N d s ℓ : Type*} [Fintype N] [Fintype d]
    [Fintype s] [Fintype ℓ] [DecidableEq ℓ]
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s ℓ ℂ) (Sig : Matrix ℓ ℓ ℂ) (J : Matrix d ℓ ℂ)
    (Q Z T_A T_B : Matrix ℓ ℓ ℂ)
    (hQ : IsUnit Q) (hZ : IsUnit Z) (hSig : IsUnit Sig)
    (hTA : Q * (Lᴴ * (S * A * V) * J) * Z = T_A)
    (hTB : Q * Sig * Z = T_B) :
    IsUnit T_B ∧
      T_A * T_B⁻¹ = Q * (Lᴴ * (S * A * V) * J * Sig⁻¹) * Q⁻¹ := by
  obtain ⟨hTBu, hTBinv⟩ := inv_mul_mul_eq_of_units hQ hSig hZ hTB
  have hdetZ : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  refine ⟨hTBu, ?_⟩
  calc T_A * T_B⁻¹
      = (Q * (Lᴴ * (S * A * V) * J) * Z) * (Z⁻¹ * Sig⁻¹ * Q⁻¹) := by rw [hTA, hTBinv]
    _ = Q * (Lᴴ * (S * A * V) * J) * (Z * Z⁻¹) * Sig⁻¹ * Q⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Q * (Lᴴ * (S * A * V) * J * Sig⁻¹) * Q⁻¹ := by
        rw [mul_nonsing_inv Z hdetZ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Generalized eigenvalue preservation under QZ reduction**: the eigenvalues of `T_A * T_B⁻¹`
coincide with the eigenvalues of `Lᴴ * (S * A * V) * J * Sig⁻¹`. -/
theorem spectrum_qz_pencil_eq {N d s ℓ : Type*} [Fintype N] [Fintype d]
    [Fintype s] [Fintype ℓ] [DecidableEq ℓ]
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s ℓ ℂ) (Sig : Matrix ℓ ℓ ℂ) (J : Matrix d ℓ ℂ)
    (Q Z T_A T_B : Matrix ℓ ℓ ℂ)
    (hQ : IsUnit Q) (hZ : IsUnit Z) (hSig : IsUnit Sig)
    (hTA : Q * (Lᴴ * (S * A * V) * J) * Z = T_A)
    (hTB : Q * Sig * Z = T_B) :
    spectrum ℂ (T_A * T_B⁻¹) = spectrum ℂ (Lᴴ * (S * A * V) * J * Sig⁻¹) := by
  rw [(qz_pencil_mul_inv_eq A V S L Sig J Q Z T_A T_B hQ hZ hSig hTA hTB).2,
    spectrum_mul_mul_inv_eq _ hQ]

/-- **Right deflating subspace transformation (`main.tex:518-522`)**: if `W_k : Matrix ℓ k ℂ`
spans a right invariant subspace `(T_A * T_B⁻¹) * W_k = W_k * M_k` of the QZ quotient pencil,
then `Q⁻¹ * W_k` spans a right invariant subspace of `Lᴴ * (S * A * V) * J * Sig⁻¹` with the
same reduced matrix `M_k`. -/
theorem qz_right_deflating_subspace {N d s ℓ k : Type*} [Fintype N] [Fintype d]
    [Fintype s] [Fintype ℓ] [DecidableEq ℓ] [Fintype k]
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s ℓ ℂ) (Sig : Matrix ℓ ℓ ℂ) (J : Matrix d ℓ ℂ)
    (Q Z T_A T_B : Matrix ℓ ℓ ℂ) (W_k : Matrix ℓ k ℂ) (M_k : Matrix k k ℂ)
    (hQ : IsUnit Q) (hZ : IsUnit Z) (hSig : IsUnit Sig)
    (hTA : Q * (Lᴴ * (S * A * V) * J) * Z = T_A)
    (hTB : Q * Sig * Z = T_B)
    (hdefl : (T_A * T_B⁻¹) * W_k = W_k * M_k) :
    (Lᴴ * (S * A * V) * J * Sig⁻¹) * (Q⁻¹ * W_k) = (Q⁻¹ * W_k) * M_k := by
  have hdetQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hpencil := (qz_pencil_mul_inv_eq A V S L Sig J Q Z T_A T_B hQ hZ hSig hTA hTB).2
  calc (Lᴴ * (S * A * V) * J * Sig⁻¹) * (Q⁻¹ * W_k)
      = 1 * ((Lᴴ * (S * A * V) * J * Sig⁻¹) * (Q⁻¹ * W_k)) := (Matrix.one_mul _).symm
    _ = Q⁻¹ * ((Q * (Lᴴ * (S * A * V) * J * Sig⁻¹) * Q⁻¹) * W_k) := by
        rw [← nonsing_inv_mul Q hdetQ]; simp only [Matrix.mul_assoc]
    _ = Q⁻¹ * ((T_A * T_B⁻¹) * W_k) := by rw [← hpencil]
    _ = (Q⁻¹ * W_k) * M_k := by rw [hdefl, Matrix.mul_assoc]

/-- Selector matrix `E_k : Matrix (Fin ℓ) (Fin k) ℂ` embedding the leading `k ≤ ℓ` coordinates. -/
@[expose] noncomputable def leadingColsSelector (ℓ k : ℕ) (hk : k ≤ ℓ) :
    Matrix (Fin ℓ) (Fin k) ℂ :=
  Matrix.of fun i j ↦ if i = Fin.castLE hk j then 1 else 0

/-- Definitional expansion of `leadingColsSelector`. -/
theorem leadingColsSelector_def (ℓ k : ℕ) (hk : k ≤ ℓ) :
    leadingColsSelector ℓ k hk =
      Matrix.of fun i j ↦ if i = Fin.castLE hk j then 1 else 0 := rfl

@[simp, grind =]
theorem leadingColsSelector_apply (ℓ k : ℕ) (hk : k ≤ ℓ) (i : Fin ℓ) (j : Fin k) :
    leadingColsSelector ℓ k hk i j = if i = Fin.castLE hk j then 1 else 0 := rfl

private lemma mul_leadingColsSelector_of_isUpperTriangular {ℓ k : ℕ} (hk : k ≤ ℓ)
    {T : Matrix (Fin ℓ) (Fin ℓ) ℂ} (hT : T.IsUpperTriangular) :
    T * leadingColsSelector ℓ k hk =
      leadingColsSelector ℓ k hk *
        Matrix.of fun (i j : Fin k) ↦ T (Fin.castLE hk i) (Fin.castLE hk j) := by
  ext i j
  simp only [Matrix.mul_apply, leadingColsSelector_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Fin.castLE hk j)]
  · simp only [↓reduceIte]
    by_cases hlt : (i : ℕ) < k
    · let r₀ : Fin k := ⟨i, hlt⟩
      have hr₀ : i = Fin.castLE hk r₀ := Fin.ext rfl
      rw [Finset.sum_eq_single r₀]
      · simp [hr₀]
      · intro r _ hr
        have hne : i ≠ Fin.castLE hk r := fun h ↦
          hr (Fin.castLE_injective hk (h.symm.trans hr₀))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
    · have htri : Fin.castLE hk j < i := Nat.lt_of_lt_of_le j.isLt (Nat.not_lt.mp hlt)
      have h0 : T i (Fin.castLE hk j) = 0 := hT htri
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : i ≠ Fin.castLE hk r := fun h ↦ by
        have hlt' : (i : ℕ) < k := by rw [h]; exact r.isLt
        exact hlt hlt'
      simp [hne]
  · intro r _ hr
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hr
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma isUnit_leadingBlock_of_isUpperTriangular {ℓ k : ℕ} (hk : k ≤ ℓ)
    {T : Matrix (Fin ℓ) (Fin ℓ) ℂ} (hT : T.IsUpperTriangular) (hTu : IsUnit T) :
    IsUnit (Matrix.of fun (i j : Fin k) ↦ T (Fin.castLE hk i) (Fin.castLE hk j)) := by
  let T₁₁ : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of fun (i j : Fin k) ↦ T (Fin.castLE hk i) (Fin.castLE hk j)
  have hT₁₁ : T₁₁.IsUpperTriangular := fun i j hij ↦ hT hij
  have hdetT : T.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det T).mp hTu).ne_zero
  rw [Matrix.det_of_isUpperTriangular hT, Finset.prod_ne_zero_iff] at hdetT
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hT₁₁,
    Finset.prod_ne_zero_iff]
  intro i _
  exact hdetT (Fin.castLE hk i) (Finset.mem_univ _)

/-- **Ordered QZ triangular deflating-subspace update (`main.tex:518-522`)**: when
`Q * (Lᴴ * (S * A * V) * J) * Z = T_A` and `Q * Sig * Z = T_B` are upper-triangular with
`IsUnit Q`, `IsUnit Z`, and `IsUnit Sig`, letting `Z_k := Z * leadingColsSelector ℓ k hk`
consist of the first `k` columns of `Z` and `X_stab := J * Z_k` (`U_new = V * X_stab`,
`main.tex:522`), the leading `k × k` block `T_{B,11}` is invertible and with
`M_k := T_{B,11}⁻¹ * T_{A,11}`:
1. `(T_A * T_B⁻¹) * E_k = E_k * (T_{A,11} * T_{B,11}⁻¹)`,
2. `(Lᴴ * (S * A * V) * J * Sig⁻¹) * (Q⁻¹ * E_k) = (Q⁻¹ * E_k) * (T_{A,11} * T_{B,11}⁻¹)`, and
3. `Lᴴ * (S * A * V) * X_stab = (Q⁻¹ * T_B) * E_k * M_k = Sig * Z_k * M_k`. -/
theorem qz_ordered_triangular_subspace_update {N d s ℓ k : ℕ} (hk : k ≤ ℓ)
    (A : Matrix (Fin N) (Fin N) ℂ) (V : Matrix (Fin N) (Fin d) ℂ) (S : Matrix (Fin s) (Fin N) ℂ)
    (L : Matrix (Fin s) (Fin ℓ) ℂ) (Sig : Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (J : Matrix (Fin d) (Fin ℓ) ℂ)
    (Q Z T_A T_B : Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (hQ : IsUnit Q) (hZ : IsUnit Z) (hSig : IsUnit Sig)
    (hTA : Q * (Lᴴ * (S * A * V) * J) * Z = T_A)
    (hTB : Q * Sig * Z = T_B)
    (hTA_tri : T_A.IsUpperTriangular) (hTB_tri : T_B.IsUpperTriangular) :
    let E_k := leadingColsSelector ℓ k hk
    let Z_k := Z * E_k
    let X_stab := J * Z_k
    let T_A11 : Matrix (Fin k) (Fin k) ℂ :=
      Matrix.of fun i j ↦ T_A (Fin.castLE hk i) (Fin.castLE hk j)
    let T_B11 : Matrix (Fin k) (Fin k) ℂ :=
      Matrix.of fun i j ↦ T_B (Fin.castLE hk i) (Fin.castLE hk j)
    IsUnit T_B11 ∧
      (T_A * T_B⁻¹) * E_k = E_k * (T_A11 * T_B11⁻¹) ∧
      (Lᴴ * (S * A * V) * J * Sig⁻¹) * (Q⁻¹ * E_k) = (Q⁻¹ * E_k) * (T_A11 * T_B11⁻¹) ∧
      Lᴴ * (S * A * V) * X_stab = (Q⁻¹ * T_B) * E_k * (T_B11⁻¹ * T_A11) ∧
      (Q⁻¹ * T_B) * E_k * (T_B11⁻¹ * T_A11) = Sig * Z_k * (T_B11⁻¹ * T_A11) := by
  intro E_k Z_k X_stab T_A11 T_B11
  obtain ⟨hTBu, -⟩ := qz_pencil_mul_inv_eq A V S L Sig J Q Z T_A T_B hQ hZ hSig hTA hTB
  have hTB11u : IsUnit T_B11 := isUnit_leadingBlock_of_isUpperTriangular hk hTB_tri hTBu
  have hdetQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hdetTB : IsUnit T_B.det := (Matrix.isUnit_iff_isUnit_det T_B).mp hTBu
  have hdetTB11 : IsUnit T_B11.det := (Matrix.isUnit_iff_isUnit_det T_B11).mp hTB11u
  have hTAE : T_A * E_k = E_k * T_A11 := mul_leadingColsSelector_of_isUpperTriangular hk hTA_tri
  have hTBE : T_B * E_k = E_k * T_B11 := mul_leadingColsSelector_of_isUpperTriangular hk hTB_tri
  have hTBinvE : T_B⁻¹ * E_k = E_k * T_B11⁻¹ := by
    calc T_B⁻¹ * E_k
        = T_B⁻¹ * ((E_k * T_B11) * T_B11⁻¹) := by
            rw [Matrix.mul_assoc E_k T_B11 T_B11⁻¹, mul_nonsing_inv T_B11 hdetTB11, Matrix.mul_one]
      _ = T_B⁻¹ * ((T_B * E_k) * T_B11⁻¹) := by rw [← hTBE]
      _ = (T_B⁻¹ * T_B) * E_k * T_B11⁻¹ := by simp only [Matrix.mul_assoc]
      _ = E_k * T_B11⁻¹ := by rw [nonsing_inv_mul T_B hdetTB, Matrix.one_mul]
  have hpencilE : (T_A * T_B⁻¹) * E_k = E_k * (T_A11 * T_B11⁻¹) := by
    calc (T_A * T_B⁻¹) * E_k
        = T_A * (T_B⁻¹ * E_k) := Matrix.mul_assoc T_A T_B⁻¹ E_k
      _ = (T_A * E_k) * T_B11⁻¹ := by rw [hTBinvE, Matrix.mul_assoc]
      _ = E_k * (T_A11 * T_B11⁻¹) := by rw [hTAE, Matrix.mul_assoc]
  have hdefl :=
    qz_right_deflating_subspace A V S L Sig J Q Z T_A T_B E_k (T_A11 * T_B11⁻¹)
      hQ hZ hSig hTA hTB hpencilE
  have hSigZ : Q⁻¹ * T_B = Sig * Z := by
    rw [← hTB]
    calc Q⁻¹ * (Q * Sig * Z)
        = (Q⁻¹ * Q) * Sig * Z := by simp only [Matrix.mul_assoc]
      _ = Sig * Z := by rw [nonsing_inv_mul Q hdetQ, Matrix.one_mul]
  have hLHS : Lᴴ * (S * A * V) * X_stab = Q⁻¹ * E_k * T_A11 := by
    have h1 : Q⁻¹ * T_A = (Lᴴ * (S * A * V) * J) * Z := by
      rw [← hTA]
      calc Q⁻¹ * (Q * (Lᴴ * (S * A * V) * J) * Z)
          = (Q⁻¹ * Q) * (Lᴴ * (S * A * V) * J) * Z := by simp only [Matrix.mul_assoc]
        _ = (Lᴴ * (S * A * V) * J) * Z := by rw [nonsing_inv_mul Q hdetQ, Matrix.one_mul]
    calc Lᴴ * (S * A * V) * X_stab
        = ((Lᴴ * (S * A * V) * J) * Z) * E_k := by
            dsimp only [X_stab, Z_k]; simp only [Matrix.mul_assoc]
      _ = (Q⁻¹ * T_A) * E_k := by rw [← h1]
      _ = Q⁻¹ * (T_A * E_k) := Matrix.mul_assoc Q⁻¹ T_A E_k
      _ = Q⁻¹ * E_k * T_A11 := by rw [hTAE, Matrix.mul_assoc]
  have hRHS : (Q⁻¹ * T_B) * E_k * (T_B11⁻¹ * T_A11) = Q⁻¹ * E_k * T_A11 := by
    calc (Q⁻¹ * T_B) * E_k * (T_B11⁻¹ * T_A11)
        = Q⁻¹ * (T_B * E_k) * (T_B11⁻¹ * T_A11) := by simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * E_k * (T_B11 * T_B11⁻¹) * T_A11 := by rw [hTBE]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * E_k * T_A11 := by rw [mul_nonsing_inv T_B11 hdetTB11, Matrix.mul_one]
  refine ⟨hTB11u, hpencilE, hdefl, hLHS.trans hRHS.symm, ?_⟩
  rw [hSigZ]
  dsimp only [Z_k]
  simp only [Matrix.mul_assoc]

end OrderedQZUpdate

/-! ### Part C: Stabilized Sketched GMRES-Type Approximant (Remark 4.1, `main.tex:524-536`) -/

section SVDStabilizationGMRES

/-- **Truncated-SVD substitution derivation for sketched GMRES-type (`main.tex:525-535`)**:
given truncated SVD factors `(L, Sig, J)` for `S * W` with `Lᴴ * L = 1`, `IsUnit Sig`, and
`IsUnit (Lᴴ * S * V * J)`, substituting `S * V ↦ S * V * J * Sig⁻¹`, `S * W ↦ L`, and
`V ↦ V * J * Sig⁻¹` in `sketchedGMRESTypeApprox` (`eq:sgmres`) and conjugating `holoMatrixFun`
by `Sig` yields `stabilizedSketchedGMRESTypeApprox` (`main.tex:533`). -/
theorem stabilizedSketchedGMRESTypeApprox_of_svd_substitution {N d s ℓ : Type*}
    [Fintype N] [DecidableEq N] [Fintype d]
    [Fintype s] [Fintype ℓ] [DecidableEq ℓ]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (V : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s ℓ ℂ) (Sig : Matrix ℓ ℓ ℂ) (J : Matrix d ℓ ℂ) (b : EuclideanSpace ℂ N)
    (hL : Lᴴ * L = 1) (hSig : IsUnit Sig) (hB : IsUnit (Lᴴ * S * V * J))
    (hspec : spectrum ℂ ((Lᴴ * S * V * J)⁻¹ * Sig) ⊆ U)
    (hspec' : spectrum ℂ ((Lᴴ * (S * V * J * Sig⁻¹))⁻¹ * (Lᴴ * L)) ⊆ U := by
      have hdetS : IsUnit Sig.det := (Matrix.isUnit_iff_isUnit_det Sig).mp hSig
      have hdetB : IsUnit (Lᴴ * S * V * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hB
      have hinv : (Lᴴ * (S * V * J * Sig⁻¹))⁻¹ = Sig * (Lᴴ * S * V * J)⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        calc (Lᴴ * (S * V * J * Sig⁻¹)) * (Sig * (Lᴴ * S * V * J)⁻¹)
            = (Lᴴ * S * V * J) * (Sig⁻¹ * Sig) * (Lᴴ * S * V * J)⁻¹ := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by
                rw [nonsing_inv_mul Sig hdetS, Matrix.mul_one, mul_nonsing_inv _ hdetB]
      have hconj :
          (Lᴴ * (S * V * J * Sig⁻¹))⁻¹ * (Lᴴ * L) =
            Sig * ((Lᴴ * S * V * J)⁻¹ * Sig) * Sig⁻¹ := by
        rw [hinv, hL, Matrix.mul_one]
        calc Sig * (Lᴴ * S * V * J)⁻¹
            = Sig * (Lᴴ * S * V * J)⁻¹ * (Sig * Sig⁻¹) := by
                rw [mul_nonsing_inv Sig hdetS, Matrix.mul_one]
          _ = Sig * ((Lᴴ * S * V * J)⁻¹ * Sig) * Sig⁻¹ := by simp only [Matrix.mul_assoc]
      rw [hconj, spectrum_mul_mul_inv_eq _ hSig]
      exact hspec) :
    ((V * J * Sig⁻¹) *
      holoMatrixFun U f ((Lᴴ * (S * V * J * Sig⁻¹))⁻¹ * (Lᴴ * L)) hspec' *
      (Lᴴ * (S * V * J * Sig⁻¹))⁻¹ * Lᴴ * S).toEuclideanLin b =
    stabilizedSketchedGMRESTypeApprox U f V S L Sig J b hspec := by
  have hdetS : IsUnit Sig.det := (Matrix.isUnit_iff_isUnit_det Sig).mp hSig
  have hdetB : IsUnit (Lᴴ * S * V * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hinv : (Lᴴ * (S * V * J * Sig⁻¹))⁻¹ = Sig * (Lᴴ * S * V * J)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Lᴴ * (S * V * J * Sig⁻¹)) * (Sig * (Lᴴ * S * V * J)⁻¹)
        = (Lᴴ * S * V * J) * (Sig⁻¹ * Sig) * (Lᴴ * S * V * J)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [nonsing_inv_mul Sig hdetS, Matrix.mul_one, mul_nonsing_inv _ hdetB]
  have hconj :
      (Lᴴ * (S * V * J * Sig⁻¹))⁻¹ * (Lᴴ * L) =
        Sig * ((Lᴴ * S * V * J)⁻¹ * Sig) * Sig⁻¹ := by
    rw [hinv, hL, Matrix.mul_one]
    calc Sig * (Lᴴ * S * V * J)⁻¹
        = Sig * (Lᴴ * S * V * J)⁻¹ * (Sig * Sig⁻¹) := by
            rw [mul_nonsing_inv Sig hdetS, Matrix.mul_one]
      _ = Sig * ((Lᴴ * S * V * J)⁻¹ * Sig) * Sig⁻¹ := by simp only [Matrix.mul_assoc]
  have hspec_conj : spectrum ℂ (Sig * ((Lᴴ * S * V * J)⁻¹ * Sig) * Sig⁻¹) ⊆ U := by
    rwa [← hconj]
  rw [stabilizedSketchedGMRESTypeApprox_def]
  congr 2
  rw [holoMatrixFun_congr_matrix U f hconj hspec' hspec_conj,
    holoMatrixFun_conj' U f ((Lᴴ * S * V * J)⁻¹ * Sig) hSig hspec hspec_conj, hinv]
  calc (V * J * Sig⁻¹) * (Sig * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec * Sig⁻¹) *
        (Sig * (Lᴴ * S * V * J)⁻¹) * Lᴴ * S
      = V * (J * ((Sig⁻¹ * Sig) * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec *
          (Sig⁻¹ * Sig)) * (Lᴴ * S * V * J)⁻¹ * Lᴴ * S) := by simp only [Matrix.mul_assoc]
    _ = V * (J * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec *
          (Lᴴ * S * V * J)⁻¹ * Lᴴ * S) := by
          rw [nonsing_inv_mul Sig hdetS, Matrix.one_mul, Matrix.mul_one]

/-- **Reduced-matrix similarity for untruncated SVD GMRES-type (`ℓ = d`)**: when
`S * W = L * Sig * Jᴴ` with `Lᴴ * L = 1`, `Jᴴ * J = 1`, `IsUnit Sig`, and
`IsUnit (Lᴴ * S * V * J)`, the reduced matrix `((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))`
is conjugate via `J` to `(Lᴴ * S * V * J)⁻¹ * Sig`. -/
theorem sketchedGMRESType_reduced_eq_conj_of_svd {N d s : Type*}
    [Fintype N] [Fintype d] [DecidableEq d] [Fintype s]
    (V W : Matrix N d ℂ) (S : Matrix s N ℂ)
    {L : Matrix s d ℂ} {Sig J : Matrix d d ℂ}
    (hSVD : S * W = L * Sig * Jᴴ) (hL : Lᴴ * L = 1) (hJ : Jᴴ * J = 1)
    (hSig : IsUnit Sig) (hB : IsUnit (Lᴴ * S * V * J)) :
    ((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W)) =
      J * ((Lᴴ * S * V * J)⁻¹ * Sig) * J⁻¹ := by
  have hJu : IsUnit J := isUnit_of_conjTranspose_mul_self_sq hJ
  have hJinv : J⁻¹ = Jᴴ := inv_eq_conjTranspose_of_conjTranspose_mul_self hJ
  have hJJH : J * Jᴴ = 1 := mul_conjTranspose_of_conjTranspose_mul_self hJ
  have hSigH : IsUnit Sigᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det Sig).mp hSig).star
  have hdetSigH : IsUnit Sigᴴ.det := (Matrix.isUnit_iff_isUnit_det Sigᴴ).mp hSigH
  have hdetB : IsUnit (Lᴴ * S * V * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hSW_H : (S * W)ᴴ = J * Sigᴴ * Lᴴ := by
    rw [hSVD, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hSWSW : (S * W)ᴴ * (S * W) = J * (Sigᴴ * Sig) * Jᴴ := by
    rw [hSW_H, hSVD]
    calc (J * Sigᴴ * Lᴴ) * (L * Sig * Jᴴ)
        = J * Sigᴴ * ((Lᴴ * L) * Sig) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = J * (Sigᴴ * Sig) * Jᴴ := by rw [hL, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hSWSV : (S * W)ᴴ * (S * V) = J * (Sigᴴ * (Lᴴ * S * V * J)) * Jᴴ := by
    rw [hSW_H]
    calc (J * Sigᴴ * Lᴴ) * (S * V)
        = (J * Sigᴴ * Lᴴ) * (S * V) * (J * Jᴴ) := by rw [hJJH, Matrix.mul_one]
      _ = J * (Sigᴴ * (Lᴴ * S * V * J)) * Jᴴ := by simp only [Matrix.mul_assoc]
  have hSWSV_inv : ((S * W)ᴴ * (S * V))⁻¹ = J * (Lᴴ * S * V * J)⁻¹ * Sigᴴ⁻¹ * Jᴴ := by
    rw [hSWSV]
    refine Matrix.inv_eq_right_inv ?_
    calc (J * (Sigᴴ * (Lᴴ * S * V * J)) * Jᴴ) * (J * (Lᴴ * S * V * J)⁻¹ * Sigᴴ⁻¹ * Jᴴ)
        = J * Sigᴴ * ((Lᴴ * S * V * J) * ((Jᴴ * J) * (Lᴴ * S * V * J)⁻¹)) * Sigᴴ⁻¹ * Jᴴ := by
            simp only [Matrix.mul_assoc]
      _ = J * (Sigᴴ * Sigᴴ⁻¹) * Jᴴ := by
            rw [hJ, Matrix.one_mul, mul_nonsing_inv _ hdetB, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv Sigᴴ hdetSigH, Matrix.mul_one, hJJH]
  rw [hSWSV_inv, hSWSW, hJinv]
  calc (J * (Lᴴ * S * V * J)⁻¹ * Sigᴴ⁻¹ * Jᴴ) * (J * (Sigᴴ * Sig) * Jᴴ)
      = J * (Lᴴ * S * V * J)⁻¹ * ((Sigᴴ⁻¹ * ((Jᴴ * J) * Sigᴴ)) * Sig) * Jᴴ := by
          simp only [Matrix.mul_assoc]
    _ = J * ((Lᴴ * S * V * J)⁻¹ * Sig) * Jᴴ := by
          rw [hJ, Matrix.one_mul, nonsing_inv_mul Sigᴴ hdetSigH, Matrix.one_mul]
          simp only [Matrix.mul_assoc]

/-- **Spectral equivalence for untruncated SVD GMRES-type stabilization (`ℓ = d`)**:
`(Lᴴ * S * V * J)⁻¹ * Sig` and `((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))` have the same
complex spectrum. -/
theorem spectrum_stabilizedSketchedGMRESType_eq {N d s : Type*}
    [Fintype N] [Fintype d] [DecidableEq d] [Fintype s]
    (V W : Matrix N d ℂ) (S : Matrix s N ℂ)
    {L : Matrix s d ℂ} {Sig J : Matrix d d ℂ}
    (hSVD : S * W = L * Sig * Jᴴ) (hL : Lᴴ * L = 1) (hJ : Jᴴ * J = 1)
    (hSig : IsUnit Sig) (hB : IsUnit (Lᴴ * S * V * J)) :
    spectrum ℂ ((Lᴴ * S * V * J)⁻¹ * Sig) =
      spectrum ℂ (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) := by
  have hJu : IsUnit J := isUnit_of_conjTranspose_mul_self_sq hJ
  rw [sketchedGMRESType_reduced_eq_conj_of_svd V W S hSVD hL hJ hSig hB,
    spectrum_mul_mul_inv_eq _ hJu]

/-- **Untruncated SVD equivalence for sketched GMRES-type (`ℓ = d`, Remark 4.1)**: when
`S * W = L * Sig * Jᴴ` with `Lᴴ * L = 1`, `Jᴴ * J = 1`, `IsUnit Sig`, and
`IsUnit (Lᴴ * S * V * J)`, `stabilizedSketchedGMRESTypeApprox` (`main.tex:533`) equals
`sketchedGMRESTypeApprox` (`eq:sgmres`). -/
theorem stabilizedSketchedGMRESTypeApprox_eq_sketchedGMRESTypeApprox {N d s : Type*}
    [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d] [Fintype s]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (V W : Matrix N d ℂ) (S : Matrix s N ℂ)
    (L : Matrix s d ℂ) (Sig J : Matrix d d ℂ) (b : EuclideanSpace ℂ N)
    (hSVD : S * W = L * Sig * Jᴴ) (hL : Lᴴ * L = 1) (hJ : Jᴴ * J = 1)
    (hSig : IsUnit Sig) (hB : IsUnit (Lᴴ * S * V * J))
    (hspec : spectrum ℂ (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) ⊆ U)
    (hspec' : spectrum ℂ ((Lᴴ * S * V * J)⁻¹ * Sig) ⊆ U := by
      rwa [spectrum_stabilizedSketchedGMRESType_eq V W S hSVD hL hJ hSig hB]) :
    stabilizedSketchedGMRESTypeApprox U f V S L Sig J b hspec' =
      sketchedGMRESTypeApprox U f V W S b hspec := by
  have hJu : IsUnit J := isUnit_of_conjTranspose_mul_self_sq hJ
  have hJinv : J⁻¹ = Jᴴ := inv_eq_conjTranspose_of_conjTranspose_mul_self hJ
  have hJJH : J * Jᴴ = 1 := mul_conjTranspose_of_conjTranspose_mul_self hJ
  have hSigH : IsUnit Sigᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det Sig).mp hSig).star
  have hdetSigH : IsUnit Sigᴴ.det := (Matrix.isUnit_iff_isUnit_det Sigᴴ).mp hSigH
  have hdetB : IsUnit (Lᴴ * S * V * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hconj := sketchedGMRESType_reduced_eq_conj_of_svd V W S hSVD hL hJ hSig hB
  have hspec_conj : spectrum ℂ (J * ((Lᴴ * S * V * J)⁻¹ * Sig) * J⁻¹) ⊆ U := by
    rwa [← hconj]
  have hf :
      holoMatrixFun U f (((S * W)ᴴ * (S * V))⁻¹ * ((S * W)ᴴ * (S * W))) hspec =
        J * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec' * Jᴴ := by
    rw [holoMatrixFun_congr_matrix U f hconj hspec hspec_conj,
      holoMatrixFun_conj' U f ((Lᴴ * S * V * J)⁻¹ * Sig) hJu hspec' hspec_conj, hJinv]
  have hSW_H : (S * W)ᴴ = J * Sigᴴ * Lᴴ := by
    rw [hSVD, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hSWSV : (S * W)ᴴ * (S * V) = J * (Sigᴴ * (Lᴴ * S * V * J)) * Jᴴ := by
    rw [hSW_H]
    calc (J * Sigᴴ * Lᴴ) * (S * V)
        = (J * Sigᴴ * Lᴴ) * (S * V) * (J * Jᴴ) := by rw [hJJH, Matrix.mul_one]
      _ = J * (Sigᴴ * (Lᴴ * S * V * J)) * Jᴴ := by simp only [Matrix.mul_assoc]
  have hSWSV_inv : ((S * W)ᴴ * (S * V))⁻¹ = J * (Lᴴ * S * V * J)⁻¹ * Sigᴴ⁻¹ * Jᴴ := by
    rw [hSWSV]
    refine Matrix.inv_eq_right_inv ?_
    calc (J * (Sigᴴ * (Lᴴ * S * V * J)) * Jᴴ) * (J * (Lᴴ * S * V * J)⁻¹ * Sigᴴ⁻¹ * Jᴴ)
        = J * Sigᴴ * ((Lᴴ * S * V * J) * ((Jᴴ * J) * (Lᴴ * S * V * J)⁻¹)) * Sigᴴ⁻¹ * Jᴴ := by
            simp only [Matrix.mul_assoc]
      _ = J * (Sigᴴ * Sigᴴ⁻¹) * Jᴴ := by
            rw [hJ, Matrix.one_mul, mul_nonsing_inv _ hdetB, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv Sigᴴ hdetSigH, Matrix.mul_one, hJJH]
  have hright : ((S * W)ᴴ * (S * V))⁻¹ * (S * W)ᴴ = J * (Lᴴ * S * V * J)⁻¹ * Lᴴ := by
    rw [hSWSV_inv, hSW_H]
    calc (J * (Lᴴ * S * V * J)⁻¹ * Sigᴴ⁻¹ * Jᴴ) * (J * Sigᴴ * Lᴴ)
        = J * (Lᴴ * S * V * J)⁻¹ * (Sigᴴ⁻¹ * ((Jᴴ * J) * Sigᴴ)) * Lᴴ := by
            simp only [Matrix.mul_assoc]
      _ = J * (Lᴴ * S * V * J)⁻¹ * Lᴴ := by
            rw [hJ, Matrix.one_mul, nonsing_inv_mul Sigᴴ hdetSigH, Matrix.mul_one]
  rw [stabilizedSketchedGMRESTypeApprox_def, sketchedGMRESTypeApprox_def]
  congr 2
  rw [hf]
  calc V * (J * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec' *
          (Lᴴ * S * V * J)⁻¹ * Lᴴ * S)
      = V * (J * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec' *
          ((Jᴴ * J) * (Lᴴ * S * V * J)⁻¹) * Lᴴ * S) := by rw [hJ, Matrix.one_mul]
    _ = V * (J * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec' * Jᴴ) *
          (J * (Lᴴ * S * V * J)⁻¹ * Lᴴ) * S := by simp only [Matrix.mul_assoc]
    _ = V * (J * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec' * Jᴴ) *
          (((S * W)ᴴ * (S * V))⁻¹ * (S * W)ᴴ) * S := by rw [← hright]
    _ = V * (J * holoMatrixFun U f ((Lᴴ * S * V * J)⁻¹ * Sig) hspec' * Jᴴ) *
          ((S * W)ᴴ * (S * V))⁻¹ * (S * W)ᴴ * S := by simp only [Matrix.mul_assoc]

end SVDStabilizationGMRES

/-! ### Part D: Sketched Arnoldi Identities and Truncated-Arnoldi Complexity (Section 4.2) -/

section SketchedArnoldiComplexity

/-- **Sketched Arnoldi relation (`main.tex:555-557`)**: if
`A.IsArnoldiRelation V_m H_m h_sub v_next` (`A * V_m = V_m * H_m + h_sub v_next e_{m-1}ᵀ`),
then left-multiplying by `S` yields
`S * A * V_m = (S * V_m) * H_m + h_sub (S *ᵥ v_next) e_{m-1}ᵀ`. -/
theorem sketched_arnoldi_relation {N s : Type*} [Fintype N] {m : ℕ}
    (S : Matrix s N ℂ) (A : Matrix N N ℂ) (V_m : Matrix N (Fin m) ℂ)
    (H_m : Matrix (Fin m) (Fin m) ℂ) (h_sub : ℂ) (v_next : N → ℂ)
    (hArn : A.IsArnoldiRelation V_m H_m h_sub v_next) :
    S * A * V_m =
      (S * V_m) * H_m +
        Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then h_sub * (S *ᵥ v_next) i else 0 := by
  calc S * A * V_m
      = S * (A * V_m) := Matrix.mul_assoc S A V_m
    _ = S * (V_m * H_m +
          Matrix.of fun i (j : Fin m) ↦ if (j : ℕ) + 1 = m then h_sub * v_next i else 0) := by
          rw [hArn.2]
    _ = (S * V_m) * H_m +
          S * Matrix.of fun i (j : Fin m) ↦ if (j : ℕ) + 1 = m then h_sub * v_next i else 0 := by
          rw [Matrix.mul_add, Matrix.mul_assoc]
    _ = (S * V_m) * H_m +
          Matrix.of fun i (j : Fin m) ↦
            if (j : ℕ) + 1 = m then h_sub * (S *ᵥ v_next) i else 0 := by
          congr 1
          ext i j
          simp only [Matrix.mul_apply, Matrix.of_apply, mulVec, dotProduct]
          by_cases hj : (j : ℕ) + 1 = m
          · simp only [hj, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
          · simp [hj]

/-- **Sketched augmented Arnoldi block relation (`main.tex:554-558`)**: for an augmented basis
`V_aug = Matrix.fromCols U_b V_m` with `A.IsArnoldiRelation V_m H_m h_sub v_next`,
`S * V_aug = Matrix.fromCols (S * U_b) (S * V_m)` and
`S * A * V_aug = Matrix.fromCols (S * A * U_b) ((S * V_m) * H_m + h_sub (S *ᵥ v_next) e_{m-1}ᵀ)`. -/
theorem sketched_augmented_arnoldi_relation {N s k : Type*} [Fintype N] {m : ℕ}
    (S : Matrix s N ℂ) (A : Matrix N N ℂ) (U_b : Matrix N k ℂ) (V_m : Matrix N (Fin m) ℂ)
    (H_m : Matrix (Fin m) (Fin m) ℂ) (h_sub : ℂ) (v_next : N → ℂ)
    (hArn : A.IsArnoldiRelation V_m H_m h_sub v_next) :
    let V_aug := Matrix.fromCols U_b V_m
    S * V_aug = Matrix.fromCols (S * U_b) (S * V_m) ∧
      S * A * V_aug =
        Matrix.fromCols (S * A * U_b)
          ((S * V_m) * H_m +
            Matrix.of fun i (j : Fin m) ↦
              if (j : ℕ) + 1 = m then h_sub * (S *ᵥ v_next) i else 0) := by
  refine ⟨Matrix.mul_fromCols S U_b V_m, ?_⟩
  calc S * A * Matrix.fromCols U_b V_m
      = S * (A * Matrix.fromCols U_b V_m) := Matrix.mul_assoc S A (Matrix.fromCols U_b V_m)
    _ = S * Matrix.fromCols (A * U_b) (A * V_m) := by rw [Matrix.mul_fromCols]
    _ = Matrix.fromCols (S * (A * U_b)) (S * (A * V_m)) := Matrix.mul_fromCols S _ _
    _ = Matrix.fromCols (S * A * U_b)
          ((S * V_m) * H_m +
            Matrix.of fun i (j : Fin m) ↦
              if (j : ℕ) + 1 = m then h_sub * (S *ᵥ v_next) i else 0) := by
          rw [← Matrix.mul_assoc S A U_b, ← Matrix.mul_assoc S A V_m,
            sketched_arnoldi_relation S A V_m H_m h_sub v_next hArn]

/-- **Sketched `t`-truncated Arnoldi relation (`main.tex:547-557`)**: any `t`-truncated Arnoldi
decomposition `A.IsIOMDecomp t V_m H_m h_sub v_next` has `t`-banded upper-Hessenberg `H_m` and
satisfies the sketched Arnoldi relation `S * A * V_m = (S * V_m) * H_m + ...`. -/
theorem truncated_arnoldi_sketched_relation {N s : Type*} [Fintype N] [DecidableEq N] {m t : ℕ}
    (S : Matrix s N ℂ) (A : Matrix N N ℂ) (V_m : Matrix N (Fin m) ℂ)
    (H_m : Matrix (Fin m) (Fin m) ℂ) (h_sub : ℂ) (v_next : EuclideanSpace ℂ N)
    (hIOM : A.IsIOMDecomp t V_m H_m h_sub v_next) :
    H_m.IsBandedUpperHessenberg t ∧
      S * A * V_m =
        (S * V_m) * H_m +
          Matrix.of fun i (j : Fin m) ↦
            if (j : ℕ) + 1 = m then h_sub * (S *ᵥ v_next.ofLp) i else 0 :=
  ⟨hIOM.2.1, sketched_arnoldi_relation S A V_m H_m h_sub v_next.ofLp hIOM.isArnoldiRelation⟩

/-- **Linear inner-product count bound for `t`-truncated Arnoldi (`main.tex:552`)**:
`Matrix.iomInnerProdCount t m ≤ m * t`. -/
theorem truncated_arnoldi_innerProdCount_le_mul (t m : ℕ) :
    Matrix.iomInnerProdCount t m ≤ m * t := by
  rw [Matrix.iomInnerProdCount_def]
  calc ∑ j ∈ Finset.range m, min t (j + 1)
      ≤ ∑ _ ∈ Finset.range m, t := Finset.sum_le_sum fun j _ ↦ Nat.min_le_left t (j + 1)
    _ = m * t := by simp

/-- **Strict inner-product complexity reduction (`main.tex:547, 552`)**: whenever `t < m`,
`t`-truncated Arnoldi performs strictly fewer inner products than full Arnoldi
(`Matrix.iomInnerProdCount t m < Matrix.fullArnoldiInnerProdCount m`). -/
theorem truncated_arnoldi_innerProdCount_lt_full {t m : ℕ} (htm : t < m) :
    Matrix.iomInnerProdCount t m < Matrix.fullArnoldiInnerProdCount m := by
  have hm : 1 ≤ m := by omega
  have hfull : ∀ n : ℕ, Matrix.fullArnoldiInnerProdCount n = ∑ j ∈ Finset.range n, (j + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Matrix.fullArnoldiInnerProdCount_succ, Finset.sum_range_succ, ih]
  rw [Matrix.iomInnerProdCount_def, hfull m]
  refine Finset.sum_lt_sum (fun j _ ↦ Nat.min_le_right t (j + 1)) ?_
  refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel hm]
  exact lt_of_le_of_lt (Nat.min_le_left t m) htm

/-- **Source discrepancy witness (`main.tex:547`)**: in `main.tex:547`, the text writes
`w_j := A v_{j+1}` before defining `v_{j+1} := \hat{w}_j / \|\hat{w}_j\|` (a self-referential
typo for `w_j := A v_j`). For `A = !![0, 1; 1, 0]` on `ℂ²` and `v₁ = e₀`, there is no nonzero
vector `v₂` simultaneously satisfying `w₁ = A v₂`, `w₁_hat = w₁ - ⟪v₁, w₁⟫ v₁`, and
`v₂ = ‖w₁_hat‖⁻¹ • w₁_hat`. -/
theorem truncated_arnoldi_self_referential_typo_inconsistent :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let v₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    ¬ ∃ v₂ : EuclideanSpace ℂ (Fin 2),
      v₂ ≠ 0 ∧
      let w₁ : EuclideanSpace ℂ (Fin 2) := A.toEuclideanLin v₂
      let w₁_hat : EuclideanSpace ℂ (Fin 2) := w₁ - ⟪v₁, w₁⟫_ℂ • v₁
      v₂ = ((‖w₁_hat‖⁻¹ : ℝ) : ℂ) • w₁_hat := by
  intro A v₁ ⟨v₂, hv₂_ne, hv₂_eq⟩
  dsimp only at hv₂_eq
  have hv₁0 : v₁ 0 = 1 := by simp [v₁]
  have hv₁1 : v₁ 1 = 0 := by simp [v₁]
  have hw₁0 : (A.toEuclideanLin v₂) 0 = v₂ 1 := by
    simp [A, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hw₁1 : (A.toEuclideanLin v₂) 1 = v₂ 0 := by
    simp [A, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hinner : ⟪v₁, A.toEuclideanLin v₂⟫_ℂ = v₂ 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [hv₁0, hv₁1, hw₁0]
  have hw_hat0 : (A.toEuclideanLin v₂ - ⟪v₁, A.toEuclideanLin v₂⟫_ℂ • v₁) 0 = 0 := by
    simp [hw₁0, hinner, hv₁0]
  have hv₂0 : v₂ 0 = 0 := by
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hv₂_eq
    simpa [hw_hat0] using h0
  have hw_hat1 : (A.toEuclideanLin v₂ - ⟪v₁, A.toEuclideanLin v₂⟫_ℂ • v₁) 1 = 0 := by
    simp [hw₁1, hv₁1, hv₂0]
  have hv₂1 : v₂ 1 = 0 := by
    have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hv₂_eq
    simpa [hw_hat1] using h1
  apply hv₂_ne
  ext i
  fin_cases i
  · exact hv₂0
  · exact hv₂1

end SketchedArnoldiComplexity

/-! ### Part E: A-Posteriori Sketched Error Estimation (Section 4.3, `main.tex:563-582`) -/

section SketchedErrorEstimation

/-- **Two-sided sketched error bound (`eq:sketched_err_est1`, `main.tex:573-576`)**:
if `S` is an `ε`-subspace embedding (`0 ≤ ε < 1`) for a subspace `Y` containing both `f_hat_m`
and `f_hat_md`, then
`(1 / √(1 + ε)) * ‖S (f_hat_md - f_hat_m)‖ ≤ ‖f_hat_md - f_hat_m‖ ≤
 (1 / √(1 - ε)) * ‖S (f_hat_md - f_hat_m)‖`. -/
theorem sketched_error_est_two_sided {N s : Type*} [Fintype N] [DecidableEq N] [Fintype s]
    {S : Matrix s N ℂ} {Y : Submodule ℂ (EuclideanSpace ℂ N)} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding Y ε)
    {f_hat_m f_hat_md : EuclideanSpace ℂ N} (hm : f_hat_m ∈ Y) (hmd : f_hat_md ∈ Y) :
    (1 / Real.sqrt (1 + ε)) * ‖S.toEuclideanLin (f_hat_md - f_hat_m)‖ ≤
      ‖f_hat_md - f_hat_m‖ ∧
    ‖f_hat_md - f_hat_m‖ ≤
      (1 / Real.sqrt (1 - ε)) * ‖S.toEuclideanLin (f_hat_md - f_hat_m)‖ := by
  have hdiff : f_hat_md - f_hat_m ∈ Y := Y.sub_mem hmd hm
  have hlo := hS.sqrt_mul_norm_le hdiff
  have hhi := hS.norm_le_sqrt_mul hdiff
  have hpos1 : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr (by linarith [hS.nonneg])
  have hpos2 : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr hS.one_sub_pos
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hpos1]
    exact hhi
  · rw [one_div, le_inv_mul_iff₀ hpos2]
    exact hlo

/-- **Range-embedding form of `eq:sketched_err_est1`**: if `S` is an `ε`-subspace embedding for
`LinearMap.range V_md.toEuclideanLin` and `LinearMap.range V_m.toEuclideanLin ≤
LinearMap.range V_md.toEuclideanLin`, then the two-sided sketched error bound holds for any
`f_hat_m = V_m.toEuclideanLin y_m` and `f_hat_md = V_md.toEuclideanLin y_md`. -/
theorem sketched_error_est_range_two_sided {N m md s : Type*}
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype md] [DecidableEq md] [Fintype s]
    {S : Matrix s N ℂ} {V_m : Matrix N m ℂ} {V_md : Matrix N md ℂ} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range V_md.toEuclideanLin) ε)
    (hsub : LinearMap.range V_m.toEuclideanLin ≤ LinearMap.range V_md.toEuclideanLin)
    (y_m : EuclideanSpace ℂ m) (y_md : EuclideanSpace ℂ md) :
    (1 / Real.sqrt (1 + ε)) *
      ‖S.toEuclideanLin (V_md.toEuclideanLin y_md - V_m.toEuclideanLin y_m)‖ ≤
      ‖V_md.toEuclideanLin y_md - V_m.toEuclideanLin y_m‖ ∧
    ‖V_md.toEuclideanLin y_md - V_m.toEuclideanLin y_m‖ ≤
      (1 / Real.sqrt (1 - ε)) *
      ‖S.toEuclideanLin (V_md.toEuclideanLin y_md - V_m.toEuclideanLin y_m)‖ :=
  sketched_error_est_two_sided hS (hsub ⟨y_m, rfl⟩) ⟨y_md, rfl⟩

/-- Zero-padded short coefficient vector `[y_m; 0_d] : EuclideanSpace ℂ (m ⊕ d)`
(`main.tex:580`). -/
@[expose] noncomputable def zeroPadVec {m d : Type*}
    (y_m : EuclideanSpace ℂ m) : EuclideanSpace ℂ (m ⊕ d) :=
  WithLp.toLp 2 (Sum.elim y_m.ofLp 0)

/-- Definitional expansion of `zeroPadVec`. -/
theorem zeroPadVec_def {m d : Type*}
    (y_m : EuclideanSpace ℂ m) :
    zeroPadVec (d := d) y_m = WithLp.toLp 2 (Sum.elim y_m.ofLp 0) := rfl

@[simp, grind =]
theorem zeroPadVec_apply_inl {m d : Type*}
    (y_m : EuclideanSpace ℂ m) (i : m) :
    zeroPadVec (d := d) y_m (Sum.inl i) = y_m i := rfl

@[simp, grind =]
theorem zeroPadVec_apply_inr {m d : Type*}
    (y_m : EuclideanSpace ℂ m) (j : d) :
    zeroPadVec (d := d) y_m (Sum.inr j) = 0 := rfl

/-- Applying an extended basis `[V_m, V_extra]` to `zeroPadVec y_m` recovers `V_m y_m`. -/
theorem fromCols_toEuclideanLin_zeroPadVec {N m d : Type*}
    [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
    (V_m : Matrix N m ℂ) (V_extra : Matrix N d ℂ) (y_m : EuclideanSpace ℂ m) :
    (Matrix.fromCols V_m V_extra).toEuclideanLin (zeroPadVec y_m) =
      V_m.toEuclideanLin y_m := by
  ext i
  simp only [zeroPadVec_def, toEuclideanLin, toLpLin_apply, Matrix.fromCols_mulVec_sumElim,
    Matrix.mulVec_zero, add_zero]

/-- **Sketched iterate difference in short coefficient form (`main.tex:579-580`)**:
when `V_md = Matrix.fromCols V_m V_extra`,
`S (V_md y_md - V_m y_m) = (S * V_md) (y_md - zeroPadVec y_m)`. -/
theorem sketched_diff_eq_zeroPadVec {N m d s : Type*}
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype d] [DecidableEq d]
    (S : Matrix s N ℂ) (V_m : Matrix N m ℂ) (V_extra : Matrix N d ℂ)
    (y_m : EuclideanSpace ℂ m) (y_md : EuclideanSpace ℂ (m ⊕ d)) :
    let V_md := Matrix.fromCols V_m V_extra
    S.toEuclideanLin (V_md.toEuclideanLin y_md - V_m.toEuclideanLin y_m) =
      (S * V_md).toEuclideanLin (y_md - zeroPadVec y_m) := by
  intro V_md
  rw [← fromCols_toEuclideanLin_zeroPadVec V_m V_extra y_m, ← map_sub]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-- **Short-coefficient a-posteriori error upper bound (`main.tex:578-581`)**: when
`V_md = Matrix.fromCols V_m V_extra` and `S` is an `ε`-subspace embedding for
`LinearMap.range V_md.toEuclideanLin`,
`‖V_md y_md - V_m y_m‖ ≤ (1 / √(1 - ε)) * ‖(S * V_md) (y_md - [y_m; 0_d])‖`. -/
theorem sketched_error_est_zeroPad_upper {N m d s : Type*}
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype d] [DecidableEq d] [Fintype s]
    {S : Matrix s N ℂ} {V_m : Matrix N m ℂ} {V_extra : Matrix N d ℂ} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range (Matrix.fromCols V_m V_extra).toEuclideanLin) ε)
    (y_m : EuclideanSpace ℂ m) (y_md : EuclideanSpace ℂ (m ⊕ d)) :
    let V_md := Matrix.fromCols V_m V_extra
    ‖V_md.toEuclideanLin y_md - V_m.toEuclideanLin y_m‖ ≤
      (1 / Real.sqrt (1 - ε)) *
        ‖(S * V_md).toEuclideanLin (y_md - zeroPadVec y_m)‖ := by
  intro V_md
  have hsub : LinearMap.range V_m.toEuclideanLin ≤ LinearMap.range V_md.toEuclideanLin := by
    rintro _ ⟨y, rfl⟩
    exact ⟨zeroPadVec y, fromCols_toEuclideanLin_zeroPadVec V_m V_extra y⟩
  have hbound := (sketched_error_est_range_two_sided hS hsub y_m y_md).2
  rwa [sketched_diff_eq_zeroPadVec S V_m V_extra y_m y_md] at hbound

/-- **Two-sided short-coefficient error sandwich (`main.tex:573-581`)**:
`(1 / √(1 + ε)) * ‖(S * V_md) (y_md - [y_m; 0_d])‖ ≤ ‖V_md y_md - V_m y_m‖ ≤
 (1 / √(1 - ε)) * ‖(S * V_md) (y_md - [y_m; 0_d])‖`. -/
theorem sketched_error_est_zeroPad_two_sided {N m d s : Type*}
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    [Fintype d] [DecidableEq d] [Fintype s]
    {S : Matrix s N ℂ} {V_m : Matrix N m ℂ} {V_extra : Matrix N d ℂ} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range (Matrix.fromCols V_m V_extra).toEuclideanLin) ε)
    (y_m : EuclideanSpace ℂ m) (y_md : EuclideanSpace ℂ (m ⊕ d)) :
    let V_md := Matrix.fromCols V_m V_extra
    (1 / Real.sqrt (1 + ε)) *
      ‖(S * V_md).toEuclideanLin (y_md - zeroPadVec y_m)‖ ≤
      ‖V_md.toEuclideanLin y_md - V_m.toEuclideanLin y_m‖ ∧
    ‖V_md.toEuclideanLin y_md - V_m.toEuclideanLin y_m‖ ≤
      (1 / Real.sqrt (1 - ε)) *
        ‖(S * V_md).toEuclideanLin (y_md - zeroPadVec y_m)‖ := by
  intro V_md
  have hsub : LinearMap.range V_m.toEuclideanLin ≤ LinearMap.range V_md.toEuclideanLin := by
    rintro _ ⟨y, rfl⟩
    exact ⟨zeroPadVec y, fromCols_toEuclideanLin_zeroPadVec V_m V_extra y⟩
  have hbound := sketched_error_est_range_two_sided hS hsub y_m y_md
  rwa [sketched_diff_eq_zeroPadVec S V_m V_extra y_m y_md] at hbound

/-- **Source discrepancy counterexample (`main.tex:572`)**: if `S` is an `ε`-subspace embedding
ONLY for `LinearMap.range V_m.toEuclideanLin` (as stated in `main.tex:572`) and not for
`LinearMap.range V_{m+d}.toEuclideanLin`, then the error bound
`‖f_hat_{m+d} - f_hat_m‖ ≤ (1 / √(1 - ε)) * ‖S (f_hat_{m+d} - f_hat_m)‖` can fail. Specifically,
for `V_m = [e₀]`, `V_{m+d} = [e₀, e₁]`, and `S = diag(1, 0)` on `ℂ²`, `S` is a `0`-subspace
embedding for `span(V_m)`, yet `f_hat_m = e₀` and `f_hat_{m+d} = e₀ + e₁` give
`‖f_hat_{m+d} - f_hat_m‖ = 1 > 0 = (1 / √(1 - 0)) * ‖S (f_hat_{m+d} - f_hat_m)‖`. -/
theorem not_sketched_error_est_of_only_smaller_subspace :
    let V_m : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let V_extra : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let V_md : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromCols V_m V_extra
    let S : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 0]
    let y_m : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
    let y_md : EuclideanSpace ℂ (Fin 1 ⊕ Fin 1) :=
      EuclideanSpace.single (Sum.inl 0) 1 + EuclideanSpace.single (Sum.inr 0) 1
    let f_hat_m : EuclideanSpace ℂ (Fin 2) := V_m.toEuclideanLin y_m
    let f_hat_md : EuclideanSpace ℂ (Fin 2) := V_md.toEuclideanLin y_md
    S.IsSubspaceEmbedding (LinearMap.range V_m.toEuclideanLin) 0 ∧
      ¬ (‖f_hat_md - f_hat_m‖ ≤
          (1 / Real.sqrt (1 - 0)) * ‖S.toEuclideanLin (f_hat_md - f_hat_m)‖) := by
  intro V_m V_extra V_md S y_m y_md f_hat_m f_hat_md
  refine ⟨⟨le_rfl, zero_lt_one, ?_⟩, ?_⟩
  · rintro _ ⟨c, rfl⟩
    have hV1 : (V_m.toEuclideanLin c) 1 = 0 := by
      simp [V_m, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    have hSV0 : (S.toEuclideanLin (V_m.toEuclideanLin c)) 0 = (V_m.toEuclideanLin c) 0 := by
      simp [S, toEuclideanLin, toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_two]
    have hSV1 : (S.toEuclideanLin (V_m.toEuclideanLin c)) 1 = 0 := by
      simp [S, toEuclideanLin, toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_two]
    have hnorm : ‖S.toEuclideanLin (V_m.toEuclideanLin c)‖ = ‖V_m.toEuclideanLin c‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        hSV0, hSV1, hV1]
    rw [hnorm, sub_zero, add_zero, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · have hdiff : f_hat_md - f_hat_m = EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i
      fin_cases i <;>
        simp [f_hat_md, f_hat_m, V_md, V_m, V_extra, y_m, y_md, toLpLin_apply, mulVec, dotProduct,
          Function.swap]
    have hnorm_diff : ‖f_hat_md - f_hat_m‖ = 1 := by
      rw [hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    have hS_diff : S.toEuclideanLin (f_hat_md - f_hat_m) = 0 := by
      rw [hdiff]
      ext i
      fin_cases i <;> simp [S, toEuclideanLin, toLpLin_apply]
    rw [hnorm_diff, hS_diff, norm_zero, mul_zero]
    norm_num

end SketchedErrorEstimation

/-! ### Part F: Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Intended-domain non-vacuity witness**: over `ℂ` on `Fin 3` and `Fin 2`, there exist:
- a non-diagonal matrix `A : Matrix (Fin 3) (Fin 3) ℂ`,
- a non-orthogonal full-column-rank basis `V : Matrix (Fin 3) (Fin 2) ℂ`,
- a non-identity `(3/4)`-subspace embedding `S : Matrix (Fin 2) (Fin 3) ℂ` for `range V`
  (satisfying `0 < 3/4 < 1`),
- nontrivial untruncated SVD factors `(L, Sig, J)` (`L ≠ 1`, `J ≠ 1`, `Sig = diag(2, 1/2)`) with
  `S * V = L * Sig * Jᴴ`, `Lᴴ * L = 1`, `Jᴴ * J = 1`, and `IsUnit Sig`,
- an open spectral neighborhood `U : Opens ℂ` and holomorphic `f : U → ℂ` with
  `stabilizedSketchedFOMApprox U f A V S L Sig J b hspec' = sketchedFOMApprox U f A V S b hspec`,
- a `1`-step Arnoldi relation `A.IsArnoldiRelation V₁ H₁ 1 v_next` with `v_next ≠ 0` satisfying
  `sketched_arnoldi_relation`, and
- distinct iterates `f_hat_m ≠ f_hat_md` satisfying the two-sided zero-padded sketched error
  sandwich (`main.tex:573-581`). -/
theorem exists_intended_domain_stabilization_arnoldi_error_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (V : Matrix (Fin 3) (Fin 2) ℂ)
      (S : Matrix (Fin 2) (Fin 3) ℂ) (L : Matrix (Fin 2) (Fin 2) ℂ)
      (Sig : Matrix (Fin 2) (Fin 2) ℂ) (J : Matrix (Fin 2) (Fin 2) ℂ)
      (U : Opens ℂ) (f : holomorphicFunctions U) (b : EuclideanSpace ℂ (Fin 3))
      (hspec : spectrum ℂ ((S * V).pinv * (S * A * V)) ⊆ U)
      (hspec' : spectrum ℂ (Lᴴ * (S * A * V) * J * Sig⁻¹) ⊆ U)
      (V₁ : Matrix (Fin 3) (Fin 1) ℂ) (H₁ : Matrix (Fin 1) (Fin 1) ℂ)
      (v_next : Fin 3 → ℂ)
      (V_m : Matrix (Fin 3) (Fin 1) ℂ) (V_extra : Matrix (Fin 3) (Fin 1) ℂ)
      (y_m : EuclideanSpace ℂ (Fin 1)) (y_md : EuclideanSpace ℂ (Fin 1 ⊕ Fin 1)),
      Vᴴ * V ≠ 1 ∧ S * V = L * Sig * Jᴴ ∧ Lᴴ * L = 1 ∧ Jᴴ * J = 1 ∧ IsUnit Sig ∧
      stabilizedSketchedFOMApprox U f A V S L Sig J b hspec' =
        sketchedFOMApprox U f A V S b hspec ∧
      A.IsArnoldiRelation V₁ H₁ 1 v_next ∧ v_next ≠ 0 ∧
      S.IsSubspaceEmbedding (LinearMap.range (Matrix.fromCols V_m V_extra).toEuclideanLin)
        (3 / 4) ∧
      (Matrix.fromCols V_m V_extra).toEuclideanLin y_md ≠ V_m.toEuclideanLin y_m ∧
      (1 / Real.sqrt (1 + 3 / 4)) *
        ‖(S * Matrix.fromCols V_m V_extra).toEuclideanLin (y_md - zeroPadVec y_m)‖ ≤
        ‖(Matrix.fromCols V_m V_extra).toEuclideanLin y_md - V_m.toEuclideanLin y_m‖ ∧
      ‖(Matrix.fromCols V_m V_extra).toEuclideanLin y_md - V_m.toEuclideanLin y_m‖ ≤
        (1 / Real.sqrt (1 - 3 / 4)) *
        ‖(S * Matrix.fromCols V_m V_extra).toEuclideanLin (y_md - zeroPadVec y_m)‖ := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 0, 2, 0; 0, 0, 3]
  let V : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 2; 2, 0]
  let S : Matrix (Fin 2) (Fin 3) ℂ := !![((2⁻¹ : ℝ) : ℂ), 0, 0; 0, 1, 0]
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let Sig : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), ((2⁻¹ : ℝ) : ℂ)]
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let U : Opens ℂ := ⊤
  let f : holomorphicFunctions U := of U id differentiableOn_id
  let b : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let hspec : spectrum ℂ ((S * V).pinv * (S * A * V)) ⊆ U := fun _ _ ↦ trivial
  let hspec' : spectrum ℂ (Lᴴ * (S * A * V) * J * Sig⁻¹) ⊆ U := fun _ _ ↦ trivial
  let V₁ : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let H₁ : Matrix (Fin 1) (Fin 1) ℂ := !![2]
  let v_next : Fin 3 → ℂ := Pi.single 0 1
  let V_m : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let V_extra : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let y_m : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  let y_md : EuclideanSpace ℂ (Fin 1 ⊕ Fin 1) :=
    EuclideanSpace.single (Sum.inl 0) 1 + EuclideanSpace.single (Sum.inr 0) 1
  have hV_nonorth : Vᴴ * V ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [V, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hSVD : S * V = L * Sig * Jᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, V, L, Sig, J, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_three]
  have hL : Lᴴ * L = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hJ : Jᴴ * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hSig : IsUnit Sig := by
    rw [Matrix.isUnit_iff_isUnit_det]
    dsimp [Sig]
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hstab := stabilizedSketchedFOMApprox_eq_sketchedFOMApprox U f A V S L Sig J b
    hSVD hL hJ hSig hspec hspec'
  have hArn : A.IsArnoldiRelation V₁ H₁ 1 v_next := by
    rw [Matrix.isArnoldiRelation_iff]
    refine ⟨Matrix.isUpperHessenberg_fin_iff.mpr fun i j hij ↦ by
      fin_cases i; fin_cases j; simp at hij, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, V₁, H₁, v_next, Matrix.mul_apply]
  have hv_ne : v_next ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v_next] at h0
  have hEmb :
      S.IsSubspaceEmbedding (LinearMap.range (Matrix.fromCols V_m V_extra).toEuclideanLin)
        (3 / 4) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rintro _ ⟨c, rfl⟩
    let x := (Matrix.fromCols V_m V_extra).toEuclideanLin c
    have hx2 : x 2 = 0 := by
      simp [x, V_m, V_extra, toLpLin_apply, mulVec, dotProduct]
    have hSx0 : (S.toEuclideanLin x) 0 = ((2⁻¹ : ℝ) : ℂ) * x 0 := by
      simp [S, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_three]
    have hSx1 : (S.toEuclideanLin x) 1 = x 1 := by
      simp [S, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_three]
    change (1 - 3 / 4) * ‖x‖ ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 ∧
      ‖S.toEuclideanLin x‖ ^ 2 ≤ (1 + 3 / 4) * ‖x‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_three, hx2, hSx0, hSx1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  have hdiff_ne : (Matrix.fromCols V_m V_extra).toEuclideanLin y_md ≠ V_m.toEuclideanLin y_m := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) h
    simp [V_m, V_extra, y_m, y_md, toEuclideanLin, toLpLin_apply, mulVec, dotProduct] at h1
  obtain ⟨herr_lo, herr_hi⟩ := sketched_error_est_zeroPad_two_sided hEmb y_m y_md
  exact ⟨A, V, S, L, Sig, J, U, f, b, hspec, hspec', V₁, H₁, v_next, V_m, V_extra, y_m, y_md,
    hV_nonorth, hSVD, hL, hJ, hSig, hstab, hArn, hv_ne, hEmb, hdiff_ne, herr_lo, herr_hi⟩

end NonVacuityWitness

end Papers.arxiv_2308_02290
