/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2312_05470.WeightedSpace

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Weighted Spectral Decomposition, Loewner Order, and Matrix Square Root

For finite-dimensional spaces `ι → ℝ` with strictly positive diagonal weight `π : ι → ℝ`, this
module builds the spectral theory of `π`-self-adjoint matrices, `π`-orthonormal eigenbases,
Parseval identities, definiteness predicates (`IsPiPosSemidef`, `IsPiPosDef`, `IsPiNegSemidef`,
`IsPiNegDef`), the `π`-Loewner partial order `piLoewnerLe` with Loewner inversion antitonicity and
Weyl eigenvalue monotonicity, and the unique `π`-PSD matrix square root `piSqrt`.

## Main declarations

* **Orthonormal bases and spectral decomposition**: `Papers.arxiv_2312_05470.IsPiOrthonormal`,
  `Papers.arxiv_2312_05470.sum_piInner_smul_eq_of_isPiOrthonormal`,
  `Papers.arxiv_2312_05470.piInner_eq_sum_of_isPiOrthonormal`,
  `Papers.arxiv_2312_05470.piNorm_sq_eq_sum_of_isPiOrthonormal`,
  `Papers.arxiv_2312_05470.im_eq_zero_of_mem_spectrum_of_isPiSelfAdjoint`,
  `Papers.arxiv_2312_05470.piEigenvalues`, `Papers.arxiv_2312_05470.piEigenvalues₀`,
  `Papers.arxiv_2312_05470.piEigenvector`, `Papers.arxiv_2312_05470.piEigenvector₀`.
* **Definiteness, Loewner order, PSD square root**:
  `Papers.arxiv_2312_05470.IsPiPosSemidef`, `Papers.arxiv_2312_05470.IsPiPosDef`,
  `Papers.arxiv_2312_05470.IsPiNegSemidef`, `Papers.arxiv_2312_05470.IsPiNegDef`,
  `Papers.arxiv_2312_05470.piLoewnerLe`, `Papers.arxiv_2312_05470.piLoewnerLe_congr`,
  `Papers.arxiv_2312_05470.piLoewnerLe_inv_of_isPiPosDef`,
  `Papers.arxiv_2312_05470.piEigenvalues₀_le_of_piLoewnerLe`,
  `Papers.arxiv_2312_05470.piSqrt`, `Papers.arxiv_2312_05470.piSqrt_mul_piSqrt`,
  `Papers.arxiv_2312_05470.piSqrt_unique`, `Papers.arxiv_2312_05470.piSqrt_inv`.

## Source correspondence & formalization notes

Formalizes `supplement.tex` (§1.1 ,
§1.2 , §1.3 ):
* `supplement.tex:56` omits `IsPiPosDef π A` from Loewner inversion (`A ⪯ B → B⁻¹ ⪯ A⁻¹`);
  repaired in `Papers.arxiv_2312_05470.piLoewnerLe_inv_of_isPiPosDef`.
-/

public section
noncomputable section
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace
namespace Papers.arxiv_2312_05470

private lemma diag_mul_diag_eq_one {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    {u v : ι → K} (h : ∀ i, u i * v i = 1) : Matrix.diagonal u * Matrix.diagonal v = 1 := by
  rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ u i * v i) = fun _ ↦ 1 from funext h,
    Matrix.diagonal_one]
private lemma isUnit_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℝ}
    (hu : ∀ i, u i ≠ 0) : IsUnit (Matrix.diagonal u) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal]; exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu i).isUnit

/-! ### 1. Real Spectrum and Orthonormal Eigenbasis -/

section SpectralAndEigenbasis
variable {ι κ : Type*} [Fintype ι]
/-- Orthonormality of an indexed family `u : κ → ι → ℝ` in the `π`-weighted inner product. -/
def IsPiOrthonormal [DecidableEq κ] (π : ι → ℝ) (u : κ → ι → ℝ) : Prop :=
  ∀ k l : κ, piInner π (u k) (u l) = if k = l then 1 else 0
theorem isPiOrthonormal_def [DecidableEq κ] (π : ι → ℝ) (u : κ → ι → ℝ) :
    IsPiOrthonormal π u ↔ ∀ k l : κ, piInner π (u k) (u l) = if k = l then 1 else 0 := by rfl
theorem isPiOrthonormal_iff_orthonormal_piWhiten [DecidableEq κ] {π : ι → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (u : κ → ι → ℝ) :
    IsPiOrthonormal π u ↔ Orthonormal ℝ (fun k ↦ piWhiten π (u k)) := by
  rw [isPiOrthonormal_def, orthonormal_iff_ite]
  exact forall₂_congr fun _ _ ↦ by rw [inner_piWhiten hπ]
/-- Basis expansion in any complete `π`-orthonormal system: `a = ∑ k, ⟨u_k, a⟩_π • u_k`. -/
theorem sum_piInner_smul_eq_of_isPiOrthonormal [Fintype κ] [DecidableEq κ] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) {u : κ → ι → ℝ} (hu : IsPiOrthonormal π u)
    (hcard : Fintype.card κ = Fintype.card ι) (a : ι → ℝ) :
    (∑ k : κ, piInner π (u k) a • u k) = a := by
  by_cases hE : IsEmpty κ
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hcard.symm.trans Fintype.card_eq_zero)
    exact Subsingleton.elim _ _
  have : Nonempty κ := not_isEmpty_iff.mp hE
  have hv := (isPiOrthonormal_iff_orthonormal_piWhiten (fun i ↦ (hπ i).le) u).mp hu
  let b := basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent
    (by rw [finrank_euclideanSpace, hcard])
  have hrepr (k : κ) : b.repr (piWhiten π a) k = piInner π (u k) a := by
    have hs : piWhiten π a = ∑ j : κ, b.repr (piWhiten π a) j • piWhiten π (u j) := by
      simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank] using
        (b.sum_repr (piWhiten π a)).symm
    have hi := congrArg (inner ℝ (piWhiten π (u k))) hs
    rwa [hv.inner_right_fintype _ k, inner_piWhiten fun i ↦ (hπ i).le, eq_comm] at hi
  apply (piWhiten_bijective hπ).1; rw [map_sum]; simp_rw [map_smul, ← hrepr]
  simpa only [b, coe_basisOfLinearIndependentOfCardEqFinrank] using b.sum_repr (piWhiten π a)
/-- Parseval inner-product identity in any complete `π`-orthonormal system. -/
theorem piInner_eq_sum_of_isPiOrthonormal [Fintype κ] [DecidableEq κ] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) {u : κ → ι → ℝ} (hu : IsPiOrthonormal π u)
    (hcard : Fintype.card κ = Fintype.card ι) (a b : ι → ℝ) :
    piInner π a b = ∑ k : κ, piInner π (u k) a * piInner π (u k) b := by
  conv_lhs => rw [← sum_piInner_smul_eq_of_isPiOrthonormal hπ hu hcard a, piInner_sum_left]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [piInner_smul_left, piInner_comm π (u k) b]
/-- Parseval norm-squared identity in any complete `π`-orthonormal system. -/
theorem piNorm_sq_eq_sum_of_isPiOrthonormal [Fintype κ] [DecidableEq κ] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) {u : κ → ι → ℝ} (hu : IsPiOrthonormal π u)
    (hcard : Fintype.card κ = Fintype.card ι) (a : ι → ℝ) :
    piNorm π a ^ 2 = ∑ k : κ, piInner π (u k) a ^ 2 := by
  rw [piNorm_sq (fun i ↦ (hπ i).le), piInner_eq_sum_of_isPiOrthonormal hπ hu hcard a a]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
variable [DecidableEq ι]
/-- Every complex eigenvalue of a `π`-self-adjoint matrix is real (`μ.im = 0`). -/
theorem im_eq_zero_of_mem_spectrum_of_isPiSelfAdjoint {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) : μ.im = 0 := by
  rw [← piWhitenMat_spectrum_complex hπ] at hμ
  have hH := (isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA
  have hHc : ((piWhitenMat π π A).map Complex.ofReal).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal]; exact congrArg Complex.ofReal (hH.apply i j)
  rw [hHc.spectrum_eq_image_range] at hμ; obtain ⟨i, -, rfl⟩ := hμ; simp
/-- Eigenvalues of a `π`-self-adjoint matrix `A`, indexed by `ι`. -/
def piEigenvalues (π : ι → ℝ) (A : Matrix ι ι ℝ) (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) : ι → ℝ :=
  ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvalues
theorem piEigenvalues_def (π : ι → ℝ) (A : Matrix ι ι ℝ) (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) :
    piEigenvalues π A hπ hA =
      ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvalues := by rfl
/-- Decreasingly ordered eigenvalues of a `π`-self-adjoint matrix `A`. -/
def piEigenvalues₀ (π : ι → ℝ) (A : Matrix ι ι ℝ) (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) : Fin (Fintype.card ι) → ℝ :=
  ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvalues₀
theorem piEigenvalues₀_def (π : ι → ℝ) (A : Matrix ι ι ℝ) (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) :
    piEigenvalues₀ π A hπ hA =
      ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvalues₀ := by rfl
theorem piEigenvalues₀_eq_eigenvalues₀_piWhitenMat {π : ι → ℝ} {A : Matrix ι ι ℝ}
    (hπ : ∀ i, 0 < π i) (hA : IsPiSelfAdjoint π A) (hW : (piWhitenMat π π A).IsHermitian) :
    piEigenvalues₀ π A hπ hA = hW.eigenvalues₀ := by rfl
/-- Canonical `π`-orthonormal eigenvectors of a `π`-self-adjoint matrix `A`, indexed by `ι`. -/
def piEigenvector (π : ι → ℝ) (A : Matrix ι ι ℝ) (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) (k : ι) : ι → ℝ :=
  piUnwhiten π (((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvectorBasis k)
theorem piEigenvector_def (π : ι → ℝ) (A : Matrix ι ι ℝ) (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) (k : ι) :
    piEigenvector π A hπ hA k = piUnwhiten π
      (((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvectorBasis k) := by rfl
theorem piWhiten_piEigenvector {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) (k : ι) :
    piWhiten π (piEigenvector π A hπ hA k) =
      ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvectorBasis k := by
  rw [piEigenvector_def, piWhiten_piUnwhiten hπ]
/-- Canonical `π`-orthonormal eigenvectors of `A` matching `piEigenvalues₀`. -/
def piEigenvector₀ (π : ι → ℝ) (A : Matrix ι ι ℝ) (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) (k : Fin (Fintype.card ι)) : ι → ℝ :=
  piEigenvector π A hπ hA (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k)
theorem piEigenvector₀_def (π : ι → ℝ) (A : Matrix ι ι ℝ) (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) (k : Fin (Fintype.card ι)) :
    piEigenvector₀ π A hπ hA k =
      piEigenvector π A hπ hA (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) := by
  rfl
theorem piEigenvalues₀_antitone {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) : Antitone (piEigenvalues₀ π A hπ hA) :=
  ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvalues₀_antitone
theorem piEigenvalues_eq_piEigenvalues₀ {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) (k : Fin (Fintype.card ι)) :
    piEigenvalues π A hπ hA (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) =
      piEigenvalues₀ π A hπ hA k := by
  rw [piEigenvalues_def, piEigenvalues₀_def]; simp [Matrix.IsHermitian.eigenvalues]
theorem piEigenvalues_mem_spectrum_real {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) (i : ι) : piEigenvalues π A hπ hA i ∈ spectrum ℝ A := by
  rw [← piWhitenMat_spectrum_real hπ, piEigenvalues_def]
  exact ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvalues_mem_spectrum_real i
theorem spectrum_real_eq_range_piEigenvalues {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) : spectrum ℝ A = Set.range (piEigenvalues π A hπ hA) := by
  rw [← piWhitenMat_spectrum_real hπ, piEigenvalues_def]
  exact
    ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).spectrum_real_eq_range_eigenvalues
theorem mulVec_piEigenvector {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) (k : ι) :
    A *ᵥ piEigenvector π A hπ hA k = piEigenvalues π A hπ hA k • piEigenvector π A hπ hA k := by
  let hH := (isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA
  apply (piWhiten_bijective hπ).1; rw [piWhiten_mulVec π hπ A, map_smul]
  change WithLp.toLp 2 (piWhitenMat π π A *ᵥ (piWhiten π (piEigenvector π A hπ hA k)).ofLp) =
    hH.eigenvalues k • piWhiten π (piEigenvector π A hπ hA k)
  simp only [piEigenvector_def, piWhiten_piUnwhiten hπ]
  exact WithLp.ofLp_injective 2 (by simpa using hH.mulVec_eigenvectorBasis k)
theorem mulVec_piEigenvector₀ {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) (k : Fin (Fintype.card ι)) :
    A *ᵥ piEigenvector₀ π A hπ hA k = piEigenvalues₀ π A hπ hA k • piEigenvector₀ π A hπ hA k := by
  rw [piEigenvector₀_def, ← piEigenvalues_eq_piEigenvalues₀ hπ hA k]
  exact mulVec_piEigenvector hπ hA _
theorem isPiOrthonormal_piEigenvector {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) : IsPiOrthonormal π (piEigenvector π A hπ hA) := by
  rw [isPiOrthonormal_iff_orthonormal_piWhiten (fun i ↦ (hπ i).le)]
  simpa only [piEigenvector_def, piWhiten_piUnwhiten hπ] using
    ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvectorBasis.orthonormal
theorem isPiOrthonormal_piEigenvector₀ {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) : IsPiOrthonormal π (piEigenvector₀ π A hπ hA) := by
  rw [isPiOrthonormal_iff_orthonormal_piWhiten (fun i ↦ (hπ i).le)]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hc : (fun k ↦ piWhiten π (piEigenvector₀ π A hπ hA k)) =
      (((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).eigenvectorBasis) ∘ e :=
    funext fun k ↦ by simp [piEigenvector₀_def, piEigenvector_def, piWhiten_piUnwhiten hπ, e]
  rw [hc]; exact ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp
    hA).eigenvectorBasis.orthonormal.comp e e.injective
theorem trace_eq_sum_piEigenvalues {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) : A.trace = ∑ i : ι, piEigenvalues π A hπ hA i := by
  rw [← piWhitenMat_trace hπ, piEigenvalues_def]
  exact ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA).trace_eq_sum_eigenvalues
theorem piInner_mulVec_eq_sum_piEigenvalues {π : ι → ℝ} {A : Matrix ι ι ℝ} (hπ : ∀ i, 0 < π i)
    (hA : IsPiSelfAdjoint π A) (a : ι → ℝ) :
    piInner π a (A *ᵥ a) =
      ∑ k : ι, piEigenvalues π A hπ hA k * piInner π (piEigenvector π A hπ hA k) a ^ 2 := by
  have hAa : A *ᵥ a = ∑ k : ι, (piInner π (piEigenvector π A hπ hA k) a *
      piEigenvalues π A hπ hA k) • piEigenvector π A hπ hA k := by
    conv_lhs => rw [← sum_piInner_smul_eq_of_isPiOrthonormal hπ
      (isPiOrthonormal_piEigenvector hπ hA) rfl a, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.mulVec_smul, mulVec_piEigenvector hπ hA k, smul_smul]
  conv_lhs => rw [hAa, piInner_sum_right]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [piInner_smul_right, piInner_comm π a, sq]; ring
end SpectralAndEigenbasis

/-! ### 2. Definiteness, Loewner Order, and PSD Square Root -/

section DefinitenessLoewnerAndSqrt
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A matrix `A` is `π`-positive semidefinite if `A` is `π`-self-adjoint and `0 ≤ ⟨a, A a⟩_π`. -/
def IsPiPosSemidef (π : ι → ℝ) (A : Matrix ι ι ℝ) : Prop :=
  IsPiSelfAdjoint π A ∧ ∀ a : ι → ℝ, 0 ≤ piInner π a (A *ᵥ a)
theorem isPiPosSemidef_def (π : ι → ℝ) (A : Matrix ι ι ℝ) :
    IsPiPosSemidef π A ↔ IsPiSelfAdjoint π A ∧ ∀ a : ι → ℝ, 0 ≤ piInner π a (A *ᵥ a) := by rfl
theorem IsPiPosSemidef.isPiSelfAdjoint {π : ι → ℝ} {A : Matrix ι ι ℝ}
    (hA : IsPiPosSemidef π A) : IsPiSelfAdjoint π A := by exact hA.1
theorem IsPiPosSemidef.piInner_nonneg {π : ι → ℝ} {A : Matrix ι ι ℝ}
    (hA : IsPiPosSemidef π A) (a : ι → ℝ) : 0 ≤ piInner π a (A *ᵥ a) := by exact hA.2 a
/-- A matrix `A` is `π`-positive definite if `A` is `π`-self-adjoint and `0 < ⟨a, A a⟩_π`. -/
def IsPiPosDef (π : ι → ℝ) (A : Matrix ι ι ℝ) : Prop :=
  IsPiSelfAdjoint π A ∧ ∀ a : ι → ℝ, a ≠ 0 → 0 < piInner π a (A *ᵥ a)
theorem isPiPosDef_def (π : ι → ℝ) (A : Matrix ι ι ℝ) :
    IsPiPosDef π A ↔ IsPiSelfAdjoint π A ∧ ∀ a : ι → ℝ, a ≠ 0 → 0 < piInner π a (A *ᵥ a) := by
  rfl
theorem IsPiPosDef.isPiSelfAdjoint {π : ι → ℝ} {A : Matrix ι ι ℝ}
    (hA : IsPiPosDef π A) : IsPiSelfAdjoint π A := by exact hA.1
theorem IsPiPosDef.piInner_pos {π : ι → ℝ} {A : Matrix ι ι ℝ}
    (hA : IsPiPosDef π A) {a : ι → ℝ} (ha : a ≠ 0) : 0 < piInner π a (A *ᵥ a) := by exact hA.2 a ha
/-- A matrix `A` is `π`-negative semidefinite if `-A` is `π`-positive semidefinite. -/
def IsPiNegSemidef (π : ι → ℝ) (A : Matrix ι ι ℝ) : Prop := IsPiPosSemidef π (-A)
theorem isPiNegSemidef_def (π : ι → ℝ) (A : Matrix ι ι ℝ) :
    IsPiNegSemidef π A ↔ IsPiPosSemidef π (-A) := by rfl
/-- A matrix `A` is `π`-negative definite if `-A` is `π`-positive definite. -/
def IsPiNegDef (π : ι → ℝ) (A : Matrix ι ι ℝ) : Prop := IsPiPosDef π (-A)
theorem isPiNegDef_def (π : ι → ℝ) (A : Matrix ι ι ℝ) :
    IsPiNegDef π A ↔ IsPiPosDef π (-A) := by rfl
/-- The `π`-Loewner partial order `A ⪯_π B`, meaning `B - A` is `π`-positive semidefinite. -/
def piLoewnerLe (π : ι → ℝ) (A B : Matrix ι ι ℝ) : Prop := IsPiPosSemidef π (B - A)
theorem piLoewnerLe_def (π : ι → ℝ) (A B : Matrix ι ι ℝ) :
    piLoewnerLe π A B ↔ IsPiPosSemidef π (B - A) := by rfl
theorem IsPiPosDef.isPiPosSemidef {π : ι → ℝ} {A : Matrix ι ι ℝ} (hA : IsPiPosDef π A) :
    IsPiPosSemidef π A := by
  exact ⟨hA.1, fun a ↦ if ha : a = 0 then by simp [ha] else (hA.2 a ha).le⟩
private lemma piInner_submatrix_fiberwise [DecidableEq ι] (π : ι → ℝ) (A : Matrix ι ι ℝ)
    (f : κ → ι) (x : κ → ℝ) :
    let y : ι → ℝ := fun i ↦ ∑ k : κ with f k = i, x k
    piInner (π ∘ f) x (A.submatrix f f *ᵥ x) = piInner π y (A *ᵥ y) := by
  intro y
  have hAy (k : κ) : (A.submatrix f f *ᵥ x) k = (A *ᵥ y) (f k) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, y]
    rw [← Finset.sum_fiberwise Finset.univ f]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]
  simp only [piInner_def, Function.comp_apply, y, hAy]
  rw [← Finset.sum_fiberwise Finset.univ f]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
theorem IsPiPosSemidef.zero (π : ι → ℝ) : IsPiPosSemidef π (0 : Matrix ι ι ℝ) :=
  ⟨IsPiSelfAdjoint.zero π, fun _ ↦ by simp⟩
theorem IsPiPosSemidef.one [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) :
    IsPiPosSemidef π (1 : Matrix ι ι ℝ) :=
  ⟨IsPiSelfAdjoint.one π, fun a ↦ by simpa using piInner_self_nonneg hπ a⟩
theorem IsPiPosDef.one [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) :
    IsPiPosDef π (1 : Matrix ι ι ℝ) :=
  ⟨IsPiSelfAdjoint.one π, fun _ ha ↦ by simpa using piInner_self_pos hπ ha⟩
theorem IsPiPosSemidef.add {π : ι → ℝ} {A B : Matrix ι ι ℝ} (hA : IsPiPosSemidef π A)
    (hB : IsPiPosSemidef π B) : IsPiPosSemidef π (A + B) := ⟨hA.1.add hB.1, fun a ↦ by
  rw [Matrix.add_mulVec, piInner_add_right]; exact add_nonneg (hA.2 a) (hB.2 a)⟩
theorem IsPiPosDef.add_isPiPosSemidef {π : ι → ℝ} {A B : Matrix ι ι ℝ} (hA : IsPiPosDef π A)
    (hB : IsPiPosSemidef π B) : IsPiPosDef π (A + B) := ⟨hA.1.add hB.1, fun a ha ↦ by
  rw [Matrix.add_mulVec, piInner_add_right]; exact add_pos_of_pos_of_nonneg (hA.2 a ha) (hB.2 a)⟩
theorem IsPiPosDef.add {π : ι → ℝ} {A B : Matrix ι ι ℝ} (hA : IsPiPosDef π A)
    (hB : IsPiPosDef π B) : IsPiPosDef π (A + B) := hA.add_isPiPosSemidef hB.isPiPosSemidef
theorem IsPiPosSemidef.smul {π : ι → ℝ} {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : IsPiPosSemidef π A) : IsPiPosSemidef π (c • A) := ⟨hA.1.smul c, fun a ↦ by
  rw [Matrix.smul_mulVec, piInner_smul_right]; exact mul_nonneg hc (hA.2 a)⟩
theorem IsPiPosDef.smul {π : ι → ℝ} {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hA : IsPiPosDef π A) : IsPiPosDef π (c • A) := ⟨hA.1.smul c, fun a ha ↦ by
  rw [Matrix.smul_mulVec, piInner_smul_right]; exact mul_pos hc (hA.2 a ha)⟩
theorem isPiPosSemidef_piAdjoint_mul_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) : IsPiPosSemidef σ (piAdjoint π σ A * A) := by
  refine ⟨isPiSelfAdjoint_piAdjoint_mul_self π (fun j ↦ (hσ j).ne') (fun i ↦ (hπ i).ne') A,
    fun a ↦ ?_⟩
  rw [← Matrix.mulVec_mulVec, piInner_mulVec_right σ (fun i ↦ (hπ i).ne') (piAdjoint π σ A),
    piAdjoint_piAdjoint (fun i ↦ (hπ i).ne') (fun j ↦ (hσ j).ne')]
  exact piInner_self_nonneg (fun i ↦ (hπ i).le) (A *ᵥ a)
theorem isPiPosSemidef_mul_piAdjoint_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) : IsPiPosSemidef π (A * piAdjoint π σ A) := by
  have h := isPiPosSemidef_piAdjoint_mul_self hσ hπ (piAdjoint π σ A)
  rwa [piAdjoint_piAdjoint (fun i ↦ (hπ i).ne') (fun j ↦ (hσ j).ne')] at h
theorem IsPiPosSemidef.piAdjoint_mul_mul {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) {A : Matrix ι ι ℝ} (hA : IsPiPosSemidef π A) (P : Matrix ι κ ℝ) :
    IsPiPosSemidef σ (piAdjoint π σ P * A * P) := by
  refine ⟨hA.1.piAdjoint_mul_mul (fun i ↦ (hπ i).ne') (fun j ↦ (hσ j).ne') P, fun a ↦ ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    piInner_mulVec_right σ (fun i ↦ (hπ i).ne') (piAdjoint π σ P),
    piAdjoint_piAdjoint (fun i ↦ (hπ i).ne') (fun j ↦ (hσ j).ne')]; exact hA.2 (P *ᵥ a)
theorem IsPiPosDef.piAdjoint_mul_mul {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) {A : Matrix ι ι ℝ} (hA : IsPiPosDef π A) {P : Matrix ι κ ℝ}
    (hP : Function.Injective P.mulVec) : IsPiPosDef σ (piAdjoint π σ P * A * P) := by
  refine ⟨hA.1.piAdjoint_mul_mul (fun i ↦ (hπ i).ne') (fun j ↦ (hσ j).ne') P, fun a ha ↦ ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    piInner_mulVec_right σ (fun i ↦ (hπ i).ne') (piAdjoint π σ P),
    piAdjoint_piAdjoint (fun i ↦ (hπ i).ne') (fun j ↦ (hσ j).ne')]
  exact hA.2 (P *ᵥ a) (fun h0 ↦ ha (hP (h0.trans (Matrix.mulVec_zero P).symm)))
/-- Principal submatrix inheritance for `π`-positive semidefiniteness (`A_{II}` is PSD). -/
theorem IsPiPosSemidef.submatrix {π : ι → ℝ} {A : Matrix ι ι ℝ} (hA : IsPiPosSemidef π A)
    (f : κ → ι) : IsPiPosSemidef (π ∘ f) (A.submatrix f f) := by classical
  exact ⟨hA.1.submatrix f, fun x ↦ by rw [piInner_submatrix_fiberwise]; exact hA.2 _⟩
/-- Principal submatrix inheritance for `π`-positive definiteness along injective embeddings. -/
theorem IsPiPosDef.submatrix {π : ι → ℝ} {A : Matrix ι ι ℝ} (hA : IsPiPosDef π A) {f : κ → ι}
    (hf : Function.Injective f) : IsPiPosDef (π ∘ f) (A.submatrix f f) := by classical
  refine ⟨hA.1.submatrix f, fun x hx ↦ ?_⟩; rw [piInner_submatrix_fiberwise]
  refine hA.2 _ fun h0 ↦ ?_; obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx
  have hsum : (∑ k : κ with f k = f k₀, x k) = x k₀ :=
    Finset.sum_eq_single k₀ (fun l hl hlk ↦ False.elim (hlk (hf (Finset.mem_filter.mp hl).2)))
      fun hk ↦ False.elim (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, rfl⟩))
  exact hk₀ (by simpa [hsum] using congrFun h0 (f k₀))
theorem piLoewnerLe_refl (π : ι → ℝ) (A : Matrix ι ι ℝ) : piLoewnerLe π A A := by
  rw [piLoewnerLe_def, sub_self]; exact IsPiPosSemidef.zero π
theorem piLoewnerLe_trans {π : ι → ℝ} {A B C : Matrix ι ι ℝ} (hAB : piLoewnerLe π A B)
    (hBC : piLoewnerLe π B C) : piLoewnerLe π A C := by
  rw [piLoewnerLe_def, show C - A = (C - B) + (B - A) by abel]; exact hBC.add hAB
theorem piLoewnerLe_add {π : ι → ℝ} {A₁ B₁ A₂ B₂ : Matrix ι ι ℝ} (h₁ : piLoewnerLe π A₁ B₁)
    (h₂ : piLoewnerLe π A₂ B₂) : piLoewnerLe π (A₁ + A₂) (B₁ + B₂) := by
  rw [piLoewnerLe_def, show B₁ + B₂ - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) by abel]; exact h₁.add h₂
theorem piLoewnerLe_neg_iff {π : ι → ℝ} {A B : Matrix ι ι ℝ} :
    piLoewnerLe π (-B) (-A) ↔ piLoewnerLe π A B := by
  simp [piLoewnerLe_def, sub_eq_add_neg, add_comm]
theorem piLoewnerLe_congr {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j)
    {A B : Matrix ι ι ℝ} (hAB : piLoewnerLe π A B) (P : Matrix ι κ ℝ) :
    piLoewnerLe σ (piAdjoint π σ P * A * P) (piAdjoint π σ P * B * P) := by
  rw [piLoewnerLe_def] at hAB ⊢
  rw [show piAdjoint π σ P * B * P - piAdjoint π σ P * A * P =
    piAdjoint π σ P * (B - A) * P by rw [Matrix.mul_sub, Matrix.sub_mul]]
  exact hAB.piAdjoint_mul_mul hπ hσ P
theorem piLoewnerLe_submatrix {π : ι → ℝ} {A B : Matrix ι ι ℝ} (hAB : piLoewnerLe π A B)
    (f : κ → ι) : piLoewnerLe (π ∘ f) (A.submatrix f f) (B.submatrix f f) := hAB.submatrix f

section BridgePosSemidef
private lemma piInner_mulVec_eq_dotProduct_whiten {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) (a : ι → ℝ) :
    piInner π a (A *ᵥ a) =
      star (piWhiten π a).ofLp ⬝ᵥ piWhitenMat π π A *ᵥ (piWhiten π a).ofLp := by classical
  rw [← inner_piWhiten (fun i ↦ (hπ i).le), ← toEuclideanLin_piWhitenMat π hπ,
    ← Matrix.toEuclideanCLM_apply (A := piWhitenMat π π A), Matrix.inner_toEuclideanCLM]
  simp [star_trivial]
/-- `IsPiPosSemidef π A` is equivalent to Euclidean `PosSemidef (piWhitenMat π π A)`. -/
theorem isPiPosSemidef_iff_posSemidef_piWhitenMat {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) : IsPiPosSemidef π A ↔ (piWhitenMat π π A).PosSemidef := by classical
  rw [isPiPosSemidef_def, Matrix.posSemidef_iff_dotProduct_mulVec,
    isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h a ↦ ?_⟩
  · simpa [piInner_mulVec_eq_dotProduct_whiten hπ, piWhiten_piUnwhiten hπ] using
      h (piUnwhiten π (WithLp.toLp 2 x))
  · rw [piInner_mulVec_eq_dotProduct_whiten hπ]; exact h (piWhiten π a).ofLp
/-- `IsPiPosDef π A` is equivalent to Euclidean `PosDef (piWhitenMat π π A)`. -/
theorem isPiPosDef_iff_posDef_piWhitenMat {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) : IsPiPosDef π A ↔ (piWhitenMat π π A).PosDef := by classical
  rw [isPiPosDef_def, Matrix.posDef_iff_dotProduct_mulVec,
    isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h a ha ↦ ?_⟩
  · have hne : piUnwhiten π (WithLp.toLp 2 x) ≠ 0 := fun h0 ↦ hx <| by
      simpa [piWhiten_piUnwhiten hπ] using congrArg WithLp.ofLp (congrArg (piWhiten π) h0)
    simpa [piInner_mulVec_eq_dotProduct_whiten hπ, piWhiten_piUnwhiten hπ] using
      h (piUnwhiten π (WithLp.toLp 2 x)) hne
  · have hne : (piWhiten π a).ofLp ≠ 0 := fun h0 ↦ ha <| by
      simpa [piUnwhiten_piWhiten hπ] using congrArg (piUnwhiten π) (WithLp.ofLp_injective 2 h0)
    rw [piInner_mulVec_eq_dotProduct_whiten hπ]; exact h hne
private lemma diag_sqrt_conj_piWhitenMat [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) :
    star (Matrix.diagonal fun i ↦ Real.sqrt (π i)) * piWhitenMat π π A *
        Matrix.diagonal (fun i ↦ Real.sqrt (π i)) = A * Matrix.diagonal π := by
  let P : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (π i)
  have hPstar : star P = P := by
    ext i j; simp only [P, Matrix.star_apply, star_trivial, Matrix.diagonal_apply]
    split_ifs with h <;> simp_all
  have hPP : P * P = Matrix.diagonal π := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hπ i).le
  rw [hPstar, piWhitenMat_eq_diagonal, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    diag_mul_diag_eq_one fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hπ i)).ne',
    Matrix.one_mul, Matrix.mul_assoc, hPP]
/-- `IsPiPosSemidef π A` holds iff `A * Π` is Euclidean positive semidefinite. -/
theorem isPiPosSemidef_iff_posSemidef_mul_diagonal [DecidableEq ι] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (A : Matrix ι ι ℝ) :
    IsPiPosSemidef π A ↔ (A * Matrix.diagonal π).PosSemidef := by
  rw [isPiPosSemidef_iff_posSemidef_piWhitenMat hπ, ← diag_sqrt_conj_piWhitenMat hπ A]
  exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff
    (isUnit_diagonal_of_ne_zero fun i ↦ (Real.sqrt_pos.mpr (hπ i)).ne')).symm
/-- `IsPiPosDef π A` holds iff `A * Π` is Euclidean positive definite. -/
theorem isPiPosDef_iff_posDef_mul_diagonal [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) : IsPiPosDef π A ↔ (A * Matrix.diagonal π).PosDef := by
  rw [isPiPosDef_iff_posDef_piWhitenMat hπ, ← diag_sqrt_conj_piWhitenMat hπ A]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff
    (isUnit_diagonal_of_ne_zero fun i ↦ (Real.sqrt_pos.mpr (hπ i)).ne')).symm
theorem piLoewnerLe_iff_piWhitenMat_le {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (A B : Matrix ι ι ℝ) :
    piLoewnerLe π A B ↔ piWhitenMat π π A ≤ piWhitenMat π π B := by
  rw [piLoewnerLe_def, isPiPosSemidef_iff_posSemidef_piWhitenMat hπ, piWhitenMat_sub, Matrix.le_iff]
/-- **Loewner inversion antitonicity**: if `0 ≺_π A ⪯_π B`, then `B⁻¹ ⪯_π A⁻¹`. -/
theorem piLoewnerLe_inv_of_isPiPosDef [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {A B : Matrix ι ι ℝ} (hA : IsPiPosDef π A) (hAB : piLoewnerLe π A B) :
    piLoewnerLe π B⁻¹ A⁻¹ := by
  rw [piLoewnerLe_iff_piWhitenMat_le hπ, piWhitenMat_inv hπ, piWhitenMat_inv hπ]
  exact ((isPiPosDef_iff_posDef_piWhitenMat hπ A).mp hA).inv_le_inv
    ((piLoewnerLe_iff_piWhitenMat_le hπ A B).mp hAB)

variable [DecidableEq ι]
theorem isPiPosSemidef_iff_spectrum_nonneg {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (A : Matrix ι ι ℝ) :
    IsPiPosSemidef π A ↔ IsPiSelfAdjoint π A ∧ ∀ μ ∈ spectrum ℝ A, 0 ≤ μ := by
  refine ⟨fun h ↦ ⟨h.1, fun μ hμ ↦ ?_⟩, fun ⟨hsa, hs⟩ ↦ ?_⟩
  · rw [spectrum_real_eq_range_piEigenvalues hπ h.1] at hμ; obtain ⟨i, rfl⟩ := hμ
    exact ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp
      h.1).posSemidef_iff_eigenvalues_nonneg.mp
      ((isPiPosSemidef_iff_posSemidef_piWhitenMat hπ A).mp h) i
  · rw [isPiPosSemidef_iff_posSemidef_piWhitenMat hπ,
      ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hsa).posSemidef_iff_eigenvalues_nonneg]
    exact fun i ↦ hs _ (piEigenvalues_mem_spectrum_real hπ hsa i)
theorem isPiPosDef_iff_spectrum_pos {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (A : Matrix ι ι ℝ) :
    IsPiPosDef π A ↔ IsPiSelfAdjoint π A ∧ ∀ μ ∈ spectrum ℝ A, 0 < μ := by
  refine ⟨fun h ↦ ⟨h.1, fun μ hμ ↦ ?_⟩, fun ⟨hsa, hs⟩ ↦ ?_⟩
  · rw [spectrum_real_eq_range_piEigenvalues hπ h.1] at hμ; obtain ⟨i, rfl⟩ := hμ
    exact ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp
      h.1).posDef_iff_eigenvalues_pos.mp ((isPiPosDef_iff_posDef_piWhitenMat hπ A).mp h) i
  · rw [isPiPosDef_iff_posDef_piWhitenMat hπ,
      ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hsa).posDef_iff_eigenvalues_pos]
    exact fun i ↦ hs _ (piEigenvalues_mem_spectrum_real hπ hsa i)
theorem isPiNegSemidef_iff_spectrum_nonpos {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (A : Matrix ι ι ℝ) :
    IsPiNegSemidef π A ↔ IsPiSelfAdjoint π A ∧ ∀ μ ∈ spectrum ℝ A, μ ≤ 0 := by
  rw [isPiNegSemidef_def, isPiPosSemidef_iff_spectrum_nonneg hπ]
  refine ⟨fun ⟨hsa, hs⟩ ↦ ⟨by simpa using hsa.neg, fun μ hμ ↦ ?_⟩,
    fun ⟨hsa, hs⟩ ↦ ⟨hsa.neg, fun μ hμ ↦ ?_⟩⟩
  · linarith [hs (-μ) (by rwa [← spectrum.neg_eq, Set.mem_neg, neg_neg])]
  · linarith [hs (-μ) (by rwa [← spectrum.neg_eq, Set.mem_neg] at hμ)]
theorem isPiNegDef_iff_spectrum_neg {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (A : Matrix ι ι ℝ) :
    IsPiNegDef π A ↔ IsPiSelfAdjoint π A ∧ ∀ μ ∈ spectrum ℝ A, μ < 0 := by
  rw [isPiNegDef_def, isPiPosDef_iff_spectrum_pos hπ]
  refine ⟨fun ⟨hsa, hs⟩ ↦ ⟨by simpa using hsa.neg, fun μ hμ ↦ ?_⟩,
    fun ⟨hsa, hs⟩ ↦ ⟨hsa.neg, fun μ hμ ↦ ?_⟩⟩
  · linarith [hs (-μ) (by rwa [← spectrum.neg_eq, Set.mem_neg, neg_neg])]
  · linarith [hs (-μ) (by rwa [← spectrum.neg_eq, Set.mem_neg] at hμ)]
theorem isPiPosDef_iff_isPiPosSemidef_and_isUnit {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) : IsPiPosDef π A ↔ IsPiPosSemidef π A ∧ IsUnit A := by
  rw [isPiPosDef_iff_posDef_piWhitenMat hπ, isPiPosSemidef_iff_posSemidef_piWhitenMat hπ]
  have hdet : IsUnit (piWhitenMat π π A) ↔ IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, piWhitenMat_det hπ]
  exact ⟨fun h ↦ ⟨h.posSemidef, hdet.mp h.isUnit⟩,
    fun ⟨hps, hu⟩ ↦ hps.posDef_iff_isUnit.mpr (hdet.mpr hu)⟩
theorem IsPiPosDef.isUnit {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ}
    (hA : IsPiPosDef π A) : IsUnit A := ((isPiPosDef_iff_isPiPosSemidef_and_isUnit hπ A).mp hA).2
theorem IsPiPosDef.det_pos {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ}
    (hA : IsPiPosDef π A) : 0 < A.det := by
  rw [← piWhitenMat_det hπ]; exact ((isPiPosDef_iff_posDef_piWhitenMat hπ A).mp hA).det_pos
theorem IsPiPosSemidef.det_nonneg {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ}
    (hA : IsPiPosSemidef π A) : 0 ≤ A.det := by
  rw [← piWhitenMat_det hπ]
  exact ((isPiPosSemidef_iff_posSemidef_piWhitenMat hπ A).mp hA).det_nonneg
omit [DecidableEq ι] in
theorem IsPiPosSemidef.trace_nonneg {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ}
    (hA : IsPiPosSemidef π A) : 0 ≤ A.trace := by classical
  rw [← piWhitenMat_trace hπ]
  exact ((isPiPosSemidef_iff_posSemidef_piWhitenMat hπ A).mp hA).trace_nonneg
omit [DecidableEq ι] in
theorem IsPiPosDef.trace_pos [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ}
    (hA : IsPiPosDef π A) : 0 < A.trace := by classical
  rw [← piWhitenMat_trace hπ]; exact ((isPiPosDef_iff_posDef_piWhitenMat hπ A).mp hA).trace_pos
private lemma eigenvalues₀_congr {A B : Matrix ι ι ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl
/-- **Weyl eigenvalue monotonicity under Loewner order**: if `A ⪯_π B`, `λ_k(A) ≤ λ_k(B)`. -/
theorem piEigenvalues₀_le_of_piLoewnerLe {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A B : Matrix ι ι ℝ}
    (hA : IsPiSelfAdjoint π A) (hB : IsPiSelfAdjoint π B) (hAB : piLoewnerLe π A B)
    (k : Fin (Fintype.card ι)) : piEigenvalues₀ π A hπ hA k ≤ piEigenvalues₀ π B hπ hB k := by
  let A' := piWhitenMat π π A; let B' := piWhitenMat π π B
  have hA' := (isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA
  have hB' := (isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ B).mp hB
  have hAB' : (B' - A').PosSemidef := by simpa [A', B', piWhitenMat_sub] using
    (isPiPosSemidef_iff_posSemidef_piWhitenMat hπ (B - A)).mp hAB
  let z : Fin (Fintype.card ι) := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩
  have hnonpos : (hA'.sub hB').eigenvalues₀ z ≤ 0 := by
    let idx := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) z
    rw [show (hA'.sub hB').eigenvalues₀ z = (hA'.sub hB').eigenvalues idx by
      simp [Matrix.IsHermitian.eigenvalues, idx]]
    have hneg : -((hA'.sub hB').eigenvalues idx) ∈ spectrum ℝ (B' - A') := by
      rw [show B' - A' = -(A' - B') by abel, ← spectrum.neg_eq, Set.mem_neg, neg_neg]
      exact (hA'.sub hB').eigenvalues_mem_spectrum_real idx
    rw [hAB'.isHermitian.spectrum_real_eq_range_eigenvalues] at hneg
    obtain ⟨j, hj⟩ := hneg; linarith [hAB'.eigenvalues_nonneg j]
  have hadd := hB'.eigenvalues₀_add_le (hA'.sub hB') (i := k) (j := z) (k := k) (by simp [z])
  rw [eigenvalues₀_congr (show B' + (A' - B') = A' by abel) (hB'.add (hA'.sub hB')) hA'] at hadd
  rw [piEigenvalues₀_def, piEigenvalues₀_def]; linarith
theorem smul_one_piLoewnerLe_iff {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ} (c : ℝ) :
    piLoewnerLe π (c • (1 : Matrix ι ι ℝ)) A ↔
      IsPiSelfAdjoint π A ∧ ∀ μ ∈ spectrum ℝ A, c ≤ μ := by
  have hspec (r : ℝ) : r - c ∈ spectrum ℝ (A - c • (1 : Matrix ι ι ℝ)) ↔ r ∈ spectrum ℝ A := by
    rw [← piWhitenMat_spectrum_real hπ, ← piWhitenMat_spectrum_real hπ A, piWhitenMat_sub,
      piWhitenMat_smul, piWhitenMat_one hπ, ← Algebra.algebraMap_eq_smul_one, spectrum.mem_iff,
      spectrum.mem_iff, map_sub, sub_sub_sub_cancel_right]
  rw [piLoewnerLe_def, isPiPosSemidef_iff_spectrum_nonneg hπ]
  refine ⟨fun ⟨hsa, hs⟩ ↦ ⟨by simpa using hsa.add ((IsPiSelfAdjoint.one π).smul c),
      fun μ hμ ↦ by linarith [hs (μ - c) ((hspec μ).mpr hμ)]⟩,
    fun ⟨hA, hs⟩ ↦ ⟨hA.sub ((IsPiSelfAdjoint.one π).smul c),
      fun ν hν ↦ by linarith [hs (ν + c) ((hspec (ν + c)).mp (by simpa using hν))]⟩⟩
theorem piLoewnerLe_smul_one_iff {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ} (c : ℝ) :
    piLoewnerLe π A (c • (1 : Matrix ι ι ℝ)) ↔
      IsPiSelfAdjoint π A ∧ ∀ μ ∈ spectrum ℝ A, μ ≤ c := by
  rw [← piLoewnerLe_neg_iff, ← neg_smul, smul_one_piLoewnerLe_iff hπ (-c)]
  refine ⟨fun ⟨hnegA, hs⟩ ↦ ⟨by simpa using hnegA.neg, fun μ hμ ↦
      by linarith [hs (-μ) (by rwa [← spectrum.neg_eq, Set.mem_neg, neg_neg])]⟩,
    fun ⟨hA, hs⟩ ↦ ⟨hA.neg, fun μ hμ ↦
      by linarith [hs (-μ) (by rwa [← spectrum.neg_eq, Set.mem_neg] at hμ)]⟩⟩
/-- The `π`-positive-semidefinite square root `Π¹/² (CFC.sqrt (Π⁻¹/² A Π¹/²)) Π⁻¹/²`. -/
def piSqrt (π : ι → ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (π i)) * CFC.sqrt (piWhitenMat π π A) *
    Matrix.diagonal (fun i ↦ (Real.sqrt (π i))⁻¹)
theorem piSqrt_def (π : ι → ℝ) (A : Matrix ι ι ℝ) :
    piSqrt π A = Matrix.diagonal (fun i ↦ Real.sqrt (π i)) * CFC.sqrt (piWhitenMat π π A) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (π i))⁻¹) := by rfl
theorem piWhitenMat_piSqrt {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (A : Matrix ι ι ℝ) :
    piWhitenMat π π (piSqrt π A) = CFC.sqrt (piWhitenMat π π A) := by
  have h1 := diag_mul_diag_eq_one fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ i)).ne'
  rw [piWhitenMat_eq_diagonal, piSqrt_def]
  simp only [Matrix.mul_assoc]; rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
theorem isPiPosSemidef_piSqrt {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (A : Matrix ι ι ℝ) :
    IsPiPosSemidef π (piSqrt π A) := by
  rw [isPiPosSemidef_iff_posSemidef_piWhitenMat hπ, piWhitenMat_piSqrt hπ]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
theorem piSqrt_mul_piSqrt {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ}
    (hA : IsPiPosSemidef π A) : piSqrt π A * piSqrt π A = A := by
  apply piWhitenMat_injective hπ hπ; rw [piWhitenMat_mul π hπ π, piWhitenMat_piSqrt hπ]
  exact CFC.sqrt_mul_sqrt_self _ ((isPiPosSemidef_iff_posSemidef_piWhitenMat hπ A).mp hA).nonneg
/-- Uniqueness of the `π`-positive-semidefinite square root. -/
theorem piSqrt_unique {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A R : Matrix ι ι ℝ}
    (hR : IsPiPosSemidef π R) (hsq : R * R = A) : R = piSqrt π A := by
  apply piWhitenMat_injective hπ hπ; rw [piWhitenMat_piSqrt hπ]
  refine (CFC.sqrt_unique (a := piWhitenMat π π A) (b := piWhitenMat π π R) ?_
    ((isPiPosSemidef_iff_posSemidef_piWhitenMat hπ R).mp hR).nonneg).symm
  rw [← piWhitenMat_mul π hπ π, hsq]
theorem isPiPosDef_piSqrt {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ}
    (hA : IsPiPosDef π A) : IsPiPosDef π (piSqrt π A) := by
  rw [isPiPosDef_iff_isPiPosSemidef_and_isUnit hπ]
  have hdet : (piSqrt π A).det ^ 2 = A.det := by
    rw [sq, ← Matrix.det_mul, piSqrt_mul_piSqrt hπ hA.isPiPosSemidef]
  have hne : (piSqrt π A).det ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hdet; exact (hA.det_pos hπ).ne hdet
  exact ⟨isPiPosSemidef_piSqrt hπ A, (Matrix.isUnit_iff_isUnit_det _).mpr hne.isUnit⟩
theorem piSqrt_inv {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ}
    (hA : IsPiPosSemidef π A) : (piSqrt π A)⁻¹ = piSqrt π A⁻¹ := by
  by_cases hAu : IsUnit A
  · have hR := isPiPosDef_piSqrt hπ ((isPiPosDef_iff_isPiPosSemidef_and_isUnit hπ A).mpr ⟨hA, hAu⟩)
    refine piSqrt_unique hπ ?_ (by rw [← Matrix.mul_inv_rev, piSqrt_mul_piSqrt hπ hA])
    rw [isPiPosSemidef_iff_posSemidef_piWhitenMat hπ, piWhitenMat_inv hπ]
    exact ((isPiPosDef_iff_posDef_piWhitenMat hπ _).mp hR).inv.posSemidef
  · have hdetA : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hAu
    have hdetR : ¬ IsUnit (piSqrt π A).det := fun hdet ↦ hdetA <| by
      rw [← piSqrt_mul_piSqrt hπ hA, Matrix.det_mul]; exact hdet.mul hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdetR, Matrix.nonsing_inv_apply_not_isUnit _ hdetA]
    exact piSqrt_unique hπ (IsPiPosSemidef.zero π) (Matrix.zero_mul 0)
omit [Fintype κ] in
theorem piAdjoint_piSqrt_mul_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {σ : κ → ℝ} (A : Matrix ι ι ℝ) (hA : IsPiPosSemidef π A) (P : Matrix ι κ ℝ) :
    piAdjoint π σ (piSqrt π A * P) * (piSqrt π A * P) = piAdjoint π σ P * A * P := by
  have hadj : piAdjoint π π (piSqrt π A) = piSqrt π A :=
    (isPiSelfAdjoint_iff_piAdjoint (fun i ↦ (hπ i).ne') _).mp (isPiPosSemidef_piSqrt hπ A).1
  rw [piAdjoint_mul π (fun i ↦ (hπ i).ne') σ (piSqrt π A) P, hadj, Matrix.mul_assoc,
    ← Matrix.mul_assoc (piSqrt π A) (piSqrt π A) P, piSqrt_mul_piSqrt hπ hA, ← Matrix.mul_assoc]
end BridgePosSemidef
end DefinitenessLoewnerAndSqrt

end Papers.arxiv_2312_05470
