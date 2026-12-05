module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Sorochan Armstrong, José Carlos Pérez-Girón, José Camacho, and Regino Zamora,
"A direct solution to the interpolative inverse non-uniform fast Fourier transform (i-iNFFT)
problem for spectral analyses of non-equidistant time-series data" (2023; arXiv:2310.15310v3,
updated 2024-02-27), https://arxiv.org/abs/2310.15310. Original paper copyright (c) 2023-2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Discrete and Non-Uniform Fourier Transforms

This module formalizes Sections 2.1–2.3 (Eqs. (1)–(11), Lemmas 2.1–2.2) and the equispaced /
non-equispaced matrix product identities in Appendices A–B of Armstrong, Pérez-Girón, Camacho,
and Zamora (`arXiv:2310.15310v3`, `main.tex`). It sets up centered index maps on `Fin (2 * h)`,
defines the Type I, Type II, and Type III non-uniform discrete Fourier transform (NDFT) matrices
together with the equispaced DFT matrix `dftMatrix` and its scaled-adjoint inverse `idftMatrix`,
proves equispaced orthogonality, exact inversion when `n0 = m0`, failure of left-invertibility
under strict frequency truncation `n0 < m0`, bridges to Mathlib's `ZMod.dft`, and provides
concrete nontrivial `2 × 2` witnesses.

## Main declarations

* `Papers.arxiv_2310_15310.centeredIdx`, `Papers.arxiv_2310_15310.centeredIdxEquivIco`,
  `Papers.arxiv_2310_15310.centeredIdxZModEquiv`: centered integer indexing `[-h, h)` on
  `Fin (2 * h)` and equivalences to `Finset.Ico (-(h : ℤ)) h` and `ZMod (2 * h)`.
* `Papers.arxiv_2310_15310.ndftTypeIIIMatrix`, `Papers.arxiv_2310_15310.ndftTypeIMatrix`,
  `Papers.arxiv_2310_15310.ndftTypeIIMatrix`: Type III, Type I, and Type II NDFT matrices and
  their evaluation, conjugate-transpose, and forward/adjoint action APIs.
* `Papers.arxiv_2310_15310.dftMatrix`, `Papers.arxiv_2310_15310.idftMatrix`: equispaced
  `2 * n0 × 2 * m0` DFT matrix and scaled conjugate transpose
  `((2 * m0 : ℕ) : ℂ)⁻¹ • (dftMatrix m0 n0)ᴴ`, plus equispaced specializations and `Finset.Ico`
  coordinate formulas.
* `Papers.arxiv_2310_15310.dftMatrix_mul_conjTranspose_eq_smul_one`,
  `Papers.arxiv_2310_15310.dftMatrix_mul_idftMatrix_eq_one`,
  `Papers.arxiv_2310_15310.dftMatrix_mulVec_idftMatrix_mulVec`: row orthogonality
  `F * Fᴴ = (2 * m0) • 1` and exact right-inverse coefficient recovery for `n0 ≤ m0` (`0 < m0`).
* `Papers.arxiv_2310_15310.idftMatrix_mul_dftMatrix_eq_one`,
  `Papers.arxiv_2310_15310.isUnit_dftMatrix`, `Papers.arxiv_2310_15310.dftMatrix_inv_eq_idftMatrix`,
  `Papers.arxiv_2310_15310.idftMatrix_mulVec_dftMatrix_mulVec`: two-sided DFT inversion when
  `n0 = m0` (`0 < m0`).
* `Papers.arxiv_2310_15310.idftMatrix_mul_dftMatrix_ne_one`,
  `Papers.arxiv_2310_15310.exists_idftMatrix_mulVec_dftMatrix_mulVec_ne`: strict truncation failure
  of left-invertibility when `0 < m0` and `n0 < m0`.
* `Papers.arxiv_2310_15310.dftMatrix_mulVec_eq_zmodDft`,
  `Papers.arxiv_2310_15310.idftMatrix_mulVec_eq_zmodInvDFT`: bridge to `ZMod.dft` and
  `ZMod.dft.symm`.
* `Papers.arxiv_2310_15310.dftMatrix_one_one_mul_idftMatrix_one_one`,
  `Papers.arxiv_2310_15310.dftMatrix_one_one_mulVec_witness`,
  `Papers.arxiv_2310_15310.ndftTypeIMatrix_nonEquispaced_mul_conjTranspose_ne`: concrete
  `[Nontrivial]` `2 × 2` witnesses.

## Source correspondence

* `main.tex` (`arXiv:2310.15310v3`), Section 2.1, Eq. (1): forward equispaced DFT coordinate sum
  (`dftMatrix_mulVec_apply`, `dftMatrix_mulVec_eq_sum_Ico`).
* Section 2.1, Eq. (2): inverse DFT coordinate sum (`idftMatrix_mulVec_apply`,
  `idftMatrix_mulVec_eq_sum_Ico`, `idft_reconstruct_eq_sum_Ico`, and truncation non-inversion
  `idftMatrix_mul_dftMatrix_ne_one`).
* Section 2.1, Eqs. (3)–(6) and Section 2.3, Lemma 2.1 (Eq. (10)): matrix formulations
  (`dftMatrix`, `idftMatrix`, `dftMatrix_mul_conjTranspose_eq_smul_one`,
  `dftMatrix_mul_idftMatrix_eq_one`, `idftMatrix_mul_dftMatrix_eq_one`,
  `dftMatrix_inv_eq_idftMatrix`).
* Section 2.2, Eqs. (7)–(9) and adjoint transform: `ndftTypeIMatrix`, `ndftTypeIIMatrix`,
  `ndftTypeIIIMatrix`, `*_mulVec_apply`, `*_conjTranspose_mulVec_apply`,
  `ndftTypeIMatrix_equispaced_eq_dftMatrix`, `dftMatrix_eq_ndftTypeII`.
* Section 2.3, Lemma 2.2 (Eq. (11)) and Appendices A–B (Eqs. (63)–(75)): equispaced
  `F * Fᴴ = M • 1` identity (`dftMatrix_mul_conjTranspose_eq_smul_one`) and non-equidistant
  counterexample (`ndftTypeIMatrix_nonEquispaced_mul_conjTranspose_ne`).

## Formalization notes

* In Section 2.1, Eqs. (1)–(2), index limits written `-M/2, ..., M/2 - 1` and `-N/2, ..., N/2 - 1`
  implicitly require even dimensions `M = 2 m_0` and `N = 2 n_0` (with `M > 0` for the `1 / M`
  normalization).
* The sentence immediately preceding Eq. (3) writes `f_k = F f_j` once (corrected to `h_k = F f_j`
  after Eq. (4)), and Eqs. (3)–(4) print index subscript `j, k ∈ N, M` for both `F` (`N × M`) and
  `F⁻¹` (`M × N`). Moreover, `(1/M) Fᴴ = F⁻¹` (Eq. (5)) is a genuine two-sided inverse only when
  `N = M > 0`; under strict truncation `N < M`, `idftMatrix m0 n0` is a right inverse
  (`F * idftMatrix = 1`) and not a left inverse (`idftMatrix_mul_dftMatrix_ne_one`), matching the
  prose remark after Eq. (2).
* In Appendix A, Eqs. (65)–(66) omit the factor `1 / M` from the exponents, Eq. (69) prints
  `z e^{i θ j} = z` instead of `z e^{i θ} = z`, and Eq. (70) (`A Aᴴ = M I_N`) requires `N ≤ M`
  when `M > 0`. In Appendix B, Eq. (73) prints `(1 - e^{i θ (M - 1)}) / (1 - e)` instead of
  `e^{-i θ M / 2} (1 - e^{i θ M}) / (1 - e^{i θ})`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2310_15310

section CenteredIndex

/-- Centered integer index on `Fin (2 * h)`, mapping `i` to `(i : ℤ) - h ∈ [-h, h)`. -/
def centeredIdx (h : ℕ) (i : Fin (2 * h)) : ℤ :=
  (i : ℤ) - h

/-- Definitional unfolding of `centeredIdx`. -/
theorem centeredIdx_def (h : ℕ) : centeredIdx h = fun i : Fin (2 * h) ↦ (i : ℤ) - h :=
  rfl

/-- Evaluation of `centeredIdx` at an index `i : Fin (2 * h)`. -/
@[simp, grind =]
theorem centeredIdx_apply (h : ℕ) (i : Fin (2 * h)) : centeredIdx h i = (i : ℤ) - h :=
  rfl

/-- `centeredIdx h` is injective on `Fin (2 * h)`. -/
theorem centeredIdx_injective (h : ℕ) : Function.Injective (centeredIdx h) := by
  intro i j hij
  apply Fin.ext
  have : (i : ℤ) = (j : ℤ) := by
    have hij' : (i : ℤ) - h = (j : ℤ) - h := hij
    omega
  exact Int.ofNat.inj this

/-- Every value of `centeredIdx h` lies in the half-open integer interval `[-h, h)`. -/
theorem centeredIdx_mem_Ico (h : ℕ) (i : Fin (2 * h)) :
    centeredIdx h i ∈ Finset.Ico (-(h : ℤ)) h := by
  rw [Finset.mem_Ico, centeredIdx_apply]
  omega

/-- Equivalence between `Fin (2 * h)` and the centered integer interval `Finset.Ico (-h) h`. -/
def centeredIdxEquivIco (h : ℕ) : Fin (2 * h) ≃ Finset.Ico (-(h : ℤ)) h where
  toFun i := ⟨centeredIdx h i, centeredIdx_mem_Ico h i⟩
  invFun k := ⟨(k.1 + h).toNat, by
    have hk := Finset.mem_Ico.mp k.2
    omega⟩
  left_inv i := by
    ext
    simp only [centeredIdx_apply]
    omega
  right_inv k := by
    ext
    have hk := Finset.mem_Ico.mp k.2
    simp only [centeredIdx_apply]
    omega

/-- Coercion of `centeredIdxEquivIco h i` to `ℤ` equals `centeredIdx h i`. -/
@[simp, grind =]
theorem centeredIdxEquivIco_apply (h : ℕ) (i : Fin (2 * h)) :
    (centeredIdxEquivIco h i : ℤ) = centeredIdx h i :=
  rfl

/-- Evaluation of `(centeredIdxEquivIco h).symm` in `ℕ`. -/
@[simp, grind =]
theorem centeredIdxEquivIco_symm_apply (h : ℕ) (k : Finset.Ico (-(h : ℤ)) h) :
    ((centeredIdxEquivIco h).symm k : ℕ) = (k.1 + h).toNat :=
  rfl

/-- Applying `centeredIdx h` to `(centeredIdxEquivIco h).symm k` recovers `(k : ℤ)`. -/
theorem centeredIdx_centeredIdxEquivIco_symm (h : ℕ) (k : Finset.Ico (-(h : ℤ)) h) :
    centeredIdx h ((centeredIdxEquivIco h).symm k) = k.1 := by
  have hk := Finset.mem_Ico.mp k.2
  simp only [centeredIdx_apply, centeredIdxEquivIco_symm_apply]
  omega

/-- Equivalence between `Fin (2 * h)` and `ZMod (2 * h)` induced by `centeredIdx h`. -/
def centeredIdxZModEquiv (h : ℕ) [NeZero (2 * h)] : Fin (2 * h) ≃ ZMod (2 * h) where
  toFun i := (centeredIdx h i : ZMod (2 * h))
  invFun z := ⟨(z + (h : ZMod (2 * h))).val, ZMod.val_lt _⟩
  left_inv i := by
    ext
    simp only [centeredIdx_apply, Int.cast_sub, Int.cast_natCast, sub_add_cancel,
      ZMod.val_natCast_of_lt i.isLt]
  right_inv z := by
    simp only [centeredIdx_apply, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
      add_sub_cancel_right]

/-- Evaluation of `centeredIdxZModEquiv h` at `i : Fin (2 * h)`. -/
@[simp, grind =]
theorem centeredIdxZModEquiv_apply (h : ℕ) [NeZero (2 * h)] (i : Fin (2 * h)) :
    centeredIdxZModEquiv h i = (centeredIdx h i : ZMod (2 * h)) :=
  rfl

/-- Evaluation of `(centeredIdxZModEquiv h).symm` at `z : ZMod (2 * h)` in `ℕ`. -/
theorem centeredIdxZModEquiv_symm_apply (h : ℕ) [NeZero (2 * h)] (z : ZMod (2 * h)) :
    ((centeredIdxZModEquiv h).symm z : ℕ) = (z + (h : ZMod (2 * h))).val :=
  rfl

end CenteredIndex

section MatrixDefinitions

/-- Type III non-uniform discrete Fourier transform (NDFT) matrix with arbitrary real frequency
nodes `ξ : K → ℝ`, arbitrary real time nodes `x : J → ℝ`, and scaling constant `M : ℝ`. -/
noncomputable def ndftTypeIIIMatrix {K J : Type*} (M : ℝ) (ξ : K → ℝ) (x : J → ℝ) :
    Matrix K J ℂ :=
  Matrix.of fun k j ↦ Complex.exp (-2 * Real.pi * Complex.I * ((ξ k : ℂ) * ((x j : ℂ) / (M : ℂ))))

/-- Definitional unfolding of `ndftTypeIIIMatrix`. -/
theorem ndftTypeIIIMatrix_def {K J : Type*} (M : ℝ) (ξ : K → ℝ) (x : J → ℝ) :
    ndftTypeIIIMatrix M ξ x =
      Matrix.of fun k j ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ k : ℂ) * ((x j : ℂ) / (M : ℂ)))) :=
  rfl

/-- Entry formula for `ndftTypeIIIMatrix`. -/
@[simp, grind =]
theorem ndftTypeIIIMatrix_apply {K J : Type*} (M : ℝ) (ξ : K → ℝ) (x : J → ℝ) (k : K) (j : J) :
    ndftTypeIIIMatrix M ξ x k j =
      Complex.exp (-2 * Real.pi * Complex.I * ((ξ k : ℂ) * ((x j : ℂ) / (M : ℂ)))) :=
  rfl

/-- Entry formula for the conjugate transpose (adjoint) of `ndftTypeIIIMatrix`. -/
theorem ndftTypeIIIMatrix_conjTranspose_apply {K J : Type*} (M : ℝ) (ξ : K → ℝ) (x : J → ℝ)
    (j : J) (k : K) :
    (ndftTypeIIIMatrix M ξ x)ᴴ j k =
      Complex.exp (2 * Real.pi * Complex.I * ((ξ k : ℂ) * ((x j : ℂ) / (M : ℂ)))) := by
  rw [Matrix.conjTranspose_apply, ndftTypeIIIMatrix_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Forward action of `ndftTypeIIIMatrix` on a signal `f : J → ℂ`. -/
theorem ndftTypeIIIMatrix_mulVec_apply {K J : Type*} [Fintype J] (M : ℝ) (ξ : K → ℝ)
    (x : J → ℝ) (f : J → ℂ) (k : K) :
    (ndftTypeIIIMatrix M ξ x *ᵥ f) k =
      ∑ j : J,
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ k : ℂ) * ((x j : ℂ) / (M : ℂ)))) * f j :=
  rfl

/-- Adjoint action `(ndftTypeIIIMatrix M ξ x)ᴴ *ᵥ h` on frequency coefficients `h : K → ℂ`. -/
theorem ndftTypeIIIMatrix_conjTranspose_mulVec_apply {K J : Type*} [Fintype K] (M : ℝ)
    (ξ : K → ℝ) (x : J → ℝ) (h : K → ℂ) (j : J) :
    ((ndftTypeIIIMatrix M ξ x)ᴴ *ᵥ h) j =
      ∑ k : K,
        Complex.exp (2 * Real.pi * Complex.I * ((ξ k : ℂ) * ((x j : ℂ) / (M : ℂ)))) * h k := by
  simp only [Matrix.mulVec_apply_eq_sum, ndftTypeIIIMatrix_conjTranspose_apply]

/-- Type I NDFT matrix with `2 * n0` equispaced centered frequencies and arbitrary time nodes
`x : J → ℝ`. -/
noncomputable def ndftTypeIMatrix {J : Type*} (n0 : ℕ) (M : ℝ) (x : J → ℝ) :
    Matrix (Fin (2 * n0)) J ℂ :=
  ndftTypeIIIMatrix M (fun k ↦ (centeredIdx n0 k : ℝ)) x

/-- Definitional unfolding of `ndftTypeIMatrix` in terms of `ndftTypeIIIMatrix`. -/
theorem ndftTypeIMatrix_def {J : Type*} (n0 : ℕ) (M : ℝ) (x : J → ℝ) :
    ndftTypeIMatrix n0 M x = ndftTypeIIIMatrix M (fun k ↦ (centeredIdx n0 k : ℝ)) x :=
  rfl

/-- Entry formula for `ndftTypeIMatrix`. -/
@[simp, grind =]
theorem ndftTypeIMatrix_apply {J : Type*} (n0 : ℕ) (M : ℝ) (x : J → ℝ)
    (k : Fin (2 * n0)) (j : J) :
    ndftTypeIMatrix n0 M x k j =
      Complex.exp
        (-2 * Real.pi * Complex.I * ((centeredIdx n0 k : ℂ) * ((x j : ℂ) / (M : ℂ)))) := by
  rw [ndftTypeIMatrix_def, ndftTypeIIIMatrix_apply, Complex.ofReal_intCast]

/-- Entry formula for the conjugate transpose (adjoint) of `ndftTypeIMatrix`. -/
theorem ndftTypeIMatrix_conjTranspose_apply {J : Type*} (n0 : ℕ) (M : ℝ) (x : J → ℝ)
    (j : J) (k : Fin (2 * n0)) :
    (ndftTypeIMatrix n0 M x)ᴴ j k =
      Complex.exp
        (2 * Real.pi * Complex.I * ((centeredIdx n0 k : ℂ) * ((x j : ℂ) / (M : ℂ)))) := by
  rw [ndftTypeIMatrix_def, ndftTypeIIIMatrix_conjTranspose_apply, Complex.ofReal_intCast]

/-- Forward action of `ndftTypeIMatrix` on a non-uniformly sampled signal `f : J → ℂ`. -/
theorem ndftTypeIMatrix_mulVec_apply {J : Type*} [Fintype J] (n0 : ℕ) (M : ℝ) (x : J → ℝ)
    (f : J → ℂ) (k : Fin (2 * n0)) :
    (ndftTypeIMatrix n0 M x *ᵥ f) k =
      ∑ j : J,
        Complex.exp
          (-2 * Real.pi * Complex.I * ((centeredIdx n0 k : ℂ) * ((x j : ℂ) / (M : ℂ)))) *
            f j := by
  simp only [Matrix.mulVec_apply_eq_sum, ndftTypeIMatrix_apply]

/-- Adjoint action `(ndftTypeIMatrix n0 M x)ᴴ *ᵥ h` on frequency coefficients. -/
theorem ndftTypeIMatrix_conjTranspose_mulVec_apply {J : Type*} (n0 : ℕ) (M : ℝ) (x : J → ℝ)
    (h : Fin (2 * n0) → ℂ) (j : J) :
    ((ndftTypeIMatrix n0 M x)ᴴ *ᵥ h) j =
      ∑ k : Fin (2 * n0),
        Complex.exp
          (2 * Real.pi * Complex.I * ((centeredIdx n0 k : ℂ) * ((x j : ℂ) / (M : ℂ)))) *
            h k := by
  simp only [Matrix.mulVec_apply_eq_sum, ndftTypeIMatrix_conjTranspose_apply]

/-- Type II NDFT matrix with arbitrary frequency nodes `ξ : K → ℝ` and `2 * m0` equispaced
centered time nodes. -/
noncomputable def ndftTypeIIMatrix {K : Type*} (m0 : ℕ) (M : ℝ) (ξ : K → ℝ) :
    Matrix K (Fin (2 * m0)) ℂ :=
  ndftTypeIIIMatrix M ξ (fun j ↦ (centeredIdx m0 j : ℝ))

/-- Definitional unfolding of `ndftTypeIIMatrix` in terms of `ndftTypeIIIMatrix`. -/
theorem ndftTypeIIMatrix_def {K : Type*} (m0 : ℕ) (M : ℝ) (ξ : K → ℝ) :
    ndftTypeIIMatrix m0 M ξ = ndftTypeIIIMatrix M ξ (fun j ↦ (centeredIdx m0 j : ℝ)) :=
  rfl

/-- Entry formula for `ndftTypeIIMatrix`. -/
@[simp, grind =]
theorem ndftTypeIIMatrix_apply {K : Type*} (m0 : ℕ) (M : ℝ) (ξ : K → ℝ)
    (k : K) (j : Fin (2 * m0)) :
    ndftTypeIIMatrix m0 M ξ k j =
      Complex.exp
        (-2 * Real.pi * Complex.I * ((ξ k : ℂ) * ((centeredIdx m0 j : ℂ) / (M : ℂ)))) := by
  rw [ndftTypeIIMatrix_def, ndftTypeIIIMatrix_apply, Complex.ofReal_intCast]

/-- Entry formula for the conjugate transpose (adjoint) of `ndftTypeIIMatrix`. -/
theorem ndftTypeIIMatrix_conjTranspose_apply {K : Type*} (m0 : ℕ) (M : ℝ) (ξ : K → ℝ)
    (j : Fin (2 * m0)) (k : K) :
    (ndftTypeIIMatrix m0 M ξ)ᴴ j k =
      Complex.exp
        (2 * Real.pi * Complex.I * ((ξ k : ℂ) * ((centeredIdx m0 j : ℂ) / (M : ℂ)))) := by
  rw [ndftTypeIIMatrix_def, ndftTypeIIIMatrix_conjTranspose_apply, Complex.ofReal_intCast]

/-- Forward action of `ndftTypeIIMatrix` on an equispaced signal `f : Fin (2 * m0) → ℂ`. -/
theorem ndftTypeIIMatrix_mulVec_apply {K : Type*} (m0 : ℕ) (M : ℝ) (ξ : K → ℝ)
    (f : Fin (2 * m0) → ℂ) (k : K) :
    (ndftTypeIIMatrix m0 M ξ *ᵥ f) k =
      ∑ j : Fin (2 * m0),
        Complex.exp
          (-2 * Real.pi * Complex.I * ((ξ k : ℂ) * ((centeredIdx m0 j : ℂ) / (M : ℂ)))) *
            f j := by
  simp only [Matrix.mulVec_apply_eq_sum, ndftTypeIIMatrix_apply]

/-- Adjoint action `(ndftTypeIIMatrix m0 M ξ)ᴴ *ᵥ h` on frequency coefficients. -/
theorem ndftTypeIIMatrix_conjTranspose_mulVec_apply {K : Type*} [Fintype K] (m0 : ℕ) (M : ℝ)
    (ξ : K → ℝ) (h : K → ℂ) (j : Fin (2 * m0)) :
    ((ndftTypeIIMatrix m0 M ξ)ᴴ *ᵥ h) j =
      ∑ k : K,
        Complex.exp
          (2 * Real.pi * Complex.I * ((ξ k : ℂ) * ((centeredIdx m0 j : ℂ) / (M : ℂ)))) *
            h k := by
  simp only [Matrix.mulVec_apply_eq_sum, ndftTypeIIMatrix_conjTranspose_apply]

/-- Equispaced `(2 * n0) × (2 * m0)` Discrete Fourier Transform (DFT) matrix with centered
time indices `j ∈ [-m0, m0)`, centered frequency indices `k ∈ [-n0, n0)`, and period `2 * m0`. -/
noncomputable def dftMatrix (m0 n0 : ℕ) : Matrix (Fin (2 * n0)) (Fin (2 * m0)) ℂ :=
  ndftTypeIIIMatrix ((2 * m0 : ℕ) : ℝ) (fun k ↦ (centeredIdx n0 k : ℝ))
    (fun j ↦ (centeredIdx m0 j : ℝ))

/-- Definitional unfolding of `dftMatrix` in terms of `ndftTypeIIIMatrix`. -/
theorem dftMatrix_def (m0 n0 : ℕ) :
    dftMatrix m0 n0 =
      ndftTypeIIIMatrix ((2 * m0 : ℕ) : ℝ) (fun k ↦ (centeredIdx n0 k : ℝ))
        (fun j ↦ (centeredIdx m0 j : ℝ)) :=
  rfl

/-- Entry formula for `dftMatrix`. -/
@[simp, grind =]
theorem dftMatrix_apply (m0 n0 : ℕ) (k : Fin (2 * n0)) (j : Fin (2 * m0)) :
    dftMatrix m0 n0 k j =
      Complex.exp (-2 * Real.pi * Complex.I *
        ((centeredIdx n0 k : ℂ) * ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)))) := by
  rw [dftMatrix_def, ndftTypeIIIMatrix_apply, Complex.ofReal_intCast, Complex.ofReal_intCast,
    Complex.ofReal_natCast]

/-- Entry formula for `(dftMatrix m0 n0)ᴴ`. -/
theorem dftMatrix_conjTranspose_apply (m0 n0 : ℕ) (j : Fin (2 * m0)) (k : Fin (2 * n0)) :
    (dftMatrix m0 n0)ᴴ j k =
      Complex.exp (2 * Real.pi * Complex.I *
        ((centeredIdx n0 k : ℂ) * ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)))) := by
  rw [dftMatrix_def, ndftTypeIIIMatrix_conjTranspose_apply, Complex.ofReal_intCast,
    Complex.ofReal_intCast, Complex.ofReal_natCast]

/-- Forward DFT coordinate action (Section 2.1, Eq. (1)). -/
theorem dftMatrix_mulVec_apply (m0 n0 : ℕ) (f : Fin (2 * m0) → ℂ) (k : Fin (2 * n0)) :
    (dftMatrix m0 n0 *ᵥ f) k =
      ∑ j : Fin (2 * m0),
        Complex.exp (-2 * Real.pi * Complex.I *
          ((centeredIdx n0 k : ℂ) * ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)))) * f j := by
  simp only [Matrix.mulVec_apply_eq_sum, dftMatrix_apply]

/-- Adjoint DFT action `(dftMatrix m0 n0)ᴴ *ᵥ h`. -/
theorem dftMatrix_conjTranspose_mulVec_apply (m0 n0 : ℕ) (h : Fin (2 * n0) → ℂ)
    (j : Fin (2 * m0)) :
    ((dftMatrix m0 n0)ᴴ *ᵥ h) j =
      ∑ k : Fin (2 * n0),
        Complex.exp (2 * Real.pi * Complex.I *
          ((centeredIdx n0 k : ℂ) * ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)))) * h k := by
  simp only [Matrix.mulVec_apply_eq_sum, dftMatrix_conjTranspose_apply]

/-- Equispaced specialization of `ndftTypeIMatrix` recovers `dftMatrix`. -/
theorem ndftTypeIMatrix_equispaced_eq_dftMatrix (m0 n0 : ℕ) :
    ndftTypeIMatrix n0 ((2 * m0 : ℕ) : ℝ) (fun j ↦ (centeredIdx m0 j : ℝ)) = dftMatrix m0 n0 :=
  rfl

/-- Equispaced specialization of `ndftTypeIIMatrix` recovers `dftMatrix`. -/
theorem dftMatrix_eq_ndftTypeII (m0 n0 : ℕ) :
    dftMatrix m0 n0 = ndftTypeIIMatrix m0 ((2 * m0 : ℕ) : ℝ) (fun k ↦ (centeredIdx n0 k : ℝ)) :=
  rfl

/-- Normalized inverse / synthesis DFT matrix `(((2 * m0 : ℕ) : ℂ)⁻¹) • (dftMatrix m0 n0)ᴴ`. -/
noncomputable def idftMatrix (m0 n0 : ℕ) : Matrix (Fin (2 * m0)) (Fin (2 * n0)) ℂ :=
  (((2 * m0 : ℕ) : ℂ)⁻¹) • (dftMatrix m0 n0)ᴴ

/-- Definitional unfolding of `idftMatrix`. -/
theorem idftMatrix_def (m0 n0 : ℕ) :
    idftMatrix m0 n0 = (((2 * m0 : ℕ) : ℂ)⁻¹) • (dftMatrix m0 n0)ᴴ :=
  rfl

/-- Entry formula for `idftMatrix`. -/
@[simp, grind =]
theorem idftMatrix_apply (m0 n0 : ℕ) (j : Fin (2 * m0)) (k : Fin (2 * n0)) :
    idftMatrix m0 n0 j k =
      (((2 * m0 : ℕ) : ℂ)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((centeredIdx n0 k : ℂ) * ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)))) := by
  rw [idftMatrix_def, Matrix.smul_apply, dftMatrix_conjTranspose_apply, smul_eq_mul]

/-- Entry formula for `(idftMatrix m0 n0)ᴴ`. -/
theorem idftMatrix_conjTranspose_apply (m0 n0 : ℕ) (k : Fin (2 * n0)) (j : Fin (2 * m0)) :
    (idftMatrix m0 n0)ᴴ k j = (((2 * m0 : ℕ) : ℂ)⁻¹) * dftMatrix m0 n0 k j := by
  rw [idftMatrix_def, Matrix.conjTranspose_inv_natCast_smul, Matrix.conjTranspose_conjTranspose]
  rfl

/-- Coordinate formula for `idftMatrix *ᵥ h` (Section 2.1, Eq. (2)). -/
theorem idftMatrix_mulVec_apply (m0 n0 : ℕ) (h : Fin (2 * n0) → ℂ) (j : Fin (2 * m0)) :
    (idftMatrix m0 n0 *ᵥ h) j =
      (((2 * m0 : ℕ) : ℂ)⁻¹) * ∑ k : Fin (2 * n0),
        Complex.exp (2 * Real.pi * Complex.I *
          ((centeredIdx n0 k : ℂ) * ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)))) * h k := by
  simp only [Matrix.mulVec_apply_eq_sum, idftMatrix_apply, mul_assoc, ← Finset.mul_sum]

/-- Adjoint action `(idftMatrix m0 n0)ᴴ *ᵥ f`. -/
theorem idftMatrix_conjTranspose_mulVec_apply (m0 n0 : ℕ) (f : Fin (2 * m0) → ℂ)
    (k : Fin (2 * n0)) :
    ((idftMatrix m0 n0)ᴴ *ᵥ f) k =
      (((2 * m0 : ℕ) : ℂ)⁻¹) * (dftMatrix m0 n0 *ᵥ f) k := by
  simp only [Matrix.mulVec_apply_eq_sum, idftMatrix_conjTranspose_apply, mul_assoc,
    ← Finset.mul_sum]

/-- Coordinate sum form of Section 2.1, Eq. (1) over `Finset.Ico (-m0) m0`. -/
theorem dftMatrix_mulVec_eq_sum_Ico (m0 n0 : ℕ) (f : ℤ → ℂ) (k : Fin (2 * n0)) :
    (dftMatrix m0 n0 *ᵥ (fun j ↦ f (centeredIdx m0 j))) k =
      ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0,
        f j * Complex.exp (-2 * Real.pi * Complex.I *
          ((centeredIdx n0 k : ℂ) * ((j : ℂ) / ((2 * m0 : ℕ) : ℂ)))) := by
  rw [dftMatrix_mulVec_apply]
  refine (Fintype.sum_equiv (centeredIdxEquivIco m0) _
    (fun j ↦ f j.1 * Complex.exp (-2 * Real.pi * Complex.I *
      ((centeredIdx n0 k : ℂ) * ((j.1 : ℂ) / ((2 * m0 : ℕ) : ℂ))))) ?_).trans ?_
  · intro j
    simp only [centeredIdxEquivIco_apply, mul_comm]
  · exact Finset.sum_coe_sort (Finset.Ico (-(m0 : ℤ)) m0) fun j ↦
      f j * Complex.exp (-2 * Real.pi * Complex.I *
        ((centeredIdx n0 k : ℂ) * ((j : ℂ) / ((2 * m0 : ℕ) : ℂ))))

/-- Coordinate sum form of Section 2.1, Eq. (2) over `Finset.Ico (-n0) n0`. -/
theorem idftMatrix_mulVec_eq_sum_Ico (m0 n0 : ℕ) (h : ℤ → ℂ) (j : Fin (2 * m0)) :
    (idftMatrix m0 n0 *ᵥ (fun k ↦ h (centeredIdx n0 k))) j =
      (((2 * m0 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.Ico (-(n0 : ℤ)) n0,
        h k * Complex.exp (2 * Real.pi * Complex.I *
          (((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)) * (k : ℂ))) := by
  rw [idftMatrix_mulVec_apply]
  congr 1
  refine (Fintype.sum_equiv (centeredIdxEquivIco n0) _
    (fun k ↦ h k.1 * Complex.exp (2 * Real.pi * Complex.I *
      (((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)) * (k.1 : ℂ)))) ?_).trans ?_
  · intro k
    simp only [centeredIdxEquivIco_apply]
    ring_nf
  · exact Finset.sum_coe_sort (Finset.Ico (-(n0 : ℤ)) n0) fun k ↦
      h k * Complex.exp (2 * Real.pi * Complex.I *
        (((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ)) * (k : ℂ)))

end MatrixDefinitions

section OrthogonalityAndInversion

private lemma sum_centeredIdx_exp_eq_ite {h : ℕ} (hh : 0 < h) {d : ℤ}
    (hd_lo : -(2 * h : ℤ) < d) (hd_hi : d < 2 * h) :
    ∑ j : Fin (2 * h),
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
        ((centeredIdx h j : ℂ) / ((2 * h : ℕ) : ℂ))) =
      if d = 0 then ((2 * h : ℕ) : ℂ) else 0 := by
  have h2h_ne : ((2 * h : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : 2 * h ≠ 0)
  split_ifs with hd0
  · subst hd0
    simp
  · let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / ((2 * h : ℕ) : ℂ))
    let α : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (d : ℂ) * (h : ℂ) / ((2 * h : ℕ) : ℂ)))
    have hterm : ∀ j : Fin (2 * h),
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
          ((centeredIdx h j : ℂ) / ((2 * h : ℕ) : ℂ))) = α * ω ^ (j : ℕ) := by
      intro j
      dsimp only [α, ω]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [centeredIdx_apply, Int.cast_sub, Int.cast_natCast]
      ring
    have hω_ne : ω ≠ 1 := by
      intro hω1
      rw [Complex.exp_eq_one_iff] at hω1
      rcases hω1 with ⟨n, hn⟩
      have h2piI_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hn' : (2 * Real.pi * Complex.I) * ((d : ℂ) / ((2 * h : ℕ) : ℂ)) =
          (2 * Real.pi * Complex.I) * (n : ℂ) := by
        calc
          (2 * Real.pi * Complex.I) * ((d : ℂ) / ((2 * h : ℕ) : ℂ))
              = 2 * Real.pi * Complex.I * (d : ℂ) / ((2 * h : ℕ) : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
      have hdiv : (d : ℂ) / ((2 * h : ℕ) : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI_ne hn'
      have hmul : (d : ℂ) = ((n * (2 * h : ℤ) : ℤ) : ℂ) := by
        rw [div_eq_iff h2h_ne] at hdiv
        push_cast at hdiv ⊢
        exact hdiv
      have hd_eq : d = n * (2 * h : ℤ) := Int.cast_injective hmul
      rcases lt_trichotomy n 0 with hn_lt | rfl | hn_gt
      · have : n * (2 * h : ℤ) ≤ -(2 * h : ℤ) := by nlinarith
        omega
      · rw [zero_mul] at hd_eq
        exact hd0 hd_eq
      · have : (2 * h : ℤ) ≤ n * (2 * h : ℤ) := by nlinarith
        omega
    have hω_pow : ω ^ (2 * h) = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hexp : ((2 * h : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / ((2 * h : ℕ) : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [h2h_ne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    calc
      ∑ j : Fin (2 * h),
          Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
            ((centeredIdx h j : ℂ) / ((2 * h : ℕ) : ℂ)))
          = ∑ j : Fin (2 * h), α * ω ^ (j : ℕ) := Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = α * ∑ j : Fin (2 * h), ω ^ (j : ℕ) := (Finset.mul_sum _ _ _).symm
      _ = α * ∑ j ∈ Finset.range (2 * h), ω ^ j := by rw [Fin.sum_univ_eq_sum_range]
      _ = α * ((ω ^ (2 * h) - 1) / (ω - 1)) := by rw [geom_sum_eq hω_ne]
      _ = 0 := by rw [hω_pow, sub_self, zero_div, mul_zero]

/-- Equispaced row orthogonality (Section 2.1, Eq. (6): `F * Fᴴ = M I_N`) for `n0 ≤ m0`. -/
theorem dftMatrix_mul_conjTranspose_eq_smul_one {m0 n0 : ℕ} (hnm : n0 ≤ m0) :
    dftMatrix m0 n0 * (dftMatrix m0 n0)ᴴ =
      ((2 * m0 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * n0)) _ ℂ) := by
  by_cases hm0 : m0 = 0
  · subst hm0
    have hn0 : n0 = 0 := Nat.le_zero.mp hnm
    subst hn0
    ext k₁
    exact absurd k₁.isLt (by omega)
  · have hm0_pos : 0 < m0 := Nat.pos_of_ne_zero hm0
    ext k₁ k₂
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    have hsum :
        (∑ j : Fin (2 * m0), dftMatrix m0 n0 k₁ j * (dftMatrix m0 n0)ᴴ j k₂) =
          ∑ j : Fin (2 * m0),
            Complex.exp (2 * Real.pi * Complex.I *
              ((centeredIdx n0 k₂ - centeredIdx n0 k₁ : ℤ) : ℂ) *
                ((centeredIdx m0 j : ℂ) / ((2 * m0 : ℕ) : ℂ))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dftMatrix_apply, dftMatrix_conjTranspose_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsum]
    have h1 := centeredIdx_mem_Ico n0 k₁
    have h2 := centeredIdx_mem_Ico n0 k₂
    rw [Finset.mem_Ico] at h1 h2
    have hd_lo : -(2 * m0 : ℤ) < centeredIdx n0 k₂ - centeredIdx n0 k₁ := by omega
    have hd_hi : centeredIdx n0 k₂ - centeredIdx n0 k₁ < 2 * m0 := by omega
    rw [sum_centeredIdx_exp_eq_ite hm0_pos hd_lo hd_hi]
    by_cases hk : k₁ = k₂
    · subst hk
      simp
    · have hne : centeredIdx n0 k₂ - centeredIdx n0 k₁ ≠ 0 := by
        intro hzero
        exact hk ((centeredIdx_injective n0) (sub_eq_zero.mp hzero).symm)
      simp only [hne, hk, ↓reduceIte, smul_zero]

/-- Equispaced right-inverse identity `dftMatrix m0 n0 * idftMatrix m0 n0 = 1` for `n0 ≤ m0` and
`0 < m0`. -/
theorem dftMatrix_mul_idftMatrix_eq_one {m0 n0 : ℕ} (hnm : n0 ≤ m0) (hm0 : 0 < m0) :
    dftMatrix m0 n0 * idftMatrix m0 n0 = 1 := by
  have h2m0 : ((2 * m0 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : 2 * m0 ≠ 0)
  rw [idftMatrix_def, Matrix.mul_smul, dftMatrix_mul_conjTranspose_eq_smul_one hnm, smul_smul,
    inv_mul_cancel₀ h2m0, one_smul]

/-- Exact frequency-domain recovery `dftMatrix m0 n0 *ᵥ (idftMatrix m0 n0 *ᵥ h) = h` for `n0 ≤ m0`
and `0 < m0`. -/
theorem dftMatrix_mulVec_idftMatrix_mulVec {m0 n0 : ℕ} (hnm : n0 ≤ m0) (hm0 : 0 < m0)
    (h : Fin (2 * n0) → ℂ) :
    dftMatrix m0 n0 *ᵥ (idftMatrix m0 n0 *ᵥ h) = h := by
  rw [Matrix.mulVec_mulVec, dftMatrix_mul_idftMatrix_eq_one hnm hm0, Matrix.one_mulVec]

/-- Left-inverse identity `idftMatrix m0 m0 * dftMatrix m0 m0 = 1` for `0 < m0`. -/
theorem idftMatrix_mul_dftMatrix_eq_one {m0 : ℕ} (hm0 : 0 < m0) :
    idftMatrix m0 m0 * dftMatrix m0 m0 = 1 :=
  mul_eq_one_comm.mp (dftMatrix_mul_idftMatrix_eq_one le_rfl hm0)

/-- The square equispaced DFT matrix `dftMatrix m0 m0` is a unit whenever `0 < m0`. -/
theorem isUnit_dftMatrix {m0 : ℕ} (hm0 : 0 < m0) : IsUnit (dftMatrix m0 m0) :=
  ⟨⟨dftMatrix m0 m0, idftMatrix m0 m0, dftMatrix_mul_idftMatrix_eq_one le_rfl hm0,
    idftMatrix_mul_dftMatrix_eq_one hm0⟩, rfl⟩

/-- The matrix inverse of `dftMatrix m0 m0` equals `idftMatrix m0 m0` when `0 < m0`. -/
theorem dftMatrix_inv_eq_idftMatrix {m0 : ℕ} (hm0 : 0 < m0) :
    (dftMatrix m0 m0)⁻¹ = idftMatrix m0 m0 :=
  Matrix.inv_eq_right_inv (dftMatrix_mul_idftMatrix_eq_one le_rfl hm0)

/-- Exact signal reconstruction `idftMatrix m0 m0 *ᵥ (dftMatrix m0 m0 *ᵥ f) = f` for `0 < m0`. -/
theorem idftMatrix_mulVec_dftMatrix_mulVec {m0 : ℕ} (hm0 : 0 < m0) (f : Fin (2 * m0) → ℂ) :
    idftMatrix m0 m0 *ᵥ (dftMatrix m0 m0 *ᵥ f) = f := by
  rw [Matrix.mulVec_mulVec, idftMatrix_mul_dftMatrix_eq_one hm0, Matrix.one_mulVec]

/-- Exact coordinate reconstruction over `Finset.Ico (-m0) m0` when `n0 = m0` and `0 < m0`. -/
theorem idft_reconstruct_eq_sum_Ico {m0 : ℕ} (hm0 : 0 < m0) (f h : ℤ → ℂ)
    (hh : ∀ k ∈ Finset.Ico (-(m0 : ℤ)) m0,
      h k = ∑ j ∈ Finset.Ico (-(m0 : ℤ)) m0,
        f j * Complex.exp (-2 * Real.pi * Complex.I *
          ((k : ℂ) * ((j : ℂ) / ((2 * m0 : ℕ) : ℂ)))))
    {j : ℤ} (hj : j ∈ Finset.Ico (-(m0 : ℤ)) m0) :
    f j = (((2 * m0 : ℕ) : ℂ)⁻¹) * ∑ k ∈ Finset.Ico (-(m0 : ℤ)) m0,
      h k * Complex.exp (2 * Real.pi * Complex.I *
        (((j : ℂ) / ((2 * m0 : ℕ) : ℂ)) * (k : ℂ))) := by
  let jFin : Fin (2 * m0) := (centeredIdxEquivIco m0).symm ⟨j, hj⟩
  have hjFin : centeredIdx m0 jFin = j := centeredIdx_centeredIdxEquivIco_symm m0 ⟨j, hj⟩
  have hvec : (fun k : Fin (2 * m0) ↦ h (centeredIdx m0 k)) =
      dftMatrix m0 m0 *ᵥ (fun i ↦ f (centeredIdx m0 i)) := by
    ext k
    rw [dftMatrix_mulVec_eq_sum_Ico]
    exact hh (centeredIdx m0 k) (centeredIdx_mem_Ico m0 k)
  have hrec := congrFun (idftMatrix_mulVec_dftMatrix_mulVec hm0 (fun i ↦ f (centeredIdx m0 i))) jFin
  rw [← hvec, idftMatrix_mulVec_eq_sum_Ico, hjFin] at hrec
  exact hrec.symm

/-- Under strict truncation `n0 < m0` (`0 < m0`), `idftMatrix m0 n0 * dftMatrix m0 n0 ≠ 1`. -/
theorem idftMatrix_mul_dftMatrix_ne_one {m0 n0 : ℕ} (hm0 : 0 < m0) (hnm : n0 < m0) :
    idftMatrix m0 n0 * dftMatrix m0 n0 ≠ 1 := by
  intro hEq
  let i0 : Fin (2 * m0) := ⟨0, by omega⟩
  have hdiag : (idftMatrix m0 n0 * dftMatrix m0 n0) i0 i0 = 1 := by
    rw [hEq, Matrix.one_apply_eq]
  have hcalc : (idftMatrix m0 n0 * dftMatrix m0 n0) i0 i0 =
      ((2 * m0 : ℕ) : ℂ)⁻¹ * ((2 * n0 : ℕ) : ℂ) := by
    rw [Matrix.mul_apply]
    have hsum :
        (∑ k : Fin (2 * n0), idftMatrix m0 n0 i0 k * dftMatrix m0 n0 k i0) =
          ∑ _k : Fin (2 * n0), ((2 * m0 : ℕ) : ℂ)⁻¹ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [idftMatrix_apply, dftMatrix_apply, mul_assoc, ← Complex.exp_add]
      have hexp :
          2 * Real.pi * Complex.I *
              ((centeredIdx n0 k : ℂ) * ((centeredIdx m0 i0 : ℂ) / ((2 * m0 : ℕ) : ℂ))) +
            -2 * Real.pi * Complex.I *
              ((centeredIdx n0 k : ℂ) * ((centeredIdx m0 i0 : ℂ) / ((2 * m0 : ℕ) : ℂ))) = 0 := by
        ring
      rw [hexp, Complex.exp_zero, mul_one]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [hcalc] at hdiag
  have h2m0_ne : ((2 * m0 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : 2 * m0 ≠ 0)
  have hmul : ((2 * n0 : ℕ) : ℂ) = ((2 * m0 : ℕ) : ℂ) := by
    calc
      ((2 * n0 : ℕ) : ℂ) = ((2 * m0 : ℕ) : ℂ) * (((2 * m0 : ℕ) : ℂ)⁻¹ * ((2 * n0 : ℕ) : ℂ)) := by
        field_simp [h2m0_ne]
      _ = ((2 * m0 : ℕ) : ℂ) * 1 := by rw [hdiag]
      _ = ((2 * m0 : ℕ) : ℂ) := mul_one _
  have hnat : 2 * n0 = 2 * m0 := Nat.cast_injective hmul
  omega

/-- Under strict truncation `n0 < m0` (`0 < m0`), exact recovery via `idftMatrix m0 n0` fails on
some input signal. -/
theorem exists_idftMatrix_mulVec_dftMatrix_mulVec_ne {m0 n0 : ℕ} (hm0 : 0 < m0) (hnm : n0 < m0) :
    ∃ f : Fin (2 * m0) → ℂ, idftMatrix m0 n0 *ᵥ (dftMatrix m0 n0 *ᵥ f) ≠ f := by
  by_contra hAll
  push Not at hAll
  apply idftMatrix_mul_dftMatrix_ne_one hm0 hnm
  ext j i
  have hj := congrFun (hAll (Pi.single i 1)) j
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single] at hj
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hj

end OrthogonalityAndInversion

section ZModBridge

/-- Forward action of `dftMatrix m0 m0` coincides with Mathlib's `ZMod.dft` under
`centeredIdxZModEquiv m0`. -/
theorem dftMatrix_mulVec_eq_zmodDft (m0 : ℕ) [NeZero (2 * m0)]
    (f : Fin (2 * m0) → ℂ) (k : Fin (2 * m0)) :
    (dftMatrix m0 m0 *ᵥ f) k =
      ZMod.dft (f ∘ (centeredIdxZModEquiv m0).symm) (centeredIdxZModEquiv m0 k) := by
  rw [dftMatrix_mulVec_apply, ZMod.dft_apply]
  refine Fintype.sum_equiv (centeredIdxZModEquiv m0) _ _ fun j ↦ ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, smul_eq_mul]
  congr 1
  rw [centeredIdxZModEquiv_apply, centeredIdxZModEquiv_apply]
  have hcast : -((centeredIdx m0 j : ZMod (2 * m0)) * (centeredIdx m0 k : ZMod (2 * m0))) =
      ((-(centeredIdx m0 k * centeredIdx m0 j) : ℤ) : ZMod (2 * m0)) := by
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Action of `idftMatrix m0 m0` coincides with Mathlib's `ZMod.dft.symm` under
`centeredIdxZModEquiv m0`. -/
theorem idftMatrix_mulVec_eq_zmodInvDFT (m0 : ℕ) [NeZero (2 * m0)]
    (h : Fin (2 * m0) → ℂ) (j : Fin (2 * m0)) :
    (idftMatrix m0 m0 *ᵥ h) j =
      ZMod.dft.symm (h ∘ (centeredIdxZModEquiv m0).symm) (centeredIdxZModEquiv m0 j) := by
  rw [idftMatrix_mulVec_apply, ZMod.invDFT_apply]
  simp only [smul_eq_mul]
  congr 1
  refine Fintype.sum_equiv (centeredIdxZModEquiv m0) _ _ fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  rw [centeredIdxZModEquiv_apply, centeredIdxZModEquiv_apply]
  have hcast : (centeredIdx m0 k : ZMod (2 * m0)) * (centeredIdx m0 j : ZMod (2 * m0)) =
      ((centeredIdx m0 k * centeredIdx m0 j : ℤ) : ZMod (2 * m0)) := by
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

end ZModBridge

section SanityWitnesses

/-- Concrete `[Nontrivial]` `2 × 2` sanity witness for `m0 = 1, n0 = 1`: exact entries of
`dftMatrix 1 1`. -/
theorem dftMatrix_one_one_entries :
    dftMatrix 1 1 0 0 = -1 ∧ dftMatrix 1 1 0 1 = 1 ∧
      dftMatrix 1 1 1 0 = 1 ∧ dftMatrix 1 1 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dftMatrix_apply]
    have hexp : -2 * Real.pi * Complex.I *
        ((centeredIdx 1 0 : ℂ) * ((centeredIdx 1 0 : ℂ) / ((2 * 1 : ℕ) : ℂ))) =
        -(Real.pi * Complex.I) := by
      simp only [centeredIdx_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_sub,
        Int.cast_neg, Int.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  · simp [dftMatrix_apply, centeredIdx_apply]
  · simp [dftMatrix_apply, centeredIdx_apply]
  · simp [dftMatrix_apply, centeredIdx_apply]

/-- Concrete `[Nontrivial]` `2 × 2` sanity witness (`m0 = 1, n0 = 1`): `Fin (2 * 1)` is
nontrivial, `dftMatrix 1 1 ≠ 1`, `dftMatrix 1 1 * idftMatrix 1 1 = 1`, and
`idftMatrix 1 1 * dftMatrix 1 1 = 1`. -/
theorem dftMatrix_one_one_mul_idftMatrix_one_one :
    Nontrivial (Fin (2 * 1)) ∧ dftMatrix 1 1 ≠ 1 ∧
      dftMatrix 1 1 * idftMatrix 1 1 = 1 ∧ idftMatrix 1 1 * dftMatrix 1 1 = 1 := by
  refine ⟨inferInstance, ?_, dftMatrix_mul_idftMatrix_eq_one le_rfl one_pos,
    idftMatrix_mul_dftMatrix_eq_one one_pos⟩
  intro h1
  have h00 : dftMatrix 1 1 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := congrFun (congrFun h1 0) 0
  rw [dftMatrix_one_one_entries.1, Matrix.one_apply_eq] at h00
  norm_num at h00

/-- Concrete `2 × 2` transform and inverse transform witness on `![1, 3]`. -/
theorem dftMatrix_one_one_mulVec_witness :
    dftMatrix 1 1 *ᵥ ![1, 3] = ![2, 4] ∧ idftMatrix 1 1 *ᵥ ![2, 4] = ![1, 3] := by
  have hent := dftMatrix_one_one_entries
  refine ⟨?_, ?_⟩
  · ext k
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    fin_cases k
    · change dftMatrix 1 1 0 0 * 1 + dftMatrix 1 1 0 1 * 3 = 2
      rw [hent.1, hent.2.1]
      norm_num
    · change dftMatrix 1 1 1 0 * 1 + dftMatrix 1 1 1 1 * 3 = 4
      rw [hent.2.2.1, hent.2.2.2]
      norm_num
  · ext j
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    fin_cases j
    · change idftMatrix 1 1 0 0 * 2 + idftMatrix 1 1 0 1 * 4 = 1
      rw [idftMatrix_apply, idftMatrix_apply]
      have h00 : Complex.exp (2 * Real.pi * Complex.I *
          ((centeredIdx 1 0 : ℂ) * ((centeredIdx 1 0 : ℂ) / ((2 * 1 : ℕ) : ℂ)))) = -1 := by
        have h : 2 * Real.pi * Complex.I *
            ((centeredIdx 1 0 : ℂ) * ((centeredIdx 1 0 : ℂ) / ((2 * 1 : ℕ) : ℂ))) =
            Real.pi * Complex.I := by
          simp only [centeredIdx_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_sub,
            Int.cast_neg, Int.cast_one, Nat.cast_mul, Nat.cast_ofNat]
          ring
        rw [h, Complex.exp_pi_mul_I]
      have h01 : Complex.exp (2 * Real.pi * Complex.I *
          ((centeredIdx 1 1 : ℂ) * ((centeredIdx 1 0 : ℂ) / ((2 * 1 : ℕ) : ℂ)))) = 1 := by
        simp [centeredIdx_apply]
      rw [h00, h01]
      norm_num
    · change idftMatrix 1 1 1 0 * 2 + idftMatrix 1 1 1 1 * 4 = 3
      rw [idftMatrix_apply, idftMatrix_apply]
      simp [centeredIdx_apply]
      norm_num

/-- Concrete `2 × 2` non-equispaced witness (`n0 = 1`, `M = 2`, `x = ![0, 1 / 2]`) showing that
`A * Aᴴ ≠ M • 1` for non-equidistant time nodes. -/
theorem ndftTypeIMatrix_nonEquispaced_mul_conjTranspose_ne :
    let A := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 2]
    A * Aᴴ ≠ ((2 : ℕ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro A hEq
  have h01 := congrFun (congrFun hEq 0) 1
  simp only [A, Matrix.mul_apply, Fin.sum_univ_two, ndftTypeIMatrix_apply,
    ndftTypeIMatrix_conjTranspose_apply, centeredIdx_apply, Matrix.smul_apply] at h01
  norm_num at h01
  have hpi : 2 * Real.pi * Complex.I * (1 / 4 : ℂ) = Real.pi / 2 * Complex.I := by ring
  rw [hpi, Complex.exp_pi_div_two_mul_I] at h01
  have him := congrArg Complex.im h01
  simp at him

/-- Concrete rectangular `2 × 4` witness (`m0 = 2, n0 = 1`): `dftMatrix 2 1` is right-inverted
by `idftMatrix 2 1`, while strict truncation fails left-inversion. -/
theorem dftMatrix_two_one_truncation_witness :
    dftMatrix 2 1 * idftMatrix 2 1 = 1 ∧ idftMatrix 2 1 * dftMatrix 2 1 ≠ 1 :=
  ⟨dftMatrix_mul_idftMatrix_eq_one (by decide) (by decide),
    idftMatrix_mul_dftMatrix_ne_one (by decide) (by decide)⟩

end SanityWitnesses

end Papers.arxiv_2310_15310
