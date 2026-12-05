module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arne Bouillon, Giovanni Samaey, and Karl Meerbergen, "On Generalized Preconditioners for
Time-Parallel Parabolic Optimal Control", arXiv:2302.06406v2, https://arxiv.org/abs/2302.06406v2
(published in SIAM J. Sci. Comput., 2024, https://doi.org/10.1137/23m1553194). Original paper
copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2302_06406.TrackingSystem

/-!
# Circulant State-Adjoint Decoupling and Parallel Inversion for Self-Adjoint Tracking

This module formalizes the `W H W⁻¹` state-adjoint decoupling of the standard circulant (`α = 1`)
tracking preconditioner for self-adjoint spatial operators `K`, proving unconditional invertibility
of all `2n` decoupled `m × m` shifted spatial systems `h_{l,l} I + τ K`, invertibility of the
circulant tracking preconditioner `trackingPrecond n m τ γ 1 K`, and the explicit five-stage
parallel FFT/block-solve vector inversion procedure.

## Main declarations

- **Decoupling factors (`r = 1`, `α = 1`)**: `trackingCirculantS`, `trackingCirculantW`,
  `trackingCirculantH₁`, `trackingCirculantH₂`, `trackingCirculantH`, `trackingCirculantV`,
  `isUnit_trackingCirculantW`, `fromBlocks_circulantEigvals_eq_conj_trackingCirculantW`.
- **Decoupled spatial blocks & unconditional invertibility**: `trackingCirculantBlock`,
  `im_trackingCirculantH_inl`, `im_trackingCirculantH_inr`, `im_trackingCirculantH_diag_ne_zero`,
  `isUnit_trackingCirculantBlock`, `trackingCirculantPencil_eq_blockDiagLeft`,
  `isUnit_trackingCirculantPencil`, `isUnit_trackingPrecond_one`,
  `trackingPrecond_one_inv_eq_kronecker_conj`.
- **Parallel five-stage circulant vector solve**: `trackingCirculantSolve`,
  `trackingPrecond_one_inv_mulVec_eq`, `trackingPrecond_one_mulVec_eq_iff`.

## Source correspondence

Corresponds to `arXiv:2302.06406v2`:
- Section 2.1 (`src/pd-track/existing.tex`):
  circulant `W H W⁻¹` state-adjoint decoupling, shifted spatial block invertibility for Hermitian
  `K`, and parallel multi-stage solve for `trackingPrecond n m τ γ 1 K`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2302_06406

/-! ### Circulant state-adjoint symbol diagonalization (`W H W⁻¹`) -/

/-- Off-diagonal purely imaginary decoupling entries `s_k = ((√(b_k² + c²) - b_k) / c) * I`. -/
noncomputable def trackingCirculantS (n : ℕ) (τ γ : ℝ) (k : Fin n) : ℂ :=
  ((((Real.sqrt ((alphaCirculantEigvals n 1 k).im ^ 2 + (τ / Real.sqrt γ) ^ 2) -
    (alphaCirculantEigvals n 1 k).im) / (τ / Real.sqrt γ) : ℝ) : ℂ)) * Complex.I

/-- Unfolding identity for `trackingCirculantS`. -/
theorem trackingCirculantS_def (n : ℕ) (τ γ : ℝ) (k : Fin n) :
    trackingCirculantS n τ γ k =
      ((((Real.sqrt ((alphaCirculantEigvals n 1 k).im ^ 2 + (τ / Real.sqrt γ) ^ 2) -
        (alphaCirculantEigvals n 1 k).im) / (τ / Real.sqrt γ) : ℝ) : ℂ)) * Complex.I := by rfl

/-- The `2n × 2n` state-adjoint decoupling block matrix `W = [[I_n, diag(s)], [diag(s), I_n]]`. -/
noncomputable def trackingCirculantW (n : ℕ) (τ γ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 (Matrix.diagonal (trackingCirculantS n τ γ))
    (Matrix.diagonal (trackingCirculantS n τ γ)) 1

/-- Unfolding identity for `trackingCirculantW`. -/
theorem trackingCirculantW_def (n : ℕ) (τ γ : ℝ) :
    trackingCirculantW n τ γ = Matrix.fromBlocks 1 (Matrix.diagonal (trackingCirculantS n τ γ))
      (Matrix.diagonal (trackingCirculantS n τ γ)) 1 := by rfl

/-- Top-left diagonal eigenvalue entries `h_{1,k} = Re(d_k(1)) + √(Im(d_k(1))² + (τ/√γ)²) I`. -/
noncomputable def trackingCirculantH₁ (n : ℕ) (τ γ : ℝ) (k : Fin n) : ℂ :=
  ((alphaCirculantEigvals n 1 k).re : ℂ) +
    (Real.sqrt ((alphaCirculantEigvals n 1 k).im ^ 2 + (τ / Real.sqrt γ) ^ 2) : ℂ) * Complex.I

/-- Unfolding identity for `trackingCirculantH₁`. -/
theorem trackingCirculantH₁_def (n : ℕ) (τ γ : ℝ) (k : Fin n) :
    trackingCirculantH₁ n τ γ k = ((alphaCirculantEigvals n 1 k).re : ℂ) +
      (Real.sqrt ((alphaCirculantEigvals n 1 k).im ^ 2 + (τ / Real.sqrt γ) ^ 2) : ℂ) *
        Complex.I := by rfl

/-- Bottom-right diagonal eigenvalue entries `h_{2,k} = Re(d_k(1)) - √(Im(d_k(1))² + (τ/√γ)²) I`. -/
noncomputable def trackingCirculantH₂ (n : ℕ) (τ γ : ℝ) (k : Fin n) : ℂ :=
  ((alphaCirculantEigvals n 1 k).re : ℂ) -
    (Real.sqrt ((alphaCirculantEigvals n 1 k).im ^ 2 + (τ / Real.sqrt γ) ^ 2) : ℂ) * Complex.I

/-- Unfolding identity for `trackingCirculantH₂`. -/
theorem trackingCirculantH₂_def (n : ℕ) (τ γ : ℝ) (k : Fin n) :
    trackingCirculantH₂ n τ γ k = ((alphaCirculantEigvals n 1 k).re : ℂ) -
      (Real.sqrt ((alphaCirculantEigvals n 1 k).im ^ 2 + (τ / Real.sqrt γ) ^ 2) : ℂ) *
        Complex.I := by rfl

/-- Diagonal `2n × 2n` eigenvalue matrix `H = diag(h₁, h₂)` of `[[D, c I], [-c I, Dᴴ]]`. -/
noncomputable def trackingCirculantH (n : ℕ) (τ γ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal (trackingCirculantH₁ n τ γ)) 0
    0 (Matrix.diagonal (trackingCirculantH₂ n τ γ))

/-- Unfolding identity for `trackingCirculantH`. -/
theorem trackingCirculantH_def (n : ℕ) (τ γ : ℝ) :
    trackingCirculantH n τ γ = Matrix.fromBlocks (Matrix.diagonal (trackingCirculantH₁ n τ γ)) 0
      0 (Matrix.diagonal (trackingCirculantH₂ n τ γ)) := by rfl

/-- `trackingCirculantH` equals `Matrix.diagonal` of `Sum.elim h₁ h₂`. -/
theorem trackingCirculantH_eq_diagonal (n : ℕ) (τ γ : ℝ) :
    trackingCirculantH n τ γ =
      Matrix.diagonal (Sum.elim (trackingCirculantH₁ n τ γ) (trackingCirculantH₂ n τ γ)) := by
  ext (i | i) (j | j) <;> simp [trackingCirculantH_def, Matrix.diagonal_apply]

/-- Combined temporal eigenvector matrix `V = diag(F_nᴴ, F_nᴴ) * W` for circulant decoupling. -/
noncomputable def trackingCirculantV (n : ℕ) (τ γ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (Matrix.posDFTMatrix n)ᴴ 0 0 (Matrix.posDFTMatrix n)ᴴ *
    trackingCirculantW n τ γ

/-- Unfolding identity for `trackingCirculantV`. -/
theorem trackingCirculantV_def (n : ℕ) (τ γ : ℝ) :
    trackingCirculantV n τ γ =
      Matrix.fromBlocks (Matrix.posDFTMatrix n)ᴴ 0 0 (Matrix.posDFTMatrix n)ᴴ *
        trackingCirculantW n τ γ := by rfl

/-- The decoupling block matrix `trackingCirculantW n τ γ` is invertible for all `n`, `τ`, `γ`. -/
theorem isUnit_trackingCirculantW (n : ℕ) (τ γ : ℝ) : IsUnit (trackingCirculantW n τ γ) := by
  let t : Fin n → ℝ := fun k ↦
    (Real.sqrt ((alphaCirculantEigvals n 1 k).im ^ 2 + (τ / Real.sqrt γ) ^ 2) -
      (alphaCirculantEigvals n 1 k).im) / (τ / Real.sqrt γ)
  let w : Fin n → ℂ := fun k ↦ (((1 + (t k) ^ 2)⁻¹ : ℝ) : ℂ)
  let ws : Fin n → ℂ := fun k ↦ -w k * trackingCirculantS n τ γ k
  let W_inv := Matrix.fromBlocks (Matrix.diagonal w) (Matrix.diagonal ws)
    (Matrix.diagonal ws) (Matrix.diagonal w)
  suffices hmul : trackingCirculantW n τ γ * W_inv = 1 from (isUnit_of_mul_eq_one_pair hmul).1
  rw [trackingCirculantW_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  have h11 : Matrix.diagonal w +
      Matrix.diagonal (fun k ↦ trackingCirculantS n τ γ k * ws k) = 1 := by
    ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hpos : 1 + t i ^ 2 ≠ 0 := by positivity
      have hposC : (1 : ℂ) + (t i : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos
      change w i + ((t i : ℂ) * Complex.I) * (-w i * ((t i : ℂ) * Complex.I)) = 1
      dsimp only [w]; rw [Complex.ofReal_inv]; push_cast
      field_simp [hposC]; linear_combination -(t i : ℂ) ^ 2 * Complex.I_sq
    · ring
  have hoff (s₁ s₂ : Fin n → ℂ) (hs : ∀ k, s₁ k + s₂ k = 0) :
      Matrix.diagonal s₁ + Matrix.diagonal s₂ = 0 := by
    ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hij; · subst hij; exact hs i
    · ring
  rw [h11, hoff _ _ (fun _ ↦ by dsimp [ws]; ring), hoff _ _ (fun _ ↦ by dsimp [ws]; ring),
    add_comm (Matrix.diagonal _) _, h11, Matrix.fromBlocks_one]

private lemma circulant_two_by_two_intertwine (d : ℂ) (c μ : ℝ) (hc : c ≠ 0)
    (hμ : μ ^ 2 = d.im ^ 2 + c ^ 2) :
    let s : ℂ := ((((μ - d.im) / c : ℝ) : ℂ)) * Complex.I
    d + (c : ℂ) * s = (d.re : ℂ) + (μ : ℂ) * Complex.I ∧
    d * s + (c : ℂ) = s * ((d.re : ℂ) - (μ : ℂ) * Complex.I) ∧
    -(c : ℂ) + star d * s = s * ((d.re : ℂ) + (μ : ℂ) * Complex.I) ∧
    -(c : ℂ) * s + star d = (d.re : ℂ) - (μ : ℂ) * Complex.I := by
  set a := d.re; set b := d.im
  have hd : d = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im d).symm
  have hds : star d = (a : ℂ) - (b : ℂ) * Complex.I := by
    rw [RCLike.star_def, hd, map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal,
      Complex.conj_I]; ring
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hμC : (μ : ℂ) ^ 2 = (b : ℂ) ^ 2 + (c : ℂ) ^ 2 := by exact_mod_cast hμ
  have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
  dsimp only; rw [hds, hd]; push_cast
  refine ⟨by field_simp [hcC]; ring, ?_, ?_, by field_simp [hcC]; ring⟩
  · field_simp [hcC]
    linear_combination (((b : ℂ) + (μ : ℂ)) * ((μ : ℂ) - (b : ℂ))) * hIsq - hμC
  · field_simp [hcC]
    linear_combination (-((b : ℂ) + (μ : ℂ)) * ((μ : ℂ) - (b : ℂ))) * hIsq + hμC

/-- **Explicit `W H W⁻¹` diagonalization of the circulant state-adjoint symbol**: for `τ ≠ 0` and
`0 < γ`, `[[D, c I], [-c I, Dᴴ]] = W * H * W⁻¹` where `D = diagonal (alphaCirculantEigvals n 1)`
and `c = τ / √γ`. -/
theorem fromBlocks_circulantEigvals_eq_conj_trackingCirculantW (n : ℕ) {τ γ : ℝ}
    (hτ : τ ≠ 0) (hγ : 0 < γ) :
    let D := Matrix.diagonal (alphaCirculantEigvals n 1)
    let c : ℂ := ((τ / Real.sqrt γ : ℝ) : ℂ)
    Matrix.fromBlocks D (c • 1) ((-c) • 1) Dᴴ =
      trackingCirculantW n τ γ * trackingCirculantH n τ γ * (trackingCirculantW n τ γ)⁻¹ := by
  intro D c
  have hc_real : τ / Real.sqrt γ ≠ 0 := div_ne_zero hτ (Real.sqrt_pos.mpr hγ).ne'
  have hWU := (trackingCirculantW n τ γ).isUnit_iff_isUnit_det.mp (isUnit_trackingCirculantW n τ γ)
  suffices hinter : Matrix.fromBlocks D (c • 1) ((-c) • 1) Dᴴ * trackingCirculantW n τ γ =
      trackingCirculantW n τ γ * trackingCirculantH n τ γ by
    rw [← hinter, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hWU, Matrix.mul_one]
  have hDh : Dᴴ = Matrix.diagonal (fun k ↦ star (alphaCirculantEigvals n 1 k)) := by
    ext i j; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j; · subst h; simp
    · simp [h, Ne.symm h]
  rw [hDh, trackingCirculantW_def, trackingCirculantH_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [D, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add,
    smul_mul_assoc, Matrix.diagonal_mul_diagonal]
  have hstep (k : Fin n) := circulant_two_by_two_intertwine (alphaCirculantEigvals n 1 k)
    (τ / Real.sqrt γ)
    (Real.sqrt ((alphaCirculantEigvals n 1 k).im ^ 2 + (τ / Real.sqrt γ) ^ 2)) hc_real
    (Real.sq_sqrt (by positivity))
  congr 1 <;> (ext i j; by_cases hij : i = j)
  · subst hij; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
      smul_eq_mul, c, trackingCirculantS_def, trackingCirculantH₁_def]; exact (hstep i).1
  · simp [hij]
  · subst hij; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul, mul_one, c, trackingCirculantS_def,
      trackingCirculantH₂_def]; exact (hstep i).2.1
  · simp [hij]
  · subst hij; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul, mul_one, c, trackingCirculantS_def,
      trackingCirculantH₁_def]; exact (hstep i).2.2.1
  · simp [hij]
  · subst hij; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
      smul_eq_mul, c, trackingCirculantS_def, trackingCirculantH₂_def]; exact (hstep i).2.2.2
  · simp [hij]

/-! ### Decoupled `m × m` spatial blocks and unconditional Hermitian invertibility -/

/-- Decoupled `m × m` shifted spatial system matrix `h_{l,l} I_m + τ K` at decoupled temporal
index `l : Fin n ⊕ Fin n`. -/
noncomputable def trackingCirculantBlock (n m : ℕ) (τ γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ)
    (l : Fin n ⊕ Fin n) : Matrix (Fin m) (Fin m) ℂ :=
  trackingCirculantH n τ γ l l • (1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • K

/-- Unfolding identity for `trackingCirculantBlock`. -/
theorem trackingCirculantBlock_def (n m : ℕ) (τ γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ)
    (l : Fin n ⊕ Fin n) :
    trackingCirculantBlock n m τ γ K l =
      trackingCirculantH n τ γ l l • (1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • K := by rfl

/-- Imaginary part of the top-left entry `trackingCirculantH n τ γ (Sum.inl k) (Sum.inl k)`. -/
@[simp, grind =]
theorem im_trackingCirculantH_inl (n : ℕ) (τ γ : ℝ) (k : Fin n) :
    (trackingCirculantH n τ γ (Sum.inl k) (Sum.inl k)).im =
      Real.sqrt ((alphaCirculantEigvals n 1 k).im ^ 2 + (τ / Real.sqrt γ) ^ 2) := by
  simp [trackingCirculantH_def, trackingCirculantH₁_def]

/-- Imaginary part of the bottom-right entry `trackingCirculantH n τ γ (Sum.inr k) (Sum.inr k)`. -/
@[simp, grind =]
theorem im_trackingCirculantH_inr (n : ℕ) (τ γ : ℝ) (k : Fin n) :
    (trackingCirculantH n τ γ (Sum.inr k) (Sum.inr k)).im =
      -Real.sqrt ((alphaCirculantEigvals n 1 k).im ^ 2 + (τ / Real.sqrt γ) ^ 2) := by
  simp [trackingCirculantH_def, trackingCirculantH₂_def]

/-- For `τ ≠ 0` and `0 < γ`, the top-left diagonal entry `trackingCirculantH n τ γ (Sum.inl k)`
has strictly positive imaginary part. -/
theorem im_trackingCirculantH_inl_pos {n : ℕ} {τ γ : ℝ} (hτ : τ ≠ 0) (hγ : 0 < γ) (k : Fin n) :
    0 < (trackingCirculantH n τ γ (Sum.inl k) (Sum.inl k)).im := by
  have hc_sq : 0 < (τ / Real.sqrt γ) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero hτ (Real.sqrt_pos.mpr hγ).ne')
  rw [im_trackingCirculantH_inl]
  exact Real.sqrt_pos.mpr (by positivity)

/-- For `τ ≠ 0` and `0 < γ`, the bottom-right diagonal entry `trackingCirculantH n τ γ (Sum.inr k)`
has strictly negative imaginary part. -/
theorem im_trackingCirculantH_inr_neg {n : ℕ} {τ γ : ℝ} (hτ : τ ≠ 0) (hγ : 0 < γ) (k : Fin n) :
    (trackingCirculantH n τ γ (Sum.inr k) (Sum.inr k)).im < 0 := by
  have hc_sq : 0 < (τ / Real.sqrt γ) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero hτ (Real.sqrt_pos.mpr hγ).ne')
  rw [im_trackingCirculantH_inr, neg_lt_zero]
  exact Real.sqrt_pos.mpr (by positivity)

/-- For `τ ≠ 0` and `0 < γ`, every diagonal entry `trackingCirculantH n τ γ l l` has nonzero
imaginary part. -/
theorem im_trackingCirculantH_diag_ne_zero {n : ℕ} {τ γ : ℝ} (hτ : τ ≠ 0) (hγ : 0 < γ)
    (l : Fin n ⊕ Fin n) : (trackingCirculantH n τ γ l l).im ≠ 0 := by
  rcases l with k | k
  · exact (im_trackingCirculantH_inl_pos hτ hγ k).ne'
  · exact (im_trackingCirculantH_inr_neg hτ hγ k).ne

/-- Every decoupled `m × m` block `h_{l,l} I_m + τ K` is invertible when `τ ≠ 0`, `0 < γ`, and `K`
is Hermitian, since `τ K` has real eigenvalues while `h_{l,l}` has nonzero imaginary part. -/
theorem isUnit_trackingCirculantBlock {n m : ℕ} {τ γ : ℝ} (hτ : τ ≠ 0) (hγ : 0 < γ)
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) (l : Fin n ⊕ Fin n) :
    IsUnit (trackingCirculantBlock n m τ γ K l) := by
  let U : Matrix (Fin m) (Fin m) ℂ := hK.eigenvectorUnitary
  have hUU : Uᴴ * U = (1 : Matrix (Fin m) (Fin m) ℂ) :=
    Unitary.star_mul_self_of_mem hK.eigenvectorUnitary.2
  obtain ⟨hUh_unit, hU_unit⟩ := isUnit_of_mul_eq_one_pair hUU
  have hUK : Uᴴ * K * U = Matrix.diagonal (fun j : Fin m ↦ (hK.eigenvalues j : ℂ)) := by
    ext i j
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_apply] using congrFun (congrFun hK.conjStarAlgAut_star_eigenvectorUnitary i) j
  have hconj : Uᴴ * trackingCirculantBlock n m τ γ K l * U =
      Matrix.diagonal (fun j : Fin m ↦
        trackingCirculantH n τ γ l l + ((τ * hK.eigenvalues j : ℝ) : ℂ)) := by
    rw [trackingCirculantBlock_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hUU, Matrix.mul_smul, Matrix.smul_mul, hUK]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, Complex.ofReal_mul]
    by_cases hij : i = j <;> simp [hij]
  have hdiag_unit : IsUnit (Matrix.diagonal (fun j : Fin m ↦
      trackingCirculantH n τ γ l l + ((τ * hK.eigenvalues j : ℝ) : ℂ))) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro j _ hj
    have him := congrArg Complex.im hj
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at him
    exact im_trackingCirculantH_diag_ne_zero hτ hγ l him
  rw [← hconj, IsUnit.mul_iff, and_iff_left hU_unit, IsUnit.mul_iff,
    and_iff_right hUh_unit] at hdiag_unit
  exact hdiag_unit

/-- The Kronecker pencil `H ⊗ₖ I_m + τ • (I_{2n} ⊗ₖ K)` equals `Matrix.blockDiagLeft` of the `2n`
decoupled `m × m` blocks `trackingCirculantBlock n m τ γ K`. -/
theorem trackingCirculantPencil_eq_blockDiagLeft (n m : ℕ) (τ γ : ℝ)
    (K : Matrix (Fin m) (Fin m) ℂ) :
    trackingCirculantH n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
      (τ : ℂ) • ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ⊗ₖ K) =
    Matrix.blockDiagLeft (trackingCirculantBlock n m τ γ K) := by
  ext ⟨l, j⟩ ⟨l', j'⟩
  rw [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.blockDiagLeft_apply, trackingCirculantBlock_def, trackingCirculantH_eq_diagonal]
  by_cases hl : l = l'
  · subst hl; simp
  · simp [hl]

/-- For `τ ≠ 0`, `0 < γ`, and Hermitian `K`, the decoupled Kronecker pencil
`H ⊗ₖ I_m + τ • (I_{2n} ⊗ₖ K)` is invertible. -/
theorem isUnit_trackingCirculantPencil {n m : ℕ} {τ γ : ℝ} (hτ : τ ≠ 0) (hγ : 0 < γ)
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) :
    IsUnit (trackingCirculantH n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
      (τ : ℂ) • ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ⊗ₖ K)) := by
  rw [trackingCirculantPencil_eq_blockDiagLeft, Matrix.isUnit_blockDiagLeft_iff]
  exact isUnit_trackingCirculantBlock hτ hγ hK

private lemma reindex_sumProdDistrib_kronecker {n m : ℕ}
    (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.reindex (Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m))
        (Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m))
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ⊗ₖ B) =
      Matrix.fromBlocks (A₁₁ ⊗ₖ B) (A₁₂ ⊗ₖ B) (A₂₁ ⊗ₖ B) (A₂₂ ⊗ₖ B) := by
  ext (⟨i, j⟩ | ⟨i, j⟩) (⟨i', j'⟩ | ⟨i', j'⟩) <;> rfl

private lemma conj_inv_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q M P : Matrix ι ι ℂ} (hQP : Q * P = 1) : (Q * M * P)⁻¹ = Q * M⁻¹ * P := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (mul_eq_one_comm.mp hQP),
    Matrix.inv_eq_right_inv hQP, Matrix.mul_assoc]

private lemma fromBlocks_posDFTMatrix_conjTranspose_mul_self (n : ℕ) [NeZero n] :
    Matrix.fromBlocks (Matrix.posDFTMatrix n)ᴴ 0 0 (Matrix.posDFTMatrix n)ᴴ *
      Matrix.fromBlocks (Matrix.posDFTMatrix n) 0 0 (Matrix.posDFTMatrix n) = 1 := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.fromBlocks_one]

private lemma trackingCirculantV_mul_inv (n : ℕ) [NeZero n] (τ γ : ℝ) :
    trackingCirculantV n τ γ * (trackingCirculantV n τ γ)⁻¹ = 1 := by
  have hV_unit : IsUnit (trackingCirculantV n τ γ) :=
    (isUnit_of_mul_eq_one_pair (fromBlocks_posDFTMatrix_conjTranspose_mul_self n)).1.mul
      (isUnit_trackingCirculantW n τ γ)
  exact Matrix.mul_nonsing_inv _ ((trackingCirculantV n τ γ).isUnit_iff_isUnit_det.mp hV_unit)

private lemma isUnit_trackingCirculantV_kronecker {n m : ℕ} [NeZero n] (τ γ : ℝ) :
    (trackingCirculantV n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      ((trackingCirculantV n τ γ)⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, trackingCirculantV_mul_inv n τ γ, Matrix.mul_one,
    Matrix.one_kronecker_one]

private lemma trackingPrecond_one_eq_reindex_kronecker_conj {n m : ℕ} [NeZero n] {τ γ : ℝ}
    (hτ : τ ≠ 0) (hγ : 0 < γ) {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) :
    trackingPrecond n m τ γ 1 K =
      Matrix.reindex (Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m))
        (Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m))
        ((trackingCirculantV n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
          (trackingCirculantH n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
            (τ : ℂ) • ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ⊗ₖ K)) *
          ((trackingCirculantV n τ γ)⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) := by
  let e := Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m)
  let F₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (Matrix.posDFTMatrix n)ᴴ 0 0 (Matrix.posDFTMatrix n)ᴴ
  let F₂_inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (Matrix.posDFTMatrix n) 0 0 (Matrix.posDFTMatrix n)
  have hF₂ : F₂ * F₂_inv = 1 := fromBlocks_posDFTMatrix_conjTranspose_mul_self n
  have hVV : trackingCirculantV n τ γ * (trackingCirculantV n τ γ)⁻¹ = 1 :=
    trackingCirculantV_mul_inv n τ γ
  let D := Matrix.diagonal (alphaCirculantEigvals n 1)
  let c : ℂ := ((τ / Real.sqrt γ : ℝ) : ℂ)
  have hC1 : alphaCirculantC n 1 = (Matrix.posDFTMatrix n)ᴴ * D * Matrix.posDFTMatrix n := by
    simpa [gammaDiag_one, D] using alphaCirculantC_diagonalization (n := n) (r := 1) (α := 1)
      one_ne_zero (one_pow n)
  have hC1h : (alphaCirculantC n 1)ᴴ = (Matrix.posDFTMatrix n)ᴴ * Dᴴ * Matrix.posDFTMatrix n := by
    rw [hC1]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hMD : Matrix.fromBlocks (alphaCirculantC n 1) (c • 1) ((-c) • 1) (alphaCirculantC n 1)ᴴ =
      trackingCirculantV n τ γ * trackingCirculantH n τ γ * (trackingCirculantV n τ γ)⁻¹ := by
    have hF_conj : Matrix.fromBlocks (alphaCirculantC n 1) (c • 1) ((-c) • 1)
        (alphaCirculantC n 1)ᴴ = F₂ * Matrix.fromBlocks D (c • 1) ((-c) • 1) Dᴴ * F₂_inv := by
      rw [hC1h, hC1]; dsimp only [F₂, F₂_inv]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add, mul_smul_comm,
        Matrix.mul_one, smul_mul_assoc, Matrix.posDFTMatrix_conjTranspose_mul_self,
        Matrix.mul_assoc]
    rw [hF_conj, fromBlocks_circulantEigvals_eq_conj_trackingCirculantW n hτ hγ,
      trackingCirculantV_def, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hF₂]
    dsimp only [F₂]; simp only [Matrix.mul_assoc]
  have hmid : (trackingCirculantV n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      (trackingCirculantH n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
        (τ : ℂ) • ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ⊗ₖ K)) *
      ((trackingCirculantV n τ γ)⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      Matrix.fromBlocks (alphaCirculantC n 1) (c • 1) ((-c) • 1) (alphaCirculantC n 1)ᴴ ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ) +
        (τ : ℂ) • ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ⊗ₖ K) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← hMD, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, hVV]
  rw [hmid, ← Matrix.coe_reindexAlgEquiv ℂ ℂ e, map_add, map_smul, Matrix.coe_reindexAlgEquiv,
    reindex_sumProdDistrib_kronecker, ← Matrix.fromBlocks_one, reindex_sumProdDistrib_kronecker,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add, trackingPrecond_def, hK.eq]
  congr 1 <;> simp [c, -neg_smul, Matrix.smul_kronecker]

/-- **Unconditional invertibility of the circulant tracking preconditioner (`α = 1`)**: when
`n ≠ 0`, `τ ≠ 0`, `0 < γ`, and `K` is Hermitian, `trackingPrecond n m τ γ 1 K` is invertible. -/
theorem isUnit_trackingPrecond_one {n m : ℕ} [NeZero n] {τ γ : ℝ}
    (hτ : τ ≠ 0) (hγ : 0 < γ) {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) :
    IsUnit (trackingPrecond n m τ γ 1 K) := by
  obtain ⟨hVQ, hVP⟩ :=
    isUnit_of_mul_eq_one_pair (isUnit_trackingCirculantV_kronecker (n := n) (m := m) τ γ)
  rw [trackingPrecond_one_eq_reindex_kronecker_conj hτ hγ hK, Matrix.reindex_apply,
    Matrix.isUnit_submatrix_equiv]
  exact (hVQ.mul (isUnit_trackingCirculantPencil hτ hγ hK)).mul hVP

/-- **Kronecker inverse identity for the circulant tracking preconditioner (`α = 1`)**:
when `n ≠ 0`, `τ ≠ 0`, `0 < γ`, and `K` is Hermitian, `(trackingPrecond n m τ γ 1 K)⁻¹` equals
`(V ⊗ₖ I_m) (H ⊗ₖ I_m + τ (I ⊗ₖ K))⁻¹ (V⁻¹ ⊗ₖ I_m)` up to `(Fin n ⊕ Fin n) × Fin m` reindexing. -/
theorem trackingPrecond_one_inv_eq_kronecker_conj {n m : ℕ} [NeZero n] {τ γ : ℝ}
    (hτ : τ ≠ 0) (hγ : 0 < γ) {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) :
    (trackingPrecond n m τ γ 1 K)⁻¹ =
      Matrix.reindex (Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m))
        (Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m))
        ((trackingCirculantV n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
          (trackingCirculantH n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
            (τ : ℂ) • ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ⊗ₖ K))⁻¹ *
          ((trackingCirculantV n τ γ)⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) := by
  rw [trackingPrecond_one_eq_reindex_kronecker_conj hτ hγ hK, Matrix.inv_reindex,
    conj_inv_of_mul_eq_one (isUnit_trackingCirculantV_kronecker τ γ)]

/-! ### Parallel five-stage circulant vector solve -/

/-- Five-stage parallel FFT and decoupled spatial-block solve operator computing
`(trackingPrecond n m τ γ 1 K)⁻¹ *ᵥ Sum.elim v w` for Hermitian `K`. -/
noncomputable def trackingCirculantSolve (n m : ℕ) (τ γ : ℝ)
    (K : Matrix (Fin m) (Fin m) ℂ) (v w : Fin n × Fin m → ℂ) :
    (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℂ :=
  let e := Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m)
  let r₁ := (Matrix.posDFTMatrix n ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v
  let s₁ := (Matrix.posDFTMatrix n ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ w
  let q₂ := ((trackingCirculantW n τ γ)⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
    (Sum.elim r₁ s₁ ∘ e)
  let q₃ := Matrix.blockDiagLeft (fun l ↦ (trackingCirculantBlock n m τ γ K l)⁻¹) *ᵥ q₂
  let q₄ := (trackingCirculantW n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ q₃
  Sum.elim
    (((Matrix.posDFTMatrix n)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
      fun p ↦ q₄ (Sum.inl p.1, p.2))
    (((Matrix.posDFTMatrix n)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
      fun p ↦ q₄ (Sum.inr p.1, p.2))

/-- Unfolding identity for `trackingCirculantSolve`. -/
theorem trackingCirculantSolve_def (n m : ℕ) (τ γ : ℝ)
    (K : Matrix (Fin m) (Fin m) ℂ) (v w : Fin n × Fin m → ℂ) :
    trackingCirculantSolve n m τ γ K v w =
      let e := Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m)
      let r₁ := (Matrix.posDFTMatrix n ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v
      let s₁ := (Matrix.posDFTMatrix n ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ w
      let q₂ := ((trackingCirculantW n τ γ)⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
        (Sum.elim r₁ s₁ ∘ e)
      let q₃ := Matrix.blockDiagLeft (fun l ↦ (trackingCirculantBlock n m τ γ K l)⁻¹) *ᵥ q₂
      let q₄ := (trackingCirculantW n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ q₃
      Sum.elim
        (((Matrix.posDFTMatrix n)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
          fun p ↦ q₄ (Sum.inl p.1, p.2))
        (((Matrix.posDFTMatrix n)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
          fun p ↦ q₄ (Sum.inr p.1, p.2)) := by rfl

private lemma reindex_mulVec_circ {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (B : Matrix α α ℂ) (u : β → ℂ) :
    Matrix.reindex e e B *ᵥ u = fun y ↦ (B *ᵥ (u ∘ e)) (e.symm y) := by
  ext y
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv e.symm _ _ fun z ↦ by simp

/-- **Parallel circulant vector inversion**: for `n ≠ 0`, `τ ≠ 0`, `0 < γ`, and Hermitian `K`,
applying `(trackingPrecond n m τ γ 1 K)⁻¹` to `Sum.elim v w` equals
`trackingCirculantSolve n m τ γ K v w`. -/
theorem trackingPrecond_one_inv_mulVec_eq {n m : ℕ} [NeZero n] {τ γ : ℝ}
    (hτ : τ ≠ 0) (hγ : 0 < γ) {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (v w : Fin n × Fin m → ℂ) :
    (trackingPrecond n m τ γ 1 K)⁻¹ *ᵥ Sum.elim v w =
      trackingCirculantSolve n m τ γ K v w := by
  rw [trackingPrecond_one_inv_eq_kronecker_conj hτ hγ hK, trackingCirculantSolve_def]
  dsimp only
  set e := Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m)
  set F₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (Matrix.posDFTMatrix n)ᴴ 0 0 (Matrix.posDFTMatrix n)ᴴ
  set F₂_inv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (Matrix.posDFTMatrix n) 0 0 (Matrix.posDFTMatrix n)
  have hF₂ : F₂ * F₂_inv = 1 := fromBlocks_posDFTMatrix_conjTranspose_mul_self n
  have hV_kron : trackingCirculantV n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) =
      (F₂ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        (trackingCirculantW n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    rw [trackingCirculantV_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hVinv_kron : (trackingCirculantV n τ γ)⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) =
      ((trackingCirculantW n τ γ)⁻¹ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        (F₂_inv ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    rw [trackingCirculantV_def, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hF₂,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hpencil_inv :
      (trackingCirculantH n τ γ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
        (τ : ℂ) • ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ⊗ₖ K))⁻¹ =
      Matrix.blockDiagLeft (fun l ↦ (trackingCirculantBlock n m τ γ K l)⁻¹) := by
    rw [trackingCirculantPencil_eq_blockDiagLeft,
      Matrix.inv_blockDiagLeft (isUnit_trackingCirculantBlock hτ hγ hK)]
  have hstep3 : (F₂_inv ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ (Sum.elim v w ∘ e) =
      Sum.elim ((Matrix.posDFTMatrix n ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v)
        ((Matrix.posDFTMatrix n ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ w) ∘ e := by
    have hre := congrArg (· *ᵥ Sum.elim v w)
      (reindex_sumProdDistrib_kronecker (Matrix.posDFTMatrix n) 0 0 (Matrix.posDFTMatrix n)
        (1 : Matrix (Fin m) (Fin m) ℂ))
    change Matrix.reindex e e (F₂_inv ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Sum.elim v w = _ at hre
    rw [reindex_mulVec_circ] at hre
    simp only [Matrix.zero_kronecker, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add] at hre
    ext x; simpa using congrFun hre (e x)
  have hstep7 (q₄ : (Fin n ⊕ Fin n) × Fin m → ℂ) :
      (fun y ↦ ((F₂ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ q₄) (e.symm y)) =
      Sum.elim
        (((Matrix.posDFTMatrix n)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
          fun p ↦ q₄ (Sum.inl p.1, p.2))
        (((Matrix.posDFTMatrix n)ᴴ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
          fun p ↦ q₄ (Sum.inr p.1, p.2)) := by
    have hre := congrArg (· *ᵥ (q₄ ∘ e.symm))
      (reindex_sumProdDistrib_kronecker (Matrix.posDFTMatrix n)ᴴ 0 0 (Matrix.posDFTMatrix n)ᴴ
        (1 : Matrix (Fin m) (Fin m) ℂ))
    change Matrix.reindex e e (F₂ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ (q₄ ∘ e.symm) = _ at hre
    rw [reindex_mulVec_circ, show (q₄ ∘ e.symm) ∘ e = q₄ by ext; simp] at hre
    simp only [Matrix.zero_kronecker, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
      zero_add] at hre
    exact hre
  rw [reindex_mulVec_circ, hV_kron, hVinv_kron, hpencil_inv]
  simp only [← Matrix.mulVec_mulVec]
  rw [hstep3, hstep7]

/-- Exact linear-system equivalence for `trackingCirculantSolve` without block-invertibility
assumptions when `n ≠ 0`, `τ ≠ 0`, `0 < γ`, and `K` is Hermitian. -/
theorem trackingPrecond_one_mulVec_eq_iff {n m : ℕ} [NeZero n] {τ γ : ℝ}
    (hτ : τ ≠ 0) (hγ : 0 < γ) {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (x z v w : Fin n × Fin m → ℂ) :
    trackingPrecond n m τ γ 1 K *ᵥ Sum.elim x z = Sum.elim v w ↔
      Sum.elim x z = trackingCirculantSolve n m τ γ K v w := by
  have hP := ((trackingPrecond n m τ γ 1 K).isUnit_iff_isUnit_det).mp
    (isUnit_trackingPrecond_one hτ hγ hK)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv := congrArg ((trackingPrecond n m τ γ 1 K)⁻¹ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec,
      trackingPrecond_one_inv_mulVec_eq hτ hγ hK] at hinv
  · rw [h, ← trackingPrecond_one_inv_mulVec_eq hτ hγ hK, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hP, Matrix.one_mulVec]

end Papers.arxiv_2302_06406
