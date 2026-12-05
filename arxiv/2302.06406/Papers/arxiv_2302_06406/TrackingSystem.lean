module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arne Bouillon, Giovanni Samaey, and Karl Meerbergen, "On Generalized Preconditioners for
Time-Parallel Parabolic Optimal Control", arXiv:2302.06406, https://arxiv.org/abs/2302.06406
(published in SIAM J. Sci. Comput., 2024, https://doi.org/10.1137/23m1553194). Original paper
copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_06406/README.md. -/

public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Tracking Optimality Systems, Alpha-Circulant Preconditioners, and Spatial-Mode Reduction

This module formalizes the continuous space-discretized tracking optimality boundary value problem,
the implicit-Euler all-at-once tracking linear systems, radial DFT diagonalization of
alpha-circulant time-stepping matrices, the generalized parallel frequency-decoupled preconditioner
solve, and the unitary spatial-mode block-diagonalization for parabolic tracking optimal control.

## Main declarations

- **Continuous BVP**: `IsTrackingBVPSolution`, `isTrackingBVPSolution_iff`,
  `adjoint_control_rhs_eq_iff`, `isTrackingBVPSolution_iff_of_adjoint_eq`.
- **Time-stepping & radial DFT**: `implicitEulerB`, `alphaCirculantC`, `bottomRightE`, `gammaDiag`,
  `alphaCirculantEigvals`, `alphaCirculantC_zero`,
  `alphaCirculantC_mul_conjTranspose_eq_conjTranspose_mul`,
  `alphaCirculantC_two_mul_conjTranspose_ne_conjTranspose_mul`,
  `gammaDiag_inv_eq_conjTranspose_iff`, `gammaDiag_inv_eq_conjTranspose_iff_norm_pow_eq_one`,
  `posDFTMatrix_mul_gammaDiag_left_inv`, `alphaCirculantC_diagonalization`,
  `alphaCirculantEigvals_eq_sqrt_mul_posDFTMatrix`,
  `alphaCirculantC_conjTranspose_diagonalization_gen`,
  `alphaCirculantC_conjTranspose_diagonalization`, `isUnit_of_mul_eq_one_pair`,
  `isUnit_smul_of_ne_zero`, `kronecker_pencil_conj_eq`,
  `one_kronecker_mulVec_apply`, `implicitEulerB_kronecker_one_mulVec_apply`,
  `transpose_implicitEulerB_kronecker_one_mulVec_apply`.
- **Tracking AAO & parallel inversion**: `trackingAAO`, `trackingRescaledAAO`,
  `trackingAAO_rescaling_equiv`, `trackingRHS₁`, `trackingRHS₁_def`, `trackingRHS₂`,
  `trackingRHS₂_def`, `trackingAAO_mulVec_eq_rhs_iff`, `trackingPrecond`, `trackingPrecondFreq`,
  `trackingPrecondFreqBlock`, `trackingPrecond_diagonalization`,
  `reindex_trackingPrecondFreq_eq_blockDiagLeft`, `isUnit_trackingPrecond_iff_forall_freqBlock`,
  `trackingPrecond_inv_eq`, `trackingPrecondSolve`, `trackingPrecond_inv_mulVec_eq`,
  `trackingPrecond_mulVec_eq_iff`.
- **Spatial-mode reduction**: `modeIndexEquiv`, `spatialModeUnitary`,
  `reindex_spatialModeUnitary_conj_kronecker`, `spectrum_eq_of_reindex_conj_eq_blockDiagLeft`,
  `exists_diagonalization_of_reindex_conj_eq_blockDiagLeft`,
  `reindex_conj_inv_mul_eq_blockDiagLeft`, `mode_shift_smul_eq`, `trackingScalarPrecond`,
  `trackingScalarAAO`, `isUnit_trackingPrecond_of_isHermitian`,
  `reindex_conj_trackingPrecond_inv_mul_eq_blockDiagLeft`,
  `spectrum_trackingPrecond_inv_mul_eq_iUnion`, `exists_diagonalization_trackingPrecond_inv_mul`.

## Source correspondence

Corresponds to `arXiv:2302.06406`:
- `src/intro/intro.tex`: continuous tracking BVP.
- `src/pd-track/existing.tex`:
  tracking AAO, rescaling, and circulant preconditioner.
- `src/pd-track/alpha.tex`:
  alpha-circulant radial DFT diagonalization and unit-circle simultaneous diagonalizability.
- `src/pd-track/gen.tex`: generalized parallel frequency solve.
- `src/pd-track/anal.tex`: unitary spatial-mode block-diagonalization.

## Formalization Notes

None.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2302_06406

/-! ### Continuous tracking BVP, time-stepping matrices, and radial DFT -/

/-- Solution predicate for the continuous space-discretized linear-quadratic tracking optimality
boundary value problem on `[0, T]` with control weight `γ`, spatial operator `K`, initial state
`yInit`, desired trajectory `yDesired`, state `y`, and adjoint state `lam = -γ u`. -/
def IsTrackingBVPSolution {m : ℕ} (γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ)
    (yInit : Fin m → ℂ) (yDesired : ℝ → Fin m → ℂ) (T : ℝ)
    (y lam : ℝ → Fin m → ℂ) : Prop :=
  y 0 = yInit ∧ lam T = 0 ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivAt y (-(K *ᵥ y t) - ((γ : ℂ)⁻¹) • lam t) t ∧
      HasDerivAt lam (Kᴴ *ᵥ lam t + yDesired t - y t) t
theorem isTrackingBVPSolution_iff {m : ℕ} (γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ)
    (yInit : Fin m → ℂ) (yDesired : ℝ → Fin m → ℂ) (T : ℝ)
    (y lam : ℝ → Fin m → ℂ) :
    IsTrackingBVPSolution γ K yInit yDesired T y lam ↔
      y 0 = yInit ∧ lam T = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt y (-(K *ᵥ y t) - ((γ : ℂ)⁻¹) • lam t) t ∧
          HasDerivAt lam (Kᴴ *ᵥ lam t + yDesired t - y t) t := by rfl

/-- Pointwise equivalence between the adjoint optimality substitution `lam_t = -γ u_t` and the
controlled state equation right-hand side `-K y_t - γ⁻¹ lam_t = -K y_t + u_t` when `γ ≠ 0`. -/
theorem adjoint_control_rhs_eq_iff {m : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (K : Matrix (Fin m) (Fin m) ℂ) (y_t lam_t u_t : Fin m → ℂ) :
    -(K *ᵥ y_t) - ((γ : ℂ)⁻¹) • lam_t = -(K *ᵥ y_t) + u_t ↔ lam_t = -(γ : ℂ) • u_t := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  rw [sub_eq_add_neg, add_left_cancel_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext j; have hj := congrFun h j
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    linear_combination -(γ : ℂ) * hj + lam_t j * (mul_inv_cancel₀ hγC).symm
  · rw [h]; ext j; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hγC]

/-- Under the optimality relation `lam t = -(γ : ℂ) • u t` on `[0, T]` with `γ ≠ 0`,
`IsTrackingBVPSolution` is equivalent to `y' = -K y + u` coupled with the adjoint equation. -/
theorem isTrackingBVPSolution_iff_of_adjoint_eq {m : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (K : Matrix (Fin m) (Fin m) ℂ) (yInit : Fin m → ℂ) (yDesired : ℝ → Fin m → ℂ) (T : ℝ)
    {y lam u : ℝ → Fin m → ℂ} (hlam : ∀ t ∈ Set.Icc 0 T, lam t = -(γ : ℂ) • u t) :
    IsTrackingBVPSolution γ K yInit yDesired T y lam ↔
      y 0 = yInit ∧ lam T = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt y (-(K *ᵥ y t) + u t) t ∧
          HasDerivAt lam (Kᴴ *ᵥ lam t + yDesired t - y t) t := by
  rw [isTrackingBVPSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [(adjoint_control_rhs_eq_iff hγ K (y t) (lam t) (u t)).mpr (hlam t ht)]

/-- The `n × n` implicit-Euler bidiagonal time-stepping matrix `I_n - subdiagShift n` over `ℂ`,
with `1` on the main diagonal and `-1` on the first subdiagonal. -/
noncomputable def implicitEulerB (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := 1 - Matrix.subdiagShift n
theorem implicitEulerB_def (n : ℕ) : implicitEulerB n = 1 - Matrix.subdiagShift n := by rfl
@[simp, grind =] theorem implicitEulerB_apply (n : ℕ) (i j : Fin n) :
    implicitEulerB n i j = (if i = j then 1 else 0) - if (i : ℕ) = j + 1 then 1 else 0 := by
  rw [implicitEulerB_def, Matrix.sub_apply, Matrix.one_apply, Matrix.subdiagShift_apply]
@[simp] theorem conjTranspose_implicitEulerB (n : ℕ) :
    (implicitEulerB n)ᴴ = (implicitEulerB n)ᵀ := by
  ext i j; rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, implicitEulerB_apply]
  split_ifs <;> simp

/-- The `n × n` alpha-circulant time-stepping matrix `C(α) = I_n - twistedShift n α` over `ℂ`. -/
noncomputable def alphaCirculantC (n : ℕ) (α : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - Matrix.twistedShift n α
theorem alphaCirculantC_def (n : ℕ) (α : ℂ) :
    alphaCirculantC n α = 1 - Matrix.twistedShift n α := by rfl
@[simp, grind =] theorem alphaCirculantC_apply (n : ℕ) (α : ℂ) (i j : Fin n) :
    alphaCirculantC n α i j = (if i = j then 1 else 0) -
      if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then α else 0 := by
  rw [alphaCirculantC_def, Matrix.sub_apply, Matrix.one_apply, Matrix.twistedShift_apply]

/-- At `α = 0`, the alpha-circulant matrix `alphaCirculantC n 0` equals `implicitEulerB n`. -/
@[simp, grind =] theorem alphaCirculantC_zero (n : ℕ) :
    alphaCirculantC n 0 = implicitEulerB n := by
  rw [alphaCirculantC_def, Matrix.twistedShift_zero, implicitEulerB_def]

private theorem conjTranspose_twistedShift_ofReal (n : ℕ) (α : ℝ) :
    (Matrix.twistedShift n (α : ℂ))ᴴ = (Matrix.twistedShift n (α : ℂ))ᵀ := by
  ext i j; rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.twistedShift_apply]
  split_ifs <;> simp
@[simp] theorem conjTranspose_alphaCirculantC_ofReal (n : ℕ) (α : ℝ) :
    (alphaCirculantC n (α : ℂ))ᴴ = (alphaCirculantC n (α : ℂ))ᵀ := by
  rw [alphaCirculantC_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    conjTranspose_twistedShift_ofReal, Matrix.transpose_sub, Matrix.transpose_one]

/-- The `n × n` matrix `E` over `ℂ` whose only nonzero entry is `1` in the bottom-right corner
`(n - 1, n - 1)`. -/
noncomputable def bottomRightE (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then 1 else 0
theorem bottomRightE_def (n : ℕ) : bottomRightE n =
    Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then 1 else 0 := by rfl
@[simp, grind =] theorem bottomRightE_apply (n : ℕ) (i j : Fin n) :
    bottomRightE n i j = if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then 1 else 0 := by rfl
@[simp] theorem transpose_bottomRightE (n : ℕ) : (bottomRightE n)ᵀ = bottomRightE n := by
  ext i j; rw [Matrix.transpose_apply, bottomRightE_apply, bottomRightE_apply]; split_ifs <;> tauto
@[simp] theorem conjTranspose_bottomRightE (n : ℕ) : (bottomRightE n)ᴴ = bottomRightE n := by
  ext i j; rw [Matrix.conjTranspose_apply, bottomRightE_apply, bottomRightE_apply]
  split_ifs <;> first | tauto | simp

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma twistedShift_mul_conjTranspose_of_norm_eq_one {n : ℕ} {α : ℂ} (hα : ‖α‖ = 1) :
    Matrix.twistedShift n α * (Matrix.twistedShift n α)ᴴ = 1 := by
  rcases n with _ | _ | n'
  · ext i; exact Fin.elim0 i
  · change Matrix.twistedShift 1 α * (Matrix.twistedShift 1 α)ᴴ = 1
    ext i k; fin_cases i; fin_cases k
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.twistedShift_apply,
      Matrix.conjTranspose_apply, Matrix.twistedShift_apply, Matrix.one_apply]
    dsimp; exact mul_star_eq_one_of_norm_eq_one hα
  · set n := n' + 2
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hi := i.isLt; have hk := k.isLt
    by_cases hi0 : (i : ℕ) = 0
    · rw [Finset.sum_eq_single ⟨n' + 1, by omega⟩]
      · rw [Matrix.twistedShift_apply, Matrix.conjTranspose_apply, Matrix.twistedShift_apply]; dsimp
        by_cases hik : i = k
        · subst hik; split_ifs <;> first | omega | exact mul_star_eq_one_of_norm_eq_one hα
        · have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hik (Fin.ext (by omega))
          split_ifs <;> first | omega | simp
      · intro j _ hj; rw [Matrix.twistedShift_apply]
        have hjn : (j : ℕ) + 1 ≠ n := fun h ↦ hj (Fin.ext (by dsimp; omega))
        split_ifs <;> first | omega | exact zero_mul _
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · rw [Matrix.twistedShift_apply, Matrix.conjTranspose_apply, Matrix.twistedShift_apply]; dsimp
        by_cases hik : i = k
        · subst hik; split_ifs <;> first | omega | simp
        · have hkne : (k : ℕ) ≠ (i : ℕ) - 1 + 1 := fun h ↦ hik (Fin.ext (by omega))
          split_ifs <;> first | omega | simp
      · intro j _ hj; rw [Matrix.twistedShift_apply]
        have hji : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
        split_ifs <;> first | exact absurd ‹_› hji | omega | exact zero_mul _
      · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- When `‖α‖ = 1`, the alpha-circulant matrix `alphaCirculantC n α` is normal: it commutes with
its conjugate transpose `(alphaCirculantC n α)ᴴ`. -/
theorem alphaCirculantC_mul_conjTranspose_eq_conjTranspose_mul {n : ℕ} {α : ℂ} (hα : ‖α‖ = 1) :
    alphaCirculantC n α * (alphaCirculantC n α)ᴴ =
      (alphaCirculantC n α)ᴴ * alphaCirculantC n α := by
  have h1 := twistedShift_mul_conjTranspose_of_norm_eq_one (n := n) hα
  have h2 : (Matrix.twistedShift n α)ᴴ * Matrix.twistedShift n α = 1 := mul_eq_one_comm.mp h1
  rw [alphaCirculantC_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h1, h2]; abel

/-- Negative witness (`n = 2`, `α = 2`): off the unit circle, `alphaCirculantC 2 2` does not
commute with its conjugate transpose. -/
theorem alphaCirculantC_two_mul_conjTranspose_ne_conjTranspose_mul :
    alphaCirculantC 2 2 * (alphaCirculantC 2 2)ᴴ ≠
      (alphaCirculantC 2 2)ᴴ * alphaCirculantC 2 2 := by
  intro h; have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp only [alphaCirculantC_apply, Matrix.conjTranspose_apply, Fin.isValue, Fin.val_zero,
    Fin.val_one] at h00
  norm_num at h00

/-- Diagonal radial scaling matrix `Γ_r = diag(1, r, r^2, ..., r^{n-1})` on `Fin n` over `ℂ`. -/
noncomputable def gammaDiag (n : ℕ) (r : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun k : Fin n ↦ r ^ (k : ℕ)
theorem gammaDiag_def (n : ℕ) (r : ℂ) :
    gammaDiag n r = Matrix.diagonal fun k : Fin n ↦ r ^ (k : ℕ) := by rfl
@[simp, grind =] theorem gammaDiag_apply (n : ℕ) (r : ℂ) (i j : Fin n) :
    gammaDiag n r i j = if i = j then r ^ (i : ℕ) else 0 := by
  rw [gammaDiag_def, Matrix.diagonal_apply]
@[simp] theorem gammaDiag_one (n : ℕ) : gammaDiag n 1 = 1 := by ext i j; simp [Matrix.one_apply]

/-- For `r ≠ 0`, the radial scaling matrix `gammaDiag n r` is invertible. -/
theorem isUnit_gammaDiag {n : ℕ} {r : ℂ} (hr : r ≠ 0) : IsUnit (gammaDiag n r) := by
  rw [Matrix.isUnit_iff_isUnit_det, gammaDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero (k : ℕ) hr

/-- Explicit diagonal inverse of `gammaDiag n r` when `r ≠ 0`. -/
theorem inv_gammaDiag {n : ℕ} {r : ℂ} (hr : r ≠ 0) :
    (gammaDiag n r)⁻¹ = Matrix.diagonal fun k : Fin n ↦ (r⁻¹) ^ (k : ℕ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [gammaDiag_def, Matrix.diagonal_mul_diagonal]; ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, ← mul_pow, mul_inv_cancel₀ hr, one_pow]

/-- Conjugate transpose of `gammaDiag n r`. -/
theorem conjTranspose_gammaDiag (n : ℕ) (r : ℂ) :
    (gammaDiag n r)ᴴ = Matrix.diagonal fun k : Fin n ↦ (star r) ^ (k : ℕ) := by
  ext i j; rw [Matrix.conjTranspose_apply, gammaDiag_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp [star_pow]
  · simp [h, Ne.symm h]

/-- For `2 ≤ n` and `r ≠ 0`, `(gammaDiag n r)⁻¹ = (gammaDiag n r)ᴴ` if and only if `‖r‖ = 1`. -/
theorem gammaDiag_inv_eq_conjTranspose_iff {n : ℕ} {r : ℂ} (hn : 2 ≤ n) (hr : r ≠ 0) :
    (gammaDiag n r)⁻¹ = (gammaDiag n r)ᴴ ↔ ‖r‖ = 1 := by
  rw [inv_gammaDiag hr, conjTranspose_gammaDiag]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun (congrFun h ⟨1, hn⟩) ⟨1, hn⟩
    simp only [Matrix.diagonal_apply_eq, pow_one] at h1
    have hmul : r * star r = 1 := by rw [← h1, mul_inv_cancel₀ hr]
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hmul
    have hsq : ‖r‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hmul)
    nlinarith [norm_nonneg r]
  · simp_rw [inv_eq_of_mul_eq_one_right (mul_star_eq_one_of_norm_eq_one h)]

/-- For `n ≠ 0` and `r ^ n = α`, `‖r‖ = 1` if and only if `‖α‖ = 1`. -/
private theorem norm_eq_one_iff_of_pow_eq {n : ℕ} [NeZero n] {r α : ℂ} (hα : r ^ n = α) :
    ‖r‖ = 1 ↔ ‖α‖ = 1 := by
  rw [← hα, norm_pow]; refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg r) hlt (NeZero.ne n)).ne h
  · exact (one_lt_pow₀ hgt (NeZero.ne n)).ne' h

/-- For `2 ≤ n`, `r ≠ 0`, and `r ^ n = α`, `(gammaDiag n r)⁻¹ = (gammaDiag n r)ᴴ` if and only if
`‖α‖ = 1`. -/
theorem gammaDiag_inv_eq_conjTranspose_iff_norm_pow_eq_one {n : ℕ} {r α : ℂ} (hn : 2 ≤ n)
    (hr : r ≠ 0) (hα : r ^ n = α) :
    (gammaDiag n r)⁻¹ = (gammaDiag n r)ᴴ ↔ ‖α‖ = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [gammaDiag_inv_eq_conjTranspose_iff hn hr, norm_eq_one_iff_of_pow_eq hα]

/-- Eigenvalues `d_k(r) = 1 - r exp(2π i k / n)` of `alphaCirculantC n α` when `r ^ n = α`. -/
noncomputable def alphaCirculantEigvals (n : ℕ) (r : ℂ) (k : Fin n) : ℂ :=
  1 - r * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
theorem alphaCirculantEigvals_def (n : ℕ) (r : ℂ) (k : Fin n) :
    alphaCirculantEigvals n r k =
      1 - r * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by rfl

/-- Left-inverse identity for `posDFTMatrix n * gammaDiag n r` when `n ≠ 0` and `r ≠ 0`. -/
theorem posDFTMatrix_mul_gammaDiag_left_inv {n : ℕ} [NeZero n] {r : ℂ} (hr : r ≠ 0) :
    ((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) *
      (Matrix.posDFTMatrix n * gammaDiag n r) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.posDFTMatrix n)ᴴ,
    Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul,
    Matrix.nonsing_inv_mul _ ((gammaDiag n r).isUnit_iff_isUnit_det.mp (isUnit_gammaDiag hr))]

private lemma posDFTMatrix_mul_gammaDiag_mul_twistedShift {n : ℕ} [NeZero n] {r α : ℂ}
    (hα : r ^ n = α) :
    Matrix.posDFTMatrix n * gammaDiag n r * Matrix.twistedShift n α =
      Matrix.diagonal (fun k : Fin n ↦
        r * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) *
      (Matrix.posDFTMatrix n * gammaDiag n r) := by
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext k j; rw [Matrix.mul_apply, Matrix.diagonal_mul, gammaDiag_def]
  simp only [Matrix.mul_diagonal, Matrix.twistedShift_apply]
  by_cases hj : (j : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
    · simp only [↓reduceIte, mul_one, Matrix.posDFTMatrix_apply, pow_succ']
      rw [show Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((j : ℕ) + 1 : ℕ) : ℂ) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    · intro l _ hl; have hlj : (l : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hl (Fin.ext h)
      split_ifs <;> first | exact absurd ‹_› hlj | omega | exact mul_zero _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hjn : (j : ℕ) + 1 = n := by have := j.isLt; omega
    rw [Finset.sum_eq_single ⟨0, NeZero.pos n⟩]
    · simp only [hjn, (NeZero.ne n).symm, ↓reduceIte, true_and, Matrix.posDFTMatrix_apply,
        Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, pow_zero]
      have hrpow : r * r ^ (j : ℕ) = α := by rw [← pow_succ', hjn, hα]
      have hjC : (j : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hjn
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ)) = 1 := by
        rw [← Complex.exp_add, show 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) +
            2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) by
          field_simp [hnne]; linear_combination (k : ℂ) * hjC, Complex.exp_nat_mul_two_pi_mul_I]
      rw [← hrpow]; linear_combination (Real.sqrt n : ℂ)⁻¹ * (r * r ^ (j : ℕ)) * hexp.symm
    · intro l _ hl; have hl0 : (l : ℕ) ≠ 0 := fun h ↦ hl (Fin.ext h)
      split_ifs with h1 h2
      · have := l.isLt; omega
      · exact absurd h2.1 hl0
      · exact mul_zero _
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Alpha-circulant radial DFT diagonalization**: for `n ≠ 0` and `r ≠ 0` with `r ^ n = α`,
`alphaCirculantC n α = Γ_r⁻¹ F_nᴴ diag(d(r)) F_n Γ_r`. -/
theorem alphaCirculantC_diagonalization {n : ℕ} [NeZero n] {r α : ℂ} (hr : r ≠ 0)
    (hα : r ^ n = α) :
    alphaCirculantC n α = (gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ *
      Matrix.diagonal (alphaCirculantEigvals n r) * Matrix.posDFTMatrix n * gammaDiag n r := by
  have hS := congrArg (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) * ·)
    (posDFTMatrix_mul_gammaDiag_mul_twistedShift hα)
  rw [← Matrix.mul_assoc, posDFTMatrix_mul_gammaDiag_left_inv hr, Matrix.one_mul] at hS
  have hdiag : Matrix.diagonal (alphaCirculantEigvals n r) = 1 - Matrix.diagonal (fun k : Fin n ↦
      r * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := by
    ext i j; rw [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      alphaCirculantEigvals_def]; split_ifs <;> simp
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_assoc _ (Matrix.posDFTMatrix n) (gammaDiag n r),
    posDFTMatrix_mul_gammaDiag_left_inv hr, alphaCirculantC_def, hS]
  simp only [Matrix.mul_assoc]

/-- First-column FFT evaluation formula for `alphaCirculantEigvals n r`: when `2 ≤ n`, the `k`-th
eigenvalue equals `√n` times entry `k` of `F_n (Γ_r c_1(α))`. -/
theorem alphaCirculantEigvals_eq_sqrt_mul_posDFTMatrix {n : ℕ} (hn : 2 ≤ n) (r α : ℂ)
    (k : Fin n) :
    alphaCirculantEigvals n r k = (Real.sqrt n : ℂ) *
      (Matrix.posDFTMatrix n *ᵥ (gammaDiag n r *ᵥ fun j ↦ alphaCirculantC n α j ⟨0, by omega⟩))
        k := by
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, hn⟩
  have hne01 : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
  rw [Matrix.mulVec, dotProduct]
  have hsum : (∑ j : Fin n, Matrix.posDFTMatrix n k j *
      (gammaDiag n r *ᵥ fun l ↦ alphaCirculantC n α l i0) j) =
      Matrix.posDFTMatrix n k i0 * (gammaDiag n r *ᵥ fun l ↦ alphaCirculantC n α l i0) i0 +
      Matrix.posDFTMatrix n k i1 * (gammaDiag n r *ᵥ fun l ↦ alphaCirculantC n α l i0) i1 := by
    refine (Finset.sum_subset (s₁ := {i0, i1}) (Finset.subset_univ _) fun j _ hj ↦ ?_).symm.trans
      (Finset.sum_pair hne01)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
    have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
    rw [gammaDiag_def, Matrix.mulVec_diagonal, alphaCirculantC_apply]; simp [i0, hj.1, hj0, hj1]
  have vc0 : (gammaDiag n r *ᵥ fun l ↦ alphaCirculantC n α l i0) i0 = 1 := by
    rw [gammaDiag_def, Matrix.mulVec_diagonal, alphaCirculantC_apply]
    simp [i0, show 0 + 1 ≠ n by omega]
  have vc1 : (gammaDiag n r *ᵥ fun l ↦ alphaCirculantC n α l i0) i1 = -r := by
    rw [gammaDiag_def, Matrix.mulVec_diagonal, alphaCirculantC_apply]; simp [i0, i1, hne01.symm]
  rw [hsum, vc0, vc1, Matrix.posDFTMatrix_apply, Matrix.posDFTMatrix_apply]
  simp only [i0, i1, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, Nat.cast_one]
  rw [alphaCirculantEigvals_def]
  linear_combination (1 - r * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) *
    (inv_mul_cancel₀ hsqrt).symm

/-- General conjugate-transpose diagonalization of `alphaCirculantC n α` for arbitrary `r ≠ 0`
with `r ^ n = α` (without requiring `‖r‖ = 1`). -/
theorem alphaCirculantC_conjTranspose_diagonalization_gen {n : ℕ} [NeZero n] {r α : ℂ}
    (hr : r ≠ 0) (hα : r ^ n = α) :
    (alphaCirculantC n α)ᴴ = (gammaDiag n r)ᴴ * (Matrix.posDFTMatrix n)ᴴ *
      Matrix.diagonal (fun k ↦ star (alphaCirculantEigvals n r k)) *
      Matrix.posDFTMatrix n * ((gammaDiag n r)⁻¹)ᴴ := by
  have hdiag : (Matrix.diagonal (alphaCirculantEigvals n r))ᴴ =
      Matrix.diagonal (fun k ↦ star (alphaCirculantEigvals n r k)) := by
    ext i j; rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h : i = j; · subst h; simp
    · simp [h, Ne.symm h]
  rw [alphaCirculantC_diagonalization hr hα]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiag, Matrix.mul_assoc]

/-- Unit-modulus simultaneous diagonalization of `(alphaCirculantC n α)ᴴ`: when `‖r‖ = 1` and
`r ^ n = α`, `(alphaCirculantC n α)ᴴ` diagonalizes via the exact same similarity matrix
`F_n Γ_r` as `alphaCirculantC n α`. -/
theorem alphaCirculantC_conjTranspose_diagonalization {n : ℕ} [NeZero n] {r α : ℂ}
    (hr : ‖r‖ = 1) (hα : r ^ n = α) :
    (alphaCirculantC n α)ᴴ = (gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ *
      Matrix.diagonal (fun k ↦ star (alphaCirculantEigvals n r k)) *
      Matrix.posDFTMatrix n * gammaDiag n r := by
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)
  have hinv : (gammaDiag n r)⁻¹ = (gammaDiag n r)ᴴ := by
    rw [inv_gammaDiag hr0, conjTranspose_gammaDiag]
    simp_rw [inv_eq_of_mul_eq_one_right (mul_star_eq_one_of_norm_eq_one hr)]
  have hinv2 : ((gammaDiag n r)⁻¹)ᴴ = gammaDiag n r := by
    rw [hinv, Matrix.conjTranspose_conjTranspose]
  rw [alphaCirculantC_conjTranspose_diagonalization_gen hr0 hα, ← hinv, hinv2]

/-- Two square complex matrices whose product is `1` are both units. -/
theorem isUnit_of_mul_eq_one_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = 1) : IsUnit A ∧ IsUnit B :=
  ⟨⟨⟨A, B, h, mul_eq_one_comm.mp h⟩, rfl⟩, ⟨⟨B, A, mul_eq_one_comm.mp h, h⟩, rfl⟩⟩

/-- Scaling an invertible complex matrix by a nonzero scalar preserves `IsUnit`. -/
theorem isUnit_smul_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ}
    (hc : c ≠ 0) {M : Matrix ι ι ℂ} (hM : IsUnit M) : IsUnit (c • M) := by
  obtain ⟨u, rfl⟩ := hM
  exact ⟨⟨c • (u : Matrix ι ι ℂ), c⁻¹ • (↑u⁻¹ : Matrix ι ι ℂ),
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, u.mul_inv],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, u.inv_mul]⟩,
    rfl⟩

/-- Similarity factorization of a Kronecker matrix pencil `C ⊗ₖ I_m + τ (I_n ⊗ₖ M)` induced by a
diagonalization `C = Q₁ Q₂ diag(d) P₁ P₂` with `(Q₁ Q₂) (P₁ P₂) = 1`. -/
theorem kronecker_pencil_conj_eq {n m : ℕ}
    {C Q₁ Q₂ P₁ P₂ : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ}
    (hC : C = Q₁ * Q₂ * Matrix.diagonal d * P₁ * P₂) (hQP : (Q₁ * Q₂) * (P₁ * P₂) = 1)
    (τ : ℝ) (M : Matrix (Fin m) (Fin m) ℂ) :
    C ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) + (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ M) =
      ((Q₁ * Q₂) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        (Matrix.diagonal d ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
          (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ M)) *
        ((P₁ * P₂) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  have hC' : C = (Q₁ * Q₂) * Matrix.diagonal d * (P₁ * P₂) := by
    rw [hC]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hC']
  · congr 1; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, hQP]

/-- Time-slice formula for `((A ⊗ₖ I_m) *ᵥ v)` at `(k, j)`. -/
private theorem kronecker_one_mulVec_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n × Fin m → ℂ) (k : Fin n) (j : Fin m) :
    ((A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v) (k, j) =
      (A *ᵥ fun l ↦ v (l, j)) k := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [Ne.symm hj']
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Time-slice formula for `((I_n ⊗ₖ M) *ᵥ v)` at `(k, j)`. -/
theorem one_kronecker_mulVec_apply {n m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (v : Fin n × Fin m → ℂ) (k : Fin n) (j : Fin m) :
    (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ M) *ᵥ v) (k, j) =
      (M *ᵥ fun j' ↦ v (k, j')) j := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [Matrix.mulVec, dotProduct]
  · intro l _ hl; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hl]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Time-slice formula for `(implicitEulerB n ⊗ₖ I_m) *ᵥ y` at `(k, j)`. -/
theorem implicitEulerB_kronecker_one_mulVec_apply {n m : ℕ} (y : Fin n × Fin m → ℂ)
    (k : Fin n) (j : Fin m) :
    ((implicitEulerB n ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ y) (k, j) =
      y (k, j) - if hk : (k : ℕ) = 0 then 0 else y (⟨(k : ℕ) - 1, by omega⟩, j) := by
  rw [kronecker_one_mulVec_apply, Matrix.mulVec, dotProduct]
  simp_rw [implicitEulerB_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ k (fun l ↦ y (l, j))]; simp only [Finset.mem_univ, ↓reduceIte]
  congr 1; split_ifs with hk
  · exact Finset.sum_eq_zero fun l _ ↦ by simp [hk]
  · rw [Finset.sum_eq_single ⟨(k : ℕ) - 1, by omega⟩]
    · dsimp; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    · intro l _ hl
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hl
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Time-slice formula for `((implicitEulerB n)ᵀ ⊗ₖ I_m) *ᵥ lam` at `(k, j)`. -/
theorem transpose_implicitEulerB_kronecker_one_mulVec_apply {n m : ℕ} (lam : Fin n × Fin m → ℂ)
    (k : Fin n) (j : Fin m) :
    (((implicitEulerB n)ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ lam) (k, j) =
      lam (k, j) - if hk : (k : ℕ) + 1 < n then lam (⟨(k : ℕ) + 1, hk⟩, j) else 0 := by
  rw [kronecker_one_mulVec_apply, Matrix.mulVec, dotProduct]
  simp_rw [Matrix.transpose_apply, implicitEulerB_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ k (fun l ↦ lam (l, j))]
  simp only [Finset.mem_univ, ↓reduceIte]; congr 1; split_ifs with hk
  · rw [Finset.sum_eq_single ⟨(k : ℕ) + 1, hk⟩]
    · simp
    · intro l _ hl; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hl
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := l.isLt; omega

/-! ### Tracking all-at-once systems, RHS equivalence, and parallel inversion -/

/-- Unscaled all-at-once optimality matrix for the parabolic tracking problem on `n` time points
and `m` spatial degrees of freedom with step `τ`, control weight `γ`, and spatial operator `K`. -/
noncomputable def trackingAAO (n m : ℕ) (τ γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ :=
  Matrix.fromBlocks (implicitEulerB n ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K)) (((τ / γ : ℝ) : ℂ) • 1)
    ((-(τ : ℝ) : ℂ) • 1) ((implicitEulerB n)ᵀ ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ))
theorem trackingAAO_def (n m : ℕ) (τ γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ) :
    trackingAAO n m τ γ K = Matrix.fromBlocks
      (implicitEulerB n ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K)) (((τ / γ : ℝ) : ℂ) • 1)
      ((-(τ : ℝ) : ℂ) • 1) ((implicitEulerB n)ᵀ ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ)) := by rfl

/-- Symmetrically rescaled tracking all-at-once optimality matrix `\widehat{A}` obtained after
substituting `\widehat{λ} = (√γ)⁻¹ • λ`. -/
noncomputable def trackingRescaledAAO (n m : ℕ) (τ γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ :=
  Matrix.fromBlocks (implicitEulerB n ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K))
    (((τ / Real.sqrt γ : ℝ) : ℂ) • 1) ((-((τ / Real.sqrt γ : ℝ) : ℂ)) • 1)
    ((implicitEulerB n)ᵀ ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ))
theorem trackingRescaledAAO_def (n m : ℕ) (τ γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ) :
    trackingRescaledAAO n m τ γ K = Matrix.fromBlocks
      (implicitEulerB n ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K))
      (((τ / Real.sqrt γ : ℝ) : ℂ) • 1) ((-((τ / Real.sqrt γ : ℝ) : ℂ)) • 1)
      ((implicitEulerB n)ᵀ ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ)) := by rfl

/-- Exact equivalence between the unscaled tracking system `trackingAAO` and the rescaled system
`trackingRescaledAAO` for `0 < γ` under the adjoint rescaling `λ̂ = (√γ)⁻¹ • λ`. -/
theorem trackingAAO_rescaling_equiv {n m : ℕ} {τ γ : ℝ} (hγ : 0 < γ)
    (K : Matrix (Fin m) (Fin m) ℂ) (y lam b₁ b₂ : Fin n × Fin m → ℂ) :
    trackingAAO n m τ γ K *ᵥ Sum.elim y lam = Sum.elim b₁ b₂ ↔
      trackingRescaledAAO n m τ γ K *ᵥ Sum.elim y ((Real.sqrt γ)⁻¹ • lam) =
        Sum.elim b₁ ((Real.sqrt γ)⁻¹ • b₂) := by
  have hsne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hsneC : (Real.sqrt γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsne
  rw [trackingAAO_def, trackingRescaledAAO_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Sum.elim_eq_iff, Sum.elim_eq_iff]
  have h1 : (((τ / Real.sqrt γ : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)) *ᵥ
      ((Real.sqrt γ)⁻¹ • lam) =
      (((τ / γ : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)) *ᵥ lam := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext p; simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc]
    congr 1; rw [← Complex.ofReal_mul]; congr 1
    rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt hγ.le]
  rw [h1]; refine and_congr_right fun _ ↦ ?_
  let A₂₂ := (implicitEulerB n)ᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
    (τ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Kᴴ)
  have h2 : (-((τ / Real.sqrt γ : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)) *ᵥ y +
      A₂₂ *ᵥ ((Real.sqrt γ)⁻¹ • lam) =
      (Real.sqrt γ)⁻¹ • (((-(τ : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)) *ᵥ y +
        A₂₂ *ᵥ lam) := by
    rw [smul_add, Matrix.mulVec_smul]; congr 1
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext p; simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc]
    congr 1; push_cast; field_simp [hsneC]
  rw [h2]
  exact ⟨fun h ↦ by rw [h], fun h ↦ ((inv_smul_eq_iff₀ hsne).mp h).trans (smul_inv_smul₀ hsne b₂)⟩

/-- State-block right-hand side vector `b₁ = [yInitᵀ, 0, ..., 0]ᵀ` of the tracking system. -/
def trackingRHS₁ (n m : ℕ) (yInit : Fin m → ℂ) : Fin n × Fin m → ℂ :=
  fun p ↦ if (p.1 : ℕ) = 0 then yInit p.2 else 0
theorem trackingRHS₁_def (n m : ℕ) (yInit : Fin m → ℂ) :
    trackingRHS₁ n m yInit = fun p ↦ if (p.1 : ℕ) = 0 then yInit p.2 else 0 := by rfl
@[simp, grind =] theorem trackingRHS₁_apply (n m : ℕ) (yInit : Fin m → ℂ) (k : Fin n)
    (j : Fin m) :
    trackingRHS₁ n m yInit (k, j) = if (k : ℕ) = 0 then yInit j else 0 := by rfl

/-- Adjoint-block right-hand side vector `b₂ = -τ y_d` of the tracking system. -/
noncomputable def trackingRHS₂ (n m : ℕ) (τ : ℝ) (yDesired : Fin n → Fin m → ℂ) :
    Fin n × Fin m → ℂ := fun p ↦ -(τ : ℂ) * yDesired p.1 p.2
theorem trackingRHS₂_def (n m : ℕ) (τ : ℝ) (yDesired : Fin n → Fin m → ℂ) :
    trackingRHS₂ n m τ yDesired = fun p ↦ -(τ : ℂ) * yDesired p.1 p.2 := by rfl
@[simp, grind =] theorem trackingRHS₂_apply (n m : ℕ) (τ : ℝ) (yDesired : Fin n → Fin m → ℂ)
    (k : Fin n) (j : Fin m) :
    trackingRHS₂ n m τ yDesired (k, j) = -(τ : ℂ) * yDesired k j := by rfl

/-- **Step-by-step finite-difference equivalence for `trackingAAO`**: for `1 ≤ n`, solving
`trackingAAO n m τ γ K *ᵥ Sum.elim y lam = Sum.elim (trackingRHS₁ ...) (trackingRHS₂ ...)` is
equivalent to the implicit-Euler state/adjoint finite-difference equations with `y_0 = yInit` at
`⟨0, hn⟩` and `lam_L = 0` eliminated at `⟨n - 1, by omega⟩`. -/
theorem trackingAAO_mulVec_eq_rhs_iff {n m : ℕ} (hn : 1 ≤ n) (τ γ : ℝ)
    (K : Matrix (Fin m) (Fin m) ℂ) (yInit : Fin m → ℂ) (yDesired : Fin n → Fin m → ℂ)
    (y lam : Fin n × Fin m → ℂ) :
    trackingAAO n m τ γ K *ᵥ Sum.elim y lam =
        Sum.elim (trackingRHS₁ n m yInit) (trackingRHS₂ n m τ yDesired) ↔
      ((fun j ↦ y (⟨0, hn⟩, j)) - yInit + (τ : ℂ) • (K *ᵥ fun j ↦ y (⟨0, hn⟩, j)) +
        ((τ / γ : ℝ) : ℂ) • (fun j ↦ lam (⟨0, hn⟩, j)) = 0) ∧
      (∀ (k : Fin n) (hk : 0 < (k : ℕ)),
        ((fun j ↦ y (k, j)) - fun j ↦ y (⟨(k : ℕ) - 1, by omega⟩, j)) +
          (τ : ℂ) • (K *ᵥ fun j ↦ y (k, j)) +
          ((τ / γ : ℝ) : ℂ) • (fun j ↦ lam (k, j)) = 0) ∧
      (∀ (k : Fin n) (hk : (k : ℕ) + 1 < n),
        ((fun j ↦ lam (k, j)) - fun j ↦ lam (⟨(k : ℕ) + 1, hk⟩, j)) +
          (τ : ℂ) • (Kᴴ *ᵥ fun j ↦ lam (k, j)) -
          (τ : ℂ) • (fun j ↦ y (k, j)) = -(τ : ℂ) • yDesired k) ∧
      ((fun j ↦ lam (⟨n - 1, by omega⟩, j)) +
        (τ : ℂ) • (Kᴴ *ᵥ fun j ↦ lam (⟨n - 1, by omega⟩, j)) -
        (τ : ℂ) • (fun j ↦ y (⟨n - 1, by omega⟩, j)) =
          -(τ : ℂ) • yDesired ⟨n - 1, by omega⟩) := by
  have hraw : trackingAAO n m τ γ K *ᵥ Sum.elim y lam =
        Sum.elim (trackingRHS₁ n m yInit) (trackingRHS₂ n m τ yDesired) ↔
      (∀ k : Fin n, ((fun j ↦ y (k, j)) -
        if hk : (k : ℕ) = 0 then yInit else fun j ↦ y (⟨(k : ℕ) - 1, by omega⟩, j)) +
        (τ : ℂ) • (K *ᵥ fun j ↦ y (k, j)) +
        ((τ / γ : ℝ) : ℂ) • (fun j ↦ lam (k, j)) = 0) ∧
      (∀ k : Fin n, ((fun j ↦ lam (k, j)) -
        if hk : (k : ℕ) + 1 < n then fun j ↦ lam (⟨(k : ℕ) + 1, hk⟩, j) else 0) +
        (τ : ℂ) • (Kᴴ *ᵥ fun j ↦ lam (k, j)) -
        (τ : ℂ) • (fun j ↦ y (k, j)) = -(τ : ℂ) • yDesired k) := by
    rw [trackingAAO_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_eq_iff, funext_iff, Prod.forall, funext_iff, Prod.forall]
    refine and_congr (forall_congr' fun k ↦ ?_) (forall_congr' fun k ↦ ?_)
    · rw [funext_iff]; refine forall_congr' fun j ↦ ?_
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, implicitEulerB_kronecker_one_mulVec_apply,
        one_kronecker_mulVec_apply, trackingRHS₁_apply]
      by_cases hk : (k : ℕ) = 0 <;> simp only [hk, ↓reduceDIte, ↓reduceIte]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    · rw [funext_iff]; refine forall_congr' fun j ↦ ?_
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, transpose_implicitEulerB_kronecker_one_mulVec_apply,
        one_kronecker_mulVec_apply, trackingRHS₂_apply, smul_eq_mul]
      by_cases hk : (k : ℕ) + 1 < n <;> simp only [hk, ↓reduceDIte, Pi.zero_apply]
      all_goals exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [hraw]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by simpa using h₁ ⟨0, hn⟩, fun k hk ↦ by simpa [hk.ne'] using h₁ k,
    fun k hk ↦ by simpa [hk] using h₂ k,
    by simpa [show ¬(n - 1 + 1 < n) by omega] using h₂ ⟨n - 1, by omega⟩⟩,
    fun ⟨h0, hk₁, hk₂, hlast⟩ ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · by_cases hk0 : (k : ℕ) = 0
    · rwa [show k = ⟨0, hn⟩ from Fin.ext hk0]
    · simpa [hk0] using hk₁ k (Nat.pos_of_ne_zero hk0)
  · by_cases hkn : (k : ℕ) + 1 < n
    · simpa [hkn] using hk₂ k hkn
    · rw [show k = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; have := k.isLt; omega)]
      simpa [show ¬(n - 1 + 1 < n) by omega] using hlast

/-- Alpha-circulant ParaDiag preconditioner `P(α)` for the rescaled tracking problem. -/
noncomputable def trackingPrecond (n m : ℕ) (τ γ : ℝ) (α : ℂ) (K : Matrix (Fin m) (Fin m) ℂ) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ :=
  Matrix.fromBlocks (alphaCirculantC n α ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K))
    (((τ / Real.sqrt γ : ℝ) : ℂ) • 1) ((-((τ / Real.sqrt γ : ℝ) : ℂ)) • 1)
    ((alphaCirculantC n α)ᴴ ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ))
theorem trackingPrecond_def (n m : ℕ) (τ γ : ℝ) (α : ℂ) (K : Matrix (Fin m) (Fin m) ℂ) :
    trackingPrecond n m τ γ α K = Matrix.fromBlocks
      (alphaCirculantC n α ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K))
      (((τ / Real.sqrt γ : ℝ) : ℂ) • 1) ((-((τ / Real.sqrt γ : ℝ) : ℂ)) • 1)
      ((alphaCirculantC n α)ᴴ ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ)) := by rfl
@[simp, grind =] theorem trackingPrecond_zero (n m : ℕ) (τ γ : ℝ) (K : Matrix (Fin m) (Fin m) ℂ) :
    trackingPrecond n m τ γ 0 K = trackingRescaledAAO n m τ γ K := by
  rw [trackingPrecond_def, alphaCirculantC_zero, conjTranspose_implicitEulerB,
    trackingRescaledAAO_def]

/-- Frequency-space middle factor of `trackingPrecond` after radial DFT transformation. -/
noncomputable def trackingPrecondFreq (n m : ℕ) (τ γ : ℝ) (r : ℂ) (K : Matrix (Fin m) (Fin m) ℂ) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal (alphaCirculantEigvals n r) ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K))
    (((τ / Real.sqrt γ : ℝ) : ℂ) • 1) ((-((τ / Real.sqrt γ : ℝ) : ℂ)) • 1)
    (Matrix.diagonal (fun l ↦ star (alphaCirculantEigvals n r l)) ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ Kᴴ))
theorem trackingPrecondFreq_def (n m : ℕ) (τ γ : ℝ) (r : ℂ) (K : Matrix (Fin m) (Fin m) ℂ) :
    trackingPrecondFreq n m τ γ r K = Matrix.fromBlocks
      (Matrix.diagonal (alphaCirculantEigvals n r) ⊗ₖ 1 + (τ : ℂ) • (1 ⊗ₖ K))
      (((τ / Real.sqrt γ : ℝ) : ℂ) • 1) ((-((τ / Real.sqrt γ : ℝ) : ℂ)) • 1)
      (Matrix.diagonal (fun l ↦ star (alphaCirculantEigvals n r l)) ⊗ₖ 1 +
        (τ : ℂ) • (1 ⊗ₖ Kᴴ)) := by rfl

/-- Decoupled `2m × 2m` frequency block at time-frequency index `l : Fin n` in the parallel
tracking preconditioner solve. -/
noncomputable def trackingPrecondFreqBlock (n m : ℕ) (τ γ : ℝ) (r : ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (l : Fin n) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks
    (alphaCirculantEigvals n r l • 1 + (τ : ℂ) • K) (((τ / Real.sqrt γ : ℝ) : ℂ) • 1)
    ((-((τ / Real.sqrt γ : ℝ) : ℂ)) • 1) (star (alphaCirculantEigvals n r l) • 1 + (τ : ℂ) • Kᴴ)
theorem trackingPrecondFreqBlock_def (n m : ℕ) (τ γ : ℝ) (r : ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (l : Fin n) :
    trackingPrecondFreqBlock n m τ γ r K l = Matrix.fromBlocks
      (alphaCirculantEigvals n r l • 1 + (τ : ℂ) • K) (((τ / Real.sqrt γ : ℝ) : ℂ) • 1)
      ((-((τ / Real.sqrt γ : ℝ) : ℂ)) • 1)
      (star (alphaCirculantEigvals n r l) • 1 + (τ : ℂ) • Kᴴ) := by rfl

private lemma radialIDFT_mul_radialDFT {n m : ℕ} [NeZero n] {r : ℂ} (hr : r ≠ 0) :
    Matrix.fromBlocks
      (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) 0
      0 (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
    Matrix.fromBlocks
      ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) 0
      0 ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_kronecker_mul,
    posDFTMatrix_mul_gammaDiag_left_inv hr, Matrix.mul_one, Matrix.one_kronecker_one,
    Matrix.fromBlocks_one]

/-- Block-diagonal inverse identity for the radial inverse-DFT transform matrix on
`(Fin n × Fin m) ⊕ (Fin n × Fin m)`. -/
theorem inv_fromBlocks_gammaDiag_inv_mul_posDFTMatrix {n m : ℕ} [NeZero n] {r : ℂ} (hr : r ≠ 0) :
    (Matrix.fromBlocks
      (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) 0
      0 (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)))⁻¹ =
    Matrix.fromBlocks
      ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) 0
      0 ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) :=
  Matrix.inv_eq_right_inv (radialIDFT_mul_radialDFT hr)

/-- **Tracking preconditioner frequency-space factorization**: when `n ≠ 0`, `‖r‖ = 1`, and
`r ^ n = α`, `trackingPrecond n m τ γ α K` factors into `trackingPrecondFreq n m τ γ r K`
conjugated by `diag(Γ_r⁻¹ F_nᴴ ⊗ I_m, Γ_r⁻¹ F_nᴴ ⊗ I_m)` and its inverse. -/
theorem trackingPrecond_diagonalization {n m : ℕ} [NeZero n] {τ γ : ℝ} {r α : ℂ}
    (hr : ‖r‖ = 1) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ) :
    trackingPrecond n m τ γ α K =
      Matrix.fromBlocks
        (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) 0
        0 (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      trackingPrecondFreq n m τ γ r K *
      Matrix.fromBlocks
        ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) 0
        0 ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)
  have hQP := posDFTMatrix_mul_gammaDiag_left_inv (n := n) hr0
  have hinvK : (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hQP, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [trackingPrecond_def, trackingPrecondFreq_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · exact kronecker_pencil_conj_eq (alphaCirculantC_diagonalization hr0 hα) hQP τ K
  · rw [mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hinvK]
  · rw [mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hinvK]
  · exact kronecker_pencil_conj_eq (alphaCirculantC_conjTranspose_diagonalization hr hα) hQP τ Kᴴ

/-- Reindexing `trackingPrecondFreq n m τ γ r K` along `(Equiv.prodSumDistrib _ _ _).symm` exhibits
it as `Matrix.blockDiagLeft` of the `n` independent `2m × 2m` blocks `trackingPrecondFreqBlock`. -/
theorem reindex_trackingPrecondFreq_eq_blockDiagLeft (n m : ℕ) (τ γ : ℝ) (r : ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.reindex (Equiv.prodSumDistrib (Fin n) (Fin m) (Fin m)).symm
        (Equiv.prodSumDistrib (Fin n) (Fin m) (Fin m)).symm (trackingPrecondFreq n m τ γ r K) =
      Matrix.blockDiagLeft (trackingPrecondFreqBlock n m τ γ r K) := by
  ext ⟨l, x⟩ ⟨l', y⟩; rcases x with j | j <;> rcases y with j' | j' <;>
    (rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, trackingPrecondFreq_def,
       Matrix.blockDiagLeft_apply, trackingPrecondFreqBlock_def]
     by_cases hl : l = l' <;> by_cases hj : j = j' <;> simp [hl, hj])

/-- For `n ≠ 0`, `‖r‖ = 1`, and `r ^ n = α`, `trackingPrecond n m τ γ α K` is invertible if and
only if every `2m × 2m` frequency block `trackingPrecondFreqBlock n m τ γ r K l` is invertible. -/
theorem isUnit_trackingPrecond_iff_forall_freqBlock {n m : ℕ} [NeZero n] {τ γ : ℝ} {r α : ℂ}
    (hr : ‖r‖ = 1) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ) :
    IsUnit (trackingPrecond n m τ γ α K) ↔
      ∀ l : Fin n, IsUnit (trackingPrecondFreqBlock n m τ γ r K l) := by
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)
  obtain ⟨hQ, hP⟩ := isUnit_of_mul_eq_one_pair (radialIDFT_mul_radialDFT (n := n) (m := m) hr0)
  let e := (Equiv.prodSumDistrib (Fin n) (Fin m) (Fin m)).symm
  rw [trackingPrecond_diagonalization hr hα K, IsUnit.mul_iff, and_iff_left hP, IsUnit.mul_iff,
    and_iff_right hQ, ← Matrix.isUnit_submatrix_equiv (e₁ := e.symm) (e₂ := e.symm),
    ← Matrix.reindex_apply, reindex_trackingPrecondFreq_eq_blockDiagLeft,
    Matrix.isUnit_blockDiagLeft_iff]

private lemma conj_inv_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q M P : Matrix ι ι ℂ} (hQP : Q * P = 1) : (Q * M * P)⁻¹ = Q * M⁻¹ * P := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (mul_eq_one_comm.mp hQP),
    Matrix.inv_eq_right_inv hQP, Matrix.mul_assoc]

/-- Parallel frequency-decoupled inverse formula for `trackingPrecond n m τ γ α K` when `‖r‖ = 1`
and `r ^ n = α`. -/
theorem trackingPrecond_inv_eq {n m : ℕ} [NeZero n] {τ γ : ℝ} {r α : ℂ}
    (hr : ‖r‖ = 1) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ)
    (hblk : ∀ l : Fin n, IsUnit (trackingPrecondFreqBlock n m τ γ r K l)) :
    (trackingPrecond n m τ γ α K)⁻¹ =
      Matrix.fromBlocks
        (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) 0
        0 (((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      Matrix.reindex (Equiv.prodSumDistrib (Fin n) (Fin m) (Fin m))
        (Equiv.prodSumDistrib (Fin n) (Fin m) (Fin m))
        (Matrix.blockDiagLeft (fun l ↦ (trackingPrecondFreqBlock n m τ γ r K l)⁻¹)) *
      Matrix.fromBlocks
        ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) 0
        0 ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)
  let e := Equiv.prodSumDistrib (Fin n) (Fin m) (Fin m)
  have hre : trackingPrecondFreq n m τ γ r K = Matrix.reindex e e
      (Matrix.blockDiagLeft (trackingPrecondFreqBlock n m τ γ r K)) := by
    rw [← reindex_trackingPrecondFreq_eq_blockDiagLeft]; simp [e]
  rw [trackingPrecond_diagonalization hr hα K,
    conj_inv_of_mul_eq_one (radialIDFT_mul_radialDFT (n := n) (m := m) hr0), hre,
    Matrix.inv_reindex, Matrix.inv_blockDiagLeft hblk]

/-- Parallel frequency-space vector solve operator for the generalized tracking preconditioner. -/
noncomputable def trackingPrecondSolve (n m : ℕ) (τ γ : ℝ) (r : ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (v w : Fin n × Fin m → ℂ) :
    (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℂ :=
  let e := Equiv.prodSumDistrib (Fin n) (Fin m) (Fin m)
  let r₁ := ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v
  let s₁ := ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ w
  let q₂ := Matrix.blockDiagLeft (fun l ↦ (trackingPrecondFreqBlock n m τ γ r K l)⁻¹) *ᵥ
    (Sum.elim r₁ s₁ ∘ e)
  Sum.elim
    ((((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
      fun p ↦ q₂ (e.symm (Sum.inl p)))
    ((((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
      fun p ↦ q₂ (e.symm (Sum.inr p)))
theorem trackingPrecondSolve_def (n m : ℕ) (τ γ : ℝ) (r : ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (v w : Fin n × Fin m → ℂ) :
    trackingPrecondSolve n m τ γ r K v w =
      let e := Equiv.prodSumDistrib (Fin n) (Fin m) (Fin m)
      let r₁ := ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v
      let s₁ := ((Matrix.posDFTMatrix n * gammaDiag n r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ w
      let q₂ := Matrix.blockDiagLeft (fun l ↦ (trackingPrecondFreqBlock n m τ γ r K l)⁻¹) *ᵥ
        (Sum.elim r₁ s₁ ∘ e)
      Sum.elim
        ((((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
          fun p ↦ q₂ (e.symm (Sum.inl p)))
        ((((gammaDiag n r)⁻¹ * (Matrix.posDFTMatrix n)ᴴ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ
          fun p ↦ q₂ (e.symm (Sum.inr p))) := by rfl

private lemma reindex_mulVec {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (B : Matrix α α ℂ) (u : β → ℂ) :
    Matrix.reindex e e B *ᵥ u = fun y ↦ (B *ᵥ (u ∘ e)) (e.symm y) := by
  ext y
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv e.symm _ _ fun z ↦ by simp

/-- **Parallel frequency-space vector inversion**: applying `(trackingPrecond n m τ γ α K)⁻¹` to
`Sum.elim v w` equals `trackingPrecondSolve n m τ γ r K v w`. -/
theorem trackingPrecond_inv_mulVec_eq {n m : ℕ} [NeZero n] {τ γ : ℝ} {r α : ℂ}
    (hr : ‖r‖ = 1) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ)
    (hblk : ∀ l : Fin n, IsUnit (trackingPrecondFreqBlock n m τ γ r K l))
    (v w : Fin n × Fin m → ℂ) :
    (trackingPrecond n m τ γ α K)⁻¹ *ᵥ Sum.elim v w =
      trackingPrecondSolve n m τ γ r K v w := by
  rw [trackingPrecond_inv_eq hr hα K hblk, trackingPrecondSolve_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  dsimp only
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, reindex_mulVec]
  rfl

/-- Exact linear-system equivalence for `trackingPrecondSolve`. -/
theorem trackingPrecond_mulVec_eq_iff {n m : ℕ} [NeZero n] {τ γ : ℝ} {r α : ℂ}
    (hr : ‖r‖ = 1) (hα : r ^ n = α) (K : Matrix (Fin m) (Fin m) ℂ)
    (hblk : ∀ l : Fin n, IsUnit (trackingPrecondFreqBlock n m τ γ r K l))
    (x z v w : Fin n × Fin m → ℂ) :
    trackingPrecond n m τ γ α K *ᵥ Sum.elim x z = Sum.elim v w ↔
      Sum.elim x z = trackingPrecondSolve n m τ γ r K v w := by
  have hP := ((trackingPrecond n m τ γ α K).isUnit_iff_isUnit_det).mp
    ((isUnit_trackingPrecond_iff_forall_freqBlock hr hα K).mpr hblk)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv := congrArg ((trackingPrecond n m τ γ α K)⁻¹ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec,
      trackingPrecond_inv_mulVec_eq hr hα K hblk] at hinv
  · rw [h, ← trackingPrecond_inv_mulVec_eq hr hα K hblk, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hP, Matrix.one_mulVec]

/-! ### Unitary spatial-mode reduction for self-adjoint `K` (tracking) -/

/-- Canonical index permutation `(Fin n × Fin m) ⊕ (Fin n × Fin m) ≃ Fin m × (Fin n ⊕ Fin n)`
regrouping space-time state/adjoint vectors by spatial eigenmode `j : Fin m`. -/
def modeIndexEquiv (n m : ℕ) :
    (Fin n × Fin m) ⊕ (Fin n × Fin m) ≃ Fin m × (Fin n ⊕ Fin n) where
  toFun | Sum.inl (l, j) => (j, Sum.inl l) | Sum.inr (l, j) => (j, Sum.inr l)
  invFun | (j, Sum.inl l) => Sum.inl (l, j) | (j, Sum.inr l) => Sum.inr (l, j)
  left_inv := by rintro (⟨l, j⟩ | ⟨l, j⟩) <;> rfl
  right_inv := by rintro ⟨j, (l | l)⟩ <;> rfl
@[simp, grind =] theorem modeIndexEquiv_inl (n m : ℕ) (p : Fin n × Fin m) :
    modeIndexEquiv n m (Sum.inl p) = (p.2, Sum.inl p.1) := by rfl
@[simp, grind =] theorem modeIndexEquiv_inr (n m : ℕ) (p : Fin n × Fin m) :
    modeIndexEquiv n m (Sum.inr p) = (p.2, Sum.inr p.1) := by rfl
@[simp, grind =] theorem modeIndexEquiv_symm_inl (n m : ℕ) (j : Fin m) (l : Fin n) :
    (modeIndexEquiv n m).symm (j, Sum.inl l) = Sum.inl (l, j) := by rfl
@[simp, grind =] theorem modeIndexEquiv_symm_inr (n m : ℕ) (j : Fin m) (l : Fin n) :
    (modeIndexEquiv n m).symm (j, Sum.inr l) = Sum.inr (l, j) := by rfl

/-- Unitary lift `diag(I_n ⊗ U, I_n ⊗ U)` of `hK.eigenvectorUnitary` to the all-at-once state and
adjoint space `(Fin n × Fin m) ⊕ (Fin n × Fin m)`. -/
noncomputable def spatialModeUnitary (n : ℕ) {m : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : K.IsHermitian) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ :=
  Matrix.fromBlocks (1 ⊗ₖ (hK.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)) 0
    0 (1 ⊗ₖ (hK.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ))
theorem spatialModeUnitary_def (n : ℕ) {m : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : K.IsHermitian) : spatialModeUnitary n hK = Matrix.fromBlocks
      (1 ⊗ₖ (hK.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)) 0
      0 (1 ⊗ₖ (hK.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)) := by rfl

/-- `(spatialModeUnitary n hK)ᴴ * spatialModeUnitary n hK = 1`. -/
@[simp] theorem spatialModeUnitary_conjTranspose_mul_self (n : ℕ) {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) :
    (spatialModeUnitary n hK)ᴴ * spatialModeUnitary n hK = 1 := by
  have hU := Unitary.star_mul_self_of_mem hK.eigenvectorUnitary.2
  rw [spatialModeUnitary_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [hU, Matrix.one_kronecker_one, Matrix.fromBlocks_one]
/-- `spatialModeUnitary n hK * (spatialModeUnitary n hK)ᴴ = 1`. -/
@[simp] theorem spatialModeUnitary_mul_conjTranspose_self (n : ℕ) {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian) :
    spatialModeUnitary n hK * (spatialModeUnitary n hK)ᴴ = 1 :=
  mul_eq_one_comm.mp (spatialModeUnitary_conjTranspose_mul_self n hK)
/-- `spatialModeUnitary n hK` belongs to `Matrix.unitaryGroup`. -/
theorem spatialModeUnitary_mem_unitaryGroup (n : ℕ) {m : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : K.IsHermitian) :
    spatialModeUnitary n hK ∈ Matrix.unitaryGroup ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (spatialModeUnitary_conjTranspose_mul_self n hK)
/-- `spatialModeUnitary n hK` is an invertible matrix with inverse `(spatialModeUnitary n hK)ᴴ`. -/
theorem isUnit_spatialModeUnitary (n : ℕ) {m : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : K.IsHermitian) : IsUnit (spatialModeUnitary n hK) :=
  (isUnit_of_mul_eq_one_pair (spatialModeUnitary_mul_conjTranspose_self n hK)).1
@[simp] theorem inv_spatialModeUnitary (n : ℕ) {m : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : K.IsHermitian) : (spatialModeUnitary n hK)⁻¹ = (spatialModeUnitary n hK)ᴴ :=
  Matrix.inv_eq_right_inv (spatialModeUnitary_mul_conjTranspose_self n hK)

/-- Unitary spatial-mode conjugation and `modeIndexEquiv` reindexing of any `2 × 2` block matrix
built from Kronecker pencils `P ⊗ₖ I_m + Q ⊗ₖ K` for Hermitian `K`. -/
theorem reindex_spatialModeUnitary_conj_kronecker {n m : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : K.IsHermitian) (P₁₁ Q₁₁ P₁₂ Q₁₂ P₂₁ Q₂₁ P₂₂ Q₂₂ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.reindex (modeIndexEquiv n m) (modeIndexEquiv n m)
      ((spatialModeUnitary n hK)ᴴ *
        Matrix.fromBlocks
          (P₁₁ ⊗ₖ 1 + Q₁₁ ⊗ₖ K) (P₁₂ ⊗ₖ 1 + Q₁₂ ⊗ₖ K)
          (P₂₁ ⊗ₖ 1 + Q₂₁ ⊗ₖ K) (P₂₂ ⊗ₖ 1 + Q₂₂ ⊗ₖ K) *
        spatialModeUnitary n hK) =
      Matrix.blockDiagLeft (fun j : Fin m ↦ Matrix.fromBlocks
        (P₁₁ + (hK.eigenvalues j : ℂ) • Q₁₁) (P₁₂ + (hK.eigenvalues j : ℂ) • Q₁₂)
        (P₂₁ + (hK.eigenvalues j : ℂ) • Q₂₁) (P₂₂ + (hK.eigenvalues j : ℂ) • Q₂₂)) := by
  let U : Matrix (Fin m) (Fin m) ℂ := hK.eigenvectorUnitary
  have hUU : Uᴴ * U = (1 : Matrix (Fin m) (Fin m) ℂ) :=
    Unitary.star_mul_self_of_mem hK.eigenvectorUnitary.2
  have hUK : Uᴴ * K * U = Matrix.diagonal (fun j : Fin m ↦ (hK.eigenvalues j : ℂ)) := by
    ext i j
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_apply] using congrFun (congrFun hK.conjStarAlgAut_star_eigenvectorUnitary i) j
  have hblk (P Q : Matrix (Fin n) (Fin n) ℂ) :
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Uᴴ) * (P ⊗ₖ 1 + Q ⊗ₖ K) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ U) =
        P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) +
          Q ⊗ₖ Matrix.diagonal (fun j : Fin m ↦ (hK.eigenvalues j : ℂ)) := by
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, hUU, hUK]
  rw [spatialModeUnitary_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hblk P₁₁ Q₁₁, hblk P₁₂ Q₁₂, hblk P₂₁ Q₂₁, hblk P₂₂ Q₂₂]
  ext ⟨j, x⟩ ⟨j', y⟩; rcases x with l | l <;> rcases y with l' | l' <;>
    (rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagLeft_apply]
     by_cases hj : j = j'
     · subst hj; simp [mul_comm]
     · simp [hj])

private lemma spectrum_blockDiagLeft_eq_iUnion {ι J : Type*} [DecidableEq ι] [Fintype ι]
    [DecidableEq J] [Fintype J] (B : ι → Matrix J J ℂ) :
    spectrum ℂ (Matrix.blockDiagLeft B) = ⋃ i : ι, spectrum ℂ (B i) := by
  ext z
  have hsub : (algebraMap ℂ (Matrix (ι × J) (ι × J) ℂ) z - Matrix.blockDiagLeft B) =
      Matrix.blockDiagLeft (fun i ↦ algebraMap ℂ (Matrix J J ℂ) z - B i) := by
    ext ⟨i, j⟩ ⟨i', j'⟩; simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Matrix.blockDiagLeft_apply]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  simp only [spectrum.mem_iff, hsub, Matrix.isUnit_blockDiagLeft_iff, not_forall, Set.mem_iUnion]

/-- If `W` is unitary and reindexing `Wᴴ * M * W` yields `Matrix.blockDiagLeft B`, then the
spectrum of `M` over `ℂ` equals `⋃ j, spectrum ℂ (B j)`. -/
theorem spectrum_eq_of_reindex_conj_eq_blockDiagLeft {Idx J : Type*} {m : ℕ}
    [DecidableEq Idx] [Fintype Idx] [DecidableEq J] [Fintype J]
    {W M : Matrix Idx Idx ℂ} (hW : Wᴴ * W = 1) (e : Idx ≃ Fin m × J)
    (B : Fin m → Matrix J J ℂ)
    (hconj : Matrix.reindex e e (Wᴴ * M * W) = Matrix.blockDiagLeft B) :
    spectrum ℂ M = ⋃ j : Fin m, spectrum ℂ (B j) := by
  let u : (Matrix Idx Idx ℂ)ˣ := ⟨W, Wᴴ, mul_eq_one_comm.mp hW, hW⟩
  have hu : u⁻¹ * M * u = Wᴴ * M * W := rfl
  have hre : spectrum ℂ (Wᴴ * M * W) = spectrum ℂ (Matrix.blockDiagLeft B) := by
    rw [← hconj, ← Matrix.coe_reindexAlgEquiv ℂ ℂ e, AlgEquiv.spectrum_eq]
  rw [← spectrum.units_conjugate' (u := u) (a := M), hu, hre, spectrum_blockDiagLeft_eq_iUnion]

/-- Diagonalizability lift for a matrix unitarily reindexed into `Matrix.blockDiagLeft B`. -/
theorem exists_diagonalization_of_reindex_conj_eq_blockDiagLeft {Idx J : Type*} {m : ℕ}
    [DecidableEq Idx] [Fintype Idx] [DecidableEq J] [Fintype J]
    {W M : Matrix Idx Idx ℂ} (hW : Wᴴ * W = 1) (e : Idx ≃ Fin m × J) (B : Fin m → Matrix J J ℂ)
    (hconj : Matrix.reindex e e (Wᴴ * M * W) = Matrix.blockDiagLeft B) {S : Set ℂ}
    (hdiag : ∀ j : Fin m, ∃ (V : Matrix J J ℂ) (d : J → ℂ),
      IsUnit V ∧ B j = V * Matrix.diagonal d * V⁻¹ ∧ ∀ x, d x ∈ S) :
    ∃ (V : Matrix Idx Idx ℂ) (d : Idx → ℂ),
      IsUnit V ∧ M = V * Matrix.diagonal d * V⁻¹ ∧ ∀ x, d x ∈ S := by
  choose V_i d_i hV_unit hB_eq hd_mem using hdiag
  let V_blk : Matrix (Fin m × J) (Fin m × J) ℂ := Matrix.blockDiagLeft V_i
  let d_blk : Fin m × J → ℂ := fun p ↦ d_i p.1 p.2
  have hV_blk : IsUnit V_blk := (Matrix.isUnit_blockDiagLeft_iff V_i).mpr hV_unit
  have hD_blk : Matrix.blockDiagLeft (fun i ↦ Matrix.diagonal (d_i i)) = Matrix.diagonal d_blk := by
    ext ⟨i, j⟩ ⟨i', j'⟩; simp only [Matrix.blockDiagLeft_apply, Matrix.diagonal_apply,
      Prod.mk.injEq, d_blk]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  have hB_blk : Matrix.blockDiagLeft B = V_blk * Matrix.diagonal d_blk * V_blk⁻¹ := by
    rw [← hD_blk, show V_blk⁻¹ = Matrix.blockDiagLeft (fun i ↦ (V_i i)⁻¹) from
      Matrix.inv_blockDiagLeft hV_unit, Matrix.blockDiagLeft_mul, Matrix.blockDiagLeft_mul]
    exact congrArg Matrix.blockDiagLeft (funext hB_eq)
  let f := (Matrix.reindexAlgEquiv ℂ ℂ e).symm
  have hf_diag : f (Matrix.diagonal d_blk) = Matrix.diagonal (d_blk ∘ e) := by
    ext x y; simp only [f, Matrix.symm_reindexAlgEquiv, Matrix.coe_reindexAlgEquiv,
      Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.diagonal_apply,
      e.injective.eq_iff, Function.comp_apply]
  have hf_inv : f V_blk⁻¹ = (f V_blk)⁻¹ := by
    simp only [f, Matrix.symm_reindexAlgEquiv, Matrix.coe_reindexAlgEquiv, Matrix.inv_reindex]
  have hWM : Wᴴ * M * W = f V_blk * Matrix.diagonal (d_blk ∘ e) * (f V_blk)⁻¹ := by
    have h1 := congrArg f (hconj.trans hB_blk)
    have h2 : f (Matrix.reindex e e (Wᴴ * M * W)) = Wᴴ * M * W := by
      rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ e]
      exact (Matrix.reindexAlgEquiv ℂ ℂ e).symm_apply_apply _
    rw [h2, map_mul, map_mul, hf_diag, hf_inv] at h1; exact h1
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  refine ⟨W * f V_blk, d_blk ∘ e, (isUnit_of_mul_eq_one_pair hWW').1.mul (hV_blk.map f), ?_,
    fun x ↦ hd_mem (e x).1 (e x).2⟩
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hWW',
    show W * f V_blk * Matrix.diagonal (d_blk ∘ e) * ((f V_blk)⁻¹ * Wᴴ) =
      W * (f V_blk * Matrix.diagonal (d_blk ∘ e) * (f V_blk)⁻¹) * Wᴴ by
      simp only [Matrix.mul_assoc],
    ← hWM]
  calc M = (W * Wᴴ) * M * (W * Wᴴ) := by simp [hWW']
    _ = W * (Wᴴ * M * W) * Wᴴ := by simp only [Matrix.mul_assoc]

/-- Canceling common nonzero scalar factors `c j` under `spatialModeUnitary` conjugation. -/
theorem reindex_conj_inv_mul_eq_blockDiagLeft {n m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    {P A : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ}
    {Ps As : Fin m → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    {c : Fin m → ℂ} (hc : ∀ j : Fin m, c j ≠ 0) (hPs : ∀ j : Fin m, IsUnit (Ps j))
    (hP_conj : Matrix.reindex (modeIndexEquiv n m) (modeIndexEquiv n m)
      ((spatialModeUnitary n hK)ᴴ * P * spatialModeUnitary n hK) =
      Matrix.blockDiagLeft (fun j ↦ c j • Ps j))
    (hA_conj : Matrix.reindex (modeIndexEquiv n m) (modeIndexEquiv n m)
      ((spatialModeUnitary n hK)ᴴ * A * spatialModeUnitary n hK) =
      Matrix.blockDiagLeft (fun j ↦ c j • As j)) :
    Matrix.reindex (modeIndexEquiv n m) (modeIndexEquiv n m)
      ((spatialModeUnitary n hK)ᴴ * (P⁻¹ * A) * spatialModeUnitary n hK) =
      Matrix.blockDiagLeft (fun j ↦ (Ps j)⁻¹ * As j) := by
  let W := spatialModeUnitary n hK
  have hWW' : W * Wᴴ = 1 := spatialModeUnitary_mul_conjTranspose_self n hK
  have hWhinv : Wᴴ⁻¹ = W := Matrix.inv_eq_right_inv (spatialModeUnitary_conjTranspose_mul_self n hK)
  have hconj_inv : Wᴴ * P⁻¹ * W = (Wᴴ * P * W)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_spatialModeUnitary n hK, hWhinv,
      Matrix.mul_assoc]
  have hprod : Wᴴ * (P⁻¹ * A) * W = (Wᴴ * P * W)⁻¹ * (Wᴴ * A * W) := by
    rw [← hconj_inv]
    calc Wᴴ * (P⁻¹ * A) * W = Wᴴ * P⁻¹ * (W * Wᴴ) * A * W := by simp [hWW', Matrix.mul_assoc]
      _ = (Wᴴ * P⁻¹ * W) * (Wᴴ * A * W) := by simp only [Matrix.mul_assoc]
  have hblk_unit (j : Fin m) : IsUnit (c j • Ps j) := isUnit_smul_of_ne_zero (hc j) (hPs j)
  have hre_inv : Matrix.reindex (modeIndexEquiv n m) (modeIndexEquiv n m) (Wᴴ * P * W)⁻¹ =
      Matrix.blockDiagLeft (fun j ↦ (c j • Ps j)⁻¹) := by
    rw [← Matrix.inv_reindex, hP_conj, Matrix.inv_blockDiagLeft hblk_unit]
  rw [hprod, ← Matrix.coe_reindexAlgEquiv ℂ ℂ (modeIndexEquiv n m), map_mul,
    Matrix.coe_reindexAlgEquiv, hre_inv, hA_conj, Matrix.blockDiagLeft_mul]
  refine congrArg Matrix.blockDiagLeft (funext fun j ↦ ?_)
  have hcinv : (c j • Ps j)⁻¹ = (c j)⁻¹ • (Ps j)⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hc j), one_smul,
      Matrix.mul_nonsing_inv _ ((Ps j).isUnit_iff_isUnit_det.mp (hPs j))]
  rw [hcinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (hc j), one_smul]

/-- Factoring `(1 + τ σ)` out of `(I - S) + σ τ I` when `1 + τ * σ ≠ 0`. -/
theorem mode_shift_smul_eq {n : ℕ} {τ σ : ℝ} (hd : 1 + τ * σ ≠ 0)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    (1 - S) + (σ : ℂ) • (τ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      ((1 + τ * σ : ℝ) : ℂ) • (1 - ((1 + τ * σ)⁻¹ : ℂ) • S) := by
  have hdj : (1 : ℂ) + (τ : ℂ) * (σ : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [smul_sub]; push_cast
  rw [smul_smul (1 + (τ : ℂ) * (σ : ℂ)), mul_inv_cancel₀ hdj, one_smul]
  ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]; split_ifs <;> ring

/-- Scalar `2n × 2n` tracking preconditioner block `P_σ(α)` for parameters `φ, ψ`. -/
noncomputable def trackingScalarPrecond (n : ℕ) (α φ ψ : ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 - φ • Matrix.twistedShift n α) (ψ • 1)
    ((-ψ) • 1) (1 - φ • (Matrix.twistedShift n α)ᵀ)
theorem trackingScalarPrecond_def (n : ℕ) (α φ ψ : ℂ) :
    trackingScalarPrecond n α φ ψ = Matrix.fromBlocks (1 - φ • Matrix.twistedShift n α) (ψ • 1)
      ((-ψ) • 1) (1 - φ • (Matrix.twistedShift n α)ᵀ) := by rfl
@[simp, grind =] theorem trackingScalarPrecond_inl_inl (n : ℕ) (α φ ψ : ℂ) (i j : Fin n) :
    trackingScalarPrecond n α φ ψ (Sum.inl i) (Sum.inl j) =
      (1 - φ • Matrix.twistedShift n α) i j := by rfl
@[simp, grind =] theorem trackingScalarPrecond_inl_inr (n : ℕ) (α φ ψ : ℂ) (i j : Fin n) :
    trackingScalarPrecond n α φ ψ (Sum.inl i) (Sum.inr j) =
      (ψ • (1 : Matrix (Fin n) (Fin n) ℂ)) i j := by rfl
@[simp, grind =] theorem trackingScalarPrecond_inr_inl (n : ℕ) (α φ ψ : ℂ) (i j : Fin n) :
    trackingScalarPrecond n α φ ψ (Sum.inr i) (Sum.inl j) =
      ((-ψ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j := by rfl
@[simp, grind =] theorem trackingScalarPrecond_inr_inr (n : ℕ) (α φ ψ : ℂ) (i j : Fin n) :
    trackingScalarPrecond n α φ ψ (Sum.inr i) (Sum.inr j) =
      (1 - φ • (Matrix.twistedShift n α)ᵀ) i j := by rfl

/-- Scalar `2n × 2n` rescaled tracking all-at-once block `\widehat{A}_σ` for parameters `φ, ψ`. -/
noncomputable def trackingScalarAAO (n : ℕ) (φ ψ : ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 - φ • Matrix.subdiagShift n) (ψ • 1) ((-ψ) • 1)
    (1 - φ • (Matrix.subdiagShift n)ᵀ)
theorem trackingScalarAAO_def (n : ℕ) (φ ψ : ℂ) : trackingScalarAAO n φ ψ =
    Matrix.fromBlocks (1 - φ • Matrix.subdiagShift n) (ψ • 1) ((-ψ) • 1)
      (1 - φ • (Matrix.subdiagShift n)ᵀ) := by rfl
@[simp, grind =] theorem trackingScalarPrecond_zero (n : ℕ) (φ ψ : ℂ) :
    trackingScalarPrecond n 0 φ ψ = trackingScalarAAO n φ ψ := by
  rw [trackingScalarPrecond_def, Matrix.twistedShift_zero, trackingScalarAAO_def]
@[simp, grind =] theorem trackingScalarAAO_inl_inl (n : ℕ) (φ ψ : ℂ) (i j : Fin n) :
    trackingScalarAAO n φ ψ (Sum.inl i) (Sum.inl j) =
      (1 - φ • (Matrix.subdiagShift n : Matrix (Fin n) (Fin n) ℂ)) i j := by rfl
@[simp, grind =] theorem trackingScalarAAO_inl_inr (n : ℕ) (φ ψ : ℂ) (i j : Fin n) :
    trackingScalarAAO n φ ψ (Sum.inl i) (Sum.inr j) =
      (ψ • (1 : Matrix (Fin n) (Fin n) ℂ)) i j := by rfl
@[simp, grind =] theorem trackingScalarAAO_inr_inl (n : ℕ) (φ ψ : ℂ) (i j : Fin n) :
    trackingScalarAAO n φ ψ (Sum.inr i) (Sum.inl j) =
      ((-ψ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j := by rfl
@[simp, grind =] theorem trackingScalarAAO_inr_inr (n : ℕ) (φ ψ : ℂ) (i j : Fin n) :
    trackingScalarAAO n φ ψ (Sum.inr i) (Sum.inr j) =
      (1 - φ • (Matrix.subdiagShift n : Matrix (Fin n) (Fin n) ℂ)ᵀ) i j := by rfl

/-- Identity-plus-perturbation decomposition `P_σ(α)⁻¹ \widehat{A}_σ = I + P_σ(α)⁻¹ R_σ`. -/
theorem trackingScalarPrecond_inv_mul_eq_one_add {n : ℕ} {α φ ψ : ℂ}
    (hP : IsUnit (trackingScalarPrecond n α φ ψ)) :
    (trackingScalarPrecond n α φ ψ)⁻¹ * trackingScalarAAO n φ ψ =
      1 + (trackingScalarPrecond n α φ ψ)⁻¹ *
        (trackingScalarAAO n φ ψ - trackingScalarPrecond n α φ ψ) := by
  rw [Matrix.mul_sub,
    Matrix.nonsing_inv_mul _ ((trackingScalarPrecond n α φ ψ).isUnit_iff_isUnit_det.mp hP),
    add_sub_cancel]

private lemma reindex_conj_trackingPrecond_ofReal_eq {n m : ℕ} {τ γ : ℝ} (α : ℝ)
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0) :
    Matrix.reindex (modeIndexEquiv n m) (modeIndexEquiv n m)
      ((spatialModeUnitary n hK)ᴴ * trackingPrecond n m τ γ (α : ℂ) K * spatialModeUnitary n hK) =
      Matrix.blockDiagLeft (fun j : Fin m ↦ ((1 + τ * hK.eigenvalues j : ℝ) : ℂ) •
        trackingScalarPrecond n (α : ℂ) ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
          ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)) := by
  have hform : trackingPrecond n m τ γ (α : ℂ) K = Matrix.fromBlocks
      (alphaCirculantC n (α : ℂ) ⊗ₖ 1 + ((τ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ K)
      ((((τ / Real.sqrt γ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ 1 + 0 ⊗ₖ K)
      (((-((τ / Real.sqrt γ : ℝ) : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ 1 + 0 ⊗ₖ K)
      ((alphaCirculantC n (α : ℂ))ᵀ ⊗ₖ 1 + ((τ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ K) := by
    rw [trackingPrecond_def, hK.eq, conjTranspose_alphaCirculantC_ofReal]
    simp only [Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.zero_kronecker, add_zero]
  rw [hform, reindex_spatialModeUnitary_conj_kronecker hK]
  refine congrArg Matrix.blockDiagLeft (funext fun j ↦ ?_)
  have hdj : (1 : ℂ) + (τ : ℂ) * (hK.eigenvalues j : ℂ) ≠ 0 := by exact_mod_cast hd j
  have hψ : ((1 + τ * hK.eigenvalues j : ℝ) : ℂ) *
      ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ) = ((τ / Real.sqrt γ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]; push_cast
    linear_combination ((τ : ℂ) / (Real.sqrt γ : ℂ)) * mul_inv_cancel₀ hdj
  rw [trackingScalarPrecond_def, Matrix.fromBlocks_smul]; congr 1
  · rw [alphaCirculantC_def]; exact mode_shift_smul_eq (hd j) _
  · rw [smul_zero, add_zero, smul_smul, hψ]
  · rw [smul_zero, add_zero, smul_smul, mul_neg, hψ]
  · rw [alphaCirculantC_def, Matrix.transpose_sub, Matrix.transpose_one]
    exact mode_shift_smul_eq (hd j) _

/-- Invertibility of `trackingPrecond` from its scalar mode blocks when `K` is Hermitian. -/
theorem isUnit_trackingPrecond_of_isHermitian {n m : ℕ} {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hP : ∀ j : Fin m, IsUnit (trackingScalarPrecond n (α : ℂ) ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))) :
    IsUnit (trackingPrecond n m τ γ (α : ℂ) K) := by
  have hblk : IsUnit (Matrix.blockDiagLeft (fun j : Fin m ↦
      ((1 + τ * hK.eigenvalues j : ℝ) : ℂ) • trackingScalarPrecond n (α : ℂ)
        ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
        ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))) :=
    (Matrix.isUnit_blockDiagLeft_iff _).mpr fun j ↦
      isUnit_smul_of_ne_zero (Complex.ofReal_ne_zero.mpr (hd j)) (hP j)
  rw [← reindex_conj_trackingPrecond_ofReal_eq α hK hd, Matrix.reindex_apply,
    Matrix.isUnit_submatrix_equiv] at hblk
  have hU := isUnit_spatialModeUnitary n hK
  have hU' : IsUnit (spatialModeUnitary n hK)ᴴ := by
    rw [← inv_spatialModeUnitary]; exact Matrix.isUnit_nonsing_inv_iff.mpr hU
  rwa [IsUnit.mul_iff, and_iff_left hU, IsUnit.mul_iff, and_iff_right hU'] at hblk

/-- **Unitary spatial-mode block-diagonalization (tracking)** for Hermitian `K` and real `α`. -/
theorem reindex_conj_trackingPrecond_inv_mul_eq_blockDiagLeft {n m : ℕ} {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hP : ∀ j : Fin m, IsUnit (trackingScalarPrecond n (α : ℂ) ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))) :
    Matrix.reindex (modeIndexEquiv n m) (modeIndexEquiv n m)
      ((spatialModeUnitary n hK)ᴴ *
        ((trackingPrecond n m τ γ (α : ℂ) K)⁻¹ * trackingRescaledAAO n m τ γ K) *
        spatialModeUnitary n hK) =
      Matrix.blockDiagLeft (fun j : Fin m ↦
        (trackingScalarPrecond n (α : ℂ) ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
          ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))⁻¹ *
        trackingScalarAAO n ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
          ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)) := by
  refine reindex_conj_inv_mul_eq_blockDiagLeft hK (fun j ↦ Complex.ofReal_ne_zero.mpr (hd j)) hP
    (reindex_conj_trackingPrecond_ofReal_eq α hK hd) ?_
  simpa only [Complex.ofReal_zero, trackingPrecond_zero, trackingScalarPrecond_zero] using
    reindex_conj_trackingPrecond_ofReal_eq 0 hK hd

/-- **Spectral union theorem (tracking)** for Hermitian `K` and real `α`. -/
theorem spectrum_trackingPrecond_inv_mul_eq_iUnion {n m : ℕ} {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hP : ∀ j : Fin m, IsUnit (trackingScalarPrecond n (α : ℂ) ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))) :
    spectrum ℂ ((trackingPrecond n m τ γ (α : ℂ) K)⁻¹ * trackingRescaledAAO n m τ γ K) =
      ⋃ j : Fin m, spectrum ℂ ((trackingScalarPrecond n (α : ℂ) ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
        ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))⁻¹ *
        trackingScalarAAO n ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
          ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)) :=
  spectrum_eq_of_reindex_conj_eq_blockDiagLeft
    (spatialModeUnitary_conjTranspose_mul_self n hK) (modeIndexEquiv n m) _
    (reindex_conj_trackingPrecond_inv_mul_eq_blockDiagLeft hK hd hP)

/-- **Full diagonalizability lift (tracking)** for Hermitian `K` and real `α`. -/
theorem exists_diagonalization_trackingPrecond_inv_mul {n m : ℕ} {τ γ α : ℝ}
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K.IsHermitian)
    (hd : ∀ j : Fin m, 1 + τ * hK.eigenvalues j ≠ 0)
    (hP : ∀ j : Fin m, IsUnit (trackingScalarPrecond n (α : ℂ) ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
      ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ)))
    {S : Set ℂ}
    (hdiag : ∀ j : Fin m, ∃ (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
      (d : Fin n ⊕ Fin n → ℂ), IsUnit V ∧
      (trackingScalarPrecond n (α : ℂ) ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
        ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ))⁻¹ *
      trackingScalarAAO n ((1 + τ * hK.eigenvalues j)⁻¹ : ℂ)
        ((τ / Real.sqrt γ) * (1 + τ * hK.eigenvalues j)⁻¹ : ℂ) =
      V * Matrix.diagonal d * V⁻¹ ∧ ∀ x, d x ∈ S) :
    ∃ (V : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℂ)
      (d : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℂ), IsUnit V ∧
      (trackingPrecond n m τ γ (α : ℂ) K)⁻¹ * trackingRescaledAAO n m τ γ K =
        V * Matrix.diagonal d * V⁻¹ ∧ ∀ i, d i ∈ S :=
  exists_diagonalization_of_reindex_conj_eq_blockDiagLeft
    (spatialModeUnitary_conjTranspose_mul_self n hK) (modeIndexEquiv n m) _
    (reindex_conj_trackingPrecond_inv_mul_eq_blockDiagLeft hK hd hP) hdiag

end Papers.arxiv_2302_06406
