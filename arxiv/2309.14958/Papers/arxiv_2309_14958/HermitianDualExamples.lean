module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v2), https://arxiv.org/abs/2309.14958v2. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2309_14958.Hermitian

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Normalized Roots-of-Unity Phase Matrix and Imaginary Skew-Sign Matrix

This module formalizes the complex extremal matrix constructions for the spectral-norm distance to
the real diagonal subspace from Section 5 (Remark 4) and Section 6 of Mostafa Einollahzadeh,
*Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal*
(`arXiv:2309.14958v2`), covering the normalized roots-of-unity phase matrix, its diagonal unitary
conjugation to the imaginary skew-sign tournament matrix $E$, the exact spectral norm
$\|E\| = \cot(\frac{\pi}{2n})$ via discrete Fourier eigenvectors, and the trace-duality lower
bound establishing that zero is a nearest real diagonal matrix to $E$.

## Main declarations

- `rootsOfUnityPhaseMatrix`, `rootsOfUnityPhaseMatrix_def`, `rootsOfUnityPhaseMatrix_apply`,
  `diag_rootsOfUnityPhaseMatrix`, `isHermitian_rootsOfUnityPhaseMatrix`,
  `rootsOfUnityZeroDiag_apply_eq_one_sub_zpow`, `rootsOfUnityPhaseMatrix_apply_of_ne`,
  `offDiagMaxNorm_rootsOfUnityPhaseMatrix`: entrywise unit-modulus normalization of the rank-two
  roots-of-unity matrix `rootsOfUnityZeroDiag`.
- `imagSkewSignMatrix`, `imagSkewSignMatrix_def`, `imagSkewSignMatrix_apply`,
  `diag_imagSkewSignMatrix`, `isHermitian_imagSkewSignMatrix`,
  `offDiagMaxNorm_imagSkewSignMatrix`: the Hermitian imaginary skew-sign tournament matrix $E$
  with $+i$ below the diagonal and $-i$ above the diagonal.
- `rootsOfUnityDiagUnitary`, `rootsOfUnityDiagUnitary_def`, `rootsOfUnityDiagUnitary_apply`,
  `rootsOfUnityDiagUnitary_mem_unitaryGroup`,
  `rootsOfUnityPhaseMatrix_eq_neg_conj_imagSkewSignMatrix`,
  `opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq`,
  `setOf_opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq`: diagonal unitary conjugation relating
  `rootsOfUnityPhaseMatrix` and `imagSkewSignMatrix` and identifying their spectral-norm distances
  to real diagonal matrices.
- `imagSkewSignMatrix_mulVec_exp`, `opNorm_imagSkewSignMatrix`,
  `cot_pi_div_two_mul_le_opNorm_imagSkewSignMatrix_sub_diagonal`,
  `isLeast_opNorm_imagSkewSignMatrix_sub_diagonal`,
  `opNorm_imagSkewSignMatrix_le_opNorm_sub_diagonal`,
  `sInf_opNorm_imagSkewSignMatrix_sub_diagonal_eq`,
  `isLeast_opNorm_rootsOfUnityPhaseMatrix_sub_diagonal`,
  `sInf_opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq`: exact spectral norm
  $\|E\| = \cot(\frac{\pi}{2n})$, trace-duality diagonal approximation lower bound, and extremal
  dual-ratio attainment.

## Source correspondence

Source: Mostafa Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with
zero diagonal*, `arXiv:2309.14958v2`. All declarations below
reside in `namespace Papers.arxiv_2309_14958`.

- Section 5, Remark 4 (equation `\label{remf}`): `rootsOfUnityPhaseMatrix` through
  `setOf_opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq`.
- Section 6: `imagSkewSignMatrix_mulVec_exp` through
  `sInf_opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14958

open Set Matrix
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace MatrixOrder ComplexOrder

/-! ### Normalized Roots-of-Unity Phase Matrix and Imaginary Skew-Sign Matrix -/

section RootsOfUnityAndTournament

/-- The zero-diagonal complex matrix obtained by normalizing each off-diagonal entry of
`rootsOfUnityZeroDiag n` to unit modulus. -/
noncomputable def rootsOfUnityPhaseMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    if i = j then 0 else rootsOfUnityZeroDiag n i j / (‖rootsOfUnityZeroDiag n i j‖ : ℂ)

/-- Definitional expansion of `rootsOfUnityPhaseMatrix`. -/
theorem rootsOfUnityPhaseMatrix_def (n : ℕ) :
    rootsOfUnityPhaseMatrix n = Matrix.of fun i j : Fin n ↦
      if i = j then 0 else rootsOfUnityZeroDiag n i j / (‖rootsOfUnityZeroDiag n i j‖ : ℂ) := (rfl)

@[simp, grind =] theorem rootsOfUnityPhaseMatrix_apply {n : ℕ} (i j : Fin n) :
    rootsOfUnityPhaseMatrix n i j =
      if i = j then 0 else rootsOfUnityZeroDiag n i j / (‖rootsOfUnityZeroDiag n i j‖ : ℂ) := (rfl)

@[simp] theorem diag_rootsOfUnityPhaseMatrix (n : ℕ) : (rootsOfUnityPhaseMatrix n).diag = 0 := by
  ext i; simp

/-- `rootsOfUnityPhaseMatrix n` is Hermitian for every `n : ℕ`. -/
theorem isHermitian_rootsOfUnityPhaseMatrix (n : ℕ) : (rootsOfUnityPhaseMatrix n).IsHermitian := by
  ext i j; rw [conjTranspose_apply, rootsOfUnityPhaseMatrix_apply, rootsOfUnityPhaseMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_ofReal]
    have hconj : starRingEnd ℂ (rootsOfUnityZeroDiag n j i) = rootsOfUnityZeroDiag n i j := by
      simpa [conjTranspose_apply] using (isHermitian_rootsOfUnityZeroDiag n).apply i j
    rw [hconj, show ‖rootsOfUnityZeroDiag n j i‖ = ‖rootsOfUnityZeroDiag n i j‖ by
      rw [← hconj, Complex.norm_conj]]

/-- Closed-form integer-power expression for `rootsOfUnityZeroDiag n`: for
$\zeta = \exp(i\pi / n)$, `(rootsOfUnityZeroDiag n) i j = 1 - ζ ^ (2 * (i - j))`. -/
theorem rootsOfUnityZeroDiag_apply_eq_one_sub_zpow {n : ℕ} (i j : Fin n) :
    rootsOfUnityZeroDiag n i j =
      1 - Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ (2 * ((i : ℤ) - (j : ℤ))) := by
  rw [rootsOfUnityZeroDiag_apply, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_int_mul]
  congr 2; simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  push_cast; ring

private lemma one_sub_exp_two_mul_I (θ : ℝ) :
    1 - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
      -Complex.I * Complex.exp ((θ : ℂ) * Complex.I) * ((2 * Real.sin θ : ℝ) : ℂ) := by
  rw [show (1 : ℂ) - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
      show (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_zero],
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma sin_fin_sub_pos {n : ℕ} {i j : Fin n} (hlt : i < j) :
    0 < Real.sin (((j : ℝ) - (i : ℝ)) * Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have := Nat.zero_lt_of_lt j.isLt; positivity
  have hsub_pos : (0 : ℝ) < (j : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
  have hj : (j : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
  have hi : (0 : ℝ) ≤ (i : ℝ) := by positivity
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hn_pos).mpr
    (by nlinarith [Real.pi_pos]))

/-- Closed-form phase evaluation of `rootsOfUnityPhaseMatrix n` off the main diagonal: for
`i ≠ j` in `Fin n` and $\zeta = \exp(i\pi / n)$,
`(rootsOfUnityPhaseMatrix n) i j = -i * ζ ^ (i - j) * (if i < j then -1 else 1)`. -/
theorem rootsOfUnityPhaseMatrix_apply_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    rootsOfUnityPhaseMatrix n i j =
      -Complex.I * Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ ((i : ℤ) - (j : ℤ)) *
        (if i < j then -1 else 1) := by
  set θ : ℝ := ((i : ℝ) - (j : ℝ)) * Real.pi / (n : ℝ)
  have hentry : rootsOfUnityZeroDiag n i j =
      -Complex.I * Complex.exp ((θ : ℂ) * Complex.I) * ((2 * Real.sin θ : ℝ) : ℂ) := by
    rw [rootsOfUnityZeroDiag_apply_eq_one_sub_zpow,
      show Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ (2 * ((i : ℤ) - (j : ℤ))) =
        Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) by
        rw [← Complex.exp_int_mul]; congr 1; dsimp [θ]; push_cast; ring,
      one_sub_exp_two_mul_I]
  have hnorm_entry : ‖rootsOfUnityZeroDiag n i j‖ = |2 * Real.sin θ| := by
    rw [hentry, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
      one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [rootsOfUnityPhaseMatrix_apply, ite_eq_right hij, hnorm_entry, hentry,
    show Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ ((i : ℤ) - (j : ℤ)) =
      Complex.exp ((θ : ℂ) * Complex.I) by
      rw [← Complex.exp_int_mul]; congr 1; dsimp [θ]; push_cast; ring,
    mul_div_assoc, ← Complex.ofReal_div]; congr 1
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hpos := sin_fin_sub_pos hlt
    rw [show ((j : ℝ) - (i : ℝ)) * Real.pi / (n : ℝ) = -θ by dsimp [θ]; ring, Real.sin_neg] at hpos
    have h2sin_neg : 2 * Real.sin θ < 0 := by linarith
    rw [ite_eq_left hlt, abs_of_neg h2sin_neg, div_neg_self h2sin_neg.ne]; simp
  · have h2sin_pos : 0 < 2 * Real.sin θ := by linarith [sin_fin_sub_pos hgt]
    rw [ite_eq_right (not_lt.mpr hgt.le), abs_of_pos h2sin_pos, div_self h2sin_pos.ne']; simp

private lemma norm_rootsOfUnityPhaseMatrix_apply_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖rootsOfUnityPhaseMatrix n i j‖ = 1 := by
  rw [rootsOfUnityPhaseMatrix_apply_of_ne hij, norm_mul, norm_mul, norm_neg, Complex.norm_I,
    one_mul, norm_zpow, show ‖Complex.exp (Real.pi / (n : ℝ) * Complex.I)‖ = 1 by
      exact_mod_cast Complex.norm_exp_ofReal_mul_I (Real.pi / (n : ℝ))]
  split_ifs <;> simp

/-- For `1 < n`, `rootsOfUnityPhaseMatrix n` has off-diagonal maximum norm `1`. -/
theorem offDiagMaxNorm_rootsOfUnityPhaseMatrix {n : ℕ} (hn : 1 < n) :
    offDiagMaxNorm (rootsOfUnityPhaseMatrix n) = 1 := by
  refine le_antisymm ((offDiagMaxNorm_le_iff zero_le_one).mpr fun i j hij ↦
    (norm_rootsOfUnityPhaseMatrix_apply_of_ne hij).le) ?_
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp
  simpa only [norm_rootsOfUnityPhaseMatrix_apply_of_ne hij] using
    norm_le_offDiagMaxNorm_of_ne (rootsOfUnityPhaseMatrix n) hij

/-- The $n \times n$ Hermitian imaginary skew-sign tournament matrix $E$ with zero diagonal, $+i$
strictly below the main diagonal (`j < i`), and $-i$ strictly above the main diagonal (`i < j`). -/
def imagSkewSignMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦ if i = j then 0 else if j < i then Complex.I else -Complex.I

/-- Definitional expansion of `imagSkewSignMatrix`. -/
theorem imagSkewSignMatrix_def (n : ℕ) :
    imagSkewSignMatrix n = Matrix.of fun i j : Fin n ↦
      if i = j then 0 else if j < i then Complex.I else -Complex.I := (rfl)

@[simp, grind =] theorem imagSkewSignMatrix_apply {n : ℕ} (i j : Fin n) :
    imagSkewSignMatrix n i j =
      if i = j then 0 else if j < i then Complex.I else -Complex.I := (rfl)

@[simp] theorem diag_imagSkewSignMatrix (n : ℕ) : (imagSkewSignMatrix n).diag = 0 := by ext i; simp

/-- `imagSkewSignMatrix n` is Hermitian for every `n : ℕ`. -/
theorem isHermitian_imagSkewSignMatrix (n : ℕ) : (imagSkewSignMatrix n).IsHermitian := by
  ext i j; rw [conjTranspose_apply, imagSkewSignMatrix_apply, imagSkewSignMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, hij.ne', hij, not_lt.mpr hij.le]
  · simp
  · simp [hji.ne, hji.ne', hji, not_lt.mpr hji.le]

/-- For `1 < n`, `imagSkewSignMatrix n` has off-diagonal maximum norm `1`. -/
theorem offDiagMaxNorm_imagSkewSignMatrix {n : ℕ} (hn : 1 < n) :
    offDiagMaxNorm (imagSkewSignMatrix n) = 1 := by
  refine le_antisymm ((offDiagMaxNorm_le_iff zero_le_one).mpr fun i j hij ↦ ?_) ?_
  · rw [imagSkewSignMatrix_apply, ite_eq_right hij]; split_ifs <;> simp
  · have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp
    simpa [imagSkewSignMatrix_apply, hij] using
      norm_le_offDiagMaxNorm_of_ne (imagSkewSignMatrix n) hij

/-- The diagonal unitary matrix $\mathrm{diag}(\zeta, \zeta^2, \dots, \zeta^n) \in M_n(\mathbb{C})$
for $\zeta = \exp(i\pi / n)$. -/
noncomputable def rootsOfUnityDiagUnitary (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun k : Fin n ↦ Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ ((k : ℕ) + 1)

/-- Definitional expansion of `rootsOfUnityDiagUnitary`. -/
theorem rootsOfUnityDiagUnitary_def (n : ℕ) :
    rootsOfUnityDiagUnitary n =
      diagonal fun k : Fin n ↦ Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ ((k : ℕ) + 1) := (rfl)

@[simp, grind =] theorem rootsOfUnityDiagUnitary_apply {n : ℕ} (i j : Fin n) :
    rootsOfUnityDiagUnitary n i j =
      if i = j then Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ ((i : ℕ) + 1) else 0 := by
  rw [rootsOfUnityDiagUnitary_def, diagonal_apply]

private lemma mul_star_rootsOfUnityDiagUnitary_diag {n : ℕ} (k : Fin n) :
    Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ ((k : ℕ) + 1) *
      star (Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ ((k : ℕ) + 1)) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_pow]
  have hζ : ‖Complex.exp (Real.pi / (n : ℝ) * Complex.I)‖ = 1 := by
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (Real.pi / (n : ℝ))
  rw [hζ]; norm_num

/-- `rootsOfUnityDiagUnitary n` belongs to the unitary group `unitaryGroup (Fin n) ℂ`. -/
theorem rootsOfUnityDiagUnitary_mem_unitaryGroup (n : ℕ) :
    rootsOfUnityDiagUnitary n ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, rootsOfUnityDiagUnitary_def, star_eq_conjTranspose,
    diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [show (fun k : Fin n ↦ Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ ((k : ℕ) + 1) *
      (star fun m : Fin n ↦ Complex.exp (Real.pi / (n : ℝ) * Complex.I) ^ ((m : ℕ) + 1)) k) = 1 by
    ext k; exact mul_star_rootsOfUnityDiagUnitary_diag k]; simp

/-- Unitary conjugation identity relating `rootsOfUnityPhaseMatrix n` and
`imagSkewSignMatrix n`. -/
theorem rootsOfUnityPhaseMatrix_eq_neg_conj_imagSkewSignMatrix (n : ℕ) :
    rootsOfUnityPhaseMatrix n =
      -(rootsOfUnityDiagUnitary n * imagSkewSignMatrix n * (rootsOfUnityDiagUnitary n)ᴴ) := by
  ext i j; rw [Matrix.neg_apply, rootsOfUnityDiagUnitary_def, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul]
  by_cases hij : i = j
  · subst hij; simp
  · rw [rootsOfUnityPhaseMatrix_apply_of_ne hij, imagSkewSignMatrix_apply, ite_eq_right hij,
      Pi.star_apply]
    set ζ : ℂ := Complex.exp (Real.pi / (n : ℝ) * Complex.I)
    have hzpow : ζ ^ ((i : ℕ) + 1) * star (ζ ^ ((j : ℕ) + 1)) = ζ ^ ((i : ℤ) - (j : ℤ)) := by
      rw [Complex.star_def]; dsimp only [ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add,
        ← Complex.exp_int_mul]; congr 1
      simp only [map_mul, map_natCast, map_div₀, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      push_cast; ring
    rw [show -(ζ ^ ((i : ℕ) + 1) * (if j < i then Complex.I else -Complex.I) *
        star (ζ ^ ((j : ℕ) + 1))) = -(if j < i then Complex.I else -Complex.I) *
          (ζ ^ ((i : ℕ) + 1) * star (ζ ^ ((j : ℕ) + 1))) by ring, hzpow]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le)]; ring
    · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]; ring

/-- Diagonal unitary conjugation identifies `‖rootsOfUnityPhaseMatrix n - diagonal d‖` with
`‖imagSkewSignMatrix n + diagonal d‖` for every real diagonal vector `d : Fin n → ℝ`. -/
theorem opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq {n : ℕ} (d : Fin n → ℝ) :
    ‖rootsOfUnityPhaseMatrix n - diagonal (fun k ↦ (d k : ℂ))‖ =
      ‖imagSkewSignMatrix n + diagonal (fun k ↦ (d k : ℂ))‖ := by
  let U : unitaryGroup (Fin n) ℂ :=
    ⟨rootsOfUnityDiagUnitary n, rootsOfUnityDiagUnitary_mem_unitaryGroup n⟩
  have hD_conj : rootsOfUnityDiagUnitary n * diagonal (fun k ↦ (d k : ℂ)) *
      (rootsOfUnityDiagUnitary n)ᴴ = diagonal (fun k ↦ (d k : ℂ)) := by
    rw [rootsOfUnityDiagUnitary_def, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal]; congr 1; ext k
    rw [Pi.star_apply, mul_right_comm _ (d k : ℂ), mul_star_rootsOfUnityDiagUnitary_diag k, one_mul]
  have hrew : rootsOfUnityPhaseMatrix n - diagonal (fun k ↦ (d k : ℂ)) =
      -((U : Matrix (Fin n) (Fin n) ℂ) * (imagSkewSignMatrix n + diagonal (fun k ↦ (d k : ℂ))) *
        ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [rootsOfUnityPhaseMatrix_eq_neg_conj_imagSkewSignMatrix n]
    conv_lhs => rw [← hD_conj]
    rw [Unitary.coe_star]; simp only [U, star_eq_conjTranspose, mul_add, add_mul]; abel
  rw [hrew, norm_neg, CStarRing.norm_mul_coe_unitary _ (star U),
    CStarRing.norm_coe_unitary_mul U _]

/-- `rootsOfUnityPhaseMatrix n` and `imagSkewSignMatrix n` generate the exact same set
of spectral distances to real diagonal matrices. -/
theorem setOf_opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq (n : ℕ) :
    {t : ℝ | ∃ d : Fin n → ℝ, t = ‖rootsOfUnityPhaseMatrix n - diagonal (fun k ↦ (d k : ℂ))‖} =
    {t : ℝ | ∃ d : Fin n → ℝ, t = ‖imagSkewSignMatrix n - diagonal (fun k ↦ (d k : ℂ))‖} := by
  ext t; simp only [Set.mem_ofPred_eq]
  have hneg : ∀ d : Fin n → ℝ, diagonal (fun k ↦ ((-d) k : ℂ)) = -diagonal (fun k ↦ (d k : ℂ)) :=
    fun d ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨-d, by
      rw [hd, opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq d, hneg, sub_neg_eq_add]⟩,
    fun ⟨d, hd⟩ ↦ ⟨-d, by
      rw [hd, opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq (-d), hneg, ← sub_eq_add_neg]⟩⟩

/-! ### Spectral Norm and Nearest-Diagonal Optimality of `imagSkewSignMatrix` -/

private lemma exp_two_mul_I_add_one (θ : ℝ) :
    Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) + 1 =
      Complex.exp ((θ : ℂ) * Complex.I) * (2 * (Real.cos θ : ℂ)) := by
  have hfac : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) + 1 =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero]
  rw [hfac, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_two_mul_I_sub_one (θ : ℝ) :
    Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin θ : ℂ)) := by
  rw [show Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1 =
      -(1 - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) by ring,
    one_sub_exp_two_mul_I, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

private lemma exp_two_mul_I_sub_one_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1 ≠ 0 := by
  rw [exp_two_mul_I_sub_one]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin))

private lemma sum_skew_geom_mul {n kv : ℕ} (hkv : kv < n) {ζ : ℂ} (hζn : ζ ^ n = -1) :
    (∑ j ∈ Finset.range n,
        (if j < kv then ζ ^ j else if j = kv then 0 else -(ζ ^ j))) * (ζ - 1) =
      ζ ^ kv * (ζ + 1) := by
  set r : ℕ := n - (kv + 1)
  have hr : kv + 1 + r = n := by omega
  rw [← hr, Finset.sum_range_add, Finset.sum_range_succ]
  have hs1 : (∑ j ∈ Finset.range kv, (if j < kv then ζ ^ j else if j = kv then 0 else -(ζ ^ j))) =
      ∑ j ∈ Finset.range kv, ζ ^ j :=
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
  have hs3 : (∑ t ∈ Finset.range r, (if kv + 1 + t < kv then ζ ^ (kv + 1 + t)
      else if kv + 1 + t = kv then 0 else -(ζ ^ (kv + 1 + t)))) =
      -(ζ ^ (kv + 1)) * ∑ t ∈ Finset.range r, ζ ^ t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), pow_add]; ring
  rw [hs1, show (if kv < kv then ζ ^ kv else if kv = kv then 0 else -(ζ ^ kv)) = 0 by simp,
    add_zero, hs3, add_mul, geom_sum_mul, mul_assoc, geom_sum_mul, neg_mul,
    show ζ ^ (kv + 1) * (ζ ^ r - 1) = ζ ^ (kv + 1 + r) - ζ ^ (kv + 1) by
      rw [mul_sub, ← pow_add, mul_one], hr, hζn, pow_succ]; ring

private lemma odd_angle_pos_and_lt_pi {n : ℕ} (hn : 1 < n) (m : Fin n) :
    0 < (2 * (m : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) ∧
      (2 * (m : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) < Real.pi := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hm_real : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast m.isLt
  exact ⟨div_pos (mul_pos (by linarith) Real.pi_pos) hn_pos,
    (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩

/-- Explicit eigenvector action of `imagSkewSignMatrix n` on the odd-root exponential vectors
$v_m(k) = \exp(\frac{(2m + 1)\pi}{n} k i)$ for $n > 1$:
`imagSkewSignMatrix n *ᵥ v_m = cot((2m + 1)π / (2n)) • v_m`. -/
theorem imagSkewSignMatrix_mulVec_exp {n : ℕ} (hn : 1 < n) (m : Fin n) :
    imagSkewSignMatrix n *ᵥ (fun k : Fin n ↦
        Complex.exp (((2 * (m : ℝ) + 1) * Real.pi / (n : ℝ)) * (k : ℝ) * Complex.I)) =
      (Real.cot ((2 * (m : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) : ℂ) • fun k : Fin n ↦
        Complex.exp (((2 * (m : ℝ) + 1) * Real.pi / (n : ℝ)) * (k : ℝ) * Complex.I) := by
  set θ : ℝ := (2 * (m : ℝ) + 1) * Real.pi / (2 * (n : ℝ))
  set ζ : ℂ := Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
  have hθ_bounds := odd_angle_pos_and_lt_pi hn m
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_bounds.1 hθ_bounds.2).ne'
  have hζ_sub_ne : ζ - 1 ≠ 0 := exp_two_mul_I_sub_one_ne_zero hsin_ne
  have hcot : Complex.I * ((ζ + 1) / (ζ - 1)) = (Real.cot θ : ℂ) := by
    dsimp [ζ]; rw [exp_two_mul_I_add_one, exp_two_mul_I_sub_one, Real.cot_eq_cos_div_sin,
      Complex.ofReal_div (Real.cos θ) (Real.sin θ)]
    field_simp [Complex.exp_ne_zero ((θ : ℂ) * Complex.I),
      mul_ne_zero two_ne_zero Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hsin_ne]
  have hpow : ∀ k : ℕ,
      Complex.exp (((2 * (m : ℝ) + 1) * Real.pi / (n : ℝ)) * (k : ℝ) * Complex.I) = ζ ^ k := by
    intro k; dsimp [ζ, θ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζ_pow_n : ζ ^ n = -1 := by
    rw [← hpow n]
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have harg : (2 * ((m : ℕ) : ℂ) + 1) * (Real.pi : ℂ) / (n : ℂ) * (n : ℂ) * Complex.I =
        ((m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp [hn_ne]
    rw [show Complex.exp (((2 * (m : ℝ) + 1) * Real.pi / (n : ℝ)) * (n : ℝ) * Complex.I) =
        Complex.exp ((2 * ((m : ℕ) : ℂ) + 1) * (Real.pi : ℂ) / (n : ℂ) * (n : ℂ) * Complex.I) by
      congr 1, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_pi_mul_I]
  ext k; simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hpow]
  have hterm_j : ∀ j : Fin n, imagSkewSignMatrix n k j * ζ ^ (j : ℕ) =
      Complex.I * (if (j : ℕ) < (k : ℕ) then ζ ^ (j : ℕ)
        else if (j : ℕ) = (k : ℕ) then 0 else -(ζ ^ (j : ℕ))) := fun j ↦ by
    rw [imagSkewSignMatrix_apply]
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · have hv : (j : ℕ) < (k : ℕ) := hlt; simp [hlt, hlt.ne', hv]
    · simp
    · have hv : (k : ℕ) < (j : ℕ) := hgt; simp [not_lt.mpr hgt.le, hgt.ne, not_lt.mpr hv.le, hv.ne']
  simp_rw [hterm_j, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ if j < (k : ℕ) then ζ ^ j else if j = (k : ℕ) then 0 else -(ζ ^ j)) n,
    (by rw [← mul_div_assoc, eq_div_iff hζ_sub_ne]; exact sum_skew_geom_mul k.isLt hζ_pow_n :
      (∑ j ∈ Finset.range n,
        (if j < (k : ℕ) then ζ ^ j else if j = (k : ℕ) then 0 else -(ζ ^ j))) =
        ζ ^ (k : ℕ) * ((ζ + 1) / (ζ - 1))), ← hcot]; ring

private lemma oddFourierUnitary_mem_unitaryGroup {n : ℕ} (hn : 1 < n) :
    (Matrix.of fun k m : Fin n ↦ (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
      Complex.exp (((2 * (m : ℝ) + 1) * Real.pi / (n : ℝ)) * (k : ℝ) * Complex.I)) ∈
      unitaryGroup (Fin n) ℂ := by
  let W : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k m : Fin n ↦ (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
    Complex.exp (((2 * (m : ℝ) + 1) * Real.pi / (n : ℝ)) * (k : ℝ) * Complex.I)
  change W ∈ unitaryGroup (Fin n) ℂ; rw [mem_unitaryGroup_iff']
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  ext m₁ m₂; rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin n, Wᴴ m₁ k * W k m₂ = (n : ℂ)⁻¹ *
      Complex.exp (2 * ((m₂ : ℝ) - (m₁ : ℝ)) * Real.pi / (n : ℝ) * Complex.I) ^ (k : ℕ) := by
    intro k; dsimp only [W]
    rw [conjTranspose_apply, of_apply, of_apply, Complex.star_def, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, ← Complex.exp_nat_mul, mul_mul_mul_comm,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn_pos.le, Complex.ofReal_inv,
      Complex.ofReal_natCast, ← Complex.exp_add]
    congr 2; simp only [map_mul, map_div₀, map_add, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_natCast, Complex.conj_I, mul_neg]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hm : m₁ = m₂
  · subst hm; simp [hn_c]
  · rw [ite_eq_right hm]
    set φ : ℝ := ((m₂ : ℝ) - (m₁ : ℝ)) * Real.pi / (n : ℝ)
    set ω : ℂ := Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I)
    rw [show Complex.exp (2 * ((m₂ : ℝ) - (m₁ : ℝ)) * Real.pi / (n : ℝ) * Complex.I) = ω by
      dsimp [ω, φ]; congr 1; push_cast; ring, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ω ^ k) n]
    have hω_pow : ω ^ n = 1 := by
      dsimp [ω, φ]; rw [← Complex.exp_nat_mul,
        show (n : ℂ) * (((2 * (((m₂ : ℝ) - (m₁ : ℝ)) * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; field_simp [hn_c], Complex.exp_int_mul_two_pi_mul_I]
    have hsin_ne : Real.sin φ ≠ 0 := by
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · exact (sin_fin_sub_pos hlt).ne'
      · have hs := sin_fin_sub_pos hgt
        rw [show ((m₁ : ℝ) - (m₂ : ℝ)) * Real.pi / (n : ℝ) = -φ by dsimp [φ]; ring,
          Real.sin_neg] at hs; linarith
    have hmul : (∑ k ∈ Finset.range n, ω ^ k) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hω_pow, sub_self]
    rw [(mul_eq_zero.mp hmul).resolve_right (exp_two_mul_I_sub_one_ne_zero hsin_ne), mul_zero]

private lemma abs_cot_odd_angle_le {n : ℕ} (hn : 1 < n) (m : Fin n) :
    |Real.cot ((2 * (m : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))| ≤
      Real.cot (Real.pi / (2 * (n : ℝ))) := by
  set α : ℝ := Real.pi / (2 * (n : ℝ))
  set θ : ℝ := (2 * (m : ℝ) + 1) * Real.pi / (2 * (n : ℝ))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt_half : α < Real.pi / 2 := by
    dsimp [α]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hsin_α_pos := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hcos_α_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt_half⟩
  have hα_le_θ : α ≤ θ := by
    dsimp [α, θ]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith [Real.pi_pos]
  have hθ_le_pi_sub_α : θ ≤ Real.pi - α := by
    dsimp [α, θ]; have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast m.isLt
    rw [show Real.pi - Real.pi / (2 * (n : ℝ)) = (2 * (n : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) by
      field_simp [show 2 * (n : ℝ) ≠ 0 by positivity]]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
  have hsin_le : Real.sin α ≤ Real.sin θ := by
    rcases le_total θ (Real.pi / 2) with hθ_half | hθ_half
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_half hα_le_θ
    · rw [← Real.sin_pi_sub θ]; exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hsin_θ_pos : 0 < Real.sin θ := lt_of_lt_of_le hsin_α_pos hsin_le
  have hcos_le : |Real.cos θ| ≤ Real.cos α := by
    have habs := Real.sqrt_le_sqrt (show Real.cos θ ^ 2 ≤ Real.cos α ^ 2 by
      linarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq α,
        pow_le_pow_left₀ hsin_α_pos.le hsin_le 2])
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hcos_α_pos.le] at habs
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hsin_θ_pos]
  exact (div_le_div_of_nonneg_right hcos_le hsin_θ_pos.le).trans
    (div_le_div_of_nonneg_left hcos_α_pos.le hsin_α_pos hsin_le)

/-- For `1 < n`, the spectral norm of `imagSkewSignMatrix n` equals `cot(π / (2 * n))`. -/
theorem opNorm_imagSkewSignMatrix {n : ℕ} (hn : 1 < n) :
    ‖imagSkewSignMatrix n‖ = Real.cot (Real.pi / (2 * (n : ℝ))) := by
  let W : unitaryGroup (Fin n) ℂ :=
    ⟨Matrix.of fun k m : Fin n ↦ (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
      Complex.exp (((2 * (m : ℝ) + 1) * Real.pi / (n : ℝ)) * (k : ℝ) * Complex.I),
      oddFourierUnitary_mem_unitaryGroup hn⟩
  let d : Fin n → ℂ := fun m ↦ (Real.cot ((2 * (m : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) : ℂ)
  have hEW : imagSkewSignMatrix n * (W : Matrix (Fin n) (Fin n) ℂ) =
      (W : Matrix (Fin n) (Fin n) ℂ) * diagonal d := by
    ext k m; rw [Matrix.mul_apply, mul_diagonal]
    have hm := congr_fun (imagSkewSignMatrix_mulVec_exp hn m) k
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hm
    rw [show (∑ j, imagSkewSignMatrix n k j * (W : Matrix (Fin n) (Fin n) ℂ) j m) =
        (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * ∑ j, imagSkewSignMatrix n k j *
          Complex.exp (((2 * (m : ℝ) + 1) * Real.pi / (n : ℝ)) * (j : ℝ) * Complex.I) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [W, of_apply]; ring,
      hm]; simp only [W, d, of_apply]; ring
  have hdiag_eq : imagSkewSignMatrix n = (W : Matrix (Fin n) (Fin n) ℂ) * diagonal d *
      ((star W : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← hEW, Matrix.mul_assoc, Unitary.coe_mul_star_self W, Matrix.mul_one]
  rw [hdiag_eq, CStarRing.norm_mul_coe_unitary _ (star W), CStarRing.norm_coe_unitary_mul W _,
    l2_opNorm_diagonal]
  have hcot_pos : 0 ≤ Real.cot (Real.pi / (2 * (n : ℝ))) :=
    (abs_nonneg _).trans (abs_cot_odd_angle_le hn ⟨0, by omega⟩)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hcot_pos).mpr fun m ↦ ?_) ?_
  · simpa only [d, Complex.norm_real, Real.norm_eq_abs] using abs_cot_odd_angle_le hn m
  · have hle := norm_le_pi_norm d ⟨0, by omega⟩
    rwa [show ‖d ⟨0, by omega⟩‖ = Real.cot (Real.pi / (2 * (n : ℝ))) by
      simp only [d, CharP.cast_eq_zero, mul_zero, zero_add, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hcot_pos]] at hle

private lemma norm_trace_vecMulVec_self_star_mul_le {n : ℕ} (w : Fin n → ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖(vecMulVec w (star w) * M).trace‖ ≤ (∑ k : Fin n, ‖w k‖ ^ 2) * ‖M‖ := by
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 w
  have htr : (vecMulVec w (star w) * M).trace = ⟪x, toEuclideanCLM (𝕜 := ℂ) M x⟫_ℂ := by
    simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, x,
      PiLp.inner_apply, toEuclideanCLM_toLp, RCLike.inner_apply, mulVec, dotProduct]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Complex.star_def]; ring
  rw [htr, ← EuclideanSpace.norm_sq_eq x]
  exact (norm_inner_le_norm x _).trans ((mul_le_mul_of_nonneg_left
    ((toEuclideanCLM (𝕜 := ℂ) M).le_opNorm x) (norm_nonneg x)).trans_eq
      (by rw [l2_opNorm_toEuclideanCLM]; ring))

/-- Trace-duality lower bound: for `1 < n` and every real diagonal vector `d : Fin n → ℝ`,
`cot(π / (2 * n)) ≤ ‖imagSkewSignMatrix n - diagonal (fun k ↦ (d k : ℂ))‖`. -/
theorem cot_pi_div_two_mul_le_opNorm_imagSkewSignMatrix_sub_diagonal {n : ℕ} (hn : 1 < n)
    (d : Fin n → ℝ) :
    Real.cot (Real.pi / (2 * (n : ℝ))) ≤
      ‖imagSkewSignMatrix n - diagonal (fun k ↦ (d k : ℂ))‖ := by
  have hneg_diag : diagonal (fun k ↦ ((-d) k : ℂ)) = -diagonal (fun k ↦ (d k : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  set M : Matrix (Fin n) (Fin n) ℂ := rootsOfUnityPhaseMatrix n - diagonal (fun k ↦ ((-d) k : ℂ))
  rw [← show ‖M‖ = ‖imagSkewSignMatrix n - diagonal (fun k ↦ (d k : ℂ))‖ by
    rw [opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq (-d), hneg_diag, ← sub_eq_add_neg]]
  let B : Matrix (Fin n) (Fin n) ℂ := rootsOfUnityZeroDiag n
  have hstar_div : ∀ z : ℂ, star z * (z / (‖z‖ : ℂ)) = (‖z‖ : ℂ) := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [Complex.star_def, ← mul_div_assoc, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
  have htr_eval : ((Bᴴ * M).trace).re = 2 * (n : ℝ) * Real.cot (Real.pi / (2 * (n : ℝ))) := by
    have htr_c : (Bᴴ * M).trace = ∑ j : Fin n, ∑ i : Fin n, (‖B j i‖ : ℂ) := by
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [show B j j = 0 from congr_fun (diag_rootsOfUnityZeroDiag n) j]
      · simp only [M, Matrix.sub_apply, diagonal_apply_ne _ hji, sub_zero,
          rootsOfUnityPhaseMatrix_apply, ite_eq_right hji]; exact hstar_div (B j i)
    rw [htr_c]; simp only [Complex.re_sum, Complex.ofReal_re]
    rw [sum_norm_rootsOfUnityZeroDiag n,
      circleChordConst_eq_two_div_mul_cot (by omega : 1 ≤ n)]
    field_simp [show (n : ℝ) ≠ 0 by positivity]
  let u : Fin n → ℂ := fun _ ↦ 1
  let α : Fin n → ℂ := fun i ↦ Complex.exp (2 * Real.pi * (i : ℝ) / (n : ℝ) * Complex.I)
  have hu_sq : (∑ k : Fin n, ‖u k‖ ^ 2) = (n : ℝ) := by simp [u]
  have hα_sq : (∑ k : Fin n, ‖α k‖ ^ 2) = (n : ℝ) := by
    simp [show ∀ k : Fin n, ‖α k‖ = 1 from fun k ↦ by
      dsimp [α]; exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (k : ℝ) / (n : ℝ))]
  have htr_ub : ((Bᴴ * M).trace).re ≤ 2 * (n : ℝ) * ‖M‖ := by
    have hB_decomp : Bᴴ = vecMulVec u (star u) - vecMulVec α (star α) := by
      rw [(isHermitian_rootsOfUnityZeroDiag n).eq]; ext i j; simp [u, α, vecMulVec_apply]
    refine (Complex.re_le_norm _).trans ?_
    rw [hB_decomp, sub_mul, trace_sub]
    exact (norm_sub_le _ _).trans ((add_le_add
      (hu_sq ▸ norm_trace_vecMulVec_self_star_mul_le u M)
      (hα_sq ▸ norm_trace_vecMulVec_self_star_mul_le α M)).trans_eq (by ring))
  exact le_of_mul_le_mul_left (htr_eval ▸ htr_ub) (by positivity : (0 : ℝ) < 2 * (n : ℝ))

/-- For `1 < n`, `cot(π / (2 * n))` is the minimum spectral distance from
`imagSkewSignMatrix n` to the real diagonal subspace, attained at `d = 0`. -/
theorem isLeast_opNorm_imagSkewSignMatrix_sub_diagonal {n : ℕ} (hn : 1 < n) :
    IsLeast {t : ℝ | ∃ d : Fin n → ℝ, t = ‖imagSkewSignMatrix n - diagonal (fun k ↦ (d k : ℂ))‖}
      (Real.cot (Real.pi / (2 * (n : ℝ)))) :=
  ⟨⟨0, by simp [opNorm_imagSkewSignMatrix hn]⟩,
    fun _ ⟨d, hd⟩ ↦ hd ▸ cot_pi_div_two_mul_le_opNorm_imagSkewSignMatrix_sub_diagonal hn d⟩

/-- Zero is a nearest real diagonal matrix to `imagSkewSignMatrix n` (`1 < n`) in the
spectral norm: `‖imagSkewSignMatrix n‖ ≤ ‖imagSkewSignMatrix n - diagonal d‖` for every
`d : Fin n → ℝ`. -/
theorem opNorm_imagSkewSignMatrix_le_opNorm_sub_diagonal {n : ℕ} (hn : 1 < n) (d : Fin n → ℝ) :
    ‖imagSkewSignMatrix n‖ ≤ ‖imagSkewSignMatrix n - diagonal (fun k ↦ (d k : ℂ))‖ :=
  (opNorm_imagSkewSignMatrix hn).trans_le
    (cot_pi_div_two_mul_le_opNorm_imagSkewSignMatrix_sub_diagonal hn d)

/-- For `1 < n`, `imagSkewSignMatrix n` attains the extremal dual ratio
`sInf {‖E - D‖} = cot(π / (2 * n)) * offDiagMaxNorm E`. -/
theorem sInf_opNorm_imagSkewSignMatrix_sub_diagonal_eq {n : ℕ} (hn : 1 < n) :
    sInf {t : ℝ | ∃ d : Fin n → ℝ, t = ‖imagSkewSignMatrix n - diagonal (fun k ↦ (d k : ℂ))‖} =
      Real.cot (Real.pi / (2 * (n : ℝ))) * offDiagMaxNorm (imagSkewSignMatrix n) := by
  rw [(isLeast_opNorm_imagSkewSignMatrix_sub_diagonal hn).csInf_eq,
    offDiagMaxNorm_imagSkewSignMatrix hn, mul_one]

/-- For `1 < n`, `cot(π / (2 * n))` is the minimum spectral distance from
`rootsOfUnityPhaseMatrix n` to the real diagonal subspace. -/
theorem isLeast_opNorm_rootsOfUnityPhaseMatrix_sub_diagonal {n : ℕ} (hn : 1 < n) :
    IsLeast
      {t : ℝ | ∃ d : Fin n → ℝ, t = ‖rootsOfUnityPhaseMatrix n - diagonal (fun k ↦ (d k : ℂ))‖}
      (Real.cot (Real.pi / (2 * (n : ℝ)))) :=
  setOf_opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq n ▸
    isLeast_opNorm_imagSkewSignMatrix_sub_diagonal hn

/-- For `1 < n`, `rootsOfUnityPhaseMatrix n` attains the extremal dual ratio
`sInf {‖A - D‖} = cot(π / (2 * n)) * offDiagMaxNorm A`. -/
theorem sInf_opNorm_rootsOfUnityPhaseMatrix_sub_diagonal_eq {n : ℕ} (hn : 1 < n) :
    sInf {t : ℝ | ∃ d : Fin n → ℝ, t = ‖rootsOfUnityPhaseMatrix n - diagonal (fun k ↦ (d k : ℂ))‖} =
      Real.cot (Real.pi / (2 * (n : ℝ))) * offDiagMaxNorm (rootsOfUnityPhaseMatrix n) := by
  rw [(isLeast_opNorm_rootsOfUnityPhaseMatrix_sub_diagonal hn).csInf_eq,
    offDiagMaxNorm_rootsOfUnityPhaseMatrix hn, mul_one]

end RootsOfUnityAndTournament

end Papers.arxiv_2309_14958
