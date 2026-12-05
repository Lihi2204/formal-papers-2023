module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemant Masal, Subhash Kendre, Hemant Bhate,
   "Theta function identities and q series", arXiv:2312.05844, https://arxiv.org/abs/2312.05844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05844.ThetaDefs
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumberTheory.GaussSum.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# DFT Eigenvalues, Multiplicities, Matveev Eigenvectors, and Linear Theta Identities

This module establishes the spectral decomposition of the unitary discrete Fourier transform
matrix `Matrix.posDFTMatrix n` (fourth-order periodicity, exact eigenspace multiplicities via
spectral projectors and Gauss-sum traces), proves Matveev's explicit theta-function eigenvector
formula, and derives the linear theta function identities for $n = 2$, $n = 4$, and
$n \in \{5, 6, 7, 8\}$ both for general order $\nu \ge 1$ and at $\nu = 1$.

## Main declarations

- `posDFTMatrix_sq_apply`, `posDFTMatrix_pow_four`, `posDFTMatrix_pow_three`: algebraic relations
  for the positive-phase unitary DFT matrix $A = \mathrm{Matrix.posDFTMatrix}\,n$.
- `trace_posDFTMatrix`, `trace_posDFTMatrix_sq`, `trace_posDFTMatrix_pow_three`: traces of
  $A$, $A^2$, and $A^3$ via quadratic Gauss sums.
- `dftProjMat`, `finrank_eigenspace_posDFTMatrix_one`, `finrank_eigenspace_posDFTMatrix_neg_one`,
  `finrank_eigenspace_posDFTMatrix_I`, `finrank_eigenspace_posDFTMatrix_neg_I`: spectral
  projectors and exact eigenspace dimensions $(n + 4)/4$, $(n + 2)/4$, $(n + 1)/4$, $(n - 1)/4$.
- `matveevVector`, `matveev_theorem`: Matveev's theta-function eigenvectors for eigenvalue $i^k$.
- `genTheta_identity_n2_one`, `genTheta_identity_n2_two`, `theta_identity_n2_one`,
  `theta_identity_n2_two`, `genTheta_identity_n4_one`, `genTheta_identity_n4_two`,
  `theta_identity_n4_one`, `theta_identity_n4_two`, `genTheta_identity_n_5678`,
  `theta_identity_n_5678`: linear theta identities for $n = 2, 4$ and $n \in \{5, 6, 7, 8\}$.

## Source correspondence

- `JRMS.tex`:
  - Section 2 (lines 171–196): DFT powers, eigenspace multiplicities, and Matveev's theorem.
  - Section 3 (lines 197–262): linear theta identities for $n = 2, 4, 5, 6, 7, 8$ and general $\nu$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_05844

open Complex Matrix
open scoped Real

/-! ### Section 2: Powers, Conjugation, and Trace of the DFT Matrix -/

/-- Entrywise square formula for `Matrix.posDFTMatrix n` using modular negation `-j = k`. -/
theorem posDFTMatrix_sq_apply_neg (n : ℕ) (j k : Fin n) :
    ((Matrix.posDFTMatrix n) ^ 2) j k = if -j = k then (1 : ℂ) else 0 := by
  have hnz : NeZero n := ⟨(Fin.pos j).ne'⟩
  rw [sq, Matrix.mul_apply]
  have hconj (r : Fin n) :
      Matrix.posDFTMatrix n j r = (Matrix.posDFTMatrix n)ᴴ (-j) r := by
    rw [Matrix.conjTranspose_apply,
      show Matrix.posDFTMatrix n r (-j) = Matrix.posDFTMatrix n (-j) r from by
        rw [← Matrix.transpose_apply (Matrix.posDFTMatrix n) (-j) r,
          Matrix.transpose_posDFTMatrix],
      Matrix.star_posDFTMatrix_apply, neg_neg]
  simp_rw [hconj]
  rw [← Matrix.mul_apply, Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.one_apply]

/-- Entrywise square formula for `Matrix.posDFTMatrix n`: `((A ^ 2) j k) = 1` iff
`j + k ≡ 0 (mod n)`. -/
theorem posDFTMatrix_sq_apply (n : ℕ) (j k : Fin n) :
    ((Matrix.posDFTMatrix n) ^ 2) j k =
      if ((j : ℕ) + (k : ℕ)) % n = 0 then (1 : ℂ) else 0 := by
  have hnz : NeZero n := ⟨(Fin.pos j).ne'⟩
  rw [posDFTMatrix_sq_apply_neg]
  have hiff : -j = k ↔ ((j : ℕ) + (k : ℕ)) % n = 0 := by
    rw [neg_eq_iff_add_eq_zero, Fin.ext_iff, Fin.val_add, Fin.val_zero]
  simp only [hiff]

/-- Left multiplication by `(Matrix.posDFTMatrix n) ^ 2` negates indices modulo `n`. -/
theorem posDFTMatrix_sq_mulVec (n : ℕ) (v : Fin n → ℂ) (j : Fin n) :
    (((Matrix.posDFTMatrix n) ^ 2) *ᵥ v) j = v (-j) := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [posDFTMatrix_sq_apply_neg]
  rw [Finset.sum_eq_single (-j)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ (-j)) h

/-- Fourth-power periodicity of the positive-phase DFT matrix: `(Matrix.posDFTMatrix n) ^ 4 = 1`. -/
theorem posDFTMatrix_pow_four (n : ℕ) : (Matrix.posDFTMatrix n) ^ 4 = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext j; exact j.elim0
  · rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [posDFTMatrix_sq_apply_neg]
    rw [Finset.sum_eq_single (-j)]
    · simp [neg_neg]
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ (-j)) h

/-- The cube of `Matrix.posDFTMatrix n` equals its conjugate transpose. -/
theorem posDFTMatrix_pow_three (n : ℕ) :
    (Matrix.posDFTMatrix n) ^ 3 = (Matrix.posDFTMatrix n)ᴴ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext j; exact j.elim0
  · have hnz : NeZero n := ⟨hn.ne'⟩
    calc
      (Matrix.posDFTMatrix n) ^ 3 =
          (Matrix.posDFTMatrix n) ^ 3 *
            ((Matrix.posDFTMatrix n) * (Matrix.posDFTMatrix n)ᴴ) := by
        rw [Matrix.posDFTMatrix_mul_conjTranspose_self, Matrix.mul_one]
      _ = (Matrix.posDFTMatrix n) ^ 4 * (Matrix.posDFTMatrix n)ᴴ := by
        rw [← Matrix.mul_assoc, ← pow_succ]
      _ = (Matrix.posDFTMatrix n)ᴴ := by
        rw [posDFTMatrix_pow_four, Matrix.one_mul]

/-- Trace of `(Matrix.posDFTMatrix n) ^ 2`: `2` if `n` is even and `1` if `n` is odd (`n ≠ 0`). -/
theorem trace_posDFTMatrix_sq (n : ℕ) [NeZero n] :
    Matrix.trace ((Matrix.posDFTMatrix n) ^ 2) = if n % 2 = 0 then (2 : ℂ) else 1 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, posDFTMatrix_sq_apply]
  have hzero : ((0 : Fin n).val + (0 : Fin n).val) % n = 0 := by simp
  by_cases hn2 : n % 2 = 0
  · rw [ite_eq_left hn2]
    have hm_lt : n / 2 < n := Nat.div_lt_self (NeZero.pos n) (by decide)
    let m : Fin n := ⟨n / 2, hm_lt⟩
    have hm0 : m ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; dsimp [m] at hv
      have hnpos : 0 < n := NeZero.pos n; omega
    have hmval : (m.val + m.val) % n = 0 := by
      dsimp [m]; rw [show n / 2 + n / 2 = n by omega, Nat.mod_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩)]
    have hrest :
        ∑ x ∈ (Finset.univ.erase (0 : Fin n)).erase m,
          (if ((x : ℕ) + (x : ℕ)) % n = 0 then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      have hx0 : (x : ℕ) ≠ 0 := fun h ↦ hx.2.1 (Fin.ext h)
      have hxm : (x : ℕ) ≠ n / 2 := fun h ↦ hx.1 (Fin.ext h)
      have hxlt := x.isLt
      exact ite_eq_right fun hdvd ↦ by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hdvd
        have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk; omega
        have hk2 : k < 2 := by nlinarith
        have hk1 : k = 1 := by omega
        subst hk1; rw [mul_one] at hk; omega
    rw [hrest, add_zero, ite_eq_left hzero, ite_eq_left hmval]; norm_num
  · rw [ite_eq_right hn2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
    have hrest :
        ∑ x ∈ Finset.univ.erase (0 : Fin n),
          (if ((x : ℕ) + (x : ℕ)) % n = 0 then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_erase] at hx
      have hx0 : (x : ℕ) ≠ 0 := fun h ↦ hx.1 (Fin.ext h)
      have hxlt := x.isLt
      exact ite_eq_right fun hdvd ↦ by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hdvd
        have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk; omega
        have hk2 : k < 2 := by nlinarith
        have hk1 : k = 1 := by omega
        subst hk1; rw [mul_one] at hk; omega
    rw [hrest, add_zero, ite_eq_left hzero]

/-- Trace of `Matrix.posDFTMatrix n` evaluated via quadratic Gauss sums (`n ≠ 0`). -/
theorem trace_posDFTMatrix (n : ℕ) [NeZero n] :
    Matrix.trace (Matrix.posDFTMatrix n) =
      if n % 4 = 0 then 1 + Complex.I
      else if n % 4 = 1 then 1
      else if n % 4 = 2 then 0
      else Complex.I := by
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  have htr : Matrix.trace (Matrix.posDFTMatrix n) =
      ((Real.sqrt n : ℂ)⁻¹) * GaussSum.genQuadGaussSum 1 0 (n : ℤ) := by
    rw [Matrix.trace, GaussSum.genQuadGaussSum_def, Int.natAbs_natCast, Int.cast_natCast,
      ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.posDFTMatrix_apply]
    congr 2; push_cast; ring
  rw [htr, GaussSum.genQuadGaussSum_zero_linear (NeZero.pos n) (by simp)]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [ite_eq_left h0, ite_eq_right (by omega : n % 4 ≠ 2), ite_eq_right (by omega : n % 2 ≠ 1),
      GaussSum.oddGaussSign_of_emod_four_eq_one (by decide : (1 : ℤ) % 4 = 1),
      inv_one, mul_one, TauCeti.kroneckerSym_one_right, Int.cast_one]
    linear_combination (1 + Complex.I) * inv_mul_cancel₀ hsqrt
  · rw [ite_eq_right (by omega : n % 4 ≠ 0), ite_eq_left h1, ite_eq_right (by omega : n % 4 ≠ 2),
      ite_eq_left (by omega : n % 2 = 1),
      GaussSum.oddGaussSign_of_emod_four_eq_one (by exact_mod_cast h1),
      one_mul, TauCeti.kroneckerSym_one_left, Int.cast_one, mul_one]
    exact inv_mul_cancel₀ hsqrt
  · simp [h2]
  · have hodd : GaussSum.oddGaussSign (n : ℤ) = Complex.I :=
      GaussSum.oddGaussSign_of_emod_four_eq_three (by exact_mod_cast h3)
    simp only [ite_eq_right (by omega : n % 4 ≠ 0), ite_eq_right (by omega : n % 4 ≠ 1),
      ite_eq_right (by omega : n % 4 ≠ 2), ite_eq_left (by omega : n % 2 = 1),
      hodd, TauCeti.kroneckerSym_one_left, Int.cast_one, mul_one]
    linear_combination Complex.I * inv_mul_cancel₀ hsqrt

/-- Trace of `(Matrix.posDFTMatrix n) ^ 3`. -/
theorem trace_posDFTMatrix_pow_three (n : ℕ) :
    Matrix.trace ((Matrix.posDFTMatrix n) ^ 3) =
      starRingEnd ℂ (Matrix.trace (Matrix.posDFTMatrix n)) := by
  rw [posDFTMatrix_pow_three, Matrix.trace_conjTranspose, RCLike.star_def]

/-! ### Section 2 (cont.): Spectral Projectors and Eigenvalue Multiplicities -/

/-- Spectral projector matrix onto the `μ`-eigenspace of `Matrix.posDFTMatrix n` for a
fourth root of unity `μ`. -/
def dftProjMat (n : ℕ) (μ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 4 : ℂ) •
    (1 + μ⁻¹ • Matrix.posDFTMatrix n + μ⁻¹ ^ 2 • (Matrix.posDFTMatrix n) ^ 2 +
      μ⁻¹ ^ 3 • (Matrix.posDFTMatrix n) ^ 3)

/-- Definitional unfolding of `dftProjMat`. -/
lemma dftProjMat_def (n : ℕ) (μ : ℂ) :
    dftProjMat n μ =
      (1 / 4 : ℂ) •
        (1 + μ⁻¹ • Matrix.posDFTMatrix n + μ⁻¹ ^ 2 • (Matrix.posDFTMatrix n) ^ 2 +
          μ⁻¹ ^ 3 • (Matrix.posDFTMatrix n) ^ 3) := rfl

private lemma dftProjMat_conjTranspose_neg_I (n : ℕ) :
    (dftProjMat n (-Complex.I))ᴴ = dftProjMat n (-Complex.I) := by
  set A : Matrix (Fin n) (Fin n) ℂ := Matrix.posDFTMatrix n
  have hA3 : A ^ 3 = Aᴴ := posDFTMatrix_pow_three n
  have hA4 : A ^ 4 = 1 := posDFTMatrix_pow_four n
  have hA1 : Aᴴᴴ = A := Matrix.conjTranspose_conjTranspose A
  have hA2 : (A ^ 2)ᴴ = A ^ 2 := by
    conv_lhs =>
      rw [sq, Matrix.conjTranspose_mul, ← hA3, ← pow_add, show (3 : ℕ) + 3 = 4 + 2 from rfl,
        pow_add, hA4, one_mul]
  have hA3c : (A ^ 3)ᴴ = A := by rw [hA3, hA1]
  have hi1 : (-Complex.I)⁻¹ = Complex.I := by simp
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by simp [pow_succ]
  rw [dftProjMat_def, hi1, hi2, hi3, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    ← hA3, hA2, hA3c]
  have hstar4 : star (1 / 4 : ℂ) = 1 / 4 := by norm_num [RCLike.star_def]
  have hstar_neg1 : star (-1 : ℂ) = -1 := by norm_num
  have hstar_I : star Complex.I = -Complex.I := Complex.conj_I
  have hstar_negI : star (-Complex.I) = Complex.I := by simp [RCLike.star_def]
  rw [hstar4, hstar_I, hstar_neg1, hstar_negI]
  congr 1; module

/-- For any fourth root of unity `μ ^ 4 = 1`, `dftProjMat n μ` is idempotent. -/
theorem isIdempotentElem_dftProjMat (n : ℕ) {μ : ℂ} (hμ : μ ^ 4 = 1) :
    IsIdempotentElem (dftProjMat n μ) := by
  rw [IsIdempotentElem]
  set A : Matrix (Fin n) (Fin n) ℂ := Matrix.posDFTMatrix n
  set c : ℂ := μ⁻¹
  set P : Matrix (Fin n) (Fin n) ℂ := 1 + c • A + c ^ 2 • A ^ 2 + c ^ 3 • A ^ 3
  have hc4 : c ^ 4 = 1 := by rw [show c = μ⁻¹ from rfl, inv_pow, hμ, inv_one]
  have hc5 : c ^ 5 = c := by rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, hc4, pow_one, one_mul]
  have hc6 : c ^ 6 = c ^ 2 := by rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, hc4, one_mul]
  have hA4 : A ^ 4 = 1 := posDFTMatrix_pow_four n
  have hA5 : A ^ 5 = A := by rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, hA4, pow_one, one_mul]
  have hA6 : A ^ 6 = A ^ 2 := by rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, hA4, one_mul]
  have hPP : P * P = (4 : ℂ) • P := by
    change (1 + c • A + c ^ 2 • A ^ 2 + c ^ 3 • A ^ 3) *
      (1 + c • A + c ^ 2 • A ^ 2 + c ^ 3 • A ^ 3) = _
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul]
    rw [← sq A, show A * A ^ 2 = A ^ 3 by rw [← pow_succ'],
      show A * A ^ 3 = A ^ 4 by rw [← pow_succ'],
      show A ^ 2 * A = A ^ 3 by rw [← pow_succ],
      show A ^ 2 * A ^ 2 = A ^ 4 by rw [← pow_add],
      show A ^ 2 * A ^ 3 = A ^ 5 by rw [← pow_add],
      show A ^ 3 * A = A ^ 4 by rw [← pow_succ],
      show A ^ 3 * A ^ 2 = A ^ 5 by rw [← pow_add],
      show A ^ 3 * A ^ 3 = A ^ 6 by rw [← pow_add],
      hA4, hA5, hA6]
    have hc11 : c * c = c ^ 2 := (sq c).symm
    have hc12 : c * c ^ 2 = c ^ 3 := by ring
    have hc13 : c * c ^ 3 = 1 := by linear_combination hc4
    have hc21 : c ^ 2 * c = c ^ 3 := by ring
    have hc22 : c ^ 2 * c ^ 2 = 1 := by linear_combination hc4
    have hc23 : c ^ 2 * c ^ 3 = c := by linear_combination c * hc4
    have hc31 : c ^ 3 * c = 1 := by linear_combination hc4
    have hc32 : c ^ 3 * c ^ 2 = c := by linear_combination c * hc4
    have hc33 : c ^ 3 * c ^ 3 = c ^ 2 := by linear_combination c ^ 2 * hc4
    rw [hc11, hc12, hc13, hc21, hc22, hc23, hc31, hc32, hc33]
    module
  rw [dftProjMat_def]
  change ((1 / 4 : ℂ) • P) * ((1 / 4 : ℂ) • P) = (1 / 4 : ℂ) • P
  rw [Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul, smul_smul,
    show (1 / 4 : ℂ) * (1 / 4 : ℂ) * 4 = 1 / 4 by norm_num]

private lemma sub_smul_one_mul_dftProjMat (n : ℕ) {μ : ℂ} (hμ : μ ^ 4 = 1) :
    (Matrix.posDFTMatrix n - μ • 1) * dftProjMat n μ = 0 := by
  set A : Matrix (Fin n) (Fin n) ℂ := Matrix.posDFTMatrix n
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hμ
  have hA4 : A ^ 4 = 1 := posDFTMatrix_pow_four n
  have hc3 : μ⁻¹ ^ 3 = μ := by
    calc
      μ⁻¹ ^ 3 = μ⁻¹ ^ 3 * μ ^ 4 := by rw [hμ, mul_one]
      _ = μ⁻¹ ^ 3 * (μ ^ 3 * μ) := by rw [show μ ^ 4 = μ ^ 3 * μ from pow_succ μ 3]
      _ = (μ⁻¹ * μ) ^ 3 * μ := by ring
      _ = μ := by rw [inv_mul_cancel₀ hμ0, one_pow, one_mul]
  have hc2 : μ * μ⁻¹ ^ 2 = μ⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
  have hc3' : μ * μ⁻¹ ^ 3 = μ⁻¹ ^ 2 := by
    rw [hc3]
    apply mul_left_cancel₀ (pow_ne_zero 2 hμ0)
    calc
      μ ^ 2 * (μ * μ) = μ ^ 4 := by ring
      _ = 1 := hμ
      _ = (μ * μ⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hμ0, one_pow]
      _ = μ ^ 2 * μ⁻¹ ^ 2 := by ring
  rw [dftProjMat_def, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    ← sq A, show A * A ^ 2 = A ^ 3 by rw [← pow_succ'],
    show A * A ^ 3 = A ^ 4 by rw [← pow_succ'], hA4,
    Matrix.smul_mul, Matrix.one_mul, smul_add, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, mul_inv_cancel₀ hμ0, hc2, hc3', hc3]
  rw [show A + μ⁻¹ • A ^ 2 + μ⁻¹ ^ 2 • A ^ 3 + μ • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (μ • 1 + (1 : ℂ) • A + μ⁻¹ • A ^ 2 + μ⁻¹ ^ 2 • A ^ 3) = 0 by module, smul_zero]

private lemma posDFTMatrix_pow_mulVec_of_eigenvector {n : ℕ} {μ : ℂ} {v : Fin n → ℂ}
    (hv : Matrix.posDFTMatrix n *ᵥ v = μ • v) (k : ℕ) :
    (Matrix.posDFTMatrix n) ^ k *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm (μ ^ k),
      pow_succ']

/-- The range of `(dftProjMat n μ).toLin'` is the `μ`-eigenspace of `(posDFTMatrix n).toLin'`
whenever `μ ^ 4 = 1`. -/
theorem range_toLin'_dftProjMat (n : ℕ) {μ : ℂ} (hμ : μ ^ 4 = 1) :
    LinearMap.range (dftProjMat n μ).toLin' =
      Module.End.eigenspace (Matrix.posDFTMatrix n).toLin' μ := by
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hμ
  ext v
  simp only [LinearMap.mem_range, Matrix.toLin'_apply, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨w, rfl⟩
    have h0 : ((Matrix.posDFTMatrix n - μ • 1) * dftProjMat n μ) *ᵥ w = 0 := by
      rw [sub_smul_one_mul_dftProjMat n hμ, Matrix.zero_mulVec]
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at h0
    exact h0
  · intro hv
    refine ⟨v, ?_⟩
    rw [dftProjMat_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, hv,
      posDFTMatrix_pow_mulVec_of_eigenvector hv 2, posDFTMatrix_pow_mulVec_of_eigenvector hv 3,
      smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hμ0,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hμ0), inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 hμ0),
      one_smul]
    module

private lemma finrank_eigenspace_posDFTMatrix_eq_trace (n : ℕ) {μ : ℂ} (hμ : μ ^ 4 = 1) :
    (Module.finrank ℂ (Module.End.eigenspace (Matrix.posDFTMatrix n).toLin' μ) : ℂ) =
      Matrix.trace (dftProjMat n μ) := by
  have hidem : IsIdempotentElem (dftProjMat n μ).toLin' := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
      (isIdempotentElem_dftProjMat n hμ).eq]
  rw [← range_toLin'_dftProjMat n hμ, ← (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace,
    Matrix.trace_toLin'_eq]

private lemma trace_dftProjMat_eval (n : ℕ) [NeZero n] (μ : ℂ) :
    Matrix.trace (dftProjMat n μ) =
      if n % 4 = 0 then (1 / 4 : ℂ) * ((n : ℂ) + μ⁻¹ * (1 + Complex.I) + μ⁻¹ ^ 2 * 2 +
        μ⁻¹ ^ 3 * (1 - Complex.I))
      else if n % 4 = 1 then (1 / 4 : ℂ) * ((n : ℂ) + μ⁻¹ + μ⁻¹ ^ 2 + μ⁻¹ ^ 3)
      else if n % 4 = 2 then (1 / 4 : ℂ) * ((n : ℂ) + μ⁻¹ ^ 2 * 2)
      else (1 / 4 : ℂ) * ((n : ℂ) + μ⁻¹ * Complex.I + μ⁻¹ ^ 2 + μ⁻¹ ^ 3 * (-Complex.I)) := by
  have htr : Matrix.trace (dftProjMat n μ) =
      (1 / 4 : ℂ) * ((n : ℂ) + μ⁻¹ * Matrix.trace (Matrix.posDFTMatrix n) +
        μ⁻¹ ^ 2 * Matrix.trace ((Matrix.posDFTMatrix n) ^ 2) +
        μ⁻¹ ^ 3 * Matrix.trace ((Matrix.posDFTMatrix n) ^ 3)) := by
    rw [dftProjMat_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [htr, trace_posDFTMatrix_pow_three n, trace_posDFTMatrix n, trace_posDFTMatrix_sq n]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have h20 : n % 2 = 0 := by omega
    simp [h0, h20, Complex.conj_I, sub_eq_add_neg]
  · have h20 : n % 2 ≠ 0 := by omega
    simp [h1, h20]
  · have h20 : n % 2 = 0 := by omega
    simp [h2, h20]
  · have h40 : n % 4 ≠ 0 := by omega
    have h41 : n % 4 ≠ 1 := by omega
    have h42 : n % 4 ≠ 2 := by omega
    have h20 : n % 2 ≠ 0 := by omega
    simp [h40, h41, h42, h20, Complex.conj_I]

/-- Multiplicity of eigenvalue `1` of `Matrix.posDFTMatrix n`: `(n + 4) / 4`. -/
theorem finrank_eigenspace_posDFTMatrix_one (n : ℕ) [NeZero n] :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.posDFTMatrix n).toLin' 1) = (n + 4) / 4 := by
  apply Nat.cast_injective (R := ℂ)
  rw [finrank_eigenspace_posDFTMatrix_eq_trace n (one_pow 4), trace_dftProjMat_eval n 1]
  have hn : 0 < n := NeZero.pos n
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    simp [show (4 * q) % 4 = 0 by omega, show (4 * q + 4) / 4 = q + 1 by omega]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    simp [show (4 * q + 1) % 4 = 1 by omega, show (4 * q + 1 + 4) / 4 = q + 1 by omega]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
    simp [show (4 * q + 2) % 4 = 2 by omega, show (4 * q + 2 + 4) / 4 = q + 1 by omega]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    simp [show (4 * q + 3) % 4 = 3 by omega, show (4 * q + 3 + 4) / 4 = q + 1 by omega]; ring

/-- Multiplicity of eigenvalue `-1` of `Matrix.posDFTMatrix n`: `(n + 2) / 4`. -/
theorem finrank_eigenspace_posDFTMatrix_neg_one (n : ℕ) [NeZero n] :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.posDFTMatrix n).toLin' (-1)) =
      (n + 2) / 4 := by
  apply Nat.cast_injective (R := ℂ)
  rw [finrank_eigenspace_posDFTMatrix_eq_trace n (by norm_num), trace_dftProjMat_eval n (-1)]
  have hn : 0 < n := NeZero.pos n
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    simp [show (4 * q) % 4 = 0 by omega, show (4 * q + 2) / 4 = q by omega]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    simp [show (4 * q + 1) % 4 = 1 by omega, show (4 * q + 1 + 2) / 4 = q by omega]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
    simp [show (4 * q + 2) % 4 = 2 by omega, show (4 * q + 2 + 2) / 4 = q + 1 by omega]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    simp [show (4 * q + 3) % 4 = 3 by omega, show (4 * q + 3 + 2) / 4 = q + 1 by omega]; ring

/-- Multiplicity of eigenvalue `Complex.I` of `Matrix.posDFTMatrix n`: `(n + 1) / 4`. -/
theorem finrank_eigenspace_posDFTMatrix_I (n : ℕ) [NeZero n] :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.posDFTMatrix n).toLin' Complex.I) =
      (n + 1) / 4 := by
  apply Nat.cast_injective (R := ℂ)
  rw [finrank_eigenspace_posDFTMatrix_eq_trace n Complex.I_pow_four,
    trace_dftProjMat_eval n Complex.I]
  have hi1 : Complex.I⁻¹ = -Complex.I := inv_I
  have hi2 : Complex.I⁻¹ ^ 2 = -1 := by simp [hi1]
  have hi3 : Complex.I⁻¹ ^ 3 = Complex.I := by simp [hi1, pow_succ]
  rw [hi3, hi2, hi1]
  have hn : 0 < n := NeZero.pos n
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    simp [show (4 * q) % 4 = 0 by omega, show (4 * q + 1) / 4 = q by omega]
    ring_nf; rw [Complex.I_sq]; norm_num
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    simp [show (4 * q + 1) % 4 = 1 by omega, show (4 * q + 1 + 1) / 4 = q by omega]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
    simp [show (4 * q + 2) % 4 = 2 by omega, show (4 * q + 2 + 1) / 4 = q by omega]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    simp [show (4 * q + 3) % 4 = 3 by omega, show (4 * q + 3 + 1) / 4 = q + 1 by omega]
    ring_nf

/-- Multiplicity of eigenvalue `-Complex.I` of `Matrix.posDFTMatrix n`: `(n - 1) / 4` (`n ≠ 0`). -/
theorem finrank_eigenspace_posDFTMatrix_neg_I (n : ℕ) [NeZero n] :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.posDFTMatrix n).toLin' (-Complex.I)) =
      (n - 1) / 4 := by
  apply Nat.cast_injective (R := ℂ)
  have hnegI4 : (-Complex.I) ^ 4 = 1 := by norm_num [pow_succ, Complex.I_sq]
  rw [finrank_eigenspace_posDFTMatrix_eq_trace n hnegI4, trace_dftProjMat_eval n (-Complex.I)]
  have hi1 : (-Complex.I)⁻¹ = Complex.I := by simp
  have hi2 : (-Complex.I)⁻¹ ^ 2 = -1 := by simp [hi1]
  have hi3 : (-Complex.I)⁻¹ ^ 3 = -Complex.I := by simp [hi1, pow_succ]
  rw [hi3, hi2, hi1]
  have hn : 0 < n := NeZero.pos n
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    have hq1 : 1 ≤ q := by omega
    simp only [show (4 * q) % 4 = 0 by omega, ↓reduceIte, show (4 * q - 1) / 4 = q - 1 by omega,
      Nat.cast_sub hq1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring_nf; rw [Complex.I_sq]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    simp [show (4 * q + 1) % 4 = 1 by omega]; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
    rw [show (4 * q + 2 - 1) / 4 = q by omega]
    simp [show (4 * q + 2) % 4 = 2 by omega]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    rw [show (4 * q + 3 - 1) / 4 = q by omega]
    simp [show (4 * q + 3) % 4 = 3 by omega]
    ring_nf

/-! ### Section 2 (cont.): Matveev Eigenvectors of the DFT -/

/-- Matveev's theta-function eigenvector candidate `G(x, τ, ν, k)` of the `n × n` DFT matrix
for eigenvalue `I ^ k`. -/
def matveevVector (n : ℕ) (x τ : ℂ) (ν : ℕ) (k : ℤ) (j : Fin n) : ℂ :=
  genThetaChar ((j : ℂ) / n) 0 x τ ν + (-1 : ℂ) ^ k * genThetaChar (-(j : ℂ) / n) 0 x τ ν +
    ((Real.sqrt n : ℂ)⁻¹) *
      ((-Complex.I) ^ k * genTheta (((j : ℂ) + x) / n) (τ / (n : ℂ) ^ (2 * ν)) ν +
        (-Complex.I) ^ (3 * k) * genTheta ((x - (j : ℂ)) / n) (τ / (n : ℂ) ^ (2 * ν)) ν)

/-- Definitional unfolding of `matveevVector`. -/
lemma matveevVector_def (n : ℕ) (x τ : ℂ) (ν : ℕ) (k : ℤ) :
    matveevVector n x τ ν k = fun j : Fin n ↦
      genThetaChar ((j : ℂ) / n) 0 x τ ν + (-1 : ℂ) ^ k * genThetaChar (-(j : ℂ) / n) 0 x τ ν +
        ((Real.sqrt n : ℂ)⁻¹) *
          ((-Complex.I) ^ k * genTheta (((j : ℂ) + x) / n) (τ / (n : ℂ) ^ (2 * ν)) ν +
            (-Complex.I) ^ (3 * k) * genTheta ((x - (j : ℂ)) / n) (τ / (n : ℂ) ^ (2 * ν)) ν) :=
  rfl

/-- Componentwise evaluation of `matveevVector`. -/
@[simp, grind =]
lemma matveevVector_apply (n : ℕ) (x τ : ℂ) (ν : ℕ) (k : ℤ) (j : Fin n) :
    matveevVector n x τ ν k j =
      genThetaChar ((j : ℂ) / n) 0 x τ ν + (-1 : ℂ) ^ k * genThetaChar (-(j : ℂ) / n) 0 x τ ν +
        ((Real.sqrt n : ℂ)⁻¹) *
          ((-Complex.I) ^ k * genTheta (((j : ℂ) + x) / n) (τ / (n : ℂ) ^ (2 * ν)) ν +
            (-Complex.I) ^ (3 * k) * genTheta ((x - (j : ℂ)) / n) (τ / (n : ℂ) ^ (2 * ν)) ν) :=
  rfl

private lemma genThetaChar_neg_fin_div {n : ℕ} (j : Fin n) (x τ : ℂ) (ν : ℕ) :
    genThetaChar (-(j : ℂ) / n) 0 x τ ν = genThetaChar ((((-j : Fin n) : ℕ) : ℂ) / n) 0 x τ ν := by
  have hnz : NeZero n := ⟨(Fin.pos j).ne'⟩
  by_cases hj : (j : ℕ) = 0
  · have h0 : j = 0 := Fin.ext hj; subst h0; simp
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hjv : ((-j : Fin n) : ℕ) = n - (j : ℕ) := by
      rw [Fin.val_neg' j, Nat.mod_eq_of_lt (Nat.sub_lt (Fin.pos j) (Nat.pos_of_ne_zero hj))]
    rw [hjv, Nat.cast_sub j.isLt.le,
      show ((n : ℂ) - (j : ℂ)) / n = -(j : ℂ) / n + ((1 : ℤ) : ℂ) by field_simp [hn0]; ring,
      genThetaChar_int_add_left]

private lemma genTheta_sub_fin_div {n : ℕ} (j : Fin n) (x τ : ℂ) (ν : ℕ) :
    genTheta ((x - (j : ℂ)) / n) τ ν = genTheta (((((-j : Fin n) : ℕ) : ℂ) + x) / n) τ ν := by
  have hnz : NeZero n := ⟨(Fin.pos j).ne'⟩
  by_cases hj : (j : ℕ) = 0
  · have h0 : j = 0 := Fin.ext hj; subst h0; simp
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hjv : ((-j : Fin n) : ℕ) = n - (j : ℕ) := by
      rw [Fin.val_neg' j, Nat.mod_eq_of_lt (Nat.sub_lt (Fin.pos j) (Nat.pos_of_ne_zero hj))]
    rw [hjv, Nat.cast_sub j.isLt.le,
      show ((n : ℂ) - (j : ℂ) + x) / n = (x - (j : ℂ)) / n + 1 by field_simp [hn0]; ring,
      genTheta_add_one_x]

private lemma posDFTMatrix_mulVec_genThetaChar {n : ℕ} (hn : 0 < n) (x : ℂ) {τ : ℂ}
    (hτ : 0 < τ.im) {ν : ℕ} (hν : 1 ≤ ν) (j : Fin n) :
    (Matrix.posDFTMatrix n *ᵥ fun l : Fin n ↦ genThetaChar ((l : ℂ) / n) 0 x τ ν) j =
      ((Real.sqrt n : ℂ)⁻¹) * genTheta (((j : ℂ) + x) / n) (τ / (n : ℂ) ^ (2 * ν)) ν := by
  have hnz : NeZero n := ⟨hn.ne'⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsqrt0 : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hτ'_im : 0 < (τ / (n : ℂ) ^ (2 * ν)).im := by
    have hcast : (n : ℂ) ^ (2 * ν) = (((n : ℝ) ^ (2 * ν) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.div_ofReal_im]
    exact div_pos hτ (pow_pos (Nat.cast_pos.mpr hn) _)
  let τ' : ℂ := τ / (n : ℂ) ^ (2 * ν)
  let e : ℤ ≃ Fin n × ℤ := (Int.divModEquiv n).trans (Equiv.prodComm ℤ (Fin n))
  let F : ℤ → ℂ := fun M ↦ genThetaCharTerm 0 0 (((j : ℂ) + x) / n) τ' ν M
  have hF_sum : Summable F := summable_genThetaCharTerm 0 0 (((j : ℂ) + x) / n) hτ'_im hν
  have hG_sum : Summable (F ∘ e.symm) := (e.symm.summable_iff).mpr hF_sum
  have hS : genTheta (((j : ℂ) + x) / n) τ' ν =
      ∑ l : Fin n, ∑' m : ℤ, F (m * (n : ℤ) + (l : ℤ)) := by
    rw [genTheta_def, genThetaChar_def]
    change ∑' M : ℤ, F M = _
    have hp := hG_sum.tsum_prod
    dsimp [Function.comp_def] at hp
    rw [← e.symm.tsum_eq, hp, tsum_fintype]
    rfl
  have hterm (l : Fin n) (m : ℤ) :
      F (m * (n : ℤ) + (l : ℤ)) =
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (n : ℂ)) *
          genThetaCharTerm ((l : ℂ) / n) 0 x τ ν m := by
    simp only [F, genThetaCharTerm_def, add_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ← Complex.exp_add]
    have hdiv : ((m : ℂ) * (n : ℂ) + (l : ℂ)) = (n : ℂ) * ((m : ℂ) + (l : ℂ) / (n : ℂ)) := by
      field_simp [hn0]
    have hexp :
        Real.pi * Complex.I * τ' * ((m : ℂ) * (n : ℂ) + (l : ℂ)) ^ (2 * ν) +
          2 * Real.pi * Complex.I * ((m : ℂ) * (n : ℂ) + (l : ℂ)) * (((j : ℂ) + x) / (n : ℂ)) =
          (2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (n : ℂ) +
            (Real.pi * Complex.I * τ * ((m : ℂ) + (l : ℂ) / (n : ℂ)) ^ (2 * ν) +
              2 * Real.pi * Complex.I * ((m : ℂ) + (l : ℂ) / (n : ℂ)) * x)) +
            ((m * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [τ']
      rw [hdiv, mul_pow]
      have hn2ν : ((n : ℂ) ^ (2 * ν)) ≠ 0 := pow_ne_zero _ hn0
      push_cast; field_simp [hn0, hn2ν]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hS_eval :
      genTheta (((j : ℂ) + x) / n) τ' ν =
        (Real.sqrt n : ℂ) *
          (Matrix.posDFTMatrix n *ᵥ fun l : Fin n ↦ genThetaChar ((l : ℂ) / n) 0 x τ ν) j := by
    rw [hS, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [hterm l]
    rw [tsum_mul_left, ← genThetaChar_def, Matrix.posDFTMatrix_apply]
    linear_combination
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (n : ℂ)) *
        genThetaChar ((l : ℂ) / n) 0 x τ ν * (mul_inv_cancel₀ hsqrt0).symm
  rw [hS_eval, ← mul_assoc, inv_mul_cancel₀ hsqrt0, one_mul]

/-- **Matveev's theorem**: for every `0 < n`, `0 < τ.im`, `1 ≤ ν`, and `k : ℤ`, `matveevVector`
is an eigenvector of `Matrix.posDFTMatrix n` with eigenvalue `Complex.I ^ k`. -/
theorem matveev_theorem {n : ℕ} (hn : 0 < n) (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) {ν : ℕ}
    (hν : 1 ≤ ν) (k : ℤ) :
    Matrix.posDFTMatrix n *ᵥ matveevVector n x τ ν k =
      Complex.I ^ k • matveevVector n x τ ν k := by
  have hsqrt0 : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.posDFTMatrix n
  let T : Fin n → ℂ := fun j ↦ genThetaChar ((j : ℂ) / n) 0 x τ ν
  let T' : Fin n → ℂ := fun j ↦ T (-j)
  let S : Fin n → ℂ := fun j ↦ genTheta (((j : ℂ) + x) / n) (τ / (n : ℂ) ^ (2 * ν)) ν
  let S' : Fin n → ℂ := fun j ↦ S (-j)
  have hAT : A *ᵥ T = ((Real.sqrt n : ℂ)⁻¹) • S :=
    funext fun j ↦ posDFTMatrix_mulVec_genThetaChar hn x hτ hν j
  have hT' : T' = A ^ 2 *ᵥ T := funext fun j ↦ (posDFTMatrix_sq_mulVec n T j).symm
  have hS' : S' = A ^ 2 *ᵥ S := funext fun j ↦ (posDFTMatrix_sq_mulVec n S j).symm
  have hAS : A *ᵥ S = (Real.sqrt n : ℂ) • T' := by
    have h1 : A *ᵥ ((Real.sqrt n : ℂ) • S) =
        (Real.sqrt n : ℂ) • (A *ᵥ ((Real.sqrt n : ℂ) • (A *ᵥ T))) := by
      rw [hAT, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hsqrt0, one_smul]
    have h2 : A *ᵥ ((Real.sqrt n : ℂ) • (A *ᵥ T)) = (Real.sqrt n : ℂ) • T' := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← sq, ← hT']
    rw [Matrix.mulVec_smul] at h1
    rw [h2, smul_smul] at h1
    ext j
    have hj := congrFun h1 j
    simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
    exact mul_left_cancel₀ hsqrt0 (by simpa [mul_assoc] using hj)
  have hAT' : A *ᵥ T' = ((Real.sqrt n : ℂ)⁻¹) • S' := by
    rw [hT', Matrix.mulVec_mulVec, ← pow_succ', pow_succ, ← Matrix.mulVec_mulVec, hAT,
      Matrix.mulVec_smul, ← hS']
  have hAS' : A *ᵥ S' = (Real.sqrt n : ℂ) • T := by
    rw [hS', Matrix.mulVec_mulVec, ← pow_succ', pow_succ, ← Matrix.mulVec_mulVec, hAS,
      Matrix.mulVec_smul, hT', Matrix.mulVec_mulVec, ← pow_add, posDFTMatrix_pow_four,
      Matrix.one_mulVec]
  have hG : matveevVector n x τ ν k =
      T + (-1 : ℂ) ^ k • T' + ((Real.sqrt n : ℂ)⁻¹) • ((-Complex.I) ^ k • S +
        (-Complex.I) ^ (3 * k) • S') := by
    ext j
    simp only [matveevVector_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, T, T', S, S',
      genThetaChar_neg_fin_div, genTheta_sub_fin_div]
  have hc1 : (-Complex.I) ^ (3 * k) = Complex.I ^ k := by
    rw [_root_.zpow_mul]
    have h3 : (-Complex.I) ^ (3 : ℤ) = Complex.I := by
      norm_num [zpow_ofNat, pow_succ, Complex.I_sq]
    rw [h3]
  have hc2 : Complex.I ^ k * (-1 : ℂ) ^ k = (-Complex.I) ^ k := by
    rw [← mul_zpow]; ring_nf
  have hc3 : Complex.I ^ k * (-Complex.I) ^ k = 1 := by
    rw [← mul_zpow]; simp [_root_.one_zpow]
  have hc4 : Complex.I ^ k * (-Complex.I) ^ (3 * k) = (-1 : ℂ) ^ k := by
    rw [hc1, ← mul_zpow, Complex.I_mul_I]
  rw [hG, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAT, hAT', hAS, hAS']
  ext j
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  linear_combination
    T j * hc1 - T' j * hc2 - ((Real.sqrt n : ℂ)⁻¹) * S j * hc3 -
      ((Real.sqrt n : ℂ)⁻¹) * S' j * hc4 +
      ((-Complex.I) ^ k * T' j + (-Complex.I) ^ (3 * k) * T j) * inv_mul_cancel₀ hsqrt0

/-! ### Section 3: Linear Theta Function Identities -/

private lemma imag_pos_nat_pow_mul {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) (ν : ℕ) :
    0 < (((n : ℂ) ^ (2 * ν)) * τ).im := by
  have hcast : (n : ℂ) ^ (2 * ν) = (((n : ℝ) ^ (2 * ν) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.im_ofReal_mul]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr hn) _) hτ

private lemma n2_matveev_components (x τ : ℂ) (ν : ℕ) :
    let τ' : ℂ := (2 : ℂ) ^ (2 * ν) * τ
    let G0 := matveevVector 2 (2 * x) τ' ν 0
    let G2 := matveevVector 2 (2 * x) τ' ν 2
    G0 0 = (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * genTheta (2 * x) τ' ν + genTheta x τ ν) ∧
      G0 1 = (Real.sqrt 2 : ℂ) *
        ((Real.sqrt 2 : ℂ) * genThetaChar (1 / 2) 0 (2 * x) τ' ν +
          genThetaChar 0 (1 / 2) x τ ν) ∧
      G2 0 = (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * genTheta (2 * x) τ' ν - genTheta x τ ν) ∧
      G2 1 = (Real.sqrt 2 : ℂ) *
        ((Real.sqrt 2 : ℂ) * genThetaChar (1 / 2) 0 (2 * x) τ' ν -
          genThetaChar 0 (1 / 2) x τ ν) := by
  dsimp only
  set τ' : ℂ := (2 : ℂ) ^ (2 * ν) * τ
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le, Complex.ofReal_ofNat]
  have h2_inv : 2 * ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ) := by
    rw [← hsq, mul_assoc, mul_inv_cancel₀ hsqrt, mul_one]
  have hτ_div : τ' / (2 : ℂ) ^ (2 * ν) = τ := by
    have h20 : (2 : ℂ) ^ (2 * ν) ≠ 0 := pow_ne_zero _ two_ne_zero
    simp only [τ']; field_simp [h20]
  have hhalf : genThetaChar (-(1 : ℂ) / 2) 0 (2 * x) τ' ν =
      genThetaChar (1 / 2) 0 (2 * x) τ' ν := by
    have h := genThetaChar_int_add_left 1 (-(1 : ℂ) / 2) 0 (2 * x) τ' ν
    rw [show -(1 : ℂ) / 2 + ((1 : ℤ) : ℂ) = 1 / 2 by norm_num] at h; exact h.symm
  have hth0 : genTheta (((0 : ℂ) + 2 * x) / 2) τ ν = genTheta x τ ν := by
    rw [show ((0 : ℂ) + 2 * x) / 2 = x by ring]
  have hth0' : genTheta ((2 * x - (0 : ℂ)) / 2) τ ν = genTheta x τ ν := by
    rw [show (2 * x - (0 : ℂ)) / 2 = x by ring]
  have hth1 : genTheta (((1 : ℂ) + 2 * x) / 2) τ ν = genThetaChar 0 (1 / 2) x τ ν := by
    rw [show ((1 : ℂ) + 2 * x) / 2 = x + 1 / 2 by ring, genThetaChar_zero_left]
  have hth2 : genTheta ((2 * x - (1 : ℂ)) / 2) τ ν = genThetaChar 0 (1 / 2) x τ ν := by
    rw [← genTheta_add_one_x _ τ ν, show (2 * x - (1 : ℂ)) / 2 + 1 = x + 1 / 2 by ring,
      genThetaChar_zero_left]
  have hp1 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  have hp2 : (-Complex.I) ^ (2 : ℤ) = -1 := by norm_num [zpow_ofNat, Complex.I_sq]
  have hp3 : (-Complex.I) ^ (3 * (2 : ℤ)) = -1 := by
    norm_num [zpow_ofNat, pow_succ, Complex.I_sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matveevVector_apply]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, zero_div, neg_zero, zpow_zero,
      one_mul, mul_zero]
    rw [hτ_div, hth0, hth0', ← genTheta_def]
    linear_combination genTheta (2 * x) τ' ν * hsq.symm + genTheta x τ ν * h2_inv
  · rw [matveevVector_apply]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat, zpow_zero, one_mul, mul_zero]
    rw [hτ_div, show -(1 : ℂ) / 2 = -1 / 2 by ring, hhalf, hth1, hth2]
    linear_combination
      genThetaChar (1 / 2) 0 (2 * x) τ' ν * hsq.symm + genThetaChar 0 (1 / 2) x τ ν * h2_inv
  · rw [matveevVector_apply]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, zero_div, neg_zero, hp1, hp2, hp3,
      one_mul]
    rw [hτ_div, hth0, hth0', ← genTheta_def]
    linear_combination genTheta (2 * x) τ' ν * hsq.symm - genTheta x τ ν * h2_inv
  · rw [matveevVector_apply]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat, hp1, hp2, hp3, one_mul]
    rw [hτ_div, show -(1 : ℂ) / 2 = -1 / 2 by ring, hhalf, hth1, hth2]
    linear_combination
      genThetaChar (1 / 2) 0 (2 * x) τ' ν * hsq.symm - genThetaChar 0 (1 / 2) x τ ν * h2_inv

/-- Generalized order-`ν` first `n = 2` identity (`1 ≤ ν`). -/
theorem genTheta_identity_n2_one (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) {ν : ℕ} (hν : 1 ≤ ν) :
    (Real.sqrt 2 : ℂ) * genTheta (2 * x) ((2 : ℂ) ^ (2 * ν) * τ) ν + genTheta x τ ν =
      (1 + (Real.sqrt 2 : ℂ)) *
        ((Real.sqrt 2 : ℂ) * genThetaChar (1 / 2) 0 (2 * x) ((2 : ℂ) ^ (2 * ν) * τ) ν +
          genThetaChar 0 (1 / 2) x τ ν) := by
  let τ' : ℂ := (2 : ℂ) ^ (2 * ν) * τ
  have hτ' : 0 < τ'.im := imag_pos_nat_pow_mul (by decide : 0 < 2) hτ ν
  have hmv := congrFun (matveev_theorem (by decide : 0 < 2) (2 * x) hτ' hν 0) 0
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le, Complex.ofReal_ofNat]
  obtain ⟨hG0, hG1, _, _⟩ := n2_matveev_components x τ ν
  have hrow0 : (Matrix.posDFTMatrix 2 *ᵥ matveevVector 2 (2 * x) τ' ν 0) 0 =
      ((Real.sqrt 2 : ℂ)⁻¹) *
        (matveevVector 2 (2 * x) τ' ν 0 0 + matveevVector 2 (2 * x) τ' ν 0 1) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [Matrix.posDFTMatrix_apply]; ring
  rw [hrow0, zpow_zero, one_smul] at hmv
  have hmul : (matveevVector 2 (2 * x) τ' ν 0 0 + matveevVector 2 (2 * x) τ' ν 0 1) =
      (Real.sqrt 2 : ℂ) * matveevVector 2 (2 * x) τ' ν 0 0 := by
    apply mul_left_cancel₀ (inv_ne_zero hsqrt)
    rw [hmv, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  have hGrel : matveevVector 2 (2 * x) τ' ν 0 0 =
      (1 + (Real.sqrt 2 : ℂ)) * matveevVector 2 (2 * x) τ' ν 0 1 := by
    linear_combination (1 + (Real.sqrt 2 : ℂ)) * hmul.symm -
      matveevVector 2 (2 * x) τ' ν 0 0 * hsq
  rw [hG0, hG1, mul_left_comm (1 + (Real.sqrt 2 : ℂ)) (Real.sqrt 2 : ℂ)] at hGrel
  exact mul_left_cancel₀ hsqrt hGrel

/-- Specialization of `genTheta_identity_n2_one` at `ν = 1`. -/
theorem theta_identity_n2_one (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (Real.sqrt 2 : ℂ) * theta (2 * x) (4 * τ) + theta x τ =
      (1 + (Real.sqrt 2 : ℂ)) *
        ((Real.sqrt 2 : ℂ) * thetaChar (1 / 2) 0 (2 * x) (4 * τ) +
          thetaChar 0 (1 / 2) x τ) := by
  simp only [theta_def, thetaChar_def, ← genTheta_def]
  rw [show (4 : ℂ) * τ = (2 : ℂ) ^ (2 * 1) * τ by norm_num]
  exact genTheta_identity_n2_one x hτ le_rfl

/-- Generalized order-`ν` second `n = 2` identity (`1 ≤ ν`). -/
theorem genTheta_identity_n2_two (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) {ν : ℕ} (hν : 1 ≤ ν) :
    (Real.sqrt 2 : ℂ) * genTheta (2 * x) ((2 : ℂ) ^ (2 * ν) * τ) ν - genTheta x τ ν =
      (1 - (Real.sqrt 2 : ℂ)) *
        ((Real.sqrt 2 : ℂ) * genThetaChar (1 / 2) 0 (2 * x) ((2 : ℂ) ^ (2 * ν) * τ) ν -
          genThetaChar 0 (1 / 2) x τ ν) := by
  let τ' : ℂ := (2 : ℂ) ^ (2 * ν) * τ
  have hτ' : 0 < τ'.im := imag_pos_nat_pow_mul (by decide : 0 < 2) hτ ν
  have hmv := congrFun (matveev_theorem (by decide : 0 < 2) (2 * x) hτ' hν 2) 0
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le, Complex.ofReal_ofNat]
  have hp4 : Complex.I ^ (2 : ℤ) = -1 := by norm_num [zpow_ofNat, Complex.I_sq]
  obtain ⟨_, _, hG0, hG1⟩ := n2_matveev_components x τ ν
  have hrow0 : (Matrix.posDFTMatrix 2 *ᵥ matveevVector 2 (2 * x) τ' ν 2) 0 =
      ((Real.sqrt 2 : ℂ)⁻¹) *
        (matveevVector 2 (2 * x) τ' ν 2 0 + matveevVector 2 (2 * x) τ' ν 2 1) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [Matrix.posDFTMatrix_apply]; ring
  rw [hrow0, Pi.smul_apply, smul_eq_mul, hp4] at hmv
  have hmul : (matveevVector 2 (2 * x) τ' ν 2 0 + matveevVector 2 (2 * x) τ' ν 2 1) =
      -(Real.sqrt 2 : ℂ) * matveevVector 2 (2 * x) τ' ν 2 0 := by
    apply mul_left_cancel₀ (inv_ne_zero hsqrt)
    rw [hmv]
    linear_combination -matveevVector 2 (2 * x) τ' ν 2 0 * (inv_mul_cancel₀ hsqrt).symm
  have hGrel : matveevVector 2 (2 * x) τ' ν 2 0 =
      (1 - (Real.sqrt 2 : ℂ)) * matveevVector 2 (2 * x) τ' ν 2 1 := by
    linear_combination -(1 - (Real.sqrt 2 : ℂ)) * hmul -
      matveevVector 2 (2 * x) τ' ν 2 0 * hsq
  rw [hG0, hG1, mul_left_comm (1 - (Real.sqrt 2 : ℂ)) (Real.sqrt 2 : ℂ)] at hGrel
  exact mul_left_cancel₀ hsqrt hGrel

/-- Specialization of `genTheta_identity_n2_two` at `ν = 1`. -/
theorem theta_identity_n2_two (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (Real.sqrt 2 : ℂ) * theta (2 * x) (4 * τ) - theta x τ =
      (1 - (Real.sqrt 2 : ℂ)) *
        ((Real.sqrt 2 : ℂ) * thetaChar (1 / 2) 0 (2 * x) (4 * τ) -
          thetaChar 0 (1 / 2) x τ) := by
  simp only [theta_def, thetaChar_def, ← genTheta_def]
  rw [show (4 : ℂ) * τ = (2 : ℂ) ^ (2 * 1) * τ by norm_num]
  exact genTheta_identity_n2_two x hτ le_rfl

private lemma n4_matveev_components (x τ : ℂ) (ν : ℕ) :
    let τ' : ℂ := (4 : ℂ) ^ (2 * ν) * τ
    let G0 := matveevVector 4 (4 * x) τ' ν 0
    let G2 := matveevVector 4 (4 * x) τ' ν 2
    G0 0 = 2 * genTheta (4 * x) τ' ν + genTheta x τ ν ∧
      G0 1 = genThetaChar (1 / 4) 0 (4 * x) τ' ν + genThetaChar (3 / 4) 0 (4 * x) τ' ν +
        (1 / 2 : ℂ) * (genThetaChar 0 (1 / 4) x τ ν + genThetaChar 0 (3 / 4) x τ ν) ∧
      G0 2 = 2 * genThetaChar (1 / 2) 0 (4 * x) τ' ν + genThetaChar 0 (1 / 2) x τ ν ∧
      G0 3 = G0 1 ∧
      G2 0 = 2 * genTheta (4 * x) τ' ν - genTheta x τ ν ∧
      G2 1 = genThetaChar (1 / 4) 0 (4 * x) τ' ν + genThetaChar (3 / 4) 0 (4 * x) τ' ν -
        (1 / 2 : ℂ) * (genThetaChar 0 (1 / 4) x τ ν + genThetaChar 0 (3 / 4) x τ ν) ∧
      G2 2 = 2 * genThetaChar (1 / 2) 0 (4 * x) τ' ν - genThetaChar 0 (1 / 2) x τ ν ∧
      G2 3 = G2 1 := by
  dsimp only
  set τ' : ℂ := (4 : ℂ) ^ (2 * ν) * τ
  have hsqrt4 : ((Real.sqrt 4 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]; norm_num
  have hτ_div : τ' / (4 : ℂ) ^ (2 * ν) = τ := by
    have h40 : (4 : ℂ) ^ (2 * ν) ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [τ']; field_simp [h40]
  have hp1 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  have hp2 : (-Complex.I) ^ (2 : ℤ) = -1 := by norm_num [zpow_ofNat, Complex.I_sq]
  have hp3 : (-Complex.I) ^ (3 * (2 : ℤ)) = -1 := by
    norm_num [zpow_ofNat, pow_succ, Complex.I_sq]
  have hL1 : genThetaChar (-(1 : ℂ) / 4) 0 (4 * x) τ' ν =
      genThetaChar (3 / 4) 0 (4 * x) τ' ν := by
    have h := genThetaChar_int_add_left 1 (-(1 : ℂ) / 4) 0 (4 * x) τ' ν
    rw [show -(1 : ℂ) / 4 + ((1 : ℤ) : ℂ) = 3 / 4 by norm_num] at h; exact h.symm
  have hL3 : genThetaChar (-(3 : ℂ) / 4) 0 (4 * x) τ' ν =
      genThetaChar (1 / 4) 0 (4 * x) τ' ν := by
    have h := genThetaChar_int_add_left 1 (-(3 : ℂ) / 4) 0 (4 * x) τ' ν
    rw [show -(3 : ℂ) / 4 + ((1 : ℤ) : ℂ) = 1 / 4 by norm_num] at h; exact h.symm
  have hL2 : genThetaChar (-(2 : ℂ) / 4) 0 (4 * x) τ' ν =
      genThetaChar (1 / 2) 0 (4 * x) τ' ν := by
    have h := genThetaChar_int_add_left 1 (-(2 : ℂ) / 4) 0 (4 * x) τ' ν
    rw [show -(2 : ℂ) / 4 + ((1 : ℤ) : ℂ) = 1 / 2 by norm_num] at h; exact h.symm
  have hR0 : genTheta (((0 : ℂ) + 4 * x) / 4) τ ν = genTheta x τ ν := by
    rw [show ((0 : ℂ) + 4 * x) / 4 = x by ring]
  have hRm0 : genTheta ((4 * x - (0 : ℂ)) / 4) τ ν = genTheta x τ ν := by
    rw [show (4 * x - (0 : ℂ)) / 4 = x by ring]
  have hR1 : genTheta (((1 : ℂ) + 4 * x) / 4) τ ν = genThetaChar 0 (1 / 4) x τ ν := by
    rw [show ((1 : ℂ) + 4 * x) / 4 = x + 1 / 4 by ring, genThetaChar_zero_left]
  have hRm1 : genTheta ((4 * x - (1 : ℂ)) / 4) τ ν = genThetaChar 0 (3 / 4) x τ ν := by
    rw [← genTheta_add_one_x _ τ ν, show (4 * x - (1 : ℂ)) / 4 + 1 = x + 3 / 4 by ring,
      genThetaChar_zero_left]
  have hR3 : genTheta (((3 : ℂ) + 4 * x) / 4) τ ν = genThetaChar 0 (3 / 4) x τ ν := by
    rw [show ((3 : ℂ) + 4 * x) / 4 = x + 3 / 4 by ring, genThetaChar_zero_left]
  have hRm3 : genTheta ((4 * x - (3 : ℂ)) / 4) τ ν = genThetaChar 0 (1 / 4) x τ ν := by
    rw [← genTheta_add_one_x _ τ ν, show (4 * x - (3 : ℂ)) / 4 + 1 = x + 1 / 4 by ring,
      genThetaChar_zero_left]
  have hR2 : genTheta (((2 : ℂ) + 4 * x) / 4) τ ν = genThetaChar 0 (1 / 2) x τ ν := by
    rw [show ((2 : ℂ) + 4 * x) / 4 = x + 1 / 2 by ring, genThetaChar_zero_left]
  have hRm2 : genTheta ((4 * x - (2 : ℂ)) / 4) τ ν = genThetaChar 0 (1 / 2) x τ ν := by
    rw [← genTheta_add_one_x _ τ ν, show (4 * x - (2 : ℂ)) / 4 + 1 = x + 1 / 2 by ring,
      genThetaChar_zero_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [matveevVector_apply]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, zero_div, neg_zero, zpow_zero,
      one_mul, mul_zero]
    rw [hsqrt4, hτ_div, hR0, hRm0, ← genTheta_def]; ring
  · rw [matveevVector_apply]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat, zpow_zero, one_mul, mul_zero]
    rw [hsqrt4, hτ_div, show -(1 : ℂ) / 4 = -1 / 4 by ring, hL1, hR1, hRm1]
  · rw [matveevVector_apply]
    simp only [show ((2 : Fin 4) : ℕ) = 2 from rfl, Nat.cast_ofNat, zpow_zero, one_mul, mul_zero]
    rw [hsqrt4, hτ_div, show (2 : ℂ) / 4 = 1 / 2 by norm_num,
      show -(2 : ℂ) / 4 = -2 / 4 by ring, hL2, hR2, hRm2]; ring
  · rw [matveevVector_apply, matveevVector_apply]
    simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl, Fin.val_one, Nat.cast_one, Nat.cast_ofNat,
      zpow_zero, one_mul, mul_zero]
    rw [hsqrt4, hτ_div, show -(1 : ℂ) / 4 = -1 / 4 by ring,
      show -(3 : ℂ) / 4 = -3 / 4 by ring, hL1, hL3, hR1, hRm1, hR3, hRm3]; ring
  · rw [matveevVector_apply]
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, zero_div, neg_zero, hp1, hp2, hp3,
      one_mul]
    rw [hsqrt4, hτ_div, hR0, hRm0, ← genTheta_def]; ring
  · rw [matveevVector_apply]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat, hp1, hp2, hp3, one_mul]
    rw [hsqrt4, hτ_div, show -(1 : ℂ) / 4 = -1 / 4 by ring, hL1, hR1, hRm1]; ring
  · rw [matveevVector_apply]
    simp only [show ((2 : Fin 4) : ℕ) = 2 from rfl, Nat.cast_ofNat, hp1, hp2, hp3, one_mul]
    rw [hsqrt4, hτ_div, show (2 : ℂ) / 4 = 1 / 2 by norm_num,
      show -(2 : ℂ) / 4 = -2 / 4 by ring, hL2, hR2, hRm2]; ring
  · rw [matveevVector_apply, matveevVector_apply]
    simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl, Fin.val_one, Nat.cast_one, Nat.cast_ofNat,
      hp1, hp2, hp3, one_mul]
    rw [hsqrt4, hτ_div, show -(1 : ℂ) / 4 = -1 / 4 by ring,
      show -(3 : ℂ) / 4 = -3 / 4 by ring, hL1, hL3, hR1, hRm1, hR3, hRm3]; ring

private lemma posDFTMatrix_four_mulVec_rows (v : Fin 4 → ℂ) :
    (Matrix.posDFTMatrix 4 *ᵥ v) 0 = (1 / 2 : ℂ) * (v 0 + v 1 + v 2 + v 3) ∧
      (Matrix.posDFTMatrix 4 *ᵥ v) 1 =
        (1 / 2 : ℂ) * (v 0 + Complex.I * v 1 - v 2 - Complex.I * v 3) ∧
      (Matrix.posDFTMatrix 4 *ᵥ v) 2 = (1 / 2 : ℂ) * (v 0 - v 1 + v 2 - v 3) := by
  have hsqrt4 : ((Real.sqrt 4 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]; norm_num
  have hexp0 : Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I := by
    rw [show (2 : ℂ) * Real.pi * Complex.I / 4 = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hexp2 : Complex.exp (2 * Real.pi * Complex.I * 2 / 4) = -1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * 2 / 4 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hexp3 : Complex.exp (2 * Real.pi * Complex.I * 3 / 4) = -Complex.I := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * 3 / 4 =
        Real.pi * Complex.I + (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  have hexp4 : Complex.exp (2 * Real.pi * Complex.I * 2 * 2 / 4) = 1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * 2 * 2 / 4 = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  have hexp6 : Complex.exp (2 * Real.pi * Complex.I * 2 * 3 / 4) = -1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * 2 * 3 / 4 =
        2 * Real.pi * Complex.I + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp [Matrix.posDFTMatrix_apply, hsqrt4]; ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Matrix.posDFTMatrix_apply, Fin.val_zero, Fin.val_one,
      show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Complex.exp_zero, mul_one, hsqrt4]
    rw [hexp0, hexp2, hexp3]; ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Matrix.posDFTMatrix_apply, Fin.val_zero, Fin.val_one,
      show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Complex.exp_zero, mul_one, hsqrt4]
    rw [hexp2, hexp4, hexp6]; ring

/-- Generalized order-`ν` first `n = 4` identity (`1 ≤ ν`). -/
theorem genTheta_identity_n4_one (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) {ν : ℕ} (hν : 1 ≤ ν) :
    2 * (genTheta (4 * x) ((4 : ℂ) ^ (2 * ν) * τ) ν +
        genThetaChar (1 / 2) 0 (4 * x) ((4 : ℂ) ^ (2 * ν) * τ) ν) =
      genTheta x τ ν + genThetaChar 0 (1 / 2) x τ ν := by
  let τ' : ℂ := (4 : ℂ) ^ (2 * ν) * τ
  have hτ' : 0 < τ'.im := imag_pos_nat_pow_mul (by decide : 0 < 4) hτ ν
  have hmv := matveev_theorem (by decide : 0 < 4) (4 * x) hτ' hν 2
  have hp2 : Complex.I ^ (2 : ℤ) = -1 := by norm_num [zpow_ofNat, Complex.I_sq]
  rw [hp2, neg_one_smul] at hmv
  obtain ⟨_, _, _, _, hG20, _, hG22, hG23⟩ := n4_matveev_components x τ ν
  obtain ⟨hr0, _, hr2⟩ := posDFTMatrix_four_mulVec_rows (matveevVector 4 (4 * x) τ' ν 2)
  have hrow0 := congrFun hmv 0
  have hrow2 := congrFun hmv 2
  rw [hr0, Pi.neg_apply, hG23] at hrow0
  rw [hr2, Pi.neg_apply, hG23] at hrow2
  have hsum : matveevVector 4 (4 * x) τ' ν 2 0 + matveevVector 4 (4 * x) τ' ν 2 2 = 0 := by
    linear_combination (1 / 2 : ℂ) * (hrow0 + hrow2)
  rw [hG20, hG22] at hsum
  linear_combination hsum

/-- Specialization of `genTheta_identity_n4_one` at `ν = 1`. -/
theorem theta_identity_n4_one (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    2 * (theta (4 * x) (16 * τ) + thetaChar (1 / 2) 0 (4 * x) (16 * τ)) =
      theta x τ + thetaChar 0 (1 / 2) x τ := by
  simp only [theta_def, thetaChar_def, ← genTheta_def]
  rw [show (16 : ℂ) * τ = (4 : ℂ) ^ (2 * 1) * τ by norm_num]
  exact genTheta_identity_n4_one x hτ le_rfl

/-- Generalized order-`ν` second `n = 4` identity (`1 ≤ ν`). -/
theorem genTheta_identity_n4_two (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) {ν : ℕ} (hν : 1 ≤ ν) :
    2 * genTheta (4 * x) ((4 : ℂ) ^ (2 * ν) * τ) ν +
        (genThetaChar (1 / 4) 0 (4 * x) ((4 : ℂ) ^ (2 * ν) * τ) ν +
          genThetaChar (3 / 4) 0 (4 * x) ((4 : ℂ) ^ (2 * ν) * τ) ν) =
      genTheta x τ ν +
        (1 / 2 : ℂ) * (genThetaChar 0 (1 / 4) x τ ν + genThetaChar 0 (3 / 4) x τ ν) := by
  let τ' : ℂ := (4 : ℂ) ^ (2 * ν) * τ
  have hτ' : 0 < τ'.im := imag_pos_nat_pow_mul (by decide : 0 < 4) hτ ν
  have hmv2 := matveev_theorem (by decide : 0 < 4) (4 * x) hτ' hν 2
  have hp2 : Complex.I ^ (2 : ℤ) = -1 := by norm_num [zpow_ofNat, Complex.I_sq]
  rw [hp2, neg_one_smul] at hmv2
  obtain ⟨_, _, _, _, hG20, hG21, hG22, hG23⟩ := n4_matveev_components x τ ν
  obtain ⟨_, hr21, _⟩ := posDFTMatrix_four_mulVec_rows (matveevVector 4 (4 * x) τ' ν 2)
  have h21 := congrFun hmv2 1
  rw [hr21, Pi.neg_apply, hG23, hG20, hG21, hG22] at h21
  have hid1 := genTheta_identity_n4_one x hτ hν
  linear_combination (1 / 2 : ℂ) * hid1 + h21

/-- Specialization of `genTheta_identity_n4_two` at `ν = 1`. -/
theorem theta_identity_n4_two (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    2 * theta (4 * x) (16 * τ) +
        (thetaChar (1 / 4) 0 (4 * x) (16 * τ) + thetaChar (3 / 4) 0 (4 * x) (16 * τ)) =
      theta x τ +
        (1 / 2 : ℂ) * (thetaChar 0 (1 / 4) x τ + thetaChar 0 (3 / 4) x τ) := by
  simp only [theta_def, thetaChar_def, ← genTheta_def]
  rw [show (16 : ℂ) * τ = (4 : ℂ) ^ (2 * 1) * τ by norm_num]
  exact genTheta_identity_n4_two x hτ le_rfl

/-! ### Section 3 (cont.): The `n ∈ {5, 6, 7, 8}` Non-Degenerate `-I` Eigenspace Identity -/

private lemma rank_one_projector_entry_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (hH : Qᴴ = Q) (hidem : Q * Q = Q) (htr : Matrix.trace Q = 1) (i a b : Fin n) :
    Q a a * Q i b = Q a b * Q i a := by
  have hQQ : Qᴴ * Q = Q := by rw [hH, hidem]
  have hsum_eq (u v : Fin n) : ∑ r : Fin n, starRingEnd ℂ (Q r u) * Q r v = Q u v := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def] using
      congrFun (congrFun hQQ u) v
  have hdiag (c : Fin n) : Q c c = ((∑ r : Fin n, ‖Q r c‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hsum_eq c c, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hQim (c : Fin n) : (Q c c).im = 0 := by rw [hdiag c, Complex.ofReal_im]
  have hQre_nn (c : Fin n) : 0 ≤ (Q c c).re := by
    rw [hdiag c, Complex.ofReal_re]; exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hminor_sum (x y : Fin n) :
      ((∑ r : Fin n, ‖Q x x * Q r y - Q x y * Q r x‖ ^ 2 : ℝ) : ℂ) =
        Q x x * (Q x x * Q y y - ((‖Q x y‖ ^ 2 : ℝ) : ℂ)) := by
    have hstar_sq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hQxx_star : starRingEnd ℂ (Q x x) = Q x x :=
      Complex.conj_eq_iff_im.mpr (hQim x)
    have hsym : Q y x = starRingEnd ℂ (Q x y) := by
      have h' := congrFun (congrFun hH y) x
      rw [Matrix.conjTranspose_apply, RCLike.star_def] at h'; exact h'.symm
    have hyx_sum : ∑ r : Fin n, starRingEnd ℂ (Q r y) * Q r x = starRingEnd ℂ (Q x y) := by
      simpa [hsym] using hsum_eq y x
    rw [Complex.ofReal_sum]
    simp_rw [← hstar_sq]
    have hexpand (r : Fin n) :
        starRingEnd ℂ (Q x x * Q r y - Q x y * Q r x) * (Q x x * Q r y - Q x y * Q r x) =
          Q x x * Q x x * (starRingEnd ℂ (Q r y) * Q r y) -
            Q x x * Q x y * (starRingEnd ℂ (Q r y) * Q r x) -
            Q x x * starRingEnd ℂ (Q x y) * (starRingEnd ℂ (Q r x) * Q r y) +
            starRingEnd ℂ (Q x y) * Q x y * (starRingEnd ℂ (Q r x) * Q r x) := by
      simp only [map_sub, map_mul, hQxx_star]; ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_eq y y, hyx_sum, hsum_eq x y, hsum_eq x x]
    rw [mul_assoc (Q x x) (Q x y), mul_comm (Q x y) (starRingEnd ℂ (Q x y)),
      mul_assoc (Q x x) (starRingEnd ℂ (Q x y)), hstar_sq]
    ring
  have hminor_nn (x y : Fin n) : 0 ≤ (Q x x).re * (Q y y).re - ‖Q x y‖ ^ 2 := by
    by_cases hxx : (Q x x).re = 0
    · have hsum0 : ∑ r : Fin n, ‖Q r x‖ ^ 2 = 0 := by
        have h := congrArg Complex.re (hdiag x); rw [Complex.ofReal_re] at h; linarith
      have hcol0 : ∀ r : Fin n, Q r x = 0 := fun r ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp hsum0 r (Finset.mem_univ r)))
      have hQxy0 : Q x y = 0 := by
        have h := hsum_eq x y; simp only [hcol0, map_zero, zero_mul, Finset.sum_const_zero] at h
        exact h.symm
      rw [hxx, zero_mul, hQxy0, norm_zero, sq, zero_mul, sub_zero]
    · have hxx_pos : 0 < (Q x x).re := lt_of_le_of_ne (hQre_nn x) (Ne.symm hxx)
      have hre := congrArg Complex.re (hminor_sum x y); rw [Complex.ofReal_re] at hre
      have hmul_re : (Q x x * (Q x x * Q y y - ((‖Q x y‖ ^ 2 : ℝ) : ℂ))).re =
          (Q x x).re * ((Q x x).re * (Q y y).re - ‖Q x y‖ ^ 2) := by
        have hxre : Q x x = ((Q x x).re : ℂ) := Complex.ext rfl (hQim x)
        have hyre : Q y y = ((Q y y).re : ℂ) := Complex.ext rfl (hQim y)
        conv_lhs => rw [hxre, hyre]
        norm_cast
      rw [hmul_re] at hre
      exact nonneg_of_mul_nonneg_right
        (by rw [← hre]; exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _) hxx_pos
  have htot :
      ∑ x : Fin n, ∑ y : Fin n, ((Q x x).re * (Q y y).re - ‖Q x y‖ ^ 2) = 0 := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have htr_re : ∑ x : Fin n, (Q x x).re = 1 := by
      simpa [Matrix.trace, Matrix.diag_apply] using congrArg Complex.re htr
    have hnorm_sum : ∑ x : Fin n, ∑ y : Fin n, ‖Q x y‖ ^ 2 = 1 := by
      calc
        ∑ x : Fin n, ∑ y : Fin n, ‖Q x y‖ ^ 2 = ∑ y : Fin n, ∑ x : Fin n, ‖Q x y‖ ^ 2 :=
          Finset.sum_comm
        _ = ∑ y : Fin n, (Q y y).re := Finset.sum_congr rfl fun y _ ↦ by
          have h := (congrArg Complex.re (hdiag y)).symm; rwa [Complex.ofReal_re] at h
        _ = 1 := htr_re
    rw [htr_re, hnorm_sum]; norm_num
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ hminor_nn x y).mp htot a (Finset.mem_univ a)
  have hinner :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hminor_nn a y).mp houter b (Finset.mem_univ b)
  have hre_all : ∑ r : Fin n, ‖Q a a * Q r b - Q a b * Q r a‖ ^ 2 = 0 := by
    have h := congrArg Complex.re (hminor_sum a b)
    have hare : Q a a = ((Q a a).re : ℂ) := Complex.ext rfl (hQim a)
    have hbre : Q b b = ((Q b b).re : ℂ) := Complex.ext rfl (hQim b)
    rw [Complex.ofReal_re] at h
    conv_rhs at h => rw [hare, hbre]
    have h0 :
        (((Q a a).re : ℂ) * (((Q a a).re : ℂ) * ((Q b b).re : ℂ) - ((‖Q a b‖ ^ 2 : ℝ) : ℂ))).re =
          (Q a a).re * ((Q a a).re * (Q b b).re - ‖Q a b‖ ^ 2) := by
      norm_cast
    rw [h0, hinner, mul_zero] at h; exact h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp hre_all i (Finset.mem_univ i))))

private lemma rank_one_projector_vec_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (hH : Qᴴ = Q) (hidem : Q * Q = Q) (htr : Matrix.trace Q = 1)
    {v : Fin n → ℂ} (hv : Q *ᵥ v = v) (i a : Fin n) :
    Q a a * v i = Q i a * v a := by
  calc
    Q a a * v i = Q a a * (Q *ᵥ v) i := by rw [hv]
    _ = ∑ b : Fin n, (Q a a * Q i b) * v b := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ b : Fin n, (Q a b * Q i a) * v b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [rank_one_projector_entry_eq Q hH hidem htr i a b]
    _ = Q i a * (Q *ᵥ v) a := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = Q i a * v a := by rw [hv]

private lemma dftProjMat_neg_I_col_diff {n : ℕ} (hn5 : 5 ≤ n) :
    let Q := dftProjMat n (-Complex.I)
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    Q e1 e1 - Q e1 (-e1) = 1 / 2 - ((Real.sqrt n : ℂ)⁻¹) * (Real.sin (2 * Real.pi / n) : ℂ) ∧
      Q e2 e1 - Q e2 (-e1) = -((Real.sqrt n : ℂ)⁻¹) * (Real.sin (4 * Real.pi / n) : ℂ) := by
  dsimp only
  have hnz : NeZero n := ⟨by omega⟩
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.posDFTMatrix n
  let Q : Matrix (Fin n) (Fin n) ℂ := dftProjMat n (-Complex.I)
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  have hi1 : (-Complex.I)⁻¹ = Complex.I := by simp
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by simp [pow_succ]
  have hA3 : A ^ 3 = Aᴴ := posDFTMatrix_pow_three n
  have hA_symm (i j : Fin n) : A i j = A j i := by
    change Matrix.posDFTMatrix n i j = Matrix.posDFTMatrix n j i
    rw [← Matrix.transpose_apply (Matrix.posDFTMatrix n) j i, Matrix.transpose_posDFTMatrix]
  have hA_star (i j : Fin n) : star (A i j) = A (-i) j := Matrix.star_posDFTMatrix_apply n i j
  have h_neg (i j : Fin n) : A i (-j) = (A ^ 3) i j ∧ (A ^ 3) i (-j) = A i j := by
    refine ⟨?_, ?_⟩
    · rw [hA3, Matrix.conjTranspose_apply, hA_star j i, hA_symm (-j) i]
    · rw [hA3, Matrix.conjTranspose_apply, hA_star (-j) i, neg_neg, hA_symm j i]
  have hsin_term (i j : Fin n) :
      Complex.I * (A i j - (A ^ 3) i j) =
        -2 * ((Real.sqrt n : ℂ)⁻¹) *
          (Real.sin (2 * Real.pi * (i : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) := by
    have hAij : A i j = ((Real.sqrt n : ℂ)⁻¹) *
        Complex.exp (((2 * Real.pi * (i : ℝ) * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      change Matrix.posDFTMatrix n i j = _
      rw [Matrix.posDFTMatrix_apply]; congr 2; push_cast; ring
    have hA3ij : (A ^ 3) i j = ((Real.sqrt n : ℂ)⁻¹) *
        Complex.exp (-(((2 * Real.pi * (i : ℝ) * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      rw [hA3, Matrix.conjTranspose_apply, hA_symm j i, hAij, RCLike.star_def, map_mul, map_inv₀,
        Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    set θ : ℝ := 2 * Real.pi * (i : ℝ) * (j : ℝ) / (n : ℝ)
    rw [hAij, hA3ij, Complex.exp_ofReal_mul_I,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring_nf; rw [Complex.I_sq]; ring
  have hdiff (i : Fin n) :
      Q i e1 - Q i (-e1) =
        (1 / 4 : ℂ) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) i e1 - (1 : Matrix (Fin n) (Fin n) ℂ) i (-e1)) -
            ((A ^ 2) i e1 - (A ^ 2) i (-e1)) +
            2 * (Complex.I * (A i e1 - (A ^ 3) i e1))) := by
    change dftProjMat n (-Complex.I) i e1 - dftProjMat n (-Complex.I) i (-e1) = _
    simp only [dftProjMat_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [hi1, hi2, hi3]
    change (1 / 4 : ℂ) * ((1 : Matrix _ _ ℂ) i e1 + Complex.I * A i e1 + (-1 : ℂ) * (A ^ 2) i e1 +
        (-Complex.I) * (A ^ 3) i e1) -
      (1 / 4 : ℂ) * ((1 : Matrix _ _ ℂ) i (-e1) + Complex.I * A i (-e1) +
        (-1 : ℂ) * (A ^ 2) i (-e1) + (-Complex.I) * (A ^ 3) i (-e1)) = _
    rw [(h_neg i e1).1, (h_neg i e1).2]; ring
  have hne_neg1 : e1 ≠ -e1 := by
    intro h; have hv := congrArg Fin.val h
    rw [Fin.val_neg' e1, Nat.mod_eq_of_lt (by dsimp [e1]; omega)] at hv; dsimp [e1] at hv; omega
  have hne_21 : e2 ≠ e1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [e1, e2] at hv; omega
  have hne_2neg1 : e2 ≠ -e1 := by
    intro h; have hv := congrArg Fin.val h
    rw [Fin.val_neg' e1, Nat.mod_eq_of_lt (by dsimp [e1]; omega)] at hv
    dsimp [e1, e2] at hv; omega
  have hne_neg21 : -e2 ≠ e1 := by
    intro h; have hv := congrArg Fin.val h
    rw [Fin.val_neg' e2, Nat.mod_eq_of_lt (by dsimp [e2]; omega)] at hv
    dsimp [e1, e2] at hv; omega
  have hne_neg2neg1 : -e2 ≠ -e1 := fun h ↦ hne_21 (neg_inj.mp h)
  constructor
  · rw [hdiff e1, Matrix.one_apply_eq, Matrix.one_apply_ne hne_neg1]
    change (1 / 4 : ℂ) * ((1 - 0) -
        (((Matrix.posDFTMatrix n) ^ 2) e1 e1 - ((Matrix.posDFTMatrix n) ^ 2) e1 (-e1)) +
        2 * (Complex.I * (A e1 e1 - (A ^ 3) e1 e1))) = _
    rw [posDFTMatrix_sq_apply_neg, posDFTMatrix_sq_apply_neg, ite_eq_right hne_neg1.symm,
      ite_eq_left rfl, hsin_term e1 e1]
    have hθ : 2 * Real.pi * ((e1 : ℕ) : ℝ) * ((e1 : ℕ) : ℝ) / (n : ℝ) = 2 * Real.pi / n := by
      dsimp [e1]; ring
    rw [hθ]; ring
  · rw [hdiff e2, Matrix.one_apply_ne hne_21, Matrix.one_apply_ne hne_2neg1]
    change (1 / 4 : ℂ) * ((0 - 0) -
        (((Matrix.posDFTMatrix n) ^ 2) e2 e1 - ((Matrix.posDFTMatrix n) ^ 2) e2 (-e1)) +
        2 * (Complex.I * (A e2 e1 - (A ^ 3) e2 e1))) = _
    rw [posDFTMatrix_sq_apply_neg, posDFTMatrix_sq_apply_neg, ite_eq_right hne_neg21,
      ite_eq_right hne_neg2neg1, hsin_term e2 e1]
    have hθ : 2 * Real.pi * ((e2 : ℕ) : ℝ) * ((e1 : ℕ) : ℝ) / (n : ℝ) = 4 * Real.pi / n := by
      dsimp [e1, e2]; push_cast; ring
    rw [hθ]; ring

/-- Generalized order-`ν` identity for `n ∈ {5, 6, 7, 8}` (`1 ≤ ν`). -/
theorem genTheta_identity_n_5678 {n : ℕ} (hn : n ∈ ({5, 6, 7, 8} : Finset ℕ)) (x : ℂ) {τ : ℂ}
    (hτ : 0 < τ.im) {ν : ℕ} (hν : 1 ≤ ν) :
    genThetaChar (1 / n) 0 (n * x) ((n : ℂ) ^ (2 * ν) * τ) ν -
        genThetaChar (-1 / n) 0 (n * x) ((n : ℂ) ^ (2 * ν) * τ) ν +
        ((Real.sqrt n : ℂ)⁻¹) *
          (Complex.I * genThetaChar 0 (1 / n) x τ ν -
            Complex.I * genThetaChar 0 (-1 / n) x τ ν) =
      (genThetaChar (2 / n) 0 (n * x) ((n : ℂ) ^ (2 * ν) * τ) ν -
        genThetaChar (-2 / n) 0 (n * x) ((n : ℂ) ^ (2 * ν) * τ) ν +
        ((Real.sqrt n : ℂ)⁻¹) *
          (Complex.I * genThetaChar 0 (2 / n) x τ ν -
            Complex.I * genThetaChar 0 (-2 / n) x τ ν)) *
        (((Real.sin (2 * Real.pi / n) - Real.sqrt n / 2) / Real.sin (4 * Real.pi / n) : ℝ) :
          ℂ) := by
  have hn5 : 5 ≤ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
  have hn0 : 0 < n := by omega
  have hnz : NeZero n := ⟨hn0.ne'⟩
  have hdiv4 : (n - 1) / 4 = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
  have hnegI4 : (-Complex.I) ^ 4 = 1 := by norm_num [pow_succ, Complex.I_sq]
  set Q : Matrix (Fin n) (Fin n) ℂ := dftProjMat n (-Complex.I)
  have hH : Qᴴ = Q := dftProjMat_conjTranspose_neg_I n
  have hidem : Q * Q = Q := isIdempotentElem_dftProjMat n hnegI4
  have htr : Matrix.trace Q = 1 := by
    have hfr := finrank_eigenspace_posDFTMatrix_neg_I n
    rw [hdiv4] at hfr
    have htr' := finrank_eigenspace_posDFTMatrix_eq_trace n hnegI4
    rw [hfr, Nat.cast_one] at htr'; exact htr'.symm
  have ha_ex : ∃ a : Fin n, Q a a ≠ 0 := by
    by_contra h; push Not at h
    have htr0 : Matrix.trace Q = 0 := by rw [Matrix.trace]; exact Finset.sum_eq_zero fun a _ ↦ h a
    rw [htr0] at htr; exact zero_ne_one htr
  obtain ⟨a, ha⟩ := ha_ex
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  let v0 : Fin n → ℂ := fun i ↦ Q i e1 - Q i (-e1)
  have hv0_fix : Q *ᵥ v0 = v0 := by
    have hv0_eq : v0 = Q *ᵥ (Pi.single e1 1 - Pi.single (-e1) 1) := by
      ext i; rw [Matrix.mulVec_sub]; simp [v0, Matrix.mulVec_single]
    rw [hv0_eq, Matrix.mulVec_mulVec, hidem]
  let τ' : ℂ := (n : ℂ) ^ (2 * ν) * τ
  have hτ' : 0 < τ'.im := imag_pos_nat_pow_mul hn0 hτ ν
  let G : Fin n → ℂ := matveevVector n ((n : ℂ) * x) τ' ν 3
  have hAG : Matrix.posDFTMatrix n *ᵥ G = (-Complex.I) • G := by
    have hmv := matveev_theorem hn0 ((n : ℂ) * x) hτ' hν 3
    have hI3 : Complex.I ^ (3 : ℤ) = -Complex.I := by
      norm_num [zpow_ofNat, pow_succ, Complex.I_sq]
    rwa [hI3] at hmv
  have hG_fix : Q *ᵥ G = G := by
    have h2 : (Matrix.posDFTMatrix n) ^ 2 *ᵥ G = -G := by
      rw [sq, ← Matrix.mulVec_mulVec, hAG, Matrix.mulVec_smul, hAG, smul_smul]
      have hII : (-Complex.I) * (-Complex.I) = -1 := by simp
      rw [hII, neg_one_smul]
    have h3 : (Matrix.posDFTMatrix n) ^ 3 *ᵥ G = Complex.I • G := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_neg, hAG]; ext i; simp
    have hi1 : (-Complex.I)⁻¹ = Complex.I := by simp
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hi3 : Complex.I ^ 3 = -Complex.I := by simp [pow_succ]
    rw [show Q = dftProjMat n (-Complex.I) from rfl, dftProjMat_def, hi1, hi2, hi3,
      Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hAG, h2, h3]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hprop : v0 e2 * G e1 = v0 e1 * G e2 := by
    have h1 := rank_one_projector_vec_eq Q hH hidem htr hv0_fix e1 a
    have h2 := rank_one_projector_vec_eq Q hH hidem htr hv0_fix e2 a
    have h3 := rank_one_projector_vec_eq Q hH hidem htr hG_fix e1 a
    have h4 := rank_one_projector_vec_eq Q hH hidem htr hG_fix e2 a
    apply mul_left_cancel₀ (mul_ne_zero ha ha)
    calc
      Q a a * Q a a * (v0 e2 * G e1) = (Q a a * v0 e2) * (Q a a * G e1) := by ring
      _ = (Q e2 a * v0 a) * (Q e1 a * G a) := by rw [h2, h3]
      _ = (Q e1 a * v0 a) * (Q e2 a * G a) := by ring
      _ = (Q a a * v0 e1) * (Q a a * G e2) := by rw [h1, h4]
      _ = Q a a * Q a a * (v0 e1 * G e2) := by ring
  obtain ⟨hv1, hv2⟩ := dftProjMat_neg_I_col_diff hn5
  have hv1' : v0 e1 = 1 / 2 - ((Real.sqrt n : ℂ)⁻¹) * (Real.sin (2 * Real.pi / n) : ℂ) := hv1
  have hv2' : v0 e2 = -((Real.sqrt n : ℂ)⁻¹) * (Real.sin (4 * Real.pi / n) : ℂ) := hv2
  have hsin_pos : 0 < Real.sin (4 * Real.pi / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr hn0)
    · rw [div_lt_iff₀ (Nat.cast_pos.mpr hn0)]
      have h4n : (4 : ℝ) < n := by exact_mod_cast (by omega : 4 < n)
      linarith [mul_lt_mul_of_pos_left h4n Real.pi_pos]
  have hsin_ne : (Real.sin (4 * Real.pi / n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)).ne'
  have hG_rel : (Real.sin (4 * Real.pi / n) : ℂ) * G e1 =
      (Real.sin (2 * Real.pi / n) - Real.sqrt n / 2 : ℂ) * G e2 := by
    have hmul := congrArg (-(Real.sqrt n : ℂ) * ·) hprop
    rw [hv1', hv2'] at hmul
    linear_combination hmul +
      (Real.sin (2 * Real.pi / n) : ℂ) * G e2 * mul_inv_cancel₀ hsqrt_ne -
      (Real.sin (4 * Real.pi / n) : ℂ) * G e1 * mul_inv_cancel₀ hsqrt_ne
  have hG_div : G e1 = G e2 *
      (((Real.sin (2 * Real.pi / n) - Real.sqrt n / 2) / Real.sin (4 * Real.pi / n) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hsin_ne
    rw [hG_rel, mul_left_comm, ← Complex.ofReal_mul, mul_div_cancel₀ _ hsin_pos.ne']
    push_cast; ring
  have hτ_div : τ' / (n : ℂ) ^ (2 * ν) = τ := by
    have hnC : (n : ℂ) ^ (2 * ν) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn0.ne')
    simp only [τ']; field_simp [hnC]
  have hnC0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hp1 : (-1 : ℂ) ^ (3 : ℤ) = -1 := by norm_num
  have hp2 : (-Complex.I) ^ (3 : ℤ) = Complex.I := by
    norm_num [zpow_ofNat, pow_succ, Complex.I_sq]
  have hp3 : (-Complex.I) ^ (3 * (3 : ℤ)) = -Complex.I := by
    norm_num [zpow_ofNat, pow_succ, Complex.I_sq]
  have hGe1 : G e1 =
      genThetaChar (1 / n) 0 (n * x) τ' ν - genThetaChar (-1 / n) 0 (n * x) τ' ν +
        ((Real.sqrt n : ℂ)⁻¹) *
          (Complex.I * genThetaChar 0 (1 / n) x τ ν -
            Complex.I * genThetaChar 0 (-1 / n) x τ ν) := by
    simp only [G, matveevVector_apply, e1, Nat.cast_one, hp1, hp2, hp3, hτ_div]
    rw [show ((1 : ℂ) + (n : ℂ) * x) / n = x + 1 / n by field_simp [hnC0]; ring,
      show ((n : ℂ) * x - 1) / n = x + (-1 / n) by field_simp [hnC0]; ring,
      genThetaChar_zero_left, genThetaChar_zero_left,
      show -(1 : ℂ) / n = -1 / n by ring]; ring
  have hGe2 : G e2 =
      genThetaChar (2 / n) 0 (n * x) τ' ν - genThetaChar (-2 / n) 0 (n * x) τ' ν +
        ((Real.sqrt n : ℂ)⁻¹) *
          (Complex.I * genThetaChar 0 (2 / n) x τ ν -
            Complex.I * genThetaChar 0 (-2 / n) x τ ν) := by
    simp only [G, matveevVector_apply, e2, Nat.cast_ofNat, hp1, hp2, hp3, hτ_div]
    rw [show ((2 : ℂ) + (n : ℂ) * x) / n = x + 2 / n by field_simp [hnC0]; ring,
      show ((n : ℂ) * x - 2) / n = x + (-2 / n) by field_simp [hnC0]; ring,
      genThetaChar_zero_left, genThetaChar_zero_left,
      show -(2 : ℂ) / n = -2 / n by ring]; ring
  rw [← hGe1, ← hGe2]; exact hG_div

/-- Specialization of `genTheta_identity_n_5678` at `ν = 1`. -/
theorem theta_identity_n_5678 {n : ℕ} (hn : n ∈ ({5, 6, 7, 8} : Finset ℕ)) (x : ℂ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    thetaChar (1 / n) 0 (n * x) ((n : ℂ) ^ 2 * τ) -
        thetaChar (-1 / n) 0 (n * x) ((n : ℂ) ^ 2 * τ) +
        ((Real.sqrt n : ℂ)⁻¹) *
          (Complex.I * thetaChar 0 (1 / n) x τ - Complex.I * thetaChar 0 (-1 / n) x τ) =
      (thetaChar (2 / n) 0 (n * x) ((n : ℂ) ^ 2 * τ) -
        thetaChar (-2 / n) 0 (n * x) ((n : ℂ) ^ 2 * τ) +
        ((Real.sqrt n : ℂ)⁻¹) *
          (Complex.I * thetaChar 0 (2 / n) x τ - Complex.I * thetaChar 0 (-2 / n) x τ)) *
        (((Real.sin (2 * Real.pi / n) - Real.sqrt n / 2) / Real.sin (4 * Real.pi / n) : ℝ) :
          ℂ) := by
  simp only [thetaChar_def]
  rw [show (n : ℂ) ^ 2 * τ = (n : ℂ) ^ (2 * 1) * τ by ring]
  exact genTheta_identity_n_5678 hn x hτ le_rfl

end Papers.arxiv_2312_05844

end
