module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Davide Palitta, "A New
   ParaDiag Time-Parallel Time Integration Method", arXiv:2304.12597,
   https://arxiv.org/abs/2304.12597, DOI: https://doi.org/10.1137/23m1568028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Unnormalized Discrete Fourier Transform, Circulant Shifts, and Roots-of-Unity Resolvents

Shared Fourier-analytic foundations for the ParaDiag time-parallel integration scheme of
Gander and Palitta (`arXiv:2304.12597`), built directly over canonical
`PaperLib.LinearAlgebra.Matrix` carriers (`Matrix.dftMatrix`, `Matrix.twistedShift`,
`Matrix.twistedCirculantPoly`):

- Unnormalized DFT matrix `fourierMat ℓ = (√ℓ : ℂ) • dftMatrix ℓ`, symmetry, unitarity scaling,
  explicit inverse `(fourierMat ℓ)⁻¹ = (ℓ : ℂ)⁻¹ • (fourierMat ℓ)ᴴ`, and action on coordinate
  vectors (`e₀` and `e_{ℓ-1}`).
- Circulant eigenvalues `paradiagEig ℓ i = exp(-2πi · i / ℓ)` and SMW weights
  `paradiagGamma ℓ i = π_i / ℓ`, diagonalization of the cyclic subdiagonal shift
  `Matrix.twistedShift ℓ 1` and general lower-band circulants `Matrix.twistedCirculantPoly ℓ s r 1`.
- Algebraic roots-of-unity resolvent partial fraction identity
  `∑ i, π_i / (a - π_i) = ℓ / (a^ℓ - 1)` and positive real-axis spectral bounds.

## Main declarations

- `paradiagOmega`, `paradiagEig`, `paradiagGamma`, `fourierMat`
- `fourierMat_mul_twistedShift_one`, `fourierMat_mul_twistedShift_one_mul_inv`,
  `fourierMat_mul_twistedCirculantPoly_mul_inv`
- `sum_paradiagEig_div`, `one_add_sum_paradiagGamma_div`,
  `one_div_pow_succ_sub_one_pos`, `one_div_pow_succ_sub_one_le`
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2304_12597

/-! ### 1. Roots of unity `ω`, eigenvalues `π_i`, and weights `γ_i` -/

/-- Primitive `ℓ`-th root of unity `ω = exp(-2πi / ℓ)` used in the ParaDiag FFT convention. -/
noncomputable def paradiagOmega (ℓ : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (ℓ : ℂ))

/-- Definitional unfolding of `paradiagOmega`. -/
theorem paradiagOmega_def (ℓ : ℕ) :
    paradiagOmega ℓ = Complex.exp (-2 * Real.pi * Complex.I / (ℓ : ℂ)) := by rfl

/-- Eigenvalue `π_i = exp(-2πi · i / ℓ)` of the cyclic subdiagonal shift matrix `C_1`. -/
noncomputable def paradiagEig (ℓ : ℕ) (i : Fin ℓ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ))

/-- Definitional unfolding of `paradiagEig`. -/
theorem paradiagEig_def (ℓ : ℕ) (i : Fin ℓ) :
    paradiagEig ℓ i = Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ)) := by rfl

/-- `paradiagEig ℓ i` equals `(paradiagOmega ℓ) ^ (i : ℕ)`. -/
theorem paradiagEig_eq_omega_pow (ℓ : ℕ) (i : Fin ℓ) :
    paradiagEig ℓ i = (paradiagOmega ℓ) ^ (i : ℕ) := by
  rw [paradiagEig_def, paradiagOmega_def, ← Complex.exp_nat_mul]
  congr 1; ring

/-- Every `paradiagEig ℓ i` is an `ℓ`-th root of unity when `ℓ ≠ 0`. -/
@[simp, grind =]
theorem paradiagEig_pow_eq_one {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ) :
    (paradiagEig ℓ i) ^ ℓ = 1 := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [paradiagEig_def, ← Complex.exp_nat_mul,
    show (ℓ : ℂ) * (-2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ)) =
      ((-(i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hℓ]]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- Paper formula `π_i = ω^{-(\ell-1)(i-1)}` (0-indexed: `(ω⁻¹) ^ ((ℓ - 1) * i)`). -/
theorem paradiagEig_eq_inv_omega_pow {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ) :
    paradiagEig ℓ i = (paradiagOmega ℓ)⁻¹ ^ ((ℓ - 1) * (i : ℕ)) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hℓ_pos : 1 ≤ ℓ := NeZero.pos ℓ
  rw [paradiagEig_def, paradiagOmega_def, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  have hexp : (((ℓ - 1) * (i : ℕ) : ℕ) : ℂ) * -(-2 * Real.pi * Complex.I / (ℓ : ℂ)) =
      -2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ) +
        ((i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmul : (((ℓ - 1) * (i : ℕ) : ℕ) : ℂ) = ((ℓ : ℂ) - 1) * (i : ℂ) := by
      rw [Nat.cast_mul, Nat.cast_sub hℓ_pos, Nat.cast_one]
    rw [hmul]
    push_cast
    field_simp [hℓ]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every `paradiagEig ℓ i` has unit modulus. -/
@[simp, grind =]
theorem norm_paradiagEig (ℓ : ℕ) (i : Fin ℓ) : ‖paradiagEig ℓ i‖ = 1 := by
  rw [paradiagEig_def,
    show -2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ) =
      ((-2 * Real.pi * (i : ℝ) / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- At index `0`, `paradiagEig ℓ 0 = 1`. -/
@[simp, grind =]
theorem paradiagEig_zero (ℓ : ℕ) [NeZero ℓ] : paradiagEig ℓ 0 = 1 := by
  simp [paradiagEig_def]

/-- `paradiagEig ℓ i ≠ 0` unconditionally. -/
theorem paradiagEig_ne_zero (ℓ : ℕ) (i : Fin ℓ) : paradiagEig ℓ i ≠ 0 :=
  Complex.exp_ne_zero _

/-- Conjugate pairing `star (π_i) = π_{-i}` in `Fin ℓ`. -/
@[simp, grind =]
theorem star_paradiagEig {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ) :
    star (paradiagEig ℓ i) = paradiagEig ℓ (-i) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [paradiagEig_def, paradiagEig_def, Complex.star_def, ← Complex.exp_conj,
    show starRingEnd ℂ (-2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ)) =
      2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ) by
      simp [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]]
  by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext hi; simp
  · have hneg : ((-i : Fin ℓ) : ℂ) = (ℓ : ℂ) - (i : ℂ) := by
      rw [Fin.val_neg' i, Nat.mod_eq_of_lt (by omega), Nat.cast_sub i.isLt.le]
    rw [hneg, show -2 * Real.pi * Complex.I * ((ℓ : ℂ) - (i : ℂ)) / (ℓ : ℂ) =
        2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ) +
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hℓ]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Inverse equals star on the unit circle: `(paradiagEig ℓ i)⁻¹ = paradiagEig ℓ (-i)`. -/
theorem inv_paradiagEig {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ) :
    (paradiagEig ℓ i)⁻¹ = paradiagEig ℓ (-i) := by
  have hmul : star (paradiagEig ℓ i) * paradiagEig ℓ i = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', norm_paradiagEig,
      Complex.ofReal_one, one_pow]
  rw [← star_paradiagEig]
  exact (eq_inv_of_mul_eq_one_left hmul).symm

/-- Injectivity of `i ↦ paradiagEig ℓ i` on `Fin ℓ`. -/
theorem paradiagEig_injective {ℓ : ℕ} : Function.Injective (paradiagEig ℓ) := by
  intro i j hij
  have : NeZero ℓ := i.neZero
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hdiv : paradiagEig ℓ i / paradiagEig ℓ j = 1 := by
    rw [hij, div_self (paradiagEig_ne_zero ℓ j)]
  rw [paradiagEig_def, paradiagEig_def, ← Complex.exp_sub] at hdiv
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hdiv
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsub : -(((i : ℂ) - (j : ℂ)) / (ℓ : ℂ)) = (m : ℂ) :=
    mul_left_cancel₀ h2piI <| by linear_combination hm
  have hint : -((i : ℤ) - (j : ℤ)) = (ℓ : ℤ) * m := by
    exact_mod_cast (show -((i : ℂ) - (j : ℂ)) = (ℓ : ℂ) * (m : ℂ) by
      rw [← hsub]; field_simp [hℓ])
  have hm0 : m = 0 := by nlinarith [Int.ofNat_lt.mpr i.2, Int.ofNat_lt.mpr j.2]
  rw [hm0, mul_zero] at hint
  exact Fin.ext (by omega)

/-- Orthogonality sum `∑ i : Fin ℓ, (paradiagEig ℓ i) ^ m = if ℓ ∣ m then ℓ else 0`. -/
theorem sum_paradiagEig_pow {ℓ : ℕ} [NeZero ℓ] (m : ℕ) :
    ∑ i : Fin ℓ, (paradiagEig ℓ i) ^ m = if ℓ ∣ m then (ℓ : ℂ) else 0 := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  set z : ℂ := (paradiagOmega ℓ) ^ m
  have hterm (i : Fin ℓ) : (paradiagEig ℓ i) ^ m = z ^ (i : ℕ) := by
    rw [paradiagEig_eq_omega_pow, ← pow_mul, mul_comm, pow_mul]
  simp_rw [hterm]
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm
    have hz1 : z = 1 := by
      rw [show z = (paradiagOmega ℓ) ^ (ℓ * k) from rfl, pow_mul, paradiagOmega_def,
        ← Complex.exp_nat_mul, show (ℓ : ℂ) * (-2 * Real.pi * Complex.I / (ℓ : ℂ)) =
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hℓ],
        Complex.exp_int_mul_two_pi_mul_I, one_pow]
    simp [hz1]
  · have hz_ne : z ≠ 1 := fun hz1 ↦ by
      rw [show z = (paradiagOmega ℓ) ^ m from rfl, paradiagOmega_def, ← Complex.exp_nat_mul] at hz1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkm : -((m : ℂ) / (ℓ : ℂ)) = (k : ℂ) :=
        mul_left_cancel₀ h2piI <| by linear_combination hk
      have hint : -(m : ℤ) = (ℓ : ℤ) * k := by
        exact_mod_cast (show -(m : ℂ) = (ℓ : ℂ) * (k : ℂ) by rw [← hkm]; field_simp [hℓ])
      exact hm ⟨Int.natAbs k, by
        have hk0 : k ≤ 0 := by nlinarith [Int.natCast_nonneg m, NeZero.pos ℓ]
        have hka : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk0
        exact_mod_cast (show (m : ℤ) = (ℓ : ℤ) * (k.natAbs : ℤ) by rw [hka]; linarith)⟩
    have hzℓ : z ^ ℓ = 1 := by
      rw [show z = (paradiagOmega ℓ) ^ m from rfl, ← pow_mul, mul_comm, pow_mul, paradiagOmega_def,
        ← Complex.exp_nat_mul, show (ℓ : ℂ) * (-2 * Real.pi * Complex.I / (ℓ : ℂ)) =
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hℓ],
        Complex.exp_int_mul_two_pi_mul_I, one_pow]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ z ^ i) ℓ, geom_sum_eq hz_ne, hzℓ, sub_self, zero_div]

/-- Integer-exponent DFT orthogonality
`∑ r : Fin ℓ, (paradiagEig ℓ i)^r * (paradiagEig ℓ j)⁻¹^r = if i = j then ℓ else 0`. -/
theorem sum_paradiagEig_mul_inv {ℓ : ℕ} [NeZero ℓ] (i j : Fin ℓ) :
    ∑ r : Fin ℓ, (paradiagEig ℓ i) ^ (r : ℕ) * ((paradiagEig ℓ j)⁻¹) ^ (r : ℕ) =
      if i = j then (ℓ : ℂ) else 0 := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hterm (r : Fin ℓ) : (paradiagEig ℓ i) ^ (r : ℕ) * ((paradiagEig ℓ j)⁻¹) ^ (r : ℕ) =
      (paradiagEig ℓ (i - j)) ^ (r : ℕ) := by
    rw [paradiagEig_def, paradiagEig_def, paradiagEig_def, ← Complex.exp_nat_mul,
      ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hsub : ((i - j : Fin ℓ) : ℂ) = (i : ℂ) - (j : ℂ) +
        if i < j then (ℓ : ℂ) else 0 := by
      split_ifs with hij
      · rw [Fin.coe_sub_iff_lt.mpr hij, Nat.cast_sub (by omega), Nat.cast_add]; ring
      · rw [Fin.coe_sub_iff_le.mpr (not_lt.mp hij), Nat.cast_sub (not_lt.mp hij)]; ring
    rw [hsub]
    split_ifs with hij
    · have hexp : ((r : ℕ) : ℂ) * (-2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ)) +
          ((r : ℕ) : ℂ) * -(-2 * Real.pi * Complex.I * (j : ℂ) / (ℓ : ℂ)) =
          ((r : ℕ) : ℂ) * (-2 * Real.pi * Complex.I *
            ((i : ℂ) - (j : ℂ) + (ℓ : ℂ)) / (ℓ : ℂ)) +
            (((r : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hℓ]; ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · congr 1; ring
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i - j ≠ 0 := sub_ne_zero.mpr hij
    have hz1 : paradiagEig ℓ (i - j) ≠ 1 := fun h1 ↦
      hne (paradiagEig_injective (h1.trans (paradiagEig_zero ℓ).symm))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      Fin.sum_univ_eq_sum_range (fun r ↦ (paradiagEig ℓ (i - j)) ^ r) ℓ,
      geom_sum_eq hz1, paradiagEig_pow_eq_one, sub_self, zero_div]

/-- SMW weights `γ_i = π_i / ℓ` appearing in `(I + ∑ γ_i ((1 - π_i)I + τK)⁻¹)`. -/
noncomputable def paradiagGamma (ℓ : ℕ) (i : Fin ℓ) : ℂ :=
  (ℓ : ℂ)⁻¹ * paradiagEig ℓ i

/-- Definitional unfolding of `paradiagGamma`. -/
theorem paradiagGamma_def (ℓ : ℕ) (i : Fin ℓ) :
    paradiagGamma ℓ i = (ℓ : ℂ)⁻¹ * paradiagEig ℓ i := by rfl

/-- Modulus bound `‖γ_i‖ = 1 / ℓ ≤ 1` for `ℓ ≥ 1`. -/
theorem norm_paradiagGamma {ℓ : ℕ} (i : Fin ℓ) :
    ‖paradiagGamma ℓ i‖ = (ℓ : ℝ)⁻¹ := by
  rw [paradiagGamma_def, norm_mul, norm_inv, Complex.norm_natCast, norm_paradiagEig, mul_one]

/-- `‖paradiagGamma ℓ i‖ ≤ 1` for `ℓ ≥ 1`. -/
theorem norm_paradiagGamma_le_one {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ) :
    ‖paradiagGamma ℓ i‖ ≤ 1 := by
  rw [norm_paradiagGamma]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos ℓ)

/-- Conjugate symmetry `star (γ_i) = γ_{-i}` in `Fin ℓ`. -/
@[simp, grind =]
theorem star_paradiagGamma {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ) :
    star (paradiagGamma ℓ i) = paradiagGamma ℓ (-i) := by
  rw [paradiagGamma_def, paradiagGamma_def, star_mul', star_paradiagEig,
    Complex.star_def, map_inv₀, Complex.conj_natCast, mul_comm]

/-! ### 2. Unnormalized DFT matrix `F = √ℓ · dftMatrix ℓ` and circulant diagonalization -/

/-- The unnormalized `ℓ × ℓ` discrete Fourier matrix `F` with entries `F_{jk} = exp(-2πi jk / ℓ)`,
defined via `Matrix.dftMatrix` as `(√ℓ : ℂ) • Matrix.dftMatrix ℓ`. -/
noncomputable def fourierMat (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
  (Real.sqrt ℓ : ℂ) • Matrix.dftMatrix ℓ

/-- Definitional unfolding of `fourierMat`. -/
theorem fourierMat_def (ℓ : ℕ) :
    fourierMat ℓ = (Real.sqrt ℓ : ℂ) • Matrix.dftMatrix ℓ := by rfl

/-- Entrywise formula for `fourierMat ℓ` when `ℓ ≥ 1`. -/
@[simp, grind =]
theorem fourierMat_apply {ℓ : ℕ} [NeZero ℓ] (i j : Fin ℓ) :
    fourierMat ℓ i j = Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (ℓ : ℂ)) := by
  have hsqrt : (Real.sqrt ℓ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos ℓ))).ne'
  rw [fourierMat_def, Matrix.smul_apply, Matrix.dftMatrix_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hsqrt, one_mul]

/-- Symmetry `Fᵀ = F`. -/
@[simp]
theorem transpose_fourierMat (ℓ : ℕ) : (fourierMat ℓ)ᵀ = fourierMat ℓ := by
  rw [fourierMat_def, Matrix.transpose_smul, Matrix.transpose_dftMatrix]

/-- `F * Fᴴ = ℓ • 1` for `ℓ ≥ 1`. -/
theorem fourierMat_mul_conjTranspose_self (ℓ : ℕ) [NeZero ℓ] :
    fourierMat ℓ * (fourierMat ℓ)ᴴ = (ℓ : ℂ) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) := by
  have hsq : (Real.sqrt ℓ : ℂ) * star (Real.sqrt ℓ : ℂ) = (ℓ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg ℓ), Complex.ofReal_natCast]
  rw [fourierMat_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.dftMatrix_mul_conjTranspose_self, smul_smul, hsq]

/-- `Fᴴ * F = ℓ • 1` for `ℓ ≥ 1`. -/
theorem fourierMat_conjTranspose_mul_self (ℓ : ℕ) [NeZero ℓ] :
    (fourierMat ℓ)ᴴ * fourierMat ℓ = (ℓ : ℂ) • (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) := by
  have hsq : star (Real.sqrt ℓ : ℂ) * (Real.sqrt ℓ : ℂ) = (ℓ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg ℓ), Complex.ofReal_natCast]
  rw [fourierMat_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.dftMatrix_conjTranspose_mul_self, smul_smul, hsq]

/-- Invertibility of `fourierMat ℓ` for `ℓ ≥ 1`. -/
theorem isUnit_fourierMat (ℓ : ℕ) [NeZero ℓ] : IsUnit (fourierMat ℓ) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  refine ⟨⟨fourierMat ℓ, (ℓ : ℂ)⁻¹ • (fourierMat ℓ)ᴴ, ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, fourierMat_mul_conjTranspose_self, smul_smul, inv_mul_cancel₀ hℓ, one_smul]
  · rw [Matrix.smul_mul, fourierMat_conjTranspose_mul_self, smul_smul, inv_mul_cancel₀ hℓ, one_smul]

/-- Explicit inverse formula `F⁻¹ = ℓ⁻¹ • Fᴴ`. -/
@[simp]
theorem inv_fourierMat (ℓ : ℕ) [NeZero ℓ] : (fourierMat ℓ)⁻¹ = (ℓ : ℂ)⁻¹ • (fourierMat ℓ)ᴴ := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  exact Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_smul, fourierMat_mul_conjTranspose_self, smul_smul, inv_mul_cancel₀ hℓ, one_smul]

/-- Explicit transpose-inverse formula `F⁻¹ᵀ = ℓ⁻¹ • F̄` (Appendix eq. for `F⁻ᵀ`). -/
theorem inv_transpose_fourierMat (ℓ : ℕ) [NeZero ℓ] :
    (fourierMat ℓ)⁻¹ᵀ = (ℓ : ℂ)⁻¹ • (fourierMat ℓ).map star := by
  rw [inv_fourierMat, Matrix.transpose_smul]
  congr 1

/-- First column of `F` is the all-ones vector: `F *ᵥ e₀ = 1` (Section 2). -/
theorem fourierMat_mulVec_single_zero (ℓ : ℕ) [NeZero ℓ] :
    fourierMat ℓ *ᵥ Pi.single 0 (1 : ℂ) = fun _ ↦ 1 := by
  ext i
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, fourierMat_apply]
  simp

/-- `e₀ᵀ * Fᵀ = 1ᵀ` in row-vector form: `(fourierMat ℓ)ᵀ ᵥ*` / `vecMul` action. -/
theorem vecMul_single_zero_fourierMat_transpose (ℓ : ℕ) [NeZero ℓ] :
    Pi.single (0 : Fin ℓ) (1 : ℂ) ᵥ* (fourierMat ℓ)ᵀ = fun _ ↦ 1 := by
  rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose, fourierMat_mulVec_single_zero]

/-- `F⁻ᵀ *ᵥ e_{ℓ-1} = γ` where `γ_i = π_i / ℓ` (Section 2 & Appendix). -/
theorem inv_transpose_fourierMat_mulVec_single_last (ℓ : ℕ) [NeZero ℓ] :
    (fourierMat ℓ)⁻¹ᵀ *ᵥ Pi.single ⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ (1 : ℂ) =
      paradiagGamma ℓ := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  ext i
  rw [inv_transpose_fourierMat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.map_apply,
    fourierMat_apply, Complex.star_def, ← Complex.exp_conj, paradiagGamma_def, paradiagEig_def]
  congr 1
  rw [Fin.val_mk, show starRingEnd ℂ (-2 * Real.pi * Complex.I * (i : ℂ) *
      ((ℓ - 1 : ℕ) : ℂ) / (ℓ : ℂ)) =
      2 * Real.pi * Complex.I * (i : ℂ) * ((ℓ - 1 : ℕ) : ℂ) / (ℓ : ℂ) by
    simp [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]]
  have hexp : 2 * Real.pi * Complex.I * (i : ℂ) * ((ℓ - 1 : ℕ) : ℂ) / (ℓ : ℂ) =
      -2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ) +
        (((i : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [Nat.cast_sub (NeZero.pos ℓ), Nat.cast_one]; push_cast; field_simp [hℓ]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Left multiplication relation `F * C_1 = Π_1 * F` for the cyclic shift `C_1 = twistedShift ℓ 1`.
-/
theorem fourierMat_mul_twistedShift_one (ℓ : ℕ) [NeZero ℓ] :
    fourierMat ℓ * (Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal =
      Matrix.diagonal (paradiagEig ℓ) * fourierMat ℓ := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, paradiagEig_def, fourierMat_apply]
  by_cases hj : (j : ℕ) + 1 < ℓ
  · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
    · simp only [Matrix.map_apply, Matrix.twistedShift_apply, ↓reduceIte, Complex.ofReal_one,
        mul_one, fourierMat_apply, Nat.cast_add, Nat.cast_one]
      rw [← Complex.exp_add]; congr 1; ring
    · intro k _ hk
      simp only [Matrix.map_apply, Matrix.twistedShift_apply]
      have hk1 : (k : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hk (Fin.ext h)
      have hjN : (j : ℕ) + 1 ≠ ℓ := by omega
      simp [hk1, hjN]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hjN : (j : ℕ) + 1 = ℓ := by have := j.isLt; omega
    rw [Finset.sum_eq_single ⟨0, NeZero.pos ℓ⟩]
    · simp only [Matrix.map_apply, Matrix.twistedShift_apply, hjN, (NeZero.ne ℓ).symm,
        ↓reduceIte, true_and, Complex.ofReal_one, mul_one, fourierMat_apply, Nat.cast_zero,
        mul_zero, zero_div, Complex.exp_zero]
      rw [← Complex.exp_add]
      have hjC : (j : ℂ) + 1 = (ℓ : ℂ) := by exact_mod_cast hjN
      have hjSub : (j : ℂ) = (ℓ : ℂ) - 1 := eq_sub_of_add_eq hjC
      have hneg : ((-((i : ℕ) : ℤ) : ℤ) : ℂ) = -(i : ℂ) := by push_cast; rfl
      have hexp : -2 * Real.pi * Complex.I * (i : ℂ) / (ℓ : ℂ) +
          -2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (ℓ : ℂ) =
          ((-((i : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hjSub, hneg]; field_simp [hℓ]; ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    · intro k _ hk
      simp only [Matrix.map_apply, Matrix.twistedShift_apply]
      have hk1 : (k : ℕ) ≠ (j : ℕ) + 1 := by have := k.isLt; omega
      have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hk1, hk0]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Spectral diagonalization `F * C_1 * F⁻¹ = Π_1` of the cyclic shift `C_1`. -/
theorem fourierMat_mul_twistedShift_one_mul_inv (ℓ : ℕ) [NeZero ℓ] :
    fourierMat ℓ * (Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal * (fourierMat ℓ)⁻¹ =
      Matrix.diagonal (paradiagEig ℓ) := by
  have hdet := (fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)
  rw [fourierMat_mul_twistedShift_one, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
    Matrix.mul_one]

/-- Transpose diagonalization `F⁻¹ᵀ * C_1ᵀ * Fᵀ = Π_1` used in matrix-equation postmultiplication.
-/
theorem inv_transpose_fourierMat_mul_twistedShift_one_transpose_mul_transpose
    (ℓ : ℕ) [NeZero ℓ] :
    (fourierMat ℓ)⁻¹ᵀ * ((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal)ᵀ * (fourierMat ℓ)ᵀ =
      Matrix.diagonal (paradiagEig ℓ) := by
  have hT := congrArg Matrix.transpose (fourierMat_mul_twistedShift_one_mul_inv ℓ)
  simpa only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc] using hT

/-- `F * (C_1 *ᵥ e₀) = π` (Algorithm 1 line 1, Section 2). -/
theorem fourierMat_mulVec_twistedShift_one_single_zero (ℓ : ℕ) [NeZero ℓ] :
    fourierMat ℓ *ᵥ ((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal *ᵥ Pi.single 0 (1 : ℂ)) =
      paradiagEig ℓ := by
  ext i
  rw [Matrix.mulVec_mulVec, fourierMat_mul_twistedShift_one, ← Matrix.mulVec_mulVec,
    fourierMat_mulVec_single_zero, Matrix.mulVec_diagonal, mul_one]

/-- Spectral diagonalization `F * C_s * F⁻¹ = diag(∑_{m=0}^s r_m π_i^m)` for arbitrary
circulant polynomial `C_s = twistedCirculantPoly ℓ s r 1`. -/
theorem fourierMat_mul_twistedCirculantPoly_mul_inv (ℓ s : ℕ) [NeZero ℓ] (r : ℕ → ℝ) :
    fourierMat ℓ * (Matrix.twistedCirculantPoly ℓ s r (1 : ℝ)).map Complex.ofReal *
        (fourierMat ℓ)⁻¹ =
      Matrix.diagonal (fun i : Fin ℓ ↦
        ∑ m ∈ Finset.range (s + 1), (r m : ℂ) * (paradiagEig ℓ i) ^ m) := by
  have hdet := (fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)
  have hC1pow (m : ℕ) :
      fourierMat ℓ * ((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal) ^ m * (fourierMat ℓ)⁻¹ =
        Matrix.diagonal (fun i : Fin ℓ ↦ (paradiagEig ℓ i) ^ m) := by
    induction m with
    | zero =>
      rw [pow_zero, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    | succ m ih =>
      calc fourierMat ℓ * ((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal) ^ (m + 1) *
            (fourierMat ℓ)⁻¹
          = (fourierMat ℓ * (Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal) *
              ((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal) ^ m * (fourierMat ℓ)⁻¹ := by
            rw [pow_succ', ← Matrix.mul_assoc]
        _ = Matrix.diagonal (paradiagEig ℓ) *
              (fourierMat ℓ * ((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal) ^ m *
                (fourierMat ℓ)⁻¹) := by
            rw [fourierMat_mul_twistedShift_one]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i : Fin ℓ ↦ (paradiagEig ℓ i) ^ (m + 1)) := by
            rw [ih, Matrix.diagonal_mul_diagonal]
            congr 1; ext i; rw [pow_succ']
  have hshift : (Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal =
      Matrix.twistedShift ℓ (1 : ℂ) := by
    ext i j; simp only [Matrix.map_apply, Matrix.twistedShift_apply]; split_ifs <;> simp
  have hmap : (Matrix.twistedCirculantPoly ℓ s r (1 : ℝ)).map Complex.ofReal =
      ∑ m ∈ Finset.range (s + 1),
        (r m : ℂ) • ((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal) ^ m := by
    have hcomp := Matrix.map_twistedCirculantPoly Complex.ofRealHom ℓ s r 1
    change (Matrix.twistedCirculantPoly ℓ s r (1 : ℝ)).map Complex.ofReal = _ at hcomp
    rw [hcomp, Matrix.twistedCirculantPoly_def, hshift]
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_one]
  rw [hmap, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, hC1pow]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij; rfl
  · simp

/-- Eigenvalues of `C_s = twistedCirculantPoly ℓ s r 1` equal `F *ᵥ (C_s *ᵥ e₀)` when `s < ℓ`. -/
theorem fourierMat_mulVec_twistedCirculantPoly_single_zero {ℓ s : ℕ} [NeZero ℓ] (r : ℕ → ℝ) :
    fourierMat ℓ *ᵥ
        ((Matrix.twistedCirculantPoly ℓ s r (1 : ℝ)).map Complex.ofReal *ᵥ Pi.single 0 (1 : ℂ)) =
      fun i : Fin ℓ ↦ ∑ m ∈ Finset.range (s + 1), (r m : ℂ) * (paradiagEig ℓ i) ^ m := by
  have hdet := (fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)
  have hconj := fourierMat_mul_twistedCirculantPoly_mul_inv ℓ s r
  have hleft : fourierMat ℓ * (Matrix.twistedCirculantPoly ℓ s r (1 : ℝ)).map Complex.ofReal =
      Matrix.diagonal (fun i : Fin ℓ ↦
        ∑ m ∈ Finset.range (s + 1), (r m : ℂ) * (paradiagEig ℓ i) ^ m) * fourierMat ℓ := by
    calc fourierMat ℓ * (Matrix.twistedCirculantPoly ℓ s r (1 : ℝ)).map Complex.ofReal
        = (fourierMat ℓ * (Matrix.twistedCirculantPoly ℓ s r (1 : ℝ)).map Complex.ofReal *
            (fourierMat ℓ)⁻¹) * fourierMat ℓ := by
          simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
      _ = _ := by rw [hconj]
  ext i
  rw [Matrix.mulVec_mulVec, hleft, ← Matrix.mulVec_mulVec, fourierMat_mulVec_single_zero,
    Matrix.mulVec_diagonal, mul_one]

/-! ### 3. Roots-of-unity resolvent partial fraction identity -/

/-- Exact roots-of-unity partial fraction identity: for any `a : ℂ` with `a ^ ℓ ≠ 1` (`ℓ ≥ 1`),
`∑ i : Fin ℓ, π_i / (a - π_i) = ℓ / (a ^ ℓ - 1)`. -/
theorem sum_paradiagEig_div {ℓ : ℕ} [NeZero ℓ] {a : ℂ} (ha : a ^ ℓ ≠ 1) :
    ∑ i : Fin ℓ, paradiagEig ℓ i / (a - paradiagEig ℓ i) = (ℓ : ℂ) / (a ^ ℓ - 1) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have haℓ_ne : a ^ ℓ - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hne (i : Fin ℓ) : a - paradiagEig ℓ i ≠ 0 := fun h ↦ by
    have hai : a = paradiagEig ℓ i := sub_eq_zero.mp h
    exact ha (by rw [hai, paradiagEig_pow_eq_one])
  have hinv (i : Fin ℓ) : (a - paradiagEig ℓ i)⁻¹ =
      (a ^ ℓ - 1)⁻¹ * ∑ m ∈ Finset.range ℓ, a ^ m * (paradiagEig ℓ i) ^ (ℓ - 1 - m) := by
    have hgeom : (a - paradiagEig ℓ i) *
        ∑ m ∈ Finset.range ℓ, a ^ m * (paradiagEig ℓ i) ^ (ℓ - 1 - m) = a ^ ℓ - 1 := by
      have hsub := (Commute.all a (paradiagEig ℓ i)).mul_geom_sum₂ ℓ
      rw [paradiagEig_pow_eq_one] at hsub
      exact hsub
    have h1 := congrArg ((a - paradiagEig ℓ i)⁻¹ * ·) hgeom
    rw [← mul_assoc, inv_mul_cancel₀ (hne i), one_mul] at h1
    rw [h1, mul_left_comm, inv_mul_cancel₀ haℓ_ne, mul_one]
  have hsum_inv : ∑ i : Fin ℓ, (a - paradiagEig ℓ i)⁻¹ =
      (ℓ : ℂ) * a ^ (ℓ - 1) / (a ^ ℓ - 1) := by
    simp_rw [hinv, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (m : ℕ) (hm : m ∈ Finset.range ℓ) :
        (∑ i : Fin ℓ, a ^ m * (paradiagEig ℓ i) ^ (ℓ - 1 - m)) =
          if m = ℓ - 1 then (ℓ : ℂ) * a ^ (ℓ - 1) else 0 := by
      rw [← Finset.mul_sum, sum_paradiagEig_pow (ℓ - 1 - m)]
      have hm_lt : m < ℓ := Finset.mem_range.mp hm
      by_cases hm_eq : m = ℓ - 1
      · subst hm_eq; simp [mul_comm]
      · have hndvd : ¬ ℓ ∣ (ℓ - 1 - m) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        simp [hm_eq, hndvd]
    have hmem : ℓ - 1 ∈ Finset.range ℓ :=
      Finset.mem_range.mpr (Nat.sub_lt (NeZero.pos ℓ) one_pos)
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd hmem h, div_eq_inv_mul]
  have hsplit (i : Fin ℓ) :
      paradiagEig ℓ i / (a - paradiagEig ℓ i) = a * (a - paradiagEig ℓ i)⁻¹ - 1 := by
    field_simp [hne i]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_inv, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, mul_one]
  have ha_pow : a * a ^ (ℓ - 1) = a ^ ℓ := by
    conv_rhs => rw [← Nat.sub_add_cancel (NeZero.pos ℓ), pow_succ']
  field_simp [haℓ_ne]
  rw [ha_pow]
  ring

/-- Closed form on the positive real axis: for `x > 0`,
`1 + ∑ i : Fin ℓ, γ_i / (1 - π_i + x) = 1 + 1 / ((1 + x) ^ ℓ - 1)`. -/
theorem one_add_sum_paradiagGamma_div {ℓ : ℕ} [NeZero ℓ] {x : ℝ} (hx : 0 < x) :
    (1 : ℂ) + ∑ i : Fin ℓ, paradiagGamma ℓ i / ((1 : ℂ) - paradiagEig ℓ i + (x : ℂ)) =
      (((1 : ℝ) + 1 / ((1 + x) ^ ℓ - 1) : ℝ) : ℂ) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hgt1 : 1 < (1 + x) ^ ℓ := one_lt_pow₀ (by linarith) (NeZero.ne ℓ)
  have hpow_ne : (((1 + x : ℝ) : ℂ)) ^ ℓ ≠ 1 := by
    rw [← Complex.ofReal_pow, ne_eq, ← Complex.ofReal_one, Complex.ofReal_inj]
    linarith
  have hterm (i : Fin ℓ) :
      paradiagGamma ℓ i / ((1 : ℂ) - paradiagEig ℓ i + (x : ℂ)) =
        (ℓ : ℂ)⁻¹ * (paradiagEig ℓ i / (((1 + x : ℝ) : ℂ) - paradiagEig ℓ i)) := by
    rw [paradiagGamma_def, Complex.ofReal_add, Complex.ofReal_one]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_paradiagEig_div hpow_ne]
  push_cast
  have hneR : (1 + x) ^ ℓ - 1 ≠ 0 := sub_ne_zero.mpr hgt1.ne'
  rw [show (ℓ : ℂ)⁻¹ * ((ℓ : ℂ) / (((1 + (x : ℂ)) ^ ℓ) - 1)) =
      1 / (((1 + (x : ℂ)) ^ ℓ) - 1) by field_simp [hℓ]]

/-- Positivity of `1 / ((1 + x) ^ ℓ - 1)` for `x > 0` and `ℓ ≥ 1`. -/
theorem one_div_pow_succ_sub_one_pos {ℓ : ℕ} [NeZero ℓ] {x : ℝ} (hx : 0 < x) :
    0 < 1 / ((1 + x) ^ ℓ - 1) := by
  have hgt1 : 1 < (1 + x) ^ ℓ := one_lt_pow₀ (by linarith) (NeZero.ne ℓ)
  exact one_div_pos.mpr (sub_pos.mpr hgt1)

/-- Elementary Bernoulli bound `1 / ((1 + x) ^ ℓ - 1) ≤ 1 / x` for `x > 0` and `ℓ ≥ 1`. -/
theorem one_div_pow_succ_sub_one_le {ℓ : ℕ} [NeZero ℓ] {x : ℝ} (hx : 0 < x) :
    1 / ((1 + x) ^ ℓ - 1) ≤ 1 / x := by
  have hbern : 1 + (ℓ : ℝ) * x ≤ (1 + x) ^ ℓ := one_add_mul_le_pow (by linarith) ℓ
  have hxℓ : x ≤ (ℓ : ℝ) * x :=
    le_mul_of_one_le_left hx.le (by exact_mod_cast NeZero.pos ℓ)
  exact one_div_le_one_div_of_le hx (by linarith)

/-- Monotonicity: for `0 < a ≤ b`, `1 / ((1 + b) ^ ℓ - 1) ≤ 1 / ((1 + a) ^ ℓ - 1)`. -/
theorem one_div_pow_succ_sub_one_anti {ℓ : ℕ} [NeZero ℓ] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 / ((1 + b) ^ ℓ - 1) ≤ 1 / ((1 + a) ^ ℓ - 1) := by
  have hgt1 : 1 < (1 + a) ^ ℓ := one_lt_pow₀ (by linarith) (NeZero.ne ℓ)
  have hle : (1 + a) ^ ℓ ≤ (1 + b) ^ ℓ :=
    pow_le_pow_left₀ (by linarith) (by linarith) ℓ
  exact one_div_le_one_div_of_le (sub_pos.mpr hgt1) (by linarith)

end Papers.arxiv_2304_12597
