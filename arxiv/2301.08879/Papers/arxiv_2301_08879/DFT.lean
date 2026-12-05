module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemant Masal, Hemant Bhate, Subhash Kendre,
   "Ramanujan Theta Function Identities and Quadratic Numbers", arXiv:2301.08879,
   https://arxiv.org/abs/2301.08879v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Discrete Fourier Transform and Matveev Eigenvectors

This module formalizes Section 1 of Masal, Bhate, and Kendre (`arXiv:2301.08879`), introducing the
unitary discrete Fourier transform (DFT) matrix `dftMatrix` with positive exponent convention, its
unitarity and fourth-power periodicity, and Matveev's explicit eigenvector family `matveevVec`
associated to any absolutely convergent bilateral complex sequence.

## Main declarations

* `Papers.arxiv_2301_08879.dftMatrix`: the `n × n` DFT matrix with `(j, k)` entry
  `(1 / √n) * exp (2πi j k / n)`.
* `Papers.arxiv_2301_08879.dftMatrix_mul_conjTranspose`: unitarity
  `dftMatrix n * (dftMatrix n)ᴴ = 1` for `0 < n`.
* `Papers.arxiv_2301_08879.dftMatrix_sq_apply`: explicit entries of `(dftMatrix n) ^ 2`.
* `Papers.arxiv_2301_08879.dftMatrix_pow_four`: fourth-power periodicity `(dftMatrix n) ^ 4 = 1`.
* `Papers.arxiv_2301_08879.matveevVec`: Matveev's eigenvector family `v(k)` constructed from an
  absolutely summable bilateral sequence `g : ℤ → ℂ`.
* `Papers.arxiv_2301_08879.summable_norm_comp_affine_int`,
  `Papers.arxiv_2301_08879.summable_comp_affine_int`: summability along arithmetic progressions
  `m ↦ m * n + a`.
* `Papers.arxiv_2301_08879.matveev_dft_eigenvector`:
  `dftMatrix n *ᵥ matveevVec n g k = i ^ k • matveevVec n g k`.
* `Papers.arxiv_2301_08879.matveevVec_three_ne_zero`: nontrivial eigenvector witness at `n = 3`.

## Source correspondence

* Section 1 (`Ramanujan_Theta.tex`): `dftMatrix`, `dftMatrix_pow_four`, and Theorem `M1`
  (`matveev_dft_eigenvector`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2301_08879

/-- The `n × n` discrete Fourier transform matrix with `(j, k)` entry
`n ^ (-1/2) * exp (2π i j k / n)`. -/
noncomputable def dftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦
    (1 / (Real.sqrt n : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n)

theorem dftMatrix_def (n : ℕ) :
    dftMatrix n =
      Matrix.of fun (j k : Fin n) ↦
        (1 / (Real.sqrt n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n) :=
  rfl

@[simp, grind =]
theorem dftMatrix_apply (n : ℕ) (j k : Fin n) :
    dftMatrix n j k =
      (1 / (Real.sqrt n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n) :=
  rfl

private lemma exp_two_pi_I_mul_int (a : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * a) = 1 := by
  rw [mul_comm, Complex.exp_eq_one_iff]
  exact ⟨a, rfl⟩

private lemma exp_two_pi_I_mul_add_int_mul {n : ℕ} (hn : 0 < n) (m a b : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * n + a) * b / n) =
      Complex.exp (2 * Real.pi * Complex.I * a * b / n) := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg :
      2 * Real.pi * Complex.I * ((m : ℂ) * n + a) * b / n =
        2 * Real.pi * Complex.I * a * b / n + 2 * Real.pi * Complex.I * ((m * b : ℤ) : ℂ) := by
    push_cast
    field_simp [hn_c]
    ring
  rw [harg, Complex.exp_add, exp_two_pi_I_mul_int, mul_one]

private lemma sum_fin_exp_two_pi_I_mul_div {n : ℕ} (hn : 0 < n) (a : ℤ) :
    (∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * a * (j : ℕ) / n)) =
      if (n : ℤ) ∣ a then (n : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * a / n)
  have hterm (j : Fin n) :
      Complex.exp (2 * Real.pi * Complex.I * a * (j : ℕ) / n) = ζ ^ (j : ℕ) := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j)]
  have hζ_pow : ζ ^ n = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : (n : ℂ) * (2 * Real.pi * Complex.I * a / n) = 2 * Real.pi * Complex.I * a := by
      field_simp [hn_c]
    rw [harg, exp_two_pi_I_mul_int]
  have hζ_one : ζ = 1 ↔ (n : ℤ) ∣ a := by
    dsimp [ζ]
    rw [Complex.exp_eq_one_iff]
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    constructor
    · rintro ⟨m, hm⟩
      have h1 : 2 * Real.pi * Complex.I * a =
          (2 * Real.pi * Complex.I) * ((m : ℂ) * (n : ℂ)) := by
        calc
          2 * Real.pi * Complex.I * a = (2 * Real.pi * Complex.I * a / n) * n := by
            field_simp [hn_c]
          _ = (m * (2 * Real.pi * Complex.I)) * n := by rw [hm]
          _ = (2 * Real.pi * Complex.I) * ((m : ℂ) * (n : ℂ)) := by ring
      have h2 := mul_left_cancel₀ h2piI h1
      have h3 : (a : ℂ) = ((m * (n : ℤ) : ℤ) : ℂ) := by
        push_cast
        exact h2
      exact ⟨m, by rw [mul_comm]; exact Int.cast_injective h3⟩
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      push_cast
      field_simp [hn_c]
  split_ifs with hdvd
  · have hζ1 : ζ = 1 := hζ_one.mpr hdvd
    simp [hζ1]
  · have hζne : ζ ≠ 1 := fun h ↦ hdvd (hζ_one.mp h)
    rw [geom_sum_eq hζne, hζ_pow, sub_self, zero_div]

private lemma inv_sqrt_mul_inv_sqrt {n : ℕ} :
    (1 / (Real.sqrt n : ℂ)) * (1 / (Real.sqrt n : ℂ)) = 1 / (n : ℂ) := by
  rw [one_div_mul_one_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
    Complex.ofReal_natCast]

/-- The DFT matrix of positive order is unitary: `A * Aᴴ = 1`. -/
theorem dftMatrix_mul_conjTranspose {n : ℕ} (hn : 0 < n) :
    dftMatrix n * (dftMatrix n)ᴴ = 1 := by
  ext j l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (k : Fin n) :
      dftMatrix n j k * (dftMatrix n)ᴴ k l =
        (1 / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ)) * (k : ℕ) / n) := by
    rw [Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, star_mul',
      Complex.star_def, ← Complex.exp_conj]
    have hsqrt_star :
        (starRingEnd ℂ) (1 / (Real.sqrt n : ℂ)) = 1 / (Real.sqrt n : ℂ) := by
      rw [map_div₀, map_one, Complex.conj_ofReal]
    have hexp_star :
        (starRingEnd ℂ) (2 * Real.pi * Complex.I * (l : ℕ) * (k : ℕ) / n) =
          -(2 * Real.pi * Complex.I * (l : ℕ) * (k : ℕ) / n) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [hsqrt_star, hexp_star]
    calc
      (1 / (Real.sqrt n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n) *
          ((1 / (Real.sqrt n : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (l : ℕ) * (k : ℕ) / n)))
        = ((1 / (Real.sqrt n : ℂ)) * (1 / (Real.sqrt n : ℂ))) *
            (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n) *
              Complex.exp (-(2 * Real.pi * Complex.I * (l : ℕ) * (k : ℕ) / n))) := by ring
      _ = (1 / (n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (l : ℤ) : ℤ)) * (k : ℕ) / n) := by
          rw [inv_sqrt_mul_inv_sqrt, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_fin_exp_two_pi_I_mul_div hn ((j : ℤ) - (l : ℤ))]
  have hdvd_iff : (n : ℤ) ∣ ((j : ℤ) - (l : ℤ)) ↔ j = l := by
    constructor
    · rintro ⟨m, hm⟩
      have hj : (j : ℤ) < n := Int.ofNat_lt.mpr j.isLt
      have hl : (l : ℤ) < n := Int.ofNat_lt.mpr l.isLt
      have hm0 : m = 0 := by nlinarith
      subst hm0
      exact Fin.ext (by omega)
    · rintro rfl
      simp
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [if_congr hdvd_iff rfl rfl]
  split_ifs with hjl
  · simp [hn_c]
  · simp

/-- Explicit entries of the square `(dftMatrix n) ^ 2` for `0 < n`. -/
theorem dftMatrix_sq_apply {n : ℕ} (hn : 0 < n) (j l : Fin n) :
    (dftMatrix n ^ 2) j l = if ((j : ℕ) + (l : ℕ)) % n = 0 then 1 else 0 := by
  rw [sq, Matrix.mul_apply]
  have hterm (k : Fin n) :
      dftMatrix n j k * dftMatrix n k l =
        (1 / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) + (l : ℤ) : ℤ)) * (k : ℕ) / n) := by
    rw [dftMatrix_apply, dftMatrix_apply]
    calc
      (1 / (Real.sqrt n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n) *
          ((1 / (Real.sqrt n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (l : ℕ) / n))
        = ((1 / (Real.sqrt n : ℂ)) * (1 / (Real.sqrt n : ℂ))) *
            (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (l : ℕ) / n)) := by ring
      _ = (1 / (n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) + (l : ℤ) : ℤ)) * (k : ℕ) / n) := by
          rw [inv_sqrt_mul_inv_sqrt, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_fin_exp_two_pi_I_mul_div hn ((j : ℤ) + (l : ℤ))]
  have hdvd_iff : (n : ℤ) ∣ ((j : ℤ) + (l : ℤ)) ↔ ((j : ℕ) + (l : ℕ)) % n = 0 := by
    rw [← Int.natCast_add, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [if_congr hdvd_iff rfl rfl]
  split_ifs with hmod
  · simp [hn_c]
  · simp

/-- Fourth-power periodicity of the DFT matrix: `(dftMatrix n) ^ 4 = 1` for `0 < n`. -/
theorem dftMatrix_pow_four {n : ℕ} (hn : 0 < n) : dftMatrix n ^ 4 = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  ext j m
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [dftMatrix_sq_apply hn]
  have hmod_iff (a b : Fin n) : ((a : ℕ) + (b : ℕ)) % n = 0 ↔ b = -a := by
    rw [← Fin.val_add, ← Fin.val_zero (n := n), ← Fin.ext_iff, add_eq_zero_iff_eq_neg, eq_comm,
      neg_eq_iff_eq_neg]
  simp_rw [hmod_iff]
  rw [Finset.sum_eq_single (-j)]
  · simp [eq_comm]
  · intro l _ hl
    simp [hl]
  · intro h
    exact absurd (Finset.mem_univ (-j)) h

/-- Matveev's eigenvector family `v(k)` of the DFT of order `n` associated with a bilateral
sequence `g : ℤ → ℂ` and integer parameter `k`. -/
noncomputable def matveevVec (n : ℕ) (g : ℤ → ℂ) (k : ℤ) : Fin n → ℂ :=
  fun j ↦
    (∑' m : ℤ, (g (m * n + (j : ℕ)) + (-1 : ℂ) ^ k * g (m * n - (j : ℕ)))) +
      (1 / (Real.sqrt n : ℂ)) *
        ∑' m : ℤ,
          ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
            Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n)

theorem matveevVec_def (n : ℕ) (g : ℤ → ℂ) (k : ℤ) :
    matveevVec n g k =
      fun (j : Fin n) ↦
        (∑' m : ℤ, (g (m * n + (j : ℕ)) + (-1 : ℂ) ^ k * g (m * n - (j : ℕ)))) +
          (1 / (Real.sqrt n : ℂ)) *
            ∑' m : ℤ,
              ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
                Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n) :=
  rfl

@[simp, grind =]
theorem matveevVec_apply (n : ℕ) (g : ℤ → ℂ) (k : ℤ) (j : Fin n) :
    matveevVec n g k j =
      (∑' m : ℤ, (g (m * n + (j : ℕ)) + (-1 : ℂ) ^ k * g (m * n - (j : ℕ)))) +
        (1 / (Real.sqrt n : ℂ)) *
          ∑' m : ℤ,
            ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
              Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n) :=
  rfl

/-- Absolute summability of `g : ℤ → ℂ` is preserved under affine reindexing `m ↦ m * n + a`
whenever `0 < n`. -/
theorem summable_norm_comp_affine_int {g : ℤ → ℂ} (hg : Summable fun m : ℤ ↦ ‖g m‖)
    {n : ℕ} (hn : 0 < n) (a : ℤ) :
    Summable fun m : ℤ ↦ ‖g (m * n + a)‖ := by
  refine hg.comp_injective fun m₁ m₂ hm ↦ ?_
  have hn0 : (n : ℤ) ≠ 0 := by positivity
  exact mul_right_cancel₀ hn0 (add_right_cancel hm)

/-- Summability of `g : ℤ → ℂ` along any arithmetic progression `m ↦ m * n + a` (`0 < n`)
when `∑' m, ‖g m‖` converges. -/
theorem summable_comp_affine_int {g : ℤ → ℂ} (hg : Summable fun m : ℤ ↦ ‖g m‖)
    {n : ℕ} (hn : 0 < n) (a : ℤ) :
    Summable fun m : ℤ ↦ g (m * n + a) :=
  (summable_norm_comp_affine_int hg hn a).of_norm

private lemma norm_exp_two_pi_I_mul_div_int (a b : ℤ) (n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * a * b / n)‖ = 1 := by
  have hexp :
      2 * Real.pi * Complex.I * a * b / n =
        (((2 * Real.pi * a * b / n : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private lemma neg_I_zpow_mul_I_zpow (k : ℤ) :
    (-Complex.I) ^ k * Complex.I ^ k = (1 : ℂ) := by
  rw [← mul_zpow]
  have h : -Complex.I * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [h, one_zpow]

private lemma I_zpow_mul_I_zpow (k : ℤ) :
    Complex.I ^ k * Complex.I ^ k = (-1 : ℂ) ^ k := by
  rw [← mul_zpow, Complex.I_mul_I]

private lemma I_zpow_mul_neg_I_zpow (k : ℤ) :
    Complex.I ^ k * (-Complex.I) ^ k = (1 : ℂ) := by
  rw [mul_comm, neg_I_zpow_mul_I_zpow]

private lemma summable_exp_mul_g {g : ℤ → ℂ} (hg : Summable fun m : ℤ ↦ ‖g m‖)
    (n : ℕ) (p : ℤ) :
    Summable fun r : ℤ ↦
      g r * Complex.exp (2 * Real.pi * Complex.I * p * r / n) := by
  refine .of_norm_bounded hg fun r ↦ ?_
  rw [norm_mul, norm_exp_two_pi_I_mul_div_int, mul_one]

private lemma summable_exp_mul_g_neg {g : ℤ → ℂ} (hg : Summable fun m : ℤ ↦ ‖g m‖)
    (n : ℕ) (p : ℤ) :
    Summable fun r : ℤ ↦
      g (-r) * Complex.exp (2 * Real.pi * Complex.I * p * r / n) := by
  have hg_neg : Summable fun r : ℤ ↦ ‖g (-r)‖ := hg.comp_injective neg_injective
  refine .of_norm_bounded hg_neg fun r ↦ ?_
  rw [norm_mul, norm_exp_two_pi_I_mul_div_int, mul_one]

private lemma matveev_dft_part_one {n : ℕ} (hn : 0 < n) {g : ℤ → ℂ}
    (hg : Summable fun m : ℤ ↦ ‖g m‖) (k : ℤ) (p : Fin n) :
    (∑ j : Fin n,
        (1 / (Real.sqrt n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) *
          ∑' m : ℤ, (g (m * n + (j : ℕ)) + (-1 : ℂ) ^ k * g (m * n - (j : ℕ)))) =
      (1 / (Real.sqrt n : ℂ)) *
        ((∑' r : ℤ, g r * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * r / n)) +
          (-1 : ℂ) ^ k *
            ∑' r : ℤ, g (-r) * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * r / n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hsplit_j (j : Fin n) :
      (1 / (Real.sqrt n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) *
          ∑' m : ℤ, (g (m * n + (j : ℕ)) + (-1 : ℂ) ^ k * g (m * n - (j : ℕ))) =
        (1 / (Real.sqrt n : ℂ)) *
          ((∑' m : ℤ,
              g (m * n + (j : ℕ)) *
                Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (m * n + (j : ℕ)) / n)) +
            (-1 : ℂ) ^ k *
              ∑' m : ℤ,
                g (-(m * n + (j : ℕ))) *
                  Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (m * n + (j : ℕ)) / n)) := by
    have h1 : Summable fun m : ℤ ↦ g (m * n + (j : ℕ)) := summable_comp_affine_int hg hn (j : ℕ)
    have h2 : Summable fun m : ℤ ↦ (-1 : ℂ) ^ k * g (m * n - (j : ℕ)) :=
      (summable_comp_affine_int hg hn (-(j : ℤ))).mul_left _
    rw [mul_assoc, h1.tsum_add h2, mul_add]
    congr 1
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1
    · refine tsum_congr fun m ↦ ?_
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * ((m : ℂ) * n + (j : ℕ)) / n) =
            Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) := by
        have := exp_two_pi_I_mul_add_int_mul hn m (j : ℕ) (p : ℕ)
        calc
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * ((m : ℂ) * n + (j : ℕ)) / n)
            = Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * n + (j : ℕ)) *
                (p : ℕ) / n) := by congr 1; ring
          _ = Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (p : ℕ) / n) := this
          _ = Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) := by
              congr 1; ring
      rw [hexp, mul_comm]
    · rw [← tsum_comp_neg (fun m : ℤ ↦
          g (-(m * n + (j : ℕ))) *
            Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (m * n + (j : ℕ)) / n))]
      rw [← tsum_mul_left (a := (-1 : ℂ) ^ k)]
      refine tsum_congr fun m ↦ ?_
      have hidx : -((-m) * (n : ℤ) + (j : ℕ)) = m * n - (j : ℕ) := by ring
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (((-m : ℤ) : ℂ) * n + (j : ℕ)) / n) =
            Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) := by
        have := exp_two_pi_I_mul_add_int_mul hn (-m) (j : ℕ) (p : ℕ)
        calc
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (((-m : ℤ) : ℂ) * n + (j : ℕ)) / n)
            = Complex.exp (2 * Real.pi * Complex.I * (((-m : ℤ) : ℂ) * n + (j : ℕ)) *
                (p : ℕ) / n) := by congr 1; ring
          _ = Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (p : ℕ) / n) := this
          _ = Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) := by
              congr 1; ring
      rw [hidx, hexp]
      ring
  simp_rw [hsplit_j, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 :=
    (TauCeti.tsum_int_eq_sum_fin_tsum (summable_exp_mul_g hg n (p : ℕ)) n).symm
  have hs2 :=
    (TauCeti.tsum_int_eq_sum_fin_tsum (summable_exp_mul_g_neg hg n (p : ℕ)) n).symm
  have hpi : (((p : ℕ) : ℤ) : ℂ) = ((p : ℕ) : ℂ) := Int.cast_natCast (p : ℕ)
  simp_rw [hpi] at hs1 hs2
  have hs1_eq :
      (∑ x : Fin n, ∑' m : ℤ,
          g (m * n + (x : ℕ)) *
            Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * ((m : ℂ) * n + (x : ℕ)) / n)) =
        ∑ r : Fin n, ∑' q : ℤ,
          g (q * n + (r : ℕ)) *
            Complex.exp
              (2 * Real.pi * Complex.I * (p : ℕ) * ((q * n + (r : ℕ) : ℤ) : ℂ) / n) := by
    refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun q ↦ ?_
    push_cast; ring
  have hs2_eq :
      (∑ x : Fin n, ∑' m : ℤ,
          g (-(m * n + (x : ℕ))) *
            Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * ((m : ℂ) * n + (x : ℕ)) / n)) =
        ∑ r : Fin n, ∑' q : ℤ,
          g (-(q * n + (r : ℕ))) *
            Complex.exp
              (2 * Real.pi * Complex.I * (p : ℕ) * ((q * n + (r : ℕ) : ℤ) : ℂ) / n) := by
    refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun q ↦ ?_
    push_cast; ring
  rw [hs1_eq, hs2_eq, hs1, hs2]

private lemma matveev_dft_part_two_sum {n : ℕ} (hn : 0 < n) {g : ℤ → ℂ}
    (hg : Summable fun m : ℤ ↦ ‖g m‖) (k : ℤ) (p : Fin n) :
    (∑ j : Fin n,
        ∑' m : ℤ,
          ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
            Complex.exp (2 * Real.pi * Complex.I * (m + (p : ℕ)) * (j : ℕ) / n)) =
      ∑' m : ℤ,
        ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
          (if (n : ℤ) ∣ (m + (p : ℕ)) then (n : ℂ) else 0) := by
  have hsumm (j : Fin n) (_ : j ∈ Finset.univ) :
      Summable fun m : ℤ ↦
        ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
          Complex.exp (2 * Real.pi * Complex.I * (m + (p : ℕ)) * (j : ℕ) / n) := by
    have hg_neg : Summable fun m : ℤ ↦ ‖g (-m)‖ := hg.comp_injective neg_injective
    refine .of_norm_bounded (hg.add hg_neg) fun m ↦ ?_
    have hexp_norm :
        ‖Complex.exp (2 * Real.pi * Complex.I * (m + (p : ℕ)) * (j : ℕ) / n)‖ = 1 := by
      have := norm_exp_two_pi_I_mul_div_int (m + (p : ℕ)) (j : ℕ) n
      simpa [Int.cast_add, Int.cast_natCast] using this
    rw [norm_mul, hexp_norm, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_neg, Complex.norm_I, one_zpow,
      one_mul, one_mul]
  rw [← Summable.tsum_finsetSum hsumm]
  refine tsum_congr fun m ↦ ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  have harg :
      (∑ j : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * (m + (p : ℕ)) * (j : ℕ) / n)) =
        ∑ j : Fin n,
          Complex.exp (2 * Real.pi * Complex.I * ((m + (p : ℕ) : ℤ)) * (j : ℕ) / n) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [harg, sum_fin_exp_two_pi_I_mul_div hn (m + (p : ℕ))]

private lemma matveev_dft_part_two {n : ℕ} (hn : 0 < n) {g : ℤ → ℂ}
    (hg : Summable fun m : ℤ ↦ ‖g m‖) (k : ℤ) (p : Fin n) :
    (∑ j : Fin n,
        (1 / (Real.sqrt n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) *
          ((1 / (Real.sqrt n : ℂ)) *
            ∑' m : ℤ,
              ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
                Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n))) =
      Complex.I ^ k *
        ∑' m : ℤ, (g (m * n + (p : ℕ)) + (-1 : ℂ) ^ k * g (m * n - (p : ℕ))) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hstep (j : Fin n) :
      (1 / (Real.sqrt n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) *
          ((1 / (Real.sqrt n : ℂ)) *
            ∑' m : ℤ,
              ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
                Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n)) =
        (1 / (n : ℂ)) *
          ∑' m : ℤ,
            ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
              Complex.exp (2 * Real.pi * Complex.I * (m + (p : ℕ)) * (j : ℕ) / n) := by
    calc
      (1 / (Real.sqrt n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) *
          ((1 / (Real.sqrt n : ℂ)) *
            ∑' m : ℤ,
              ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
                Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n))
        = ((1 / (Real.sqrt n : ℂ)) * (1 / (Real.sqrt n : ℂ))) *
            (Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) *
              ∑' m : ℤ,
                ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
                  Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n)) := by ring
      _ = (1 / (n : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) *
              ∑' m : ℤ,
                ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
                  Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n)) := by
            rw [inv_sqrt_mul_inv_sqrt]
      _ = (1 / (n : ℂ)) *
            ∑' m : ℤ,
              Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * (j : ℕ) / n) *
                (((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
                  Complex.exp (2 * Real.pi * Complex.I * m * (j : ℕ) / n)) := by
            rw [← tsum_mul_left]
      _ = (1 / (n : ℂ)) *
            ∑' m : ℤ,
              ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
                Complex.exp (2 * Real.pi * Complex.I * (m + (p : ℕ)) * (j : ℕ) / n) := by
            congr 1
            refine tsum_congr fun m ↦ ?_
            rw [mul_left_comm, ← Complex.exp_add]
            congr 2
            ring
  simp_rw [hstep, ← Finset.mul_sum]
  rw [matveev_dft_part_two_sum hn hg k p]
  let f : ℤ → ℂ := fun r ↦ (-Complex.I) ^ k * g r + Complex.I ^ k * g (-r)
  have hf_norm : Summable fun r : ℤ ↦ ‖f r‖ := by
    have hg_neg : Summable fun m : ℤ ↦ ‖g (-m)‖ := hg.comp_injective neg_injective
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) (hg.add hg_neg)
    dsimp [f]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_neg, Complex.norm_I, one_zpow,
      one_mul, one_mul]
  let F : ℤ → ℂ := fun m ↦ f m * (if (n : ℤ) ∣ (m + (p : ℕ)) then (n : ℂ) else 0)
  have hF_sum : Summable F := by
    refine .of_norm_bounded (hf_norm.mul_left (n : ℝ)) fun m ↦ ?_
    dsimp [F]
    rw [norm_mul]
    split_ifs
    · rw [Complex.norm_natCast, mul_comm]
    · simp only [norm_zero, mul_zero]
      positivity
  have hsplit_F := TauCeti.tsum_int_eq_sum_fin_tsum hF_sum n
  have hp_neg_val : ((-p : Fin n) : ℕ) = if (p : ℕ) = 0 then 0 else n - (p : ℕ) := by
    rw [Fin.val_neg']
    by_cases hp0 : (p : ℕ) = 0
    · simp [hp0]
    · simp [hp0, Nat.mod_eq_of_lt (Nat.sub_lt hn (Nat.pos_of_ne_zero hp0))]
  have hdvd_fin (r : Fin n) (l : ℤ) :
      (n : ℤ) ∣ (l * n + r + (p : ℕ)) ↔ r = -p := by
    have hr_mod : (n : ℤ) ∣ ((r : ℤ) + (p : ℕ)) ↔ r = -p := by
      constructor
      · intro h
        have h1 : ((r + p : Fin n) : ℕ) = (r + p : ℕ) % n := Fin.val_add r p
        have hdvd_nat : n ∣ (r + p : ℕ) := Int.natCast_dvd_natCast.mp (by simpa using h)
        have hzero : ((r + p : Fin n) : ℕ) = 0 := by
          rw [h1, Nat.dvd_iff_mod_eq_zero.mp hdvd_nat]
        exact eq_neg_of_add_eq_zero_left (Fin.ext (by simpa using hzero))
      · rintro rfl
        rw [hp_neg_val]
        split_ifs with hp0
        · simp [hp0]
        · have hle : (p : ℕ) ≤ n := p.isLt.le
          have : ((n - (p : ℕ) : ℕ) : ℤ) + (p : ℕ) = n := by omega
          rw [this]
    calc
      (n : ℤ) ∣ (l * n + r + (p : ℕ))
        ↔ (n : ℤ) ∣ (l * n + ((r : ℤ) + (p : ℕ))) := by rw [add_assoc]
      _ ↔ (n : ℤ) ∣ ((r : ℤ) + (p : ℕ)) := Int.dvd_add_right (dvd_mul_left _ _)
      _ ↔ r = -p := hr_mod
  have hshift :
      (∑' m : ℤ, F m) = (n : ℂ) * ∑' l : ℤ, f (l * n - (p : ℕ)) := by
    rw [hsplit_F, Finset.sum_eq_single (-p)]
    · have hrew :
          (fun l : ℤ ↦ F (l * n + ((-p : Fin n) : ℕ))) =
            fun l : ℤ ↦ (n : ℂ) * f (l * n + ((-p : Fin n) : ℕ)) := by
        ext l
        dsimp [F]
        rw [ite_eq_left (hdvd_fin (-p) l |>.mpr rfl), mul_comm]
      rw [hrew, tsum_mul_left]
      congr 1
      rw [hp_neg_val]
      split_ifs with hp0
      · simp [hp0]
      · have hsub : (n - (p : ℕ) : ℕ) = (n : ℤ) - (p : ℕ) := by omega
        simp_rw [hsub]
        let e : ℤ ≃ ℤ := Equiv.subRight (1 : ℤ)
        rw [← e.tsum_eq]
        refine tsum_congr fun l ↦ ?_
        simp only [e, Equiv.subRight_apply]
        congr 1
        ring
    · intro r _ hr
      have hzero : (fun l : ℤ ↦ F (l * n + r)) = fun _ ↦ 0 := by
        ext l
        dsimp [F]
        have hnd : ¬ (n : ℤ) ∣ (l * n + r + (p : ℕ)) := fun hd ↦ hr ((hdvd_fin r l).mp hd)
        rw [ite_eq_right hnd, mul_zero]
      rw [hzero, tsum_zero]
    · intro h
      exact absurd (Finset.mem_univ (-p)) h
  change (1 / (n : ℂ)) * ∑' m : ℤ, F m = _
  rw [hshift]
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, one_div_mul_cancel hn_c, one_mul]
  have hcomp1 : Summable fun l : ℤ ↦ (-Complex.I) ^ k * g (l * n - (p : ℕ)) :=
    (summable_comp_affine_int hg hn (-(p : ℤ))).mul_left _
  have hcomp2 : Summable fun l : ℤ ↦ Complex.I ^ k * g (-(l * n - (p : ℕ))) := by
    have : (fun l : ℤ ↦ g (-(l * n - (p : ℕ)))) = fun l : ℤ ↦ g ((-l) * n + (p : ℕ)) := by
      ext l; congr 1; ring
    have hs : Summable fun l : ℤ ↦ g ((-l) * n + (p : ℕ)) :=
      (summable_comp_affine_int hg hn (p : ℤ)).comp_injective neg_injective
    rw [← this] at hs
    exact hs.mul_left _
  have hsum_f :
      (∑' l : ℤ, f (l * n - (p : ℕ))) =
        ((-Complex.I) ^ k * ∑' l : ℤ, g (l * n - (p : ℕ))) +
          (Complex.I ^ k * ∑' l : ℤ, g ((-l) * n + (p : ℕ))) := by
    dsimp [f]
    rw [hcomp1.tsum_add hcomp2, tsum_mul_left]
    congr 1
    have hneg :
        (fun l : ℤ ↦ Complex.I ^ k * g (-(l * n - (p : ℕ)))) =
          fun l : ℤ ↦ Complex.I ^ k * g ((-l) * n + (p : ℕ)) := by
      ext l; congr 2; ring
    rw [hneg, tsum_mul_left]
  rw [hsum_f]
  have hs_pos : Summable fun l : ℤ ↦ g (l * n + (p : ℕ)) :=
    summable_comp_affine_int hg hn (p : ℤ)
  have hs_neg : Summable fun l : ℤ ↦ (-1 : ℂ) ^ k * g (l * n - (p : ℕ)) :=
    (summable_comp_affine_int hg hn (-(p : ℤ))).mul_left _
  rw [hs_pos.tsum_add hs_neg, mul_add, tsum_mul_left]
  have hA :
      (-Complex.I) ^ k * ∑' l : ℤ, g (l * n - (p : ℕ)) =
        Complex.I ^ k * ((-1 : ℂ) ^ k * ∑' l : ℤ, g (l * n - (p : ℕ))) := by
    have hc : Complex.I ^ k * (-1 : ℂ) ^ k = (-Complex.I) ^ k := by
      rw [← mul_zpow, mul_neg_one]
    rw [← mul_assoc, hc]
  have hB :
      Complex.I ^ k * ∑' l : ℤ, g ((-l) * n + (p : ℕ)) =
        Complex.I ^ k * ∑' l : ℤ, g (l * n + (p : ℕ)) := by
    congr 1
    exact tsum_comp_neg (fun l : ℤ ↦ g (l * n + (p : ℕ)))
  rw [hA, hB, add_comm]

private lemma matveev_dft_rearrange_part_one {n : ℕ} {g : ℤ → ℂ}
    (hg : Summable fun m : ℤ ↦ ‖g m‖) (k : ℤ) (p : Fin n) :
    Complex.I ^ k *
        ((1 / (Real.sqrt n : ℂ)) *
          ∑' m : ℤ,
            ((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
              Complex.exp (2 * Real.pi * Complex.I * m * (p : ℕ) / n)) =
      (1 / (Real.sqrt n : ℂ)) *
        ((∑' r : ℤ, g r * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * r / n)) +
          (-1 : ℂ) ^ k *
            ∑' r : ℤ, g (-r) * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * r / n)) := by
  have hm1 := summable_exp_mul_g hg n (p : ℕ)
  have hm2 := summable_exp_mul_g_neg hg n (p : ℕ)
  have hpi : (((p : ℕ) : ℤ) : ℂ) = ((p : ℕ) : ℂ) := Int.cast_natCast (p : ℕ)
  simp_rw [hpi] at hm1 hm2
  rw [mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  have hm2' :
      Summable fun r : ℤ ↦
        (-1 : ℂ) ^ k * (g (-r) * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * r / n)) :=
    hm2.mul_left _
  have hsum_add :
      (∑' r : ℤ, g r * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * r / n)) +
          (-1 : ℂ) ^ k *
            ∑' r : ℤ, g (-r) * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * r / n) =
        ∑' r : ℤ,
          (g r * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * r / n) +
            (-1 : ℂ) ^ k *
              (g (-r) * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * r / n))) := by
    rw [← tsum_mul_left (a := (-1 : ℂ) ^ k), ← hm1.tsum_add hm2']
  rw [hsum_add]
  refine tsum_congr fun m ↦ ?_
  have hexp_comm :
      Complex.exp (2 * Real.pi * Complex.I * m * (p : ℕ) / n) =
        Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * m / n) := by
    congr 1; ring
  rw [hexp_comm]
  calc
    Complex.I ^ k *
        (((-Complex.I) ^ k * g m + Complex.I ^ k * g (-m)) *
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * m / n))
      = ((Complex.I ^ k * (-Complex.I) ^ k) * g m +
            (Complex.I ^ k * Complex.I ^ k) * g (-m)) *
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * m / n) := by ring
    _ = (g m + (-1 : ℂ) ^ k * g (-m)) *
          Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * m / n) := by
        rw [I_zpow_mul_neg_I_zpow, I_zpow_mul_I_zpow, one_mul]
    _ = g m * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * m / n) +
          (-1 : ℂ) ^ k * (g (-m) * Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) * m / n)) := by
        ring

/-- Matveev's DFT eigenvector theorem: for any `0 < n`, any absolutely summable bilateral sequence
`g : ℤ → ℂ`, and any `k : ℤ`, `matveevVec n g k` is an eigenvector of `dftMatrix n` with
eigenvalue `Complex.I ^ k`. -/
theorem matveev_dft_eigenvector {n : ℕ} (hn : 0 < n) {g : ℤ → ℂ}
    (hg : Summable fun m : ℤ ↦ ‖g m‖) (k : ℤ) :
    dftMatrix n *ᵥ matveevVec n g k = Complex.I ^ k • matveevVec n g k := by
  ext p
  rw [Matrix.mulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.row_apply, dftMatrix_apply, matveevVec_apply, mul_add]
  rw [Finset.sum_add_distrib, matveev_dft_part_one hn hg k p, matveev_dft_part_two hn hg k p,
    ← matveev_dft_rearrange_part_one hg k p, add_comm]

/-- Non-vacuity witness for Matveev's DFT eigenvector theorem at order `n = 3` and eigenvalue
`1` (`k = 0`): for `g m = (1 / 2 : ℂ) ^ m.natAbs`, the resulting vector `matveevVec 3 g 0` is
nonzero (its `0`-th coordinate has positive real part) and fixed by `dftMatrix 3`. -/
theorem matveevVec_three_ne_zero :
    let g : ℤ → ℂ := fun m ↦ (1 / 2 : ℂ) ^ m.natAbs
    Summable (fun m : ℤ ↦ ‖g m‖) ∧
      matveevVec 3 g 0 ≠ 0 ∧
      dftMatrix 3 *ᵥ matveevVec 3 g 0 = matveevVec 3 g 0 := by
  let g : ℤ → ℂ := fun m ↦ (1 / 2 : ℂ) ^ m.natAbs
  have hg_norm_eq (m : ℤ) : ‖g m‖ = ((1 / 2 : ℝ) ^ m.natAbs) := by
    dsimp [g]
    rw [norm_pow, norm_div, norm_one, Complex.norm_ofNat]
  have hg_nat : Summable fun m : ℕ ↦ ‖g m‖ := by
    simpa [hg_norm_eq] using summable_geometric_two
  have hg_neg : Summable fun m : ℕ ↦ ‖g (-m)‖ := by
    simpa [hg_norm_eq] using summable_geometric_two
  have hg : Summable fun m : ℤ ↦ ‖g m‖ :=
    Summable.of_nat_of_neg hg_nat hg_neg
  have heig : dftMatrix 3 *ᵥ matveevVec 3 g 0 = matveevVec 3 g 0 := by
    simpa using matveev_dft_eigenvector (by decide : 0 < 3) hg 0
  have hre_pos : 0 < (matveevVec 3 g 0 0).re := by
    have hg_re (m : ℤ) : (g m).re = (1 / 2 : ℝ) ^ m.natAbs := by
      dsimp [g]
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hhalf, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hg_sum : Summable g := hg.of_norm
    have hsum1 : Summable fun m : ℤ ↦ g (m * 3) + g (m * 3) := by
      have hs := summable_comp_affine_int hg (by decide : 0 < 3) 0
      simpa using hs.add hs
    have hsum2 : Summable fun m : ℤ ↦ g m + g (-m) :=
      hg_sum.add (hg_sum.comp_injective neg_injective)
    have hterm1_nonneg (m : ℤ) : 0 ≤ (g (m * 3) + g (m * 3)).re := by
      rw [Complex.add_re, hg_re]
      positivity
    have hterm2_nonneg (m : ℤ) : 0 ≤ (g m + g (-m)).re := by
      rw [Complex.add_re, hg_re, hg_re]
      positivity
    have h1_nonneg : 0 ≤ (∑' m : ℤ, (g (m * 3) + g (m * 3))).re := by
      rw [Complex.re_tsum hsum1]
      exact tsum_nonneg hterm1_nonneg
    have h2_pos : 0 < (∑' m : ℤ, (g m + g (-m))).re := by
      rw [Complex.re_tsum hsum2]
      have h0_lt : 0 < (g 0 + g (-0)).re := by
        rw [Complex.add_re, hg_re]
        norm_num
      have hsum2_re : Summable fun m : ℤ ↦ (g m + g (-m)).re :=
        Complex.reCLM.summable hsum2
      have hle := hsum2_re.le_tsum 0 fun m _ ↦ hterm2_nonneg m
      exact lt_of_lt_of_le h0_lt hle
    have hsqrt_pos : 0 < (1 / Real.sqrt 3 : ℝ) := by positivity
    have hval :
        (matveevVec 3 g 0 0).re =
          (∑' m : ℤ, (g (m * 3) + g (m * 3))).re +
            (1 / Real.sqrt 3 : ℝ) * (∑' m : ℤ, (g m + g (-m))).re := by
      rw [matveevVec_apply]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, add_zero, sub_zero,
        zpow_zero, one_mul, mul_zero, zero_div, Complex.exp_zero, mul_one]
      rw [Complex.add_re]
      congr 1
      have hcoef :
          (1 / (Real.sqrt (3 : ℕ) : ℂ)) = (((1 / Real.sqrt 3 : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [hcoef, Complex.re_ofReal_mul]
    rw [hval]
    exact add_pos_of_nonneg_of_pos h1_nonneg (mul_pos hsqrt_pos h2_pos)
  have hne : matveevVec 3 g 0 ≠ 0 := by
    intro h0
    have h0' : (matveevVec 3 g 0 0).re = 0 := by
      rw [h0]
      rfl
    linarith
  exact ⟨hg, hne, heig⟩

end Papers.arxiv_2301_08879
