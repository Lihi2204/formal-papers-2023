module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gregoratti, Xavier Arteaga, Joaquim
   Broquetas, "Mathematical Properties of the Zadoff-Chu Sequences", arXiv:2311.01035 (v1),
   https://arxiv.org/abs/2311.01035. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01035.Discrete
public import Papers.arxiv_2311_01035.FourierGauss
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Tactic

/-!
# Source Discrepancy Counterexamples for Zadoff--Chu Sequences

This module provides self-contained Lean counterexamples on the canonical sequence and transform
carriers for the two source discrepancies in Gregoratti, Arteaga, and Broquetas,
*"Mathematical Properties of the Zadoff--Chu Sequences"* (`arXiv:2311.01035v1`), in Lean with
standard axioms.

## Main declarations

- `dft_modular_formula_even_inv_counterexample`, `exists_dft_modular_formula_counterexample`:
  concrete (`N = 7`, `u = 2`, `u⁻¹ = 4`, `k = 1`) and existential counterexamples showing that the
  unmodified single-exponential modular DFT formula fails when an even modular inverse
  representative `u⁻¹` is chosen at an odd frequency index `k`.
- `zcCorr_three_two_one_ne_sqrt`, `exists_zcCorr_ne_sqrt`: concrete (`N = 3`, `u = 2`, `v = 1`) and
  existential counterexamples showing that the unnormalized periodic cross-correlation `zcCorr`
  is generally non-real (so its complex value differs from `√N`, even though its modulus equals
  `√N`).

## Source correspondence

- Single-exponential modular DFT formula for `N ≡ 3 (mod 4)`: Section 3
- Constant-magnitude periodic cross-correlation identity: Section 2 and Appendix A

## Formalization Notes

- Section 3 (single-exponential modular DFT formula): the displayed formula
  `X_u[k] = √N * exp(i * pi * χ / (2 * N))` with
  `χ = (4 * u * ((N + 1) / 2)^3 - ℓ_{2u} * N + 2 * k * (u⁻¹ * k + 1)) mod (4 * N)` requires an
  odd representative of `u⁻¹` modulo `N`; choosing an even representative in `{1, ..., N - 1}`
  at odd `k` negates the right-hand side.
- Section 2 and Appendix A: the displayed cross-correlation equality omits the complex modulus bars
  around the middle sum `∑_{n=0}^{N-1} x_u[n] x_v^*[n + tau]`; the modulus equals `√N`, whereas
  the sum itself is generally non-real.
-/

@[expose] public section

namespace Papers.arxiv_2311_01035

private lemma exp_add_int_mul_two_pi_mul_I (w : ℂ) (m : ℤ) :
    Complex.exp (w + (m : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp w := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_pi_mul_emod_four_mul (N : ℕ) (hN : N ≠ 0) (A : ℤ) :
    Complex.exp (Complex.I * Real.pi * ((A % (4 * N) : ℤ) : ℂ) / (2 * N)) =
      Complex.exp (Complex.I * Real.pi * (A : ℂ) / (2 * N)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (Int.mod_modEq A (4 * (N : ℤ)))
  have hdiv : A % (4 * (N : ℤ)) = A - 4 * (N : ℤ) * q := by linarith
  rw [← exp_add_int_mul_two_pi_mul_I (Complex.I * Real.pi * (A : ℂ) / (2 * N)) (-q)]
  congr 1
  rw [hdiv]
  push_cast
  field_simp [hN']
  ring

/-- Concrete counterexample showing that the unmodified single-exponential modular DFT formula for
`N ≡ 3 (mod 4)` fails when choosing the even modular inverse representative `u⁻¹ = 4` of `u = 2`
modulo `N = 7` at frequency index `k = 1`. -/
theorem dft_modular_formula_even_inv_counterexample :
    let N : ℕ := 7
    let _ : Fact (Nat.Prime N) := ⟨by decide⟩
    let u : ℤ := 2
    let uInv : ℤ := 4
    let k : ℤ := 1
    let χ : ℤ :=
      (4 * u * ((N + 1) / 2 : ℤ) ^ 3 - legendreSym N (2 * u) * N + 2 * k * (uInv * k + 1)) %
        (4 * N)
    Nat.Prime N ∧ Odd N ∧ N % 4 = 3 ∧ 1 ≤ u ∧ u ≤ N - 1 ∧ 1 ≤ uInv ∧ uInv ≤ N - 1 ∧
      u * uInv ≡ 1 [ZMOD N] ∧
      zcDFT N u k ≠ (Real.sqrt N : ℂ) * Complex.exp (Complex.I * Real.pi * χ / (2 * N)) := by
  dsimp only
  have hprime : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hprime⟩
  have hodd : Odd 7 := by decide
  have hmod3 : 7 % 4 = 3 := by decide
  refine ⟨hprime, hodd, hmod3, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have h11 :
      zcDFT 7 2 1 =
        (Real.sqrt 7 : ℂ) *
          Complex.exp
            (Complex.I * Real.pi *
              (((4 * 2 * ((7 + 1) / 2 : ℤ) ^ 3 - legendreSym 7 (2 * 2) * 7 +
                  2 * 1 * (11 * 1 + 1)) % (4 * (7 : ℕ)) : ℤ) : ℂ) / (2 * (7 : ℕ))) :=
    zcDFT_eq_exp_mod_four_mul_of_odd_inv 7 hmod3 2 (by decide) 11 (by decide) (by decide) 1
  rw [exp_pi_mul_emod_four_mul 7 (by decide)] at h11 ⊢
  have hexp :
      Complex.exp
          (Complex.I * Real.pi *
            ((4 * 2 * ((7 + 1) / 2 : ℤ) ^ 3 - legendreSym 7 (2 * 2) * 7 +
                2 * 1 * (11 * 1 + 1) : ℤ) : ℂ) / (2 * (7 : ℕ))) =
        -Complex.exp
          (Complex.I * Real.pi *
            ((4 * 2 * ((7 + 1) / 2 : ℤ) ^ 3 - legendreSym 7 (2 * 2) * 7 +
                2 * 1 * (4 * 1 + 1) : ℤ) : ℂ) / (2 * (7 : ℕ))) := by
    rw [← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, mul_neg] at h11
  intro hEq
  have hzero : zcDFT 7 2 1 = 0 := by
    have h2 : (2 : ℂ) * zcDFT 7 2 1 = 0 := by linear_combination hEq + h11
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm : ‖zcDFT 7 2 1‖ = Real.sqrt 7 := norm_zcDFT 7 hodd 2 (by decide) 1
  rw [hzero, norm_zero] at hnorm
  have hpos : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Existential counterexample showing that the unmodified single-exponential modular DFT formula
for odd primes `N ≡ 3 (mod 4)` fails for some valid root `1 ≤ u ≤ N - 1`, modular inverse
`1 ≤ u⁻¹ ≤ N - 1`, and frequency index `k`. -/
theorem exists_dft_modular_formula_counterexample :
    ∃ (N : ℕ) (_ : Fact N.Prime) (u uInv k : ℤ),
      Odd N ∧ N % 4 = 3 ∧ 1 ≤ u ∧ u ≤ N - 1 ∧ 1 ≤ uInv ∧ uInv ≤ N - 1 ∧
        u * uInv ≡ 1 [ZMOD N] ∧
        let χ : ℤ :=
          (4 * u * ((N + 1) / 2 : ℤ) ^ 3 - legendreSym N (2 * u) * N + 2 * k * (uInv * k + 1)) %
            (4 * N)
        zcDFT N u k ≠ (Real.sqrt N : ℂ) * Complex.exp (Complex.I * Real.pi * χ / (2 * N)) := by
  obtain ⟨hprime, hodd, hmod3, hu1, hu2, hi1, hi2, hinv, hne⟩ :=
    dft_modular_formula_even_inv_counterexample
  exact ⟨7, ⟨hprime⟩, 2, 4, 1, hodd, hmod3, hu1, hu2, hi1, hi2, hinv, hne⟩

private lemma zcSeqFull_three_zero (u : ℤ) : zcSeqFull 3 u 1 0 0 = 1 := by
  rw [zcSeqFull_def]
  simp

private lemma zcSeqFull_three_two (u : ℤ) : zcSeqFull 3 u 1 0 2 = 1 := by
  rw [zcSeqFull_def]
  trans Complex.exp (((-u : ℤ) : ℂ) * (2 * Real.pi * Complex.I))
  · congr 1
    push_cast
    ring
  · exact Complex.exp_int_mul_two_pi_mul_I (-u)

/-- Concrete counterexample showing that the periodic cross-correlation `zcCorr 3 2 1 1 0 0 0` is
non-real (with imaginary part `-√3 / 2`) and therefore differs from `(√3 : ℂ)`. -/
theorem zcCorr_three_two_one_ne_sqrt : zcCorr 3 2 1 1 0 0 0 ≠ (Real.sqrt 3 : ℂ) := by
  have hcorr :
      zcCorr 3 2 1 1 0 0 0 =
        2 + Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
    rw [zcCorr_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero,
      zcSeqFull_three_zero, zcSeqFull_three_two, map_one, mul_one]
    rw [zcSeqFull_def, zcSeqFull_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hexp :
        -Complex.I * Real.pi * (2 : ℤ) * ((1 : ℤ) * ((1 : ℤ) + 1 + 2 * 0)) / (3 : ℕ) +
            starRingEnd ℂ
              (-Complex.I * Real.pi * (1 : ℤ) * ((1 : ℤ) * ((1 : ℤ) + 1 + 2 * 0)) / (3 : ℕ)) =
          (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
      simp only [map_div₀, map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal,
        map_intCast, map_natCast, map_one, map_ofNat, map_zero]
      push_cast
      ring
    push_cast at hexp ⊢
    rw [hexp]
    ring
  have him : (zcCorr 3 2 1 1 0 0 0).im = -Real.sqrt 3 / 2 := by
    rw [hcorr, Complex.add_im, show (2 : ℂ).im = 0 by norm_num, zero_add,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    ring
  intro hEq
  have him_eq : (zcCorr 3 2 1 1 0 0 0).im = ((Real.sqrt 3 : ℂ)).im := congrArg Complex.im hEq
  rw [him, Complex.ofReal_im] at him_eq
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Existential counterexample satisfying all cross-correlation hypotheses where the unnormalized
periodic cross-correlation `zcCorr N u v c q₁ q₂ τ` is not equal to `(√N : ℂ)`. -/
theorem exists_zcCorr_ne_sqrt :
    ∃ (N u v : ℕ) (c q₁ q₂ τ : ℤ),
      N ≠ 0 ∧ 1 ≤ u ∧ u ≤ N - 1 ∧ 1 ≤ v ∧ v ≤ N - 1 ∧
        Nat.Coprime ((u : ℤ) - v).natAbs N ∧ c ≡ (N : ℤ) [ZMOD 2] ∧
        zcCorr N u v c q₁ q₂ τ ≠ (Real.sqrt N : ℂ) :=
  ⟨3, 2, 1, 1, 0, 0, 0, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, zcCorr_three_two_one_ne_sqrt⟩

end Papers.arxiv_2311_01035

end
