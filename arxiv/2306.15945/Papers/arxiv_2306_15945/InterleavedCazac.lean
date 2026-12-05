module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, Branislav M. Popovic,
   "Permutation Polynomial Interleaved Zadoff-Chu Sequences", arXiv:2306.15945,
   https://arxiv.org/abs/2306.15945. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Cazac.ZadoffChu
public import Papers.arxiv_2306_15945.AppendixLemmas

/-!
# CAZAC Preservation for Zadoff-Chu Sequences Interleaved by Permutation Polynomials

This module formalizes Section III-A (Theorems 1 and 2, Corollary 1, Example 1, and Table I) of
Fredrik Berggren and Branislav M. Popović, *Permutation Polynomial Interleaved Zadoff-Chu
Sequences* (IEEE Trans. Inf. Theory, 2024; arXiv:2306.15945):

1. **LPP interleaving (`ZMod.IsCazac.comp_lppPoly`,
   `ZMod.isCazac_zadoffChu_comp_of_isLinearPermPoly`)**: affine permutation polynomials decompose
   into cyclic translation and unit decimation, preserving the CAZAC property for every CAZAC
   sequence and in particular for every coprime-root Zadoff-Chu sequence.
2. **QPP interleaving — Theorem 1 (`ZMod.zadoffChu_qppPoly_eq_twiddleHalf_mul`,
   `ZMod.periodicAutoCorr_zadoffChu_comp_qppPoly_zero`, `ZMod.isCazac_zadoffChu_comp_qppPoly`,
   `ZMod.isCazac_zadoffChu_comp_of_isQuadraticPermPoly`,
   `ZMod.isCazac_zadoffChu_comp_of_natDegree_le_two`)**: shift-rotation factorization of parameter
   $q$, explicit cubic-phase exponential-sum expansion of the periodic autocorrelation, and
   cancellation at every non-zero lag via the shift $t_c = \text{`qppShiftTc N f₂ f₁ d`}$.
3. **Inverse-QPP/LPP interleaving — Theorem 2 and Corollary 1
   (`ZMod.isCazac_zadoffChu_comp_of_inv_natDegree_le_two`,
   `ZMod.isCazac_zadoffChu_comp_of_inv_qpp_or_lpp`,
   `ZMod.isCazac_zadoffChu_comp_inv_of_isQuadraticPermPoly`,
   `ZMod.isCazac_zadoffChu_comp_toEquiv_symm_of_isQuadraticPermPoly`)**: spectral flatness proof
   showing that any permutation polynomial whose inverse has degree at most $2$ (a QPP or an LPP)
   interleaves every Zadoff-Chu sequence into a CAZAC sequence.
4. **Cubic permutation polynomial witnesses and Table I regimes**:
   - length $N = 32$ witnesses `ZMod.cppExample1A` ($8 k^3 + 2 k^2 + k \pmod{32}$, admitting two
     QPP inverses) and `ZMod.cppExample1B` ($2 k^3 + k \pmod{32}$, admitting four CPP inverses and
     no inverse of degree at most $2$, yet preserving CAZAC for every coprime root $u$ and shift
     $q$), establishing that having a QPP/LPP inverse is sufficient but not necessary
     (`ZMod.exists_isCubicPermPoly_cazac_not_exists_qpp_or_lpp_inv`);
   - length $N = 3$ universal CPP preservation (`ZMod.forall_isCubicPermPoly_three_isCazac`) and
     length $N = 5$ mixed CPP regime (`ZMod.exists_good_and_bad_isCubicPermPoly_five`).

## Main declarations

- `ZMod.IsCazac.comp_lppPoly`, `ZMod.isCazac_zadoffChu_comp_of_isLinearPermPoly`.
- `ZMod.zadoffChu_qppPoly_eq_twiddleHalf_mul`,
  `ZMod.periodicAutoCorr_zadoffChu_comp_qppPoly_zero`, `ZMod.isCazac_zadoffChu_comp_qppPoly`,
  `ZMod.isCazac_zadoffChu_comp_of_isQuadraticPermPoly`,
  `ZMod.isCazac_zadoffChu_comp_of_natDegree_le_two`.
- `ZMod.isUnit_add_two_mul_of_isPermutation_qppPoly`,
  `ZMod.isCazac_zadoffChu_comp_of_inv_natDegree_le_two`,
  `ZMod.isCazac_zadoffChu_comp_of_inv_qpp_or_lpp`,
  `ZMod.isCazac_zadoffChu_comp_inv_of_isQuadraticPermPoly`,
  `ZMod.isCazac_zadoffChu_comp_toEquiv_symm_of_isQuadraticPermPoly`.
- `ZMod.cppExample1A`, `ZMod.isCubicPermPoly_cppExample1A`,
  `ZMod.isInversePermPoly_cppExample1A_six`, `ZMod.isInversePermPoly_cppExample1A_twentyTwo`,
  `ZMod.isCazac_zadoffChu_comp_cppExample1A`.
- `ZMod.cppExample1B`, `ZMod.isCubicPermPoly_cppExample1B`,
  `ZMod.not_exists_qpp_or_lpp_inverse_cppExample1B`, `ZMod.isCazac_zadoffChu_comp_cppExample1B`,
  `ZMod.exists_isCubicPermPoly_cazac_not_exists_qpp_or_lpp_inv`.
- `ZMod.forall_isCubicPermPoly_three_isCazac`, `ZMod.exists_good_and_bad_isCubicPermPoly_five`.

## Source correspondence

- `Permutation_Polynomial_Interleaved_Zadoff-Chu_Sequences.tex`:
  - Section III-A (line 99): `ZMod.IsCazac.comp_lppPoly`,
    `ZMod.isCazac_zadoffChu_comp_of_isLinearPermPoly`.
  - Section III-A, Theorem 1, `\label{eq:sq}` (lines 101–181):
    `ZMod.zadoffChu_qppPoly_eq_twiddleHalf_mul`,
    `ZMod.periodicAutoCorr_zadoffChu_comp_qppPoly_zero`, `ZMod.isCazac_zadoffChu_comp_qppPoly`,
    `ZMod.isCazac_zadoffChu_comp_of_isQuadraticPermPoly`,
    `ZMod.isCazac_zadoffChu_comp_of_natDegree_le_two`.
  - Section III-A, Theorem 2, `\label{eq:Xa}` (lines 184–209):
    `ZMod.isUnit_add_two_mul_of_isPermutation_qppPoly`,
    `ZMod.isCazac_zadoffChu_comp_of_inv_natDegree_le_two`,
    `ZMod.isCazac_zadoffChu_comp_of_inv_qpp_or_lpp`.
  - Section III-A, Remark & Example 1 (lines 211–214): `ZMod.cppExample1A`,
    `ZMod.isCubicPermPoly_cppExample1A`, `ZMod.not_exists_natDegree_le_two_eval_eq_cppExample1A`,
    `ZMod.isInversePermPoly_cppExample1A_six`, `ZMod.isInversePermPoly_cppExample1A_twentyTwo`,
    `ZMod.isCazac_zadoffChu_comp_cppExample1A`, `ZMod.cppExample1B`,
    `ZMod.isCubicPermPoly_cppExample1B`, `ZMod.not_exists_natDegree_le_two_eval_eq_cppExample1B`,
    `ZMod.isInversePermPoly_cppExample1B_ten_zero_seventeen`,
    `ZMod.isInversePermPoly_cppExample1B_ten_sixteen_one`,
    `ZMod.isInversePermPoly_cppExample1B_twentySix_zero_one`,
    `ZMod.isInversePermPoly_cppExample1B_twentySix_sixteen_seventeen`,
    `ZMod.not_exists_qpp_or_lpp_inverse_cppExample1B`, `ZMod.isCazac_zadoffChu_comp_cppExample1B`,
    `ZMod.exists_isCubicPermPoly_cazac_not_exists_qpp_or_lpp_inv`.
  - Section III-A, Corollary 1 (line 217):
    `ZMod.isCazac_zadoffChu_comp_inv_of_isQuadraticPermPoly`,
    `ZMod.isCazac_zadoffChu_comp_toEquiv_symm_of_isQuadraticPermPoly`.
  - Section III-A, `\label{table:perms}` (lines 220–257):
    `ZMod.forall_isCubicPermPoly_three_isCazac`, `ZMod.isCubicPermPoly_cppPoly_five_good`,
    `ZMod.isCazac_zadoffChu_comp_cppPoly_five_good`, `ZMod.isCubicPermPoly_cppPoly_five_X_cube`,
    `ZMod.not_isCazac_zadoffChu_comp_cppPoly_five_X_cube`,
    `ZMod.exists_good_and_bad_isCubicPermPoly_five`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial PaperLib.ZMod
open scoped BigOperators ZMod PaperLib.ZMod

namespace ZMod

section LppInterleaving

/-- Interleaving any CAZAC sequence on `ZMod N` by an affine permutation polynomial
`lppPoly f₁ f₀` preserves `ZMod.IsCazac`. -/
theorem IsCazac.comp_lppPoly {N : ℕ} [NeZero N] {x : ZMod N → ℂ} (hx : IsCazac x)
    {f₁ f₀ : ZMod N} (hf : (lppPoly f₁ f₀).IsPermutation) :
    IsCazac (fun k : ZMod N ↦ x ((lppPoly f₁ f₀).eval k)) := by
  have hu : IsUnit f₁ := (isPermutation_lppPoly_iff f₁ f₀).mp hf
  have hfn : (fun k : ZMod N ↦ x ((lppPoly f₁ f₀).eval k)) =
      fun k ↦ (fun m ↦ x (m + f₀)) ((hu.unit : ZMod N) * k) := by
    ext k
    simp
  rw [hfn]
  exact (hx.comp_add_right f₀).comp_unit_mul hu.unit

/-- Interleaving a coprime-root Zadoff-Chu sequence on `ZMod N` by any linear permutation
polynomial produces a CAZAC sequence. -/
theorem isCazac_zadoffChu_comp_of_isLinearPermPoly {N : ℕ} [NeZero N] {u : ℤ}
    (hu : Int.gcd u N = 1) (q : ℤ) {f : (ZMod N)[X]} (hf : IsLinearPermPoly f) :
    IsCazac (fun k : ZMod N ↦ zadoffChu N u q (f.eval k)) := by
  have hperm : (lppPoly (f.coeff 1) (f.coeff 0)).IsPermutation :=
    hf.eq_lppPoly ▸ hf.isPermutation
  have hfn : (fun k : ZMod N ↦ zadoffChu N u q (f.eval k)) =
      fun k ↦ zadoffChu N u q ((lppPoly (f.coeff 1) (f.coeff 0)).eval k) := by
    ext k
    rw [← hf.eq_lppPoly]
  rw [hfn]
  exact IsCazac.comp_lppPoly (isCazac_zadoffChu hu q) hperm

end LppInterleaving

section Theorem1QppInterleaving

/-- Factorization of the Zadoff-Chu shift parameter $q$ under quadratic interleaving into a
unit-modulus rotation times a $q = 0$ sequence with shifted constant polynomial coefficient. -/
theorem zadoffChu_qppPoly_eq_twiddleHalf_mul {N : ℕ} [NeZero N] (u q f₂ f₁ : ℤ) (k : ZMod N) :
    zadoffChu N u q ((qppPoly (f₂ : ZMod N) (f₁ : ZMod N) 0).eval k) =
      twiddleHalf N (-u * (q + (N % 2 : ℕ)) * q) *
        zadoffChu N u 0 ((qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (q : ZMod N)).eval k) := by
  set K : ℤ := (k.val : ℤ)
  have hk : k = (K : ZMod N) := by simp [K]
  have heval0 : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) 0).eval k =
      ((f₂ * K ^ 2 + f₁ * K : ℤ) : ZMod N) := by
    rw [hk, eval_qppPoly]
    push_cast
    ring
  have hevalq : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (q : ZMod N)).eval k =
      ((f₂ * K ^ 2 + f₁ * K + q : ℤ) : ZMod N) := by
    rw [hk, eval_qppPoly]
    push_cast
    ring
  rw [heval0, hevalq, zadoffChu_intCast, zadoffChu_intCast, ← twiddleHalf_add]
  congr 1
  ring

/-- Cubic-phase exponential-sum expansion of the periodic autocorrelation of a $q = 0$, $f_0 = 0$
QPP-interleaved Zadoff-Chu sequence at integer lag $d$. -/
theorem periodicAutoCorr_zadoffChu_comp_qppPoly_zero {N : ℕ} [NeZero N] (u f₂ f₁ d : ℤ) :
    periodicAutoCorr
        (fun k : ZMod N ↦ zadoffChu N u 0 ((qppPoly (f₂ : ZMod N) (f₁ : ZMod N) 0).eval k))
        (d : ZMod N) =
      twiddleHalf N
          (-u * (f₂ ^ 2 * d ^ 4 + 2 * f₁ * f₂ * d ^ 3 + f₁ ^ 2 * d ^ 2 +
            (f₂ * d ^ 2 + f₁ * d) * (N % 2 : ℕ))) *
        ∑ k : ZMod N,
          twiddle N
            (-(u * (qppPacfG3 f₂ d * (k.val : ℤ) ^ 3 +
              qppPacfG2 f₂ f₁ d * (k.val : ℤ) ^ 2 +
              qppPacfG1 N f₂ f₁ d * (k.val : ℤ)))) := by
  rw [periodicAutoCorr_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set K : ℤ := (k.val : ℤ)
  have hk : k = (K : ZMod N) := by simp [K]
  have hkd : k + (d : ZMod N) = ((K + d : ℤ) : ZMod N) := by
    push_cast
    simp [K]
  have heval0 : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) 0).eval k =
      ((f₂ * K ^ 2 + f₁ * K : ℤ) : ZMod N) := by
    nth_rw 1 [hk]
    rw [eval_qppPoly]
    push_cast
    ring
  have hevald : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) 0).eval (k + (d : ZMod N)) =
      ((f₂ * (K + d) ^ 2 + f₁ * (K + d) : ℤ) : ZMod N) := by
    rw [hkd, eval_qppPoly]
    push_cast
    ring
  rw [heval0, hevald, zadoffChu_intCast, zadoffChu_intCast, star_twiddleHalf,
    ← twiddleHalf_two_mul, ← twiddleHalf_add, ← twiddleHalf_add]
  congr 1
  rw [qppPacfG3_def, qppPacfG2_def, qppPacfG1_def]
  ring

private lemma exists_shift_kill_const_qppPoly {N : ℕ} {f₂ f₁ f₀ : ZMod N}
    (hf : (qppPoly f₂ f₁ f₀).IsPermutation) :
    ∃ a f₁' : ZMod N, (qppPoly f₂ f₁' 0).IsPermutation ∧
      ∀ k : ZMod N, (qppPoly f₂ f₁ f₀).eval (k + a) = (qppPoly f₂ f₁' 0).eval k := by
  obtain ⟨a, ha⟩ := hf.2 0
  have ha' : (qppPoly f₂ f₁ f₀).eval a = 0 := ha
  rw [eval_qppPoly] at ha'
  let f₁' : ZMod N := 2 * f₂ * a + f₁
  have hshift : ∀ k : ZMod N, (qppPoly f₂ f₁ f₀).eval (k + a) = (qppPoly f₂ f₁' 0).eval k := by
    intro k
    simp only [eval_qppPoly, f₁']
    linear_combination ha'
  refine ⟨a, f₁', ?_, hshift⟩
  rw [Polynomial.isPermutation_iff]
  have hcomp : (fun k : ZMod N ↦ (qppPoly f₂ f₁' 0).eval k) =
      (fun m : ZMod N ↦ (qppPoly f₂ f₁ f₀).eval m) ∘ (Equiv.addRight a) := by
    ext k
    exact (hshift k).symm
  rw [hcomp]
  exact Function.Bijective.comp hf (Equiv.addRight a).bijective

private lemma isCazac_zadoffChu_comp_qppPoly_zero_zero {N : ℕ} [NeZero N] {u : ℤ}
    (hu : Int.gcd u N = 1) {f₂ f₁ : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) 0).IsPermutation) :
    IsCazac
      (fun k : ZMod N ↦ zadoffChu N u 0 ((qppPoly (f₂ : ZMod N) (f₁ : ZMod N) 0).eval k)) := by
  have hf0 : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) ((0 : ℤ) : ZMod N)).IsPermutation := by
    simpa using hf
  refine isCazac_iff.mpr ⟨(isConstantAmplitude_zadoffChu N u 0).comp _, isZeroAutoCorr_iff.mpr ?_⟩
  intro d hd
  set D : ℤ := (d.val : ℤ)
  have hd_cast : d = (D : ZMod N) := by simp [D]
  have hD_ndvd : ¬ (N : ℤ) ∣ D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hd_cast]
    exact hd
  rw [hd_cast, periodicAutoCorr_zadoffChu_comp_qppPoly_zero]
  set g₃ : ℤ := qppPacfG3 f₂ D
  set g₂ : ℤ := qppPacfG2 f₂ f₁ D
  set g₁ : ℤ := qppPacfG1 N f₂ f₁ D
  let Φ : ZMod N → ℂ := fun k ↦
    twiddle N (-(u * (g₃ * (k.val : ℤ) ^ 3 + g₂ * (k.val : ℤ) ^ 2 + g₁ * (k.val : ℤ))))
  have hΦ_int : ∀ m : ℤ,
      Φ (m : ZMod N) = twiddle N (-(u * (g₃ * m ^ 3 + g₂ * m ^ 2 + g₁ * m))) := by
    intro m
    dsimp only [Φ]
    refine twiddle_congr_mod ?_
    rw [Int.modEq_iff_dvd]
    have hdvd : (N : ℤ) ∣ (((m : ZMod N).val : ℤ) - m) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp
    obtain ⟨r, hr⟩ := hdvd
    have hm_val : (((m : ZMod N).val : ℤ)) = m + (N : ℤ) * r := eq_add_of_sub_eq' hr
    rw [hm_val]
    refine ⟨u * r * (g₃ * (3 * m ^ 2 + 3 * m * (N : ℤ) * r + (N : ℤ) ^ 2 * r ^ 2) +
      g₂ * (2 * m + (N : ℤ) * r) + g₁), ?_⟩
    ring
  set tc : ℤ := qppShiftTc N f₂ f₁ D
  let C₁ : ℂ := twiddle N (-(u * (g₃ * tc ^ 3 + g₂ * tc ^ 2 + g₁ * tc)))
  have hshift_sum : ∑ k : ZMod N, Φ k = C₁ * ∑ k : ZMod N, Φ k := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight (tc : ZMod N)) _ _ fun k ↦ ?_).symm
    change C₁ * Φ k = Φ (k + (tc : ZMod N))
    have hktc : k + (tc : ZMod N) = (((k.val : ℤ) + tc : ℤ) : ZMod N) := by
      push_cast
      simp
    rw [hktc, hΦ_int]
    have hmod := qppPacf_cubic_shift_qppShiftTc_modEq hf0 hD_ndvd (k.val : ℤ)
    have htw_mod : twiddle N (-(u * (g₃ * ((k.val : ℤ) + tc) ^ 3 +
          g₂ * ((k.val : ℤ) + tc) ^ 2 + g₁ * ((k.val : ℤ) + tc)))) =
        twiddle N (-(u * ((g₃ * (k.val : ℤ) ^ 3 + g₂ * (k.val : ℤ) ^ 2 + g₁ * (k.val : ℤ)) +
          (g₃ * tc ^ 3 + g₂ * tc ^ 2 + g₁ * tc)))) := by
      refine twiddle_congr_mod ?_
      rw [Int.modEq_iff_dvd] at hmod ⊢
      obtain ⟨r, hr⟩ := hmod
      exact ⟨-u * r, by linear_combination -u * hr⟩
    rw [htw_mod,
      show -(u * ((g₃ * (k.val : ℤ) ^ 3 + g₂ * (k.val : ℤ) ^ 2 + g₁ * (k.val : ℤ)) +
          (g₃ * tc ^ 3 + g₂ * tc ^ 2 + g₁ * tc))) =
        -(u * (g₃ * tc ^ 3 + g₂ * tc ^ 2 + g₁ * tc)) +
          -(u * (g₃ * (k.val : ℤ) ^ 3 + g₂ * (k.val : ℤ) ^ 2 + g₁ * (k.val : ℤ))) by ring,
      twiddle_add]
  have hC₁_ne : C₁ ≠ 1 := by
    intro h1
    rw [twiddle_eq_one_iff, dvd_neg] at h1
    have hcop : IsCoprime u (N : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hu
    have hdvd_cubic : (N : ℤ) ∣ g₃ * tc ^ 3 + g₂ * tc ^ 2 + g₁ * tc :=
      hcop.symm.dvd_of_dvd_mul_left h1
    exact (qppShiftTc_spec hf0 hD_ndvd).2.2.2 hdvd_cubic
  have hzero : (1 - C₁) * ∑ k : ZMod N, Φ k = 0 := by
    rw [sub_mul, one_mul, ← hshift_sum, sub_self]
  have hsum_zero : ∑ k : ZMod N, Φ k = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hC₁_ne.symm)
  change _ * ∑ k : ZMod N, Φ k = 0
  rw [hsum_zero, mul_zero]

/-- Interleaving a coprime-root Zadoff-Chu sequence on `ZMod N` by any permutation polynomial of
the form `qppPoly f₂ f₁ f₀` produces a CAZAC sequence. -/
theorem isCazac_zadoffChu_comp_qppPoly {N : ℕ} [NeZero N] {u : ℤ} (hu : Int.gcd u N = 1)
    (q : ℤ) {f₂ f₁ f₀ : ZMod N} (hf : (qppPoly f₂ f₁ f₀).IsPermutation) :
    IsCazac (fun k : ZMod N ↦ zadoffChu N u q ((qppPoly f₂ f₁ f₀).eval k)) := by
  obtain ⟨a, f₁', hf', hshift⟩ := exists_shift_kill_const_qppPoly hf
  rw [← isCazac_comp_add_right_iff a]
  have hfn₁ : (fun k : ZMod N ↦ zadoffChu N u q ((qppPoly f₂ f₁ f₀).eval (k + a))) =
      fun k ↦ zadoffChu N u q
        ((qppPoly ((f₂.val : ℤ) : ZMod N) ((f₁'.val : ℤ) : ZMod N) 0).eval k) := by
    ext k
    rw [hshift k]
    simp
  rw [hfn₁]
  have hfn_rot : (fun k : ZMod N ↦ zadoffChu N u q
        ((qppPoly ((f₂.val : ℤ) : ZMod N) ((f₁'.val : ℤ) : ZMod N) 0).eval k)) =
      fun k ↦ twiddleHalf N (-u * (q + (N % 2 : ℕ)) * q) *
        zadoffChu N u 0
          ((qppPoly ((f₂.val : ℤ) : ZMod N) ((f₁'.val : ℤ) : ZMod N) (q : ZMod N)).eval k) := by
    ext k
    exact zadoffChu_qppPoly_eq_twiddleHalf_mul u q (f₂.val : ℤ) (f₁'.val : ℤ) k
  rw [hfn_rot, isCazac_const_mul_iff (norm_twiddleHalf N _)]
  have hperm_q : (qppPoly f₂ f₁' (q : ZMod N)).IsPermutation := by
    rw [Polynomial.isPermutation_iff]
    have hadd : (fun k : ZMod N ↦ (qppPoly f₂ f₁' (q : ZMod N)).eval k) =
        (Equiv.addRight (q : ZMod N)) ∘ fun k ↦ (qppPoly f₂ f₁' 0).eval k := by
      ext k
      simp
    rw [hadd]
    exact (Equiv.addRight (q : ZMod N)).bijective.comp hf'
  obtain ⟨b, f₁'', hf'', hshift_b⟩ := exists_shift_kill_const_qppPoly hperm_q
  have hcast_eq : qppPoly ((f₂.val : ℤ) : ZMod N) ((f₁'.val : ℤ) : ZMod N) (q : ZMod N) =
      qppPoly f₂ f₁' (q : ZMod N) := by simp
  rw [hcast_eq, ← isCazac_comp_add_right_iff b]
  have hfn₂ : (fun k : ZMod N ↦ zadoffChu N u 0 ((qppPoly f₂ f₁' (q : ZMod N)).eval (k + b))) =
      fun k ↦ zadoffChu N u 0
        ((qppPoly ((f₂.val : ℤ) : ZMod N) ((f₁''.val : ℤ) : ZMod N) 0).eval k) := by
    ext k
    rw [hshift_b k]
    simp
  rw [hfn₂]
  have hf''_int : (qppPoly ((f₂.val : ℤ) : ZMod N) ((f₁''.val : ℤ) : ZMod N) 0).IsPermutation := by
    simpa using hf''
  exact isCazac_zadoffChu_comp_qppPoly_zero_zero hu hf''_int

/-- Interleaving a coprime-root Zadoff-Chu sequence on `ZMod N` by any quadratic permutation
polynomial produces a CAZAC sequence. -/
theorem isCazac_zadoffChu_comp_of_isQuadraticPermPoly {N : ℕ} [NeZero N] {u : ℤ}
    (hu : Int.gcd u N = 1) (q : ℤ) {f : (ZMod N)[X]} (hf : IsQuadraticPermPoly f) :
    IsCazac (fun k : ZMod N ↦ zadoffChu N u q (f.eval k)) := by
  have hperm : (qppPoly (f.coeff 2) (f.coeff 1) (f.coeff 0)).IsPermutation :=
    hf.eq_qppPoly ▸ hf.isPermutation
  have hfn : (fun k : ZMod N ↦ zadoffChu N u q (f.eval k)) =
      fun k ↦ zadoffChu N u q ((qppPoly (f.coeff 2) (f.coeff 1) (f.coeff 0)).eval k) := by
    ext k
    rw [← hf.eq_qppPoly]
  rw [hfn]
  exact isCazac_zadoffChu_comp_qppPoly hu q hperm

/-- Interleaving a coprime-root Zadoff-Chu sequence on `ZMod N` by any permutation polynomial of
natural degree at most $2$ produces a CAZAC sequence. -/
theorem isCazac_zadoffChu_comp_of_natDegree_le_two {N : ℕ} [NeZero N] {u : ℤ}
    (hu : Int.gcd u N = 1) (q : ℤ) {f : (ZMod N)[X]}
    (hdeg : f.natDegree ≤ 2) (hf : f.IsPermutation) :
    IsCazac (fun k : ZMod N ↦ zadoffChu N u q (f.eval k)) := by
  have heq := eq_qppPoly_of_natDegree_le_two hdeg
  have hperm : (qppPoly (f.coeff 2) (f.coeff 1) (f.coeff 0)).IsPermutation := heq ▸ hf
  have hfn : (fun k : ZMod N ↦ zadoffChu N u q (f.eval k)) =
      fun k ↦ zadoffChu N u q ((qppPoly (f.coeff 2) (f.coeff 1) (f.coeff 0)).eval k) := by
    ext k
    rw [← heq]
  rw [hfn]
  exact isCazac_zadoffChu_comp_qppPoly hu q hperm

end Theorem1QppInterleaving

section Theorem2AndCorollary1

/-- For $N \neq 0$, any permutation polynomial `qppPoly h₂ h₁ h₀` on `ZMod N`, any
$u \in \mathbb{Z}$ with $\gcd(u, N) = 1$, and any $k \in \mathbb{Z}/N\mathbb{Z}$, the element
$(u : \mathrm{ZMod}\, N) + 2 k h_2$ is a unit in `ZMod N`. -/
theorem isUnit_add_two_mul_of_isPermutation_qppPoly {N : ℕ} [NeZero N]
    {h₂ h₁ h₀ : ZMod N} {u : ℤ} (hh : (qppPoly h₂ h₁ h₀).IsPermutation)
    (hu : Int.gcd u N = 1) (k : ZMod N) :
    IsUnit ((u : ZMod N) + 2 * k * h₂) := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
  have hcoeff : IsQPPCoeffMod N (h₂.val : ℤ) (h₁.val : ℤ) :=
    (isPermutation_qppPoly_iff h₂ h₁ h₀).mp hh
  have hrew : (u : ZMod N) + 2 * (m : ZMod N) * h₂ =
      ((u + 2 * m * (h₂.val : ℤ) : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hrew, ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
  set g : ℕ := Int.gcd (u + 2 * m * (h₂.val : ℤ)) N
  by_contra hg1
  have hp : g.minFac.Prime := Nat.minFac_prime hg1
  have hpg : g.minFac ∣ g := g.minFac_dvd
  have hpN : g.minFac ∣ N :=
    dvd_trans hpg (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
  have hp2h₂ : (g.minFac : ℤ) ∣ 2 * m * (h₂.val : ℤ) := by
    rw [show 2 * m * (h₂.val : ℤ) = m * (2 * (h₂.val : ℤ)) by ring]
    exact dvd_mul_of_dvd_right (hcoeff.prime_dvd_two_mul_right hp hpN) m
  have hpsum : (g.minFac : ℤ) ∣ u + 2 * m * (h₂.val : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (Int.gcd_dvd_left _ _)
  have hpu : (g.minFac : ℤ) ∣ u := (dvd_add_left hp2h₂).mp hpsum
  have hp_gcd : g.minFac ∣ Int.gcd u N :=
    Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hpu (Int.natCast_dvd_natCast.mpr hpN))
  rw [hu] at hp_gcd
  exact absurd (Nat.le_of_dvd one_pos hp_gcd) (by have := hp.two_le; omega)

private lemma star_stdAddChar_zmod {N : ℕ} [NeZero N] (a : ZMod N) :
    star (stdAddChar a) = stdAddChar (-a) := by
  have hnorm : ‖stdAddChar a‖ = 1 := (stdAddChar (N := N)).norm_apply a
  have hne : stdAddChar a ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hmul : stdAddChar a * star (stdAddChar a) = 1 := by
    change stdAddChar a * starRingEnd ℂ (stdAddChar a) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    simp
  apply mul_left_cancel₀ hne
  rw [hmul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- Interleaving a coprime-root Zadoff-Chu sequence on `ZMod N` by any permutation polynomial $f$
admitting an inverse permutation polynomial $g$ of natural degree at most $2$ produces a CAZAC
sequence. -/
theorem isCazac_zadoffChu_comp_of_inv_natDegree_le_two {N : ℕ} [NeZero N] {u : ℤ}
    (hu : Int.gcd u N = 1) (q : ℤ) {f g : (ZMod N)[X]}
    (hinv : Polynomial.IsInversePermPoly f g) (hg_deg : g.natDegree ≤ 2) :
    IsCazac (fun k : ZMod N ↦ zadoffChu N u q (f.eval k)) := by
  let y : ZMod N → ℂ := fun m ↦ zadoffChu N u q (f.eval m)
  refine isCazac_iff_isConstantAmplitude_and_dft_mul_star.mpr
    ⟨(isConstantAmplitude_zadoffChu N u q).comp _, fun k ↦ ?_⟩
  have hg_eq : g = qppPoly (g.coeff 2) (g.coeff 1) (g.coeff 0) :=
    eq_qppPoly_of_natDegree_le_two hg_deg
  set h₂ : ZMod N := g.coeff 2
  set h₁ : ZMod N := g.coeff 1
  set h₀ : ZMod N := g.coeff 0
  have hh_perm : (qppPoly h₂ h₁ h₀).IsPermutation := hg_eq ▸ hinv.right
  have hdft_left : 𝓕 y k =
      ∑ m : ZMod N, stdAddChar (-(g.eval m * k)) * zadoffChu N u q m := by
    rw [dft_apply]
    refine Fintype.sum_equiv hinv.left.toEquiv _ _ fun m ↦ ?_
    simp only [y, smul_eq_mul, IsPermutation.toEquiv_apply, hinv.eval_eval_left]
  have hdft_right : star (𝓕 y k) =
      ∑ p : ZMod N, stdAddChar (g.eval p * k) * star (zadoffChu N u q p) := by
    rw [hdft_left, star_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [star_mul', star_stdAddChar_zmod, neg_neg, mul_comm]
  rw [hdft_right, hdft_left, Finset.sum_mul_sum]
  have hshift_p : (∑ m : ZMod N, ∑ p : ZMod N,
        (stdAddChar (-(g.eval m * k)) * zadoffChu N u q m) *
          (stdAddChar (g.eval p * k) * star (zadoffChu N u q p))) =
      ∑ m : ZMod N, ∑ v : ZMod N,
        stdAddChar ((g.eval v - h₀) * k) * star (zadoffChu N u q v) *
          stdAddChar ((((u : ZMod N) + 2 * k * h₂) * v) * m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    refine (Fintype.sum_equiv (Equiv.addLeft m) _ _ fun v ↦ ?_).symm
    simp only [Equiv.coe_addLeft]
    have hg_diff : g.eval (m + v) - g.eval m = g.eval v - h₀ + 2 * h₂ * v * m := by
      rw [hg_eq]
      simp only [eval_qppPoly]
      ring
    have hchar₁ : stdAddChar (-(g.eval m * k)) * stdAddChar (g.eval (m + v) * k) =
        stdAddChar ((g.eval v - h₀) * k) * stdAddChar ((2 * k * h₂ * v) * m) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      calc -(g.eval m * k) + g.eval (m + v) * k
          = (g.eval (m + v) - g.eval m) * k := by ring
        _ = (g.eval v - h₀ + 2 * h₂ * v * m) * k := by rw [hg_diff]
        _ = (g.eval v - h₀) * k + 2 * k * h₂ * v * m := by ring
    have hzc := zadoffChu_mul_star_add N u q m v
    have hchar₂ : stdAddChar ((2 * k * h₂ * v) * m) * stdAddChar ((u : ZMod N) * v * m) =
        stdAddChar ((((u : ZMod N) + 2 * k * h₂) * v) * m) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    exact (calc (stdAddChar (-(g.eval m * k)) * zadoffChu N u q m) *
          (stdAddChar (g.eval (m + v) * k) * star (zadoffChu N u q (m + v)))
        = (stdAddChar (-(g.eval m * k)) * stdAddChar (g.eval (m + v) * k)) *
            (zadoffChu N u q m * star (zadoffChu N u q (m + v))) := by ring
      _ = (stdAddChar ((g.eval v - h₀) * k) * stdAddChar ((2 * k * h₂ * v) * m)) *
            (star (zadoffChu N u q v) * stdAddChar ((u : ZMod N) * v * m)) := by rw [hchar₁, hzc]
      _ = stdAddChar ((g.eval v - h₀) * k) * star (zadoffChu N u q v) *
            (stdAddChar ((2 * k * h₂ * v) * m) * stdAddChar ((u : ZMod N) * v * m)) := by ring
      _ = stdAddChar ((g.eval v - h₀) * k) * star (zadoffChu N u q v) *
            stdAddChar ((((u : ZMod N) + 2 * k * h₂) * v) * m) := by rw [hchar₂]).symm
  rw [hshift_p, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hu_unit : IsUnit ((u : ZMod N) + 2 * k * h₂) :=
    isUnit_add_two_mul_of_isPermutation_qppPoly hh_perm hu k
  rw [Finset.sum_eq_single 0]
  · have hg0 : g.eval 0 = h₀ := by
      rw [hg_eq, eval_qppPoly]
      ring
    rw [hg0, sub_self, zero_mul, AddChar.map_zero_eq_one, zadoffChu_zero, star_one, mul_one,
      one_mul]
    simp
  · intro v _ hv
    have hne : ((u : ZMod N) + 2 * k * h₂) * v ≠ 0 :=
      (Units.mul_right_eq_zero hu_unit.unit).not.mpr hv
    have hsum0 : ∑ m : ZMod N, stdAddChar ((((u : ZMod N) + 2 * k * h₂) * v) * m) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N hne)
    rw [hsum0, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- Interleaving a coprime-root Zadoff-Chu sequence on `ZMod N` by a permutation polynomial whose
inverse is either a QPP or an LPP produces a CAZAC sequence. -/
theorem isCazac_zadoffChu_comp_of_inv_qpp_or_lpp {N : ℕ} [NeZero N] {u : ℤ}
    (hu : Int.gcd u N = 1) (q : ℤ) {f g : (ZMod N)[X]}
    (hinv : Polynomial.IsInversePermPoly f g)
    (hg : IsQuadraticPermPoly g ∨ IsLinearPermPoly g) :
    IsCazac (fun k : ZMod N ↦ zadoffChu N u q (f.eval k)) := by
  refine isCazac_zadoffChu_comp_of_inv_natDegree_le_two hu q hinv ?_
  rcases hg with hqpp | hlpp
  · exact hqpp.natDegree_eq.le
  · exact hlpp.natDegree_eq.le.trans (by decide)

/-- Interleaving a coprime-root Zadoff-Chu sequence on `ZMod N` by any inverse permutation
polynomial $g$ of a QPP $f$ produces a CAZAC sequence. -/
theorem isCazac_zadoffChu_comp_inv_of_isQuadraticPermPoly {N : ℕ} [NeZero N] {u : ℤ}
    (hu : Int.gcd u N = 1) (q : ℤ) {f g : (ZMod N)[X]}
    (hf : IsQuadraticPermPoly f) (hinv : Polynomial.IsInversePermPoly f g) :
    IsCazac (fun k : ZMod N ↦ zadoffChu N u q (g.eval k)) :=
  isCazac_zadoffChu_comp_of_inv_qpp_or_lpp hu q hinv.symm (Or.inl hf)

/-- Interleaving a coprime-root Zadoff-Chu sequence on `ZMod N` by the set-theoretic inverse
equivalence `hf.2.toEquiv.symm` of any QPP $f$ produces a CAZAC sequence. -/
theorem isCazac_zadoffChu_comp_toEquiv_symm_of_isQuadraticPermPoly {N : ℕ} [NeZero N] {u : ℤ}
    (hu : Int.gcd u N = 1) (q : ℤ) {f : (ZMod N)[X]} (hf : IsQuadraticPermPoly f) :
    IsCazac (fun k : ZMod N ↦ zadoffChu N u q (hf.2.toEquiv.symm k)) := by
  obtain ⟨g, hinv⟩ := Polynomial.exists_isPermutation_inverse hf.isPermutation
  have hfn : (fun k : ZMod N ↦ zadoffChu N u q (hf.2.toEquiv.symm k)) =
      fun k ↦ zadoffChu N u q (g.eval k) := by
    ext k
    rw [hinv.toEquiv_symm_eq k]
  rw [hfn]
  exact isCazac_zadoffChu_comp_inv_of_isQuadraticPermPoly hu q hf hinv

end Theorem2AndCorollary1

section Example1Witnesses

/-- First length-$32$ cubic permutation polynomial witness
$\pi(k) = 8 k^3 + 2 k^2 + k \pmod{32}$. -/
noncomputable def cppExample1A : (ZMod 32)[X] :=
  cppPoly 8 2 1 0

/-- Definitional formula for `ZMod.cppExample1A`. -/
theorem cppExample1A_def : cppExample1A = cppPoly 8 2 1 0 :=
  rfl

/-- Pointwise evaluation formula for `ZMod.cppExample1A`. -/
@[simp, grind =]
theorem eval_cppExample1A (k : ZMod 32) :
    cppExample1A.eval k = 8 * k ^ 3 + 2 * k ^ 2 + k := by
  simp [cppExample1A]

/-- `qppPoly 6 1 0` ($6 k^2 + k \pmod{32}$) is a quadratic permutation polynomial on `ZMod 32`. -/
theorem isQuadraticPermPoly_qppInv_six :
    IsQuadraticPermPoly (qppPoly (6 : ZMod 32) 1 0) := by
  have hcast : qppPoly (6 : ZMod 32) 1 0 = qppPoly ((6 : ℤ) : ZMod 32) (1 : ℤ) (0 : ℤ) := by
    norm_num
  rw [hcast, isQuadraticPermPoly_qppPoly_intCast_iff]
  refine ⟨by omega, isQPPCoeffMod_iff.mpr ⟨fun ⟨_, h4⟩ ↦ absurd (by decide : 4 ∣ 32) h4,
    fun _ ↦ ⟨by omega, ⟨3, rfl⟩⟩, fun p hp hp2 hp32 ↦ ?_⟩⟩
  have hp2_dvd : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 5 from hp32)
  exact absurd (Nat.le_of_dvd (by decide) hp2_dvd) (by omega)

/-- `qppPoly 22 17 0` ($22 k^2 + 17 k \pmod{32}$) is a quadratic permutation polynomial on
`ZMod 32`. -/
theorem isQuadraticPermPoly_qppInv_twentyTwo :
    IsQuadraticPermPoly (qppPoly (22 : ZMod 32) 17 0) := by
  have hcast : qppPoly (22 : ZMod 32) 17 0 = qppPoly ((22 : ℤ) : ZMod 32) (17 : ℤ) (0 : ℤ) := by
    norm_num
  rw [hcast, isQuadraticPermPoly_qppPoly_intCast_iff]
  refine ⟨by omega, isQPPCoeffMod_iff.mpr ⟨fun ⟨_, h4⟩ ↦ absurd (by decide : 4 ∣ 32) h4,
    fun _ ↦ ⟨by omega, ⟨11, rfl⟩⟩, fun p hp hp2 hp32 ↦ ?_⟩⟩
  have hp2_dvd : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 5 from hp32)
  exact absurd (Nat.le_of_dvd (by decide) hp2_dvd) (by omega)

/-- `qppPoly 6 1 0` ($6 k^2 + k \pmod{32}$) is an inverse permutation polynomial of
`ZMod.cppExample1A`. -/
theorem isInversePermPoly_cppExample1A_six :
    Polynomial.IsInversePermPoly cppExample1A (qppPoly (6 : ZMod 32) 1 0) := by
  rw [Polynomial.isInversePermPoly_iff_forall_eval_eval]
  have hcheck : ∀ k : ZMod 32,
      (6 : ZMod 32) * (8 * k ^ 3 + 2 * k ^ 2 + k) ^ 2 + (8 * k ^ 3 + 2 * k ^ 2 + k) = k := by
    decide
  intro k
  rw [eval_cppExample1A, eval_qppPoly, one_mul, add_zero]
  exact hcheck k

/-- `qppPoly 22 17 0` ($22 k^2 + 17 k \pmod{32}$) is a second QPP inverse of
`ZMod.cppExample1A`. -/
theorem isInversePermPoly_cppExample1A_twentyTwo :
    Polynomial.IsInversePermPoly cppExample1A (qppPoly (22 : ZMod 32) 17 0) := by
  rw [Polynomial.isInversePermPoly_iff_forall_eval_eval]
  have hcheck : ∀ k : ZMod 32,
      (22 : ZMod 32) * (8 * k ^ 3 + 2 * k ^ 2 + k) ^ 2 +
        17 * (8 * k ^ 3 + 2 * k ^ 2 + k) = k := by
    decide
  intro k
  rw [eval_cppExample1A, eval_qppPoly, add_zero]
  exact hcheck k

/-- `ZMod.cppExample1A` is a cubic permutation polynomial on `ZMod 32`. -/
theorem isCubicPermPoly_cppExample1A : IsCubicPermPoly cppExample1A := by
  rw [cppExample1A_def, isCubicPermPoly_cppPoly_iff]
  exact ⟨by decide, isInversePermPoly_cppExample1A_six.left⟩

/-- `ZMod.cppExample1A` is irreducible over degree at most $2$: no polynomial of natural degree at
most $2$ induces the same permutation on `ZMod 32`. -/
theorem not_exists_natDegree_le_two_eval_eq_cppExample1A :
    ¬ ∃ g : (ZMod 32)[X], g.natDegree ≤ 2 ∧ ∀ k : ZMod 32, g.eval k = cppExample1A.eval k := by
  rintro ⟨g, hg_deg, heq⟩
  have hg_eq := eq_qppPoly_of_natDegree_le_two hg_deg
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  rw [hg_eq] at h0 h1 h2 h3
  simp only [eval_qppPoly, eval_cppExample1A] at h0 h1 h2 h3
  have h48 : (48 : ZMod 32) = 0 := by linear_combination -(h3 - 3 * h2 + 3 * h1 - h0)
  exact absurd h48 (by decide)

/-- Interleaving any coprime-root Zadoff-Chu sequence of length $32$ by `ZMod.cppExample1A` yields
a CAZAC sequence. -/
theorem isCazac_zadoffChu_comp_cppExample1A {u : ℤ} (hu : Int.gcd u 32 = 1) (q : ℤ) :
    IsCazac (fun k : ZMod 32 ↦ zadoffChu 32 u q (cppExample1A.eval k)) :=
  isCazac_zadoffChu_comp_of_inv_qpp_or_lpp hu q isInversePermPoly_cppExample1A_six
    (Or.inl isQuadraticPermPoly_qppInv_six)

/-- Second length-$32$ cubic permutation polynomial witness
$\pi(k) = 2 k^3 + k \pmod{32}$. -/
noncomputable def cppExample1B : (ZMod 32)[X] :=
  cppPoly 2 0 1 0

/-- Definitional formula for `ZMod.cppExample1B`. -/
theorem cppExample1B_def : cppExample1B = cppPoly 2 0 1 0 :=
  rfl

/-- Pointwise evaluation formula for `ZMod.cppExample1B`. -/
@[simp, grind =]
theorem eval_cppExample1B (k : ZMod 32) :
    cppExample1B.eval k = 2 * k ^ 3 + k := by
  simp [cppExample1B]

/-- First CPP inverse $10 k^3 + 17 k \pmod{32}$ of `ZMod.cppExample1B`. -/
theorem isInversePermPoly_cppExample1B_ten_zero_seventeen :
    Polynomial.IsInversePermPoly cppExample1B (cppPoly (10 : ZMod 32) 0 17 0) := by
  rw [Polynomial.isInversePermPoly_iff_forall_eval_eval]
  have hcheck : ∀ k : ZMod 32,
      (10 : ZMod 32) * (2 * k ^ 3 + k) ^ 3 + 17 * (2 * k ^ 3 + k) = k := by
    decide
  intro k
  rw [eval_cppExample1B, eval_cppPoly, zero_mul, add_zero, add_zero]
  exact hcheck k

/-- Second CPP inverse $10 k^3 + 16 k^2 + k \pmod{32}$ of `ZMod.cppExample1B`. -/
theorem isInversePermPoly_cppExample1B_ten_sixteen_one :
    Polynomial.IsInversePermPoly cppExample1B (cppPoly (10 : ZMod 32) 16 1 0) := by
  rw [Polynomial.isInversePermPoly_iff_forall_eval_eval]
  have hcheck : ∀ k : ZMod 32,
      (10 : ZMod 32) * (2 * k ^ 3 + k) ^ 3 + 16 * (2 * k ^ 3 + k) ^ 2 + (2 * k ^ 3 + k) = k := by
    decide
  intro k
  rw [eval_cppExample1B, eval_cppPoly, one_mul, add_zero]
  exact hcheck k

/-- Third CPP inverse $26 k^3 + k \pmod{32}$ of `ZMod.cppExample1B`. -/
theorem isInversePermPoly_cppExample1B_twentySix_zero_one :
    Polynomial.IsInversePermPoly cppExample1B (cppPoly (26 : ZMod 32) 0 1 0) := by
  rw [Polynomial.isInversePermPoly_iff_forall_eval_eval]
  have hcheck : ∀ k : ZMod 32,
      (26 : ZMod 32) * (2 * k ^ 3 + k) ^ 3 + (2 * k ^ 3 + k) = k := by
    decide
  intro k
  rw [eval_cppExample1B, eval_cppPoly, zero_mul, add_zero, one_mul, add_zero]
  exact hcheck k

/-- Fourth CPP inverse $26 k^3 + 16 k^2 + 17 k \pmod{32}$ of `ZMod.cppExample1B`. -/
theorem isInversePermPoly_cppExample1B_twentySix_sixteen_seventeen :
    Polynomial.IsInversePermPoly cppExample1B (cppPoly (26 : ZMod 32) 16 17 0) := by
  rw [Polynomial.isInversePermPoly_iff_forall_eval_eval]
  have hcheck : ∀ k : ZMod 32,
      (26 : ZMod 32) * (2 * k ^ 3 + k) ^ 3 + 16 * (2 * k ^ 3 + k) ^ 2 +
        17 * (2 * k ^ 3 + k) = k := by
    decide
  intro k
  rw [eval_cppExample1B, eval_cppPoly, add_zero]
  exact hcheck k

/-- `ZMod.cppExample1B` and all four of its explicit cubic inverses are cubic permutation
polynomials on `ZMod 32`. -/
theorem isCubicPermPoly_cppExample1B : IsCubicPermPoly cppExample1B := by
  rw [cppExample1B_def, isCubicPermPoly_cppPoly_iff]
  exact ⟨by decide, isInversePermPoly_cppExample1B_ten_zero_seventeen.left⟩

/-- `cppPoly 10 0 17 0` is a cubic permutation polynomial on `ZMod 32`. -/
theorem isCubicPermPoly_cppInv_ten_zero_seventeen :
    IsCubicPermPoly (cppPoly (10 : ZMod 32) 0 17 0) :=
  isCubicPermPoly_cppPoly_iff.mpr
    ⟨by decide, isInversePermPoly_cppExample1B_ten_zero_seventeen.right⟩

/-- `cppPoly 10 16 1 0` is a cubic permutation polynomial on `ZMod 32`. -/
theorem isCubicPermPoly_cppInv_ten_sixteen_one :
    IsCubicPermPoly (cppPoly (10 : ZMod 32) 16 1 0) :=
  isCubicPermPoly_cppPoly_iff.mpr
    ⟨by decide, isInversePermPoly_cppExample1B_ten_sixteen_one.right⟩

/-- `cppPoly 26 0 1 0` is a cubic permutation polynomial on `ZMod 32`. -/
theorem isCubicPermPoly_cppInv_twentySix_zero_one :
    IsCubicPermPoly (cppPoly (26 : ZMod 32) 0 1 0) :=
  isCubicPermPoly_cppPoly_iff.mpr
    ⟨by decide, isInversePermPoly_cppExample1B_twentySix_zero_one.right⟩

/-- `cppPoly 26 16 17 0` is a cubic permutation polynomial on `ZMod 32`. -/
theorem isCubicPermPoly_cppInv_twentySix_sixteen_seventeen :
    IsCubicPermPoly (cppPoly (26 : ZMod 32) 16 17 0) :=
  isCubicPermPoly_cppPoly_iff.mpr
    ⟨by decide, isInversePermPoly_cppExample1B_twentySix_sixteen_seventeen.right⟩

/-- `ZMod.cppExample1B` is irreducible over degree at most $2$: no polynomial of natural degree at
most $2$ induces the same permutation on `ZMod 32`. -/
theorem not_exists_natDegree_le_two_eval_eq_cppExample1B :
    ¬ ∃ g : (ZMod 32)[X], g.natDegree ≤ 2 ∧ ∀ k : ZMod 32, g.eval k = cppExample1B.eval k := by
  rintro ⟨g, hg_deg, heq⟩
  have hg_eq := eq_qppPoly_of_natDegree_le_two hg_deg
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  rw [hg_eq] at h0 h1 h2 h3
  simp only [eval_qppPoly, eval_cppExample1B] at h0 h1 h2 h3
  have h12 : (12 : ZMod 32) = 0 := by linear_combination -(h3 - 3 * h2 + 3 * h1 - h0)
  exact absurd h12 (by decide)

/-- `ZMod.cppExample1B` ($2 k^3 + k \pmod{32}$) admits no inverse permutation polynomial of degree
at most $2$ (neither a QPP nor an LPP). -/
theorem not_exists_qpp_or_lpp_inverse_cppExample1B :
    ¬ ∃ g : (ZMod 32)[X], g.natDegree ≤ 2 ∧ Polynomial.IsInversePermPoly cppExample1B g := by
  rintro ⟨g, hg_deg, hinv⟩
  have hg_eq := eq_qppPoly_of_natDegree_le_two hg_deg
  have e0 := hinv.eval_eval_left 0
  have e1 := hinv.eval_eval_left 1
  have em1 := hinv.eval_eval_left (-1)
  have e2 := hinv.eval_eval_left 2
  rw [hg_eq] at e0 e1 em1 e2
  simp only [eval_cppExample1B, eval_qppPoly] at e0 e1 em1 e2
  have h4 : (4 : ZMod 32) = 0 := by
    linear_combination e2 - 3 * (e1 - em1) - e0 - 18 * (e1 + em1 - 2 * e0)
  exact absurd h4 (by decide)

private lemma mul_shift_sixteen_of_lt_thirtyTwo {D : ℤ} (hD1 : 1 ≤ D) (hD31 : D ≤ 31) :
    let t : ℤ := 16 / (Int.gcd D 16 : ℤ)
    ∃ s : ℤ, D * t = 16 * (2 * s + 1) := by
  set G : ℕ := Int.gcd D 16
  set t : ℤ := 16 / (G : ℤ)
  have hG16 : (G : ℤ) ∣ 16 := Int.gcd_dvd_right D 16
  have hGD : (G : ℤ) ∣ D := Int.gcd_dvd_left D 16
  have hGt : (G : ℤ) * t = 16 := Int.mul_ediv_cancel' hG16
  have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hGt; omega
  obtain ⟨m, hm⟩ : (16 : ℤ) ∣ D * t := by
    rw [← hGt]
    exact mul_dvd_mul_right hGD t
  have hm_odd : ¬ (2 : ℤ) ∣ m := by
    rintro ⟨s, rfl⟩
    have h32_Dt : (2 * (G : ℤ)) * t ∣ D * t := by
      rw [hm, show 2 * (G : ℤ) * t = 2 * ((G : ℤ) * t) by ring, hGt]
      exact ⟨s, by ring⟩
    have h2G_D : 2 * (G : ℤ) ∣ D := (mul_dvd_mul_iff_right ht0).mp h32_Dt
    have hG_nat : G ∣ 2 ^ 4 := Int.natCast_dvd_natCast.mp hG16
    obtain ⟨j, hj4, hGj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hG_nat
    rcases eq_or_lt_of_le hj4 with rfl | hjlt
    · rw [hGj] at h2G_D
      have h32_le : (32 : ℤ) ≤ D := Int.le_of_dvd (by omega) (by simpa using h2G_D)
      omega
    · have h2G_16 : 2 * (G : ℤ) ∣ 16 := by
        have hnat : 2 * G ∣ 16 := by
          rw [hGj, show 2 * 2 ^ j = 2 ^ (j + 1) by ring, show (16 : ℕ) = 2 ^ 4 by rfl]
          exact pow_dvd_pow 2 (by omega)
        exact_mod_cast hnat
      have h2G_gcd : 2 * G ∣ G :=
        Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h2G_D h2G_16)
      have hGpos : 0 < G := Nat.pos_of_ne_zero (Int.gcd_ne_zero_right (by decide))
      have := Nat.le_of_dvd hGpos h2G_gcd
      omega
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := Int.even_or_odd m
  · exact absurd ⟨s, by ring⟩ hm_odd
  · exact ⟨s, hm⟩

/-- Even without admitting a QPP or LPP inverse, interleaving any coprime-root Zadoff-Chu sequence
of length $32$ by `ZMod.cppExample1B` ($2 k^3 + k \pmod{32}$) produces a CAZAC sequence. -/
theorem isCazac_zadoffChu_comp_cppExample1B {u : ℤ} (hu : Int.gcd u 32 = 1) (q : ℤ) :
    IsCazac (fun k : ZMod 32 ↦ zadoffChu 32 u q (cppExample1B.eval k)) := by
  refine isCazac_iff.mpr ⟨(isConstantAmplitude_zadoffChu 32 u q).comp _, isZeroAutoCorr_iff.mpr ?_⟩
  have hu_odd : ∃ v : ℤ, u = 2 * v + 1 := by
    rcases Int.even_or_odd u with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · have h2 : 2 ∣ Int.gcd (v + v) 32 :=
        Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd ⟨v, by ring⟩ ⟨16, by norm_num⟩)
      rw [hu] at h2
      omega
    · exact ⟨v, rfl⟩
  obtain ⟨v, rfl⟩ := hu_odd
  intro d hd
  set D : ℤ := (d.val : ℤ)
  have hD_lt : d.val < 32 := ZMod.val_lt d
  have hD0 : d.val ≠ 0 := fun h0 ↦ hd (by rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero])
  obtain ⟨s, hDt⟩ := mul_shift_sixteen_of_lt_thirtyTwo (D := D) (by omega) (by omega)
  set t : ℤ := 16 / (Int.gcd D 16 : ℤ)
  let P : ℤ → ℤ := fun m ↦ 2 * m ^ 3 + m
  let E : ℤ → ℤ := fun m ↦ (2 * v + 1) * (P m + 2 * q) * P m
  let Φ : ZMod 32 → ℂ := fun k ↦
    zadoffChu 32 (2 * v + 1) q (cppExample1B.eval k) *
      star (zadoffChu 32 (2 * v + 1) q (cppExample1B.eval (k + d)))
  have hΦ_int : ∀ K : ℤ, Φ (K : ZMod 32) = twiddleHalf 32 (E K - E (K + D)) := by
    intro K
    dsimp only [Φ, E, P]
    have hd_cast : d = (D : ZMod 32) := by simp [D]
    have hkd : (K : ZMod 32) + d = ((K + D : ℤ) : ZMod 32) := by rw [hd_cast]; push_cast; rfl
    have he1 : cppExample1B.eval (K : ZMod 32) = ((2 * K ^ 3 + K : ℤ) : ZMod 32) := by
      rw [eval_cppExample1B]; push_cast; rfl
    have he2 : cppExample1B.eval ((K + D : ℤ) : ZMod 32) =
        ((2 * (K + D) ^ 3 + (K + D) : ℤ) : ZMod 32) := by
      rw [eval_cppExample1B]; push_cast; rfl
    rw [hkd, he1, he2, zadoffChu_intCast, zadoffChu_intCast, star_twiddleHalf, ← twiddleHalf_add]
    congr 1
    norm_num
    ring
  have hshift_sum : ∑ k : ZMod 32, Φ k = twiddleHalf 32 32 * ∑ k : ZMod 32, Φ k := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight (t : ZMod 32)) _ _ fun k ↦ ?_).symm
    change twiddleHalf 32 32 * Φ k = Φ (k + (t : ZMod 32))
    set K : ℤ := (k.val : ℤ)
    have hk : k = (K : ZMod 32) := by simp [K]
    have hkt : k + (t : ZMod 32) = ((K + t : ℤ) : ZMod 32) := by
      nth_rw 1 [hk]; push_cast; rfl
    nth_rw 1 [hk]
    rw [hkt, hΦ_int, hΦ_int, ← twiddleHalf_add]
    refine twiddleHalf_congr_mod ?_
    rw [Int.modEq_iff_dvd]
    let S3 : ℤ := 6 * K + 3 * D + 3 * t
    let S4 : ℤ := 12 * K ^ 2 + 12 * K * (D + t) + 4 * D ^ 2 + 6 * D * t + 4 * t ^ 2
    let S6 : ℤ := 6 * (5 * K ^ 4 + 10 * K ^ 3 * t + 10 * K ^ 2 * t ^ 2 + 5 * K * t ^ 3 + t ^ 4) +
      15 * D * (4 * K ^ 3 + 6 * K ^ 2 * t + 4 * K * t ^ 2 + t ^ 3) +
      20 * D ^ 2 * (3 * K ^ 2 + 3 * K * t + t ^ 2) + 15 * D ^ 3 * (2 * K + t) + 6 * D ^ 4
    let R : ℤ := -(2 * v + 1) * (S6 + S4 + q * S3)
    have hdiff : (E (K + t) - E (K + t + D)) - (E K - E (K + D)) =
        -2 * (2 * v + 1) * (D * t) + 4 * (D * t) * R := by
      dsimp only [E, P, R, S6, S4, S3]
      ring
    have hmod64 : (E (K + t) - E (K + t + D)) - (32 + (E K - E (K + D))) =
        (2 * (32 : ℕ) : ℤ) * ((2 * s + 1) * R - (2 * v * s + v + s + 1)) := by
      have hrew : (E (K + t) - E (K + t + D)) - (32 + (E K - E (K + D))) =
          ((E (K + t) - E (K + t + D)) - (E K - E (K + D))) - 32 := by ring
      rw [hrew, hdiff, hDt]
      push_cast
      ring
    exact ⟨(2 * s + 1) * R - (2 * v * s + v + s + 1), hmod64⟩
  have hne1 : twiddleHalf 32 32 ≠ 1 := by
    rw [Ne, twiddleHalf_eq_one_iff]
    omega
  have hzero : (1 - twiddleHalf 32 32) * ∑ k : ZMod 32, Φ k = 0 := by
    rw [sub_mul, one_mul, ← hshift_sum, sub_self]
  rw [periodicAutoCorr_eq_sum]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1.symm)

/-- Existence of a cubic permutation polynomial on `ZMod 32` that preserves the CAZAC property of
every coprime-root Zadoff-Chu sequence yet admits neither a QPP nor an LPP inverse, showing that
admitting an inverse of degree at most $2$ is sufficient but not necessary. -/
theorem exists_isCubicPermPoly_cazac_not_exists_qpp_or_lpp_inv :
    ∃ f : (ZMod 32)[X],
      IsCubicPermPoly f ∧
        (∀ u q : ℤ, Int.gcd u 32 = 1 →
          IsCazac (fun k : ZMod 32 ↦ zadoffChu 32 u q (f.eval k))) ∧
        ¬ ∃ g : (ZMod 32)[X],
          Polynomial.IsInversePermPoly f g ∧ (IsQuadraticPermPoly g ∨ IsLinearPermPoly g) := by
  refine ⟨cppExample1B, isCubicPermPoly_cppExample1B,
    fun u q hu ↦ isCazac_zadoffChu_comp_cppExample1B hu q, ?_⟩
  rintro ⟨g, hinv, hg⟩
  have hdeg : g.natDegree ≤ 2 :=
    ((isQuadraticPermPoly_or_isLinearPermPoly_iff (by decide)).mp hg).1
  exact not_exists_qpp_or_lpp_inverse_cppExample1B ⟨g, hdeg, hinv⟩

end Example1Witnesses

section TableIRegimes

/-- On `ZMod 3`, every cubic permutation polynomial interleaves any coprime-root Zadoff-Chu
sequence into a CAZAC sequence. -/
theorem forall_isCubicPermPoly_three_isCazac {u : ℤ} (hu : Int.gcd u 3 = 1) (q : ℤ)
    {f : (ZMod 3)[X]} (hf : IsCubicPermPoly f) :
    IsCazac (fun k : ZMod 3 ↦ zadoffChu 3 u q (f.eval k)) := by
  have hcube : ∀ k : ZMod 3, k ^ 3 = k := by decide
  have heval : ∀ k : ZMod 3,
      f.eval k = (qppPoly (f.coeff 2) (f.coeff 3 + f.coeff 1) (f.coeff 0)).eval k := by
    intro k
    nth_rw 1 [hf.eq_cppPoly]
    rw [eval_cppPoly, eval_qppPoly, hcube k]
    ring
  have hperm : (qppPoly (f.coeff 2) (f.coeff 3 + f.coeff 1) (f.coeff 0)).IsPermutation := by
    rw [Polynomial.isPermutation_iff]
    have hfn : (fun k : ZMod 3 ↦
        (qppPoly (f.coeff 2) (f.coeff 3 + f.coeff 1) (f.coeff 0)).eval k) =
        fun k ↦ f.eval k := funext fun k ↦ (heval k).symm
    rw [hfn]
    exact hf.isPermutation
  have hseq : (fun k : ZMod 3 ↦ zadoffChu 3 u q (f.eval k)) =
      fun k ↦ zadoffChu 3 u q
        ((qppPoly (f.coeff 2) (f.coeff 3 + f.coeff 1) (f.coeff 0)).eval k) := by
    ext k
    rw [heval k]
  rw [hseq]
  exact isCazac_zadoffChu_comp_qppPoly hu q hperm

/-- `cppPoly 1 1 2 0` ($k^3 + k^2 + 2 k \pmod 5$) is a cubic permutation polynomial on `ZMod 5`. -/
theorem isCubicPermPoly_cppPoly_five_good :
    IsCubicPermPoly (cppPoly (1 : ZMod 5) 1 2 0) := by
  rw [isCubicPermPoly_cppPoly_iff, Polynomial.isPermutation_iff_injective]
  refine ⟨by decide, ?_⟩
  have hinj : Function.Injective (fun k : ZMod 5 ↦ k ^ 3 + k ^ 2 + 2 * k) := by decide
  intro x y hxy
  apply hinj
  simpa only [eval_cppPoly, one_mul, add_zero] using hxy

/-- On `ZMod 5`, `cppPoly 1 1 2 0` ($k^3 + k^2 + 2 k \pmod 5$) interleaves every $q = 0$
coprime-root Zadoff-Chu sequence into a CAZAC sequence via odd-length central reflection
symmetry. -/
theorem isCazac_zadoffChu_comp_cppPoly_five_good {u : ℤ} (hu : Int.gcd u 5 = 1) :
    IsCazac (fun k : ZMod 5 ↦ zadoffChu 5 u 0 ((cppPoly (1 : ZMod 5) 1 2 0).eval k)) := by
  have hsym := zadoffChu_neg_one_sub_of_odd 5 ⟨2, by ring⟩ u 0
  have h40 : zadoffChu 5 u 0 4 = zadoffChu 5 u 0 0 := by
    have hneg : (-1 - 0 : ZMod 5) = 4 := by decide
    rwa [hneg] at hsym
  have hpt : ∀ k : ZMod 5,
      zadoffChu 5 u 0 ((cppPoly (1 : ZMod 5) 1 2 0).eval k) = zadoffChu 5 u 0 (k + (-1)) := by
    intro k
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
      revert k
      decide
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · rw [eval_cppPoly]
      have e1 : (1 : ZMod 5) * 0 ^ 3 + 1 * 0 ^ 2 + 2 * 0 + 0 = 0 := by decide
      have e2 : (0 : ZMod 5) + -1 = 4 := by decide
      rw [e1, e2, h40]
    · rw [eval_cppPoly]
      have e1 : (1 : ZMod 5) * 1 ^ 3 + 1 * 1 ^ 2 + 2 * 1 + 0 = 4 := by decide
      have e2 : (1 : ZMod 5) + -1 = 0 := by decide
      rw [e1, e2, h40]
    · rw [eval_cppPoly]
      congr 1
    · rw [eval_cppPoly]
      congr 1
    · rw [eval_cppPoly]
      congr 1
  have hfn : (fun k : ZMod 5 ↦ zadoffChu 5 u 0 ((cppPoly (1 : ZMod 5) 1 2 0).eval k)) =
      fun k ↦ zadoffChu 5 u 0 (k + (-1)) := funext hpt
  rw [hfn]
  exact (isCazac_zadoffChu hu 0).comp_add_right (-1)

/-- `cppPoly 1 0 0 0` ($k^3 \pmod 5$) is a cubic permutation polynomial on `ZMod 5`. -/
theorem isCubicPermPoly_cppPoly_five_X_cube :
    IsCubicPermPoly (cppPoly (1 : ZMod 5) 0 0 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [isCubicPermPoly_cppPoly_iff]
  refine ⟨by decide, ?_⟩
  have hX3 : cppPoly (1 : ZMod 5) 0 0 0 = (X ^ 3 : (ZMod 5)[X]) := by
    simp [cppPoly_def]
  rw [hX3, FiniteField.isPermutation_X_pow_iff (by decide)]
  rw [Nat.card_zmod]
  decide

private lemma sum_zmod_five (g : ZMod 5 → ℂ) :
    ∑ k : ZMod 5, g k = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- Interleaving the canonical length-$5$ Zadoff-Chu sequence `zadoffChu 5 1 0` by the cubic
permutation polynomial `cppPoly 1 0 0 0` ($k^3 \pmod 5$) fails to be CAZAC. -/
theorem not_isCazac_zadoffChu_comp_cppPoly_five_X_cube :
    ¬ IsCazac (fun k : ZMod 5 ↦ zadoffChu 5 1 0 ((cppPoly (1 : ZMod 5) 0 0 0).eval k)) := by
  let y : ZMod 5 → ℂ := fun k ↦ zadoffChu 5 1 0 ((cppPoly (1 : ZMod 5) 0 0 0).eval k)
  intro (hcazac : IsCazac y)
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have hcorr := isZeroAutoCorr_iff.mp hcazac.isZeroAutoCorr 1 h10
  rw [periodicAutoCorr_eq_sum, sum_zmod_five] at hcorr
  let ζ : ℂ := twiddle 5 1
  have htw : ∀ m : ℤ, twiddle 5 m = twiddle 5 (m % 5) := fun m ↦
    twiddle_congr_mod (Int.mod_modEq m 5).symm
  have hpow2 : twiddle 5 2 = ζ ^ 2 := by
    dsimp only [ζ]; rw [sq, ← twiddle_add]; rfl
  have hpow3 : twiddle 5 3 = ζ ^ 3 := by
    rw [show (3 : ℤ) = 2 + 1 by rfl, twiddle_add, hpow2]; dsimp only [ζ]; ring
  have hpow4 : twiddle 5 4 = ζ ^ 4 := by
    rw [show (4 : ℤ) = 2 + 2 by rfl, twiddle_add, hpow2]; ring
  have hy0 : y 0 = 1 := by
    dsimp only [y]; rw [eval_cppPoly]; simp
  have hy1 : y 1 = ζ := by
    dsimp only [y]
    have e : (cppPoly (1 : ZMod 5) 0 0 0).eval 1 = ((1 : ℤ) : ZMod 5) := by
      rw [eval_cppPoly]; decide
    rw [e, zadoffChu_intCast]
    simpa [ζ] using (twiddleHalf_two_mul 5 1)
  have hy2 : y 2 = ζ := by
    dsimp only [y]
    have e : (cppPoly (1 : ZMod 5) 0 0 0).eval 2 = ((3 : ℤ) : ZMod 5) := by
      rw [eval_cppPoly]; decide
    rw [e, zadoffChu_intCast, show (1 : ℤ) * (3 + (5 % 2 : ℕ) + 2 * 0) * 3 = 2 * 6 by norm_num,
      twiddleHalf_two_mul, htw 6]
    rfl
  have hy3 : y 3 = ζ ^ 3 := by
    dsimp only [y]
    have e : (cppPoly (1 : ZMod 5) 0 0 0).eval 3 = ((2 : ℤ) : ZMod 5) := by
      rw [eval_cppPoly]; decide
    rw [e, zadoffChu_intCast, show (1 : ℤ) * (2 + (5 % 2 : ℕ) + 2 * 0) * 2 = 2 * 3 by norm_num,
      twiddleHalf_two_mul, hpow3]
  have hy4 : y 4 = 1 := by
    dsimp only [y]
    have e : (cppPoly (1 : ZMod 5) 0 0 0).eval 4 = ((4 : ℤ) : ZMod 5) := by
      rw [eval_cppPoly]; decide
    rw [e, zadoffChu_intCast, show (1 : ℤ) * (4 + (5 % 2 : ℕ) + 2 * 0) * 4 = 2 * 10 by norm_num,
      twiddleHalf_two_mul, htw 10]
    exact twiddle_zero 5
  have hsζ : star ζ = ζ ^ 4 := by
    dsimp only [ζ]
    rw [star_twiddle, htw (-1), show (-1 : ℤ) % 5 = 4 by norm_num, hpow4]
  have hsζ3 : star (ζ ^ 3) = ζ ^ 2 := by
    rw [← hpow3, star_twiddle, htw (-3), show (-3 : ℤ) % 5 = 2 by norm_num, hpow2]
  change y 0 * star (y (0 + 1)) + y 1 * star (y (1 + 1)) +
      y 2 * star (y (2 + 1)) + y 3 * star (y (3 + 1)) +
      y 4 * star (y (4 + 1)) = 0 at hcorr
  rw [show (0 + 1 : ZMod 5) = 1 by decide, show (1 + 1 : ZMod 5) = 2 by decide,
    show (2 + 1 : ZMod 5) = 3 by decide, show (3 + 1 : ZMod 5) = 4 by decide,
    show (4 + 1 : ZMod 5) = 0 by decide,
    hy0, hy1, hy2, hy3, hy4, hsζ, hsζ3, star_one] at hcorr
  have hζ5 : ζ ^ 5 = 1 := by
    have : ζ ^ 5 = twiddle 5 5 := by
      rw [show (5 : ℤ) = 4 + 1 by rfl, twiddle_add, hpow4]; rfl
    rw [this, (twiddle_eq_one_iff 5 5).mpr (dvd_refl _)]
  have hsum5 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have h1 : (1 - ζ) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 1 - ζ ^ 5 := by ring
    rw [hζ5, sub_self] at h1
    have hζ_ne1 : ζ ≠ 1 := by
      dsimp only [ζ]
      rw [Ne, twiddle_eq_one_iff]
      omega
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hζ_ne1.symm)
  have hfac : (1 - ζ) * (1 - ζ ^ 2) = 0 := by
    linear_combination hcorr - hζ5 - hsum5
  have hζ_ne1 : ζ ≠ 1 := by
    dsimp only [ζ]; rw [Ne, twiddle_eq_one_iff]; omega
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := by
    rw [← hpow2, Ne, twiddle_eq_one_iff]; omega
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hζ_ne1 (sub_eq_zero.mp h1).symm
  · exact hζ2_ne1 (sub_eq_zero.mp h2).symm

/-- Mixed cubic permutation polynomial regime at $N = 5$: there exist both a cubic permutation
polynomial on `ZMod 5` that preserves the CAZAC property of `zadoffChu 5 1 0` and a cubic
permutation polynomial on `ZMod 5` that breaks it. -/
theorem exists_good_and_bad_isCubicPermPoly_five :
    (∃ f : (ZMod 5)[X], IsCubicPermPoly f ∧
      IsCazac (fun k : ZMod 5 ↦ zadoffChu 5 1 0 (f.eval k))) ∧
    (∃ g : (ZMod 5)[X], IsCubicPermPoly g ∧
      ¬ IsCazac (fun k : ZMod 5 ↦ zadoffChu 5 1 0 (g.eval k))) :=
  ⟨⟨cppPoly 1 1 2 0, isCubicPermPoly_cppPoly_five_good,
    isCazac_zadoffChu_comp_cppPoly_five_good (by decide)⟩,
   ⟨cppPoly 1 0 0 0, isCubicPermPoly_cppPoly_five_X_cube,
    not_isCazac_zadoffChu_comp_cppPoly_five_X_cube⟩⟩

end TableIRegimes

end ZMod
