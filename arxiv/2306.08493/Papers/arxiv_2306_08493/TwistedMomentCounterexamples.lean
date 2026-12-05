module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_08493.TwistedMomentDecomposition

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Counterexamples, Hypothesis Sharpness, and Concrete Witnesses over $\mathbb{F}_3[T]$

Explicit counterexamples, sharpness proofs, and intended-domain non-vacuity witnesses under
standard Lean axioms for the single-twist and two-twist central second moments of primitive
Dirichlet $L$-functions over $\mathbb{F}_3[T]$ (`(ZMod 3)[X]`, odd field cardinality $q = 3$).

Evaluating the explicit deterministic error bounds of
`Papers.arxiv_2306_08493.TwistedMomentDecomposition` along $R_m = X^{2 m + 5} (X + 1)$
($\deg(R_m) = 2 m + 6$, $\omega(R_m) = 2$, $\phi(R_m) / |R_m| = 4 / 9$,
$\phi^*(R_m) = 4 \cdot 3^{2 m + 3}$), we refute the unrepaired main terms of Theorems 1.6 and 1.7,
prove necessity of `IsCoprime R H`, `IsCoprime R (H * K)`, and `IsCoprime H K` (or cancelling
`monicGcd H K`), refute the pure diagonal error bound across the full degree range via modular
inversion, and exhibit a composite non-squarefree joint witness $R = X^{18} (X + 1)^2$.

## Main declarations

* `Papers.arxiv_2306_08493.not_exists_onetwist_unrepaired_of_coprime_two_le_omega`,
  `Papers.arxiv_2306_08493.not_exists_onetwist_unrepaired`,
  `Papers.arxiv_2306_08493.not_exists_twotwist_unrepaired_of_coprime_two_le_omega`,
  `Papers.arxiv_2306_08493.not_exists_twotwist_unrepaired`.
* `Papers.arxiv_2306_08493.not_exists_onetwist_without_isCoprime`,
  `Papers.arxiv_2306_08493.not_exists_twotwist_without_isCoprime`,
  `Papers.arxiv_2306_08493.not_exists_twotwist_without_gcd_cancel`.
* `Papers.arxiv_2306_08493.not_exists_onetwist_diag_error_full_range`,
  `Papers.arxiv_2306_08493.not_exists_twotwist_diag_error_full_range`,
  `Papers.arxiv_2306_08493.zmod3_twisted_moment_witness`.

## Source correspondence

* `main.tex`, Section 1 (Theorems 1.6–1.7, lines 152–167),
  Section 4 (lines 438–490), and Section 5 (lines 492–548).

## Formalization Notes

* Formalizes `(ZMod 3)[X]` counterexamples witnessing each discrepancy in Theorems 1.6 and 1.7 of
  `arXiv:2306.08493v1` (lines 152–167, 459–487, and 514–545): main-term exponents and degrees,
  coprimality with $R$, common-twist cancellation, and off-diagonal error activity near $\deg(R)$.
-/

public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Arithmetic of the Explicit $\mathbb{F}_3[T]$ Modulus Family and Twists -/

section ZMod3Family

private theorem three_eq_zero_zmod3X : (3 : (ZMod 3)[X]) = 0 := by
  rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 by decide, C_0]

private theorem irreducible_of_natDegree_eq_one {Fq : Type*} [Field Fq] {P : Fq[X]}
    (hd : P.natDegree = 1) : Irreducible P := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hd
  exact irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hP0, hd, Nat.cast_one])

private theorem monic_X_add_one : (X + 1 : (ZMod 3)[X]).Monic := by
  simpa using monic_X_add_C (1 : ZMod 3)

private theorem natDegree_X_add_one : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by simp

private theorem irreducible_X_add_one : Irreducible (X + 1 : (ZMod 3)[X]) :=
  irreducible_of_natDegree_eq_one natDegree_X_add_one

private theorem irreducible_counterexampleH : Irreducible counterexampleH :=
  irreducible_of_natDegree_eq_one natDegree_counterexampleH

private theorem isCoprime_X_X_add_one : IsCoprime (X : (ZMod 3)[X]) (X + 1) := ⟨-1, 1, by ring⟩

private theorem isCoprime_X_counterexampleH : IsCoprime (X : (ZMod 3)[X]) counterexampleH := by
  rw [counterexampleH_def]; exact ⟨1, -1, by ring⟩

private theorem isCoprime_X_add_one_counterexampleH :
    IsCoprime (X + 1 : (ZMod 3)[X]) counterexampleH := by
  rw [counterexampleH_def]; refine ⟨2, -2, ?_⟩
  linear_combination three_eq_zero_zmod3X

private noncomputable def counterexampleK : (ZMod 3)[X] := X ^ 2 + 1

private theorem monic_counterexampleK : counterexampleK.Monic := by
  dsimp only [counterexampleK]; simpa using monic_X_pow_add_C (1 : ZMod 3) (by decide : 2 ≠ 0)

private theorem natDegree_counterexampleK : counterexampleK.natDegree = 2 := by
  dsimp only [counterexampleK]; simp

private theorem polyNorm_counterexampleK : Polynomial.polyNorm counterexampleK = 9 := by
  rw [monic_counterexampleK.polyNorm, natDegree_counterexampleK, Nat.card_zmod]; norm_num

private theorem eval_counterexampleK_ne_zero (c : ZMod 3) :
    Polynomial.eval c counterexampleK ≠ 0 := by
  dsimp only [counterexampleK]; simp only [eval_add, eval_pow, eval_X, eval_one]; revert c; decide

private theorem irreducible_counterexampleK : Irreducible counterexampleK := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_counterexampleK] at hdeg; omega
  · have ha0 : a ≠ 0 := fun h0 ↦ monic_counterexampleK.ne_zero (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ monic_counterexampleK.ne_zero (by rw [hab, h0, mul_zero])
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, natDegree_counterexampleK]
    by_cases ha_deg0 : a.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg0] at ha0 ⊢
      exact Or.inl ((IsUnit.mk0 _ (C_ne_zero.mp ha0)).map C)
    · by_cases hb_deg0 : b.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg0] at hb0 ⊢
        exact Or.inr ((IsUnit.mk0 _ (C_ne_zero.mp hb0)).map C)
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.coeff 1 ≠ 0 := ha1 ▸ Polynomial.leadingCoeff_ne_zero.mpr ha0
        let r : ZMod 3 := -a.coeff 0 * (a.coeff 1)⁻¹
        have ha_eq : a = C (a.coeff 1) * X + C (a.coeff 0) := by
          ext (_ | _ | k) <;> simp [Polynomial.coeff_eq_zero_of_natDegree_lt, ha1]
        have heval_a : Polynomial.eval r a = 0 := by
          rw [ha_eq, eval_add, eval_mul, eval_C, eval_X, eval_C]
          calc a.coeff 1 * (-a.coeff 0 * (a.coeff 1)⁻¹) + a.coeff 0
            _ = -(a.coeff 1 * (a.coeff 1)⁻¹) * a.coeff 0 + a.coeff 0 := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hlc]; ring
        exact eval_counterexampleK_ne_zero r (by rw [hab, eval_mul, heval_a, zero_mul])

private theorem isCoprime_of_natDegree_one_counterexampleK {P : (ZMod 3)[X]}
    (hdeg : P.natDegree = 1) : IsCoprime P counterexampleK := by
  refine (Irreducible.coprime_iff_not_dvd irreducible_counterexampleK).mpr (fun hdvd ↦ ?_) |>.symm
  have hle := Polynomial.natDegree_le_of_dvd hdvd (fun h0 ↦ by simp [h0] at hdeg)
  rw [natDegree_counterexampleK, hdeg] at hle; omega

private theorem isCoprime_X_counterexampleK : IsCoprime (X : (ZMod 3)[X]) counterexampleK :=
  isCoprime_of_natDegree_one_counterexampleK natDegree_X

private theorem isCoprime_X_add_one_counterexampleK :
    IsCoprime (X + 1 : (ZMod 3)[X]) counterexampleK :=
  isCoprime_of_natDegree_one_counterexampleK natDegree_X_add_one

private theorem isCoprime_counterexampleH_counterexampleK :
    IsCoprime counterexampleH counterexampleK :=
  isCoprime_of_natDegree_one_counterexampleK natDegree_counterexampleH

private noncomputable def familyR (m : ℕ) : (ZMod 3)[X] := X ^ (2 * m + 5) * (X + 1)

private theorem monic_familyR (m : ℕ) : (familyR m).Monic :=
  (monic_X.pow (2 * m + 5)).mul monic_X_add_one

private theorem natDegree_familyR (m : ℕ) : (familyR m).natDegree = 2 * m + 6 := by
  dsimp only [familyR]
  rw [(monic_X.pow (2 * m + 5)).natDegree_mul monic_X_add_one, natDegree_X_pow, natDegree_X_add_one]

private theorem polyNorm_familyR (m : ℕ) : Polynomial.polyNorm (familyR m) = 3 ^ (2 * m + 6) := by
  rw [(monic_familyR m).polyNorm, natDegree_familyR, Nat.card_zmod]

private theorem polyTotient_familyR (m : ℕ) :
    Polynomial.polyTotient (familyR m) = 4 * 3 ^ (2 * m + 4) := by
  dsimp only [familyR]
  rw [Polynomial.polyTotient_mul_of_isCoprime isCoprime_X_X_add_one.pow_left,
    Polynomial.polyTotient_prime_pow irreducible_X (by omega),
    Polynomial.polyTotient_irreducible irreducible_X_add_one,
    Polynomial.polyNorm_X, monic_X_add_one.polyNorm, natDegree_X_add_one, Nat.card_zmod,
    show 2 * m + 5 - 1 = 2 * m + 4 by omega,
    show (3 : ℕ) ^ (2 * m + 5) = 3 * 3 ^ (2 * m + 4) by
      rw [show 2 * m + 5 = (2 * m + 4) + 1 by omega, pow_succ']]
  omega

private theorem polyTotient_div_polyNorm_familyR (m : ℕ) :
    (Polynomial.polyTotient (familyR m) : ℝ) / (Polynomial.polyNorm (familyR m) : ℝ) = 4 / 9 := by
  have hnum : (Polynomial.polyTotient (familyR m) : ℝ) = 4 * (3 : ℝ) ^ (2 * m + 4) := by
    rw [polyTotient_familyR, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  have hden : (Polynomial.polyNorm (familyR m) : ℝ) = 9 * (3 : ℝ) ^ (2 * m + 4) := by
    rw [polyNorm_familyR, show 2 * m + 6 = 2 + (2 * m + 4) by omega, pow_add, Nat.cast_mul,
      Nat.cast_pow]; norm_num
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (2 * m + 4) := by positivity
  rw [hnum, hden]; field_simp [hpos.ne']

private theorem polyOmega_familyR (m : ℕ) : polyOmega (familyR m) = 2 := by
  dsimp only [familyR]
  rw [polyOmega_mul_of_isCoprime (pow_ne_zero _ X_ne_zero) monic_X_add_one.ne_zero
      isCoprime_X_X_add_one.pow_left,
    polyOmega_prime_pow irreducible_X (by omega), polyOmega_of_irreducible irreducible_X_add_one]

private theorem polyPrimitiveTotient_familyR (m : ℕ) :
    polyPrimitiveTotient (familyR m) = 4 * 3 ^ (2 * m + 3) := by
  have hXp1 := polyPrimitiveTotient_prime_pow monic_X_add_one irreducible_X_add_one (k := 1) le_rfl
  rw [pow_one, ite_eq_left rfl, monic_X_add_one.polyNorm, natDegree_X_add_one, Nat.card_zmod]
    at hXp1
  dsimp only [familyR]
  rw [polyPrimitiveTotient_mul_of_isCoprime (monic_X.pow _) monic_X_add_one
      isCoprime_X_X_add_one.pow_left,
    polyPrimitiveTotient_prime_pow monic_X irreducible_X (by omega),
    ite_eq_right (by omega : 2 * m + 5 ≠ 1), hXp1, Polynomial.polyNorm_X, Nat.card_zmod,
    show 2 * m + 5 - 2 = 2 * m + 3 by omega]; ring

private theorem polyPrimitiveTotient_familyR_pos (m : ℕ) :
    0 < polyPrimitiveTotient (familyR m) := by rw [polyPrimitiveTotient_familyR]; positivity

private theorem isCoprime_familyR_counterexampleH (m : ℕ) :
    IsCoprime (familyR m) counterexampleH :=
  IsCoprime.mul_left isCoprime_X_counterexampleH.pow_left isCoprime_X_add_one_counterexampleH

private theorem isCoprime_familyR_counterexampleK (m : ℕ) :
    IsCoprime (familyR m) counterexampleK :=
  IsCoprime.mul_left isCoprime_X_counterexampleK.pow_left isCoprime_X_add_one_counterexampleK

private theorem two_mul_add_six_le_three_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m + 6 ≤ 3 ^ m := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
  induction d with
  | zero => norm_num
  | succ k ih => rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']; omega

private theorem familyR_offDiag_ratio_le_one {m : ℕ} (hm : 3 ≤ m) :
    (2 : ℝ) ^ polyOmega (familyR m) * (Polynomial.polyNorm (familyR m) : ℝ) ^ ((1 : ℝ) / 2) *
        ((familyR m).natDegree : ℝ) / (polyPrimitiveTotient (familyR m) : ℝ) ≤ 1 := by
  have hhalf : ((3 ^ (2 * m + 6) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = (3 : ℝ) ^ (m + 3) := by
    rw [show 2 * m + 6 = 2 * (m + 3) by omega, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show ((2 * (m + 3) : ℕ) : ℝ) * ((1 : ℝ) / 2) = ((m + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hden : (polyPrimitiveTotient (familyR m) : ℝ) =
      4 * ((3 : ℝ) ^ (m + 3) * (3 : ℝ) ^ m) := by
    rw [polyPrimitiveTotient_familyR, show 2 * m + 3 = (m + 3) + m by omega, pow_add,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [polyOmega_familyR, polyNorm_familyR, hhalf, natDegree_familyR, hden,
    div_le_one (by positivity)]
  have hle_r : ((2 * m + 6 : ℕ) : ℝ) ≤ (3 : ℝ) ^ m := by
    exact_mod_cast two_mul_add_six_le_three_pow hm
  nlinarith [show (0 : ℝ) < (3 : ℝ) ^ (m + 3) by positivity]

private theorem norm_twistedSecondMomentTwo_familyR_sub_le {m : ℕ} (hm : 3 ≤ m)
    {H K : (ZMod 3)[X]} (hH : H.Monic) (hK : K.Monic) (hcopR : IsCoprime (familyR m) (H * K))
    (hcopHK : IsCoprime H K) (hdeg : H.natDegree + K.natDegree < (familyR m).natDegree) :
    ‖twistedSecondMomentTwo (familyR m) H K -
        ((((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)) * (4 / 9) *
          ((2 * (m : ℝ) + 6) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
      150 + 75 * (Polynomial.polyNorm (H * K) : ℝ) := by
  have hb := norm_twistedSecondMomentTwo_sub_le_explicit (monic_familyR m) hH hK
    (polyPrimitiveTotient_familyR_pos m) hcopR hcopHK hdeg
  have hd_cast : ((2 * m + 6 : ℕ) : ℝ) = 2 * (m : ℝ) + 6 := by push_cast; ring
  rw [polyTotient_div_polyNorm_familyR, natDegree_familyR, hd_cast, polyOmega_familyR,
    Nat.cast_ofNat] at hb
  have hHK_inv : (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast Polynomial.one_le_polyNorm (hH.mul hK).ne_zero) (by norm_num)
  have hlog4 : Real.log ((2 : ℝ) + 2) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); norm_num at h ⊢; exact h
  have hterm1 : 50 * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
      Real.log ((2 : ℝ) + 2) ≤ 150 := by
    have hmul := mul_le_mul hHK_inv hlog4 (Real.log_nonneg (by norm_num)) zero_le_one; linarith
  have hR_inv : (Polynomial.polyNorm (familyR m) : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast Polynomial.one_le_polyNorm (monic_familyR m).ne_zero) (by norm_num)
  have hterm2 : 2 * (2 : ℝ) ^ 2 * (Polynomial.polyNorm (H * K) : ℝ) *
      (Polynomial.polyNorm (familyR m) : ℝ) ^ (-(1 : ℝ) / 2) ≤
      8 * (Polynomial.polyNorm (H * K) : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Polynomial.polyNorm (H * K))]
  have hrat := familyR_offDiag_ratio_le_one hm
  rw [polyOmega_familyR, natDegree_familyR, hd_cast] at hrat
  have hterm3 : 67 * ((2 : ℝ) ^ 2 * (Polynomial.polyNorm (familyR m) : ℝ) ^ ((1 : ℝ) / 2) *
      (2 * (m : ℝ) + 6) / (polyPrimitiveTotient (familyR m) : ℝ)) *
      (Polynomial.polyNorm (H * K) : ℝ) ≤ 67 * (Polynomial.polyNorm (H * K) : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hrat
      (Nat.cast_nonneg (α := ℝ) (Polynomial.polyNorm (H * K)))]
  exact hb.trans ((add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq (by ring))

private theorem norm_twistedSecondMomentOne_familyR_sub_le {m : ℕ} (hm : 3 ≤ m)
    {H : (ZMod 3)[X]} (hH : H.Monic) (hcopR : IsCoprime (familyR m) H)
    (hdeg : H.natDegree < (familyR m).natDegree) :
    ‖twistedSecondMomentOne (familyR m) H -
        ((((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)) * (4 / 9) *
          ((2 * (m : ℝ) + 6) - (H.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
      150 + 75 * (Polynomial.polyNorm H : ℝ) := by
  rw [twistedSecondMomentOne_eq_two]
  simpa only [mul_one, natDegree_one, Nat.cast_zero, sub_zero] using
    norm_twistedSecondMomentTwo_familyR_sub_le hm hH monic_one
      (by simpa only [mul_one] using hcopR) isCoprime_one_right
      (by simpa only [natDegree_one, add_zero] using hdeg)

private theorem abs_sub_le_of_norm_sub_le {z : ℂ} {a b E₁ E₂ : ℝ}
    (h₁ : ‖z - (a : ℂ)‖ ≤ E₁) (h₂ : ‖z - (b : ℂ)‖ ≤ E₂) : |b - a| ≤ E₁ + E₂ := by
  have heq : ((b - a : ℝ) : ℂ) = (z - (a : ℂ)) - (z - (b : ℂ)) := by push_cast; ring
  have htri := heq ▸ norm_sub_le (z - (a : ℂ)) (z - (b : ℂ))
  rw [Complex.norm_real, Real.norm_eq_abs] at htri; linarith

private theorem sub_le_norm_of_norm_sub_le {z : ℂ} {a E : ℝ} (ha : 0 ≤ a)
    (h : ‖z - (a : ℂ)‖ ≤ E) : a - E ≤ ‖z‖ := by
  have h1 := (norm_sub_norm_le (a : ℂ) z).trans (norm_sub_rev (a : ℂ) z ▸ h)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at h1; linarith

private theorem norm_le_add_of_norm_sub_le {z : ℂ} {a E : ℝ} (ha : 0 ≤ a)
    (h : ‖z - (a : ℂ)‖ ≤ E) : ‖z‖ ≤ E + a := by
  have h1 := (norm_sub_norm_le z (a : ℂ)).trans h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at h1; linarith

private theorem add_one_le_nat_max_ceil (k₀ : ℕ) (x : ℝ) :
    x + 1 ≤ ((max k₀ (⌈x⌉₊ + 1) : ℕ) : ℝ) := by
  have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have h2 : ((⌈x⌉₊ + 1 : ℕ) : ℝ) ≤ ((max k₀ (⌈x⌉₊ + 1) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right k₀ _
  rw [Nat.cast_add, Nat.cast_one] at h2; linarith

end ZMod3Family

/-! ### 2. Refutation of the Unrepaired Theorems 1.6 and 1.7 -/

section UnrepairedMainTermCounterexamples

private theorem le_rpow_of_sq_le {a b e : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ (e * 2)) :
    a ≤ b ^ e := by
  have hsq : (b ^ e) ^ 2 = b ^ (e * 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  nlinarith [Real.rpow_nonneg hb e]

/-- **Counterexample over `(ZMod 3)[X]` to unrepaired Theorem 1.6** (even with `IsCoprime R H` and
`2 ≤ polyOmega R`). -/
theorem not_exists_onetwist_unrepaired_of_coprime_two_le_omega :
    ¬ ∃ C : ℝ, ∀ R H : (ZMod 3)[X],
      R.Monic → H.Monic → IsCoprime R H → 2 ≤ polyOmega R → H.natDegree < R.natDegree →
        ‖twistedSecondMomentOne R H -
            (((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) *
              ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
              ((H * R).natDegree : ℝ) : ℝ) : ℂ)‖ ≤
          C * ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) * Real.log (polyOmega R : ℝ)) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 0 (C * ((3 : ℝ) ^ ((1 : ℝ) / 2) * Real.log 2))
  let m : ℕ := max 3 (⌈(9 / 4 : ℝ) * (B + 375)⌉₊ + 1)
  have hdeg : counterexampleH.natDegree < (familyR m).natDegree := by
    rw [natDegree_counterexampleH, natDegree_familyR]; omega
  have hunrep := hC (familyR m) counterexampleH (monic_familyR m) monic_counterexampleH
    (isCoprime_familyR_counterexampleH m) (by rw [polyOmega_familyR]) hdeg
  have hrep := norm_twistedSecondMomentOne_familyR_sub_le (le_max_left 3 _) monic_counterexampleH
    (isCoprime_familyR_counterexampleH m) hdeg
  have hmul_deg : ((counterexampleH * familyR m).natDegree : ℝ) = 2 * (m : ℝ) + 7 := by
    rw [monic_counterexampleH.natDegree_mul (monic_familyR m), natDegree_counterexampleH,
      natDegree_familyR]; push_cast; ring
  rw [polyNorm_counterexampleH, Nat.cast_ofNat, polyTotient_div_polyNorm_familyR, hmul_deg,
    polyOmega_familyR, Nat.cast_ofNat] at hunrep
  rw [polyNorm_counterexampleH, Nat.cast_ofNat, natDegree_counterexampleH, Nat.cast_one] at hrep
  have hdiff := abs_sub_le_of_norm_sub_le (hrep.trans (by norm_num : (150 : ℝ) + 75 * 3 ≤ 375))
    (hunrep.trans (le_max_right 0 _))
  have h3_inv : (3 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h3_half : (3 / 2 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 2) :=
    le_rpow_of_sq_le (by norm_num) (by norm_num)
  have hgap : (4 / 9 : ℝ) * (m : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 2) * (4 / 9) * (2 * (m : ℝ) + 7) -
      (3 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / 9) * ((2 * (m : ℝ) + 6) - 1) := by nlinarith
  have hm_ge := add_one_le_nat_max_ceil 3 ((9 / 4 : ℝ) * (B + 375))
  have habs := le_abs_self ((3 : ℝ) ^ ((1 : ℝ) / 2) * (4 / 9) * (2 * (m : ℝ) + 7) -
    (3 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / 9) * ((2 * (m : ℝ) + 6) - 1))
  dsimp only [m] at hdiff hgap habs; linarith

/-- **Counterexample over `(ZMod 3)[X]` to literal unrepaired Theorem 1.6**. -/
theorem not_exists_onetwist_unrepaired :
    ¬ ∃ C : ℝ, ∀ R H : (ZMod 3)[X],
      R.Monic → H.Monic → H.natDegree < R.natDegree →
        ‖twistedSecondMomentOne R H -
            (((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) *
              ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
              ((H * R).natDegree : ℝ) : ℝ) : ℂ)‖ ≤
          C * ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) * Real.log (polyOmega R : ℝ)) :=
  fun ⟨C, hC⟩ ↦ not_exists_onetwist_unrepaired_of_coprime_two_le_omega
    ⟨C, fun R H hR hH _ _ hdeg ↦ hC R H hR hH hdeg⟩

/-- **Counterexample over `(ZMod 3)[X]` to unrepaired Theorem 1.7** using non-constant coprime
twists (`1 ≤ H.natDegree`, `1 ≤ K.natDegree`, `IsCoprime R (H * K)`, `IsCoprime H K`, and
`2 ≤ polyOmega R`). -/
theorem not_exists_twotwist_unrepaired_of_coprime_two_le_omega :
    ¬ ∃ C : ℝ, ∀ R H K : (ZMod 3)[X],
      R.Monic → H.Monic → K.Monic → 1 ≤ H.natDegree → 1 ≤ K.natDegree →
        IsCoprime R (H * K) → IsCoprime H K → 2 ≤ polyOmega R →
        H.natDegree + K.natDegree < R.natDegree →
        ‖twistedSecondMomentTwo R H K -
            (((Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2) *
              ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
              ((H * K * R).natDegree : ℝ) : ℝ) : ℂ)‖ ≤
          C * ((Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2) *
            Real.log (polyOmega R : ℝ)) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 0 (C * ((27 : ℝ) ^ ((1 : ℝ) / 2) * Real.log 2))
  let m : ℕ := max 3 (⌈(9 / 32 : ℝ) * (B + 2175)⌉₊ + 1)
  have hcopR : IsCoprime (familyR m) (counterexampleH * counterexampleK) :=
    (isCoprime_familyR_counterexampleH m).mul_right (isCoprime_familyR_counterexampleK m)
  have hdeg : counterexampleH.natDegree + counterexampleK.natDegree < (familyR m).natDegree := by
    rw [natDegree_counterexampleH, natDegree_counterexampleK, natDegree_familyR]; omega
  have hunrep := hC (familyR m) counterexampleH counterexampleK (monic_familyR m)
    monic_counterexampleH monic_counterexampleK (by rw [natDegree_counterexampleH])
    (by rw [natDegree_counterexampleK]; omega) hcopR isCoprime_counterexampleH_counterexampleK
    (by rw [polyOmega_familyR]) hdeg
  have hrep := norm_twistedSecondMomentTwo_familyR_sub_le (le_max_left 3 _) monic_counterexampleH
    monic_counterexampleK hcopR isCoprime_counterexampleH_counterexampleK hdeg
  have hHK_norm : (Polynomial.polyNorm (counterexampleH * counterexampleK) : ℝ) = 27 := by
    rw [Polynomial.polyNorm_mul, polyNorm_counterexampleH, polyNorm_counterexampleK]; norm_num
  have hHKR_deg : ((counterexampleH * counterexampleK * familyR m).natDegree : ℝ) =
      2 * (m : ℝ) + 9 := by
    rw [(monic_counterexampleH.mul monic_counterexampleK).natDegree_mul (monic_familyR m),
      monic_counterexampleH.natDegree_mul monic_counterexampleK, natDegree_counterexampleH,
      natDegree_counterexampleK, natDegree_familyR]; push_cast; ring
  rw [hHK_norm, polyTotient_div_polyNorm_familyR, hHKR_deg, polyOmega_familyR,
    Nat.cast_ofNat] at hunrep
  rw [hHK_norm, natDegree_counterexampleH, natDegree_counterexampleK, Nat.cast_one,
    Nat.cast_ofNat] at hrep
  have hdiff := abs_sub_le_of_norm_sub_le (hrep.trans (by norm_num : (150 : ℝ) + 75 * 27 ≤ 2175))
    (hunrep.trans (le_max_right 0 _))
  have h27_inv : (27 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h27_half : (5 : ℝ) ≤ (27 : ℝ) ^ ((1 : ℝ) / 2) :=
    le_rpow_of_sq_le (by norm_num) (by norm_num)
  have hgap : (32 / 9 : ℝ) * (m : ℝ) ≤ (27 : ℝ) ^ ((1 : ℝ) / 2) * (4 / 9) * (2 * (m : ℝ) + 9) -
      (27 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / 9) * ((2 * (m : ℝ) + 6) - 1 - 2) := by nlinarith
  have hm_ge := add_one_le_nat_max_ceil 3 ((9 / 32 : ℝ) * (B + 2175))
  have habs := le_abs_self ((27 : ℝ) ^ ((1 : ℝ) / 2) * (4 / 9) * (2 * (m : ℝ) + 9) -
    (27 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / 9) * ((2 * (m : ℝ) + 6) - 1 - 2))
  dsimp only [m] at hdiff hgap habs; linarith

/-- **Counterexample over `(ZMod 3)[X]` to literal unrepaired Theorem 1.7**. -/
theorem not_exists_twotwist_unrepaired :
    ¬ ∃ C : ℝ, ∀ R H K : (ZMod 3)[X],
      R.Monic → H.Monic → K.Monic → H.natDegree + K.natDegree < R.natDegree →
        ‖twistedSecondMomentTwo R H K -
            (((Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2) *
              ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
              ((H * K * R).natDegree : ℝ) : ℝ) : ℂ)‖ ≤
          C * ((Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2) *
            Real.log (polyOmega R : ℝ)) :=
  fun ⟨C, hC⟩ ↦ not_exists_twotwist_unrepaired_of_coprime_two_le_omega
    ⟨C, fun R H K hR hH hK _ _ _ _ _ hdeg ↦ hC R H K hR hH hK hdeg⟩

end UnrepairedMainTermCounterexamples

/-! ### 3. Sharpness of Twist-Modulus Coprimality and Common-Divisor Cancellation -/

section HypothesisSharpness

private theorem not_isCoprime_familyR_X (m : ℕ) : ¬ IsCoprime (familyR m) (X : (ZMod 3)[X]) := by
  intro hcop
  have hdvd : (X : (ZMod 3)[X]) ∣ familyR m :=
    ⟨X ^ (2 * m + 4) * (X + 1), by
      dsimp only [familyR]; rw [show 2 * m + 5 = (2 * m + 4) + 1 by omega, pow_succ']; ring⟩
  exact irreducible_X.not_isUnit (isCoprime_self.mp (isCoprime_of_dvd_of_dvd hcop hdvd dvd_rfl))

private theorem le_max_of_mul_rpow_le {c r x C L : ℝ} (hc : 0 < c)
    (h : c * r * x ≤ C * (c * L)) : r * x ≤ max 0 (C * L) :=
  (mul_le_mul_iff_right₀ hc).mp (by nlinarith [le_max_right 0 (C * L)])

/-- **Necessity of `IsCoprime R H` in the repaired single-twist asymptotic**. -/
theorem not_exists_onetwist_without_isCoprime :
    ¬ ∃ C : ℝ, ∀ R H : (ZMod 3)[X],
      R.Monic → H.Monic → 2 ≤ polyOmega R → H.natDegree < R.natDegree →
        (H.natDegree : ℝ) ≤ ((1 : ℝ) / 3 - 1 / 12) * (R.natDegree : ℝ) →
        ‖twistedSecondMomentOne R H -
            ((((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)) *
              ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
              ((R.natDegree : ℝ) - (H.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
          C * ((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.log ((polyOmega R : ℝ) + 2)) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 0 (C * Real.log 4)
  let m : ℕ := max 3 (⌈(9 / 8 : ℝ) * B⌉₊ + 1)
  have hb := hC (familyR m) X (monic_familyR m) monic_X (by rw [polyOmega_familyR])
    (by rw [natDegree_X, natDegree_familyR]; omega)
    (by rw [natDegree_X, natDegree_familyR]; push_cast; linarith)
  have hd_sub : ((2 * m + 6 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) + 5 := by push_cast; ring
  rw [twistedSecondMomentOne_eq_zero_of_not_isCoprime (not_isCoprime_familyR_X m),
    Polynomial.polyNorm_X, Nat.card_zmod, Nat.cast_ofNat, polyTotient_div_polyNorm_familyR,
    natDegree_familyR, natDegree_X, Nat.cast_one, hd_sub, polyOmega_familyR, Nat.cast_ofNat,
    zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show (2 : ℝ) + 2 = 4 by norm_num] at hb
  have hcancel := le_max_of_mul_rpow_le (by positivity) hb
  have hm_ge := add_one_le_nat_max_ceil 3 ((9 / 8 : ℝ) * B)
  dsimp only [m, B] at hcancel hm_ge; linarith

/-- **Necessity of `IsCoprime R (H * K)` in the repaired two-twist asymptotic**. -/
theorem not_exists_twotwist_without_isCoprime :
    ¬ ∃ C : ℝ, ∀ R H K : (ZMod 3)[X],
      R.Monic → H.Monic → K.Monic → 1 ≤ H.natDegree → 1 ≤ K.natDegree →
        IsCoprime H K → 2 ≤ polyOmega R → H.natDegree + K.natDegree < R.natDegree →
        ((H.natDegree + K.natDegree : ℕ) : ℝ) ≤ ((1 : ℝ) / 3 - 1 / 12) * (R.natDegree : ℝ) →
        ‖twistedSecondMomentTwo R H K -
            ((((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)) *
              ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
              ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
          C * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.log ((polyOmega R : ℝ) + 2)) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 0 (C * Real.log 4)
  let m : ℕ := max 3 (⌈(9 / 8 : ℝ) * B⌉₊ + 1)
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left 3 _
  have hncop : ¬ IsCoprime (familyR m) ((X : (ZMod 3)[X]) * counterexampleK) := fun hc ↦
    not_isCoprime_familyR_X m hc.of_mul_right_left
  have hb := hC (familyR m) X counterexampleK (monic_familyR m) monic_X monic_counterexampleK
    (by rw [natDegree_X]) (by rw [natDegree_counterexampleK]; omega) isCoprime_X_counterexampleK
    (by rw [polyOmega_familyR])
    (by rw [natDegree_X, natDegree_counterexampleK, natDegree_familyR]; omega)
    (by rw [natDegree_X, natDegree_counterexampleK, natDegree_familyR]; push_cast; linarith)
  have hXK_norm : (Polynomial.polyNorm ((X : (ZMod 3)[X]) * counterexampleK) : ℝ) = 27 := by
    rw [Polynomial.polyNorm_mul, Polynomial.polyNorm_X, Nat.card_zmod, polyNorm_counterexampleK]
    norm_num
  have hd_sub : ((2 * m + 6 : ℕ) : ℝ) - 1 - 2 = 2 * (m : ℝ) + 3 := by push_cast; ring
  rw [twistedSecondMomentTwo_eq_zero_of_not_isCoprime hncop, hXK_norm,
    polyTotient_div_polyNorm_familyR, natDegree_familyR, natDegree_X, natDegree_counterexampleK,
    Nat.cast_one, Nat.cast_ofNat, hd_sub, polyOmega_familyR, Nat.cast_ofNat, zero_sub, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show (2 : ℝ) + 2 = 4 by norm_num] at hb
  have hcancel := le_max_of_mul_rpow_le (by positivity) hb
  have hm_ge := add_one_le_nat_max_ceil 3 ((9 / 8 : ℝ) * B)
  dsimp only [m, B] at hcancel hm_ge; linarith

/-- **Necessity of `IsCoprime H K` (or cancelling `monicGcd H K`) in the two-twist main term**. -/
theorem not_exists_twotwist_without_gcd_cancel :
    ¬ ∃ C : ℝ, ∀ R H K : (ZMod 3)[X],
      R.Monic → H.Monic → K.Monic → 1 ≤ H.natDegree → 1 ≤ K.natDegree →
        IsCoprime R (H * K) → 2 ≤ polyOmega R → H.natDegree + K.natDegree < R.natDegree →
        ((H.natDegree + K.natDegree : ℕ) : ℝ) ≤ ((1 : ℝ) / 3 - 1 / 12) * (R.natDegree : ℝ) →
        ‖twistedSecondMomentTwo R H K -
            ((((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)) *
              ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
              ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
          C * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.log ((polyOmega R : ℝ) + 2)) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 0 (C * ((1 / 3 : ℝ) * Real.log 4))
  let m : ℕ := max 3 (⌈(27 / 16 : ℝ) * (B + 225)⌉₊ + 1)
  have hm3 : 3 ≤ m := le_max_left 3 _
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hunc := hC (familyR m) counterexampleH counterexampleH (monic_familyR m)
    monic_counterexampleH monic_counterexampleH (by rw [natDegree_counterexampleH])
    (by rw [natDegree_counterexampleH])
    ((isCoprime_familyR_counterexampleH m).mul_right (isCoprime_familyR_counterexampleH m))
    (by rw [polyOmega_familyR]) (by rw [natDegree_counterexampleH, natDegree_familyR]; omega)
    (by rw [natDegree_counterexampleH, natDegree_familyR]; push_cast; linarith)
  have hcancel_eq : twistedSecondMomentTwo (familyR m) counterexampleH counterexampleH =
      twistedSecondMomentTwo (familyR m) 1 1 := by
    simpa only [mul_one] using twistedSecondMomentTwo_mul_left_cancel (H₀ := 1) (K₀ := 1)
      (isCoprime_familyR_counterexampleH m)
  have h11 := norm_twistedSecondMomentTwo_familyR_sub_le hm3 monic_one monic_one
    (by simp [isCoprime_one_right]) isCoprime_one_right
    (by rw [natDegree_one, natDegree_familyR]; omega)
  have h9_rpow : (9 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hHH_norm : (Polynomial.polyNorm (counterexampleH * counterexampleH) : ℝ) = 9 := by
    rw [Polynomial.polyNorm_mul, polyNorm_counterexampleH]; norm_num
  have hd_cast : ((2 * m + 6 : ℕ) : ℝ) = 2 * (m : ℝ) + 6 := by push_cast; ring
  rw [hcancel_eq, hHH_norm, h9_rpow, polyTotient_div_polyNorm_familyR, natDegree_familyR, hd_cast,
    natDegree_counterexampleH, Nat.cast_one, polyOmega_familyR, Nat.cast_ofNat,
    show (2 : ℝ) + 2 = 4 by norm_num] at hunc
  rw [mul_one, Polynomial.polyNorm_one, Nat.cast_one, Real.one_rpow, one_mul, natDegree_one,
    Nat.cast_zero, sub_zero, sub_zero] at h11
  have hdiff := abs_sub_le_of_norm_sub_le (hunc.trans (le_max_right 0 _))
    (h11.trans (by norm_num : (150 : ℝ) + 75 * 1 ≤ 225))
  have hm_ge := add_one_le_nat_max_ceil 3 ((27 / 16 : ℝ) * (B + 225))
  have habs := le_abs_self ((4 / 9 : ℝ) * (2 * (m : ℝ) + 6) -
    (1 / 3) * (4 / 9) * ((2 * (m : ℝ) + 6) - 1 - 1))
  dsimp only [m] at hdiff habs; linarith

end HypothesisSharpness

/-! ### 4. Failure of the Pure Diagonal Error Bound Across the Full Degree Range -/

section FullDegreeRangeCounterexamples

private theorem twistedSecondMomentTwo_eq_star_one_of_dvd_mul_sub_one
    {Fq : Type*} [Field Fq] [Finite Fq] {R H K J : Fq[X]} (hR : R ≠ 0)
    (hdvd : R ∣ J * H - 1) :
    twistedSecondMomentTwo R H K = star (twistedSecondMomentOne R (J * K)) := by
  obtain ⟨q, hq⟩ := hdvd
  have hcopJ : IsCoprime R J := ⟨-q, H, by linear_combination hq⟩
  rw [twistedSecondMomentTwo_def, twistedSecondMomentOne_def, star_mul', star_inv₀, star_natCast,
    star_sum]
  congr 1; refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have hmul1 : evalChar χ J * evalChar χ H = 1 := by
    rw [← evalChar_mul, evalChar_congr_of_dvd_sub χ ⟨q, hq⟩, evalChar_one_right]
  have hmul2 : evalChar χ J * star (evalChar χ J) = 1 :=
    evalChar_mul_star_self_of_isCoprime hR χ hcopJ
  have hevH : evalChar χ H = star (evalChar χ J) := by
    linear_combination -evalChar χ H * hmul2 + star (evalChar χ J) * hmul1
  rw [evalChar_mul, star_mul', star_mul', star_pow, Complex.star_def, Complex.conj_ofReal,
    ← RCLike.star_def, hevH, mul_assoc]

private theorem monic_familyR_add_one (m : ℕ) : (familyR m + 1).Monic := by
  refine (monic_familyR m).add_of_left ?_
  rw [degree_one, Polynomial.degree_eq_natDegree (monic_familyR m).ne_zero, natDegree_familyR]
  change ((0 : ℕ) : WithBot ℕ) < ((2 * m + 6 : ℕ) : WithBot ℕ)
  exact Nat.cast_lt.mpr (by omega)

private theorem natDegree_familyR_add_one (m : ℕ) : (familyR m + 1).natDegree = 2 * m + 6 := by
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, natDegree_familyR]
  rw [natDegree_one, natDegree_familyR]; omega

private theorem counterexampleH_dvd_familyR_add_one (m : ℕ) :
    counterexampleH ∣ familyR m + 1 := by
  have hH : counterexampleH = X - C (1 : ZMod 3) := by rw [counterexampleH_def, C_1]
  rw [hH, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; dsimp only [familyR]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, one_pow, one_mul]; decide

private theorem mul_rpow_neg_half_log_le {P : (ZMod 3)[X]} (hP : P ≠ 0) (C : ℝ) :
    (Polynomial.polyNorm P : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 ∧
      C * ((Polynomial.polyNorm P : ℝ) ^ (-(1 : ℝ) / 2) * Real.log ((2 : ℝ) + 2)) ≤
        max 0 C * Real.log 4 := by
  have hinv : (Polynomial.polyNorm P : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast Polynomial.one_le_polyNorm hP) (by norm_num)
  refine ⟨hinv, ?_⟩
  rw [show (2 : ℝ) + 2 = 4 by norm_num]
  calc C * ((Polynomial.polyNorm P : ℝ) ^ (-(1 : ℝ) / 2) * Real.log 4)
    _ ≤ max 0 C * (1 * Real.log 4) :=
        mul_le_mul (le_max_right 0 C)
          (mul_le_mul_of_nonneg_right hinv (Real.log_nonneg (by norm_num)))
          (by positivity) (le_max_left 0 C)
    _ = max 0 C * Real.log 4 := by ring

/-- **Failure of the pure diagonal error bound across `H.natDegree < R.natDegree`**. -/
theorem not_exists_onetwist_diag_error_full_range :
    ¬ ∃ C : ℝ, ∀ R H : (ZMod 3)[X],
      R.Monic → H.Monic → IsCoprime R H → 2 ≤ polyOmega R → H.natDegree < R.natDegree →
        ‖twistedSecondMomentOne R H -
            ((((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)) *
              ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
              ((R.natDegree : ℝ) - (H.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
          C * ((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.log ((polyOmega R : ℝ) + 2)) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 0 C * Real.log 4
  let m : ℕ := max 3 (⌈(9 / 4 : ℝ) * (B + 376)⌉₊ + 1)
  let R := familyR m
  let H := (R + 1) /ₘ counterexampleH
  have hmul : counterexampleH * H = R + 1 := by
    have hm_div := Polynomial.modByMonic_add_div (R + 1) counterexampleH
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd monic_counterexampleH).mpr
      (counterexampleH_dvd_familyR_add_one m), zero_add] at hm_div
  have hHm : H.Monic :=
    monic_of_mul_monic_left monic_counterexampleH (hmul.symm ▸ monic_familyR_add_one m)
  have hH_deg : H.natDegree = 2 * m + 5 := by
    have hd := monic_counterexampleH.natDegree_mul hHm
    rw [hmul, natDegree_familyR_add_one, natDegree_counterexampleH] at hd; omega
  have hsym := twistedSecondMomentOne_eq_star_of_dvd_mul_sub_one (monic_familyR m).ne_zero
    (J := counterexampleH) (H := H) ⟨1, by rw [hmul]; ring⟩
  have hlow_err := norm_twistedSecondMomentOne_familyR_sub_le (le_max_left 3 _)
    monic_counterexampleH (isCoprime_familyR_counterexampleH m)
    (by rw [natDegree_counterexampleH, natDegree_familyR]; omega)
  rw [polyNorm_counterexampleH, Nat.cast_ofNat, natDegree_counterexampleH, Nat.cast_one] at hlow_err
  have hMlow_nn : 0 ≤ (3 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / 9) * ((2 * (m : ℝ) + 6) - 1) :=
    mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hnorm_ge : (3 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / 9) * ((2 * (m : ℝ) + 6) - 1) - 375 ≤
      ‖twistedSecondMomentOne R H‖ := by
    rw [hsym, norm_star]
    exact sub_le_norm_of_norm_sub_le hMlow_nn
      (hlow_err.trans (by norm_num : (150 : ℝ) + 75 * 3 ≤ 375))
  have h3_neg : (1 / 2 : ℝ) ≤ (3 : ℝ) ^ (-(1 : ℝ) / 2) :=
    le_rpow_of_sq_le (by norm_num) (by norm_num)
  have hMlow_ge : (4 / 9 : ℝ) * (m : ℝ) ≤
      (3 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / 9) * ((2 * (m : ℝ) + 6) - 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hhigh := hC R H (monic_familyR m) hHm ⟨-1, counterexampleH, by linear_combination hmul⟩
    (by dsimp only [R]; rw [polyOmega_familyR]) (by rw [hH_deg, natDegree_familyR]; omega)
  obtain ⟨hH_inv, hCB⟩ := mul_rpow_neg_half_log_le hHm.ne_zero C
  have hd_diff : ((R.natDegree : ℝ) - (H.natDegree : ℝ)) = 1 := by
    dsimp only [R]; rw [natDegree_familyR, hH_deg]; push_cast; ring
  rw [hd_diff, mul_one] at hhigh; dsimp only [R] at hhigh
  rw [polyTotient_div_polyNorm_familyR, polyOmega_familyR, Nat.cast_ofNat] at hhigh
  have hnorm_le := norm_le_add_of_norm_sub_le (by positivity) (hhigh.trans hCB)
  have hm_ge := add_one_le_nat_max_ceil 3 ((9 / 4 : ℝ) * (B + 376))
  dsimp only [R, m, B] at hnorm_ge hnorm_le hMlow_ge hm_ge; linarith

private theorem counterexampleH_cube_eq : counterexampleH ^ 3 = (X : (ZMod 3)[X]) ^ 3 - 1 := by
  rw [counterexampleH_def]; linear_combination (-X ^ 2 + X) * three_eq_zero_zmod3X

private theorem counterexampleH_sq_eq : counterexampleH ^ 2 = (X : (ZMod 3)[X]) * (X + 1) + 1 := by
  rw [counterexampleH_def]; linear_combination (-X) * three_eq_zero_zmod3X

private theorem counterexampleH_cube_dvd_familyR_sub_sq (k : ℕ) :
    counterexampleH ^ 3 ∣ (familyR (3 * k + 1) + 1) - counterexampleH ^ 2 := by
  have hexp : 2 * (3 * k + 1) + 5 = 3 * (2 * k + 2) + 1 := by omega
  have hdiff : (familyR (3 * k + 1) + 1) - counterexampleH ^ 2 =
      X * (X + 1) * ((X ^ 3) ^ (2 * k + 2) - 1 ^ (2 * k + 2)) := by
    dsimp only [familyR]; rw [hexp, counterexampleH_sq_eq, pow_add, pow_one, pow_mul]; ring
  rw [hdiff, counterexampleH_cube_eq]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ 3) 1 (2 * k + 2)) _

/-- **Failure of the pure diagonal error bound across `H.natDegree + K.natDegree < R.natDegree`**
with non-constant coprime twists. -/
theorem not_exists_twotwist_diag_error_full_range :
    ¬ ∃ C : ℝ, ∀ R H K : (ZMod 3)[X],
      R.Monic → H.Monic → K.Monic → 1 ≤ H.natDegree → 1 ≤ K.natDegree →
        IsCoprime R (H * K) → IsCoprime H K → 2 ≤ polyOmega R →
        H.natDegree + K.natDegree < R.natDegree →
        ‖twistedSecondMomentTwo R H K -
            ((((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)) *
              ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
              ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
          C * ((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) *
            Real.log ((polyOmega R : ℝ) + 2)) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 0 C * Real.log 4
  let k : ℕ := max 1 (⌈(9 / 4 : ℝ) * (B + 2176)⌉₊ + 1)
  let m : ℕ := 3 * k + 1
  have hm3 : 3 ≤ m := by dsimp only [m]; have : 1 ≤ k := le_max_left 1 _; omega
  let R := familyR m
  let H := (R + 1) /ₘ (counterexampleH ^ 2)
  let K := counterexampleH
  have hdvd_cube := counterexampleH_cube_dvd_familyR_sub_sq k
  have hdvd_sq : counterexampleH ^ 2 ∣ R + 1 := by
    simpa [R, m] using dvd_add ((pow_dvd_pow counterexampleH (by decide : 2 ≤ 3)).trans hdvd_cube)
      (dvd_refl (counterexampleH ^ 2))
  have hmul : counterexampleH ^ 2 * H = R + 1 := by
    have hm_div := Polynomial.modByMonic_add_div (R + 1) (counterexampleH ^ 2)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_counterexampleH.pow 2)).mpr hdvd_sq,
      zero_add] at hm_div
  have hHm : H.Monic :=
    monic_of_mul_monic_left (monic_counterexampleH.pow 2) (hmul.symm ▸ monic_familyR_add_one m)
  have hH_deg : H.natDegree = 2 * m + 4 := by
    have hd := (monic_counterexampleH.pow 2).natDegree_mul hHm
    rw [hmul, natDegree_familyR_add_one, monic_counterexampleH.natDegree_pow,
      natDegree_counterexampleH] at hd; omega
  have hcopRH : IsCoprime R H := ⟨-1, counterexampleH ^ 2, by linear_combination hmul⟩
  have hcopHK : IsCoprime H K := by
    refine (Irreducible.coprime_iff_not_dvd irreducible_counterexampleH).mpr (fun hdvdH ↦ ?_)
      |>.symm
    have h3_eq : counterexampleH ^ 3 = counterexampleH ^ 2 * counterexampleH := by ring
    have hcube_R1 : counterexampleH ^ 3 ∣ familyR (3 * k + 1) + 1 := by
      change counterexampleH ^ 3 ∣ R + 1; rw [← hmul, h3_eq]; exact mul_dvd_mul_left _ hdvdH
    have hcube_sq : counterexampleH ^ 3 ∣ counterexampleH ^ 2 := by
      simpa using dvd_sub hcube_R1 hdvd_cube
    have hle := Polynomial.natDegree_le_of_dvd hcube_sq (monic_counterexampleH.pow 2).ne_zero
    rw [monic_counterexampleH.natDegree_pow, monic_counterexampleH.natDegree_pow,
      natDegree_counterexampleH] at hle; omega
  have hsym := twistedSecondMomentTwo_eq_star_one_of_dvd_mul_sub_one (K := K)
    (monic_familyR m).ne_zero (J := counterexampleH ^ 2) (H := H) ⟨1, by rw [hmul]; ring⟩
  have hH3_deg : (counterexampleH ^ 3).natDegree = 3 := by
    rw [monic_counterexampleH.natDegree_pow, natDegree_counterexampleH, mul_one]
  have hH3_norm : Polynomial.polyNorm (counterexampleH ^ 3) = 27 := by
    rw [Polynomial.polyNorm_pow, polyNorm_counterexampleH]; norm_num
  have hlow_err := norm_twistedSecondMomentOne_familyR_sub_le hm3 (monic_counterexampleH.pow 3)
    (isCoprime_familyR_counterexampleH m).pow_right (by rw [hH3_deg, natDegree_familyR]; omega)
  rw [hH3_norm, Nat.cast_ofNat, hH3_deg, Nat.cast_ofNat] at hlow_err
  have hMlow_nn : 0 ≤ (27 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / 9) * ((2 * (m : ℝ) + 6) - 3) :=
    mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hnorm_ge : (27 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / 9) * ((2 * (m : ℝ) + 6) - 3) - 2175 ≤
      ‖twistedSecondMomentTwo R H K‖ := by
    have hJK_eq : counterexampleH ^ 2 * K = counterexampleH ^ 3 := by dsimp only [K]; ring
    rw [hsym, hJK_eq, norm_star]
    exact sub_le_norm_of_norm_sub_le hMlow_nn
      (hlow_err.trans (by norm_num : (150 : ℝ) + 75 * 27 ≤ 2175))
  have h27_neg : (1 / 6 : ℝ) ≤ (27 : ℝ) ^ (-(1 : ℝ) / 2) :=
    le_rpow_of_sq_le (by norm_num) (by norm_num)
  have hMlow_ge : (4 / 9 : ℝ) * (k : ℝ) ≤
      (27 : ℝ) ^ (-(1 : ℝ) / 2) * (4 / 9) * ((2 * (m : ℝ) + 6) - 3) := by
    dsimp only [m]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hhigh := hC R H K (monic_familyR m) hHm monic_counterexampleH
    (by rw [hH_deg]; omega) (by dsimp only [K]; rw [natDegree_counterexampleH])
    (hcopRH.mul_right (isCoprime_familyR_counterexampleH m)) hcopHK
    (by dsimp only [R]; rw [polyOmega_familyR])
    (by dsimp only [K, R]; rw [hH_deg, natDegree_counterexampleH, natDegree_familyR]; omega)
  obtain ⟨hHK_inv, hCB⟩ := mul_rpow_neg_half_log_le (hHm.mul monic_counterexampleH).ne_zero C
  have hd_diff : ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) = 1 := by
    dsimp only [R, K]
    rw [natDegree_familyR, hH_deg, natDegree_counterexampleH]; push_cast; ring
  rw [hd_diff, mul_one] at hhigh; dsimp only [R] at hhigh
  rw [polyTotient_div_polyNorm_familyR, polyOmega_familyR, Nat.cast_ofNat] at hhigh
  have hnorm_le := norm_le_add_of_norm_sub_le (by positivity) (hhigh.trans hCB)
  have hk_ge := add_one_le_nat_max_ceil 1 ((9 / 4 : ℝ) * (B + 2176))
  dsimp only [R, k, B] at hnorm_ge hnorm_le hMlow_ge hk_ge; linarith

end FullDegreeRangeCounterexamples

/-! ### 5. Concrete Intended-Domain Joint Non-Vacuity Witness over $\mathbb{F}_3[T]$ -/

section ConcreteWitness

/-- **Concrete intended-domain joint non-vacuity witness** over `(ZMod 3)[X]` (`q = 3` odd):
composite non-squarefree `R = X ^ 18 * (X + 1) ^ 2` with non-constant coprime twists `H = X - 1`
and `K = X ^ 2 + 1` jointly satisfies all standing and pure-diagonal hypotheses and instantiates
both `norm_twistedSecondMomentTwo_sub_le_explicit` and
`norm_twistedSecondMomentOne_sub_le_explicit`. -/
theorem zmod3_twisted_moment_witness :
    Odd (Nat.card (ZMod 3)) ∧
    ∃ R H K : (ZMod 3)[X],
      R.Monic ∧ H.Monic ∧ K.Monic ∧ 1 ≤ H.natDegree ∧ 1 ≤ K.natDegree ∧
      ¬ Squarefree R ∧ 2 ≤ polyOmega R ∧ 0 < polyPrimitiveTotient R ∧
      IsCoprime R (H * K) ∧ IsCoprime H K ∧ H.natDegree + K.natDegree < R.natDegree ∧
      ((H.natDegree + K.natDegree : ℕ) : ℝ) ≤ ((1 : ℝ) / 3 - 1 / 12) * (R.natDegree : ℝ) ∧
      ‖twistedSecondMomentTwo R H K - ((((Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
        50 * (Polynomial.polyNorm (H * K) : ℝ) ^ (-(1 : ℝ) / 2) * Real.log ((polyOmega R : ℝ) + 2) +
          2 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm (H * K) : ℝ) *
            (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) +
          67 * ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
            (R.natDegree : ℝ) / (polyPrimitiveTotient R : ℝ)) * (Polynomial.polyNorm (H * K) : ℝ) ∧
      ‖twistedSecondMomentOne R H - ((((Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
            ((R.natDegree : ℝ) - (H.natDegree : ℝ)) : ℝ) : ℂ)‖ ≤
        50 * (Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2) * Real.log ((polyOmega R : ℝ) + 2) +
          2 * (2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm H : ℝ) *
            (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) +
          67 * ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
            (R.natDegree : ℝ) / (polyPrimitiveTotient R : ℝ)) * (Polynomial.polyNorm H : ℝ) := by
  let R : (ZMod 3)[X] := X ^ 18 * (X + 1) ^ 2
  have hRm : R.Monic := (monic_X.pow 18).mul (monic_X_add_one.pow 2)
  have hR_deg : R.natDegree = 20 := by
    dsimp only [R]; rw [(monic_X.pow 18).natDegree_mul (monic_X_add_one.pow 2), natDegree_X_pow,
      monic_X_add_one.natDegree_pow, natDegree_X_add_one]
  have hnsq : ¬ Squarefree R := fun hsq ↦
    irreducible_X.not_isUnit (hsq X ⟨X ^ 16 * (X + 1) ^ 2, by dsimp only [R]; ring⟩)
  have hω : 2 ≤ polyOmega R := by
    dsimp only [R]; rw [polyOmega_mul_of_isCoprime (pow_ne_zero 18 X_ne_zero)
      (pow_ne_zero 2 monic_X_add_one.ne_zero) isCoprime_X_X_add_one.pow,
      polyOmega_prime_pow irreducible_X (by decide),
      polyOmega_prime_pow irreducible_X_add_one (by decide)]
  have hφs : 0 < polyPrimitiveTotient R :=
    polyPrimitiveTotient_pos hRm (Or.inl (by rw [Nat.card_zmod]; decide))
  have hcopRH : IsCoprime R counterexampleH :=
    IsCoprime.mul_left isCoprime_X_counterexampleH.pow_left
      isCoprime_X_add_one_counterexampleH.pow_left
  have hcopRHK : IsCoprime R (counterexampleH * counterexampleK) :=
    hcopRH.mul_right (IsCoprime.mul_left isCoprime_X_counterexampleK.pow_left
      isCoprime_X_add_one_counterexampleK.pow_left)
  have hdeg : counterexampleH.natDegree + counterexampleK.natDegree < R.natDegree := by
    rw [natDegree_counterexampleH, natDegree_counterexampleK, hR_deg]; decide
  exact ⟨odd_card_zmod_three, R, counterexampleH, counterexampleK, hRm, monic_counterexampleH,
    monic_counterexampleK, by rw [natDegree_counterexampleH],
    by rw [natDegree_counterexampleK]; decide, hnsq, hω, hφs, hcopRHK,
    isCoprime_counterexampleH_counterexampleK, hdeg,
    by rw [natDegree_counterexampleH, natDegree_counterexampleK, hR_deg]; norm_num,
    norm_twistedSecondMomentTwo_sub_le_explicit hRm monic_counterexampleH monic_counterexampleK
      hφs hcopRHK isCoprime_counterexampleH_counterexampleK hdeg,
    norm_twistedSecondMomentOne_sub_le_explicit hRm monic_counterexampleH hφs hcopRH
      (by rw [natDegree_counterexampleH, hR_deg]; decide)⟩

end ConcreteWitness

end Papers.arxiv_2306_08493
