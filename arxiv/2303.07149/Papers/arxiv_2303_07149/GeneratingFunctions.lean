module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Combinatorial
   Approach to Frobenius Numbers of Some Special Sequences (Complete Version)",
   arXiv:2303.07149v1, https://arxiv.org/abs/2303.07149v1, DOI:
   https://doi.org/10.1016/j.aam.2024.102719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07149.ConstantTerm
public import Papers.arxiv_2303_07149.ArithmeticProgression

import TauCeti.RingTheory.Derivation.Basic

/-!
# Generating Functions and Constant-Term Derivatives for Numerical Semigroups

This module formalizes the generating-function and constant-term derivative results in Section 5.2
of Feihu Liu and Guoce Xin, *A Combinatorial Approach to Frobenius Numbers of Some Special
Sequences* (`arXiv:2303.07149v1`), combining the exponential-substitution constant-term machinery
from `Papers.arxiv_2303_07149.ConstantTerm` with the almost-arithmetic-sequence
Apéry-polynomial and invariant results from `Papers.arxiv_2303_07149.ArithmeticProgression` (the
four-parity Sylvester sum formulas for `(a, ha + d, ha + 2d, ha + jd)` are formalized in
`Papers.arxiv_2303_07149.ShortThreeVarSylvesterSum`).

## Main declarations

- Apéry-polynomial invariants: `sum_aperyMin_pow_eq_sum_stirlingSecond`,
  `numericalFrobenius_eq_natDegree_aperyPolynomial`,
  `numericalGenus_eq_eval_one_derivative_aperyPolynomial`,
  `gapPowerSum_one_eq_eval_one_derivative_aperyPolynomial`.
- Gap generating series and Stirling identities: `iterate_derivation_mul`,
  `iterate_derivation_inv_one_sub_X`, `derivation_gapPolynomial_ratFunc`,
  `iterate_derivation_gapPolynomial_ratFunc`, `numericalFrobenius_eq_natDegree_gapPolynomial`,
  `numericalGenus_eq_evalAt_constTerm_gapPolynomial`,
  `gapPowerSum_one_eq_evalAt_constTerm_derivation`, `gapPowerSum_eq_sum_stirlingSecond_evalAt`,
  `gapPowerSum_eq_sum_stirlingSecond_constTerm`,
  `gapWeightedPowerSum_eq_sum_stirlingSecond_gapPolynomial`,
  `gapWeightedPowerSum_eq_sum_stirlingSecond_ratFunc_mul`,
  `gapBinomialMoment_eq_evalAt_constTerm_derivation`.
- Almost-arithmetic-sequence rational-function derivatives and constant terms:
  `aperyPolynomial_arithProg_ratFunc`, `arithProgDerivTerm`, `arithProgDerivTerm_def`,
  `derivation_aperyPolynomial_arithProg_eq_sum`, `constTerm_expLaurentHom_arithProgDerivTerm₁`,
  `evalAt_one_derivation_aperyPolynomial_arithProg`.
- Concrete witnesses and sharpness checks (in `Papers.arxiv_2303_07149`):
  `generatingFunctions_three_five_witness`, `arithProg_deriv_constTerm_witness`.

## Source correspondence

Source file: `main.tex` (Section 5.2, lines 1182–1326).

- Lines 1190–1206: `sum_aperyMin_pow_eq_sum_stirlingSecond` (recalling
  `AddSubmonoid.sum_aperyMin_pow_eq_sum_stirlingSecond` from `AperyInvariants`),
  `numericalFrobenius_eq_natDegree_aperyPolynomial`,
  `numericalGenus_eq_eval_one_derivative_aperyPolynomial`,
  `gapPowerSum_one_eq_eval_one_derivative_aperyPolynomial`.
- Lines 1215–1251 (`\label{gnsssmula}` and binomial moment):
  `AddSubmonoid.gapPolynomial_eq_ratFunc_sub_aperyPolynomial` and
  `AddSubmonoid.factorial_mul_gapBinomialMoment_eq_evalAt_ratFunc` (from `AperyInvariants`),
  `iterate_derivation_mul`, `iterate_derivation_inv_one_sub_X`, `derivation_gapPolynomial_ratFunc`,
  `iterate_derivation_gapPolynomial_ratFunc`, `numericalFrobenius_eq_natDegree_gapPolynomial`,
  `numericalGenus_eq_evalAt_constTerm_gapPolynomial`,
  `gapPowerSum_one_eq_evalAt_constTerm_derivation`, `gapPowerSum_eq_sum_stirlingSecond_evalAt`,
  `gapPowerSum_eq_sum_stirlingSecond_constTerm`,
  `gapWeightedPowerSum_eq_sum_stirlingSecond_gapPolynomial` (recalling
  `AddSubmonoid.gapWeightedPowerSum_eq_sum_stirlingSecond`),
  `gapWeightedPowerSum_eq_sum_stirlingSecond_ratFunc_mul`,
  `gapBinomialMoment_eq_evalAt_constTerm_derivation`.
- Example (lines 1254–1326): `aperyPolynomial_arithProg_ratFunc`, `arithProgDerivTerm`,
  `arithProgDerivTerm_def`, `derivation_aperyPolynomial_arithProg_eq_sum`,
  `constTerm_expLaurentHom_arithProgDerivTerm₁`, `evalAt_one_derivation_aperyPolynomial_arithProg`
  (recovering `numericalGenus_arithProg`).

Note on generality: the example formulas (lines 1254–1326) hold for all `1 ≤ a` and `h : ℕ`
without requiring `k ≤ a - 1` or `1 ≤ h`.

## Formalization notes

1. In Section 5.2 (lines 1199–1206), the Sylvester sum formula prints `+(a^2 - 1)/2` instead of
   `+(a^2 - 1)/12` (`gapPowerSum_one_eq_eval_one_derivative_aperyPolynomial`); on `⟨3, 5⟩`, the
   unrepaired expression gives `52/3 ≠ 14`.
2. In `\label{gnsssmula}` (lines 1227 and 1239–1244), the weighted power-sum identity omits the
   factor `λ^k` inside `∑ k, S(μ, k) * λ^k * g^{(k)}(λ)` (on `⟨3, 5⟩` with `μ = 1` and `λ = -1`,
   omitting `λ^k` yields `2 ≠ -2`); `gapWeightedPowerSum_eq_sum_stirlingSecond_gapPolynomial` and
   `gapWeightedPowerSum_eq_sum_stirlingSecond_ratFunc_mul` restore `w ^ k` (`lam ^ k`) and hold for
   all weights `w` (`lam`) and `μ : ℕ`.
-/

public section

open scoped LaurentPolynomial LaurentSeries PowerSeries Polynomial

namespace Papers.arxiv_2303_07149

open AddSubmonoid

section CommonHelpers

private lemma ratFunc_X_ne_zero (K : Type*) [Field K] : (RatFunc.X : RatFunc K) ≠ 0 := by
  rw [← RatFunc.algebraMap_X]
  exact RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero

private lemma one_sub_X_pow_ne_zero (K : Type*) [Field K] {n : ℕ} (hn : 0 < n) :
    (1 - (RatFunc.X : RatFunc K) ^ n) ≠ 0 := by
  have hpoly : (1 - Polynomial.X ^ n : K[X]) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun P : K[X] ↦ P.coeff 0) h0
    simp [hn.ne] at hev
  rw [← map_one (algebraMap K[X] (RatFunc K)), ← RatFunc.algebraMap_X, ← map_pow, ← map_sub]
  exact RatFunc.algebraMap_ne_zero hpoly

private lemma iterate_derivation_algebraMap (K : Type*) [Field K] (P : K[X]) (m : ℕ) :
    ((RatFunc.derivation K)^[m]) (algebraMap K[X] (RatFunc K) P) =
      algebraMap K[X] (RatFunc K) ((Polynomial.derivative^[m]) P) := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, RatFunc.derivation_algebraMap, ih]

private lemma denom_eval_one_iterate_derivation_algebraMap {K : Type*} [Field K] (P : K[X])
    (m : ℕ) :
    (((RatFunc.derivation K)^[m]) (algebraMap K[X] (RatFunc K) P)).denom.eval 1 ≠ 0 := by
  rw [iterate_derivation_algebraMap, RatFunc.denom_algebraMap]
  simp

private lemma derivation_X_pow (K : Type*) [Field K] (n : ℕ) :
    RatFunc.derivation K ((RatFunc.X : RatFunc K) ^ n) =
      (n : RatFunc K) * (RatFunc.X : RatFunc K) ^ n / (RatFunc.X : RatFunc K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(RatFunc.derivation K).map_one_eq_zero]
  · rw [RatFunc.derivation_pow, RatFunc.derivation_X, mul_one]
    have hX : (RatFunc.X : RatFunc K) ≠ 0 := ratFunc_X_ne_zero K
    calc (n : RatFunc K) * (RatFunc.X : RatFunc K) ^ (n - 1)
        = (n : RatFunc K) * ((RatFunc.X : RatFunc K) ^ (n - 1) * RatFunc.X) / RatFunc.X := by
          field_simp [hX]
      _ = (n : RatFunc K) * (RatFunc.X : RatFunc K) ^ n / RatFunc.X := by
          rw [← pow_succ, Nat.sub_add_cancel hn]

end CommonHelpers

section AperyPolynomialInvariants

/-- Stirling–derivative identity for Apéry power sums: for any numerical semigroup `S`, positive
`d ∈ S`, commutative semiring `R`, and `μ : ℕ`,
`∑ r ∈ range d, (S.aperyMin d r : R) ^ μ = ∑ k ∈ range (μ + 1), S(μ, k) * (D^k A_{S, d})(1)`. -/
theorem sum_aperyMin_pow_eq_sum_stirlingSecond (R : Type*) [CommSemiring R]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ S) (hd_pos : 0 < d)
    (μ : ℕ) :
    ∑ r ∈ Finset.range d, (S.aperyMin d r : R) ^ μ =
      ∑ k ∈ Finset.range (μ + 1), (Nat.stirlingSecond μ k : R) *
        ((Polynomial.derivative^[k]) (S.aperyPolynomial R d)).eval 1 :=
  AddSubmonoid.sum_aperyMin_pow_eq_sum_stirlingSecond hS hd hd_pos μ

/-- For any numerical semigroup `S`, positive `a ∈ S`, and nontrivial semiring `K`,
`S.aperyPolynomial K a` is nonzero and
`S.numericalFrobenius = ((S.aperyPolynomial K a).natDegree : ℤ) - a`. -/
theorem numericalFrobenius_eq_natDegree_aperyPolynomial (K : Type*) [Semiring K] [Nontrivial K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {a : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) :
    S.numericalFrobenius = ((S.aperyPolynomial K a).natDegree : ℤ) - a := by
  classical
  let M : ℕ := (Finset.range a).sup (S.aperyMin a)
  obtain ⟨r₀, _, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range a)
    ⟨0, Finset.mem_range.mpr ha_pos⟩ (S.aperyMin a)
  have hcoeff : (S.aperyPolynomial K a).coeff M = 1 := by
    rw [coeff_aperyPolynomial hS a M, ite_eq_left]
    simpa [M, hmax] using aperyMin_mem_aperySet hS ha ha_pos r₀
  have hle : M ≤ (S.aperyPolynomial K a).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  have hge : (S.aperyPolynomial K a).natDegree ≤ M := by
    rw [aperyPolynomial_eq_sum_range K hS ha ha_pos]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦
      (Polynomial.natDegree_X_pow_le _).trans (Finset.le_sup hr)
  rw [numericalFrobenius_eq_sup_aperyMin hS ha ha_pos]
  change (M : ℤ) - a = _
  rw [le_antisymm hle hge]

/-- For any numerical semigroup `S` and positive `a ∈ S`,
`(S.numericalGenus : ℚ) = ((Polynomial.derivative (S.aperyPolynomial ℚ a)).eval 1) / a -
((a : ℚ) - 1) / 2`. -/
theorem numericalGenus_eq_eval_one_derivative_aperyPolynomial {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {a : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) :
    (S.numericalGenus : ℚ) =
      ((Polynomial.derivative (S.aperyPolynomial ℚ a)).eval 1) / a - ((a : ℚ) - 1) / 2 := by
  have h1 := sum_aperyMin_pow_eq_sum_stirlingSecond (R := ℚ) hS ha ha_pos 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
    Function.iterate_one, (by decide : Nat.stirlingSecond 1 0 = 0),
    (by decide : Nat.stirlingSecond 1 1 = 1), Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at h1
  rw [numericalGenus_eq_sum_aperyMin hS ha ha_pos, h1]

/-- Repaired Sylvester sum formula in terms of derivatives of the Apéry polynomial at `1`:
for any numerical semigroup `S` and positive `a ∈ S`, `(S.gapPowerSum 1 : ℚ)` equals
`f''(1) / (2 * a) - ((a - 1) / (2 * a)) * f'(1) + (a ^ 2 - 1) / 12`. -/
theorem gapPowerSum_one_eq_eval_one_derivative_aperyPolynomial {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {a : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) :
    (S.gapPowerSum 1 : ℚ) =
      ((Polynomial.derivative^[2] (S.aperyPolynomial ℚ a)).eval 1) / (2 * a) -
        ((a : ℚ) - 1) / (2 * a) * ((Polynomial.derivative (S.aperyPolynomial ℚ a)).eval 1) +
        ((a : ℚ) ^ 2 - 1) / 12 := by
  have h1 := sum_aperyMin_pow_eq_sum_stirlingSecond (R := ℚ) hS ha ha_pos 1
  have h2 := sum_aperyMin_pow_eq_sum_stirlingSecond (R := ℚ) hS ha ha_pos 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
    Function.iterate_one, (by decide : Nat.stirlingSecond 1 0 = 0),
    (by decide : Nat.stirlingSecond 1 1 = 1), (by decide : Nat.stirlingSecond 2 0 = 0),
    (by decide : Nat.stirlingSecond 2 1 = 1), (by decide : Nat.stirlingSecond 2 2 = 1),
    Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at h1 h2
  rw [gapPowerSum_one_eq_sum_aperyMin hS ha ha_pos, h1, h2]
  field_simp [Nat.cast_ne_zero.mpr ha_pos.ne']
  ring

end AperyPolynomialInvariants

section GapGeneratingSeries

/-- General Leibniz rule for iterates of `RatFunc.derivation K` on `RatFunc K` over any field `K`.
-/
theorem iterate_derivation_mul {K : Type*} [Field K] (k : ℕ) (f g : RatFunc K) :
    ((RatFunc.derivation K)^[k]) (f * g) =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : RatFunc K) * ((RatFunc.derivation K)^[i]) f *
          ((RatFunc.derivation K)^[k - i]) g := by
  rw [Derivation.iterate_apply_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [nsmul_eq_mul, mul_assoc]

/-- Iterated derivative of `(1 - RatFunc.X)⁻¹` over any field `K`, yielding
`(k.factorial : RatFunc K) / (1 - RatFunc.X) ^ (k + 1)`. -/
theorem iterate_derivation_inv_one_sub_X {K : Type*} [Field K] (k : ℕ) :
    ((RatFunc.derivation K)^[k]) ((1 - RatFunc.X : RatFunc K)⁻¹) =
      (k.factorial : RatFunc K) / (1 - RatFunc.X : RatFunc K) ^ (k + 1) := by
  induction k with
  | zero => simp [one_div]
  | succ k ih =>
    have h1X : (1 - RatFunc.X : RatFunc K) ≠ 0 := by
      simpa using one_sub_X_pow_ne_zero K (n := 1) (by decide)
    rw [Function.iterate_succ_apply', ih, RatFunc.derivation_div,
      (RatFunc.derivation K).map_natCast, zero_mul, zero_sub, RatFunc.derivation_pow,
      map_sub, (RatFunc.derivation K).map_one_eq_zero, RatFunc.derivation_X, zero_sub,
      Nat.factorial_succ]
    push_cast; field_simp [h1X]; ring

private lemma iterate_derivation_sub {K : Type*} [Field K] (k : ℕ) (f g : RatFunc K) :
    ((RatFunc.derivation K)^[k]) (f - g) =
      ((RatFunc.derivation K)^[k]) f - ((RatFunc.derivation K)^[k]) g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_sub]

/-- First-order `RatFunc.derivation` of the rational-function representation of `S.gapPolynomial K`
for any numerical semigroup `S`, positive `a ∈ S`, and field `K`. -/
theorem derivation_gapPolynomial_ratFunc {K : Type*} [Field K] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {a : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) :
    RatFunc.derivation K (algebraMap K[X] (RatFunc K) (S.gapPolynomial K)) =
      1 / (1 - RatFunc.X) ^ 2 -
        algebraMap K[X] (RatFunc K) (Polynomial.derivative (S.aperyPolynomial K a)) /
          (1 - RatFunc.X ^ a) -
        (a : RatFunc K) * algebraMap K[X] (RatFunc K) (S.aperyPolynomial K a) *
          RatFunc.X ^ (a - 1) / (1 - RatFunc.X ^ a) ^ 2 := by
  rw [gapPolynomial_eq_ratFunc_sub_aperyPolynomial hS ha ha_pos, map_sub, RatFunc.derivation_inv,
    RatFunc.derivation_div, map_sub, map_sub, (RatFunc.derivation K).map_one_eq_zero,
    RatFunc.derivation_X, RatFunc.derivation_pow, RatFunc.derivation_X,
    RatFunc.derivation_algebraMap]
  field_simp [one_sub_X_pow_ne_zero K (n := 1) (by decide), one_sub_X_pow_ne_zero K ha_pos]
  ring

/-- Higher-order Leibniz formula for `((RatFunc.derivation K)^[k])` applied to `S.gapPolynomial K`
for any numerical semigroup `S`, positive `a ∈ S`, field `K`, and `k : ℕ`. -/
theorem iterate_derivation_gapPolynomial_ratFunc {K : Type*} [Field K] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {a : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) (k : ℕ) :
    ((RatFunc.derivation K)^[k]) (algebraMap K[X] (RatFunc K) (S.gapPolynomial K)) =
      (k.factorial : RatFunc K) / (1 - RatFunc.X) ^ (k + 1) -
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : RatFunc K) *
            ((RatFunc.derivation K)^[i]) ((1 - RatFunc.X ^ a : RatFunc K)⁻¹) *
            algebraMap K[X] (RatFunc K) ((Polynomial.derivative^[k - i]) (S.aperyPolynomial K a))
    := by
  rw [gapPolynomial_eq_ratFunc_sub_aperyPolynomial hS ha ha_pos, iterate_derivation_sub,
    iterate_derivation_inv_one_sub_X,
    show algebraMap K[X] (RatFunc K) (S.aperyPolynomial K a) / (1 - RatFunc.X ^ a) =
        (1 - RatFunc.X ^ a : RatFunc K)⁻¹ * algebraMap K[X] (RatFunc K) (S.aperyPolynomial K a)
      by rw [div_eq_mul_inv, mul_comm],
    iterate_derivation_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [iterate_derivation_algebraMap]

/-- For any proper numerical semigroup `S` (`S ≠ ⊤`) and any nontrivial semiring `K`,
`S.gapPolynomial K` is nonzero and `S.numericalFrobenius = ((S.gapPolynomial K).natDegree : ℤ)`.
-/
theorem numericalFrobenius_eq_natDegree_gapPolynomial (K : Type*) [Semiring K] [Nontrivial K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.numericalFrobenius = ((S.gapPolynomial K).natDegree : ℤ) := by
  classical
  set g : ℕ := S.numericalFrobenius.toNat
  have hg_eq : (g : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hne)
  obtain ⟨hg_not, hgt⟩ := (numericalFrobenius_eq_natCast_iff S g).mp hg_eq.symm
  have hcoeff : (S.gapPolynomial K).coeff g = 1 := by
    rw [coeff_gapPolynomial hS g, ite_eq_right hg_not]
  have hle : g ≤ (S.gapPolynomial K).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  have hge : (S.gapPolynomial K).natDegree ≤ g :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      rw [coeff_gapPolynomial hS n, ite_eq_left (hgt n hn)]
  rw [← hg_eq, le_antisymm hle hge]

/-- For any numerical semigroup `S` and characteristic-zero field `K`, `S.numericalGenus` equals
both `RatFunc.evalAt 1` and `LaurentSeries.constTerm ∘ expLaurentHom` applied to
`S.gapPolynomial K`. -/
theorem numericalGenus_eq_evalAt_constTerm_gapPolynomial {K : Type*} [Field K] [CharZero K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    (S.numericalGenus : K) =
        RatFunc.evalAt 1 (algebraMap K[X] (RatFunc K) (S.gapPolynomial K)) ∧
      (S.numericalGenus : K) =
        LaurentSeries.constTerm
          (expLaurentHom (algebraMap K[X] (RatFunc K) (S.gapPolynomial K))) := by
  have hev : RatFunc.evalAt 1 (algebraMap K[X] (RatFunc K) (S.gapPolynomial K)) =
      (S.numericalGenus : K) := by
    rw [RatFunc.evalAt_algebraMap, eval_one_gapPolynomial hS]
  exact ⟨hev.symm, hev.symm.trans (evalAt_one_eq_constTerm_expLaurentHom
    (denom_eval_one_iterate_derivation_algebraMap (S.gapPolynomial K) 0))⟩

/-- For any submonoid `S : AddSubmonoid ℕ` and characteristic-zero field `K`, `S.gapPowerSum 1`
equals both `RatFunc.evalAt 1` and `LaurentSeries.constTerm ∘ expLaurentHom` of
`RatFunc.derivation K (algebraMap K[X] (RatFunc K) (S.gapPolynomial K))`. -/
theorem gapPowerSum_one_eq_evalAt_constTerm_derivation {K : Type*} [Field K] [CharZero K]
    (S : AddSubmonoid ℕ) :
    (S.gapPowerSum 1 : K) =
        RatFunc.evalAt 1
          (RatFunc.derivation K (algebraMap K[X] (RatFunc K) (S.gapPolynomial K))) ∧
      (S.gapPowerSum 1 : K) =
        LaurentSeries.constTerm
          (expLaurentHom
            (RatFunc.derivation K (algebraMap K[X] (RatFunc K) (S.gapPolynomial K)))) := by
  have h1 := gapWeightedPowerSum_eq_sum_stirlingSecond_ratFunc (K := K) S 1 1
  simp only [gapWeightedPowerSum_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    (by decide : Nat.stirlingSecond 1 0 = 0), (by decide : Nat.stirlingSecond 1 1 = 1),
    Nat.cast_zero, zero_mul, Nat.cast_one, one_pow, one_mul, Function.iterate_one] at h1
  exact ⟨h1, h1.trans (evalAt_one_eq_constTerm_expLaurentHom
    (denom_eval_one_iterate_derivation_algebraMap (S.gapPolynomial K) 1))⟩

/-- Stirling–derivative identity for gap power sums via `RatFunc.evalAt 1`: for any
`S : AddSubmonoid ℕ`, `μ : ℕ`, and field `K`,
`(S.gapPowerSum μ : K) = ∑ k ∈ range (μ + 1), S(μ, k) * evalAt 1 (D^[k] g)`. -/
theorem gapPowerSum_eq_sum_stirlingSecond_evalAt {K : Type*} [Field K]
    (S : AddSubmonoid ℕ) (μ : ℕ) :
    (S.gapPowerSum μ : K) =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : K) *
          RatFunc.evalAt 1
            (((RatFunc.derivation K)^[k])
              (algebraMap K[X] (RatFunc K) (S.gapPolynomial K))) := by
  simpa using gapWeightedPowerSum_eq_sum_stirlingSecond_ratFunc (K := K) S μ 1

/-- Constant-term Stirling identity for gap power sums: for any `S : AddSubmonoid ℕ`, `μ : ℕ`,
and characteristic-zero field `K`, `(S.gapPowerSum μ : K)` equals
`∑ k ∈ Finset.range (μ + 1), (Nat.stirlingSecond μ k : K) * constTerm (expLaurentHom (D^[k] g))`.
-/
theorem gapPowerSum_eq_sum_stirlingSecond_constTerm {K : Type*} [Field K] [CharZero K]
    (S : AddSubmonoid ℕ) (μ : ℕ) :
    (S.gapPowerSum μ : K) =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : K) *
          LaurentSeries.constTerm
            (expLaurentHom
              (((RatFunc.derivation K)^[k])
                (algebraMap K[X] (RatFunc K) (S.gapPolynomial K)))) := by
  have h := gapWeightedPowerSum_eq_sum_stirlingSecond_ratFunc (K := K) S μ 1
  rw [gapWeightedPowerSum_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, evalAt_one_eq_constTerm_expLaurentHom
    (denom_eval_one_iterate_derivation_algebraMap (S.gapPolynomial K) k)]

/-- Repaired weighted gap power-sum Stirling identity for `S.gapPolynomial`: over any commutative
semiring `R`, `S.gapWeightedPowerSum μ w = ∑ k ∈ range (μ + 1), S(μ, k) * w ^ k * (D^k g)(w)`. -/
theorem gapWeightedPowerSum_eq_sum_stirlingSecond_gapPolynomial {R : Type*} [CommSemiring R]
    (S : AddSubmonoid ℕ) (μ : ℕ) (w : R) :
    S.gapWeightedPowerSum μ w =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : R) * w ^ k *
          ((Polynomial.derivative^[k]) (S.gapPolynomial R)).eval w :=
  AddSubmonoid.gapWeightedPowerSum_eq_sum_stirlingSecond S μ w

/-- Repaired weighted gap power-sum Stirling identity in `RatFunc K`: for any numerical semigroup
`S`, positive `a ∈ S`, field `K`, `μ : ℕ`, and weight `lam : K`, `S.gapWeightedPowerSum μ lam`
equals the `lam ^ k`-weighted Stirling sum of `evalAt lam` of `D^[k]` on
`(1 - X)⁻¹ - A_{S, a}(X) / (1 - X^a)`. -/
theorem gapWeightedPowerSum_eq_sum_stirlingSecond_ratFunc_mul {K : Type*} [Field K]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {a : ℕ} (ha : a ∈ S) (ha_pos : 0 < a)
    (μ : ℕ) (lam : K) :
    S.gapWeightedPowerSum μ lam =
      ∑ k ∈ Finset.range (μ + 1),
        (Nat.stirlingSecond μ k : K) * lam ^ k *
          RatFunc.evalAt lam
            (((RatFunc.derivation K)^[k])
              ((1 - RatFunc.X)⁻¹ -
                algebraMap K[X] (RatFunc K) (S.aperyPolynomial K a) / (1 - RatFunc.X ^ a))) := by
  rw [← gapPolynomial_eq_ratFunc_sub_aperyPolynomial hS ha ha_pos]
  exact gapWeightedPowerSum_eq_sum_stirlingSecond_ratFunc S μ lam

/-- For any `S : AddSubmonoid ℕ`, `μ : ℕ`, and characteristic-zero field `K`,
`S.gapBinomialMoment μ` equals `(μ! : K)⁻¹` times both `RatFunc.evalAt 1` and
`LaurentSeries.constTerm ∘ expLaurentHom` of
`((RatFunc.derivation K)^[μ]) (algebraMap K[X] (RatFunc K) (S.gapPolynomial K))`. -/
theorem gapBinomialMoment_eq_evalAt_constTerm_derivation {K : Type*} [Field K] [CharZero K]
    (S : AddSubmonoid ℕ) (μ : ℕ) :
    (S.gapBinomialMoment μ : K) =
        (Nat.factorial μ : K)⁻¹ *
          RatFunc.evalAt 1
            (((RatFunc.derivation K)^[μ]) (algebraMap K[X] (RatFunc K) (S.gapPolynomial K))) ∧
      (S.gapBinomialMoment μ : K) =
        (Nat.factorial μ : K)⁻¹ *
          LaurentSeries.constTerm
            (expLaurentHom
              (((RatFunc.derivation K)^[μ]) (algebraMap K[X] (RatFunc K) (S.gapPolynomial K))))
    := by
  have h1 : (S.gapBinomialMoment μ : K) =
      (Nat.factorial μ : K)⁻¹ *
        RatFunc.evalAt 1
          (((RatFunc.derivation K)^[μ]) (algebraMap K[X] (RatFunc K) (S.gapPolynomial K))) := by
    rw [← factorial_mul_gapBinomialMoment_eq_evalAt_ratFunc (K := K) S μ, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero μ)), one_mul]
  exact ⟨h1, by
    rw [h1, evalAt_one_eq_constTerm_expLaurentHom
      (denom_eval_one_iterate_derivation_algebraMap (S.gapPolynomial K) μ)]⟩

end GapGeneratingSeries

section ArithProgExample

private lemma setGcd_arithProg {a h d k : ℕ} (had : a.Coprime d) (hk : 1 ≤ k) :
    Nat.setGcd (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1)))) = 1 := by
  refine Nat.dvd_one.mp ?_
  set c := Nat.setGcd (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))
  have hca : c ∣ a := Nat.setGcd_dvd_of_mem (Set.mem_insert a _)
  have hmem : h * a + d * (0 + 1) ∈
      insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))) :=
    Set.mem_insert_of_mem a ⟨⟨0, hk⟩, rfl⟩
  have hcg0 : c ∣ h * a + d := by simpa using Nat.setGcd_dvd_of_mem hmem
  rw [← had.gcd_eq_one]
  exact Nat.dvd_gcd hca ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hca h)).mpr hcg0)

private lemma sum_range_ratFunc_X_pow {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d) :
    ∑ i ∈ Finset.range n, (RatFunc.X : RatFunc K) ^ (d * i) =
      (1 - (RatFunc.X : RatFunc K) ^ (d * n)) / (1 - (RatFunc.X : RatFunc K) ^ d) := by
  have hgeom := mul_geom_sum ((RatFunc.X : RatFunc K) ^ d) n
  have hpow : ∑ i ∈ Finset.range n, ((RatFunc.X : RatFunc K) ^ d) ^ i =
      ∑ i ∈ Finset.range n, (RatFunc.X : RatFunc K) ^ (d * i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul]
  rw [hpow, ← pow_mul] at hgeom
  exact eq_div_of_mul_eq (one_sub_X_pow_ne_zero K hd) (by linear_combination -hgeom)

private lemma sum_Icc_one_ratFunc_X_pow {K : Type*} [Field K] {d : ℕ} (hd : 0 < d) (A n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (RatFunc.X : RatFunc K) ^ (A + d * j) =
      (RatFunc.X : RatFunc K) ^ (A + d) * (1 - RatFunc.X ^ (d * n)) /
        (1 - RatFunc.X ^ d) := by
  have hsum : ∑ j ∈ Finset.Icc 1 n, (RatFunc.X : RatFunc K) ^ (A + d * j) =
      (RatFunc.X : RatFunc K) ^ (A + d) *
        ∑ j ∈ Finset.range n, (RatFunc.X : RatFunc K) ^ (d * j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ h1 _ h2 h ↦ by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by omega⟩)
      fun j hj ↦ by
        rw [← pow_add, show A + d + d * (j - 1) = A + d * j by
          rw [add_assoc, ← mul_one_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hj).1]]
  rw [hsum, sum_range_ratFunc_X_pow hd, mul_div_assoc']

private lemma sum_Icc_block_tail_ratFunc {K : Type*} [Field K] {a h d k s r₁ : ℕ} (hk : 1 ≤ k)
    (hr₁ : r₁ < k) :
    ∑ r ∈ Finset.Icc 1 (s * k + r₁),
        (RatFunc.X : RatFunc K) ^ (h * a * ((r + k - 1) / k) + d * r) =
      (∑ m ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 k,
          (RatFunc.X : RatFunc K) ^ ((m + 1) * h * a + d * (m * k) + d * j)) +
        ∑ j ∈ Finset.Icc 1 r₁,
          (RatFunc.X : RatFunc K) ^ ((s + 1) * h * a + d * (s * k) + d * j) := by
  have reidx_block : ∀ (m L : ℕ), L ≤ k →
      ∑ r ∈ Finset.Icc (m * k + 1) (m * k + L),
          (RatFunc.X : RatFunc K) ^ (h * a * ((r + k - 1) / k) + d * r) =
        ∑ j ∈ Finset.Icc 1 L,
          (RatFunc.X : RatFunc K) ^ ((m + 1) * h * a + d * (m * k) + d * j) := fun m L hL ↦ by
    refine Finset.sum_bij (fun r _ ↦ r - m * k)
      (fun r hr ↦ by simp only [Finset.mem_Icc] at hr ⊢; omega)
      (fun _ h1 _ h2 h ↦ by simp only [Finset.mem_Icc] at h1 h2; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        exact ⟨m * k + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun r hr ↦ by
        simp only [Finset.mem_Icc] at hr
        rw [show (r + k - 1) / k = m + 1 by
          rw [show r + k - 1 = (r - m * k - 1) + (m + 1) * k by rw [add_mul, one_mul]; omega,
            Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]]
        congr 1
        have hr_eq : m * k + (r - m * k) = r := Nat.add_sub_cancel' (by omega)
        calc h * a * (m + 1) + d * r = (m + 1) * h * a + d * (m * k + (r - m * k)) := by
              rw [hr_eq]; ring
          _ = (m + 1) * h * a + d * (m * k) + d * (r - m * k) := by ring
  have hD : Disjoint (Finset.Icc 1 (s * k)) (Finset.Icc (s * k + 1) (s * k + r₁)) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [show Finset.Icc 1 (s * k + r₁) =
      Finset.Icc 1 (s * k) ∪ Finset.Icc (s * k + 1) (s * k + r₁) by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union hD, reidx_block s r₁ hr₁.le]
  congr 1; clear hr₁ hD
  induction s with
  | zero => simp
  | succ s ih =>
    have hDs : Disjoint (Finset.Icc 1 (s * k)) (Finset.Icc (s * k + 1) ((s + 1) * k)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [show Finset.Icc 1 ((s + 1) * k) =
        Finset.Icc 1 (s * k) ∪ Finset.Icc (s * k + 1) ((s + 1) * k) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; rw [add_mul, one_mul]; omega,
      Finset.sum_union hDs, ih, Finset.sum_range_succ,
      show (s + 1) * k = s * k + k by rw [add_mul, one_mul], reidx_block s k le_rfl]

/-- Rational-function identity in `RatFunc K` for the Apéry polynomial of an almost arithmetic
sequence `closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))` under
`a.Coprime d`, `1 ≤ a`, `1 ≤ d`, `1 ≤ k`, and `a - 1 = s * k + r₁` (`r₁ < k`). -/
theorem aperyPolynomial_arithProg_ratFunc {K : Type*} [Field K] {a h d k s r₁ : ℕ}
    (had : a.Coprime d) (ha : 1 ≤ a) (hd : 1 ≤ d) (hk : 1 ≤ k) (hdiv : a - 1 = s * k + r₁)
    (hr₁ : r₁ < k) :
    algebraMap K[X] (RatFunc K)
        ((AddSubmonoid.closure (insert a
          (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))).aperyPolynomial K a) =
      1 +
        (1 - (RatFunc.X : RatFunc K) ^ (d * k)) / (1 - RatFunc.X ^ d) *
            ((RatFunc.X ^ (h * a + d) * (1 - RatFunc.X ^ ((h * a + d * k) * s))) /
              (1 - RatFunc.X ^ (h * a + d * k))) +
          RatFunc.X ^ ((s + 1) * h * a + d * (s * k + 1)) *
            ((1 - RatFunc.X ^ (d * r₁)) / (1 - RatFunc.X ^ d)) := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_arithProg had hk)
  rw [aperyPolynomial_eq_sum_range K hS (AddSubmonoid.subset_closure (Set.mem_insert a _)) ha,
    ← sum_aperyMin_mul _ ha had, map_sum,
    show Finset.range a = insert 0 (Finset.Ico 1 a) by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), mul_zero, aperyMin_zero_right, pow_zero, map_one,
    show Finset.Ico 1 a = Finset.Icc 1 (s * k + r₁) by
      ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega,
    Finset.sum_congr rfl fun r hr ↦ by
      rw [aperyMin_arithProg had hk (by have := Finset.mem_Icc.mp hr; omega),
        map_pow, RatFunc.algebraMap_X],
    sum_Icc_block_tail_ratFunc hk hr₁]
  have h1 : ∀ m ∈ Finset.range s,
      ∑ j ∈ Finset.Icc 1 k, (RatFunc.X : RatFunc K) ^ ((m + 1) * h * a + d * (m * k) + d * j) =
        (RatFunc.X : RatFunc K) ^ (h * a + d) * (1 - RatFunc.X ^ (d * k)) / (1 - RatFunc.X ^ d) *
          (RatFunc.X : RatFunc K) ^ ((h * a + d * k) * m) := fun m _ ↦ by
    rw [sum_Icc_one_ratFunc_X_pow hd,
      show (m + 1) * h * a + d * (m * k) + d = (h * a + d) + (h * a + d * k) * m by ring,
      pow_add]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
    sum_range_ratFunc_X_pow (by have := Nat.mul_pos hd hk; omega),
    sum_Icc_one_ratFunc_X_pow hd,
    show (s + 1) * h * a + d * (s * k) + d = (s + 1) * h * a + d * (s * k + 1) by ring]
  ring

/-- The eight explicit rational-function summands `f₁, ..., f₈` arising from differentiating the
rational-function formula for the Apéry polynomial of an almost arithmetic sequence. -/
noncomputable def arithProgDerivTerm (K : Type*) [Field K] (a h d k s r₁ : ℕ) :
    Fin 8 → RatFunc K :=
  ![-((RatFunc.X : RatFunc K) ^ (d * k) * ((d * k : ℕ) : RatFunc K) * RatFunc.X ^ (a * h + d) *
        (1 - RatFunc.X ^ ((a * h + d * k) * s)) /
      (RatFunc.X * (1 - RatFunc.X ^ d) * (1 - RatFunc.X ^ (a * h + d * k)))),
    (1 - (RatFunc.X : RatFunc K) ^ (d * k)) * RatFunc.X ^ (a * h + d) *
        (1 - RatFunc.X ^ ((a * h + d * k) * s)) * RatFunc.X ^ d * (d : RatFunc K) /
      ((1 - RatFunc.X ^ d) ^ 2 * (1 - RatFunc.X ^ (a * h + d * k)) * RatFunc.X),
    (1 - (RatFunc.X : RatFunc K) ^ (d * k)) * RatFunc.X ^ (a * h + d) *
        ((a * h + d : ℕ) : RatFunc K) * (1 - RatFunc.X ^ ((a * h + d * k) * s)) /
      (RatFunc.X * (1 - RatFunc.X ^ d) * (1 - RatFunc.X ^ (a * h + d * k))),
    -((1 - (RatFunc.X : RatFunc K) ^ (d * k)) * RatFunc.X ^ (a * h + d) *
        RatFunc.X ^ ((a * h + d * k) * s) * (((a * h + d * k) * s : ℕ) : RatFunc K) /
      (RatFunc.X * (1 - RatFunc.X ^ d) * (1 - RatFunc.X ^ (a * h + d * k)))),
    (1 - (RatFunc.X : RatFunc K) ^ (d * k)) * RatFunc.X ^ (a * h + d) *
        (1 - RatFunc.X ^ ((a * h + d * k) * s)) * RatFunc.X ^ (a * h + d * k) *
        ((a * h + d * k : ℕ) : RatFunc K) /
      ((1 - RatFunc.X ^ d) * (1 - RatFunc.X ^ (a * h + d * k)) ^ 2 * RatFunc.X),
    (RatFunc.X : RatFunc K) ^ (h * (s + 1) * a + d * (k * s + 1)) *
        ((h * (s + 1) * a + d * (k * s + 1) : ℕ) : RatFunc K) *
        (1 - RatFunc.X ^ (d * r₁)) /
      (RatFunc.X * (1 - RatFunc.X ^ d)),
    -((RatFunc.X : RatFunc K) ^ (h * (s + 1) * a + d * (k * s + 1)) *
        RatFunc.X ^ (d * r₁) * ((d * r₁ : ℕ) : RatFunc K) /
      (RatFunc.X * (1 - RatFunc.X ^ d))),
    (RatFunc.X : RatFunc K) ^ (h * (s + 1) * a + d * (k * s + 1)) *
        (1 - RatFunc.X ^ (d * r₁)) * RatFunc.X ^ d * (d : RatFunc K) /
      ((1 - RatFunc.X ^ d) ^ 2 * RatFunc.X)]

/-- Definitional formula for `arithProgDerivTerm`. -/
theorem arithProgDerivTerm_def (K : Type*) [Field K] (a h d k s r₁ : ℕ) (i : Fin 8) :
    arithProgDerivTerm K a h d k s r₁ i =
      ![-((RatFunc.X : RatFunc K) ^ (d * k) * ((d * k : ℕ) : RatFunc K) *
            RatFunc.X ^ (a * h + d) * (1 - RatFunc.X ^ ((a * h + d * k) * s)) /
          (RatFunc.X * (1 - RatFunc.X ^ d) * (1 - RatFunc.X ^ (a * h + d * k)))),
        (1 - (RatFunc.X : RatFunc K) ^ (d * k)) * RatFunc.X ^ (a * h + d) *
            (1 - RatFunc.X ^ ((a * h + d * k) * s)) * RatFunc.X ^ d * (d : RatFunc K) /
          ((1 - RatFunc.X ^ d) ^ 2 * (1 - RatFunc.X ^ (a * h + d * k)) * RatFunc.X),
        (1 - (RatFunc.X : RatFunc K) ^ (d * k)) * RatFunc.X ^ (a * h + d) *
            ((a * h + d : ℕ) : RatFunc K) * (1 - RatFunc.X ^ ((a * h + d * k) * s)) /
          (RatFunc.X * (1 - RatFunc.X ^ d) * (1 - RatFunc.X ^ (a * h + d * k))),
        -((1 - (RatFunc.X : RatFunc K) ^ (d * k)) * RatFunc.X ^ (a * h + d) *
            RatFunc.X ^ ((a * h + d * k) * s) * (((a * h + d * k) * s : ℕ) : RatFunc K) /
          (RatFunc.X * (1 - RatFunc.X ^ d) * (1 - RatFunc.X ^ (a * h + d * k)))),
        (1 - (RatFunc.X : RatFunc K) ^ (d * k)) * RatFunc.X ^ (a * h + d) *
            (1 - RatFunc.X ^ ((a * h + d * k) * s)) * RatFunc.X ^ (a * h + d * k) *
            ((a * h + d * k : ℕ) : RatFunc K) /
          ((1 - RatFunc.X ^ d) * (1 - RatFunc.X ^ (a * h + d * k)) ^ 2 * RatFunc.X),
        (RatFunc.X : RatFunc K) ^ (h * (s + 1) * a + d * (k * s + 1)) *
            ((h * (s + 1) * a + d * (k * s + 1) : ℕ) : RatFunc K) *
            (1 - RatFunc.X ^ (d * r₁)) /
          (RatFunc.X * (1 - RatFunc.X ^ d)),
        -((RatFunc.X : RatFunc K) ^ (h * (s + 1) * a + d * (k * s + 1)) *
            RatFunc.X ^ (d * r₁) * ((d * r₁ : ℕ) : RatFunc K) /
          (RatFunc.X * (1 - RatFunc.X ^ d))),
        (RatFunc.X : RatFunc K) ^ (h * (s + 1) * a + d * (k * s + 1)) *
            (1 - RatFunc.X ^ (d * r₁)) * RatFunc.X ^ d * (d : RatFunc K) /
          ((1 - RatFunc.X ^ d) ^ 2 * RatFunc.X)] i := by
  simp only [arithProgDerivTerm]

/-- Explicit eight-term derivative decomposition for the Apéry polynomial of an almost arithmetic
sequence `closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))` under
`a.Coprime d`, `1 ≤ a`, `1 ≤ d`, `1 ≤ k`, and `a - 1 = s * k + r₁` (`r₁ < k`). -/
theorem derivation_aperyPolynomial_arithProg_eq_sum {K : Type*} [Field K] {a h d k s r₁ : ℕ}
    (had : a.Coprime d) (ha : 1 ≤ a) (hd : 1 ≤ d) (hk : 1 ≤ k) (hdiv : a - 1 = s * k + r₁)
    (hr₁ : r₁ < k) :
    RatFunc.derivation K
        (algebraMap K[X] (RatFunc K)
          ((AddSubmonoid.closure (insert a
            (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))).aperyPolynomial K a)) =
      ∑ i : Fin 8, arithProgDerivTerm K a h d k s r₁ i := by
  rw [aperyPolynomial_arithProg_ratFunc had ha hd hk hdiv hr₁,
    show h * a + d = a * h + d by ring,
    show h * a + d * k = a * h + d * k by ring,
    show (s + 1) * h * a + d * (s * k + 1) = h * (s + 1) * a + d * (k * s + 1) by ring]
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := ratFunc_X_ne_zero K
  have hXd : (1 - (RatFunc.X : RatFunc K) ^ d) ≠ 0 := one_sub_X_pow_ne_zero K hd
  have hXdk : (1 - (RatFunc.X : RatFunc K) ^ (a * h + d * k)) ≠ 0 :=
    one_sub_X_pow_ne_zero K (by have := Nat.mul_pos hd hk; omega)
  have hT1 :
      RatFunc.derivation K
          ((1 - (RatFunc.X : RatFunc K) ^ (d * k)) / (1 - RatFunc.X ^ d) *
            ((RatFunc.X ^ (a * h + d) * (1 - RatFunc.X ^ ((a * h + d * k) * s))) /
              (1 - RatFunc.X ^ (a * h + d * k)))) =
        arithProgDerivTerm K a h d k s r₁ 0 + arithProgDerivTerm K a h d k s r₁ 1 +
          arithProgDerivTerm K a h d k s r₁ 2 + arithProgDerivTerm K a h d k s r₁ 3 +
          arithProgDerivTerm K a h d k s r₁ 4 := by
    simp only [Derivation.leibniz, smul_eq_mul, RatFunc.derivation_div, map_sub,
      (RatFunc.derivation K).map_one_eq_zero, derivation_X_pow, zero_sub,
      arithProgDerivTerm_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hX, hXd, hXdk]; ring
  have hT2 :
      RatFunc.derivation K
          ((RatFunc.X : RatFunc K) ^ (h * (s + 1) * a + d * (k * s + 1)) *
            ((1 - RatFunc.X ^ (d * r₁)) / (1 - RatFunc.X ^ d))) =
        arithProgDerivTerm K a h d k s r₁ 5 + arithProgDerivTerm K a h d k s r₁ 6 +
          arithProgDerivTerm K a h d k s r₁ 7 := by
    simp only [Derivation.leibniz, smul_eq_mul, RatFunc.derivation_div, map_sub,
      (RatFunc.derivation K).map_one_eq_zero, derivation_X_pow, zero_sub,
      arithProgDerivTerm_def, Fin.isValue, Matrix.cons_val]
    field_simp [hX, hXd]; ring
  rw [map_add, map_add, (RatFunc.derivation K).map_one_eq_zero, zero_add, hT1, hT2,
    Fin.sum_univ_eight]
  ring

/-- Exact constant-term evaluation of the first derivative summand `arithProgDerivTerm ... 0`
via exponential substitution and Bernoulli expansion. -/
theorem constTerm_expLaurentHom_arithProgDerivTerm₁ {K : Type*} [Field K] [CharZero K]
    {a h d k s r₁ : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    LaurentSeries.constTerm (expLaurentHom (arithProgDerivTerm K a h d k s r₁ 0)) =
      (k : K) * s / 2 * (a * h * s + d * k * s + a * h + d * k + d - 2) := by
  let e₁ : ℤ := ((d * k + (a * h + d) : ℕ) : ℤ) - 1
  let e₂ : ℤ := e₁ + (((a * h + d * k) * s : ℕ) : ℤ)
  let L : LaurentPolynomial K :=
    LaurentPolynomial.C (-((d * k : ℕ) : K)) * (LaurentPolynomial.T e₁ - LaurentPolynomial.T e₂)
  let b : Fin 2 → ℤ := ![d, ((a * h + d * k : ℕ) : ℤ)]
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := ratFunc_X_ne_zero K
  have hL : arithProgDerivTerm K a h d k s r₁ 0 =
      PaperLib.RatFunc.laurentPolyAlgHom K L / ∏ j : Fin 2, (1 - RatFunc.X ^ b j) := by
    simp only [arithProgDerivTerm_def, L, e₂, e₁, b, Fin.isValue, Matrix.cons_val_zero,
      Fin.prod_univ_two, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_sub,
      PaperLib.RatFunc.laurentPolyAlgHom_C, PaperLib.RatFunc.laurentPolyAlgHom_T,
      zpow_add₀ hX, zpow_sub₀ hX, zpow_one, zpow_natCast, pow_add]
    rw [show RatFunc.C (-((d * k : ℕ) : K)) = -((d * k : ℕ) : RatFunc K) by
      rw [map_neg, ← RatFunc.algebraMap_eq_C, map_natCast]]
    field_simp [hX]
  have hb0 : b 0 ≠ 0 := by simp [b]; omega
  have hb1 : b 1 ≠ 0 := by
    simp only [b, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, Int.natCast_eq_zero]
    have := Nat.mul_pos hd hk; omega
  have hb : ∀ j : Fin 2, b j ≠ 0 := fun j ↦ by fin_cases j <;> [exact hb0; exact hb1]
  have hcoeffL : ∀ n : ℕ, PowerSeries.coeff n (laurentPolyExpSeries L) =
      -(d * k : K) * ((e₁ : K) ^ n - (e₂ : K) ^ n) * (n.factorial : K)⁻¹ := fun n ↦ by
    have hpow : ∀ c : K, ∀ e : ℤ,
        laurentPolyExpSeries (LaurentPolynomial.C c * LaurentPolynomial.T e) =
          c • PowerSeries.rescale (e : K) (PowerSeries.exp K) := fun c e ↦ by
      rw [laurentPolyExpSeries_def, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (zero_smul K (PowerSeries.rescale (e : K) (PowerSeries.exp K)))]
    rw [show L = LaurentPolynomial.C (-(d * k : K)) * LaurentPolynomial.T e₁ -
        LaurentPolynomial.C (-(d * k : K)) * LaurentPolynomial.T e₂ by simp [L, mul_sub],
      laurentPolyExpSeries_sub, hpow, hpow, map_sub, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      exp_coeff_div_factorial]
    ring
  let P₀ := invOneSubExpFactor K (b 0)
  let P₁ := invOneSubExpFactor K (b 1)
  rw [hL, constTerm_expLaurentHom_div_prod_one_sub L hb, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, hcoeffL 0, hcoeffL 1, hcoeffL 2,
    Fin.prod_univ_two]
  change _ * PowerSeries.coeff 2 (P₀ * P₁) + _ * PowerSeries.coeff 1 (P₀ * P₁) +
      _ * PowerSeries.coeff 0 (P₀ * P₁) = _
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 from rfl, P₀, P₁, coeff_invOneSubExpFactor hb0, coeff_invOneSubExpFactor hb1]
  norm_num [bernoulli_zero, bernoulli_one, zpow_neg_one, Nat.factorial_two, b]
  push_cast [e₁, e₂]
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAK : ((a : K) * h + d * k) ≠ 0 := by
    exact_mod_cast (by have := Nat.mul_pos hd hk; omega : a * h + d * k ≠ 0)
  field_simp [hdK, hAK]; ring

/-- Constant-term sum and evaluation at `1` for the first derivative of the Apéry polynomial of an
almost arithmetic sequence, matching `∑ i : Fin 8, constTerm (expLaurentHom (f i))`. -/
theorem evalAt_one_derivation_aperyPolynomial_arithProg {K : Type*} [Field K] [CharZero K]
    {a h d k s r₁ : ℕ} (had : a.Coprime d) (ha : 1 ≤ a) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hdiv : a - 1 = s * k + r₁) (hr₁ : r₁ < k) :
    RatFunc.evalAt 1
        (RatFunc.derivation K
          (algebraMap K[X] (RatFunc K)
            ((AddSubmonoid.closure (insert a
              (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))).aperyPolynomial K a))) =
      ∑ i : Fin 8,
        LaurentSeries.constTerm (expLaurentHom (arithProgDerivTerm K a h d k s r₁ i)) ∧
    (∑ i : Fin 8,
        LaurentSeries.constTerm (expLaurentHom (arithProgDerivTerm K a h d k s r₁ i))) =
      (a : K) * ((a : K) - 1) * d / 2 + h * a * (s + 1) * ((a : K) - 1 - k * s / 2) := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin k ↦ h * a + d * (i.1 + 1))))
  have hev : RatFunc.evalAt 1
      (RatFunc.derivation K (algebraMap K[X] (RatFunc K) (S.aperyPolynomial K a))) =
      ∑ i : Fin 8,
        LaurentSeries.constTerm (expLaurentHom (arithProgDerivTerm K a h d k s r₁ i)) :=
    evalAt_one_sum_eq_sum_constTerm_expLaurentHom
      (derivation_aperyPolynomial_arithProg_eq_sum had ha hd hk hdiv hr₁)
      (denom_eval_one_iterate_derivation_algebraMap _ 1)
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_arithProg had hk)
  have hq_gen := numericalGenus_eq_eval_one_derivative_aperyPolynomial hS
    (AddSubmonoid.subset_closure (Set.mem_insert a _)) ha
  have hs_eq : (a - 1) / k = s := by
    rw [hdiv, mul_comm s k, Nat.mul_add_div hk, Nat.div_eq_of_lt hr₁, add_zero]
  rw [numericalGenus_arithProg (h := h) had ha hk, hs_eq] at hq_gen
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_deriv : (Polynomial.derivative (S.aperyPolynomial ℚ a)).eval 1 =
      (a : ℚ) * ((a : ℚ) - 1) * d / 2 + h * a * (s + 1) * ((a : ℚ) - 1 - k * s / 2) := by
    field_simp [ha0] at hq_gen ⊢; linarith
  have hK_deriv :
      RatFunc.evalAt 1
          (RatFunc.derivation K (algebraMap K[X] (RatFunc K) (S.aperyPolynomial K a))) =
        algebraMap ℚ K ((Polynomial.derivative (S.aperyPolynomial ℚ a)).eval 1) := by
    rw [RatFunc.derivation_algebraMap, RatFunc.evalAt_algebraMap,
      ← map_aperyPolynomial (algebraMap ℚ K) S a, Polynomial.derivative_map, Polynomial.eval_map,
      ← map_one (algebraMap ℚ K), Polynomial.eval₂_hom]
  refine ⟨hev, ?_⟩
  rw [← hev, hK_deriv, hq_deriv]
  simp [map_add, map_sub, map_mul, map_div₀]

end ArithProgExample

section Witnesses

private lemma isNumericalSemigroup_three_five :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)

private lemma numericalGaps_three_five :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalGaps = {1, 2, 4, 7} := by
  ext n
  have hf := frobeniusNumber_iff.mp
    (frobeniusNumber_pair (m := 3) (n := 5) (by decide) (by decide) (by decide))
  by_cases hn : n ≤ 7
  · simp only [mem_numericalGaps, mem_closure_pair, smul_eq_mul]
    interval_cases n <;> norm_num
    all_goals first | omega | exact ⟨1, 0, rfl⟩ | exact ⟨0, 1, rfl⟩ | exact ⟨2, 0, rfl⟩
  · have hmem := hf.2 n (by omega)
    simp only [mem_numericalGaps, hmem, not_true, Set.mem_insert_iff, Set.mem_singleton_iff,
      false_iff]
    omega

private lemma gapPolynomial_three_five (K : Type*) [Semiring K] :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPolynomial K =
      Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.X ^ 7 := by
  have hfin : isNumericalSemigroup_three_five.finite_numericalGaps.toFinset = {1, 2, 4, 7} := by
    ext n; simp [numericalGaps_three_five]
  rw [gapPolynomial_of_isNumericalSemigroup K isNumericalSemigroup_three_five, hfin,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, pow_one]
  abel

private lemma sum_stirlingSecond_evalAt_neg_one_gapPolynomial_three_five :
    ∑ k ∈ Finset.range 2, (Nat.stirlingSecond 1 k : ℚ) *
        RatFunc.evalAt (-1)
          (((RatFunc.derivation ℚ)^[k])
            (algebraMap ℚ[X] (RatFunc ℚ)
              ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPolynomial ℚ))) = 2 := by
  rw [gapPolynomial_three_five]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    (by decide : Nat.stirlingSecond 1 0 = 0), (by decide : Nat.stirlingSecond 1 1 = 1),
    Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, Function.iterate_one,
    iterate_derivation_algebraMap, RatFunc.evalAt_algebraMap, Polynomial.derivative_add,
    Polynomial.derivative_X_pow, Polynomial.derivative_X]
  norm_num

private lemma aperyPolynomial_three_five_eval_one :
    ((Polynomial.derivative
        ((AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1 = 15) ∧
      ((Polynomial.derivative^[2]
        ((AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1 = 110) := by
  have hS := isNumericalSemigroup_three_five
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) := AddSubmonoid.subset_closure (by simp)
  have hap3 : (AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3 =
      1 + Polynomial.X ^ 5 + Polynomial.X ^ 10 := by
    have h1 : (AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyMin 3 1 = 10 := by
      refine (aperyMin_eq_iff hS (by decide) 1 10).mpr ⟨⟨?_, by decide⟩, fun s ⟨hs, hmod⟩ ↦ ?_⟩
      · simpa [smul_eq_mul] using nsmul_mem
          (AddSubmonoid.subset_closure (by simp : (5 : ℕ) ∈ ({3, 5} : Set ℕ))) 2
      · by_contra! hlt
        have hgap : s ∈ (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalGaps := by
          rw [numericalGaps_three_five]
          have : s % 3 = 1 := hmod
          rcases show s = 1 ∨ s = 4 ∨ s = 7 by omega with rfl | rfl | rfl <;> simp
        rw [mem_numericalGaps] at hgap; exact hgap hs
    have h2 : (AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyMin 3 2 = 5 := by
      refine (aperyMin_eq_iff hS (by decide) 2 5).mpr
        ⟨⟨AddSubmonoid.subset_closure (by simp), by decide⟩, fun s ⟨hs, hmod⟩ ↦ ?_⟩
      by_contra! hlt
      have hgap : s ∈ (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalGaps := by
        rw [numericalGaps_three_five]
        have : s % 3 = 2 := hmod
        rw [show s = 2 by omega]; simp
      rw [mem_numericalGaps] at hgap; exact hgap hs
    rw [aperyPolynomial_eq_sum_range ℚ hS h3 (by decide), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, aperyMin_zero_right _ 3, h1, h2, pow_zero]
    ring
  rw [hap3]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    Polynomial.derivative_add, Polynomial.derivative_one, zero_add, Polynomial.derivative_X_pow]
  norm_num

/-- Positive witness on `A = (3, 5)` for the generating-function and constant-term identities,
along with sharpness checks showing `+(a^2 - 1)/2` and omitting `λ^k` fail on `⟨3, 5⟩`. -/
theorem generatingFunctions_three_five_witness :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalFrobenius = 7 ∧
      (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalGenus = 4 ∧
      (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPowerSum 1 = 14 ∧
      (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℚ) = -2 ∧
      (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapBinomialMoment 2 = 28 ∧
      ((Polynomial.derivative^[2] ((AddSubmonoid.closure ({3,
        5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1) /
          (2 * 3) -
        ((3 : ℚ) - 1) / (2 * 3) *
          ((Polynomial.derivative ((AddSubmonoid.closure ({3,
            5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1) +
        ((3 : ℚ) ^ 2 - 1) / 2 ≠ 14 ∧
      ∑ k ∈ Finset.range 2, (Nat.stirlingSecond 1 k : ℚ) *
          RatFunc.evalAt (-1)
            (((RatFunc.derivation ℚ)^[k])
              (algebraMap ℚ[X] (RatFunc ℚ) ((AddSubmonoid.closure ({3,
                5} : Set ℕ)).gapPolynomial ℚ))) ≠
        -2 := by
  have hS := isNumericalSemigroup_three_five
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) := AddSubmonoid.subset_closure (by simp)
  have hne : AddSubmonoid.closure ({3, 5} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℕ) ∈ (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalGaps := by
      rw [numericalGaps_three_five]; simp
    rw [mem_numericalGaps] at h1; exact h1 (htop ▸ trivial)
  obtain ⟨hd1, hd2⟩ := aperyPolynomial_three_five_eval_one
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [hd1, hd2]; norm_num,
    by rw [sum_stirlingSecond_evalAt_neg_one_gapPolynomial_three_five]; norm_num⟩
  · rw [numericalFrobenius_eq_natDegree_gapPolynomial ℚ hS hne, gapPolynomial_three_five,
      show (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4 +
        Polynomial.X ^ 7 : ℚ[X]).natDegree = 7 by compute_degree!]
    rfl
  · have hq := numericalGenus_eq_eval_one_derivative_aperyPolynomial hS h3 (by decide)
    rw [hd1] at hq; norm_num at hq; exact Nat.cast_injective hq
  · have hq := gapPowerSum_one_eq_eval_one_derivative_aperyPolynomial hS h3 (by decide)
    rw [hd1, hd2] at hq; norm_num at hq; exact Nat.cast_injective hq
  · rw [gapWeightedPowerSum_eq_sum_stirlingSecond_ratFunc_mul hS h3 (by decide) 1 (-1),
      ← gapPolynomial_eq_ratFunc_sub_aperyPolynomial hS h3 (by decide), gapPolynomial_three_five]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      (by decide : Nat.stirlingSecond 1 0 = 0), (by decide : Nat.stirlingSecond 1 1 = 1),
      Nat.cast_zero, zero_mul, Nat.cast_one, pow_one, one_mul, Function.iterate_one,
      iterate_derivation_algebraMap, RatFunc.evalAt_algebraMap, Polynomial.derivative_add,
      Polynomial.derivative_X_pow, Polynomial.derivative_X]
    norm_num
  · have hq := (gapBinomialMoment_eq_evalAt_constTerm_derivation (K := ℚ)
      (AddSubmonoid.closure ({3, 5} : Set ℕ)) 2).1
    rw [gapPolynomial_three_five, iterate_derivation_algebraMap, RatFunc.evalAt_algebraMap] at hq
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Nat.factorial_two] at hq
    norm_num at hq; exact Nat.cast_injective hq

/-- Positive witness for `A = (5, 7, 9)` (`a = 5, h = 1, d = 2, k = 2, s = 2, r₁ = 0`):
exercises `constTerm_expLaurentHom_arithProgDerivTerm₁ = 54`,
`evalAt_one_derivation_aperyPolynomial_arithProg = 50`, and recovers `numericalGenus = 8`. -/
theorem arithProg_deriv_constTerm_witness :
    LaurentSeries.constTerm
        (expLaurentHom (arithProgDerivTerm ℚ 5 1 2 2 2 0 0)) = 54 ∧
      RatFunc.evalAt 1
          (RatFunc.derivation ℚ
            (algebraMap ℚ[X] (RatFunc ℚ)
              ((AddSubmonoid.closure ({5, 7, 9} : Set ℕ)).aperyPolynomial ℚ 5))) =
        50 ∧
      (AddSubmonoid.closure ({5, 7, 9} : Set ℕ)).numericalGenus = 8 := by
  have hset : ({5, 7, 9} : Set ℕ) =
      insert 5 (Set.range (fun i : Fin 2 ↦ 1 * 5 + 2 * (i.1 + 1))) := by
    ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]; constructor
    · rintro (rfl | rfl | rfl); exacts [Or.inl rfl, Or.inr ⟨0, by decide⟩, Or.inr ⟨1, by decide⟩]
    · rintro (rfl | ⟨i, rfl⟩); exacts [Or.inl rfl, by fin_cases i <;> decide]
  have hev := evalAt_one_derivation_aperyPolynomial_arithProg (K := ℚ) (a := 5) (h := 1)
    (d := 2) (k := 2) (s := 2) (r₁ := 0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rw [← hset] at hev
  have h50 : RatFunc.evalAt 1
      (RatFunc.derivation ℚ
        (algebraMap ℚ[X] (RatFunc ℚ)
          ((AddSubmonoid.closure ({5, 7, 9} : Set ℕ)).aperyPolynomial ℚ 5))) = 50 := by
    rw [hev.1, hev.2]; norm_num
  have hS : (AddSubmonoid.closure ({5, 7, 9} : Set ℕ)).IsNumericalSemigroup := by
    rw [hset, isNumericalSemigroup_closure_iff]; exact setGcd_arithProg (by decide) (by decide)
  refine ⟨by rw [constTerm_expLaurentHom_arithProgDerivTerm₁ (by decide) (by decide)]; norm_num,
    h50, ?_⟩
  have hq := numericalGenus_eq_eval_one_derivative_aperyPolynomial hS
    (AddSubmonoid.subset_closure (by simp : (5 : ℕ) ∈ ({5, 7, 9} : Set ℕ))) (by decide)
  have hd50 := h50
  rw [RatFunc.derivation_algebraMap, RatFunc.evalAt_algebraMap] at hd50
  rw [hd50] at hq; norm_num at hq; exact Nat.cast_injective hq

end Witnesses

end Papers.arxiv_2303_07149
