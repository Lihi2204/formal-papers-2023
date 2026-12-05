module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, Charles Helou, "Variations on
   a result of Granville about polynomial invariance", arXiv:2303.12523 (v1),
   https://arxiv.org/abs/2303.12523v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2303_12523.MultivariateVariation
public import Papers.arxiv_2303_12523.CatalanIdentity

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Cauchy Polynomials, Symmetric Power Quotients, and Polynomial Expansion in `b`

Formalization of the `History` and `Remarks` sections of Haddad and Helou
(`arXiv:2303.12523v1`), covering `F_p(x, y)`, `K_p(t)`, `C_p(x, y)`, the symmetric power
quotients `E_{2,p}(x, y)` and `E_{3,p}(x, y, z)`, the polynomial expansion of `E_{3,p}` in
`b = z(x + y + z)` over `ℤ[x, y]`, and the coefficient identities for `a_n` and `a_{n-1}`.

All declarations reside in `Papers.arxiv_2303_12523` and rely only on standard Lean axioms.

## Main declarations

* `cauchyF`, `cauchyK`, `cauchyExp`, `cauchyPoly`, `cauchyPoly₂`, `cauchyK_eq_factorization`,
  `cauchyF_eq_factorization`: Cauchy polynomials and factorizations for primes `p > 3`.
* `cauchyE2`, `cauchyE2_eq_factorization`, `cauchyE2_eq_sum`, `cauchyH3`, `cauchyE3`,
  `cauchyH3_eq_mul_cauchyE3`, `cauchyE3_eq_cauchyE2_add_X_mul`, `cauchyE3_fraction_single_sums`,
  `cauchyE3_fraction_double_sums`: bivariate and trivariate quotients and rational forms.
* `cauchyE3_bPoly`, `cauchyE3_bCoeff`, `cauchyE3_bCoeff_last_add_mul`, `cauchyE2_second_coeff`,
  `cauchyE3_bCoeff_penult_first_coeff`: monic degree-`(p - 3)/2` expansion in `b = z(x + y + z)`.

## Source correspondence

* `main.tex` (`arXiv:2303.12523v1`, `History` & `Remarks`,
  lines 40–120).
-/

public section

namespace Papers.arxiv_2303_12523

private lemma mvPoly_natCast_ne_zero (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (p : MvPolynomial (Fin n) ℤ) ≠ 0 := by
  rw [← MvPolynomial.C_eq_natCast]
  exact MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp.pos))

private lemma frac_div_of_mul_eq {R : Type*} [CommRing R] [IsDomain R] {a b c : R}
    (hb : b ≠ 0) (h : b * c = a) :
    algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b =
      algebraMap R (FractionRing R) c := by
  rw [← h, map_mul]
  exact mul_div_cancel_left₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hb))

section CauchyUnivariateAndBivariate

/-- The homogeneous bivariate power-difference polynomial `F_p(x, y) = (x + y)^p - x^p - y^p`. -/
noncomputable def cauchyF (R : Type*) [CommRing R] (p : ℕ) : MvPolynomial (Fin 2) R :=
  (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p - MvPolynomial.X 0 ^ p - MvPolynomial.X 1 ^ p
theorem cauchyF_def (R : Type*) [CommRing R] (p : ℕ) :
    cauchyF R p = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p -
      MvPolynomial.X 0 ^ p - MvPolynomial.X 1 ^ p := by rfl
/-- The univariate polynomial `K_p(t) = (t + 1)^p - t^p - 1`. -/
noncomputable def cauchyK (R : Type*) [CommRing R] (p : ℕ) : Polynomial R :=
  (Polynomial.X + 1) ^ p - Polynomial.X ^ p - 1
theorem cauchyK_def (R : Type*) [CommRing R] (p : ℕ) :
    cauchyK R p = (Polynomial.X + 1) ^ p - Polynomial.X ^ p - 1 := by rfl

/-- Coefficient formula for `K_p(t)` when `1 ≤ p`. -/
theorem coeff_cauchyK (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    (cauchyK R p).coeff k = if 1 ≤ k ∧ k < p then (p.choose k : R) else 0 := by
  rw [cauchyK_def, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_add_one_pow,
    Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases hk0 : k = 0
  · subst hk0; simp [(Nat.ne_of_gt hp).symm]
  · by_cases hkp : k = p
    · subst hkp; simp [hk0]
    · by_cases hlt : k < p
      · have hcond : 1 ≤ k ∧ k < p := ⟨by omega, hlt⟩; simp [hk0, hkp, hcond]
      · have hcond : ¬ (1 ≤ k ∧ k < p) := by omega
        simp [hk0, hkp, hcond, Nat.choose_eq_zero_of_lt (by omega : p < k)]

/-- Binomial expansion `K_p(t) = ∑_{k=1}^{p-1} (p.choose k) t^k` for `1 ≤ p` (`main.tex:47`). -/
theorem cauchyK_eq_sum (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    cauchyK R p = ∑ k ∈ Finset.Ico 1 p, (p.choose k : Polynomial R) * Polynomial.X ^ k := by
  ext n; rw [coeff_cauchyK R hp n, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_Ico]

/-- Over a characteristic-zero ring, `deg K_p = p - 1` for `2 ≤ p`. -/
theorem cauchyK_natDegree (R : Type*) [CommRing R] [CharZero R]
    {p : ℕ} (hp : 2 ≤ p) : (cauchyK R p).natDegree = p - 1 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn; rw [coeff_cauchyK R (by omega)]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)
  · rw [coeff_cauchyK R (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))

/-- Homogenizing `K_p(t)` to degree `p` recovers `F_p(x, y)`. -/
theorem homogenize_cauchyK (R : Type*) [CommRing R] (p : ℕ) :
    (cauchyK R p).homogenize p = cauchyF R p := by
  cases p with
  | zero => simp [cauchyK_def, cauchyF_def]
  | succ m =>
    apply Polynomial.homogenize_eq_of_isHomogeneous
    · rw [cauchyF_def]
      have h0 := MvPolynomial.isHomogeneous_X R (0 : Fin 2)
      have h1 := MvPolynomial.isHomogeneous_X R (1 : Fin 2)
      exact ((by simpa only [one_mul] using (h0.add h1).pow (m + 1) :
        ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ (m + 1)).IsHomogeneous
          (m + 1)).sub (by simpa only [one_mul] using h0.pow (m + 1))).sub
        (by simpa only [one_mul] using h1.pow (m + 1))
    · simp [cauchyF_def, cauchyK_def]
/-- Dehomogenizing `F_p(x, y)` at `(t, 1)` gives `K_p(t)`. -/
@[simp]
theorem aeval_cauchyF_X_one (R : Type*) [CommRing R] (p : ℕ) :
    MvPolynomial.aeval ![Polynomial.X, 1] (cauchyF R p) = cauchyK R p := by
  simp [cauchyF_def, cauchyK_def]

/-- In `FractionRing (MvPolynomial (Fin 2) R)`, `F_p(x, y) / y^p = K_p(x / y)` (`main.tex:47`). -/
theorem cauchyF_div_Y_pow_eq_aeval_cauchyK (R : Type*) [CommRing R] [IsDomain R] (p : ℕ) :
    let K := FractionRing (MvPolynomial (Fin 2) R)
    let x : K := algebraMap (MvPolynomial (Fin 2) R) K (MvPolynomial.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) R) K (MvPolynomial.X 1)
    algebraMap (MvPolynomial (Fin 2) R) K (cauchyF R p) / y ^ p =
      Polynomial.aeval (x / y) (cauchyK R p) := by
  intro K x y
  have hy : y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero 1))
  rw [cauchyF_def, cauchyK_def, map_sub, map_sub, map_pow, map_pow, map_pow, map_add]
  change ((x + y) ^ p - x ^ p - y ^ p) / y ^ p =
    Polynomial.aeval (x / y) ((Polynomial.X + 1) ^ p - Polynomial.X ^ p - 1)
  simp only [map_sub, map_pow, map_add, map_one, Polynomial.aeval_X]
  have h1 : (x / y + 1) ^ p * y ^ p = (x + y) ^ p := by
    rw [← mul_pow, add_mul, div_mul_cancel₀ _ hy, one_mul]
  have h2 : (x / y) ^ p * y ^ p = x ^ p := by rw [← mul_pow, div_mul_cancel₀ _ hy]
  rw [div_eq_iff (pow_ne_zero p hy), sub_mul, sub_mul, h1, h2, one_mul]

/-- `0` is a root of `K_p(t)` for `1 ≤ p`. -/
@[simp]
theorem cauchyK_eval_zero (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    (cauchyK R p).eval 0 = 0 := by rw [cauchyK_def]; simp [zero_pow (Nat.ne_of_gt hp)]
/-- `-1` is a root of `K_p(t)` when `p` is odd. -/
theorem cauchyK_eval_neg_one (R : Type*) [CommRing R] {p : ℕ} (hp : Odd p) :
    (cauchyK R p).eval (-1) = 0 := by
  rw [cauchyK_def]; simp [hp.neg_one_pow, zero_pow (Nat.ne_of_gt hp.pos)]
/-- Derivative formula `K'_p(t) = p ((t + 1)^{p-1} - t^{p-1})` for `1 ≤ p`. -/
theorem derivative_cauchyK (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    Polynomial.derivative (cauchyK R p) =
      (p : Polynomial R) * ((Polynomial.X + 1) ^ (p - 1) - Polynomial.X ^ (p - 1)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp) with ⟨m, rfl⟩
  rw [cauchyK_def, Polynomial.derivative_sub, Polynomial.derivative_sub,
    Polynomial.derivative_one, sub_zero, Polynomial.derivative_X_pow,
    Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_one, add_zero, mul_one, Polynomial.C_eq_natCast]; simp [mul_sub]
/-- `K'_p(0) = p` for `2 ≤ p`. -/
theorem derivative_cauchyK_eval_zero (R : Type*) [CommRing R] {p : ℕ} (hp : 2 ≤ p) :
    (Polynomial.derivative (cauchyK R p)).eval 0 = (p : R) := by
  rw [derivative_cauchyK R (by omega)]; simp [zero_pow (by omega : p - 1 ≠ 0)]
/-- `K'_p(-1) = -p` for odd `p ≥ 3`. -/
theorem derivative_cauchyK_eval_neg_one (R : Type*) [CommRing R] {p : ℕ}
    (hp_odd : Odd p) (hp : 3 ≤ p) :
    (Polynomial.derivative (cauchyK R p)).eval (-1) = -(p : R) := by
  rw [derivative_cauchyK R (by omega)]
  have hp1_even : Even (p - 1) := by obtain ⟨k, rfl⟩ := hp_odd; exact ⟨k, by omega⟩
  simp [zero_pow (by omega : p - 1 ≠ 0), hp1_even.neg_one_pow]
/-- `1` is not a root of `K_p(t)` for `2 ≤ p` over a characteristic-zero ring
(`README.md#formalization-notes` §4). -/
theorem cauchyK_eval_one_ne_zero (R : Type*) [CommRing R] [CharZero R]
    {p : ℕ} (hp : 2 ≤ p) : (cauchyK R p).eval 1 ≠ 0 := by
  have hlt : 2 < 2 ^ p := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : 1 < p)
  have hval : (cauchyK R p).eval 1 = ((2 ^ p - 2 : ℕ) : R) := by
    rw [cauchyK_def, Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_ofNat]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, one_pow]; ring
  rw [hval]; exact Nat.cast_ne_zero.mpr (by omega)

/-! ### Primitive cube roots of unity and multiplicity of `t^2 + t + 1` -/

private lemma isPrimitiveRoot_three_quadratic {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 3) : ζ ^ 2 + ζ + 1 = 0 := by
  have hsub : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
    calc (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hζ.pow_eq_one
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))

/-- For a primitive cube root of unity `ζ` and a prime `p > 3`, `K_p(ζ) = 0` (`main.tex:49`). -/
theorem cauchyK_eval_primitiveRoot_three {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 3) {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (cauchyK R p).eval ζ = 0 := by
  have hadd : ζ + 1 = -ζ ^ 2 :=
    eq_neg_of_add_eq_zero_left (by linear_combination isPrimitiveRoot_three_quadratic hζ)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hnot_dvd : ¬ (3 ∣ p) := fun hdvd ↦ by
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  have hquad_p := isPrimitiveRoot_three_quadratic ((hζ.pow_iff_coprime (by decide) p).mpr
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot_dvd).symm)
  rw [cauchyK_def, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, hadd, neg_pow, hp_odd.neg_one_pow, ← pow_mul, mul_comm 2 p, pow_mul]
  linear_combination -hquad_p

/-- Derivative `K'_p(ζ) = p ζ^{p-1}(ζ^{p-1} - 1)` at a primitive cube root `ζ` (`main.tex:50`). -/
theorem derivative_cauchyK_eval_primitiveRoot_three {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 3) {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (Polynomial.derivative (cauchyK R p)).eval ζ = (p : R) * ζ ^ (p - 1) * (ζ ^ (p - 1) - 1) := by
  have hadd : ζ + 1 = -ζ ^ 2 :=
    eq_neg_of_add_eq_zero_left (by linear_combination isPrimitiveRoot_three_quadratic hζ)
  have hp1_even : Even (p - 1) := by
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega); exact ⟨k, by omega⟩
  rw [derivative_cauchyK R (by omega), Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, hadd, neg_pow,
    hp1_even.neg_one_pow, one_mul, pow_right_comm ζ 2 (p - 1), sq]; ring

/-- Over a char-zero domain, `K'_p(ζ) = 0 ↔ p % 3 = 1`, equivalently `p % 6 = 1` (`main.tex:51`). -/
theorem derivative_cauchyK_eval_primitiveRoot_three_eq_zero_iff
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 3) {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ((Polynomial.derivative (cauchyK R p)).eval ζ = 0 ↔ p % 3 = 1) ∧
      (p % 3 = 1 ↔ p % 6 = 1) := by
  have hmod6 : p % 3 = 1 ↔ p % 6 = 1 := by obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega); omega
  refine ⟨?_, hmod6⟩
  rw [derivative_cauchyK_eval_primitiveRoot_three hζ hp hp3, mul_eq_zero, mul_eq_zero,
    or_iff_right (Nat.cast_ne_zero.mpr (by omega)),
    or_iff_right (pow_ne_zero _ (hζ.ne_zero (by decide))), sub_eq_zero, hζ.pow_eq_one_iff_dvd]
  omega

/-- Concrete specialization to `ζ₃ = exp(2πi / 3) ∈ ℂ` (`main.tex:48–51`). -/
theorem cauchyK_complex_primitiveRoot_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let ζ₃ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    IsPrimitiveRoot ζ₃ 3 ∧ (cauchyK ℂ p).eval ζ₃ = 0 ∧
      ((Polynomial.derivative (cauchyK ℂ p)).eval ζ₃ = 0 ↔ p % 6 = 1) := by
  intro ζ₃
  have hζ₃ : IsPrimitiveRoot ζ₃ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨h1, h2⟩ := derivative_cauchyK_eval_primitiveRoot_three_eq_zero_iff hζ₃ hp hp3
  exact ⟨hζ₃, cauchyK_eval_primitiveRoot_three hζ₃ hp hp3, h1.trans h2⟩

/-- The exponent `e ∈ {1, 2}` in Cauchy's factorization (`e = 2` if `p ≡ 1 (mod 6)`, `1` else). -/
def cauchyExp (p : ℕ) : ℕ := if p % 6 = 1 then 2 else 1
theorem cauchyExp_def (p : ℕ) : cauchyExp p = if p % 6 = 1 then 2 else 1 := by rfl
@[simp]
theorem cauchyExp_pos (p : ℕ) : 0 < cauchyExp p := by rw [cauchyExp_def]; split_ifs <;> omega
/-- The monic univariate polynomial factor `t (t + 1) (t^2 + t + 1)^e` in `ℤ[t]`. -/
noncomputable def cauchyMonicFactor (p : ℕ) : Polynomial ℤ :=
  Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) ^ cauchyExp p
theorem cauchyMonicFactor_def (p : ℕ) :
    cauchyMonicFactor p = Polynomial.X * (Polynomial.X + 1) *
      (Polynomial.X ^ 2 + Polynomial.X + 1) ^ cauchyExp p := by rfl
private lemma monic_and_natDegree_quad {S : Type*} [CommRing S] [Nontrivial S] (a b : S) :
    (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b).Monic ∧
      (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 2 := by
  have hlt : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree <
      (Polynomial.X ^ 2 : Polynomial S).natDegree := by
    rw [Polynomial.natDegree_X_pow]; exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt
      ((Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp))
      ((Polynomial.natDegree_C _).trans_lt (by decide)))
  refine ⟨?_, ?_⟩
  · simpa [add_assoc] using (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hlt)
  · simpa [add_assoc] using Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
private lemma monic_quad_three (R : Type*) [CommRing R] [Nontrivial R] :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial R).Monic := by
  simpa using (monic_and_natDegree_quad (1 : R) 1).1
theorem cauchyMonicFactor_monic (p : ℕ) : (cauchyMonicFactor p).Monic := by
  rw [cauchyMonicFactor_def]
  exact (Polynomial.monic_X.mul (by simpa using Polynomial.monic_X_add_C (1 : ℤ))).mul
    ((monic_quad_three ℤ).pow (cauchyExp p))
theorem natDegree_cauchyMonicFactor (p : ℕ) :
    (cauchyMonicFactor p).natDegree = 2 + 2 * cauchyExp p := by
  have hX1 : (Polynomial.X + 1 : Polynomial ℤ).Monic := by
    simpa using Polynomial.monic_X_add_C (1 : ℤ)
  have hdeg_quad : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).natDegree = 2 := by
    simpa using (monic_and_natDegree_quad (1 : ℤ) 1).2
  rw [cauchyMonicFactor_def,
    (Polynomial.monic_X.mul hX1).natDegree_mul ((monic_quad_three ℤ).pow (cauchyExp p)),
    Polynomial.monic_X.natDegree_mul hX1, Polynomial.natDegree_X,
    (by simp : (Polynomial.X + 1 : Polynomial ℤ).natDegree = 1),
    (monic_quad_three ℤ).natDegree_pow, hdeg_quad]; ring
private lemma quad_three_eq_prod_complex {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C ζ) * (Polynomial.X - Polynomial.C (ζ ^ 2)) := by
  have hmul : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ.pow_eq_one]
  have hsum : ζ + ζ ^ 2 = -1 :=
    eq_neg_of_add_eq_zero_left (by linear_combination isPrimitiveRoot_three_quadratic hζ)
  calc (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℂ)
      = Polynomial.X ^ 2 - Polynomial.C (ζ + ζ ^ 2) * Polynomial.X +
          Polynomial.C (ζ * ζ ^ 2) := by
        rw [hsum, hmul, map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
    _ = (Polynomial.X - Polynomial.C ζ) * (Polynomial.X - Polynomial.C (ζ ^ 2)) := by
        rw [map_add, map_mul]; ring
private lemma isRelPrime_X_sub_C {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsRelPrime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  intro d hda hdb
  have hd : d ∣ Polynomial.C (b - a) := by
    have hsub := dvd_sub hda hdb
    rwa [show (Polynomial.X - Polynomial.C a) - (Polynomial.X - Polynomial.C b) =
      Polynomial.C (b - a) by rw [map_sub]; ring] at hsub
  have hc_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hdeg0 : d.natDegree = 0 := Nat.eq_zero_of_le_zero
    ((Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr hc_ne)).trans (by simp))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
  have hd0 : d.coeff 0 ≠ 0 := fun h0 ↦ by
    have hd_zero : d = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero]
    rw [hd_zero] at hd; exact Polynomial.C_ne_zero.mpr hc_ne (zero_dvd_iff.mp hd)
  exact (isUnit_iff_ne_zero.mpr hd0).map Polynomial.C
private lemma X_sub_C_sq_dvd_of_eval_and_deriv_eq_zero {K : Type*} [Field K]
    {f : Polynomial K} {a : K} (hf0 : f.eval a = 0)
    (hf1 : (Polynomial.derivative f).eval a = 0) : (Polynomial.X - Polynomial.C a) ^ 2 ∣ f := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hf0
  have hderiv : (Polynomial.derivative f).eval a = q.eval a := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr (hderiv.symm.trans hf1)
  exact ⟨r, by rw [hq, hr, sq, mul_assoc]⟩
private lemma prime_dvd_cauchyK_int {p : ℕ} (hp : p.Prime) (hp1 : 1 ≤ p) :
    Polynomial.C (p : ℤ) ∣ cauchyK ℤ p := by
  rw [cauchyK_eq_sum ℤ hp1]; refine Finset.dvd_sum fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk; obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega) hk.2
  exact ⟨Polynomial.C (m : ℤ) * Polynomial.X ^ k, by
    rw [hm, Nat.cast_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, mul_assoc]⟩

/-- Divisibility of `K_p(t)` in `ℤ[t]` by `p t (t + 1) (t^2 + t + 1)^e` for prime `p > 3`
(`main.tex:52–53`). -/
theorem cauchyFactor_dvd_cauchyK {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Polynomial.C (p : ℤ) * Polynomial.X * (Polynomial.X + 1) *
      (Polynomial.X ^ 2 + Polynomial.X + 1) ^ cauchyExp p ∣ cauchyK ℤ p := by
  obtain ⟨M, hM⟩ := prime_dvd_cauchyK_int hp (by omega)
  have hmonic_dvd_K : cauchyMonicFactor p ∣ cauchyK ℤ p := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd (cauchyMonicFactor_monic p)]
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [Polynomial.map_zero, Polynomial.map_modByMonic (Int.castRingHom ℂ)
      (cauchyMonicFactor_monic p), Polynomial.modByMonic_eq_zero_iff_dvd
      ((cauchyMonicFactor_monic p).map (Int.castRingHom ℂ))]
    have hmapK : (cauchyK ℤ p).map (Int.castRingHom ℂ) = cauchyK ℂ p := by simp [cauchyK_def]
    have hmapF : (cauchyMonicFactor p).map (Int.castRingHom ℂ) = Polynomial.X *
        (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) ^ cauchyExp p := by
      simp [cauchyMonicFactor_def]
    rw [hmapK, hmapF]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hζ2 : IsPrimitiveRoot (ζ ^ 2) 3 := (hζ.pow_iff_coprime (by decide) 2).mpr (by decide)
    have h0_dvd : (Polynomial.X : Polynomial ℂ) ∣ cauchyK ℂ p := by
      simpa using Polynomial.dvd_iff_isRoot.mpr (cauchyK_eval_zero ℂ (by omega))
    have h1_dvd : (Polynomial.X + 1 : Polynomial ℂ) ∣ cauchyK ℂ p := by
      rw [show (Polynomial.X + 1 : Polynomial ℂ) = Polynomial.X - Polynomial.C (-1) by
        simp [sub_neg_eq_add]]
      exact Polynomial.dvd_iff_isRoot.mpr (cauchyK_eval_neg_one ℂ (hp.odd_of_ne_two (by omega)))
    have hroot_pow : ∀ {w : ℂ}, IsPrimitiveRoot w 3 →
        (Polynomial.X - Polynomial.C w) ^ cauchyExp p ∣ cauchyK ℂ p := fun {w} hw ↦ by
      rw [cauchyExp_def]; split_ifs with hmod6
      · obtain ⟨h1, h2⟩ := derivative_cauchyK_eval_primitiveRoot_three_eq_zero_iff hw hp hp3
        exact X_sub_C_sq_dvd_of_eval_and_deriv_eq_zero
          (cauchyK_eval_primitiveRoot_three hw hp hp3) ((h1.trans h2).mpr hmod6)
      · rw [pow_one]
        exact Polynomial.dvd_iff_isRoot.mpr (cauchyK_eval_primitiveRoot_three hw hp hp3)
    have hneq_ζ : ζ ≠ ζ ^ 2 := fun heq ↦ hζ.ne_one (by decide)
      (mul_left_cancel₀ (hζ.ne_zero (by decide)) (by rw [mul_one, ← sq, ← heq]))
    have hquad_dvd :
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℂ) ^ cauchyExp p ∣ cauchyK ℂ p := by
      rw [quad_three_eq_prod_complex hζ, mul_pow]
      exact ((isRelPrime_X_sub_C hneq_ζ).pow (m := cauchyExp p) (n := cauchyExp p)).mul_dvd
        (hroot_pow hζ) (hroot_pow hζ2)
    have hcop01 : IsRelPrime (Polynomial.X : Polynomial ℂ) (Polynomial.X + 1) := by
      convert isRelPrime_X_sub_C (by norm_num : (0 : ℂ) ≠ -1) using 1 <;> simp [sub_neg_eq_add]
    have hcop_quad : IsRelPrime (Polynomial.X * (Polynomial.X + 1) : Polynomial ℂ)
        ((Polynomial.X ^ 2 + Polynomial.X + 1) ^ cauchyExp p) := by
      refine IsRelPrime.pow_right ?_
      rw [show (Polynomial.X * (Polynomial.X + 1) : Polynomial ℂ) =
        (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C (-1)) by
        simp [sub_neg_eq_add], quad_three_eq_prod_complex hζ]
      have hw_ne : ∀ {w : ℂ}, IsPrimitiveRoot w 3 → (-1 : ℂ) ≠ w := fun hw h ↦ by
        have := hw.pow_eq_one; rw [← h] at this; norm_num at this
      exact ((isRelPrime_X_sub_C (hζ.ne_zero (by decide)).symm).mul_left
        (isRelPrime_X_sub_C (hw_ne hζ))).mul_right
        ((isRelPrime_X_sub_C (hζ2.ne_zero (by decide)).symm).mul_left
          (isRelPrime_X_sub_C (hw_ne hζ2)))
    exact hcop_quad.mul_dvd (hcop01.mul_dvd h0_dvd h1_dvd) hquad_dvd
  rw [hM] at hmonic_dvd_K
  have hmodM : M %ₘ cauchyMonicFactor p = 0 := by
    have hmul_p : Polynomial.C (p : ℤ) * (M %ₘ cauchyMonicFactor p) +
        cauchyMonicFactor p * (Polynomial.C (p : ℤ) * (M /ₘ cauchyMonicFactor p)) =
        Polynomial.C (p : ℤ) * M := by
      calc _ = Polynomial.C (p : ℤ) * (M %ₘ cauchyMonicFactor p +
              cauchyMonicFactor p * (M /ₘ cauchyMonicFactor p)) := by ring
        _ = Polynomial.C (p : ℤ) * M := by rw [Polynomial.modByMonic_add_div]
    have hdeg_lt : (Polynomial.C (p : ℤ) * (M %ₘ cauchyMonicFactor p)).degree <
        (cauchyMonicFactor p).degree := by
      have hle : (Polynomial.C (p : ℤ) * (M %ₘ cauchyMonicFactor p)).degree ≤
          (M %ₘ cauchyMonicFactor p).degree := by
        simpa [Polynomial.C_mul'] using Polynomial.degree_smul_le (p : ℤ) (M %ₘ cauchyMonicFactor p)
      exact hle.trans_lt (Polynomial.degree_modByMonic_lt M (cauchyMonicFactor_monic p))
    have hzero : Polynomial.C (p : ℤ) * (M %ₘ cauchyMonicFactor p) = 0 := by
      rw [← (Polynomial.div_modByMonic_unique _ _ (cauchyMonicFactor_monic p) ⟨hmul_p, hdeg_lt⟩).2,
        (Polynomial.modByMonic_eq_zero_iff_dvd (cauchyMonicFactor_monic p)).mpr hmonic_dvd_K]
    exact (mul_eq_zero.mp hzero).resolve_left (by simp [Nat.ne_of_gt hp.pos])
  obtain ⟨Q, hQ⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd (cauchyMonicFactor_monic p)).mp hmodM
  exact ⟨Q, by rw [hM, hQ, cauchyMonicFactor_def]; ring⟩

/-- The univariate Cauchy polynomial `C_p(t) ∈ ℤ[t]` (`main.tex:53–55`), satisfying
`K_p(t) = p t (t + 1) (t^2 + t + 1)^e C_p(t)` for primes `p > 3` and `0` otherwise. -/
noncomputable def cauchyPoly (p : ℕ) : Polynomial ℤ :=
  if h : p.Prime ∧ 3 < p then (cauchyFactor_dvd_cauchyK h.1 h.2).choose else 0
theorem cauchyPoly_def (p : ℕ) : cauchyPoly p =
    if h : p.Prime ∧ 3 < p then (cauchyFactor_dvd_cauchyK h.1 h.2).choose else 0 := by rfl

/-- Univariate factorization `K_p(t) = p t (t + 1) (t^2 + t + 1)^e C_p(t)` (`main.tex:53`). -/
theorem cauchyK_eq_factorization {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    cauchyK ℤ p = Polynomial.C (p : ℤ) * Polynomial.X * (Polynomial.X + 1) *
      (Polynomial.X ^ 2 + Polynomial.X + 1) ^ cauchyExp p * cauchyPoly p := by
  rw [cauchyPoly_def]; split_ifs with h
  · exact (cauchyFactor_dvd_cauchyK h.1 h.2).choose_spec
  · exact absurd ⟨hp, hp3⟩ h
/-- For prime `p > 3`, `C_p(t) ≠ 0`. -/
theorem cauchyPoly_ne_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : cauchyPoly p ≠ 0 := by
  intro h0; have hdeg := cauchyK_natDegree ℤ (p := p) (by omega)
  rw [cauchyK_eq_factorization hp hp3, h0, mul_zero, Polynomial.natDegree_zero] at hdeg; omega

/-- For prime `p > 3`, `deg C_p(t) = p - 3 - 2 e` (`main.tex:55`). -/
theorem natDegree_cauchyPoly {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (cauchyPoly p).natDegree = p - 3 - 2 * cauchyExp p := by
  have hfac := cauchyK_eq_factorization hp hp3
  have hpC_ne : (Polynomial.C (p : ℤ)) ≠ 0 := by simp [Nat.ne_of_gt hp.pos]
  have hmon_ne : cauchyMonicFactor p ≠ 0 := (cauchyMonicFactor_monic p).ne_zero
  rw [show Polynomial.C (p : ℤ) * Polynomial.X * (Polynomial.X + 1) *
      (Polynomial.X ^ 2 + Polynomial.X + 1) ^ cauchyExp p =
      Polynomial.C (p : ℤ) * cauchyMonicFactor p by rw [cauchyMonicFactor_def]; ring] at hfac
  have hdegK : (cauchyK ℤ p).natDegree = p - 1 := cauchyK_natDegree ℤ (by omega)
  rw [hfac, Polynomial.natDegree_mul (mul_ne_zero hpC_ne hmon_ne) (cauchyPoly_ne_zero hp hp3),
    Polynomial.natDegree_mul hpC_ne hmon_ne, Polynomial.natDegree_C, zero_add,
    natDegree_cauchyMonicFactor] at hdegK; omega

/-- Homogeneous bivariate Cauchy polynomial `C_p(x, y) ∈ ℤ[x, y]` of degree `p - 3 - 2e`
(`main.tex:45, 55`). -/
noncomputable def cauchyPoly₂ (p : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (cauchyPoly p).homogenize (p - 3 - 2 * cauchyExp p)
theorem cauchyPoly₂_def (p : ℕ) :
    cauchyPoly₂ p = (cauchyPoly p).homogenize (p - 3 - 2 * cauchyExp p) := by rfl
/-- `C_p(x, y)` is homogeneous of degree `p - 3 - 2 e`. -/
theorem isHomogeneous_cauchyPoly₂ (p : ℕ) :
    (cauchyPoly₂ p).IsHomogeneous (p - 3 - 2 * cauchyExp p) := by
  rw [cauchyPoly₂_def]; exact Polynomial.isHomogeneous_homogenize (cauchyPoly p)
/-- Evaluating `C_p(x, y)` at `(t, 1)` recovers `C_p(t)` (`main.tex:55`). -/
@[simp]
theorem aeval_cauchyPoly₂_X_one {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    MvPolynomial.aeval ![Polynomial.X, 1] (cauchyPoly₂ p) = cauchyPoly p := by
  rw [cauchyPoly₂_def]
  exact Polynomial.aeval_homogenize_X_one (cauchyPoly p) (natDegree_cauchyPoly hp hp3).le
private lemma exp_bound_of_prime_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    2 * cauchyExp p + 3 ≤ p := by
  have hp_ne4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  rw [cauchyExp_def]; split_ifs <;> omega

/-- Bivariate factorization `F_p = p x y (x + y) (x^2 + xy + y^2)^e C_p(x, y)` (`main.tex:45`). -/
theorem cauchyF_eq_factorization {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    cauchyF ℤ p = (p : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 * MvPolynomial.X 1 *
      (MvPolynomial.X 0 + MvPolynomial.X 1) *
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2) ^ cauchyExp p * cauchyPoly₂ p := by
  set rhs : MvPolynomial (Fin 2) ℤ :=
    (p : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 * MvPolynomial.X 1 *
      (MvPolynomial.X 0 + MvPolynomial.X 1) *
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2) ^ cauchyExp p * cauchyPoly₂ p
  have hexp_le := exp_bound_of_prime_gt_three hp hp3
  have hrhs_homog : rhs.IsHomogeneous p := by
    have hX0 := MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)
    have hX1 := MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2)
    have hp_hom : ((p : MvPolynomial (Fin 2) ℤ)).IsHomogeneous 0 := by
      rw [← MvPolynomial.C_eq_natCast]; exact MvPolynomial.isHomogeneous_C (Fin 2) (p : ℤ)
    have hquad : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 2 :=
      (((by simpa using hX0.pow 2 :
        (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 2).add (hX0.mul hX1)).add
        (by simpa using hX1.pow 2 :
          (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 2))
    have hprod := (((((hp_hom.mul hX0).mul hX1).mul (hX0.add hX1)).mul
      (by simpa [mul_comm] using hquad.pow (cauchyExp p))).mul (isHomogeneous_cauchyPoly₂ p))
    rwa [show 0 + 1 + 1 + 1 + 2 * cauchyExp p + (p - 3 - 2 * cauchyExp p) = p by omega] at hprod
  have haeval : MvPolynomial.aeval ![Polynomial.X, 1] rhs = cauchyK ℤ p := by
    simp only [rhs, map_mul, map_pow, map_add, map_natCast, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      aeval_cauchyPoly₂_X_one hp hp3, cauchyK_eq_factorization hp hp3]; ring
  rw [← homogenize_cauchyK ℤ p]; exact Polynomial.homogenize_eq_of_isHomogeneous hrhs_homog haeval

end CauchyUnivariateAndBivariate

section CauchyBivariateQuotient

private lemma mvPoly2_X_add_or_sub_X_ne_zero (s : ℤ) :
    (MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  intro h0
  have hc := congrArg (MvPolynomial.eval ![1, 0]) h0
  simp at hc
private lemma mvPoly2_X_add_X_ne_zero :
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  simpa using mvPoly2_X_add_or_sub_X_ne_zero 1
private lemma cauchyE2_denom_ne_zero {p : ℕ} (hp : p.Prime) :
    (p : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 * MvPolynomial.X 1 *
      (MvPolynomial.X 0 + MvPolynomial.X 1) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mvPoly_natCast_ne_zero 2 hp) (MvPolynomial.X_ne_zero 0))
    (MvPolynomial.X_ne_zero 1)) mvPoly2_X_add_X_ne_zero

private lemma sum_Ico_one_choose_mul {R : Type*} [CommRing R] (a b : R) {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, (p.choose k : R) * a ^ k * b ^ (p - k) = (a + b) ^ p - a ^ p - b ^ p := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp) with ⟨m, rfl⟩
  simp only [Nat.succ_eq_add_one]
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
    mul_one, mul_one, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero,
    one_mul, Nat.sub_zero, mul_one, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    show ∑ k ∈ Finset.range m, ((m + 1).choose (1 + k) : R) * a ^ (1 + k) * b ^ (m + 1 - (1 + k)) =
      ∑ k ∈ Finset.range m, a ^ (k + 1) * b ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : R) from
      Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]; ring]; ring

/-- For prime `p` and `k < p`, `p` divides `((p - 1).choose k : ℤ) - (-1)^k` (`main.tex:96–97`). -/
theorem prime_dvd_choose_pred_sub_neg_one_pow {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (p : ℤ) ∣ ((p - 1).choose k : ℤ) - (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := Nat.choose_succ_succ (p - 1) m; rw [show (p - 1).succ = p by omega] at hstep
    have hdvd_p : (p : ℤ) ∣ (p.choose (m + 1) : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (by omega) hk
    have hcast : (((p - 1).choose m : ℤ) + ((p - 1).choose (m + 1) : ℤ)) =
        (p.choose (m + 1) : ℤ) := by exact_mod_cast hstep.symm
    rw [show ((p - 1).choose (m + 1) : ℤ) - (-1 : ℤ) ^ (m + 1) =
        (p.choose (m + 1) : ℤ) - (((p - 1).choose m : ℤ) - (-1 : ℤ) ^ m) by
      rw [pow_succ, ← hcast]; ring]
    exact dvd_sub hdvd_p (ih (by omega))

/-- Coefficient `(((p - 1).choose k) - (-1)^k) / p` of `E_{2,p}(x, y)` (`main.tex:95–96`). -/
def cauchyE2Coeff (p k : ℕ) : ℤ := (((p - 1).choose k : ℤ) - (-1 : ℤ) ^ k) / (p : ℤ)
theorem cauchyE2Coeff_def (p k : ℕ) :
    cauchyE2Coeff p k = (((p - 1).choose k : ℤ) - (-1 : ℤ) ^ k) / (p : ℤ) := by rfl

theorem mul_cauchyE2Coeff {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (p : ℤ) * cauchyE2Coeff p k = ((p - 1).choose k : ℤ) - (-1 : ℤ) ^ k :=
  Int.mul_ediv_cancel' (prime_dvd_choose_pred_sub_neg_one_pow hp hk)

/-- The polynomial `E_{2,p}(x, y) ∈ ℤ[x, y]` (`main.tex:58, 94–95`). -/
noncomputable def cauchyE2 (p : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ k ∈ Finset.Ico 1 (p - 1),
    MvPolynomial.C (cauchyE2Coeff p k) * MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1 ^ (p - k - 2)
theorem cauchyE2_def (p : ℕ) : cauchyE2 p =
    ∑ k ∈ Finset.Ico 1 (p - 1), MvPolynomial.C (cauchyE2Coeff p k) *
      MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1 ^ (p - k - 2) := by rfl

/-- Explicit `Icc 1 (p - 2)` sum form of `E_{2,p}(x, y)` (`main.tex:95`). -/
theorem cauchyE2_eq_sum {p : ℕ} (hp2 : 2 ≤ p) :
    cauchyE2 p = ∑ k ∈ Finset.Icc 1 (p - 2),
      MvPolynomial.C ((((p - 1).choose k : ℤ) - (-1 : ℤ) ^ k) / (p : ℤ)) *
        MvPolynomial.X 0 ^ (k - 1) * MvPolynomial.X 1 ^ (p - k - 2) := by
  rw [cauchyE2_def, show Finset.Ico 1 (p - 1) = Finset.Icc 1 (p - 2) by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]; rfl

private lemma add_mul_alt_geom_sum {R : Type*} [CommRing R] (x y : R) {p : ℕ} (hp_odd : Odd p) :
    (x + y) * (∑ k ∈ Finset.range p, (-1 : R) ^ k * x ^ k * y ^ (p - 1 - k)) = x ^ p + y ^ p := by
  obtain ⟨r, rfl⟩ := hp_odd
  have htel : ∀ n : ℕ,
      (x + y) * (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * x ^ k * y ^ (n - k)) =
        (-1 : R) ^ n * x ^ (n + 1) + y ^ (n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        show ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ k * x ^ k * y ^ (m + 1 - k) =
          y * ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ k * x ^ k * y ^ (m - k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
            rw [Finset.mem_range] at hk; rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]; ring,
        mul_add, ← mul_left_comm y, ih]; simp only [pow_succ]; ring
  have hspec := htel (2 * r)
  rw [(even_two_mul r).neg_one_pow, one_mul] at hspec; rwa [Nat.add_sub_cancel]

/-- Cleared-denominator identity `p x y (x + y) E_{2,p}(x, y) = F_p(x, y)`
(`main.tex:58, 92–95`). -/
theorem cauchyF_eq_mul_cauchyE2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (p : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 * MvPolynomial.X 1 *
      (MvPolynomial.X 0 + MvPolynomial.X 1) * cauchyE2 p = cauchyF ℤ p := by
  set x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  set y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hev : Even (p - 1) := by obtain ⟨r, rfl⟩ := hp_odd; exact ⟨r, by omega⟩
  have hxy_sum : (p : MvPolynomial (Fin 2) ℤ) * x * y * cauchyE2 p =
      ∑ k ∈ Finset.Ico 1 (p - 1),
        MvPolynomial.C (((p - 1).choose k : ℤ) - (-1 : ℤ) ^ k) * x ^ k * y ^ (p - 1 - k) := by
    rw [cauchyE2_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    calc (p : MvPolynomial (Fin 2) ℤ) * x * y *
          (MvPolynomial.C (cauchyE2Coeff p k) * x ^ (k - 1) * y ^ (p - k - 2))
        = (MvPolynomial.C (p : ℤ) * MvPolynomial.C (cauchyE2Coeff p k)) *
            (x ^ (k - 1) * x) * (y ^ (p - k - 2) * y) := by rw [MvPolynomial.C_eq_natCast]; ring
      _ = MvPolynomial.C (((p - 1).choose k : ℤ) - (-1 : ℤ) ^ k) * x ^ k * y ^ (p - 1 - k) := by
          rw [← map_mul, mul_cauchyE2Coeff hp (by omega), ← pow_succ, ← pow_succ,
            show k - 1 + 1 = k by omega, show p - k - 2 + 1 = p - 1 - k by omega]
  have hextend :
      ∑ k ∈ Finset.Ico 1 (p - 1),
          MvPolynomial.C (((p - 1).choose k : ℤ) - (-1 : ℤ) ^ k) * x ^ k * y ^ (p - 1 - k) =
        ∑ k ∈ Finset.range p,
          MvPolynomial.C (((p - 1).choose k : ℤ) - (-1 : ℤ) ^ k) * x ^ k * y ^ (p - 1 - k) := by
    have htop : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega]
      exact Finset.range_add_one
    have hbot : Finset.range (p - 1) = insert 0 (Finset.Ico 1 (p - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    symm
    rw [htop, Finset.sum_insert Finset.notMem_range_self, hbot, Finset.sum_insert (by simp)]
    simp only [Nat.choose_self, Nat.cast_one, hev.neg_one_pow, Nat.choose_zero_right, pow_zero,
      sub_self, map_zero, zero_mul, zero_add]
  have hbinom : ∑ k ∈ Finset.range p,
      MvPolynomial.C ((p - 1).choose k : ℤ) * x ^ k * y ^ (p - 1 - k) = (x + y) ^ (p - 1) := by
    rw [show p = (p - 1).succ by omega, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [MvPolynomial.C_eq_natCast]; ring
  calc (p : MvPolynomial (Fin 2) ℤ) * x * y * (x + y) * cauchyE2 p
      = (x + y) * ((p : MvPolynomial (Fin 2) ℤ) * x * y * cauchyE2 p) := by ring
    _ = (x + y) * ∑ k ∈ Finset.range p,
          MvPolynomial.C (((p - 1).choose k : ℤ) - (-1 : ℤ) ^ k) * x ^ k * y ^ (p - 1 - k) := by
        rw [hxy_sum, hextend]
    _ = (x + y) * (x + y) ^ (p - 1) - (x + y) * ∑ k ∈ Finset.range p,
          (-1 : MvPolynomial (Fin 2) ℤ) ^ k * x ^ k * y ^ (p - 1 - k) := by
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, hbinom, mul_sub, map_pow, map_neg,
          map_one]
    _ = cauchyF ℤ p := by
        rw [show (x + y) * (x + y) ^ (p - 1) = (x + y) ^ p by rw [← pow_succ']; congr 1; omega,
          add_mul_alt_geom_sum x y hp_odd, cauchyF_def]; dsimp only [x, y]; ring

/-- Quotient identity for `E_{2,p}(x, y)` in `FractionRing (MvPolynomial (Fin 2) ℤ)`
(`main.tex:58`). -/
theorem cauchyE2_fraction_identity {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let K := FractionRing (MvPolynomial (Fin 2) ℤ)
    algebraMap (MvPolynomial (Fin 2) ℤ) K (cauchyF ℤ p) /
      algebraMap (MvPolynomial (Fin 2) ℤ) K ((p : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 *
        MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)) =
      algebraMap (MvPolynomial (Fin 2) ℤ) K (cauchyE2 p) :=
  frac_div_of_mul_eq (cauchyE2_denom_ne_zero hp) (cauchyF_eq_mul_cauchyE2 hp hp3)

/-- Factorization `E_{2,p}(x, y) = (x^2 + x y + y^2)^e C_p(x, y)` in `ℤ[x, y]` (`main.tex:58`). -/
theorem cauchyE2_eq_factorization {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    cauchyE2 p = (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 1 ^ 2) ^ cauchyExp p * cauchyPoly₂ p := by
  apply mul_left_cancel₀ (cauchyE2_denom_ne_zero hp)
  rw [cauchyF_eq_mul_cauchyE2 hp hp3, cauchyF_eq_factorization hp hp3]; ring

end CauchyBivariateQuotient

section CauchyTrivariateQuotient

private lemma mvPoly3_X_add_X_ne_zero {i j : Fin 3} (hij : i ≠ j) :
    (MvPolynomial.X i + MvPolynomial.X j : MvPolynomial (Fin 3) ℤ) ≠ 0 := by
  intro h0
  have hc := congrArg (fun g : MvPolynomial (Fin 3) ℤ ↦ g.coeff (Finsupp.single i 1)) h0
  have hne : (Finsupp.single j 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 := fun hs ↦
    hij ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp hs).symm
  simp [MvPolynomial.coeff_X, hne] at hc

private lemma cauchyE3_denom_ne_zero {p : ℕ} (hp : p.Prime) :
    (p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ ≠ 0 :=
  mul_ne_zero (mvPoly_natCast_ne_zero 3 hp) (catalanPairProd_ne_zero ℤ)

private lemma mvEquiv2_X0_add_X1 (R : Type*) [CommRing R] :
    mvEquiv R 2 (MvPolynomial.X 0 + MvPolynomial.X 1) =
      Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  rw [map_add, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    mvEquiv_X_castSucc, mvEquiv_X_castSucc, map_add]
private lemma mvEquiv2_X1_add_X2 (R : Type*) [CommRing R] :
    mvEquiv R 2 (MvPolynomial.X 1 + MvPolynomial.X 2) =
      Polynomial.X + Polynomial.C (MvPolynomial.X 1) := by
  rw [map_add, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    show (2 : Fin 3) = Fin.last 2 from rfl, mvEquiv_X_castSucc, mvEquiv_X_last, add_comm]
private lemma mvEquiv2_X2_add_X0 (R : Type*) [CommRing R] :
    mvEquiv R 2 (MvPolynomial.X 2 + MvPolynomial.X 0) =
      Polynomial.X + Polynomial.C (MvPolynomial.X 0) := by
  rw [map_add, show (2 : Fin 3) = Fin.last 2 from rfl,
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, mvEquiv_X_last, mvEquiv_X_castSucc]
private lemma mvEquiv1_X0_add_X1 (R : Type*) [CommRing R] :
    mvEquiv R 1 (MvPolynomial.X 0 + MvPolynomial.X 1) =
      Polynomial.X + Polynomial.C (MvPolynomial.X 0) := by
  rw [map_add, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
    show (1 : Fin 2) = Fin.last 1 from rfl, mvEquiv_X_castSucc, mvEquiv_X_last, add_comm]

/-- The trivariate symmetric power difference `H_p(x, y, z) = (x + y + z)^p - x^p - y^p - z^p`
(`main.tex:62`). -/
noncomputable def cauchyH3 (R : Type*) [CommRing R] (p : ℕ) : MvPolynomial (Fin 3) R :=
  catalanPowerDiff R p
theorem cauchyH3_def (R : Type*) [CommRing R] (p : ℕ) : cauchyH3 R p = catalanPowerDiff R p := by
  rfl

/-- Multinomial expansion of `H_p(x, y, z)` (`main.tex:62`). -/
theorem cauchyH3_eq_multinomial (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    cauchyH3 R p =
      ∑ γ ∈ ((Finset.univ : Finset (Fin 3)).piAntidiag p).filter (fun γ ↦ ∀ i, γ i < p),
        (Nat.multinomial Finset.univ γ : MvPolynomial (Fin 3) R) *
          ∏ i : Fin 3, MvPolynomial.X i ^ γ i := by
  set S := (Finset.univ : Finset (Fin 3)).piAntidiag p
  have hexp :
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) R) ^ p =
      ∑ γ ∈ S, (Nat.multinomial Finset.univ γ : MvPolynomial (Fin 3) R) *
        ∏ i : Fin 3, MvPolynomial.X i ^ γ i := by
    rw [← Fin.sum_univ_three (f := fun i : Fin 3 ↦ (MvPolynomial.X i : MvPolynomial (Fin 3) R)),
      Finset.sum_pow_eq_sum_piAntidiag]
  have hcomp :
      S.filter (fun γ ↦ ¬ ∀ i, γ i < p) = {Pi.single 0 p, Pi.single 1 p, Pi.single 2 p} := by
    ext γ; simp only [S, Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, imp_true_iff,
      and_true, Fin.sum_univ_three, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hsum, hnot⟩; push Not at hnot; obtain ⟨i, hi⟩ := hnot
      fin_cases i <;> simp at hi <;> [left; (right; left); (right; right)] <;>
        ext j <;> fin_cases j <;> simp <;> omega
    · rintro (rfl | rfl | rfl) <;> refine ⟨by simp, fun h ↦ ?_⟩ <;>
        [exact absurd (h 0) (by simp); exact absurd (h 1) (by simp); exact absurd (h 2) (by simp)]
  rw [cauchyH3_def, catalanPowerDiff_def, hexp,
    ← Finset.sum_filter_add_sum_filter_not S (fun γ ↦ ∀ i, γ i < p), hcomp,
    Finset.sum_insert (by simp [Nat.ne_of_gt hp, funext_iff, Fin.forall_fin_succ]),
    Finset.sum_insert (by simp [Nat.ne_of_gt hp, funext_iff, Fin.forall_fin_succ]),
    Finset.sum_singleton,
    show (∑ γ ∈ S.filter (fun γ ↦ ∀ i, γ i < p),
        (Nat.multinomial Finset.univ γ : MvPolynomial (Fin 3) R) *
          ∏ i : Fin 3, MvPolynomial.X i ^ γ i) =
      ∑ γ ∈ S.filter (fun γ ↦ ∀ i, γ i < p),
        (Nat.multinomial Finset.univ γ : MvPolynomial (Fin 3) R) *
          (MvPolynomial.X 0 ^ γ 0 * MvPolynomial.X 1 ^ γ 1 * MvPolynomial.X 2 ^ γ 2) from
      Finset.sum_congr rfl fun γ _ ↦ by rw [Fin.prod_univ_three]]
  simp only [Nat.multinomial_single, Nat.cast_one, one_mul, Fin.prod_univ_three,
    Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, Fin.isValue,
    one_ne_zero, pow_zero, mul_one, Fin.reduceEq]
  ring

/-- Every multinomial coefficient `p! / (∏ i, (γ i)!)` with `γ_i < p` is divisible by `p`
(`main.tex:63`). -/
theorem prime_dvd_multinomial_of_lt {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    {γ : ι → ℕ} (hsum : ∑ i, γ i = p) (hlt : ∀ i, γ i < p) :
    p ∣ Nat.multinomial Finset.univ γ := by
  have hspec := Nat.multinomial_spec Finset.univ γ; rw [hsum] at hspec
  have hdvd_fact : p ∣ p.factorial := hp.dvd_factorial.mpr le_rfl; rw [← hspec] at hdvd_fact
  refine (hp.dvd_mul.mp hdvd_fact).resolve_left ?_; classical
  suffices ∀ S : Finset ι, ¬ (p ∣ ∏ i ∈ S, (γ i).factorial) from this Finset.univ
  intro S; induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hp.not_dvd_one
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, not_or]
    exact ⟨fun hd ↦ not_le_of_gt (hlt a) (hp.dvd_factorial.mp hd), ih⟩

/-- Vanishing of `H_p(x, y, z)` along `y = -x`, `z = -y`, `z = -x` for odd `p` (`main.tex:63`). -/
theorem cauchyH3_eval_neg_pairs (R : Type*) [CommRing R] {p : ℕ} (hp_odd : Odd p) :
    MvPolynomial.aeval (![MvPolynomial.X 0, -MvPolynomial.X 0, MvPolynomial.X 2] :
        Fin 3 → MvPolynomial (Fin 3) R) (cauchyH3 R p) = 0 ∧
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 1] :
        Fin 3 → MvPolynomial (Fin 3) R) (cauchyH3 R p) = 0 ∧
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 0] :
        Fin 3 → MvPolynomial (Fin 3) R) (cauchyH3 R p) = 0 := by
  have hneg : ∀ a : MvPolynomial (Fin 3) R, (-a) ^ p = -(a ^ p) := fun a ↦ by
    rw [neg_pow, hp_odd.neg_one_pow, neg_one_mul]
  refine ⟨?_, ?_, ?_⟩ <;> simp [cauchyH3_def, catalanPowerDiff_def, hneg]

private lemma unit_of_C_dvd_X_add_C {R : Type*} [CommRing R] {c a : R}
    (hdvd : Polynomial.C c ∣ Polynomial.X + Polynomial.C a) : IsUnit c := by
  obtain ⟨q, hq⟩ := hdvd; have h1 := congrArg (fun g : Polynomial R ↦ g.coeff 1) hq
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C,
    one_ne_zero, ↓reduceIte, add_zero, Polynomial.coeff_C_mul] at h1
  exact isUnit_iff_exists_inv.mpr ⟨q.coeff 1, h1.symm⟩
private lemma deg_zero_of_dvd_C {R : Type*} [CommRing R] [IsDomain R] {c : R} (hc : c ≠ 0)
    {d : Polynomial R} (hdvd : d ∣ Polynomial.C c) : d.natDegree = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have hdeg := Polynomial.natDegree_mul (fun h0 ↦ by simp [h0, hc] at hq : d ≠ 0)
    (fun h0 ↦ by simp [h0, hc] at hq : q ≠ 0)
  rw [← hq, Polynomial.natDegree_C] at hdeg; omega

/-- Pairwise coprimality in `ℤ[x, y, z]` of `p`, `x + y`, `y + z`, `z + x` (`main.tex:63`). -/
theorem cauchyH3_factors_pairwise_isRelPrime {p : ℕ} (hp : p.Prime) :
    let f : Fin 4 → MvPolynomial (Fin 3) ℤ :=
      ![(p : MvPolynomial (Fin 3) ℤ), MvPolynomial.X 0 + MvPolynomial.X 1,
        MvPolynomial.X 1 + MvPolynomial.X 2, MvPolynomial.X 2 + MvPolynomial.X 0]
    Pairwise (fun i j ↦ IsRelPrime (f i) (f j)) := by
  intro f; set e := mvEquiv ℤ 2
  have isUnit_of_map : ∀ {n : ℕ} {g : MvPolynomial (Fin (n + 1)) ℤ},
      IsUnit (mvEquiv ℤ n g) → IsUnit g := fun {n g} hu ↦ by
    obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
    exact isUnit_iff_exists_inv.mpr
      ⟨(mvEquiv ℤ n).symm u, (mvEquiv ℤ n).injective (by simp [hu_eq])⟩
  have coeff0_dvd : ∀ {g c : Polynomial (MvPolynomial (Fin 2) ℤ)},
      g ∣ c → g.coeff 0 ∣ c.coeff 0 := fun ⟨q, hq⟩ ↦
    ⟨q.coeff 0, by simpa using congrArg (fun r : Polynomial _ ↦ r.coeff 0) hq⟩
  have hf0 : e (f 0) = Polynomial.C (p : MvPolynomial (Fin 2) ℤ) := by simp [f, e, map_natCast]
  have hf1 : e (f 1) = Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) := mvEquiv2_X0_add_X1 ℤ
  have hf2 : e (f 2) = Polynomial.X + Polynomial.C (MvPolynomial.X 1) := mvEquiv2_X1_add_X2 ℤ
  have hf3 : e (f 3) = Polynomial.X + Polynomial.C (MvPolynomial.X 0) := mvEquiv2_X2_add_X0 ℤ
  have hC_X : ∀ {n : ℕ} {d g h : MvPolynomial (Fin (n + 1)) ℤ} {c a : MvPolynomial (Fin n) ℤ},
      c ≠ 0 → mvEquiv ℤ n g = Polynomial.C c → mvEquiv ℤ n h = Polynomial.X + Polynomial.C a →
      d ∣ g → d ∣ h → IsUnit d := by
    intro n d g h c a hc hg hh hd1 hd2
    have hd1' : mvEquiv ℤ n d ∣ Polynomial.C c := by simpa [hg] using map_dvd (mvEquiv ℤ n) hd1
    have hd2' : mvEquiv ℤ n d ∣ Polynomial.X + Polynomial.C a := by
      simpa [hh] using map_dvd (mvEquiv ℤ n) hd2
    have hd_eq := Polynomial.eq_C_of_natDegree_eq_zero (deg_zero_of_dvd_C hc hd1')
    rw [hd_eq] at hd2'
    exact isUnit_of_map (by rw [hd_eq]; exact (unit_of_C_dvd_X_add_C hd2').map Polynomial.C)
  have hlt_rel : ∀ i j : Fin 4, i < j → IsRelPrime (f i) (f j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · intro d hd0 hd1
      have hd0' : e d ∣ Polynomial.C (p : MvPolynomial (Fin 2) ℤ) := by
        simpa [hf0] using map_dvd e hd0
      have hd1' : e d ∣ Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) := by
        simpa [hf1] using map_dvd e hd1
      have hd_eq := Polynomial.eq_C_of_natDegree_eq_zero
        (deg_zero_of_dvd_C (mvPoly_natCast_ne_zero 2 hp) hd0')
      rw [hd_eq] at hd0' hd1'
      have hu0 : IsUnit ((e d).coeff 0) := hC_X (mvPoly_natCast_ne_zero 1 hp)
        (map_natCast (mvEquiv ℤ 1) p) (mvEquiv1_X0_add_X1 ℤ)
        (by simpa using coeff0_dvd hd0') (by simpa using coeff0_dvd hd1')
      exact isUnit_of_map (by rw [hd_eq]; exact hu0.map Polynomial.C)
    · intro _ hd0 hd2; exact hC_X (mvPoly_natCast_ne_zero 2 hp) hf0 hf2 hd0 hd2
    · intro _ hd0 hd3; exact hC_X (mvPoly_natCast_ne_zero 2 hp) hf0 hf3 hd0 hd3
    · intro _ hd1 hd2; exact hC_X mvPoly2_X_add_X_ne_zero hf1 hf2 hd1 hd2
    · intro _ hd1 hd3; exact hC_X mvPoly2_X_add_X_ne_zero hf1 hf3 hd1 hd3
    · intro _ hd2 hd3
      dsimp only at hd2 hd3 ⊢
      have h2eq : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
      have h3eq : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
      rw [h2eq] at hd2
      rw [h3eq] at hd3
      have hne10 : (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h0 ↦
        mvPoly2_X_add_or_sub_X_ne_zero (-1)
          (by simp only [map_neg, map_one]; linear_combination -h0)
      exact hC_X hne10 (by rw [map_sub, hf2, hf3, map_sub]; ring) hf2 (dvd_sub hd2 hd3) hd2
  intro i j hij; rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hlt_rel i j hlt
  · exact absurd rfl hij
  · exact (hlt_rel j i hgt).symm

/-- Every coefficient of `catalanSum ℤ p` is divisible by `p` for prime `p > 3`. -/
private lemma prime_dvd_catalanSum_int {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∀ d : Fin 3 →₀ ℕ, (p : ℤ) ∣ (catalanSum ℤ p).coeff d := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hmap_H : MvPolynomial.map (Int.castRingHom (ZMod p)) (cauchyH3 ℤ p) = 0 := by
    rw [cauchyH3_eq_multinomial ℤ (by omega), map_sum]; refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hγ
    have hcast0 : ((Nat.multinomial Finset.univ γ : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr (prime_dvd_multinomial_of_lt hp hγ.1.1 hγ.2)
    rw [map_mul, map_natCast, ← MvPolynomial.C_eq_natCast, hcast0, map_zero, zero_mul]
  have hmul := congrArg (MvPolynomial.map (Int.castRingHom (ZMod p)))
    (catalan_mul_identity ℤ hp_odd (by omega))
  rw [← cauchyH3_def, hmap_H, map_mul, catalanPairProd_map, catalanSum_map] at hmul
  have hsum0 : catalanSum (ZMod p) p = 0 := by
    by_contra hne; set e₂ := mvEquiv (ZMod p) 2
    rw [show catalanPairProd (ZMod p) * catalanSum (ZMod p) p =
        (MvPolynomial.X 0 + MvPolynomial.X 1) * ((MvPolynomial.X 1 + MvPolynomial.X 2) *
          ((MvPolynomial.X 2 + MvPolynomial.X 0) * catalanSum (ZMod p) p)) by
      rw [catalanPairProd_def]; ring] at hmul
    have hmap2 := congrArg e₂ hmul
    rw [map_zero, map_mul, map_mul, map_mul, mvEquiv2_X0_add_X1, mvEquiv2_X1_add_X2,
      mvEquiv2_X2_add_X0] at hmap2
    have hg1_ne := (Polynomial.monic_X_add_C (MvPolynomial.X 0)).mul_right_ne_zero
      (fun h0 ↦ hne (e₂.injective (by simp [h0])) : e₂ (catalanSum (ZMod p) p) ≠ 0)
    set g₂ := (Polynomial.X + Polynomial.C (MvPolynomial.X 1)) *
      ((Polynomial.X + Polynomial.C (MvPolynomial.X 0)) * e₂ (catalanSum (ZMod p) p))
    have hk : g₂.coeff g₂.natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr ((Polynomial.monic_X_add_C _).mul_right_ne_zero hg1_ne)
    have hcoeff_k := congrArg (fun g : Polynomial _ ↦ g.coeff g₂.natDegree) hmap2
    simp only [Polynomial.coeff_zero, Polynomial.coeff_C_mul] at hcoeff_k
    set e₁ := mvEquiv (ZMod p) 1; have hmap1 := congrArg e₁ hcoeff_k
    rw [map_zero, map_mul, mvEquiv1_X0_add_X1] at hmap1
    exact (Polynomial.monic_X_add_C _).mul_right_ne_zero
      (fun h0 ↦ hk (e₁.injective (by rw [h0, map_zero]))) hmap1
  have hmap_sum : MvPolynomial.map (Int.castRingHom (ZMod p)) (catalanSum ℤ p) = 0 := by
    rw [catalanSum_map, hsum0]
  intro d; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (by simpa [MvPolynomial.coeff_map] using
      congrArg (fun g : MvPolynomial (Fin 3) (ZMod p) ↦ g.coeff d) hmap_sum)

/-- Trivariate symmetric quotient `E_{3,p}(x, y, z) = (catalanSum ℤ p) / p` (`main.tex:60–63`). -/
noncomputable def cauchyE3 (p : ℕ) : MvPolynomial (Fin 3) ℤ :=
  if p.Prime ∧ 3 < p then
    ∑ d ∈ (catalanSum ℤ p).support, MvPolynomial.monomial d ((catalanSum ℤ p).coeff d / (p : ℤ))
  else 0
theorem cauchyE3_def (p : ℕ) : cauchyE3 p =
    if p.Prime ∧ 3 < p then
      ∑ d ∈ (catalanSum ℤ p).support, MvPolynomial.monomial d ((catalanSum ℤ p).coeff d / (p : ℤ))
    else 0 := by rfl

/-- `p * E_{3,p}(x, y, z) = catalanSum ℤ p` for prime `p > 3` (`main.tex:60, 127`). -/
theorem p_mul_cauchyE3_eq_catalanSum {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (p : MvPolynomial (Fin 3) ℤ) * cauchyE3 p = catalanSum ℤ p := by
  rw [cauchyE3_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp, hp3⟩ h]
  conv_rhs => rw [(catalanSum ℤ p).as_sum]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial,
    Int.mul_ediv_cancel' (prime_dvd_catalanSum_int hp hp3 d)]

/-- Factorization `H_p = p (x + y)(y + z)(z + x) E_{3,p}` in `ℤ[x, y, z]` (`main.tex:60–63`). -/
theorem cauchyH3_eq_mul_cauchyE3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    cauchyH3 ℤ p = (p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ * cauchyE3 p := by
  calc cauchyH3 ℤ p = catalanPairProd ℤ * catalanSum ℤ p := by
        rw [cauchyH3_def, catalan_mul_identity ℤ (hp.odd_of_ne_two (by omega)) (by omega)]
    _ = (p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ * cauchyE3 p := by
        rw [← p_mul_cauchyE3_eq_catalanSum hp hp3]; ring
/-- Divisibility of `H_p(x, y, z)` by `p (x + y)(y + z)(z + x)` in `ℤ[x, y, z]` (`main.tex:63`). -/
theorem cauchyPairProd_dvd_cauchyH3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ ∣ cauchyH3 ℤ p :=
  ⟨cauchyE3 p, cauchyH3_eq_mul_cauchyE3 hp hp3⟩
/-- Fraction-field identity `E_{3,p} = H_p / (p (x + y)(y + z)(z + x))` (`main.tex:60`). -/
theorem cauchyE3_fraction_identity {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let K := FractionRing (MvPolynomial (Fin 3) ℤ)
    algebraMap (MvPolynomial (Fin 3) ℤ) K (cauchyH3 ℤ p) /
      algebraMap (MvPolynomial (Fin 3) ℤ) K ((p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ) =
      algebraMap (MvPolynomial (Fin 3) ℤ) K (cauchyE3 p) :=
  frac_div_of_mul_eq (cauchyE3_denom_ne_zero hp) (cauchyH3_eq_mul_cauchyE3 hp hp3).symm

/-- Specialization `E_{3,p}(x, y, 0) = E_{2,p}(x, y)` in `ℤ[x, y]`. -/
theorem aeval_zero_cauchyE3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0] (cauchyE3 p) = cauchyE2 p := by
  set φ : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0]
  have hH : φ (cauchyH3 ℤ p) = cauchyF ℤ p := by
    rw [cauchyH3_def, catalanPowerDiff_def, cauchyF_def]; simp [φ, Nat.ne_of_gt hp.pos]
  have hpair : φ (catalanPairProd ℤ) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.X 1 * MvPolynomial.X 0 := by
    rw [catalanPairProd_def]; simp [φ]
  have hmul := congrArg φ (cauchyH3_eq_mul_cauchyE3 hp hp3)
  rw [hH, map_mul, map_mul, map_natCast, hpair, ← cauchyF_eq_mul_cauchyE2 hp hp3] at hmul
  apply mul_left_cancel₀ (cauchyE2_denom_ne_zero hp); convert hmul.symm using 1; ring

private lemma mvEquiv_cauchyE3_coeff_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (mvEquiv ℤ 2 (cauchyE3 p)).coeff 0 = cauchyE2 p := by
  have h := mvEquiv_mvVarTransform (0 : MvPolynomial (Fin 3) ℤ) (cauchyE3 p)
  rw [mvVarTransform_def, map_zero, varTransform_apply, Polynomial.comp_zero] at h
  have hsnoc :
      Fin.snoc (fun i : Fin 2 ↦ (MvPolynomial.X i.castSucc : MvPolynomial (Fin 3) ℤ)) 0 =
        ![MvPolynomial.X 0, MvPolynomial.X 1, 0] := by ext j; fin_cases j <;> rfl
  have hcomp :
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 3) ℤ)]) =
        (MvPolynomial.rename Fin.castSucc).comp (MvPolynomial.aeval
          (![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℤ)])) := by
    apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp
  rw [hsnoc, DFunLike.congr_fun hcomp (cauchyE3 p), AlgHom.comp_apply,
    aeval_zero_cauchyE3 hp hp3, mvEquiv_rename_castSucc] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]; exact Polynomial.C_injective h.symm

/-- Decomposition `E_{3,p}(x, y, z) = E_{2,p}(x, y) + z Q(x, y, z)` in `ℤ[x, y, z]`
(`main.tex:64–72`), together with the paper's numerator identity (`main.tex:67–71`). -/
theorem cauchyE3_eq_cauchyE2_add_X_mul {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (∃ Q : MvPolynomial (Fin 3) ℤ,
      cauchyE3 p = MvPolynomial.rename Fin.castSucc (cauchyE2 p) + MvPolynomial.X 2 * Q) ∧
    (p : MvPolynomial (Fin 3) ℤ) * MvPolynomial.X 0 * MvPolynomial.X 1 * catalanPairProd ℤ *
        (cauchyE3 p - MvPolynomial.rename Fin.castSucc (cauchyE2 p)) =
      MvPolynomial.X 0 * MvPolynomial.X 1 * (∑ k ∈ Finset.Ico 1 p,
          (p.choose k : MvPolynomial (Fin 3) ℤ) *
            (MvPolynomial.X 0 + MvPolynomial.X 1) ^ k * MvPolynomial.X 2 ^ (p - k)) -
        MvPolynomial.X 2 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) *
          ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ p -
            MvPolynomial.X 0 ^ p - MvPolynomial.X 1 ^ p) := by
  constructor
  · obtain ⟨g, hg⟩ : Polynomial.X ∣ mvEquiv ℤ 2 (cauchyE3 p) - Polynomial.C (cauchyE2 p) := by
      rw [← mvEquiv_cauchyE3_coeff_zero hp hp3]; exact Polynomial.X_dvd_sub_C
    refine ⟨(mvEquiv ℤ 2).symm g, (mvEquiv ℤ 2).injective ?_⟩
    rw [map_add, map_mul, mvEquiv_rename_castSucc, AlgEquiv.apply_symm_apply]
    change mvEquiv ℤ 2 (cauchyE3 p) =
      Polynomial.C (cauchyE2 p) + mvEquiv ℤ 2 (MvPolynomial.X (Fin.last 2)) * g
    rw [mvEquiv_X_last ℤ 2]; linear_combination hg
  · set x : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
    set y : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
    set z : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
    have hE2_ren : (p : MvPolynomial (Fin 3) ℤ) * x * y * (x + y) *
        MvPolynomial.rename Fin.castSucc (cauchyE2 p) = (x + y) ^ p - x ^ p - y ^ p := by
      simpa [cauchyF_def, map_mul, map_sub, map_add, map_pow, map_natCast, x, y] using
        congrArg (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3))
          (cauchyF_eq_mul_cauchyE2 hp hp3)
    calc (p : MvPolynomial (Fin 3) ℤ) * x * y * catalanPairProd ℤ *
          (cauchyE3 p - MvPolynomial.rename Fin.castSucc (cauchyE2 p))
        = x * y * ((p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ * cauchyE3 p) -
            (y + z) * (z + x) * ((p : MvPolynomial (Fin 3) ℤ) * x * y * (x + y) *
              MvPolynomial.rename Fin.castSucc (cauchyE2 p)) := by
          rw [catalanPairProd_def]; dsimp only [x, y, z]; ring
      _ = x * y * cauchyH3 ℤ p - (y + z) * (z + x) * ((x + y) ^ p - x ^ p - y ^ p) := by
          rw [← cauchyH3_eq_mul_cauchyE3 hp hp3, hE2_ren]
      _ = x * y * (∑ k ∈ Finset.Ico 1 p,
              (p.choose k : MvPolynomial (Fin 3) ℤ) * (x + y) ^ k * z ^ (p - k)) -
          z * (x + y + z) * ((x + y) ^ p - x ^ p - y ^ p) := by
          rw [cauchyH3_def, catalanPowerDiff_def, sum_Ico_one_choose_mul (x + y) z hp.pos]
          change x * y * ((x + y + z) ^ p - x ^ p - y ^ p - z ^ p) -
            (y + z) * (z + x) * ((x + y) ^ p - x ^ p - y ^ p) =
            x * y * ((x + y + z) ^ p - (x + y) ^ p - z ^ p) -
            z * (x + y + z) * ((x + y) ^ p - x ^ p - y ^ p); ring

private lemma single_sum_mul_identity {R : Type*} [CommRing R] (a b c : R) {p : ℕ}
    (hp_odd : Odd p) (hp_pos : 1 ≤ p) :
    (a + b) * (∑ k ∈ Finset.range p, ((p.choose (k + 1) : R) * (a + b) ^ k * c ^ (p - k - 1) -
        (-1 : R) ^ k * a ^ k * b ^ (p - k - 1))) = (a + b + c) ^ p - a ^ p - b ^ p - c ^ p := by
  have h1 : (a + b) * ∑ k ∈ Finset.range p, (p.choose (k + 1) : R) * (a + b) ^ k * c ^ (p - k - 1) =
      ∑ k ∈ Finset.Ico 1 (p + 1), (p.choose k : R) * (a + b) ^ k * c ^ (p - k) := by
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [add_comm 1 k, pow_succ, show p - (k + 1) = p - k - 1 by omega]; ring
  have h2 : ∑ k ∈ Finset.Ico 1 (p + 1), (p.choose k : R) * (a + b) ^ k * c ^ (p - k) =
      (a + b + c) ^ p - c ^ p := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp_pos) with ⟨m, rfl⟩
    rw [add_pow, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_mul, Nat.sub_zero, mul_one, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have hs := Finset.sum_congr rfl fun k (_ : k ∈ Finset.range (m + 1)) ↦
      show ((m + 1).choose (1 + k) : R) * (a + b) ^ (1 + k) * c ^ (m + 1 - (1 + k)) =
        (a + b) ^ (k + 1) * c ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : R) by
        rw [add_comm 1 k]; ring
    rw [hs]; ring
  have h3 : (a + b) * ∑ k ∈ Finset.range p, (-1 : R) ^ k * a ^ k * b ^ (p - k - 1) =
      a ^ p + b ^ p := by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [show p - k - 1 = p - 1 - k by omega],
      add_mul_alt_geom_sum a b hp_odd]
  rw [Finset.sum_sub_distrib, mul_sub, h1, h2, h3]; ring

/-- Cleared-denominator single-sum identities for `E_{3,p}` (`main.tex:103, 111, 116, 119`). -/
theorem cauchyE3_mul_single_sums {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (p : MvPolynomial (Fin 3) ℤ) * (MvPolynomial.X 1 + MvPolynomial.X 2) *
        (MvPolynomial.X 2 + MvPolynomial.X 0) * cauchyE3 p =
      ∑ k ∈ Finset.range p, ((p.choose (k + 1) : MvPolynomial (Fin 3) ℤ) *
          (MvPolynomial.X 0 + MvPolynomial.X 1) ^ k * MvPolynomial.X 2 ^ (p - k - 1) -
        (-1 : MvPolynomial (Fin 3) ℤ) ^ k * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (p - k - 1)) ∧
    (p : MvPolynomial (Fin 3) ℤ) * (MvPolynomial.X 0 + MvPolynomial.X 1) *
        (MvPolynomial.X 0 + MvPolynomial.X 2) * cauchyE3 p =
      ∑ k ∈ Finset.range p, ((p.choose (k + 1) : MvPolynomial (Fin 3) ℤ) *
          (MvPolynomial.X 1 + MvPolynomial.X 2) ^ k * MvPolynomial.X 0 ^ (p - k - 1) -
        (-1 : MvPolynomial (Fin 3) ℤ) ^ k * MvPolynomial.X 1 ^ k * MvPolynomial.X 2 ^ (p - k - 1)) ∧
    (p : MvPolynomial (Fin 3) ℤ) * (MvPolynomial.X 0 + MvPolynomial.X 1) *
        (MvPolynomial.X 1 + MvPolynomial.X 2) * cauchyE3 p =
      ∑ k ∈ Finset.range p, ((p.choose (k + 1) : MvPolynomial (Fin 3) ℤ) *
          (MvPolynomial.X 0 + MvPolynomial.X 2) ^ k * MvPolynomial.X 1 ^ (p - k - 1) -
        (-1 : MvPolynomial (Fin 3) ℤ) ^ k *
          MvPolynomial.X 0 ^ k * MvPolynomial.X 2 ^ (p - k - 1)) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set x : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  set y : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  set z : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hH := cauchyH3_eq_mul_cauchyE3 hp hp3
  rw [cauchyH3_def, catalanPowerDiff_def, catalanPairProd_def] at hH
  have hcyc : ∀ (a b c : MvPolynomial (Fin 3) ℤ), a + b ≠ 0 →
      (a + b) * ((p : MvPolynomial (Fin 3) ℤ) * (b + c) * (c + a)) =
        (p : MvPolynomial (Fin 3) ℤ) * ((x + y) * (y + z) * (z + x)) →
      (a + b + c) ^ p - a ^ p - b ^ p - c ^ p = (x + y + z) ^ p - x ^ p - y ^ p - z ^ p →
      (p : MvPolynomial (Fin 3) ℤ) * (b + c) * (c + a) * cauchyE3 p =
        ∑ k ∈ Finset.range p, ((p.choose (k + 1) : MvPolynomial (Fin 3) ℤ) *
          (a + b) ^ k * c ^ (p - k - 1) -
          (-1 : MvPolynomial (Fin 3) ℤ) ^ k * a ^ k * b ^ (p - k - 1)) := by
    intro a b c hab hprod hpow; apply mul_left_cancel₀ hab
    rw [single_sum_mul_identity a b c hp_odd hp.pos, ← mul_assoc, hprod, ← hH, hpow]
  refine ⟨hcyc x y z (mvPoly3_X_add_X_ne_zero (by decide)) (by ring) rfl, ?_, ?_⟩
  · have h2 := hcyc y z x (mvPoly3_X_add_X_ne_zero (by decide)) (by ring) (by ring)
    convert h2 using 2; ring
  · rw [show (p : MvPolynomial (Fin 3) ℤ) * (x + y) * (y + z) =
      (p : MvPolynomial (Fin 3) ℤ) * (z + y) * (y + x) by ring]
    exact hcyc x z y (mvPoly3_X_add_X_ne_zero (by decide)) (by ring) (by ring)

/-- Single-sum rational forms of `E_{3,p}` (`main.tex:103, 111, 116, 119`). -/
theorem cauchyE3_fraction_single_sums {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let K := FractionRing (MvPolynomial (Fin 3) ℤ)
    let ι := algebraMap (MvPolynomial (Fin 3) ℤ) K
    let sumTerm (a b c : MvPolynomial (Fin 3) ℤ) :=
      ∑ k ∈ Finset.range p, ((p.choose (k + 1) : MvPolynomial (Fin 3) ℤ) *
        (a + b) ^ k * c ^ (p - k - 1) - (-1 : MvPolynomial (Fin 3) ℤ) ^ k * a ^ k * b ^ (p - k - 1))
    ι (cauchyE3 p) = ι (sumTerm (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) /
        ι ((p : MvPolynomial (Fin 3) ℤ) *
          (MvPolynomial.X 1 + MvPolynomial.X 2) * (MvPolynomial.X 2 + MvPolynomial.X 0)) ∧
      ι (cauchyE3 p) = ι (sumTerm (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 0)) /
        ι ((p : MvPolynomial (Fin 3) ℤ) *
          (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 0 + MvPolynomial.X 2)) ∧
      ι (cauchyE3 p) = ι (sumTerm (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 1)) /
        ι ((p : MvPolynomial (Fin 3) ℤ) *
          (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 1 + MvPolynomial.X 2)) := by
  intro K ι _; obtain ⟨h1, h2, h3⟩ := cauchyE3_mul_single_sums hp hp3
  have hden : ∀ {a b c d : Fin 3}, a ≠ b → c ≠ d →
      (p : MvPolynomial (Fin 3) ℤ) * (MvPolynomial.X a + MvPolynomial.X b) *
        (MvPolynomial.X c + MvPolynomial.X d) ≠ 0 := fun hab hcd ↦
    mul_ne_zero (mul_ne_zero (mvPoly_natCast_ne_zero 3 hp) (mvPoly3_X_add_X_ne_zero hab))
      (mvPoly3_X_add_X_ne_zero hcd)
  exact ⟨(frac_div_of_mul_eq (hden (by decide) (by decide)) h1).symm,
    (frac_div_of_mul_eq (hden (by decide) (by decide)) h2).symm,
    (frac_div_of_mul_eq (hden (by decide) (by decide)) h3).symm⟩

private lemma double_sum_eq_add_pow {K : Type*} [Field K] [CharZero K] (p : ℕ)
    {u v w : K} (hv : v ≠ 0) (hw : w ≠ 0) :
    (p.factorial : K) * w ^ p * (∑ k ∈ Finset.range (p + 1),
        ((k.factorial : K)⁻¹ * (u / v) ^ k) * ∑ l ∈ Finset.Icc k p,
          (((p - l).factorial : K)⁻¹ * ((l - k).factorial : K)⁻¹ * (v / w) ^ l)) =
      (u + v + w) ^ p := by
  have hterm : ∀ k l : ℕ, k ≤ l → l ≤ p →
      (p.factorial : K) * w ^ p * (((k.factorial : K)⁻¹ * (u / v) ^ k) *
        (((p - l).factorial : K)⁻¹ * ((l - k).factorial : K)⁻¹ * (v / w) ^ l)) =
        (p.choose l : K) * ((l.choose k : K) * u ^ k * v ^ (l - k)) * w ^ (p - l) := by
    intro k l hkl hlp
    have hfact1 : (l.choose k : K) * (k.factorial : K) * ((l - k).factorial : K) =
        (l.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkl
    have hfact2 : (p.choose l : K) * (l.factorial : K) * ((p - l).factorial : K) =
        (p.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlp
    rw [div_pow, div_pow, ← hfact2, ← hfact1,
      show v ^ l = v ^ k * v ^ (l - k) by rw [← pow_add, Nat.add_sub_of_le hkl],
      show w ^ p = w ^ l * w ^ (p - l) by rw [← pow_add, Nat.add_sub_of_le hlp]]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - k)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - l)), hv, hw]
  calc (p.factorial : K) * w ^ p * (∑ k ∈ Finset.range (p + 1),
          ((k.factorial : K)⁻¹ * (u / v) ^ k) * ∑ l ∈ Finset.Icc k p,
            (((p - l).factorial : K)⁻¹ * ((l - k).factorial : K)⁻¹ * (v / w) ^ l))
      = ∑ k ∈ Finset.range (p + 1), ∑ l ∈ Finset.Icc k p,
          (p.choose l : K) * ((l.choose k : K) * u ^ k * v ^ (l - k)) * w ^ (p - l) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Icc] at hl; rw [mul_assoc, hterm k l hl.1 hl.2]
    _ = ∑ l ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (l + 1),
          (p.choose l : K) * ((l.choose k : K) * u ^ k * v ^ (l - k)) * w ^ (p - l) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun a _ ↦ ⟨a.2, a.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro a ha; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at ha ⊢; omega
        · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h; cases h; rfl
        · intro b hb; simp only [Finset.mem_sigma, Finset.mem_range] at hb
          exact ⟨⟨b.2, b.1⟩,
            by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega, rfl⟩
    _ = ∑ l ∈ Finset.range (p + 1), (p.choose l : K) * (u + v) ^ l * w ^ (p - l) :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [show ∑ k ∈ Finset.range (l + 1),
                (p.choose l : K) * ((l.choose k : K) * u ^ k * v ^ (l - k)) * w ^ (p - l) =
              (p.choose l : K) * (∑ k ∈ Finset.range (l + 1),
                (l.choose k : K) * u ^ k * v ^ (l - k)) * w ^ (p - l) by
              rw [Finset.mul_sum, Finset.sum_mul],
            add_pow, show ∑ k ∈ Finset.range (l + 1), (l.choose k : K) * u ^ k * v ^ (l - k) =
              ∑ k ∈ Finset.range (l + 1), u ^ k * v ^ (l - k) * (l.choose k : K) from
              Finset.sum_congr rfl fun k _ ↦ by ring]
    _ = (u + v + w) ^ p := by rw [add_pow]; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Double-sum factorial rational forms of `E_{3,p}` (`main.tex:112, 117, 120`). -/
theorem cauchyE3_fraction_double_sums {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let K := FractionRing (MvPolynomial (Fin 3) ℤ)
    let ι := algebraMap (MvPolynomial (Fin 3) ℤ) K
    let x := ι (MvPolynomial.X 0)
    let y := ι (MvPolynomial.X 1)
    let z := ι (MvPolynomial.X 2)
    let dblTerm (u v w : K) :=
      ((p.factorial : K) * w ^ p * (∑ k ∈ Finset.range (p + 1),
          ((k.factorial : K)⁻¹ * (u / v) ^ k) * ∑ l ∈ Finset.Icc k p,
            (((p - l).factorial : K)⁻¹ * ((l - k).factorial : K)⁻¹ * (v / w) ^ l)) -
        x ^ p - y ^ p - z ^ p) / ι ((p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ)
    ι (cauchyE3 p) = dblTerm x y z ∧
      ι (cauchyE3 p) = dblTerm y z x ∧ ι (cauchyE3 p) = dblTerm z x y := by
  intro K ι x y z dblTerm
  have hvar : ∀ i : Fin 3, ι (MvPolynomial.X i) ≠ 0 := fun i ↦
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero i))
  have hbase : ι (cauchyE3 p) = ((x + y + z) ^ p - x ^ p - y ^ p - z ^ p) /
      ι ((p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ) := by
    rw [← cauchyE3_fraction_identity hp hp3, cauchyH3_def, catalanPowerDiff_def]
    simp only [map_sub, map_pow, map_add]; dsimp only [x, y, z]
  dsimp only [dblTerm]
  exact ⟨by rw [hbase, double_sum_eq_add_pow p (hvar 1) (hvar 2)],
    by rw [hbase, double_sum_eq_add_pow p (hvar 2) (hvar 0), show x + y + z = y + z + x by ring],
    by rw [hbase, double_sum_eq_add_pow p (hvar 0) (hvar 1), show x + y + z = z + x + y by ring]⟩

end CauchyTrivariateQuotient

section GranvilleExpansionInB

/-- Invariance of `E_{3,p}(x, y, z)` under `φ : z ↦ -(x + y + z)` (`main.tex:85`). -/
theorem granvilleMap_cauchyE3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    granvilleMap ℤ (cauchyE3 p) = cauchyE3 p := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hpair : granvilleMap ℤ (catalanPairProd ℤ) = catalanPairProd ℤ := by
    rw [catalanPairProd_def]
    simp only [map_mul, map_add, granvilleMap_X_zero, granvilleMap_X_one, granvilleMap_X_two]; ring
  have hH : granvilleMap ℤ (cauchyH3 ℤ p) = cauchyH3 ℤ p := by
    have hneg : ∀ a : MvPolynomial (Fin 3) ℤ, (-a) ^ p = -(a ^ p) := fun a ↦ by
      rw [neg_pow, hp_odd.neg_one_pow, neg_one_mul]
    rw [cauchyH3_def, catalanPowerDiff_def]
    simp only [map_sub, map_pow, map_add, granvilleMap_X_zero, granvilleMap_X_one,
      granvilleMap_X_two, show MvPolynomial.X 0 + MvPolynomial.X 1 +
        -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) =
        -(MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) by ring, hneg]; ring
  apply mul_left_cancel₀ (cauchyE3_denom_ne_zero hp)
  calc (p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ * granvilleMap ℤ (cauchyE3 p)
      = granvilleMap ℤ ((p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ * cauchyE3 p) := by
          simp only [map_mul, map_natCast, hpair]
    _ = (p : MvPolynomial (Fin 3) ℤ) * catalanPairProd ℤ * cauchyE3 p := by
          rw [← cauchyH3_eq_mul_cauchyE3 hp hp3, hH]

/-- Polynomial `G(Y) ∈ ℤ[x, y][Y]` with `E_{3,p} = G(z(x + y + z))` (`main.tex:75–76, 84–85`). -/
noncomputable def cauchyE3_bPoly (p : ℕ) : Polynomial (MvPolynomial (Fin 2) ℤ) :=
  if h : p.Prime ∧ 3 < p then
    Classical.choose ((granville_invariant_iff_exists_comp ℤ (cauchyE3 p)).mp
      (granvilleMap_cauchyE3 h.1 h.2))
  else 0
theorem cauchyE3_bPoly_def (p : ℕ) : cauchyE3_bPoly p =
    if h : p.Prime ∧ 3 < p then
      Classical.choose ((granville_invariant_iff_exists_comp ℤ (cauchyE3 p)).mp
        (granvilleMap_cauchyE3 h.1 h.2))
    else 0 := by rfl

/-- Evaluation of `cauchyE3_bPoly p` at `b = z(x + y + z)` yields `E_{3,p}` (`main.tex:75`). -/
theorem cauchyE3_bPoly_spec {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ((cauchyE3_bPoly p).map (MvPolynomial.rename (Fin.last 2).succAbove).toRingHom).eval
        (granvilleGenerator ℤ) = cauchyE3 p := by
  rw [cauchyE3_bPoly_def]; split_ifs with h
  · exact Classical.choose_spec ((granville_invariant_iff_exists_comp ℤ (cauchyE3 p)).mp
      (granvilleMap_cauchyE3 h.1 h.2))
  · exact absurd ⟨hp, hp3⟩ h

/-- Composition form `(cauchyE3_bPoly p).comp (mvEquiv ℤ 2 b) = mvEquiv ℤ 2 E_{3,p}`. -/
theorem cauchyE3_bPoly_comp {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (cauchyE3_bPoly p).comp (mvEquiv ℤ 2 (granvilleGenerator ℤ)) = mvEquiv ℤ 2 (cauchyE3 p) := by
  rw [← mvEquiv_eval_map_rename, cauchyE3_bPoly_spec hp hp3]
private lemma mvEquiv_granvilleGenerator_eq :
    mvEquiv ℤ 2 (granvilleGenerator ℤ) =
      Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 + MvPolynomial.X 1) * Polynomial.X := by
  rw [granvilleGenerator_def, map_mul, map_add, map_add,
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    show (2 : Fin 3) = Fin.last 2 from rfl,
    mvEquiv_X_last, mvEquiv_X_castSucc, mvEquiv_X_castSucc, map_add]; ring

private lemma mvEquiv_cauchyE3_mul_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    let x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
    let s : MvPolynomial (Fin 2) ℤ := x + y
    Polynomial.C ((p : MvPolynomial (Fin 2) ℤ) * s) *
        (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (x * y)) *
        mvEquiv ℤ 2 (cauchyE3 p) =
      (Polynomial.X + Polynomial.C s) ^ p - Polynomial.X ^ p - Polynomial.C (x ^ p + y ^ p) := by
  intro x y s
  have h := congrArg (mvEquiv ℤ 2) (cauchyH3_eq_mul_cauchyE3 hp hp3)
  rw [cauchyH3_def, catalanPowerDiff_def, catalanPairProd_def] at h
  simp only [map_sub, map_pow, map_add, map_mul, map_natCast,
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    show (2 : Fin 3) = Fin.last 2 from rfl, mvEquiv_X_castSucc, mvEquiv_X_last] at h
  rw [← Polynomial.C_eq_natCast] at h
  calc Polynomial.C ((p : MvPolynomial (Fin 2) ℤ) * s) *
        (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (x * y)) *
        mvEquiv ℤ 2 (cauchyE3 p)
      = Polynomial.C (p : MvPolynomial (Fin 2) ℤ) *
          ((Polynomial.C x + Polynomial.C y) * (Polynomial.C y + Polynomial.X) *
            (Polynomial.X + Polynomial.C x)) * mvEquiv ℤ 2 (cauchyE3 p) := by
          simp only [s, map_add, map_mul]; ring
    _ = (Polynomial.X + Polynomial.C s) ^ p - Polynomial.X ^ p - Polynomial.C (x ^ p + y ^ p) := by
          rw [← h]; simp only [s, map_add, map_pow]; ring
private lemma poly_X_add_C_pow_coeff {S : Type*} [CommRing S] (s : S) {p k : ℕ} (hk : k ≤ p) :
    ((Polynomial.X + Polynomial.C s) ^ p).coeff k = (p.choose k : S) * s ^ (p - k) := by
  rw [add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      one_mul, mul_comm]
  · intro b _ hb; rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hb), zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
private lemma poly_X_add_C_pow_sub_coeff {S : Type*} [CommRing S] (s c : S) {p : ℕ} (hp : 2 ≤ p) :
    ((Polynomial.X + Polynomial.C s) ^ p - Polynomial.X ^ p - Polynomial.C c).coeff (p - 1) =
        (p : S) * s ∧ ∀ k : ℕ, p - 1 < k →
        ((Polynomial.X + Polynomial.C s) ^ p - Polynomial.X ^ p - Polynomial.C c).coeff k = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_sub, poly_X_add_C_pow_coeff s (by omega),
      ← Nat.choose_symm (by omega : p - 1 ≤ p), show p - (p - 1) = 1 by omega, pow_one,
      Nat.choose_one_right, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega),
      sub_zero, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ by omega), sub_zero]
  · intro k hk; rcases eq_or_ne k p with rfl | hne
    · rw [Polynomial.coeff_sub, Polynomial.coeff_sub, poly_X_add_C_pow_coeff s le_rfl,
        Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_X_pow,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sub_self, Polynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ by omega), sub_zero]
    · have hk_gt : p < k := by omega
      have hdeg1 : (Polynomial.X + Polynomial.C s).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (Nat.max_le.mpr ⟨Polynomial.natDegree_X_le, by rw [Polynomial.natDegree_C]; omega⟩)
      have hlt : ((Polynomial.X + Polynomial.C s) ^ p).natDegree < k :=
        Polynomial.natDegree_pow_le.trans_lt (by nlinarith)
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_zero,
        Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ by omega), sub_zero]
/-- Degree `(p - 3) / 2` and monicity (`a_0 = 1`) of `cauchyE3_bPoly p` (`main.tex:75–76`). -/
theorem cauchyE3_bPoly_natDegree_and_monic {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (cauchyE3_bPoly p).natDegree = (p - 3) / 2 ∧ (cauchyE3_bPoly p).Monic := by
  set x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  set y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  set s : MvPolynomial (Fin 2) ℤ := x + y
  set f := mvEquiv ℤ 2 (cauchyE3 p)
  set Q : Polynomial (MvPolynomial (Fin 2) ℤ) :=
    Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (x * y)
  obtain ⟨hQ_monic, hQ_deg⟩ := monic_and_natDegree_quad s (x * y)
  have hps_ne : (p : MvPolynomial (Fin 2) ℤ) * s ≠ 0 :=
    mul_ne_zero (mvPoly_natCast_ne_zero 2 hp) mvPoly2_X_add_X_ne_zero
  obtain ⟨hR_top, hR_hi⟩ := poly_X_add_C_pow_sub_coeff s (x ^ p + y ^ p) (by omega : 2 ≤ p)
  set R := (Polynomial.X + Polynomial.C s) ^ p - Polynomial.X ^ p - Polynomial.C (x ^ p + y ^ p)
  have hR_deg : R.natDegree = p - 1 := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hR_hi)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hR_top]; exact hps_ne))
  have hrel : Polynomial.C ((p : MvPolynomial (Fin 2) ℤ) * s) * Q * f = R :=
    mvEquiv_cauchyE3_mul_eq hp hp3
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have hc := congrArg (fun g : Polynomial _ ↦ g.coeff (p - 1)) hrel
    rw [hf0, mul_zero, Polynomial.coeff_zero, hR_top] at hc; exact hps_ne hc.symm
  have hC_ne : Polynomial.C ((p : MvPolynomial (Fin 2) ℤ) * s) ≠ 0 :=
    Polynomial.C_ne_zero.mpr hps_ne
  have hf_deg : f.natDegree = p - 3 := by
    have hdeg_lhs := congrArg Polynomial.natDegree hrel
    rw [Polynomial.natDegree_mul (mul_ne_zero hC_ne hQ_monic.ne_zero) hf_ne,
      Polynomial.natDegree_mul hC_ne hQ_monic.ne_zero, Polynomial.natDegree_C, hQ_deg,
      zero_add, hR_deg] at hdeg_lhs; omega
  have hf_monic : f.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hrel
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hQ_monic.leadingCoeff, mul_one, show R.leadingCoeff = (p : MvPolynomial (Fin 2) ℤ) * s by
        rw [Polynomial.leadingCoeff, hR_deg, hR_top]] at hlc
    exact mul_left_cancel₀ hps_ne (hlc.trans (mul_one _).symm)
  set b₁ := mvEquiv ℤ 2 (granvilleGenerator ℤ)
  obtain ⟨hb₁_monic, hb₁_deg⟩ : b₁.Monic ∧ b₁.natDegree = 2 := by
    simpa [b₁, mvEquiv_granvilleGenerator_eq, s, x, y] using monic_and_natDegree_quad s 0
  have hcomp : (cauchyE3_bPoly p).comp b₁ = f := cauchyE3_bPoly_comp hp hp3
  refine ⟨?_, ?_⟩
  · have hd := congrArg Polynomial.natDegree hcomp
    rw [Polynomial.natDegree_comp, hb₁_deg, hf_deg] at hd; omega
  · have hlc := congrArg Polynomial.leadingCoeff hcomp
    rw [Polynomial.leadingCoeff_comp (by omega : b₁.natDegree ≠ 0), hb₁_monic.leadingCoeff,
      one_pow, mul_one, hf_monic.leadingCoeff] at hlc; exact hlc
/-- Constant term `(cauchyE3_bPoly p).coeff 0 = cauchyE2 p` (`a_n = E_{2,p}`, `main.tex:76`). -/
theorem cauchyE3_bPoly_coeff_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (cauchyE3_bPoly p).coeff 0 = cauchyE2 p := by
  have hev := congrArg (fun g : Polynomial _ ↦ g.eval 0) (cauchyE3_bPoly_comp hp hp3)
  rw [Polynomial.eval_comp, show (mvEquiv ℤ 2 (granvilleGenerator ℤ)).eval 0 = 0 by
      rw [mvEquiv_granvilleGenerator_eq]; simp,
    ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero] at hev
  exact hev.trans (mvEquiv_cauchyE3_coeff_zero hp hp3)
/-- Coefficients `a_k ∈ ℤ[x, y]` in `E_{3,p} = b^n + a_1 b^{n-1} + ⋯ + a_n` (`main.tex:75`). -/
noncomputable def cauchyE3_bCoeff (p k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (cauchyE3_bPoly p).coeff ((p - 3) / 2 - k)
theorem cauchyE3_bCoeff_def (p k : ℕ) :
    cauchyE3_bCoeff p k = (cauchyE3_bPoly p).coeff ((p - 3) / 2 - k) := by rfl
@[simp]
theorem cauchyE3_bCoeff_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : cauchyE3_bCoeff p 0 = 1 := by
  obtain ⟨hdeg, hmonic⟩ := cauchyE3_bPoly_natDegree_and_monic hp hp3
  rw [cauchyE3_bCoeff_def, Nat.sub_zero, ← hdeg]; exact hmonic.leadingCoeff
@[simp]
theorem cauchyE3_bCoeff_last {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    cauchyE3_bCoeff p ((p - 3) / 2) = cauchyE2 p := by
  rw [cauchyE3_bCoeff_def, Nat.sub_self]; exact cauchyE3_bPoly_coeff_zero hp hp3
private lemma comp_X_sq_add_C_mul_X_coeff_one {S : Type*} [CommRing S] (G : Polynomial S) (s : S) :
    (G.comp (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X)).coeff 1 = s * G.coeff 1 := by
  set b : Polynomial S := Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X
  conv_lhs => rw [G.as_sum_range]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  by_cases h1 : 1 ∈ Finset.range (G.natDegree + 1)
  · rw [← Finset.add_sum_erase _ _ h1, Finset.sum_eq_zero, add_zero, Polynomial.monomial_comp,
      Polynomial.coeff_C_mul]
    · simp only [b, pow_one, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        OfNat.one_ne_ofNat, ↓reduceIte, zero_add, Polynomial.coeff_C_mul_X]; simp [mul_comm]
    · intro n hn; rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
      rcases n with _ | _ | m
      · rw [pow_zero, Polynomial.coeff_one]; simp
      · exact absurd rfl (Finset.mem_erase.mp hn).1
      · obtain ⟨q, hq⟩ := (pow_dvd_pow Polynomial.X (by omega : 2 ≤ m + 2)).trans
          (pow_dvd_pow_of_dvd (⟨Polynomial.X + Polynomial.C s, by ring⟩ : Polynomial.X ∣ b) (m + 2))
        rw [hq, Polynomial.coeff_X_pow_mul']; simp
  · have hdeg0 : G.natDegree = 0 := by simp at h1; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : 1 > G.natDegree), mul_zero]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    obtain rfl : n = 0 := by simp at hn; omega
    simp
/-- Correspondent's identity `a_n + x y a_{n-1} = (x + y)^{p - 3}` (`main.tex:78`). -/
theorem cauchyE3_bCoeff_last_add_mul {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    cauchyE3_bCoeff p ((p - 3) / 2) +
        (MvPolynomial.X 0 * MvPolynomial.X 1) * cauchyE3_bCoeff p ((p - 3) / 2 - 1) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (p - 3) := by
  have hp5 : 5 ≤ p := by obtain ⟨r, rfl⟩ := hp.odd_of_ne_two (by omega); omega
  set x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  set y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  set s : MvPolynomial (Fin 2) ℤ := x + y
  set f := mvEquiv ℤ 2 (cauchyE3 p)
  have hps_ne : (p : MvPolynomial (Fin 2) ℤ) * s ≠ 0 :=
    mul_ne_zero (mvPoly_natCast_ne_zero 2 hp) mvPoly2_X_add_X_ne_zero
  have hrel := congrArg (fun g : Polynomial _ ↦ g.coeff 1) (mvEquiv_cauchyE3_mul_eq hp hp3)
  have hlhs :
      (Polynomial.C ((p : MvPolynomial (Fin 2) ℤ) * s) *
          (Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C (x * y)) * f).coeff 1 =
        (p : MvPolynomial (Fin 2) ℤ) * s * (s * f.coeff 0 + x * y * f.coeff 1) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, add_mul, Polynomial.coeff_add,
      Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', mul_assoc (Polynomial.C s),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]; simp
  have hrhs : ((Polynomial.X + Polynomial.C s) ^ p - Polynomial.X ^ p -
      Polynomial.C (x ^ p + y ^ p)).coeff 1 = (p : MvPolynomial (Fin 2) ℤ) * s * s ^ (p - 2) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, poly_X_add_C_pow_coeff s (k := 1) (by omega),
      Nat.choose_one_right, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega),
      sub_zero, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ by omega), sub_zero,
      show s ^ (p - 1) = s * s ^ (p - 2) by rw [← pow_succ']; congr 1; omega]; ring
  rw [hlhs, hrhs] at hrel
  have hsf : s * f.coeff 0 + x * y * f.coeff 1 = s ^ (p - 2) := mul_left_cancel₀ hps_ne hrel
  have hf1 : f.coeff 1 = s * cauchyE3_bCoeff p ((p - 3) / 2 - 1) := by
    have hcomp := congrArg (fun g : Polynomial _ ↦ g.coeff 1) (cauchyE3_bPoly_comp hp hp3)
    rw [mvEquiv_granvilleGenerator_eq, comp_X_sq_add_C_mul_X_coeff_one] at hcomp
    rw [cauchyE3_bCoeff_def, show (p - 3) / 2 - ((p - 3) / 2 - 1) = 1 by omega]; exact hcomp.symm
  rw [hf1] at hsf
  rw [cauchyE3_bCoeff_last hp hp3, ← mvEquiv_cauchyE3_coeff_zero hp hp3]
  apply mul_left_cancel₀ (mvPoly2_X_add_X_ne_zero : s ≠ 0)
  calc s * (f.coeff 0 + x * y * cauchyE3_bCoeff p ((p - 3) / 2 - 1))
      = s ^ (p - 2) := by linear_combination hsf
    _ = s * s ^ (p - 3) := by rw [← pow_succ']; congr 1; omega
private lemma monom_two_coeff (c : ℤ) (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.C c * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ a *
        MvPolynomial.X 1 ^ b).coeff d =
      if Finsupp.single 0 a + Finsupp.single 1 b = d then c else 0 := by
  rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
private lemma coeff_sum_monom_two (S : Finset ℕ) (c : ℕ → ℤ) (a b : ℕ → ℕ)
    (k₀ : ℕ) (hk₀ : k₀ ∈ S) (hb_eq : b k₀ = 1) (ha_inj : ∀ k ∈ S, k ≠ k₀ → a k ≠ a k₀) :
    (∑ k ∈ S, MvPolynomial.C (c k) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ a k *
        MvPolynomial.X 1 ^ b k).coeff (Finsupp.single 0 (a k₀) + Finsupp.single 1 1) = c k₀ := by
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single k₀]
  · rw [monom_two_coeff, hb_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · intro k hk hne; rw [monom_two_coeff, ite_eq_right_iff.mpr
      (fun heq ↦ absurd (by simpa using Finsupp.ext_iff.mp heq 0) (ha_inj k hk hne))]
  · intro hnot; exact absurd hk₀ hnot
/-- Second coefficient `a_n^{(2)}` of `a_n = E_{2,p}(x, y)` equals `(p - 3) / 2` (`main.tex:82`). -/
theorem cauchyE2_second_coeff {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (cauchyE2 p).coeff (Finsupp.single 0 (p - 4) + Finsupp.single 1 1) =
      (((p - 3) / 2 : ℕ) : ℤ) := by
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
  have ha0 : p - 3 - 1 = p - 4 := by omega
  have hsum := coeff_sum_monom_two (Finset.Ico 1 (p - 1)) (cauchyE2Coeff p)
    (fun k ↦ k - 1) (fun k ↦ p - k - 2) (p - 3) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (by omega) (fun k hk hne ↦ by rw [Finset.mem_Ico] at hk; omega)
  rw [ha0] at hsum; rw [cauchyE2_def, hsum, cauchyE2Coeff_def]
  have hev : Even (p - 3) := ⟨r - 1, by omega⟩
  have hch : (p - 1).choose (p - 3) = r * (2 * r - 1) := by
    rw [← Nat.choose_symm (by omega : p - 3 ≤ p - 1), show p - 1 - (p - 3) = 2 by omega,
      Nat.choose_two_right, show p - 1 - 1 = p - 2 by omega,
      show (p - 1) * (p - 2) = 2 * (r * (2 * r - 1)) by
        rcases r with _ | r'; · omega
        simp [hr]; ring, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  rw [hch, hev.neg_one_pow,
    show ((r * (2 * r - 1) : ℕ) : ℤ) - 1 = (p : ℤ) * ((r - 1 : ℕ) : ℤ) by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_sub (by omega : 1 ≤ r),
        hr]; push_cast; ring,
    Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp.pos)),
    show (p - 3) / 2 = r - 1 by omega]
/-- Equality `a_{n-1}^{(1)} = a_n^{(2)} = (p - 3) / 2` (`main.tex:82`). -/
theorem cauchyE3_bCoeff_penult_first_coeff {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (cauchyE3_bCoeff p ((p - 3) / 2 - 1)).coeff (Finsupp.single 0 (p - 5)) =
      (((p - 3) / 2 : ℕ) : ℤ) := by
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
  have hp5 : 5 ≤ p := by omega
  set d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (p - 4) + Finsupp.single 1 1
  have hrel := congrArg (fun g : MvPolynomial (Fin 2) ℤ ↦ g.coeff d₀)
    (cauchyE3_bCoeff_last_add_mul hp hp3)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, cauchyE3_bCoeff_last hp hp3,
    cauchyE2_second_coeff hp hp3] at hrel
  have hxy : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    change MvPolynomial.monomial (Finsupp.single 0 1) 1 *
      MvPolynomial.monomial (Finsupp.single 1 1) 1 = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
  have hd_eq : d₀ = (Finsupp.single 0 1 + Finsupp.single 1 1) + Finsupp.single 0 (p - 5) := by
    ext j; fin_cases j <;> simp [d₀]; omega
  have hrhs_coeff :
      ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ (p - 3)).coeff d₀ =
        ((p - 3 : ℕ) : ℤ) := by
    rw [add_pow, MvPolynomial.coeff_sum, Finset.sum_eq_single (p - 4)]
    · rw [← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _), ← mul_assoc, monom_two_coeff,
        ite_eq_left_iff.mpr (fun h ↦ by exfalso; apply h; ext j; fin_cases j <;> simp [d₀]; omega),
        ← Nat.choose_symm (by omega : p - 4 ≤ p - 3), show p - 3 - (p - 4) = 1 by omega,
        Nat.choose_one_right]
    · intro k hk _; rw [Finset.mem_range] at hk
      rw [← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _), ← mul_assoc, monom_two_coeff,
        ite_eq_right_iff.mpr
          (fun heq ↦ by have h0 := Finsupp.ext_iff.mp heq 0; (simp [d₀] at h0; omega))]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hxy, hrhs_coeff, hd_eq, MvPolynomial.coeff_monomial_mul, one_mul] at hrel; omega

end GranvilleExpansionInB

end Papers.arxiv_2303_12523
