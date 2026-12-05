module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaïmi, "On Salem numbers which are
   exceptional units", arXiv:2309.07723, https://arxiv.org/abs/2309.07723. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Algebra.Polynomial.JoukowskyLift
import PaperLib.NumberTheory.AlgebraicIntegers.TrigonometricLehmer
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Cyclotomic and Chebyshev Trace Polynomials

This module formalizes the cyclotomic trace polynomials $C_n(x)$, the rescaled Chebyshev trace
polynomials $t_k(x)$, and their coprimality theory from Toufik Zaïmi's preprint
*On Salem numbers which are exceptional units* (`main.tex`,
lines 208–218 and 634–709).

## Main declarations

* `Polynomial.cyclotomicTracePoly`: the trace polynomial $C_n(x) \in \mathbb{Z}[X]$ of
  $(x^n - 1)/(x - 1)$ for odd $n \ge 1$ and of $(x^n - 1)/(x^2 - 1)$ for even $n \ge 2$ (with
  $C_0 = 1$), together with small values `cyclotomicTracePoly_one` through
  `cyclotomicTracePoly_six`, monicity, degrees, reciprocal lift identities, the real product
  formula `map_real_cyclotomicTracePoly_eq_prod`, root bounds in `(-2, 2)`, splitting and
  separability over `ℝ` and `ℚ`, and `eval_cyclotomicTracePoly_or_boundary_of_pow_eq_one`.
* `Polynomial.chebyshevTracePoly`: the first-kind rescaled Chebyshev trace polynomial
  $t_k(x) \in \mathbb{Z}[X]$ (`1` for $k = 0$, `Polynomial.Chebyshev.C ℤ k` for $k \ge 1$), with
  low-index values, recurrence `chebyshevTracePoly_add_two` ($1 \le k$), monicity, degree,
  trigonometric evaluation `aeval_chebyshevTracePoly_two_mul_cos`, real product formula
  `map_real_chebyshevTracePoly_eq_prod`, splitting, separability, and root bounds in `(-2, 2)`.
* **Coprimality bridge (`ℤ[X]`, `ℚ[X]`, `ℂ`)**:
  `isCoprime_map_rat_iff_aeval_complex_ne_zero`, `Monic.forall_dvd_isUnit_iff_isCoprime_map_rat`,
  `Monic.forall_dvd_isUnit_iff_aeval_complex_ne_zero`, and `Monic.coprime_tfae`.
* **Coprimality and auxiliary lemmas**:
  `isCoprime_map_rat_chebyshevTracePoly_cyclotomicTracePoly` and
  `isUnit_of_dvd_chebyshevTracePoly_of_dvd_cyclotomicTracePoly` (Lemma 1),
  `isCoprime_map_rat_cyclotomicTracePoly_iff` and
  `forall_dvd_isUnit_cyclotomicTracePoly_iff` (Lemma 2), and
  `X_sub_one_mul_chebyshevTracePoly_aux` (Theorem 1(iv) auxiliary polynomial).

## Source correspondence

* `main.tex`:
  * Lines 208–218: `Polynomial.cyclotomicTracePoly`, `Polynomial.cyclotomicTracePoly_one`,
    `Polynomial.cyclotomicTracePoly_two`, `Polynomial.monic_cyclotomicTracePoly`,
    `Polynomial.map_real_cyclotomicTracePoly_eq_prod`,
    `Polynomial.separable_map_real_cyclotomicTracePoly`,
    `Polynomial.im_eq_zero_and_re_mem_Ioo_of_aeval_cyclotomicTracePoly`.
  * Lines 641–651, 688: `Polynomial.chebyshevTracePoly`, `Polynomial.chebyshevTracePoly_zero`,
    `Polynomial.chebyshevTracePoly_one`, `Polynomial.chebyshevTracePoly_two`,
    `Polynomial.chebyshevTracePoly_add_two`, `Polynomial.monic_chebyshevTracePoly`,
    `Polynomial.natDegree_chebyshevTracePoly`, `Polynomial.aeval_chebyshevTracePoly_two_mul_cos`,
    `Polynomial.map_real_chebyshevTracePoly_eq_prod`,
    `Polynomial.separable_map_real_chebyshevTracePoly`.
  * Lines 655–666 (Lemma 1):
    `Polynomial.isCoprime_map_rat_chebyshevTracePoly_cyclotomicTracePoly`,
    `Polynomial.isUnit_of_dvd_chebyshevTracePoly_of_dvd_cyclotomicTracePoly`.
  * Lines 673–680 (Lemma 2): `Polynomial.isCoprime_map_rat_cyclotomicTracePoly_iff`,
    `Polynomial.forall_dvd_isUnit_cyclotomicTracePoly_iff`.
  * Lines 695–706 (Theorem 1(iv) auxiliary lemma):
    `Polynomial.X_sub_one_mul_chebyshevTracePoly_aux`.
-/

@[expose] public section

namespace Papers.arxiv_2309_07723

open _root_.Polynomial

namespace Polynomial

section PrivateHelpers

private lemma isCoprime_X_sub_C_of_ne {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  refine ⟨-C (a - b)⁻¹, C (a - b)⁻¹, ?_⟩
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  calc
    -C (a - b)⁻¹ * (X - C a) + C (a - b)⁻¹ * (X - C b)
      = C ((a - b)⁻¹ * (a - b)) := by rw [C_mul, C_sub]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hne, C_1]

private lemma eq_prod_X_sub_C_of_monic_of_injOn {K : Type*} [Field K] {p : K[X]}
    {s : Finset ℕ} {r : ℕ → K} (hp : p.Monic) (hdeg : p.natDegree ≤ s.card)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (hroot : ∀ i ∈ s, p.eval (r i) = 0) :
    p = ∏ i ∈ s, (X - C (r i)) := by
  classical
  have hmon_prod : (∏ i ∈ s, (X - C (r i))).Monic := monic_prod_X_sub_C r s
  have hdeg_prod : (∏ i ∈ s, (X - C (r i))).natDegree = s.card := by
    rw [natDegree_prod_of_monic (f := fun i ↦ X - C (r i)) (s := s)
      fun i _ ↦ monic_X_sub_C (r i)]
    simp
  have hdvd : (∏ i ∈ s, (X - C (r i))) ∣ p := by
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ ?_) fun i hi ↦ ?_
    · exact isCoprime_X_sub_C_of_ne fun h ↦ hij (hinj i hi j hj h)
    · exact dvd_iff_isRoot.mpr (hroot i hi)
  exact eq_of_monic_of_dvd_of_natDegree_le hmon_prod hp hdvd (hdeg.trans hdeg_prod.symm.le)

private lemma two_mul_cos_mem_Ioo_of_mem_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    2 * Real.cos θ ∈ Set.Ioo (-2 : ℝ) 2 := by
  have hlt1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
  have hgt1 : -1 < Real.cos θ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
  exact ⟨by linarith, by linarith⟩

private lemma exp_mul_I_add_inv (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

private lemma exp_mul_I_ne_one_and_ne_neg_one {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 ∧ Complex.exp ((θ : ℂ) * Complex.I) ≠ -1 := by
  have hmem := two_mul_cos_mem_Ioo_of_mem_Ioo h0 hpi
  constructor
  · intro h1
    have hsum := congrArg (fun z : ℂ ↦ (z + z⁻¹).re) h1
    rw [exp_mul_I_add_inv, Complex.ofReal_re] at hsum
    norm_num at hsum
    linarith [hmem.2]
  · intro hm1
    have hsum := congrArg (fun z : ℂ ↦ (z + z⁻¹).re) hm1
    rw [exp_mul_I_add_inv, Complex.ofReal_re] at hsum
    norm_num at hsum
    linarith [hmem.1]

private lemma eq_of_cos_eq_of_mem_Icc {α β : ℝ} (hα : α ∈ Set.Icc 0 Real.pi)
    (hβ : β ∈ Set.Icc 0 Real.pi) (hcos : Real.cos α = Real.cos β) : α = β :=
  Real.strictAntiOn_cos.injOn hα hβ hcos

private lemma aeval_ofReal_eq (f : ℤ[X]) (x : ℝ) :
    aeval (x : ℂ) f = ((aeval x f : ℝ) : ℂ) := by
  rw [aeval_def, aeval_def]
  have hcomp : algebraMap ℤ ℂ = Complex.ofRealHom.comp (algebraMap ℤ ℝ) := by
    ext n; simp
  rw [hcomp]
  exact (hom_eval₂ f (algebraMap ℤ ℝ) Complex.ofRealHom x).symm

private lemma im_eq_zero_and_re_mem_Ioo_of_eq_two_mul_cos {z : ℂ} {θ : ℝ} (h0 : 0 < θ)
    (hpi : θ < Real.pi) (hz : z = (2 * Real.cos θ : ℂ)) :
    z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2 := by
  have hz_eq : z = ((2 * Real.cos θ : ℝ) : ℂ) := by rw [hz]; push_cast; rfl
  rw [hz_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, two_mul_cos_mem_Ioo_of_mem_Ioo h0 hpi⟩

private lemma separable_map_rat_of_real {p : ℤ[X]}
    (hp : (p.map (Int.castRingHom ℝ)).Separable) :
    (p.map (Int.castRingHom ℚ)).Separable := by
  have hmap : (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) =
      p.map (Int.castRingHom ℝ) := by
    rw [Polynomial.map_map]; congr 1
  rw [← separable_map (algebraMap ℚ ℝ), hmap]
  exact hp

private lemma aeval_add_inv_eq_zero_of_aeval_reciprocalLift {m : ℕ} {P : ℤ[X]} {ζ : ℂ}
    (hdeg : P.natDegree ≤ m) (hζ0 : ζ ≠ 0) (hlift : aeval ζ (reciprocalLift m P) = 0) :
    aeval (ζ + ζ⁻¹) P = 0 := by
  have hdegC : (P.map (Int.castRingHom ℂ)).natDegree ≤ m := by
    rwa [natDegree_map_eq_of_injective Int.cast_injective]
  rw [aeval_def, eval₂_eq_eval_map, reciprocalLift_map] at hlift
  change eval ζ (reciprocalLift m (P.map (Int.castRingHom ℂ))) = 0 at hlift
  rw [eval_reciprocalLift hdegC hζ0] at hlift
  have hint_map : Int.castRingHom ℂ = algebraMap ℤ ℂ := rfl
  rw [hint_map, ← eval₂_eq_eval_map, ← aeval_def] at hlift
  exact (mul_eq_zero.mp hlift).resolve_left (pow_ne_zero m hζ0)

private lemma map_int_complex_eq (f : ℤ[X]) :
    f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
  rw [Polynomial.map_map]; congr 1

end PrivateHelpers

section CyclotomicTrace

private noncomputable def geomSumPoly (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range n, X ^ i

private noncomputable def evenGeomSumPoly (m : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range m, X ^ (2 * i)

private lemma X_pow_sub_one_divByMonic_X_sub_one (n : ℕ) :
    (X ^ n - 1 : ℤ[X]) /ₘ (X - 1) = geomSumPoly n := by
  refine (div_modByMonic_unique (geomSumPoly n) 0 (monic_X_sub_C 1) ⟨?_, ?_⟩).1
  · rw [zero_add, mul_comm, C_1, geomSumPoly, geom_sum_mul]
  · rw [degree_zero, degree_X_sub_C]
    exact WithBot.bot_lt_coe 1

private lemma X_pow_sub_one_divByMonic_X_sq_sub_one {n : ℕ} (hn : Even n) :
    (X ^ n - 1 : ℤ[X]) /ₘ (X ^ 2 - 1) = evenGeomSumPoly (n / 2) := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
  have hm : (2 * m) / 2 = m := by omega
  rw [hm]
  have hmon : (X ^ 2 - 1 : ℤ[X]).Monic := by
    rw [← C_1]
    exact monic_X_pow_sub_C 1 two_ne_zero
  refine (div_modByMonic_unique (evenGeomSumPoly m) 0 hmon ⟨?_, ?_⟩).1
  · rw [zero_add, mul_comm]
    have hsum : evenGeomSumPoly m = ∑ i ∈ Finset.range m, (X ^ 2 : ℤ[X]) ^ i := by
      rw [evenGeomSumPoly]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul]
    rw [hsum, geom_sum_mul, ← pow_mul]
  · have hdeg : (X ^ 2 - 1 : ℤ[X]).degree = 2 := by
      rw [← C_1]
      exact degree_X_pow_sub_C two_pos 1
    rw [degree_zero, hdeg]
    exact WithBot.bot_lt_coe 2

private lemma coeff_geomSumPoly (n k : ℕ) :
    (geomSumPoly n).coeff k = if k < n then 1 else 0 := by
  have hc : (geomSumPoly n).coeff k = ∑ i ∈ Finset.range n, (X ^ i : ℤ[X]).coeff k := by
    simp [geomSumPoly]
  rw [hc]
  simp only [coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  · exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [show k ≠ i by omega]

private lemma natDegree_geomSumPoly {n : ℕ} (hn : 1 ≤ n) :
    (geomSumPoly n).natDegree = n - 1 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [coeff_geomSumPoly, ite_eq_right (by omega)]
  · rw [coeff_geomSumPoly, ite_eq_left (by omega)]; exact one_ne_zero

private lemma monic_geomSumPoly {n : ℕ} (hn : 1 ≤ n) : (geomSumPoly n).Monic := by
  rw [Monic, leadingCoeff, natDegree_geomSumPoly hn, coeff_geomSumPoly, ite_eq_left (by omega)]

private lemma isSelfReciprocal_geomSumPoly {n : ℕ} (hn : 1 ≤ n) :
    (geomSumPoly n).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff_coeff]
  intro k hk
  rw [natDegree_geomSumPoly hn] at hk
  rw [natDegree_geomSumPoly hn, coeff_geomSumPoly, coeff_geomSumPoly,
    ite_eq_left (by omega), ite_eq_left (by omega)]

private lemma coeff_evenGeomSumPoly (m k : ℕ) :
    (evenGeomSumPoly m).coeff k = if k % 2 = 0 ∧ k < 2 * m then 1 else 0 := by
  have hc : (evenGeomSumPoly m).coeff k =
      ∑ i ∈ Finset.range m, (X ^ (2 * i) : ℤ[X]).coeff k := by
    simp [evenGeomSumPoly]
  rw [hc]
  simp only [coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (k / 2)]
    · rw [ite_eq_left (by omega)]
    · intro i _ hik; simp [show k ≠ 2 * i by omega]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [show k ≠ 2 * i by omega]

private lemma natDegree_evenGeomSumPoly {m : ℕ} (hm : 1 ≤ m) :
    (evenGeomSumPoly m).natDegree = 2 * (m - 1) := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [coeff_evenGeomSumPoly]; split_ifs with h <;> [omega; rfl]
  · rw [coeff_evenGeomSumPoly, ite_eq_left (by omega)]; exact one_ne_zero

private lemma monic_evenGeomSumPoly {m : ℕ} (hm : 1 ≤ m) : (evenGeomSumPoly m).Monic := by
  rw [Monic, leadingCoeff, natDegree_evenGeomSumPoly hm, coeff_evenGeomSumPoly,
    ite_eq_left (by omega)]

private lemma isSelfReciprocal_evenGeomSumPoly {m : ℕ} (hm : 1 ≤ m) :
    (evenGeomSumPoly m).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff_coeff]
  intro k hk
  rw [natDegree_evenGeomSumPoly hm] at hk
  rw [natDegree_evenGeomSumPoly hm, coeff_evenGeomSumPoly, coeff_evenGeomSumPoly]
  by_cases hmod : k % 2 = 0
  · rw [ite_eq_left ⟨hmod, by omega⟩, ite_eq_left ⟨by omega, by omega⟩]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The cyclotomic trace polynomial `C_n(x) : ℤ[X]`, defined as the Joukowsky reciprocal trace of
`(X ^ n - 1) /ₘ (X - 1)` when `n ≥ 1` is odd, of `(X ^ n - 1) /ₘ (X ^ 2 - 1)` when `n ≥ 2` is
even, and `1` at `n = 0`. -/
noncomputable def cyclotomicTracePoly (n : ℕ) : ℤ[X] :=
  if n = 0 then 1
  else if n % 2 = 1 then
    reciprocalTrace ((n - 1) / 2) ((X ^ n - 1 : ℤ[X]) /ₘ (X - 1))
  else
    reciprocalTrace ((n - 2) / 2) ((X ^ n - 1 : ℤ[X]) /ₘ (X ^ 2 - 1))

/-- Definitional expansion of `Polynomial.cyclotomicTracePoly`. -/
theorem cyclotomicTracePoly_def (n : ℕ) :
    cyclotomicTracePoly n =
      if n = 0 then 1
      else if n % 2 = 1 then
        reciprocalTrace ((n - 1) / 2) ((X ^ n - 1 : ℤ[X]) /ₘ (X - 1))
      else
        reciprocalTrace ((n - 2) / 2) ((X ^ n - 1 : ℤ[X]) /ₘ (X ^ 2 - 1)) :=
  rfl

/-- At `n = 0`, `cyclotomicTracePoly 0 = 1`. -/
@[simp, grind =]
theorem cyclotomicTracePoly_zero : cyclotomicTracePoly 0 = 1 := by
  rw [cyclotomicTracePoly_def, ite_eq_left rfl]

/-- For odd `n`, `cyclotomicTracePoly n` is `reciprocalTrace ((n - 1) / 2)` of
`(X ^ n - 1) /ₘ (X - 1)`. -/
theorem cyclotomicTracePoly_of_odd {n : ℕ} (hn : Odd n) :
    cyclotomicTracePoly n = reciprocalTrace ((n - 1) / 2) ((X ^ n - 1 : ℤ[X]) /ₘ (X - 1)) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
  rw [cyclotomicTracePoly_def, ite_eq_right hn0, ite_eq_left hmod]

/-- For even `n ≥ 2`, `cyclotomicTracePoly n` is `reciprocalTrace ((n - 2) / 2)` of
`(X ^ n - 1) /ₘ (X ^ 2 - 1)`. -/
theorem cyclotomicTracePoly_of_even {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) :
    cyclotomicTracePoly n =
      reciprocalTrace ((n - 2) / 2) ((X ^ n - 1 : ℤ[X]) /ₘ (X ^ 2 - 1)) := by
  have hn0 : n ≠ 0 := by omega
  have hmod : n % 2 ≠ 1 := by rw [Nat.even_iff.mp hn]; omega
  rw [cyclotomicTracePoly_def, ite_eq_right hn0, ite_eq_right hmod]

/-- At `n = 1`, `cyclotomicTracePoly 1 = 1`. -/
@[simp, grind =]
theorem cyclotomicTracePoly_one : cyclotomicTracePoly 1 = 1 := by
  rw [cyclotomicTracePoly_of_odd odd_one, X_pow_sub_one_divByMonic_X_sub_one,
    show (1 - 1) / 2 = 0 by norm_num, reciprocalTrace_zero, geomSumPoly]
  simp

/-- At `n = 2`, `cyclotomicTracePoly 2 = 1`. -/
@[simp, grind =]
theorem cyclotomicTracePoly_two : cyclotomicTracePoly 2 = 1 := by
  rw [cyclotomicTracePoly_of_even le_rfl even_two,
    X_pow_sub_one_divByMonic_X_sq_sub_one even_two,
    show (2 - 2) / 2 = 0 by norm_num, show (2 : ℕ) / 2 = 1 by norm_num,
    reciprocalTrace_zero, evenGeomSumPoly]
  simp

/-- At `n = 3`, `cyclotomicTracePoly 3 = X + 1`. -/
theorem cyclotomicTracePoly_three : cyclotomicTracePoly 3 = X + 1 := by
  rw [cyclotomicTracePoly_of_odd (by decide : Odd 3), X_pow_sub_one_divByMonic_X_sub_one,
    show (3 - 1) / 2 = 1 by norm_num, reciprocalTrace_one,
    show geomSumPoly 3 = X ^ 2 + X + 1 by
      simp [geomSumPoly, Finset.sum_range_succ]; ring]
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]; norm_num

/-- At `n = 4`, `cyclotomicTracePoly 4 = X`. -/
theorem cyclotomicTracePoly_four : cyclotomicTracePoly 4 = X := by
  rw [cyclotomicTracePoly_of_even (by decide) (by decide : Even 4),
    X_pow_sub_one_divByMonic_X_sq_sub_one (by decide : Even 4),
    show (4 - 2) / 2 = 1 by norm_num, show (4 : ℕ) / 2 = 2 by norm_num, reciprocalTrace_one,
    show evenGeomSumPoly 2 = X ^ 2 + 1 by simp [evenGeomSumPoly, Finset.sum_range_succ]; ring]
  simp only [coeff_add, coeff_X_pow, coeff_one]; norm_num

/-- At `n = 5`, `cyclotomicTracePoly 5 = X ^ 2 + X - 1`. -/
theorem cyclotomicTracePoly_five : cyclotomicTracePoly 5 = X ^ 2 + X - 1 := by
  rw [cyclotomicTracePoly_of_odd (by decide : Odd 5), X_pow_sub_one_divByMonic_X_sub_one,
    show (5 - 1) / 2 = 2 by norm_num, reciprocalTrace_two,
    show geomSumPoly 5 = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 by
      simp [geomSumPoly, Finset.sum_range_succ]; ring]
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]; norm_num; ring

/-- At `n = 6`, `cyclotomicTracePoly 6 = X ^ 2 - 1`. -/
theorem cyclotomicTracePoly_six : cyclotomicTracePoly 6 = X ^ 2 - 1 := by
  rw [cyclotomicTracePoly_of_even (by decide) (by decide : Even 6),
    X_pow_sub_one_divByMonic_X_sq_sub_one (by decide : Even 6),
    show (6 - 2) / 2 = 2 by norm_num, show (6 : ℕ) / 2 = 3 by norm_num, reciprocalTrace_two,
    show evenGeomSumPoly 3 = X ^ 4 + X ^ 2 + 1 by
      simp [evenGeomSumPoly, Finset.sum_range_succ]; ring]
  simp only [coeff_add, coeff_X_pow, coeff_one]; norm_num; ring

/-- For odd `n`, `cyclotomicTracePoly n` has `natDegree = (n - 1) / 2`. -/
theorem natDegree_cyclotomicTracePoly_of_odd {n : ℕ} (hn : Odd n) :
    (cyclotomicTracePoly n).natDegree = (n - 1) / 2 := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  rw [cyclotomicTracePoly_of_odd hn, X_pow_sub_one_divByMonic_X_sub_one]
  refine natDegree_reciprocalTrace ?_
  rw [natDegree_geomSumPoly hn1]
  obtain ⟨k, rfl⟩ := hn
  omega

/-- For even `n ≥ 2`, `cyclotomicTracePoly n` has `natDegree = (n - 2) / 2`. -/
theorem natDegree_cyclotomicTracePoly_of_even {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) :
    (cyclotomicTracePoly n).natDegree = (n - 2) / 2 := by
  have hm1 : 1 ≤ n / 2 := by omega
  rw [cyclotomicTracePoly_of_even hn2 hn, X_pow_sub_one_divByMonic_X_sq_sub_one hn]
  refine natDegree_reciprocalTrace ?_
  rw [natDegree_evenGeomSumPoly hm1]
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hn
  omega

/-- For every `1 ≤ n`, `cyclotomicTracePoly n` is monic. -/
theorem monic_cyclotomicTracePoly {n : ℕ} (hn : 1 ≤ n) : (cyclotomicTracePoly n).Monic := by
  rcases Nat.even_or_odd n with hev | hod
  · have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hev; omega
    have hm1 : 1 ≤ n / 2 := by omega
    rw [cyclotomicTracePoly_of_even hn2 hev, X_pow_sub_one_divByMonic_X_sq_sub_one hev]
    refine monic_reciprocalTrace (monic_evenGeomSumPoly hm1) ?_
    rw [natDegree_evenGeomSumPoly hm1]
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hev
    omega
  · rw [cyclotomicTracePoly_of_odd hod, X_pow_sub_one_divByMonic_X_sub_one]
    refine monic_reciprocalTrace (monic_geomSumPoly hn) ?_
    rw [natDegree_geomSumPoly hn]
    obtain ⟨k, rfl⟩ := hod
    omega

/-- Reciprocal lift identity for odd `n`:
`reciprocalLift ((n - 1) / 2) (cyclotomicTracePoly n) * (X - 1) = X ^ n - 1`. -/
theorem reciprocalLift_cyclotomicTracePoly_mul_of_odd {n : ℕ} (hn : Odd n) :
    reciprocalLift ((n - 1) / 2) (cyclotomicTracePoly n) * (X - 1) = X ^ n - 1 := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have hdeg : (geomSumPoly n).natDegree = 2 * ((n - 1) / 2) := by
    rw [natDegree_geomSumPoly hn1]
    obtain ⟨k, rfl⟩ := hn
    omega
  rw [cyclotomicTracePoly_of_odd hn, X_pow_sub_one_divByMonic_X_sub_one,
    reciprocalLift_reciprocalTrace (isSelfReciprocal_geomSumPoly hn1) hdeg,
    geomSumPoly, geom_sum_mul]

/-- Reciprocal lift identity for even `n ≥ 2`:
`reciprocalLift ((n - 2) / 2) (cyclotomicTracePoly n) * (X ^ 2 - 1) = X ^ n - 1`. -/
theorem reciprocalLift_cyclotomicTracePoly_mul_of_even {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) :
    reciprocalLift ((n - 2) / 2) (cyclotomicTracePoly n) * (X ^ 2 - 1) = X ^ n - 1 := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
  have hm1 : 1 ≤ m := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  have hdeg : (evenGeomSumPoly m).natDegree = 2 * ((2 * m - 2) / 2) := by
    rw [natDegree_evenGeomSumPoly hm1]
    omega
  rw [cyclotomicTracePoly_of_even hn2 hn, X_pow_sub_one_divByMonic_X_sq_sub_one hn, hdiv,
    reciprocalLift_reciprocalTrace (isSelfReciprocal_evenGeomSumPoly hm1) hdeg]
  have hsum : evenGeomSumPoly m = ∑ i ∈ Finset.range m, (X ^ 2 : ℤ[X]) ^ i := by
    rw [evenGeomSumPoly]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul]
  rw [hsum, geom_sum_mul, ← pow_mul]

/-- Every `n`-th root of unity `ζ : ℂ` (`1 ≤ n`) either equals `1`, equals `-1` (when `n` is even),
or makes `ζ + ζ⁻¹` a root of `cyclotomicTracePoly n`. -/
theorem eval_cyclotomicTracePoly_or_boundary_of_pow_eq_one {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : ζ ^ n = 1) :
    ζ = 1 ∨ (Even n ∧ ζ = -1) ∨ aeval (ζ + ζ⁻¹) (cyclotomicTracePoly n) = 0 := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by rw [h, zero_pow (by omega)] at hζ; exact zero_ne_one hζ
  rcases Nat.even_or_odd n with hev | hod
  · have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hev; omega
    have hprod := congrArg (aeval ζ) (reciprocalLift_cyclotomicTracePoly_mul_of_even hn2 hev)
    rw [map_mul, map_sub, map_sub, map_pow, map_pow, aeval_X, map_one, hζ, sub_self] at hprod
    rcases mul_eq_zero.mp hprod with hlift | hfac
    · exact Or.inr (Or.inr (aeval_add_inv_eq_zero_of_aeval_reciprocalLift
        (natDegree_cyclotomicTracePoly_of_even hn2 hev).le hζ0 hlift))
    · rcases sq_eq_one_iff.mp (sub_eq_zero.mp hfac) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hev, rfl⟩)
  · have hprod := congrArg (aeval ζ) (reciprocalLift_cyclotomicTracePoly_mul_of_odd hod)
    rw [map_mul, map_sub, map_sub, map_pow, aeval_X, map_one, hζ, sub_self] at hprod
    rcases mul_eq_zero.mp hprod with hlift | hfac
    · exact Or.inr (Or.inr (aeval_add_inv_eq_zero_of_aeval_reciprocalLift
        (natDegree_cyclotomicTracePoly_of_odd hod).le hζ0 hlift))
    · exact Or.inl (sub_eq_zero.mp hfac)

private lemma angle_cyclotomic_mem_Ioo {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k < n) :
    0 < 2 * (k : ℝ) * Real.pi / (n : ℝ) ∧
      2 * (k : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h2kn : 2 * (k : ℝ) < n := by exact_mod_cast hk2
  exact ⟨by positivity, (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩

private lemma injOn_two_mul_cos_cyclotomic {n : ℕ} (hn : 1 ≤ n) :
    ∀ i ∈ Finset.Ico 1 ((n + 1) / 2), ∀ j ∈ Finset.Ico 1 ((n + 1) / 2),
      2 * Real.cos (2 * (i : ℝ) * Real.pi / (n : ℝ)) =
        2 * Real.cos (2 * (j : ℝ) * Real.pi / (n : ℝ)) → i = j := by
  intro i hi j hj hij
  rw [Finset.mem_Ico] at hi hj
  have hi_m := angle_cyclotomic_mem_Ioo hn hi.1 (by omega)
  have hj_m := angle_cyclotomic_mem_Ioo hn hj.1 (by omega)
  have hθ := eq_of_cos_eq_of_mem_Icc ⟨hi_m.1.le, hi_m.2.le⟩ ⟨hj_m.1.le, hj_m.2.le⟩
    (by linarith)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hmul := congrArg (fun x ↦ x * (n : ℝ)) hθ
  rw [div_mul_cancel₀ _ hn_ne, div_mul_cancel₀ _ hn_ne] at hmul
  have hri : (i : ℝ) = (j : ℝ) := by nlinarith [Real.pi_pos]
  exact_mod_cast hri

/-- Explicit real factorization of `cyclotomicTracePoly n` for `1 ≤ n`:
`(cyclotomicTracePoly n).map (Int.castRingHom ℝ) =
  ∏ k ∈ Finset.Ico 1 ((n + 1) / 2), (X - C (2 * Real.cos (2 * k * Real.pi / n)))`. -/
theorem map_real_cyclotomicTracePoly_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    (cyclotomicTracePoly n).map (Int.castRingHom ℝ) =
      ∏ k ∈ Finset.Ico 1 ((n + 1) / 2),
        (X - C (2 * Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)))) := by
  set r : ℕ → ℝ := fun k ↦ 2 * Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ))
  have hmon : ((cyclotomicTracePoly n).map (Int.castRingHom ℝ)).Monic :=
    (monic_cyclotomicTracePoly hn).map _
  have hdeg : ((cyclotomicTracePoly n).map (Int.castRingHom ℝ)).natDegree ≤
      (Finset.Ico 1 ((n + 1) / 2)).card := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, Nat.card_Ico]
    rcases Nat.even_or_odd n with hev | hod
    · have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hev; omega
      rw [natDegree_cyclotomicTracePoly_of_even hn2 hev]; omega
    · rw [natDegree_cyclotomicTracePoly_of_odd hod]; omega
  have hroot : ∀ k ∈ Finset.Ico 1 ((n + 1) / 2),
      ((cyclotomicTracePoly n).map (Int.castRingHom ℝ)).eval (r k) = 0 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hθ := angle_cyclotomic_mem_Ioo hn hk.1 (by omega)
    set θ : ℝ := 2 * (k : ℝ) * Real.pi / (n : ℝ)
    set ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_pow : ζ ^ n = 1 := by
      rw [← Complex.exp_nat_mul]
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have harg : (n : ℂ) * ((θ : ℂ) * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [θ]; push_cast; field_simp [hn_ne]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    have hne := exp_mul_I_ne_one_and_ne_neg_one hθ.1 hθ.2
    have hsum : ζ + ζ⁻¹ = (r k : ℂ) := by dsimp only [r]; exact exp_mul_I_add_inv θ
    rcases eval_cyclotomicTracePoly_or_boundary_of_pow_eq_one hn hζ_pow with
        h1 | ⟨_, hm1⟩ | hrootC
    · exact absurd h1 hne.1
    · exact absurd hm1 hne.2
    · rw [hsum, aeval_ofReal_eq] at hrootC
      have hreal : aeval (r k) (cyclotomicTracePoly n) = (0 : ℝ) := by exact_mod_cast hrootC
      rwa [aeval_def, ← eval_map] at hreal
  exact eq_prod_X_sub_C_of_monic_of_injOn hmon hdeg (injOn_two_mul_cos_cyclotomic hn) hroot

/-- Every complex root `z : ℂ` of `cyclotomicTracePoly n` (`1 ≤ n`) has the form
`2 * Real.cos (2 * k * Real.pi / n)` for some integer `k` with `1 ≤ k` and `2 * k < n`. -/
theorem eq_two_mul_cos_of_aeval_cyclotomicTracePoly_eq_zero {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : aeval z (cyclotomicTracePoly n) = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k < n ∧
      z = (2 * Real.cos (2 * (k : ℝ) * Real.pi / (n : ℝ)) : ℂ) := by
  rw [aeval_def, eval₂_eq_eval_map] at hz
  change ((cyclotomicTracePoly n).map (Int.castRingHom ℂ)).eval z = 0 at hz
  rw [map_int_complex_eq, map_real_cyclotomicTracePoly_eq_prod hn, Polynomial.map_prod] at hz
  simp only [Polynomial.map_sub, map_X, map_C, Complex.ofRealHom_eq_coe,
    eval_prod, eval_sub, eval_X, eval_C] at hz
  obtain ⟨k, hk, hzk⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [Finset.mem_Ico] at hk
  exact ⟨k, hk.1, by omega, by rw [sub_eq_zero.mp hzk]; push_cast; rfl⟩

/-- Every complex root `z : ℂ` of `cyclotomicTracePoly n` (`1 ≤ n`) is real (`z.im = 0`) and lies
strictly inside `(-2, 2)`. -/
theorem im_eq_zero_and_re_mem_Ioo_of_aeval_cyclotomicTracePoly {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : aeval z (cyclotomicTracePoly n) = 0) :
    z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2 := by
  obtain ⟨k, hk1, hk2, hzk⟩ := eq_two_mul_cos_of_aeval_cyclotomicTracePoly_eq_zero hn hz
  have hθ := angle_cyclotomic_mem_Ioo hn hk1 hk2
  exact im_eq_zero_and_re_mem_Ioo_of_eq_two_mul_cos hθ.1 hθ.2 hzk

/-- For every `1 ≤ n`, `(cyclotomicTracePoly n).map (Int.castRingHom ℝ)` splits over `ℝ`. -/
theorem splits_map_real_cyclotomicTracePoly {n : ℕ} (hn : 1 ≤ n) :
    ((cyclotomicTracePoly n).map (Int.castRingHom ℝ)).Splits := by
  rw [map_real_cyclotomicTracePoly_eq_prod hn]
  exact Splits.prod fun k _ ↦ Splits.X_sub_C _

/-- For every `1 ≤ n`, `(cyclotomicTracePoly n).map (Int.castRingHom ℝ)` is separable over `ℝ`. -/
theorem separable_map_real_cyclotomicTracePoly {n : ℕ} (hn : 1 ≤ n) :
    ((cyclotomicTracePoly n).map (Int.castRingHom ℝ)).Separable := by
  rw [map_real_cyclotomicTracePoly_eq_prod hn, separable_prod_X_sub_C_iff']
  exact injOn_two_mul_cos_cyclotomic hn

/-- For every `1 ≤ n`, `(cyclotomicTracePoly n).map (Int.castRingHom ℚ)` is separable over `ℚ`. -/
theorem separable_map_rat_cyclotomicTracePoly {n : ℕ} (hn : 1 ≤ n) :
    ((cyclotomicTracePoly n).map (Int.castRingHom ℚ)).Separable :=
  separable_map_rat_of_real (separable_map_real_cyclotomicTracePoly hn)

end CyclotomicTrace

section ChebyshevTrace

/-- The rescaled Chebyshev trace polynomial `t_k(x) : ℤ[X]`, defined by `t_0 = 1` and
`t_{k + 1} = Polynomial.Chebyshev.C ℤ (k + 1)`. -/
noncomputable def chebyshevTracePoly : ℕ → ℤ[X]
  | 0 => 1
  | k + 1 => Chebyshev.C ℤ ((k + 1 : ℕ) : ℤ)

/-- Definitional expansion of `Polynomial.chebyshevTracePoly`. -/
theorem chebyshevTracePoly_def (k : ℕ) :
    chebyshevTracePoly k =
      match k with
      | 0 => 1
      | k + 1 => Chebyshev.C ℤ ((k + 1 : ℕ) : ℤ) :=
  rfl

/-- At `k = 0`, `chebyshevTracePoly 0 = 1`. -/
@[simp, grind =]
theorem chebyshevTracePoly_zero : chebyshevTracePoly 0 = 1 := rfl

/-- At `k = 1`, `chebyshevTracePoly 1 = X`. -/
@[simp, grind =]
theorem chebyshevTracePoly_one : chebyshevTracePoly 1 = X := by
  rw [chebyshevTracePoly, Nat.cast_one, Chebyshev.C_one]

/-- At `k = 2`, `chebyshevTracePoly 2 = X ^ 2 - 2`. -/
theorem chebyshevTracePoly_two : chebyshevTracePoly 2 = X ^ 2 - 2 := by
  rw [chebyshevTracePoly, show ((1 + 1 : ℕ) : ℤ) = 2 by rfl, Chebyshev.C_two]

/-- For `1 ≤ k`, `chebyshevTracePoly (k + 2)` equals
`X * chebyshevTracePoly (k + 1) - chebyshevTracePoly k`. -/
theorem chebyshevTracePoly_add_two {k : ℕ} (hk : 1 ≤ k) :
    chebyshevTracePoly (k + 2) = X * chebyshevTracePoly (k + 1) - chebyshevTracePoly k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [chebyshevTracePoly]
  rw [show ((m + 1 + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 2 by omega,
    show ((m + 1 + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by omega, Chebyshev.C_add_two]

/-- For `1 ≤ k`, `chebyshevTracePoly k = Polynomial.Chebyshev.C ℤ k`. -/
theorem chebyshevTracePoly_of_pos {k : ℕ} (hk : 1 ≤ k) :
    chebyshevTracePoly k = Chebyshev.C ℤ (k : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Mapping `chebyshevTracePoly k` (`1 ≤ k`) to a commutative ring `R` yields `Chebyshev.C R k`. -/
theorem map_chebyshevTracePoly_of_pos {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (chebyshevTracePoly k).map (Int.castRingHom R) = Chebyshev.C R (k : ℤ) := by
  rw [chebyshevTracePoly_of_pos hk, Chebyshev.map_C]

/-- For every `k : ℕ`, `chebyshevTracePoly k` is monic. -/
theorem monic_chebyshevTracePoly (k : ℕ) : (chebyshevTracePoly k).Monic := by
  rcases k with _ | m
  · simp
  · rw [chebyshevTracePoly_of_pos (Nat.succ_pos m)]
    exact Chebyshev.monic_C_natCast ℤ (Nat.succ_pos m)

/-- For every `k : ℕ`, `(chebyshevTracePoly k).natDegree = k`. -/
theorem natDegree_chebyshevTracePoly (k : ℕ) : (chebyshevTracePoly k).natDegree = k := by
  rcases k with _ | m
  · simp
  · rw [chebyshevTracePoly_of_pos (Nat.succ_pos m)]
    exact Chebyshev.natDegree_C_natCast ℤ (Nat.succ_pos m)

/-- For `1 ≤ k` and `θ : ℝ`,
`aeval (2 * Real.cos θ) (chebyshevTracePoly k) = 2 * Real.cos (k * θ)`. -/
theorem aeval_chebyshevTracePoly_two_mul_cos {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    aeval (2 * Real.cos θ) (chebyshevTracePoly k) = 2 * Real.cos ((k : ℝ) * θ) := by
  rw [chebyshevTracePoly_of_pos hk, Chebyshev.aeval_C, Chebyshev.C_two_mul_real_cos]
  simp

/-- For `1 ≤ k` and any `θ : ℝ`, evaluating `(chebyshevTracePoly k).map (Int.castRingHom ℝ)` at
`2 * Real.cos θ` yields `2 * Real.cos (k * θ)`. -/
theorem eval_map_real_chebyshevTracePoly_two_mul_cos {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    ((chebyshevTracePoly k).map (Int.castRingHom ℝ)).eval (2 * Real.cos θ) =
      2 * Real.cos ((k : ℝ) * θ) := by
  have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
  rw [hmap, ← eval₂_eq_eval_map, ← aeval_def, aeval_chebyshevTracePoly_two_mul_cos hk θ]

private lemma angle_chebyshev_mem_Ioo {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    0 < (2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ)) ∧
      (2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ)) < Real.pi := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have h2j1 : 2 * (j : ℝ) + 1 < 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 < 2 * k)
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩

private lemma injOn_two_mul_cos_chebyshev {k : ℕ} (hk : 1 ≤ k) :
    ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k,
      2 * Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) =
        2 * Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) → i = j := by
  intro i hi j hj hij
  rw [Finset.mem_range] at hi hj
  have hi_m := angle_chebyshev_mem_Ioo hk hi
  have hj_m := angle_chebyshev_mem_Ioo hk hj
  have hθ := eq_of_cos_eq_of_mem_Icc ⟨hi_m.1.le, hi_m.2.le⟩ ⟨hj_m.1.le, hj_m.2.le⟩
    (by linarith)
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hmul := congrArg (fun x ↦ x * (2 * (k : ℝ))) hθ
  rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hmul
  have hri : (i : ℝ) = (j : ℝ) := by nlinarith [Real.pi_pos]
  exact_mod_cast hri

/-- Explicit real factorization of `chebyshevTracePoly k` for `1 ≤ k`:
`(chebyshevTracePoly k).map (Int.castRingHom ℝ) =
  ∏ j ∈ Finset.range k, (X - C (2 * Real.cos ((2 * j + 1) * Real.pi / (2 * k))))`. -/
theorem map_real_chebyshevTracePoly_eq_prod {k : ℕ} (hk : 1 ≤ k) :
    (chebyshevTracePoly k).map (Int.castRingHom ℝ) =
      ∏ j ∈ Finset.range k,
        (X - C (2 * Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ))))) := by
  set r : ℕ → ℝ := fun j ↦ 2 * Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ)))
  have hmon : ((chebyshevTracePoly k).map (Int.castRingHom ℝ)).Monic :=
    (monic_chebyshevTracePoly k).map _
  have hdeg : ((chebyshevTracePoly k).map (Int.castRingHom ℝ)).natDegree ≤
      (Finset.range k).card := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_chebyshevTracePoly k,
      Finset.card_range]
  have hroot : ∀ j ∈ Finset.range k,
      ((chebyshevTracePoly k).map (Int.castRingHom ℝ)).eval (r j) = 0 := by
    intro j _
    dsimp only [r]
    rw [eval_map_real_chebyshevTracePoly_two_mul_cos hk]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have harg : (k : ℝ) * ((2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) =
        (j : ℝ) * Real.pi + Real.pi / 2 := by field_simp [hk_ne]
    rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]
    ring
  exact eq_prod_X_sub_C_of_monic_of_injOn hmon hdeg (injOn_two_mul_cos_chebyshev hk) hroot

/-- For every `k : ℕ`, `(chebyshevTracePoly k).map (Int.castRingHom ℝ)` splits over `ℝ`. -/
theorem splits_map_real_chebyshevTracePoly (k : ℕ) :
    ((chebyshevTracePoly k).map (Int.castRingHom ℝ)).Splits := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Splits.one]
  · rw [map_real_chebyshevTracePoly_eq_prod hk]
    exact Splits.prod fun j _ ↦ Splits.X_sub_C _

/-- For every `k : ℕ`, `(chebyshevTracePoly k).map (Int.castRingHom ℝ)` is separable over `ℝ`. -/
theorem separable_map_real_chebyshevTracePoly (k : ℕ) :
    ((chebyshevTracePoly k).map (Int.castRingHom ℝ)).Separable := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [separable_one]
  · rw [map_real_chebyshevTracePoly_eq_prod hk, separable_prod_X_sub_C_iff']
    exact injOn_two_mul_cos_chebyshev hk

/-- For every `k : ℕ`, `(chebyshevTracePoly k).map (Int.castRingHom ℚ)` is separable over `ℚ`. -/
theorem separable_map_rat_chebyshevTracePoly (k : ℕ) :
    ((chebyshevTracePoly k).map (Int.castRingHom ℚ)).Separable :=
  separable_map_rat_of_real (separable_map_real_chebyshevTracePoly k)

/-- Every complex root `z : ℂ` of `chebyshevTracePoly k` (`1 ≤ k`) has the form
`2 * Real.cos ((2 * j + 1) * Real.pi / (2 * k))` for some `j < k`. -/
theorem eq_two_mul_cos_of_aeval_chebyshevTracePoly_eq_zero {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : aeval z (chebyshevTracePoly k) = 0) :
    ∃ j : ℕ, j < k ∧
      z = (2 * Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) : ℂ) := by
  rw [aeval_def, eval₂_eq_eval_map] at hz
  change ((chebyshevTracePoly k).map (Int.castRingHom ℂ)).eval z = 0 at hz
  rw [map_int_complex_eq, map_real_chebyshevTracePoly_eq_prod hk, Polynomial.map_prod] at hz
  simp only [Polynomial.map_sub, map_X, map_C, Complex.ofRealHom_eq_coe,
    eval_prod, eval_sub, eval_X, eval_C] at hz
  obtain ⟨j, hj, hzj⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [Finset.mem_range] at hj
  exact ⟨j, hj, by rw [sub_eq_zero.mp hzj]; push_cast; rfl⟩

/-- Every complex root `z : ℂ` of `chebyshevTracePoly k` (`k : ℕ`) is real (`z.im = 0`) and lies
strictly inside `(-2, 2)`. -/
theorem im_eq_zero_and_re_mem_Ioo_of_aeval_chebyshevTracePoly (k : ℕ) {z : ℂ}
    (hz : aeval z (chebyshevTracePoly k) = 0) :
    z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hz
  obtain ⟨j, hj, hzk⟩ := eq_two_mul_cos_of_aeval_chebyshevTracePoly_eq_zero hk hz
  have hθ := angle_chebyshev_mem_Ioo hk hj
  exact im_eq_zero_and_re_mem_Ioo_of_eq_two_mul_cos hθ.1 hθ.2 hzk

end ChebyshevTrace

section CoprimalityAndLemmas

/-- Two integer polynomials `f, g : ℤ[X]` are coprime over `ℚ[X]` if and only if they have no
common root in `ℂ`. -/
theorem isCoprime_map_rat_iff_aeval_complex_ne_zero (f g : ℤ[X]) :
    IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) ↔
      ∀ z : ℂ, ¬ (aeval z f = 0 ∧ aeval z g = 0) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ
    (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))]
  have hmap : ∀ (p : ℤ[X]) (z : ℂ), aeval z (p.map (Int.castRingHom ℚ)) = aeval z p := by
    intro p z
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
  simp_rw [hmap]
  exact ⟨fun h z hz ↦ (h z).elim (fun h1 ↦ h1 hz.1) (fun h2 ↦ h2 hz.2),
    fun h z ↦ not_and_or.mp (h z)⟩

/-- For monic polynomials `f, g : ℤ[X]`, having only unit common divisors in `ℤ[X]` is
equivalent to coprimality in `ℚ[X]`. -/
theorem Monic.forall_dvd_isUnit_iff_isCoprime_map_rat {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic) :
    (∀ d : ℤ[X], d ∣ f → d ∣ g → IsUnit d) ↔
      IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
  constructor
  · intro hdiv
    refine EuclideanDomain.isCoprime_of_dvd ?_ fun u hu hu0 huf hug ↦ ?_
    · intro h0
      exact (hf.map (Int.castRingHom ℚ)).ne_zero h0.1
    set u' : ℚ[X] := u * C u.leadingCoeff⁻¹
    have hlc0 : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hu0
    have hu'_mon : u'.Monic := monic_mul_leadingCoeff_inv hu0
    have hu'_dvd_u : u' ∣ u := ⟨C u.leadingCoeff, by
      simp only [u', mul_assoc, ← C_mul, inv_mul_cancel₀ hlc0, C_1, mul_one]⟩
    have hu_dvd_u' : u ∣ u' := ⟨C u.leadingCoeff⁻¹, rfl⟩
    have hu'_f : u' ∣ f.map (Int.castRingHom ℚ) := hu'_dvd_u.trans huf
    have hu'_g : u' ∣ g.map (Int.castRingHom ℚ) := hu'_dvd_u.trans hug
    obtain ⟨d, hd⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf hu'_f
    rw [hu'_mon.leadingCoeff, C_1, mul_one] at hd
    have hd_map : d.map (Int.castRingHom ℚ) = u' := hd
    have hd_mon : d.Monic := by
      have hlc_map : (d.map (Int.castRingHom ℚ)).leadingCoeff = 1 := by
        rw [hd_map]
        exact hu'_mon.leadingCoeff
      rw [leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℚ))] at hlc_map
      change (d.leadingCoeff : ℚ) = 1 at hlc_map
      exact_mod_cast hlc_map
    have hdf : d ∣ f := (hf.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ) hd_mon).mp
      (by rw [hd]; exact hu'_f)
    have hdg : d ∣ g := (hg.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ) hd_mon).mp
      (by rw [hd]; exact hu'_g)
    have hd_unit : IsUnit d := hdiv d hdf hdg
    have hu'_unit : IsUnit u' := by
      simpa [hd_map] using IsUnit.map (mapRingHom (Int.castRingHom ℚ)) hd_unit
    exact hu (isUnit_of_dvd_unit hu_dvd_u' hu'_unit)
  · intro hcop d hdf hdg
    have hd_prim : d.IsPrimitive := isPrimitive_of_dvd hf.isPrimitive hdf
    have hd_map : IsUnit (d.map (Int.castRingHom ℚ)) :=
      hcop.isUnit_of_dvd' (Polynomial.map_dvd _ hdf) (Polynomial.map_dvd _ hdg)
    exact (hd_prim.isUnit_iff_isUnit_map (K := ℚ)).mpr hd_map

/-- For monic polynomials `f, g : ℤ[X]`, having only unit common divisors in `ℤ[X]` is
equivalent to having no common root in `ℂ`. -/
theorem Monic.forall_dvd_isUnit_iff_aeval_complex_ne_zero {f g : ℤ[X]} (hf : f.Monic)
    (hg : g.Monic) :
    (∀ d : ℤ[X], d ∣ f → d ∣ g → IsUnit d) ↔
      ∀ z : ℂ, ¬ (aeval z f = 0 ∧ aeval z g = 0) :=
  (Monic.forall_dvd_isUnit_iff_isCoprime_map_rat hf hg).trans
    (isCoprime_map_rat_iff_aeval_complex_ne_zero f g)

/-- Three-way equivalence of coprimality for monic polynomials `f, g : ℤ[X]`: unit-only common
divisors in `ℤ[X]`, coprimality in `ℚ[X]`, and absence of common complex roots. -/
theorem Monic.coprime_tfae {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic) :
    List.TFAE
      [ ∀ d : ℤ[X], d ∣ f → d ∣ g → IsUnit d,
        IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)),
        ∀ z : ℂ, ¬ (aeval z f = 0 ∧ aeval z g = 0) ] := by
  tfae_have 1 ↔ 2 := Monic.forall_dvd_isUnit_iff_isCoprime_map_rat hf hg
  tfae_have 2 ↔ 3 := isCoprime_map_rat_iff_aeval_complex_ne_zero f g
  tfae_finish

private lemma exists_int_eq_of_aeval_chebyshev_two_mul_cos_eq_zero {n c l : ℕ} (hn : 1 ≤ n)
    (hc : 1 ≤ c) (hz : aeval (2 * Real.cos (2 * (l : ℝ) * Real.pi / (n : ℝ)) : ℂ)
      (chebyshevTracePoly c) = 0) :
    ∃ m : ℤ, (4 : ℤ) * c * l = (n : ℤ) * (2 * m + 1) := by
  rw [show (2 * (Real.cos (2 * (l : ℝ) * Real.pi / (n : ℝ)) : ℂ)) =
      ((2 * Real.cos (2 * (l : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    aeval_ofReal_eq, aeval_chebyshevTracePoly_two_mul_cos hc] at hz
  have hcos : Real.cos (2 * (c : ℝ) * (l : ℝ) * Real.pi / (n : ℝ)) = 0 := by
    have hre : 2 * Real.cos ((c : ℝ) * (2 * (l : ℝ) * Real.pi / (n : ℝ))) = 0 := by
      exact_mod_cast hz
    have heq : (c : ℝ) * (2 * (l : ℝ) * Real.pi / (n : ℝ)) =
        2 * (c : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) := by ring
    linarith [heq ▸ hre]
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcos
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hmul := congrArg (fun x ↦ x * (2 * (n : ℝ))) hm
  have hreal : (4 * (c : ℤ) * (l : ℤ) : ℝ) = ((n : ℤ) * (2 * m + 1) : ℝ) := by
    have hmul' : 4 * (c : ℝ) * (l : ℝ) * Real.pi = (n : ℝ) * (2 * (m : ℝ) + 1) * Real.pi := by
      calc
        4 * (c : ℝ) * (l : ℝ) * Real.pi
          = (2 * (c : ℝ) * (l : ℝ) * Real.pi / (n : ℝ)) * (2 * (n : ℝ)) := by
              field_simp [hn_ne]; ring
        _ = ((2 * (m : ℝ) + 1) * Real.pi / 2) * (2 * (n : ℝ)) := hmul
        _ = (n : ℝ) * (2 * (m : ℝ) + 1) * Real.pi := by ring
    have hcancel := mul_right_cancel₀ Real.pi_ne_zero hmul'
    push_cast; exact hcancel
  exact ⟨m, by exact_mod_cast hreal⟩

/-- If `1 ≤ n` and `¬ (4 ∣ n)`, then `chebyshevTracePoly k` and `cyclotomicTracePoly n` are
coprime over `ℚ[X]` for all `k : ℕ`. -/
theorem isCoprime_map_rat_chebyshevTracePoly_cyclotomicTracePoly {n : ℕ} (hn : 1 ≤ n)
    (hn4 : ¬ (4 ∣ n)) (k : ℕ) :
    IsCoprime ((chebyshevTracePoly k).map (Int.castRingHom ℚ))
      ((cyclotomicTracePoly n).map (Int.castRingHom ℚ)) := by
  rw [isCoprime_map_rat_iff_aeval_complex_ne_zero]
  intro z ⟨hzk, hzn⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hzk
  obtain ⟨l, _, _, rfl⟩ := eq_two_mul_cos_of_aeval_cyclotomicTracePoly_eq_zero hn hzn
  obtain ⟨m, hm⟩ := exists_int_eq_of_aeval_chebyshev_two_mul_cos_eq_zero hn hk hzk
  have hdvd4 : (4 : ℤ) ∣ (n : ℤ) * (2 * m + 1) := ⟨(k : ℤ) * (l : ℤ), by linarith⟩
  have hcop : IsCoprime (4 : ℤ) (2 * m + 1) := ⟨-m ^ 2 - m, 2 * m + 1, by ring⟩
  exact hn4 (Int.ofNat_dvd.mp (hcop.dvd_of_dvd_mul_right hdvd4))

/-- If `1 ≤ n` and `¬ (4 ∣ n)`, then any common divisor in `ℤ[X]` of `chebyshevTracePoly k` and
`cyclotomicTracePoly n` is a unit. -/
theorem isUnit_of_dvd_chebyshevTracePoly_of_dvd_cyclotomicTracePoly {n : ℕ} (hn : 1 ≤ n)
    (hn4 : ¬ (4 ∣ n)) (k : ℕ) {d : ℤ[X]} (hd1 : d ∣ chebyshevTracePoly k)
    (hd2 : d ∣ cyclotomicTracePoly n) : IsUnit d :=
  (Monic.forall_dvd_isUnit_iff_isCoprime_map_rat (monic_chebyshevTracePoly k)
    (monic_cyclotomicTracePoly hn)).mpr
      (isCoprime_map_rat_chebyshevTracePoly_cyclotomicTracePoly hn hn4 k) d hd1 hd2

private lemma aeval_two_mul_cos_two_pi_div_gcd_eq_zero {n g a : ℕ} (hn : 1 ≤ n) (hg3 : 3 ≤ g)
    (ha : n = g * a) :
    aeval (2 * Real.cos (2 * Real.pi / (g : ℝ)) : ℂ) (cyclotomicTracePoly n) = 0 := by
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    rw [this, mul_zero] at ha; omega
  have ha_mem : a ∈ Finset.Ico 1 ((n + 1) / 2) := by
    rw [Finset.mem_Ico]
    refine ⟨ha1, ?_⟩
    have : 2 * a < n := by nlinarith
    omega
  have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hn_eq : (n : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha
  have harg : 2 * Real.pi / (g : ℝ) = 2 * (a : ℝ) * Real.pi / (n : ℝ) := by
    rw [hn_eq]; field_simp [hg_ne, ha_ne]
  have hz_real : aeval (2 * Real.cos (2 * (a : ℝ) * Real.pi / (n : ℝ)))
      (cyclotomicTracePoly n) = 0 := by
    rw [aeval_def, ← eval_map]
    change ((cyclotomicTracePoly n).map (Int.castRingHom ℝ)).eval _ = 0
    rw [map_real_cyclotomicTracePoly_eq_prod hn, eval_prod]
    exact Finset.prod_eq_zero ha_mem (by simp)
  rw [show (2 * (Real.cos (2 * Real.pi / (g : ℝ)) : ℂ)) =
      ((2 * Real.cos (2 * Real.pi / (g : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    harg, aeval_ofReal_eq, hz_real, Complex.ofReal_zero]

/-- For `1 ≤ n` and `1 ≤ m`, `cyclotomicTracePoly n` and `cyclotomicTracePoly m` are coprime
over `ℚ[X]` if and only if `Nat.gcd n m = 1 ∨ Nat.gcd n m = 2`. -/
theorem isCoprime_map_rat_cyclotomicTracePoly_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsCoprime ((cyclotomicTracePoly n).map (Int.castRingHom ℚ))
      ((cyclotomicTracePoly m).map (Int.castRingHom ℚ)) ↔
      Nat.gcd n m = 1 ∨ Nat.gcd n m = 2 := by
  rw [isCoprime_map_rat_iff_aeval_complex_ne_zero]
  set g := Nat.gcd n m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hn
  constructor
  · intro hno
    by_contra hnot
    have hg3 : 3 ≤ g := by omega
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left n m
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right n m
    exact hno (2 * Real.cos (2 * Real.pi / (g : ℝ)) : ℂ)
      ⟨aeval_two_mul_cos_two_pi_div_gcd_eq_zero hn hg3 ha,
       aeval_two_mul_cos_two_pi_div_gcd_eq_zero hm hg3 hb⟩
  · intro hg z ⟨hzn, hzm⟩
    obtain ⟨k, hk1, hk2, hzk⟩ := eq_two_mul_cos_of_aeval_cyclotomicTracePoly_eq_zero hn hzn
    obtain ⟨l, hl1, hl2, hzl⟩ := eq_two_mul_cos_of_aeval_cyclotomicTracePoly_eq_zero hm hzm
    have hre_c := congrArg Complex.re (hzk.symm.trans hzl)
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre_c
    have hk_m := angle_cyclotomic_mem_Ioo hn hk1 hk2
    have hl_m := angle_cyclotomic_mem_Ioo hm hl1 hl2
    have hθ := eq_of_cos_eq_of_mem_Icc ⟨hk_m.1.le, hk_m.2.le⟩ ⟨hl_m.1.le, hl_m.2.le⟩
      (by linarith)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hmul := congrArg (fun x ↦ x * ((n : ℝ) * (m : ℝ))) hθ
    have hmn_pi : 2 * (k : ℝ) * (m : ℝ) * Real.pi = 2 * (l : ℝ) * (n : ℝ) * Real.pi := by
      calc
        2 * (k : ℝ) * (m : ℝ) * Real.pi
          = (2 * (k : ℝ) * Real.pi / (n : ℝ)) * ((n : ℝ) * (m : ℝ)) := by
              field_simp [hn_pos.ne']
        _ = (2 * (l : ℝ) * Real.pi / (m : ℝ)) * ((n : ℝ) * (m : ℝ)) := hmul
        _ = 2 * (l : ℝ) * (n : ℝ) * Real.pi := by field_simp [hm_pos.ne']
    have hcancel := mul_right_cancel₀ Real.pi_ne_zero hmn_pi
    have hnat_eq : k * m = l * n := by exact_mod_cast (show (k : ℝ) * m = (l : ℝ) * n by linarith)
    set n' := n / g
    set m' := m / g
    have hcop : Nat.Coprime n' m' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hn_eq : n = g * n' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
    have hm_eq : m = g * m' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm
    have hkm' : k * m' = l * n' := Nat.mul_left_cancel hg_pos (by
      calc g * (k * m') = k * (g * m') := by ring
        _ = k * m := by rw [← hm_eq]
        _ = l * n := hnat_eq
        _ = l * (g * n') := by rw [hn_eq]
        _ = g * (l * n') := by ring)
    have hle_k : n' ≤ k := Nat.le_of_dvd hk1 (hcop.dvd_of_dvd_mul_right ⟨l, by linarith⟩)
    have hlt_n : 2 * n' < g * n' := hn_eq ▸ lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle_k) hk2
    have h2ltg : 2 < g := by nlinarith
    omega

/-- For `1 ≤ n` and `1 ≤ m`, `cyclotomicTracePoly n` and `cyclotomicTracePoly m` have only unit
common divisors in `ℤ[X]` if and only if `Nat.gcd n m = 1 ∨ Nat.gcd n m = 2`. -/
theorem forall_dvd_isUnit_cyclotomicTracePoly_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (∀ d : ℤ[X], d ∣ cyclotomicTracePoly n → d ∣ cyclotomicTracePoly m → IsUnit d) ↔
      Nat.gcd n m = 1 ∨ Nat.gcd n m = 2 :=
  (Monic.forall_dvd_isUnit_iff_isCoprime_map_rat (monic_cyclotomicTracePoly hn)
    (monic_cyclotomicTracePoly hm)).trans (isCoprime_map_rat_cyclotomicTracePoly_iff hn hm)

/-- For every `k : ℕ`, `(X - 1 : ℤ[X]) * chebyshevTracePoly k` is monic. -/
theorem monic_X_sub_one_mul_chebyshevTracePoly (k : ℕ) :
    ((X - 1 : ℤ[X]) * chebyshevTracePoly k).Monic :=
  (monic_X_sub_C 1).mul (monic_chebyshevTracePoly k)

/-- For every `k : ℕ`, `((X - 1 : ℤ[X]) * chebyshevTracePoly k).natDegree = k + 1`. -/
theorem natDegree_X_sub_one_mul_chebyshevTracePoly (k : ℕ) :
    ((X - 1 : ℤ[X]) * chebyshevTracePoly k).natDegree = k + 1 := by
  rw [← C_1, (monic_X_sub_C (1 : ℤ)).natDegree_mul (monic_chebyshevTracePoly k),
    natDegree_X_sub_C, natDegree_chebyshevTracePoly k, add_comm]

/-- For every `k : ℕ`, `(X - 1 : ℤ[X])` and `chebyshevTracePoly k` are coprime over `ℚ[X]`. -/
theorem isCoprime_map_rat_X_sub_one_chebyshevTracePoly (k : ℕ) :
    IsCoprime ((X - 1 : ℤ[X]).map (Int.castRingHom ℚ))
      ((chebyshevTracePoly k).map (Int.castRingHom ℚ)) := by
  rw [isCoprime_map_rat_iff_aeval_complex_ne_zero]
  intro z ⟨hz1, hzk⟩
  obtain rfl : z = 1 := sub_eq_zero.mp (by simpa using hz1)
  have h6 : aeval (1 : ℂ) (cyclotomicTracePoly 6) = 0 := by rw [cyclotomicTracePoly_six]; simp
  have hcop6 := isCoprime_map_rat_chebyshevTracePoly_cyclotomicTracePoly (by decide : 1 ≤ 6)
    (by decide : ¬ (4 ∣ 6)) k
  rw [isCoprime_map_rat_iff_aeval_complex_ne_zero] at hcop6
  exact hcop6 1 ⟨hzk, h6⟩

/-- For every `k : ℕ`, `((X - 1 : ℤ[X]) * chebyshevTracePoly k).map (Int.castRingHom ℝ)` is
separable over `ℝ`. -/
theorem separable_map_real_X_sub_one_mul_chebyshevTracePoly (k : ℕ) :
    (((X - 1 : ℤ[X]) * chebyshevTracePoly k).map (Int.castRingHom ℝ)).Separable := by
  rw [Polynomial.map_mul]
  have h1 : ((X - 1 : ℤ[X]).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) =
      (X - 1 : ℤ[X]).map (Int.castRingHom ℝ) := by rw [Polynomial.map_map]; congr 1
  have h2 : ((chebyshevTracePoly k).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) =
      (chebyshevTracePoly k).map (Int.castRingHom ℝ) := by rw [Polynomial.map_map]; congr 1
  have hcop_real : IsCoprime ((X - 1 : ℤ[X]).map (Int.castRingHom ℝ))
      ((chebyshevTracePoly k).map (Int.castRingHom ℝ)) := by
    rw [← h1, ← h2]
    exact (isCoprime_map_rat_X_sub_one_chebyshevTracePoly k).map
      (Polynomial.mapRingHom (algebraMap ℚ ℝ))
  have hsep1 : ((X - 1 : ℤ[X]).map (Int.castRingHom ℝ)).Separable := by
    simpa using separable_X_sub_C (x := (1 : ℝ))
  exact hsep1.mul (separable_map_real_chebyshevTracePoly k) hcop_real

/-- For every `k : ℕ`, `((X - 1 : ℤ[X]) * chebyshevTracePoly k).map (Int.castRingHom ℚ)` is
separable over `ℚ`. -/
theorem separable_map_rat_X_sub_one_mul_chebyshevTracePoly (k : ℕ) :
    (((X - 1 : ℤ[X]) * chebyshevTracePoly k).map (Int.castRingHom ℚ)).Separable :=
  separable_map_rat_of_real (separable_map_real_X_sub_one_mul_chebyshevTracePoly k)

/-- Every complex root `z : ℂ` of `(X - 1 : ℤ[X]) * chebyshevTracePoly k` (`k : ℕ`) is real
(`z.im = 0`) and lies strictly inside `(-2, 2)`. -/
theorem im_eq_zero_and_re_mem_Ioo_of_aeval_X_sub_one_mul_chebyshev (k : ℕ) {z : ℂ}
    (hz : aeval z ((X - 1 : ℤ[X]) * chebyshevTracePoly k) = 0) :
    z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2 := by
  rw [map_mul] at hz
  rcases mul_eq_zero.mp hz with hz1 | hzk
  · obtain rfl : z = 1 := sub_eq_zero.mp (by simpa using hz1)
    exact ⟨Complex.one_im, by norm_num⟩
  · exact im_eq_zero_and_re_mem_Ioo_of_aeval_chebyshevTracePoly k hzk

/-- If `1 ≤ n`, `n % 8 = 4`, and `¬ (3 ∣ n)`, then `(X - 1) * chebyshevTracePoly (2 * d)` is
coprime to `cyclotomicTracePoly n` over `ℚ[X]` for all `d : ℕ`. -/
theorem isCoprime_map_rat_X_sub_one_mul_chebyshev_cyclotomic {n : ℕ} (hn : 1 ≤ n)
    (hn8 : n % 8 = 4) (hn3 : ¬ (3 ∣ n)) (d : ℕ) :
    IsCoprime (((X - 1 : ℤ[X]) * chebyshevTracePoly (2 * d)).map (Int.castRingHom ℚ))
      ((cyclotomicTracePoly n).map (Int.castRingHom ℚ)) := by
  rw [isCoprime_map_rat_iff_aeval_complex_ne_zero]
  intro z ⟨hzD, hzn⟩
  obtain ⟨l, hl1, hl2, rfl⟩ := eq_two_mul_cos_of_aeval_cyclotomicTracePoly_eq_zero hn hzn
  rw [map_mul] at hzD
  rcases mul_eq_zero.mp hzD with hz1 | hzd
  · have h1 : ((2 * Real.cos (2 * (l : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) = (1 : ℝ) := by
      push_cast; exact sub_eq_zero.mp (by simpa using hz1)
    have hre : 2 * Real.cos (2 * (l : ℝ) * Real.pi / (n : ℝ)) = 1 := by exact_mod_cast h1
    have hcos : Real.cos (2 * (l : ℝ) * Real.pi / (n : ℝ)) = Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]; linarith
    have hl_m := angle_cyclotomic_mem_Ioo hn hl1 hl2
    have hθ := eq_of_cos_eq_of_mem_Icc ⟨hl_m.1.le, hl_m.2.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hmul := congrArg (fun x ↦ x * (3 * (n : ℝ))) hθ
    have hmul' : 6 * (l : ℝ) * Real.pi = (n : ℝ) * Real.pi := by
      calc
        6 * (l : ℝ) * Real.pi
          = (2 * (l : ℝ) * Real.pi / (n : ℝ)) * (3 * (n : ℝ)) := by
              field_simp [hn_pos.ne']; ring
        _ = (Real.pi / 3) * (3 * (n : ℝ)) := hmul
        _ = (n : ℝ) * Real.pi := by ring
    have hnat : 6 * l = n := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul'
    exact hn3 ⟨2 * l, by omega⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hzd
    obtain ⟨m, hm⟩ := exists_int_eq_of_aeval_chebyshev_two_mul_cos_eq_zero hn (by omega) hzd
    obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 8 * q + 4 := ⟨n / 8, by omega⟩
    have hn_int : (n : ℤ) = 4 * (2 * (q : ℤ) + 1) := by
      exact_mod_cast (by omega : n = 4 * (2 * q + 1))
    rw [hn_int] at hm
    push_cast at hm
    have h2 : (2 : ℤ) ∣ (2 * (q : ℤ) + 1) * (2 * m + 1) := ⟨(d : ℤ) * (l : ℤ), by linarith⟩
    have hcop_q : IsCoprime (2 : ℤ) (2 * (q : ℤ) + 1) := ⟨-(q : ℤ), 1, by ring⟩
    have h2m : (2 : ℤ) ∣ 2 * m + 1 := hcop_q.dvd_of_dvd_mul_left h2
    omega

/-- If `1 ≤ n`, `n % 8 = 4`, and `¬ (3 ∣ n)`, then any common divisor in `ℤ[X]` of
`(X - 1) * chebyshevTracePoly (2 * d)` and `cyclotomicTracePoly n` is a unit. -/
theorem isUnit_of_dvd_X_sub_one_mul_chebyshev_of_dvd_cyclotomic {n : ℕ} (hn : 1 ≤ n)
    (hn8 : n % 8 = 4) (hn3 : ¬ (3 ∣ n)) (d : ℕ) {g : ℤ[X]}
    (hg1 : g ∣ (X - 1 : ℤ[X]) * chebyshevTracePoly (2 * d))
    (hg2 : g ∣ cyclotomicTracePoly n) : IsUnit g :=
  (Monic.forall_dvd_isUnit_iff_isCoprime_map_rat (monic_X_sub_one_mul_chebyshevTracePoly (2 * d))
    (monic_cyclotomicTracePoly hn)).mpr
      (isCoprime_map_rat_X_sub_one_mul_chebyshev_cyclotomic hn hn8 hn3 d) g hg1 hg2

/-- Auxiliary polynomial properties when `1 ≤ n`, `n % 8 = 4`, and `¬ (3 ∣ n)`: for every `d : ℕ`,
`D := (X - 1) * chebyshevTracePoly (2 * d)` is monic, separable over `ℝ` and `ℚ`, of degree
`2 * d + 1`, has all complex roots in `(-2, 2) ⊂ ℝ`, and is coprime to `cyclotomicTracePoly n`
both over `ℚ[X]` and in `ℤ[X]`. -/
theorem X_sub_one_mul_chebyshevTracePoly_aux {n : ℕ} (hn : 1 ≤ n) (hn8 : n % 8 = 4)
    (hn3 : ¬ (3 ∣ n)) (d : ℕ) :
    let D : ℤ[X] := (X - 1) * chebyshevTracePoly (2 * d)
    D.Monic ∧
      (D.map (Int.castRingHom ℝ)).Separable ∧
      (D.map (Int.castRingHom ℚ)).Separable ∧
      D.natDegree = 2 * d + 1 ∧
      (∀ z : ℂ, aeval z D = 0 → z.im = 0 ∧ z.re ∈ Set.Ioo (-2 : ℝ) 2) ∧
      IsCoprime (D.map (Int.castRingHom ℚ)) ((cyclotomicTracePoly n).map (Int.castRingHom ℚ)) ∧
      (∀ g : ℤ[X], g ∣ D → g ∣ cyclotomicTracePoly n → IsUnit g) :=
  ⟨ monic_X_sub_one_mul_chebyshevTracePoly (2 * d),
    separable_map_real_X_sub_one_mul_chebyshevTracePoly (2 * d),
    separable_map_rat_X_sub_one_mul_chebyshevTracePoly (2 * d),
    natDegree_X_sub_one_mul_chebyshevTracePoly (2 * d),
    fun _ hz ↦ im_eq_zero_and_re_mem_Ioo_of_aeval_X_sub_one_mul_chebyshev (2 * d) hz,
    isCoprime_map_rat_X_sub_one_mul_chebyshev_cyclotomic hn hn8 hn3 d,
    fun _ hg1 hg2 ↦ isUnit_of_dvd_X_sub_one_mul_chebyshev_of_dvd_cyclotomic hn hn8 hn3 d hg1 hg2 ⟩

end CoprimalityAndLemmas

end Polynomial

end Papers.arxiv_2309_07723
