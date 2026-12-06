module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# Complex Roots, Pisot Property, and Irreducibility of $\Psi_k$

This module establishes the complex root distribution, Pisot property, separability, and
$\mathbb{Z}$- and $\mathbb{Q}$-irreducibility of the characteristic polynomial
$\Psi_k(X) = X^k - \sum_{j=0}^{k-1} X^j$ from Section 2.1 of Batte and Luca (`arXiv:2311.13047`):
- `norm_lt_one_of_root_charPoly` and `isPisot_dominantRoot`: every complex root
  $\alpha_i \ne \alpha(k)$ of $\Psi_k(X)$ satisfies $|\alpha_i| < 1$, so $\alpha(k)$ is a Pisot
  number.
- `irreducible_charPoly`, `irreducible_charPoly_rat`, `minpoly_rat_dominantRoot`,
  `minpoly_int_dominantRoot`, and `finrank_adjoin_dominantRoot`: $\Psi_k(X)$ is irreducible over
  $\mathbb{Z}$ and $\mathbb{Q}$, is the minimal polynomial of $\alpha(k)$ over both $\mathbb{Z}$
  and $\mathbb{Q}$, and $[\mathbb{Q}(\alpha(k)) : \mathbb{Q}] = k$.
-/

@[expose] public section

open Polynomial Finset Complex IntermediateField

namespace Papers.arxiv_2311_13047

/-! ### Complex Roots and Pisot Property of $\Psi_k$ -/

theorem charPoly_eval_one {F : Type*} [CommRing F] (k : ℕ) :
    ((charPoly k).map (Int.castRingHom F)).eval 1 = 1 - (k : F) := by
  rw [charPoly_def, eval_map, eval₂_sub, eval₂_X_pow, one_pow]
  have hsum : (∑ j ∈ range k, X ^ j).eval₂ (Int.castRingHom F) 1 = (k : F) := by
    induction k with
    | zero => simp
    | succ m ih => rw [sum_range_succ, eval₂_add, ih, eval₂_X_pow, one_pow, Nat.cast_succ]
  rw [hsum]

theorem mul_charPoly_eval {F : Type*} [CommRing F] (k : ℕ) (x : F) :
    (x - 1) * ((charPoly k).map (Int.castRingHom F)).eval x = x ^ (k + 1) - 2 * x ^ k + 1 := by
  have h := congrArg (eval x)
    (congrArg (Polynomial.map (Int.castRingHom F)) (X_sub_one_mul_charPoly k))
  simpa using h

theorem charPoly_eval_eq_zero_iff_complex {k : ℕ} (hk : 2 ≤ k) {z : ℂ} :
    ((charPoly k).map (Int.castRingHom ℂ)).eval z = 0 ↔ z ≠ 1 ∧ z ^ k * (2 - z) = 1 := by
  constructor
  · intro hz
    have hne1 : z ≠ 1 := by
      rintro rfl
      rw [charPoly_eval_one] at hz
      have hk1 : (k : ℂ) = 1 := (sub_eq_zero.mp hz).symm
      have hk_nat : k = 1 := by exact_mod_cast hk1
      omega
    have hmul := mul_charPoly_eval k z
    rw [hz, mul_zero, pow_succ'] at hmul
    refine ⟨hne1, ?_⟩
    linear_combination hmul
  · rintro ⟨hne1, heq⟩
    have hmul := mul_charPoly_eval k z
    have hrhs : z ^ (k + 1) - 2 * z ^ k + 1 = 0 := by
      rw [pow_succ']
      linear_combination -heq
    rw [hrhs, mul_eq_zero, sub_eq_zero] at hmul
    exact hmul.resolve_left hne1

private lemma complex_root_norm_cases {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hne1 : z ≠ 1)
    (heq : z ^ k * (2 - z) = 1) :
    ‖z‖ < 1 ∨ z = (dominantRoot k : ℂ) := by
  by_cases hlt1 : ‖z‖ < 1
  · exact Or.inl hlt1
  · right
    have hr1 : 1 ≤ ‖z‖ := not_lt.mp hlt1
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega), zero_mul] at heq
      exact zero_ne_one heq
    have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hinv_sum : ∑ j ∈ range k, z⁻¹ ^ (j + 1) = 1 := by
      have hgeom : (∑ j ∈ range k, z ^ j) * (z - 1) = z ^ k - 1 := geom_sum_mul z k
      have hzk : z ^ k = ∑ j ∈ range k, z ^ j := by
        have hmul : (z ^ k - ∑ j ∈ range k, z ^ j) * (z - 1) = 0 := by
          calc (z ^ k - ∑ j ∈ range k, z ^ j) * (z - 1)
              = z ^ k * (z - 1) - (z ^ k - 1) := by rw [sub_mul, hgeom]
            _ = 1 - z ^ k * (2 - z) := by ring
            _ = 0 := by rw [heq, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1))
      have hmul : z ^ k * ∑ j ∈ range k, z⁻¹ ^ (j + 1) = z ^ k := by
        calc z ^ k * ∑ j ∈ range k, z⁻¹ ^ (j + 1)
            = ∑ j ∈ range k, z ^ k * z⁻¹ ^ (j + 1) := mul_sum _ _ _
          _ = ∑ j ∈ range k, z ^ (k - 1 - j) := by
              refine sum_congr rfl fun j hj ↦ ?_
              have hj' := mem_range.mp hj
              have hadd : k - 1 - j + (j + 1) = k := by omega
              rw [inv_pow, inv_eq_one_div, mul_one_div, div_eq_iff (pow_ne_zero _ hz0),
                ← pow_add, hadd]
          _ = ∑ j ∈ range k, z ^ j := sum_range_reflect (fun j ↦ z ^ j) k
          _ = z ^ k := hzk.symm
      exact mul_left_cancel₀ (pow_ne_zero k hz0) (hmul.trans (mul_one _).symm)
    have hnorm_sum_ge : 1 ≤ ∑ j ∈ range k, ‖z‖⁻¹ ^ (j + 1) := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖∑ j ∈ range k, z⁻¹ ^ (j + 1)‖ := by rw [hinv_sum]
        _ ≤ ∑ j ∈ range k, ‖z⁻¹ ^ (j + 1)‖ := norm_sum_le _ _
        _ = ∑ j ∈ range k, ‖z‖⁻¹ ^ (j + 1) := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [norm_pow, norm_inv]
    set α := dominantRoot k
    have ha_pos : 0 < α := dominantRoot_pos hk
    have ha_sum : ∑ j ∈ range k, α⁻¹ ^ (j + 1) = 1 := by
      have ha_eq : α ^ k * (2 - α) = 1 := by
        have h := (aeval_charPoly_eq_zero_iff (one_lt_dominantRoot hk).ne').mp
          (aeval_dominantRoot hk)
        change α ^ (k + 1) - 2 * α ^ k + 1 = 0 at h
        rw [pow_succ'] at h
        linear_combination -h
      have hmul : α ^ k * ∑ j ∈ range k, α⁻¹ ^ (j + 1) = α ^ k := by
        calc α ^ k * ∑ j ∈ range k, α⁻¹ ^ (j + 1)
            = ∑ j ∈ range k, α ^ k * α⁻¹ ^ (j + 1) := mul_sum _ _ _
          _ = ∑ j ∈ range k, α ^ (k - 1 - j) := by
              refine sum_congr rfl fun j hj ↦ ?_
              have hj' := mem_range.mp hj
              have hadd : k - 1 - j + (j + 1) = k := by omega
              rw [inv_pow, inv_eq_one_div, mul_one_div, div_eq_iff (pow_ne_zero _ ha_pos.ne'),
                ← pow_add, hadd]
          _ = ∑ j ∈ range k, α ^ j := sum_range_reflect (fun j ↦ α ^ j) k
          _ = α ^ k := (dominantRoot_pow_eq_sum hk).symm
      exact mul_left_cancel₀ (pow_ne_zero k ha_pos.ne') (hmul.trans (mul_one _).symm)
    have hr_le_a : ‖z‖ ≤ α := by
      by_contra hgt
      have hgt' : α < ‖z‖ := not_le.mp hgt
      have hlt_sum : ∑ j ∈ range k, ‖z‖⁻¹ ^ (j + 1) < ∑ j ∈ range k, α⁻¹ ^ (j + 1) := by
        refine sum_lt_sum (fun j _ ↦ ?_) ⟨0, mem_range.mpr (by omega), ?_⟩
        · exact pow_le_pow_left₀ (by positivity) (inv_anti₀ ha_pos hgt'.le) (j + 1)
        · simpa using inv_strictAnti₀ ha_pos hgt'
      linarith
    have hnorm_two_sub : ‖(2 : ℂ) - z‖ = ‖z‖⁻¹ ^ k := by
      have hmul : ‖(2 : ℂ) - z‖ * ‖z‖ ^ k = 1 := by
        rw [mul_comm, ← norm_pow, ← norm_mul, heq, norm_one]
      rw [inv_pow, inv_eq_one_div, eq_div_iff (pow_ne_zero k hr_pos.ne')]
      exact hmul
    have hr_ge_two_sub : 2 - ‖z‖ ≤ ‖(2 : ℂ) - z‖ := by
      have htri : ‖(2 : ℂ)‖ ≤ ‖(2 : ℂ) - z‖ + ‖z‖ := by
        calc ‖(2 : ℂ)‖ = ‖((2 : ℂ) - z) + z‖ := by ring_nf
          _ ≤ ‖(2 : ℂ) - z‖ + ‖z‖ := norm_add_le _ _
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith
    have h_eq_two_sub : ‖(2 : ℂ) - z‖ = 2 - ‖z‖ := by
      rcases eq_or_lt_of_le hr1 with hr_eq1 | hr_gt1
      · rw [hnorm_two_sub, ← hr_eq1] at hr_ge_two_sub ⊢
        norm_num at hr_ge_two_sub ⊢
      · have hr_eq_a : ‖z‖ = α := by
          by_contra hne_a
          have hr_lt_a : ‖z‖ < α := lt_of_le_of_ne hr_le_a hne_a
          have h1_lt : 1 < ∑ j ∈ range k, ‖z‖⁻¹ ^ (j + 1) := by
            have hlt_sum : ∑ j ∈ range k, α⁻¹ ^ (j + 1) < ∑ j ∈ range k, ‖z‖⁻¹ ^ (j + 1) := by
              refine sum_lt_sum (fun j _ ↦ ?_) ⟨0, mem_range.mpr (by omega), ?_⟩
              · exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr_pos hr_lt_a.le) (j + 1)
              · simpa using inv_strictAnti₀ hr_pos hr_lt_a
            linarith
          have hgeom : (‖z‖ - 1) * ∑ j ∈ range k, ‖z‖⁻¹ ^ (j + 1) = 1 - ‖z‖⁻¹ ^ k := by
            have hpow_shift : ∑ j ∈ range k, ‖z‖⁻¹ ^ (j + 1) =
                ‖z‖⁻¹ * ∑ j ∈ range k, ‖z‖⁻¹ ^ j := by
              rw [mul_sum]
              refine sum_congr rfl fun j _ ↦ pow_succ' _ j
            rw [hpow_shift, ← mul_assoc]
            have h1 : (‖z‖ - 1) * ‖z‖⁻¹ = -(‖z‖⁻¹ - 1) := by
              field_simp
              ring
            rw [h1, neg_mul, mul_comm (‖z‖⁻¹ - 1), geom_sum_mul]
            ring
          have hpos_sub : 0 < ‖z‖ - 1 := sub_pos.mpr hr_gt1
          have hlt2 : ‖z‖ - 1 < 1 - ‖z‖⁻¹ ^ k := by nlinarith
          linarith
        rw [hnorm_two_sub, hr_eq_a]
        have ha_eq : (2 - α) * α ^ k = 1 := by
          have h := (aeval_charPoly_eq_zero_iff (one_lt_dominantRoot hk).ne').mp
            (aeval_dominantRoot hk)
          change α ^ (k + 1) - 2 * α ^ k + 1 = 0 at h
          rw [pow_succ'] at h
          linear_combination -h
        rw [inv_pow, inv_eq_one_div, div_eq_iff (pow_ne_zero k ha_pos.ne')]
        exact ha_eq.symm
    have h2z_re : ((2 : ℂ) - z).re = 2 - z.re := by simp
    have h2z_im : ((2 : ℂ) - z).im = -z.im := by simp
    have hsq_norm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsq_two : ‖(2 : ℂ) - z‖ ^ 2 = (2 - z.re) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, h2z_re, h2z_im]
      ring
    have him0 : z.im = 0 := by
      have h2_sq : ‖(2 : ℂ) - z‖ ^ 2 = (2 - ‖z‖) ^ 2 := by rw [h_eq_two_sub]
      have hre_eq : z.re = ‖z‖ := by linarith
      nlinarith
    have hre_pos : 0 < z.re := by
      rw [him0, zero_pow two_ne_zero, add_zero] at hsq_norm
      have hre_abs : |z.re| = ‖z‖ := by
        rw [← Real.sqrt_sq_eq_abs, ← hsq_norm, Real.sqrt_sq hr_pos.le]
      rcases le_or_gt 0 z.re with hnn | hneg
      · have hre_eq : z.re = ‖z‖ := by linarith [abs_of_nonneg hnn]
        linarith
      · have hre_eq : z.re = -‖z‖ := by linarith [abs_of_neg hneg]
        rw [him0, zero_pow two_ne_zero, add_zero, h_eq_two_sub, hre_eq] at hsq_two
        linarith
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl him0
    have hroot_real : aeval z.re (charPoly k) = 0 := by
      have h1 : z.re ≠ 1 := by
        intro h1'
        apply hne1
        rw [hz_real, h1', Complex.ofReal_one]
      have heq_real : z.re ^ k * (2 - z.re) = 1 := by
        have hc : ((z.re ^ k * (2 - z.re) : ℝ) : ℂ) = (1 : ℂ) := by
          push_cast
          simpa [← hz_real] using heq
        exact_mod_cast hc
      rw [aeval_charPoly_eq_zero_iff h1, pow_succ']
      linear_combination -heq_real
    rw [hz_real, eq_dominantRoot_of_pos hk hre_pos hroot_real]

/-- Every complex root $\alpha_i \ne \alpha(k)$ of $\Psi_k(X)$ lies strictly inside the open unit
disc: $\|\alpha_i\| < 1$. -/
theorem norm_lt_one_of_root_charPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((charPoly k).map (Int.castRingHom ℂ)).eval z = 0)
    (hne : z ≠ (dominantRoot k : ℂ)) : ‖z‖ < 1 := by
  obtain ⟨hne1, heq⟩ := (charPoly_eval_eq_zero_iff_complex hk).mp hz
  exact (complex_root_norm_cases hk hne1 heq).resolve_right hne

/-- The dominant root $\alpha(k)$ of $\Psi_k(X)$ is an algebraic integer for all $k \ge 2$. -/
theorem isIntegral_dominantRoot {k : ℕ} (hk : 2 ≤ k) : IsIntegral ℤ (dominantRoot k) :=
  ⟨charPoly k, monic_charPoly k, by simpa [aeval_def] using aeval_dominantRoot hk⟩

/-- For all $k \ge 2$, the dominant root $\alpha(k)$ of $\Psi_k(X)$ is a Pisot number. -/
theorem isPisot_dominantRoot {k : ℕ} (hk : 2 ≤ k) : TauCeti.IsPisot (dominantRoot k) := by
  refine TauCeti.IsPisot.of_monic (monic_charPoly k) (aeval_dominantRoot hk)
    (one_lt_dominantRoot hk) fun z hz hne ↦ ?_
  rw [mem_aroots] at hz
  have heval : ((charPoly k).map (Int.castRingHom ℂ)).eval z = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map] using hz.2
  exact norm_lt_one_of_root_charPoly hk heval hne

/-! ### Derivative, Separability, and Irreducibility of $\Psi_k$ -/

theorem X_sub_one_mul_derivative_charPoly (k : ℕ) :
    (X - 1) * derivative (charPoly k) + charPoly k =
      C ((k + 1 : ℕ) : ℤ) * X ^ k - C ((2 * k : ℕ) : ℤ) * X ^ (k - 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [charPoly_def]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hderiv := congrArg derivative (X_sub_one_mul_charPoly (m + 1))
    have h2 : derivative ((2 : ℤ[X]) * X ^ (m + 1)) =
        C ((2 * (m + 1) : ℕ) : ℤ) * X ^ m := by
      rw [← C_ofNat, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← C_mul]
      push_cast
      rfl
    rw [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul,
      derivative_add, derivative_sub, derivative_X_pow, h2, derivative_one, add_zero] at hderiv
    rw [add_comm ((X - 1) * derivative (charPoly (m + 1))) (charPoly (m + 1)), hderiv,
      Nat.add_sub_cancel]
    rfl

theorem derivative_charPoly_eval_complex {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((charPoly k).map (Int.castRingHom ℂ)).eval z = 0) :
    (z - 1) * (derivative ((charPoly k).map (Int.castRingHom ℂ))).eval z =
      z ^ (k - 1) * (2 + ((k : ℂ) + 1) * (z - 2)) := by
  have h1 : ((charPoly k).map (Int.castRingHom ℂ)).derivative =
      (derivative (charPoly k)).map (Int.castRingHom ℂ) := by rw [derivative_map]
  have hid := congrArg (eval z)
    (congrArg (Polynomial.map (Int.castRingHom ℂ)) (X_sub_one_mul_derivative_charPoly k))
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_X,
    Polynomial.map_one, map_C, Polynomial.map_pow, eval_add, eval_mul, eval_sub, eval_X,
    eval_one, eval_C, eval_pow] at hid
  rw [← h1, hz, add_zero] at hid
  rw [hid]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
    map_add, map_mul, map_one, map_ofNat, map_natCast]
  ring

theorem derivative_charPoly_ne_zero_of_root {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((charPoly k).map (Int.castRingHom ℂ)).eval z = 0) :
    (derivative ((charPoly k).map (Int.castRingHom ℂ))).eval z ≠ 0 := by
  intro hderiv
  have hmul := derivative_charPoly_eval_complex hk hz
  rw [hderiv, mul_zero] at hmul
  obtain ⟨hne1, heq⟩ := (charPoly_eval_eq_zero_iff_complex hk).mp hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_mul] at heq
    exact zero_ne_one heq
  rcases mul_eq_zero.mp hmul.symm with hzpow | hlin
  · exact pow_ne_zero (k - 1) hz0 hzpow
  · rcases eq_or_ne z (dominantRoot k : ℂ) with rfl | hne
    · have hpos := two_add_mul_dominantRoot_sub_two_pos hk
      have hc : ((2 + (k + 1 : ℝ) * (dominantRoot k - 2) : ℝ) : ℂ) = 0 := by
        push_cast
        exact hlin
      have hr : 2 + (k + 1 : ℝ) * (dominantRoot k - 2) = 0 := by exact_mod_cast hc
      linarith
    · have hlt1 : ‖z‖ < 1 := norm_lt_one_of_root_charPoly hk hz hne
      have h2k_eq : 2 + ((k : ℂ) + 1) * (z - 2) = ((k : ℂ) + 1) * z - 2 * (k : ℂ) := by ring
      rw [h2k_eq] at hlin
      have hnorm : ‖((k : ℂ) + 1) * z‖ = ‖(2 * (k : ℂ))‖ :=
        congrArg norm (sub_eq_zero.mp hlin)
      have hleft : ‖((k : ℂ) + 1) * z‖ < k + 1 := by
        rw [norm_mul, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
        exact mul_lt_of_lt_one_right (by positivity) hlt1
      have hright : ‖(2 * (k : ℂ))‖ = 2 * k := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith

theorem binetCoeff_eq_pow_div_derivative {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((charPoly k).map (Int.castRingHom ℂ)).eval z = 0) :
    binetCoeff k z = z ^ (k - 1) / (derivative ((charPoly k).map (Int.castRingHom ℂ))).eval z := by
  rw [binetCoeff_def]
  obtain ⟨hne1, _⟩ := (charPoly_eval_eq_zero_iff_complex hk).mp hz
  have hderiv := derivative_charPoly_eval_complex hk hz
  have hderiv_ne := derivative_charPoly_ne_zero_of_root hk hz
  have hden_ne : 2 + ((k : ℂ) + 1) * (z - 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_eq_zero, sub_eq_zero] at hderiv
    rcases hderiv with rfl | h0'
    · exact hne1 rfl
    · exact hderiv_ne h0'
  rw [div_eq_div_iff hden_ne hderiv_ne]
  linear_combination hderiv

private lemma natDegree_eq_zero_of_not_root {k : ℕ} (hk : 2 ≤ k) {f : ℚ[X]}
    (hf_ne : f ≠ 0) (hf_dvd : f ∣ (charPoly k).map (Int.castRingHom ℚ))
    (ha_not : (dominantRoot k : ℂ) ∉ (f.map (algebraMap ℚ ℂ)).roots) :
    f.natDegree = 0 := by
  set P : ℚ[X] := (charPoly k).map (Int.castRingHom ℚ)
  have hmon : (charPoly k).Monic := monic_charPoly k
  have hmonQ : P.Monic := hmon.map _
  by_contra hdeg_pos
  set c : ℚ := f.leadingCoeff
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  set f₁ : ℚ[X] := f * C c⁻¹
  have hf₁_mon : f₁.Monic := monic_mul_leadingCoeff_inv hf_ne
  have hf₁_dvd : f₁ ∣ (charPoly k).map (algebraMap ℤ ℚ) := by
    obtain ⟨g, hg⟩ := hf_dvd
    refine ⟨C c * g, ?_⟩
    change (charPoly k).map (Int.castRingHom ℚ) = f * g at hg
    rw [← algebraMap_int_eq] at hg
    rw [hg]
    calc f * g = f * (C c⁻¹ * C c) * g := by
            rw [← C_mul, inv_mul_cancel₀ hc0, C_1, mul_one]
      _ = f₁ * (C c * g) := by dsimp [f₁]; ring
  obtain ⟨F, hF_eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := ℚ) hmon hf₁_dvd
  rw [hf₁_mon.leadingCoeff, C_1, mul_one, algebraMap_int_eq] at hF_eq
  have hF_mon : F.Monic := by
    rw [Monic, leadingCoeff]
    have hinj := RingHom.injective_int (Int.castRingHom ℚ)
    apply hinj
    rw [← coeff_map, hF_eq, ← natDegree_map_eq_of_injective hinj, hF_eq]
    exact hf₁_mon.leadingCoeff
  have hF_dvd : F ∣ charPoly k :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F (charPoly k) hF_mon.isPrimitive).mpr
      (by rw [hF_eq, ← algebraMap_int_eq]; exact hf₁_dvd)
  have hF_eval0 : |F.eval 0| = 1 := by
    have hdvd0 : F.eval 0 ∣ (charPoly k).eval 0 := eval_dvd hF_dvd
    rw [charPoly_eval_zero (by omega : 1 ≤ k)] at hdvd0
    exact Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one (dvd_neg.mp hdvd0))
  have hF_roots : (F.map (Int.castRingHom ℂ)).roots = (f.map (algebraMap ℚ ℂ)).roots := by
    have h1 : F.map (Int.castRingHom ℂ) =
        (f.map (algebraMap ℚ ℂ)) * C (algebraMap ℚ ℂ c⁻¹) := by
      have hcomp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
        RingHom.ext_int _ _
      rw [hcomp, ← Polynomial.map_map, hF_eq]
      simp [f₁]
    rw [h1, mul_comm, roots_C_mul _ ((map_ne_zero (algebraMap ℚ ℂ)).mpr (inv_ne_zero hc0))]
  have hF_splits : (F.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
  have hF_prod : F.map (Int.castRingHom ℂ) =
      ((F.map (Int.castRingHom ℂ)).roots.map fun a ↦ X - C a).prod :=
    hF_splits.eq_prod_roots_of_monic (hF_mon.map _)
  have hF0_eq : ((F.eval 0 : ℤ) : ℂ) =
      ((F.map (Int.castRingHom ℂ)).roots.map fun a ↦ -a).prod := by
    have hev : (F.map (Int.castRingHom ℂ)).eval 0 = ((F.eval 0 : ℤ) : ℂ) := by
      rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero]
      rfl
    rw [← hev]
    conv_lhs => rw [hF_prod]
    simp [eval_multiset_prod]
  have hnorm0 : ‖((F.map (Int.castRingHom ℂ)).roots.map fun a ↦ -a).prod‖ = 1 := by
    rw [← hF0_eq, Complex.norm_intCast, ← Int.cast_abs, hF_eval0, Int.cast_one]
  have hnorm_lt : ‖((F.map (Int.castRingHom ℂ)).roots.map fun a ↦ -a).prod‖ < 1 := by
    rw [Multiset.norm_prod, Multiset.map_map]
    have hne_empty : (F.map (Int.castRingHom ℂ)).roots ≠ 0 := by
      intro h0
      have hcard0 : (F.map (Int.castRingHom ℂ)).roots.card = 0 := by rw [h0, Multiset.card_zero]
      rw [← hF_splits.natDegree_eq_card_roots,
        natDegree_map_eq_of_injective (RingHom.injective_int _)] at hcard0
      have hdegF : F.natDegree = f.natDegree := by
        rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)), hF_eq,
          natDegree_mul_C (inv_ne_zero hc0)]
      omega
    have hmult_lt : ∀ m : Multiset ℝ, m ≠ 0 →
        (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m, x < 1) → m.prod < 1 := by
      intro m
      induction m using Multiset.induction_on with
      | empty => intro h; exact absurd rfl h
      | @cons a t ih =>
        intro _ hnn hlt
        rw [Multiset.prod_cons]
        rcases eq_or_ne t 0 with rfl | ht
        · simpa using hlt a (Multiset.mem_cons_self a 0)
        · have ha1 : a < 1 := hlt a (Multiset.mem_cons_self a t)
          have ht0 : 0 ≤ t.prod :=
            Multiset.prod_nonneg fun x hx ↦ hnn x (Multiset.mem_cons_of_mem hx)
          have ht1 : t.prod < 1 := ih ht (fun x hx ↦ hnn x (Multiset.mem_cons_of_mem hx))
            (fun x hx ↦ hlt x (Multiset.mem_cons_of_mem hx))
          nlinarith only [ha1, ht0, ht1, hnn a (Multiset.mem_cons_self a t)]
    refine hmult_lt _ (by simpa using hne_empty) ?_ ?_
    · intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      exact norm_nonneg _
    · intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      simp only [Function.comp_apply, norm_neg]
      rw [hF_roots] at hz
      have hz_mem : z ∈ (P.map (algebraMap ℚ ℂ)).roots :=
        Multiset.mem_of_le (roots.le_of_dvd (hmonQ.map _).ne_zero (Polynomial.map_dvd _ hf_dvd)) hz
      have hne : z ≠ (dominantRoot k : ℂ) := fun hza ↦ ha_not (hza ▸ hz)
      have hP_eq : P.map (algebraMap ℚ ℂ) = (charPoly k).map (Int.castRingHom ℂ) := by
        rw [Polynomial.map_map]
        congr 1
      rw [hP_eq, mem_roots (by rw [← hP_eq]; exact (hmonQ.map _).ne_zero), IsRoot.def] at hz_mem
      exact norm_lt_one_of_root_charPoly hk hz_mem hne
  linarith

/-- $\Psi_k(X)$ is irreducible in $\mathbb{Z}[X]$ for all $k \ge 2$. -/
theorem irreducible_charPoly {k : ℕ} (hk : 2 ≤ k) : Irreducible (charPoly k) := by
  have hmon : (charPoly k).Monic := monic_charPoly k
  refine (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hmon).mpr ?_
  set P : ℚ[X] := (charPoly k).map (Int.castRingHom ℚ)
  have hmonQ : P.Monic := hmon.map _
  have hdegP : P.natDegree = k := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_charPoly]
  have h_not_unit : ¬ IsUnit P := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨h_not_unit, fun q r hqr ↦ ?_⟩
  have hP_ne0 : P ≠ 0 := hmonQ.ne_zero
  have hqr' : P = q * r := hqr
  have hq_ne : q ≠ 0 := left_ne_zero_of_mul (hqr' ▸ hP_ne0)
  have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hqr' ▸ hP_ne0)
  set α : ℂ := (dominantRoot k : ℂ)
  have hP_eq : P.map (algebraMap ℚ ℂ) = (charPoly k).map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  have hPa : (P.map (algebraMap ℚ ℂ)).eval α = 0 := by
    rw [hP_eq]
    have h0 : (charPoly k).eval₂ (Int.castRingHom ℝ) (dominantRoot k) = 0 := by
      simpa [aeval_def] using aeval_dominantRoot hk
    have hc' : (charPoly k).eval₂ (Int.castRingHom ℂ) α = 0 := by
      have hhom : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) :=
        RingHom.ext_int _ _
      rw [hhom]
      change (charPoly k).eval₂ (Complex.ofRealHom.comp (Int.castRingHom ℝ))
        (Complex.ofRealHom (dominantRoot k)) = 0
      rw [← hom_eval₂, h0, map_zero]
    simpa [eval_map] using hc'
  have hP_splits : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hP_prod : P.map (algebraMap ℚ ℂ) =
      ((P.map (algebraMap ℚ ℂ)).roots.map fun a ↦ X - C a).prod :=
    hP_splits.eq_prod_roots_of_monic (hmonQ.map _)
  have ha_mem : α ∈ (P.map (algebraMap ℚ ℂ)).roots :=
    (mem_roots (hmonQ.map _).ne_zero).mpr hPa
  have ha_not_mem_erase : α ∉ (P.map (algebraMap ℚ ℂ)).roots.erase α := by
    intro ha_mem2
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha_mem
    rw [ht, Multiset.erase_cons_head] at ha_mem2
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha_mem2
    have hP_sq : (X - C α) ^ 2 ∣ P.map (algebraMap ℚ ℂ) := by
      have h1 : P.map (algebraMap ℚ ℂ) =
          (X - C α) * (X - C α) * (s.map fun a ↦ X - C a).prod := by
        rw [hP_prod, ht, Multiset.map_cons, Multiset.prod_cons, hs, Multiset.map_cons,
          Multiset.prod_cons]
        ring
      rw [← sq] at h1
      rw [h1]
      exact dvd_mul_right _ _
    have hderiv0 : (derivative (P.map (algebraMap ℚ ℂ))).eval α = 0 := by
      rcases hP_sq with ⟨R, hR⟩
      have hd := congrArg derivative hR
      simp only [derivative_mul, derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
        derivative_sub, derivative_X, derivative_C, sub_zero, mul_one] at hd
      have hev := congrArg (eval α) hd
      simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
        zero_pow two_ne_zero, mul_zero, zero_mul, zero_add] at hev
      exact hev
    rw [hP_eq] at hderiv0
    exact derivative_charPoly_ne_zero_of_root hk (hP_eq ▸ hPa) hderiv0
  have hroots_eq : (P.map (algebraMap ℚ ℂ)).roots =
      (q.map (algebraMap ℚ ℂ)).roots + (r.map (algebraMap ℚ ℂ)).roots := by
    have hne_qr : (q.map (algebraMap ℚ ℂ)) * (r.map (algebraMap ℚ ℂ)) ≠ 0 :=
      mul_ne_zero (map_ne_zero hq_ne) (map_ne_zero hr_ne)
    rw [hqr', Polynomial.map_mul, roots_mul hne_qr]
  have h_not_in_one : α ∉ (q.map (algebraMap ℚ ℂ)).roots ∨ α ∉ (r.map (algebraMap ℚ ℂ)).roots := by
    by_contra hboth
    push Not at hboth
    apply ha_not_mem_erase
    rw [hroots_eq]
    obtain ⟨tq, htq⟩ := Multiset.exists_cons_of_mem hboth.1
    rw [htq, Multiset.cons_add, Multiset.erase_cons_head, Multiset.mem_add]
    exact Or.inr hboth.2
  rcases h_not_in_one with ha_nq | ha_nr
  · left
    have hdeg0 := natDegree_eq_zero_of_not_root hk hq_ne ⟨r, hqr'⟩ ha_nq
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hq_ne ⊢
    exact isUnit_C.mpr (C_ne_zero.mp hq_ne).isUnit
  · right
    have hdeg0 := natDegree_eq_zero_of_not_root hk hr_ne
      ⟨q, by change P = r * q; rw [hqr', mul_comm]⟩ ha_nr
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hr_ne ⊢
    exact isUnit_C.mpr (C_ne_zero.mp hr_ne).isUnit

/-- $\Psi_k(X)$ is irreducible over $\mathbb{Q}$ for all $k \ge 2$. -/
theorem irreducible_charPoly_rat {k : ℕ} (hk : 2 ≤ k) :
    Irreducible ((charPoly k).map (Int.castRingHom ℚ)) :=
  (Monic.irreducible_iff_irreducible_map_fraction_map (monic_charPoly k)).mp
    (irreducible_charPoly hk)

/-- The minimal polynomial of $\alpha(k)$ over $\mathbb{Q}$ is $\Psi_k(X)$ for all $k \ge 2$. -/
theorem minpoly_rat_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    minpoly ℚ (dominantRoot k) = (charPoly k).map (Int.castRingHom ℚ) := by
  refine (minpoly.eq_of_irreducible_of_monic (irreducible_charPoly_rat hk) ?_
    ((monic_charPoly k).map _)).symm
  rw [← algebraMap_int_eq, aeval_map_algebraMap]
  exact aeval_dominantRoot hk

/-- The minimal polynomial of $\alpha(k)$ over $\mathbb{Z}$ is $\Psi_k(X)$ for all $k \ge 2$. -/
theorem minpoly_int_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    minpoly ℤ (dominantRoot k) = charPoly k := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [← algebraMap_int_eq, ← minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ)
    (isIntegral_dominantRoot hk), algebraMap_int_eq, minpoly_rat_dominantRoot hk]

/-- The number field $\mathbb{Q}(\alpha(k))$ has degree $k$ over $\mathbb{Q}$ for all $k \ge 2$. -/
theorem finrank_adjoin_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank ℚ ℚ⟮dominantRoot k⟯ = k := by
  rw [IntermediateField.adjoin.finrank (isIntegral_dominantRoot hk).tower_top,
    minpoly_rat_dominantRoot hk, natDegree_map_eq_of_injective (RingHom.injective_int _),
    natDegree_charPoly]

end Papers.arxiv_2311_13047
