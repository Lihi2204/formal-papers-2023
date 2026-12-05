module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Peter Oswald, "Convergence
   analysis of online algorithms for vector-valued kernel regression", arXiv:2309.07779 (v5),
   https://arxiv.org/abs/2309.07779v5. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07779.SpecialCaseCONSRec

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


/-!
# Analytic Product and Sum Bounds for the CONS Special Case

This module establishes upper and lower bounds on the damping products `prodPi` (line 1171),
the bias sums `sumProdPi`, and the variance sums arising in the coordinatewise recursions of
Section 4.4 of `arXiv:2309.07779v5` (*Convergence analysis of online algorithms
for vector-valued kernel regression*, Michael Griebel & Peter Oswald).

## Source correspondence

Corresponds to `CA_LearningPaper_Revision_Accepted_final.tex` lines 1170–1185 (line 1171
and the upper/lower estimate steps for Theorems 2 and 3).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2309_07779

section ProdPiBounds

private lemma stepParam_mul_nonneg {A t a : ℝ} (h0 : 0 ≤ A * a) (l : ℕ) :
    0 ≤ stepParam A t l * a := by
  rw [show stepParam A t l * a = (A * a) / ((l : ℝ) + 1) ^ t by rw [stepParam_apply]; ring]
  exact div_nonneg h0 (Real.rpow_nonneg (by positivity) _)

private lemma stepParam_mul_le_of_mul_le {A t a c : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ A * a)
    (h1 : A * a ≤ c) (l : ℕ) : stepParam A t l * a ≤ c :=
  calc stepParam A t l * a = (A * a) / ((l : ℝ) + 1) ^ t := by rw [stepParam_apply]; ring
    _ ≤ (A * a) / 1 := div_le_div_of_nonneg_left h0 zero_lt_one
        (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) l]) ht)
    _ ≤ c := by linarith

private lemma stepParam_sq_mul_add_one_sq (A t : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 = A ^ 2 * ((k : ℝ) + 1) ^ (2 - 2 * t) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [stepParam_apply, div_pow, ← Real.rpow_two ((k : ℝ) + 1),
    ← Real.rpow_two (((k : ℝ) + 1) ^ t), ← Real.rpow_mul hk_pos.le t 2, div_eq_mul_inv,
    ← Real.rpow_neg hk_pos.le]
  calc ((k : ℝ) + 1) ^ (2 : ℝ) * (A ^ 2 * ((k : ℝ) + 1) ^ (-(t * 2)))
      = A ^ 2 * (((k : ℝ) + 1) ^ (2 : ℝ) * ((k : ℝ) + 1) ^ (-(t * 2))) := by ring
    _ = A ^ 2 * ((k : ℝ) + 1) ^ (2 - 2 * t) := by rw [← Real.rpow_add hk_pos]; congr 2; ring

/-- Nonnegativity of `prodPi A t a k m` for `0 ≤ A, a`, `0 ≤ t`, `A * a ≤ 1`. -/
theorem prodPi_nonneg {A t a : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hAa : A * a ≤ 1) (k m : ℕ) : 0 ≤ prodPi A t a k m := by
  rw [prodPi_def]
  exact Finset.prod_nonneg fun l _ ↦
    sub_nonneg.mpr (stepParam_mul_le_of_mul_le ht (mul_nonneg hA ha) hAa l)

/-- Upper bound `prodPi A t a k m ≤ 1`. -/
theorem prodPi_le_one {A t a : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hAa : A * a ≤ 1) (k m : ℕ) : prodPi A t a k m ≤ 1 := by
  rw [prodPi_def]
  exact Finset.prod_le_one₀
    (fun l _ ↦ sub_nonneg.mpr (stepParam_mul_le_of_mul_le ht (mul_nonneg hA ha) hAa l))
    (fun l _ ↦ sub_le_self _ (stepParam_mul_nonneg (mul_nonneg hA ha) l))

/-- Exponential damping upper bound for `prodPi`. -/
theorem prodPi_le_exp_neg_sum {A t a : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (ht : 0 ≤ t)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k m : ℕ) :
    prodPi A t a k m ≤ Real.exp (-A * a * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t)) := by
  have hAa : A * a ≤ 1 := (mul_le_mul_of_nonneg_right hA1 ha0).trans (by linarith)
  rw [prodPi_def]
  calc ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * a)
      ≤ ∏ l ∈ Finset.Ico k m, Real.exp (-(stepParam A t l * a)) :=
        Finset.prod_le_prod₀
          (fun l _ ↦ sub_nonneg.mpr (stepParam_mul_le_of_mul_le ht (mul_nonneg hA0 ha0) hAa l))
          fun _ _ ↦ Real.one_sub_le_exp_neg _
    _ = Real.exp (∑ l ∈ Finset.Ico k m, -(stepParam A t l * a)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-A * a * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t)) := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [stepParam_apply, Real.rpow_neg (by positivity), div_eq_mul_inv]; ring

private lemma mvt_rpow_one_sub {t a : ℝ} (ha : 0 < a) :
    ∃ c ∈ Set.Ioo a (a + 1), (a + 1) ^ (1 - t) - a ^ (1 - t) = (1 - t) * c ^ (-t) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (1 - t)
  let f' : ℝ → ℝ := fun x ↦ (1 - t) * x ^ (-t)
  have hcont : ContinuousOn f (Set.Icc a (a + 1)) := fun x hx ↦
    (Real.continuousAt_rpow_const x (1 - t) (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a (a + 1), HasDerivAt f (f' x) x := fun x hx ↦ by
    simpa [f, f', sub_sub_cancel] using
      Real.hasDerivAt_rpow_const (p := 1 - t) (Or.inl (by linarith [hx.1]))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith) hcont hderiv
  rw [show a + 1 - a = 1 by ring, div_one] at hslope
  exact ⟨c, hc, hslope.symm⟩

/-- Lower integral-comparison bound `((m+1)^(1-t) - (k+1)^(1-t)) ≤ (1-t) * ∑ (l+1)^(-t)`. -/
theorem sum_rpow_neg_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {k m : ℕ} (hkm : k ≤ m) :
    ((m : ℝ) + 1) ^ (1 - t) - ((k : ℝ) + 1) ^ (1 - t) ≤
      (1 - t) * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hstep : ∀ l : ℕ, ((l : ℝ) + 2) ^ (1 - t) - ((l : ℝ) + 1) ^ (1 - t) ≤
      (1 - t) * ((l : ℝ) + 1) ^ (-t) := fun l ↦ by
    obtain ⟨c, hc, hdiff⟩ := mvt_rpow_one_sub (t := t) (a := (l : ℝ) + 1) (by positivity)
    have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by positivity : (0 : ℝ) < (l : ℝ) + 1) hc.1.le (neg_nonpos.mpr ht0)) h1t.le
    rw [show ((l : ℝ) + 1) + 1 = (l : ℝ) + 2 by ring] at hdiff; linarith
  calc ((m : ℝ) + 1) ^ (1 - t) - ((k : ℝ) + 1) ^ (1 - t)
      = ∑ l ∈ Finset.Ico k m, (((l : ℝ) + 2) ^ (1 - t) - ((l : ℝ) + 1) ^ (1 - t)) := by
        have hid : (fun l : ℕ ↦ ((l : ℝ) + 2) ^ (1 - t) - ((l : ℝ) + 1) ^ (1 - t)) =
            fun l : ℕ ↦ (((l + 1 : ℕ) : ℝ) + 1) ^ (1 - t) - ((l : ℝ) + 1) ^ (1 - t) :=
          funext fun l ↦ by push_cast; ring_nf
        rw [hid, Finset.sum_Ico_eq_sub _ hkm,
          Finset.sum_range_sub (fun l : ℕ ↦ ((l : ℝ) + 1) ^ (1 - t)),
          Finset.sum_range_sub (fun l : ℕ ↦ ((l : ℝ) + 1) ^ (1 - t))]; ring
    _ ≤ ∑ l ∈ Finset.Ico k m, (1 - t) * ((l : ℝ) + 1) ^ (-t) := Finset.sum_le_sum fun l _ ↦ hstep l
    _ = (1 - t) * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t) := (Finset.mul_sum _ _ _).symm

/-- Upper integral-comparison bound `(1-t) * ∑_{k}^{m-1} (l+1)^(-t) ≤ (m+1)^(1-t)`. -/
theorem sum_rpow_neg_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {k m : ℕ} (hkm : k ≤ m) :
    (1 - t) * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t) ≤ ((m : ℝ) + 1) ^ (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hstep : ∀ l : ℕ, (1 - t) * ((l : ℝ) + 1) ^ (-t) ≤
      (((l + 1 : ℕ) : ℝ)) ^ (1 - t) - (l : ℝ) ^ (1 - t) := fun l ↦ by
    cases l with
    | zero =>
        simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, Nat.cast_one,
          Real.zero_rpow h1t.ne', sub_zero]; linarith
    | succ n =>
        obtain ⟨c, hc, hdiff⟩ := mvt_rpow_one_sub (t := t) (a := ((n + 1 : ℕ) : ℝ)) (by positivity)
        have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (lt_trans (by positivity) hc.1) hc.2.le (neg_nonpos.mpr ht0)) h1t.le
        push_cast at hdiff hle ⊢; linarith
  calc (1 - t) * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t)
      = ∑ l ∈ Finset.Ico k m, (1 - t) * ((l : ℝ) + 1) ^ (-t) := Finset.mul_sum _ _ _
    _ ≤ ∑ l ∈ Finset.Ico k m, ((((l + 1 : ℕ) : ℝ)) ^ (1 - t) - (l : ℝ) ^ (1 - t)) :=
        Finset.sum_le_sum fun l _ ↦ hstep l
    _ = (m : ℝ) ^ (1 - t) - (k : ℝ) ^ (1 - t) := by
        rw [Finset.sum_Ico_eq_sub _ hkm, Finset.sum_range_sub (fun l : ℕ ↦ (l : ℝ) ^ (1 - t)),
          Finset.sum_range_sub (fun l : ℕ ↦ (l : ℝ) ^ (1 - t))]; ring
    _ ≤ (m : ℝ) ^ (1 - t) := sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ((m : ℝ) + 1) ^ (1 - t) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) h1t.le

/-- Trivial upper bound `sumProdPi A t a m ≤ (m : ℝ) + 1`. -/
theorem sumProdPi_le_add_one {A t a : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (ht : 0 ≤ t)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : ℕ) : sumProdPi A t a m ≤ (m : ℝ) + 1 := by
  have hAa : A * a ≤ 1 := (mul_le_mul_of_nonneg_right hA1 ha0).trans (by linarith)
  rw [sumProdPi_def]
  calc ∑ k ∈ Finset.range (m + 1), prodPi A t a k m
      ≤ ∑ _k ∈ Finset.range (m + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ prodPi_le_one hA0 ht ha0 hAa k m
    _ = (m : ℝ) + 1 := by simp [Nat.cast_add]

/-- Telescoping upper bound `sumProdPi A t a m ≤ 2 * (A * a)⁻¹ * (m + 1) ^ t`. -/
theorem sumProdPi_le_inv_mul_rpow {A t a : ℝ} (hA : 0 < A) (ha : 0 < a) (hAa : A * a ≤ 1)
    (ht : 0 ≤ t) :
    ∀ m : ℕ, sumProdPi A t a m ≤ 2 * (A * a)⁻¹ * ((m : ℝ) + 1) ^ t
  | 0 => by
      rw [sumProdPi_zero, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      have h1 : 1 ≤ (A * a)⁻¹ := one_le_inv₀ (mul_pos hA ha) |>.mpr hAa; linarith
  | m + 1 => by
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hAa_pos : 0 < A * a := mul_pos hA ha
      have hstep : ∀ k ∈ Finset.range (m + 1),
          (A * a) * (((m + 1 : ℕ) : ℝ) + 1) ^ (-t) * prodPi A t a (k + 1) (m + 1) ≤
            prodPi A t a (k + 1) (m + 1) - prodPi A t a k (m + 1) := fun k hk ↦ by
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        have hleft := prodPi_succ_left A t a hkm
        have hpow : (((m + 1 : ℕ) : ℝ) + 1) ^ (-t) ≤ ((k : ℝ) + 1) ^ (-t) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hkm.le 1) (neg_nonpos.mpr ht)
        have hstep_ge : (A * a) * (((m + 1 : ℕ) : ℝ) + 1) ^ (-t) ≤ stepParam A t k * a := by
          rw [stepParam_apply, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
          exact (mul_le_mul_of_nonneg_left hpow hAa_pos.le).trans_eq (by ring)
        have hmul := mul_le_mul_of_nonneg_right hstep_ge
          (prodPi_nonneg hA.le ht ha.le hAa (k + 1) (m + 1))
        linarith
      have hsum_le : (A * a) * (((m + 1 : ℕ) : ℝ) + 1) ^ (-t) *
            ∑ k ∈ Finset.range (m + 1), prodPi A t a (k + 1) (m + 1) ≤ 1 := by
        rw [Finset.mul_sum]
        calc ∑ k ∈ Finset.range (m + 1),
              (A * a) * (((m + 1 : ℕ) : ℝ) + 1) ^ (-t) * prodPi A t a (k + 1) (m + 1)
            ≤ ∑ k ∈ Finset.range (m + 1),
                (prodPi A t a (k + 1) (m + 1) - prodPi A t a k (m + 1)) := Finset.sum_le_sum hstep
          _ = 1 - prodPi A t a 0 (m + 1) := by
              rw [Finset.sum_range_sub (fun k ↦ prodPi A t a k (m + 1)) (m + 1),
                prodPi_of_le A t a le_rfl]
          _ ≤ 1 := sub_le_self _ (prodPi_nonneg hA.le ht ha.le hAa 0 (m + 1))
      have hsum_tail : ∑ k ∈ Finset.range (m + 1), prodPi A t a (k + 1) (m + 1) ≤
          (A * a)⁻¹ * (((m + 1 : ℕ) : ℝ) + 1) ^ t := by
        have hdiv := le_div_iff₀'
          (mul_pos hAa_pos (Real.rpow_pos_of_pos hm_pos (-t))) |>.mpr hsum_le
        rwa [one_div, mul_inv, Real.rpow_neg hm_pos.le, inv_inv] at hdiv
      have h0_le : prodPi A t a 0 (m + 1) ≤
          ∑ k ∈ Finset.range (m + 1), prodPi A t a (k + 1) (m + 1) := by
        have h01 : prodPi A t a 0 (m + 1) ≤ prodPi A t a 1 (m + 1) := by
          rw [prodPi_succ_left A t a (Nat.succ_pos m)]
          have hs0 : 0 ≤ stepParam A t 0 := by rw [stepParam_apply]; positivity
          exact mul_le_of_le_one_left (prodPi_nonneg hA.le ht ha.le hAa 1 (m + 1)) (by nlinarith)
        exact h01.trans (Finset.single_le_sum
          (fun k _ ↦ prodPi_nonneg hA.le ht ha.le hAa (k + 1) (m + 1))
          (Finset.mem_range.mpr (Nat.succ_pos m)))
      rw [sumProdPi_def, Finset.sum_range_succ']; linarith

/-- Combined upper bounds on `sumProdPi A t a m`. -/
theorem sumProdPi_le {A t a : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1 / 2) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (ht0 : 0 < t) (_ht1 : t < 1) (m : ℕ) :
    sumProdPi A t a m ≤ 2 * (A * a)⁻¹ * ((m : ℝ) + 1) ^ t ∧ sumProdPi A t a m ≤ (m : ℝ) + 1 :=
  ⟨sumProdPi_le_inv_mul_rpow hA0 ha0
      ((mul_le_mul_of_nonneg_right (by linarith : A ≤ 1) ha0.le).trans (by linarith)) ht0.le m,
    sumProdPi_le_add_one hA0.le (by linarith : A ≤ 1) ht0.le ha0.le ha1 m⟩

/-- Exponential lower bound on `prodPi` when `0 ≤ A * a ≤ 1 / 2`. -/
theorem prodPi_ge_exp_neg_mul {A t a : ℝ} (h0 : 0 ≤ A * a) (h1 : A * a ≤ 1 / 2)
    (ht : 0 ≤ t) (k m : ℕ) :
    Real.exp (-(2 * Real.log 2) * A * a * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t)) ≤
      prodPi A t a k m := by
  have hexp_sub : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-(2 * Real.log 2) * x) ≤ 1 - x := by
    intro x hx0 hx1
    have hcvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
      (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring : (1 - 2 * x) + 2 * x = 1)
    have hid1 : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (-Real.log 2) = -(2 * Real.log 2) * x := by
      simp only [smul_eq_mul]; ring
    have hid2 : (1 - 2 * x) * Real.exp 0 + (2 * x) * Real.exp (-Real.log 2) = 1 - x := by
      rw [Real.exp_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
    simp only [smul_eq_mul] at hcvx; linarith [hid1 ▸ hcvx]
  rw [prodPi_def]
  have hsum_eq : Real.exp (-(2 * Real.log 2) * A * a * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t)) =
      ∏ l ∈ Finset.Ico k m, Real.exp (-(2 * Real.log 2) * (stepParam A t l * a)) := by
    rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [stepParam_apply, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; ring
  rw [hsum_eq]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun l _ ↦
    hexp_sub _ (stepParam_mul_nonneg h0 l) (stepParam_mul_le_of_mul_le ht h0 h1 l)

/-- Constant lower bound on `prodPi` when `A * a ≤ c * (m + 1) ^ (t - 1)`. -/
theorem prodPi_ge_of_mul_le {A t a c : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (h0 : 0 ≤ A * a)
    (h1 : A * a ≤ 1 / 2) {k m : ℕ} (hkm : k ≤ m)
    (hc : A * a ≤ c * ((m : ℝ) + 1) ^ (t - 1)) :
    Real.exp (-(2 * Real.log 2) * c / (1 - t)) ≤ prodPi A t a k m := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsum' : ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t) ≤
      (1 - t)⁻¹ * ((m : ℝ) + 1) ^ (1 - t) := by
    have hdiv := mul_le_mul_of_nonneg_left (sum_rpow_neg_le ht0 ht1 hkm) (inv_nonneg.mpr h1t.le)
    rwa [← mul_assoc, inv_mul_cancel₀ h1t.ne', one_mul] at hdiv
  have hAa_sum : A * a * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t) ≤ c / (1 - t) := by
    calc A * a * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t)
        ≤ (c * ((m : ℝ) + 1) ^ (t - 1)) * ((1 - t)⁻¹ * ((m : ℝ) + 1) ^ (1 - t)) :=
          mul_le_mul hc hsum' (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
            (h0.trans hc)
      _ = (c / (1 - t)) * (((m : ℝ) + 1) ^ (t - 1) * ((m : ℝ) + 1) ^ (1 - t)) := by ring
      _ = c / (1 - t) := by
          rw [← Real.rpow_add hm_pos, show (t - 1) + (1 - t) = 0 by ring, Real.rpow_zero, mul_one]
  have hmul := mul_le_mul_of_nonneg_left hAa_sum
    (mul_nonneg two_pos.le (Real.log_nonneg one_le_two))
  have hexp_le : -(2 * Real.log 2) * c / (1 - t) ≤
      -(2 * Real.log 2) * A * a * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t) := by
    calc -(2 * Real.log 2) * c / (1 - t) = -(2 * Real.log 2 * (c / (1 - t))) := by ring
      _ ≤ -(2 * Real.log 2 * (A * a * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t))) :=
          neg_le_neg hmul
      _ = -(2 * Real.log 2) * A * a * ∑ l ∈ Finset.Ico k m, ((l : ℝ) + 1) ^ (-t) := by ring
  exact (Real.exp_le_exp.mpr hexp_le).trans (prodPi_ge_exp_neg_mul h0 h1 ht0 k m)

/-- Lower bound on `sumProdPi` when `A * a ≤ c * (m + 1) ^ (t - 1)`. -/
theorem sumProdPi_ge_of_mul_le {A t a c : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (h0 : 0 ≤ A * a)
    (h1 : A * a ≤ 1 / 2) {m : ℕ} (hc : A * a ≤ c * ((m : ℝ) + 1) ^ (t - 1)) :
    ((m : ℝ) + 1) * Real.exp (-(2 * Real.log 2) * c / (1 - t)) ≤ sumProdPi A t a m := by
  rw [sumProdPi_def]
  calc ((m : ℝ) + 1) * Real.exp (-(2 * Real.log 2) * c / (1 - t))
      = ∑ _k ∈ Finset.range (m + 1), Real.exp (-(2 * Real.log 2) * c / (1 - t)) := by
        simp [Nat.cast_add]
    _ ≤ ∑ k ∈ Finset.range (m + 1), prodPi A t a k m := Finset.sum_le_sum fun k hk ↦
        prodPi_ge_of_mul_le ht0 ht1 h0 h1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hc

/-- Lower bound on the variance sum when `A * a ≤ c * (m + 1) ^ (t - 1)`. -/
theorem sum_stepParam_sq_prodPi_sq_ge_of_mul_le {A t a c : ℝ} (hA : 0 ≤ A) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (ha : 0 ≤ a) (h1 : A * a ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m)
    (hc : A * a ≤ c * ((m : ℝ) + 1) ^ (t - 1)) :
    A ^ 2 / (4 * (2 : ℝ) ^ (2 - 2 * t)) * Real.exp (-(4 * Real.log 2) * c / (1 - t)) *
        ((m : ℝ) + 1) ^ (3 - 2 * t) ≤
      ∑ k ∈ Finset.range m,
        ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * (prodPi A t a (k + 1) m) ^ 2 := by
  have hpi : ∀ k ∈ Finset.range m,
      Real.exp (-(4 * Real.log 2) * c / (1 - t)) ≤ (prodPi A t a (k + 1) m) ^ 2 := fun k hk ↦ by
    have hge := prodPi_ge_of_mul_le ht0 ht1 (mul_nonneg hA ha) h1 (Finset.mem_range.mp hk) hc
    rw [show -(4 * Real.log 2) * c / (1 - t) = (2 : ℕ) * (-(2 * Real.log 2) * c / (1 - t)) by
      push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hge 2
  have hhalf : ∀ k ∈ Finset.Ico (m / 2) m,
      (((m : ℝ) + 1) / 2) ^ (2 - 2 * t) ≤ ((k : ℝ) + 1) ^ (2 - 2 * t) := fun k hk ↦ by
    have hk_ge : ((m : ℝ) + 1) / 2 ≤ (k : ℝ) + 1 := by
      have h2 : (m : ℝ) + 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) + 2 :=
        by exact_mod_cast (by omega : m + 1 ≤ 2 * (m / 2) + 2)
      have h4 : ((m / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      linarith
    exact Real.rpow_le_rpow (by positivity) hk_ge (by linarith)
  have hcard : ((m : ℝ) + 1) / 4 ≤ ((m - m / 2 : ℕ) : ℝ) := by
    have h2 : ((m + 1 : ℕ) : ℝ) ≤ 4 * ((m - m / 2 : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : m + 1 ≤ 4 * (m - m / 2))
    push_cast at h2; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_r : ((m : ℝ) + 1) ^ (3 - 2 * t) = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (2 - 2 * t) := by
    rw [← Real.rpow_one_add' hm_pos.le (by linarith : (1 : ℝ) + (2 - 2 * t) ≠ 0)]; congr 1; ring
  have hsum_k : ((m : ℝ) + 1) ^ (3 - 2 * t) / (4 * (2 : ℝ) ^ (2 - 2 * t)) ≤
      ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (2 - 2 * t) := by
    calc ((m : ℝ) + 1) ^ (3 - 2 * t) / (4 * (2 : ℝ) ^ (2 - 2 * t))
        = (((m : ℝ) + 1) / 4) * (((m : ℝ) + 1) / 2) ^ (2 - 2 * t) := by
          rw [hm_r, Real.div_rpow hm_pos.le zero_le_two]; ring
      _ ≤ ((m - m / 2 : ℕ) : ℝ) * (((m : ℝ) + 1) / 2) ^ (2 - 2 * t) := by gcongr
      _ = ∑ _k ∈ Finset.Ico (m / 2) m, (((m : ℝ) + 1) / 2) ^ (2 - 2 * t) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico (m / 2) m, ((k : ℝ) + 1) ^ (2 - 2 * t) := Finset.sum_le_sum hhalf
      _ ≤ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (2 - 2 * t) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hterm : ∀ k ∈ Finset.range m,
      A ^ 2 * Real.exp (-(4 * Real.log 2) * c / (1 - t)) * ((k : ℝ) + 1) ^ (2 - 2 * t) ≤
        ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * (prodPi A t a (k + 1) m) ^ 2 := by
    intro k hk; rw [stepParam_sq_mul_add_one_sq]
    have hmul := mul_le_mul_of_nonneg_left (hpi k hk) (mul_nonneg (sq_nonneg A)
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (2 - 2 * t)))
    linarith
  calc A ^ 2 / (4 * (2 : ℝ) ^ (2 - 2 * t)) * Real.exp (-(4 * Real.log 2) * c / (1 - t)) *
        ((m : ℝ) + 1) ^ (3 - 2 * t)
      = A ^ 2 * Real.exp (-(4 * Real.log 2) * c / (1 - t)) *
          (((m : ℝ) + 1) ^ (3 - 2 * t) / (4 * (2 : ℝ) ^ (2 - 2 * t))) := by ring
    _ ≤ A ^ 2 * Real.exp (-(4 * Real.log 2) * c / (1 - t)) *
          ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (2 - 2 * t) := by gcongr
    _ = ∑ k ∈ Finset.range m, A ^ 2 * Real.exp (-(4 * Real.log 2) * c / (1 - t)) *
          ((k : ℝ) + 1) ^ (2 - 2 * t) := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
          (prodPi A t a (k + 1) m) ^ 2 := Finset.sum_le_sum hterm

private lemma fixed_half_floor_props {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let x : ℝ := ((m : ℝ) + 1) / 2
    let d : ℕ := Nat.floor (x ^ t)
    1 ≤ x ∧ x ≤ m ∧ 1 ≤ x ^ t ∧ x ^ t ≤ x ∧ 1 ≤ d ∧ (d : ℝ) ≤ x ^ t ∧ d ≤ m ∧
      x ^ t < (d : ℝ) + 1 ∧ x ^ t / 2 ≤ (d : ℝ) := by
  intro x d
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hxm : x ≤ m := by dsimp [x]; linarith
  have hxt1 : 1 ≤ x ^ t := Real.one_le_rpow hx1 ht0
  have hxtx : x ^ t ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1 ht1).trans_eq (Real.rpow_one x)
  have hd1 : 1 ≤ d := Nat.le_floor (by simpa using hxt1)
  have hdxt : (d : ℝ) ≤ x ^ t := Nat.floor_le (by positivity)
  have hdm : d ≤ m := by exact_mod_cast (hdxt.trans (hxtx.trans hxm))
  have hlt : x ^ t < (d : ℝ) + 1 := Nat.lt_floor_add_one (x ^ t)
  have hdh : x ^ t / 2 ≤ (d : ℝ) := by
    have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    linarith
  exact ⟨hx1, hxm, hxt1, hxtx, hd1, hdxt, hdm, hlt, hdh⟩

private lemma prodPi_ge_half_of_sub_floor_le {A t a : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : 0 ≤ A * a) (h1 : A * a ≤ 1 / 2) {m j : ℕ} (hm : 1 ≤ m)
    (hj : m - Nat.floor ((((m : ℝ) + 1) / 2) ^ t) ≤ j) :
    (1 / 2 : ℝ) ≤ prodPi A t a j m := by
  let x : ℝ := ((m : ℝ) + 1) / 2
  let d : ℕ := Nat.floor (x ^ t)
  obtain ⟨_, _, _, hxtx, _, hdxt, hdm, _, _⟩ := fixed_half_floor_props hm ht0 ht1
  have hj' : m - d ≤ j := hj
  have hjx : x ≤ (j : ℝ) + 1 := by
    have hj1 : ((m - d : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj'
    have hmd : ((m - d : ℕ) : ℝ) = (m : ℝ) - (d : ℝ) := Nat.cast_sub hdm
    have hd_le_x : (d : ℝ) ≤ x := hdxt.trans hxtx
    dsimp only [x] at hd_le_x ⊢; linarith
  have hsum_le : ∑ l ∈ Finset.Ico j m, ((l : ℝ) + 1) ^ (-t) ≤ 1 := by
    have hterm : ∀ l ∈ Finset.Ico j m, ((l : ℝ) + 1) ^ (-t) ≤ x ^ (-t) := fun l hl ↦
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (hjx.trans (by exact_mod_cast Nat.add_le_add_right (Finset.mem_Ico.mp hl).1 1))
        (neg_nonpos.mpr ht0)
    have hmj : m - j ≤ d := by dsimp only [d, x] at hdm hj' ⊢; omega
    have hcard : ((m - j : ℕ) : ℝ) ≤ x ^ t := (Nat.cast_le.mpr hmj).trans hdxt
    calc ∑ l ∈ Finset.Ico j m, ((l : ℝ) + 1) ^ (-t)
        ≤ ∑ _l ∈ Finset.Ico j m, x ^ (-t) := Finset.sum_le_sum hterm
      _ = ((m - j : ℕ) : ℝ) * x ^ (-t) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ x ^ t * x ^ (-t) := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
      _ = 1 := by rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  have hexp_ge : (1 / 2 : ℝ) ≤
      Real.exp (-(2 * Real.log 2) * A * a * ∑ l ∈ Finset.Ico j m, ((l : ℝ) + 1) ^ (-t)) := by
    rw [← show Real.exp (-(Real.log 2)) = 1 / 2 by rw [Real.exp_neg, Real.exp_log two_pos, one_div],
      Real.exp_le_exp]
    have hlog : 0 ≤ 2 * Real.log 2 := mul_nonneg two_pos.le (Real.log_nonneg one_le_two)
    nlinarith [mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hlog h0)]
  exact hexp_ge.trans (prodPi_ge_exp_neg_mul h0 h1 ht0 j m)

/-- Fixed-`a` lower bound `sumProdPi A t a m ≥ (1/4) * (m + 1) ^ t` for `0 ≤ A * a ≤ 1 / 2`. -/
theorem sumProdPi_ge_of_fixed {A t a : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h0 : 0 ≤ A * a)
    (h1 : A * a ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ t ≤ sumProdPi A t a m := by
  let x : ℝ := ((m : ℝ) + 1) / 2
  let d : ℕ := Nat.floor (x ^ t)
  obtain ⟨_, _, _, _, _, _, hdm, hlt, _⟩ := fixed_half_floor_props hm ht0 ht1
  have hpi_nn : ∀ k : ℕ, 0 ≤ prodPi A t a k m := fun k ↦ by
    rw [prodPi_def]
    exact Finset.prod_nonneg fun l _ ↦
      sub_nonneg.mpr (stepParam_mul_le_of_mul_le ht0 h0 (by linarith) l)
  have h2t : (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ t ≤ x ^ t := by
    have hsplit : x ^ t = ((m : ℝ) + 1) ^ t / (2 : ℝ) ^ t := by
      dsimp only [x]; rw [Real.div_rpow (by positivity) zero_le_two]
    have h2le : (2 : ℝ) ^ t ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two ht1).trans_eq (Real.rpow_one 2)
    rw [hsplit, show (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ t = ((m : ℝ) + 1) ^ t / 2 by ring]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_pos_of_pos two_pos _) h2le
  have hcard : m + 1 - (m - d) = d + 1 := by dsimp only [d, x] at hdm ⊢; omega
  calc (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ t = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((m : ℝ) + 1) ^ t) := by ring
    _ ≤ (1 / 2 : ℝ) * x ^ t := by gcongr
    _ ≤ (1 / 2 : ℝ) * ((d : ℝ) + 1) := by linarith
    _ = ∑ _k ∈ Finset.Icc (m - d) m, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    _ ≤ ∑ k ∈ Finset.Icc (m - d) m, prodPi A t a k m := Finset.sum_le_sum fun k hk ↦
        prodPi_ge_half_of_sub_floor_le ht0 ht1 h0 h1 hm (Finset.mem_Icc.mp hk).1
    _ ≤ sumProdPi A t a m := by
        rw [sumProdPi_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
          fun k _ _ ↦ hpi_nn k

/-- Fixed-`a` lower bound on the variance sum for `0 ≤ A`, `0 ≤ t ≤ 1`, `A * a ≤ 1 / 2`. -/
theorem sum_stepParam_sq_prodPi_sq_ge_of_fixed {A t a : ℝ} (hA : 0 ≤ A) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (ha : 0 ≤ a) (h1 : A * a ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    A ^ 2 / 32 * ((m : ℝ) + 1) ^ (2 - t) ≤
      ∑ k ∈ Finset.range m,
        ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * (prodPi A t a (k + 1) m) ^ 2 := by
  let x : ℝ := ((m : ℝ) + 1) / 2
  let d : ℕ := Nat.floor (x ^ t)
  obtain ⟨_, _, _, hxtx, _, hdxt, hdm, _, hdh⟩ := fixed_half_floor_props hm ht0 ht1
  have hterm : ∀ k ∈ Finset.Ico (m - d) m,
      A ^ 2 / 4 * x ^ (2 - 2 * t) ≤
        ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * (prodPi A t a (k + 1) m) ^ 2 := fun k hk ↦ by
    have hkx : x ≤ (k : ℝ) + 1 := by
      have hk1 : ((m - d : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have hmd : ((m - d : ℕ) : ℝ) = (m : ℝ) - (d : ℝ) := Nat.cast_sub hdm
      have hd_le_x : (d : ℝ) ≤ x := hdxt.trans hxtx
      dsimp only [x] at hd_le_x ⊢; linarith
    have hpow_le := Real.rpow_le_rpow (by positivity) hkx (by linarith : 0 ≤ 2 - 2 * t)
    have hpi_ge := prodPi_ge_half_of_sub_floor_le ht0 ht1 (mul_nonneg hA ha) h1 hm
      ((Finset.mem_Ico.mp hk).1.trans (Nat.le_succ k))
    have hpi2 : (1 / 4 : ℝ) ≤ (prodPi A t a (k + 1) m) ^ 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
      exact pow_le_pow_left₀ (by norm_num) hpi_ge 2
    rw [stepParam_sq_mul_add_one_sq]
    calc A ^ 2 / 4 * x ^ (2 - 2 * t) = (A ^ 2 * x ^ (2 - 2 * t)) * (1 / 4) := by ring
      _ ≤ (A ^ 2 * ((k : ℝ) + 1) ^ (2 - 2 * t)) * (prodPi A t a (k + 1) m) ^ 2 := by gcongr
  have h2pow : ((m : ℝ) + 1) ^ (2 - t) / 4 ≤ x ^ (2 - t) := by
    have hsplit : x ^ (2 - t) = ((m : ℝ) + 1) ^ (2 - t) / (2 : ℝ) ^ (2 - t) := by
      dsimp only [x]; rw [Real.div_rpow (by positivity) zero_le_two]
    have h2le : (2 : ℝ) ^ (2 - t) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 2 - t ≤ 2)).trans_eq
        (by norm_num)
    rw [hsplit]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_pos_of_pos two_pos _) h2le
  have hx2 : x ^ t * x ^ (2 - 2 * t) = x ^ (2 - t) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hcard : m - (m - d) = d := by dsimp only [d, x] at hdm ⊢; omega
  calc A ^ 2 / 32 * ((m : ℝ) + 1) ^ (2 - t)
      = (A ^ 2 / 8) * (((m : ℝ) + 1) ^ (2 - t) / 4) := by ring
    _ ≤ (A ^ 2 / 8) * x ^ (2 - t) := by gcongr
    _ = (x ^ t / 2) * (A ^ 2 / 4 * x ^ (2 - 2 * t)) := by rw [← hx2]; ring
    _ ≤ (d : ℝ) * (A ^ 2 / 4 * x ^ (2 - 2 * t)) := by gcongr
    _ = ∑ _k ∈ Finset.Ico (m - d) m, (A ^ 2 / 4 * x ^ (2 - 2 * t)) := by
        rw [Finset.sum_const, Nat.card_Ico, hcard, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Ico (m - d) m,
          ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * (prodPi A t a (k + 1) m) ^ 2 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range m,
          ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * (prodPi A t a (k + 1) m) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ by positivity

/-- Telescoping identity `∑_{k=0}^{m-1} (μ_k a) Π_{k+1}^{m-1} = 1 - Π_0^{m-1}`. -/
theorem sum_stepParam_mul_prodPi_eq {A t a : ℝ} :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, (stepParam A t k * a) * prodPi A t a (k + 1) m =
      1 - prodPi A t a 0 m
  | 0 => by simp
  | m + 1 => by
      have ih := sum_stepParam_mul_prodPi_eq (A := A) (t := t) (a := a) m
      rw [Finset.sum_range_succ, prodPi_of_le A t a le_rfl, mul_one]
      have hterm : ∑ k ∈ Finset.range m, (stepParam A t k * a) * prodPi A t a (k + 1) (m + 1) =
          (1 - stepParam A t m * a) *
            ∑ k ∈ Finset.range m, (stepParam A t k * a) * prodPi A t a (k + 1) m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [prodPi_succ_right A t a (Finset.mem_range.mp hk)]; ring
      rw [hterm, ih, prodPi_succ_right A t a (Nat.zero_le m)]; ring

/-- Small-eigenvalue variance sum bound `≤ A^2 * (m + 1)^(3 - 2*t)`. -/
theorem sum_stepParam_sq_prodPi_le_small {A t a : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m ≤
      A ^ 2 * ((m : ℝ) + 1) ^ (3 - 2 * t) := by
  have hAa : A * a ≤ 1 := (mul_le_mul_of_nonneg_right hA1 ha0).trans (by linarith)
  have hterm : ∀ k ∈ Finset.range m,
      ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m ≤
        A ^ 2 * ((m : ℝ) + 1) ^ (2 - 2 * t) := fun k hk ↦ by
    have hpow_le : ((k : ℝ) + 1) ^ (2 - 2 * t) ≤ ((m : ℝ) + 1) ^ (2 - 2 * t) :=
      Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Finset.mem_range.mp hk).le 1) (by linarith)
    have hpi_le := prodPi_le_one hA0 ht0 ha0 hAa (k + 1) m
    calc ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m
        ≤ ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * 1 := by gcongr
      _ = A ^ 2 * ((k : ℝ) + 1) ^ (2 - 2 * t) := by rw [mul_one, stepParam_sq_mul_add_one_sq]
      _ ≤ A ^ 2 * ((m : ℝ) + 1) ^ (2 - 2 * t) := by gcongr
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m
      ≤ ∑ _k ∈ Finset.range m, A ^ 2 * ((m : ℝ) + 1) ^ (2 - 2 * t) := Finset.sum_le_sum hterm
    _ = (m : ℝ) * (A ^ 2 * ((m : ℝ) + 1) ^ (2 - 2 * t)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) * (A ^ 2 * ((m : ℝ) + 1) ^ (2 - 2 * t)) := by gcongr; linarith
    _ = A ^ 2 * ((m : ℝ) + 1) ^ (3 - 2 * t) := by
        rw [mul_left_comm, ← Real.rpow_one_add' hm_pos.le (by linarith : (1 : ℝ) + (2 - 2 * t) ≠ 0)]
        ring_nf

/-- Large-eigenvalue variance sum bound `≤ A * a⁻¹ * (m + 1)^(2 - t)`. -/
theorem sum_stepParam_sq_prodPi_le_large {A t a : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (ha0 : 0 < a) (ha1 : a ≤ 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m ≤
      A * a⁻¹ * ((m : ℝ) + 1) ^ (2 - t) := by
  have hAa : A * a ≤ 1 := (mul_le_mul_of_nonneg_right hA1 ha0.le).trans (by linarith)
  have hterm : ∀ k ∈ Finset.range m,
      ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m ≤
        A * a⁻¹ * ((m : ℝ) + 1) ^ (2 - t) * ((stepParam A t k * a) * prodPi A t a (k + 1) m) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow_le : ((k : ℝ) + 1) ^ (2 - t) ≤ ((m : ℝ) + 1) ^ (2 - t) :=
      Real.rpow_le_rpow hk_pos.le
        (by exact_mod_cast Nat.add_le_add_right (Finset.mem_range.mp hk).le 1) (by linarith)
    have hpi_nn : 0 ≤ prodPi A t a (k + 1) m := prodPi_nonneg hA0 ht0 ha0.le hAa (k + 1) m
    have hs_nn : 0 ≤ stepParam A t k := by rw [stepParam_apply]; positivity
    have hid : ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 =
        A * ((k : ℝ) + 1) ^ (2 - t) * stepParam A t k := by
      rw [stepParam_apply, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
        ← Real.rpow_two ((k : ℝ) + 1)]
      calc ((k : ℝ) + 1) ^ (2 : ℝ) * (A * ((k : ℝ) + 1) ^ (-t)) ^ 2
          = A * (((k : ℝ) + 1) ^ (2 : ℝ) * ((k : ℝ) + 1) ^ (-t)) * (A * ((k : ℝ) + 1) ^ (-t)) := by
            ring
        _ = A * ((k : ℝ) + 1) ^ (2 - t) * (A * ((k : ℝ) + 1) ^ (-t)) := by
            rw [← Real.rpow_add hk_pos, ← sub_eq_add_neg]
    have ha_ne : a ≠ 0 := ha0.ne'
    calc ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m
        = A * ((k : ℝ) + 1) ^ (2 - t) * stepParam A t k * prodPi A t a (k + 1) m := by rw [hid]
      _ ≤ A * ((m : ℝ) + 1) ^ (2 - t) * stepParam A t k * prodPi A t a (k + 1) m := by gcongr
      _ = A * a⁻¹ * ((m : ℝ) + 1) ^ (2 - t) * ((stepParam A t k * a) * prodPi A t a (k + 1) m) := by
          field_simp [ha_ne]
  have h1_le : 1 - prodPi A t a 0 m ≤ 1 := sub_le_self _ (prodPi_nonneg hA0 ht0 ha0.le hAa 0 m)
  calc ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t a (k + 1) m
      ≤ ∑ k ∈ Finset.range m,
          A * a⁻¹ * ((m : ℝ) + 1) ^ (2 - t) * ((stepParam A t k * a) * prodPi A t a (k + 1) m) :=
        Finset.sum_le_sum hterm
    _ = A * a⁻¹ * ((m : ℝ) + 1) ^ (2 - t) * (1 - prodPi A t a 0 m) := by
        rw [← Finset.mul_sum, sum_stepParam_mul_prodPi_eq]
    _ ≤ A * a⁻¹ * ((m : ℝ) + 1) ^ (2 - t) * 1 := by gcongr
    _ = A * a⁻¹ * ((m : ℝ) + 1) ^ (2 - t) := mul_one _

end ProdPiBounds

end Papers.arxiv_2309_07779
