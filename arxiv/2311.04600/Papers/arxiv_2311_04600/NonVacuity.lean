module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Behmandpoor, Mark Eisen, Panagiotis
   Patrinos, Marc Moonen, "A Deep Learning Based Resource Allocator for Communication Networks
   with Dynamic User Utility Demands", arXiv:2311.04600 (v3), https://arxiv.org/abs/2311.04600,
   DOI: https://doi.org/10.1109/TWC.2025.3592774. Original paper copyright (c) 2025 IEEE / the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04600.Convergence
public import Papers.arxiv_2311_04600.WassersteinLipschitz

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Joint Non-Vacuity Witnesses for ALCOR (arXiv:2311.04600)

This module proves joint non-vacuity of the main assumptions and convergence theorem under
standard Lean axioms:

* `wireless_N2_nonvacuity`: `N = 2` interference channel with `shannonDataRate` and nonzero
  cross-channel gains verifying Assumption `ass:utility`, Lemma `lem:sufficientAss`
  (`timeSharingOp_one_lipschitzOn` and `timeSharingOp_clamped_lipschitz`), and feasibility
  `0 ∈ inclusionOp ... 0`.
* `stochastic_nonmonotone_N2_nonvacuity`: `N = 2` non-monotone (`ρ = -1/20 < 0`), Lipschitz
  (`L_F = 1/25 > 0`), genuinely stochastic (`σ = 1 > 0`, minibatch `B = 2`) system verifying
  all hypotheses of `alcor_subsequential_convergence_minibatch` jointly on a concrete
  `256`-point probability space.
-/

open MeasureTheory
open scoped InnerProductSpace BigOperators MeasureTheory ENNReal

namespace Papers.arxiv_2311_04600

public section

/-! ### Joint Non-Vacuity Witness 1: `N = 2` Interference Channel with Shannon Data Rates -/

/-- Joint non-vacuity witness for the wireless system model (`eq:data_rate`, `eq:URA`), Assumption
`ass:utility`, Lemma `lem:sufficientAss` (`timeSharingOp_one_lipschitzOn` and
`timeSharingOp_clamped_lipschitz`), and feasibility `0 ∈ inclusionOp ... 0` on a `2`-user
interference channel with nonzero cross-channel gains. -/
theorem wireless_N2_nonvacuity :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![1, (1 / 2 : ℂ); (1 / 2 : ℂ), 1]
    let p : Fin 2 → ℝ := ![1, 1]
    let uMin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => (1 / 4 : ℝ))
    let expUtil : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun ξ => shannonDataRate 1 (activeChannel H ξ) p
    let β : ℝ := 2
    (∀ ξ, expUtil ξ = shannonDataRate 1 H (uraResource p ξ)) ∧
    (∀ ξ i, 0 ≤ expUtil ξ i) ∧
    (∀ ξ ξ', ‖expUtil ξ - expUtil ξ'‖ ≤ β * ‖usvVec ξ - usvVec ξ'‖) ∧
    (∀ lam ∈ nonnegOrthant 2, ∀ lam' ∈ nonnegOrthant 2,
      ‖timeSharingOp 1 uMin expUtil lam - timeSharingOp 1 uMin expUtil lam'‖ ≤
        (β * ((1 + Real.sqrt 2) * Real.sqrt 2)) * ‖lam - lam'‖) ∧
    (∀ lam lam',
      ‖timeSharingOp 1 uMin expUtil (posPart lam) -
          timeSharingOp 1 uMin expUtil (posPart lam')‖ ≤
        (β * ((1 + Real.sqrt 2) * Real.sqrt 2)) * ‖lam - lam'‖) ∧
    0 ∈ inclusionOp (timeSharingOp 1 uMin expUtil) 0 := by
  dsimp only
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![1, (1 / 2 : ℂ); (1 / 2 : ℂ), 1]
  let p : Fin 2 → ℝ := ![1, 1]
  let uMin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => (1 / 4 : ℝ))
  let expUtil : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun ξ => shannonDataRate 1 (activeChannel H ξ) p
  have hura : ∀ ξ, expUtil ξ = shannonDataRate 1 H (uraResource p ξ) :=
    fun ξ => shannonDataRate_activeChannel_eq_uraResource 1 H p ξ
  have hnonneg : ∀ ξ i, 0 ≤ expUtil ξ i := fun ξ i =>
    shannonDataRate_nonneg zero_lt_one (activeChannel H ξ) (fun j => by fin_cases j <;> simp [p]) i
  have hura_nn : ∀ ξ j, 0 ≤ uraResource p ξ j := fun ξ j => by
    rw [uraResource_apply]
    fin_cases j <;> cases ξ _ <;> simp [p]
  have hura_le : ∀ ξ j, uraResource p ξ j ≤ 1 := fun ξ j => by
    rw [uraResource_apply]
    fin_cases j <;> cases ξ _ <;> simp [p]
  have hle_one : ∀ ξ i, expUtil ξ i ≤ 1 := by
    intro ξ i
    rw [hura ξ, shannonDataRate_apply]
    have hden : 0 < (1 : ℝ) + ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * uraResource p ξ j := by
      have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * uraResource p ξ j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hura_nn ξ j)
      linarith
    have hnum : 0 ≤ ‖H i i‖ ^ 2 * uraResource p ξ i :=
      mul_nonneg (sq_nonneg _) (hura_nn ξ i)
    refine (Real.logb_le_logb one_lt_two
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hnum hden.le))
      zero_lt_two).mpr ?_ |>.trans_eq (Real.logb_self_eq_one one_lt_two)
    have hHii : ‖H i i‖ ^ 2 = 1 := by fin_cases i <;> simp [H]
    have hnum_le : ‖H i i‖ ^ 2 * uraResource p ξ i ≤ 1 := by
      rw [hHii, one_mul]; exact hura_le ξ i
    have hden_ge : 1 ≤ (1 : ℝ) + ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * uraResource p ξ j := by
      have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * uraResource p ξ j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hura_nn ξ j)
      linarith
    have hdiv : (‖H i i‖ ^ 2 * uraResource p ξ i) /
        (1 + ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * uraResource p ξ j) ≤ 1 := by
      rw [div_le_one hden]
      exact hnum_le.trans hden_ge
    linarith
  have hUtil : ∀ ξ ξ', ‖expUtil ξ - expUtil ξ'‖ ≤ 2 * ‖usvVec ξ - usvVec ξ'‖ := by
    intro ξ ξ'
    by_cases hEq : ξ = ξ'
    · subst hEq; simp
    · have hex : ∃ i, ξ i ≠ ξ' i := by
        by_contra h
        push Not at h
        exact hEq (funext h)
      rcases hex with ⟨i₀, hi₀⟩
      have husv_ge : 1 ≤ ‖usvVec ξ - usvVec ξ'‖ := by
        have hsq : 1 ≤ ‖usvVec ξ - usvVec ξ'‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          refine (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i₀)).trans' ?_
          simp only [PiLp.sub_apply, usvVec_apply]
          cases h1 : ξ i₀ <;> cases h2 : ξ' i₀
          · exact absurd (h1.trans h2.symm) hi₀
          · norm_num
          · norm_num
          · exact absurd (h1.trans h2.symm) hi₀
        nlinarith [norm_nonneg (usvVec ξ - usvVec ξ')]
      have hexp_le : ‖expUtil ξ - expUtil ξ'‖ ≤ 2 := by
        have hsq : ‖expUtil ξ - expUtil ξ'‖ ^ 2 ≤ 4 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply]
          have hc : ∀ i : Fin 2, (expUtil ξ i - expUtil ξ' i) ^ 2 ≤ 1 := fun i => by
            have h1 := hnonneg ξ i; have h2 := hle_one ξ i
            have h3 := hnonneg ξ' i; have h4 := hle_one ξ' i
            nlinarith
          linarith [hc 0, hc 1]
        nlinarith [norm_nonneg (expUtil ξ - expUtil ξ')]
      exact hexp_le.trans (by linarith)
  have hfeas : 0 ∈ inclusionOp (timeSharingOp 1 uMin expUtil) 0 := by
    rw [zero_mem_inclusionOp_iff]
    refine ⟨fun _ => le_rfl, fun i => ?_, fun _ => by simp⟩
    rw [timeSharingOp_def, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have hkap : ∀ ξ : Fin 2 → Bool,
        bernoulliWeight (kappaMap 1 (0 : EuclideanSpace ℝ (Fin 2))) ξ =
          if ξ = fun _ => true then 1 else 0 := by
      intro ξ
      rw [bernoulliWeight_def, Fin.prod_univ_two]
      have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun l : Fin 2 => (1 : ℝ) + (0 : EuclideanSpace ℝ (Fin 2)) l) = 1 := by
        refine le_antisymm (Finset.sup'_le _ _ fun _ _ => by simp) ?_
        simpa only [PiLp.zero_apply, add_zero] using
          Finset.le_sup' (fun l : Fin 2 => (1 : ℝ) + (0 : EuclideanSpace ℝ (Fin 2)) l)
            (Finset.mem_univ (0 : Fin 2))
      have hhalf : ∀ j : Fin 2, kappaMap 1 (0 : EuclideanSpace ℝ (Fin 2)) j = 1 := by
        intro j
        rw [kappaMap_apply, hsup]
        simp
      have hiff : ξ = (fun _ => true) ↔ ξ 0 = true ∧ ξ 1 = true := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · rintro ⟨h0, h1⟩; funext j; fin_cases j <;> assumption
      rw [hhalf 0, hhalf 1]
      cases h0 : ξ 0 <;> cases h1 : ξ 1 <;> simp [hiff, h0, h1]
    let ξ₁ : Fin 2 → Bool := fun _ => true
    have hξ₁_val : (1 / 4 : ℝ) ≤ expUtil ξ₁ i := by
      rw [hura ξ₁, shannonDataRate_apply]
      have hnum : ‖H i i‖ ^ 2 * uraResource p ξ₁ i = 1 := by
        rw [uraResource_apply]
        fin_cases i <;> simp [H, p, ξ₁]
      have hden_sum : ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * uraResource p ξ₁ j = 1 / 4 := by
        have hsum_er : ∀ j ∈ Finset.univ.erase i,
            ‖H i j‖ ^ 2 * uraResource p ξ₁ j = (1 / 4 : ℝ) := by
          intro j hj
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          rw [uraResource_apply]
          fin_cases i <;> fin_cases j <;> simp_all [H, p, ξ₁] <;> norm_num
        rw [Finset.sum_congr rfl hsum_er, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        norm_num
      rw [hnum, hden_sum]
      norm_num
      rw [Real.le_logb_iff_rpow_le one_lt_two (by norm_num)]
      have hlt : (2 : ℝ) ^ (1 / 4 : ℝ) < 9 / 5 := by
        refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact hlt.le
    have hsum_ge :
        (1 / 4 : ℝ) ≤
          ∑ ξ : Fin 2 → Bool, (bernoulliWeight (kappaMap 1 0) ξ • expUtil ξ).ofLp i := by
      calc (1 / 4 : ℝ) ≤ (bernoulliWeight (kappaMap 1 0) ξ₁ • expUtil ξ₁).ofLp i := by
            rw [PiLp.smul_apply, smul_eq_mul, hkap ξ₁, ite_eq_left rfl, one_mul]
            exact hξ₁_val
        _ ≤ ∑ ξ : Fin 2 → Bool, (bernoulliWeight (kappaMap 1 0) ξ • expUtil ξ).ofLp i :=
            Finset.single_le_sum
              (f := fun ξ => (bernoulliWeight (kappaMap 1 0) ξ • expUtil ξ).ofLp i)
              (fun ξ _ => by
                simp only [PiLp.smul_apply, smul_eq_mul]
                exact mul_nonneg (bernoulliWeight_nonneg (kappaMap_mem_Icc one_pos
                  (zero_mem_nonnegOrthant 2)) ξ) (hnonneg ξ i))
              (Finset.mem_univ ξ₁)
    have hu : uMin.ofLp i = 1 / 4 := by simp [uMin]
    rw [hu, sub_nonpos]
    exact hsum_ge
  exact ⟨hura, hnonneg, hUtil,
    fun lam hlam lam' hlam' => timeSharingOp_one_lipschitzOn (by norm_num) uMin expUtil hUtil
      hlam hlam',
    fun lam lam' => by
      simpa only [div_one, Nat.cast_ofNat] using
        timeSharingOp_clamped_lipschitz one_pos (by norm_num) uMin expUtil hUtil lam lam',
    hfeas⟩

/-! ### Joint Non-Vacuity Witness 2: Stochastic Non-Monotone `N = 2` Convergence -/

private noncomputable def nonmonoEps : ℝ := 1 / 200000
private def nonmonoB : ℝ := 2000

private noncomputable def nonmonoM0 (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => if i = 0 then nonmonoEps * (-y 0 - nonmonoB * y 1)
    else nonmonoEps * (nonmonoB * y 0 - y 1))

private noncomputable def nonmonoM1 (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => nonmonoEps * y i)

private noncomputable def nonmonoBlend (r : ℝ) : ℝ := min 1 (max 0 ((r - 1) / 2))

private noncomputable def nonmonoG (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  nonmonoM0 y + nonmonoBlend ‖y‖ • (nonmonoM1 y - nonmonoM0 y)

private noncomputable def nonmonoF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -nonmonoG (x - WithLp.toLp 2 (fun _ => (4 : ℝ)))

private lemma nonmonoM0_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    nonmonoM0 u - nonmonoM0 v = nonmonoM0 (u - v) := by
  ext i; fin_cases i <;> simp [nonmonoM0] <;> ring

private lemma nonmonoM1_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    nonmonoM1 u - nonmonoM1 v = nonmonoM1 (u - v) := by
  ext i; fin_cases i <;> simp [nonmonoM1] <;> ring

private lemma nonmonoM0_norm_le (z : EuclideanSpace ℝ (Fin 2)) :
    ‖nonmonoM0 z‖ ≤ (2001 * nonmonoEps) * ‖z‖ := by
  have hsq : ‖nonmonoM0 z‖ ^ 2 ≤ ((2001 * nonmonoEps) * ‖z‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, nonmonoM0, Fin.isValue, ↓reduceIte, one_ne_zero]
    have hid : (nonmonoEps * (-z 0 - nonmonoB * z 1)) ^ 2 +
        (nonmonoEps * (nonmonoB * z 0 - z 1)) ^ 2 =
        nonmonoEps ^ 2 * (1 + nonmonoB ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by ring
    rw [hid]
    have hcoeff : nonmonoEps ^ 2 * (1 + nonmonoB ^ 2) ≤ (2001 * nonmonoEps) ^ 2 := by
      simp only [nonmonoEps, nonmonoB]; norm_num
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  nlinarith [norm_nonneg (nonmonoM0 z), mul_nonneg (by simp [nonmonoEps] :
    0 ≤ 2001 * nonmonoEps) (norm_nonneg z)]

private lemma nonmonoM1_sub_M0_norm_le (z : EuclideanSpace ℝ (Fin 2)) :
    ‖nonmonoM1 z - nonmonoM0 z‖ ≤ (2001 * nonmonoEps) * ‖z‖ := by
  have hsq : ‖nonmonoM1 z - nonmonoM0 z‖ ^ 2 ≤ ((2001 * nonmonoEps) * ‖z‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, nonmonoM1, nonmonoM0,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    have hid : (nonmonoEps * z 0 - nonmonoEps * (-z 0 - nonmonoB * z 1)) ^ 2 +
        (nonmonoEps * z 1 - nonmonoEps * (nonmonoB * z 0 - z 1)) ^ 2 =
        nonmonoEps ^ 2 * (4 + nonmonoB ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by ring
    rw [hid]
    have hcoeff : nonmonoEps ^ 2 * (4 + nonmonoB ^ 2) ≤ (2001 * nonmonoEps) ^ 2 := by
      simp only [nonmonoEps, nonmonoB]; norm_num
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  nlinarith [norm_nonneg (nonmonoM1 z - nonmonoM0 z), mul_nonneg (by simp [nonmonoEps] :
    0 ≤ 2001 * nonmonoEps) (norm_nonneg z)]

private lemma nonmonoF_lipschitz (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖nonmonoF x - nonmonoF y‖ ≤ (1 / 25 : ℝ) * ‖x - y‖ := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => (4 : ℝ))
  have hG_symm : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ ‖v‖ →
      ‖nonmonoG u - nonmonoG v‖ ≤ (1 / 25 : ℝ) * ‖u - v‖ := by
    intro u v huv
    by_cases hu3 : 3 ≤ ‖u‖
    · have hv3 : 3 ≤ ‖v‖ := hu3.trans huv
      have hbu : nonmonoBlend ‖u‖ = 1 := min_eq_left (le_max_of_le_right (by linarith))
      have hbv : nonmonoBlend ‖v‖ = 1 := min_eq_left (le_max_of_le_right (by linarith))
      have heq : nonmonoG u - nonmonoG v = nonmonoM1 (u - v) := by
        simp only [nonmonoG, hbu, hbv, one_smul]
        rw [← nonmonoM1_sub u v]
        abel
      rw [heq]
      have hM1 : ‖nonmonoM1 (u - v)‖ ≤ nonmonoEps * ‖u - v‖ := by
        have hsq : ‖nonmonoM1 (u - v)‖ ^ 2 ≤ (nonmonoEps * ‖u - v‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          simp only [Fin.sum_univ_two, nonmonoM1]
          nlinarith
        nlinarith [norm_nonneg (nonmonoM1 (u - v)),
          mul_nonneg (by simp [nonmonoEps] : 0 ≤ nonmonoEps) (norm_nonneg (u - v))]
      exact hM1.trans (mul_le_mul_of_nonneg_right (by simp [nonmonoEps]; norm_num) (norm_nonneg _))
    · have hu_lt : ‖u‖ ≤ 3 := le_of_not_ge hu3
      have hsplit : nonmonoG u - nonmonoG v = nonmonoM0 (u - v) +
          (nonmonoBlend ‖u‖ - nonmonoBlend ‖v‖) • (nonmonoM1 u - nonmonoM0 u) +
          nonmonoBlend ‖v‖ • (nonmonoM1 (u - v) - nonmonoM0 (u - v)) := by
        simp only [nonmonoG]
        rw [← nonmonoM0_sub u v, ← nonmonoM1_sub u v]
        ext i
        fin_cases i <;>
          simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      have hblend_lip : |nonmonoBlend ‖u‖ - nonmonoBlend ‖v‖| ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
        have hmax0 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
          rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
            simp only [max_eq_right, max_eq_left, ha, hb] <;>
            rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
        have hmin1 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
          rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
            simp only [min_eq_left, min_eq_right, ha, hb] <;>
            rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
        have h1 : |nonmonoBlend ‖u‖ - nonmonoBlend ‖v‖| ≤ |(‖u‖ - ‖v‖) / 2| := by
          dsimp only [nonmonoBlend]
          have hsub : ((‖u‖ - 1) / 2 - (‖v‖ - 1) / 2) = (‖u‖ - ‖v‖) / 2 := by ring
          exact (hmin1 _ _).trans ((hmax0 _ _).trans_eq (by rw [hsub]))
        have h2 : |(‖u‖ - ‖v‖) / 2| = (1 / 2 : ℝ) * |‖u‖ - ‖v‖| := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (by norm_num))
      have hbv_abs : |nonmonoBlend ‖v‖| ≤ 1 := by
        rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
        exact min_le_left _ _
      calc ‖nonmonoG u - nonmonoG v‖
          ≤ ‖nonmonoM0 (u - v)‖ +
              ‖(nonmonoBlend ‖u‖ - nonmonoBlend ‖v‖) • (nonmonoM1 u - nonmonoM0 u)‖ +
              ‖nonmonoBlend ‖v‖ • (nonmonoM1 (u - v) - nonmonoM0 (u - v))‖ := by
            rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (2001 * nonmonoEps) * ‖u - v‖ +
              ((1 / 2 : ℝ) * ‖u - v‖) * ((2001 * nonmonoEps) * 3) +
              1 * ((2001 * nonmonoEps) * ‖u - v‖) := by
            gcongr
            · exact nonmonoM0_norm_le (u - v)
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul hblend_lip ((nonmonoM1_sub_M0_norm_le u).trans
                (mul_le_mul_of_nonneg_left hu_lt (by simp [nonmonoEps])))
                (norm_nonneg _) (by positivity)
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul hbv_abs (nonmonoM1_sub_M0_norm_le (u - v)) (norm_nonneg _)
                zero_le_one
        _ ≤ (1 / 25 : ℝ) * ‖u - v‖ := by
            have hcoef : 2001 * nonmonoEps + (1 / 2 : ℝ) * (2001 * nonmonoEps * 3) +
                1 * (2001 * nonmonoEps) ≤ 1 / 25 := by
              simp only [nonmonoEps]; norm_num
            nlinarith [norm_nonneg (u - v)]
  have heq : nonmonoF x - nonmonoF y = -(nonmonoG (x - z₀) - nonmonoG (y - z₀)) := by
    simp only [nonmonoF, z₀]; abel
  have hsub : (x - z₀) - (y - z₀) = x - y := by abel
  rw [heq, norm_neg]
  rcases le_total ‖x - z₀‖ ‖y - z₀‖ with hle | hge
  · simpa [hsub] using hG_symm (x - z₀) (y - z₀) hle
  · simpa [norm_sub_rev, hsub] using hG_symm (y - z₀) (x - z₀) hge

private lemma nonmonoF_wmvi :
    SatisfiesWMVI (inclusionOp nonmonoF) {WithLp.toLp 2 (fun _ => (4 : ℝ))} (-(1 / 20)) := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => (4 : ℝ))
  rw [satisfiesWMVI_iff]
  refine ⟨Set.singleton_nonempty z₀, fun x hx => ?_, fun z hz x v hv => ?_⟩
  · simp only [Set.mem_singleton_iff] at hx
    subst hx
    rw [MonotoneOperator.mem_zeroSet_iff, zero_mem_inclusionOp_iff]
    have hFz : nonmonoF z₀ = 0 := by
      ext i; fin_cases i <;> simp [nonmonoF, nonmonoG, nonmonoM0, nonmonoM1, z₀]
    exact ⟨fun _ => by simp, fun i => by rw [hFz]; simp, fun i => by rw [hFz]; simp⟩
  · simp only [Set.mem_singleton_iff] at hz
    subst hz
    rcases mem_inclusionOp_iff.mp hv with ⟨a, ha, rfl⟩
    by_cases h3 : 3 ≤ ‖x - z₀‖
    · have hb : nonmonoBlend ‖x - z₀‖ = 1 := min_eq_left (le_max_of_le_right (by linarith))
      have hGeq : -nonmonoF x = nonmonoEps • (x - z₀) := by
        rw [show -nonmonoF x = nonmonoG (x - z₀) by simp [nonmonoF, z₀], nonmonoG, hb, one_smul]
        ext i; fin_cases i <;> simp [nonmonoM1, z₀]
      have ha0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.normalCone (nonnegOrthant 2) z₀ :=
        Optimization.zero_mem_normalCone (mem_nonnegOrthant_iff.mpr fun _ => by simp [z₀])
      have hmono_a : 0 ≤ ⟪a, x - z₀⟫_ℝ := by
        rw [real_inner_comm]
        simpa [sub_zero] using orthantNormalCone_monotone 2 ha ha0
      have hinner : 0 ≤ ⟪-nonmonoF x + a, x - z₀⟫_ℝ := by
        rw [inner_add_left, hGeq, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have heps : (0 : ℝ) ≤ nonmonoEps := by simp [nonmonoEps]
        linarith [mul_nonneg heps (sq_nonneg ‖x - z₀‖)]
      have hrhs : -(1 / 20 : ℝ) * ‖-nonmonoF x + a‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
      exact hrhs.trans hinner
    · push Not at h3
      have ha_zero : a = 0 := by
        rcases mem_orthantNormalCone_iff.mp ha with ⟨_, _, hcomp⟩
        ext i
        have hi_lt : |x i - 4| < 3 := by
          have hsq : (x i - 4) ^ 2 ≤ ‖x - z₀‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            exact (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans'
              (by simp [z₀])
          have hsq9 : (x i - 4) ^ 2 < 9 := hsq.trans_lt (by nlinarith [norm_nonneg (x - z₀)])
          exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        have hxi_pos : 0 < x i := by linarith [(abs_lt.mp hi_lt).1]
        exact (mul_eq_zero.mp (hcomp i)).resolve_left hxi_pos.ne'
      rw [ha_zero, add_zero]
      set y := x - z₀
      set t := nonmonoBlend ‖y‖
      set p := nonmonoEps * (2 * t - 1)
      set q := (1 - t) * nonmonoB * nonmonoEps
      have hG_coord :
          (-nonmonoF x) 0 = p * y 0 - q * y 1 ∧ (-nonmonoF x) 1 = q * y 0 + p * y 1 := by
        simp only [nonmonoF, neg_neg, nonmonoG, nonmonoM0, nonmonoM1, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
          one_ne_zero]
        constructor <;> dsimp [p, q, y, t, z₀] <;> ring
      have hinner_eq : ⟪-nonmonoF x, y⟫_ℝ = p * ‖y‖ ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.real_norm_sq_eq]
        simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue]
        rw [hG_coord.1, hG_coord.2]
        ring
      have hnorm_eq : ‖-nonmonoF x‖ ^ 2 = (p ^ 2 + q ^ 2) * ‖y‖ ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hG_coord.1, hG_coord.2]
        ring
      have hquad : 0 ≤ p + (1 / 20 : ℝ) * (p ^ 2 + q ^ 2) := by
        have hq2 : (1 / 20 : ℝ) * q ^ 2 = nonmonoEps * (1 - t) ^ 2 := by
          dsimp [q]; simp only [nonmonoEps, nonmonoB]; ring
        have heps_pos : 0 ≤ nonmonoEps := by simp [nonmonoEps]
        have hlin : p + (1 / 20 : ℝ) * q ^ 2 = nonmonoEps * t ^ 2 := by
          rw [hq2]; dsimp [p]; ring
        linarith [mul_nonneg heps_pos (sq_nonneg t), sq_nonneg p]
      rw [hinner_eq, hnorm_eq]
      nlinarith [sq_nonneg ‖y‖]

private def stochPrefix (n : ℕ) (ω : Fin 2 → Fin 2 → Bool × Bool) :
    Fin 2 → Fin 2 → Bool × Bool :=
  fun k j =>
    (if 2 * (k : ℕ) + 1 ≤ n then (ω k j).1 else false,
     if 2 * (k : ℕ) + 2 ≤ n then (ω k j).2 else false)

private lemma stochPrefix_comp {m n : ℕ} (hmn : m ≤ n) (ω : Fin 2 → Fin 2 → Bool × Bool) :
    stochPrefix m (stochPrefix n ω) = stochPrefix m ω := by
  ext k j <;> simp only [stochPrefix] <;> split_ifs <;> first | rfl | omega

private noncomputable def stochNoiseVec (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => if i = 0 then (if b then 1 else -1) else 0)

private lemma stochNoiseVec_neg (b : Bool) : stochNoiseVec (!b) = -stochNoiseVec b := by
  ext i; fin_cases i <;> cases b <;> simp [stochNoiseVec]

private lemma stochNoiseVec_norm_sq (b : Bool) : ‖stochNoiseVec b‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  cases b <;> simp [stochNoiseVec]

private noncomputable def stochTraj (ω : Fin 2 → Fin 2 → Bool × Bool) :
    ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 => (0, 0, 0)
  | k + 1 =>
      let st := stochTraj ω k
      let barG_k := if hk : k < 2 then
        nonmonoF st.2.1 + ((2 : ℝ)⁻¹) • ∑ j : Fin 2, stochNoiseVec (ω ⟨k, hk⟩ j).1
        else 0
      let h_k := st.2.1 + (5 / 8 : ℝ) • barG_k +
        (1 - 1 / 100 : ℝ) • (st.2.2 - st.1 - (5 / 8 : ℝ) • barG_k)
      let lam_k := posPart h_k
      let G_k := if hk : k < 2 then
        nonmonoF lam_k + ((2 : ℝ)⁻¹) • ∑ j : Fin 2, stochNoiseVec (ω ⟨k, hk⟩ j).2
        else 0
      (st.2.1, st.2.1 - (1 / 100 : ℝ) • (h_k - lam_k - (5 / 8 : ℝ) • G_k), h_k)

private noncomputable def stochBarSamples (k : ℕ) (j : Fin 2)
    (ω : Fin 2 → Fin 2 → Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  if hk : k < 2 then nonmonoF (stochTraj ω k).2.1 + stochNoiseVec (ω ⟨k, hk⟩ j).1 else 0

private noncomputable def stochSamples (k : ℕ) (j : Fin 2)
    (ω : Fin 2 → Fin 2 → Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  if hk : k < 2 then
    let st := stochTraj ω k
    let barG_k := nonmonoF st.2.1 + ((2 : ℝ)⁻¹) • ∑ i : Fin 2, stochNoiseVec (ω ⟨k, hk⟩ i).1
    let h_k := st.2.1 + (5 / 8 : ℝ) • barG_k +
      (1 - 1 / 100 : ℝ) • (st.2.2 - st.1 - (5 / 8 : ℝ) • barG_k)
    nonmonoF (posPart h_k) + stochNoiseVec (ω ⟨k, hk⟩ j).2
  else 0

private lemma stochTraj_congr {k : ℕ} {ω₁ ω₂ : Fin 2 → Fin 2 → Bool × Bool}
    (h1 : ∀ m < k, ∀ (hm : m < 2) j, (ω₁ ⟨m, hm⟩ j).1 = (ω₂ ⟨m, hm⟩ j).1)
    (h2 : ∀ m < k, ∀ (hm : m < 2) j, (ω₁ ⟨m, hm⟩ j).2 = (ω₂ ⟨m, hm⟩ j).2) :
    stochTraj ω₁ k = stochTraj ω₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (fun m hm => h1 m (Nat.lt_succ_of_lt hm))
      (fun m hm => h2 m (Nat.lt_succ_of_lt hm))
    simp only [stochTraj]
    rw [hprev]
    by_cases hk : k < 2
    · have hb' : ∀ j, (ω₁ ⟨k, hk⟩ j).1 = (ω₂ ⟨k, hk⟩ j).1 := h1 k (Nat.lt_succ_self k) hk
      have hs' : ∀ j, (ω₁ ⟨k, hk⟩ j).2 = (ω₂ ⟨k, hk⟩ j).2 := h2 k (Nat.lt_succ_self k) hk
      simp only [hk, ↓reduceDIte, hb', hs']
    · simp only [hk, ↓reduceDIte]

private lemma stochTraj_prefix_eq (k : ℕ) (ω : Fin 2 → Fin 2 → Bool × Bool) :
    stochTraj (stochPrefix (2 * k) ω) k = stochTraj ω k := by
  refine stochTraj_congr (fun m hm hmlt j => ?_) (fun m hm hmlt j => ?_)
  · simp [stochPrefix, show 2 * m + 1 ≤ 2 * k by omega]
  · simp [stochPrefix, show 2 * m + 2 ≤ 2 * k by omega]

private lemma stochTraj_prefix_odd_eq (k : ℕ) (ω : Fin 2 → Fin 2 → Bool × Bool) :
    stochTraj (stochPrefix (2 * k + 1) ω) k = stochTraj ω k := by
  refine stochTraj_congr (fun m hm hmlt j => ?_) (fun m hm hmlt j => ?_)
  · simp [stochPrefix, show 2 * m + 1 ≤ 2 * k + 1 by omega]
  · simp [stochPrefix, show 2 * m + 2 ≤ 2 * k + 1 by omega]

private lemma stochBarSamples_prefix_eq (k : ℕ) (j : Fin 2)
    (ω : Fin 2 → Fin 2 → Bool × Bool) :
    stochBarSamples k j (stochPrefix (2 * k + 1) ω) = stochBarSamples k j ω := by
  simp only [stochBarSamples]
  split_ifs with hk
  · rw [stochTraj_prefix_odd_eq]
    simp [stochPrefix]
  · rfl

private lemma stochSamples_prefix_eq (k : ℕ) (j : Fin 2)
    (ω : Fin 2 → Fin 2 → Bool × Bool) :
    stochSamples k j (stochPrefix (2 * k + 2) ω) = stochSamples k j ω := by
  simp only [stochSamples]
  split_ifs with hk
  · have htraj : stochTraj (stochPrefix (2 * k + 2) ω) k = stochTraj ω k := by
      refine stochTraj_congr (fun m hm hmlt i => ?_) (fun m hm hmlt i => ?_)
      · simp [stochPrefix, show 2 * m + 1 ≤ 2 * k + 2 by omega]
      · simp [stochPrefix, show 2 * m + 2 ≤ 2 * k + 2 by omega]
    rw [htraj]
    simp [stochPrefix, show 2 * (k : ℕ) + 1 ≤ 2 * k + 2 by omega]
  · rfl

private lemma stoch_alcor_eq (ω : Fin 2 → Fin 2 → Bool × Bool) (k : ℕ) :
    alcorBarLamPrev (fun _ => 1 / 100) (5 / 8)
        (fun m ω' => sampleAvgF fun j => stochBarSamples m j ω')
        (fun m ω' => sampleAvgF fun j => stochSamples m j ω')
        (fun _ => 0) (fun _ => 0) k ω = (stochTraj ω k).1 ∧
    alcorBarLam (fun _ => 1 / 100) (5 / 8)
        (fun m ω' => sampleAvgF fun j => stochBarSamples m j ω')
        (fun m ω' => sampleAvgF fun j => stochSamples m j ω')
        (fun _ => 0) (fun _ => 0) k ω = (stochTraj ω k).2.1 ∧
    alcorHPrev (fun _ => 1 / 100) (5 / 8)
        (fun m ω' => sampleAvgF fun j => stochBarSamples m j ω')
        (fun m ω' => sampleAvgF fun j => stochSamples m j ω')
        (fun _ => 0) (fun _ => 0) k ω = (stochTraj ω k).2.2 := by
  induction k with
  | zero => simp [stochTraj]
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3⟩
    have hbarG :
        (sampleAvgF fun j => stochBarSamples k j ω) =
          if hk : k < 2 then nonmonoF (stochTraj ω k).2.1 +
            ((2 : ℝ)⁻¹) • ∑ j : Fin 2, stochNoiseVec (ω ⟨k, hk⟩ j).1 else 0 := by
      rw [sampleAvgF_def]
      split_ifs with hk
      · simp only [stochBarSamples, hk, ↓reduceDIte, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ 2]
        rw [smul_add, smul_smul]
        norm_num
      · simp [stochBarSamples, hk]
    have hH : alcorH (fun _ => 1 / 100) (5 / 8)
          (fun m ω' => sampleAvgF fun j => stochBarSamples m j ω')
          (fun m ω' => sampleAvgF fun j => stochSamples m j ω')
          (fun _ => 0) (fun _ => 0) k ω =
        (stochTraj ω k).2.1 + (5 / 8 : ℝ) • (if hk : k < 2 then nonmonoF (stochTraj ω k).2.1 +
          ((2 : ℝ)⁻¹) • ∑ j : Fin 2, stochNoiseVec (ω ⟨k, hk⟩ j).1 else 0) +
          (1 - 1 / 100 : ℝ) • ((stochTraj ω k).2.2 - (stochTraj ω k).1 -
            (5 / 8 : ℝ) • (if hk : k < 2 then nonmonoF (stochTraj ω k).2.1 +
              ((2 : ℝ)⁻¹) • ∑ j : Fin 2, stochNoiseVec (ω ⟨k, hk⟩ j).1 else 0)) := by
      rw [alcorH_eq, h1, h2, h3, hbarG]
    have hG :
        (sampleAvgF fun j => stochSamples k j ω) =
          if hk : k < 2 then
            let st := stochTraj ω k
            let barG_k := nonmonoF st.2.1 +
              ((2 : ℝ)⁻¹) • ∑ i : Fin 2, stochNoiseVec (ω ⟨k, hk⟩ i).1
            let h_k := st.2.1 + (5 / 8 : ℝ) • barG_k +
              (1 - 1 / 100 : ℝ) • (st.2.2 - st.1 - (5 / 8 : ℝ) • barG_k)
            nonmonoF (posPart h_k) + ((2 : ℝ)⁻¹) • ∑ j : Fin 2, stochNoiseVec (ω ⟨k, hk⟩ j).2
          else 0 := by
      rw [sampleAvgF_def]
      split_ifs with hk
      · simp only [stochSamples, hk, ↓reduceDIte, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ 2]
        rw [smul_add, smul_smul]
        norm_num
      · simp [stochSamples, hk]
    refine ⟨?_, ?_, ?_⟩
    · simpa [stochTraj] using h2
    · rw [alcorBarLam_succ, h2, alcorLam_eq, hH, hG]
      simp only [stochTraj]
      split_ifs with hk <;> simp
    · simpa [stochTraj] using hH

private lemma stoch_alcorLam_eq {k : ℕ} (hk : k < 2) (ω : Fin 2 → Fin 2 → Bool × Bool) :
    alcorLam (fun _ => 1 / 100) (5 / 8)
        (fun m ω' => sampleAvgF fun j => stochBarSamples m j ω')
        (fun m ω' => sampleAvgF fun j => stochSamples m j ω')
        (fun _ => 0) (fun _ => 0) k ω =
      posPart
        (let st := stochTraj ω k
        let barG_k := nonmonoF st.2.1 + ((2 : ℝ)⁻¹) • ∑ i : Fin 2, stochNoiseVec (ω ⟨k, hk⟩ i).1
        st.2.1 + (5 / 8 : ℝ) • barG_k +
          (1 - 1 / 100 : ℝ) • (st.2.2 - st.1 - (5 / 8 : ℝ) • barG_k)) := by
  have heq := stoch_alcor_eq ω k
  have hbarG :
      (sampleAvgF fun j => stochBarSamples k j ω) =
        nonmonoF (stochTraj ω k).2.1 +
          ((2 : ℝ)⁻¹) • ∑ j : Fin 2, stochNoiseVec (ω ⟨k, hk⟩ j).1 := by
    rw [sampleAvgF_def]
    simp only [stochBarSamples, hk, ↓reduceDIte, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ 2]
    rw [smul_add, smul_smul]
    norm_num
  rw [alcorLam_eq, alcorH_eq, heq.1, heq.2.1, heq.2.2, hbarG]

private lemma stoch_alcorLam_prefix_eq {k : ℕ} (hk : k < 2)
    (ω : Fin 2 → Fin 2 → Bool × Bool) :
    alcorLam (fun _ => 1 / 100) (5 / 8)
        (fun m ω' => sampleAvgF fun j => stochBarSamples m j ω')
        (fun m ω' => sampleAvgF fun j => stochSamples m j ω')
        (fun _ => 0) (fun _ => 0) k (stochPrefix (2 * k + 1) ω) =
      alcorLam (fun _ => 1 / 100) (5 / 8)
        (fun m ω' => sampleAvgF fun j => stochBarSamples m j ω')
        (fun m ω' => sampleAvgF fun j => stochSamples m j ω')
        (fun _ => 0) (fun _ => 0) k ω := by
  rw [stoch_alcorLam_eq hk, stoch_alcorLam_eq hk, stochTraj_prefix_odd_eq]
  simp [stochPrefix]

private noncomputable def stochP : Measure (Fin 2 → Fin 2 → Bool × Bool) :=
  Measure.sum fun ω => ((256 : ℝ≥0∞)⁻¹) • Measure.dirac ω

private lemma stochP_isProb : MeasureTheory.IsProbabilityMeasure stochP := by
  refine ⟨?_⟩
  rw [stochP, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hcard : (Finset.univ : Finset (Fin 2 → Fin 2 → Bool × Bool)).card = 256 := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    norm_num
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, hcard, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma stochP_real_singleton (ω : Fin 2 → Fin 2 → Bool × Bool) :
    stochP.real {ω} = (256 : ℝ)⁻¹ := by
  rw [MeasureTheory.measureReal_def, stochP, Measure.sum_apply _ (MeasurableSet.singleton ω),
    tsum_eq_single ω]
  · simp [ENNReal.toReal_inv]
  · intro x hx
    simp [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton ω),
      Set.indicator_singleton, hx.symm]

private lemma measurable_stochPrefix (n : ℕ) : Measurable (stochPrefix n) := by
  rw [measurable_pi_iff]; intro k
  rw [measurable_pi_iff]; intro j
  exact Measurable.prodMk
    (by split_ifs
        · exact measurable_fst.comp ((measurable_pi_apply j).comp (measurable_pi_apply k))
        · exact measurable_const)
    (by split_ifs
        · exact measurable_snd.comp ((measurable_pi_apply j).comp (measurable_pi_apply k))
        · exact measurable_const)

private lemma stronglyMeasurable_of_prefix {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E] {n : ℕ}
    {f : (Fin 2 → Fin 2 → Bool × Bool) → E} (hf : ∀ ω, f (stochPrefix n ω) = f ω) :
    StronglyMeasurable[MeasurableSpace.comap (stochPrefix n) inferInstance] f := by
  have heq : f = f ∘ stochPrefix n := funext fun ω => (hf ω).symm
  rw [heq]
  exact (measurable_of_finite f).stronglyMeasurable.comp_measurable
    (measurable_iff_comap_le.mpr le_rfl)

private lemma memLp_two_of_finite {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (f : (Fin 2 → Fin 2 → Bool × Bool) → E) :
    MeasureTheory.MemLp f 2 stochP := by
  have : MeasureTheory.IsProbabilityMeasure stochP := stochP_isProb
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun ω => ‖f ω‖)
  refine MeasureTheory.MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => ?_)
  exact Finset.le_sup' (fun ω => ‖f ω‖) (Finset.mem_univ ω)

private lemma setIntegral_stochP_eq_zero_of_invol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [BorelSpace E]
    {flip : (Fin 2 → Fin 2 → Bool × Bool) → (Fin 2 → Fin 2 → Bool × Bool)}
    (hinvol : Function.Involutive flip) {s : Set (Fin 2 → Fin 2 → Bool × Bool)}
    (hs : ∀ ω, ω ∈ s ↔ flip ω ∈ s)
    {f : (Fin 2 → Fin 2 → Bool × Bool) → E} (hf : ∀ ω, f (flip ω) = -f ω) :
    ∫ ω in s, f ω ∂stochP = 0 := by
  have : MeasureTheory.IsProbabilityMeasure stochP := stochP_isProb
  have hint : IntegrableOn f s stochP :=
    (memLp_two_of_finite f).integrable one_le_two |>.integrableOn
  rw [MeasureTheory.setIntegral_countable f (Set.to_countable s) hint]
  let e : ↥s ≃ ↥s :=
    { toFun := fun x => ⟨flip x.1, (hs x.1).mp x.2⟩
      invFun := fun x => ⟨flip x.1, (hs x.1).mp x.2⟩
      left_inv := fun x => Subtype.ext (hinvol x.1)
      right_inv := fun x => Subtype.ext (hinvol x.1) }
  have hneg :
      (∑' x : ↥s, stochP.real {(x : Fin 2 → Fin 2 → Bool × Bool)} • f x) =
        -(∑' x : ↥s, stochP.real {(x : Fin 2 → Fin 2 → Bool × Bool)} • f x) := by
    conv_lhs => rw [← e.tsum_eq (fun x : ↥s =>
      stochP.real {(x : Fin 2 → Fin 2 → Bool × Bool)} • f x)]
    rw [← tsum_neg]
    refine tsum_congr fun x => ?_
    simp only [e, Equiv.coe_fn_mk, stochP_real_singleton, hf, smul_neg]
  have h2 : (2 : ℝ) • ∑' x : ↥s, stochP.real {(x : Fin 2 → Fin 2 → Bool × Bool)} • f x = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private def flipBit1 (k j : Fin 2) (ω : Fin 2 → Fin 2 → Bool × Bool) :
    Fin 2 → Fin 2 → Bool × Bool :=
  fun k' j' => if k' = k ∧ j' = j then (!(ω k' j').1, (ω k' j').2) else ω k' j'

private def flipBit2 (k j : Fin 2) (ω : Fin 2 → Fin 2 → Bool × Bool) :
    Fin 2 → Fin 2 → Bool × Bool :=
  fun k' j' => if k' = k ∧ j' = j then ((ω k' j').1, !(ω k' j').2) else ω k' j'

private lemma flipBit1_invol (k j : Fin 2) : Function.Involutive (flipBit1 k j) := by
  intro ω; ext k' j'
  · by_cases h : k' = k ∧ j' = j <;> simp [flipBit1, h]
  · by_cases h : k' = k ∧ j' = j <;> simp [flipBit1, h]

private lemma flipBit2_invol (k j : Fin 2) : Function.Involutive (flipBit2 k j) := by
  intro ω; ext k' j'
  · by_cases h : k' = k ∧ j' = j <;> simp [flipBit2, h]
  · by_cases h : k' = k ∧ j' = j <;> simp [flipBit2, h]

private lemma stochPrefix_flipBit1 {k : ℕ} (hk : k < 2) (j : Fin 2)
    (ω : Fin 2 → Fin 2 → Bool × Bool) :
    stochPrefix (2 * k) (flipBit1 ⟨k, hk⟩ j ω) = stochPrefix (2 * k) ω := by
  ext k' j'
  · by_cases h : k' = ⟨k, hk⟩ ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      simp only [stochPrefix, flipBit1, and_self, ↓reduceIte,
        show ¬ (2 * k + 1 ≤ 2 * k) by omega]
    · simp [stochPrefix, flipBit1, h]
  · by_cases h : k' = ⟨k, hk⟩ ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      simp only [stochPrefix, flipBit1, and_self, ↓reduceIte,
        show ¬ (2 * k + 2 ≤ 2 * k) by omega]
    · simp [stochPrefix, flipBit1, h]

private lemma stochPrefix_flipBit2 {k : ℕ} (hk : k < 2) (j : Fin 2)
    (ω : Fin 2 → Fin 2 → Bool × Bool) :
    stochPrefix (2 * k + 1) (flipBit2 ⟨k, hk⟩ j ω) = stochPrefix (2 * k + 1) ω := by
  ext k' j'
  · by_cases h : k' = ⟨k, hk⟩ ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      simp only [stochPrefix, flipBit2, and_self, ↓reduceIte,
        show 2 * k + 1 ≤ 2 * k + 1 from le_rfl]
    · simp [stochPrefix, flipBit2, h]
  · by_cases h : k' = ⟨k, hk⟩ ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩
      simp only [stochPrefix, flipBit2, and_self, ↓reduceIte,
        show ¬ (2 * k + 2 ≤ 2 * k + 1) by omega]
    · simp [stochPrefix, flipBit2, h]

/-- Joint non-vacuity witness for `alcor_subsequential_convergence_minibatch` (`thm:conv`):
on `N = 2` with non-monotone `SatisfiesWMVI` (`ρ = -1/20 < 0`), `L_F = 1/25 > 0`, `γ = 5/8`,
`α = 1/100`, `B = 2`, and `σ = 1 > 0`, ALL hypotheses of
`alcor_subsequential_convergence_minibatch` hold jointly on a concrete `256`-point probability space
with strictly positive minibatch noise variance (`0 < ∫ ‖barSamples 0 j0 ω - F (...)‖² ∂P`). -/
theorem stochastic_nonmonotone_N2_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : MeasureTheory.IsProbabilityMeasure P)
      (ℱ : MeasureTheory.Filtration ℕ ‹_›)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Sstar : Set (EuclideanSpace ℝ (Fin 2))) (lamStar : EuclideanSpace ℝ (Fin 2))
      (α : ℕ → ℝ) (B : ℕ → ℕ) (K : ℕ) (αMax αBar γ L_F ρ σ : ℝ)
      (barSamples samples : ∀ k, Fin (B k) → Ω → EuclideanSpace ℝ (Fin 2))
      (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin 2)),
      L_F > 0 ∧ ρ < 0 ∧ σ > 0 ∧
      0 ≤ L_F ∧ 0 < γ ∧ γ * L_F < 1 ∧
      (∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖) ∧
      SatisfiesWMVI (inclusionOp F) Sstar ρ ∧ lamStar ∈ Sstar ∧
      (∀ k ∈ Finset.range (K + 1), 0 < α k) ∧
      (∀ k ∈ Finset.range (K + 1), α k < 1) ∧
      (∀ k ∈ Finset.range (K + 1), α k ≤ αMax) ∧ αMax < 1 ∧
      0 ≤ αBar ∧ (∀ k ∈ Finset.range K, α k / α (k + 1) ≤ αBar) ∧
      0 < alcorMuBar ρ γ αMax αBar L_F ∧
      (∀ k ∈ Finset.range (K + 1), 0 < B k) ∧
      StronglyMeasurable[ℱ 0] barLamInit ∧ MeasureTheory.MemLp barLamInit 2 P ∧
      StronglyMeasurable[ℱ 0] hInit ∧ MeasureTheory.MemLp hInit 2 P ∧
      (∀ k j, StronglyMeasurable[ℱ (2 * k + 1)] (barSamples k j)) ∧
      (∀ k j, MeasureTheory.MemLp (barSamples k j) 2 P) ∧
      (∀ k j, StronglyMeasurable[ℱ (2 * k + 2)] (samples k j)) ∧
      (∀ k j, MeasureTheory.MemLp (samples k j) 2 P) ∧
      (∀ k ∈ Finset.range (K + 1), ∀ j : Fin (B k),
        MeasureTheory.condExp (ℱ (2 * k)) P (barSamples k j) =ᵐ[P]
          fun ω => F (alcorBarLam α γ
            (fun k ω => sampleAvgF fun j => barSamples k j ω)
            (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)) ∧
      (∀ k ∈ Finset.range (K + 1), ∀ i j : Fin (B k), i ≠ j →
        ∫ ω, ⟪barSamples k i ω - F (alcorBarLam α γ
            (fun k ω => sampleAvgF fun j => barSamples k j ω)
            (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω),
          barSamples k j ω - F (alcorBarLam α γ
            (fun k ω => sampleAvgF fun j => barSamples k j ω)
            (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)⟫_ℝ ∂P = 0) ∧
      (∀ k ∈ Finset.range (K + 1), ∀ j : Fin (B k),
        ∫ ω, ‖barSamples k j ω - F (alcorBarLam α γ
            (fun k ω => sampleAvgF fun j => barSamples k j ω)
            (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)‖ ^ 2 ∂P ≤
          σ ^ 2) ∧
      (∀ k ∈ Finset.range (K + 1), ∀ j : Fin (B k),
        MeasureTheory.condExp (ℱ (2 * k + 1)) P (samples k j) =ᵐ[P]
          fun ω => F (alcorLam α γ
            (fun k ω => sampleAvgF fun j => barSamples k j ω)
            (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)) ∧
      (∀ k ∈ Finset.range (K + 1), ∀ i j : Fin (B k), i ≠ j →
        ∫ ω, ⟪samples k i ω - F (alcorLam α γ
            (fun k ω => sampleAvgF fun j => barSamples k j ω)
            (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω),
          samples k j ω - F (alcorLam α γ
            (fun k ω => sampleAvgF fun j => barSamples k j ω)
            (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)⟫_ℝ ∂P = 0) ∧
      (∀ k ∈ Finset.range (K + 1), ∀ j : Fin (B k),
        ∫ ω, ‖samples k j ω - F (alcorLam α γ
            (fun k ω => sampleAvgF fun j => barSamples k j ω)
            (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)‖ ^ 2 ∂P ≤
          σ ^ 2) ∧
      (∀ j0 : Fin (B 0),
        0 < ∫ ω, ‖barSamples 0 j0 ω - F (alcorBarLam α γ
          (fun k ω => sampleAvgF fun j => barSamples k j ω)
          (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit 0 ω)‖ ^ 2 ∂P) := by
  let Ω := Fin 2 → Fin 2 → Bool × Bool
  have : MeasureTheory.IsProbabilityMeasure stochP := stochP_isProb
  let ℱ : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun n => MeasurableSpace.comap (stochPrefix n) inferInstance
      mono' := fun m n hmn => by
        dsimp only
        rw [show stochPrefix m = stochPrefix m ∘ stochPrefix n from
          funext fun ω => (stochPrefix_comp hmn ω).symm]
        exact ((measurable_stochPrefix m).comp (measurable_iff_comap_le.mpr le_rfl)).comap_le
      le' := fun n => (measurable_stochPrefix n).comap_le }
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => (4 : ℝ))
  let α : ℕ → ℝ := fun _ => (1 / 100 : ℝ)
  let B : ℕ → ℕ := fun _ => 2
  let K : ℕ := 1
  let αMax : ℝ := 1 / 100
  let αBar : ℝ := 1
  let γ : ℝ := 5 / 8
  let L_F : ℝ := 1 / 25
  let ρ : ℝ := -(1 / 20)
  let σ : ℝ := 1
  let barSamples : ∀ k, Fin (B k) → Ω → EuclideanSpace ℝ (Fin 2) := fun k j ω =>
    stochBarSamples k j ω
  let samples : ∀ k, Fin (B k) → Ω → EuclideanSpace ℝ (Fin 2) := fun k j ω =>
    stochSamples k j ω
  let barLamInit : Ω → EuclideanSpace ℝ (Fin 2) := fun _ => 0
  let hInit : Ω → EuclideanSpace ℝ (Fin 2) := fun _ => 0
  refine ⟨Ω, inferInstance, stochP, stochP_isProb, ℱ, nonmonoF, {z₀}, z₀,
    α, B, K, αMax, αBar, γ, L_F, ρ, σ, barSamples, samples, barLamInit, hInit, ?_⟩
  have hMuBar : 0 < alcorMuBar ρ γ αMax αBar L_F := by
    rw [alcorMuBar_def, alcorA_def]
    have hsq : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    dsimp only [ρ, γ, αMax, αBar, L_F]
    rw [hsq]
    norm_num
  have hDiffBar : ∀ k (hk : k ∈ Finset.range (K + 1)) (j : Fin 2) ω,
      barSamples k j ω - nonmonoF (alcorBarLam α γ
        (fun m ω' => sampleAvgF fun i => barSamples m i ω')
        (fun m ω' => sampleAvgF fun i => samples m i ω') barLamInit hInit k ω) =
        stochNoiseVec (ω ⟨k, Finset.mem_range.mp hk⟩ j).1 := by
    intro k hk j ω
    have hk2 : k < 2 := Finset.mem_range.mp hk
    have hbl := (stoch_alcor_eq ω k).2.1
    change stochBarSamples k j ω - nonmonoF _ = _
    rw [hbl]
    simp [stochBarSamples, hk2]
  have hDiffLam : ∀ k (hk : k ∈ Finset.range (K + 1)) (j : Fin 2) ω,
      samples k j ω - nonmonoF (alcorLam α γ
        (fun m ω' => sampleAvgF fun i => barSamples m i ω')
        (fun m ω' => sampleAvgF fun i => samples m i ω') barLamInit hInit k ω) =
        stochNoiseVec (ω ⟨k, Finset.mem_range.mp hk⟩ j).2 := by
    intro k hk j ω
    have hk2 : k < 2 := Finset.mem_range.mp hk
    have hlam := stoch_alcorLam_eq hk2 ω
    change stochSamples k j ω - nonmonoF _ = _
    rw [hlam]
    simp [stochSamples, hk2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    nonmonoF_lipschitz, nonmonoF_wmvi, rfl, fun _ _ => by norm_num, fun _ _ => by norm_num,
    fun _ _ => le_rfl, by norm_num, zero_le_one, fun _ _ => by norm_num, hMuBar,
    fun _ _ => by norm_num, MeasureTheory.stronglyMeasurable_const, memLp_two_of_finite _,
    MeasureTheory.stronglyMeasurable_const, memLp_two_of_finite _,
    fun k j => stronglyMeasurable_of_prefix (stochBarSamples_prefix_eq k j),
    fun k j => memLp_two_of_finite _,
    fun k j => stronglyMeasurable_of_prefix (stochSamples_prefix_eq k j),
    fun k j => memLp_two_of_finite _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk j
    have hk2 : k < 2 := Finset.mem_range.mp hk
    let g : Ω → EuclideanSpace ℝ (Fin 2) := fun ω =>
      nonmonoF (alcorBarLam α γ
        (fun m ω' => sampleAvgF fun i => barSamples m i ω')
        (fun m ω' => sampleAvgF fun i => samples m i ω') barLamInit hInit k ω)
    have hg_prefix : ∀ ω, g (stochPrefix (2 * k) ω) = g ω := fun ω => by
      dsimp [g]
      change nonmonoF (alcorBarLam _ _ _ _ _ _ k (stochPrefix (2 * k) ω)) =
        nonmonoF (alcorBarLam _ _ _ _ _ _ k ω)
      rw [(stoch_alcor_eq (stochPrefix (2 * k) ω) k).2.1, (stoch_alcor_eq ω k).2.1,
        stochTraj_prefix_eq]
    have hg_m : StronglyMeasurable[ℱ (2 * k)] g := stronglyMeasurable_of_prefix hg_prefix
    refine MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le' (2 * k))
      ((memLp_two_of_finite (barSamples k j)).integrable one_le_two)
      (fun s _ _ => (memLp_two_of_finite g).integrable one_le_two |>.integrableOn)
      (fun s hs _ => ?_) hg_m.aestronglyMeasurable |>.symm
    rcases hs with ⟨t, _, rfl⟩
    have hs_inv : ∀ ω, ω ∈ stochPrefix (2 * k) ⁻¹' t ↔
        flipBit1 ⟨k, hk2⟩ j ω ∈ stochPrefix (2 * k) ⁻¹' t := fun ω => by
      simp only [Set.mem_preimage, stochPrefix_flipBit1 hk2 j]
    have hzero : ∫ ω in stochPrefix (2 * k) ⁻¹' t,
        (barSamples k j ω - g ω) ∂stochP = 0 := by
      have hdiff_eq : (fun ω => barSamples k j ω - g ω) =
          fun ω => stochNoiseVec (ω ⟨k, hk2⟩ j).1 := funext (hDiffBar k hk j)
      rw [hdiff_eq]
      refine setIntegral_stochP_eq_zero_of_invol (flipBit1_invol ⟨k, hk2⟩ j) hs_inv fun ω => ?_
      simp [flipBit1, stochNoiseVec_neg]
    have hint1 := (memLp_two_of_finite (barSamples k j)).integrable one_le_two |>.integrableOn
      (s := stochPrefix (2 * k) ⁻¹' t)
    have hint2 := (memLp_two_of_finite g).integrable one_le_two |>.integrableOn
      (s := stochPrefix (2 * k) ⁻¹' t)
    rw [MeasureTheory.integral_sub hint1 hint2, sub_eq_zero] at hzero
    exact hzero.symm
  · intro k hk i j hij
    have hk2 : k < 2 := Finset.mem_range.mp hk
    have heq : (fun ω => ⟪barSamples k i ω - nonmonoF (alcorBarLam α γ
          (fun m ω' => sampleAvgF fun l => barSamples m l ω')
          (fun m ω' => sampleAvgF fun l => samples m l ω') barLamInit hInit k ω),
        barSamples k j ω - nonmonoF (alcorBarLam α γ
          (fun m ω' => sampleAvgF fun l => barSamples m l ω')
          (fun m ω' => sampleAvgF fun l => samples m l ω') barLamInit hInit k ω)⟫_ℝ) =
        fun ω => ⟪stochNoiseVec (ω ⟨k, hk2⟩ i).1, stochNoiseVec (ω ⟨k, hk2⟩ j).1⟫_ℝ :=
      funext fun ω => by rw [hDiffBar k hk i ω, hDiffBar k hk j ω]
    rw [heq, ← MeasureTheory.setIntegral_univ]
    refine setIntegral_stochP_eq_zero_of_invol (flipBit1_invol ⟨k, hk2⟩ j)
      (fun _ => Iff.rfl) fun ω => ?_
    simp [flipBit1, hij, stochNoiseVec_neg, inner_neg_right]
  · intro k hk j
    have heq : (fun ω => ‖barSamples k j ω - nonmonoF (alcorBarLam α γ
          (fun m ω' => sampleAvgF fun l => barSamples m l ω')
          (fun m ω' => sampleAvgF fun l => samples m l ω') barLamInit hInit k ω)‖ ^ 2) =
        fun _ => (1 : ℝ) := funext fun ω => by
      rw [hDiffBar k hk j ω, stochNoiseVec_norm_sq]
    rw [heq, MeasureTheory.integral_const, MeasureTheory.probReal_univ]
    simp [σ]
  · intro k hk j
    have hk2 : k < 2 := Finset.mem_range.mp hk
    let g : Ω → EuclideanSpace ℝ (Fin 2) := fun ω =>
      nonmonoF (alcorLam α γ
        (fun m ω' => sampleAvgF fun i => barSamples m i ω')
        (fun m ω' => sampleAvgF fun i => samples m i ω') barLamInit hInit k ω)
    have hg_prefix : ∀ ω, g (stochPrefix (2 * k + 1) ω) = g ω := fun ω => by
      dsimp [g]
      change nonmonoF (alcorLam _ _ _ _ _ _ k (stochPrefix (2 * k + 1) ω)) =
        nonmonoF (alcorLam _ _ _ _ _ _ k ω)
      rw [stoch_alcorLam_prefix_eq hk2 ω]
    have hg_m : StronglyMeasurable[ℱ (2 * k + 1)] g := stronglyMeasurable_of_prefix hg_prefix
    refine MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le' (2 * k + 1))
      ((memLp_two_of_finite (samples k j)).integrable one_le_two)
      (fun s _ _ => (memLp_two_of_finite g).integrable one_le_two |>.integrableOn)
      (fun s hs _ => ?_) hg_m.aestronglyMeasurable |>.symm
    rcases hs with ⟨t, _, rfl⟩
    have hs_inv : ∀ ω, ω ∈ stochPrefix (2 * k + 1) ⁻¹' t ↔
        flipBit2 ⟨k, hk2⟩ j ω ∈ stochPrefix (2 * k + 1) ⁻¹' t := fun ω => by
      simp only [Set.mem_preimage, stochPrefix_flipBit2 hk2 j]
    have hzero : ∫ ω in stochPrefix (2 * k + 1) ⁻¹' t,
        (samples k j ω - g ω) ∂stochP = 0 := by
      have hdiff_eq : (fun ω => samples k j ω - g ω) =
          fun ω => stochNoiseVec (ω ⟨k, hk2⟩ j).2 := funext (hDiffLam k hk j)
      rw [hdiff_eq]
      refine setIntegral_stochP_eq_zero_of_invol (flipBit2_invol ⟨k, hk2⟩ j) hs_inv fun ω => ?_
      simp [flipBit2, stochNoiseVec_neg]
    have hint1 := (memLp_two_of_finite (samples k j)).integrable one_le_two |>.integrableOn
      (s := stochPrefix (2 * k + 1) ⁻¹' t)
    have hint2 := (memLp_two_of_finite g).integrable one_le_two |>.integrableOn
      (s := stochPrefix (2 * k + 1) ⁻¹' t)
    rw [MeasureTheory.integral_sub hint1 hint2, sub_eq_zero] at hzero
    exact hzero.symm
  · intro k hk i j hij
    have hk2 : k < 2 := Finset.mem_range.mp hk
    have heq : (fun ω => ⟪samples k i ω - nonmonoF (alcorLam α γ
          (fun m ω' => sampleAvgF fun l => barSamples m l ω')
          (fun m ω' => sampleAvgF fun l => samples m l ω') barLamInit hInit k ω),
        samples k j ω - nonmonoF (alcorLam α γ
          (fun m ω' => sampleAvgF fun l => barSamples m l ω')
          (fun m ω' => sampleAvgF fun l => samples m l ω') barLamInit hInit k ω)⟫_ℝ) =
        fun ω => ⟪stochNoiseVec (ω ⟨k, hk2⟩ i).2, stochNoiseVec (ω ⟨k, hk2⟩ j).2⟫_ℝ :=
      funext fun ω => by rw [hDiffLam k hk i ω, hDiffLam k hk j ω]
    rw [heq, ← MeasureTheory.setIntegral_univ]
    refine setIntegral_stochP_eq_zero_of_invol (flipBit2_invol ⟨k, hk2⟩ j)
      (fun _ => Iff.rfl) fun ω => ?_
    simp [flipBit2, hij, stochNoiseVec_neg, inner_neg_right]
  · intro k hk j
    have heq : (fun ω => ‖samples k j ω - nonmonoF (alcorLam α γ
          (fun m ω' => sampleAvgF fun l => barSamples m l ω')
          (fun m ω' => sampleAvgF fun l => samples m l ω') barLamInit hInit k ω)‖ ^ 2) =
        fun _ => (1 : ℝ) := funext fun ω => by
      rw [hDiffLam k hk j ω, stochNoiseVec_norm_sq]
    rw [heq, MeasureTheory.integral_const, MeasureTheory.probReal_univ]
    simp [σ]
  · intro j0
    have h0 : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.succ_pos K)
    have heq : (fun ω => ‖barSamples 0 j0 ω - nonmonoF (alcorBarLam α γ
          (fun m ω' => sampleAvgF fun l => barSamples m l ω')
          (fun m ω' => sampleAvgF fun l => samples m l ω') barLamInit hInit 0 ω)‖ ^ 2) =
        fun _ => (1 : ℝ) := funext fun ω => by
      rw [hDiffBar 0 h0 j0 ω, stochNoiseVec_norm_sq]
    rw [heq, MeasureTheory.integral_const, MeasureTheory.probReal_univ]
    norm_num

end

end Papers.arxiv_2311_04600
