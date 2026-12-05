module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Benettin, Giuseppe Orsatti,
   Antonio Ponno, "On the role of the Integrable Toda model in one-dimensional molecular
   dynamics", arXiv:2307.00596 (v1), https://arxiv.org/abs/2307.00596v1, DOI:
   https://doi.org/10.1007/s10955-023-03147-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00596.MieLennardJones
public import Papers.arxiv_2307_00596.TodaCharacterization

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform Hard-Core Convergence of MLJ Normal Forms to Toda and Quantitative Comparisons

Formalization of the Section 2.2 Proposition establishing uniform `O(1 / n)` convergence
`V_{nm}(\xi) = \mathcal{T}(\xi) + O(1 / n)` on bounded sets, together with the Section 3A and
3B quantitative `\Delta_4` and `\Delta_5` comparisons against FPU potentials and contact/uniform
convergence of Taylor truncations `\mathcal{T}_j` from Giancarlo Benettin, Giuseppe Orsatti, and
Antonio Ponno, *On the role of the integrable Toda model in one-dimensional molecular dynamics*
(`arXiv:2307.00596v1`), Sections 2.2, 3A, and 3B.

## Main declarations

- **Hard-core `O(1 / n)` convergence to Toda**: `exists_mljNormalForm_sub_todaPotential_le`,
  `exists_lambdaNormalForm_mljPotential_sub_todaPotential_le`,
  `eventually_bddAbove_abs_mljNormalForm_sub_todaPotential`,
  `eventually_bddAbove_abs_lambdaNormalForm_mljPotential_sub_todaPotential`,
  `sSup_abs_mljNormalForm_sub_todaPotential_isBigO`,
  `sSup_abs_lambdaNormalForm_mljPotential_sub_todaPotential_isBigO`,
  `sSup_abs_mljNormalForm_sub_todaPotential_isBigO_of_mem_nhds`,
  `sSup_abs_lambdaNormalForm_mljPotential_sub_todaPotential_isBigO_of_mem_nhds`,
  `tendstoUniformlyOn_mljNormalForm_todaPotential`,
  `tendstoUniformlyOn_lambdaNormalForm_mljPotential_todaPotential`,
  `tendstoUniformlyOn_mljNormalForm_todaPotential_of_isCompact`.
- **Quantitative coefficient and truncation comparisons**:
  `potentialInvariantCoeff_mljReducedPotential_four_sub_one`,
  `potentialInvariantCoeff_mljPotential_four_sub_one`,
  `potentialInvariantCoeff_mljPotential_twelve_six_four`,
  `potentialInvariantCoeff_mljPotential_twentyFour_six_four`,
  `potentialInvariantCoeff_mljPotential_fortyEight_six_four`,
  `potentialInvariantCoeff_mljPotential_twelve_six_five`,
  `abs_potentialInvariantCoeff_mlj_twelve_six_four_lt_fpu`,
  `abs_potentialInvariantCoeff_mlj_twelve_six_five_lt_fpu`, `todaTrunc_neg_two_three`,
  `iteratedDeriv_todaPotential_sub_todaTrunc_zero`, `tendstoUniformlyOn_todaTrunc_todaPotential`.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Section 2.2 Proposition:
  `exists_mljNormalForm_sub_todaPotential_le`,
  `sSup_abs_lambdaNormalForm_mljPotential_sub_todaPotential_isBigO`,
  `tendstoUniformlyOn_mljNormalForm_todaPotential`.
- Section 3A & 3B (, lines 604–671):
  `potentialInvariantCoeff_mljPotential_four_sub_one`,
  `potentialInvariantCoeff_mljPotential_twelve_six_five`, `todaTrunc_neg_two_three`,
  `iteratedDeriv_todaPotential_sub_todaTrunc_zero`, `tendstoUniformlyOn_todaTrunc_todaPotential`.

## Formalization Notes

Section 3A (line 632) reports `\Delta_5 \simeq 0.30` without the minus sign for `(n, m) = (12, 6)`
(whereas Figure 1 plots `\Delta_5 < 0`); the exact value is
`\Delta_5 = k_{12, 6, 5} - 1 = -403 / 1323 \approx -0.3046`
(`potentialInvariantCoeff_mljPotential_twelve_six_five`).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff BigOperators

namespace Papers.arxiv_2307_00596

section HardCoreConvergence

private lemma abs_one_sub_pow_sub_one_add_mul_le (m : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |(1 - u) ^ m - 1 + (m : ℝ) * u| ≤ (2 : ℝ) ^ m * (m : ℝ) ^ 2 * u ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1u : |1 - u| ≤ 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hu).2],
      by linarith [(abs_le.mp hu).1]⟩
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hmu_nonneg : 0 ≤ (m : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg u)
    have hcoef : 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ 2) + (m : ℝ) ≤
        (2 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; rw [pow_succ (2 : ℝ) m]; nlinarith
    rw [show (1 - u) ^ (m + 1) - 1 + ((m + 1 : ℕ) : ℝ) * u =
      (1 - u) * ((1 - u) ^ m - 1 + (m : ℝ) * u) + (m : ℝ) * u ^ 2 by push_cast; ring]
    calc
      |(1 - u) * ((1 - u) ^ m - 1 + (m : ℝ) * u) + (m : ℝ) * u ^ 2|
          ≤ |(1 - u) * ((1 - u) ^ m - 1 + (m : ℝ) * u)| + |(m : ℝ) * u ^ 2| := abs_add_le _ _
      _ = |1 - u| * |(1 - u) ^ m - 1 + (m : ℝ) * u| + (m : ℝ) * u ^ 2 := by
          rw [abs_mul, abs_of_nonneg hmu_nonneg]
      _ ≤ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ 2 * u ^ 2) + (m : ℝ) * u ^ 2 := by gcongr
      _ = (2 * ((2 : ℝ) ^ m * (m : ℝ) ^ 2) + (m : ℝ)) * u ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ 2 * u ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)

private lemma abs_log_one_sub_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 - u) + u| ≤ 2 * u ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t
  have hmem_bound : ∀ t ∈ uIcc 0 u, |t| ≤ |u| ∧ 1 / 2 ≤ 1 - t := by
    intro t ht; rw [uIcc] at ht
    have ht_abs : |t| ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [inf_eq_left.mpr hu0, sup_eq_right.mpr hu0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hu0]; exact ht.2
      · rw [inf_eq_right.mpr hu0, sup_eq_left.mpr hu0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hu0]; linarith [ht.1]
    exact ⟨ht_abs, by linarith [(abs_le.mp (ht_abs.trans hu)).2]⟩
  have hderiv : ∀ t ∈ uIcc 0 u, HasDerivWithinAt h (-t / (1 - t)) (uIcc 0 u) t := by
    intro t ht; have h1t : 1 - t ≠ 0 := by linarith [(hmem_bound t ht).2]
    have hd := (((hasDerivAt_id t).const_sub 1).log h1t).add (hasDerivAt_id t)
    exact ((show -1 / (1 - t) + 1 = -t / (1 - t) by field_simp [h1t]; ring) ▸ hd).hasDerivWithinAt
  have hbd : ∀ t ∈ uIcc 0 u, ‖-t / (1 - t)‖ ≤ 2 * |u| := by
    intro t ht; obtain ⟨ht_u, ht_half⟩ := hmem_bound t ht
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 - t)]
    exact (div_le_div₀ (abs_nonneg u) ht_u (by norm_num) ht_half).trans_eq (by ring)
  have hmvt := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    left_mem_uIcc right_mem_uIcc
  have hnorm : |Real.log (1 - u) + u| ≤ 2 * |u| * |u| := by simpa [h, Real.norm_eq_abs] using hmvt
  linarith [show |u| * |u| = u ^ 2 by rw [← sq, sq_abs]]

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  simpa [Finset.sum_range_one, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_exp,
    ← Complex.ofReal_one, ← Complex.ofReal_sub] using
    Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1

private lemma mlj_repulsive_exp_bound (n m : ℕ) {lam ξ L : ℝ} (hL : 0 < L) (hn_pos : 0 < (n : ℝ))
    (hn1 : 1 ≤ (n : ℝ)) (hlamξ : |lam * ξ| ≤ L)
    (hu_n : |lam * ξ / ((n : ℝ) + m + 3)| ≤ L / (n : ℝ))
    (hu_half : |lam * ξ / ((n : ℝ) + m + 3)| ≤ 1 / 2) :
    |(1 - lam * ξ / ((n : ℝ) + m + 3)) ^ (-(n : ℤ)) - Real.exp (lam * ξ)| ≤
      (Real.exp L * Real.exp (2 * L ^ 2 + ((m : ℝ) + 3) * L) *
        (2 * L ^ 2 + ((m : ℝ) + 3) * L)) / (n : ℝ) := by
  set s : ℝ := (n : ℝ) + m + 3
  have hs_pos : 0 < s := by simp only [s]; positivity
  set u : ℝ := lam * ξ / s
  have h1u_pos : 0 < 1 - u := by linarith [(abs_le.mp hu_half).2]
  set K : ℝ := 2 * L ^ 2 + ((m : ℝ) + 3) * L
  set δ : ℝ := -(n : ℝ) * Real.log (1 - u) - lam * ξ
  have hδ_eq : δ = -(n : ℝ) * (Real.log (1 - u) + u) - ((m : ℝ) + 3) * u := by
    have hsu : lam * ξ = s * u := by simp only [u]; field_simp [hs_pos.ne']
    simp only [δ, hsu, s]; ring
  have hδ_bd : |δ| ≤ K / (n : ℝ) := by
    have hu2 : u ^ 2 ≤ L ^ 2 / (n : ℝ) ^ 2 := by
      simpa [div_pow] using sq_le_sq.mpr (by rwa [abs_of_pos (div_pos hL hn_pos)] : |u| ≤ |L / n|)
    have hm3_pos : 0 < (m : ℝ) + 3 := by positivity
    rw [hδ_eq]
    have h1 : |-(n : ℝ) * (Real.log (1 - u) + u) - ((m : ℝ) + 3) * u| ≤
        (n : ℝ) * |Real.log (1 - u) + u| + ((m : ℝ) + 3) * |u| := by
      simpa [abs_mul, abs_neg, abs_of_pos hn_pos, abs_of_pos hm3_pos] using
        abs_sub (-(n : ℝ) * (Real.log (1 - u) + u)) (((m : ℝ) + 3) * u)
    have h2 : (n : ℝ) * |Real.log (1 - u) + u| + ((m : ℝ) + 3) * |u| ≤
        (n : ℝ) * (2 * (L ^ 2 / (n : ℝ) ^ 2)) + ((m : ℝ) + 3) * (L / (n : ℝ)) := by
      gcongr
      exact (abs_log_one_sub_add_le hu_half).trans (mul_le_mul_of_nonneg_left hu2 (by norm_num))
    exact (h1.trans h2).trans_eq (by simp only [K]; field_simp [hn_pos.ne'])
  have hK_nonneg : 0 ≤ K := by simp only [K]; positivity
  have hδ_K : |δ| ≤ K := hδ_bd.trans (div_le_self hK_nonneg hn1)
  rw [show (1 - u) ^ (-(n : ℤ)) = Real.exp (-(n : ℝ) * Real.log (1 - u)) by
      rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log h1u_pos],
    show Real.exp (-(n : ℝ) * Real.log (1 - u)) - Real.exp (lam * ξ) =
      Real.exp (lam * ξ) * (Real.exp δ - 1) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; simp [δ],
    abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_L := Real.exp_le_exp.mpr ((le_abs_self _).trans hlamξ)
  have hexp_δ := (abs_exp_sub_one_le δ).trans (mul_le_mul hδ_bd (Real.exp_le_exp.mpr hδ_K)
    (Real.exp_nonneg _) (div_nonneg hK_nonneg hn_pos.le))
  exact (mul_le_mul hexp_L hexp_δ (abs_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)

private lemma mlj_attractive_tail_bound {n m : ℕ} (hm : 0 < m) {lam ξ L : ℝ} (hL : 0 < L)
    (hn_pos : 0 < (n : ℝ)) (hlamξ : |lam * ξ| ≤ L)
    (h1u_half : 1 / 2 ≤ 1 - lam * ξ / ((n : ℝ) + m + 3))
    (hu_n : |lam * ξ / ((n : ℝ) + m + 3)| ≤ L / (n : ℝ))
    (hu_half : |lam * ξ / ((n : ℝ) + m + 3)| ≤ 1 / 2) :
    |-(n : ℝ) / m * (1 - lam * ξ / ((n : ℝ) + m + 3)) ^ (-(m : ℤ)) + (n : ℝ) / m + lam * ξ| ≤
      ((4 : ℝ) ^ m * (m : ℝ) * L ^ 2 +
        (2 : ℝ) ^ m * L * (((2 : ℝ) ^ m * (m : ℝ) ^ 2 + m) * L + m + 3)) / (n : ℝ) := by
  set s : ℝ := (n : ℝ) + m + 3
  have hs_gt_n : (n : ℝ) < s := by simp only [s]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs_pos : 0 < s := hn_pos.trans hs_gt_n
  set u : ℝ := lam * ξ / s
  have h1u_pos : 0 < 1 - u := lt_of_lt_of_le (by norm_num) h1u_half
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1u_pow_pos : 0 < (1 - u) ^ m := pow_pos h1u_pos m
  have hinv_le : ((1 - u) ^ m)⁻¹ ≤ (2 : ℝ) ^ m := by
    have hlow : ((2 : ℝ) ^ m)⁻¹ ≤ (1 - u) ^ m := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (by norm_num) (by linarith) m
    simpa using inv_anti₀ (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) m)) hlow
  set R_m : ℝ := (1 - u) ^ m - 1 + (m : ℝ) * u
  have hu1 : |u| ≤ 1 := hu_half.trans (by norm_num)
  have hRm_bd : |R_m| ≤ (2 : ℝ) ^ m * (m : ℝ) ^ 2 * (L / (n : ℝ)) ^ 2 :=
    (abs_one_sub_pow_sub_one_add_mul_le m hu1).trans (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by rwa [abs_of_pos (div_pos hL hn_pos)])) (by positivity))
  have hpow_sub1 : |(1 - u) ^ m - 1| ≤ ((2 : ℝ) ^ m * (m : ℝ) ^ 2 + m) * |u| := by
    have hu_sq : u ^ 2 ≤ |u| := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    have hRm1 := (abs_one_sub_pow_sub_one_add_mul_le m hu1).trans
      (mul_le_mul_of_nonneg_left hu_sq (by positivity))
    have htri : |(1 - u) ^ m - 1| ≤ |R_m| + (m : ℝ) * |u| := by
      rw [show (1 - u) ^ m - 1 = R_m - (m : ℝ) * u by simp [R_m]]
      simpa [abs_mul, abs_of_pos hm_pos] using abs_sub R_m ((m : ℝ) * u)
    linarith
  have hsu : lam * ξ = s * u := by simp only [u]; field_simp [hs_pos.ne']
  rw [show -(n : ℝ) / m * (1 - u) ^ (-(m : ℤ)) + (n : ℝ) / m + lam * ξ =
      (n : ℝ) / m * ((1 - u) ^ m)⁻¹ * R_m +
        lam * ξ * ((1 - u) ^ m)⁻¹ * (((1 - u) ^ m - 1) + ((m : ℝ) + 3) / s) by
    rw [zpow_neg, zpow_natCast, hsu]; simp only [R_m, s]
    field_simp [hm_ne, h1u_pow_pos.ne', hs_pos.ne']; ring]
  have hterm1 : |(n : ℝ) / m * ((1 - u) ^ m)⁻¹ * R_m| ≤
      (4 : ℝ) ^ m * (m : ℝ) * L ^ 2 / (n : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hn_pos hm_pos), abs_of_pos (inv_pos.mpr h1u_pow_pos)]
    have hmul1 : (n : ℝ) / m * ((1 - u) ^ m)⁻¹ * |R_m| ≤
        (n : ℝ) / m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (m : ℝ) ^ 2 * (L / (n : ℝ)) ^ 2) := by gcongr
    have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    have heq1 : (n : ℝ) / m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (m : ℝ) ^ 2 * (L / (n : ℝ)) ^ 2) =
        (4 : ℝ) ^ m * (m : ℝ) * L ^ 2 / (n : ℝ) := by
      rw [show (n : ℝ) / m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (m : ℝ) ^ 2 * (L / (n : ℝ)) ^ 2) =
        ((2 : ℝ) ^ m * (2 : ℝ) ^ m) * ((n : ℝ) / m * ((m : ℝ) ^ 2 * (L / (n : ℝ)) ^ 2)) by ring,
        h4]; field_simp [hm_ne, hn_pos.ne']
    linarith
  have hterm2 : |lam * ξ * ((1 - u) ^ m)⁻¹ * (((1 - u) ^ m - 1) + ((m : ℝ) + 3) / s)| ≤
      (2 : ℝ) ^ m * L * (((2 : ℝ) ^ m * (m : ℝ) ^ 2 + m) * L + m + 3) / (n : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr h1u_pow_pos)]
    have hms_pos : 0 < ((m : ℝ) + 3) / s := div_pos (by positivity) hs_pos
    have hms_le := div_le_div₀ (by positivity : 0 ≤ (m : ℝ) + 3) le_rfl hn_pos hs_gt_n.le
    have h1 : |((1 - u) ^ m - 1) + ((m : ℝ) + 3) / s| ≤ |(1 - u) ^ m - 1| + ((m : ℝ) + 3) / s := by
      simpa [abs_of_pos hms_pos] using abs_add_le ((1 - u) ^ m - 1) (((m : ℝ) + 3) / s)
    have h2 : |(1 - u) ^ m - 1| + ((m : ℝ) + 3) / s ≤
        ((2 : ℝ) ^ m * (m : ℝ) ^ 2 + m) * (L / (n : ℝ)) + ((m : ℝ) + 3) / (n : ℝ) := by
      gcongr; exact hpow_sub1.trans (mul_le_mul_of_nonneg_left hu_n (by positivity))
    have hinner := (h1.trans h2).trans_eq (by ring :
      ((2 : ℝ) ^ m * (m : ℝ) ^ 2 + m) * (L / (n : ℝ)) + ((m : ℝ) + 3) / (n : ℝ) =
        (((2 : ℝ) ^ m * (m : ℝ) ^ 2 + m) * L + m + 3) / (n : ℝ))
    exact (mul_le_mul (mul_le_mul hlamξ hinv_le (inv_nonneg.mpr h1u_pow_pos.le) hL.le) hinner
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Quantitative uniform `O(1 / n)` approximation: eventually in `n`, `I` lies inside
`1 - \lambda \xi / (n + m + 3) > 0` and `|V_{nm}(\xi) - \mathcal{T}(\xi)| \le C / n` on `I`. -/
theorem exists_mljNormalForm_sub_todaPotential_le {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : lam ≠ 0)
    {I : Set ℝ} (hI : Bornology.IsBounded I) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (∀ ξ ∈ I, 0 < 1 - lam * ξ / ((n : ℝ) + m + 3)) ∧
        ∀ ξ ∈ I, |mljNormalForm lam n m ξ - todaPotential lam ξ| ≤ C / (n : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := hI.exists_pos_norm_le
  have hI_M : ∀ ξ ∈ I, |ξ| ≤ max M₀ 1 := fun ξ hξ ↦
    (Real.norm_eq_abs ξ ▸ hM₀.2 ξ hξ).trans (le_max_left _ _)
  let L : ℝ := |lam| * max M₀ 1
  have hL_pos : 0 < L := mul_pos (abs_pos.mpr hlam) (lt_max_of_lt_left hM₀.1)
  let K_exp : ℝ := 2 * L ^ 2 + ((m : ℝ) + 3) * L
  let C_exp : ℝ := Real.exp L * Real.exp K_exp * K_exp
  let C_tail : ℝ := (4 : ℝ) ^ m * (m : ℝ) * L ^ 2 +
    (2 : ℝ) ^ m * L * (((2 : ℝ) ^ m * (m : ℝ) ^ 2 + m) * L + m + 3)
  let C_den : ℝ := (Real.exp L + L + 1) * ((3 * (m : ℝ) + 6) + ((m : ℝ) + 3) ^ 2)
  have hC_nn : 0 ≤ C_exp + C_tail + C_den := by dsimp [C_exp, C_tail, C_den, K_exp]; positivity
  let C : ℝ := 9 / (2 * lam ^ 2) * (C_exp + C_tail + C_den) + 1
  have hC_pos : 0 < C := by
    have h9 := mul_nonneg (by positivity : 0 ≤ 9 / (2 * lam ^ 2)) hC_nn; dsimp [C]; linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (2 * ((m : ℝ) + 3)) (4 * L + 2))
  refine ⟨C, hC_pos, Filter.eventually_atTop.mpr ⟨N₁ + 1, fun n hn ↦ ?_⟩⟩
  have hn_gt := hN₁.trans_le (by exact_mod_cast (Nat.le_succ N₁).trans hn : (N₁ : ℝ) ≤ n)
  have hn_2m := (le_max_left _ _).trans_lt hn_gt; have hn_4L := (le_max_right _ _).trans_lt hn_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hmn : m < n := Nat.cast_lt.mp (by linarith : (m : ℝ) < (n : ℝ))
  have hs_gt_n : (n : ℝ) < (n : ℝ) + m + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs_pos := hn_pos.trans hs_gt_n
  have hdom : ∀ ξ ∈ I, 1 / 2 ≤ 1 - lam * ξ / ((n : ℝ) + m + 3) ∧
      |lam * ξ / ((n : ℝ) + m + 3)| ≤ L / (n : ℝ) ∧ |lam * ξ / ((n : ℝ) + m + 3)| ≤ 1 / 2 := by
    intro ξ hξ
    have hu_n : |lam * ξ / ((n : ℝ) + m + 3)| ≤ L / (n : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos hs_pos]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hI_M ξ hξ) (abs_nonneg lam))
        hn_pos hs_gt_n.le
    have hu_half : |lam * ξ / ((n : ℝ) + m + 3)| ≤ 1 / 2 := by
      have := (div_le_iff₀ hn_pos).mpr (by linarith : L ≤ 1 / 4 * (n : ℝ)); linarith
    exact ⟨by linarith [(abs_le.mp hu_half).2], hu_n, hu_half⟩
  refine ⟨fun ξ hξ ↦ lt_of_lt_of_le (by norm_num) (hdom ξ hξ).1, fun ξ hξ ↦ ?_⟩
  obtain ⟨h1u_half, hu_n, hu_half⟩ := hdom ξ hξ
  have hlamξ : |lam * ξ| ≤ L := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hI_M ξ hξ) (abs_nonneg lam)
  rw [mljNormalForm_eq_closedForm hlam hm hmn ξ, todaPotential_def]
  let D : ℝ := (n : ℝ) * ((n : ℝ) - m) / ((n : ℝ) + m + 3) ^ 2
  have hD_low : 2 / 9 ≤ D := by
    have hnm : (n : ℝ) / 2 ≤ (n : ℝ) - m := by linarith
    have hs_up : (n : ℝ) + m + 3 ≤ 3 / 2 * (n : ℝ) := by linarith
    have hsq_up : ((n : ℝ) + m + 3) ^ 2 ≤ (3 / 2 * (n : ℝ)) ^ 2 := by gcongr
    rw [le_div_iff₀ (sq_pos_of_pos hs_pos)]
    have hprod : (n : ℝ) * ((n : ℝ) / 2) ≤ (n : ℝ) * ((n : ℝ) - m) := by gcongr
    nlinarith [sq_nonneg (n : ℝ)]
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) hD_low
  have h1D_bd : |1 - D| ≤ ((3 * (m : ℝ) + 6) + ((m : ℝ) + 3) ^ 2) / (n : ℝ) := by
    rw [show 1 - D = ((3 * (m : ℝ) + 6) * (n : ℝ) + ((m : ℝ) + 3) ^ 2) / ((n : ℝ) + m + 3) ^ 2 by
      dsimp [D]; field_simp [hs_pos.ne']; ring, abs_of_nonneg (by positivity)]
    have hnum_le : (3 * (m : ℝ) + 6) * (n : ℝ) + ((m : ℝ) + 3) ^ 2 ≤
        ((3 * (m : ℝ) + 6) + ((m : ℝ) + 3) ^ 2) * (n : ℝ) := by nlinarith
    have hden_ge : (n : ℝ) ^ 2 ≤ ((n : ℝ) + m + 3) ^ 2 := by gcongr
    exact (div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hn_pos) hden_ge).trans_eq
      (by field_simp [hn_pos.ne'])
  have hTNum_bd : |Real.exp (lam * ξ) - lam * ξ - 1| ≤ Real.exp L + L + 1 := by
    have hexp_le := Real.exp_le_exp.mpr ((le_abs_self _).trans hlamξ)
    have h1 := (abs_sub (Real.exp (lam * ξ) - lam * ξ) 1).trans
      (add_le_add_left (abs_sub (Real.exp (lam * ξ)) (lam * ξ)) _)
    rw [abs_of_pos (Real.exp_pos _), abs_one] at h1; linarith
  have hden_part : |(Real.exp (lam * ξ) - lam * ξ - 1) * (1 - D)| ≤ C_den / (n : ℝ) := by
    rw [abs_mul]; exact (mul_le_mul hTNum_bd h1D_bd (abs_nonneg _) (by positivity)).trans_eq
      (by dsimp [C_den]; ring)
  have hexp_part := mlj_repulsive_exp_bound n m hL_pos hn_pos hn1 hlamξ hu_n hu_half
  have htail_part := mlj_attractive_tail_bound hm hL_pos hn_pos hlamξ h1u_half hu_n hu_half
  let u : ℝ := lam * ξ / ((n : ℝ) + m + 3)
  let E₁ : ℝ := (1 - u) ^ (-(n : ℤ)) - Real.exp (lam * ξ)
  let E₂ : ℝ := -(n : ℝ) / m * (1 - u) ^ (-(m : ℤ)) + (n : ℝ) / m + lam * ξ
  let E₃ : ℝ := (Real.exp (lam * ξ) - lam * ξ - 1) * (1 - D)
  have hcomb_eq :
      ((1 - u) ^ (-(n : ℤ)) - ((n : ℝ) / m) * (1 - u) ^ (-(m : ℤ)) + (n : ℝ) / m - 1) /
        (lam ^ 2 * D) - (Real.exp (lam * ξ) - lam * ξ - 1) / lam ^ 2 =
        (E₁ + E₂ + E₃) / (lam ^ 2 * D) := by dsimp [E₁, E₂, E₃]; field_simp [hlam, hD_pos.ne']; ring
  change |((1 - u) ^ (-(n : ℤ)) - ((n : ℝ) / m) * (1 - u) ^ (-(m : ℤ)) + (n : ℝ) / m - 1) /
      (lam ^ 2 * D) - (Real.exp (lam * ξ) - lam * ξ - 1) / lam ^ 2| ≤ C / (n : ℝ)
  rw [hcomb_eq, abs_div, abs_of_pos (mul_pos (sq_pos_of_ne_zero hlam) hD_pos)]
  have hnum_all : |E₁ + E₂ + E₃| ≤ (C_exp + C_tail + C_den) / (n : ℝ) :=
    ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
      ((add_le_add (add_le_add hexp_part htail_part) hden_part).trans_eq (by ring))
  have hden_low := mul_le_mul_of_nonneg_left hD_low (sq_nonneg lam)
  calc
    |E₁ + E₂ + E₃| / (lam ^ 2 * D)
        ≤ ((C_exp + C_tail + C_den) / (n : ℝ)) / (lam ^ 2 * (2 / 9)) :=
        div_le_div₀ (div_nonneg hC_nn hn_pos.le) hnum_all
          (mul_pos (sq_pos_of_ne_zero hlam) (by norm_num)) hden_low
    _ = (9 / (2 * lam ^ 2) * (C_exp + C_tail + C_den)) / (n : ℝ) := by field_simp [hlam, hn_pos.ne']
    _ ≤ C / (n : ℝ) := by dsimp [C]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

/-- Physical-parameter version of `exists_mljNormalForm_sub_todaPotential_le` for `\Phi_{nm}`. -/
theorem exists_lambdaNormalForm_mljPotential_sub_todaPotential_le {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0)
    (ha : a ≠ 0) {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : lam ≠ 0) {I : Set ℝ}
    (hI : Bornology.IsBounded I) : ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (∀ ξ ∈ I, 0 < 1 - lam * ξ / ((n : ℝ) + m + 3)) ∧
        ∀ ξ ∈ I, |lambdaNormalForm lam (mljPotential ε₀ a n m) a ξ - todaPotential lam ξ| ≤
          C / (n : ℝ) := by
  obtain ⟨C, hC, hev⟩ := exists_mljNormalForm_sub_todaPotential_le hm hlam hI; refine ⟨C, hC, ?_⟩
  filter_upwards [hev, Filter.eventually_gt_atTop m] with n hn hmn
  exact ⟨hn.1, fun ξ hξ ↦ by rw [lambdaNormalForm_mljPotential hε₀ ha hmn.ne]; exact hn.2 ξ hξ⟩

/-- Eventually in `n`, `|\mathrm{mljNormalForm}\ \lambda\ n\ m\ \xi - \mathcal{T}(\xi)|` is
bounded above on `I`. -/
theorem eventually_bddAbove_abs_mljNormalForm_sub_todaPotential {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : Bornology.IsBounded I) :
    ∀ᶠ n : ℕ in Filter.atTop,
      BddAbove ((fun ξ ↦ |mljNormalForm lam n m ξ - todaPotential lam ξ|) '' I) := by
  obtain ⟨C, _, hev⟩ := exists_mljNormalForm_sub_todaPotential_le hm hlam hI
  filter_upwards [hev] with n hn; exact ⟨C / n, by rintro _ ⟨ξ, hξ, rfl⟩; exact hn.2 ξ hξ⟩

/-- Eventually in `n`, `|\mathrm{lambdaNormalForm}\ \lambda\ \Phi_{nm}\ a\ \xi - \mathcal{T}(\xi)|`
is bounded above on `I`. -/
theorem eventually_bddAbove_abs_lambdaNormalForm_mljPotential_sub_todaPotential {ε₀ a : ℝ}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : lam ≠ 0)
    {I : Set ℝ} (hI : Bornology.IsBounded I) : ∀ᶠ n : ℕ in Filter.atTop, BddAbove ((fun ξ ↦
      |lambdaNormalForm lam (mljPotential ε₀ a n m) a ξ - todaPotential lam ξ|) '' I) := by
  obtain ⟨C, _, hev⟩ := exists_lambdaNormalForm_mljPotential_sub_todaPotential_le hε₀ ha hm hlam hI
  filter_upwards [hev] with n hn; exact ⟨C / n, by rintro _ ⟨ξ, hξ, rfl⟩; exact hn.2 ξ hξ⟩

/-- Supremum `O(1 / n)` convergence of `mljNormalForm` to `todaPotential` on bounded `I`. -/
theorem sSup_abs_mljNormalForm_sub_todaPotential_isBigO {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI_ne : I.Nonempty) (hI : Bornology.IsBounded I) :
    (fun n : ℕ ↦ sSup ((fun ξ ↦ |mljNormalForm lam n m ξ - todaPotential lam ξ|) '' I))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  obtain ⟨C, _, hev⟩ := exists_mljNormalForm_sub_todaPotential_le hm hlam hI
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with n hn hn0
  have hb : BddAbove ((fun ξ ↦ |mljNormalForm lam n m ξ - todaPotential lam ξ|) '' I) :=
    ⟨C / (n : ℝ), by rintro _ ⟨ξ, hξ, rfl⟩; exact hn.2 ξ hξ⟩
  obtain ⟨ξ₀, hξ₀⟩ := hI_ne
  have hsup_nonneg : 0 ≤ sSup ((fun ξ ↦ |mljNormalForm lam n m ξ - todaPotential lam ξ|) '' I) :=
    (abs_nonneg _).trans (le_csSup hb (mem_image_of_mem _ hξ₀))
  have hsup_le : sSup ((fun ξ ↦ |mljNormalForm lam n m ξ - todaPotential lam ξ|) '' I) ≤ C / n := by
    refine csSup_le ⟨_, mem_image_of_mem _ hξ₀⟩ ?_; rintro _ ⟨ξ, hξ, rfl⟩; exact hn.2 ξ hξ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nonneg,
    abs_of_pos (one_div_pos.mpr hn_pos), ← div_eq_mul_one_div]; exact hsup_le

/-- Supremum `O(1 / n)` convergence of `lambdaNormalForm lam (\Phi_{nm}) a` to `todaPotential`. -/
theorem sSup_abs_lambdaNormalForm_mljPotential_sub_todaPotential_isBigO {ε₀ a : ℝ}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : lam ≠ 0)
    {I : Set ℝ} (hI_ne : I.Nonempty) (hI : Bornology.IsBounded I) : (fun n : ℕ ↦ sSup
      ((fun ξ ↦ |lambdaNormalForm lam (mljPotential ε₀ a n m) a ξ - todaPotential lam ξ|) '' I))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have hev_eq : (fun n : ℕ ↦ sSup
      ((fun ξ ↦ |lambdaNormalForm lam (mljPotential ε₀ a n m) a ξ - todaPotential lam ξ|) '' I))
      =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ sSup ((fun ξ ↦ |mljNormalForm lam n m ξ - todaPotential lam ξ|) '' I)) := by
    filter_upwards [Filter.eventually_gt_atTop m] with n hmn
    rw [lambdaNormalForm_mljPotential hε₀ ha hmn.ne]
  exact hev_eq.isBigO.trans (sSup_abs_mljNormalForm_sub_todaPotential_isBigO hm hlam hI_ne hI)

/-- Supremum `O(1 / n)` convergence of `mljNormalForm` on any bounded neighborhood `I \in 𝓝 0`. -/
theorem sSup_abs_mljNormalForm_sub_todaPotential_isBigO_of_mem_nhds {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI₀ : I ∈ 𝓝 (0 : ℝ)) (hI : Bornology.IsBounded I) :
    (fun n : ℕ ↦ sSup ((fun ξ ↦ |mljNormalForm lam n m ξ - todaPotential lam ξ|) '' I))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) :=
  sSup_abs_mljNormalForm_sub_todaPotential_isBigO hm hlam ⟨0, mem_of_mem_nhds hI₀⟩ hI

/-- Physical-parameter supremum `O(1 / n)` convergence on any bounded neighborhood `I \in 𝓝 0`. -/
theorem sSup_abs_lambdaNormalForm_mljPotential_sub_todaPotential_isBigO_of_mem_nhds {ε₀ a : ℝ}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : lam ≠ 0)
    {I : Set ℝ} (hI₀ : I ∈ 𝓝 (0 : ℝ)) (hI : Bornology.IsBounded I) : (fun n : ℕ ↦ sSup
      ((fun ξ ↦ |lambdaNormalForm lam (mljPotential ε₀ a n m) a ξ - todaPotential lam ξ|) '' I))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) :=
  sSup_abs_lambdaNormalForm_mljPotential_sub_todaPotential_isBigO hε₀ ha hm hlam
    ⟨0, mem_of_mem_nhds hI₀⟩ hI

/-- Uniform convergence of `mljNormalForm lam n m` to `todaPotential lam` on bounded `I`. -/
theorem tendstoUniformlyOn_mljNormalForm_todaPotential {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : Bornology.IsBounded I) :
    TendstoUniformlyOn (fun n ↦ mljNormalForm lam n m) (todaPotential lam) Filter.atTop I := by
  obtain ⟨C, _, hev⟩ := exists_mljNormalForm_sub_todaPotential_le hm hlam hI
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have htend := tendsto_one_div_atTop_nhds_zero_nat.const_mul C; rw [mul_zero] at htend
  filter_upwards [hev, htend.eventually (gt_mem_nhds hε)] with n hn hnε ξ hξ
  have hlt : C / (n : ℝ) < ε := by rwa [div_eq_mul_one_div]
  rw [Real.dist_eq, abs_sub_comm]; exact (hn.2 ξ hξ).trans_lt hlt

/-- Uniform convergence of `lambdaNormalForm lam (\Phi_{nm}) a` to `todaPotential lam`. -/
theorem tendstoUniformlyOn_lambdaNormalForm_mljPotential_todaPotential {ε₀ a : ℝ}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : lam ≠ 0)
    {I : Set ℝ} (hI : Bornology.IsBounded I) :
    TendstoUniformlyOn (fun n ↦ lambdaNormalForm lam (mljPotential ε₀ a n m) a)
      (todaPotential lam) Filter.atTop I := by
  refine (tendstoUniformlyOn_mljNormalForm_todaPotential hm hlam hI).congr ?_
  filter_upwards [Filter.eventually_gt_atTop m] with n hmn ξ _
  rw [lambdaNormalForm_mljPotential hε₀ ha hmn.ne]

/-- Compact-set specialization of `tendstoUniformlyOn_mljNormalForm_todaPotential`. -/
theorem tendstoUniformlyOn_mljNormalForm_todaPotential_of_isCompact {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : IsCompact I) :
    TendstoUniformlyOn (fun n ↦ mljNormalForm lam n m) (todaPotential lam) Filter.atTop I :=
  tendstoUniformlyOn_mljNormalForm_todaPotential hm hlam hI.isBounded

end HardCoreConvergence

/-! ### 3. Section 3A & 3B Quantitative Coefficient and Truncated Toda Comparisons -/

section QuantitativeComparison

/-- Exact formula `\Delta_4 = k_{nm, 4} - 1 = (2 - n m) / (n + m + 3)^2` for `g_{nm}`. -/
theorem potentialInvariantCoeff_mljReducedPotential_four_sub_one {n m : ℕ}
    (hm : 0 < m) (hmn : m < n) : potentialInvariantCoeff (mljReducedPotential n m) 1 4 - 1 =
      (2 - (n : ℝ) * m) / ((n : ℝ) + m + 3) ^ 2 := by
  have hs : (n : ℝ) + m + 3 ≠ 0 := by positivity
  have hsub : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (mod_cast hmn.ne.symm)
  rw [potentialInvariantCoeff_mljReducedPotential_eq hm hmn (by decide)]
  rw [show Finset.Icc 1 (4 - 1) = ({1, 2, 3} : Finset ℕ) by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Nat.cast_one,
    Nat.cast_ofNat, show (4 - 2 : ℕ) = 2 from rfl]; field_simp [hs, hsub]; ring

/-- Exact formula `\Delta_4 = k_{nm, 4} - 1 = (2 - n m) / (n + m + 3)^2` for `\Phi_{nm}`. -/
theorem potentialInvariantCoeff_mljPotential_four_sub_one {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    potentialInvariantCoeff (mljPotential ε₀ a n m) a 4 - 1 =
      (2 - (n : ℝ) * m) / ((n : ℝ) + m + 3) ^ 2 := by
  rw [potentialInvariantCoeff_mljPotential_eq_reduced hε₀ ha,
    potentialInvariantCoeff_mljReducedPotential_four_sub_one hm hmn]

/-- Exact value and decimal bounds of `\Delta_4 = -10 / 63` for the `12`–`6` MLJ potential. -/
theorem potentialInvariantCoeff_mljPotential_twelve_six_four {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0)
    (ha : a ≠ 0) : potentialInvariantCoeff (mljPotential ε₀ a 12 6) a 4 - 1 = -10 / 63 ∧
      (-0.159 : ℝ) < -10 / 63 ∧ (-10 / 63 : ℝ) < -0.158 := by
  rw [potentialInvariantCoeff_mljPotential_four_sub_one hε₀ ha (by decide) (by decide)]; norm_num

/-- Exact value and decimal bounds of `\Delta_4 = -142 / 1089` for the `24`–`6` MLJ potential. -/
theorem potentialInvariantCoeff_mljPotential_twentyFour_six_four {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0)
    (ha : a ≠ 0) : potentialInvariantCoeff (mljPotential ε₀ a 24 6) a 4 - 1 = -142 / 1089 ∧
      (-0.131 : ℝ) < -142 / 1089 ∧ (-142 / 1089 : ℝ) < -0.130 := by
  rw [potentialInvariantCoeff_mljPotential_four_sub_one hε₀ ha (by decide) (by decide)]; norm_num

/-- Exact value and decimal bounds of `\Delta_4 = -286 / 3249` for the `48`–`6` MLJ potential. -/
theorem potentialInvariantCoeff_mljPotential_fortyEight_six_four {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0)
    (ha : a ≠ 0) : potentialInvariantCoeff (mljPotential ε₀ a 48 6) a 4 - 1 = -286 / 3249 ∧
      (-0.089 : ℝ) < -286 / 3249 ∧ (-286 / 3249 : ℝ) < -0.088 := by
  rw [potentialInvariantCoeff_mljPotential_four_sub_one hε₀ ha (by decide) (by decide)]; norm_num

/-- Exact value `\Delta_5 = k_{12, 6, 5} - 1 = -403 / 1323 < 0` with
`0.304 < |\Delta_5| < 0.305`. -/
theorem potentialInvariantCoeff_mljPotential_twelve_six_five :
    potentialInvariantCoeff (mljPotential 1 1 12 6) 1 5 - 1 = -403 / 1323 ∧
      potentialInvariantCoeff (mljPotential 1 1 12 6) 1 5 - 1 < 0 ∧
      0.304 < |potentialInvariantCoeff (mljPotential 1 1 12 6) 1 5 - 1| ∧
      |potentialInvariantCoeff (mljPotential 1 1 12 6) 1 5 - 1| < 0.305 := by
  have hval : potentialInvariantCoeff (mljPotential 1 1 12 6) 1 5 - 1 = -403 / 1323 := by
    rw [potentialInvariantCoeff_mljPotential one_ne_zero one_ne_zero (by decide) (by decide)
      (by decide), show Finset.Icc 1 (5 - 1) = ({1, 2, 3, 4} : Finset ℕ) by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Nat.cast_one,
      Nat.cast_ofNat]; norm_num
  rw [hval]; norm_num

/-- Fourth-order Toda-deviation comparison: `12`–`6` MLJ vs original FPU `\alpha`-model. -/
theorem abs_potentialInvariantCoeff_mlj_twelve_six_four_lt_fpu :
    |potentialInvariantCoeff (mljPotential 1 1 12 6) 1 4 - 1| <
      |potentialInvariantCoeff (fpuQuarticPotential (-1) 0 0) 0 4 - 1| := by
  rw [(potentialInvariantCoeff_mljPotential_twelve_six_four one_ne_zero one_ne_zero).1,
    fpu_original_beta_zero_delta_four_witness.2]; norm_num

/-- Fifth-order Toda-deviation comparison: `12`–`6` MLJ vs standard `\gamma = 0` FPU model. -/
theorem abs_potentialInvariantCoeff_mlj_twelve_six_five_lt_fpu :
    |potentialInvariantCoeff (mljPotential 1 1 12 6) 1 5 - 1| <
      |potentialInvariantCoeff (fpuQuarticPotential (-1) 2 0) 0 5 - 1| := by
  rw [potentialInvariantCoeff_mljPotential_twelve_six_five.1,
    (potentialInvariantCoeff_fpuQuarticPotential_five_sub_one (α := -1) (by norm_num) 2 0).2]
  norm_num

/-- Cubic Toda truncation `\mathcal{T}_3` at `\lambda = -2`: `\xi^2 / 2 - \xi^3 / 3`. -/
theorem todaTrunc_neg_two_three : todaTrunc (-2) 3 = fun ξ ↦ ξ ^ 2 / 2 - ξ ^ 3 / 3 := by
  ext ξ; rw [todaTrunc_def, show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide,
    Finset.sum_pair (by decide)]; norm_num; ring

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (k : ℕ) (x : ℝ)
    (hf : ∀ i ∈ s, ContDiffAt ℝ k (f i) x) :
    iteratedDeriv k (fun ξ ↦ ∑ i ∈ s, f i ξ) x = ∑ i ∈ s, iteratedDeriv k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ξ ↦ ∑ i ∈ insert a s, f i ξ) = fun ξ ↦ f a ξ + ∑ i ∈ s, f i ξ from
      funext fun _ ↦ Finset.sum_insert ha, iteratedDeriv_fun_add (hf a (Finset.mem_insert_self a s))
      (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Order-`j` contact of `\mathcal{T}_j` with `\mathcal{T}` at `0` (`\lambda \ne 0`, `k \le j`). -/
theorem iteratedDeriv_todaPotential_sub_todaTrunc_zero {lam : ℝ} (hlam : lam ≠ 0)
    {j k : ℕ} (hk : k ≤ j) :
    iteratedDeriv k (fun ξ ↦ todaPotential lam ξ - todaTrunc lam j ξ) 0 = 0 := by
  have htrunc_eq : todaTrunc lam j =
      fun ξ ↦ ∑ m ∈ Finset.Icc 2 j, (lam ^ (m - 2) / (m.factorial : ℝ)) * ξ ^ m := by
    ext ξ; rw [todaTrunc_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have cd1 : ContDiffAt ℝ k (todaPotential lam) 0 := (contDiff_todaPotential lam k).contDiffAt
  have cd2 : ContDiffAt ℝ k (todaTrunc lam j) 0 := by
    rw [htrunc_eq]; exact ContDiffAt.sum fun _ _ ↦ by fun_prop
  change iteratedDeriv k (fun ξ ↦ todaPotential lam ξ - todaTrunc lam j ξ) 0 = 0
  rw [iteratedDeriv_fun_sub cd1 cd2, htrunc_eq,
    iteratedDeriv_finset_sum (Finset.Icc 2 j) _ k 0 (fun _ _ ↦ by fun_prop)]
  have hterm : ∀ m ∈ Finset.Icc 2 j,
      iteratedDeriv k (fun ξ : ℝ ↦ (lam ^ (m - 2) / (m.factorial : ℝ)) * ξ ^ m) 0 =
        if k = m then lam ^ (k - 2) else 0 := by
    intro m _; rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs with hkm
    · subst hkm; field_simp [show (k.factorial : ℝ) ≠ 0 from mod_cast Nat.factorial_ne_zero k]
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.Icc 2 j) k (fun _ ↦ lam ^ (k - 2))]
  rcases k with _ | _ | k
  · simp [show (0 : ℕ) ∉ Finset.Icc 2 j by simp]
  · rw [Nat.zero_add]; simp only [show (1 : ℕ) ∉ Finset.Icc 2 j by simp, ↓reduceIte, sub_zero]
    rw [iteratedDeriv_one, deriv_todaPotential hlam, mul_zero, Real.exp_zero, sub_self, zero_div]
  · simp only [show k + 2 ∈ Finset.Icc 2 j from Finset.mem_Icc.mpr ⟨by omega, hk⟩, ↓reduceIte]
    rw [iteratedDeriv_todaPotential hlam (by omega) 0, mul_zero, Real.exp_zero, mul_one, sub_self]

/-- The Taylor truncations `\mathcal{T}_j` converge uniformly to `todaPotential lam` on bounded `I`
(`\lambda \ne 0`). -/
theorem tendstoUniformlyOn_todaTrunc_todaPotential {lam : ℝ} (hlam : lam ≠ 0)
    {I : Set ℝ} (hI : Bornology.IsBounded I) :
    TendstoUniformlyOn (fun j ↦ todaTrunc lam j) (todaPotential lam) Filter.atTop I := by
  obtain ⟨M, _, hI_M⟩ := hI.exists_pos_norm_le
  let R : ℝ := |lam| * M
  have hexp_sum : ∀ x : ℝ, HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := fun x ↦ by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hrem : Tendsto (fun j : ℕ ↦
      (Real.exp R - ∑ k ∈ Finset.range (j + 1), R ^ k / (k.factorial : ℝ)) / lam ^ 2)
      Filter.atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ ↦ Real.exp R - ∑ k ∈ Finset.range (j + 1), R ^ k / k.factorial)
        Filter.atTop (𝓝 (Real.exp R - Real.exp R)) :=
      tendsto_const_nhds.sub ((hexp_sum R).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
    rw [sub_self] at h2; simpa using h2.div_const (lam ^ 2)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Filter.eventually_ge_atTop 1, hrem.eventually (gt_mem_nhds hε)] with j hj hjε ξ hξ
  let x : ℝ := lam * ξ
  have hxR : |x| ≤ R := by
    dsimp [x, R]; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs ξ ▸ hI_M ξ hξ) (abs_nonneg lam)
  have hsplit_sum :
      ∑ k ∈ Finset.range (j + 1), x ^ k / k.factorial = 1 + x + lam ^ 2 * todaTrunc lam j ξ := by
    have hIcc : Finset.Icc 2 j = (Finset.range (j + 1)).filter (2 ≤ ·) := by
      ext k; simp [Finset.mem_Icc, Finset.mem_range]; omega
    have hnot :
        ∑ k ∈ (Finset.range (j + 1)).filter (¬ 2 ≤ ·), x ^ k / (k.factorial : ℝ) = 1 + x := by
      rw [show (Finset.range (j + 1)).filter (¬ 2 ≤ ·) = ({0, 1} : Finset ℕ) by
        ext k; simp [Finset.mem_range]; omega, Finset.sum_pair (by decide)]; simp
    have hge2 : ∑ k ∈ Finset.Icc 2 j, x ^ k / (k.factorial : ℝ) = lam ^ 2 * todaTrunc lam j ξ := by
      rw [todaTrunc_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlam_pow : lam ^ k = lam ^ 2 * lam ^ (k - 2) := by
        conv_lhs => rw [← Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1, pow_add]
      dsimp [x]; rw [mul_pow, hlam_pow]; ring
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (j + 1)) (2 ≤ ·)
      (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ))).symm
    rw [← hIcc, hge2, hnot] at hpart; linarith
  have htail_x := (hasSum_nat_add_iff' (j + 1)).mpr (hexp_sum x)
  have htail_R := (hasSum_nat_add_iff' (j + 1)).mpr (hexp_sum R)
  have hnorm_le : |Real.exp x - ∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ)| ≤
      Real.exp R - ∑ k ∈ Finset.range (j + 1), R ^ k / (k.factorial : ℝ) := by
    refine le_of_tendsto_of_tendsto htail_x.tendsto_sum_nat.abs htail_R.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun m _ ↦ ?_))
    have hfac_pos : (0 : ℝ) < ((m + (j + 1)).factorial : ℝ) := by positivity
    rw [abs_div, abs_of_pos hfac_pos, abs_pow]; gcongr
  rw [Real.dist_eq, show todaPotential lam ξ - todaTrunc lam j ξ =
      (Real.exp x - ∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ)) / lam ^ 2 by
      rw [todaPotential_def, hsplit_sum]; dsimp [x]; field_simp [hlam]; ring,
    abs_div, abs_of_pos (sq_pos_of_ne_zero hlam)]
  exact (div_le_div_of_nonneg_right hnorm_le (sq_nonneg lam)).trans_lt hjε

end QuantitativeComparison


end Papers.arxiv_2307_00596
