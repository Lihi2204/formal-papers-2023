module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Broadhurst, Stephan Ohlmeyer,
   "Dickman multiple polylogarithms and the Lindemann-Furry letters", arXiv:2305.00563,
   https://arxiv.org/abs/2305.00563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00563.CharltonExpansion
public import Papers.arxiv_2305_00563.FurryPolylog

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2305_00563.DickmanAsymptotics

/-!
# Weight-$4$ Evaluation of $P_4(u)$ (Theorem 5) and the Integer Relation for $16 H_4(1/2)$

This module formalizes the weight-$4$ reduction of the Furry probability $P_4(u)$, the resulting
integer relation for $16 H_4(1/2)$, and the combined Charlton multiple-polylogarithm evaluation of
$P_4(u)$ for $u > 4$ from David Broadhurst and Stephan Ohlmeyer, *Dickman multiple polylogarithms
and the Lindemann--Furry letters* (`arXiv:2305.00563`,
`whf19.tex`):

* **Theorem 5** (Eq. ): for every $u \ge 4$ with $y = 1 / (u - 2)$,
  $P_4(u) = P_3(u - 1)\log u + \frac{\zeta_2}{4}(2\,\mathrm{Li}_2(1 - 1/u) + \log^2 u)
  - E_4(y) - H_4(y)$, proved by showing the difference has zero derivative on $(4, \infty)$ via
  the weight-$3$ identity Eq. , vanishes as $u \to \infty$ via the quantitative
  $O(u^{-1/2})$ asymptotics of $P_3$ and $P_4$, and extends to $u = 4$ by right continuity;
* **Eq. **: evaluating Theorem 5 at $u = 4$ ($y = 1/2$, $P_4(4) = P_3(3) = 0$) and
  reducing $\mathrm{Li}_2(3/4)$ and $\mathrm{Li}_k(-1/2)$ ($k = 1, 2, 3$) yields the exact
  integer relation for $16 H_4(1/2)$;
* **Combined Charlton evaluation**: substituting `weightFourH4_eq_charlton` into Theorem 5 gives
  a direct evaluation of $P_4(u)$ for all $u > 4$ in terms of classical polylogarithms and
  Charlton's multiple-polylogarithm coefficients `charltonC2`, `charltonC3`, and `charltonC4`.

## Main declarations

- `Papers.arxiv_2305_00563.theorem5_furryP_four`: Theorem 5 (Eq. ), weight-$4$
  evaluation of $P_4(u)$ for $u \ge 4$
- `Papers.arxiv_2305_00563.weightFourH4_one_half`: Eq. , exact integer relation
  for $16 H_4(1/2)$
- `Papers.arxiv_2305_00563.furryP_four_charlton`: combined evaluation of $P_4(u)$ for $u > 4$
  using Charlton's expansion of $H_4(1 / (u - 2))$

## Source correspondence

Corresponds to `whf19.tex` (`arXiv:2305.00563`):
- Theorem 5, Eq.  and its proof (lines 239--242, 444--452): `theorem5_furryP_four`
- Eq.  (lines 453--460): `weightFourH4_one_half`
- Eqs.  and -- (lines 239--271): `furryP_four_charlton`

## Formalization Notes

None for Theorem 5 or Eq. ; `furryP_four_charlton` uses the repaired coefficient
`charltonC4` from `Papers/arxiv_2305_00563/CharltonExpansion.lean` (resolving the sign of the
seventh term in Eq. , line 266).
-/

@[expose] public section

namespace Papers.arxiv_2305_00563

open Filter MultipleZeta Set
open scoped Topology

/-! ### Private Analytic Helpers for Theorem 5 -/

section Helpers

private lemma tendsto_log_pow_mul_rpow_neg_atTop (m : ℕ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ Real.log t ^ m * t ^ (-p)) atTop (𝓝 0) := by
  let α : ℝ := p / (2 * ((m : ℝ) + 1))
  have hα_pos : 0 < α := by positivity
  have hmα : (m : ℝ) * α ≤ p / 2 := by
    dsimp only [α]
    have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hdom : Tendsto (fun t : ℝ ↦ (α⁻¹) ^ m * t ^ (-(p / 2))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (half_pos hp)).const_mul ((α⁻¹) ^ m)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t (ht : 1 ≤ t)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hlog_le : Real.log t ≤ α⁻¹ * t ^ α := by
    have h1 : Real.log (t ^ α) ≤ t ^ α :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos α)).trans (by linarith)
    rw [Real.log_rpow ht_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hα_pos).le
    rwa [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hmul
  rw [Real.norm_of_nonneg
    (mul_nonneg (pow_nonneg (Real.log_nonneg ht) m) (Real.rpow_pos_of_pos ht_pos _).le)]
  calc
    Real.log t ^ m * t ^ (-p)
      ≤ (α⁻¹ * t ^ α) ^ m * t ^ (-p) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.log_nonneg ht) hlog_le m) (Real.rpow_pos_of_pos ht_pos _).le
    _ = (α⁻¹) ^ m * (t ^ ((m : ℝ) * α) * t ^ (-p)) := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht_pos.le,
          mul_comm α (m : ℝ), mul_assoc]
    _ ≤ (α⁻¹) ^ m * (t ^ (p / 2) * t ^ (-p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le ht hmα) (Real.rpow_pos_of_pos ht_pos _).le)
          (by positivity)
    _ = (α⁻¹) ^ m * t ^ (-(p / 2)) := by
        rw [← Real.rpow_add ht_pos]; congr 2; ring

private lemma abs_log_sub_log_sub_le {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ t) :
    |Real.log (t - a) - Real.log t| ≤ 2 * a / t := by
  have ht_pos : 0 < t := by linarith
  have hta_pos : 0 < t - a := by linarith
  have hle : Real.log (t - a) ≤ Real.log t := Real.log_le_log hta_pos (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, ← Real.log_div ht_pos.ne' hta_pos.ne']
  have h1 : Real.log (t / (t - a)) ≤ t / (t - a) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht_pos hta_pos)
  have h2 : t / (t - a) - 1 = a / (t - a) := by field_simp [hta_pos.ne']; ring
  have h3 : a / (t - a) ≤ 2 * a / t := by
    rw [div_le_div_iff₀ hta_pos ht_pos]; nlinarith
  linarith

private lemma tendsto_log_sub_pow_succ_mul_log_pow {a : ℝ} (ha : 0 < a) (m k : ℕ) :
    Tendsto
      (fun t : ℝ ↦ Real.log (t - a) ^ (m + 1) * Real.log t ^ k - Real.log t ^ (m + 1 + k))
      atTop (𝓝 0) := by
  let C : ℝ := 2 * a * ((m + 1 : ℕ) : ℝ)
  have hdom : Tendsto (fun t : ℝ ↦ C * (Real.log t ^ (m + k) * t ^ (-(1 : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_log_pow_mul_rpow_neg_atTop (m + k) one_pos).const_mul C
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (max (2 * a) (a + 1))] with t ht
  have h2a : 2 * a ≤ t := (le_max_left _ _).trans ht
  have ha1 : a + 1 ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := by linarith
  have hlog_a_nn : 0 ≤ Real.log (t - a) := Real.log_nonneg (by linarith)
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (t - a) ≤ Real.log t := Real.log_le_log (by linarith) (by linarith)
  set S : ℝ := ∑ i ∈ Finset.range (m + 1), Real.log (t - a) ^ i * Real.log t ^ (m - i)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS_le : S ≤ ((m + 1 : ℕ) : ℝ) * Real.log t ^ m := by
    have hle : S ≤ ∑ _i ∈ Finset.range (m + 1), Real.log t ^ m :=
      Finset.sum_le_sum fun i hi ↦ by
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc
          Real.log (t - a) ^ i * Real.log t ^ (m - i)
            ≤ Real.log t ^ i * Real.log t ^ (m - i) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog_a_nn hlog_le i) (by positivity)
          _ = Real.log t ^ (i + (m - i)) := (pow_add _ _ _).symm
          _ = Real.log t ^ m := by congr 1; omega
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hle
  have hfac : Real.log (t - a) ^ (m + 1) * Real.log t ^ k - Real.log t ^ (m + 1 + k) =
      S * (Real.log (t - a) - Real.log t) * Real.log t ^ k := by
    have hgeom : S * (Real.log (t - a) - Real.log t) =
        Real.log (t - a) ^ (m + 1) - Real.log t ^ (m + 1) := by
      simpa only [S, Nat.add_sub_cancel] using geom_sum₂_mul (Real.log (t - a)) (Real.log t) (m + 1)
    rw [hgeom, pow_add]; ring
  rw [Real.norm_eq_abs, hfac, abs_mul, abs_mul, abs_of_nonneg hS_nn,
    abs_of_nonneg (pow_nonneg hlog_nn k)]
  have hbound := abs_log_sub_log_sub_le (a := a) (t := t) ha h2a
  calc
    S * |Real.log (t - a) - Real.log t| * Real.log t ^ k
      ≤ (((m + 1 : ℕ) : ℝ) * Real.log t ^ m) * (2 * a / t) * Real.log t ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hS_le hbound (abs_nonneg _) (by positivity)) (by positivity)
    _ = C * (Real.log t ^ (m + k) * t ^ (-(1 : ℝ))) := by
        dsimp only [C]; rw [pow_add, Real.rpow_neg_one]; field_simp [ht_pos.ne']

private lemma tendsto_furryP_three_sub_asymp_mul_log :
    Tendsto (fun t : ℝ ↦ (furryP 3 (t - 1) - dickmanAsympPoly 3 (t - 1)) * Real.log t)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_furryP_sub_dickmanAsympPoly_le 3
  have hdom : Tendsto (fun t : ℝ ↦
      (C * (2 : ℝ) ^ (1 / 2 : ℝ)) * (Real.log t ^ 1 * t ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_log_pow_mul_rpow_neg_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (C * (2 : ℝ) ^ (1 / 2 : ℝ))
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t (ht : 2 ≤ t)
  have ht_pos : 0 < t := by linarith
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hpow_le : (t - 1) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
    have h1 : (t - 1) ^ (-(1 / 2 : ℝ)) ≤ (t / 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos ht_pos) _)
        (Real.rpow_le_rpow (half_pos ht_pos).le (by linarith) (by norm_num))
    have h2 : (t / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow ht_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    exact h2 ▸ h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nn]
  calc
    |furryP 3 (t - 1) - dickmanAsympPoly 3 (t - 1)| * Real.log t
      ≤ (C * (t - 1) ^ (-(1 / 2 : ℝ))) * Real.log t :=
        mul_le_mul_of_nonneg_right (hbound (t - 1) (by linarith)) hlog_nn
    _ ≤ (C * ((2 : ℝ) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)))) * Real.log t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC.le) hlog_nn
    _ = (C * (2 : ℝ) ^ (1 / 2 : ℝ)) * (Real.log t ^ 1 * t ^ (-(1 / 2 : ℝ))) := by
        rw [pow_one]; ring

private lemma tendsto_one_div_sub_two_atTop :
    Tendsto (fun t : ℝ ↦ 1 / (t - 2)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id)
    exact h.congr fun t ↦ by simp [one_div, sub_eq_add_neg]
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with t (ht : 2 < t)
    exact one_div_pos.mpr (by linarith)

private lemma tendsto_polylog_two_one_sub_inv_atTop :
    Tendsto (fun t : ℝ ↦ polylog 2 (1 - 1 / t)) atTop (𝓝 (polylog 2 1)) := by
  have h1 : ContinuousWithinAt (polylog 2) (Icc (-1) 1) 1 :=
    (continuousOn_polylog_of_two_le le_rfl) 1 ⟨by norm_num, le_rfl⟩
  refine h1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
  · have hinv : Tendsto (fun t : ℝ ↦ 1 / t) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.congr fun t ↦ (one_div t).symm
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t (ht : 1 ≤ t)
    have hpos : 0 < 1 / t := one_div_pos.mpr (zero_lt_one.trans_le ht)
    have hle : 1 / t ≤ 1 := (div_le_one (zero_lt_one.trans_le ht)).mpr ht
    exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### Theorem 5, Eq. , and Charlton Evaluation of $P_4(u)$ -/

section WeightFourTheorems

/-- Weight-$4$ reduction of $P_4(u)$ in terms of $P_3(u - 1)$, $E_4$, and $H_4$: for every real
$u \ge 4$,
$P_4(u) = P_3(u - 1) \log u + \frac{\zeta_2}{4}\bigl(2\,\mathrm{Li}_2(1 - 1 / u) + \log^2 u\bigr)
- E_4\!\bigl(\frac{1}{u - 2}\bigr) - H_4\!\bigl(\frac{1}{u - 2}\bigr)$,
where $\zeta_2 = \mathrm{Li}_2(1)$. -/
theorem theorem5_furryP_four {u : ℝ} (hu : 4 ≤ u) :
    furryP 4 u =
      furryP 3 (u - 1) * Real.log u
        + (MultipleZeta.polylog 2 1 / 4) *
            (2 * MultipleZeta.polylog 2 (1 - 1 / u) + Real.log u ^ 2)
        - weightFourE4 (1 / (u - 2))
        - weightFourH4 (1 / (u - 2)) := by
  let g : ℝ → ℝ := fun t ↦
    furryP 4 t -
      (furryP 3 (t - 1) * Real.log t
        + (polylog 2 1 / 4) * (2 * polylog 2 (1 - 1 / t) + Real.log t ^ 2)
        - weightFourE4 (1 / (t - 2))
        - weightFourH4 (1 / (t - 2)))
  have hg_deriv : ∀ t ∈ Ioi (4 : ℝ), HasDerivAt g 0 t := by
    intro t (ht : 4 < t)
    have ht0 : 0 < t := by linarith
    have ht1 : 0 < t - 1 := by linarith
    have ht2 : 2 < t - 2 := by linarith
    set y : ℝ := 1 / (t - 2) with hy_def
    have hy0 : 0 < y := one_div_pos.mpr (by linarith)
    have hy_half : y < 1 / 2 := by
      rw [hy_def, div_lt_div_iff₀ (by linarith) two_pos]; linarith
    have hy1 : y < 1 := by linarith
    have hP4 : HasDerivAt (furryP 4) (furryP 3 (t - 1) / t) t :=
      hasDerivAt_furryP 3 (by norm_num; exact ht)
    have hP3 : HasDerivAt (fun x : ℝ ↦ furryP 3 (x - 1))
        (furryP 2 (t - 2) / (t - 1)) t := by
      have h := (hasDerivAt_furryP 2 (by norm_num; linarith : (2 + 1 : ℝ) < t - 1)).comp t
        ((hasDerivAt_id t).sub_const 1)
      refine h.congr_deriv ?_
      rw [mul_one, show t - 1 - 1 = t - 2 by ring]
    have hterm1 := hP3.mul (Real.hasDerivAt_log ht0.ne')
    have h1inv : HasDerivAt (fun x : ℝ ↦ 1 - 1 / x) ((t ^ 2)⁻¹) t := by
      have h := ((hasDerivAt_inv ht0.ne').congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ one_div x)).const_sub 1
      refine h.congr_deriv ?_; ring
    have h1t_pos : 0 < 1 - 1 / t := by
      rw [sub_pos, div_lt_one ht0]; linarith
    have h1t_abs : |1 - 1 / t| < 1 := by
      rw [abs_of_pos h1t_pos]; linarith [one_div_pos.mpr ht0]
    have hli2 : HasDerivAt (fun x : ℝ ↦ polylog 2 (1 - 1 / x))
        ((-Real.log (1 - (1 - 1 / t)) / (1 - 1 / t)) * (t ^ 2)⁻¹) t :=
      HasDerivAt.comp (h₂ := polylog 2) t
        (hasDerivAt_polylog_two h1t_pos.ne' h1t_abs) h1inv
    have hterm2 := ((hli2.const_mul (2 : ℝ)).add
      ((Real.hasDerivAt_log ht0.ne').pow 2)).const_mul (polylog 2 1 / 4)
    have hy_deriv : HasDerivAt (fun x : ℝ ↦ 1 / (x - 2)) (-((t - 2) ^ 2)⁻¹) t := by
      have h := (hasDerivAt_inv (by linarith : t - 2 ≠ 0)).comp t
        ((hasDerivAt_id t).sub_const 2)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ one_div (x - 2))).congr_deriv ?_
      ring
    have hE4 : HasDerivAt (fun x : ℝ ↦ weightFourE4 (1 / (x - 2)))
        ((Real.log y ^ 3 / (2 * y * (1 + y))) * (-((t - 2) ^ 2)⁻¹)) t :=
      HasDerivAt.comp (h₂ := weightFourE4) t (hasDerivAt_weightFourE4 hy0 hy1) hy_deriv
    have hH4 : HasDerivAt (fun x : ℝ ↦ weightFourH4 (1 / (x - 2)))
        (weightFourH4Integrand y * (-((t - 2) ^ 2)⁻¹)) t :=
      HasDerivAt.comp (h₂ := weightFourH4) t (hasDerivAt_weightFourH4 hy0 hy_half) hy_deriv
    refine (hP4.sub (((hterm1.add hterm2).sub hE4).sub hH4)).congr_deriv ?_
    have hP2 := furryP_two_eq (u := t - 2) (by linarith)
    have hlog_y : Real.log y = -Real.log (t - 2) := by rw [hy_def, one_div, Real.log_inv]
    have h1sub : 1 - (1 - 1 / t) = t⁻¹ := by rw [one_div]; ring
    have hy_div_12y : y / (1 + 2 * y) = t⁻¹ := by
      rw [hy_def]; field_simp [ht0.ne', show t - 2 ≠ 0 by linarith]; ring
    have h1y_eq : 1 + y = (t - 1) / (t - 2) := by
      rw [hy_def]; field_simp [show t - 2 ≠ 0 by linarith]; ring
    have hH4_val : weightFourH4Integrand y =
        ((2 * polylog 2 y + Real.log y ^ 2) / (1 + y) * Real.log (y / (1 + 2 * y)) -
          Real.log y ^ 3 / (1 + y)) / (2 * y) := by
      have hw3 := eq_w3_identity hy0 hy_half
      rw [(hasDerivAt_weightFourH4 hy0 hy_half).deriv] at hw3
      field_simp [hy0.ne'] at hw3 ⊢
      linarith
    rw [hH4_val, hP2, ← hy_def, h1sub, hy_div_12y, hlog_y, Real.log_inv, h1y_eq, pow_one, hy_def]
    have ht2_ne : t - 2 ≠ 0 := by linarith
    field_simp [ht0.ne', ht1.ne', ht2_ne]
    ring
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ furryP 4 t - dickmanAsympPoly 4 t) atTop (𝓝 0) :=
      furryP_asymptotic_expansion 4
    have h2 := tendsto_furryP_three_sub_asymp_mul_log
    have h3 := (tendsto_log_sub_pow_succ_mul_log_pow (a := 1) one_pos 0 1).const_mul
      ((1 / 2 : ℝ) * polylog 2 1)
    have h4 := (tendsto_log_sub_pow_succ_mul_log_pow (a := 1) one_pos 2 1).const_mul (1 / 6 : ℝ)
    have h5 : Tendsto (fun t : ℝ ↦ (polylog 2 1 / 2) * (polylog 2 (1 - 1 / t) - polylog 2 1))
        atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        (tendsto_polylog_two_one_sub_inv_atTop.sub_const (polylog 2 1)).const_mul (polylog 2 1 / 2)
    have h6 := tendsto_weightFourE4_sub_log_pow.comp tendsto_one_div_sub_two_atTop
    have h7 := (tendsto_log_sub_pow_succ_mul_log_pow (a := 2) (by norm_num) 3 0).const_mul
      (1 / 8 : ℝ)
    have h8 := tendsto_weightFourH4_nhdsGT_zero.comp tendsto_one_div_sub_two_atTop
    have hcomb : Tendsto (fun t : ℝ ↦
        (furryP 4 t - dickmanAsympPoly 4 t)
          - (furryP 3 (t - 1) - dickmanAsympPoly 3 (t - 1)) * Real.log t
          + ((1 / 2 : ℝ) * polylog 2 1) * (Real.log (t - 1) * Real.log t - Real.log t ^ 2)
          - (1 / 6 : ℝ) * (Real.log (t - 1) ^ 3 * Real.log t - Real.log t ^ 4)
          - (polylog 2 1 / 2) * (polylog 2 (1 - 1 / t) - polylog 2 1)
          + (weightFourE4 (1 / (t - 2)) -
              ((19 / 16 : ℝ) * polylog 4 1 + (1 / 8 : ℝ) * Real.log (1 / (t - 2)) ^ 4))
          + (1 / 8 : ℝ) * (Real.log (t - 2) ^ 4 - Real.log t ^ 4)
          + weightFourH4 (1 / (t - 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.reduceAdd, pow_one, pow_zero, mul_one, mul_zero,
        sub_zero, add_zero] using
        (((((((h1.sub h2).add h3).sub h4).sub h5).add h6).add h7).add h8)
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with t _
    dsimp only [g]
    have hlog_inv : Real.log (1 / (t - 2)) ^ 4 = Real.log (t - 2) ^ 4 := by
      rw [one_div, Real.log_inv]; ring
    rw [dickmanAsympPoly_three, dickmanAsympPoly_four, hlog_inv]
    linear_combination (1 / 2 : ℝ) * polylog_two_one_sq
  have hg_zero_of_gt : ∀ x : ℝ, 4 < x → g x = 0 := by
    intro x hx
    have hconst : ∀ t ∈ Ioi (4 : ℝ), g t = g x := fun t ht ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hg_deriv s hs).deriv) ht hx
    have hlim_const : Tendsto g atTop (𝓝 (g x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (4 : ℝ)] with t ht
      exact (hconst t ht).symm
    exact tendsto_nhds_unique hlim_const hg_lim
  rcases eq_or_lt_of_le hu with rfl | hgt
  · have hlim_zero : Tendsto g (𝓝[>] 4) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hg_zero_of_gt t ht).symm
    have hcont_at4 : ContinuousWithinAt g (Ioi 4) 4 := by
      have hP4c : ContinuousAt (furryP 4) 4 := (continuous_furryP (by omega)).continuousAt
      have hP3c : ContinuousAt (fun t : ℝ ↦ furryP 3 (t - 1) * Real.log t) 4 :=
        ((continuous_furryP (by omega)).comp (continuous_id.sub continuous_const)).continuousAt.mul
          (Real.continuousAt_log (by norm_num))
      have h1invc : ContinuousAt (fun t : ℝ ↦ 1 - 1 / t) 4 :=
        continuousAt_const.sub (continuousAt_const.div continuousAt_id (by norm_num))
      have hli2c : ContinuousAt (fun t : ℝ ↦ polylog 2 (1 - 1 / t)) 4 := by
        have hli : ContinuousAt (polylog 2) (1 - 1 / (4 : ℝ)) :=
          (hasDerivAt_polylog_two (by norm_num) (by norm_num)).continuousAt
        exact ContinuousAt.comp (g := polylog 2) (f := fun t : ℝ ↦ 1 - 1 / t) hli h1invc
      have hlogsqc : ContinuousAt (fun t : ℝ ↦ Real.log t ^ 2) 4 :=
        (Real.continuousAt_log (by norm_num)).pow 2
      have hyc : ContinuousAt (fun t : ℝ ↦ 1 / (t - 2)) 4 :=
        continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by norm_num)
      have hE4c : ContinuousAt (fun t : ℝ ↦ weightFourE4 (1 / (t - 2))) 4 := by
        have hE : ContinuousAt weightFourE4 (1 / ((4 : ℝ) - 2)) :=
          (hasDerivAt_weightFourE4 (by norm_num) (by norm_num)).continuousAt
        exact ContinuousAt.comp (g := weightFourE4) (f := fun t : ℝ ↦ 1 / (t - 2)) hE hyc
      have hH4c : ContinuousWithinAt (fun t : ℝ ↦ weightFourH4 (1 / (t - 2))) (Ioi 4) 4 := by
        have hH : ContinuousWithinAt weightFourH4 (Icc 0 (1 / 2)) (1 / ((4 : ℝ) - 2)) :=
          continuousOn_weightFourH4 (1 / ((4 : ℝ) - 2)) ⟨by norm_num, by norm_num⟩
        refine ContinuousWithinAt.comp (g := weightFourH4) (f := fun t : ℝ ↦ 1 / (t - 2))
          hH hyc.continuousWithinAt fun t (ht : 4 < t) ↦ ?_
        exact ⟨(one_div_pos.mpr (by linarith)).le,
          (div_le_div_iff₀ (by linarith) two_pos).mpr (by linarith)⟩
      exact hP4c.continuousWithinAt.sub
        (((hP3c.continuousWithinAt.add
          (continuousWithinAt_const.mul
            ((continuousWithinAt_const.mul hli2c.continuousWithinAt).add
              hlogsqc.continuousWithinAt))).sub hE4c.continuousWithinAt).sub hH4c)
    have hg4 : g 4 = 0 := tendsto_nhds_unique hcont_at4.tendsto hlim_zero
    dsimp only [g] at hg4
    linarith
  · have hgu := hg_zero_of_gt u hgt
    dsimp only [g] at hgu
    linarith

/-- Exact polylogarithmic relation for $16 H_4(1 / 2)$, obtained by evaluating
`theorem5_furryP_four` at $u = 4$ (where $P_4(4) = P_3(3) = 0$). -/
theorem weightFourH4_one_half :
    16 * weightFourH4 (1 / 2) =
      MultipleZeta.polylog 4 1
        + 48 * MultipleZeta.polylog 4 (-(1 / 2))
        - 8 * MultipleZeta.polylog 2 1 * MultipleZeta.polylog 2 (1 / 4)
        + (12 * MultipleZeta.polylog 3 (1 / 4)
            + 16 * MultipleZeta.polylog 2 1 * Real.log 3
            - 42 * MultipleZeta.polylog 3 1) * Real.log 2
        + (12 * MultipleZeta.polylog 2 (1 / 4)
            - 4 * MultipleZeta.polylog 2 1) * Real.log 2 ^ 2
        - 8 * Real.log 3 * Real.log 2 ^ 3
        + 10 * Real.log 2 ^ 4 := by
  have h5 := theorem5_furryP_four (u := 4) le_rfl
  have hP4 : furryP 4 4 = 0 := by simpa using furryP_self (k := 4) (by omega)
  have hP3 : furryP 3 (4 - 1) = 0 := by
    rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num]
    exact furryP_self (k := 3) (by omega)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, hlog4]; ring
  have hlog_34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), hlog4]
  have hlog_32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have hli2_34 : polylog 2 (3 / 4) =
      polylog 2 1 - polylog 2 (1 / 4) + 2 * Real.log 2 * Real.log 3 - 4 * Real.log 2 ^ 2 := by
    have h := polylog_two_add_polylog_two_one_sub (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, ← polylog_two_one,
      hlog_quarter, hlog_34] at h
    linarith
  have hli2_half :
      polylog 2 (1 / 2) = (1 / 2 : ℝ) * polylog 2 1 - (1 / 2 : ℝ) * Real.log 2 ^ 2 := by
    rw [polylog_two_one_half, polylog_two_one]; ring
  have hli2_neg_half : polylog 2 (-(1 / 2)) =
      (1 / 2 : ℝ) * polylog 2 (1 / 4) - (1 / 2 : ℝ) * polylog 2 1 +
        (1 / 2 : ℝ) * Real.log 2 ^ 2 := by
    have h := polylog_add_polylog_neg (k := 2) (z := (1 / 2 : ℝ)) (Or.inl ⟨le_rfl, by norm_num⟩)
    norm_num at h
    linarith [h, hli2_half]
  have hli3_neg_half : polylog 3 (-(1 / 2)) =
      (1 / 4 : ℝ) * polylog 3 (1 / 4) - (7 / 8 : ℝ) * polylog 3 1 +
        (1 / 2 : ℝ) * polylog 2 1 * Real.log 2 - (1 / 6 : ℝ) * Real.log 2 ^ 3 := by
    have h := polylog_add_polylog_neg (k := 3) (z := (1 / 2 : ℝ))
      (Or.inl ⟨by omega, by norm_num⟩)
    norm_num at h
    linarith [h, polylog_three_one_half]
  have hli1_neg_half : polylog 1 (-(1 / 2)) = Real.log 2 - Real.log 3 := by
    have h := polylog_one_eq_neg_log (z := -(1 / 2 : ℝ)) (by norm_num)
    rw [show (1 : ℝ) - -(1 / 2) = 3 / 2 by norm_num, hlog_32] at h
    linarith
  have hE4_half := weightFourE4_def (1 / 2)
  rw [hP4, hP3, zero_mul, zero_add, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show (1 : ℝ) / (4 - 2) = 1 / 2 by norm_num, hE4_half,
    hlog4, hlog_half, hli2_34, hli2_neg_half, hli3_neg_half, hli1_neg_half] at h5
  linear_combination 16 * h5 + 8 * polylog_two_one_sq

/-- Combined Charlton multiple-polylogarithm evaluation of $P_4(u)$ for every real $u > 4$ (with
the repaired coefficient `charltonC4`), substituting $y = 1 / (u - 2) \in (0, 1 / 2)$ into
`theorem5_furryP_four` and `weightFourH4_eq_charlton`. -/
theorem furryP_four_charlton {u : ℝ} (hu : 4 < u) :
    furryP 4 u =
      furryP 3 (u - 1) * Real.log u
        + (MultipleZeta.polylog 2 1 / 4) *
            (2 * MultipleZeta.polylog 2 (1 - 1 / u) + Real.log u ^ 2)
        - weightFourE4 (1 / (u - 2))
        - ((1 / 2 : ℝ) * charltonC2 (1 / (u - 2)) * Real.log (1 / (u - 2)) ^ 2 +
            charltonC3 (1 / (u - 2)) * Real.log (1 / (u - 2)) +
            charltonC4 (1 / (u - 2))) := by
  have hy0 : 0 < 1 / (u - 2) := one_div_pos.mpr (by linarith)
  have hy1 : 1 / (u - 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
  rw [theorem5_furryP_four hu.le, weightFourH4_eq_charlton hy0 hy1]

end WeightFourTheorems

end Papers.arxiv_2305_00563
