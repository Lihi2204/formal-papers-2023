module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "A useful inequality of
   inverse hyperbolic tangent", arXiv:2305.18348 (v1), https://arxiv.org/abs/2305.18348v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2305_18348.LogConvexity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Main Inverse Hyperbolic Tangent Inequality and Gu–Polyanskiy Conjecture

This module proves the strict sub-additivity bound $t_1 + t_2 + t_3 + t_1 t_2 t_3 <
f(t_1, t_2, t_3)$ whenever $t_1 + t_2 + t_3 + t_1 t_2 t_3 > 0$, derives the main trivariate
inequality for $\mathrm{artanh}$, establishes the four-orthant sign-averaging identity, and
deduces Conjecture 9 of Gu and Polyanskiy (both over $\mathbb{R}$ on $[0, 1)^3$ and over
$\mathrm{EReal}$ on $[0, 1]^3$).

## Main declarations

- `Papers.arxiv_2305_18348.self_add_cube_div_three_lt_artanh`: Taylor lower bound
  $t + t^3 / 3 < \mathrm{artanh}(t)$ on $(0, 1)$.
- `Papers.arxiv_2305_18348.poly_lt_artanhSum_of_pos`: strict inequality
  $t_1 + t_2 + t_3 + t_1 t_2 t_3 < f(t_1, t_2, t_3)$ on $(-1, 1)^3$ when
  $0 < t_1 + t_2 + t_3 + t_1 t_2 t_3$.
- `Papers.arxiv_2305_18348.main_inequality` and
  `Papers.arxiv_2305_18348.weightedMobiusArtanh_le_mul_weightedArtanhSum`: main inequality
  $G_\lambda(t_1, t_2, t_3) \le \lambda g(t_1, t_2, t_3)$ for $t_1, t_2, t_3 \in (-1, 1)$ and
  $\lambda \in [0, 1]$.
- `Papers.arxiv_2305_18348.sum_mul_artanh_eq_quarter_sum_weightedArtanhSum`: four-orthant
  decomposition $\sum_{i=1}^3 t_i \mathrm{artanh}(t_i) = \frac{1}{4}(g(t_1, t_2, t_3) +
  g(t_1, -t_2, t_3) + g(t_1, t_2, -t_3) + g(t_1, -t_2, -t_3))$.
- `Papers.arxiv_2305_18348.gu_polyanskiy_conjecture_nine` and
  `Papers.arxiv_2305_18348.gu_polyanskiy_conjecture_nine_ereal`: resolution of Conjecture 9 of
  Gu and Polyanskiy.
- `Papers.arxiv_2305_18348.main_inequality_half_witness`: non-degenerate evaluation at
  $(1/2, 1/2, 1/2)$ and $\lambda = 1/2$.

## Source correspondence

Formalizes Theorem 1, Proposition 2,
Corollary 3 (`\cite[Conjecture 9]{gu2023weak}`), and Lemma 10
of Kunal Marwaha, *A useful inequality of inverse hyperbolic tangent*, `arXiv:2305.18348v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18348

open Set

/-! ### Taylor bound and strict sub-additivity -/

/-- Taylor lower bound $t + t^3 / 3 < \mathrm{artanh}(t)$ for $t \in (0, 1)$. -/
theorem self_add_cube_div_three_lt_artanh {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t + t ^ 3 / 3 < Real.artanh t := by
  let ψ : ℝ → ℝ := fun s ↦ Real.artanh s - (s + s ^ 3 / 3)
  have hderiv : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt ψ ((1 - s ^ 2)⁻¹ - (1 + s ^ 2)) s := by
    intro s hs
    have h1 := Real.hasDerivAt_artanh hs
    have h2 : HasDerivAt (fun u : ℝ ↦ u + u ^ 3 / 3) (1 + s ^ 2) s := by
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * s ^ 2) s := by
        simpa using (hasDerivAt_pow 3 s)
      convert (hasDerivAt_id s).add (hpow.div_const 3) using 1
      · ext u; simp
      · ring
    exact h1.sub h2
  have hsub : Ico (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  have hmono : StrictMonoOn ψ (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun s hs ↦ (hderiv s (hsub hs)).continuousAt.continuousWithinAt)
      fun s hs ↦ ?_
    have hs0 : s ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Ico] at hs
    rw [(hderiv s (hsub (Ioo_subset_Ico_self hs0))).deriv]
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs0.1, hs0.2]
    have heq : (1 - s ^ 2)⁻¹ - (1 + s ^ 2) = s ^ 4 / (1 - s ^ 2) := by
      field_simp [h1s.ne']
      ring
    rw [heq]
    exact div_pos (pow_pos hs0.1 4) h1s
  have hlt := hmono ⟨le_rfl, zero_lt_one⟩ (Ioo_subset_Ico_self ht) ht.1
  dsimp only [ψ] at hlt
  simp only [Real.artanh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, sub_zero] at hlt
  linarith

private lemma two_var_add_lt_artanh_add {a b : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) (hab : 0 < a + b) :
    a + b < Real.artanh a + Real.artanh b := by
  let s : ℝ → ℝ := fun t ↦ a + t - Real.artanh a - Real.artanh t
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt s (1 - (1 - t ^ 2)⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ ↦ a + u - Real.artanh a) 1 t := by
      simpa using ((hasDerivAt_id t).const_add a).sub_const (Real.artanh a)
    exact h1.sub (Real.hasDerivAt_artanh ht)
  have hanti_neg : StrictAntiOn s (Ioc (-1) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc (-1) 0)
      (fun t ht ↦ (hderiv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    have ht0 : t ∈ Ioo (-1 : ℝ) 0 := by rwa [interior_Ioc] at ht
    rw [(hderiv t ⟨ht0.1, by linarith [ht0.2]⟩).deriv]
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht0.1, ht0.2]
    have heq : 1 - (1 - t ^ 2)⁻¹ = -(t ^ 2 / (1 - t ^ 2)) := by
      field_simp [h1t.ne']; ring
    rw [heq]
    have hpos : 0 < t ^ 2 / (1 - t ^ 2) := div_pos (sq_pos_of_ne_zero ht0.2.ne) h1t
    linarith
  have hanti_pos : StrictAntiOn s (Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1)
      (fun t ht ↦ (hderiv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    have ht0 : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Ico] at ht
    rw [(hderiv t ⟨by linarith [ht0.1], ht0.2⟩).deriv]
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht0.1, ht0.2]
    have heq : 1 - (1 - t ^ 2)⁻¹ = -(t ^ 2 / (1 - t ^ 2)) := by
      field_simp [h1t.ne']; ring
    rw [heq]
    have hpos : 0 < t ^ 2 / (1 - t ^ 2) := div_pos (sq_pos_of_ne_zero ht0.1.ne') h1t
    linarith
  have hs_neg_a : s (-a) = 0 := by
    dsimp only [s]
    rw [Real.artanh_neg_eq_neg_artanh]
    ring
  have hna_lt : -a < b := by linarith
  have hlt : s b < s (-a) := by
    rcases le_or_gt 0 (-a) with hle | hlt0
    · exact hanti_pos ⟨hle, by linarith [ha.1]⟩ ⟨by linarith, hb.2⟩ hna_lt
    · rcases le_or_gt b 0 with hb0 | hb0
      · exact hanti_neg ⟨by linarith [ha.2], hlt0.le⟩ ⟨hb.1, hb0⟩ hna_lt
      · have h1 : s b < s 0 := hanti_pos ⟨le_rfl, zero_lt_one⟩ ⟨hb0.le, hb.2⟩ hb0
        have h2 : s 0 < s (-a) := hanti_neg ⟨by linarith [ha.2], hlt0.le⟩ ⟨by norm_num, le_rfl⟩ hlt0
        exact lt_trans h1 h2
  dsimp only [s] at hlt
  linarith

/-- **Positivity implication**:
If $t_1, t_2, t_3 \in (-1, 1)$ satisfy $0 < t_1 + t_2 + t_3 + t_1 t_2 t_3$, then
$t_1 + t_2 + t_3 + t_1 t_2 t_3 < f(t_1, t_2, t_3)$. -/
theorem poly_lt_artanhSum_of_pos {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ Ioo (-1 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (-1 : ℝ) 1) (ht₃ : t₃ ∈ Ioo (-1 : ℝ) 1)
    (hpos : 0 < t₁ + t₂ + t₃ + t₁ * t₂ * t₃) :
    t₁ + t₂ + t₃ + t₁ * t₂ * t₃ < artanhSum t₁ t₂ t₃ := by
  by_cases ht₁0 : t₁ = 0
  · subst ht₁0
    rw [artanhSum_apply, Real.artanh_zero]
    have h := two_var_add_lt_artanh_add ht₂ ht₃ (by linarith)
    linarith
  by_cases ht₂0 : t₂ = 0
  · subst ht₂0
    rw [artanhSum_apply, Real.artanh_zero]
    have h := two_var_add_lt_artanh_add ht₁ ht₃ (by linarith)
    linarith
  by_cases ht₃0 : t₃ = 0
  · subst ht₃0
    rw [artanhSum_apply, Real.artanh_zero]
    have h := two_var_add_lt_artanh_add ht₁ ht₂ (by linarith)
    linarith
  have h12_pos : 0 < 1 + t₁ * t₂ := by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  let t₃Star : ℝ := -(t₁ + t₂) / (1 + t₁ * t₂)
  have ht₃Star_mem : t₃Star ∈ Ioo (-1 : ℝ) 1 := by
    have heq : t₃Star = ((-t₁) + (-t₂)) / (1 + (-t₁) * (-t₂)) := by
      dsimp only [t₃Star]; ring
    rw [heq]
    exact Real.add_div_one_add_mul_mem_Ioo ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
      ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
  have ht₃Star_lt : t₃Star < t₃ := by
    have hdiff : t₁ + t₂ + t₃ + t₁ * t₂ * t₃ = (1 + t₁ * t₂) * (t₃ - t₃Star) := by
      dsimp only [t₃Star]; field_simp [h12_pos.ne']; ring
    rw [hdiff] at hpos
    have hsub_pos : 0 < t₃ - t₃Star := (mul_pos_iff_of_pos_left h12_pos).mp hpos
    linarith
  let s : ℝ → ℝ := fun t ↦ t₁ + t₂ + t + t₁ * t₂ * t - artanhSum t₁ t₂ t
  have hs_star : s t₃Star = 0 := by
    dsimp only [s]
    rw [artanhSum_apply]
    have hpoly : t₁ + t₂ + t₃Star + t₁ * t₂ * t₃Star = 0 := by
      dsimp only [t₃Star]; field_simp [h12_pos.ne']; ring
    have hart : Real.artanh t₃Star = -(Real.artanh t₁ + Real.artanh t₂) := by
      have heq : t₃Star = -((t₁ + t₂) / (1 + t₁ * t₂)) := by dsimp only [t₃Star]; ring
      rw [heq, Real.artanh_neg_eq_neg_artanh, Real.artanh_add ht₁ ht₂]
    linarith
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt s ((t₁ * t₂ - (1 + t₁ * t₂) * t ^ 2) / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ ↦ t₁ + t₂ + u + t₁ * t₂ * u -
        (Real.artanh t₁ + Real.artanh t₂)) (1 + t₁ * t₂) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (1 + t₁ * t₂) * u +
          (t₁ + t₂ - (Real.artanh t₁ + Real.artanh t₂))) (1 + t₁ * t₂) t := by
        simpa using ((hasDerivAt_id t).const_mul (1 + t₁ * t₂)).add_const
          (t₁ + t₂ - (Real.artanh t₁ + Real.artanh t₂))
      convert hlin using 1
      ext u
      ring
    have h2 := h1.sub (Real.hasDerivAt_artanh ht)
    convert h2 using 1
    · ext u; simp [s]; ring
    · have h1t : (1 - t ^ 2) ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [h1t]
      ring
  suffices hlt : s t₃ < 0 by
    dsimp only [s] at hlt
    linarith
  rcases lt_or_gt_of_ne ht₁0 with ht₁_neg | ht₁_pos
  · rcases lt_or_gt_of_ne ht₂0 with ht₂_neg | ht₂_pos
    · -- Subcase `t₁ < 0` and `t₂ < 0`: `0 < t₃Star` and `s` is strictly antitone on `[t₃Star, 1)`.
      have ht₃Star_pos : 0 < t₃Star := by
        dsimp only [t₃Star]
        exact div_pos (by linarith) h12_pos
      have hsq_lt : (t₁ * t₂) / (1 + t₁ * t₂) < t₃Star ^ 2 := by
        dsimp only [t₃Star]
        rw [div_pow, div_lt_div_iff₀ h12_pos (sq_pos_of_pos h12_pos)]
        have h12_lt : t₁ * t₂ < 1 := by nlinarith [ht₁.1, ht₂.1]
        have ht12_pos : 0 < t₁ * t₂ := mul_pos_of_neg_of_neg ht₁_neg ht₂_neg
        have hquad : t₁ * t₂ * (1 + t₁ * t₂) < (-(t₁ + t₂)) ^ 2 := by
          nlinarith [sq_nonneg (t₁ - t₂)]
        simpa [sq, mul_assoc] using mul_lt_mul_of_pos_right hquad h12_pos
      have hanti : StrictAntiOn s (Ico t₃Star 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Ico t₃Star 1)
          (fun t ht ↦
            (hderiv t ⟨by linarith [ht₃Star_mem.1, ht.1], ht.2⟩).continuousAt.continuousWithinAt)
          fun t ht ↦ ?_
        have ht0 : t ∈ Ioo t₃Star 1 := by rwa [interior_Ico] at ht
        have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₃Star_mem.1, ht0.1], ht0.2⟩
        rw [(hderiv t ht_mem).deriv]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
        have ht_sq : t₃Star ^ 2 < t ^ 2 := by nlinarith [ht₃Star_pos, ht0.1]
        have hnum_neg : t₁ * t₂ - (1 + t₁ * t₂) * t ^ 2 < 0 := by
          have hmul := (div_lt_iff₀ h12_pos).mp (lt_trans hsq_lt ht_sq)
          linarith
        exact div_neg_of_neg_of_pos hnum_neg h1t
      rw [← hs_star]
      exact hanti ⟨le_rfl, ht₃Star_mem.2⟩ ⟨ht₃Star_lt.le, ht₃.2⟩ ht₃Star_lt
    · -- Subcase `t₁ < 0` and `t₂ > 0`: `t₁ * t₂ < 0`, so `s` is strictly antitone on `(-1, 1)`.
      have hprod_neg : t₁ * t₂ < 0 := mul_neg_of_neg_of_pos ht₁_neg ht₂_pos
      have hanti : StrictAntiOn s (Ioo (-1) 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo (-1) 1)
          (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
          fun t ht ↦ ?_
        have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := interior_subset ht
        rw [(hderiv t ht_mem).deriv]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
        have hnum_neg : t₁ * t₂ - (1 + t₁ * t₂) * t ^ 2 < 0 := by
          nlinarith [sq_nonneg t]
        exact div_neg_of_neg_of_pos hnum_neg h1t
      rw [← hs_star]
      exact hanti ht₃Star_mem ht₃ ht₃Star_lt
  · rcases lt_or_gt_of_ne ht₂0 with ht₂_neg | ht₂_pos
    · -- Subcase `t₁ > 0` and `t₂ < 0`: `t₁ * t₂ < 0`, so `s` is strictly antitone on `(-1, 1)`.
      have hprod_neg : t₁ * t₂ < 0 := mul_neg_of_pos_of_neg ht₁_pos ht₂_neg
      have hanti : StrictAntiOn s (Ioo (-1) 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo (-1) 1)
          (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
          fun t ht ↦ ?_
        have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := interior_subset ht
        rw [(hderiv t ht_mem).deriv]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
        have hnum_neg : t₁ * t₂ - (1 + t₁ * t₂) * t ^ 2 < 0 := by
          nlinarith [sq_nonneg t]
        exact div_neg_of_neg_of_pos hnum_neg h1t
      rw [← hs_star]
      exact hanti ht₃Star_mem ht₃ ht₃Star_lt
    · -- Subcase `t₁ > 0` and `t₂ > 0`.
      rcases lt_or_gt_of_ne ht₃0 with ht₃_neg | ht₃_pos
      · -- `t₃Star < t₃ < 0`: `s` decreases on `[t₃Star, rNeg]` and increases on `[rNeg, 0]`.
        have ht₃Star_neg : t₃Star < 0 := by
          dsimp only [t₃Star]
          exact div_neg_of_neg_of_pos (by linarith) h12_pos
        have hprod_pos : 0 < t₁ * t₂ := mul_pos ht₁_pos ht₂_pos
        have hratio_pos : 0 < t₁ * t₂ / (1 + t₁ * t₂) := div_pos hprod_pos h12_pos
        let rNeg : ℝ := -Real.sqrt (t₁ * t₂ / (1 + t₁ * t₂))
        have hrNeg_neg : rNeg < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr hratio_pos)
        have hrNeg_sq : rNeg ^ 2 = t₁ * t₂ / (1 + t₁ * t₂) := by
          dsimp only [rNeg]
          rw [neg_sq, Real.sq_sqrt hratio_pos.le]
        have hsq_lt : rNeg ^ 2 < t₃Star ^ 2 := by
          rw [hrNeg_sq]
          dsimp only [t₃Star]
          rw [div_pow, div_lt_div_iff₀ h12_pos (sq_pos_of_pos h12_pos)]
          have h12_lt : t₁ * t₂ < 1 := by nlinarith [ht₁.2, ht₂.2]
          have hquad : t₁ * t₂ * (1 + t₁ * t₂) < (-(t₁ + t₂)) ^ 2 := by
            nlinarith [sq_nonneg (t₁ - t₂)]
          simpa [sq, mul_assoc] using mul_lt_mul_of_pos_right hquad h12_pos
        have ht₃Star_lt_rNeg : t₃Star < rNeg := by
          by_contra hge
          push Not at hge
          have : t₃Star ^ 2 ≤ rNeg ^ 2 := by nlinarith [hrNeg_neg]
          linarith
        have hs_zero : s 0 < 0 := by
          have h2 := two_var_add_lt_artanh_add ht₁ ht₂ (by linarith)
          dsimp only [s]
          rw [artanhSum_apply, Real.artanh_zero]
          linarith
        rcases le_or_gt t₃ rNeg with hle | hgt
        · have hanti : StrictAntiOn s (Icc t₃Star rNeg) := by
            refine strictAntiOn_of_deriv_neg (convex_Icc t₃Star rNeg)
              (fun t ht ↦
                (hderiv t ⟨by linarith [ht₃Star_mem.1, ht.1],
                  by linarith [hrNeg_neg, ht.2]⟩).continuousAt.continuousWithinAt)
              fun t ht ↦ ?_
            have ht0 : t ∈ Ioo t₃Star rNeg := by rwa [interior_Icc] at ht
            have ht_mem : t ∈ Ioo (-1 : ℝ) 1 :=
              ⟨by linarith [ht₃Star_mem.1, ht0.1], by linarith [hrNeg_neg, ht0.2]⟩
            rw [(hderiv t ht_mem).deriv]
            have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
            have ht_sq : rNeg ^ 2 < t ^ 2 := by nlinarith [hrNeg_neg, ht0.2]
            have hnum_neg : t₁ * t₂ - (1 + t₁ * t₂) * t ^ 2 < 0 := by
              have hmul := (div_lt_iff₀ h12_pos).mp (hrNeg_sq ▸ ht_sq)
              linarith
            exact div_neg_of_neg_of_pos hnum_neg h1t
          rw [← hs_star]
          exact hanti ⟨le_rfl, ht₃Star_lt_rNeg.le⟩ ⟨ht₃Star_lt.le, hle⟩ ht₃Star_lt
        · have hmono : StrictMonoOn s (Icc rNeg 0) := by
            refine strictMonoOn_of_deriv_pos (convex_Icc rNeg 0)
              (fun t ht ↦
                (hderiv t ⟨by linarith [ht₃Star_mem.1, ht₃Star_lt_rNeg, ht.1],
                  by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
              fun t ht ↦ ?_
            have ht0 : t ∈ Ioo rNeg 0 := by rwa [interior_Icc] at ht
            have ht_mem : t ∈ Ioo (-1 : ℝ) 1 :=
              ⟨by linarith [ht₃Star_mem.1, ht₃Star_lt_rNeg, ht0.1], by linarith [ht0.2]⟩
            rw [(hderiv t ht_mem).deriv]
            have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
            have ht_sq : t ^ 2 < rNeg ^ 2 := by nlinarith [ht0.1, ht0.2]
            have hnum_pos : 0 < t₁ * t₂ - (1 + t₁ * t₂) * t ^ 2 := by
              have hmul := (lt_div_iff₀ h12_pos).mp (hrNeg_sq ▸ ht_sq)
              linarith
            exact div_pos hnum_pos h1t
          exact lt_trans (hmono ⟨hgt.le, ht₃_neg.le⟩ ⟨hrNeg_neg.le, le_rfl⟩ ht₃_neg) hs_zero
      · -- `t₁, t₂, t₃ > 0`: Taylor cubic lower bound.
        have hb₁ := self_add_cube_div_three_lt_artanh ⟨ht₁_pos, ht₁.2⟩
        have hb₂ := self_add_cube_div_three_lt_artanh ⟨ht₂_pos, ht₂.2⟩
        have hb₃ := self_add_cube_div_three_lt_artanh ⟨ht₃_pos, ht₃.2⟩
        dsimp only [s]
        rw [artanhSum_apply]
        have hsos : 0 ≤ (t₁ + t₂ + t₃) *
            ((t₁ - t₂) ^ 2 + (t₂ - t₃) ^ 2 + (t₃ - t₁) ^ 2) := by
          positivity
        have hid : 6 * (t₁ * t₂ * t₃ - (t₁ ^ 3 / 3 + t₂ ^ 3 / 3 + t₃ ^ 3 / 3)) =
            -(t₁ + t₂ + t₃) * ((t₁ - t₂) ^ 2 + (t₂ - t₃) ^ 2 + (t₃ - t₁) ^ 2) := by
          ring
        linarith

/-! ### Sign-flip symmetries and the main theorem -/

/-- Odd symmetry of `artanhSum` under simultaneous negation. -/
theorem artanhSum_neg (t₁ t₂ t₃ : ℝ) :
    artanhSum (-t₁) (-t₂) (-t₃) = -artanhSum t₁ t₂ t₃ := by
  simp only [artanhSum_apply, Real.artanh_neg_eq_neg_artanh]
  ring

/-- Even symmetry of `weightedArtanhSum` under simultaneous negation. -/
theorem weightedArtanhSum_neg (t₁ t₂ t₃ : ℝ) :
    weightedArtanhSum (-t₁) (-t₂) (-t₃) = weightedArtanhSum t₁ t₂ t₃ := by
  simp only [weightedArtanhSum_apply, artanhSum_neg]
  ring

/-- Odd symmetry of `mobiusArtanh` under simultaneous negation. -/
theorem mobiusArtanh_neg (lam t₁ t₂ t₃ : ℝ) :
    mobiusArtanh lam (-t₁) (-t₂) (-t₃) = -mobiusArtanh lam t₁ t₂ t₃ := by
  simp only [mobiusArtanh_apply]
  have harg : lam * (-t₁ + -t₂ + -t₃ + -t₁ * -t₂ * -t₃) /
      (1 + lam * (-t₁ * -t₂ + -t₂ * -t₃ + -t₃ * -t₁)) =
      -(lam * (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) /
        (1 + lam * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁))) := by
    have hnum : lam * (-t₁ + -t₂ + -t₃ + -t₁ * -t₂ * -t₃) =
        -(lam * (t₁ + t₂ + t₃ + t₁ * t₂ * t₃)) := by ring
    have hden : 1 + lam * (-t₁ * -t₂ + -t₂ * -t₃ + -t₃ * -t₁) =
        1 + lam * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) := by ring
    rw [hnum, hden, neg_div]
  rw [harg, Real.artanh_neg_eq_neg_artanh]

/-- Even symmetry of `weightedMobiusArtanh` under simultaneous negation. -/
theorem weightedMobiusArtanh_neg (lam t₁ t₂ t₃ : ℝ) :
    weightedMobiusArtanh lam (-t₁) (-t₂) (-t₃) = weightedMobiusArtanh lam t₁ t₂ t₃ := by
  simp only [weightedMobiusArtanh_apply, mobiusArtanh_neg]
  ring

/-- **Main inequality in bundled functional form**:
For any $t_1, t_2, t_3 \in (-1, 1)$ and $\lambda \in [0, 1]$,
$G_\lambda(t_1, t_2, t_3) \le \lambda g(t_1, t_2, t_3)$. -/
theorem weightedMobiusArtanh_le_mul_weightedArtanhSum {lam t₁ t₂ t₃ : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ht₁ : t₁ ∈ Ioo (-1 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (-1 : ℝ) 1) (ht₃ : t₃ ∈ Ioo (-1 : ℝ) 1) :
    weightedMobiusArtanh lam t₁ t₂ t₃ ≤ lam * weightedArtanhSum t₁ t₂ t₃ := by
  set P : ℝ := t₁ + t₂ + t₃ + t₁ * t₂ * t₃
  rcases lt_trichotomy P 0 with hneg | hzero | hpos
  · rw [← weightedMobiusArtanh_neg, ← weightedArtanhSum_neg]
    have hnt₁ : -t₁ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
    have hnt₂ : -t₂ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    have hnt₃ : -t₃ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₃.2], by linarith [ht₃.1]⟩
    have hnpos : 0 < -t₁ + -t₂ + -t₃ + -t₁ * -t₂ * -t₃ := by
      have : -t₁ + -t₂ + -t₃ + -t₁ * -t₂ * -t₃ = -P := by dsimp only [P]; ring
      linarith
    have hlt := poly_lt_artanhSum_of_pos hnt₁ hnt₂ hnt₃ hnpos
    have hF := mobiusArtanh_le_mul_artanhSum hlam hnt₁ hnt₂ hnt₃ hnpos hlt
    rw [weightedMobiusArtanh_apply, weightedArtanhSum_apply]
    nlinarith
  · simp [weightedMobiusArtanh_apply, weightedArtanhSum_apply, P, hzero]
  · have hlt := poly_lt_artanhSum_of_pos ht₁ ht₂ ht₃ hpos
    have hF := mobiusArtanh_le_mul_artanhSum hlam ht₁ ht₂ ht₃ hpos hlt
    rw [weightedMobiusArtanh_apply, weightedArtanhSum_apply]
    nlinarith

/-- **Main theorem**:
For any $t_1, t_2, t_3 \in (-1, 1)$ and $\lambda \in [0, 1]$,
$$(t_1 + t_2 + t_3 + t_1 t_2 t_3)\, \mathrm{artanh}\!\left(
\frac{\lambda(t_1 + t_2 + t_3 + t_1 t_2 t_3)}{1 + \lambda(t_1 t_2 + t_2 t_3 + t_3 t_1)}\right)
\le \lambda (t_1 + t_2 + t_3 + t_1 t_2 t_3) \sum_{i=1}^3 \mathrm{artanh}(t_i).$$ -/
theorem main_inequality {t₁ t₂ t₃ lam : ℝ}
    (ht₁ : t₁ ∈ Ioo (-1 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (-1 : ℝ) 1) (ht₃ : t₃ ∈ Ioo (-1 : ℝ) 1)
    (hlam : lam ∈ Icc (0 : ℝ) 1) :
    (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) *
        Real.artanh (lam * (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) /
          (1 + lam * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁))) ≤
      lam * (t₁ + t₂ + t₃ + t₁ * t₂ * t₃) *
        (Real.artanh t₁ + Real.artanh t₂ + Real.artanh t₃) := by
  simpa [weightedMobiusArtanh_apply, mobiusArtanh_apply, weightedArtanhSum_apply,
    artanhSum_apply, mul_assoc] using
    weightedMobiusArtanh_le_mul_weightedArtanhSum hlam ht₁ ht₂ ht₃

/-! ### Four-orthant decomposition and Gu–Polyanskiy Conjecture 9 -/

/-- **Four-orthant sign-averaging identity**:
For any $t_1, t_2, t_3 \in \mathbb{R}$,
$$\sum_{i=1}^3 t_i \cdot \mathrm{artanh}(t_i) = \frac{1}{4}\bigl(
g(t_1, t_2, t_3) + g(t_1, -t_2, t_3) + g(t_1, t_2, -t_3) + g(t_1, -t_2, -t_3)\bigr).$$ -/
theorem sum_mul_artanh_eq_quarter_sum_weightedArtanhSum (t₁ t₂ t₃ : ℝ) :
    t₁ * Real.artanh t₁ + t₂ * Real.artanh t₂ + t₃ * Real.artanh t₃ =
      1 / 4 * (weightedArtanhSum t₁ t₂ t₃ + weightedArtanhSum t₁ (-t₂) t₃ +
        weightedArtanhSum t₁ t₂ (-t₃) + weightedArtanhSum t₁ (-t₂) (-t₃)) := by
  simp only [weightedArtanhSum_apply, artanhSum_apply, Real.artanh_neg_eq_neg_artanh]
  ring

/-- **Conjecture 9 of Gu and Polyanskiy on $[0, 1) \times [0, 1)^3$** (Corollary 3):
For $\lambda \in [0, 1]$ and $\theta_1, \theta_2, \theta_3 \in [0, 1)$,
$$\frac{1}{4}\bigl(G_\lambda(\theta_1, \theta_2, \theta_3) +
G_\lambda(\theta_1, -\theta_2, \theta_3) + G_\lambda(\theta_1, \theta_2, -\theta_3) +
G_\lambda(\theta_1, -\theta_2, -\theta_3)\bigr)
\le \lambda \sum_{i=1}^3 \theta_i \cdot \mathrm{artanh}(\theta_i).$$ -/
theorem gu_polyanskiy_conjecture_nine {lam θ₁ θ₂ θ₃ : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hθ₁ : θ₁ ∈ Ico (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Ico (0 : ℝ) 1) (hθ₃ : θ₃ ∈ Ico (0 : ℝ) 1) :
    1 / 4 * (weightedMobiusArtanh lam θ₁ θ₂ θ₃ + weightedMobiusArtanh lam θ₁ (-θ₂) θ₃ +
        weightedMobiusArtanh lam θ₁ θ₂ (-θ₃) + weightedMobiusArtanh lam θ₁ (-θ₂) (-θ₃)) ≤
      lam * (θ₁ * Real.artanh θ₁ + θ₂ * Real.artanh θ₂ + θ₃ * Real.artanh θ₃) := by
  have hθ₁' : θ₁ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hθ₁.1], hθ₁.2⟩
  have hθ₂' : θ₂ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hθ₂.1], hθ₂.2⟩
  have hθ₃' : θ₃ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hθ₃.1], hθ₃.2⟩
  have hnθ₂' : -θ₂ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hθ₂.2], by linarith [hθ₂.1]⟩
  have hnθ₃' : -θ₃ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hθ₃.2], by linarith [hθ₃.1]⟩
  have h1 := weightedMobiusArtanh_le_mul_weightedArtanhSum hlam hθ₁' hθ₂' hθ₃'
  have h2 := weightedMobiusArtanh_le_mul_weightedArtanhSum hlam hθ₁' hnθ₂' hθ₃'
  have h3 := weightedMobiusArtanh_le_mul_weightedArtanhSum hlam hθ₁' hθ₂' hnθ₃'
  have h4 := weightedMobiusArtanh_le_mul_weightedArtanhSum hlam hθ₁' hnθ₂' hnθ₃'
  rw [sum_mul_artanh_eq_quarter_sum_weightedArtanhSum]
  linarith

/-- Extended-real inverse hyperbolic tangent taking value $\top$ ($+\infty$) at $x = 1$ and
$(\mathrm{artanh}(x) : \mathrm{EReal})$ otherwise. -/
@[expose] noncomputable def extendedArtanh (x : ℝ) : EReal :=
  if x = 1 then ⊤ else (Real.artanh x : EReal)

/-- Definitional formula for `extendedArtanh`. -/
theorem extendedArtanh_def :
    extendedArtanh = fun x ↦ if x = 1 then (⊤ : EReal) else (Real.artanh x : EReal) := rfl

/-- Evaluation of `extendedArtanh` at `1`. -/
@[simp, grind =]
lemma extendedArtanh_one : extendedArtanh 1 = ⊤ := by
  simp [extendedArtanh]

/-- Evaluation of `extendedArtanh` away from `1`. -/
@[simp, grind =]
lemma extendedArtanh_of_ne_one {x : ℝ} (hx : x ≠ 1) :
    extendedArtanh x = (Real.artanh x : EReal) := by
  simp [extendedArtanh, hx]

private lemma extendedArtanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ extendedArtanh x := by
  by_cases hx1 : x = 1
  · subst hx1; simp
  · rw [extendedArtanh_of_ne_one hx1]
    exact EReal.coe_nonneg.mpr (Real.artanh_nonneg hx)

/-- **Conjecture 9 of Gu and Polyanskiy on $[0, 1]^4$ in $\mathrm{EReal}$** (Corollary 3):
Including the boundary $\theta_i = 1$ where $\mathrm{artanh}(1) = +\infty$, for all
$\lambda, \theta_1, \theta_2, \theta_3 \in [0, 1]$,
$$\frac{1}{4}\bigl(G_\lambda(\theta_1, \theta_2, \theta_3) +
G_\lambda(\theta_1, -\theta_2, \theta_3) + G_\lambda(\theta_1, \theta_2, -\theta_3) +
G_\lambda(\theta_1, -\theta_2, -\theta_3)\bigr)
\le \lambda \sum_{i=1}^3 \theta_i \cdot \mathrm{extendedArtanh}(\theta_i).$$ -/
theorem gu_polyanskiy_conjecture_nine_ereal {lam θ₁ θ₂ θ₃ : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hθ₁ : θ₁ ∈ Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) 1) (hθ₃ : θ₃ ∈ Icc (0 : ℝ) 1) :
    ((1 / 4 * (weightedMobiusArtanh lam θ₁ θ₂ θ₃ + weightedMobiusArtanh lam θ₁ (-θ₂) θ₃ +
        weightedMobiusArtanh lam θ₁ θ₂ (-θ₃) + weightedMobiusArtanh lam θ₁ (-θ₂) (-θ₃)) : ℝ) :
        EReal) ≤
      (lam : EReal) * ((θ₁ : EReal) * extendedArtanh θ₁ +
        (θ₂ : EReal) * extendedArtanh θ₂ + (θ₃ : EReal) * extendedArtanh θ₃) := by
  by_cases h1 : θ₁ = 1 ∨ θ₂ = 1 ∨ θ₃ = 1
  · rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
    · simp [weightedMobiusArtanh_apply, mobiusArtanh_apply]
    · have hsum_top : (θ₁ : EReal) * extendedArtanh θ₁ +
          (θ₂ : EReal) * extendedArtanh θ₂ + (θ₃ : EReal) * extendedArtanh θ₃ = ⊤ := by
        have ht₁_nn : 0 ≤ (θ₁ : EReal) * extendedArtanh θ₁ :=
          mul_nonneg (EReal.coe_nonneg.mpr hθ₁.1) (extendedArtanh_nonneg hθ₁.1)
        have ht₂_nn : 0 ≤ (θ₂ : EReal) * extendedArtanh θ₂ :=
          mul_nonneg (EReal.coe_nonneg.mpr hθ₂.1) (extendedArtanh_nonneg hθ₂.1)
        have ht₃_nn : 0 ≤ (θ₃ : EReal) * extendedArtanh θ₃ :=
          mul_nonneg (EReal.coe_nonneg.mpr hθ₃.1) (extendedArtanh_nonneg hθ₃.1)
        rcases h1 with rfl | rfl | rfl
        · simp only [EReal.coe_one, extendedArtanh_one, one_mul]
          rw [EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ht₂_nn)),
            EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ht₃_nn))]
        · simp only [EReal.coe_one, extendedArtanh_one, one_mul]
          rw [EReal.add_top_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ht₁_nn)),
            EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ht₃_nn))]
        · simp only [EReal.coe_one, extendedArtanh_one, one_mul]
          rw [EReal.add_top_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
            (add_nonneg ht₁_nn ht₂_nn)))]
      rw [hsum_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hlam_pos)]
      exact le_top
  · push Not at h1
    rcases h1 with ⟨hne₁, hne₂, hne₃⟩
    rw [extendedArtanh_of_ne_one hne₁, extendedArtanh_of_ne_one hne₂,
      extendedArtanh_of_ne_one hne₃]
    have hreal := gu_polyanskiy_conjecture_nine hlam
      ⟨hθ₁.1, lt_of_le_of_ne hθ₁.2 hne₁⟩
      ⟨hθ₂.1, lt_of_le_of_ne hθ₂.2 hne₂⟩
      ⟨hθ₃.1, lt_of_le_of_ne hθ₃.2 hne₃⟩
    exact_mod_cast hreal

/-! ### Non-trivial intended-domain witness -/

/-- Concrete intended-domain evaluation at $(t_1, t_2, t_3) = (1/2, 1/2, 1/2)$ and $\lambda = 1/2$,
confirming both sides are strictly positive and the inequality holds. -/
theorem main_inequality_half_witness :
    0 < weightedMobiusArtanh (1 / 2) (1 / 2) (1 / 2) (1 / 2) ∧
      weightedMobiusArtanh (1 / 2) (1 / 2) (1 / 2) (1 / 2) ≤
        1 / 2 * weightedArtanhSum (1 / 2) (1 / 2) (1 / 2) := by
  have hmem : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hlam : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨?_, weightedMobiusArtanh_le_mul_weightedArtanhSum hlam hmem hmem hmem⟩
  rw [weightedMobiusArtanh_apply, mobiusArtanh_apply]
  have harg : (1 / 2 : ℝ) * (1 / 2 + 1 / 2 + 1 / 2 + 1 / 2 * (1 / 2) * (1 / 2)) /
      (1 + 1 / 2 * (1 / 2 * (1 / 2) + 1 / 2 * (1 / 2) + 1 / 2 * (1 / 2))) = 13 / 22 := by
    norm_num
  rw [harg]
  have hart_pos : 0 < Real.artanh (13 / 22 : ℝ) := Real.artanh_pos (by norm_num)
  nlinarith

end Papers.arxiv_2305_18348
