module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Estimates of size of cycle in a predator-prey system II", arXiv:2311.16735 (v1),
   https://arxiv.org/abs/2311.16735. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.16735/README.md.
-/

public import Papers.arxiv_2311_16735.CycleDecomposition
public import Papers.arxiv_2311_16735.Region4Monotonicity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Region 4 Case Bounds and Proof of Lemma 4.1 (`le:step1`)

Formalizes the concrete exponential-polynomial upper estimates `\hat\eta(m)` (`Eqs. (4.12)–(4.13)` /
`eq:etatjohej1`, `eq:etatjohej11`) and proves **Lemma 4.1 (`le:step1`)** of Lundström–Söderbacka
(`arXiv:2311.16735v1`): under `IsSmallParam` and `0.8 ≤ s₀ < 1`, the Region 4 trajectory crosses
`s = 0.7` before exiting Region 4 (`0.7 < s₄`) with `x_γ < \hat\eta(m)`.

## Main declarations

* `Papers.«arxiv-2311.16735».Params.lvRatioApprox₂_lt_of_bound`, `Params.x1Simp_le_xmaxLower`
* `Papers.«arxiv-2311.16735».Params.etaHat1`, `Params.etaHat2`, `Params.etaHat1_lt`
* `Papers.«arxiv-2311.16735».Params.CycleCrossings.lemma4_1_step1` (`le:step1`)

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 4 ("Estimates in Region 4", lines 1612–1622 and 2052–2238): Lemma 4.1 (`le:step1`) and
    Eqs. `eq:etatjohej1`–`eq:etatjohej11`.

## Formalization notes

In the informal proof of Lemma 4.1 (`le:step1`) on line 2216, the intermediate inequality
`0.08 ≤ (1 - k) h(s_γ)` for `k = 2/3, s_γ = 0.7` (`(1 - 2/3) h(0.7) = 0.07 + 0.1 a`) holds
only at `a = 0.1`; we establish the sharper uniform bound `barEta < 0.07 < (1 - 2/3) h(0.7)`
for all `a ∈ (0, 0.1]`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2311_16735

namespace Params

/-! ### 1. Rational Exponential Taylor Enclosures and `lvRatioApprox₂` Upper Criterion -/

/-- Degree-8 Maclaurin partial sum of `exp t` used for rational Taylor enclosures. -/
noncomputable def expPoly9 (t : ℝ) : ℝ :=
  1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 +
    t ^ 7 / 5040 + t ^ 8 / 40320

theorem expPoly9_def (t : ℝ) : expPoly9 t =
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 +
      t ^ 7 / 5040 + t ^ 8 / 40320 := rfl

private lemma expPoly9_eq_sum (t : ℝ) :
    ∑ m ∈ Finset.range 9, t ^ m / ↑m.factorial = expPoly9 t := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, zero_add]
  dsimp [expPoly9]
  ring

theorem exp_le_taylor4 {x : ℝ} (hx : |x / 4| ≤ 1) :
    Real.exp x ≤ (expPoly9 (x / 4) + |x / 4| ^ 9 * (10 / (362880 * 9))) ^ 4 := by
  have h1 := Real.exp_bound hx (by norm_num : 0 < 9)
  have hfact : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [expPoly9_eq_sum, hfact] at h1
  have h2 : Real.exp (x / 4) ≤ expPoly9 (x / 4) + |x / 4| ^ 9 * (10 / (362880 * 9)) := by
    have := (abs_sub_le_iff.mp h1).1
    norm_num at this ⊢
    linarith
  have h4 := pow_le_pow_left₀ (Real.exp_pos (x / 4)).le h2 4
  have heq : (Real.exp (x / 4)) ^ (4 : ℕ) = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

theorem taylor4_le_exp {x : ℝ} (hx : |x / 4| ≤ 1)
    (hl_nn : 0 ≤ expPoly9 (x / 4) - |x / 4| ^ 9 * (10 / (362880 * 9))) :
    (expPoly9 (x / 4) - |x / 4| ^ 9 * (10 / (362880 * 9))) ^ 4 ≤ Real.exp x := by
  have h1 := Real.exp_bound hx (by norm_num : 0 < 9)
  have hfact : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [expPoly9_eq_sum, hfact] at h1
  have h2 : expPoly9 (x / 4) - |x / 4| ^ 9 * (10 / (362880 * 9)) ≤ Real.exp (x / 4) := by
    have := (abs_sub_le_iff.mp h1).2
    norm_num at this ⊢
    linarith
  have h4 := pow_le_pow_left₀ hl_nn h2 4
  have heq : (Real.exp (x / 4)) ^ (4 : ℕ) = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

private lemma exp_le_of_div_four {x u : ℝ} (hx : |x / 4| ≤ 1)
    (h_ub : (expPoly9 (x / 4) + |x / 4| ^ 9 * (10 / (362880 * 9))) ^ 4 ≤ u) :
    Real.exp x ≤ u :=
  (exp_le_taylor4 hx).trans h_ub

private lemma exp_ge_of_div_four {x l : ℝ} (hx : |x / 4| ≤ 1)
    (hl_nn : 0 ≤ expPoly9 (x / 4) - |x / 4| ^ 9 * (10 / (362880 * 9)))
    (h_lb : l ≤ (expPoly9 (x / 4) - |x / 4| ^ 9 * (10 / (362880 * 9))) ^ 4) :
    l ≤ Real.exp x :=
  h_lb.trans (taylor4_le_exp hx hl_nn)

theorem lvRatioApprox₂_lt_of_bound {y z_u : ℝ} (hy : 1 < y) (hzu_gt : 1 < z_u)
    (hzu_le : z_u ≤ Real.exp 1)
    (hq : (y * Real.exp (-y)) * z_u * (Real.lvRatioC2 * z_u + Real.lvRatioD Real.lvRatioC2) <
      z_u - 1) :
    Real.lvRatioApprox₂ y < z_u := by
  let z := Real.lvRatioApprox₂ y
  let Y := y * Real.exp (-y)
  let c₂ := Real.lvRatioC2
  let d₂ := Real.lvRatioD c₂
  have hc₂ : 0 < c₂ := by dsimp [c₂]; rw [Real.lvRatioC2_def]; positivity
  have hd₂_pos : 0 < d₂ := by
    dsimp [d₂, c₂]
    rw [Real.lvRatioD_apply, Real.lvRatioC2_def]
    have h1 : Real.exp 1 * (1 / Real.exp 1) = 1 := mul_one_div_cancel (Real.exp_pos 1).ne'
    nlinarith [Real.exp_one_gt_two]
  have hz_chain := Real.lvRatio_chain_lt hy
  have hz_gt1 : 1 < z := hz_chain.1.trans (hz_chain.2.1.trans hz_chain.2.2.1)
  have hz_lt_e : z < Real.exp 1 := hz_chain.2.2.2.1.trans hz_chain.2.2.2.2
  have hz_pos : 0 < z := zero_lt_one.trans hz_gt1
  have hY_pos : 0 < Y := mul_pos (zero_lt_one.trans hy) (Real.exp_pos _)
  have hY_lt : Y < Real.exp (-1) := by
    simpa [Y] using Real.strictAntiOn_mul_exp_neg_Ici self_mem_Ici hy.le hy
  have hΔ_pos : 0 < (1 - d₂ * Y) ^ 2 - 4 * c₂ * Y := by
    have hc2_eq : c₂ = Real.exp (-1) := by
      dsimp [c₂]; rw [Real.lvRatioC2_def, Real.exp_neg, one_div]
    have hd2_eq : d₂ = Real.exp 1 - 2 := by
      dsimp [d₂, c₂]; rw [Real.lvRatioD_apply, Real.lvRatioC2_def]
      field_simp [(Real.exp_pos 1).ne']; ring
    have he1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [Real.exp_neg]; exact mul_inv_cancel₀ (Real.exp_pos 1).ne'
    have h_at_inv : (1 - d₂ * Real.exp (-1)) ^ 2 - 4 * c₂ * Real.exp (-1) = 0 := by
      rw [hc2_eq, hd2_eq]
      calc (1 - (Real.exp 1 - 2) * Real.exp (-1)) ^ 2 - 4 * Real.exp (-1) * Real.exp (-1)
          = (1 - (Real.exp 1 * Real.exp (-1) - 2 * Real.exp (-1))) ^ 2 -
              4 * (Real.exp (-1)) ^ 2 := by ring
        _ = 0 := by rw [he1]; ring
    have h_diff_d : 1 - d₂ * Real.exp (-1) > 0 := by
      rw [hd2_eq]; linarith [Real.exp_one_gt_two, he1]
    have h_diff_Y : 1 - d₂ * Y > 1 - d₂ * Real.exp (-1) := by nlinarith
    nlinarith
  have hquad : c₂ * Y * z ^ 2 - (1 - d₂ * Y) * z + 1 = 0 := by
    have hzc : z = (1 - d₂ * Y - Real.sqrt ((1 - d₂ * Y) ^ 2 - 4 * c₂ * Y)) / (2 * c₂ * Y) := by
      dsimp [z, Y, c₂, d₂]; rw [Real.lvRatioApprox₂_def, Real.lvRatioApproxQuad_def]
    rw [hzc]
    have hsq : Real.sqrt ((1 - d₂ * Y) ^ 2 - 4 * c₂ * Y) ^ 2 = (1 - d₂ * Y) ^ 2 - 4 * c₂ * Y :=
      Real.sq_sqrt hΔ_pos.le
    calc c₂ * Y * ((1 - d₂ * Y - Real.sqrt ((1 - d₂ * Y) ^ 2 - 4 * c₂ * Y)) / (2 * c₂ * Y)) ^ 2 -
          (1 - d₂ * Y) *
            ((1 - d₂ * Y - Real.sqrt ((1 - d₂ * Y) ^ 2 - 4 * c₂ * Y)) / (2 * c₂ * Y)) + 1
        = (Real.sqrt ((1 - d₂ * Y) ^ 2 - 4 * c₂ * Y) ^ 2 - ((1 - d₂ * Y) ^ 2 - 4 * c₂ * Y)) /
            (4 * c₂ * Y) := by
          field_simp [hc₂.ne', hY_pos.ne']; ring
      _ = 0 := by rw [hsq, sub_self, zero_div]
  have h_fact : z * (c₂ * Y * z_u ^ 2 - (1 - d₂ * Y) * z_u + 1) =
      (z_u - z) * (c₂ * Y * z * z_u - 1) := by
    linear_combination z_u * hquad
  have hQ_neg : c₂ * Y * z_u ^ 2 - (1 - d₂ * Y) * z_u + 1 < 0 := by
    dsimp [Y, c₂, d₂] at hq ⊢
    linarith
  have hfac_neg : c₂ * Y * z * z_u - 1 < 0 := by
    have hc2Y : c₂ * Y < Real.exp (-1) * Real.exp (-1) := by
      have h_c2 : c₂ = Real.exp (-1) := by
        dsimp [c₂]; rw [Real.lvRatioC2_def, Real.exp_neg, one_div]
      rw [h_c2]
      exact mul_lt_mul_of_pos_left hY_lt (Real.exp_pos _)
    have hzz : z * z_u < Real.exp 1 * Real.exp 1 :=
      mul_lt_mul hz_lt_e hzu_le (zero_lt_one.trans hzu_gt) (Real.exp_pos _).le
    have hprod :
        (c₂ * Y) * (z * z_u) < (Real.exp (-1) * Real.exp (-1)) * (Real.exp 1 * Real.exp 1) :=
      mul_lt_mul'' hc2Y hzz (mul_pos hc₂ hY_pos).le (mul_pos hz_pos (zero_lt_one.trans hzu_gt)).le
    have hid : (Real.exp (-1) * Real.exp (-1)) * (Real.exp 1 * Real.exp 1) = 1 := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
    linarith
  have h_lhs_neg : z * (c₂ * Y * z_u ^ 2 - (1 - d₂ * Y) * z_u + 1) < 0 :=
    mul_neg_of_pos_of_neg hz_pos hQ_neg
  rw [h_fact] at h_lhs_neg
  by_contra hle
  push Not at hle
  have h_nonneg : 0 ≤ (z_u - z) * (c₂ * Y * z * z_u - 1) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) hfac_neg.le
  linarith

private lemma lvRatioApprox₂_lt_of_y_ge {y y_lo z_u elow : ℝ}
    (hy_lo : 1 < y_lo) (hy : y_lo ≤ y) (hzu_gt : 1 < z_u) (hzu_lt : z_u ≤ 5 / 2)
    (helow : 0 < elow) (hexp_lb : elow ≤ Real.exp y_lo)
    (hineq :
      (y_lo / elow) * z_u * ((3678794412 / 10 ^ 10) * z_u + 7182818286 / 10 ^ 10) < z_u - 1) :
    Real.lvRatioApprox₂ y < z_u := by
  have hy1 : 1 < y := hy_lo.trans_le hy
  have hz_le : Real.lvRatioApprox₂ y ≤ Real.lvRatioApprox₂ y_lo :=
    Real.strictAntiOn_lvRatioApprox₂.antitoneOn hy_lo hy1 hy
  suffices h : Real.lvRatioApprox₂ y_lo < z_u from hz_le.trans_lt h
  refine lvRatioApprox₂_lt_of_bound hy_lo hzu_gt (hzu_lt.trans (by linarith [Real.exp_one_gt_d9]))
    ?_
  have hY_ub : y_lo * Real.exp (-y_lo) ≤ y_lo / elow := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) helow hexp_lb
  have hc₂_ub : Real.lvRatioC2 < 3678794412 / 10 ^ 10 := by
    rw [Real.lvRatioC2_def, one_div, ← Real.exp_neg]
    linarith [Real.exp_neg_one_lt_d9]
  have hd₂_ub : Real.lvRatioD Real.lvRatioC2 < 7182818286 / 10 ^ 10 := by
    rw [Real.lvRatioD_apply, Real.lvRatioC2_def]
    have h1 : Real.exp 1 * Real.lvRatioC2 = 1 := by
      rw [Real.lvRatioC2_def]; field_simp [(Real.exp_pos 1).ne']
    rw [Real.lvRatioC2_def] at h1
    linarith [Real.exp_one_lt_d9]
  have hfac1 : (y_lo * Real.exp (-y_lo)) * z_u ≤ (y_lo / elow) * z_u :=
    mul_le_mul_of_nonneg_right hY_ub (by positivity)
  have hfac2 : Real.lvRatioC2 * z_u + Real.lvRatioD Real.lvRatioC2 <
      (3678794412 / 10 ^ 10) * z_u + 7182818286 / 10 ^ 10 := by
    nlinarith
  have h_mid :
      (y_lo * Real.exp (-y_lo)) * z_u * (Real.lvRatioC2 * z_u + Real.lvRatioD Real.lvRatioC2) ≤
      (y_lo / elow) * z_u * (Real.lvRatioC2 * z_u + Real.lvRatioD Real.lvRatioC2) := by
    refine mul_le_mul_of_nonneg_right hfac1 ?_
    have hc2p : 0 < Real.lvRatioC2 := by rw [Real.lvRatioC2_def]; positivity
    have hd2p : 0 < Real.lvRatioD Real.lvRatioC2 := by
      rw [Real.lvRatioD_apply, Real.lvRatioC2_def]
      have h1 : Real.exp 1 * (1 / Real.exp 1) = 1 := mul_one_div_cancel (Real.exp_pos 1).ne'
      nlinarith [Real.exp_one_gt_two]
    positivity
  have h_strict :
      (y_lo / elow) * z_u * (Real.lvRatioC2 * z_u + Real.lvRatioD Real.lvRatioC2) <
        (y_lo / elow) * z_u * ((3678794412 / 10 ^ 10) * z_u + 7182818286 / 10 ^ 10) :=
    mul_lt_mul_of_pos_left hfac2 (by positivity)
  exact (h_mid.trans_lt h_strict).trans hineq


/-! ### 2. Concrete Upper Bounds `\hat\eta`, `x1Simp` Lower Enclosures, and Monotonicity -/

/-- Upper bound `\hat\eta(m)` for the regime `a, λ ≤ 1/20` (`Eq. (4.12)` / `eq:etatjohej1`). -/
noncomputable def etaHat1 (m : ℝ) : ℝ :=
  if m ≤ 3 / 10 then
    (324 / 1000 + 404 / 1000 * m) * Real.exp (1099 / 1000 * m - 2631 / 1000)
  else
    (190 / 1000 + 681 / 1000 * m) * Real.exp (-(2048 / 1000) * m - 1789 / 1000)

theorem etaHat1_def (m : ℝ) :
    etaHat1 m =
      if m ≤ 3 / 10 then
        (324 / 1000 + 404 / 1000 * m) * Real.exp (1099 / 1000 * m - 2631 / 1000)
      else
        (190 / 1000 + 681 / 1000 * m) * Real.exp (-(2048 / 1000) * m - 1789 / 1000) := rfl

/-- Upper bound `\hat\eta(m)` for the regime `a ≤ 1/10, λ ≤ a / 10` (`Eq. (4.13)` /
`eq:etatjohej11`). -/
noncomputable def etaHat2 (m : ℝ) : ℝ :=
  if m ≤ 3 / 10 then
    (350 / 1000 + 563 / 1000 * m) * Real.exp (1113 / 1000 * m - 2295 / 1000)
  else
    (201 / 1000 + 832 / 1000 * m) * Real.exp (-(2048 / 1000) * m - 1652 / 1000)

theorem etaHat2_def (m : ℝ) :
    etaHat2 m =
      if m ≤ 3 / 10 then
        (350 / 1000 + 563 / 1000 * m) * Real.exp (1113 / 1000 * m - 2295 / 1000)
      else
        (201 / 1000 + 832 / 1000 * m) * Real.exp (-(2048 / 1000) * m - 1652 / 1000) := rfl

private lemma strictAntiOn_mul_exp_neg_div {h : ℝ} (hh : 0 < h) :
    StrictAntiOn (fun x : ℝ ↦ x * Real.exp (-x / h)) (Ici h) := by
  intro x₁ hx₁ x₂ hx₂ h12
  have hu₁ : 1 ≤ x₁ / h := (one_le_div hh).mpr hx₁
  have hu₂ : 1 ≤ x₂ / h := (one_le_div hh).mpr hx₂
  have h12' : x₁ / h < x₂ / h := div_lt_div_of_pos_right h12 hh
  have hanti := Real.strictAntiOn_mul_exp_neg_Ici hu₁ hu₂ h12'
  have hmul := mul_lt_mul_of_pos_left hanti hh
  have h2 : ∀ x : ℝ, h * (x / h * Real.exp (-(x / h))) = x * Real.exp (-x / h) := fun x ↦ by
    rw [neg_div]; field_simp [hh.ne']
  rwa [h2 x₂, h2 x₁] at hmul

private lemma strictAntiOn_lin_mul_exp_neg {a₀ b₀ c₀ m₀ : ℝ}
    (ha₀ : 0 < a₀) (hc₀ : 0 < c₀)
    (hderiv : a₀ - c₀ * (b₀ + a₀ * m₀) ≤ 0) :
    StrictAntiOn (fun m : ℝ ↦ (b₀ + a₀ * m) * Real.exp (-c₀ * m)) (Ici m₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici m₀) ?_ ?_
  · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  · intro m hm
    rw [interior_Ici] at hm
    change m₀ < m at hm
    have hd_lin : HasDerivAt (fun r : ℝ ↦ b₀ + a₀ * r) a₀ m :=
      ((hasDerivAt_const m b₀).fun_add ((hasDerivAt_id' m).const_mul a₀)).congr_deriv (by ring)
    have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (-c₀ * r)) (-c₀ * Real.exp (-c₀ * m)) m := by
      have h1 := (Real.hasDerivAt_exp (-c₀ * m)).comp m ((hasDerivAt_id' m).const_mul (-c₀))
      refine h1.congr_deriv ?_
      ring
    have hd : HasDerivAt (fun r : ℝ ↦ (b₀ + a₀ * r) * Real.exp (-c₀ * r))
        ((a₀ - c₀ * (b₀ + a₀ * m)) * Real.exp (-c₀ * m)) m :=
      (hd_lin.fun_mul hd_exp).congr_deriv (by ring)
    rw [hd.deriv]
    have h_neg : a₀ - c₀ * (b₀ + a₀ * m) < 0 := by
      have hca : 0 < c₀ * a₀ * (m - m₀) := mul_pos (mul_pos hc₀ ha₀) (sub_pos.mpr hm)
      linarith
    exact mul_neg_of_neg_of_pos h_neg (Real.exp_pos _)

private lemma antitoneOn_sub_mul_log_aux {lam_max s0 : ℝ} (hs0 : 0 < s0) (hle : lam_max ≤ s0) :
    AntitoneOn (fun r : ℝ ↦ s0 - r * (1 - Real.log r + Real.log s0)) (Ioc 0 lam_max) := by
  let g : ℝ → ℝ := fun r ↦ s0 - r * (1 - Real.log r + Real.log s0)
  let g' : ℝ → ℝ := fun r ↦ Real.log (r / s0)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Ioc 0 lam_max) ?_
    (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · exact continuousOn_const.sub (continuousOn_id.mul ((continuousOn_const.sub
      (Real.continuousOn_log.mono
        (show Ioc 0 lam_max ⊆ {(0 : ℝ)}ᶜ from fun r hr ↦ hr.1.ne'))).add continuousOn_const))
  · rw [interior_Ioc] at hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hlog : HasDerivAt (fun u ↦ 1 - Real.log u + Real.log s0) (-1 / r) r :=
      (((hasDerivAt_const r (1 : ℝ)).fun_sub (Real.hasDerivAt_log hr0)).add_const
        (Real.log s0)).congr_deriv (by ring)
    have hd : HasDerivAt g (g' r) r := by
      have h1 := (hasDerivAt_const r s0).fun_sub ((hasDerivAt_id' r).fun_mul hlog)
      refine h1.congr_deriv ?_
      dsimp [g']; rw [Real.log_div hr0 hs0.ne']; field_simp [hr0]; ring
    exact hd.hasDerivWithinAt
  · rw [interior_Ioc] at hr
    dsimp [g']
    rw [Real.log_nonpos_iff (div_pos hr.1 hs0).le]
    exact (div_le_one hs0).mpr (hr.2.le.trans hle)

private lemma log_nineteen_div_two_bounds :
    22512 / 10000 < Real.log (19 / 2) ∧ Real.log (19 / 2) < 22513 / 10000 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact (exp_le_of_div_four (u := 94995 / 10000) (by norm_num)
      (by norm_num [expPoly9])).trans_lt (by norm_num)
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact lt_of_lt_of_le (by norm_num) (exp_ge_of_div_four (l := 950001 / 100000) (by norm_num)
      (by norm_num [expPoly9]) (by norm_num [expPoly9]))

private lemma x1Simp_pos_term_gt {s0 lam : ℝ} (hlam : 0 < lam) (hls : lam < s0) :
    0 < s0 - lam * (1 - Real.log lam + Real.log s0) := by
  have hs0 : 0 < s0 := hlam.trans hls
  have h_eq : s0 - lam * (1 - Real.log lam + Real.log s0) =
      lam * (s0 / lam - (1 + Real.log (s0 / lam))) := by
    rw [Real.log_div hs0.ne' hlam.ne']
    field_simp [hlam.ne']
    ring
  rw [h_eq]
  have hlog_ne : Real.log (s0 / lam) ≠ 0 :=
    (Real.log_pos ((one_lt_div hlam).mpr hls)).ne'
  have hexp := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log (div_pos hs0 hlam)] at hexp
  exact mul_pos hlam (by linarith)

private lemma log_div_four_fifths_case1 :
    1 - Real.log (1 / 20 : ℝ) + Real.log (4 / 5) = 1 + 4 * Real.log 2 := by
  rw [show (1 - Real.log (1 / 20 : ℝ) + Real.log (4 / 5)) =
      1 + (Real.log (4 / 5) - Real.log (1 / 20)) by ring,
    ← Real.log_div (by norm_num) (by norm_num), show (4 / 5 : ℝ) / (1 / 20) = 2 ^ 4 by norm_num,
    Real.log_pow]
  ring

private lemma log_div_four_fifths_case2 :
    1 - Real.log (1 / 100 : ℝ) + Real.log (4 / 5) = 1 + 4 * Real.log 2 + Real.log 5 := by
  rw [show (1 - Real.log (1 / 100 : ℝ) + Real.log (4 / 5)) =
      1 + (Real.log (4 / 5) - Real.log (1 / 100)) by ring,
    ← Real.log_div (by norm_num) (by norm_num),
    show (4 / 5 : ℝ) / (1 / 100) = 2 ^ 4 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  ring

private lemma x1Simp_case1_ge {a l m : ℝ} (ha0 : 0 < a) (hl0 : 0 < l) (hl : l ≤ 1 / 20)
    (hm0 : 0 ≤ m) :
    (1 / 4 : ℝ) ≤ x1Simp a l m (1 / 20) ∧
      (3 / 10 ≤ m → 343 / 1000 ≤ x1Simp a l m (1 / 20)) := by
  have hc_lb : 61137 / 10 ^ 5 ≤ 4 / 5 - 1 / 20 * (1 - Real.log (1 / 20) + Real.log (4 / 5)) := by
    rw [log_div_four_fifths_case1]; linarith [Real.log_two_lt_d9]
  have h_term : ∀ m_ge : 3 / 10 ≤ m,
      4 / 5 - 1 / 20 * (1 - Real.log (1 / 20) + Real.log (4 / 5)) ≤
        4 / 5 - l * (1 - Real.log l + Real.log (4 / 5)) := fun _ ↦
    (antitoneOn_sub_mul_log_aux (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num))
      ⟨hl0, hl⟩ ⟨by norm_num, le_rfl⟩ hl
  rw [x1Simp_def]
  split_ifs with hm3
  · refine ⟨?_, fun hm_ge ↦ absurd hm3 (not_lt.mpr hm_ge)⟩
    have hpos := x1Simp_pos_term_gt hl0 (by linarith : l < (1 - 1 / 20) / 2)
    linarith [mul_nonneg hm0 hpos.le]
  · have hm_ge : 3 / 10 ≤ m := not_lt.mp hm3
    have h_l_ge := (hc_lb.trans (h_term hm_ge))
    have h_val : 343 / 1000 ≤ (1 - 4 / 5) * (4 / 5 + a) +
        m * (4 / 5 - l * (1 - Real.log l + Real.log (4 / 5))) := by
      nlinarith
    exact ⟨by linarith, fun _ ↦ h_val⟩

private lemma x1Simp_case2_ge {a l m : ℝ} (ha0 : 0 < a) (hl0 : 0 < l) (hl : l ≤ 1 / 100)
    (hm0 : 0 ≤ m) :
    (1 / 4 : ℝ) ≤ x1Simp a l m (1 / 10) ∧
      (3 / 10 ≤ m → 383 / 1000 ≤ x1Simp a l m (1 / 10)) := by
  have hc_lb : 746179 / 10 ^ 6 ≤ 4 / 5 - 1 / 100 * (1 - Real.log (1 / 100) + Real.log (4 / 5)) := by
    rw [log_div_four_fifths_case2]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h_term : ∀ m_ge : 3 / 10 ≤ m,
      4 / 5 - 1 / 100 * (1 - Real.log (1 / 100) + Real.log (4 / 5)) ≤
        4 / 5 - l * (1 - Real.log l + Real.log (4 / 5)) := fun _ ↦
    (antitoneOn_sub_mul_log_aux (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num))
      ⟨hl0, hl⟩ ⟨by norm_num, le_rfl⟩ hl
  rw [x1Simp_def]
  split_ifs with hm3
  · refine ⟨?_, fun hm_ge ↦ absurd hm3 (not_lt.mpr hm_ge)⟩
    have hpos := x1Simp_pos_term_gt hl0 (by linarith : l < (1 - 1 / 10) / 2)
    linarith [mul_nonneg hm0 hpos.le]
  · have hm_ge : 3 / 10 ≤ m := not_lt.mp hm3
    have h_l_ge := hc_lb.trans (h_term hm_ge)
    have h_val : 383 / 1000 ≤ (1 - 4 / 5) * (4 / 5 + a) +
        m * (4 / 5 - l * (1 - Real.log l + Real.log (4 / 5))) := by
      nlinarith
    exact ⟨by linarith, fun _ ↦ h_val⟩

/-- Lower comparison `x1Simp p.a p.lam p.m a_max ≤ p.xmaxLower s₀` whenever `p.a ≤ a_max < 1 - 2λ`
and `0.8 ≤ s₀`. -/
theorem x1Simp_le_xmaxLower (p : Params) {s₀ a_max : ℝ}
    (hs₀ : 4 / 5 ≤ s₀) (ha_le : p.a ≤ a_max) (ha_max : a_max < 1 - 2 * p.lam) :
    x1Simp p.a p.lam p.m a_max ≤ p.xmaxLower s₀ := by
  rw [x1Simp_def]
  split_ifs with hm
  · let z₀ := (1 - p.a) / 2
    let z₁ := (1 - a_max) / 2
    have hz₁_gt : p.lam < z₁ := by dsimp [z₁]; linarith
    have hz₁_le : z₁ ≤ z₀ := by dsimp [z₁, z₀]; linarith
    have hz₀_mem : z₀ ∈ Icc ((1 - p.a) / 2) s₀ := ⟨le_rfl, by dsimp [z₀]; linarith [p.ha, hs₀]⟩
    have h_max := p.mem_Icc_half_sub_le_of_le (by linarith [p.ha]) hz₀_mem
    have h_h : 1 / 4 < p.h z₀ := by
      rw [h_eq_sub_sq]
      dsimp [z₀]
      have h1 : (1 + p.a) ^ 2 / 4 - 1 / 4 = p.a * (2 + p.a) / 4 := by ring
      have h2 : 0 < p.a * (2 + p.a) / 4 :=
        div_pos (mul_pos p.ha (by linarith [p.ha])) (by norm_num)
      linarith
    have h_mono : z₁ - p.lam * (1 - Real.log p.lam + Real.log z₁) ≤
        z₀ - p.lam * (1 - Real.log p.lam + Real.log z₀) := by
      let f : ℝ → ℝ := fun z ↦ z - p.lam * (1 - Real.log p.lam + Real.log z)
      have hf_mono : MonotoneOn f (Icc z₁ z₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc z₁ z₀) ?_ ?_ ?_
        · exact continuousOn_id.sub (continuousOn_const.mul (continuousOn_const.add
            (Real.continuousOn_log.mono fun z hz ↦ (p.hlam.trans (hz₁_gt.trans_le hz.1)).ne')))
        · intro z hz
          rw [interior_Icc] at hz
          have hz0 : z ≠ 0 := (p.hlam.trans (hz₁_gt.trans hz.1)).ne'
          have hd : HasDerivAt f (1 - p.lam / z) z := by
            have h1 := (hasDerivAt_id' z).sub
              (((hasDerivAt_const z (1 - Real.log p.lam)).add (Real.hasDerivAt_log hz0)).const_mul
                p.lam)
            exact h1.congr_deriv (by ring)
          exact hd.differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          have hz0 : z ≠ 0 := (p.hlam.trans (hz₁_gt.trans hz.1)).ne'
          have hd : HasDerivAt f (1 - p.lam / z) z := by
            have h1 := (hasDerivAt_id' z).sub
              (((hasDerivAt_const z (1 - Real.log p.lam)).add (Real.hasDerivAt_log hz0)).const_mul
                p.lam)
            exact h1.congr_deriv (by ring)
          rw [hd.deriv]
          exact sub_nonneg.mpr ((div_le_one (p.hlam.trans (hz₁_gt.trans hz.1))).mpr
            (hz₁_gt.trans hz.1).le)
      exact hf_mono (left_mem_Icc.mpr hz₁_le) (right_mem_Icc.mpr hz₁_le) hz₁_le
    have h_val : p.xmaxLowerVal z₀ =
        p.h z₀ + p.m * (z₀ - p.lam * (1 - Real.log p.lam + Real.log z₀)) := rfl
    have hmul : p.m * (z₁ - p.lam * (1 - Real.log p.lam + Real.log z₁)) ≤
        p.m * (z₀ - p.lam * (1 - Real.log p.lam + Real.log z₀)) :=
      mul_le_mul_of_nonneg_left h_mono p.hm.le
    dsimp [z₁] at hmul; linarith [h_max, h_h, hmul, h_val]
  · have hz_mem : (4 / 5 : ℝ) ∈ Icc ((1 - p.a) / 2) s₀ := ⟨by linarith [p.ha], hs₀⟩
    have h_max := p.mem_Icc_half_sub_le_of_le (by linarith [p.ha]) hz_mem
    have h_val : p.xmaxLowerVal (4 / 5) =
        (1 - 4 / 5) * (4 / 5 + p.a) +
          p.m * (4 / 5 - p.lam * (1 - Real.log p.lam + Real.log (4 / 5))) := by
      rw [xmaxLowerVal_def, h_apply]
    linarith

private lemma etaParam_strictMono_u (p : Params) {k s_gamma u₁ u₂ : ℝ}
    (hs0 : 0 < s_gamma) (hs1 : s_gamma < 1) (hu : u₁ < u₂) :
    p.etaParam k s_gamma u₁ < p.etaParam k s_gamma u₂ := by
  rw [etaParam_def, etaParam_def]
  have hbase : 0 < Real.exp (p.lam / s_gamma) * ((s_gamma + p.a) / (1 - s_gamma)) *
      (1 / (p.a + p.lam)) :=
    mul_pos (mul_pos (Real.exp_pos _) (div_pos (add_pos hs0 p.ha) (sub_pos.mpr hs1)))
      (one_div_pos.mpr (add_pos p.ha p.hlam))
  exact mul_lt_mul_of_pos_left hu (Real.rpow_pos_of_pos hbase _)


/-! ### 3. Case 1 (`a, λ ≤ 1/20`) and Case 2 (`a ≤ 1/10, λ ≤ 1/100`) Numerical Bounds -/

private lemma barEta_case1_box (p : Params) (ha : p.a ≤ 1 / 20) (hl : p.lam ≤ 1 / 20) :
    barEta Real.lvRatioApprox₂ p.a p.lam p.m (3 / 4) (7 / 10) (1 / 20) ≤
      barEta Real.lvRatioApprox₂ (1 / 20) (1 / 20) p.m (3 / 4) (7 / 10) (1 / 20) := by
  refine barEta_mono_box p.ha ha p.hlam hl (by norm_num) p.hm.le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro a' ha' l' hl'
  refine ⟨2 / 5, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have ha'_pos : 0 < a' := p.ha.trans_le ha'.1
    have hl'_pos : 0 < l' := p.hlam.trans_le hl'.1
    have h_x1_ge := (x1Simp_case1_ge ha'_pos hl'_pos hl'.2 p.hm.le).1
    linarith [ha'.2, hl'.2]
  · have hl'_pos : 0 < l' := p.hlam.trans_le hl'.1
    have hs0_ge : (19 / 40 : ℝ) ≤ if p.m < 3 / 10 then (1 - 1 / 20) / 2 else 4 / 5 := by
      split_ifs <;> norm_num
    have h_ratio_ge :
        19 / 2 ≤ (if p.m < 3 / 10 then (1 - 1 / 20) / 2 else 4 / 5) / l' := by
      calc (19 / 2 : ℝ) = (19 / 40) / (1 / 20) := by norm_num
        _ ≤ (if p.m < 3 / 10 then (1 - 1 / 20) / 2 else 4 / 5) / l' :=
          div_le_div₀ (by split_ifs <;> norm_num) hs0_ge hl'_pos hl'.2
    have h_exp : Real.exp (20 / 9) < 19 / 2 :=
      (exp_le_of_div_four (u := 93 / 10) (by norm_num)
        (by norm_num [expPoly9])).trans_lt (by norm_num)
    have h_log_gt : 20 / 9 < Real.log (19 / 2) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h_exp
    have h_log_le : Real.log (19 / 2) ≤
        Real.log ((if p.m < 3 / 10 then (1 - 1 / 20) / 2 else 4 / 5) / l') :=
      Real.log_le_log (by norm_num) h_ratio_ge
    nlinarith

private lemma barEta_case2_box (p : Params) (ha : p.a ≤ 1 / 10) (hl : p.lam ≤ 1 / 100) :
    barEta Real.lvRatioApprox₂ p.a p.lam p.m (2 / 3) (7 / 10) (1 / 10) ≤
      barEta Real.lvRatioApprox₂ (1 / 10) (1 / 100) p.m (2 / 3) (7 / 10) (1 / 10) := by
  refine barEta_mono_box p.ha ha p.hlam hl (by norm_num) p.hm.le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro a' ha' l' hl'
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have ha'_pos : 0 < a' := p.ha.trans_le ha'.1
    have hl'_pos : 0 < l' := p.hlam.trans_le hl'.1
    have h_x1_ge := (x1Simp_case2_ge ha'_pos hl'_pos hl'.2 p.hm.le).1
    linarith [ha'.2, hl'.2]
  · have hl'_pos : 0 < l' := p.hlam.trans_le hl'.1
    have hs0_ge : (9 / 20 : ℝ) ≤ if p.m < 3 / 10 then (1 - 1 / 10) / 2 else 4 / 5 := by
      split_ifs <;> norm_num
    have h_ratio_ge :
        45 ≤ (if p.m < 3 / 10 then (1 - 1 / 10) / 2 else 4 / 5) / l' := by
      calc (45 : ℝ) = (9 / 20) / (1 / 100) := by norm_num
        _ ≤ (if p.m < 3 / 10 then (1 - 1 / 10) / 2 else 4 / 5) / l' :=
          div_le_div₀ (by split_ifs <;> norm_num) hs0_ge hl'_pos hl'.2
    have h_exp : Real.exp 3 < 45 :=
      (exp_le_of_div_four (u := 21) (by norm_num) (by norm_num [expPoly9])).trans_lt (by norm_num)
    have h_log_gt : 3 < Real.log 45 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h_exp
    have h_log_le : Real.log 45 ≤
        Real.log ((if p.m < 3 / 10 then (1 - 1 / 10) / 2 else 4 / 5) / l') :=
      Real.log_le_log (by norm_num) h_ratio_ge
    nlinarith

private lemma exp_one_fourteenth_lt : Real.exp (1 / 14 : ℝ) < 1074043 / 1000000 := by
  have h := exp_le_taylor4 (x := (1 / 14 : ℝ)) (by norm_num)
  norm_num [expPoly9] at h; linarith

private lemma exp_one_seventieth_lt : Real.exp (1 / 70 : ℝ) < 101439 / 100000 := by
  have h := exp_le_taylor4 (x := (1 / 70 : ℝ)) (by norm_num)
  norm_num [expPoly9] at h; linarith

private lemma exp_329031_ge : (268511 / 10000 : ℝ) < Real.exp (329031 / 100000) := by
  have h := taylor4_le_exp (x := (329031 / 100000 : ℝ)) (by norm_num) (by norm_num [expPoly9])
  norm_num [expPoly9] at h; linarith

private lemma exp_320240_ge : (245913 / 10000 : ℝ) < Real.exp (320240 / 100000) := by
  have h := taylor4_le_exp (x := (320240 / 100000 : ℝ)) (by norm_num) (by norm_num [expPoly9])
  norm_num [expPoly9] at h; linarith

private lemma exp_case1_03_gap :
    (190 / 1000 + 681 / 1000 * (3 / 10 : ℝ)) *
      Real.exp (-(2048 / 1000) * (3 / 10) - 1789 / 1000) ≤
    (324 / 1000 + 404 / 1000 * (3 / 10 : ℝ)) *
      Real.exp (1099 / 1000 * (3 / 10) - 2631 / 1000) := by
  have h_ub := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * (3 / 10) - 1789 / 1000) (by norm_num)
  have h_lb := taylor4_le_exp (x := (1099 / 1000 : ℝ) * (3 / 10) - 2631 / 1000) (by norm_num)
    (by norm_num [expPoly9])
  norm_num [expPoly9] at h_ub h_lb; nlinarith

private lemma exp_case2_03_gap :
    (201 / 1000 + 832 / 1000 * (3 / 10 : ℝ)) *
      Real.exp (-(2048 / 1000) * (3 / 10) - 1652 / 1000) ≤
    (350 / 1000 + 563 / 1000 * (3 / 10 : ℝ)) *
      Real.exp (1113 / 1000 * (3 / 10) - 2295 / 1000) := by
  have h_ub := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * (3 / 10) - 1652 / 1000) (by norm_num)
  have h_lb := taylor4_le_exp (x := (1113 / 1000 : ℝ) * (3 / 10) - 2295 / 1000) (by norm_num)
    (by norm_num [expPoly9])
  norm_num [expPoly9] at h_ub h_lb; nlinarith

private lemma exp_eta1_03_lt :
    (324 / 1000 + 404 / 1000 * (3 / 10 : ℝ)) * Real.exp (1099 / 1000 * (3 / 10) - 2631 / 1000) <
      1 / 20 := by
  have h := exp_le_taylor4 (x := (1099 / 1000 : ℝ) * (3 / 10) - 2631 / 1000) (by norm_num)
  norm_num [expPoly9] at h; nlinarith

private lemma exp_eta1_03_large_lt :
    (190 / 1000 + 681 / 1000 * (3 / 10 : ℝ)) *
      Real.exp (-(2048 / 1000) * (3 / 10) - 1789 / 1000) < 1 / 20 := by
  have h := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * (3 / 10) - 1789 / 1000) (by norm_num)
  norm_num [expPoly9] at h; nlinarith

private lemma exp_eta2_02_lt :
    (350 / 1000 + 563 / 1000 * (1 / 5 : ℝ)) * Real.exp (1113 / 1000 * (1 / 5) - 2295 / 1000) <
      7 / 100 := by
  have h := exp_le_taylor4 (x := (1113 / 1000 : ℝ) * (1 / 5) - 2295 / 1000) (by norm_num)
  norm_num [expPoly9] at h; nlinarith

private lemma exp_eta2_03_mid_lt :
    ((121 / 100 : ℝ) * (1 / 4 + (401934 / 10 ^ 6) * (3 / 10))) *
      Real.exp (1113 / 1000 * (3 / 10) - 2295 / 1000) < 7 / 100 := by
  have h := exp_le_taylor4 (x := (1113 / 1000 : ℝ) * (3 / 10) - 2295 / 1000) (by norm_num)
  norm_num [expPoly9] at h; nlinarith

private lemma exp_eta2_03_large_lt :
    (201 / 1000 + 832 / 1000 * (3 / 10 : ℝ)) *
      Real.exp (-(2048 / 1000) * (3 / 10) - 1652 / 1000) < 7 / 100 := by
  have h := exp_le_taylor4 (x := -(2048 / 1000 : ℝ) * (3 / 10) - 1652 / 1000) (by norm_num)
  norm_num [expPoly9] at h; nlinarith

private lemma exp_x3_case1_s_lt :
    (1293 / 1000 : ℝ) * (((1 / 4) / (95 / 1000)) * Real.exp (-((1 / 4) / (95 / 1000)))) <
      1 - 3 / 4 := by
  have hexp := taylor4_le_exp (x := (1 / 4 : ℝ) / (95 / 1000)) (by norm_num)
    (by norm_num [expPoly9])
  norm_num [expPoly9] at hexp
  have hinv : Real.exp (-((1 / 4 : ℝ) / (95 / 1000))) ≤ 1 / (138945 / 10000) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  nlinarith

private lemma exp_x3_case1_l_lt :
    (1125 / 1000 : ℝ) * (((343 / 1000) / (95 / 1000)) *
      Real.exp (-((343 / 1000) / (95 / 1000)))) < 1 - 3 / 4 := by
  have hexp := taylor4_le_exp (x := (343 / 1000 : ℝ) / (95 / 1000)) (by norm_num)
    (by norm_num [expPoly9])
  norm_num [expPoly9] at hexp
  have hinv : Real.exp (-((343 / 1000 : ℝ) / (95 / 1000))) ≤ 1 / (3698 / 100) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  nlinarith

private lemma exp_x3_case2_s_lt :
    (1399 / 1000 : ℝ) * (((1 / 4) / (1089 / 10000)) *
      Real.exp (-((1 / 4) / (1089 / 10000)))) < 1 - 2 / 3 := by
  have hexp := taylor4_le_exp (x := (1 / 4 : ℝ) / (1089 / 10000)) (by norm_num)
    (by norm_num [expPoly9])
  norm_num [expPoly9] at hexp
  have hinv : Real.exp (-((1 / 4 : ℝ) / (1089 / 10000))) ≤ 1 / (993 / 100) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  nlinarith

private lemma exp_x3_case2_l_lt :
    (114 / 100 : ℝ) * (((383 / 1000) / (1089 / 10000)) *
      Real.exp (-((383 / 1000) / (1089 / 10000)))) < 1 - 2 / 3 := by
  have hexp := taylor4_le_exp (x := (383 / 1000 : ℝ) / (1089 / 10000)) (by norm_num)
    (by norm_num [expPoly9])
  norm_num [expPoly9] at hexp
  have hinv : Real.exp (-((383 / 1000 : ℝ) / (1089 / 10000))) ≤ 1 / (3368 / 100) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  nlinarith

private lemma barEta_at_corner_case1 {m : ℝ} (hm : 0 < m) :
    barEta Real.lvRatioApprox₂ (1 / 20) (1 / 20) m (3 / 4) (7 / 10) (1 / 20) ≤ etaHat1 m := by
  rw [barEta_def, etaHat1_def]
  dsimp only
  have hh_eq : (1 - (1 / 20 : ℝ)) * (1 / 20 + 1 / 20) = 95 / 1000 := by norm_num
  rw [hh_eq]
  let chat := Real.exp ((1 / 20) / (7 / 10)) * ((7 / 10 + 1 / 20) / (1 - 7 / 10)) *
    (1 / (1 / 20 + 1 / 20))
  have hchat_pos : 0 < chat := by positivity
  have hchat_ub : chat < 268511 / 10000 := by
    have harg : (1 / 20 : ℝ) / (7 / 10) = 1 / 14 := by norm_num
    have hconst : ((7 / 10 + 1 / 20 : ℝ) / (1 - 7 / 10)) * (1 / (1 / 20 + 1 / 20)) = 25 := by
      norm_num
    have h_eq : chat = Real.exp (1 / 14 : ℝ) * 25 := by
      dsimp [chat]; rw [harg, mul_assoc, hconst]
    rw [h_eq]; linarith [exp_one_fourteenth_lt]
  have h_log_chat : Real.log chat < 329031 / 100000 := by
    rw [Real.log_lt_iff_lt_exp hchat_pos]
    linarith [exp_329031_ge]
  have hc_short_eq : 1 - Real.log (1 / 20 : ℝ) + Real.log ((1 - 1 / 20) / 2) =
      1 + Real.log (19 / 2) := by
    rw [show 1 - Real.log (1 / 20 : ℝ) + Real.log ((1 - 1 / 20) / 2) =
        1 + (Real.log (19 / 40) - Real.log (1 / 20)) by ring,
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h_large_branch : ∀ m' : ℝ, 3 / 10 ≤ m' →
      let x1 := (1 - 4 / 5) * (4 / 5 + 1 / 20) +
        m' * (4 / 5 - 1 / 20 * (1 - Real.log (1 / 20) + Real.log (4 / 5)))
      chat ^ (m' / (3 / 4)) * Real.lvRatioApprox₂ (x1 / (95 / 1000)) * x1 *
          Real.exp (-x1 / (95 / 1000)) ≤
        (190 / 1000 + 681 / 1000 * m') * Real.exp (-(2048 / 1000) * m' - 1789 / 1000) := by
    intro m' hm' x1
    have hc_lb :
        6113705 / 10 ^ 7 ≤ 4 / 5 - 1 / 20 * (1 - Real.log (1 / 20) + Real.log (4 / 5)) := by
      rw [log_div_four_fifths_case1]; linarith [Real.log_two_lt_d9]
    have hc_ub :
        4 / 5 - 1 / 20 * (1 - Real.log (1 / 20) + Real.log (4 / 5)) ≤ 611371 / 10 ^ 6 := by
      rw [log_div_four_fifths_case1]; linarith [Real.log_two_gt_d9]
    have hx1_lb : 17 / 100 + (6113705 / 10 ^ 7) * m' ≤ x1 := by
      have h0 : (1 - 4 / 5 : ℝ) * (4 / 5 + 1 / 20) = 17 / 100 := by norm_num
      have hm'_pos : 0 ≤ m' := by linarith
      have hmul := mul_le_mul_of_nonneg_left hc_lb hm'_pos
      dsimp [x1]; linarith
    have hx1_ub : x1 ≤ 17 / 100 + (611371 / 10 ^ 6) * m' := by
      have h0 : (1 - 4 / 5 : ℝ) * (4 / 5 + 1 / 20) = 17 / 100 := by norm_num
      have hm'_pos : 0 ≤ m' := by linarith
      have hmul := mul_le_mul_of_nonneg_left hc_ub hm'_pos
      dsimp [x1]; linarith
    have hx1_ge_03 : (17 / 100 : ℝ) + (6113705 / 10 ^ 7) * (3 / 10) ≤ x1 := by nlinarith
    have hy_ge : 3719 / 1000 ≤ x1 / (95 / 1000) := by linarith
    have hz_lt : Real.lvRatioApprox₂ (x1 / (95 / 1000)) < 11135 / 10000 :=
      lvRatioApprox₂_lt_of_y_ge (by norm_num) hy_ge (by norm_num) (by norm_num)
        (by norm_num : (0 : ℝ) < 412 / 10)
        (exp_ge_of_div_four (x := 3719 / 1000) (l := 412 / 10) (by norm_num)
          (by norm_num [expPoly9]) (by norm_num [expPoly9])) (by norm_num)
    have h_exp_ub : Real.exp (-x1 / (95 / 1000)) ≤
        Real.exp (-(17 / 100 + (6113705 / 10 ^ 7) * m') / (95 / 1000)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h_pow_ub : chat ^ (m' / (3 / 4)) ≤ Real.exp (m' * ((329031 / 100000) / (3 / 4))) := by
      rw [Real.rpow_def_of_pos hchat_pos]
      have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_log_chat.le
        (by norm_num : (0 : ℝ) ≤ 3 / 4)) (by linarith : 0 ≤ m')
      have h_re : Real.log chat * (m' / (3 / 4)) = m' * (Real.log chat / (3 / 4)) := by ring
      exact Real.exp_le_exp.mpr (by linarith)
    have h_exp_comb : chat ^ (m' / (3 / 4)) * Real.exp (-x1 / (95 / 1000)) ≤
        Real.exp (-(2048 / 1000) * m' - 1789 / 1000) := by
      calc chat ^ (m' / (3 / 4)) * Real.exp (-x1 / (95 / 1000))
          ≤ Real.exp (m' * ((329031 / 100000) / (3 / 4))) *
              Real.exp (-(17 / 100 + (6113705 / 10 ^ 7) * m') / (95 / 1000)) :=
            mul_le_mul h_pow_ub h_exp_ub (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (m' * ((329031 / 100000) / (3 / 4)) -
              (17 / 100 + (6113705 / 10 ^ 7) * m') / (95 / 1000)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(2048 / 1000) * m' - 1789 / 1000) :=
            Real.exp_le_exp.mpr (by linarith [hm'])
    have hx1_pos : 0 < x1 := by linarith [hx1_ge_03]
    have h_lin_ub : Real.lvRatioApprox₂ (x1 / (95 / 1000)) * x1 ≤ 190 / 1000 + 681 / 1000 * m' := by
      have h1 : Real.lvRatioApprox₂ (x1 / (95 / 1000)) * x1 ≤ (11135 / 10000) * x1 :=
        mul_le_mul_of_nonneg_right hz_lt.le hx1_pos.le
      nlinarith [hm']
    calc chat ^ (m' / (3 / 4)) * Real.lvRatioApprox₂ (x1 / (95 / 1000)) * x1 *
          Real.exp (-x1 / (95 / 1000))
        = (Real.lvRatioApprox₂ (x1 / (95 / 1000)) * x1) *
            (chat ^ (m' / (3 / 4)) * Real.exp (-x1 / (95 / 1000))) := by ring
      _ ≤ (190 / 1000 + 681 / 1000 * m') *
            Real.exp (-(2048 / 1000) * m' - 1789 / 1000) :=
          mul_le_mul h_lin_ub h_exp_comb (mul_nonneg (Real.rpow_nonneg hchat_pos.le _)
            (Real.exp_pos _).le) (by linarith)
  rw [x1Simp_def]
  by_cases hm3 : m < 3 / 10
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm3 h), ite_eq_left_iff.mpr (fun h ↦ absurd hm3.le h)]
    let x1 := 1 / 4 + m * ((1 - 1 / 20) / 2 - 1 / 20 * (1 - Real.log (1 / 20) +
      Real.log ((1 - 1 / 20) / 2)))
    have hc_lb : 312435 / 10 ^ 6 ≤
        (1 - 1 / 20) / 2 - 1 / 20 * (1 - Real.log (1 / 20) + Real.log ((1 - 1 / 20) / 2)) := by
      rw [hc_short_eq]; linarith [log_nineteen_div_two_bounds.2]
    have hc_ub : (1 - 1 / 20) / 2 -
        1 / 20 * (1 - Real.log (1 / 20) + Real.log ((1 - 1 / 20) / 2)) ≤ 31244 / 10 ^ 5 := by
      rw [hc_short_eq]; linarith [log_nineteen_div_two_bounds.1]
    have hx1_lb : 1 / 4 + (312435 / 10 ^ 6) * m ≤ x1 := by
      have hmul := mul_le_mul_of_nonneg_left hc_lb hm.le; dsimp [x1]; linarith
    have hx1_ub : x1 ≤ 1 / 4 + (31244 / 10 ^ 5) * m := by
      have hmul := mul_le_mul_of_nonneg_left hc_ub hm.le; dsimp [x1]; linarith
    have hy_ge : 26315 / 10000 ≤ x1 / (95 / 1000) := by nlinarith [hm]
    have hz_lt : Real.lvRatioApprox₂ (x1 / (95 / 1000)) < 1293 / 1000 :=
      lvRatioApprox₂_lt_of_y_ge (by norm_num) hy_ge (by norm_num) (by norm_num)
        (by norm_num : (0 : ℝ) < 1389 / 100)
        (exp_ge_of_div_four (x := 26315 / 10000) (l := 1389 / 100) (by norm_num)
          (by norm_num [expPoly9]) (by norm_num [expPoly9])) (by norm_num)
    have h_exp_ub : Real.exp (-x1 / (95 / 1000)) ≤
        Real.exp (-(1 / 4 + (312435 / 10 ^ 6) * m) / (95 / 1000)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h_pow_ub : chat ^ (m / (3 / 4)) ≤ Real.exp (m * ((329031 / 100000) / (3 / 4))) := by
      rw [Real.rpow_def_of_pos hchat_pos]
      have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_log_chat.le
        (by norm_num : (0 : ℝ) ≤ 3 / 4)) hm.le
      have h_re : Real.log chat * (m / (3 / 4)) = m * (Real.log chat / (3 / 4)) := by ring
      exact Real.exp_le_exp.mpr (by linarith)
    have h_exp_comb : chat ^ (m / (3 / 4)) * Real.exp (-x1 / (95 / 1000)) ≤
        Real.exp (1099 / 1000 * m - 2631 / 1000) := by
      calc chat ^ (m / (3 / 4)) * Real.exp (-x1 / (95 / 1000))
          ≤ Real.exp (m * ((329031 / 100000) / (3 / 4))) *
              Real.exp (-(1 / 4 + (312435 / 10 ^ 6) * m) / (95 / 1000)) :=
            mul_le_mul h_pow_ub h_exp_ub (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (m * ((329031 / 100000) / (3 / 4)) -
              (1 / 4 + (312435 / 10 ^ 6) * m) / (95 / 1000)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (1099 / 1000 * m - 2631 / 1000) :=
            Real.exp_le_exp.mpr (by linarith [hm])
    have hx1_pos : 0 < x1 := by nlinarith [hm]
    have h_lin_ub : Real.lvRatioApprox₂ (x1 / (95 / 1000)) * x1 ≤ 324 / 1000 + 404 / 1000 * m := by
      have h1 : Real.lvRatioApprox₂ (x1 / (95 / 1000)) * x1 ≤ (1293 / 1000) * x1 :=
        mul_le_mul_of_nonneg_right hz_lt.le hx1_pos.le
      nlinarith [hm]
    calc chat ^ (m / (3 / 4)) * Real.lvRatioApprox₂ (x1 / (95 / 1000)) * x1 *
          Real.exp (-x1 / (95 / 1000))
        = (Real.lvRatioApprox₂ (x1 / (95 / 1000)) * x1) *
            (chat ^ (m / (3 / 4)) * Real.exp (-x1 / (95 / 1000))) := by ring
      _ ≤ (324 / 1000 + 404 / 1000 * m) * Real.exp (1099 / 1000 * m - 2631 / 1000) :=
          mul_le_mul h_lin_ub h_exp_comb (mul_nonneg (Real.rpow_nonneg hchat_pos.le _)
            (Real.exp_pos _).le) (by linarith)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm3)]
    have hm_ge : 3 / 10 ≤ m := not_lt.mp hm3
    rcases eq_or_lt_of_le hm_ge with rfl | hm_gt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_rfl : (3 / 10 : ℝ) ≤ 3 / 10) h)]
      have h1 := h_large_branch (3 / 10) le_rfl
      exact h1.trans exp_case1_03_gap
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hm_gt)]
      exact h_large_branch m hm_ge

private lemma barEta_at_corner_case2 {m : ℝ} (hm : 0 < m) :
    barEta Real.lvRatioApprox₂ (1 / 10) (1 / 100) m (2 / 3) (7 / 10) (1 / 10) ≤ etaHat2 m := by
  rw [barEta_def, etaHat2_def]
  dsimp only
  have hh_eq : (1 - (1 / 100 : ℝ)) * (1 / 100 + 1 / 10) = 1089 / 10000 := by norm_num
  rw [hh_eq]
  let chat := Real.exp ((1 / 100) / (7 / 10)) * ((7 / 10 + 1 / 10) / (1 - 7 / 10)) *
    (1 / (1 / 10 + 1 / 100))
  have hchat_pos : 0 < chat := by positivity
  have hchat_ub : chat < 245913 / 10000 := by
    have harg : (1 / 100 : ℝ) / (7 / 10) = 1 / 70 := by norm_num
    have hconst :
        ((7 / 10 + 1 / 10 : ℝ) / (1 - 7 / 10)) * (1 / (1 / 10 + 1 / 100)) = 800 / 33 := by
      norm_num
    have h_eq : chat = Real.exp (1 / 70 : ℝ) * (800 / 33) := by
      dsimp [chat]; rw [harg, mul_assoc, hconst]
    rw [h_eq]; linarith [exp_one_seventieth_lt]
  have h_log_chat : Real.log chat < 320240 / 100000 := by
    rw [Real.log_lt_iff_lt_exp hchat_pos]
    linarith [exp_320240_ge]
  have hc_short_eq : 1 - Real.log (1 / 100 : ℝ) + Real.log ((1 - 1 / 10) / 2) =
      1 + 2 * Real.log 3 + Real.log 5 := by
    rw [show 1 - Real.log (1 / 100 : ℝ) + Real.log ((1 - 1 / 10) / 2) =
        1 + (Real.log (9 / 20) - Real.log (1 / 100)) by ring,
      ← Real.log_div (by norm_num) (by norm_num),
      show (9 / 20 : ℝ) / (1 / 100) = 3 ^ 2 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  have h_large_branch : ∀ m' : ℝ, 3 / 10 ≤ m' →
      let x1 := (1 - 4 / 5) * (4 / 5 + 1 / 10) +
        m' * (4 / 5 - 1 / 100 * (1 - Real.log (1 / 100) + Real.log (4 / 5)))
      chat ^ (m' / (2 / 3)) * Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 *
          Real.exp (-x1 / (1089 / 10000)) ≤
        (201 / 1000 + 832 / 1000 * m') * Real.exp (-(2048 / 1000) * m' - 1652 / 1000) := by
    intro m' hm' x1
    have hc_lb : 7461797 / 10 ^ 7 ≤
        4 / 5 - 1 / 100 * (1 - Real.log (1 / 100) + Real.log (4 / 5)) := by
      rw [log_div_four_fifths_case2]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hc_ub :
        4 / 5 - 1 / 100 * (1 - Real.log (1 / 100) + Real.log (4 / 5)) ≤ 74618 / 10 ^ 5 := by
      rw [log_div_four_fifths_case2]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
    have hx1_lb : 18 / 100 + (7461797 / 10 ^ 7) * m' ≤ x1 := by
      have h0 : (1 - 4 / 5 : ℝ) * (4 / 5 + 1 / 10) = 18 / 100 := by norm_num
      have hm'_pos : 0 ≤ m' := by linarith
      have hmul := mul_le_mul_of_nonneg_left hc_lb hm'_pos
      dsimp [x1]; linarith
    have hx1_ub : x1 ≤ 18 / 100 + (74618 / 10 ^ 5) * m' := by
      have h0 : (1 - 4 / 5 : ℝ) * (4 / 5 + 1 / 10) = 18 / 100 := by norm_num
      have hm'_pos : 0 ≤ m' := by linarith
      have hmul := mul_le_mul_of_nonneg_left hc_ub hm'_pos
      dsimp [x1]; linarith
    have hx1_ge_03 : (18 / 100 : ℝ) + (7461797 / 10 ^ 7) * (3 / 10) ≤ x1 := by nlinarith
    have hy_ge : 3708 / 1000 ≤ x1 / (1089 / 10000) := by linarith
    have hz_lt : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) < 1115 / 1000 :=
      lvRatioApprox₂_lt_of_y_ge (by norm_num) hy_ge (by norm_num) (by norm_num)
        (by norm_num : (0 : ℝ) < 407 / 10)
        (exp_ge_of_div_four (x := 3708 / 1000) (l := 407 / 10) (by norm_num)
          (by norm_num [expPoly9]) (by norm_num [expPoly9])) (by norm_num)
    have h_exp_ub : Real.exp (-x1 / (1089 / 10000)) ≤
        Real.exp (-(18 / 100 + (7461797 / 10 ^ 7) * m') / (1089 / 10000)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h_pow_ub : chat ^ (m' / (2 / 3)) ≤ Real.exp (m' * ((320240 / 100000) / (2 / 3))) := by
      rw [Real.rpow_def_of_pos hchat_pos]
      have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_log_chat.le
        (by norm_num : (0 : ℝ) ≤ 2 / 3)) (by linarith : 0 ≤ m')
      have h_re : Real.log chat * (m' / (2 / 3)) = m' * (Real.log chat / (2 / 3)) := by ring
      exact Real.exp_le_exp.mpr (by linarith)
    have h_exp_comb : chat ^ (m' / (2 / 3)) * Real.exp (-x1 / (1089 / 10000)) ≤
        Real.exp (-(2048 / 1000) * m' - 1652 / 1000) := by
      calc chat ^ (m' / (2 / 3)) * Real.exp (-x1 / (1089 / 10000))
          ≤ Real.exp (m' * ((320240 / 100000) / (2 / 3))) *
              Real.exp (-(18 / 100 + (7461797 / 10 ^ 7) * m') / (1089 / 10000)) :=
            mul_le_mul h_pow_ub h_exp_ub (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (m' * ((320240 / 100000) / (2 / 3)) -
              (18 / 100 + (7461797 / 10 ^ 7) * m') / (1089 / 10000)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(2048 / 1000) * m' - 1652 / 1000) :=
            Real.exp_le_exp.mpr (by linarith [hm'])
    have hx1_pos : 0 < x1 := by linarith [hx1_ge_03]
    have h_lin_ub : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 ≤
        201 / 1000 + 832 / 1000 * m' := by
      have h1 : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 ≤ (1115 / 1000) * x1 :=
        mul_le_mul_of_nonneg_right hz_lt.le hx1_pos.le
      nlinarith [hm']
    calc chat ^ (m' / (2 / 3)) * Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 *
          Real.exp (-x1 / (1089 / 10000))
        = (Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1) *
            (chat ^ (m' / (2 / 3)) * Real.exp (-x1 / (1089 / 10000))) := by ring
      _ ≤ (201 / 1000 + 832 / 1000 * m') *
            Real.exp (-(2048 / 1000) * m' - 1652 / 1000) :=
          mul_le_mul h_lin_ub h_exp_comb (mul_nonneg (Real.rpow_nonneg hchat_pos.le _)
            (Real.exp_pos _).le) (by linarith)
  rw [x1Simp_def]
  by_cases hm3 : m < 3 / 10
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm3 h), ite_eq_left_iff.mpr (fun h ↦ absurd hm3.le h)]
    let x1 := 1 / 4 + m * ((1 - 1 / 10) / 2 - 1 / 100 * (1 - Real.log (1 / 100) +
      Real.log ((1 - 1 / 10) / 2)))
    have hc_lb : 401933 / 10 ^ 6 ≤ (1 - 1 / 10) / 2 -
        1 / 100 * (1 - Real.log (1 / 100) + Real.log ((1 - 1 / 10) / 2)) := by
      rw [hc_short_eq]; linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
    have hc_ub : (1 - 1 / 10) / 2 -
        1 / 100 * (1 - Real.log (1 / 100) + Real.log ((1 - 1 / 10) / 2)) ≤ 401934 / 10 ^ 6 := by
      rw [hc_short_eq]; linarith [Real.log_three_gt_d9, Real.log_five_gt_d9]
    have hx1_lb : 1 / 4 + (401933 / 10 ^ 6) * m ≤ x1 := by
      have hmul := mul_le_mul_of_nonneg_left hc_lb hm.le; dsimp [x1]; linarith
    have hx1_ub : x1 ≤ 1 / 4 + (401934 / 10 ^ 6) * m := by
      have hmul := mul_le_mul_of_nonneg_left hc_ub hm.le; dsimp [x1]; linarith
    have hy_ge : 22956 / 10000 ≤ x1 / (1089 / 10000) := by nlinarith [hm]
    have hz_lt : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) < 1399 / 1000 :=
      lvRatioApprox₂_lt_of_y_ge (by norm_num) hy_ge (by norm_num) (by norm_num)
        (by norm_num : (0 : ℝ) < 993 / 100)
        (exp_ge_of_div_four (x := 22956 / 10000) (l := 993 / 100) (by norm_num)
          (by norm_num [expPoly9]) (by norm_num [expPoly9])) (by norm_num)
    have h_exp_ub : Real.exp (-x1 / (1089 / 10000)) ≤
        Real.exp (-(1 / 4 + (401933 / 10 ^ 6) * m) / (1089 / 10000)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h_pow_ub : chat ^ (m / (2 / 3)) ≤ Real.exp (m * ((320240 / 100000) / (2 / 3))) := by
      rw [Real.rpow_def_of_pos hchat_pos]
      have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_log_chat.le
        (by norm_num : (0 : ℝ) ≤ 2 / 3)) hm.le
      have h_re : Real.log chat * (m / (2 / 3)) = m * (Real.log chat / (2 / 3)) := by ring
      exact Real.exp_le_exp.mpr (by linarith)
    have h_exp_comb : chat ^ (m / (2 / 3)) * Real.exp (-x1 / (1089 / 10000)) ≤
        Real.exp (1113 / 1000 * m - 2295 / 1000) := by
      calc chat ^ (m / (2 / 3)) * Real.exp (-x1 / (1089 / 10000))
          ≤ Real.exp (m * ((320240 / 100000) / (2 / 3))) *
              Real.exp (-(1 / 4 + (401933 / 10 ^ 6) * m) / (1089 / 10000)) :=
            mul_le_mul h_pow_ub h_exp_ub (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (m * ((320240 / 100000) / (2 / 3)) -
              (1 / 4 + (401933 / 10 ^ 6) * m) / (1089 / 10000)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (1113 / 1000 * m - 2295 / 1000) :=
            Real.exp_le_exp.mpr (by linarith [hm])
    have hx1_pos : 0 < x1 := by nlinarith [hm]
    have h_lin_ub : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 ≤
        350 / 1000 + 563 / 1000 * m := by
      have h1 : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 ≤ (1399 / 1000) * x1 :=
        mul_le_mul_of_nonneg_right hz_lt.le hx1_pos.le
      nlinarith [hm]
    calc chat ^ (m / (2 / 3)) * Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 *
          Real.exp (-x1 / (1089 / 10000))
        = (Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1) *
            (chat ^ (m / (2 / 3)) * Real.exp (-x1 / (1089 / 10000))) := by ring
      _ ≤ (350 / 1000 + 563 / 1000 * m) * Real.exp (1113 / 1000 * m - 2295 / 1000) :=
          mul_le_mul h_lin_ub h_exp_comb (mul_nonneg (Real.rpow_nonneg hchat_pos.le _)
            (Real.exp_pos _).le) (by linarith)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm3)]
    have hm_ge : 3 / 10 ≤ m := not_lt.mp hm3
    rcases eq_or_lt_of_le hm_ge with rfl | hm_gt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_rfl : (3 / 10 : ℝ) ≤ 3 / 10) h)]
      have h1 := h_large_branch (3 / 10) le_rfl
      exact h1.trans exp_case2_03_gap
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hm_gt)]
      exact h_large_branch m hm_ge

theorem etaHat1_lt {m : ℝ} : etaHat1 m < 1 / 20 := by
  rw [etaHat1_def]
  split_ifs with hm3
  · have h_mon : (324 / 1000 + 404 / 1000 * m) * Real.exp (1099 / 1000 * m - 2631 / 1000) ≤
        (324 / 1000 + 404 / 1000 * (3 / 10)) * Real.exp (1099 / 1000 * (3 / 10) - 2631 / 1000) :=
      mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by linarith)
    exact h_mon.trans_lt exp_eta1_03_lt
  · have hm_ge : 3 / 10 ≤ m := (not_le.mp hm3).le
    have h_anti := strictAntiOn_lin_mul_exp_neg (a₀ := 681 / 1000) (b₀ := 190 / 1000)
      (c₀ := 2048 / 1000) (m₀ := 3 / 10) (by norm_num) (by norm_num) (by norm_num)
    have h_le := h_anti.antitoneOn (le_refl _) hm_ge hm_ge
    have h_eq : ∀ r : ℝ,
        (190 / 1000 + 681 / 1000 * r) * Real.exp (-(2048 / 1000) * r - 1789 / 1000) =
        (190 / 1000 + 681 / 1000 * r) * Real.exp (-(2048 / 1000) * r) *
          Real.exp (-(1789 / 1000)) :=
      fun r ↦ by rw [sub_eq_add_neg, Real.exp_add]; ring
    rw [h_eq m]
    have h_mul := mul_le_mul_of_nonneg_right h_le (Real.exp_pos (-(1789 / 1000))).le
    rw [← h_eq (3 / 10)] at h_mul
    exact h_mul.trans_lt exp_eta1_03_large_lt

private lemma barEta_corner_case2_lt_point_zero_seven {m : ℝ} (hm : 0 < m) :
    barEta Real.lvRatioApprox₂ (1 / 10) (1 / 100) m (2 / 3) (7 / 10) (1 / 10) < 7 / 100 := by
  by_cases hm3 : m < 3 / 10
  · by_cases hm2 : m ≤ 1 / 5
    · have h1 := barEta_at_corner_case2 hm
      rw [etaHat2_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm3.le h)] at h1
      have h_mon : (350 / 1000 + 563 / 1000 * m) * Real.exp (1113 / 1000 * m - 2295 / 1000) ≤
          (350 / 1000 + 563 / 1000 * (1 / 5)) *
            Real.exp (1113 / 1000 * (1 / 5) - 2295 / 1000) :=
        mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (by linarith)
      exact (h1.trans h_mon).trans_lt exp_eta2_02_lt
    · have hm_gt2 : 1 / 5 < m := lt_of_not_ge hm2
      rw [barEta_def]
      dsimp only
      rw [x1Simp_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm3 h)]
      have hh_eq : (1 - (1 / 100 : ℝ)) * (1 / 100 + 1 / 10) = 1089 / 10000 := by norm_num
      rw [hh_eq]
      let chat := Real.exp ((1 / 100) / (7 / 10)) * ((7 / 10 + 1 / 10) / (1 - 7 / 10)) *
        (1 / (1 / 10 + 1 / 100))
      have hchat_pos : 0 < chat := by positivity
      have hchat_ub : chat < 245913 / 10000 := by
        have harg : (1 / 100 : ℝ) / (7 / 10) = 1 / 70 := by norm_num
        have hconst :
            ((7 / 10 + 1 / 10 : ℝ) / (1 - 7 / 10)) * (1 / (1 / 10 + 1 / 100)) = 800 / 33 := by
          norm_num
        have h_eq : chat = Real.exp (1 / 70 : ℝ) * (800 / 33) := by
          dsimp [chat]; rw [harg, mul_assoc, hconst]
        rw [h_eq]; linarith [exp_one_seventieth_lt]
      have h_log_chat : Real.log chat < 320240 / 100000 := by
        rw [Real.log_lt_iff_lt_exp hchat_pos]
        linarith [exp_320240_ge]
      have hc_short_eq : 1 - Real.log (1 / 100 : ℝ) + Real.log ((1 - 1 / 10) / 2) =
          1 + 2 * Real.log 3 + Real.log 5 := by
        rw [show 1 - Real.log (1 / 100 : ℝ) + Real.log ((1 - 1 / 10) / 2) =
            1 + (Real.log (9 / 20) - Real.log (1 / 100)) by ring,
          ← Real.log_div (by norm_num) (by norm_num),
          show (9 / 20 : ℝ) / (1 / 100) = 3 ^ 2 * 5 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        ring
      let x1 := 1 / 4 + m * ((1 - 1 / 10) / 2 - 1 / 100 * (1 - Real.log (1 / 100) +
        Real.log ((1 - 1 / 10) / 2)))
      have hc_lb : 401933 / 10 ^ 6 ≤ (1 - 1 / 10) / 2 -
          1 / 100 * (1 - Real.log (1 / 100) + Real.log ((1 - 1 / 10) / 2)) := by
        rw [hc_short_eq]; linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
      have hc_ub : (1 - 1 / 10) / 2 -
          1 / 100 * (1 - Real.log (1 / 100) + Real.log ((1 - 1 / 10) / 2)) ≤ 401934 / 10 ^ 6 := by
        rw [hc_short_eq]; linarith [Real.log_three_gt_d9, Real.log_five_gt_d9]
      have hx1_lb : 1 / 4 + (401933 / 10 ^ 6) * m ≤ x1 := by
        have hmul := mul_le_mul_of_nonneg_left hc_lb hm.le; dsimp [x1]; linarith
      have hx1_ub : x1 ≤ 1 / 4 + (401934 / 10 ^ 6) * m := by
        have hmul := mul_le_mul_of_nonneg_left hc_ub hm.le; dsimp [x1]; linarith
      have hy_ge : 3033 / 1000 ≤ x1 / (1089 / 10000) := by nlinarith [hm_gt2]
      have hz_lt : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) < 121 / 100 :=
        lvRatioApprox₂_lt_of_y_ge (by norm_num) hy_ge (by norm_num) (by norm_num)
          (by norm_num : (0 : ℝ) < 207 / 10)
          (exp_ge_of_div_four (x := 3033 / 1000) (l := 207 / 10) (by norm_num)
            (by norm_num [expPoly9]) (by norm_num [expPoly9])) (by norm_num)
      have h_exp_ub : Real.exp (-x1 / (1089 / 10000)) ≤
          Real.exp (-(1 / 4 + (401933 / 10 ^ 6) * m) / (1089 / 10000)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h_pow_ub : chat ^ (m / (2 / 3)) ≤ Real.exp (m * ((320240 / 100000) / (2 / 3))) := by
        rw [Real.rpow_def_of_pos hchat_pos]
        have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_log_chat.le
          (by norm_num : (0 : ℝ) ≤ 2 / 3)) hm.le
        have h_re : Real.log chat * (m / (2 / 3)) = m * (Real.log chat / (2 / 3)) := by ring
        exact Real.exp_le_exp.mpr (by linarith)
      have h_exp_comb : chat ^ (m / (2 / 3)) * Real.exp (-x1 / (1089 / 10000)) ≤
          Real.exp (1113 / 1000 * (3 / 10) - 2295 / 1000) := by
        calc chat ^ (m / (2 / 3)) * Real.exp (-x1 / (1089 / 10000))
            ≤ Real.exp (m * ((320240 / 100000) / (2 / 3))) *
                Real.exp (-(1 / 4 + (401933 / 10 ^ 6) * m) / (1089 / 10000)) :=
              mul_le_mul h_pow_ub h_exp_ub (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp (m * ((320240 / 100000) / (2 / 3)) -
                (1 / 4 + (401933 / 10 ^ 6) * m) / (1089 / 10000)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (1113 / 1000 * (3 / 10) - 2295 / 1000) :=
              Real.exp_le_exp.mpr (by linarith [hm, hm3])
      have hx1_pos : 0 < x1 := by nlinarith [hm]
      have hx1_le_end : x1 ≤ 1 / 4 + (401934 / 10 ^ 6) * (3 / 10) := by nlinarith [hm3]
      have h_lin_ub : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 ≤
          (121 / 100) * (1 / 4 + (401934 / 10 ^ 6) * (3 / 10)) := by
        have h1 : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 ≤ (121 / 100) * x1 :=
          mul_le_mul_of_nonneg_right hz_lt.le hx1_pos.le
        nlinarith
      have h_prod : chat ^ (m / (2 / 3)) * Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 *
          Real.exp (-x1 / (1089 / 10000)) ≤
          ((121 / 100) * (1 / 4 + (401934 / 10 ^ 6) * (3 / 10))) *
            Real.exp (1113 / 1000 * (3 / 10) - 2295 / 1000) := by
        calc chat ^ (m / (2 / 3)) * Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 *
              Real.exp (-x1 / (1089 / 10000))
            = (Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1) *
                (chat ^ (m / (2 / 3)) * Real.exp (-x1 / (1089 / 10000))) := by ring
          _ ≤ ((121 / 100) * (1 / 4 + (401934 / 10 ^ 6) * (3 / 10))) *
                Real.exp (1113 / 1000 * (3 / 10) - 2295 / 1000) :=
              mul_le_mul h_lin_ub h_exp_comb (mul_nonneg (Real.rpow_nonneg hchat_pos.le _)
                (Real.exp_pos _).le) (by norm_num)
      exact h_prod.trans_lt exp_eta2_03_mid_lt
  · have hm_ge : 3 / 10 ≤ m := not_lt.mp hm3
    rw [barEta_def]
    dsimp only
    rw [x1Simp_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm_ge)]
    have hh_eq : (1 - (1 / 100 : ℝ)) * (1 / 100 + 1 / 10) = 1089 / 10000 := by norm_num
    rw [hh_eq]
    let chat := Real.exp ((1 / 100) / (7 / 10)) * ((7 / 10 + 1 / 10) / (1 - 7 / 10)) *
      (1 / (1 / 10 + 1 / 100))
    have hchat_pos : 0 < chat := by positivity
    have hchat_ub : chat < 245913 / 10000 := by
      have harg : (1 / 100 : ℝ) / (7 / 10) = 1 / 70 := by norm_num
      have hconst :
          ((7 / 10 + 1 / 10 : ℝ) / (1 - 7 / 10)) * (1 / (1 / 10 + 1 / 100)) = 800 / 33 := by
        norm_num
      have h_eq : chat = Real.exp (1 / 70 : ℝ) * (800 / 33) := by
        dsimp [chat]; rw [harg, mul_assoc, hconst]
      rw [h_eq]; linarith [exp_one_seventieth_lt]
    have h_log_chat : Real.log chat < 320240 / 100000 := by
      rw [Real.log_lt_iff_lt_exp hchat_pos]
      linarith [exp_320240_ge]
    let x1 := (1 - 4 / 5) * (4 / 5 + 1 / 10) +
      m * (4 / 5 - 1 / 100 * (1 - Real.log (1 / 100) + Real.log (4 / 5)))
    have hc_lb : 7461797 / 10 ^ 7 ≤
        4 / 5 - 1 / 100 * (1 - Real.log (1 / 100) + Real.log (4 / 5)) := by
      rw [log_div_four_fifths_case2]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hc_ub :
        4 / 5 - 1 / 100 * (1 - Real.log (1 / 100) + Real.log (4 / 5)) ≤ 74618 / 10 ^ 5 := by
      rw [log_div_four_fifths_case2]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
    have hx1_lb : 18 / 100 + (7461797 / 10 ^ 7) * m ≤ x1 := by dsimp [x1]; nlinarith [hm]
    have hx1_ub : x1 ≤ 18 / 100 + (74618 / 10 ^ 5) * m := by dsimp [x1]; nlinarith [hm]
    have hy_ge : 3708 / 1000 ≤ x1 / (1089 / 10000) := by nlinarith [hm_ge]
    have hz_lt : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) < 1115 / 1000 :=
      lvRatioApprox₂_lt_of_y_ge (by norm_num) hy_ge (by norm_num) (by norm_num)
        (by norm_num : (0 : ℝ) < 407 / 10)
        (exp_ge_of_div_four (x := 3708 / 1000) (l := 407 / 10) (by norm_num)
          (by norm_num [expPoly9]) (by norm_num [expPoly9])) (by norm_num)
    have h_exp_ub : Real.exp (-x1 / (1089 / 10000)) ≤
        Real.exp (-(18 / 100 + (7461797 / 10 ^ 7) * m) / (1089 / 10000)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h_pow_ub : chat ^ (m / (2 / 3)) ≤ Real.exp (m * ((320240 / 100000) / (2 / 3))) := by
      rw [Real.rpow_def_of_pos hchat_pos]
      have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_log_chat.le
        (by norm_num : (0 : ℝ) ≤ 2 / 3)) hm.le
      have h_re : Real.log chat * (m / (2 / 3)) = m * (Real.log chat / (2 / 3)) := by ring
      exact Real.exp_le_exp.mpr (by linarith)
    have h_exp_comb : chat ^ (m / (2 / 3)) * Real.exp (-x1 / (1089 / 10000)) ≤
        Real.exp (-(2048 / 1000) * m - 1652 / 1000) := by
      calc chat ^ (m / (2 / 3)) * Real.exp (-x1 / (1089 / 10000))
          ≤ Real.exp (m * ((320240 / 100000) / (2 / 3))) *
              Real.exp (-(18 / 100 + (7461797 / 10 ^ 7) * m) / (1089 / 10000)) :=
            mul_le_mul h_pow_ub h_exp_ub (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (m * ((320240 / 100000) / (2 / 3)) -
              (18 / 100 + (7461797 / 10 ^ 7) * m) / (1089 / 10000)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(2048 / 1000) * m - 1652 / 1000) :=
            Real.exp_le_exp.mpr (by linarith [hm_ge])
    have hx1_pos : 0 < x1 := by nlinarith [hm_ge]
    have h_lin_ub : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 ≤
        201 / 1000 + 832 / 1000 * m := by
      have h1 : Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 ≤ (1115 / 1000) * x1 :=
        mul_le_mul_of_nonneg_right hz_lt.le hx1_pos.le
      nlinarith [hm_ge]
    have h_anti := strictAntiOn_lin_mul_exp_neg (a₀ := 832 / 1000) (b₀ := 201 / 1000)
      (c₀ := 2048 / 1000) (m₀ := 3 / 10) (by norm_num) (by norm_num) (by norm_num)
    have h_le := h_anti.antitoneOn (le_refl _) hm_ge hm_ge
    have h_eq : ∀ r : ℝ,
        (201 / 1000 + 832 / 1000 * r) * Real.exp (-(2048 / 1000) * r - 1652 / 1000) =
        (201 / 1000 + 832 / 1000 * r) * Real.exp (-(2048 / 1000) * r) * Real.exp (-(1652 / 1000)) :=
      fun r ↦ by rw [sub_eq_add_neg, Real.exp_add]; ring
    have h_bnd : (201 / 1000 + 832 / 1000 * m) * Real.exp (-(2048 / 1000) * m - 1652 / 1000) ≤
        (201 / 1000 + 832 / 1000 * (3 / 10)) *
          Real.exp (-(2048 / 1000) * (3 / 10) - 1652 / 1000) := by
      rw [h_eq m, h_eq (3 / 10)]
      exact mul_le_mul_of_nonneg_right h_le (Real.exp_pos _).le
    have h_comb : chat ^ (m / (2 / 3)) * Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 *
        Real.exp (-x1 / (1089 / 10000)) ≤
        (201 / 1000 + 832 / 1000 * m) * Real.exp (-(2048 / 1000) * m - 1652 / 1000) := by
      calc chat ^ (m / (2 / 3)) * Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1 *
            Real.exp (-x1 / (1089 / 10000))
          = (Real.lvRatioApprox₂ (x1 / (1089 / 10000)) * x1) *
              (chat ^ (m / (2 / 3)) * Real.exp (-x1 / (1089 / 10000))) := by ring
        _ ≤ (201 / 1000 + 832 / 1000 * m) *
              Real.exp (-(2048 / 1000) * m - 1652 / 1000) :=
            mul_le_mul h_lin_ub h_exp_comb (mul_nonneg (Real.rpow_nonneg hchat_pos.le _)
              (Real.exp_pos _).le) (by linarith)
    exact (h_comb.trans h_bnd).trans_lt exp_eta2_03_large_lt

private lemma x3_lt_one_sub_k_h_aux (p : Params) {k h_max cx y_lo elow z_u x1 : ℝ}
    (hh_ub : p.h p.lam ≤ h_max) (hh_lt_x1 : p.h p.lam < x1)
    (hcx_pos : 0 < cx) (hcx_le : cx ≤ x1) (hh_le_cx : h_max ≤ cx)
    (hy_lo : 1 < y_lo) (hy_lo_le : y_lo ≤ cx / h_max)
    (helow : 0 < elow) (hexp_lb_y : elow ≤ Real.exp y_lo)
    (hz_ineq :
      (y_lo / elow) * z_u * ((3678794412 / 10 ^ 10) * z_u + 7182818286 / 10 ^ 10) < z_u - 1)
    (hzu_gt : 1 < z_u) (hzu_le : z_u ≤ 5 / 2)
    (h_num : z_u * ((cx / h_max) * Real.exp (-(cx / h_max))) < 1 - k)
    {x₃ : ℝ} (hx₃_u : x₃ < p.xminUpper p.lam x1) :
    x₃ < (1 - k) * p.h p.lam := by
  have hh_lam_pos : 0 < p.h p.lam := p.hlam_pos
  have hh_max_pos : 0 < h_max := hh_lam_pos.trans_le hh_ub
  have hy_ge : y_lo ≤ x1 / p.h p.lam :=
    hy_lo_le.trans (div_le_div₀ (hcx_pos.le.trans hcx_le) hcx_le hh_lam_pos hh_ub)
  have hz_lt : Real.lvRatioApprox₂ (x1 / p.h p.lam) < z_u :=
    lvRatioApprox₂_lt_of_y_ge hy_lo hy_ge hzu_gt hzu_le helow hexp_lb_y hz_ineq
  have h_mul_anti := (strictAntiOn_mul_exp_neg_div hh_lam_pos).antitoneOn
    (hh_ub.trans hh_le_cx) (hh_lt_x1.le) hcx_le
  have h_ratio_anti : cx / p.h p.lam * Real.exp (-cx / p.h p.lam) ≤
      (cx / h_max) * Real.exp (-(cx / h_max)) := by
    have h1 : cx / h_max ≤ cx / p.h p.lam := div_le_div₀ hcx_pos.le le_rfl hh_lam_pos hh_ub
    have h_one : 1 ≤ cx / h_max := (one_le_div hh_max_pos).mpr hh_le_cx
    have h_anti := Real.strictAntiOn_mul_exp_neg_Ici.antitoneOn h_one (h_one.trans h1) h1
    simpa [neg_div] using h_anti
  have h_div : x₃ / p.h p.lam < 1 - k := by
    calc x₃ / p.h p.lam
        < p.xminUpper p.lam x1 / p.h p.lam := div_lt_div_of_pos_right hx₃_u hh_lam_pos
      _ = Real.lvRatioApprox₂ (x1 / p.h p.lam) * (x1 * Real.exp (-x1 / p.h p.lam)) / p.h p.lam := by
          rw [xminUpper_def]
      _ ≤ z_u * (cx * Real.exp (-cx / p.h p.lam)) / p.h p.lam := by
          refine div_le_div_of_nonneg_right ?_ hh_lam_pos.le
          exact mul_le_mul hz_lt.le h_mul_anti
            (mul_nonneg (p.hlam_pos.le.trans hh_lt_x1.le) (Real.exp_pos _).le)
            (zero_lt_one.trans hzu_gt).le
      _ = z_u * (cx / p.h p.lam * Real.exp (-cx / p.h p.lam)) := by ring
      _ ≤ z_u * ((cx / h_max) * Real.exp (-(cx / h_max))) :=
          mul_le_mul_of_nonneg_left h_ratio_anti (zero_lt_one.trans hzu_gt).le
      _ < 1 - k := h_num
  exact (div_lt_iff₀ hh_lam_pos).mp h_div

private lemma x3_lt_one_sub_k_h_case1 (p : Params) (ha : p.a ≤ 1 / 20) (hl : p.lam ≤ 1 / 20)
    {γ : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ} (c : p.CycleCrossings γ t₀ s₀)
    (hγ : p.IsPositiveSolOn γ (Icc t₀ c.t₃)) (hs₀_ge : 4 / 5 ≤ s₀) (hs₀_lt : s₀ < 1)
    (hinit : γ t₀ = (s₀, p.h s₀)) :
    (γ c.t₃).2 < (1 - 3 / 4) * p.h p.lam := by
  have hst3 := c.statement3 hγ (by linarith [p.ha] : (1 - p.a) / 2 ≤ s₀) hs₀_lt hinit
  have hx1_ge := p.x1Simp_le_xmaxLower hs₀_ge ha (by linarith [hl])
  have hh_ub : p.h p.lam ≤ 95 / 1000 := by rw [h_apply]; nlinarith [p.ha, p.hlam]
  have h_lb := x1Simp_case1_ge p.ha p.hlam hl p.hm.le
  have hh_lt_x1 : p.h p.lam < x1Simp p.a p.lam p.m (1 / 20) :=
    lt_of_le_of_lt hh_ub (by linarith [h_lb.1])
  have hx3_lt_u : (γ c.t₃).2 < p.xminUpper p.lam (x1Simp p.a p.lam p.m (1 / 20)) :=
    hst3.2.trans_le (p.xminUpper_strictAnti.antitoneOn hh_lt_x1 (hh_lt_x1.trans_le hx1_ge) hx1_ge)
  by_cases hm3 : p.m < 3 / 10
  · exact x3_lt_one_sub_k_h_aux p (k := 3 / 4) (h_max := 95 / 1000) (cx := 1 / 4)
      (y_lo := 26315 / 10000) (elow := 1389 / 100) (z_u := 1293 / 1000)
      hh_ub hh_lt_x1 (by norm_num) h_lb.1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (exp_ge_of_div_four (x := 26315 / 10000) (l := 1389 / 100) (by norm_num)
        (by norm_num [expPoly9]) (by norm_num [expPoly9]))
      (by norm_num) (by norm_num) (by norm_num) exp_x3_case1_s_lt hx3_lt_u
  · have hm_ge : 3 / 10 ≤ p.m := not_lt.mp hm3
    exact x3_lt_one_sub_k_h_aux p (k := 3 / 4) (h_max := 95 / 1000) (cx := 343 / 1000)
      (y_lo := 361 / 100) (elow := 369 / 10) (z_u := 1125 / 1000)
      hh_ub hh_lt_x1 (by norm_num) (h_lb.2 hm_ge) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (exp_ge_of_div_four (x := 361 / 100) (l := 369 / 10) (by norm_num)
        (by norm_num [expPoly9]) (by norm_num [expPoly9]))
      (by norm_num) (by norm_num) (by norm_num) exp_x3_case1_l_lt hx3_lt_u

private lemma x3_lt_one_sub_k_h_case2 (p : Params) (ha : p.a ≤ 1 / 10) (hl : p.lam ≤ 1 / 100)
    {γ : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ} (c : p.CycleCrossings γ t₀ s₀)
    (hγ : p.IsPositiveSolOn γ (Icc t₀ c.t₃)) (hs₀_ge : 4 / 5 ≤ s₀) (hs₀_lt : s₀ < 1)
    (hinit : γ t₀ = (s₀, p.h s₀)) :
    (γ c.t₃).2 < (1 - 2 / 3) * p.h p.lam := by
  have hst3 := c.statement3 hγ (by linarith [p.ha] : (1 - p.a) / 2 ≤ s₀) hs₀_lt hinit
  have hx1_ge := p.x1Simp_le_xmaxLower hs₀_ge ha (by linarith [hl])
  have hh_ub : p.h p.lam ≤ 1089 / 10000 := by rw [h_apply]; nlinarith [p.ha, p.hlam]
  have h_lb := x1Simp_case2_ge p.ha p.hlam hl p.hm.le
  have hh_lt_x1 : p.h p.lam < x1Simp p.a p.lam p.m (1 / 10) :=
    lt_of_le_of_lt hh_ub (by linarith [h_lb.1])
  have hx3_lt_u : (γ c.t₃).2 < p.xminUpper p.lam (x1Simp p.a p.lam p.m (1 / 10)) :=
    hst3.2.trans_le (p.xminUpper_strictAnti.antitoneOn hh_lt_x1 (hh_lt_x1.trans_le hx1_ge) hx1_ge)
  by_cases hm3 : p.m < 3 / 10
  · exact x3_lt_one_sub_k_h_aux p (k := 2 / 3) (h_max := 1089 / 10000) (cx := 1 / 4)
      (y_lo := 22956 / 10000) (elow := 993 / 100) (z_u := 1399 / 1000)
      hh_ub hh_lt_x1 (by norm_num) h_lb.1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (exp_ge_of_div_four (x := 22956 / 10000) (l := 993 / 100) (by norm_num)
        (by norm_num [expPoly9]) (by norm_num [expPoly9]))
      (by norm_num) (by norm_num) (by norm_num) exp_x3_case2_s_lt hx3_lt_u
  · have hm_ge : 3 / 10 ≤ p.m := not_lt.mp hm3
    exact x3_lt_one_sub_k_h_aux p (k := 2 / 3) (h_max := 1089 / 10000) (cx := 383 / 1000)
      (y_lo := 351 / 100) (elow := 334 / 10) (z_u := 114 / 100)
      hh_ub hh_lt_x1 (by norm_num) (h_lb.2 hm_ge) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (exp_ge_of_div_four (x := 351 / 100) (l := 334 / 10) (by norm_num)
        (by norm_num [expPoly9]) (by norm_num [expPoly9]))
      (by norm_num) (by norm_num) (by norm_num) exp_x3_case2_l_lt hx3_lt_u

/-- **Lemma 4.1 (`le:step1`)**: under `IsSmallParam` and `0.8 ≤ s₀ < 1`, any `CycleCrossings`
trajectory starting at `(s₀, h s₀)` crosses `s_γ = 0.7` before exiting Region 4 (`0.7 < s₄`),
and at the intersection `(s_γ, x_γ)` satisfies `x_γ < etaHat1 m` when `a, λ ≤ 1/20` and
`x_γ < etaHat2 m` when `a ≤ 1/10, λ ≤ 1/100` (in particular when `λ ≤ a / 10`). -/
theorem CycleCrossings.lemma4_1_step1 {p : Params} {γ : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ}
    (c : p.CycleCrossings γ t₀ s₀) (hγ : p.IsPositiveSolOn γ (Icc t₀ c.t₄))
    (hs₀_ge : 4 / 5 ≤ s₀) (hs₀_lt : s₀ < 1) (hinit : γ t₀ = (s₀, p.h s₀)) :
    (p.a ≤ 1 / 20 ∧ p.lam ≤ 1 / 20 →
      ∃ t_gamma ∈ Ioo c.t₃ c.t₄, (γ t_gamma).1 = 7 / 10 ∧ (γ t_gamma).2 < etaHat1 p.m) ∧
    (p.a ≤ 1 / 10 ∧ p.lam ≤ 1 / 100 →
      ∃ t_gamma ∈ Ioo c.t₃ c.t₄, (γ t_gamma).1 = 7 / 10 ∧ (γ t_gamma).2 < etaHat2 p.m) := by
  have hs₀_half : (1 - p.a) / 2 ≤ s₀ := by linarith [p.ha]
  have hst3 := c.statement3 (hγ.mono (Icc_subset_Icc le_rfl c.ht₃₄.le)) hs₀_half hs₀_lt hinit
  constructor
  · rintro ⟨ha, hl⟩
    have hx1_ge := p.x1Simp_le_xmaxLower hs₀_ge ha (by linarith [hl])
    have hh_ub : p.h p.lam ≤ 95 / 1000 := by rw [h_apply]; nlinarith [p.ha, p.hlam]
    have hh_lt_x1 : p.h p.lam < x1Simp p.a p.lam p.m (1 / 20) :=
      lt_of_le_of_lt hh_ub (by linarith [(x1Simp_case1_ge p.ha p.hlam hl p.hm.le).1])
    have h_eta_lt_bar : p.etaParam (3 / 4) (7 / 10) (γ c.t₃).2 < etaHat1 p.m := by
      have h_xmin_le := p.xminUpper_strictAnti.antitoneOn hh_lt_x1 (hh_lt_x1.trans_le hx1_ge) hx1_ge
      have hx3_lt := hst3.2.trans_le h_xmin_le
      have h_eta_mono := p.etaParam_strictMono_u (by norm_num : (0 : ℝ) < 7 / 10)
        (by norm_num : (7 / 10 : ℝ) < 1) hx3_lt (k := 3 / 4)
      have h_bar := p.etaParam_le_barEta (by norm_num : (0 : ℝ) < 7 / 10)
        (by norm_num : (7 / 10 : ℝ) < 1) hh_lt_x1 le_rfl (k := 3 / 4)
      exact h_eta_mono.trans_le (h_bar.trans ((barEta_case1_box p ha hl).trans
        (barEta_at_corner_case1 p.hm)))
    have h_eta_h : p.etaParam (3 / 4) (7 / 10) (γ c.t₃).2 < (1 - 3 / 4) * p.h (7 / 10) := by
      have h1 := h_eta_lt_bar.trans etaHat1_lt
      have h2 : (1 / 20 : ℝ) < (1 - 3 / 4) * p.h (7 / 10) := by
        rw [h_apply]; nlinarith [p.ha]
      exact h1.trans h2
    have hx3_k := x3_lt_one_sub_k_h_case1 p ha hl c (hγ.mono (Icc_subset_Icc le_rfl c.ht₃₄.le))
      hs₀_ge hs₀_lt hinit
    obtain ⟨t_gamma, htm, hsg, _, hxt, _⟩ := p.lemma4_4_crossing
      (hγ.mono (Icc_subset_Icc (c.ht₀₁.trans (c.ht₁₂.trans c.ht₂₃)).le le_rfl)) c.ht₃₄
      (by norm_num) (by norm_num) (by norm_num)
      (Prod.ext c.hs₃ rfl) c.hx₄ c.hR4 hx3_k h_eta_h
    exact ⟨t_gamma, htm, hsg, hxt.trans h_eta_lt_bar⟩
  · rintro ⟨ha, hl⟩
    have hx1_ge := p.x1Simp_le_xmaxLower hs₀_ge ha (by linarith [hl])
    have hh_ub : p.h p.lam ≤ 1089 / 10000 := by rw [h_apply]; nlinarith [p.ha, p.hlam]
    have hh_lt_x1 : p.h p.lam < x1Simp p.a p.lam p.m (1 / 10) :=
      lt_of_le_of_lt hh_ub (by linarith [(x1Simp_case2_ge p.ha p.hlam hl p.hm.le).1])
    have h_eta_lt_corner : p.etaParam (2 / 3) (7 / 10) (γ c.t₃).2 <
        barEta Real.lvRatioApprox₂ (1 / 10) (1 / 100) p.m (2 / 3) (7 / 10) (1 / 10) := by
      have h_xmin_le := p.xminUpper_strictAnti.antitoneOn hh_lt_x1 (hh_lt_x1.trans_le hx1_ge) hx1_ge
      have hx3_lt := hst3.2.trans_le h_xmin_le
      have h_eta_mono := p.etaParam_strictMono_u (by norm_num : (0 : ℝ) < 7 / 10)
        (by norm_num : (7 / 10 : ℝ) < 1) hx3_lt (k := 2 / 3)
      have h_bar := p.etaParam_le_barEta (by norm_num : (0 : ℝ) < 7 / 10)
        (by norm_num : (7 / 10 : ℝ) < 1) hh_lt_x1 le_rfl (k := 2 / 3)
      exact h_eta_mono.trans_le (h_bar.trans (barEta_case2_box p ha hl))
    have h_eta_lt_bar : p.etaParam (2 / 3) (7 / 10) (γ c.t₃).2 < etaHat2 p.m :=
      h_eta_lt_corner.trans_le (barEta_at_corner_case2 p.hm)
    have h_eta_h : p.etaParam (2 / 3) (7 / 10) (γ c.t₃).2 < (1 - 2 / 3) * p.h (7 / 10) := by
      have h1 := h_eta_lt_corner.trans (barEta_corner_case2_lt_point_zero_seven p.hm)
      have h2 : (7 / 100 : ℝ) < (1 - 2 / 3) * p.h (7 / 10) := by
        rw [h_apply]; nlinarith [p.ha]
      exact h1.trans h2
    have hx3_k := x3_lt_one_sub_k_h_case2 p ha hl c (hγ.mono (Icc_subset_Icc le_rfl c.ht₃₄.le))
      hs₀_ge hs₀_lt hinit
    obtain ⟨t_gamma, htm, hsg, _, hxt, _⟩ := p.lemma4_4_crossing
      (hγ.mono (Icc_subset_Icc (c.ht₀₁.trans (c.ht₁₂.trans c.ht₂₃)).le le_rfl)) c.ht₃₄
      (by norm_num) (by norm_num) (by norm_num)
      (Prod.ext c.hs₃ rfl) c.hx₄ c.hR4 hx3_k h_eta_h
    exact ⟨t_gamma, htm, hsg, hxt.trans h_eta_lt_bar⟩

end Params

end Papers.arxiv_2311_16735
