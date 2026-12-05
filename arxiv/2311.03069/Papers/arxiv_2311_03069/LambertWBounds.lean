module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Analytical approximations of Lotka-Volterra integrals", arXiv:2311.03069,
   https://arxiv.org/abs/2311.03069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03069/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWSeries
public import Papers.arxiv_2311_03069.FirstOrderPade
public import Papers.arxiv_2311_03069.HigherOrderPade

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytical approximations and bounds for the principal Lambert $W$ function

This module formalizes the Lambert $W$ inequalities and series comparisons from the
"Implications for the Lambert $W$-function" subsection of Section 2 of Niklas L. P. Lundström
and Gunnar J. Söderbacka, "Analytical approximations of Lotka-Volterra integrals"
(arXiv:2311.03069, CC0 1.0), including Stewart's two-sided bounds on $W_0(-y e^{-y})$ for
$y > 1$, the repaired first-order and higher-order Padé approximations to $W_0(X)$ on
$[-e^{-1}, 0]$ (as well as their ordering on $(0, \infty)$ and counterexamples documenting the
reversed inequality signs in the preprint), the Hoorfar--Hassani upper bound, and the Maclaurin
series expansion.

## Main declarations

* `Papers.arxiv_2311_03069.stewart_lambertW_bounds`: Stewart's two-sided bounds
  $2 \ln y - y < \sqrt{8(y - 1 - \ln y)} - y < W_0(-y e^{-y}) < \ln y - 1$ for $y > 1$.
* `Papers.arxiv_2311_03069.lambertWPadeLinearBound`,
  `Papers.arxiv_2311_03069.lambertWPadeLowerBound`,
  `Papers.arxiv_2311_03069.lambertWPadeUpperBound`,
  `Papers.arxiv_2311_03069.lambertW_pade_bounds_Ioo`,
  `Papers.arxiv_2311_03069.lambertW_pade_bounds_Icc`,
  `Papers.arxiv_2311_03069.lambertW_pade_bounds_pos`: first-order Padé approximations
  $\mathcal{Z}_0, \mathcal{Z}_1, \mathcal{Z}_2$ and repaired inequality chains.
* `Papers.arxiv_2311_03069.lambertWHighPadeLowerBound`,
  `Papers.arxiv_2311_03069.lambertWHighPadeUpperBound₂`,
  `Papers.arxiv_2311_03069.lambertWHighPadeUpperBound₃`,
  `Papers.arxiv_2311_03069.lambertWHighPadeLowerBoundReg`,
  `Papers.arxiv_2311_03069.lambertWHighPadeUpperBound₂Reg`,
  `Papers.arxiv_2311_03069.lambertWHighPadeUpperBound₃Reg`,
  `Papers.arxiv_2311_03069.lambertW_high_pade_bounds_reg_Ioo`,
  `Papers.arxiv_2311_03069.lambertW_high_pade_bounds_reg_Icc`,
  `Papers.arxiv_2311_03069.lambertW_high_pade_bounds_Ioo`: higher-order Padé approximations
  $\widetilde{\mathcal{Z}}_1, \widetilde{\mathcal{Z}}_2, \widetilde{\mathcal{Z}}_3$ and repaired
  inequality chains.
* `Papers.arxiv_2311_03069.hoorfar_hassani_lambertW_lt`,
  `Papers.arxiv_2311_03069.hoorfar_hassani_lambertW_le`: Hoorfar--Hassani upper bound
  $W_0(X) \le (X + \bar{y}) / (1 + \ln \bar{y})$.
* `Papers.arxiv_2311_03069.lambertW_hasSum_series`,
  `Papers.arxiv_2311_03069.lambertW_tsum_series`,
  `Papers.arxiv_2311_03069.lambertW_series_first_five_terms`: Maclaurin series expansion.

## Source correspondence

* `LV_2024_05.tex` lines 620–625 (`\label{eq:S1}`, Stewart 2009):
  `Papers.arxiv_2311_03069.stewart_lambertW_bounds`.
* `LV_2024_05.tex` lines 647–665:
  `Papers.arxiv_2311_03069.lambertWPadeLinearBound`,
  `Papers.arxiv_2311_03069.lambertWPadeLowerBound`,
  `Papers.arxiv_2311_03069.lambertWPadeUpperBound`,
  `Papers.arxiv_2311_03069.lambertW_pade_bounds_Ioo`,
  `Papers.arxiv_2311_03069.lambertW_pade_bounds_Icc`,
  `Papers.arxiv_2311_03069.lambertW_pade_bounds_pos`,
  `Papers.arxiv_2311_03069.cor_lambert_neg_domain_counterexample`,
  `Papers.arxiv_2311_03069.cor_lambert_pos_domain_counterexample`.
* `LV_2024_05.tex` lines 684–694:
  `Papers.arxiv_2311_03069.hoorfar_hassani_lambertW_lt`,
  `Papers.arxiv_2311_03069.hoorfar_hassani_lambertW_le`,
  `Papers.arxiv_2311_03069.lambertW_hasSum_series`,
  `Papers.arxiv_2311_03069.lambertW_tsum_series`,
  `Papers.arxiv_2311_03069.lambertW_series_first_five_terms`.
* `LV_2024_05.tex` lines 720–741:
  `Papers.arxiv_2311_03069.lambertWHighPadeLowerBound`,
  `Papers.arxiv_2311_03069.lambertWHighPadeUpperBound₂`,
  `Papers.arxiv_2311_03069.lambertWHighPadeUpperBound₃`,
  `Papers.arxiv_2311_03069.lambertWHighPadeLowerBoundReg`,
  `Papers.arxiv_2311_03069.lambertWHighPadeUpperBound₂Reg`,
  `Papers.arxiv_2311_03069.lambertWHighPadeUpperBound₃Reg`,
  `Papers.arxiv_2311_03069.lambertW_high_pade_bounds_reg_Ioo`,
  `Papers.arxiv_2311_03069.lambertW_high_pade_bounds_reg_Icc`,
  `Papers.arxiv_2311_03069.lambertW_high_pade_bounds_Ioo`,
  `Papers.arxiv_2311_03069.cor_lambert_high_neg_domain_counterexample`.

## Formalization Notes

* In `LV_2024_05.tex` (arXiv:2311.03069), lines 647–665 and lines 720–741, the inequalities are
  stated without restricting $X$ to
  $[-e^{-1}, 0)$ and with reversed inequality signs: since $X = -Y < 0$ on $(-e^{-1}, 0)$,
  multiplying $1 < z_1 < z < z_2 < z_0$ and $1 < \tilde{z}_1 < z < \tilde{z}_i$ ($i = 2, 3$) by
  $X < 0$ yields $\mathcal{Z}_0(X) < \mathcal{Z}_2(X) < W_0(X) < \mathcal{Z}_1(X) < 0$ and
  $\widetilde{\mathcal{Z}}_i(X) < W_0(X) < \widetilde{\mathcal{Z}}_1(X)$ ($i = 2, 3$), whereas
  for $X > 0$ all approximants lie strictly below $W_0(X)$. In addition, the literal denominator
  $2(c_i + a_i X^{-1})$ in `\label{cor:Lambert_high}` is singular at $X = 0$; the regularized
  forms $\widetilde{\mathcal{Z}}_i^{\mathrm{reg}}(X)$ extend continuously across $[-e^{-1}, 0]$.
-/

public section

namespace Papers.arxiv_2311_03069

open Filter Finset Set Topology

/-! ### Stewart's two-sided inequalities for $W_0(-y e^{-y})$ -/

private lemma exp_sub_one_sub_gt_half_sq {u : ℝ} (hu : 0 < u) :
    u ^ 2 / 2 < Real.exp u - 1 - u := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t - t ^ 2 / 2
  have hg_mono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (by unfold g; fun_prop) fun t ht ↦ by
        rw [interior_Ici] at ht
        have hd : HasDerivAt g (Real.exp t - 1 - t) t := by
          have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          exact (((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).sub
            (hasDerivAt_id t)).sub h2 |>.congr_deriv (by ring)
        rw [hd.deriv]; linarith [Real.add_one_lt_exp ht.ne']
  have hgt : g 0 < g u := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu.le hu
  dsimp only [g] at hgt; simp only [Real.exp_zero] at hgt; linarith

private lemma exp_neg_sub_one_add_lt_half_sq {v : ℝ} (hv : 0 < v) :
    Real.exp (-v) - 1 + v < v ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
  have hg_mono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (by unfold g; fun_prop) fun t ht ↦ by
        rw [interior_Ici] at ht
        have hd : HasDerivAt g (Real.exp (-t) - 1 + t) t := by
          have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          refine (h1.sub (((hasDerivAt_neg t).exp.sub (hasDerivAt_const t 1)).add
            (hasDerivAt_id t))).congr_deriv (by ring)
        rw [hd.deriv]; linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')]
  have hgt : g 0 < g v := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hv.le hv
  dsimp only [g] at hgt; norm_num at hgt; linarith

private lemma exp_neg_sub_one_add_lt_quartic {v : ℝ} (hv : 0 < v) :
    Real.exp (-v) - 1 + v < v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 := by
  let g₂ : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1 + t - (t ^ 2 / 2 - t ^ 3 / 6)
  have hg₂_mono : StrictMonoOn g₂ (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold g₂; fun_prop) fun t ht ↦ by
      rw [interior_Ici] at ht
      have hd : HasDerivAt g₂ (t ^ 2 / 2 - (Real.exp (-t) - 1 + t)) t := by
        have d1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) t t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        have d2 : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 6) (t ^ 2 / 2) t :=
          ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
        refine ((((hasDerivAt_neg t).exp.sub (hasDerivAt_const t 1)).add (hasDerivAt_id t)).sub
          (d1.sub d2)).congr_deriv (by ring)
      rw [hd.deriv]; exact sub_pos.mpr (exp_neg_sub_one_add_lt_half_sq ht)
  let g₃ : ℝ → ℝ := fun t ↦ (t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - (Real.exp (-t) - 1 + t)
  have hg₃_mono : StrictMonoOn g₃ (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold g₃; fun_prop) fun t ht ↦ by
      rw [interior_Ici] at ht
      have hd : HasDerivAt g₃ (g₂ t) t := by
        have d1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) t t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        have d2 : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 6) (t ^ 2 / 2) t :=
          ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
        have d3 : HasDerivAt (fun r : ℝ ↦ r ^ 4 / 24) (t ^ 3 / 6) t :=
          ((hasDerivAt_pow 4 t).div_const 24).congr_deriv (by ring)
        refine (((d1.sub d2).add d3).sub
          (((hasDerivAt_neg t).exp.sub (hasDerivAt_const t 1)).add (hasDerivAt_id t))).congr_deriv
            (by dsimp only [g₂]; ring)
      rw [hd.deriv]
      have hgt := hg₂_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht
      dsimp only [g₂] at hgt ⊢; norm_num at hgt; linarith
  have hgt := hg₃_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hv.le hv
  dsimp only [g₃] at hgt; norm_num at hgt; linarith

private lemma exp_sub_one_sub_lt_pade {t : ℝ} (ht0 : 0 < t) (ht3 : t < 3) :
    Real.exp t - 1 - t < 3 * t ^ 2 / (2 * (3 - t)) := by
  let g : ℝ → ℝ := fun r ↦ 3 / 2 * r ^ 2 - (3 - r) * (Real.exp r - 1 - r)
  have hg_deriv1 : ∀ r : ℝ, HasDerivAt g (2 + r - (2 - r) * Real.exp r) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 3 / 2 * x ^ 2) (3 * r) r :=
      ((hasDerivAt_pow 2 r).const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ 3 - x) (-1) r :=
      (hasDerivAt_id r).const_sub 3 |>.congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1 - x) (Real.exp r - 1) r :=
      (((Real.hasDerivAt_exp r).sub (hasDerivAt_const r 1)).sub (hasDerivAt_id r)).congr_deriv
        (by ring)
    refine (h1.sub (h2.mul h3)).congr_deriv (by ring)
  have hg_deriv2 : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ 2 + x - (2 - x) * Real.exp x)
      (1 - (1 - r) * Real.exp r) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 + x) 1 r := (hasDerivAt_id r).const_add 2
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) r :=
      (hasDerivAt_id r).const_sub 2 |>.congr_deriv (by ring)
    refine (h1.sub (h2.mul (Real.hasDerivAt_exp r))).congr_deriv (by ring)
  have hg1_mono : StrictMonoOn (fun x : ℝ ↦ 2 + x - (2 - x) * Real.exp x) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (by fun_prop) fun r hr ↦ by
        rw [interior_Ici] at hr; rw [(hg_deriv2 r).deriv]
        rcases le_or_gt r 1 with hr1 | hr1
        · have h1 : (1 - r) * Real.exp r < 1 := by
            have hexp := Real.add_one_lt_exp (neg_ne_zero.mpr hr.ne')
            have hm := mul_lt_mul_of_pos_right (by linarith : 1 - r < Real.exp (-r))
              (Real.exp_pos r)
            rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
          linarith
        · nlinarith [Real.exp_pos r]
  have hg_mono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (by unfold g; fun_prop) fun r hr ↦ by
        rw [interior_Ici] at hr; rw [(hg_deriv1 r).deriv]
        have hgt := hg1_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hr.le hr
        simp only [add_zero, sub_zero, Real.exp_zero] at hgt; linarith
  have hgt : g 0 < g t := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht0.le ht0
  dsimp only [g] at hgt; simp only [sq, mul_zero, sub_zero, Real.exp_zero] at hgt
  rw [lt_div_iff₀ (by linarith)]; linarith

private lemma stewart_cubic_neg_at_upper_small {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    let b := v - v ^ 2 / 6 + v ^ 3 / 24
    2 * b ^ 3 + (9 - v) * b ^ 2 - 12 * v * b + 3 * v ^ 2 < 0 := by
  intro b
  have hP : 0 < 1152 - 1248 * v + 436 * v ^ 2 - 108 * v ^ 3 + 12 * v ^ 4 - v ^ 5 := by
    have hid : 1152 - 1248 * v + 436 * v ^ 2 - 108 * v ^ 3 + 12 * v ^ 4 - v ^ 5 =
        (1 - v) * (1152 - 96 * v + 340 * v ^ 2 + 232 * v ^ 3 + 244 * v ^ 4) + 243 * v ^ 5 := by ring
    rw [hid]
    have h1 : 0 ≤ 1 - v := sub_nonneg.mpr hv1
    have h2 : 0 < 1152 - 96 * v + 340 * v ^ 2 + 232 * v ^ 3 + 244 * v ^ 4 := by
      have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv0
      have hv3 : 0 < v ^ 3 := pow_pos hv0 3
      have hv4 : 0 < v ^ 4 := pow_pos hv0 4
      linarith
    have h3 : 0 < 243 * v ^ 5 := by
      have hv5 : 0 < v ^ 5 := pow_pos hv0 5
      linarith
    nlinarith
  have hid_f : 6912 * (2 * b ^ 3 + (9 - v) * b ^ 2 - 12 * v * b + 3 * v ^ 2) =
      -(v ^ 4 * (1152 - 1248 * v + 436 * v ^ 2 - 108 * v ^ 3 + 12 * v ^ 4 - v ^ 5)) := by
    dsimp only [b]; ring
  have hv4 : 0 < v ^ 4 := pow_pos hv0 4
  nlinarith

private lemma stewart_cubic_neg_at_upper_mid {v : ℝ} (hv1 : 1 ≤ v) (hv19 : v ≤ 19 / 10) :
    let b := 1 / 8 + 3 / 4 * v
    2 * b ^ 3 + (9 - v) * b ^ 2 - 12 * v * b + 3 * v ^ 2 < 0 := by
  intro b
  set w := v - 1
  have hw0 : 0 ≤ w := sub_nonneg.mpr hv1
  have hw9 : w ≤ 9 / 10 := by dsimp only [w]; linarith
  have hid : 256 * (2 * b ^ 3 + (9 - v) * b ^ 2 - 12 * v * b + 3 * v ^ 2) =
      -9 - 82 * w + 36 * w ^ 2 + 72 * w ^ 3 := by
    dsimp only [b, w]; ring
  have hw2 : w ^ 2 ≤ 9 / 10 * w := by nlinarith
  have hw3 : w ^ 3 ≤ 81 / 100 * w := by nlinarith
  linarith

private lemma stewart_cubic_neg_at_upper_mid2 {v : ℝ} (hv19 : 19 / 10 ≤ v) (hv3 : v ≤ 3) :
    let b := 1 / 2 + 11 / 20 * v
    2 * b ^ 3 + (9 - v) * b ^ 2 - 12 * v * b + 3 * v ^ 2 < 0 := by
  intro b
  set w := v - 19 / 10
  have hw0 : 0 ≤ w := sub_nonneg.mpr hv19
  have hw11 : w ≤ 11 / 10 := by dsimp only [w]; linarith
  have hid : 4000 * (2 * b ^ 3 + (9 - v) * b ^ 2 - 12 * v * b + 3 * v ^ 2) =
      -288861 / 1000 - 849357 / 100 * w - 13903 / 10 * w ^ 2 + 121 * w ^ 3 := by
    dsimp only [b, w]; ring
  have hw3 : 121 * w ^ 3 ≤ 14641 / 100 * w := by
    have hw2 : w ^ 2 ≤ 121 / 100 := by nlinarith
    nlinarith
  linarith [sq_nonneg w]

private lemma stewart_cubic_neg_at_upper_large {v : ℝ} (hv3 : 3 ≤ v) :
    let b := 3 / 4 + 9 / 20 * v
    2 * b ^ 3 + (9 - v) * b ^ 2 - 12 * v * b + 3 * v ^ 2 < 0 := by
  intro b
  have hid : 4000 * (2 * b ^ 3 + (9 - v) * b ^ 2 - 12 * v * b + 3 * v ^ 2) =
      7875 * (3 - v) - 1365 * v ^ 2 - 81 * v ^ 3 := by
    dsimp only [b]; ring
  nlinarith [sq_nonneg v]

private lemma stewart_exists_upper_bound {v s : ℝ} (hv : 0 < v) (hs : 0 < s)
    (hs_sq : s ^ 2 = 2 * (Real.exp (-v) - 1 + v)) :
    ∃ b : ℝ, s < b ∧ 2 * b ^ 3 + (9 - v) * b ^ 2 - 12 * v * b + 3 * v ^ 2 < 0 := by
  rcases le_or_gt v 1 with hv1 | hv1
  · refine ⟨v - v ^ 2 / 6 + v ^ 3 / 24, ?_, stewart_cubic_neg_at_upper_small hv hv1⟩
    set b := v - v ^ 2 / 6 + v ^ 3 / 24
    have hb_pos : 0 < b := by
      have hid : b = v * ((v - 2) ^ 2 + 20) / 24 := by dsimp only [b]; ring
      rw [hid]; positivity
    have hq := exp_neg_sub_one_add_lt_quartic hv
    have hb_sq : s ^ 2 < b ^ 2 := by
      have hid : b ^ 2 - (v ^ 2 - v ^ 3 / 3 + v ^ 4 / 12) =
          v ^ 4 * (4 - v) ^ 2 / 576 := by dsimp only [b]; ring
      have hv4 : 0 < v ^ 4 := pow_pos hv 4
      have hrem : 0 < v ^ 4 * (4 - v) ^ 2 / 576 := by
        nlinarith [sq_pos_of_ne_zero (by linarith : 4 - v ≠ 0)]
      linarith
    change s < b; nlinarith
  · rcases le_or_gt v (3 / 2) with hv15 | hv15
    · refine ⟨1 / 8 + 3 / 4 * v, ?_, stewart_cubic_neg_at_upper_mid hv1.le (by linarith)⟩
      set b := 1 / 8 + 3 / 4 * v
      have hb_pos : 0 < b := by dsimp only [b]; linarith
      have hq := exp_neg_sub_one_add_lt_quartic hv
      have hb_sq : s ^ 2 < b ^ 2 := by
        set u₀ := v - 5 / 4
        have hu₀_lo : -(1 / 4) < u₀ := by dsimp only [u₀]; linarith
        have hu₀_hi : u₀ ≤ 1 / 4 := by dsimp only [u₀]; linarith
        have hu₀_sq : u₀ ^ 2 ≤ 1 / 16 := by nlinarith
        have hid : 192 * (b ^ 2 - (v ^ 2 - v ^ 3 / 3 + v ^ 4 / 12)) =
            43 / 16 + u₀ + 6 * u₀ ^ 2 - 16 * u₀ ^ 3 - 16 * u₀ ^ 4 := by
          dsimp only [b, u₀]; ring
        have hrem : 0 < b ^ 2 - (v ^ 2 - v ^ 3 / 3 + v ^ 4 / 12) := by
          nlinarith [sq_nonneg u₀]
        linarith
      change s < b; nlinarith
    · have hexp_neg15 : Real.exp (-v) < 1 / 4 := by
        have he3 : (16 : ℝ) < Real.exp 3 := by
          have h27 := Real.exp_one_gt_d9
          have h27_3 : (16 : ℝ) < 2.7182818283 ^ 3 := by norm_num
          calc (16 : ℝ) < 2.7182818283 ^ 3 := h27_3
            _ < Real.exp 1 ^ 3 := by gcongr
            _ = Real.exp (3 * 1) := (Real.exp_nat_mul 1 3).symm
            _ = Real.exp 3 := by norm_num
        have he2v : (16 : ℝ) < Real.exp (2 * v) :=
          lt_of_lt_of_le he3 (Real.exp_le_exp.mpr (by linarith))
        have hev4 : (4 : ℝ) < Real.exp v := by
          have hsq : (4 : ℝ) ^ 2 < Real.exp v ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith
          nlinarith [Real.exp_pos v]
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos v) (by norm_num)]
        linarith
      rcases le_or_gt v (19 / 10) with hv19 | hv19
      · refine ⟨1 / 8 + 3 / 4 * v, ?_, stewart_cubic_neg_at_upper_mid hv1.le hv19⟩
        set b := 1 / 8 + 3 / 4 * v
        have hb_pos : 0 < b := by dsimp only [b]; linarith
        have hb_sq : s ^ 2 < b ^ 2 := by
          have hid : b ^ 2 - (2 * v - 3 / 2) =
              ((6 * v - 29 / 3) ^ 2 + 32 / 9) / 64 := by dsimp only [b]; ring
          have hrem : 0 < ((6 * v - 29 / 3) ^ 2 + 32 / 9) / 64 := by positivity
          linarith
        change s < b; nlinarith
      · rcases le_or_gt v 3 with hv3 | hv3
        · refine ⟨1 / 2 + 11 / 20 * v, ?_, stewart_cubic_neg_at_upper_mid2 hv19.le hv3⟩
          set b := 1 / 2 + 11 / 20 * v
          have hb_pos : 0 < b := by dsimp only [b]; linarith
          have hb_sq : s ^ 2 < b ^ 2 := by
            have hid : b ^ 2 - (2 * v - 3 / 2) =
                ((11 * v - 290 / 11) ^ 2 + 600 / 121) / 400 := by dsimp only [b]; ring
            have hrem : 0 < ((11 * v - 290 / 11) ^ 2 + 600 / 121) / 400 := by positivity
            linarith
          change s < b; nlinarith
        · refine ⟨3 / 4 + 9 / 20 * v, ?_, stewart_cubic_neg_at_upper_large hv3.le⟩
          set b := 3 / 4 + 9 / 20 * v
          have hb_pos : 0 < b := by dsimp only [b]; linarith
          have hexp_neg3 : Real.exp (-v) < 1 / 20 := by
            have he3 : (20 : ℝ) < Real.exp 3 := by
              have h27 := Real.exp_one_gt_d9
              have h27_3 : (20 : ℝ) < 2.7182818283 ^ 3 := by norm_num
              calc (20 : ℝ) < 2.7182818283 ^ 3 := h27_3
                _ < Real.exp 1 ^ 3 := by gcongr
                _ = Real.exp (3 * 1) := (Real.exp_nat_mul 1 3).symm
                _ = Real.exp 3 := by norm_num
            have hev : (20 : ℝ) < Real.exp v :=
              lt_of_lt_of_le he3 (Real.exp_le_exp.mpr hv3.le)
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos v) (by norm_num)]
            linarith
          have hb_sq : s ^ 2 < b ^ 2 := by
            have hid : b ^ 2 - (2 * v - 19 / 10) =
                ((9 * v - 265 / 9) ^ 2 + 9560 / 81) / 400 := by dsimp only [b]; ring
            have hrem : 0 < ((9 * v - 265 / 9) ^ 2 + 9560 / 81) / 400 := by positivity
            linarith
          change s < b; nlinarith

private lemma sqrt_eight_phi_neg_lt_sum {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (heq : Real.exp u - 1 - u = Real.exp (-v) - 1 + v) :
    Real.sqrt (8 * (Real.exp (-v) - 1 + v)) < u + v := by
  have hφ_pos : 0 < Real.exp (-v) - 1 + v := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hv.ne')]
  set s : ℝ := Real.sqrt (2 * (Real.exp (-v) - 1 + v))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 2 * (Real.exp (-v) - 1 + v) := Real.sq_sqrt (by linarith)
  have hsqrt8 : Real.sqrt (8 * (Real.exp (-v) - 1 + v)) = 2 * s := by
    rw [show 8 * (Real.exp (-v) - 1 + v) = 2 ^ 2 * (2 * (Real.exp (-v) - 1 + v)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsqrt8]
  by_cases h2s : 2 * s ≤ v
  · linarith
  · push Not at h2s
    have hs_sq_lt_2v : s ^ 2 < 2 * v := by
      have hexp1 : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hcubic : 2 * s ^ 3 + (9 - v) * s ^ 2 - 12 * v * s + 3 * v ^ 2 < 0 := by
      set a : ℝ := v / 2
      have ha_pos : 0 < a := by dsimp only [a]; linarith
      have ha_lt_s : a < s := by dsimp only [a]; linarith
      have hfa : 2 * a ^ 3 + (9 - v) * a ^ 2 - 12 * v * a + 3 * v ^ 2 < 0 := by
        have hid : 2 * a ^ 3 + (9 - v) * a ^ 2 - 12 * v * a + 3 * v ^ 2 = -(3 / 4 * v ^ 2) := by
          dsimp only [a]; ring
        have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
        linarith
      obtain ⟨b, hs_lt_b, hfb⟩ := stewart_exists_upper_bound hv hs_pos hs_sq
      have hinterp : (2 * s ^ 3 + (9 - v) * s ^ 2 - 12 * v * s + 3 * v ^ 2) * (b - a) =
          (2 * a ^ 3 + (9 - v) * a ^ 2 - 12 * v * a + 3 * v ^ 2) * (b - s) +
          (2 * b ^ 3 + (9 - v) * b ^ 2 - 12 * v * b + 3 * v ^ 2) * (s - a) -
          (s - a) * (b - s) * (b - a) * (2 * (s + a + b) + (9 - v)) := by ring
      have hba : 0 < b - a := sub_pos.mpr (ha_lt_s.trans hs_lt_b)
      have hmid_pos : 0 < (s - a) * (b - s) * (b - a) * (2 * (s + a + b) + (9 - v)) := by
        have h1 : 0 < s - a := sub_pos.mpr ha_lt_s
        have h2 : 0 < b - s := sub_pos.mpr hs_lt_b
        have h3 : 0 < 2 * (s + a + b) + (9 - v) := by linarith
        positivity
      nlinarith
    set t : ℝ := 2 * s - v
    have ht0 : 0 < t := sub_pos.mpr h2s
    have ht3 : t < 3 := by
      have hsq : (2 * s) ^ 2 < (v + 3) ^ 2 := by nlinarith [sq_nonneg (v - 1)]
      have hlt : 2 * s < v + 3 := by nlinarith
      dsimp only [t]; linarith
    have hpoly : 3 * t ^ 2 < s ^ 2 * (3 - t) := by
      have hid : s ^ 2 * (3 - (2 * s - v)) - 3 * (2 * s - v) ^ 2 =
          -(2 * s ^ 3 + (9 - v) * s ^ 2 - 12 * v * s + 3 * v ^ 2) := by ring
      dsimp only [t]; linarith
    have hφ_t_lt : Real.exp t - 1 - t < Real.exp u - 1 - u := by
      have h1 := exp_sub_one_sub_lt_pade ht0 ht3
      rw [lt_div_iff₀ (by dsimp only [t]; linarith : 0 < 2 * (3 - t))] at h1
      nlinarith
    have hφ_mono : StrictMonoOn (fun r : ℝ ↦ Real.exp r - 1 - r) (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (by fun_prop) fun r hr ↦ by
          rw [interior_Ici] at hr
          have hd : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1 - x) (Real.exp r - 1) r :=
            (((Real.hasDerivAt_exp r).sub (hasDerivAt_const r 1)).sub (hasDerivAt_id r)).congr_deriv
              (by ring)
          rw [hd.deriv]; linarith [Real.one_lt_exp_iff.mpr hr]
    have htu : t < u := (hφ_mono.lt_iff_lt (by linarith : (0 : ℝ) ≤ t)
      (by linarith : (0 : ℝ) ≤ u)).mp hφ_t_lt
    dsimp only [t] at htu; linarith

private lemma exp_sub_one_add_log_one_sub_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.exp u - 1 + Real.log (1 - u) < 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - 1 + Real.log (1 - t)
  have hg_anti : StrictAntiOn g (Set.Ico 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Ico 0 1)
      ((Real.continuous_exp.sub continuous_const).continuousOn.add
        (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
          fun t (ht : t ∈ Set.Ico 0 1) ↦ (sub_pos.mpr ht.2).ne'))
      fun t ht ↦ by
        rw [interior_Ico] at ht
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        have hd : HasDerivAt g (((1 - t) * Real.exp t - 1) / (1 - t)) t := by
          have hl : HasDerivAt (fun r : ℝ ↦ Real.log (1 - r)) ((1 - t)⁻¹ * (-1)) t :=
            (Real.hasDerivAt_log h1t.ne').comp t ((hasDerivAt_id t).const_sub 1)
          refine (((Real.hasDerivAt_exp t).sub (hasDerivAt_const t 1)).add hl).congr_deriv ?_
          field_simp [h1t.ne']; ring
        rw [hd.deriv]
        have hnum : (1 - t) * Real.exp t < 1 := by
          have hlt := mul_lt_mul_of_pos_right
            (Real.add_one_lt_exp (neg_ne_zero.mpr ht.1.ne')) (Real.exp_pos t)
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hlt; linarith
        exact div_neg_of_neg_of_pos (sub_neg.mpr hnum) h1t
  have hlt : g u < g 0 := hg_anti ⟨le_rfl, zero_lt_one⟩ ⟨hu0.le, hu1⟩ hu0
  dsimp only [g] at hlt; simp only [Real.exp_zero, sub_zero, Real.log_one] at hlt; linarith

/-- Stewart's two-sided analytical inequalities for $W_0(-y e^{-y})$:
for every $y > 1$,
$2 \ln y - y < \sqrt{8(y - 1 - \ln y)} - y < W_0(-y e^{-y}) < \ln y - 1$. -/
theorem stewart_lambertW_bounds {y : ℝ} (hy : 1 < y) :
    2 * Real.log y - y < Real.sqrt (8 * (y - 1 - Real.log y)) - y ∧
    Real.sqrt (8 * (y - 1 - Real.log y)) - y < Real.lambertW (-y * Real.exp (-y)) ∧
    Real.lambertW (-y * Real.exp (-y)) < Real.log y - 1 := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hu : 0 < Real.log y := Real.log_pos hy
  set u : ℝ := Real.log y
  have hy_eq : Real.exp u = y := Real.exp_log hy0
  have hdiff_pos : 0 < y - 1 - Real.log y := by
    have h1 := exp_sub_one_sub_gt_half_sq hu; linarith [sq_pos_of_pos hu]
  have h1 : 2 * Real.log y - y < Real.sqrt (8 * (y - 1 - Real.log y)) - y := by
    have hsq : (2 * u) ^ 2 < 8 * (y - 1 - u) := by linarith [exp_sub_one_sub_gt_half_sq hu]
    have hlt : 2 * u < Real.sqrt (8 * (y - 1 - u)) :=
      (Real.lt_sqrt (by positivity)).mpr hsq
    linarith
  set x : ℝ := invIntegralSol y
  have hx0 : 0 < x := invIntegralSol_pos hy
  have hx1 : x < 1 := invIntegralSol_lt_one hy
  have hx_spec : x - Real.log x = y - Real.log y := invIntegralSol_spec hy
  have hx_W : Real.lambertW (-y * Real.exp (-y)) = -x := by
    dsimp only [x]; rw [invIntegralSol_apply, neg_neg]
  set v : ℝ := -Real.log x
  have hv : 0 < v := neg_pos.mpr (Real.log_neg hx0 hx1)
  have hx_eq : Real.exp (-v) = x := by dsimp only [v]; rw [neg_neg, Real.exp_log hx0]
  have hφ_eq : Real.exp u - 1 - u = Real.exp (-v) - 1 + v := by
    rw [hy_eq, hx_eq]; dsimp only [u, v]; linarith
  have h2 : Real.sqrt (8 * (y - 1 - Real.log y)) - y < Real.lambertW (-y * Real.exp (-y)) := by
    have hrad : y - 1 - Real.log y = Real.exp (-v) - 1 + v := by
      rw [hx_eq]; dsimp only [v]; linarith
    rw [hx_W, hrad]
    have hsum := sqrt_eight_phi_neg_lt_sum hu hv hφ_eq
    have hyx : y - x = u + v := by dsimp only [u, v]; linarith
    linarith
  have h3 : Real.lambertW (-y * Real.exp (-y)) < Real.log y - 1 := by
    have hge : -Real.exp (-1) ≤ -y * Real.exp (-y) := by
      linarith [mul_exp_neg_lt_exp_neg_one hy]
    have hw_ge : -1 ≤ Real.log y - 1 := by linarith
    have hw_ne : Real.log y - 1 ≠ Real.lambertW (-y * Real.exp (-y)) := by
      intro heq
      have hmul := Real.lambertW_mul_exp hge
      rw [← heq] at hmul
      have hexp_w : Real.exp (Real.log y - 1) = y * Real.exp (-1) := by
        rw [Real.exp_sub, Real.exp_log hy0, Real.exp_neg, div_eq_mul_inv]
      rw [hexp_w] at hmul
      have hcancel : (Real.log y - 1) * Real.exp (-1) = -Real.exp (-y) := by
        apply mul_left_cancel₀ hy0.ne'; linarith
      rcases lt_trichotomy u 1 with hu1 | hu1 | hu1
      · have hlt := exp_sub_one_add_log_one_sub_neg hu hu1
        have hlog_lt : Real.log (1 - u) < -(y - 1) := by dsimp only [u] at hlt ⊢; linarith
        have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
        rw [Real.exp_log (sub_pos.mpr hu1)] at hexp_lt
        have hmul' : (1 - u) * Real.exp (-1) < Real.exp (-y) := by
          have h1 := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos (-1))
          rwa [← Real.exp_add, show -(y - 1) + -1 = -y by ring] at h1
        dsimp only [u] at hmul'; linarith
      · dsimp only [u] at hu1; rw [hu1, sub_self, zero_mul] at hcancel
        linarith [Real.exp_pos (-y)]
      · have hpos1 : 0 < (Real.log y - 1) * Real.exp (-1) :=
          mul_pos (sub_pos.mpr hu1) (Real.exp_pos (-1))
        linarith [Real.exp_pos (-y)]
    refine lt_of_le_of_ne ((Real.lambertW_le_iff hge hw_ge).mpr ?_) hw_ne.symm
    have hexp_w : Real.exp (Real.log y - 1) = y * Real.exp (-1) := by
      rw [Real.exp_sub, Real.exp_log hy0, Real.exp_neg, div_eq_mul_inv]
    rw [hexp_w]
    rcases le_or_gt 1 u with hu1 | hu1
    · have hpos1 : 0 ≤ (Real.log y - 1) * Real.exp (-1) :=
        mul_nonneg (sub_nonneg.mpr hu1) (Real.exp_pos (-1)).le
      have hmul : -y * Real.exp (-y) ≤ (Real.log y - 1) * y * Real.exp (-1) := by
        have h1 : -y * Real.exp (-y) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos (-y)).le
        have h2 : 0 ≤ (Real.log y - 1) * y * Real.exp (-1) := by
          nlinarith [Real.exp_pos (-1)]
        linarith
      linarith
    · have hlt := exp_sub_one_add_log_one_sub_neg hu hu1
      have hlog_lt : Real.log (1 - u) < -(y - 1) := by dsimp only [u] at hlt ⊢; linarith
      have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_log (sub_pos.mpr hu1)] at hexp_lt
      have hmul : (1 - u) * Real.exp (-1) < Real.exp (-y) := by
        have h1 := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos (-1))
        rwa [← Real.exp_add, show -(y - 1) + -1 = -y by ring] at h1
      have hmul_y := mul_lt_mul_of_pos_left hmul hy0
      dsimp only [u] at hmul_y; linarith
  exact ⟨h1, h2, h3⟩

/-! ### First-order Padé bounds for $W_0(X)$ (`cor:Lambert`) -/

/-- First-order Padé linear approximation $\mathcal{Z}_0(X) = \frac{X}{1 + (e - 1) X}$. -/
noncomputable def lambertWPadeLinearBound (X : ℝ) : ℝ :=
  X / (1 + (Real.exp 1 - 1) * X)

/-- First-order Padé approximation
$\mathcal{Z}_1(X) = \frac{-1 - d_1 X + \sqrt{(1 + d_1 X)^2 + 4 c_1 X}}{2 c_1}$. -/
noncomputable def lambertWPadeLowerBound (X : ℝ) : ℝ :=
  (-1 - padeD₁ * X + Real.sqrt ((1 + padeD₁ * X) ^ 2 + 4 * padeC₁ * X)) / (2 * padeC₁)

/-- First-order Padé approximation
$\mathcal{Z}_2(X) = \frac{-1 - d_2 X + \sqrt{(1 + d_2 X)^2 + 4 c_2 X}}{2 c_2}$. -/
noncomputable def lambertWPadeUpperBound (X : ℝ) : ℝ :=
  (-1 - padeD₂ * X + Real.sqrt ((1 + padeD₂ * X) ^ 2 + 4 * padeC₂ * X)) / (2 * padeC₂)

/-- Definitional unfolding of `lambertWPadeLinearBound`. -/
theorem lambertWPadeLinearBound_def :
    lambertWPadeLinearBound = fun X ↦ X / (1 + (Real.exp 1 - 1) * X) := by rfl
@[simp, grind =] theorem lambertWPadeLinearBound_apply (X : ℝ) :
    lambertWPadeLinearBound X = X / (1 + (Real.exp 1 - 1) * X) := by rfl
/-- Definitional unfolding of `lambertWPadeLowerBound`. -/
theorem lambertWPadeLowerBound_def : lambertWPadeLowerBound = fun X ↦
    (-1 - padeD₁ * X + Real.sqrt ((1 + padeD₁ * X) ^ 2 + 4 * padeC₁ * X)) /
      (2 * padeC₁) := by rfl
@[simp, grind =] theorem lambertWPadeLowerBound_apply (X : ℝ) : lambertWPadeLowerBound X =
    (-1 - padeD₁ * X + Real.sqrt ((1 + padeD₁ * X) ^ 2 + 4 * padeC₁ * X)) /
      (2 * padeC₁) := by rfl
/-- Definitional unfolding of `lambertWPadeUpperBound`. -/
theorem lambertWPadeUpperBound_def : lambertWPadeUpperBound = fun X ↦
    (-1 - padeD₂ * X + Real.sqrt ((1 + padeD₂ * X) ^ 2 + 4 * padeC₂ * X)) /
      (2 * padeC₂) := by rfl
@[simp, grind =] theorem lambertWPadeUpperBound_apply (X : ℝ) : lambertWPadeUpperBound X =
    (-1 - padeD₂ * X + Real.sqrt ((1 + padeD₂ * X) ^ 2 + 4 * padeC₂ * X)) /
      (2 * padeC₂) := by rfl

@[grind =] theorem lambertWPadeLinearBound_zero : lambertWPadeLinearBound 0 = 0 := by simp
@[grind =] theorem lambertWPadeLowerBound_zero : lambertWPadeLowerBound 0 = 0 := by simp
@[grind =] theorem lambertWPadeUpperBound_zero : lambertWPadeUpperBound 0 = 0 := by simp

/-- Bridge identity $\mathcal{Z}_0(X) = z_0(-X) X$. -/
theorem lambertWPadeLinearBound_eq_mul (X : ℝ) :
    lambertWPadeLinearBound X = padeLinearBound (-X) * X := by
  rw [lambertWPadeLinearBound_apply, padeLinearBound_apply]; ring

/-- Bridge identity $\mathcal{Z}_1(X) = z_1(-X) X$ for $X \ne 0$. -/
theorem lambertWPadeLowerBound_eq_mul {X : ℝ} (hX : X ≠ 0) :
    lambertWPadeLowerBound X = padeLowerBound (-X) * X := by
  rw [lambertWPadeLowerBound_apply, padeLowerBound_apply]
  have h2 : (1 + padeD₁ * X) ^ 2 + 4 * padeC₁ * X =
      (1 - padeD₁ * (-X)) ^ 2 - 4 * padeC₁ * (-X) := by ring
  rw [h2]; field_simp [padeC₁_pos.ne', hX]; ring

/-- Bridge identity $\mathcal{Z}_2(X) = z_2(-X) X$ for $X \ne 0$. -/
theorem lambertWPadeUpperBound_eq_mul {X : ℝ} (hX : X ≠ 0) :
    lambertWPadeUpperBound X = padeUpperBound (-X) * X := by
  rw [lambertWPadeUpperBound_apply, padeUpperBound_apply]
  have h2 : (1 + padeD₂ * X) ^ 2 + 4 * padeC₂ * X =
      (1 - padeD₂ * (-X)) ^ 2 - 4 * padeC₂ * (-X) := by ring
  rw [h2]; field_simp [padeC₂_pos.ne', hX]; ring

private lemma exists_mul_exp_neg_eq {Y : ℝ} (hY0 : 0 < Y) (hYe : Y < Real.exp (-1)) :
    ∃ y > 1, y * Real.exp (-y) = Y := by
  set B : ℝ := 2 / Y + 2
  have h1B : 1 ≤ B := by
    dsimp only [B]
    have : 0 < 2 / Y := by positivity
    linarith
  have hcont : ContinuousOn (fun r : ℝ ↦ r * Real.exp (-r)) (Set.Icc 1 B) := by fun_prop
  have hB_lt : B * Real.exp (-B) < Y := by
    have hB_pos : 0 < B := by linarith
    have hexpB : B ^ 2 / 2 < Real.exp B := by linarith [exp_sub_one_sub_gt_half_sq hB_pos]
    have hmulB : (B ^ 2 / 2) * Real.exp (-B) < 1 := by
      have h1 := mul_lt_mul_of_pos_right hexpB (Real.exp_pos (-B))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have hB_lt_inv : B * Real.exp (-B) < 2 / B := by
      rw [lt_div_iff₀ hB_pos]
      linarith [show B * Real.exp (-B) * B = 2 * ((B ^ 2 / 2) * Real.exp (-B)) by ring]
    have h2B_lt_Y : 2 / B < Y := by
      rw [div_lt_iff₀ hB_pos]
      dsimp only [B]
      nlinarith [div_mul_cancel₀ (2 : ℝ) hY0.ne']
    exact hB_lt_inv.trans h2B_lt_Y
  have h1_gt : Y < 1 * Real.exp (-1) := by simpa using hYe
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' h1B hcont ⟨hB_lt.le, h1_gt.le⟩
  refine ⟨y, lt_of_le_of_ne hy_mem.1 ?_, hy_eq⟩
  intro hy1
  rw [← hy1] at hy_eq
  linarith

/-- Repaired Corollary `\ref{cor:Lambert}` on the open interval $(-e^{-1}, 0)$:
for $-e^{-1} < X < 0$,
$\mathcal{Z}_0(X) < \mathcal{Z}_2(X) < W_0(X) < \mathcal{Z}_1(X) < 0$. -/
theorem lambertW_pade_bounds_Ioo {X : ℝ} (hX0 : -Real.exp (-1) < X) (hX1 : X < 0) :
    lambertWPadeLinearBound X < lambertWPadeUpperBound X ∧
    lambertWPadeUpperBound X < Real.lambertW X ∧
    Real.lambertW X < lambertWPadeLowerBound X ∧
    lambertWPadeLowerBound X < 0 := by
  obtain ⟨y, hy, hy_eq⟩ := exists_mul_exp_neg_eq (by linarith : 0 < -X)
    (by linarith : -X < Real.exp (-1))
  have hX_eq : X = -(y * Real.exp (-y)) := by linarith
  have hW_eq : Real.lambertW X = invIntegralFactor y * X := by
    have hW : Real.lambertW (-(y * Real.exp (-y))) = -invIntegralSol y := by
      rw [← neg_mul, invIntegralSol_apply, neg_neg]
    rw [hX_eq, hW, invIntegralSol_eq_mul hy]; ring
  rcases invIntegralFactor_bounds hy with ⟨h1_z1, hz1_z, hz_z2, hz2_z0, _⟩
  rw [hy_eq] at h1_z1 hz1_z hz_z2 hz2_z0
  rw [lambertWPadeLinearBound_eq_mul, lambertWPadeUpperBound_eq_mul hX1.ne,
    lambertWPadeLowerBound_eq_mul hX1.ne, hW_eq]
  exact ⟨mul_lt_mul_of_neg_right hz2_z0 hX1, mul_lt_mul_of_neg_right hz_z2 hX1,
    mul_lt_mul_of_neg_right hz1_z hX1,
    mul_neg_of_pos_of_neg (zero_lt_one.trans h1_z1) hX1⟩

/-- Endpoint value $\mathcal{Z}_0(-e^{-1}) = -1$. -/
theorem lambertWPadeLinearBound_neg_exp_neg_one :
    lambertWPadeLinearBound (-Real.exp (-1)) = -1 := by
  rw [lambertWPadeLinearBound_apply, Real.exp_neg]
  field_simp [(Real.exp_pos 1).ne']; ring

/-- Endpoint value $\mathcal{Z}_2(-e^{-1}) = -1$. -/
theorem lambertWPadeUpperBound_neg_exp_neg_one :
    lambertWPadeUpperBound (-Real.exp (-1)) = -1 := by
  rw [lambertWPadeUpperBound_apply, padeC₂_def, padeD₂_eq, Real.exp_neg]
  have hdisc : (1 + (Real.exp 1 - 2) * -(Real.exp 1)⁻¹) ^ 2 +
      4 * (Real.exp 1)⁻¹ * -(Real.exp 1)⁻¹ = 0 := by
    field_simp [(Real.exp_pos 1).ne']; ring
  rw [hdisc, Real.sqrt_zero]; field_simp [(Real.exp_pos 1).ne']; ring

/-- Endpoint inequality $-1 < \mathcal{Z}_1(-e^{-1})$. -/
theorem neg_one_lt_lambertWPadeLowerBound_neg_exp_neg_one :
    -1 < lambertWPadeLowerBound (-Real.exp (-1)) := by
  rw [lambertWPadeLowerBound_apply, padeC₁_def, padeD₁_eq, Real.exp_neg]
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
  have he2 : 0 < Real.exp 1 - 2 := sub_pos.mpr Real.exp_one_gt_two
  have hquad : 0 < Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1 := by nlinarith [Real.exp_one_gt_d9]
  have hdisc : (1 + 1 / (Real.exp 1 - 1) * -(Real.exp 1)⁻¹) ^ 2 +
      4 * ((Real.exp 1 - 2) / (Real.exp 1 - 1)) * -(Real.exp 1)⁻¹ =
      ((Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 * (Real.exp 1 - 1))) ^ 2 := by
    field_simp [(Real.exp_pos 1).ne', he1.ne']; ring
  rw [hdisc, Real.sqrt_sq (by positivity), lt_div_iff₀ (by positivity)]
  have hid : -1 * (2 * ((Real.exp 1 - 2) / (Real.exp 1 - 1))) =
      -2 * (Real.exp 1 - 2) / (Real.exp 1 - 1) := by ring
  rw [hid, div_lt_iff₀ he1]
  have hmul : (-1 - 1 / (Real.exp 1 - 1) * -(Real.exp 1)⁻¹ +
      (Real.exp 1 ^ 2 - 3 * Real.exp 1 + 1) / (Real.exp 1 * (Real.exp 1 - 1))) *
      (Real.exp 1 - 1) = (2 - 2 * Real.exp 1) / Real.exp 1 := by
    field_simp [(Real.exp_pos 1).ne', he1.ne']; ring
  rw [hmul, lt_div_iff₀ (Real.exp_pos 1)]
  nlinarith [Real.exp_one_gt_d9]

/-- Endpoint bound $\mathcal{Z}_1(-e^{-1}) < 0$. -/
theorem lambertWPadeLowerBound_neg_exp_neg_one_lt_zero :
    lambertWPadeLowerBound (-Real.exp (-1)) < 0 := by
  rw [lambertWPadeLowerBound_apply, div_lt_iff₀ (mul_pos two_pos padeC₁_pos), zero_mul]
  have hpos : 0 < 1 + padeD₁ * -Real.exp (-1) := by
    rw [padeD₁_eq, Real.exp_neg]
    have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
    have hid : 1 + 1 / (Real.exp 1 - 1) * -(Real.exp 1)⁻¹ =
        (Real.exp 1 ^ 2 - Real.exp 1 - 1) / (Real.exp 1 * (Real.exp 1 - 1)) := by
      field_simp [(Real.exp_pos 1).ne', he1.ne']; ring
    rw [hid]; exact div_pos (by nlinarith [Real.exp_one_gt_two]) (mul_pos (Real.exp_pos 1) he1)
  have hsqrt : Real.sqrt ((1 + padeD₁ * -Real.exp (-1)) ^ 2 + 4 * padeC₁ * -Real.exp (-1)) <
      1 + padeD₁ * -Real.exp (-1) := by
    rw [Real.sqrt_lt' hpos]
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) padeC₁_pos) (Real.exp_pos (-1))]
  linarith

/-- Repaired Corollary `\ref{cor:Lambert}` on the closed interval $[-e^{-1}, 0]$:
for $-e^{-1} \le X \le 0$,
$\mathcal{Z}_0(X) \le \mathcal{Z}_2(X) \le W_0(X) \le \mathcal{Z}_1(X) \le 0$. -/
theorem lambertW_pade_bounds_Icc {X : ℝ} (hX0 : -Real.exp (-1) ≤ X) (hX1 : X ≤ 0) :
    lambertWPadeLinearBound X ≤ lambertWPadeUpperBound X ∧
    lambertWPadeUpperBound X ≤ Real.lambertW X ∧
    Real.lambertW X ≤ lambertWPadeLowerBound X ∧
    lambertWPadeLowerBound X ≤ 0 := by
  rcases eq_or_lt_of_le hX0 with rfl | hgt
  · rw [lambertWPadeLinearBound_neg_exp_neg_one, lambertWPadeUpperBound_neg_exp_neg_one,
      Real.lambertW_neg_exp_neg_one]
    exact ⟨le_rfl, le_rfl, neg_one_lt_lambertWPadeLowerBound_neg_exp_neg_one.le,
      lambertWPadeLowerBound_neg_exp_neg_one_lt_zero.le⟩
  · rcases eq_or_lt_of_le hX1 with rfl | hlt
    · simp
    · obtain ⟨h1, h2, h3, h4⟩ := lambertW_pade_bounds_Ioo hgt hlt
      exact ⟨h1.le, h2.le, h3.le, h4.le⟩

/-- Ordering of the first-order Padé approximations on $(0, \infty)$: for every $X > 0$,
$0 < \mathcal{Z}_0(X) < \mathcal{Z}_2(X) < \mathcal{Z}_1(X) < W_0(X)$. -/
theorem lambertW_pade_bounds_pos {X : ℝ} (hX : 0 < X) :
    0 < lambertWPadeLinearBound X ∧
    lambertWPadeLinearBound X < lambertWPadeUpperBound X ∧
    lambertWPadeUpperBound X < lambertWPadeLowerBound X ∧
    lambertWPadeLowerBound X < Real.lambertW X := by
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
  set z₀ : ℝ := padeLinearBound (-X)
  set z₁ : ℝ := lambertWPadeLowerBound X / X
  set z₂ : ℝ := lambertWPadeUpperBound X / X
  set z : ℝ := Real.exp (-Real.lambertW X)
  have hz₀_0 : 0 < z₀ := by
    dsimp only [z₀]; rw [padeLinearBound_apply]
    exact one_div_pos.mpr (by nlinarith)
  have hz₀_1 : z₀ < 1 := by
    dsimp only [z₀]; rw [padeLinearBound_apply, div_lt_one (by nlinarith)]; nlinarith
  have hz₀_eq : padeApprox₀ z₀ / z₀ = -X := by
    have hinv : z₀⁻¹ = 1 + (Real.exp 1 - 1) * X := by
      dsimp only [z₀]; rw [padeLinearBound_apply, one_div, inv_inv]; ring
    rw [padeApprox₀_apply, padeC₀_def, zero_mul, zero_add, padeD₀_eq]
    have hid : (z₀ - 1) / (Real.exp 1 - 1) / z₀ = (1 - z₀⁻¹) / (Real.exp 1 - 1) := by
      field_simp [hz₀_0.ne', he1.ne']
    rw [hid, hinv]; field_simp [he1.ne']; ring
  have hquad_pos : ∀ {c d : ℝ}, 0 < c → 0 < d →
      let r := (-1 - d * X + Real.sqrt ((1 + d * X) ^ 2 + 4 * c * X)) / (2 * c * X)
      0 < r ∧ r < 1 ∧ ((r - 1) / (c * r + d)) / r = -X := by
    intro c d hc hd r
    have hdisc_gt : (1 + d * X) ^ 2 < (1 + d * X) ^ 2 + 4 * c * X := by
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hc) hX]
    have hsqrt_gt : 1 + d * X < Real.sqrt ((1 + d * X) ^ 2 + 4 * c * X) :=
      (Real.lt_sqrt (by positivity)).mpr hdisc_gt
    have hr0 : 0 < r := div_pos (by linarith) (by positivity)
    have hr1 : r < 1 := by
      dsimp only [r]; rw [div_lt_one (by positivity)]
      have hsqrt_lt : Real.sqrt ((1 + d * X) ^ 2 + 4 * c * X) < 1 + (d + 2 * c) * X := by
        rw [Real.sqrt_lt' (by positivity)]
        have hdiff : (1 + (d + 2 * c) * X) ^ 2 - ((1 + d * X) ^ 2 + 4 * c * X) =
            4 * c * (c + d) * X ^ 2 := by ring
        linarith [mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hc) (add_pos hc hd))
          (sq_pos_of_pos hX)]
      linarith
    have hlin : 2 * c * X * r + 1 + d * X = Real.sqrt ((1 + d * X) ^ 2 + 4 * c * X) := by
      dsimp only [r]; field_simp [hc.ne', hX.ne']; ring
    have hsq : (2 * c * X * r + 1 + d * X) ^ 2 = (1 + d * X) ^ 2 + 4 * c * X := by
      rw [hlin, Real.sq_sqrt (by positivity)]
    have hpoly : c * X * r ^ 2 + (1 + d * X) * r - 1 = 0 := by
      have h4 : 4 * c * X * (c * X * r ^ 2 + (1 + d * X) * r - 1) = 0 := by linarith
      exact (mul_eq_zero.mp h4).resolve_left (by positivity)
    have hid : r - 1 = -X * (r * (c * r + d)) := by linarith
    refine ⟨hr0, hr1, ?_⟩
    rw [hid]; field_simp [hr0.ne', (add_pos (mul_pos hc hr0) hd).ne']
  have hz₁_def : z₁ = (-1 - padeD₁ * X + Real.sqrt ((1 + padeD₁ * X) ^ 2 + 4 * padeC₁ * X)) /
      (2 * padeC₁ * X) := by
    dsimp only [z₁]; rw [lambertWPadeLowerBound_apply, div_div]
  have hz₂_def : z₂ = (-1 - padeD₂ * X + Real.sqrt ((1 + padeD₂ * X) ^ 2 + 4 * padeC₂ * X)) /
      (2 * padeC₂ * X) := by
    dsimp only [z₂]; rw [lambertWPadeUpperBound_apply, div_div]
  obtain ⟨hz₁_0, hz₁_1, hz₁_eq⟩ := hz₁_def ▸ hquad_pos padeC₁_pos padeD₁_pos
  obtain ⟨hz₂_0, hz₂_1, hz₂_eq⟩ := hz₂_def ▸ hquad_pos padeC₂_pos padeD₂_pos
  rw [← padeApprox₁_apply] at hz₁_eq
  rw [← padeApprox₂_apply] at hz₂_eq
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.lambertW_pos hX))
  have hz_eq : Real.log z / z = -X := by
    dsimp only [z]; rw [Real.log_exp, Real.exp_neg, div_inv_eq_mul]
    linarith [Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)] : -Real.exp (-1) ≤ X)]
  have h1_lt_z : z₁ < z := by
    have hq : padeApprox₁ z₁ / z₁ < padeApprox₁ z / z := by
      have hlt := div_lt_div_of_pos_right (padeApprox_ineq_Ioo_zero_one hz0 hz1).1 hz0
      linarith
    have h1_le : (1 : ℝ) ≤ 1 + (Real.sqrt padeC₁)⁻¹ :=
      by linarith [inv_nonneg.mpr (Real.sqrt_nonneg padeC₁)]
    exact (padeApprox₁_div_z_strictMonoOn.lt_iff_lt
      ⟨hz₁_0, hz₁_1.le.trans h1_le⟩
      ⟨hz0, hz1.le.trans h1_le⟩).mp hq
  have h2_lt_1 : z₂ < z₁ := by
    have hq : padeApprox₂ z₂ / z₂ < padeApprox₂ z₁ / z₁ := by
      have hlt := div_lt_div_of_pos_right (padeApprox_ineq_Ioo_zero_one hz₁_0 hz₁_1).2.1 hz₁_0
      linarith
    exact (padeApprox₂_div_z_strictMonoOn.lt_iff_lt
      ⟨hz₂_0, hz₂_1.le.trans (by linarith [Real.exp_one_gt_two])⟩
      ⟨hz₁_0, hz₁_1.le.trans (by linarith [Real.exp_one_gt_two])⟩).mp hq
  have h0_lt_2 : z₀ < z₂ := by
    have hq : padeApprox₀ z₀ / z₀ < padeApprox₀ z₂ / z₂ := by
      have hlt := div_lt_div_of_pos_right (padeApprox_ineq_Ioo_zero_one hz₂_0 hz₂_1).2.2 hz₂_0
      linarith
    exact (padeApprox₀_div_z_strictMonoOn.lt_iff_lt
      ⟨hz₀_0, hz₀_1.le.trans (by linarith [Real.exp_one_gt_two])⟩
      ⟨hz₂_0, hz₂_1.le.trans (by linarith [Real.exp_one_gt_two])⟩).mp hq
  have hz_mul : z * X = Real.lambertW X := by
    dsimp only [z]; rw [Real.exp_neg, inv_mul_eq_div]
    exact div_eq_of_eq_mul (Real.exp_ne_zero _)
      (Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lambertWPadeLinearBound_eq_mul]; exact mul_pos hz₀_0 hX
  · rw [lambertWPadeLinearBound_eq_mul]
    have h := mul_lt_mul_of_pos_right h0_lt_2 hX
    rwa [div_mul_cancel₀ _ hX.ne'] at h
  · have h := mul_lt_mul_of_pos_right h2_lt_1 hX
    rwa [div_mul_cancel₀ _ hX.ne', div_mul_cancel₀ _ hX.ne'] at h
  · have h := mul_lt_mul_of_pos_right h1_lt_z hX
    rwa [div_mul_cancel₀ _ hX.ne', hz_mul] at h

/-- Counterexample showing that the inequality direction in `\label{cor:Lambert}` is reversed on
$(-e^{-1}, 0)$: at $X = -2 e^{-2} \in (-e^{-1}, 0)$,
$\mathcal{Z}_0(X) < \mathcal{Z}_2(X) < W_0(X) < \mathcal{Z}_1(X)$. -/
theorem cor_lambert_neg_domain_counterexample :
    let X : ℝ := -(2 * Real.exp (-2));
    -Real.exp (-1) < X ∧ X < 0 ∧
    lambertWPadeLinearBound X < lambertWPadeUpperBound X ∧
    lambertWPadeUpperBound X < Real.lambertW X ∧
    Real.lambertW X < lambertWPadeLowerBound X ∧
    ¬ (lambertWPadeLowerBound X ≤ Real.lambertW X) := by
  intro X
  have hY0 : 0 < 2 * Real.exp (-2) := mul_pos two_pos (Real.exp_pos _)
  have hYe : 2 * Real.exp (-2) < Real.exp (-1) := by
    simpa [show (-2 : ℝ) = -(2 : ℝ) by norm_num] using
      mul_exp_neg_lt_exp_neg_one (by norm_num : (1 : ℝ) < 2)
  have hX0 : -Real.exp (-1) < X := by dsimp only [X]; linarith
  have hX1 : X < 0 := by dsimp only [X]; linarith
  obtain ⟨h1, h2, h3, _⟩ := lambertW_pade_bounds_Ioo hX0 hX1
  exact ⟨hX0, hX1, h1, h2, h3, not_le.mpr h3⟩

/-- Counterexample showing that `\label{cor:Lambert}` fails on $(0, \infty)$: at $X = e > 0$,
$\mathcal{Z}_0(e) < \mathcal{Z}_2(e) < \mathcal{Z}_1(e) < W_0(e) = 1$. -/
theorem cor_lambert_pos_domain_counterexample :
    0 < Real.exp 1 ∧
    lambertWPadeLinearBound (Real.exp 1) < lambertWPadeUpperBound (Real.exp 1) ∧
    lambertWPadeUpperBound (Real.exp 1) < lambertWPadeLowerBound (Real.exp 1) ∧
    lambertWPadeLowerBound (Real.exp 1) < Real.lambertW (Real.exp 1) ∧
    ¬ (Real.lambertW (Real.exp 1) ≤ lambertWPadeUpperBound (Real.exp 1)) := by
  obtain ⟨_, h1, h2, h3⟩ := lambertW_pade_bounds_pos (Real.exp_pos 1)
  exact ⟨Real.exp_pos 1, h1, h2, h3, not_le.mpr (h2.trans h3)⟩

/-! ### Higher-order Padé bounds for $W_0(X)$ (`cor:Lambert_high`) -/

/-- Higher-order Padé discriminant $(1 + d X)^2 + 4 X (c - a(d + c))$. -/
noncomputable def lambertWHighPadeDisc (a c d X : ℝ) : ℝ :=
  (1 + d * X) ^ 2 + 4 * X * (c - a * (d + c))

/-- Definitional unfolding of `lambertWHighPadeDisc`. -/
theorem lambertWHighPadeDisc_def : lambertWHighPadeDisc = fun a c d X ↦
    (1 + d * X) ^ 2 + 4 * X * (c - a * (d + c)) := by rfl
@[simp, grind =] theorem lambertWHighPadeDisc_apply (a c d X : ℝ) :
    lambertWHighPadeDisc a c d X = (1 + d * X) ^ 2 + 4 * X * (c - a * (d + c)) := by rfl

/-- Literal higher-order Padé approximation $\widetilde{\mathcal{Z}}_1(X)$ from
`\label{cor:Lambert_high}`. -/
noncomputable def lambertWHighPadeLowerBound (X : ℝ) : ℝ :=
  (2 * highPadeA₁ - 1 - highPadeD₁ * X +
    Real.sqrt (lambertWHighPadeDisc highPadeA₁ highPadeC₁ highPadeD₁ X)) /
    (2 * (highPadeC₁ + highPadeA₁ * X⁻¹))

/-- Literal higher-order Padé approximation $\widetilde{\mathcal{Z}}_2(X)$ from
`\label{cor:Lambert_high}`. -/
noncomputable def lambertWHighPadeUpperBound₂ (X : ℝ) : ℝ :=
  (2 * highPadeA₂ - 1 - highPadeD₂ * X +
    Real.sqrt (lambertWHighPadeDisc highPadeA₂ highPadeC₂ highPadeD₂ X)) /
    (2 * (highPadeC₂ + highPadeA₂ * X⁻¹))

/-- Literal higher-order Padé approximation $\widetilde{\mathcal{Z}}_3(X)$ from
`\label{cor:Lambert_high}`. -/
noncomputable def lambertWHighPadeUpperBound₃ (X : ℝ) : ℝ :=
  (2 * highPadeA₃ - 1 - highPadeD₃ * X +
    Real.sqrt (lambertWHighPadeDisc highPadeA₃ highPadeC₃ highPadeD₃ X)) /
    (2 * (highPadeC₃ + highPadeA₃ * X⁻¹))

/-- Regularized higher-order Padé approximation
$\widetilde{\mathcal{Z}}_1^{\mathrm{reg}}(X) = \tilde{z}_1^{\mathrm{reg}}(-X) X$, continuous
across $X = 0$ and free of removable $0/0$ singularities. -/
noncomputable def lambertWHighPadeLowerBoundReg (X : ℝ) : ℝ :=
  highPadeLowerBoundReg (-X) * X

/-- Regularized higher-order Padé approximation
$\widetilde{\mathcal{Z}}_2^{\mathrm{reg}}(X) = \tilde{z}_2^{\mathrm{reg}}(-X) X$. -/
noncomputable def lambertWHighPadeUpperBound₂Reg (X : ℝ) : ℝ :=
  highPadeUpperBound₂Reg (-X) * X

/-- Regularized higher-order Padé approximation
$\widetilde{\mathcal{Z}}_3^{\mathrm{reg}}(X) = \tilde{z}_3^{\mathrm{reg}}(-X) X$. -/
noncomputable def lambertWHighPadeUpperBound₃Reg (X : ℝ) : ℝ :=
  highPadeUpperBound₃Reg (-X) * X

@[simp, grind =] theorem lambertWHighPadeLowerBound_apply (X : ℝ) :
    lambertWHighPadeLowerBound X = (2 * highPadeA₁ - 1 - highPadeD₁ * X +
      Real.sqrt (lambertWHighPadeDisc highPadeA₁ highPadeC₁ highPadeD₁ X)) /
      (2 * (highPadeC₁ + highPadeA₁ * X⁻¹)) := by rfl
@[simp, grind =] theorem lambertWHighPadeUpperBound₂_apply (X : ℝ) :
    lambertWHighPadeUpperBound₂ X = (2 * highPadeA₂ - 1 - highPadeD₂ * X +
      Real.sqrt (lambertWHighPadeDisc highPadeA₂ highPadeC₂ highPadeD₂ X)) /
      (2 * (highPadeC₂ + highPadeA₂ * X⁻¹)) := by rfl
@[simp, grind =] theorem lambertWHighPadeUpperBound₃_apply (X : ℝ) :
    lambertWHighPadeUpperBound₃ X = (2 * highPadeA₃ - 1 - highPadeD₃ * X +
      Real.sqrt (lambertWHighPadeDisc highPadeA₃ highPadeC₃ highPadeD₃ X)) /
      (2 * (highPadeC₃ + highPadeA₃ * X⁻¹)) := by rfl
@[simp, grind =] theorem lambertWHighPadeLowerBoundReg_apply (X : ℝ) :
    lambertWHighPadeLowerBoundReg X = highPadeLowerBoundReg (-X) * X := by rfl
@[simp, grind =] theorem lambertWHighPadeUpperBound₂Reg_apply (X : ℝ) :
    lambertWHighPadeUpperBound₂Reg X = highPadeUpperBound₂Reg (-X) * X := by rfl
@[simp, grind =] theorem lambertWHighPadeUpperBound₃Reg_apply (X : ℝ) :
    lambertWHighPadeUpperBound₃Reg X = highPadeUpperBound₃Reg (-X) * X := by rfl

@[grind =] theorem lambertWHighPadeLowerBoundReg_zero :
    lambertWHighPadeLowerBoundReg 0 = 0 := by simp
@[grind =] theorem lambertWHighPadeUpperBound₂Reg_zero :
    lambertWHighPadeUpperBound₂Reg 0 = 0 := by simp
@[grind =] theorem lambertWHighPadeUpperBound₃Reg_zero :
    lambertWHighPadeUpperBound₃Reg 0 = 0 := by simp

private lemma lambertWHighPade_eq_mul_of_ne {a c d X : ℝ} (hX : X ≠ 0) :
    (2 * a - 1 - d * X + Real.sqrt (lambertWHighPadeDisc a c d X)) /
      (2 * (c + a * X⁻¹)) =
    ((1 - 2 * a - d * (-X) - Real.sqrt (highPadeDisc a c d (-X))) /
      (2 * (c * (-X) - a))) * X := by
  have h1 : 2 * a - 1 - d * X = -(1 - 2 * a - d * (-X)) := by ring
  have h2 : lambertWHighPadeDisc a c d X = highPadeDisc a c d (-X) := by
    rw [lambertWHighPadeDisc_apply, highPadeDisc_apply]; ring
  rw [h1, h2]
  by_cases hca : c * (-X) - a = 0
  · have hca' : c + a * X⁻¹ = 0 := by
      have ha_eq : a = c * (-X) := by linarith
      rw [ha_eq]; field_simp [hX]; ring
    have hca'' : -(c * X) - a = 0 := by linear_combination hca
    simp [hca'', hca']
  · have hca' : c + a * X⁻¹ ≠ 0 := by
      intro h0
      have hmul : (c + a * X⁻¹) * (-X) = 0 := by rw [h0, zero_mul]
      field_simp [hX] at hmul
      exact hca (by linarith)
    have hca'' : -(c * X) - a ≠ 0 := fun h ↦ hca (by linear_combination h)
    field_simp [hX, hca'', hca']
    rw [← neg_div_neg_eq]
    congr 1 <;> ring

/-- Equivalence of `lambertWHighPadeLowerBound` and `lambertWHighPadeLowerBoundReg` for
$X \in [-e^{-1}, 0)$ away from $c_1 (-X) = a_1$. -/
theorem lambertWHighPadeLowerBound_eq_reg {X : ℝ} (hX : X ≠ 0) (hXe : -Real.exp (-1) ≤ X)
    (hne : highPadeC₁ * (-X) ≠ highPadeA₁) :
    lambertWHighPadeLowerBound X = lambertWHighPadeLowerBoundReg X := by
  rw [lambertWHighPadeLowerBound_apply, lambertWHighPade_eq_mul_of_ne hX,
    ← highPadeLowerBound_apply, highPadeLowerBound_eq_reg (by linarith) hne,
    lambertWHighPadeLowerBoundReg_apply]

/-- Equivalence of `lambertWHighPadeUpperBound₂` and `lambertWHighPadeUpperBound₂Reg` for
$X \in [-e^{-1}, 0)$ away from $c_2 (-X) = a_2$. -/
theorem lambertWHighPadeUpperBound₂_eq_reg {X : ℝ} (hX : X ≠ 0) (hXe : -Real.exp (-1) ≤ X)
    (hne : highPadeC₂ * (-X) ≠ highPadeA₂) :
    lambertWHighPadeUpperBound₂ X = lambertWHighPadeUpperBound₂Reg X := by
  rw [lambertWHighPadeUpperBound₂_apply, lambertWHighPade_eq_mul_of_ne hX,
    ← highPadeUpperBound₂_apply, highPadeUpperBound₂_eq_reg (by linarith) hne,
    lambertWHighPadeUpperBound₂Reg_apply]

/-- Equivalence of `lambertWHighPadeUpperBound₃` and `lambertWHighPadeUpperBound₃Reg` for
$X \in [-e^{-1}, 0)$ away from $c_3 (-X) = a_3$. -/
theorem lambertWHighPadeUpperBound₃_eq_reg {X : ℝ} (hX : X ≠ 0) (hXe : -Real.exp (-1) ≤ X)
    (hne : highPadeC₃ * (-X) ≠ highPadeA₃) :
    lambertWHighPadeUpperBound₃ X = lambertWHighPadeUpperBound₃Reg X := by
  rw [lambertWHighPadeUpperBound₃_apply, lambertWHighPade_eq_mul_of_ne hX,
    ← highPadeUpperBound₃_apply, highPadeUpperBound₃_eq_reg (by linarith) hne,
    lambertWHighPadeUpperBound₃Reg_apply]

/-- Repaired Corollary `\ref{cor:Lambert_high}` (regularized form) on $(-e^{-1}, 0)$:
for $-e^{-1} < X < 0$,
$\widetilde{\mathcal{Z}}_2^{\mathrm{reg}}(X) < W_0(X) <
\widetilde{\mathcal{Z}}_1^{\mathrm{reg}}(X) < 0$
and
$\widetilde{\mathcal{Z}}_3^{\mathrm{reg}}(X) < W_0(X) <
\widetilde{\mathcal{Z}}_1^{\mathrm{reg}}(X) < 0$.
-/
theorem lambertW_high_pade_bounds_reg_Ioo {X : ℝ} (hX0 : -Real.exp (-1) < X) (hX1 : X < 0) :
    lambertWHighPadeUpperBound₂Reg X < Real.lambertW X ∧
    lambertWHighPadeUpperBound₃Reg X < Real.lambertW X ∧
    Real.lambertW X < lambertWHighPadeLowerBoundReg X ∧
    lambertWHighPadeLowerBoundReg X < 0 := by
  obtain ⟨y, hy, hy_eq⟩ := exists_mul_exp_neg_eq (by linarith : 0 < -X)
    (by linarith : -X < Real.exp (-1))
  have hX_eq : X = -(y * Real.exp (-y)) := by linarith
  have hW_eq : Real.lambertW X = invIntegralFactor y * X := by
    have hW : Real.lambertW (-(y * Real.exp (-y))) = -invIntegralSol y := by
      rw [← neg_mul, invIntegralSol_apply, neg_neg]
    rw [hX_eq, hW, invIntegralSol_eq_mul hy]; ring
  rcases invIntegralFactor_high_bounds_reg hy with ⟨h1_z1, hz1_z, hz_z2, _, hz_z3, _⟩
  rw [hy_eq] at h1_z1 hz1_z hz_z2 hz_z3
  rw [lambertWHighPadeUpperBound₂Reg_apply, lambertWHighPadeUpperBound₃Reg_apply,
    lambertWHighPadeLowerBoundReg_apply, hW_eq]
  exact ⟨mul_lt_mul_of_neg_right hz_z2 hX1, mul_lt_mul_of_neg_right hz_z3 hX1,
    mul_lt_mul_of_neg_right hz1_z hX1,
    mul_neg_of_pos_of_neg (zero_lt_one.trans h1_z1) hX1⟩

private lemma continuousOn_highPadeReg_mul {a c d : ℝ} (hd_pos : 0 < d)
    (h1a : 0 < 1 - 2 * a - d * Real.exp (-1)) :
    ContinuousOn (fun X : ℝ ↦
      (2 * (1 - a) / (1 - 2 * a - d * (-X) + Real.sqrt (highPadeDisc a c d (-X)))) * X)
      (Set.Icc (-Real.exp (-1)) 0) := by
  have hden_cont : Continuous fun X : ℝ ↦
      1 - 2 * a - d * (-X) + Real.sqrt (highPadeDisc a c d (-X)) := by
    simp only [highPadeDisc_apply]; fun_prop
  refine (continuousOn_const.div hden_cont.continuousOn fun X hX ↦ ?_).mul continuousOn_id
  have hlin : 0 < 1 - 2 * a - d * (-X) := by
    have h1 : d * (-X) ≤ d * Real.exp (-1) :=
      mul_le_mul_of_nonneg_left (by linarith [hX.1]) hd_pos.le
    linarith
  linarith [Real.sqrt_nonneg (highPadeDisc a c d (-X))]

private lemma le_on_Icc_of_lt_on_Ioo {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-Real.exp (-1)) 0))
    (hg : ContinuousOn g (Set.Icc (-Real.exp (-1)) 0))
    (hlt : ∀ X ∈ Set.Ioo (-Real.exp (-1)) 0, f X < g X) :
    ∀ X ∈ Set.Icc (-Real.exp (-1)) 0, f X ≤ g X := by
  intro X hX
  rcases eq_or_lt_of_le hX.1 with rfl | hgt
  · let u : ℕ → ℝ := fun n ↦ -Real.exp (-1) + Real.exp (-1) / ((n : ℝ) + 2)
    have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo (-Real.exp (-1)) 0 := fun n ↦ by
      have hpos : 0 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : 0 < Real.exp (-1) / ((n : ℝ) + 2) := div_pos (Real.exp_pos _) hpos
      have h2 : Real.exp (-1) / ((n : ℝ) + 2) < Real.exp (-1) :=
        div_lt_self (Real.exp_pos _) hgt1
      exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
    have hu_tend : Tendsto u atTop (nhds (-Real.exp (-1))) := by
      have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-1) / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add h0
    have hu_nhds : Tendsto u atTop (nhdsWithin (-Real.exp (-1)) (Set.Icc (-Real.exp (-1)) 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
        (Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hu_mem n))
    exact le_of_tendsto_of_tendsto ((hf _ hX).tendsto.comp hu_nhds)
      ((hg _ hX).tendsto.comp hu_nhds)
      (Eventually.of_forall fun n ↦ (hlt (u n) (hu_mem n)).le)
  · rcases eq_or_lt_of_le hX.2 with rfl | hlt'
    · let u : ℕ → ℝ := fun n ↦ -Real.exp (-1) / ((n : ℝ) + 2)
      have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo (-Real.exp (-1)) 0 := fun n ↦ by
        have hpos : 0 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h1 : 0 < Real.exp (-1) / ((n : ℝ) + 2) := div_pos (Real.exp_pos _) hpos
        have h2 : Real.exp (-1) / ((n : ℝ) + 2) < Real.exp (-1) :=
          div_lt_self (Real.exp_pos _) hgt1
        dsimp only [u]; rw [neg_div]
        exact ⟨by linarith, by linarith⟩
      have hu_tend : Tendsto u atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hu_nhds : Tendsto u atTop (nhdsWithin 0 (Set.Icc (-Real.exp (-1)) 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
          (Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hu_mem n))
      exact le_of_tendsto_of_tendsto ((hf _ hX).tendsto.comp hu_nhds)
        ((hg _ hX).tendsto.comp hu_nhds)
        (Eventually.of_forall fun n ↦ (hlt (u n) (hu_mem n)).le)
    · exact (hlt X ⟨hgt, hlt'⟩).le

private lemma highPade_lin_pos₁ : 0 < 1 - 2 * highPadeA₁ - highPadeD₁ * Real.exp (-1) := by
  rw [highPadeD₁_def, highPadeC₁_def, highPadeA₁_def, Real.exp_neg]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
  have hq1 : 0 < Real.exp 1 ^ 2 - 4 * Real.exp 1 + 5 := by nlinarith [Real.exp_one_gt_d9]
  have hq2 : 0 < Real.exp 1 ^ 2 - 2 * Real.exp 1 + 2 := by nlinarith [Real.exp_one_gt_d9]
  field_simp [he.ne', he1.ne', hq1.ne', hq2.ne']
  nlinarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

private lemma highPade_lin_pos₂ : 0 < 1 - 2 * highPadeA₂ - highPadeD₂ * Real.exp (-1) := by
  rw [highPadeD₂_def, highPadeC₂_def, highPadeA₂_def, Real.exp_neg]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
  have he2 : 0 < Real.exp 1 - 2 := sub_pos.mpr Real.exp_one_gt_two
  have hq1 : 0 < 2 * Real.exp 1 ^ 2 - 8 * Real.exp 1 + 9 := by nlinarith [Real.exp_one_gt_d9]
  field_simp [he.ne', he1.ne', he2.ne', hq1.ne']
  nlinarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

private lemma highPade_lin_pos₃ : 0 < 1 - 2 * highPadeA₃ - highPadeD₃ * Real.exp (-1) := by
  simp only [highPadeD₃_def, highPadeC₃_def, highPadeA₃_def, Real.exp_neg]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
  have he2 : 0 < Real.exp 1 ^ 2 - 1 := by nlinarith [Real.exp_one_gt_two]
  have hq1 : 0 < Real.exp 1 ^ 2 - 4 * Real.exp 1 + 7 := by nlinarith [Real.exp_one_gt_d9]
  field_simp [he.ne', he1.ne', he2.ne', hq1.ne']
  set E := Real.exp 1
  have hE1 : 2.7182818283 < E := Real.exp_one_gt_d9
  have hE1' : E < 2.7182818286 := Real.exp_one_lt_d9
  have hE2 : 2.7182818283 ^ 2 < E ^ 2 := by nlinarith
  have hE2' : E ^ 2 < 2.7182818286 ^ 2 := by nlinarith
  have hE3 : 2.7182818283 ^ 3 < E ^ 3 := by nlinarith
  have hE3' : E ^ 3 < 2.7182818286 ^ 3 := by nlinarith
  have hE4 : 2.7182818283 ^ 4 < E ^ 4 := by nlinarith
  have hE4' : E ^ 4 < 2.7182818286 ^ 4 := by nlinarith
  have hE5 : 2.7182818283 ^ 5 < E ^ 5 := by nlinarith
  have hE5' : E ^ 5 < 2.7182818286 ^ 5 := by nlinarith
  have hE6 : 2.7182818283 ^ 6 < E ^ 6 := by nlinarith
  have hE6' : E ^ 6 < 2.7182818286 ^ 6 := by nlinarith
  ring_nf
  linarith

/-- Repaired Corollary `\ref{cor:Lambert_high}` (regularized form) on $[-e^{-1}, 0]$:
for $-e^{-1} \le X \le 0$,
$\widetilde{\mathcal{Z}}_2^{\mathrm{reg}}(X) \le W_0(X) \le
\widetilde{\mathcal{Z}}_1^{\mathrm{reg}}(X) \le 0$
and
$\widetilde{\mathcal{Z}}_3^{\mathrm{reg}}(X) \le W_0(X) \le
\widetilde{\mathcal{Z}}_1^{\mathrm{reg}}(X) \le 0$.
-/
theorem lambertW_high_pade_bounds_reg_Icc {X : ℝ} (hX0 : -Real.exp (-1) ≤ X) (hX1 : X ≤ 0) :
    lambertWHighPadeUpperBound₂Reg X ≤ Real.lambertW X ∧
    lambertWHighPadeUpperBound₃Reg X ≤ Real.lambertW X ∧
    Real.lambertW X ≤ lambertWHighPadeLowerBoundReg X ∧
    lambertWHighPadeLowerBoundReg X ≤ 0 := by
  have hW_cont : ContinuousOn Real.lambertW (Set.Icc (-Real.exp (-1)) 0) :=
    Real.continuousOn_lambertW.mono Set.Icc_subset_Ici_self
  have h1_cont : ContinuousOn lambertWHighPadeLowerBoundReg (Set.Icc (-Real.exp (-1)) 0) := by
    have heq : lambertWHighPadeLowerBoundReg = fun Y : ℝ ↦
        (2 * (1 - highPadeA₁) / (1 - 2 * highPadeA₁ - highPadeD₁ * (-Y) +
          Real.sqrt (highPadeDisc highPadeA₁ highPadeC₁ highPadeD₁ (-Y)))) * Y := by
      ext Y; simp only [lambertWHighPadeLowerBoundReg_apply, highPadeLowerBoundReg_apply]
    rw [heq]; exact continuousOn_highPadeReg_mul highPadeD₁_pos highPade_lin_pos₁
  have h2_cont : ContinuousOn lambertWHighPadeUpperBound₂Reg (Set.Icc (-Real.exp (-1)) 0) := by
    have heq : lambertWHighPadeUpperBound₂Reg = fun Y : ℝ ↦
        (2 * (1 - highPadeA₂) / (1 - 2 * highPadeA₂ - highPadeD₂ * (-Y) +
          Real.sqrt (highPadeDisc highPadeA₂ highPadeC₂ highPadeD₂ (-Y)))) * Y := by
      ext Y; simp only [lambertWHighPadeUpperBound₂Reg_apply, highPadeUpperBound₂Reg_apply]
    rw [heq]; exact continuousOn_highPadeReg_mul highPadeD₂_pos highPade_lin_pos₂
  have h3_cont : ContinuousOn lambertWHighPadeUpperBound₃Reg (Set.Icc (-Real.exp (-1)) 0) := by
    have heq : lambertWHighPadeUpperBound₃Reg = fun Y : ℝ ↦
        (2 * (1 - highPadeA₃) / (1 - 2 * highPadeA₃ - highPadeD₃ * (-Y) +
          Real.sqrt (highPadeDisc highPadeA₃ highPadeC₃ highPadeD₃ (-Y)))) * Y := by
      ext Y; simp only [lambertWHighPadeUpperBound₃Reg_apply, highPadeUpperBound₃Reg_apply]
    rw [heq]; exact continuousOn_highPadeReg_mul highPadeD₃_pos highPade_lin_pos₃
  refine ⟨le_on_Icc_of_lt_on_Ioo h2_cont hW_cont
      (fun x hx ↦ (lambertW_high_pade_bounds_reg_Ioo hx.1 hx.2).1) X ⟨hX0, hX1⟩,
    le_on_Icc_of_lt_on_Ioo h3_cont hW_cont
      (fun x hx ↦ (lambertW_high_pade_bounds_reg_Ioo hx.1 hx.2).2.1) X ⟨hX0, hX1⟩,
    le_on_Icc_of_lt_on_Ioo hW_cont h1_cont
      (fun x hx ↦ (lambertW_high_pade_bounds_reg_Ioo hx.1 hx.2).2.2.1) X ⟨hX0, hX1⟩,
    le_on_Icc_of_lt_on_Ioo h1_cont continuousOn_const
      (fun x hx ↦ (lambertW_high_pade_bounds_reg_Ioo hx.1 hx.2).2.2.2) X ⟨hX0, hX1⟩⟩

/-- Repaired Corollary `\ref{cor:Lambert_high}` (literal source formula) on $(-e^{-1}, 0)$ away
from the removable $0/0$ points $c_i (-X) = a_i$ ($i = 1, 2, 3$):
$\widetilde{\mathcal{Z}}_2(X) < W_0(X) < \widetilde{\mathcal{Z}}_1(X) < 0$ and
$\widetilde{\mathcal{Z}}_3(X) < W_0(X) < \widetilde{\mathcal{Z}}_1(X) < 0$. -/
theorem lambertW_high_pade_bounds_Ioo {X : ℝ} (hX0 : -Real.exp (-1) < X) (hX1 : X < 0)
    (hne₁ : highPadeC₁ * (-X) ≠ highPadeA₁)
    (hne₂ : highPadeC₂ * (-X) ≠ highPadeA₂)
    (hne₃ : highPadeC₃ * (-X) ≠ highPadeA₃) :
    lambertWHighPadeUpperBound₂ X < Real.lambertW X ∧
    lambertWHighPadeUpperBound₃ X < Real.lambertW X ∧
    Real.lambertW X < lambertWHighPadeLowerBound X ∧
    lambertWHighPadeLowerBound X < 0 := by
  rw [lambertWHighPadeUpperBound₂_eq_reg hX1.ne hX0.le hne₂,
    lambertWHighPadeUpperBound₃_eq_reg hX1.ne hX0.le hne₃,
    lambertWHighPadeLowerBound_eq_reg hX1.ne hX0.le hne₁]
  exact lambertW_high_pade_bounds_reg_Ioo hX0 hX1

/-- Counterexample showing that the inequality direction in `\label{cor:Lambert_high}` is reversed
on $(-e^{-1}, 0)$: at $X = -2 e^{-2} \in (-e^{-1}, 0)$,
$\widetilde{\mathcal{Z}}_i^{\mathrm{reg}}(X) < W_0(X) < \widetilde{\mathcal{Z}}_1^{\mathrm{reg}}(X)$
($i = 2, 3$). -/
theorem cor_lambert_high_neg_domain_counterexample :
    let X : ℝ := -(2 * Real.exp (-2));
    -Real.exp (-1) < X ∧ X < 0 ∧
    lambertWHighPadeUpperBound₂Reg X < Real.lambertW X ∧
    lambertWHighPadeUpperBound₃Reg X < Real.lambertW X ∧
    Real.lambertW X < lambertWHighPadeLowerBoundReg X ∧
    ¬ (lambertWHighPadeLowerBoundReg X ≤ Real.lambertW X) := by
  intro X
  have hY0 : 0 < 2 * Real.exp (-2) := mul_pos two_pos (Real.exp_pos _)
  have hYe : 2 * Real.exp (-2) < Real.exp (-1) := by
    simpa [show (-2 : ℝ) = -(2 : ℝ) by norm_num] using
      mul_exp_neg_lt_exp_neg_one (by norm_num : (1 : ℝ) < 2)
  have hX0 : -Real.exp (-1) < X := by dsimp only [X]; linarith
  have hX1 : X < 0 := by dsimp only [X]; linarith
  obtain ⟨h2, h3, h1, _⟩ := lambertW_high_pade_bounds_reg_Ioo hX0 hX1
  exact ⟨hX0, hX1, h2, h3, h1, not_le.mpr h1⟩

/-! ### Hoorfar--Hassani upper bound and Maclaurin series expansion -/

/-- Strict Hoorfar--Hassani upper bound: for every $X \ge -e^{-1}$ and
every $\bar{y} > e^{-1}$,
$W_0(X) < \frac{X + \bar{y}}{1 + \ln \bar{y}}$. -/
theorem hoorfar_hassani_lambertW_lt {X y_bar : ℝ} (hX : -Real.exp (-1) ≤ X)
    (hy : Real.exp (-1) < y_bar) :
    Real.lambertW X < (X + y_bar) / (1 + Real.log y_bar) := by
  have hy0 : 0 < y_bar := (Real.exp_pos (-1)).trans hy
  have hlog_gt : -1 < Real.log y_bar := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (-1)) hy
  have hden_pos : 0 < 1 + Real.log y_bar := by linarith
  set w : ℝ := Real.lambertW X
  have hmul : w * Real.exp w = X := Real.lambertW_mul_exp hX
  have hlog_ineq : Real.log y_bar - w ≤ y_bar * Real.exp (-w) - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hy0 (Real.exp_pos (-w)))
    rw [Real.log_mul hy0.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
    linarith
  have hexp_bound : (1 + Real.log y_bar) * Real.exp w ≤ X + y_bar := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith : 1 + Real.log y_bar - w ≤ y_bar * Real.exp (-w))
      (Real.exp_pos w).le
    have hcancel : y_bar * Real.exp (-w) * Real.exp w = y_bar := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have hw_lt_exp : w < Real.exp w := by linarith [Real.add_one_le_exp w]
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- Non-strict Hoorfar--Hassani upper bound: for every $X \ge -e^{-1}$
and every $\bar{y} > e^{-1}$,
$W_0(X) \le \frac{X + \bar{y}}{1 + \ln \bar{y}}$. -/
theorem hoorfar_hassani_lambertW_le {X y_bar : ℝ} (hX : -Real.exp (-1) ≤ X)
    (hy : Real.exp (-1) < y_bar) :
    Real.lambertW X ≤ (X + y_bar) / (1 + Real.log y_bar) :=
  (hoorfar_hassani_lambertW_lt hX hy).le

/-- Maclaurin series summability and evaluation for $W_0(X)$ on $(-e^{-1}, e^{-1})$:
$W_0(X) = \sum_{n=0}^{\infty} \mathrm{lambertWSeriesTerm}\,n\,X$. -/
theorem lambertW_hasSum_series {X : ℝ} (hX : |X| < Real.exp (-1)) :
    HasSum (fun n : ℕ ↦ Real.lambertWSeriesTerm n X) (Real.lambertW X) :=
  Real.hasSum_lambertWSeriesTerm hX

/-- Maclaurin series evaluation for $W_0(X)$ on $(-e^{-1}, e^{-1})$:
$\sum_{n=0}^{\infty} \mathrm{lambertWSeriesTerm}\,n\,X = W_0(X)$. -/
theorem lambertW_tsum_series {X : ℝ} (hX : |X| < Real.exp (-1)) :
    (∑' n : ℕ, Real.lambertWSeriesTerm n X) = Real.lambertW X :=
  Real.tsum_lambertWSeriesTerm hX

/-- Explicit evaluation of the first five nonzero terms of the Maclaurin series of $W_0(X)$:
$\sum_{n=1}^{5} \frac{(-n)^{n-1}}{n!} X^n =
X - X^2 + \frac{3}{2} X^3 - \frac{8}{3} X^4 + \frac{125}{24} X^5$. -/
theorem lambertW_series_first_five_terms (X : ℝ) :
    (∑ n ∈ Finset.Icc 1 5, Real.lambertWSeriesTerm n X) =
      X - X ^ 2 + (3 / 2 : ℝ) * X ^ 3 - (8 / 3 : ℝ) * X ^ 4 + (125 / 24 : ℝ) * X ^ 5 := by
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [Real.lambertWSeriesTerm_def, one_ne_zero, ↓reduceIte, Nat.factorial]
  norm_num
  ring

end Papers.arxiv_2311_03069

end
