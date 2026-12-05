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

public import Papers.arxiv_2311_16735.Region4Barrier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Monotonicity of the Region 4 Upper Barrier `\bar\eta`

Formalizes `x1Simp` (`\tilde x_1`), `barEta` (`\bar\eta`), the logarithmic-rational derivatives
for `z₀` and `z₂`, and Lemma 4.7 (`le:lemma19`) of Lundström–Söderbacka (`arXiv:2311.16735v1`),
together with rectangle monotonicity `barEta_mono_box` and comparison `etaParam_le_barEta`.

## Main declarations

* `Papers.«arxiv-2311.16735».Params.x1Simp`, `Params.barEta`
* `Papers.«arxiv-2311.16735».Params.lemma4_7_barEta_mono` (`le:lemma19`)
* `Papers.«arxiv-2311.16735».Params.barEta_mono_box`
* `Papers.«arxiv-2311.16735».Params.etaParam_le_barEta`

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 4 ("Estimates in Region 4", lines 1976–2044 and 2466–2715): Eqs.
    `eq:etasimp1`–`eq:x1simp1` and Lemma 4.7 (`le:lemma19`).

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2311_16735

namespace Params

/-! ### 1. Simplified Lower Bound `\tilde x_1` and Upper Barrier `\bar\eta` -/

/-- Piecewise linear lower bound `\tilde x_1 = c₀ + m c` for `\check x_1` (`Eq. (4.11)` /
`eq:x1simp1`). -/
noncomputable def x1Simp (a lam m a_max : ℝ) : ℝ :=
  if m < 3 / 10 then
    1 / 4 + m * ((1 - a_max) / 2 - lam * (1 - Real.log lam + Real.log ((1 - a_max) / 2)))
  else
    (1 - 4 / 5) * (4 / 5 + a) + m * (4 / 5 - lam * (1 - Real.log lam + Real.log (4 / 5)))

theorem x1Simp_def (a lam m a_max : ℝ) :
    x1Simp a lam m a_max =
      if m < 3 / 10 then
        1 / 4 + m * ((1 - a_max) / 2 - lam * (1 - Real.log lam + Real.log ((1 - a_max) / 2)))
      else
        (1 - 4 / 5) * (4 / 5 + a) + m * (4 / 5 - lam * (1 - Real.log lam + Real.log (4 / 5))) :=
  rfl

/-- Upper bound `\bar\eta(a, λ, m)` with choice of ratio function `zi` (`Eq. (4.10)` /
`Lemma 4.7`). -/
noncomputable def barEta (zi : ℝ → ℝ) (a lam m k s_gamma a_max : ℝ) : ℝ :=
  let h_lam := (1 - lam) * (lam + a)
  let x1 := x1Simp a lam m a_max
  (Real.exp (lam / s_gamma) * ((s_gamma + a) / (1 - s_gamma)) * (1 / (a + lam))) ^ (m / k) *
    zi (x1 / h_lam) * x1 * Real.exp (-x1 / h_lam)

theorem barEta_def (zi : ℝ → ℝ) (a lam m k s_gamma a_max : ℝ) :
    barEta zi a lam m k s_gamma a_max =
      let h_lam := (1 - lam) * (lam + a)
      let x1 := x1Simp a lam m a_max
      (Real.exp (lam / s_gamma) * ((s_gamma + a) / (1 - s_gamma)) * (1 / (a + lam))) ^ (m / k) *
        zi (x1 / h_lam) * x1 * Real.exp (-x1 / h_lam) := rfl


/-! ### 2. Derivatives of `z₀(Y)` and `z₂(Y)` -/

private lemma exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

private lemma exp_neg_one_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)

private lemma mul_exp_neg_mem_Ioo {y : ℝ} (hy : 1 < y) :
    y * Real.exp (-y) ∈ Ioo (0 : ℝ) (Real.exp (-1)) := by
  refine ⟨mul_pos (zero_lt_one.trans hy) (Real.exp_pos _), ?_⟩
  simpa using Real.strictAntiOn_mul_exp_neg_Ici self_mem_Ici hy.le hy

private noncomputable def z0OfY (Y : ℝ) : ℝ := 1 / (1 - (Real.exp 1 - 1) * Y)

private noncomputable def z2OfY (Y : ℝ) : ℝ :=
  let c2 := Real.lvRatioC2
  let d2 := Real.lvRatioD c2
  2 / (1 - d2 * Y + Real.sqrt ((1 - d2 * Y) ^ 2 - 4 * c2 * Y))

private lemma z0Fn_spec {y : ℝ} (hy : 1 < y) :
    let Y := y * Real.exp (-y)
    Real.lvRatioApprox₀ y = z0OfY Y ∧
      0 < z0OfY Y ∧
      ∃ z0', HasDerivAt z0OfY z0' Y ∧ 0 < z0' := by
  intro Y
  have hY := mul_exp_neg_mem_Ioo hy
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (one_lt_two.trans exp_one_gt_two)
  have h_mul : (Real.exp 1 - 1) * Y < 1 := by
    have h1 : (Real.exp 1 - 1) * Y < (Real.exp 1 - 1) * Real.exp (-1) :=
      mul_lt_mul_of_pos_left hY.2 he1
    have h2 : (Real.exp 1 - 1) * Real.exp (-1) = 1 - Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
    linarith [exp_neg_one_pos]
  have hden_pos : 0 < 1 - (Real.exp 1 - 1) * Y := sub_pos.mpr h_mul
  have hz0_pos : 0 < z0OfY Y := one_div_pos.mpr hden_pos
  have hd_den : HasDerivAt (fun t ↦ 1 - (Real.exp 1 - 1) * t) (-(Real.exp 1 - 1)) Y := by
    have h1 := (hasDerivAt_const Y (1 : ℝ)).fun_sub ((hasDerivAt_id' Y).const_mul (Real.exp 1 - 1))
    exact h1.congr_deriv (by ring)
  have hd : HasDerivAt z0OfY ((Real.exp 1 - 1) / (1 - (Real.exp 1 - 1) * Y) ^ 2) Y := by
    have h1 := (hasDerivAt_const Y (1 : ℝ)).fun_div hd_den hden_pos.ne'
    refine h1.congr_deriv ?_
    ring
  refine ⟨?_, hz0_pos, (Real.exp 1 - 1) / (1 - (Real.exp 1 - 1) * Y) ^ 2, hd,
    div_pos he1 (sq_pos_of_pos hden_pos)⟩
  rw [Real.lvRatioApprox₀_apply]
  rfl

private lemma z2Fn_spec {y : ℝ} (hy : 1 < y) :
    let Y := y * Real.exp (-y)
    Real.lvRatioApprox₂ y = z2OfY Y ∧
      0 < z2OfY Y ∧
      ∃ z2', HasDerivAt z2OfY z2' Y ∧ 0 < z2' := by
  intro Y
  have hY := mul_exp_neg_mem_Ioo hy
  let c2 := Real.lvRatioC2
  let d2 := Real.lvRatioD c2
  have hc2 : 0 < c2 := by
    dsimp [c2]; rw [Real.lvRatioC2_def]; exact one_div_pos.mpr (Real.exp_pos 1)
  have hd2_eq : d2 = Real.exp 1 - 2 := by
    dsimp [d2, c2]; rw [Real.lvRatioD_apply, Real.lvRatioC2_def]
    field_simp [(Real.exp_pos 1).ne']; ring
  have hd2 : 0 < d2 := by rw [hd2_eq]; linarith [exp_one_gt_two]
  have hd2_lt : d2 < Real.exp 1 - 1 := by rw [hd2_eq]; linarith
  have hb_pos : 0 < 1 - d2 * Y := by
    have h1 : d2 * Y ≤ (Real.exp 1 - 1) * Y := mul_le_mul_of_nonneg_right hd2_lt.le hY.1.le
    have h2 : (Real.exp 1 - 1) * Y < (Real.exp 1 - 1) * Real.exp (-1) :=
      mul_lt_mul_of_pos_left hY.2 (sub_pos.mpr (one_lt_two.trans exp_one_gt_two))
    have h3 : (Real.exp 1 - 1) * Real.exp (-1) = 1 - Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
    linarith [exp_neg_one_pos]
  let Q : ℝ → ℝ := fun t ↦ (1 - d2 * t) ^ 2 - 4 * c2 * t
  have hQ_pos : 0 < Q Y := by
    let s := Real.exp 1 * Y
    have hs_pos : 0 < s := mul_pos (Real.exp_pos 1) hY.1
    have hs_lt1 : s < 1 := by
      have h1 := mul_lt_mul_of_pos_left hY.2 (Real.exp_pos 1)
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have h_fact : Q Y = (1 - s) ^ 2 + 4 * (Real.exp 1 - 1) / (Real.exp 1) ^ 2 * s * (1 - s) := by
      dsimp [Q, s, c2]
      rw [hd2_eq, Real.lvRatioC2_def]
      field_simp [(Real.exp_pos 1).ne']
      ring
    rw [h_fact]
    have h1s : 0 < 1 - s := sub_pos.mpr hs_lt1
    have h4e : 0 < 4 * (Real.exp 1 - 1) / (Real.exp 1) ^ 2 :=
      div_pos (mul_pos (by norm_num) (sub_pos.mpr (one_lt_two.trans exp_one_gt_two)))
        (sq_pos_of_pos (Real.exp_pos 1))
    linarith [sq_pos_of_pos h1s, mul_pos (mul_pos h4e hs_pos) h1s]
  have h_rat : Real.lvRatioApprox₂ y = z2OfY Y := by
    rw [Real.lvRatioApprox₂_apply, Real.lvRatioApproxQuad_apply]
    dsimp [z2OfY, Y]
    change (1 - d2 * Y - Real.sqrt (Q Y)) / (2 * c2 * Y) =
      2 / (1 - d2 * Y + Real.sqrt (Q Y))
    have hden_pos : 0 < 1 - d2 * Y + Real.sqrt (Q Y) := add_pos hb_pos (Real.sqrt_pos.mpr hQ_pos)
    have h2cY : 2 * c2 * Y ≠ 0 := by positivity
    rw [div_eq_div_iff h2cY hden_pos.ne']
    have hsq : Real.sqrt (Q Y) ^ 2 = Q Y := Real.sq_sqrt hQ_pos.le
    calc (1 - d2 * Y - Real.sqrt (Q Y)) * (1 - d2 * Y + Real.sqrt (Q Y))
        = (1 - d2 * Y) ^ 2 - Real.sqrt (Q Y) ^ 2 := by ring
      _ = (1 - d2 * Y) ^ 2 - Q Y := by rw [hsq]
      _ = 2 * (2 * c2 * Y) := by dsimp [Q]; ring
  have hz2_pos : 0 < z2OfY Y := by
    dsimp [z2OfY]
    exact div_pos two_pos (add_pos hb_pos (Real.sqrt_pos.mpr hQ_pos))
  have h_aff : HasDerivAt (fun t ↦ 1 - d2 * t) (-d2) Y :=
    ((hasDerivAt_const Y (1 : ℝ)).fun_sub ((hasDerivAt_id' Y).const_mul d2)).congr_deriv (by ring)
  have hQ_deriv : HasDerivAt Q (2 * (1 - d2 * Y) * (-d2) - 4 * c2) Y :=
    ((h_aff.pow 2).fun_sub ((hasDerivAt_id' Y).const_mul (4 * c2))).congr_deriv (by ring)
  have hsqrt_deriv : HasDerivAt (fun t ↦ Real.sqrt (Q t))
      ((2 * (1 - d2 * Y) * (-d2) - 4 * c2) / (2 * Real.sqrt (Q Y))) Y := by
    have h1 := (Real.hasDerivAt_sqrt hQ_pos.ne').comp Y hQ_deriv
    refine h1.congr_deriv ?_
    ring
  let den' := -d2 + (2 * (1 - d2 * Y) * (-d2) - 4 * c2) / (2 * Real.sqrt (Q Y))
  have hden_deriv : HasDerivAt (fun t ↦ 1 - d2 * t + Real.sqrt (Q t)) den' Y :=
    h_aff.fun_add hsqrt_deriv
  have hden_pos : 0 < 1 - d2 * Y + Real.sqrt (Q Y) := add_pos hb_pos (Real.sqrt_pos.mpr hQ_pos)
  have hden_d_neg : den' < 0 := by
    have h_eq : den' = -(d2 * (Real.sqrt (Q Y) + (1 - d2 * Y)) + 2 * c2) / Real.sqrt (Q Y) := by
      dsimp [den']
      field_simp [(Real.sqrt_pos.mpr hQ_pos).ne']
      ring
    rw [h_eq]
    have hnum_pos : 0 < d2 * (Real.sqrt (Q Y) + (1 - d2 * Y)) + 2 * c2 :=
      add_pos (mul_pos hd2 (add_pos (Real.sqrt_pos.mpr hQ_pos) hb_pos)) (mul_pos two_pos hc2)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum_pos) (Real.sqrt_pos.mpr hQ_pos)
  have hz2_deriv : HasDerivAt z2OfY (-2 * den' / (1 - d2 * Y + Real.sqrt (Q Y)) ^ 2) Y := by
    have h1 := (hasDerivAt_const Y (2 : ℝ)).fun_div hden_deriv hden_pos.ne'
    refine h1.congr_deriv ?_
    ring
  refine ⟨h_rat, hz2_pos, -2 * den' / (1 - d2 * Y + Real.sqrt (Q Y)) ^ 2, hz2_deriv, ?_⟩
  rw [show -2 * den' = 2 * (-den') by ring]
  exact div_pos (mul_pos two_pos (neg_pos.mpr hden_d_neg)) (sq_pos_of_pos hden_pos)


/-! ### 3. Derivatives of `\tilde x_1` and Taylor-4 Inequality -/

private lemma x1Simp_hasDerivAt_lam {a lam m a_max : ℝ} (hlam : 0 < lam) (ha_max : a_max < 1) :
    let s0 := if m < 3 / 10 then (1 - a_max) / 2 else 4 / 5
    HasDerivAt (fun l ↦ x1Simp a l m a_max) (m * Real.log (lam / s0)) lam := by
  intro s0
  have hs0_pos : 0 < s0 := by
    dsimp [s0]; split_ifs
    · linarith
    · norm_num
  have hd_inner : HasDerivAt (fun l : ℝ ↦ l * (1 - Real.log l + Real.log s0))
      (Real.log s0 - Real.log lam) lam := by
    have hlog : HasDerivAt (fun l : ℝ ↦ 1 - Real.log l + Real.log s0) (-1 / lam) lam := by
      have h1 := ((hasDerivAt_const lam (1 : ℝ)).fun_sub (Real.hasDerivAt_log hlam.ne')).add_const
        (Real.log s0)
      refine h1.congr_deriv ?_
      ring
    have hm := (hasDerivAt_id' lam).fun_mul hlog
    refine hm.congr_deriv ?_
    field_simp [hlam.ne']
    ring
  by_cases hm : m < 3 / 10
  · have heq : (fun l ↦ x1Simp a l m a_max) =
        fun l ↦ 1 / 4 + m * (s0 - l * (1 - Real.log l + Real.log s0)) := by
      ext l
      rw [x1Simp_def]; dsimp [s0]; split_ifs; rfl
    rw [heq]
    have hd := ((hasDerivAt_const lam s0).fun_sub hd_inner).const_mul m |>.const_add (1 / 4)
    refine hd.congr_deriv ?_
    rw [Real.log_div hlam.ne' hs0_pos.ne']
    ring
  · have heq : (fun l ↦ x1Simp a l m a_max) =
        fun l ↦ (1 - 4 / 5) * (4 / 5 + a) + m * (s0 - l * (1 - Real.log l + Real.log s0)) := by
      ext l
      rw [x1Simp_def]; dsimp [s0]; split_ifs; rfl
    rw [heq]
    have hd := ((hasDerivAt_const lam s0).fun_sub hd_inner).const_mul m |>.const_add
      ((1 - 4 / 5) * (4 / 5 + a))
    refine hd.congr_deriv ?_
    rw [Real.log_div hlam.ne' hs0_pos.ne']
    ring

private lemma x1Simp_hasDerivAt_a {a lam m a_max : ℝ} :
    HasDerivAt (fun a' ↦ x1Simp a' lam m a_max) (if m < 3 / 10 then 0 else 1 / 5) a := by
  by_cases hm : m < 3 / 10
  · have heq : (fun a' ↦ x1Simp a' lam m a_max) = fun _ ↦
        1 / 4 + m * ((1 - a_max) / 2 - lam * (1 - Real.log lam + Real.log ((1 - a_max) / 2))) := by
      ext a'; rw [x1Simp_def]; split_ifs; rfl
    rw [heq]; split_ifs
    exact hasDerivAt_const a _
  · have heq : (fun a' ↦ x1Simp a' lam m a_max) = fun a' ↦
        (1 - 4 / 5) * (4 / 5 + a') + m * (4 / 5 - lam * (1 - Real.log lam + Real.log (4 / 5))) := by
      ext a'; rw [x1Simp_def]; split_ifs; rfl
    rw [heq]; split_ifs
    have hd := (((hasDerivAt_const a (4 / 5 : ℝ)).fun_add (hasDerivAt_id' a)).const_mul
      (1 - 4 / 5)).add_const (m * (4 / 5 - lam * (1 - Real.log lam + Real.log (4 / 5))))
    exact hd.congr_deriv (by ring)

private lemma taylor_four_ge_bound {k : ℝ} (hk_lo : 1 / 3 ≤ k) (hk_hi : k ≤ 1) :
    k * (1 - (1 + 1 / k) * Real.exp (-(1 / k))) ≥ 1 / 4 := by
  let t : ℝ := 1 / k
  have ht_lo : 1 ≤ t := one_le_div (by linarith) |>.mpr hk_hi
  have ht_hi : t ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hexp_ge : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by
    have h_sum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 5
    have h_eq : ∑ i ∈ Finset.range 5, t ^ i / ↑i.factorial =
        1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hpoly_pos : 4 * (1 + t) < (4 - t) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) := by
    have h_id : (4 - t) * (24 + 24 * t + 12 * t ^ 2 + 4 * t ^ 3 + t ^ 4) - 96 * (1 + t) =
        t * (3 + (t - 1) * (3 - t) * (t ^ 2 + 4 * t + 9)) := by ring
    have h_nonneg : 0 ≤ (t - 1) * (3 - t) * (t ^ 2 + 4 * t + 9) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ht_lo) (sub_nonneg.mpr ht_hi)) (by positivity)
    have h_pos : 0 < t * (3 + (t - 1) * (3 - t) * (t ^ 2 + 4 * t + 9)) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have h4t : 0 < 4 - t := by linarith
  have hexp_mul : 4 * (1 + t) < (4 - t) * Real.exp t :=
    hpoly_pos.trans_le (mul_le_mul_of_nonneg_left hexp_ge h4t.le)
  have hexp_neg : (1 + t) * Real.exp (-t) < 1 - t / 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos t)]
    linarith
  have h_sub : t / 4 < 1 - (1 + t) * Real.exp (-t) := by linarith
  have hk_pos : 0 < k := by linarith
  have hmul : k * (t / 4) < k * (1 - (1 + t) * Real.exp (-t)) :=
    mul_lt_mul_of_pos_left h_sub hk_pos
  have hkt : k * (t / 4) = 1 / 4 := by dsimp [t]; field_simp [hk_pos.ne']
  linarith


/-! ### 4. Proof of Lemma 4.7 (`le:lemma19`) and Box Monotonicity -/

private lemma monotoneOn_one_sub_one_add_mul_exp_neg :
    MonotoneOn (fun u : ℝ ↦ 1 - (1 + u) * Real.exp (-u)) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · exact continuousOn_const.sub
      ((continuousOn_const.add continuousOn_id).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn)
  · intro u _
    have h_aff : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).congr_deriv (by ring)
    have h_e : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-u)) u :=
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id' u).neg).congr_deriv
        (by ring)
    have h_d := (hasDerivAt_const u (1 : ℝ)).fun_sub (h_aff.fun_mul h_e)
    exact h_d.differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have h_aff : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).congr_deriv (by ring)
    have h_e : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-u)) u :=
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id' u).neg).congr_deriv
        (by ring)
    have h_d : HasDerivAt (fun r : ℝ ↦ 1 - (1 + r) * Real.exp (-r)) (u * Real.exp (-u)) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub (h_aff.fun_mul h_e)).congr_deriv (by ring)
    rw [h_d.deriv]
    exact mul_nonneg hu.le (Real.exp_pos _).le

private lemma barEta_derivs_of_zFn (zi zFn : ℝ → ℝ) {a lam m k s_gamma a_max κ : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hal : a + lam ≤ 1 / 5) (hm : 0 ≤ m)
    (hk_lo : 1 / 3 ≤ k) (hk_hi : k < 1) (hsg0 : 0 < s_gamma) (hsg1 : s_gamma < 1)
    (ha_max : a_max < 1)
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκx : a + lam ≤ κ * x1Simp a lam m a_max)
    (hκlog : 1 ≤ (1 - κ) * k * Real.log ((if m < 3 / 10 then (1 - a_max) / 2 else 4 / 5) / lam))
    (hz_eq : ∀ y, 1 < y → zi y = zFn (y * Real.exp (-y)))
    (hz_ev : ∀ y, 1 < y → ∀ᶠ u in 𝓝 y, zi u = zFn (u * Real.exp (-u)))
    (hz_pos : ∀ y, 1 < y → 0 < zFn (y * Real.exp (-y)))
    (hz_deriv : ∀ y, 1 < y → ∃ z', HasDerivAt zFn z' (y * Real.exp (-y)) ∧ 0 < z') :
    (∃ da, HasDerivAt (fun a' ↦ barEta zi a' lam m k s_gamma a_max) da a ∧ 0 ≤ da) ∧
    (∃ dl, HasDerivAt (fun l ↦ barEta zi a l m k s_gamma a_max) dl lam ∧ 0 ≤ dl) := by
  let s0 : ℝ := if m < 3 / 10 then (1 - a_max) / 2 else 4 / 5
  have hs0_pos : 0 < s0 := by
    dsimp [s0]; split_ifs
    · linarith
    · norm_num
  have h_log_gt1 : 1 < Real.log (s0 / lam) := by
    have h1k : (1 - κ) * k < 1 := by nlinarith
    have hlog_pos : 0 < Real.log (s0 / lam) := by
      by_contra hle; push Not at hle
      have : (1 - κ) * k * Real.log (s0 / lam) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hκ1.le) (by linarith)) hle
      linarith
    nlinarith
  have hlam_lt_s0 : lam < s0 := by
    have h0 : 0 < Real.log (s0 / lam) := zero_lt_one.trans h_log_gt1
    rw [Real.log_pos_iff (div_pos hs0_pos hlam).le] at h0
    exact (one_lt_div hlam).mp h0
  have hx1_gt_al : a + lam < x1Simp a lam m a_max := by
    have h1 : a + lam < (a + lam) / κ := lt_div_iff₀ hκ0 |>.mpr (by nlinarith [hal])
    have h2 : (a + lam) / κ ≤ x1Simp a lam m a_max := (div_le_iff₀' hκ0).mpr hκx
    exact h1.trans_le h2
  have hh_lam_pos : 0 < (1 - lam) * (lam + a) :=
    mul_pos (by linarith) (add_pos hlam ha)
  have hh_lam_lt : (1 - lam) * (lam + a) < a + lam := by
    nlinarith [add_pos hlam ha]
  let h_lam := (1 - lam) * (lam + a)
  let x1 := x1Simp a lam m a_max
  let y := x1 / h_lam
  have hy_gt1 : 1 < y := (one_lt_div hh_lam_pos).mpr (hh_lam_lt.trans hx1_gt_al)
  have hx1_pos : 0 < x1 := (add_pos ha hlam).trans hx1_gt_al
  obtain ⟨z', hzFn_d, hz'_pos⟩ := hz_deriv y hy_gt1
  have hz_val_pos : 0 < zi y := by rw [hz_eq y hy_gt1]; exact hz_pos y hy_gt1
  have hY_deriv : HasDerivAt (fun u ↦ u * Real.exp (-u)) ((1 - y) * Real.exp (-y)) y := by
    have hd := (hasDerivAt_id' y).fun_mul ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id' y).neg)
    refine hd.congr_deriv ?_
    dsimp [Function.comp_def]; ring
  have hzi_deriv : HasDerivAt zi (z' * (1 - y) * Real.exp (-y)) y := by
    have hd := (hzFn_d.comp y hY_deriv).congr_of_eventuallyEq (hz_ev y hy_gt1)
    exact hd.congr_deriv (by ring)
  let P0 : ℝ := Real.exp (lam / s_gamma) * ((s_gamma + a) / (1 - s_gamma)) * (1 / (a + lam))
  have hP0_pos : 0 < P0 :=
    mul_pos (mul_pos (Real.exp_pos _) (div_pos (add_pos hsg0 ha) (sub_pos.mpr hsg1)))
      (one_div_pos.mpr (add_pos ha hlam))
  let P := P0 ^ (m / k)
  have hP_pos : 0 < P := Real.rpow_pos_of_pos hP0_pos _
  have hlog_neg : Real.log (lam / s0) < 0 := by
    rw [Real.log_neg_iff (div_pos hlam hs0_pos)]
    exact (div_lt_one hs0_pos).mpr hlam_lt_s0
  have h_core_deriv : ∀ {f_P f_x1 f_h f_zi : ℝ → ℝ} {P' x1' h' v : ℝ},
      HasDerivAt f_P P' v → HasDerivAt f_x1 x1' v → HasDerivAt f_h h' v →
      f_P v = P → f_x1 v = x1 → f_h v = h_lam →
      f_zi = (fun t ↦ zi (f_x1 t / f_h t)) →
      HasDerivAt (fun t ↦ f_P t * f_zi t * f_x1 t * Real.exp (-f_x1 t / f_h t))
        (Real.exp (-y) * (P' * zi y * x1 + P * (z' * (1 - y) * Real.exp (-y) *
          ((x1' * h_lam - x1 * h') / h_lam ^ 2) * x1 + zi y * x1' -
          zi y * x1 * ((x1' * h_lam - x1 * h') / h_lam ^ 2)))) v := by
    intro f_P f_x1 f_h f_zi P' x1' h' v hd_P hd_x1 hd_h hPv hx1v hhv hfzi
    have hy_eq : f_x1 v / f_h v = y := by rw [hx1v, hhv]
    have hd_y : HasDerivAt (fun t ↦ f_x1 t / f_h t) ((x1' * h_lam - x1 * h') / h_lam ^ 2) v := by
      have h1 := hd_x1.fun_div hd_h (by rw [hhv]; exact hh_lam_pos.ne')
      rwa [hx1v, hhv] at h1
    have hzi_at : HasDerivAt zi (z' * (1 - y) * Real.exp (-y)) (f_x1 v / f_h v) := by
      rwa [hy_eq]
    have hd_zi : HasDerivAt f_zi
        (z' * (1 - y) * Real.exp (-y) * ((x1' * h_lam - x1 * h') / h_lam ^ 2)) v := by
      rw [hfzi]
      exact hzi_at.comp v hd_y
    have hd_exp : HasDerivAt (fun t ↦ Real.exp (-f_x1 t / f_h t))
        (-((x1' * h_lam - x1 * h') / h_lam ^ 2) * Real.exp (-y)) v := by
      have h_neg : (fun t ↦ Real.exp (-f_x1 t / f_h t)) =
          fun t ↦ Real.exp (-(f_x1 t / f_h t)) := by
        ext t; congr 1; ring
      rw [h_neg]
      have hexp_at := Real.hasDerivAt_exp (-(f_x1 v / f_h v))
      have hd := hexp_at.comp v hd_y.fun_neg
      refine hd.congr_deriv ?_
      rw [hy_eq]; ring
    have hd_prod := ((hd_P.fun_mul hd_zi).fun_mul hd_x1).fun_mul hd_exp
    refine hd_prod.congr_deriv ?_
    have h_fzi_v : f_zi v = zi y := by rw [hfzi]; dsimp only; rw [hy_eq]
    have h_neg_y : -f_x1 v / f_h v = -y := by rw [hx1v, hhv]; dsimp [y]; ring
    rw [hPv, h_fzi_v, hx1v, hhv, show -x1 / h_lam = -y by dsimp [y]; ring]
    dsimp only [y]
    ring
  refine ⟨?_, ?_⟩
  · -- Part 1: `∂(barEta)/∂a ≥ 0`
    let P_a : ℝ → ℝ := fun a' ↦
      (Real.exp (lam / s_gamma) * ((s_gamma + a') / (1 - s_gamma)) * (1 / (a' + lam))) ^ (m / k)
    have hP_a_eq : P_a a = P := rfl
    have hP_a_d : HasDerivAt P_a (P * (m / k) * (1 / (s_gamma + a) - 1 / (a + lam))) a := by
      have hev : P_a =ᶠ[𝓝 a] fun a' ↦ Real.exp ((m / k) * (lam / s_gamma + Real.log (s_gamma + a') -
          Real.log (1 - s_gamma) - Real.log (a' + lam))) := by
        filter_upwards [Ioo_mem_nhds (by linarith : (0 : ℝ) < a) (by linarith : a < a + 1)] with
          a' ha'
        have ha'0 : 0 < a' := ha'.1
        have h1 : 0 < s_gamma + a' := add_pos hsg0 ha'0
        have h2 : 0 < 1 - s_gamma := sub_pos.mpr hsg1
        have h3 : 0 < a' + lam := add_pos ha'0 hlam
        have hbase : 0 < Real.exp (lam / s_gamma) * ((s_gamma + a') / (1 - s_gamma)) *
            (1 / (a' + lam)) :=
          mul_pos (mul_pos (Real.exp_pos _) (div_pos h1 h2)) (one_div_pos.mpr h3)
        dsimp [P_a]
        rw [Real.rpow_def_of_pos hbase,
          Real.log_mul (mul_pos (Real.exp_pos _) (div_pos h1 h2)).ne' (one_div_pos.mpr h3).ne',
          Real.log_mul (Real.exp_pos _).ne' (div_pos h1 h2).ne', Real.log_exp,
          Real.log_div h1.ne' h2.ne', Real.log_div one_ne_zero h3.ne', Real.log_one]
        ring_nf
      have hd_sa : HasDerivAt (fun a' ↦ Real.log (s_gamma + a')) (1 / (s_gamma + a)) a := by
        have h_aff : HasDerivAt (fun a' ↦ s_gamma + a') 1 a :=
          ((hasDerivAt_const a s_gamma).fun_add (hasDerivAt_id' a)).congr_deriv (by ring)
        have h1 := (Real.hasDerivAt_log (add_pos hsg0 ha).ne').comp a h_aff
        simpa only [Function.comp_def, mul_one, one_div] using h1
      have hd_al : HasDerivAt (fun a' ↦ Real.log (a' + lam)) (1 / (a + lam)) a := by
        have h_aff : HasDerivAt (fun a' ↦ a' + lam) 1 a := (hasDerivAt_id' a).add_const lam
        have h1 := (Real.hasDerivAt_log (add_pos ha hlam).ne').comp a h_aff
        simpa only [Function.comp_def, mul_one, one_div] using h1
      have hd_inner : HasDerivAt (fun a' ↦ (m / k) * (lam / s_gamma + Real.log (s_gamma + a') -
          Real.log (1 - s_gamma) - Real.log (a' + lam)))
          ((m / k) * (1 / (s_gamma + a) - 1 / (a + lam))) a := by
        have h1 := ((((hasDerivAt_const a (lam / s_gamma)).fun_add hd_sa).sub_const
          (Real.log (1 - s_gamma))).fun_sub hd_al).const_mul (m / k)
        refine h1.congr_deriv ?_
        ring
      have hd_exp := ((Real.hasDerivAt_exp _).comp a hd_inner).congr_of_eventuallyEq hev
      refine hd_exp.congr_deriv ?_
      have h_eq_P : Real.exp ((m / k) * (lam / s_gamma + Real.log (s_gamma + a) -
          Real.log (1 - s_gamma) - Real.log (a + lam))) = P := by
        calc Real.exp ((m / k) * (lam / s_gamma + Real.log (s_gamma + a) -
              Real.log (1 - s_gamma) - Real.log (a + lam))) = _ := hev.eq_of_nhds.symm
          _ = P := hP_a_eq
      rw [h_eq_P]
      ring
    let x1'_a := if m < 3 / 10 then (0 : ℝ) else 1 / 5
    have hx1_d : HasDerivAt (fun a' ↦ x1Simp a' lam m a_max) x1'_a a := x1Simp_hasDerivAt_a
    have hh_d : HasDerivAt (fun a' ↦ (1 - lam) * (lam + a')) (1 - lam) a := by
      have h1 := ((hasDerivAt_const a lam).fun_add (hasDerivAt_id' a)).const_mul (1 - lam)
      refine h1.congr_deriv ?_
      ring
    have h_bar_eq : (fun a' ↦ barEta zi a' lam m k s_gamma a_max) =
        fun a' ↦ P_a a' * zi (x1Simp a' lam m a_max / ((1 - lam) * (lam + a'))) *
          x1Simp a' lam m a_max * Real.exp (-x1Simp a' lam m a_max / ((1 - lam) * (lam + a'))) :=
      rfl
    rw [h_bar_eq]
    refine ⟨_, h_core_deriv hP_a_d hx1_d hh_d hP_a_eq rfl rfl rfl, ?_⟩
    have hy'_neg : (x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2 < 0 := by
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hh_lam_pos)
      have hx1_gt_al_d : (1 / 5 : ℝ) < x1 / (a + lam) := by
        have h1 : 1 < x1 / (a + lam) := (one_lt_div (add_pos ha hlam)).mpr hx1_gt_al
        linarith
      have hx1'_le : x1'_a ≤ 1 / 5 := by dsimp [x1'_a]; split_ifs <;> norm_num
      have h1 : x1'_a * h_lam ≤ (1 / 5) * h_lam := mul_le_mul_of_nonneg_right hx1'_le hh_lam_pos.le
      have h2 : (1 / 5 : ℝ) * (a + lam) < x1 := (lt_div_iff₀ (add_pos ha hlam)).mp hx1_gt_al_d
      have h3 : h_lam = (1 - lam) * (a + lam) := by dsimp [h_lam]; ring
      have h4 : (1 / 5 : ℝ) * h_lam < x1 * (1 - lam) := by
        rw [h3]; nlinarith [show 0 < 1 - lam by linarith]
      linarith
    have h_term1 : 0 ≤ z' * (1 - y) * Real.exp (-y) *
        ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2) * x1 := by
      have h1y : 1 - y < 0 := sub_neg.mpr hy_gt1
      have h_pos1 : 0 < z' * Real.exp (-y) * x1 :=
        mul_pos (mul_pos hz'_pos (Real.exp_pos _)) hx1_pos
      have h_prod : 0 ≤ (1 - y) * ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2) :=
        mul_nonneg_of_nonpos_of_nonpos h1y.le hy'_neg.le
      calc 0 ≤ z' * Real.exp (-y) * x1 *
            ((1 - y) * ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2)) :=
            mul_nonneg h_pos1.le h_prod
        _ = z' * (1 - y) * Real.exp (-y) *
            ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2) * x1 := by ring
    have h_main_nonneg : 0 ≤ m / k * (1 / (s_gamma + a) - 1 / (a + lam)) * x1 +
        x1'_a - x1 * ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2) := by
      have h_m_le : m / k + x1'_a ≤ x1 / (a + lam) := by
        by_cases hm3 : m < 3 / 10
        · have hx1'_0 : x1'_a = 0 := by dsimp [x1'_a]; split_ifs; rfl
          rw [hx1'_0, add_zero]
          have hmk : m / k < 9 / 10 := by
            rw [div_lt_iff₀ (by linarith)]
            linarith
          have hx1_ge1 : 1 < x1 / (a + lam) := (one_lt_div (add_pos ha hlam)).mpr hx1_gt_al
          linarith
        · have hx1'_5 : x1'_a = 1 / 5 := by dsimp [x1'_a]; split_ifs; rfl
          rw [hx1'_5]
          have hs0_eq : s0 = 4 / 5 := by dsimp [s0]; split_ifs; rfl
          have h_x1_ge : 4 / 25 + m / (5 * k) ≤ x1 := by
            have h_x1_def : x1 = 1 / 5 * (4 / 5 + a) +
                m * (4 / 5 - lam * (1 - Real.log lam + Real.log (4 / 5))) := by
              dsimp [x1]; rw [x1Simp_def]; split_ifs; ring
            have h_term_c : 1 / (5 * k) ≤ 4 / 5 - lam * (1 - Real.log lam + Real.log (4 / 5)) := by
              have h_exp_inv : 4 / 5 - lam * (1 - Real.log lam + Real.log (4 / 5)) =
                  (4 / 5) * (1 - (1 + Real.log ((4 / 5) / lam)) *
                    Real.exp (-Real.log ((4 / 5) / lam))) := by
                have h_e : Real.exp (-Real.log ((4 / 5) / lam)) = lam / (4 / 5) := by
                  rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hlam), inv_div]
                rw [h_e, Real.log_div (by norm_num) hlam.ne']
                field_simp [hlam.ne']
                ring
              rw [h_exp_inv]
              have h_u_ge : 1 / k < Real.log ((4 / 5) / lam) := by
                rw [show (if m < 3 / 10 then (1 - a_max) / 2 else 4 / 5) = s0 from rfl,
                  hs0_eq] at hκlog
                have hk_pos : 0 < k := by linarith
                have h_kl : 1 < k * Real.log ((4 / 5) / lam) := by
                  have h_pos_kl : 0 < k * Real.log ((4 / 5) / lam) := by
                    rw [hs0_eq] at h_log_gt1; positivity
                  nlinarith
                exact (div_lt_iff₀' hk_pos).mpr h_kl
              have h_mono_u := monotoneOn_one_sub_one_add_mul_exp_neg
                (one_div_nonneg.mpr (by linarith only [hk_lo]))
                (le_trans (one_div_nonneg.mpr (by linarith only [hk_lo])) h_u_ge.le) h_u_ge.le
              have h_tay := taylor_four_ge_bound hk_lo hk_hi.le
              have h1 : 1 / (4 * k) ≤ 1 - (1 + 1 / k) * Real.exp (-(1 / k)) := by
                have hk_pos : 0 < k := by linarith only [hk_lo]
                have h2 := div_le_div_of_nonneg_right h_tay hk_pos.le
                rw [mul_div_cancel_left₀ _ hk_pos.ne', show 1 / 4 / k = 1 / (4 * k) by ring] at h2
                exact h2
              have h2 := mul_le_mul_of_nonneg_left (h1.trans h_mono_u)
                (by norm_num : (0 : ℝ) ≤ 4 / 5)
              have h_simp : (4 / 5 : ℝ) * (1 / (4 * k)) = 1 / (5 * k) := by ring
              linarith only [h2, h_simp]
            have h3 := mul_le_mul_of_nonneg_left h_term_c hm
            have h4 : 1 / 5 * (4 / 5 + a) ≥ 4 / 25 := by linarith only [ha]
            have h5 : m * (1 / (5 * k)) = m / (5 * k) := by ring
            linarith only [h_x1_def, h3, h4, h5]
          have h_lhs_le : (m / k + 1 / 5) * (a + lam) ≤ 4 / 25 + m / (5 * k) := by
            have h_m_al : m / k * (a + lam) ≤ m / (5 * k) := by
              have h1 := mul_le_mul_of_nonneg_left hal
                (div_nonneg hm (by linarith only [hk_lo] : 0 ≤ k))
              calc m / k * (a + lam) ≤ m / k * (1 / 5) := h1
                _ = m / (5 * k) := by ring
            have h_al5 : 1 / 5 * (a + lam) ≤ 1 / 25 := by linarith only [hal]
            linarith only [h_m_al, h_al5, show (m / k + 1 / 5) * (a + lam) =
              m / k * (a + lam) + 1 / 5 * (a + lam) by ring]
          exact (le_div_iff₀ (add_pos ha hlam)).mpr (h_lhs_le.trans h_x1_ge)
      have h_id_a : m / k * (1 / (s_gamma + a) - 1 / (a + lam)) * x1 +
          x1'_a - x1 * ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2) =
          (x1 / h_lam) * (x1 / (a + lam) - x1'_a - m / k * (1 - lam)) +
            m / k * x1 / (s_gamma + a) + x1'_a := by
        have h1 : h_lam = (1 - lam) * (a + lam) := by dsimp [h_lam]; ring
        rw [h1]
        have hal0 : (a + lam) ≠ 0 := (add_pos ha hlam).ne'
        have hl10 : (1 - lam) ≠ 0 := by linarith
        have hk0' : k ≠ 0 := by linarith
        have hsga0 : s_gamma + a ≠ 0 := (add_pos hsg0 ha).ne'
        field_simp [hal0, hl10, hk0', hsga0]
        ring
      rw [h_id_a]
      have h_brack : 0 ≤ x1 / (a + lam) - x1'_a - m / k * (1 - lam) := by
        have hmk_le : m / k * (1 - lam) ≤ m / k :=
          mul_le_of_le_one_right (div_nonneg hm (by linarith)) (by linarith)
        linarith
      have h_t1 : 0 ≤ (x1 / h_lam) * (x1 / (a + lam) - x1'_a - m / k * (1 - lam)) :=
        mul_nonneg (div_pos hx1_pos hh_lam_pos).le h_brack
      have h_t2 : 0 ≤ m / k * x1 / (s_gamma + a) :=
        div_nonneg (mul_nonneg (div_nonneg hm (by linarith)) hx1_pos.le) (add_pos hsg0 ha).le
      have h_t3 : 0 ≤ x1'_a := by dsimp [x1'_a]; split_ifs <;> norm_num
      linarith
    have h_inner_nonneg : 0 ≤ P * (m / k) * (1 / (s_gamma + a) - 1 / (a + lam)) * zi y * x1 +
        P * (z' * (1 - y) * Real.exp (-y) * ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2) *
          x1 + zi y * x1'_a - zi y * x1 * ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2)) := by
      have h_eq : P * (m / k) * (1 / (s_gamma + a) - 1 / (a + lam)) * zi y * x1 +
          P * (z' * (1 - y) * Real.exp (-y) * ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2) *
            x1 + zi y * x1'_a - zi y * x1 * ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2)) =
          P * (z' * (1 - y) * Real.exp (-y) * ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2) *
            x1 + zi y * (m / k * (1 / (s_gamma + a) - 1 / (a + lam)) * x1 + x1'_a -
            x1 * ((x1'_a * h_lam - x1 * (1 - lam)) / h_lam ^ 2))) := by ring
      rw [h_eq]
      exact mul_nonneg hP_pos.le (add_nonneg h_term1 (mul_nonneg hz_val_pos.le h_main_nonneg))
    exact mul_nonneg (Real.exp_pos _).le h_inner_nonneg
  · -- Part 2: `∂(barEta)/∂λ ≥ 0`
    let P_l : ℝ → ℝ := fun l ↦
      (Real.exp (l / s_gamma) * ((s_gamma + a) / (1 - s_gamma)) * (1 / (a + l))) ^ (m / k)
    have hP_l_eq : P_l lam = P := rfl
    have hP_l_d : HasDerivAt P_l (P * (m / k) * (1 / s_gamma - 1 / (a + lam))) lam := by
      have hev : P_l =ᶠ[𝓝 lam] fun l ↦ Real.exp ((m / k) * (l / s_gamma + Real.log (s_gamma + a) -
          Real.log (1 - s_gamma) - Real.log (a + l))) := by
        filter_upwards [Ioo_mem_nhds hlam (by linarith : lam < lam + 1)] with l hl'
        have hl0 : 0 < l := hl'.1
        have h1 : 0 < s_gamma + a := add_pos hsg0 ha
        have h2 : 0 < 1 - s_gamma := sub_pos.mpr hsg1
        have h3 : 0 < a + l := add_pos ha hl0
        have hbase : 0 < Real.exp (l / s_gamma) * ((s_gamma + a) / (1 - s_gamma)) *
            (1 / (a + l)) :=
          mul_pos (mul_pos (Real.exp_pos _) (div_pos h1 h2)) (one_div_pos.mpr h3)
        dsimp [P_l]
        rw [Real.rpow_def_of_pos hbase,
          Real.log_mul (mul_pos (Real.exp_pos _) (div_pos h1 h2)).ne' (one_div_pos.mpr h3).ne',
          Real.log_mul (Real.exp_pos _).ne' (div_pos h1 h2).ne', Real.log_exp,
          Real.log_div h1.ne' h2.ne', Real.log_div one_ne_zero h3.ne', Real.log_one]
        ring_nf
      have hd_l : HasDerivAt (fun l ↦ l / s_gamma) (1 / s_gamma) lam := by
        simpa using (hasDerivAt_id' lam).div_const s_gamma
      have hd_al : HasDerivAt (fun l ↦ Real.log (a + l)) (1 / (a + lam)) lam := by
        have h_aff : HasDerivAt (fun l ↦ a + l) 1 lam :=
          ((hasDerivAt_const lam a).fun_add (hasDerivAt_id' lam)).congr_deriv (by ring)
        have h1 := (Real.hasDerivAt_log (add_pos ha hlam).ne').comp lam h_aff
        simpa only [Function.comp_def, mul_one, one_div] using h1
      have hd_inner : HasDerivAt (fun l ↦ (m / k) * (l / s_gamma + Real.log (s_gamma + a) -
          Real.log (1 - s_gamma) - Real.log (a + l)))
          ((m / k) * (1 / s_gamma - 1 / (a + lam))) lam := by
        have h1 := (((hd_l.add_const (Real.log (s_gamma + a))).sub_const
          (Real.log (1 - s_gamma))).fun_sub hd_al).const_mul (m / k)
        refine h1.congr_deriv ?_
        ring
      have hd_exp := ((Real.hasDerivAt_exp _).comp lam hd_inner).congr_of_eventuallyEq hev
      refine hd_exp.congr_deriv ?_
      have h_eq_P : Real.exp ((m / k) * (lam / s_gamma + Real.log (s_gamma + a) -
          Real.log (1 - s_gamma) - Real.log (a + lam))) = P := by
        calc Real.exp ((m / k) * (lam / s_gamma + Real.log (s_gamma + a) -
              Real.log (1 - s_gamma) - Real.log (a + lam))) = _ := hev.eq_of_nhds.symm
          _ = P := hP_l_eq
      rw [h_eq_P]
      ring
    let x1'_l := m * Real.log (lam / s0)
    have hx1_d : HasDerivAt (fun l ↦ x1Simp a l m a_max) x1'_l lam :=
      x1Simp_hasDerivAt_lam hlam ha_max
    have hh_d : HasDerivAt (fun l ↦ (1 - l) * (l + a)) (1 - a - 2 * lam) lam := by
      have h1 := ((hasDerivAt_const lam (1 : ℝ)).fun_sub (hasDerivAt_id' lam)).fun_mul
        ((hasDerivAt_id' lam).add_const a)
      refine h1.congr_deriv ?_
      ring
    have h_bar_eq : (fun l ↦ barEta zi a l m k s_gamma a_max) =
        fun l ↦ P_l l * zi (x1Simp a l m a_max / ((1 - l) * (l + a))) *
          x1Simp a l m a_max * Real.exp (-x1Simp a l m a_max / ((1 - l) * (l + a))) :=
      rfl
    rw [h_bar_eq]
    refine ⟨_, h_core_deriv hP_l_d hx1_d hh_d hP_l_eq rfl rfl rfl, ?_⟩
    have hh'_pos : 0 < 1 - a - 2 * lam := by linarith
    have hx1'_nonpos : x1'_l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm hlog_neg.le
    have hy'_neg : (x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2 < 0 := by
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hh_lam_pos)
      have h1 : x1'_l * h_lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx1'_nonpos hh_lam_pos.le
      have h2 : 0 < x1 * (1 - a - 2 * lam) := mul_pos hx1_pos hh'_pos
      linarith
    have h_term1 : 0 ≤ z' * (1 - y) * Real.exp (-y) *
        ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2) * x1 := by
      have h1y : 1 - y < 0 := sub_neg.mpr hy_gt1
      have h_pos1 : 0 < z' * Real.exp (-y) * x1 :=
        mul_pos (mul_pos hz'_pos (Real.exp_pos _)) hx1_pos
      have h_prod : 0 ≤ (1 - y) * ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2) :=
        mul_nonneg_of_nonpos_of_nonpos h1y.le hy'_neg.le
      calc 0 ≤ z' * Real.exp (-y) * x1 *
            ((1 - y) * ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2)) :=
            mul_nonneg h_pos1.le h_prod
        _ = z' * (1 - y) * Real.exp (-y) *
            ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2) * x1 := by ring
    have h_main_nonneg : 0 ≤ m / k * (1 / s_gamma - 1 / (a + lam)) * x1 + x1'_l -
        x1 * ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2) := by
      have h_split : m / k * (1 / s_gamma - 1 / (a + lam)) * x1 + x1'_l -
          x1 * ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2) =
          m * ((y - 1) * Real.log (s0 / lam) - x1 / (k * (a + lam))) +
            m * (x1 / (k * s_gamma)) + x1 ^ 2 * (1 - a - 2 * lam) / h_lam ^ 2 := by
        have h_log_inv : Real.log (lam / s0) = -Real.log (s0 / lam) := by
          rw [Real.log_div hlam.ne' hs0_pos.ne', Real.log_div hs0_pos.ne' hlam.ne']; ring
        dsimp [x1'_l, y]
        rw [h_log_inv]
        have h_den_ne : k * s_gamma * (a + lam) * h_lam ^ 2 ≠ 0 := by positivity
        refine mul_right_cancel₀ h_den_ne ?_
        have hk0 : k ≠ 0 := by linarith
        have hs0 : s_gamma ≠ 0 := hsg0.ne'
        have hal0 : a + lam ≠ 0 := (add_pos ha hlam).ne'
        have hh0 : h_lam ≠ 0 := hh_lam_pos.ne'
        field_simp [hk0, hs0, hal0, hh0]
        ring
      rw [h_split]
      have h_brack : 0 ≤ (y - 1) * Real.log (s0 / lam) - x1 / (k * (a + lam)) := by
        have hy_gt_al : x1 / (a + lam) < y := by
          dsimp [y, h_lam]
          exact div_lt_div_of_pos_left hx1_pos hh_lam_pos hh_lam_lt
        have h_k_bound : x1 / (k * (a + lam)) ≤
            (1 - κ) * (x1 / (a + lam)) * Real.log (s0 / lam) := by
          have h1 := mul_le_mul_of_nonneg_left hκlog (div_nonneg hx1_pos.le
            (mul_pos (by linarith : 0 < k) (add_pos ha hlam)).le)
          have h_eq2 : x1 / (k * (a + lam)) * ((1 - κ) * k * Real.log (s0 / lam)) =
              (1 - κ) * (x1 / (a + lam)) * Real.log (s0 / lam) := by
            field_simp [(by linarith : k ≠ 0), (add_pos ha hlam).ne']
          linarith
        have h_κ_bound : 1 ≤ κ * y := by
          dsimp [y]
          rw [← mul_div_assoc, le_div_iff₀ hh_lam_pos, one_mul]
          exact hh_lam_lt.le.trans hκx
        have h_xy_le : x1 / (a + lam) ≤ y := hy_gt_al.le
        have h_prod1 : (1 - κ) * (x1 / (a + lam)) * Real.log (s0 / lam) ≤
            (1 - κ) * y * Real.log (s0 / lam) := by
          have h1 := mul_le_mul_of_nonneg_left h_xy_le (sub_nonneg.mpr hκ1.le)
          exact mul_le_mul_of_nonneg_right h1 (by linarith)
        have h_prod2 : (1 - κ) * y * Real.log (s0 / lam) ≤ (y - 1) * Real.log (s0 / lam) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          linarith
        exact sub_nonneg.mpr (h_k_bound.trans (h_prod1.trans h_prod2))
      have h_t1 : 0 ≤ m * ((y - 1) * Real.log (s0 / lam) - x1 / (k * (a + lam))) :=
        mul_nonneg hm h_brack
      have h_t2 : 0 ≤ m * (x1 / (k * s_gamma)) :=
        mul_nonneg hm (div_nonneg hx1_pos.le (mul_pos (by linarith) hsg0).le)
      have h_t3 : 0 ≤ x1 ^ 2 * (1 - a - 2 * lam) / h_lam ^ 2 :=
        div_nonneg (mul_nonneg (sq_nonneg x1) hh'_pos.le) (sq_nonneg h_lam)
      linarith
    have h_inner_nonneg : 0 ≤ P * (m / k) * (1 / s_gamma - 1 / (a + lam)) * zi y * x1 +
        P * (z' * (1 - y) * Real.exp (-y) *
          ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2) * x1 + zi y * x1'_l -
          zi y * x1 * ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2)) := by
      have h_eq : P * (m / k) * (1 / s_gamma - 1 / (a + lam)) * zi y * x1 +
          P * (z' * (1 - y) * Real.exp (-y) *
            ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2) * x1 + zi y * x1'_l -
            zi y * x1 * ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2)) =
          P * (z' * (1 - y) * Real.exp (-y) *
            ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2) * x1 +
            zi y * (m / k * (1 / s_gamma - 1 / (a + lam)) * x1 + x1'_l -
              x1 * ((x1'_l * h_lam - x1 * (1 - a - 2 * lam)) / h_lam ^ 2))) := by ring
      rw [h_eq]
      exact mul_nonneg hP_pos.le (add_nonneg h_term1 (mul_nonneg hz_val_pos.le h_main_nonneg))
    exact mul_nonneg (Real.exp_pos _).le h_inner_nonneg

/-- **Lemma 4.7 (`le:lemma19`)**: for `i = 0, 2` (`lvRatioApprox₀` and `lvRatioApprox₂`),
under `k ∈ [1/3, 1)`, `s_γ ∈ (0, 1)`, `a + λ ≤ 0.2`, `a_max < 1`, `m ≥ 0`, and
`∃ κ ∈ (0, 1), κ \tilde x_1 ≥ a + λ ∧ (1 - κ) k ln(s₀ / λ) ≥ 1`, both partial derivatives
`∂\bar\eta / ∂a` and `∂\bar\eta / ∂λ` exist and are nonnegative. -/
theorem lemma4_7_barEta_mono {a lam m k s_gamma a_max : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hal : a + lam ≤ 1 / 5) (hm : 0 ≤ m)
    (hk_lo : 1 / 3 ≤ k) (hk_hi : k < 1) (hsg0 : 0 < s_gamma) (hsg1 : s_gamma < 1)
    (ha_max : a_max < 1)
    (hκ : ∃ κ ∈ Ioo (0 : ℝ) 1,
      a + lam ≤ κ * x1Simp a lam m a_max ∧
      1 ≤ (1 - κ) * k * Real.log ((if m < 3 / 10 then (1 - a_max) / 2 else 4 / 5) / lam)) :
    ((∃ da, HasDerivAt (fun a' ↦ barEta Real.lvRatioApprox₀ a' lam m k s_gamma a_max) da a ∧
        0 ≤ da) ∧
     (∃ dl, HasDerivAt (fun l ↦ barEta Real.lvRatioApprox₀ a l m k s_gamma a_max) dl lam ∧
        0 ≤ dl)) ∧
    ((∃ da, HasDerivAt (fun a' ↦ barEta Real.lvRatioApprox₂ a' lam m k s_gamma a_max) da a ∧
        0 ≤ da) ∧
     (∃ dl, HasDerivAt (fun l ↦ barEta Real.lvRatioApprox₂ a l m k s_gamma a_max) dl lam ∧
        0 ≤ dl)) := by
  obtain ⟨κ, ⟨hκ0, hκ1⟩, hκx, hκlog⟩ := hκ
  have hz0_eq : ∀ y, 1 < y → Real.lvRatioApprox₀ y = z0OfY (y * Real.exp (-y)) :=
    fun y hy ↦ (z0Fn_spec hy).1
  have hz0_ev : ∀ y, 1 < y → ∀ᶠ u in 𝓝 y, Real.lvRatioApprox₀ u = z0OfY (u * Real.exp (-u)) :=
    fun y hy ↦ eventually_of_mem (Ioi_mem_nhds hy) fun u hu ↦ (z0Fn_spec hu).1
  have hz0_pos : ∀ y, 1 < y → 0 < z0OfY (y * Real.exp (-y)) := fun y hy ↦ (z0Fn_spec hy).2.1
  have hz0_d : ∀ y, 1 < y → ∃ z', HasDerivAt z0OfY z' (y * Real.exp (-y)) ∧ 0 < z' :=
    fun y hy ↦ (z0Fn_spec hy).2.2
  have hz2_eq : ∀ y, 1 < y → Real.lvRatioApprox₂ y = z2OfY (y * Real.exp (-y)) :=
    fun y hy ↦ (z2Fn_spec hy).1
  have hz2_ev : ∀ y, 1 < y → ∀ᶠ u in 𝓝 y, Real.lvRatioApprox₂ u = z2OfY (u * Real.exp (-u)) :=
    fun y hy ↦ eventually_of_mem (Ioi_mem_nhds hy) fun u hu ↦ (z2Fn_spec hu).1
  have hz2_pos : ∀ y, 1 < y → 0 < z2OfY (y * Real.exp (-y)) := fun y hy ↦ (z2Fn_spec hy).2.1
  have hz2_d : ∀ y, 1 < y → ∃ z', HasDerivAt z2OfY z' (y * Real.exp (-y)) ∧ 0 < z' :=
    fun y hy ↦ (z2Fn_spec hy).2.2
  exact ⟨barEta_derivs_of_zFn Real.lvRatioApprox₀ z0OfY ha hlam hal hm hk_lo hk_hi hsg0 hsg1
      ha_max hκ0 hκ1 hκx hκlog hz0_eq hz0_ev hz0_pos hz0_d,
    barEta_derivs_of_zFn Real.lvRatioApprox₂ z2OfY ha hlam hal hm hk_lo hk_hi hsg0 hsg1
      ha_max hκ0 hκ1 hκx hκlog hz2_eq hz2_ev hz2_pos hz2_d⟩

/-- Box monotonicity of `barEta lvRatioApprox₂` on any parameter rectangle `[a₀, a₁] × [λ₀, λ₁]`
satisfying the hypotheses of `Lemma 4.7` (`le:lemma19`) pointwise. -/
theorem barEta_mono_box {a₀ a₁ lam₀ lam₁ m k s_gamma a_max : ℝ}
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ ≤ a₁) (hl₀ : 0 < lam₀) (hl₀₁ : lam₀ ≤ lam₁)
    (hal : a₁ + lam₁ ≤ 1 / 5) (hm : 0 ≤ m)
    (hk_lo : 1 / 3 ≤ k) (hk_hi : k < 1) (hsg0 : 0 < s_gamma) (hsg1 : s_gamma < 1)
    (ha_max : a_max < 1)
    (hκ_box : ∀ a' ∈ Icc a₀ a₁, ∀ l' ∈ Icc lam₀ lam₁, ∃ κ ∈ Ioo (0 : ℝ) 1,
      a' + l' ≤ κ * x1Simp a' l' m a_max ∧
      1 ≤ (1 - κ) * k * Real.log ((if m < 3 / 10 then (1 - a_max) / 2 else 4 / 5) / l')) :
    barEta Real.lvRatioApprox₂ a₀ lam₀ m k s_gamma a_max ≤
      barEta Real.lvRatioApprox₂ a₁ lam₁ m k s_gamma a_max := by
  have hmono_a : MonotoneOn (fun a' ↦ barEta Real.lvRatioApprox₂ a' lam₀ m k s_gamma a_max)
      (Icc a₀ a₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a₀ a₁) ?_ ?_ ?_
    · intro a' ha'
      obtain ⟨_, ⟨da, hda, _⟩, _⟩ :=
        lemma4_7_barEta_mono (ha₀.trans_le ha'.1) hl₀ (by linarith [ha'.2]) hm hk_lo hk_hi
          hsg0 hsg1 ha_max (hκ_box a' ha' lam₀ (left_mem_Icc.mpr hl₀₁))
      exact hda.continuousAt.continuousWithinAt
    · intro a' ha'
      rw [interior_Icc] at ha'
      have ha'_cc := Ioo_subset_Icc_self ha'
      obtain ⟨_, ⟨da, hda, _⟩, _⟩ :=
        lemma4_7_barEta_mono (ha₀.trans_le ha'_cc.1) hl₀ (by linarith [ha'_cc.2]) hm hk_lo hk_hi
          hsg0 hsg1 ha_max (hκ_box a' ha'_cc lam₀ (left_mem_Icc.mpr hl₀₁))
      exact hda.differentiableAt.differentiableWithinAt
    · intro a' ha'
      rw [interior_Icc] at ha'
      have ha'_cc := Ioo_subset_Icc_self ha'
      obtain ⟨_, ⟨da, hda, hda_nn⟩, _⟩ :=
        lemma4_7_barEta_mono (ha₀.trans_le ha'_cc.1) hl₀ (by linarith [ha'_cc.2]) hm hk_lo hk_hi
          hsg0 hsg1 ha_max (hκ_box a' ha'_cc lam₀ (left_mem_Icc.mpr hl₀₁))
      rw [hda.deriv]
      exact hda_nn
  have hmono_l : MonotoneOn (fun l' ↦ barEta Real.lvRatioApprox₂ a₁ l' m k s_gamma a_max)
      (Icc lam₀ lam₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc lam₀ lam₁) ?_ ?_ ?_
    · intro l' hl'
      obtain ⟨_, _, ⟨dl, hdl, _⟩⟩ :=
        lemma4_7_barEta_mono (ha₀.trans_le ha₀₁) (hl₀.trans_le hl'.1) (by linarith [hl'.2]) hm
          hk_lo hk_hi hsg0 hsg1 ha_max (hκ_box a₁ (right_mem_Icc.mpr ha₀₁) l' hl')
      exact hdl.continuousAt.continuousWithinAt
    · intro l' hl'
      rw [interior_Icc] at hl'
      have hl'_cc := Ioo_subset_Icc_self hl'
      obtain ⟨_, _, ⟨dl, hdl, _⟩⟩ :=
        lemma4_7_barEta_mono (ha₀.trans_le ha₀₁) (hl₀.trans_le hl'_cc.1) (by linarith [hl'_cc.2])
          hm hk_lo hk_hi hsg0 hsg1 ha_max (hκ_box a₁ (right_mem_Icc.mpr ha₀₁) l' hl'_cc)
      exact hdl.differentiableAt.differentiableWithinAt
    · intro l' hl'
      rw [interior_Icc] at hl'
      have hl'_cc := Ioo_subset_Icc_self hl'
      obtain ⟨_, _, ⟨dl, hdl, hdl_nn⟩⟩ :=
        lemma4_7_barEta_mono (ha₀.trans_le ha₀₁) (hl₀.trans_le hl'_cc.1) (by linarith [hl'_cc.2])
          hm hk_lo hk_hi hsg0 hsg1 ha_max (hκ_box a₁ (right_mem_Icc.mpr ha₀₁) l' hl'_cc)
      rw [hdl.deriv]
      exact hdl_nn
  have h1 := hmono_a (left_mem_Icc.mpr ha₀₁) (right_mem_Icc.mpr ha₀₁) ha₀₁
  have h2 := hmono_l (left_mem_Icc.mpr hl₀₁) (right_mem_Icc.mpr hl₀₁) hl₀₁
  exact h1.trans h2

/-- Comparing `etaParam k s_gamma (xminUpper p.lam u)` against `barEta lvRatioApprox₂` when
`h(λ) < x1Simp ≤ u`. -/
theorem etaParam_le_barEta (p : Params) {k s_gamma a_max u : ℝ}
    (hs_g0 : 0 < s_gamma) (hs_g1 : s_gamma < 1)
    (hx_gt : p.h p.lam < x1Simp p.a p.lam p.m a_max)
    (hx_le : x1Simp p.a p.lam p.m a_max ≤ u) :
    p.etaParam k s_gamma (p.xminUpper p.lam u) ≤
      barEta Real.lvRatioApprox₂ p.a p.lam p.m k s_gamma a_max := by
  rw [etaParam_def, barEta_def]
  have hP_pos : 0 < (Real.exp (p.lam / s_gamma) * ((s_gamma + p.a) / (1 - s_gamma)) *
      (1 / (p.a + p.lam))) ^ (p.m / k) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos (Real.exp_pos _)
      (div_pos (add_pos hs_g0 p.ha) (sub_pos.mpr hs_g1)))
      (one_div_pos.mpr (add_pos p.ha p.hlam))) _
  have h_xmin_le := p.xminUpper_strictAnti.antitoneOn hx_gt (hx_gt.trans_le hx_le) hx_le
  rw [xminUpper_def, xminUpper_def] at h_xmin_le
  have h_hlam : (1 - p.lam) * (p.lam + p.a) = p.h p.lam := p.h_apply p.lam |>.symm
  dsimp only
  rw [h_hlam]
  have h1 : Real.lvRatioApprox₂ (u / p.h p.lam) * (u * Real.exp (-u / p.h p.lam)) ≤
      Real.lvRatioApprox₂ (x1Simp p.a p.lam p.m a_max / p.h p.lam) *
        (x1Simp p.a p.lam p.m a_max * Real.exp (-x1Simp p.a p.lam p.m a_max / p.h p.lam)) :=
    h_xmin_le
  calc (Real.exp (p.lam / s_gamma) * ((s_gamma + p.a) / (1 - s_gamma)) *
        (1 / (p.a + p.lam))) ^ (p.m / k) *
        (Real.lvRatioApprox₂ (u / p.h p.lam) * (u * Real.exp (-u / p.h p.lam)))
      ≤ (Real.exp (p.lam / s_gamma) * ((s_gamma + p.a) / (1 - s_gamma)) *
          (1 / (p.a + p.lam))) ^ (p.m / k) *
          (Real.lvRatioApprox₂ (x1Simp p.a p.lam p.m a_max / p.h p.lam) *
            (x1Simp p.a p.lam p.m a_max *
              Real.exp (-x1Simp p.a p.lam p.m a_max / p.h p.lam))) :=
        mul_le_mul_of_nonneg_left h1 hP_pos.le
    _ = (Real.exp (p.lam / s_gamma) * ((s_gamma + p.a) / (1 - s_gamma)) *
          (1 / (p.a + p.lam))) ^ (p.m / k) *
          Real.lvRatioApprox₂ (x1Simp p.a p.lam p.m a_max / p.h p.lam) *
          x1Simp p.a p.lam p.m a_max *
          Real.exp (-x1Simp p.a p.lam p.m a_max / p.h p.lam) := by ring

end Params

end Papers.arxiv_2311_16735
