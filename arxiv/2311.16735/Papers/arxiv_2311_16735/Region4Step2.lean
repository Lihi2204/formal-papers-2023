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

public import Papers.arxiv_2311_16735.Region1

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Region 4 Exit Estimate: Lemma 4.2 (`le:step2`)

Formalizes **Lemma 4.2 (`le:step2`)** of Lundström–Söderbacka (`arXiv:2311.16735v1`), giving both
finite-time intersection with the isocline `x = h(s)` (`exists_crossing_lemma4_2_step2`) and the
explicit lower bound on `s₄` (`lemma4_2_step2`) for any positive trajectory starting at
`(s_γ, x_γ)` with `0 < M ≤ s_γ < 1` and `0 < x_γ < M (1 - s_γ)` (without requiring `s_γ ≥ λ`),
via the explicit Lyapunov barrier `W₁(s, x) = (s - 1 + x / (m + M)) x^(M / m)`.

## Main declarations

* `Papers.«arxiv-2311.16735».Params.lemma4_2_step2` (`le:step2`, interval crossing bound)
* `Papers.«arxiv-2311.16735».Params.exists_crossing_lemma4_2_step2` (`le:step2`, crossing existence
  and exit bound on `[t_γ, ∞)`)

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 4 ("Estimates in Region 4", lines 1637–1720): Lemma 4.2 (`le:step2`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2311_16735

namespace Params

/-- **Lemma 4.2 (`le:step2`, interval crossing bound)**: suppose `0 < M ≤ s_γ < 1` (without
requiring `s_γ ≥ λ`) and `0 < x_γ < M (1 - s_γ)`. Any positive solution `γ` of system `(*)` on
`[t_γ, t₄]` starting at `(s_γ, x_γ)`, remaining strictly below the prey isocline `x < h(s)` on
`(t_γ, t₄)`, and intersecting `x = h(s)` at `t₄` satisfies `s₄ < 1` and
`s₄ > 1 - ( (-d)^m x_γ^M (m + M)^m / (M^M m^m) )^(1 / (M + m))`,
where `d = s_γ + x_γ / (m + M) - 1`. -/
theorem lemma4_2_step2 (p : Params) {γ : ℝ → ℝ × ℝ} {t_gamma t₄ M s_gamma x_gamma : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t_gamma t₄)) (ht : t_gamma < t₄)
    (hsg_lt1 : s_gamma < 1)
    (hM_pos : 0 < M) (hM_le : M ≤ s_gamma)
    (hx_pos : 0 < x_gamma) (hx_lt : x_gamma < M * (1 - s_gamma))
    (hinit : γ t_gamma = (s_gamma, x_gamma))
    (hx₄ : (γ t₄).2 = p.h (γ t₄).1)
    (hx_lt_h : ∀ t ∈ Ioo t_gamma t₄, (γ t).2 < p.h (γ t).1) :
    1 - ((-(s_gamma + x_gamma / (p.m + M) - 1)) ^ p.m * x_gamma ^ M * (p.m + M) ^ p.m /
      (M ^ M * p.m ^ p.m)) ^ (1 / (M + p.m)) < (γ t₄).1 := by
  have hs₄_lt1 : (γ t₄).1 < 1 := by
    have hs₄_pos : 0 < (γ t₄).1 := hγ.s_pos (right_mem_Icc.mpr ht.le)
    have hx₄_pos : 0 < (γ t₄).2 := hγ.x_pos (right_mem_Icc.mpr ht.le)
    rw [hx₄, h_apply] at hx₄_pos
    nlinarith [p.ha]
  have hs_mono : StrictMonoOn (fun t ↦ (γ t).1) (Icc t_gamma t₄) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t_gamma t₄)
      (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hγ.hasDerivAt_s (Ioo_subset_Icc_self hr)).deriv]
    exact mul_pos (sub_pos.mpr (hx_lt_h r hr)) (hγ.s_pos (Ioo_subset_Icc_self hr))
  have hsg_lt_s4 : s_gamma < (γ t₄).1 := by
    have h1 := hs_mono (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
    simpa [hinit] using h1
  let g : ℝ → ℝ := fun t ↦ (γ t).2 - M * (1 - (γ t).1)
  have hg_cont : ContinuousOn g (Icc t_gamma t₄) :=
    (continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)).sub
      (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _))))
  have hga : g t_gamma < 0 := by dsimp [g]; rw [hinit]; linarith
  have hgb : 0 < g t₄ := by
    dsimp [g]; rw [hx₄, h_apply]
    have hs_diff : 0 < 1 - (γ t₄).1 := sub_pos.mpr hs₄_lt1
    have hM_lt : M < (γ t₄).1 + p.a := by linarith [p.ha]
    nlinarith
  obtain ⟨t_star, hts_mem, hts_zero, hts_neg⟩ :=
    exists_first_zero_of_lt_of_ge ht.le hg_cont hga hgb.le
  have hts_lt4 : t_star < t₄ := lt_of_le_of_ne hts_mem.2 fun h4 ↦ by
    rw [h4] at hts_zero; linarith
  have hs_star_gt : s_gamma < (γ t_star).1 := by
    have h1 := hs_mono (left_mem_Icc.mpr ht.le) (Ioc_subset_Icc_self hts_mem) hts_mem.1
    simpa [hinit] using h1
  have hs_star_lt4 : (γ t_star).1 < (γ t₄).1 :=
    hs_mono (Ioc_subset_Icc_self hts_mem) (right_mem_Icc.mpr ht.le) hts_lt4
  have hs_star_lt1 : (γ t_star).1 < 1 := hs_star_lt4.trans hs₄_lt1
  have hM_lt_s : ∀ t ∈ Ioo t_gamma t_star, M < (γ t).1 ∧ (γ t).1 < 1 := fun t htm ↦ by
    have ht_mem : t ∈ Icc t_gamma t₄ := ⟨htm.1.le, htm.2.le.trans hts_mem.2⟩
    have h1 := hs_mono (left_mem_Icc.mpr ht.le) ht_mem htm.1
    have h2 := hs_mono ht_mem (Ioc_subset_Icc_self hts_mem) htm.2
    dsimp only at h1 h2; rw [hinit] at h1
    exact ⟨hM_le.trans_lt h1, h2.trans hs_star_lt1⟩
  let W : ℝ → ℝ := fun t ↦
    ((γ t).1 - 1 + (γ t).2 / (p.m + M)) * (γ t).2 ^ (M / p.m)
  have hmM_pos : 0 < p.m + M := add_pos p.hm hM_pos
  have hW_deriv : ∀ t ∈ Icc t_gamma t_star,
      HasDerivAt W ((γ t).2 ^ (M / p.m) *
        ((γ t).1 * (p.h (γ t).1 - (γ t).2) -
          ((γ t).1 - p.lam) * (M * (1 - (γ t).1) - (γ t).2))) t := fun t htm ↦ by
    have ht_Icc : t ∈ Icc t_gamma t₄ := ⟨htm.1, htm.2.trans hts_mem.2⟩
    have hx_t : 0 < (γ t).2 := hγ.x_pos ht_Icc
    have hds := hγ.hasDerivAt_s ht_Icc
    have hdx := hγ.hasDerivAt_x ht_Icc
    have hd1 : HasDerivAt (fun r ↦ (γ r).1 - 1 + (γ r).2 / (p.m + M))
        ((p.h (γ t).1 - (γ t).2) * (γ t).1 +
          p.m * ((γ t).1 - p.lam) * (γ t).2 / (p.m + M)) t :=
      (hds.sub_const 1).add (hdx.div_const (p.m + M))
    have hd_rpow : HasDerivAt (fun r ↦ (γ r).2 ^ (M / p.m))
        ((M / p.m) * (γ t).2 ^ (M / p.m - 1) * (p.m * ((γ t).1 - p.lam) * (γ t).2)) t :=
      ((hdx.rpow_const (Or.inl hx_t.ne'))).congr_deriv (by ring)
    have hrpow_id : (γ t).2 ^ (M / p.m - 1) * (γ t).2 = (γ t).2 ^ (M / p.m) := by
      rw [← Real.rpow_add_one hx_t.ne']
      congr 1; ring
    refine (hd1.mul hd_rpow).congr_deriv ?_
    have hm0 : p.m ≠ 0 := p.hm.ne'
    have hmM0 : p.m + M ≠ 0 := hmM_pos.ne'
    calc ((p.h (γ t).1 - (γ t).2) * (γ t).1 + p.m * ((γ t).1 - p.lam) * (γ t).2 / (p.m + M)) *
            (γ t).2 ^ (M / p.m) +
          ((γ t).1 - 1 + (γ t).2 / (p.m + M)) *
            ((M / p.m) * (γ t).2 ^ (M / p.m - 1) * (p.m * ((γ t).1 - p.lam) * (γ t).2))
        = ((p.h (γ t).1 - (γ t).2) * (γ t).1 + p.m * ((γ t).1 - p.lam) * (γ t).2 / (p.m + M)) *
            (γ t).2 ^ (M / p.m) +
          ((γ t).1 - 1 + (γ t).2 / (p.m + M)) *
            ((M / p.m) * p.m * ((γ t).1 - p.lam) *
              ((γ t).2 ^ (M / p.m - 1) * (γ t).2)) := by ring
      _ = ((p.h (γ t).1 - (γ t).2) * (γ t).1 + p.m * ((γ t).1 - p.lam) * (γ t).2 / (p.m + M)) *
            (γ t).2 ^ (M / p.m) +
          ((γ t).1 - 1 + (γ t).2 / (p.m + M)) *
            ((M / p.m) * p.m * ((γ t).1 - p.lam) * (γ t).2 ^ (M / p.m)) := by rw [hrpow_id]
      _ = (γ t).2 ^ (M / p.m) *
            ((γ t).1 * (p.h (γ t).1 - (γ t).2) -
              ((γ t).1 - p.lam) * (M * (1 - (γ t).1) - (γ t).2)) := by
          field_simp [hm0, hmM0]; ring
  have hW_mono : StrictMonoOn W (Icc t_gamma t_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t_gamma t_star)
      (fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_Icc := Ioo_subset_Icc_self ht
    rw [(hW_deriv t ht_Icc).deriv]
    have hx_t : 0 < (γ t).2 := hγ.x_pos ⟨ht_Icc.1, ht_Icc.2.trans hts_mem.2⟩
    have hrp_pos : 0 < (γ t).2 ^ (M / p.m) := Real.rpow_pos_of_pos hx_t _
    obtain ⟨hs_gtM, hs_lt1⟩ := hM_lt_s t ht
    have hg_neg : 0 < M * (1 - (γ t).1) - (γ t).2 := by
      have := hts_neg t ⟨ht.1.le, ht.2⟩
      dsimp [g] at this; linarith
    have hM_lt_h : M * (1 - (γ t).1) < p.h (γ t).1 := by
      rw [h_apply]
      have h1 : 0 < 1 - (γ t).1 := sub_pos.mpr hs_lt1
      have h2 : M < (γ t).1 + p.a := by linarith [p.ha]
      nlinarith
    have h_diff_pos : 0 < (γ t).1 * (p.h (γ t).1 - (γ t).2) -
        ((γ t).1 - p.lam) * (M * (1 - (γ t).1) - (γ t).2) := by
      rcases le_or_gt ((γ t).1 - p.lam) 0 with hle | hgt
      · have h1 : ((γ t).1 - p.lam) * (M * (1 - (γ t).1) - (γ t).2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle hg_neg.le
        have h2 : 0 < (γ t).1 * (p.h (γ t).1 - (γ t).2) :=
          mul_pos (hM_pos.trans hs_gtM) (by linarith)
        linarith
      · have h1 : ((γ t).1 - p.lam) * (M * (1 - (γ t).1) - (γ t).2) <
            (γ t).1 * (M * (1 - (γ t).1) - (γ t).2) :=
          mul_lt_mul_of_pos_right (by linarith [p.hlam]) hg_neg
        have h2 : (γ t).1 * (M * (1 - (γ t).1) - (γ t).2) <
            (γ t).1 * (p.h (γ t).1 - (γ t).2) :=
          mul_lt_mul_of_pos_left (by linarith) (hM_pos.trans hs_gtM)
        linarith
    exact mul_pos hrp_pos h_diff_pos
  have hW_lt := hW_mono (left_mem_Icc.mpr hts_mem.1.le) (right_mem_Icc.mpr hts_mem.1.le) hts_mem.1
  let d : ℝ := s_gamma + x_gamma / (p.m + M) - 1
  have hd_neg : d < 0 := by
    dsimp [d]
    have hmM0 : p.m + M ≠ 0 := hmM_pos.ne'
    have h1 : x_gamma < (p.m + M) * (1 - s_gamma) := by
      have h2 : 0 < p.m * (1 - s_gamma) := mul_pos p.hm (sub_pos.mpr hsg_lt1)
      linarith
    rw [show s_gamma + x_gamma / (p.m + M) - 1 =
        (x_gamma - (p.m + M) * (1 - s_gamma)) / (p.m + M) by field_simp; ring]
    exact div_neg_of_neg_of_pos (by linarith) hmM_pos
  have hW_init : W t_gamma = d * x_gamma ^ (M / p.m) := by
    dsimp [W, d]; rw [hinit]; ring
  let u : ℝ := 1 - (γ t_star).1
  have hu_pos : 0 < u := sub_pos.mpr hs_star_lt1
  have hx_star_eq : (γ t_star).2 = M * u := by
    have h0 : (γ t_star).2 - M * (1 - (γ t_star).1) = 0 := hts_zero
    dsimp [u]; linarith
  have hW_star : -W t_star = (p.m / (p.m + M)) * M ^ (M / p.m) * u ^ ((M + p.m) / p.m) := by
    dsimp [W]
    rw [hx_star_eq, Real.mul_rpow hM_pos.le hu_pos.le]
    have hlin : -((γ t_star).1 - 1 + M * u / (p.m + M)) = (p.m / (p.m + M)) * u := by
      dsimp [u]; field_simp [hmM_pos.ne']; ring
    have hrp : u * u ^ (M / p.m) = u ^ ((M + p.m) / p.m) := by
      nth_rw 1 [← Real.rpow_one u]
      rw [← Real.rpow_add hu_pos]
      congr 1; field_simp [p.hm.ne']; ring
    calc -(((γ t_star).1 - 1 + M * u / (p.m + M)) * (M ^ (M / p.m) * u ^ (M / p.m)))
        = (-((γ t_star).1 - 1 + M * u / (p.m + M))) * (M ^ (M / p.m) * u ^ (M / p.m)) := by ring
      _ = (p.m / (p.m + M)) * u * (M ^ (M / p.m) * u ^ (M / p.m)) := by rw [hlin]
      _ = (p.m / (p.m + M)) * M ^ (M / p.m) * (u * u ^ (M / p.m)) := by ring
      _ = (p.m / (p.m + M)) * M ^ (M / p.m) * u ^ ((M + p.m) / p.m) := by rw [hrp]
  have h_neg_lt : -W t_star < -W t_gamma := by linarith
  rw [hW_star, hW_init] at h_neg_lt
  have hu_pow_lt : u ^ ((M + p.m) / p.m) <
      (-d) * x_gamma ^ (M / p.m) * ((p.m + M) / p.m) * M ^ (-(M / p.m)) := by
    have hcoef_pos : 0 < (p.m / (p.m + M)) * M ^ (M / p.m) :=
      mul_pos (div_pos p.hm hmM_pos) (Real.rpow_pos_of_pos hM_pos _)
    have hdiv := (lt_div_iff₀' hcoef_pos).mpr (by linarith :
      (p.m / (p.m + M)) * M ^ (M / p.m) * u ^ ((M + p.m) / p.m) < (-d) * x_gamma ^ (M / p.m))
    refine hdiv.trans_eq ?_
    rw [Real.rpow_neg hM_pos.le]
    field_simp [p.hm.ne', hmM_pos.ne', (Real.rpow_pos_of_pos hM_pos (M / p.m)).ne']
  have hexp_pos : 0 < p.m / (M + p.m) := div_pos p.hm (add_pos hM_pos p.hm)
  have hu_rpow := Real.rpow_lt_rpow (Real.rpow_nonneg hu_pos.le _) hu_pow_lt hexp_pos
  have hu_lhs : (u ^ ((M + p.m) / p.m)) ^ (p.m / (M + p.m)) = u := by
    rw [← Real.rpow_mul hu_pos.le]
    have hid : ((M + p.m) / p.m) * (p.m / (M + p.m)) = 1 := by
      field_simp [p.hm.ne', (add_pos hM_pos p.hm).ne']
    rw [hid, Real.rpow_one]
  have hu_rhs : ((-d) * x_gamma ^ (M / p.m) * ((p.m + M) / p.m) * M ^ (-(M / p.m))) ^
      (p.m / (M + p.m)) =
      ((-d) ^ p.m * x_gamma ^ M * (p.m + M) ^ p.m / (M ^ M * p.m ^ p.m)) ^ (1 / (M + p.m)) := by
    have hd_pos : 0 < -d := neg_pos.mpr hd_neg
    have hMm_pos : 0 < M + p.m := add_pos hM_pos p.hm
    have h1 : ((-d) * x_gamma ^ (M / p.m) * ((p.m + M) / p.m) * M ^ (-(M / p.m))) ^
        (p.m / (M + p.m)) =
        (-d) ^ (p.m / (M + p.m)) * (x_gamma ^ (M / p.m)) ^ (p.m / (M + p.m)) *
          (((p.m + M) / p.m) ^ (p.m / (M + p.m)) * (M ^ (-(M / p.m))) ^ (p.m / (M + p.m))) := by
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hd_pos.le (Real.rpow_nonneg hx_pos.le _))
            (div_pos hmM_pos p.hm).le) (Real.rpow_nonneg hM_pos.le _),
          Real.mul_rpow (mul_nonneg hd_pos.le (Real.rpow_nonneg hx_pos.le _))
            (div_pos hmM_pos p.hm).le,
          Real.mul_rpow hd_pos.le (Real.rpow_nonneg hx_pos.le _)]
      ring
    rw [h1]
    have hx_simp : (x_gamma ^ (M / p.m)) ^ (p.m / (M + p.m)) = x_gamma ^ (M / (M + p.m)) := by
      rw [← Real.rpow_mul hx_pos.le]; congr 1; field_simp [p.hm.ne']
    have hM_simp : (M ^ (-(M / p.m))) ^ (p.m / (M + p.m)) = M ^ (-(M / (M + p.m))) := by
      rw [← Real.rpow_mul hM_pos.le]; congr 1; field_simp [p.hm.ne']
    have hdiv_simp : ((p.m + M) / p.m) ^ (p.m / (M + p.m)) =
        (p.m + M) ^ (p.m / (M + p.m)) / p.m ^ (p.m / (M + p.m)) :=
      Real.div_rpow hmM_pos.le p.hm.le _
    rw [hx_simp, hM_simp, hdiv_simp, Real.rpow_neg hM_pos.le]
    have h_dp : 0 < (-d) ^ p.m := Real.rpow_pos_of_pos hd_pos _
    have h_xm : 0 < x_gamma ^ M := Real.rpow_pos_of_pos hx_pos _
    have h_mp : 0 < (p.m + M) ^ p.m := Real.rpow_pos_of_pos hmM_pos _
    have h_MM : 0 < M ^ M := Real.rpow_pos_of_pos hM_pos _
    have h_mm : 0 < p.m ^ p.m := Real.rpow_pos_of_pos p.hm _
    have h_rhs : ((-d) ^ p.m * x_gamma ^ M * (p.m + M) ^ p.m / (M ^ M * p.m ^ p.m)) ^
        (1 / (M + p.m)) =
        ((-d) ^ p.m) ^ (1 / (M + p.m)) * (x_gamma ^ M) ^ (1 / (M + p.m)) *
          ((p.m + M) ^ p.m) ^ (1 / (M + p.m)) /
          ((M ^ M) ^ (1 / (M + p.m)) * (p.m ^ p.m) ^ (1 / (M + p.m))) := by
      rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
    rw [h_rhs, ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hx_pos.le,
        ← Real.rpow_mul hmM_pos.le, ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul p.hm.le]
    simp only [mul_one_div]
    ring
  rw [hu_lhs, hu_rhs] at hu_rpow
  have hu_lt : 1 - (γ t₄).1 < u := by dsimp [u]; linarith [hs_star_lt4]
  linarith [hu_lt.trans hu_rpow]

/-- **Lemma 4.2 (`le:step2`, full crossing existence and exit bound)**: suppose `0 < M ≤ s_γ < 1`
(without requiring `s_γ ≥ λ`) and `0 < x_γ < M (1 - s_γ)`. Any positive solution `γ` of system
`(*)` on `[t_γ, ∞)` starting at `(s_γ, x_γ)` intersects the prey isocline `x = h(s)` at a first
time `t₄ > t_γ` (with `x < h(s)` throughout `[t_γ, t₄)`), where `s₄ = (γ t₄).1 < 1` satisfies
`s₄ > 1 - ( (-d)^m x_γ^M (m + M)^m / (M^M m^m) )^(1 / (M + m))` with
`d = s_γ + x_γ / (m + M) - 1`. -/
theorem exists_crossing_lemma4_2_step2 (p : Params) {γ : ℝ → ℝ × ℝ}
    {t_gamma M s_gamma x_gamma : ℝ}
    (hγ : p.IsPositiveSolOn γ (Ici t_gamma))
    (hsg_lt1 : s_gamma < 1)
    (hM_pos : 0 < M) (hM_le : M ≤ s_gamma)
    (hx_pos : 0 < x_gamma) (hx_lt : x_gamma < M * (1 - s_gamma))
    (hinit : γ t_gamma = (s_gamma, x_gamma)) :
    ∃ t₄ > t_gamma,
      (γ t₄).2 = p.h (γ t₄).1 ∧
      (γ t₄).1 < 1 ∧
      (∀ t ∈ Ico t_gamma t₄, (γ t).2 < p.h (γ t).1) ∧
      1 - ((-(s_gamma + x_gamma / (p.m + M) - 1)) ^ p.m * x_gamma ^ M * (p.m + M) ^ p.m /
        (M ^ M * p.m ^ p.m)) ^ (1 / (M + p.m)) < (γ t₄).1 := by
  have hx_lt_h0 : x_gamma < p.h s_gamma := by
    rw [h_apply]
    have h1 : 0 < 1 - s_gamma := sub_pos.mpr hsg_lt1
    have h2 : M < s_gamma + p.a := by linarith [p.ha]
    nlinarith
  let g : ℝ → ℝ := fun t ↦ (γ t).2 - p.h (γ t).1
  have hg_cont : ContinuousOn g (Ici t_gamma) :=
    (continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)).sub
      (p.contDiff_h.continuous.comp_continuousOn
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)))
  have hg0 : g t_gamma < 0 := by
    dsimp [g]; rw [hinit]; exact sub_neg.mpr hx_lt_h0
  have h_cross : ∃ T > t_gamma, 0 ≤ g T := by
    by_contra hnot
    push Not at hnot
    have hg_neg_all : ∀ t ≥ t_gamma, (γ t).2 < p.h (γ t).1 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_gt
      · rw [hinit]; exact hx_lt_h0
      · exact sub_neg.mp (hnot t ht_gt)
    have hs_mono_all : StrictMonoOn (fun t ↦ (γ t).1) (Ici t_gamma) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici t_gamma)
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      rw [(hγ.hasDerivAt_s hr.le).deriv]
      exact mul_pos (sub_pos.mpr (hg_neg_all r hr.le)) (hγ.s_pos hr.le)
    have hs_lt1_all : ∀ t ≥ t_gamma, (γ t).1 < 1 := fun t ht ↦ by
      have hx_t : 0 < (γ t).2 := hγ.x_pos ht
      have hs_t : 0 < (γ t).1 := hγ.s_pos ht
      have hh_t : 0 < p.h (γ t).1 := hx_t.trans (hg_neg_all t ht)
      rw [h_apply] at hh_t
      nlinarith [p.ha]
    have h_reach_lam : ∃ t₃ ≥ t_gamma, p.lam ≤ (γ t₃).1 := by
      rcases le_or_gt p.lam s_gamma with hle | hgt
      · exact ⟨t_gamma, le_rfl, by rw [hinit]; exact hle⟩
      · have hs_ge_sg : ∀ t ≥ t_gamma, s_gamma ≤ (γ t).1 := fun t ht ↦ by
          have := hs_mono_all.monotoneOn le_rfl ht ht
          simpa [hinit] using this
        have hlam_lt1 : p.lam < 1 := by linarith [p.ha, p.hcond]
        let c_s : ℝ := (p.h p.lam - x_gamma) * s_gamma
        have hx_le_all : ∀ t ∈ Icc t_gamma (t_gamma + max 0 ((p.lam - s_gamma) /
            ((p.h p.lam - x_gamma) * s_gamma)) + 1),
            (γ t).1 ≤ p.lam → (γ t).2 ≤ x_gamma := by
          intro t ht hslam
          have hx_anti_until : AntitoneOn (fun r ↦ (γ r).2) (Icc t_gamma t) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc t_gamma t)
              (continuousOn_snd.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
              (fun r hr ↦ by
                rw [interior_Icc] at hr
                exact (hγ.hasDerivAt_x hr.1.le).differentiableAt.differentiableWithinAt)
              fun r hr ↦ ?_
            rw [interior_Icc] at hr
            rw [(hγ.hasDerivAt_x hr.1.le).deriv]
            have hsr : (γ r).1 ≤ p.lam :=
              (hs_mono_all.monotoneOn hr.1.le ht.1 hr.2.le).trans hslam
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos p.hm.le (by linarith))
              (hγ.x_pos hr.1.le).le
          have h1 := hx_anti_until (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
          simpa [hinit] using h1
        have h_min_h : ∀ s ∈ Icc s_gamma p.lam, min (p.h s_gamma) (p.h p.lam) ≤ p.h s := by
          intro s hs
          have hconc : ∀ u : ℝ, p.h u = (1 + p.a) ^ 2 / 4 - (u - (1 - p.a) / 2) ^ 2 :=
            fun u ↦ p.h_eq_sub_sq u
          have hmid : s - (1 - p.a) / 2 ∈ Icc (s_gamma - (1 - p.a) / 2) (p.lam - (1 - p.a) / 2) :=
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hsq : (s - (1 - p.a) / 2) ^ 2 ≤
              max ((s_gamma - (1 - p.a) / 2) ^ 2) ((p.lam - (1 - p.a) / 2) ^ 2) := by
            rcases le_max_iff.mp (abs_le_max_abs_abs hmid.1 hmid.2) with h_a | h_b
            · exact le_max_of_le_left ((sq_le_sq.mpr h_a))
            · exact le_max_of_le_right ((sq_le_sq.mpr h_b))
          rcases max_cases ((s_gamma - (1 - p.a) / 2) ^ 2) ((p.lam - (1 - p.a) / 2) ^ 2) with
            ⟨hm1, _⟩ | ⟨hm2, _⟩
          · refine (min_le_left _ _).trans ?_
            rw [hconc s_gamma, hconc s]; linarith
          · refine (min_le_right _ _).trans ?_
            rw [hconc p.lam, hconc s]; linarith
        have hx_lt_min : x_gamma < min (p.h s_gamma) (p.h p.lam) :=
          lt_min hx_lt_h0 (hx_lt_h0.trans_le (by
            rw [h_apply, h_apply]
            have h1 : s_gamma < (1 - p.a) / 2 := by linarith [p.hcond]
            nlinarith [p.hcond]))
        let δs : ℝ := (min (p.h s_gamma) (p.h p.lam) - x_gamma) * s_gamma
        have hδs_pos : 0 < δs := mul_pos (sub_pos.mpr hx_lt_min) (hM_pos.trans_le hM_le)
        let T₃ : ℝ := t_gamma + (p.lam - s_gamma) / δs + 1
        have hT₃_gt : t_gamma < T₃ := by
          have : 0 < (p.lam - s_gamma) / δs := div_pos (sub_pos.mpr hgt) hδs_pos
          dsimp [T₃]; linarith
        by_cases h_hit : p.lam ≤ (γ T₃).1
        · exact ⟨T₃, hT₃_gt.le, h_hit⟩
        · push Not at h_hit
          have hx_anti : AntitoneOn (fun r ↦ (γ r).2) (Icc t_gamma T₃) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc t_gamma T₃)
              (continuousOn_snd.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
              (fun r hr ↦ by
                rw [interior_Icc] at hr
                exact (hγ.hasDerivAt_x hr.1.le).differentiableAt.differentiableWithinAt)
              fun r hr ↦ ?_
            rw [interior_Icc] at hr
            rw [(hγ.hasDerivAt_x hr.1.le).deriv]
            have hsr : (γ r).1 < p.lam :=
              (hs_mono_all hr.1.le hT₃_gt.le hr.2).trans h_hit
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos p.hm.le (by linarith))
              (hγ.x_pos hr.1.le).le
          have hlo : ∀ r ∈ interior (Icc t_gamma T₃), δs ≤ deriv (fun u ↦ (γ u).1) r := by
            intro r hr
            rw [interior_Icc] at hr
            rw [(hγ.hasDerivAt_s hr.1.le).deriv]
            have hsr_ge : s_gamma ≤ (γ r).1 := hs_ge_sg r hr.1.le
            have hsr_le : (γ r).1 ≤ p.lam :=
              ((hs_mono_all hr.1.le hT₃_gt.le hr.2).trans h_hit).le
            have hxr_le : (γ r).2 ≤ x_gamma := by
              have h1 := hx_anti (left_mem_Icc.mpr hT₃_gt.le) ⟨hr.1.le, hr.2.le⟩ hr.1.le
              simpa [hinit] using h1
            have hhr_ge := h_min_h (γ r).1 ⟨hsr_ge, hsr_le⟩
            exact mul_le_mul (by linarith) hsr_ge (hM_pos.trans_le hM_le).le (by linarith)
          have hmv := (convex_Icc t_gamma T₃).mul_sub_le_image_sub_of_le_deriv
            (continuousOn_fst.comp (hγ.continuousOn.mono Icc_subset_Ici_self) (mapsTo_univ _ _))
            (fun r hr ↦ by
              rw [interior_Icc] at hr
              exact (hγ.hasDerivAt_s hr.1.le).differentiableAt.differentiableWithinAt)
            hlo t_gamma ⟨le_rfl, hT₃_gt.le⟩ T₃ ⟨hT₃_gt.le, le_rfl⟩ hT₃_gt.le
          dsimp at hmv
          have h_prod : δs * (T₃ - t_gamma) = p.lam - s_gamma + δs := by
            dsimp [T₃]; field_simp [hδs_pos.ne']; ring
          have hs0_eq : (γ t_gamma).1 = s_gamma := congrArg Prod.fst hinit
          linarith
    obtain ⟨t₃, ht₃_ge, hs_t₃⟩ := h_reach_lam
    let τ : ℝ := t₃ + 1
    have hτ_gt3 : t₃ < τ := by dsimp [τ]; linarith
    have hτ_ge : t_gamma ≤ τ := ht₃_ge.trans hτ_gt3.le
    have hs_τ_gt : p.lam < (γ τ).1 :=
      hs_t₃.trans_lt (hs_mono_all ht₃_ge hτ_ge hτ_gt3)
    have hx_mono_τ : StrictMonoOn (fun t ↦ (γ t).2) (Ici τ) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici τ)
        (continuousOn_snd.comp (hγ.continuousOn.mono (Ici_subset_Ici.mpr hτ_ge)) (mapsTo_univ _ _))
        fun r hr ↦ ?_
      rw [interior_Ici] at hr
      have hr_ge : t_gamma ≤ r := hτ_ge.trans hr.le
      rw [(hγ.hasDerivAt_x hr_ge).deriv]
      have hsr : p.lam < (γ r).1 := hs_τ_gt.trans (hs_mono_all hτ_ge hr_ge hr)
      exact mul_pos (mul_pos p.hm (sub_pos.mpr hsr)) (hγ.x_pos hr_ge)
    let Mh : ℝ := (1 + p.a) ^ 2 / 4
    let c : ℝ := p.m * ((γ τ).1 - p.lam) * (γ τ).2
    have hc_pos : 0 < c := mul_pos (mul_pos p.hm (sub_pos.mpr hs_τ_gt)) (hγ.x_pos hτ_ge)
    let T₁ : ℝ := τ + max 0 ((Mh + 1 - (γ τ).2) / c) + 1
    have hT₁_ge : τ ≤ T₁ := by
      have : 0 ≤ max 0 ((Mh + 1 - (γ τ).2) / c) := le_max_left _ _
      dsimp [T₁]; linarith
    have hlo : ∀ r ∈ interior (Icc τ T₁), c ≤ deriv (fun u ↦ (γ u).2) r := fun r hr ↦ by
      rw [interior_Icc] at hr
      have hr_ge : t_gamma ≤ r := hτ_ge.trans hr.1.le
      rw [(hγ.hasDerivAt_x hr_ge).deriv]
      have h1 : (γ τ).1 - p.lam ≤ (γ r).1 - p.lam := by
        linarith [hs_mono_all.monotoneOn hτ_ge hr_ge hr.1.le]
      have h2 : (γ τ).2 ≤ (γ r).2 := hx_mono_τ.monotoneOn le_rfl hr.1.le hr.1.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 p.hm.le) h2
        (hγ.x_pos hτ_ge).le (mul_nonneg p.hm.le (by linarith [sub_pos.mpr hs_τ_gt]))
    have hmv := (convex_Icc τ T₁).mul_sub_le_image_sub_of_le_deriv
      (continuousOn_snd.comp (hγ.continuousOn.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ_ge))) (mapsTo_univ _ _))
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact (hγ.hasDerivAt_x (hτ_ge.trans hr.1.le)).differentiableAt.differentiableWithinAt)
      hlo τ ⟨le_rfl, hT₁_ge⟩ T₁ ⟨hT₁_ge, le_rfl⟩ hT₁_ge
    dsimp at hmv
    have h_step : Mh + 1 - (γ τ).2 ≤ c * (T₁ - τ) := by
      have h2 : (Mh + 1 - (γ τ).2) / c ≤ max 0 ((Mh + 1 - (γ τ).2) / c) := le_max_right _ _
      calc Mh + 1 - (γ τ).2 = c * ((Mh + 1 - (γ τ).2) / c) := by field_simp [hc_pos.ne']
        _ ≤ c * (max 0 ((Mh + 1 - (γ τ).2) / c) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        _ = c * (T₁ - τ) := by dsimp [T₁]; ring
    have htop : p.h (γ T₁).1 ≤ Mh := p.h_le_top (γ T₁).1
    have hlt_T₁ := hg_neg_all T₁ (hτ_ge.trans hT₁_ge)
    linarith
  obtain ⟨T, hT_gt, hT_ge0⟩ := h_cross
  obtain ⟨t₄, ht₄_mem, ht₄_zero, ht₄_neg⟩ :=
    exists_first_zero_of_lt_of_ge hT_gt.le (hg_cont.mono Icc_subset_Ici_self) hg0 hT_ge0
  have hx₄ : (γ t₄).2 = p.h (γ t₄).1 := sub_eq_zero.mp ht₄_zero
  have hx_lt_Ico : ∀ t ∈ Ico t_gamma t₄, (γ t).2 < p.h (γ t).1 :=
    fun t ht ↦ sub_neg.mp (ht₄_neg t ht)
  have hs₄_lt1 : (γ t₄).1 < 1 := by
    have hs₄_pos : 0 < (γ t₄).1 := hγ.s_pos ht₄_mem.1.le
    have hx₄_pos : 0 < (γ t₄).2 := hγ.x_pos ht₄_mem.1.le
    rw [hx₄, h_apply] at hx₄_pos
    nlinarith [p.ha]
  have h_bound := p.lemma4_2_step2 (hγ.mono Icc_subset_Ici_self) ht₄_mem.1
    hsg_lt1 hM_pos hM_le hx_pos hx_lt hinit hx₄ (fun t ht ↦ hx_lt_Ico t ⟨ht.1.le, ht.2⟩)
  exact ⟨t₄, ht₄_mem.1, hx₄, hs₄_lt1, hx_lt_Ico, h_bound⟩

end Params

end Papers.arxiv_2311_16735

