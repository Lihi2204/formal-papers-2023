module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Francisco Javier
   Fernández, Fernando Adrián F. Tojo, Carlos Villanueva, "Necessary and sufficient conditions
   for distances on the real line", arXiv:2305.13251 (v1), https://arxiv.org/abs/2305.13251.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13251.Defs
public import Papers.arxiv_2305_13251.FirstOrderNecessary

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Section 3.2: Sharp Second-Order Necessary Conditions for Distances on `ℝ`

Formalization of the sharp second-order finite-difference and derivative bounds for Section 3.2 of
`arXiv:2305.13251v1` (`DR.tex` lines 1375–1438), together with the valid off-diagonal case of
Remark L1437 and non-vacuity witnesses on `cubicDist`.

## Main declarations

- Unconditional finite-difference bounds (`DR.tex` lines 1375–1435): `second_order_diff_num_le`,
  `second_order_finite_diff_le`.
- Sharp second-order diagonal and off-diagonal derivative bounds:
  `second_order_diag_le_of_hasRightDirDerivAt`,
  `second_order_diag_le_of_hasRightDirDerivAt_partial1Neg`.
- Non-vacuity witnesses on `cubicDist`: `hasRightDirDerivAt_partial1Pos_cubicDist_zero`,
  `hasRightDirDerivAt_partial1Neg_cubicDist_zero`.
- Valid off-diagonal case of Remark L1437 (`DR.tex` line 1437):
  `hasRightDirDerivAt_partial1Neg_of_contDiffAt`, `hasRightDirDerivAt_partial1Neg_of_ne`.

## Source correspondence

- `DR.tex` lines 1375–1435: Section 3.2 second-order theorem (sharp finite-difference and
  directional-derivative bounds).
- `DR.tex` lines 1437–1438: Remark L1437 (valid off-diagonal directional derivative formula).
-/

public section

namespace Papers.arxiv_2305_13251

open Filter Set Topology

private lemma IsDistance.isSymmetricDist {d : ℝ × ℝ → ℝ} (hd : IsDistance d) :
    IsSymmetricDist d :=
  (isSymmetricDist_iff d).2 hd.symm

private lemma partial1Pos_eq_fderiv_of_differentiableAt {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ d p) : partial1Pos d p = fderiv ℝ d p (1, 0) := by
  rw [partial1Pos_apply]
  exact (hasRightDirDerivAt_of_hasFDerivAt hd.hasFDerivAt).rightDirDeriv_eq

private lemma partial1Neg_eq_neg_fderiv_of_differentiableAt {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ d p) : partial1Neg d p = -fderiv ℝ d p (1, 0) := by
  rw [partial1Neg_apply, (hasRightDirDerivAt_of_hasFDerivAt hd.hasFDerivAt).rightDirDeriv_eq]
  have hneg : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
  rw [hneg, map_neg]

/-! ### Section 3.2: Sharp repairs (unconditional finite difference and derivative bounds) -/

/-- Unconditional second-order finite-difference inequality (numerator form) for any distance
`d` on `ℝ`. -/
theorem second_order_diff_num_le {d : ℝ × ℝ → ℝ} (hd : IsDistance d) (x y h : ℝ) :
    d (x + h, y) - 2 * d (x, y) + d (x - h, y) ≤
      d (x, x + h) + d (x, x - h) - 2 * d (x, x) := by
  have h1 : d (x + h, y) ≤ d (x, y) + d (x, x + h) := by
    rw [hd.symm (x + h) y, hd.symm x y]; exact hd.triangle y x (x + h)
  have h2 : d (x - h, y) ≤ d (x, y) + d (x, x - h) := by
    rw [hd.symm (x - h) y, hd.symm x y]; exact hd.triangle y x (x - h)
  rw [hd.self x]; linarith

/-- Sharp repair of Section 3.2 (`DR.tex` lines 1375–1435), finite-difference form: valid for
every distance `d` on `ℝ` without any differentiability assumption. -/
theorem second_order_finite_diff_le {d : ℝ × ℝ → ℝ} (hd : IsDistance d) (x y h : ℝ) :
    (d (x + h, y) - 2 * d (x, y) + d (x - h, y)) / h ^ 2 ≤
      (d (x, x + h) + d (x, x - h) - 2 * d (x, x)) / h ^ 2 :=
  div_le_div_of_nonneg_right (second_order_diff_num_le hd x y h) (sq_nonneg h)

private lemma ici_sdiff_zero : Ici (0 : ℝ) \ {0} = Ioi 0 := by
  ext t
  simp [lt_iff_le_and_ne, ne_comm]

private lemma nonneg_second_derivWithin_Ici {ψ ψ' : ℝ → ℝ} {d₂ : ℝ}
    (hnonneg : ∀ t ≥ (0 : ℝ), 0 ≤ ψ t) (h0 : ψ 0 = 0)
    (hderiv1 : ∀ t ≥ (0 : ℝ), HasDerivWithinAt ψ (ψ' t) (Ici 0) t)
    (h'0 : ψ' 0 = 0) (hderiv2 : HasDerivWithinAt ψ' d₂ (Ici 0) 0) :
    0 ≤ d₂ := by
  have hslope_seq : ∀ n : ℕ, ∃ ξ ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹,
      0 ≤ (ψ' ξ - ψ' 0) / (ξ - 0) := by
    intro n
    set h : ℝ := ((n : ℝ) + 1)⁻¹
    have hh : 0 < h := inv_pos.2 (by positivity)
    have hcont : ContinuousOn ψ (Icc 0 h) :=
      fun t ht ↦ (hderiv1 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
    have hdiff : ∀ t ∈ Ioo 0 h, HasDerivAt ψ (ψ' t) t :=
      fun t ht ↦ (hderiv1 t (le_of_lt ht.1)).hasDerivAt (Ici_mem_nhds ht.1)
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hh hcont hdiff
    have hψ'_nonneg : 0 ≤ ψ' ξ := by
      rw [hEq, h0, sub_zero, sub_zero]
      exact div_nonneg (hnonneg h (le_of_lt hh)) (le_of_lt hh)
    refine ⟨ξ, hξ, ?_⟩
    rw [h'0, sub_zero, sub_zero]
    exact div_nonneg hψ'_nonneg (le_of_lt hξ.1)
  choose ξ hξ_mem hξ_nonneg using hslope_seq
  have hξ_tendsto : Tendsto ξ atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ (hξ_mem n).1⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact squeeze_zero (fun n ↦ le_of_lt (hξ_mem n).1) (fun n ↦ le_of_lt (hξ_mem n).2) hinv
  rw [hasDerivWithinAt_iff_tendsto_slope, ici_sdiff_zero] at hderiv2
  have hslope_lim : Tendsto (fun t : ℝ ↦ (ψ' t - ψ' 0) / (t - 0)) (𝓝[>] 0) (𝓝 d₂) := by
    refine hderiv2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope, vsub_eq_sub, div_eq_inv_mul]
  exact ge_of_tendsto (hslope_lim.comp hξ_tendsto) (Filter.Eventually.of_forall hξ_nonneg)

private lemma tendsto_div_sq_of_hasDerivWithinAt {φ φ' : ℝ → ℝ} {d₂ : ℝ}
    (h0 : φ 0 = 0) (hderiv1 : ∀ t ≥ (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (h'0 : φ' 0 = 0) (hderiv2 : HasDerivWithinAt φ' d₂ (Ici 0) 0) :
    Tendsto (fun h : ℝ ↦ φ h / h ^ 2) (𝓝[>] 0) (𝓝 (d₂ / 2)) := by
  have hslope : Tendsto (fun t : ℝ ↦ φ' t / (2 * t)) (𝓝[>] 0) (𝓝 (d₂ / 2)) := by
    rw [hasDerivWithinAt_iff_tendsto_slope, ici_sdiff_zero] at hderiv2
    refine (hderiv2.div_const 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [slope, vsub_eq_sub, h'0, sub_zero, sub_zero, smul_eq_mul]
    ring
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := hslope ε hε
  refine ⟨δ, hδ, fun h hh_pos hh_dist ↦ ?_⟩
  have hh_gt : 0 < h := hh_pos
  have hcont_φ : ContinuousOn φ (Icc 0 h) :=
    fun t ht ↦ (hderiv1 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hdiff_φ : ∀ t ∈ Ioo 0 h, HasDerivAt φ (φ' t) t :=
    fun t ht ↦ (hderiv1 t (le_of_lt ht.1)).hasDerivAt (Ici_mem_nhds ht.1)
  have hcont_sq : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Icc 0 h) :=
    (continuous_id.pow 2).continuousOn
  have hdiff_sq : ∀ t ∈ Ioo 0 h, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t :=
    fun t _ ↦ by simpa using (hasDerivAt_id t).fun_pow 2
  obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hh_gt hcont_φ hdiff_φ
    (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ 2 * t) hcont_sq hdiff_sq
  have hξ_pos : 0 < ξ := hξ.1
  have hξ_dist : dist ξ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ_pos]
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_gt] at hh_dist
    exact lt_trans hξ.2 hh_dist
  have hratio_eq : φ h / h ^ 2 = φ' ξ / (2 * ξ) := by
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh_gt.ne'
    have h2ξ : 2 * ξ ≠ 0 := mul_ne_zero two_ne_zero hξ_pos.ne'
    rw [h0, sub_zero] at hratio
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hratio
    rw [div_eq_div_iff hh2 h2ξ]; linarith
  rw [hratio_eq]
  exact hδ_bound hξ_pos hξ_dist

private lemma tendsto_symm_second_diff_of_contDiffAt {F : ℝ → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ 2 F x) :
    Tendsto (fun h : ℝ ↦ (F (x + h) - 2 * F x + F (x - h)) / h ^ 2) (𝓝[>] 0)
      (𝓝 (deriv (deriv F) x)) := by
  have hF1 : ContDiffAt ℝ 1 (deriv F) x := by
    have h1 : ContDiffAt ℝ 1 (fun t ↦ fderiv ℝ F t 1) x :=
      (hF.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp; rw [fderiv_apply_one_eq_deriv]
  have hF_nhds : ∀ᶠ t : ℝ in 𝓝 x, HasDerivAt F (deriv F t) t := by
    filter_upwards [hF.eventually (by decide)] with t ht
    exact (ht.differentiableAt (by norm_num)).hasDerivAt
  have hF'_deriv : HasDerivAt (deriv F) (deriv (deriv F) x) x :=
    (hF1.differentiableAt (by norm_num)).hasDerivAt
  have h_half_lim : Tendsto (fun t : ℝ ↦ (deriv F (x + t) - deriv F (x - t)) / (2 * t))
      (𝓝[>] 0) (𝓝 (deriv (deriv F) x)) := by
    have ht_pos : Tendsto (fun t : ℝ ↦ (deriv F (x + t) - deriv F x) / t)
        (𝓝[>] 0) (𝓝 (deriv (deriv F) x)) := by
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (deriv F (x + t) - deriv F x))
          (𝓝[>] 0) (𝓝 (deriv (deriv F) x)) :=
        hF'_deriv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [smul_eq_mul, div_eq_inv_mul]
    have ht_neg : Tendsto (fun t : ℝ ↦ (deriv F (x - t) - deriv F x) / (-t))
        (𝓝[>] 0) (𝓝 (deriv (deriv F) x)) := by
      have hneg_t : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact neg_ne_zero.2 (ne_of_gt ht)
      refine (hF'_deriv.tendsto_slope_zero.comp hneg_t).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg]
    have havg := (ht_pos.add ht_neg).div_const 2
    have hval : (deriv (deriv F) x + deriv (deriv F) x) / 2 = deriv (deriv F) x := by ring
    rw [hval] at havg
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    field_simp [ht_ne]; ring
  rw [Metric.tendsto_nhdsWithin_nhds] at h_half_lim ⊢
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.1 hF_nhds
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := h_half_lim ε hε
  refine ⟨min r δ, lt_min hr hδ, fun h hh_pos hh_dist ↦ ?_⟩
  have hh_gt : 0 < h := hh_pos
  have hh_lt_r : h < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_gt] at hh_dist
    exact lt_of_lt_of_le hh_dist (min_le_left r δ)
  have hh_lt_δ : h < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_gt] at hh_dist
    exact lt_of_lt_of_le hh_dist (min_le_right r δ)
  let A : ℝ → ℝ := fun t ↦ F (x + t) + F (x - t) - 2 * F x
  let A' : ℝ → ℝ := fun t ↦ deriv F (x + t) - deriv F (x - t)
  have hA_deriv : ∀ t ∈ Icc 0 h, HasDerivAt A (A' t) t := by
    intro t ht
    have hadd_dist : dist (x + t) x < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hh_lt_r
    have hsub_dist : dist (x - t) x < r := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hh_lt_r
    have h1 : HasDerivAt (fun s ↦ F (x + s)) (deriv F (x + t)) t := by
      have hc := (hr_ball hadd_dist).comp t ((hasDerivAt_id t).const_add x)
      rw [mul_one] at hc; exact hc
    have h2 : HasDerivAt (fun s ↦ F (x - s)) (-(deriv F (x - t))) t := by
      have hc := (hr_ball hsub_dist).comp t ((hasDerivAt_id t).const_sub x)
      rw [mul_neg_one] at hc; exact hc
    exact ((h1.fun_add h2).fun_sub (hasDerivAt_const t (2 * F x))).congr_deriv
      (by dsimp [A']; ring)
  obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope A A' hh_gt
    (fun t ht ↦ (hA_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hA_deriv t (Ioo_subset_Icc_self ht))
    (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ 2 * t)
    (continuous_id.pow 2).continuousOn (fun t _ ↦ by simpa using (hasDerivAt_id t).fun_pow 2)
  have hξ_pos : 0 < ξ := hξ.1
  have hξ_dist : dist ξ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ_pos]
    exact lt_trans hξ.2 hh_lt_δ
  have hA0 : A 0 = 0 := by simp [A]; ring
  have hratio_eq : (F (x + h) - 2 * F x + F (x - h)) / h ^ 2 =
      (deriv F (x + ξ) - deriv F (x - ξ)) / (2 * ξ) := by
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh_gt.ne'
    have h2ξ : 2 * ξ ≠ 0 := mul_ne_zero two_ne_zero hξ_pos.ne'
    change (h ^ 2 - 0 ^ 2) * A' ξ = (A h - A 0) * (2 * ξ) at hratio
    rw [hA0, sub_zero] at hratio
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hratio
    have hAh : A h = F (x + h) - 2 * F x + F (x - h) := by simp [A]; ring
    rw [← hAh, div_eq_div_iff hh2 h2ξ]; linarith
  rw [hratio_eq]
  exact hδ_bound hξ_pos hξ_dist

private lemma hasRightDirDerivAt_upperHalfPlane {d : ℝ × ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ d upperHalfPlane) {p : ℝ × ℝ} (v : ℝ × ℝ)
    (hp : p ∈ upperHalfPlane) (hv : v.1 ≤ v.2) :
    HasRightDirDerivAt d p v (fderivWithin ℝ d upperHalfPlane p v) := by
  have hp' := mem_upperHalfPlane.1 hp
  refine hasRightDirDerivAt_of_hasFDerivWithinAt (hdiff p hp).hasFDerivWithinAt ?_
  filter_upwards [self_mem_nhdsWithin] with (h : ℝ) (hh : 0 < h)
  rw [mem_upperHalfPlane]
  have hle : h * v.1 ≤ h * v.2 := mul_le_mul_of_nonneg_left hv hh.le
  dsimp; linarith

private lemma hasDerivWithinAt_diag_ray {d : ℝ × ℝ → ℝ} (x α β : ℝ) (hαβ : α ≤ β)
    (hdiff : DifferentiableOn ℝ d upperHalfPlane) {F : ℝ → ℝ × ℝ}
    (hF : ∀ s, F s = (x + α * s, x + β * s)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ d (F s))
      (fderivWithin ℝ d upperHalfPlane (F t) (α, β)) (Ici 0) t := by
  have hfn : (fun s ↦ d (F s)) = fun s ↦ d (x + α * s, x + β * s) := funext fun s ↦ by rw [hF s]
  rw [hfn, hF t]
  have hpt : (x + α * t, x + β * t) ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane]; dsimp; nlinarith
  have h12 : HasDerivAt (fun s : ℝ ↦ (x + α * s, x + β * s)) (α, β) t :=
    ((((hasDerivAt_id t).const_mul α).const_add x).congr_deriv (by ring)).prodMk
      ((((hasDerivAt_id t).const_mul β).const_add x).congr_deriv (by ring))
  exact (hdiff _ hpt).hasFDerivWithinAt.comp_hasDerivWithinAt t
    (h12.hasDerivWithinAt (s := Ici 0))
    (fun s hs ↦ mem_upperHalfPlane.2
      (by change x + α * s ≤ x + β * s; nlinarith [mem_Ici.1 hs]))

private lemma hasDerivWithinAt_fderiv_diag_ray {d : ℝ × ℝ → ℝ} (x α β : ℝ) (hαβ : α ≤ β)
    (hG_diff : DifferentiableOn ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane)
    {F : ℝ → ℝ × ℝ} (hF : ∀ s, F s = (x + α * s, x + β * s)) (v : ℝ × ℝ) :
    HasDerivWithinAt (fun s ↦ fderivWithin ℝ d upperHalfPlane (F s) v)
      (fderivWithin ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane (x, x) (α, β) v)
      (Ici 0) 0 := by
  have hfn : (fun s ↦ fderivWithin ℝ d upperHalfPlane (F s) v) =
      fun s ↦ fderivWithin ℝ d upperHalfPlane (x + α * s, x + β * s) v :=
    funext fun s ↦ by rw [hF s]
  rw [hfn]
  have hxX : (x, x) ∈ upperHalfPlane := mem_upperHalfPlane.2 le_rfl
  have h0 : (x + α * (0 : ℝ), x + β * (0 : ℝ)) = (x, x) := by simp
  have h12 : HasDerivAt (fun s : ℝ ↦ (x + α * s, x + β * s)) (α, β) 0 :=
    ((((hasDerivAt_id 0).const_mul α).const_add x).congr_deriv (by ring)).prodMk
      ((((hasDerivAt_id 0).const_mul β).const_add x).congr_deriv (by ring))
  have hG0 : HasFDerivWithinAt (fderivWithin ℝ d upperHalfPlane)
      (fderivWithin ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane (x, x))
      upperHalfPlane (x + α * (0 : ℝ), x + β * (0 : ℝ)) := by
    rw [h0]; exact (hG_diff (x, x) hxX).hasFDerivWithinAt
  have hG_line := hG0.comp_hasDerivWithinAt 0 (h12.hasDerivWithinAt (s := Ici 0))
    (fun s hs ↦ mem_upperHalfPlane.2
      (by change x + α * s ≤ x + β * s; nlinarith [mem_Ici.1 hs]))
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivWithinAt 0 hG_line

/-- Sharp repair of the Section 3.2 theorem (`DR.tex` lines 1375–1435): if `d` is a distance on
`ℝ` with `d|_X` twice continuously differentiable (`ContDiffOn ℝ 2 d upperHalfPlane`) and
`HasRightDirDerivAt (partial1Pos d) (x, x) (-1, 0) L`, then `∂₁⁺ d(x, x) = 0`, `L = 0`,
`L ≤ M` for every `HasRightDirDerivAt (partial1Pos d) (x, y) (-1, 0) M`, and
`∂₁₁ d(x, y) ≤ 0` for all `y ≠ x`. -/
theorem second_order_diag_le_of_hasRightDirDerivAt {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hC2 : ContDiffOn ℝ 2 d upperHalfPlane)
    {x L : ℝ} (hL : HasRightDirDerivAt (partial1Pos d) (x, x) (-1, 0) L) :
    partial1Pos d (x, x) = 0 ∧ L = 0 ∧
      (∀ y M : ℝ, HasRightDirDerivAt (partial1Pos d) (x, y) (-1, 0) M → L ≤ M) ∧
      (∀ y : ℝ, x ≠ y → partial1 (partial1 d) (x, y) ≤ 0) := by
  have hsymm := hd.isSymmetricDist
  have hdiff : DifferentiableOn ℝ d upperHalfPlane := hC2.differentiableOn (by decide)
  let G : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fderivWithin ℝ d upperHalfPlane
  have hG_C1 : ContDiffOn ℝ 1 G upperHalfPlane :=
    hC2.fderivWithin uniqueDiffOn_upperHalfPlane (by norm_num)
  have hG_diff : DifferentiableOn ℝ G upperHalfPlane := hG_C1.differentiableOn (by decide)
  have hG_cont : ContinuousOn G upperHalfPlane := hG_C1.continuousOn
  let H : ℝ × ℝ → ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) := fderivWithin ℝ G upperHalfPlane
  have hH_cont : ContinuousOn H upperHalfPlane :=
    (hG_C1.fderivWithin uniqueDiffOn_upperHalfPlane (m := 0) (by norm_num)).continuousOn
  have hG_eq_p1 : ∀ {u v : ℝ}, u < v → partial1Pos d (u, v) = G (u, v) (1, 0) := by
    intro u v huv
    have huv_nhds :=
      mem_interior_iff_mem_nhds.1 (mem_interior_upperHalfPlane_of_lt (p := (u, v)) huv)
    have hf_eq : G (u, v) = fderiv ℝ d (u, v) := fderivWithin_of_mem_nhds huv_nhds
    rw [hf_eq, partial1Pos_eq_fderiv_of_differentiableAt (hdiff.differentiableAt huv_nhds)]
  -- Step 1 & 2: `partial1Pos d (x, x) = 0` and `G (x, x) = 0`
  have hxX : (x, x) ∈ upperHalfPlane := mem_upperHalfPlane.2 le_rfl
  have hGxx_10 : G (x, x) (1, 0) = -partial1Pos d (x, x) := by
    have hm10 := hasRightDirDerivAt_upperHalfPlane hdiff (-1, 0) hxX (by norm_num)
    have hneg : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
    have hp1neg : partial1Neg d (x, x) = -G (x, x) (1, 0) := by
      rw [partial1Neg_apply, hm10.rightDirDeriv_eq, hneg, map_neg]
    linarith [hp1neg, partial1Pos_diag_eq_partial2Pos hsymm x,
      partial1Neg_diag_eq_partial2Pos hd hdiff x]
  have hmap : Tendsto (fun h : ℝ ↦ (x - h, x)) (𝓝[>] 0) (𝓝[upperHalfPlane] (x, x)) := by
    have hcont : Continuous (fun h : ℝ ↦ (x - h, x)) :=
      (continuous_const.sub continuous_id).prodMk continuous_const
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with (h : ℝ) (hh : 0 < h)
    rw [mem_upperHalfPlane]; dsimp; linarith
  have hp1_lim1 : Tendsto (fun h : ℝ ↦ partial1Pos d (x - h, x)) (𝓝[>] 0)
      (𝓝 (-partial1Pos d (x, x))) := by
    have hG_lim := ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.tendsto _).comp
      ((hG_cont (x, x) hxX).tendsto.comp hmap)
    change Tendsto (fun h ↦ G (x - h, x) (1, 0)) (𝓝[>] 0) (𝓝 (G (x, x) (1, 0))) at hG_lim
    rw [hGxx_10] at hG_lim
    refine hG_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with (h : ℝ) (hh : 0 < h)
    exact (hG_eq_p1 (by linarith)).symm
  have hp1_lim2 : Tendsto (fun h : ℝ ↦ partial1Pos d (x - h, x)) (𝓝[>] 0)
      (𝓝 (partial1Pos d (x, x))) := by
    have hdiff_lim :=
      (((hasRightDirDerivAt_iff _ _ _ _).1 hL).mul
        ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)).add
        (tendsto_const_nhds (x := partial1Pos d (x, x)))
    simp only [id_eq, mul_zero, zero_add] at hdiff_lim
    refine hdiff_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with (h : ℝ) (hh : 0 < h)
    have hpt : (x, x) + h • (-1, 0) = (x - h, x) := by ext <;> simp [sub_eq_add_neg]
    rw [hpt, div_mul_cancel₀ _ hh.ne', sub_add_cancel]
  have hp1_zero : partial1Pos d (x, x) = 0 := by
    have huniq := tendsto_nhds_unique hp1_lim1 hp1_lim2; linarith
  have hp2_zero : partial2Pos d (x, x) = 0 := by
    rw [← partial1Pos_diag_eq_partial2Pos hsymm x]; exact hp1_zero
  have hGxx_01 : G (x, x) (0, 1) = 0 := by
    have h01 := hasRightDirDerivAt_upperHalfPlane hdiff (0, 1) hxX (by norm_num)
    rw [← h01.rightDirDeriv_eq, ← partial2Pos_apply]; exact hp2_zero
  have hGxx_zero : G (x, x) = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, zero_apply]
    rw [hGxx_10, hp1_zero, neg_zero, hGxx_01]; ring
  -- Step 3: Symmetry of `H (x, x)` and relations among `H (x, x) e_i e_j`
  have hH_symm : H (x, x) (1, 0) (0, 1) = H (x, x) (0, 1) (1, 0) := by
    have hH_lim := (hH_cont (x, x) hxX).tendsto.comp hmap
    have heq_on : ∀ᶠ h : ℝ in 𝓝[>] 0,
        H (x - h, x) (1, 0) (0, 1) = H (x - h, x) (0, 1) (1, 0) := by
      filter_upwards [self_mem_nhdsWithin] with (h : ℝ) (hh : 0 < h)
      have hint := mem_interior_upperHalfPlane_of_lt (p := (x - h, x)) (by linarith)
      have hG_at : G =ᶠ[𝓝 (x - h, x)] fderiv ℝ d := by
        filter_upwards [isOpen_interior.mem_nhds hint] with q hq
        exact fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hq)
      have hH_eq : H (x - h, x) = fderiv ℝ (fderiv ℝ d) (x - h, x) := by
        have h1 : H (x - h, x) = fderiv ℝ G (x - h, x) :=
          fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint)
        rw [h1, hG_at.fderiv_eq]
      rw [hH_eq]
      exact ((hC2.contDiffAt (mem_interior_iff_mem_nhds.1 hint)).isSymmSndFDerivAt
        (by simp)).eq (1, 0) (0, 1)
    have h1 := (((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) (1, 0)).continuous).tendsto _).comp hH_lim
    have h2 := (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) (0, 1)).continuous).tendsto _).comp hH_lim
    exact tendsto_nhds_unique (h1.congr' heq_on) h2
  have hdiag_G : ∀ t : ℝ, G (t, t) (1, 1) = 0 := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ (s, s)) (1, 1) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_id t)
    have hcomp : HasDerivWithinAt (d ∘ fun s : ℝ ↦ (s, s)) (G (t, t) (1, 1)) univ t :=
      (hdiff (t, t) (mem_upperHalfPlane.2 le_rfl)).hasFDerivWithinAt.comp_hasDerivWithinAt
        (f := fun s : ℝ ↦ (s, s)) t (hline.hasDerivWithinAt (s := univ))
        (fun s _ ↦ mem_upperHalfPlane.2 le_rfl)
    have hzero_fn : (d ∘ fun s : ℝ ↦ (s, s)) = fun _ ↦ 0 := by ext s; exact hd.self s
    rw [hasDerivWithinAt_univ, hzero_fn] at hcomp
    exact hcomp.unique (hasDerivAt_const t 0)
  have hG_diag : HasDerivAt (G ∘ fun s : ℝ ↦ (s, s)) (H (x, x) (1, 1)) x := by
    have hline : HasDerivAt (fun s : ℝ ↦ (s, s)) (1, 1) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_id x)
    exact hasDerivWithinAt_univ.1 ((hG_diff (x, x) hxX).hasFDerivWithinAt.comp_hasDerivWithinAt
      (f := fun s : ℝ ↦ (s, s)) x (hline.hasDerivWithinAt (s := univ))
      (fun s _ ↦ mem_upperHalfPlane.2 le_rfl))
  have hdiag_H11 : H (x, x) (1, 1) (1, 1) = 0 := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (1, 1)).hasFDerivAt.comp_hasDerivAt x hG_diag
    have hzero_fn : ((ContinuousLinearMap.apply ℝ ℝ (1, 1)) ∘ (G ∘ fun s : ℝ ↦ (s, s))) =
        fun _ ↦ 0 := funext hdiag_G
    rw [hzero_fn] at hcomp; exact hcomp.unique (hasDerivAt_const x 0)
  have hdiag_H10 : H (x, x) (1, 1) (0, 1) = 0 := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt x hG_diag
    have hG01_nonneg : ∀ t : ℝ, 0 ≤ G (t, t) (0, 1) := fun t ↦ by
      have h01 := hasRightDirDerivAt_upperHalfPlane hdiff (p := (t, t)) (0, 1)
        (mem_upperHalfPlane.2 le_rfl) (by norm_num)
      rw [← h01.rightDirDeriv_eq, ← partial2Pos_apply]
      exact partial2Pos_diag_nonneg hd hdiff t
    have hmin : IsLocalMin (fun s : ℝ ↦ G (s, s) (0, 1)) x :=
      Filter.Eventually.of_forall fun s ↦ by dsimp; rw [hGxx_01]; exact hG01_nonneg s
    exact hcomp.deriv.symm.trans hmin.deriv_eq_zero
  set a : ℝ := H (x, x) (1, 0) (1, 0)
  set b : ℝ := H (x, x) (1, 0) (0, 1)
  set c : ℝ := H (x, x) (0, 1) (0, 1)
  have h11_split : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
  have hbc : b + c = 0 := by
    have h := hdiag_H10; rw [h11_split] at h; simp only [map_add, add_apply] at h; exact h
  have habc : a + b + b + c = 0 := by
    have h := hdiag_H11; rw [h11_split] at h; simp only [map_add, add_apply] at h
    rw [← hH_symm] at h; change a + b + (b + c) = 0 at h; linarith
  have ha_eq_c : a = c := by linarith
  have hb_eq_neg_c : b = -c := by linarith
  -- Step 4: `c = 0` via `f(t) = d(x, x + t)` and triangle inequality on `[x, x + t, x + 2t]`
  have hf_deriv1 : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun s ↦ d (x, x + s)) (G (x, x + t) (0, 1)) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_diag_ray x 0 1 (by norm_num) hdiff (fun s ↦ by ext <;> ring) ht
  have hf_deriv2 : HasDerivWithinAt (fun s ↦ G (x, x + s) (0, 1)) c (Ici 0) 0 :=
    hasDerivWithinAt_fderiv_diag_ray x 0 1 (by norm_num) hG_diff
      (fun s ↦ by ext <;> ring) (0, 1)
  have hc_nonneg : 0 ≤ c :=
    nonneg_second_derivWithin_Ici (fun t _ ↦ hd.nonneg x (x + t))
      (by simp [hd.self x]) hf_deriv1 (by simp [hGxx_01]) hf_deriv2
  have hφ_deriv1 : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun s ↦ d (x + s, x + 2 * s)) (G (x + t, x + 2 * t) (1, 2))
        (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_diag_ray x 1 2 (by norm_num) hdiff (fun s ↦ by ext <;> ring) ht
  have hH12 : H (x, x) (1, 2) (1, 2) = c := by
    have h12_split : ((1 : ℝ), (2 : ℝ)) = (1, 0) + (2 : ℝ) • (0, 1) := by ext <;> simp
    rw [h12_split]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← hH_symm]
    change a + 2 * b + 2 * (b + 2 * c) = c; linarith
  have hφ_deriv2 : HasDerivWithinAt (fun s ↦ G (x + s, x + 2 * s) (1, 2)) c (Ici 0) 0 := by
    have hray := hasDerivWithinAt_fderiv_diag_ray x 1 2 (by norm_num) hG_diff
      (F := fun s ↦ (x + s, x + 2 * s)) (fun s ↦ by ext <;> ring) (1, 2)
    rwa [hH12] at hray
  have hf2_deriv1 : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun s ↦ d (x, x + 2 * s)) (2 * G (x, x + 2 * t) (0, 1)) (Ici 0) t := by
    intro t ht
    have hray := hasDerivWithinAt_diag_ray x 0 2 (by norm_num) hdiff
      (F := fun s ↦ (x, x + 2 * s)) (fun s ↦ by ext <;> ring) ht
    have h02 : ((0 : ℝ), (2 : ℝ)) = (2 : ℝ) • (0, 1) := by ext <;> simp
    rwa [h02, map_smul, smul_eq_mul] at hray
  have hf2_deriv2 : HasDerivWithinAt (fun s ↦ 2 * G (x, x + 2 * s) (0, 1)) (4 * c) (Ici 0) 0 := by
    have hray := (hasDerivWithinAt_fderiv_diag_ray x 0 2 (by norm_num) hG_diff
      (F := fun s ↦ (x, x + 2 * s)) (fun s ↦ by ext <;> ring) (0, 1)).const_mul 2
    have h02 : ((0 : ℝ), (2 : ℝ)) = (2 : ℝ) • (0, 1) := by ext <;> simp
    have hval : 2 * (H (x, x) (0, 2) (0, 1)) = 4 * c := by
      rw [h02, map_smul, smul_apply, smul_eq_mul]; change 2 * (2 * c) = 4 * c; ring
    rwa [hval] at hray
  have hψ_nonneg : ∀ t ≥ (0 : ℝ),
      0 ≤ d (x, x + t) + d (x + t, x + 2 * t) - d (x, x + 2 * t) := fun t _ ↦ by
    linarith [hd.triangle x (x + t) (x + 2 * t)]
  have hψ_deriv1 : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun s ↦ d (x, x + s) + d (x + s, x + 2 * s) - d (x, x + 2 * s))
        (G (x, x + t) (0, 1) + G (x + t, x + 2 * t) (1, 2) - 2 * G (x, x + 2 * t) (0, 1))
        (Ici 0) t :=
    fun t ht ↦ ((hf_deriv1 t ht).add (hφ_deriv1 t ht)).sub (hf2_deriv1 t ht)
  have hψ_deriv2 :
      HasDerivWithinAt
        (fun s ↦ G (x, x + s) (0, 1) + G (x + s, x + 2 * s) (1, 2) -
          2 * G (x, x + 2 * s) (0, 1))
        (c + c - 4 * c) (Ici 0) 0 :=
    (hf_deriv2.add hφ_deriv2).sub hf2_deriv2
  have hc_le : 0 ≤ c + c - 4 * c :=
    nonneg_second_derivWithin_Ici hψ_nonneg (by simp [hd.self x]) hψ_deriv1
      (by simp [hGxx_zero]) hψ_deriv2
  have hc_zero : c = 0 := by linarith
  have ha_zero : a = 0 := by linarith
  -- Step 5: `L = 0`
  have hL_zero : L = 0 := by
    have hG_m10 : HasRightDirDerivAt (fun p ↦ G p (1, 0)) (x, x) (-1, 0)
        (H (x, x) (-1, 0) (1, 0)) := by
      have happ := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasFDerivWithinAt
        (x, x) (hG_diff (x, x) hxX).hasFDerivWithinAt
      refine hasRightDirDerivAt_of_hasFDerivWithinAt happ ?_
      filter_upwards [self_mem_nhdsWithin] with (h : ℝ) (hh : 0 < h)
      rw [mem_upperHalfPlane]; dsimp; linarith
    have hval : H (x, x) (-1, 0) (1, 0) = 0 := by
      have hneg : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
      rw [hneg]; simp only [map_neg, neg_apply]; change -a = 0; linarith
    rw [hval] at hG_m10
    have hcongr : (fun h : ℝ ↦ (partial1Pos d ((x, x) + h • (-1, 0)) -
          partial1Pos d (x, x)) / h)
        =ᶠ[𝓝[>] 0]
        fun h : ℝ ↦ (G ((x, x) + h • (-1, 0)) (1, 0) - G (x, x) (1, 0)) / h := by
      filter_upwards [self_mem_nhdsWithin] with (h : ℝ) (hh : 0 < h)
      have hpt : (x, x) + h • (-1, 0) = (x - h, x) := by ext <;> simp [sub_eq_add_neg]
      rw [hpt, hG_eq_p1 (by linarith), hp1_zero, hGxx_zero, zero_apply]
    exact tendsto_nhds_unique ((hasRightDirDerivAt_iff _ _ _ _).1 hL |>.congr' hcongr)
      ((hasRightDirDerivAt_iff _ _ _ _).1 hG_m10)
  -- Step 6: `partial1 (partial1 d) (x, y) ≤ 0` for `x ≠ y`, and `L ≤ M`
  have hp11_nonpos : ∀ y : ℝ, x ≠ y → partial1 (partial1 d) (x, y) ≤ 0 := by
    intro y hxy
    have hC2_xy : ContDiffAt ℝ 2 d (x, y) := contDiffAt_of_ne hsymm hC2 hxy
    let F : ℝ → ℝ := fun t ↦ d (t, y)
    have hF_C2 : ContDiffAt ℝ 2 F x := hC2_xy.comp x (contDiffAt_id.prodMk contDiffAt_const)
    have hF_slope := tendsto_symm_second_diff_of_contDiffAt hF_C2
    have hF_p11 : deriv (deriv F) x = partial1 (partial1 d) (x, y) := by
      have heq_p1 : deriv F =ᶠ[𝓝 x] fun s : ℝ ↦ partial1 d (s, y) := by
        filter_upwards [hF_C2.eventually (by decide)] with s _; rw [partial1_def]
      rw [heq_p1.deriv_eq, partial1_def]
    rw [hF_p11] at hF_slope
    have hdiag_pos : Tendsto (fun h : ℝ ↦ d (x, x + h) / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa [hc_zero] using
        tendsto_div_sq_of_hasDerivWithinAt (by simp [hd.self x]) hf_deriv1
          (by simp [hGxx_01]) hf_deriv2
    have hg_deriv1 : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun s ↦ d (x - s, x))
        (G (x - t, x) (-1, 0)) (Ici 0) t :=
      fun t ht ↦ hasDerivWithinAt_diag_ray x (-1) 0 (by norm_num) hdiff
        (fun s ↦ by ext <;> ring) ht
    have hGxx_m10 : G (x, x) (-1, 0) = 0 := by simp [hGxx_zero]
    have hHmm : H (x, x) (-1, 0) (-1, 0) = 0 := by
      have hneg : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
      rw [hneg]; simp only [map_neg, neg_apply, neg_neg]; exact ha_zero
    have hg_deriv2 : HasDerivWithinAt (fun s ↦ G (x - s, x) (-1, 0)) 0 (Ici 0) 0 := by
      have hray := hasDerivWithinAt_fderiv_diag_ray x (-1) 0 (by norm_num) hG_diff
        (F := fun s ↦ (x - s, x)) (fun s ↦ by ext <;> ring) (-1, 0)
      rwa [hHmm] at hray
    have hdiag_neg : Tendsto (fun h : ℝ ↦ d (x, x - h) / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hsymm_fn : (fun h : ℝ ↦ d (x, x - h) / h ^ 2) = fun h : ℝ ↦ d (x - h, x) / h ^ 2 := by
        ext h; rw [hd.symm x (x - h)]
      rw [hsymm_fn]
      simpa using tendsto_div_sq_of_hasDerivWithinAt (by simp [hd.self x]) hg_deriv1
        (by simp [hGxx_m10]) hg_deriv2
    have hrhs : Tendsto (fun h : ℝ ↦ (d (x, x + h) + d (x, x - h) - 2 * d (x, x)) / h ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hsum := hdiag_pos.add hdiag_neg
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _; rw [hd.self x]; ring
    refine le_of_tendsto_of_tendsto hF_slope hrhs ?_
    exact Filter.Eventually.of_forall fun h ↦ second_order_finite_diff_le hd x y h
  have hLM : ∀ y M : ℝ, HasRightDirDerivAt (partial1Pos d) (x, y) (-1, 0) M → L ≤ M := by
    intro y M hM
    rw [hL_zero]
    by_cases hxy : x = y
    · subst hxy; rw [hL.unique hM] at hL_zero; linarith
    · have hC2_xy : ContDiffAt ℝ 2 d (x, y) := contDiffAt_of_ne hsymm hC2 hxy
      have hp1_eq : partial1Pos d =ᶠ[𝓝 (x, y)] partial1 d := by
        filter_upwards [isOpen_compl_diagSet.mem_nhds (mem_compl_diagSet.2 hxy)] with q hq
        have hdq := differentiableAt_of_ne hsymm hdiff (mem_compl_diagSet.1 hq)
        rw [partial1Pos_eq_fderiv_of_differentiableAt hdq, partial1_eq_fderiv hdq]
      have hp1_C1 : ContDiffAt ℝ 1 (partial1 d) (x, y) := contDiffAt_one_partial1 hC2_xy
      have hp1pos_diff : HasFDerivAt (partial1Pos d) (fderiv ℝ (partial1 d) (x, y)) (x, y) :=
        (hp1_C1.differentiableAt (by decide)).hasFDerivAt.congr_of_eventuallyEq hp1_eq
      have hM' : HasRightDirDerivAt (partial1Pos d) (x, y) (-1, 0)
          (fderiv ℝ (partial1 d) (x, y) (-1, 0)) :=
        hasRightDirDerivAt_of_hasFDerivAt hp1pos_diff
      have hM_val : M = -partial1 (partial1 d) (x, y) := by
        rw [hM.unique hM']
        have hneg : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
        rw [hneg, map_neg, partial1_eq_fderiv (hp1_C1.differentiableAt (by decide))]
      rw [hM_val]
      linarith [hp11_nonpos y hxy]
  exact ⟨hp1_zero, hL_zero, hLM, hp11_nonpos⟩

/-- Companion sharp second-order bound for `∂₁⁺(∂₁⁻ d)(x, x)` along the upper half-plane ray:
if `d` is a distance on `ℝ` with `d|_X` twice continuously differentiable
(`ContDiffOn ℝ 2 d upperHalfPlane`) and `HasRightDirDerivAt (partial1Neg d) (x, x) (1, 0) L`, then
`∂₁⁻ d(x, x) = 0`, `L = 0`, and `∂₁₁ d(x, y) ≤ -L` for all `y ≠ x`. -/
theorem second_order_diag_le_of_hasRightDirDerivAt_partial1Neg {d : ℝ × ℝ → ℝ}
    (hd : IsDistance d) (hC2 : ContDiffOn ℝ 2 d upperHalfPlane)
    {x L : ℝ} (hL : HasRightDirDerivAt (partial1Neg d) (x, x) (1, 0) L) :
    partial1Neg d (x, x) = 0 ∧ L = 0 ∧
      (∀ y : ℝ, x ≠ y → partial1 (partial1 d) (x, y) ≤ -L) := by
  let d' : ℝ × ℝ → ℝ := fun p ↦ d (-p.1, -p.2)
  have hd' : IsDistance d' :=
    (isDistance_iff d').2 ⟨fun u v ↦ hd.nonneg (-u) (-v),
      fun u v ↦ (hd.eq_zero_iff (-u) (-v)).trans neg_inj,
      fun u v ↦ hd.symm (-u) (-v),
      fun u v w ↦ hd.triangle (-u) (-v) (-w)⟩
  have hC2_lower : ContDiffOn ℝ 2 d lowerHalfPlane :=
    contDiffOn_lowerHalfPlane_of_symm hd.isSymmetricDist hC2
  have hneg_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) :=
    contDiff_fst.neg.prodMk contDiff_snd.neg
  have hC2' : ContDiffOn ℝ 2 d' upperHalfPlane :=
    hC2_lower.comp hneg_cd.contDiffOn fun p hp ↦
      mem_lowerHalfPlane.2 (neg_le_neg (mem_upperHalfPlane.1 hp))
  have hp1_eq : ∀ u v : ℝ, partial1Pos d' (u, v) = partial1Neg d (-u, -v) := by
    intro u v
    rw [partial1Pos_apply, partial1Neg_apply, rightDirDeriv_def, rightDirDeriv_def]
    congr 1
    ext h
    dsimp [d']
    congr 1
    ext <;> dsimp <;> ring
  have hL' : HasRightDirDerivAt (partial1Pos d') (-x, -x) (-1, 0) L := by
    rw [hasRightDirDerivAt_iff] at hL ⊢
    refine hL.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    have h1 : (-x, -x) + h • (-1, 0) = (-(x + h), -x) := by ext <;> dsimp <;> ring
    have h2 : (x, x) + h • (1, 0) = (x + h, x) := by ext <;> simp
    rw [h1, h2, hp1_eq, hp1_eq, neg_neg, neg_neg]
  obtain ⟨hp1'_zero, hL_zero, _, hp11'_nonpos⟩ :=
    second_order_diag_le_of_hasRightDirDerivAt hd' hC2' hL'
  have hp1neg_zero : partial1Neg d (x, x) = 0 := by
    have h0 := hp1_eq (-x) (-x)
    rw [hp1'_zero] at h0
    simp only [neg_neg] at h0
    exact h0.symm
  refine ⟨hp1neg_zero, hL_zero, fun y hxy ↦ ?_⟩
  have hneg_ne : -x ≠ -y := fun h ↦ hxy (neg_inj.1 h)
  have hle := hp11'_nonpos (-y) hneg_ne
  have hC2_xy : ContDiffAt ℝ 2 d (x, y) := contDiffAt_of_ne hd.isSymmetricDist hC2 hxy
  have hp1_C1 : ContDiffAt ℝ 1 (partial1 d) (x, y) := contDiffAt_one_partial1 hC2_xy
  have hp1_neg_near : (fun s : ℝ ↦ partial1 d' (s, -y)) =ᶠ[𝓝 (-x)]
      fun s : ℝ ↦ -partial1 d (-s, y) := by
    have hmem : (-x, -y) ∈ diagSetᶜ := mem_compl_diagSet.2 hneg_ne
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, -y)) (-x) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (isOpen_compl_diagSet.mem_nhds hmem)] with s hs
    have hs_ne : s ≠ -y := mem_compl_diagSet.1 hs
    have hsy : -s ≠ y := fun h ↦ hs_ne (by linarith)
    have hdiff_sy : DifferentiableAt ℝ d (-s, y) :=
      differentiableAt_of_ne hd.isSymmetricDist (hC2.differentiableOn (by decide)) hsy
    have hdiff_s' : DifferentiableAt ℝ d' (s, -y) :=
      differentiableAt_of_ne hd'.isSymmetricDist (hC2'.differentiableOn (by decide)) hs_ne
    rw [partial1_eq_fderiv hdiff_s', partial1_eq_fderiv hdiff_sy]
    have harg1 : HasDerivAt (fun t : ℝ ↦ (t, -y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (-y))
    have hline1 := hdiff_s'.hasFDerivAt.comp_hasDerivAt s harg1
    have harg2 : HasDerivAt (fun t : ℝ ↦ (-t, y)) (-1, 0) s :=
      (hasDerivAt_neg s).prodMk (hasDerivAt_const s y)
    have hline2 := hdiff_sy.hasFDerivAt.comp_hasDerivAt s harg2
    have heq_fn : (d' ∘ fun t : ℝ ↦ (t, -y)) = d ∘ fun t : ℝ ↦ (-t, y) := by
      ext t; dsimp [d']; rw [neg_neg]
    rw [heq_fn] at hline1
    have hneg1 : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
    rw [hline1.unique hline2, hneg1, map_neg]
  have hp1_line : HasDerivAt (fun t : ℝ ↦ partial1 d (t, y)) (partial1 (partial1 d) (x, y)) x := by
    have hdiff_p1 : DifferentiableAt ℝ (partial1 d) (x, y) :=
      hp1_C1.differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun t : ℝ ↦ partial1 d (t, y))
        (fderiv ℝ (partial1 d) (x, y) (1, 0)) x :=
      hdiff_p1.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    rwa [← partial1_eq_fderiv hdiff_p1] at hcomp
  have hp1_line' : HasDerivAt (fun t : ℝ ↦ partial1 d (t, y))
      (partial1 (partial1 d) (x, y)) (- -x) := by
    rw [neg_neg]; exact hp1_line
  have hp1_comp : HasDerivAt (fun s : ℝ ↦ -partial1 d (-s, y))
      (partial1 (partial1 d) (x, y)) (-x) :=
    (hp1_line'.comp (-x) (hasDerivAt_neg (-x))).neg.congr_deriv (by ring)
  have hp11_eq : partial1 (partial1 d') (-x, -y) = partial1 (partial1 d) (x, y) := by
    rw [partial1_def, hp1_neg_near.deriv_eq, hp1_comp.deriv]
  rw [hp11_eq] at hle
  rw [hL_zero, neg_zero]
  exact hle

/-- Non-vacuity witness for `second_order_diag_le_of_hasRightDirDerivAt`: `cubicDist` satisfies
`HasRightDirDerivAt (partial1Pos cubicDist) (0, 0) (-1, 0) 0`. -/
theorem hasRightDirDerivAt_partial1Pos_cubicDist_zero :
    HasRightDirDerivAt (partial1Pos cubicDist) (0, 0) (-1, 0) 0 := by
  rw [hasRightDirDerivAt_iff]
  have hslope : Tendsto (fun h : ℝ ↦ (-3 : ℝ) * h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.const_mul (-3 : ℝ)).tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with (h : ℝ) (hh : 0 < h)
  have hpt : ((0 : ℝ), (0 : ℝ)) + h • (-1, 0) = (-h, 0) := by ext <;> simp
  have hint : (-h, (0 : ℝ)) ∈ interior upperHalfPlane :=
    mem_interior_upperHalfPlane_of_lt (by linarith)
  have hsmooth : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.2 ^ 3 - p.1 ^ 3) :=
    (contDiff_snd.pow 3).sub (contDiff_fst.pow 3)
  have heq : cubicDist =ᶠ[𝓝 (-h, (0 : ℝ))] fun p : ℝ × ℝ ↦ p.2 ^ 3 - p.1 ^ 3 := by
    filter_upwards [isOpen_interior.mem_nhds hint] with p hp
    have hpX : p ∈ upperHalfPlane := interior_subset hp
    rw [mem_upperHalfPlane] at hpX
    have hpow : p.1 ^ 3 ≤ p.2 ^ 3 := ((by decide : Odd 3).strictMono_pow).monotone hpX
    rw [cubicDist_apply, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hpow)]
  have hderiv : HasDerivAt (fun s : ℝ ↦ (0 : ℝ) ^ 3 - s ^ 3) (-3 * (-h) ^ 2) (-h) := by
    have hsub := ((hasDerivAt_id (-h)).fun_pow 3).const_sub ((0 : ℝ) ^ 3)
    exact hsub.congr_deriv (by dsimp; ring)
  have hd_at : DifferentiableAt ℝ cubicDist (-h, 0) :=
    (hsmooth.differentiable (by decide) (-h, 0)).congr_of_eventuallyEq heq
  have hp1_val : partial1Pos cubicDist (-h, 0) = -3 * h ^ 2 := by
    rw [partial1Pos_eq_fderiv_of_differentiableAt hd_at, ← partial1_eq_fderiv hd_at, partial1_def]
    have hline : (fun s : ℝ ↦ cubicDist (s, 0)) =ᶠ[𝓝 (-h)] fun s : ℝ ↦ (0 : ℝ) ^ 3 - s ^ 3 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually heq
    rw [hline.deriv_eq, hderiv.deriv]; ring
  rw [hpt, hp1_val, partial1Pos_cubicDist_zero]
  have hne : h ≠ 0 := hh.ne'
  field_simp [hne]; ring

/-- Non-vacuity witness for `second_order_diag_le_of_hasRightDirDerivAt_partial1Neg`: `cubicDist`
satisfies `HasRightDirDerivAt (partial1Neg cubicDist) (0, 0) (1, 0) 0`. -/
theorem hasRightDirDerivAt_partial1Neg_cubicDist_zero :
    HasRightDirDerivAt (partial1Neg cubicDist) (0, 0) (1, 0) 0 := by
  have hsymm_neg : ∀ u v : ℝ,
      partial1Pos (fun p : ℝ × ℝ ↦ cubicDist (-p.1, -p.2)) (u, v) =
        partial1Neg cubicDist (-u, -v) := by
    intro u v
    rw [partial1Pos_apply, partial1Neg_apply, rightDirDeriv_def, rightDirDeriv_def]
    congr 1
    ext h
    congr 1
    ext <;> dsimp <;> ring
  have hcubic_neg : (fun p : ℝ × ℝ ↦ cubicDist (-p.1, -p.2)) = cubicDist := by
    ext p
    rw [cubicDist_apply, cubicDist_apply,
      show (-p.1) ^ 3 - (-p.2) ^ 3 = -(p.1 ^ 3 - p.2 ^ 3) by ring, abs_neg]
  have h := hasRightDirDerivAt_partial1Pos_cubicDist_zero
  rw [hasRightDirDerivAt_iff] at h ⊢
  refine h.congr' (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  have h1 : ((0 : ℝ), (0 : ℝ)) + r • (1, 0) = (r, 0) := by ext <;> simp
  have h2 : ((0 : ℝ), (0 : ℝ)) + r • (-1, 0) = (-r, 0) := by ext <;> dsimp <;> ring
  have h3 := hsymm_neg (-r) 0
  rw [hcubic_neg, neg_neg, neg_zero] at h3
  rw [h1, h2, ← h3, partial1Neg_cubicDist_zero, partial1Pos_cubicDist_zero]

/-- Valid part of Remark L1437 (`DR.tex` line 1437): wherever `d` is `C²` at `p`,
`HasRightDirDerivAt (partial1Neg d) p (1, 0) (-partial1 (partial1 d) p)`. -/
theorem hasRightDirDerivAt_partial1Neg_of_contDiffAt {d : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : ContDiffAt ℝ 2 d p) :
    HasRightDirDerivAt (partial1Neg d) p (1, 0) (-partial1 (partial1 d) p) := by
  have hp1_eq : partial1Neg d =ᶠ[𝓝 p] -partial1 d := by
    filter_upwards [hd.eventually (by decide)] with q hq
    have hdq := hq.differentiableAt (by norm_num)
    change partial1Neg d q = -partial1 d q
    rw [partial1Neg_eq_neg_fderiv_of_differentiableAt hdq, partial1_eq_fderiv hdq]
  have hp1_C1 : ContDiffAt ℝ 1 (partial1 d) p := contDiffAt_one_partial1 hd
  have hneg_diff : HasFDerivAt (partial1Neg d) (-fderiv ℝ (partial1 d) p) p :=
    (hp1_C1.differentiableAt (by decide)).hasFDerivAt.neg.congr_of_eventuallyEq hp1_eq
  have hlim := hasRightDirDerivAt_of_hasFDerivAt (v := (1, 0)) hneg_diff
  simpa [partial1_eq_fderiv (hp1_C1.differentiableAt (by decide))] using hlim

/-- Valid part of Remark L1437 (`DR.tex` line 1437) under `d|_X` being `C²` and symmetry:
for `x ≠ y`,
`HasRightDirDerivAt (partial1Neg d) (x, y) (1, 0) (-partial1 (partial1 d) (x, y))`. -/
theorem hasRightDirDerivAt_partial1Neg_of_ne {d : ℝ × ℝ → ℝ}
    (hsymm : IsSymmetricDist d) (hd : ContDiffOn ℝ 2 d upperHalfPlane)
    {x y : ℝ} (hxy : x ≠ y) :
    HasRightDirDerivAt (partial1Neg d) (x, y) (1, 0) (-partial1 (partial1 d) (x, y)) :=
  hasRightDirDerivAt_partial1Neg_of_contDiffAt (contDiffAt_of_ne hsymm hd hxy)

end Papers.arxiv_2305_13251

end
