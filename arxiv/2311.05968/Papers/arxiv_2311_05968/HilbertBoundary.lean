module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_05968/README.md.
-/

public import Papers.arxiv_2311_05968.HilbertGeometry

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Boundary Behavior and Non-Uniqueness of Geodesics in Planar Hilbert Geometry

This module develops the boundary geometry of a planar Hilbert domain `(HilbertPoint U, dist)`
required for Section 5 (Theorem `\ref{nonisometric}`) of Charalampos Charitos, Ioannis
Papadoperakis, and Georgios Tsapogas, *Geometries on Polygons in the unit disc*
(`arXiv:2311.05968`), under standard Lean axioms:
- `tendsto_hilbertDist_atTop_of_tendsto_frontier`: $d_{\mathcal{H}}(x, y_n) \to \infty$ as
  $y_n \to p \in \partial U$.
- `tendsto_hilbertDist_chord_atTop_of_interior`: $d_{\mathcal{H}}(x_n, y_n) \to \infty$ when
  $x_n \to p$, $y_n \to q \in \partial U$ and the open chord $(p, q)$ lies in $U$.
- `exists_tendsto_frontier_of_tendsto_hilbertDist_atTop` and
  `openSegment_subset_or_subset_frontier_of_mem_frontier`.
- `not_isUniquelyGeodesicSpace_of_two_noncollinear_boundary_segments`: if $\partial U$ contains
  two non-collinear non-degenerate Euclidean segments, then `(HilbertPoint U, dist)` is not
  uniquely geodesic.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

section BoundaryGeometry

variable (U : BoundedOpenConvexDomain)

private def det2B (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma exists_smul_of_det2B_eq_zero {u v : ℂ} (hv : v ≠ 0) (h : det2B u v = 0) :
    ∃ t : ℝ, u = t • v := by
  have hv2 : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    intro h0; apply hv; apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;>
      nlinarith [sq_nonneg v.re, sq_nonneg v.im]
  refine ⟨(u.re * v.re + u.im * v.im) / (v.re ^ 2 + v.im ^ 2), ?_⟩
  apply Complex.ext <;> simp only [Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero]
  · unfold det2B at h; field_simp [hv2]; linear_combination v.im * h
  · unfold det2B at h; field_simp [hv2]; linear_combination -v.re * h

private lemma det2B_eq_zero_iff_collinear (x y z : ℂ) :
    det2B (x - y) (z - y) = 0 ↔ Collinear ℝ ({x, y, z} : Set ℂ) := by
  constructor
  · intro hdet
    by_cases hxy : x = y
    · subst hxy; rw [show ({x, x, z} : Set ℂ) = ({x, z} : Set ℂ) by ext w; simp]
      exact collinear_pair ℝ x z
    · have hdet' : det2B (z - y) (x - y) = 0 := by unfold det2B at hdet ⊢; linarith
      obtain ⟨c, hc⟩ := exists_smul_of_det2B_eq_zero (sub_ne_zero.mpr hxy) hdet'
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨y, x - y, fun w hw ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨c, by rw [vadd_eq_add, add_comm]; exact eq_add_of_sub_eq' hc⟩
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, d, hd⟩ := hcol
    obtain ⟨tx, htx⟩ := hd x (by simp); obtain ⟨ty, hty⟩ := hd y (by simp)
    obtain ⟨tz, htz⟩ := hd z (by simp)
    have hxy : x - y = (tx - ty) • d := by
      rw [htx, hty, vadd_eq_add, vadd_eq_add, sub_smul]; abel
    have hzy : z - y = (tz - ty) • d := by
      rw [htz, hty, vadd_eq_add, vadd_eq_add, sub_smul]; abel
    rw [hxy, hzy]; unfold det2B
    simp only [Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, zero_mul, sub_zero, add_zero]; ring

private theorem tendsto_hilbertDist_atTop_of_tendsto_frontier_aux {p q m : ℂ}
    (hq : q ∈ frontier U.carrier) (hpq : p ≠ q) (hm : m ∈ U.carrier)
    {c : ℝ} (hc1 : c < 1) (hm_eq : m = (1 - c) • p + c • q)
    {x y : ℕ → HilbertPoint U}
    (hx : Tendsto (fun n ↦ (x n).val) atTop (𝓝 p))
    (hy : Tendsto (fun n ↦ (y n).val) atTop (𝓝 q)) :
    Tendsto (fun n ↦ hilbertDist U (x n) (y n)) atTop atTop := by
  have hne : ∀ᶠ n in atTop, x n ≠ y n := by
    filter_upwards [(hy.sub hx).eventually_ne (sub_ne_zero.mpr hpq.symm)] with n hn h
    exact hn (sub_eq_zero.mpr (congrArg HilbertPoint.val h.symm))
  have htp : Tendsto (fun n ↦ tPos U (x n) (y n) - 1) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; by_contra hnot; rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ n in atTop, (x n).val + (1 + ε) • ((y n).val - (x n).val) ∈
        closure U.carrier := by
      refine (hnot.and_eventually hne).mono fun n ⟨hn1, hxy⟩ ↦ ?_
      have htp1 : 1 < tPos U (x n) (y n) := one_lt_tPos U hxy
      have hge : ε ≤ tPos U (x n) (y n) - 1 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at hn1; linarith
      have hle_ray : 1 + ε ≤ U.rayExitTime (x n).val ((y n).val - (x n).val) := by
        rw [← tPos_def]; linarith
      exact (U.mem_closure_iff_le_rayExitTime (x n).mem
        (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy.symm)) (by linarith)).mpr hle_ray
    have hr : p + (1 + ε) • (q - p) ∈ closure U.carrier :=
      isClosed_closure.mem_of_frequently_of_tendsto hfreq
        (hx.add (tendsto_const_nhds.smul (hy.sub hx)))
    have hq_mem : q ∈ U.carrier := by
      set t : ℝ := (1 - c) / (1 - c + ε)
      have hden : 1 - c + ε ≠ 0 := by linarith
      have hcomb : (1 - t) • m + t • (p + (1 + ε) • (q - p)) = q := by
        rw [hm_eq]; unfold t
        have h1 : (1 - (1 - c) / (1 - c + ε)) * (1 - c) +
            ((1 - c) / (1 - c + ε)) * (1 - (1 + ε)) = 0 := by
          field_simp [hden]; ring
        have h2 : (1 - (1 - c) / (1 - c + ε)) * c +
            ((1 - c) / (1 - c + ε)) * (1 + ε) = 1 := by
          field_simp [hden]; ring
        calc (1 - (1 - c) / (1 - c + ε)) • ((1 - c) • p + c • q) +
              ((1 - c) / (1 - c + ε)) • (p + (1 + ε) • (q - p))
            = ((1 - (1 - c) / (1 - c + ε)) * (1 - c) +
                ((1 - c) / (1 - c + ε)) * (1 - (1 + ε))) • p +
              ((1 - (1 - c) / (1 - c + ε)) * c +
                ((1 - c) / (1 - c + ε)) * (1 + ε)) • q := by module
          _ = (0 : ℝ) • p + (1 : ℝ) • q := by rw [h1, h2]
          _ = q := by simp
      rw [← hcomb]
      exact U.mem_of_mem_of_mem_closure hm hr
        (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
    rw [U.frontier_eq] at hq; exact hq.2 hq_mem
  rw [tendsto_atTop]; intro M
  set B : ℝ := max M 0; set ε : ℝ := 1 / (Real.exp (2 * B) + 1)
  have hε : 0 < ε := div_pos zero_lt_one (by positivity)
  filter_upwards [hne, htp.eventually (Metric.ball_mem_nhds 0 hε)] with n hn hball
  have htp1 : 0 < tPos U (x n) (y n) - 1 := sub_pos.mpr (one_lt_tPos U hn)
  have htn0 : 0 < tNeg U (x n) (y n) := tNeg_pos U hn
  have hball' : tPos U (x n) (y n) - 1 < ε := by
    have hdist : dist (tPos U (x n) (y n) - 1) 0 < ε := Metric.mem_ball.mp hball
    rwa [Real.dist_eq, sub_zero, abs_of_pos htp1] at hdist
  have hcr : Real.exp (2 * B) < hilbertCrossRatio U (x n) (y n) := by
    classical
    rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h))]
    have h1 : 1 < (1 + tNeg U (x n) (y n)) / tNeg U (x n) (y n) := by
      rw [one_lt_div htn0]; linarith
    have h2 : Real.exp (2 * B) < tPos U (x n) (y n) / (tPos U (x n) (y n) - 1) := by
      rw [lt_div_iff₀ htp1]
      have hmul : (tPos U (x n) (y n) - 1) * (Real.exp (2 * B) + 1) < 1 := by
        calc (tPos U (x n) (y n) - 1) * (Real.exp (2 * B) + 1)
            < ε * (Real.exp (2 * B) + 1) := mul_lt_mul_of_pos_right hball' (by positivity)
          _ = 1 := by unfold ε; field_simp [show Real.exp (2 * B) + 1 ≠ 0 by positivity]
      linarith [Real.exp_pos (2 * B)]
    have hrew : ((1 + tNeg U (x n) (y n)) * tPos U (x n) (y n)) /
        (tNeg U (x n) (y n) * (tPos U (x n) (y n) - 1)) =
        ((1 + tNeg U (x n) (y n)) / tNeg U (x n) (y n)) *
          (tPos U (x n) (y n) / (tPos U (x n) (y n) - 1)) := by
      rw [div_mul_div_comm]
    rw [hrew]; nlinarith [Real.exp_pos (2 * B)]
  rw [hilbertDist_eq_half_log_crossRatio]
  have hlog := Real.log_lt_log (Real.exp_pos (2 * B)) hcr
  rw [Real.log_exp] at hlog; linarith [le_max_left M 0]

/-- As `y n → p ∈ frontier U.carrier`, `hilbertDist U x (y n) → ∞`. -/
theorem tendsto_hilbertDist_atTop_of_tendsto_frontier (x : HilbertPoint U)
    {y : ℕ → HilbertPoint U} {p : ℂ} (hp : p ∈ frontier U.carrier)
    (hy : Tendsto (fun n ↦ (y n).val) atTop (𝓝 p)) :
    Tendsto (fun n ↦ hilbertDist U x (y n)) atTop atTop := by
  have hpx : x.val ≠ p := by rw [U.frontier_eq] at hp; exact fun h ↦ hp.2 (h ▸ x.mem)
  exact tendsto_hilbertDist_atTop_of_tendsto_frontier_aux U hp hpx x.mem
    (c := 0) zero_lt_one (by simp) tendsto_const_nhds hy

/-- If `p, q ∈ frontier U.carrier` are distinct boundary points with
`openSegment ℝ p q ⊆ U.carrier`, and `x n → p`, `y n → q`, then
`hilbertDist U (x n) (y n) → ∞`. -/
theorem tendsto_hilbertDist_chord_atTop_of_interior {p q : ℂ}
    (hq : q ∈ frontier U.carrier) (hpq : p ≠ q)
    (hseg : openSegment ℝ p q ⊆ U.carrier)
    {x y : ℕ → HilbertPoint U}
    (hx : Tendsto (fun n ↦ (x n).val) atTop (𝓝 p))
    (hy : Tendsto (fun n ↦ (y n).val) atTop (𝓝 q)) :
    Tendsto (fun n ↦ hilbertDist U (x n) (y n)) atTop atTop :=
  tendsto_hilbertDist_atTop_of_tendsto_frontier_aux U hq hpq
    (hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩)
    (c := 1 / 2) (by norm_num) (by norm_num) hx hy

/-- Along an isometric ray `γ` in `HilbertPoint U`, `dist x₀ (γ t) → ∞` as `t → ∞`. -/
theorem tendsto_hilbertDist_atTop_of_isIsometricRay (x₀ : HilbertPoint U)
    {γ : ℝ → HilbertPoint U} (hγ : Metric.IsIsometricRay γ) :
    Tendsto (fun t : ℝ ↦ dist x₀ (γ t)) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [eventually_ge_atTop (max 0 (M + dist x₀ (γ 0)))] with t ht
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have htri : dist (γ 0) (γ t) ≤ dist (γ 0) x₀ + dist x₀ (γ t) := dist_triangle _ _ _
  have hray : dist (γ 0) (γ t) = t := by
    rw [Metric.isIsometricRay_iff.mp hγ le_rfl ht0, zero_sub, abs_neg, abs_of_nonneg ht0]
  rw [dist_comm (γ 0) x₀] at htri
  linarith [le_max_right (0 : ℝ) (M + dist x₀ (γ 0))]

/-- Any sequence in `HilbertPoint U` diverging in Hilbert distance has a subsequence converging
in `ℂ` to a point of `frontier U.carrier`. -/
theorem exists_tendsto_frontier_of_tendsto_hilbertDist_atTop
    {x₀ : HilbertPoint U} {x : ℕ → HilbertPoint U}
    (hx : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (p : ℂ), StrictMono φ ∧ p ∈ frontier U.carrier ∧
      Tendsto (fun n ↦ (x (φ n)).val) atTop (𝓝 p) := by
  have hcomp : IsCompact (closure U.carrier) := U.isBounded.isCompact_closure
  obtain ⟨p, hp_cl, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun n ↦ subset_closure (x n).mem)
  refine ⟨φ, p, hφ_mono, ?_, hφ_lim⟩
  rw [U.frontier_eq]
  refine ⟨hp_cl, fun hpU ↦ ?_⟩
  have hsub : Tendsto (fun n ↦ (⟨(x (φ n)).val, (x (φ n)).mem⟩ : ↥U.carrier)) atTop
      (𝓝 (⟨p, hpU⟩ : ↥U.carrier)) :=
    tendsto_subtype_rng.mpr hφ_lim
  have hpt : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 (⟨p, hpU⟩ : HilbertPoint U)) :=
    ((continuous_mk_hilbertPoint U).tendsto _).comp hsub
  have hdist_lim : Tendsto (fun n ↦ dist x₀ (x (φ n))) atTop
      (𝓝 (dist x₀ (⟨p, hpU⟩ : HilbertPoint U))) :=
    (continuous_const.dist continuous_id).tendsto _ |>.comp hpt
  exact not_tendsto_atTop_of_tendsto_nhds hdist_lim (hx.comp hφ_mono.tendsto_atTop)

/-- For any two boundary points `p, q ∈ frontier U.carrier`, either the entire open chord
`openSegment ℝ p q` lies inside `U.carrier`, or the entire closed segment `segment ℝ p q`
lies in `frontier U.carrier`. -/
theorem openSegment_subset_or_subset_frontier_of_mem_frontier {p q : ℂ}
    (hp : p ∈ frontier U.carrier) (hq : q ∈ frontier U.carrier) :
    openSegment ℝ p q ⊆ U.carrier ∨ segment ℝ p q ⊆ frontier U.carrier := by
  by_cases h : ∃ z ∈ openSegment ℝ p q, z ∈ U.carrier
  · left
    obtain ⟨z, ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩, hz⟩ := h
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have hp_cl := frontier_subset_closure hp
    have hq_cl := frontier_subset_closure hq
    rcases lt_trichotomy b b₀ with hlt | rfl | hgt
    · have hcomb : (1 - (1 - b / b₀)) • (a₀ • p + b₀ • q) + (1 - b / b₀) • p =
          a • p + b • q := by
        rw [show a₀ = 1 - b₀ by linarith, show a = 1 - b by linarith]
        have h1 : (1 - (1 - b / b₀)) * (1 - b₀) + (1 - b / b₀) = 1 - b := by
          field_simp [hb₀.ne']; ring
        have h2 : (1 - (1 - b / b₀)) * b₀ = b := by field_simp [hb₀.ne']; ring
        calc (1 - (1 - b / b₀)) • ((1 - b₀) • p + b₀ • q) + (1 - b / b₀) • p
            = ((1 - (1 - b / b₀)) * (1 - b₀) + (1 - b / b₀)) • p +
                ((1 - (1 - b / b₀)) * b₀) • q := by module
          _ = (1 - b) • p + b • q := by rw [h1, h2]
      rw [← hcomb]
      exact U.mem_of_mem_of_mem_closure hz hp_cl
        (sub_nonneg.mpr ((div_le_one hb₀).mpr hlt.le))
        (sub_lt_self 1 (div_pos hb hb₀))
    · have ha_eq : a = a₀ := by linarith
      rw [ha_eq]; exact hz
    · have hcomb : (1 - (b - b₀) / a₀) • (a₀ • p + b₀ • q) + ((b - b₀) / a₀) • q =
          a • p + b • q := by
        have h1 : (1 - (b - b₀) / a₀) * a₀ = a := by
          field_simp [ha₀.ne']; linarith
        have h2 : (1 - (b - b₀) / a₀) * b₀ + (b - b₀) / a₀ = b := by
          field_simp [ha₀.ne']; nlinarith
        calc (1 - (b - b₀) / a₀) • (a₀ • p + b₀ • q) + ((b - b₀) / a₀) • q
            = ((1 - (b - b₀) / a₀) * a₀) • p +
                ((1 - (b - b₀) / a₀) * b₀ + (b - b₀) / a₀) • q := by module
          _ = a • p + b • q := by rw [h1, h2]
      rw [← hcomb]
      exact U.mem_of_mem_of_mem_closure hz hq_cl
        (div_nonneg (by linarith) ha₀.le) ((div_lt_one ha₀).mpr (by linarith))
  · right
    push Not at h
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using hq
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        rw [ha1]; simpa using hp
      · rw [U.frontier_eq]
        exact ⟨U.convex.closure (frontier_subset_closure hp) (frontier_subset_closure hq)
          ha hb hab, h _ ⟨a, b, ha_pos, hb_pos, hab, rfl⟩⟩

private lemma line_disjoint_of_segment_subset_frontier {p q : ℂ} (hpq : p ≠ q)
    (hseg : segment ℝ p q ⊆ frontier U.carrier) {z : ℂ} (hz : z ∈ U.carrier) :
    det2B (z - p) (q - p) ≠ 0 := by
  intro hdet
  obtain ⟨t, ht⟩ := exists_smul_of_det2B_eq_zero (sub_ne_zero.mpr hpq.symm) hdet
  have hz_eq : z = p + t • (q - p) := eq_add_of_sub_eq' ht
  have hp_cl := frontier_subset_closure (hseg (left_mem_segment ℝ p q))
  have hq_cl := frontier_subset_closure (hseg (right_mem_segment ℝ p q))
  by_cases ht0 : t < 0
  · have hcomb : (1 - (-t) / (1 - t)) • z + ((-t) / (1 - t)) • q = p := by
      have h1 : (1 - (-t) / (1 - t)) * (1 - t) = 1 := by
        field_simp [show 1 - t ≠ 0 by linarith]; ring
      have h2 : (1 - (-t) / (1 - t)) * t + (-t) / (1 - t) = 0 := by
        field_simp [show 1 - t ≠ 0 by linarith]; ring
      calc (1 - (-t) / (1 - t)) • z + ((-t) / (1 - t)) • q
          = (1 - (-t) / (1 - t)) • (p + t • (q - p)) + ((-t) / (1 - t)) • q := by rw [hz_eq]
        _ = ((1 - (-t) / (1 - t)) * (1 - t)) • p +
            ((1 - (-t) / (1 - t)) * t + (-t) / (1 - t)) • q := by module
        _ = (1 : ℝ) • p + (0 : ℝ) • q := by rw [h1, h2]
        _ = p := by simp
    rw [U.frontier_eq] at hseg
    exact (hseg (left_mem_segment ℝ p q)).2
      (hcomb ▸ U.mem_of_mem_of_mem_closure hz hq_cl
        (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)))
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · rw [U.frontier_eq] at hseg
      exact (hseg ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t,
        by rw [hz_eq]; module⟩).2 hz
    · push Not at ht1
      have hcomb' : (1 - (t - 1) / t) • z + ((t - 1) / t) • p = q := by
        have c1 : (1 - (t - 1) / t) * (1 - t) + (t - 1) / t = 0 := by
          field_simp [show t ≠ 0 by linarith]; ring
        have c2 : (1 - (t - 1) / t) * t = 1 := by field_simp [show t ≠ 0 by linarith]; ring
        calc (1 - (t - 1) / t) • z + ((t - 1) / t) • p
            = (1 - (t - 1) / t) • (p + t • (q - p)) + ((t - 1) / t) • p := by rw [hz_eq]
          _ = ((1 - (t - 1) / t) * (1 - t) + (t - 1) / t) • p +
              ((1 - (t - 1) / t) * t) • q := by module
          _ = (0 : ℝ) • p + (1 : ℝ) • q := by rw [c1, c2]
          _ = q := by simp
      rw [U.frontier_eq] at hseg
      exact (hseg (right_mem_segment ℝ p q)).2
        (hcomb' ▸ U.mem_of_mem_of_mem_closure hz hp_cl
          (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)))

private lemma det2B_aff_comb (p q a b : ℂ) (t : ℝ) :
    det2B (((1 - t) • a + t • b) - p) (q - p) =
      (1 - t) * det2B (a - p) (q - p) + t * det2B (b - p) (q - p) := by
  unfold det2B; simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    zero_mul, sub_zero, add_zero]; ring

private lemma det2B_add_smul (p q a d : ℂ) (t : ℝ) :
    det2B ((a + t • d) - p) (q - p) = det2B (a - p) (q - p) + t * det2B d (q - p) := by
  unfold det2B; simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    zero_mul, sub_zero, add_zero]; ring

private lemma det2B_sub_smul (p q a d : ℂ) (t : ℝ) :
    det2B ((a - t • d) - p) (q - p) = det2B (a - p) (q - p) - t * det2B d (q - p) := by
  unfold det2B; simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero]; ring

private lemma mem_segment_of_det2B_eq_zero_of_norm_le {p q w : ℂ} (hpq : p ≠ q)
    (hw : det2B (w - p) (q - p) = 0)
    (hnorm : ‖w - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)‖ ≤ ‖q - p‖ / 2) :
    w ∈ segment ℝ p q := by
  obtain ⟨t, ht⟩ := exists_smul_of_det2B_eq_zero (sub_ne_zero.mpr hpq.symm) hw
  have hw_eq : w = p + t • (q - p) := eq_add_of_sub_eq' ht
  have hdiff : w - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) = (t - 1 / 2) • (q - p) := by
    rw [hw_eq, sub_smul]; module
  rw [hdiff, norm_smul, Real.norm_eq_abs] at hnorm
  have hqp : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  have habs : |t - 1 / 2| ≤ 1 / 2 := by nlinarith
  rw [abs_le] at habs
  exact ⟨1 - t, t, by linarith, by linarith, sub_add_cancel 1 t, by rw [hw_eq]; module⟩

private lemma eventually_det2B_rayExit_eq_zero {w : ℕ → HilbertPoint U} {m : ℂ}
    (hw : Tendsto (fun n ↦ (w n).val) atTop (𝓝 m))
    {v : ℕ → ℂ} {v₀ : ℂ} (hv : Tendsto v atTop (𝓝 v₀))
    {p q : ℂ} (hpq : p ≠ q) (hseg : segment ℝ p q ⊆ frontier U.carrier)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hm_ℓ : det2B (m - p) (q - p) ≠ 0)
    (hlim_ℓ : det2B ((m + t₀ • v₀) - p) (q - p) = 0)
    (hlim_norm : ‖(m + t₀ • v₀) - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)‖ ≤ ‖q - p‖ / 4) :
    ∀ᶠ n in atTop,
      det2B (((w n).val + U.rayExitTime (w n).val (v n) • v n) - p) (q - p) = 0 := by
  set ℓ : ℂ → ℝ := fun z ↦ det2B (z - p) (q - p)
  have hℓ_dir0 : det2B v₀ (q - p) ≠ 0 := by
    intro hdir0
    have h1 := det2B_add_smul p q m v₀ t₀
    rw [hdir0, mul_zero, add_zero] at h1
    exact hm_ℓ (h1.symm.trans hlim_ℓ)
  have hℓ_cont : Continuous ℓ := by unfold ℓ det2B; fun_prop
  have hdir_cont : Continuous (fun z : ℂ ↦ det2B z (q - p)) := by unfold det2B; fun_prop
  have hlim_dir : Tendsto (fun n ↦ det2B (v n) (q - p)) atTop (𝓝 (det2B v₀ (q - p))) :=
    (hdir_cont.tendsto _).comp hv
  have ht_eq : -ℓ m / det2B v₀ (q - p) = t₀ := by
    have h1 := det2B_add_smul p q m v₀ t₀
    dsimp only [ℓ] at hlim_ℓ ⊢; rw [h1] at hlim_ℓ
    field_simp [hℓ_dir0]; linear_combination -hlim_ℓ
  have hlim_t : Tendsto (fun n ↦ -ℓ (w n).val / det2B (v n) (q - p)) atTop (𝓝 t₀) := by
    rw [← ht_eq]; exact ((hℓ_cont.tendsto _).comp hw).neg.div hlim_dir hℓ_dir0
  have hlim_b : Tendsto
      (fun n ↦ (w n).val + (-ℓ (w n).val / det2B (v n) (q - p)) • v n)
      atTop (𝓝 (m + t₀ • v₀)) :=
    hw.add (hlim_t.smul hv)
  have hqp : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  filter_upwards [hlim_dir.eventually_ne hℓ_dir0, hlim_t.eventually (Ioi_mem_nhds ht₀),
    hlim_b.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ‖q - p‖ / 4))] with
    n hdn htn hball
  set tn := -ℓ (w n).val / det2B (v n) (q - p)
  set bn := (w n).val + tn • v n
  have hbn_ℓ : ℓ bn = 0 := by
    dsimp only [ℓ, bn]; rw [det2B_add_smul]; dsimp only [tn, ℓ]; field_simp [hdn]; ring
  have hbn_norm : ‖bn - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)‖ ≤ ‖q - p‖ / 2 := by
    have hb' : ‖bn - (m + t₀ • v₀)‖ < ‖q - p‖ / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hball
    calc ‖bn - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)‖
        ≤ ‖bn - (m + t₀ • v₀)‖ +
            ‖(m + t₀ • v₀) - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖q - p‖ / 4 + ‖q - p‖ / 4 := add_le_add hb'.le hlim_norm
      _ = ‖q - p‖ / 2 := by ring
  have hbn_seg : bn ∈ segment ℝ p q :=
    mem_segment_of_det2B_eq_zero_of_norm_le hpq hbn_ℓ hbn_norm
  have hvn_ne : v n ≠ 0 := fun h0 ↦ hdn (by rw [h0]; unfold det2B; simp)
  have ht_exit : tn = U.rayExitTime (w n).val (v n) :=
    U.eq_rayExitTime_of_mem_frontier (w n).mem hvn_ne
      (le_of_lt (show 0 < tn from htn)) (hseg hbn_seg)
  rw [← ht_exit]; exact hbn_ℓ

private lemma hilbertDist_add_of_coplanar_chords {x w y : HilbertPoint U}
    (hnc : ¬ Collinear ℝ ({x.val, w.val, y.val} : Set ℂ))
    {p₁ q₁ p₂ q₂ : ℂ} (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂)
    (hseg₁ : segment ℝ p₁ q₁ ⊆ frontier U.carrier)
    (hseg₂ : segment ℝ p₂ q₂ ⊆ frontier U.carrier)
    (hfn : det2B (frontierNeg U x y - p₁) (q₁ - p₁) = 0)
    (hfp : det2B (frontierPos U x y - p₂) (q₂ - p₂) = 0)
    (h1 : det2B (frontierPos U w x - p₁) (q₁ - p₁) = 0)
    (h2 : det2B (frontierNeg U w x - p₂) (q₂ - p₂) = 0)
    (h3 : det2B (frontierNeg U w y - p₁) (q₁ - p₁) = 0)
    (h4 : det2B (frontierPos U w y - p₂) (q₂ - p₂) = 0) :
    dist x y = dist x w + dist w y := by
  have hxy : x ≠ y := fun h ↦ hnc (by rw [h]; simp [collinear_pair])
  have hxw : x ≠ w := fun h ↦ hnc (by rw [h]; simp [collinear_pair])
  have hwy : w ≠ y := fun h ↦ hnc (by rw [h]; simp [collinear_pair])
  set u₁ := tPos U w x; set v₁ := tNeg U w x; set u₂ := tPos U w y; set v₂ := tNeg U w y
  have hu₁ : 1 < u₁ := one_lt_tPos U hxw.symm; have hv₁ : 0 < v₁ := tNeg_pos U hxw.symm
  have hu₂ : 1 < u₂ := one_lt_tPos U hwy; have hv₂ : 0 < v₂ := tNeg_pos U hwy
  set sA : ℝ := (v₂ * (u₁ - 1)) / (u₁ + v₂)
  set sB : ℝ := (v₁ * (u₂ - 1)) / (u₂ + v₁)
  have hsA : 0 < sA := div_pos (mul_pos hv₂ (sub_pos.mpr hu₁)) (by linarith)
  have hsB : 0 < sB := div_pos (mul_pos hv₁ (sub_pos.mpr hu₂)) (by linarith)
  have hA_on : det2B ((x.val - sA • (y.val - x.val)) - p₁) (q₁ - p₁) = 0 := by
    have hsum : (1 + sA) / u₁ + sA / v₂ = 1 := by
      unfold sA; field_simp [show u₁ + v₂ ≠ 0 by linarith, show u₁ ≠ 0 by linarith, hv₂.ne']; ring
    have heq : x.val - sA • (y.val - x.val) =
        ((1 + sA) / u₁) • frontierPos U w x + (sA / v₂) • frontierNeg U w y := by
      rw [frontierPos_def, frontierNeg_def]; dsimp only [u₁, v₂]
      rw [smul_add, smul_smul, div_mul_cancel₀ _ (show u₁ ≠ 0 by linarith),
        smul_sub (sA / tNeg U w y), smul_smul, div_mul_cancel₀ _ hv₂.ne']
      calc x.val - sA • (y.val - x.val)
          = (1 + sA) • x.val - sA • y.val := by module
        _ = (1 : ℝ) • w.val + (1 + sA) • (x.val - w.val) - sA • (y.val - w.val) := by module
        _ = ((1 + sA) / tPos U w x + sA / tNeg U w y) • w.val + (1 + sA) • (x.val - w.val) -
            sA • (y.val - w.val) := by
            rw [show (1 + sA) / tPos U w x + sA / tNeg U w y = 1 from hsum]
        _ = ((1 + sA) / tPos U w x) • w.val + (1 + sA) • (x.val - w.val) +
            ((sA / tNeg U w y) • w.val - sA • (y.val - w.val)) := by module
    rw [heq, show (1 + sA) / u₁ = 1 - sA / v₂ by linarith, det2B_aff_comb, h1, h3]; ring
  have hB_on : det2B ((x.val + (1 + sB) • (y.val - x.val)) - p₂) (q₂ - p₂) = 0 := by
    have hsum : sB / v₁ + (1 + sB) / u₂ = 1 := by
      unfold sB; field_simp [show u₂ + v₁ ≠ 0 by linarith, show u₂ ≠ 0 by linarith, hv₁.ne']; ring
    have heq : x.val + (1 + sB) • (y.val - x.val) =
        (sB / v₁) • frontierNeg U w x + ((1 + sB) / u₂) • frontierPos U w y := by
      rw [frontierNeg_def, frontierPos_def]; dsimp only [v₁, u₂]
      rw [smul_sub (sB / tNeg U w x), smul_smul, div_mul_cancel₀ _ hv₁.ne',
        smul_add, smul_smul, div_mul_cancel₀ _ (show u₂ ≠ 0 by linarith)]
      calc x.val + (1 + sB) • (y.val - x.val)
          = (1 + sB) • y.val - sB • x.val := by module
        _ = (1 : ℝ) • w.val - sB • (x.val - w.val) + (1 + sB) • (y.val - w.val) := by module
        _ = (sB / tNeg U w x + (1 + sB) / tPos U w y) • w.val - sB • (x.val - w.val) +
            (1 + sB) • (y.val - w.val) := by
            rw [show sB / tNeg U w x + (1 + sB) / tPos U w y = 1 from hsum]
        _ = (sB / tNeg U w x) • w.val - sB • (x.val - w.val) +
            (((1 + sB) / tPos U w y) • w.val + (1 + sB) • (y.val - w.val)) := by module
    rw [heq, show sB / v₁ = 1 - (1 + sB) / u₂ by linarith, det2B_aff_comb, h2, h4]; ring
  have hsA_eq : sA = tNeg U x y := by
    have hfn' := det2B_sub_smul p₁ q₁ x.val (y.val - x.val) (tNeg U x y)
    have hA' := det2B_sub_smul p₁ q₁ x.val (y.val - x.val) sA
    rw [frontierNeg_def] at hfn
    have hdir1 : det2B (y.val - x.val) (q₁ - p₁) ≠ 0 := fun h0 ↦
      line_disjoint_of_segment_subset_frontier U hpq₁ hseg₁ x.mem
        (by rw [h0, mul_zero, sub_zero] at hfn'; linarith)
    have hprod : (tNeg U x y - sA) * det2B (y.val - x.val) (q₁ - p₁) = 0 := by linarith
    linarith [(mul_eq_zero.mp hprod).resolve_right hdir1]
  have hsB_eq : sB = tPos U x y - 1 := by
    have hfp' := det2B_add_smul p₂ q₂ x.val (y.val - x.val) (tPos U x y)
    have hB' := det2B_add_smul p₂ q₂ x.val (y.val - x.val) (1 + sB)
    rw [frontierPos_def] at hfp
    have hdir2 : det2B (y.val - x.val) (q₂ - p₂) ≠ 0 := fun h0 ↦
      line_disjoint_of_segment_subset_frontier U hpq₂ hseg₂ x.mem
        (by rw [h0, mul_zero, add_zero] at hfp'; linarith)
    have hprod : (1 + sB - tPos U x y) * det2B (y.val - x.val) (q₂ - p₂) = 0 := by linarith
    linarith [(mul_eq_zero.mp hprod).resolve_right hdir2]
  have hcr_eq : hilbertCrossRatio U x y = hilbertCrossRatio U x w * hilbertCrossRatio U w y := by
    classical
    have hsA_ratio : (1 + sA) / sA = (u₁ * (1 + v₂)) / ((u₁ - 1) * v₂) := by
      unfold sA; field_simp [show u₁ + v₂ ≠ 0 by linarith,
        show u₁ - 1 ≠ 0 by linarith, hv₂.ne']; ring
    have hsB_ratio : (1 + sB) / sB = (u₂ * (1 + v₁)) / ((u₂ - 1) * v₁) := by
      unfold sB; field_simp [show u₂ + v₁ ≠ 0 by linarith,
        show u₂ - 1 ≠ 0 by linarith, hv₁.ne']; ring
    rw [hilbertCrossRatio_symm U x w, hilbertCrossRatio_def, hilbertCrossRatio_def,
      hilbertCrossRatio_def,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hxw.symm h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hwy h)),
      show tNeg U x y = sA from hsA_eq.symm, show tPos U x y = 1 + sB by linarith]
    have hLHS : ((1 + sA) * (1 + sB)) / (sA * (1 + sB - 1)) =
        ((1 + sA) / sA) * ((1 + sB) / sB) := by field_simp [hsA.ne', hsB.ne']; ring
    rw [hLHS, hsA_ratio, hsB_ratio]; dsimp only [u₁, v₁, u₂, v₂]
    field_simp [show tPos U w x - 1 ≠ 0 by linarith, hv₂.ne',
      show tPos U w y - 1 ≠ 0 by linarith, hv₁.ne']
  rw [dist_eq_hilbertDist, dist_eq_hilbertDist, dist_eq_hilbertDist,
    hilbertDist_eq_half_log_crossRatio, hilbertDist_eq_half_log_crossRatio,
    hilbertDist_eq_half_log_crossRatio, hcr_eq,
    Real.log_mul (hilbertCrossRatio_pos U x w).ne' (hilbertCrossRatio_pos U w y).ne']; ring

private lemma boundary_midpoint_off_other_line {p₁ q₁ p₂ q₂ : ℂ} (hpq₁ : p₁ ≠ q₁)
    (hseg₁ : segment ℝ p₁ q₁ ⊆ frontier U.carrier)
    (hseg₂ : segment ℝ p₂ q₂ ⊆ frontier U.carrier)
    (hnc : ¬ Collinear ℝ ({p₁, q₁, p₂, q₂} : Set ℂ)) :
    det2B (((1 / 2 : ℝ) • p₂ + (1 / 2 : ℝ) • q₂) - p₁) (q₁ - p₁) ≠ 0 := by
  intro h0
  obtain ⟨z₀, hz₀⟩ := U.nonempty
  set f : ℂ → ℝ := fun w ↦ det2B (w - p₁) (q₁ - p₁)
  have hsum : f p₂ + f q₂ = 0 := by
    have h := det2B_aff_comb p₁ q₁ p₂ q₂ (1 / 2); dsimp only [f] at h0 ⊢; linarith
  have hp₂_ne : f p₂ ≠ 0 := by
    intro hp0; apply hnc; rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p₁, q₁ - p₁, fun w hw ↦ ?_⟩
    have hfw : f w = 0 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · unfold f det2B; simp
      · unfold f det2B; ring
      · exact hp0
      · dsimp only [f] at hsum ⊢; linarith
    obtain ⟨t, ht⟩ := exists_smul_of_det2B_eq_zero (sub_ne_zero.mpr hpq₁.symm) hfw
    exact ⟨t, by rw [vadd_eq_add, add_comm]; exact eq_add_of_sub_eq' ht⟩
  have hz_ne : f z₀ ≠ 0 := line_disjoint_of_segment_subset_frontier U hpq₁ hseg₁ hz₀
  have hp₂_cl := frontier_subset_closure (hseg₂ (left_mem_segment ℝ p₂ q₂))
  have hq₂_cl := frontier_subset_closure (hseg₂ (right_mem_segment ℝ p₂ q₂))
  have hcontra : ∀ (r : ℂ), r ∈ closure U.carrier → f z₀ * f r < 0 → False := by
    intro r hr hneg
    have hdiff : f z₀ - f r ≠ 0 := by
      intro heq
      have hfr : f z₀ = f r := sub_eq_zero.mp heq
      rw [hfr] at hneg; nlinarith [sq_nonneg (f r)]
    set t : ℝ := f z₀ / (f z₀ - f r)
    have ht01 : 0 ≤ t ∧ t < 1 := by
      by_cases hzp : 0 < f z₀
      · have hrn : f r < 0 := by nlinarith
        exact ⟨div_nonneg hzp.le (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      · push Not at hzp; have hrp : 0 < f r := by nlinarith
        have hzn : f z₀ < 0 := lt_of_le_of_ne hzp hz_ne
        exact ⟨(div_pos_of_neg_of_neg hzn (by linarith)).le,
          by rw [div_lt_iff_of_neg (by linarith)]; linarith⟩
    have hmem := U.mem_of_mem_of_mem_closure hz₀ hr ht01.1 ht01.2
    have h0' : f ((1 - t) • z₀ + t • r) = 0 := by
      dsimp only [f]; rw [det2B_aff_comb]; unfold t; field_simp [hdiff]; ring
    exact line_disjoint_of_segment_subset_frontier U hpq₁ hseg₁ hmem h0'
  by_cases hsign : f z₀ * f p₂ < 0
  · exact hcontra p₂ hp₂_cl hsign
  · push Not at hsign
    have hpos : 0 < f z₀ * f p₂ := lt_of_le_of_ne hsign (mul_ne_zero hz_ne hp₂_ne).symm
    have hfq : f z₀ * f q₂ < 0 := by
      have hq_neg : f q₂ = -f p₂ := by linarith
      rw [hq_neg, mul_neg]; linarith
    exact hcontra q₂ hq₂_cl hfq

private lemma exists_chord_between_boundary_segments {p₁ q₁ p₂ q₂ : ℂ}
    (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂)
    (hseg₁ : segment ℝ p₁ q₁ ⊆ frontier U.carrier)
    (hseg₂ : segment ℝ p₂ q₂ ⊆ frontier U.carrier)
    (hnc : ¬ Collinear ℝ ({p₁, q₁, p₂, q₂} : Set ℂ)) :
    ∃ x y : HilbertPoint U, x ≠ y ∧
      det2B (frontierNeg U x y - p₁) (q₁ - p₁) = 0 ∧
      det2B (frontierPos U x y - p₂) (q₂ - p₂) = 0 ∧
      ‖frontierNeg U x y - ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • q₁)‖ ≤ ‖q₁ - p₁‖ / 4 ∧
      ‖frontierPos U x y - ((1 / 2 : ℝ) • p₂ + (1 / 2 : ℝ) • q₂)‖ ≤ ‖q₂ - p₂‖ / 4 := by
  set ℓ₁ : ℂ → ℝ := fun z ↦ det2B (z - p₁) (q₁ - p₁)
  set ℓ₂ : ℂ → ℝ := fun z ↦ det2B (z - p₂) (q₂ - p₂)
  set m₁ : ℂ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • q₁
  set m₂ : ℂ := (1 / 2 : ℝ) • p₂ + (1 / 2 : ℝ) • q₂
  have hm₁_ℓ₁ : ℓ₁ m₁ = 0 := by
    have h := det2B_aff_comb p₁ q₁ p₁ q₁ (1 / 2)
    have hp : det2B (p₁ - p₁) (q₁ - p₁) = 0 := by unfold det2B; simp
    have hq : det2B (q₁ - p₁) (q₁ - p₁) = 0 := by unfold det2B; ring
    dsimp only [ℓ₁, m₁]; linarith
  have hm₂_ℓ₂ : ℓ₂ m₂ = 0 := by
    have h := det2B_aff_comb p₂ q₂ p₂ q₂ (1 / 2)
    have hp : det2B (p₂ - p₂) (q₂ - p₂) = 0 := by unfold det2B; simp
    have hq : det2B (q₂ - p₂) (q₂ - p₂) = 0 := by unfold det2B; ring
    dsimp only [ℓ₂, m₂]; linarith
  have hnc_swap : ¬ Collinear ℝ ({p₂, q₂, p₁, q₁} : Set ℂ) := fun hc ↦ hnc <| by
    refine hc.subset ?_
    intro w hw; simp only [mem_insert_iff, mem_singleton_iff] at hw ⊢; tauto
  have hm₂_ℓ₁ : ℓ₁ m₂ ≠ 0 := boundary_midpoint_off_other_line U hpq₁ hseg₁ hseg₂ hnc
  have hm₁_ℓ₂ : ℓ₂ m₁ ≠ 0 := boundary_midpoint_off_other_line U hpq₂ hseg₂ hseg₁ hnc_swap
  obtain ⟨z₀, hz₀⟩ := U.nonempty
  have hm₁_cl : m₁ ∈ closure U.carrier := U.convex.closure
    (frontier_subset_closure (hseg₁ (left_mem_segment ℝ p₁ q₁)))
    (frontier_subset_closure (hseg₁ (right_mem_segment ℝ p₁ q₁)))
    (by norm_num) (by norm_num) (by norm_num)
  have hm₂_cl : m₂ ∈ closure U.carrier := U.convex.closure
    (frontier_subset_closure (hseg₂ (left_mem_segment ℝ p₂ q₂)))
    (frontier_subset_closure (hseg₂ (right_mem_segment ℝ p₂ q₂)))
    (by norm_num) (by norm_num) (by norm_num)
  set d₁ : ℂ := z₀ - m₁ - (ℓ₁ z₀ / ℓ₁ m₂) • (m₂ - m₁)
  set d₂ : ℂ := z₀ - m₂ - (ℓ₂ z₀ / ℓ₂ m₁) • (m₁ - m₂)
  have hd₁_ℓ₁ : ℓ₁ (m₁ + d₁) = 0 := by
    have heq : m₁ + d₁ = z₀ - (ℓ₁ z₀ / ℓ₁ m₂) • (m₂ - m₁) := by dsimp only [d₁]; abel
    have hdir : det2B (m₂ - m₁) (q₁ - p₁) = ℓ₁ m₂ - ℓ₁ m₁ := by
      dsimp only [ℓ₁]; unfold det2B; simp only [Complex.sub_re, Complex.sub_im]; ring
    rw [heq]; change det2B ((z₀ - (ℓ₁ z₀ / ℓ₁ m₂) • (m₂ - m₁)) - p₁) (q₁ - p₁) = 0
    rw [det2B_sub_smul, hdir, hm₁_ℓ₁, sub_zero]
    change ℓ₁ z₀ - (ℓ₁ z₀ / ℓ₁ m₂) * ℓ₁ m₂ = 0
    rw [div_mul_cancel₀ _ hm₂_ℓ₁, sub_self]
  have hd₂_ℓ₂ : ℓ₂ (m₂ + d₂) = 0 := by
    have heq : m₂ + d₂ = z₀ - (ℓ₂ z₀ / ℓ₂ m₁) • (m₁ - m₂) := by dsimp only [d₂]; abel
    have hdir : det2B (m₁ - m₂) (q₂ - p₂) = ℓ₂ m₁ - ℓ₂ m₂ := by
      dsimp only [ℓ₂]; unfold det2B; simp only [Complex.sub_re, Complex.sub_im]; ring
    rw [heq]; change det2B ((z₀ - (ℓ₂ z₀ / ℓ₂ m₁) • (m₁ - m₂)) - p₂) (q₂ - p₂) = 0
    rw [det2B_sub_smul, hdir, hm₂_ℓ₂, sub_zero]
    change ℓ₂ z₀ - (ℓ₂ z₀ / ℓ₂ m₁) * ℓ₂ m₁ = 0
    rw [div_mul_cancel₀ _ hm₁_ℓ₂, sub_self]
  have hqp₁ : 0 < ‖q₁ - p₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq₁.symm)
  have hqp₂ : 0 < ‖q₂ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq₂.symm)
  set C₁ : ℝ := max 1 (|ℓ₁ z₀ / ℓ₁ m₂| + ‖d₁‖)
  set C₂ : ℝ := max 1 (|ℓ₂ z₀ / ℓ₂ m₁| + ‖d₂‖)
  set ε : ℝ := min (1 / 8 : ℝ)
    (min (min (1 / (16 * C₁)) (‖q₁ - p₁‖ / (4 * C₁)))
         (min (1 / (16 * C₂)) (‖q₂ - p₂‖ / (4 * C₂))))
  have hε_pos : 0 < ε := by positivity
  have hε_le8 : ε ≤ 1 / 8 := min_le_left _ _
  have hεC₁ : ε * C₁ ≤ 1 / 16 := by
    have hle : ε ≤ 1 / (16 * C₁) :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    calc ε * C₁ ≤ (1 / (16 * C₁)) * C₁ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 / 16 := by field_simp [show C₁ ≠ 0 by positivity]
  have hεC₂ : ε * C₂ ≤ 1 / 16 := by
    have hle : ε ≤ 1 / (16 * C₂) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    calc ε * C₂ ≤ (1 / (16 * C₂)) * C₂ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 / 16 := by field_simp [show C₂ ≠ 0 by positivity]
  have hxU : ε • z₀ + (1 - ε) • ((3 / 4 : ℝ) • m₁ + (1 / 4 : ℝ) • m₂) ∈ U.carrier := by
    have hcomb : (1 - (1 - ε)) • z₀ + (1 - ε) • ((3 / 4 : ℝ) • m₁ + (1 / 4 : ℝ) • m₂) =
        ε • z₀ + (1 - ε) • ((3 / 4 : ℝ) • m₁ + (1 / 4 : ℝ) • m₂) := by rw [sub_sub_cancel]
    rw [← hcomb]; exact U.mem_of_mem_of_mem_closure hz₀
      (U.convex.closure hm₁_cl hm₂_cl (by norm_num) (by norm_num) (by norm_num))
      (by linarith) (by linarith)
  have hyU : ε • z₀ + (1 - ε) • ((1 / 4 : ℝ) • m₁ + (3 / 4 : ℝ) • m₂) ∈ U.carrier := by
    have hcomb : (1 - (1 - ε)) • z₀ + (1 - ε) • ((1 / 4 : ℝ) • m₁ + (3 / 4 : ℝ) • m₂) =
        ε • z₀ + (1 - ε) • ((1 / 4 : ℝ) • m₁ + (3 / 4 : ℝ) • m₂) := by rw [sub_sub_cancel]
    rw [← hcomb]; exact U.mem_of_mem_of_mem_closure hz₀
      (U.convex.closure hm₁_cl hm₂_cl (by norm_num) (by norm_num) (by norm_num))
      (by linarith) (by linarith)
  set x : HilbertPoint U := ⟨_, hxU⟩
  set y : HilbertPoint U := ⟨_, hyU⟩
  have hyx_eq : y.val - x.val = ((1 - ε) / 2) • (m₂ - m₁) := by dsimp only [x, y]; module
  set tn₀ : ℝ := 1 / 2 + (2 * ε / (1 - ε)) * (ℓ₁ z₀ / ℓ₁ m₂)
  set tp₀ : ℝ := 3 / 2 + (2 * ε / (1 - ε)) * (ℓ₂ z₀ / ℓ₂ m₁)
  have hdiv_nonneg : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith) (by linarith)
  have hdiv4 : 2 * ε / (1 - ε) ≤ 4 * ε := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have htn₀_pos : 0 < tn₀ := by
    have h1 : |ℓ₁ z₀ / ℓ₁ m₂| ≤ C₁ :=
      le_trans (le_add_of_nonneg_right (norm_nonneg d₁)) (le_max_right _ _)
    have h3 : (2 * ε / (1 - ε)) * |ℓ₁ z₀ / ℓ₁ m₂| < 1 / 2 := by
      calc (2 * ε / (1 - ε)) * |ℓ₁ z₀ / ℓ₁ m₂| ≤ (4 * ε) * |ℓ₁ z₀ / ℓ₁ m₂| :=
            mul_le_mul_of_nonneg_right hdiv4 (abs_nonneg _)
        _ ≤ 4 * (ε * C₁) := by nlinarith
        _ < 1 / 2 := by linarith
    have h4 : -((2 * ε / (1 - ε)) * |ℓ₁ z₀ / ℓ₁ m₂|) ≤ (2 * ε / (1 - ε)) * (ℓ₁ z₀ / ℓ₁ m₂) := by
      nlinarith [neg_abs_le (ℓ₁ z₀ / ℓ₁ m₂)]
    dsimp only [tn₀]; linarith
  have htp₀_gt : 1 < tp₀ := by
    have h1 : |ℓ₂ z₀ / ℓ₂ m₁| ≤ C₂ :=
      le_trans (le_add_of_nonneg_right (norm_nonneg d₂)) (le_max_right _ _)
    have h3 : (2 * ε / (1 - ε)) * |ℓ₂ z₀ / ℓ₂ m₁| < 1 / 2 := by
      calc (2 * ε / (1 - ε)) * |ℓ₂ z₀ / ℓ₂ m₁| ≤ (4 * ε) * |ℓ₂ z₀ / ℓ₂ m₁| :=
            mul_le_mul_of_nonneg_right hdiv4 (abs_nonneg _)
        _ ≤ 4 * (ε * C₂) := by nlinarith
        _ < 1 / 2 := by linarith
    have h4 : -((2 * ε / (1 - ε)) * |ℓ₂ z₀ / ℓ₂ m₁|) ≤ (2 * ε / (1 - ε)) * (ℓ₂ z₀ / ℓ₂ m₁) := by
      nlinarith [neg_abs_le (ℓ₂ z₀ / ℓ₂ m₁)]
    dsimp only [tp₀]; linarith
  have ha_eq : x.val - tn₀ • (y.val - x.val) = m₁ + ε • d₁ := by
    rw [hyx_eq]; dsimp only [x, tn₀, d₁]; rw [smul_smul]
    have hmul : (1 / 2 + 2 * ε / (1 - ε) * (ℓ₁ z₀ / ℓ₁ m₂)) * ((1 - ε) / 2) =
        (1 - ε) / 4 + ε * (ℓ₁ z₀ / ℓ₁ m₂) := by field_simp [show 1 - ε ≠ 0 by linarith]; ring
    rw [hmul]; module
  have hb_eq : x.val + tp₀ • (y.val - x.val) = m₂ + ε • d₂ := by
    rw [hyx_eq]; dsimp only [x, tp₀, d₂]; rw [smul_smul]
    have hmul : (3 / 2 + 2 * ε / (1 - ε) * (ℓ₂ z₀ / ℓ₂ m₁)) * ((1 - ε) / 2) =
        3 * (1 - ε) / 4 + ε * (ℓ₂ z₀ / ℓ₂ m₁) := by field_simp [show 1 - ε ≠ 0 by linarith]; ring
    rw [hmul]; module
  have ha_norm : ‖(x.val - tn₀ • (y.val - x.val)) - m₁‖ ≤ ‖q₁ - p₁‖ / 4 := by
    rw [ha_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hd₁_le : ‖d₁‖ ≤ C₁ := le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_max_right _ _)
    have hε_le : ε ≤ ‖q₁ - p₁‖ / (4 * C₁) :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    calc ε * ‖d₁‖ ≤ (‖q₁ - p₁‖ / (4 * C₁)) * C₁ :=
          mul_le_mul hε_le hd₁_le (norm_nonneg _) (by positivity)
      _ = ‖q₁ - p₁‖ / 4 := by field_simp [show C₁ ≠ 0 by positivity]
  have hb_norm : ‖(x.val + tp₀ • (y.val - x.val)) - m₂‖ ≤ ‖q₂ - p₂‖ / 4 := by
    rw [hb_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hd₂_le : ‖d₂‖ ≤ C₂ := le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_max_right _ _)
    have hε_le : ε ≤ ‖q₂ - p₂‖ / (4 * C₂) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    calc ε * ‖d₂‖ ≤ (‖q₂ - p₂‖ / (4 * C₂)) * C₂ :=
          mul_le_mul hε_le hd₂_le (norm_nonneg _) (by positivity)
      _ = ‖q₂ - p₂‖ / 4 := by field_simp [show C₂ ≠ 0 by positivity]
  have ha_ℓ : ℓ₁ (x.val - tn₀ • (y.val - x.val)) = 0 := by
    rw [ha_eq]; have h := det2B_aff_comb p₁ q₁ m₁ (m₁ + d₁) ε
    have hcomb : (1 - ε) • m₁ + ε • (m₁ + d₁) = m₁ + ε • d₁ := by module
    rw [← hcomb]; change det2B (((1 - ε) • m₁ + ε • (m₁ + d₁)) - p₁) (q₁ - p₁) = 0
    rw [h]; change (1 - ε) * ℓ₁ m₁ + ε * ℓ₁ (m₁ + d₁) = 0; rw [hm₁_ℓ₁, hd₁_ℓ₁]; ring
  have hb_ℓ : ℓ₂ (x.val + tp₀ • (y.val - x.val)) = 0 := by
    rw [hb_eq]; have h := det2B_aff_comb p₂ q₂ m₂ (m₂ + d₂) ε
    have hcomb : (1 - ε) • m₂ + ε • (m₂ + d₂) = m₂ + ε • d₂ := by module
    rw [← hcomb]; change det2B (((1 - ε) • m₂ + ε • (m₂ + d₂)) - p₂) (q₂ - p₂) = 0
    rw [h]; change (1 - ε) * ℓ₂ m₂ + ε * ℓ₂ (m₂ + d₂) = 0; rw [hm₂_ℓ₂, hd₂_ℓ₂]; ring
  have ha_seg : x.val - tn₀ • (y.val - x.val) ∈ segment ℝ p₁ q₁ :=
    mem_segment_of_det2B_eq_zero_of_norm_le hpq₁ ha_ℓ (by linarith)
  have hb_seg : x.val + tp₀ • (y.val - x.val) ∈ segment ℝ p₂ q₂ :=
    mem_segment_of_det2B_eq_zero_of_norm_le hpq₂ hb_ℓ (by linarith)
  have hxy : x ≠ y := by
    intro h
    have hval : x.val = y.val := congrArg HilbertPoint.val h
    rw [← hval, sub_self, smul_zero, sub_zero] at ha_seg
    rw [U.frontier_eq] at hseg₁; exact (hseg₁ ha_seg).2 x.mem
  have htn_eq : tn₀ = tNeg U x y := by
    rw [tNeg_def]
    have heq : x.val + tn₀ • (x.val - y.val) = x.val - tn₀ • (y.val - x.val) := by module
    exact U.eq_rayExitTime_of_mem_frontier x.mem
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy)) htn₀_pos.le (heq ▸ hseg₁ ha_seg)
  have htp_eq : tp₀ = tPos U x y := by
    rw [tPos_def]
    exact U.eq_rayExitTime_of_mem_frontier x.mem
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy.symm)) (by linarith) (hseg₂ hb_seg)
  refine ⟨x, y, hxy, ?_, ?_, ?_, ?_⟩
  · rw [frontierNeg_def, ← htn_eq]; exact ha_ℓ
  · rw [frontierPos_def, ← htp_eq]; exact hb_ℓ
  · rw [frontierNeg_def, ← htn_eq]; exact ha_norm
  · rw [frontierPos_def, ← htp_eq]; exact hb_norm

private lemma det2B_perp_perturb (a b : ℂ) (s : ℝ) :
    det2B (a - (((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + s • (Complex.I * (b - a))))
      (b - (((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + s • (Complex.I * (b - a)))) =
      s * ((b - a).re ^ 2 + (b - a).im ^ 2) := by
  unfold det2B
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, one_mul]; ring

/-- If `frontier U.carrier` contains two non-degenerate closed Euclidean segments that are not
collinear, then `HilbertPoint U` is not a uniquely geodesic metric space. -/
theorem not_isUniquelyGeodesicSpace_of_two_noncollinear_boundary_segments
    {p₁ q₁ p₂ q₂ : ℂ} (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂)
    (hseg₁ : segment ℝ p₁ q₁ ⊆ frontier U.carrier)
    (hseg₂ : segment ℝ p₂ q₂ ⊆ frontier U.carrier)
    (hnc : ¬ Collinear ℝ ({p₁, q₁, p₂, q₂} : Set ℂ)) :
    ¬ Metric.IsUniquelyGeodesicSpace (HilbertPoint U) := by
  intro huniq
  obtain ⟨x, y, hxy, hfn_ℓ₁, hfp_ℓ₂, hfn_norm, hfp_norm⟩ :=
    exists_chord_between_boundary_segments U hpq₁ hpq₂ hseg₁ hseg₂ hnc
  have htn_pos : 0 < tNeg U x y := tNeg_pos U hxy
  have htp_gt : 1 < tPos U x y := one_lt_tPos U hxy
  set m : ℂ := (1 / 2 : ℝ) • x.val + (1 / 2 : ℝ) • y.val
  have hmU : m ∈ U.carrier := U.convex x.mem y.mem (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨rm, hrm, hball_m⟩ := Metric.isOpen_iff.mp U.isOpen m hmU
  set v : ℂ := Complex.I * (y.val - x.val)
  have hv_ne : v ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy.symm))
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let w : ℕ → HilbertPoint U := fun n ↦ ⟨m + (rm / (2 * (n + 1 : ℝ) * ‖v‖)) • v, by
    refine hball_m ?_; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc (rm / (2 * (n + 1 : ℝ) * ‖v‖)) * ‖v‖ = rm / (2 * (n + 1 : ℝ)) := by
          field_simp [hvpos.ne', show (n + 1 : ℝ) ≠ 0 by positivity]
      _ < rm := by rw [div_lt_iff₀ (by positivity)]; nlinarith⟩
  have hw_tendsto : Tendsto (fun n ↦ (w n).val) atTop (𝓝 m) := by
    have h0 : Tendsto (fun n : ℕ ↦ rm / (2 * (n + 1 : ℝ) * ‖v‖)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          zero_lt_two |>.atTop_mul_const hvpos)
    have hadd : Tendsto (fun n : ℕ ↦ m + (rm / (2 * (n + 1 : ℝ) * ‖v‖)) • v) atTop
        (𝓝 (m + (0 : ℝ) • v)) :=
      (tendsto_const_nhds (x := m)).add (h0.smul (tendsto_const_nhds (x := v)))
    simpa [w] using hadd
  have hm_ℓ₁ : det2B (m - p₁) (q₁ - p₁) ≠ 0 :=
    line_disjoint_of_segment_subset_frontier U hpq₁ hseg₁ hmU
  have hm_ℓ₂ : det2B (m - p₂) (q₂ - p₂) ≠ 0 :=
    line_disjoint_of_segment_subset_frontier U hpq₂ hseg₂ hmU
  have hm_fn_x : m + (1 + 2 * tNeg U x y) • (x.val - m) = frontierNeg U x y := by
    rw [frontierNeg_def]; dsimp only [m]; module
  have hm_fp_x : m + (2 * tPos U x y - 1) • (m - x.val) = frontierPos U x y := by
    rw [frontierPos_def]; dsimp only [m]; module
  have hm_fn_y : m + (1 + 2 * tNeg U x y) • (m - y.val) = frontierNeg U x y := by
    rw [frontierNeg_def]; dsimp only [m]; module
  have hm_fp_y : m + (2 * tPos U x y - 1) • (y.val - m) = frontierPos U x y := by
    rw [frontierPos_def]; dsimp only [m]; module
  have h1 : ∀ᶠ n in atTop, det2B (frontierPos U (w n) x - p₁) (q₁ - p₁) = 0 := by
    have h := eventually_det2B_rayExit_eq_zero U hw_tendsto (tendsto_const_nhds.sub hw_tendsto)
      hpq₁ hseg₁ (by linarith) hm_ℓ₁ (hm_fn_x ▸ hfn_ℓ₁) (hm_fn_x ▸ hfn_norm)
    exact h.mono fun n hn ↦ by rwa [frontierPos_def, tPos_def]
  have h2 : ∀ᶠ n in atTop, det2B (frontierNeg U (w n) x - p₂) (q₂ - p₂) = 0 := by
    have h := eventually_det2B_rayExit_eq_zero U hw_tendsto (hw_tendsto.sub tendsto_const_nhds)
      hpq₂ hseg₂ (by linarith) hm_ℓ₂ (hm_fp_x ▸ hfp_ℓ₂) (hm_fp_x ▸ hfp_norm)
    exact h.mono fun n hn ↦ by
      rw [frontierNeg_def, tNeg_def]
      rwa [show (w n).val - U.rayExitTime (w n).val ((w n).val - x.val) • (x.val - (w n).val) =
        (w n).val + U.rayExitTime (w n).val ((w n).val - x.val) • ((w n).val - x.val) by module]
  have h3 : ∀ᶠ n in atTop, det2B (frontierNeg U (w n) y - p₁) (q₁ - p₁) = 0 := by
    have h := eventually_det2B_rayExit_eq_zero U hw_tendsto (hw_tendsto.sub tendsto_const_nhds)
      hpq₁ hseg₁ (by linarith) hm_ℓ₁ (hm_fn_y ▸ hfn_ℓ₁) (hm_fn_y ▸ hfn_norm)
    exact h.mono fun n hn ↦ by
      rw [frontierNeg_def, tNeg_def]
      rwa [show (w n).val - U.rayExitTime (w n).val ((w n).val - y.val) • (y.val - (w n).val) =
        (w n).val + U.rayExitTime (w n).val ((w n).val - y.val) • ((w n).val - y.val) by module]
  have h4 : ∀ᶠ n in atTop, det2B (frontierPos U (w n) y - p₂) (q₂ - p₂) = 0 := by
    have h := eventually_det2B_rayExit_eq_zero U hw_tendsto (tendsto_const_nhds.sub hw_tendsto)
      hpq₂ hseg₂ (by linarith) hm_ℓ₂ (hm_fp_y ▸ hfp_ℓ₂) (hm_fp_y ▸ hfp_norm)
    exact h.mono fun n hn ↦ by rwa [frontierPos_def, tPos_def]
  obtain ⟨N, ⟨hN1, hN2⟩, ⟨hN3, hN4⟩⟩ := ((h1.and h2).and (h3.and h4)).exists
  have hnc_xwy : ¬ Collinear ℝ ({x.val, (w N).val, y.val} : Set ℂ) := by
    rw [← det2B_eq_zero_iff_collinear]
    have hdet_val : det2B (x.val - (w N).val) (y.val - (w N).val) =
        (rm / (2 * (N + 1 : ℝ) * ‖v‖)) * ((y.val - x.val).re ^ 2 + (y.val - x.val).im ^ 2) :=
      det2B_perp_perturb x.val y.val (rm / (2 * (N + 1 : ℝ) * ‖v‖))
    rw [hdet_val]
    have hyx_sq : (y.val - x.val).re ^ 2 + (y.val - x.val).im ^ 2 ≠ 0 := by
      intro h0
      have hre : (y.val - x.val).re = 0 := by nlinarith [sq_nonneg (y.val - x.val).im]
      have him : (y.val - x.val).im = 0 := by nlinarith [sq_nonneg (y.val - x.val).re]
      exact hxy.symm (HilbertPoint.ext (sub_eq_zero.mp (Complex.ext hre him)))
    exact mul_ne_zero (by positivity) hyx_sq
  have hdist_add : dist x y = dist x (w N) + dist (w N) y :=
    hilbertDist_add_of_coplanar_chords U hnc_xwy hpq₁ hpq₂ hseg₁ hseg₂ hfn_ℓ₁ hfp_ℓ₂
      hN1 hN2 hN3 hN4
  have hxw_ne : x ≠ w N := fun h ↦ hnc_xwy (by rw [h]; simp [collinear_pair])
  have hwy_ne : w N ≠ y := fun h ↦ hnc_xwy (by rw [h]; simp [collinear_pair])
  have hxy_pos : 0 < dist x y := dist_pos.mpr hxy
  have hxw_pos : 0 < dist x (w N) := dist_pos.mpr hxw_ne
  have hwy_pos : 0 < dist (w N) y := dist_pos.mpr hwy_ne
  set α : ℝ := dist x (w N) / dist x y
  let γ_broken : ℝ → HilbertPoint U := fun t ↦
    if t ≤ α then hilbertSegment U x (w N) (t * (dist x y / dist x (w N)))
    else hilbertSegment U (w N) y ((t - α) * (dist x y / dist (w N) y))
  have hγ_broken : TauCeti.IsGeodesicSegment γ_broken x y :=
    isGeodesicSegment_concat_of_dist_eq (isGeodesicSegment_hilbertSegment U x (w N))
      (isGeodesicSegment_hilbertSegment U (w N) y) hdist_add hxy_pos hxw_pos hwy_pos
  have hα_mem : α ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hxw_pos hxy_pos).le, (div_le_one hxy_pos).mpr (by linarith)⟩
  have hmid_eq := huniq.unique_geodesic hγ_broken (isGeodesicSegment_hilbertSegment U x y)
    α hα_mem
  have hval_broken : γ_broken α = w N := by
    dsimp only [γ_broken]
    rw [ite_eq_left_iff.mpr (fun nh ↦ absurd le_rfl nh)]
    have hmul : α * (dist x y / dist x (w N)) = 1 := by
      dsimp only [α]; field_simp [hxy_pos.ne', hxw_pos.ne']
    rw [hmul, hilbertSegment_one]
  rw [hval_broken] at hmid_eq
  have hw_col : Collinear ℝ ({x.val, (w N).val, y.val} : Set ℂ) := by
    have hmem_seg : (w N).val ∈ segment ℝ x.val y.val := by
      rw [hmid_eq]; exact hilbertSegment_val_mem_segment U x y α
    obtain ⟨a, b, _, _, hab, hcomb⟩ := hmem_seg
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨x.val, y.val - x.val, fun z hz ↦ ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · refine ⟨b, ?_⟩
      rw [← hcomb, vadd_eq_add, show a = 1 - b by linarith]; module
    · exact ⟨1, by simp⟩
  exact hnc_xwy hw_col

end BoundaryGeometry

end Papers.arxiv_2311_05968
