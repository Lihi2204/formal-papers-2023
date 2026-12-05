module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01935.TwoDumbbells

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetric Relative Equilibria of Two Dumbbells: Collinear and Perpendicular Families
Chapter 5, Sections 5.3.1–5.3.2 of Jodin Morey, *Relative Equilibria of Dumbbells Orbiting in a
Planar Newtonian Gravitational System* (`arXiv:2307.01935v1`, lines 1034–1255), proved under
standard Lean axioms. In Section 5.3.2 (lines 1210–1220), substituting `x₁₁ = x₁₂ = 1 / 2` into
`\eqref{eq:2DB_Radial_REQ}` omitted the `1 / 2` weights, doubling the printed perpendicular `L²`
formulas; the exact formulas for `angMomSq2DB` are proved below.
-/

@[expose] public section
namespace Papers.arxiv_2307_01935
open Filter Matrix Polynomial Set
open scoped Topology BigOperators
/-! ### 1. Private Calculus, Convexity & Spectral Helpers -/
private lemma hasDerivAt_div_sqrt_cube {num f : ℝ → ℝ} {num' f' x : ℝ}
    (hnum : HasDerivAt num num' x) (hf : HasDerivAt f f' x) (hpos : 0 < Real.sqrt (f x)) :
    HasDerivAt (fun t ↦ num t / (Real.sqrt (f t)) ^ 3)
      (num' / (Real.sqrt (f x)) ^ 3 - 3 * num x * f' / (2 * (Real.sqrt (f x)) ^ 5)) x := by
  have hfx : f x ≠ 0 := fun h0 ↦ by rw [h0, Real.sqrt_zero] at hpos; exact lt_irrefl 0 hpos
  have hrt : HasDerivAt (fun t ↦ Real.sqrt (f t)) (f' / (2 * Real.sqrt (f x))) x :=
    ((Real.hasDerivAt_sqrt hfx).comp x hf).congr_deriv (by ring)
  exact ((hnum.fun_mul ((hrt.fun_pow 3).inv (pow_ne_zero 3 hpos.ne'))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_deriv
      (by dsimp; have := hpos.ne'; field_simp [this]; ring)
private lemma deriv_sum_div_dist_cube_of_eventuallyEq {num dsq : Fin 2 → Fin 2 → ℝ → ℝ}
    {num' dsq' : Fin 2 → Fin 2 → ℝ} {f : ℝ → ℝ} {x : ℝ} (hev : deriv f =ᶠ[𝓝 x]
      fun t ↦ ∑ u : Fin 2, ∑ v : Fin 2, num u v t / (Real.sqrt (dsq u v t)) ^ 3)
    (hnum : ∀ u v, HasDerivAt (num u v) (num' u v) x)
    (hdsq : ∀ u v, HasDerivAt (dsq u v) (dsq' u v) x) (hpos : ∀ u v, 0 < Real.sqrt (dsq u v x)) :
    deriv (deriv f) x = ∑ u : Fin 2, ∑ v : Fin 2, (num' u v / (Real.sqrt (dsq u v x)) ^ 3 -
      3 * num u v x * dsq' u v / (2 * (Real.sqrt (dsq u v x)) ^ 5)) := by
  rw [hev.deriv_eq]; exact (HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦
    hasDerivAt_div_sqrt_cube (hnum u v) (hdsq u v) (hpos u v)).deriv
private lemma not_isLocalMinOn_of_coordHessian_diag_neg {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} {q₀ : Fin n → ℝ} (hΩ : IsOpen Ω) (hq₀ : q₀ ∈ Ω)
    (hV : ContDiffAt ℝ 2 V q₀) (i : Fin n) (hneg : coordHessian V q₀ i i < 0) :
    ¬ IsLocalMinOn V Ω q₀ := by
  intro hmin; let g : ℝ → ℝ := fun u ↦ V (Function.update q₀ i u)
  have hupd_cd : ContDiffAt ℝ 2 (fun u : ℝ ↦ Function.update q₀ i u) (q₀ i) := by
    rw [show (fun u : ℝ ↦ Function.update q₀ i u) =
      fun u ↦ q₀ + (u - q₀ i) • Pi.single i (1 : ℝ) by ext u k; by_cases hk : k = i <;> simp [hk]]
    exact contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const)
  have hV' : ContDiffAt ℝ 2 V (Function.update q₀ i (q₀ i)) := by rwa [Function.update_eq_self]
  have hg_cd : ContDiffAt ℝ 2 g (q₀ i) := hV'.comp (q₀ i) hupd_cd
  have hg_min : IsLocalMin g (q₀ i) := by
    have hloc : ∀ᶠ q in 𝓝 (Function.update q₀ i (q₀ i)), V q₀ ≤ V q := by
      rw [Function.update_eq_self]; exact hmin.isLocalMin (hΩ.mem_nhds hq₀)
    simpa [IsLocalMin, IsMinFilter, g, Function.update_eq_self] using
      hupd_cd.continuousAt.eventually hloc
  have hg_d0 : deriv g (q₀ i) = 0 := hg_min.deriv_eq_zero
  have hg_dd : deriv (deriv g) (q₀ i) < 0 := by rwa [← coordHessian_diag_eq_deriv_deriv hV i]
  have hd_diff : DifferentiableAt ℝ (deriv g) (q₀ i) := by
    by_contra hnd; rw [deriv_zero_of_not_differentiableAt hnd] at hg_dd; exact lt_irrefl 0 hg_dd
  have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv g (q₀ i + t) < 0 := by
    filter_upwards [hd_diff.hasDerivAt.tendsto_slope_zero_right.eventually (Iio_mem_nhds hg_dd),
      self_mem_nhdsWithin] with t ht (ht_pos : 0 < t)
    simp only [smul_eq_mul, hg_d0, sub_zero] at ht; nlinarith [inv_pos.mpr ht_pos]
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.mp (hg_min.and
    ((hg_cd.eventually (by norm_num)).mono fun _ hu ↦ hu.differentiableAt (by norm_num)))
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_neg)
  let δ := min δ₁ δ₂ / 2; have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hδ1 : δ < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
  have hδ2 : δ < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
  have hdiff_Icc : ∀ u ∈ Icc (q₀ i) (q₀ i + δ), HasDerivAt g (deriv g u) u := fun u hu ↦
    (hb₁ (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2])).2.hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) (by linarith : q₀ i < q₀ i + δ)
    (fun u hu ↦ (hdiff_Icc u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hdiff_Icc u (Ioo_subset_Icc_self hu))
  have hc_neg : deriv g c < 0 := by
    simpa [add_sub_cancel] using hb₂ (y := c - q₀ i)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hc.1])]; linarith [hc.2])
      (by simp; linarith [hc.1])
  have hge := (hb₁ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδ1)).1
  linarith [div_nonneg (sub_nonneg.mpr hge) (by linarith : 0 ≤ q₀ i + δ - q₀ i)]
private lemma strictConvex_bifurcation_Ioi {g : ℝ → ℝ}
    (hcd : ∀ R > 0, ContDiffAt ℝ 2 g R) (hdd : ∀ R > 0, 0 < deriv (deriv g) R)
    (h0 : Tendsto g (𝓝[>] 0) atTop) (htop : Tendsto g atTop atTop) :
    ∃ R_b > 0, deriv g R_b = 0 ∧ (∀ R > 0, deriv g R = 0 → R = R_b) ∧
      (∀ R, 0 < R → R < R_b → deriv g R < 0) ∧ (∀ R, R_b < R → 0 < deriv g R) ∧
      (∀ y < g R_b, {R : ℝ | 0 < R ∧ y = g R} = ∅) ∧ {R : ℝ | 0 < R ∧ g R_b = g R} = {R_b} ∧
      (∀ y > g R_b, ∃ R_lo R_hi : ℝ, 0 < R_lo ∧ R_lo < R_b ∧ R_b < R_hi ∧
        {R : ℝ | 0 < R ∧ y = g R} = {R_lo, R_hi}) := by
  have hg_diff {R} (hR : 0 < R) : DifferentiableAt ℝ g R :=
    (hcd R hR).differentiableAt (by norm_num)
  have hdg_diff {R} (hR : 0 < R) : DifferentiableAt ℝ (deriv g) R := by
    by_contra hnd; have := hdd R hR; rw [deriv_zero_of_not_differentiableAt hnd] at this
    exact lt_irrefl 0 this
  have hmvt (f : ℝ → ℝ) (hd : ∀ {u}, 0 < u → DifferentiableAt ℝ f u) {x y : ℝ}
      (hx : 0 < x) (hxy : x < y) : ∃ c ∈ Ioo x y, deriv f c = (f y - f x) / (y - x) :=
    exists_hasDerivAt_eq_slope f (deriv f) hxy
      (fun u hu ↦ (hd (lt_of_lt_of_le hx hu.1)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd (hx.trans hu.1)).hasDerivAt)
  have hdg_mono : StrictMonoOn (deriv g) (Ioi 0) := fun x hx y _ hxy ↦ by
    obtain ⟨c, hc, hsl⟩ := hmvt (deriv g) hdg_diff hx hxy; have hcp := hdd c (hx.trans hc.1)
    rw [hsl, div_pos_iff_of_pos_right (sub_pos.mpr hxy)] at hcp; linarith
  have hex_lt (y B : ℝ) (hB : 0 < B) : ∃ u, 0 < u ∧ u < B ∧ y < g u := by
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (h0.eventually_gt_atTop y))
    have hpos : 0 < min δ B / 2 := half_pos (lt_min hδ hB)
    exact ⟨min δ B / 2, hpos, (half_lt_self (lt_min hδ hB)).trans_le (min_le_right _ _),
      hb (by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith [min_le_left δ B]) hpos⟩
  obtain ⟨x₀, hx₀_gt, hx₀_lt, hx₀_val⟩ := hex_lt (g 1) 1 one_pos
  obtain ⟨a, ha, ha_sl⟩ := hmvt g hg_diff hx₀_gt hx₀_lt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htop.eventually_gt_atTop (g 1))
  obtain ⟨b, hb, hb_sl⟩ := hmvt g hg_diff zero_lt_one (by linarith [le_max_right N 2] : 1 < max N 2)
  obtain ⟨R_b, hRb_mem, hRb_zero⟩ := intermediate_value_Icc (ha.2.trans hb.1).le (fun u hu ↦
      (hdg_diff (lt_of_lt_of_le (hx₀_gt.trans ha.1) hu.1)).continuousAt.continuousWithinAt)
    ⟨(ha_sl ▸ div_neg_of_neg_of_pos (by linarith) (by linarith)).le,
      (hb_sl ▸ div_pos (by linarith [hN (max N 2) (le_max_left N 2)])
        (by linarith [le_max_right N 2])).le⟩
  have hRb_pos : 0 < R_b := lt_of_lt_of_le (hx₀_gt.trans ha.1) hRb_mem.1
  have hneg_lt {R} (hR : 0 < R) (hlt : R < R_b) : deriv g R < 0 :=
    hRb_zero ▸ hdg_mono hR hRb_pos hlt
  have hpos_gt {R} (hgt : R_b < R) : 0 < deriv g R :=
    hRb_zero ▸ hdg_mono hRb_pos (hRb_pos.trans hgt) hgt
  have huniq (R : ℝ) (hR : 0 < R) (h0R : deriv g R = 0) : R = R_b := by
    rcases lt_trichotomy R R_b with hlt | rfl | hgt <;>
      [linarith [hneg_lt hR hlt]; rfl; linarith [hpos_gt hgt]]
  have hanti : StrictAntiOn g (Ioc 0 R_b) := fun x hx y hy hxy ↦ by
    obtain ⟨c, hc, hsl⟩ := hmvt g hg_diff hx.1 hxy
    have hcn := hneg_lt (hx.1.trans hc.1) (lt_of_lt_of_le hc.2 hy.2)
    rw [hsl, div_neg_iff] at hcn; rcases hcn with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  have hmono : StrictMonoOn g (Ici R_b) := fun x hx y _ hxy ↦ by
    obtain ⟨c, hc, hsl⟩ := hmvt g hg_diff (hRb_pos.trans_le hx) hxy
    have hcp := hpos_gt (lt_of_le_of_lt hx hc.1)
    rw [hsl, div_pos_iff_of_pos_right (sub_pos.mpr hxy)] at hcp; linarith
  have hmin_s {R} (hR : 0 < R) (hne : R ≠ R_b) : g R_b < g R :=
    (lt_or_gt_of_ne hne).elim (fun h ↦ hanti ⟨hR, h.le⟩ ⟨hRb_pos, le_rfl⟩ h)
      (fun h ↦ hmono le_rfl h.le h)
  refine ⟨R_b, hRb_pos, hRb_zero, huniq, fun _ ↦ hneg_lt, fun _ ↦ hpos_gt, fun y hy ↦ ?_, ?_,
    fun y hy ↦ ?_⟩
  · ext R; simp only [mem_ofPred, mem_empty_iff_false, iff_false, not_and]; intro hR heq
    by_cases hne : R = R_b <;> [subst hne; linarith [hmin_s hR hne]]; linarith
  · ext R; simp only [mem_ofPred, mem_singleton_iff]
    exact ⟨fun ⟨hR, heq⟩ ↦ by_contra fun hne ↦ by linarith [hmin_s hR hne],
      by rintro rfl; exact ⟨hRb_pos, rfl⟩⟩
  · obtain ⟨u, hu_pos, hu_lt, hu_val⟩ := hex_lt y R_b hRb_pos
    obtain ⟨R_lo, hRlo_m, hRlo_eq⟩ := intermediate_value_Icc' hu_lt.le
      (fun t ht ↦ (hg_diff (lt_of_lt_of_le hu_pos ht.1)).continuousAt.continuousWithinAt)
      ⟨hy.le, hu_val.le⟩
    have hRlo_pos : 0 < R_lo := lt_of_lt_of_le hu_pos hRlo_m.1
    have hRlo_lt : R_lo < R_b := lt_of_le_of_ne hRlo_m.2 fun he ↦ by subst he; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htop.eventually_gt_atTop y); let v := max M (R_b + 1)
    obtain ⟨R_hi, hRhi_m, hRhi_eq⟩ := intermediate_value_Icc
      (by linarith [le_max_right M (R_b + 1)] : R_b ≤ v)
      (fun t ht ↦ (hg_diff (lt_of_lt_of_le hRb_pos ht.1)).continuousAt.continuousWithinAt)
      ⟨hy.le, (hM v (le_max_left M (R_b + 1))).le⟩
    have hRhi_gt : R_b < R_hi := lt_of_le_of_ne hRhi_m.1 fun he ↦ by subst he; linarith
    refine ⟨R_lo, R_hi, hRlo_pos, hRlo_lt, hRhi_gt, ?_⟩
    ext R; simp only [mem_ofPred, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hR, heq⟩ ↦ (le_or_gt R R_b).imp
      (fun hle ↦ hanti.injOn ⟨hR, hle⟩ ⟨hRlo_pos, hRlo_lt.le⟩ (heq.symm.trans hRlo_eq.symm))
      (fun hgt ↦ hmono.injOn (mem_Ici.mpr hgt.le) (mem_Ici.mpr hRhi_gt.le)
        (heq.symm.trans hRhi_eq.symm)), by rintro (rfl | rfl) <;>
        [exact ⟨hRlo_pos, hRlo_eq.symm⟩; exact ⟨hRb_pos.trans hRhi_gt, hRhi_eq.symm⟩]⟩
private noncomputable def nonOverlapTerm (c B d R : ℝ) : ℝ :=
  ((R + c) ^ 2 + B) ^ 2 / ((R + c) * (R + d) ^ 2)
private lemma hasDerivAt_nonOverlapTerm {c B d R : ℝ} (hr : R + c ≠ 0) (hs : R + d ≠ 0) :
    HasDerivAt (nonOverlapTerm c B d) ((4 * (R + c) ^ 2 * ((R + c) ^ 2 + B) / (R + d) ^ 2 -
      2 * (R + c) * ((R + c) ^ 2 + B) ^ 2 / (R + d) ^ 3 -
      ((R + c) ^ 2 + B) ^ 2 / (R + d) ^ 2) / (R + c) ^ 2) R := by
  unfold nonOverlapTerm
  have hrc := (hasDerivAt_id' R).add_const c; have hrd := (hasDerivAt_id' R).add_const d
  exact (((((hrc.fun_pow 2).add_const B).fun_pow 2).fun_mul ((hrc.fun_mul (hrd.fun_pow 2)).inv
    (mul_ne_zero hr (pow_ne_zero 2 hs)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_deriv
        (by dsimp; field_simp [hr, hs]; ring)
private lemma hasDerivAt_deriv_nonOverlapTerm {c B d R : ℝ} (hr : R + c ≠ 0) (hs : R + d ≠ 0) :
    HasDerivAt (deriv (nonOverlapTerm c B d))
      ((6 * (R + c) ^ 2 * ((R + c) ^ 2 + B) ^ 2 / (R + d) ^ 4 -
        16 * (R + c) ^ 3 * ((R + c) ^ 2 + B) / (R + d) ^ 3 +
        4 * (R + c) * ((R + c) ^ 2 + B) ^ 2 / (R + d) ^ 3 +
        2 * ((R + c) ^ 2 + B) ^ 2 / (R + d) ^ 2 -
        4 * (R + c) ^ 2 * ((R + c) ^ 2 + B) / (R + d) ^ 2 +
        8 * (R + c) ^ 4 / (R + d) ^ 2) / (R + c) ^ 3) R := by
  have hev : deriv (nonOverlapTerm c B d) =ᶠ[𝓝 R] fun t ↦
      ((t + c) ^ 2 + B) * (3 * (t + c) ^ 2 * (t + d) - 2 * (t + c) ^ 3 -
        B * (t + d) - 2 * B * (t + c)) / ((t + c) ^ 2 * (t + d) ^ 3) := by
    filter_upwards [(continuousAt_id.add continuousAt_const).eventually_ne hr,
      (continuousAt_id.add continuousAt_const).eventually_ne hs] with t (htc : t + c ≠ 0)
      (htd : t + d ≠ 0)
    rw [(hasDerivAt_nonOverlapTerm htc htd).deriv]; field_simp [htc, htd]; ring
  have hrc := (hasDerivAt_id' R).add_const c; have hrd := (hasDerivAt_id' R).add_const d
  have hp2 := (((((hrc.fun_pow 2).const_mul 3).fun_mul hrd).fun_sub
    ((hrc.fun_pow 3).const_mul 2)).fun_sub (hrd.const_mul B)).fun_sub (hrc.const_mul (2 * B))
  exact (((((hrc.fun_pow 2).add_const B).fun_mul hp2).div
    ((hrc.fun_pow 2).fun_mul (hrd.fun_pow 3))
    (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 3 hs))).congr_of_eventuallyEq
      hev).congr_deriv (by dsimp; field_simp [hr, hs]; ring)
private lemma deriv_deriv_nonOverlapTerm_pos {c B d R : ℝ} (hB : 0 < B) (hr : 0 < R + c)
    (hs : 0 < R + d) : 0 < deriv (deriv (nonOverlapTerm c B d)) R := by
  rw [(hasDerivAt_deriv_nonOverlapTerm hr.ne' hs.ne').deriv]; set r := R + c; set s := R + d
  rw [show (6 * r ^ 2 * (r ^ 2 + B) ^ 2 / s ^ 4 - 16 * r ^ 3 * (r ^ 2 + B) / s ^ 3 +
      4 * r * (r ^ 2 + B) ^ 2 / s ^ 3 + 2 * (r ^ 2 + B) ^ 2 / s ^ 2 -
      4 * r ^ 2 * (r ^ 2 + B) / s ^ 2 + 8 * r ^ 4 / s ^ 2) / r ^ 3 =
      (6 * r ^ 4 * (r - s) ^ 2 + 2 * B * r ^ 3 * (6 * r - 4 * s) +
        B ^ 2 * (6 * r ^ 2 + 4 * r * s + 2 * s ^ 2)) / (r ^ 3 * s ^ 4) by
    field_simp [hr.ne', hs.ne']; ring]
  refine div_pos ?_ (by positivity)
  have hq : 0 < 6 * r ^ 2 + 4 * r * s + 2 * s ^ 2 := by positivity
  by_cases hcmp : 2 * s ≤ 3 * r
  · have : 0 ≤ 2 * B * r ^ 3 * (6 * r - 4 * s) := mul_nonneg (by positivity) (by linarith)
    nlinarith [sq_nonneg (r - s), pow_pos hr 4, sq_pos_of_pos hB]
  · push Not at hcmp
    have hsq_id : (6 * r ^ 2 + 4 * r * s + 2 * s ^ 2) *
        (6 * r ^ 4 * (r - s) ^ 2 + 2 * B * r ^ 3 * (6 * r - 4 * s) +
          B ^ 2 * (6 * r ^ 2 + 4 * r * s + 2 * s ^ 2)) =
        (B * (6 * r ^ 2 + 4 * r * s + 2 * s ^ 2) + r ^ 3 * (6 * r - 4 * s)) ^ 2 +
          4 * r ^ 4 * s ^ 2 * (3 * s ^ 2 - 4 * r ^ 2) := by ring
    nlinarith [sq_nonneg (B * (6 * r ^ 2 + 4 * r * s + 2 * s ^ 2) + r ^ 3 * (6 * r - 4 * s)),
      mul_pos (mul_pos (pow_pos hr 4) (sq_pos_of_pos hs))
        (by nlinarith : 0 < 3 * s ^ 2 - 4 * r ^ 2)]
private lemma exists_pos_real_root_of_c0_neg {c₂ c₁ c₀ : ℝ} (hc₀ : c₀ < 0) :
    ∃ x : ℝ, 0 < x ∧ x ^ 6 + c₂ * x ^ 4 + c₁ * x ^ 2 + c₀ = 0 := by
  let p : ℝ → ℝ := fun x ↦ x ^ 6 + c₂ * x ^ 4 + c₁ * x ^ 2 + c₀
  let M : ℝ := 1 + |c₂| + |c₁| + |c₀|
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg c₂, abs_nonneg c₁, abs_nonneg c₀]
  have hpM : 0 ≤ p M := by
    have h14 := one_le_pow₀ (n := 4) hM1; have h24 := pow_le_pow_right₀ hM1 (by norm_num : 2 ≤ 4)
    have h56 := pow_le_pow_right₀ hM1 (by norm_num : 5 ≤ 6)
    have hdef : (1 + |c₂| + |c₁| + |c₀|) * M ^ 4 = M ^ 5 := by dsimp [M]; ring
    have hb2 := mul_le_mul_of_nonneg_right (neg_abs_le c₂) (by positivity : 0 ≤ M ^ 4)
    have hb1 := (mul_le_mul_of_nonpos_left h24 (neg_nonpos.mpr (abs_nonneg c₁))).trans
      (mul_le_mul_of_nonneg_right (neg_abs_le c₁) (by positivity))
    have hb0 := (by nlinarith [abs_nonneg c₀] : -|c₀| * M ^ 4 ≤ -|c₀|).trans (neg_abs_le c₀)
    dsimp [p]; linarith
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ M)
    ((((continuous_pow 6).add (continuous_const.mul (continuous_pow 4))).add
      (continuous_const.mul (continuous_pow 2))).add continuous_const).continuousOn
    ⟨by simpa [p] using hc₀.le, hpM⟩
  exact ⟨x, lt_of_le_of_ne hx_mem.1 fun h0 ↦ by subst h0; simp at hx_eq; linarith, hx_eq⟩
private lemma mul_div_cube_eq {a x : ℝ} (hx : x ≠ 0) : a * x / x ^ 3 = a / x ^ 2 := by
  rw [show x ^ 3 = x ^ 2 * x by ring, mul_div_mul_right a (x ^ 2) hx]
private lemma div_abs_cube_eq (x : ℝ) : x / |x| ^ 3 = 1 / (x * |x|) := by
  by_cases hx : x = 0 <;> [simp [hx];
    (rw [show |x| ^ 3 = x ^ 2 * |x| by rw [pow_succ, sq_abs]]; field_simp [hx, abs_ne_zero.mpr hx])]
private lemma coordHessian_offDiag_zero_of_eventually_deriv_zero {V : (Fin 3 → ℝ) → ℝ}
    {r θ₁ θ₂ : ℝ} (hcd : ContDiffAt ℝ 2 V ![r, θ₁, θ₂])
    (hev1 : (fun s ↦ deriv (fun u ↦ V ![s, u, θ₂]) θ₁) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ))
    (hev2 : (fun s ↦ deriv (fun u ↦ V ![s, θ₁, u]) θ₂) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ)) :
    let H := coordHessian V ![r, θ₁, θ₂]; H 0 1 = 0 ∧ H 0 2 = 0 ∧ H 1 0 = 0 ∧ H 2 0 = 0 := by
  have hSymm := coordHessian_isSymm hcd; have h01 : coordHessian V ![r, θ₁, θ₂] 0 1 = 0 := by
    rw [coordHessian_eq_iterated_partial hcd 0 1, Matrix.cons_val_zero,
      show (fun s ↦ deriv (fun u ↦ V (Function.update (Function.update ![r, θ₁, θ₂] 0 s) 1 u))
        (Function.update ![r, θ₁, θ₂] 0 s 1)) = fun s ↦ deriv (fun u ↦ V ![s, u, θ₂]) θ₁ by
          ext s; rw [show Function.update ![r, θ₁, θ₂] 0 s 1 = θ₁ by simp]; congr 1
          ext u; congr 1; ext i; fin_cases i <;> simp,
      hev1.deriv_eq, deriv_const]
  have h02 : coordHessian V ![r, θ₁, θ₂] 0 2 = 0 := by
    rw [coordHessian_eq_iterated_partial hcd 0 2, Matrix.cons_val_zero,
      show (fun s ↦ deriv (fun u ↦ V (Function.update (Function.update ![r, θ₁, θ₂] 0 s) 2 u))
        (Function.update ![r, θ₁, θ₂] 0 s 2)) = fun s ↦ deriv (fun u ↦ V ![s, θ₁, u]) θ₂ by
          ext s; rw [show Function.update ![r, θ₁, θ₂] 0 s 2 = θ₂ by simp]; congr 1
          ext u; congr 1; ext i; fin_cases i <;> simp,
      hev2.deriv_eq, deriv_const]
  exact ⟨h01, h02, (congr_fun (congr_fun hSymm 0) 1).trans h01,
    (congr_fun (congr_fun hSymm 0) 2).trans h02⟩
private lemma continuousAt_fin3 (f₀ f₁ f₂ : ℝ → ℝ) (x : ℝ) (h₀ : ContinuousAt f₀ x)
    (h₁ : ContinuousAt f₁ x) (h₂ : ContinuousAt f₂ x) :
    ContinuousAt (fun t : ℝ ↦ (![f₀ t, f₁ t, f₂ t] : Fin 3 → ℝ)) x :=
  continuousAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h₀; exact h₁; exact h₂]
/-! ### 2. General `TwoDumbbells` Relative Equilibrium & Hessian Bridges -/
namespace TwoDumbbells
variable (S : TwoDumbbells)
theorem contDiffAt_amendedPotential_of_mem (L : ℝ) {q : Fin 3 → ℝ}
    (hq : q ∈ S.collisionFreeSet2DB) :
    ContDiffAt ℝ 2 (S.cyclicLagrangian2DB.amendedPotential L) q :=
  (funext fun x ↦ S.cyclicLagrangian2DB_amendedPotential L x) ▸
    ((S.contDiffOn_amendedPotential2DB L).contDiffAt
      (S.isOpen_collisionFreeSet2DB.mem_nhds hq)).of_le (by simp)
theorem isRelativeEquilibrium_iff_angMomSq (L : ℝ) {r θ₁ θ₂ ω : ℝ}
    (hmem : (![r, θ₁, θ₂] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB) :
    S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB L ![r, θ₁, θ₂] ω ↔
      ω = L / (r ^ 2 + S.moiSum) ∧ L ^ 2 = S.angMomSq2DB r θ₁ θ₂ ∧
        deriv (fun t ↦ S.amendedPotential2DB L r t θ₂) θ₁ = 0 ∧
        deriv (fun t ↦ S.amendedPotential2DB L r θ₁ t) θ₂ = 0 := by
  let q₀ : Fin 3 → ℝ := ![r, θ₁, θ₂]
  have hI_diff : DifferentiableAt ℝ S.cyclicLagrangian2DB.rotInertia q₀ :=
    (((differentiableAt_apply 0 q₀).pow 2).add_const S.moi₁).add_const S.moi₂
  have hUpot : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ S.potential2DB (q 0) (q 1) (q 2)) q₀ :=
    (S.contDiffOn_potential2DB.contDiffAt (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)).of_le
      (by simp)
  have hI_eq : S.cyclicLagrangian2DB.rotInertia q₀ = r ^ 2 + S.moiSum := by
    change r ^ 2 + S.moi₁ + S.moi₂ = r ^ 2 + S.moiSum; rw [S.moiSum_def]; ring
  rw [S.cyclicLagrangian2DB.isRelativeEquilibrium_iff_deriv_amendedPotential_eq_zero L
    hI_diff (hUpot.differentiableAt (by norm_num)) (hI_eq ▸ (S.rotInertia_pos r).ne'), hI_eq,
    show (∀ i : Fin 3, deriv (fun s ↦ S.cyclicLagrangian2DB.amendedPotential L
        (Function.update q₀ i s)) (q₀ i) = 0) ↔
      deriv (fun s ↦ S.amendedPotential2DB L s θ₁ θ₂) r = 0 ∧
      deriv (fun s ↦ S.amendedPotential2DB L r s θ₂) θ₁ = 0 ∧
      deriv (fun s ↦ S.amendedPotential2DB L r θ₁ s) θ₂ = 0 from
      ⟨fun h ↦ ⟨by simpa [q₀] using h 0, by simpa [q₀] using h 1, by simpa [q₀] using h 2⟩,
       fun ⟨h0, h1, h2⟩ i ↦ by
         fin_cases i <;> [simpa [q₀] using h0; simpa [q₀] using h1; simpa [q₀] using h2]⟩]
  have hr0 : 0 < r := hmem.1; have hd0 : ∀ u v, 0 < S.dist2DB u v r θ₁ θ₂ := hmem.2
  dsimp only [q₀]; simp only [S.deriv_amendedPotential2DB_r_eq_zero_iff L hr0 hd0, hmem, true_and]
theorem deriv_angMomSq2DB {r θ₁ θ₂ : ℝ} (hr : r ≠ 0)
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) : deriv (fun r' ↦ S.angMomSq2DB r' θ₁ θ₂) r =
      (3 * r ^ 2 - S.moiSum) * (r ^ 2 + S.moiSum) / r ^ 2 *
        (∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
          (r - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂) /
          (S.dist2DB u v r θ₁ θ₂) ^ 3) +
      (r ^ 2 + S.moiSum) ^ 2 / r * (∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
          (1 / (S.dist2DB u v r θ₁ θ₂) ^ 3 -
            3 * (r - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂) ^ 2 /
              (S.dist2DB u v r θ₁ θ₂) ^ 5)) := by
  have hfac : HasDerivAt (fun r' ↦ (r' ^ 2 + S.moiSum) ^ 2 / r')
      ((3 * r ^ 2 - S.moiSum) * (r ^ 2 + S.moiSum) / r ^ 2) r :=
    (((((hasDerivAt_pow 2 r).add_const S.moiSum).fun_pow 2).fun_mul
      (hasDerivAt_inv hr)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_deriv
        (by dsimp; field_simp [hr]; ring)
  have hsum : HasDerivAt (fun r' ↦ ∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
        (r' - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂) /
        (S.dist2DB u v r' θ₁ θ₂) ^ 3)
      (∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
        (1 / (S.dist2DB u v r θ₁ θ₂) ^ 3 -
          3 * (r - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂) ^ 2 /
            (S.dist2DB u v r θ₁ θ₂) ^ 5)) r :=
    HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ by
      have hn : HasDerivAt (fun r' ↦ S.massRatio₁ u * S.massRatio₂ v *
          (r' - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂))
          (S.massRatio₁ u * S.massRatio₂ v) r :=
        ((((hasDerivAt_id' r).sub_const _).add_const _).const_mul _).congr_deriv (by ring)
      have hds : HasDerivAt (fun r' ↦ S.distSq2DB u v r' θ₁ θ₂)
          (2 * (r - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂)) r :=
        (((((((hasDerivAt_pow 2 r).fun_sub
          (((hasDerivAt_id' r).const_mul (2 * S.rodOffset₁ u)).mul_const (Real.cos θ₁))).fun_add
          (((hasDerivAt_id' r).const_mul (2 * S.rodOffset₂ v)).mul_const
          (Real.cos θ₂))).sub_const _).add_const _).add_const _).congr_deriv (by ring))
      exact (hasDerivAt_div_sqrt_cube hn hds (hd u v)).congr_deriv
        (by have hne := (hd u v).ne'; rw [← dist2DB_def]; field_simp [hne])
  exact ((hfac.fun_mul hsum).congr_of_eventuallyEq
    (Eventually.of_forall fun r' ↦ S.angMomSq2DB_def r' θ₁ θ₂)).deriv
private lemma hasDerivAt_distSq_θ₁ (u v : Fin 2) (r θ₁ θ₂ : ℝ) :
    HasDerivAt (fun t ↦ S.distSq2DB u v r t θ₂)
      (2 * S.rodOffset₁ u * (r * Real.sin θ₁ + S.rodOffset₂ v * Real.sin (θ₁ - θ₂))) θ₁ :=
  ((((((hasDerivAt_const θ₁ (r ^ 2)).sub ((Real.hasDerivAt_cos θ₁).const_mul
    (2 * S.rodOffset₁ u * r))).add_const _).sub (((Real.hasDerivAt_cos (θ₁ - θ₂)).comp θ₁
    ((hasDerivAt_id' θ₁).sub_const θ₂)).const_mul (2 * S.rodOffset₁ u *
    S.rodOffset₂ v))).add_const _).add_const _).congr_deriv (by ring)
private lemma hasDerivAt_distSq_θ₂ (u v : Fin 2) (r θ₁ θ₂ : ℝ) :
    HasDerivAt (fun t ↦ S.distSq2DB u v r θ₁ t)
      (-2 * S.rodOffset₂ v * (r * Real.sin θ₂ + S.rodOffset₁ u * Real.sin (θ₁ - θ₂))) θ₂ :=
  (((((hasDerivAt_const θ₂ _).add ((Real.hasDerivAt_cos θ₂).const_mul
    (2 * S.rodOffset₂ v * r))).sub (((Real.hasDerivAt_cos (θ₁ - θ₂)).comp θ₂
    ((hasDerivAt_const θ₂ θ₁).sub (hasDerivAt_id' θ₂))).const_mul (2 * S.rodOffset₁ u *
    S.rodOffset₂ v))).add_const _).add_const _).congr_deriv (by ring)
theorem coordHessian_amendedPotential2DB_11 (L : ℝ) {r θ₁ θ₂ : ℝ}
    (hmem : (![r, θ₁, θ₂] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB) :
    coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, θ₁, θ₂] 1 1 =
      ∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
        (S.rodOffset₁ u * (r * Real.cos θ₁ + S.rodOffset₂ v * Real.cos (θ₁ - θ₂)) /
          (S.dist2DB u v r θ₁ θ₂) ^ 3 -
        3 * (S.rodOffset₁ u) ^ 2 * (r * Real.sin θ₁ + S.rodOffset₂ v * Real.sin (θ₁ - θ₂)) ^ 2 /
          (S.dist2DB u v r θ₁ θ₂) ^ 5) := by
  have hline := continuousAt_fin3 (fun _ ↦ r) id (fun _ ↦ θ₂) θ₁
    continuousAt_const continuousAt_id continuousAt_const
  have hev_d : deriv (fun t ↦ S.amendedPotential2DB L r t θ₂) =ᶠ[𝓝 θ₁] fun t ↦ ∑ u : Fin 2,
      ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₁ u *
        (r * Real.sin t + S.rodOffset₂ v * Real.sin (t - θ₂)) /
        (Real.sqrt (S.distSq2DB u v r t θ₂)) ^ 3 := by
    filter_upwards [hline.eventually (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)] with t ht
    have htd : ∀ u v, 0 < S.dist2DB u v r t θ₂ := ht.2
    rw [(S.hasDerivAt_amendedPotential2DB_θ₁ L htd).deriv]; repeat rw [Fin.sum_univ_two]
    simp only [massRatio₁_zero, massRatio₁_one, massRatio₂_zero, massRatio₂_one,
      rodOffset₁_zero, rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one, dist2DB_def]; ring
  have hd0 : ∀ u v, 0 < Real.sqrt (S.distSq2DB u v r θ₁ θ₂) := hmem.2
  have hnum (u v : Fin 2) : HasDerivAt (fun t ↦ S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₁ u *
        (r * Real.sin t + S.rodOffset₂ v * Real.sin (t - θ₂)))
      (S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₁ u *
        (r * Real.cos θ₁ + S.rodOffset₂ v * Real.cos (θ₁ - θ₂))) θ₁ :=
    (((((Real.hasDerivAt_sin θ₁).const_mul r).fun_add (((Real.hasDerivAt_sin (θ₁ - θ₂)).comp θ₁
      ((hasDerivAt_id' θ₁).sub_const θ₂)).const_mul (S.rodOffset₂ v))).const_mul _).congr_deriv
        (by ring))
  rw [coordHessian_diag_eq_deriv_deriv (S.contDiffAt_amendedPotential_of_mem L hmem) 1,
    show (fun u ↦ S.cyclicLagrangian2DB.amendedPotential L (Function.update ![r, θ₁, θ₂] 1 u)) =
      fun t ↦ S.amendedPotential2DB L r t θ₂ by ext t; simp,
    Matrix.cons_val_one, Matrix.cons_val_zero, deriv_sum_div_dist_cube_of_eventuallyEq hev_d hnum
      (fun u v ↦ S.hasDerivAt_distSq_θ₁ u v r θ₁ θ₂) hd0]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hne := (hd0 u v).ne'; rw [← dist2DB_def] at hne ⊢; field_simp [hne]
theorem coordHessian_amendedPotential2DB_22 (L : ℝ) {r θ₁ θ₂ : ℝ}
    (hmem : (![r, θ₁, θ₂] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB) :
    coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, θ₁, θ₂] 2 2 =
      ∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
        (-S.rodOffset₂ v * (r * Real.cos θ₂ - S.rodOffset₁ u * Real.cos (θ₁ - θ₂)) /
          (S.dist2DB u v r θ₁ θ₂) ^ 3 -
        3 * (S.rodOffset₂ v) ^ 2 * (r * Real.sin θ₂ + S.rodOffset₁ u * Real.sin (θ₁ - θ₂)) ^ 2 /
          (S.dist2DB u v r θ₁ θ₂) ^ 5) := by
  have hline := continuousAt_fin3 (fun _ ↦ r) (fun _ ↦ θ₁) id θ₂
    continuousAt_const continuousAt_const continuousAt_id
  have hev_d : deriv (fun t ↦ S.amendedPotential2DB L r θ₁ t) =ᶠ[𝓝 θ₂] fun t ↦ ∑ u : Fin 2,
      ∑ v : Fin 2, (-S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₂ v *
        (r * Real.sin t + S.rodOffset₁ u * Real.sin (θ₁ - t))) /
        (Real.sqrt (S.distSq2DB u v r θ₁ t)) ^ 3 := by
    filter_upwards [hline.eventually (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)] with t ht
    have htd : ∀ u v, 0 < S.dist2DB u v r θ₁ t := ht.2
    rw [(S.hasDerivAt_amendedPotential2DB_θ₂ L htd).deriv]; repeat rw [Fin.sum_univ_two]
    simp only [massRatio₁_zero, massRatio₁_one, massRatio₂_zero, massRatio₂_one,
      rodOffset₁_zero, rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one, dist2DB_def]; ring
  have hd0 : ∀ u v, 0 < Real.sqrt (S.distSq2DB u v r θ₁ θ₂) := hmem.2
  have hnum (u v : Fin 2) : HasDerivAt (fun t ↦ -S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₂ v *
        (r * Real.sin t + S.rodOffset₁ u * Real.sin (θ₁ - t)))
      (-S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₂ v *
        (r * Real.cos θ₂ - S.rodOffset₁ u * Real.cos (θ₁ - θ₂))) θ₂ :=
    (((((Real.hasDerivAt_sin θ₂).const_mul r).fun_add (((Real.hasDerivAt_sin (θ₁ - θ₂)).comp θ₂
      ((hasDerivAt_const θ₂ θ₁).fun_sub (hasDerivAt_id' θ₂))).const_mul
        (S.rodOffset₁ u))).const_mul _).congr_deriv (by ring))
  rw [coordHessian_diag_eq_deriv_deriv (S.contDiffAt_amendedPotential_of_mem L hmem) 2,
    show (fun u ↦ S.cyclicLagrangian2DB.amendedPotential L (Function.update ![r, θ₁, θ₂] 2 u)) =
      fun t ↦ S.amendedPotential2DB L r θ₁ t by ext t; simp,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    deriv_sum_div_dist_cube_of_eventuallyEq hev_d hnum
      (fun u v ↦ S.hasDerivAt_distSq_θ₂ u v r θ₁ θ₂) hd0]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hne := (hd0 u v).ne'; rw [← dist2DB_def] at hne ⊢; field_simp [hne]
theorem coordHessian_amendedPotential2DB_12 (L : ℝ) {r θ₁ θ₂ : ℝ}
    (hmem : (![r, θ₁, θ₂] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB) :
    coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, θ₁, θ₂] 1 2 =
      ∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
        (-S.rodOffset₁ u * S.rodOffset₂ v * Real.cos (θ₁ - θ₂) / (S.dist2DB u v r θ₁ θ₂) ^ 3 +
        3 * S.rodOffset₁ u * S.rodOffset₂ v *
          (r * Real.sin θ₂ + S.rodOffset₁ u * Real.sin (θ₁ - θ₂)) *
          (r * Real.sin θ₁ + S.rodOffset₂ v * Real.sin (θ₁ - θ₂)) /
          (S.dist2DB u v r θ₁ θ₂) ^ 5) := by
  have hline := continuousAt_fin3 (fun _ ↦ r) id (fun _ ↦ θ₂) θ₁
    continuousAt_const continuousAt_id continuousAt_const
  have hev_d : (fun s ↦ deriv (fun u ↦ S.amendedPotential2DB L r s u) θ₂) =ᶠ[𝓝 θ₁] fun s ↦
      ∑ u : Fin 2, ∑ v : Fin 2, (-S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₂ v *
        (r * Real.sin θ₂ + S.rodOffset₁ u * Real.sin (s - θ₂))) /
        (Real.sqrt (S.distSq2DB u v r s θ₂)) ^ 3 := by
    filter_upwards [hline.eventually (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)] with s hs
    have hsd : ∀ u v, 0 < S.dist2DB u v r s θ₂ := hs.2
    rw [(S.hasDerivAt_amendedPotential2DB_θ₂ L hsd).deriv]; repeat rw [Fin.sum_univ_two]
    simp only [massRatio₁_zero, massRatio₁_one, massRatio₂_zero, massRatio₂_one,
      rodOffset₁_zero, rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one, dist2DB_def]; ring
  have hd0 : ∀ u v, 0 < Real.sqrt (S.distSq2DB u v r θ₁ θ₂) := hmem.2
  have hnum (u v : Fin 2) : HasDerivAt (fun s ↦ -S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₂ v *
        (r * Real.sin θ₂ + S.rodOffset₁ u * Real.sin (s - θ₂)))
      (-S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₁ u * S.rodOffset₂ v * Real.cos (θ₁ - θ₂))
      θ₁ :=
    (((((Real.hasDerivAt_sin (θ₁ - θ₂)).comp θ₁ ((hasDerivAt_id' θ₁).sub_const θ₂)).const_mul
      (S.rodOffset₁ u)).const_add (r * Real.sin θ₂)).const_mul _).congr_deriv (by ring)
  rw [coordHessian_eq_iterated_partial (S.contDiffAt_amendedPotential_of_mem L hmem) 1 2,
    Matrix.cons_val_one, Matrix.cons_val_zero, show (fun s ↦ deriv (fun u ↦
      S.cyclicLagrangian2DB.amendedPotential L (Function.update (Function.update ![r, θ₁, θ₂] 1 s)
        2 u)) (Function.update ![r, θ₁, θ₂] 1 s 2)) =
      fun s ↦ deriv (fun u ↦ S.amendedPotential2DB L r s u) θ₂ by
        ext s; rw [show Function.update ![r, θ₁, θ₂] 1 s 2 = θ₂ by simp]; congr 1; ext u; simp,
    hev_d.deriv_eq, (HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦
      hasDerivAt_div_sqrt_cube (hnum u v) (S.hasDerivAt_distSq_θ₁ u v r θ₁ θ₂) (hd0 u v)).deriv]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hne := (hd0 u v).ne'; rw [← dist2DB_def] at hne ⊢; field_simp [hne]; ring
/-! ### 3. Section 5.3.1 — Collinear Configuration `(θ₁, θ₂) = (0, 0)` -/
/-- First (most negative) collinear collision radius `r₄ = -x₂₁ ℓ₂ - x₁₂ ℓ₁`. -/
def collinearCollisionR4 : ℝ := -S.x₂₁ * S.ℓ₂ - S.x₁₂ * S.ℓ₁
/-- Second collinear collision radius `r₃ = -x₂₁ ℓ₂ + x₁₁ ℓ₁`. -/
def collinearCollisionR3 : ℝ := -S.x₂₁ * S.ℓ₂ + S.x₁₁ * S.ℓ₁
/-- Third collinear collision radius `r₂ = x₂₂ ℓ₂ - x₁₂ ℓ₁`. -/
def collinearCollisionR2 : ℝ := S.x₂₂ * S.ℓ₂ - S.x₁₂ * S.ℓ₁
/-- Fourth (positive) collinear collision radius `r₁ = x₂₂ ℓ₂ + x₁₁ ℓ₁`. -/
def collinearCollisionR1 : ℝ := S.x₂₂ * S.ℓ₂ + S.x₁₁ * S.ℓ₁
theorem collinearCollisionR4_def : S.collinearCollisionR4 = -S.x₂₁ * S.ℓ₂ - S.x₁₂ * S.ℓ₁ := rfl
theorem collinearCollisionR3_def : S.collinearCollisionR3 = -S.x₂₁ * S.ℓ₂ + S.x₁₁ * S.ℓ₁ := rfl
theorem collinearCollisionR2_def : S.collinearCollisionR2 = S.x₂₂ * S.ℓ₂ - S.x₁₂ * S.ℓ₁ := rfl
theorem collinearCollisionR1_def : S.collinearCollisionR1 = S.x₂₂ * S.ℓ₂ + S.x₁₁ * S.ℓ₁ := rfl
theorem collinearCollisionR4_neg : S.collinearCollisionR4 < 0 := by
  rw [collinearCollisionR4_def]; nlinarith [S.hx₂₁, S.hℓ₂, S.hx₁₂, S.hℓ₁]
theorem collinearCollisionR1_pos : 0 < S.collinearCollisionR1 := by
  rw [collinearCollisionR1_def]; nlinarith [S.hx₂₂, S.hℓ₂, S.hx₁₁, S.hℓ₁]
theorem collinearCollisionR4_lt_R3 : S.collinearCollisionR4 < S.collinearCollisionR3 := by
  rw [collinearCollisionR4_def, collinearCollisionR3_def]; nlinarith [S.hx₁₁, S.hx₁₂, S.hℓ₁]
theorem collinearCollisionR4_lt_R2 : S.collinearCollisionR4 < S.collinearCollisionR2 := by
  rw [collinearCollisionR4_def, collinearCollisionR2_def]; nlinarith [S.hx₂₁, S.hx₂₂, S.hℓ₂]
theorem collinearCollisionR3_lt_R1 : S.collinearCollisionR3 < S.collinearCollisionR1 := by
  rw [collinearCollisionR3_def, collinearCollisionR1_def]; nlinarith [S.hx₂₁, S.hx₂₂, S.hℓ₂]
theorem collinearCollisionR2_lt_R1 : S.collinearCollisionR2 < S.collinearCollisionR1 := by
  rw [collinearCollisionR2_def, collinearCollisionR1_def]; nlinarith [S.hx₁₁, S.hx₁₂, S.hℓ₁]
theorem dist2DB_collinear (u v : Fin 2) (r : ℝ) :
    S.dist2DB u v r 0 0 = |r + S.rodOffset₂ v - S.rodOffset₁ u| := by
  rw [dist2DB_def, S.distSq2DB_eq_sum_sq, Real.cos_zero, Real.sin_zero]; simp [Real.sqrt_sq_eq_abs]
theorem collinear_dist2DB_pos_iff (r : ℝ) : (∀ u v : Fin 2, 0 < S.dist2DB u v r 0 0) ↔
    r ∉ ({S.collinearCollisionR4, S.collinearCollisionR3, S.collinearCollisionR2,
      S.collinearCollisionR1} : Set ℝ) := by
  rw [Fin.forall_fin_two]; simp only [Fin.forall_fin_two, dist2DB_collinear, rodOffset₁_zero,
    rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one, abs_pos, mem_insert_iff, mem_singleton_iff,
    collinearCollisionR4_def, collinearCollisionR3_def, collinearCollisionR2_def,
    collinearCollisionR1_def]; push Not
  exact ⟨fun ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩ ↦ ⟨fun _ ↦ h01 (by linarith), fun _ ↦ h11 (by linarith),
      fun _ ↦ h00 (by linarith), fun _ ↦ h10 (by linarith)⟩,
    fun ⟨h4, h3, h2, h1⟩ ↦ ⟨⟨fun _ ↦ h2 (by linarith), fun _ ↦ h4 (by linarith)⟩,
      ⟨fun _ ↦ h1 (by linarith), fun _ ↦ h3 (by linarith)⟩⟩⟩
theorem deriv_amendedPotential2DB_θ₁_collinear (L : ℝ) {r : ℝ}
    (hd : ∀ u v, 0 < S.dist2DB u v r 0 0) : deriv (S.amendedPotential2DB L r · 0) 0 = 0 := by
  rw [(S.hasDerivAt_amendedPotential2DB_θ₁ L hd).deriv]; simp
theorem deriv_amendedPotential2DB_θ₂_collinear (L : ℝ) {r : ℝ}
    (hd : ∀ u v, 0 < S.dist2DB u v r 0 0) : deriv (S.amendedPotential2DB L r 0 ·) 0 = 0 := by
  rw [(S.hasDerivAt_amendedPotential2DB_θ₂ L hd).deriv]; simp
/-- Universal signed-distance formula for `angMomSq2DB r 0 0` across all `r : ℝ`. -/
theorem angMomSq2DB_collinear (r : ℝ) : S.angMomSq2DB r 0 0 =
    ((r ^ 2 + S.moiSum) ^ 2 / r) * S.x₁₁ *
      (S.x₂₁ / ((r + S.x₁₂ * S.ℓ₁ - S.x₂₂ * S.ℓ₂) * |r + S.x₁₂ * S.ℓ₁ - S.x₂₂ * S.ℓ₂|) +
        S.x₂₂ / ((r + S.x₁₂ * S.ℓ₁ + S.x₂₁ * S.ℓ₂) * |r + S.x₁₂ * S.ℓ₁ + S.x₂₁ * S.ℓ₂|)) +
    ((r ^ 2 + S.moiSum) ^ 2 / r) * S.x₁₂ *
      (S.x₂₁ / ((r - S.x₁₁ * S.ℓ₁ - S.x₂₂ * S.ℓ₂) * |r - S.x₁₁ * S.ℓ₁ - S.x₂₂ * S.ℓ₂|) +
        S.x₂₂ / ((r - S.x₁₁ * S.ℓ₁ + S.x₂₁ * S.ℓ₂) * |r - S.x₁₁ * S.ℓ₁ + S.x₂₁ * S.ℓ₂|)) := by
  rw [S.angMomSq2DB_expand]; simp only [Real.cos_zero, mul_one, dist2DB_collinear, rodOffset₁_zero,
    rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one,
    show r + -S.x₂₂ * S.ℓ₂ - -S.x₁₂ * S.ℓ₁ = r + S.x₁₂ * S.ℓ₁ - S.x₂₂ * S.ℓ₂ by ring,
    show r + S.x₂₁ * S.ℓ₂ - -S.x₁₂ * S.ℓ₁ = r + S.x₁₂ * S.ℓ₁ + S.x₂₁ * S.ℓ₂ by ring,
    show r + -S.x₂₂ * S.ℓ₂ - S.x₁₁ * S.ℓ₁ = r - S.x₁₁ * S.ℓ₁ - S.x₂₂ * S.ℓ₂ by ring,
    show r + S.x₂₁ * S.ℓ₂ - S.x₁₁ * S.ℓ₁ = r - S.x₁₁ * S.ℓ₁ + S.x₂₁ * S.ℓ₂ by ring,
    mul_div_assoc, div_abs_cube_eq]; ring
/-- Printed collinear `L²` formula `\eqref{eq:2DB_Col_LS_EQ}` (lines 1042–1044) on `r > r₄`. -/
theorem angMomSq2DB_collinear_of_gt_R4 {r : ℝ} (hr : S.collinearCollisionR4 < r) :
    S.angMomSq2DB r 0 0 = ((r ^ 2 + S.moiSum) ^ 2 / r) * S.x₁₁ *
      (S.x₂₁ / ((r + S.x₁₂ * S.ℓ₁ - S.x₂₂ * S.ℓ₂) * |r + S.x₁₂ * S.ℓ₁ - S.x₂₂ * S.ℓ₂|) +
        S.x₂₂ / (r + S.x₁₂ * S.ℓ₁ + S.x₂₁ * S.ℓ₂) ^ 2) + ((r ^ 2 + S.moiSum) ^ 2 / r) * S.x₁₂ *
      (S.x₂₁ / ((r - S.x₁₁ * S.ℓ₁ - S.x₂₂ * S.ℓ₂) * |r - S.x₁₁ * S.ℓ₁ - S.x₂₂ * S.ℓ₂|) +
        S.x₂₂ / ((r - S.x₁₁ * S.ℓ₁ + S.x₂₁ * S.ℓ₂) * |r - S.x₁₁ * S.ℓ₁ + S.x₂₁ * S.ℓ₂|)) := by
  have hp : 0 < r + S.x₁₂ * S.ℓ₁ + S.x₂₁ * S.ℓ₂ := by rw [collinearCollisionR4_def] at hr; linarith
  rw [S.angMomSq2DB_collinear, abs_of_pos hp]; ring
theorem isRelativeEquilibrium_collinear_iff (L : ℝ) {r ω : ℝ} (hr : 0 < r)
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r 0 0) :
    S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB L ![r, 0, 0] ω ↔
      ω = L / (r ^ 2 + S.moiSum) ∧ L ^ 2 = S.angMomSq2DB r 0 0 := by
  rw [S.isRelativeEquilibrium_iff_angMomSq L ⟨hr, hd⟩,
    S.deriv_amendedPotential2DB_θ₁_collinear L hd,
    S.deriv_amendedPotential2DB_θ₂_collinear L hd]; simp
/-! ### 4. Non-Overlapped Collinear Regime `r > r₁` (lines 1065–1106) -/
/-- Shifted non-overlapped collinear `L²(R) := angMomSq2DB (R + r₁) 0 0`. -/
noncomputable def nonOverlapAngMomSq2DB (R : ℝ) : ℝ :=
  S.angMomSq2DB (R + S.collinearCollisionR1) 0 0
theorem nonOverlapAngMomSq2DB_def (R : ℝ) :
    S.nonOverlapAngMomSq2DB R = S.angMomSq2DB (R + S.collinearCollisionR1) 0 0 := rfl
theorem collinear_dist2DB_of_gt_R1 {r : ℝ} (hr : S.collinearCollisionR1 < r) :
    S.dist2DB 0 0 r 0 0 = r - S.collinearCollisionR1 + S.ℓ₁ ∧
      S.dist2DB 0 1 r 0 0 = r - S.collinearCollisionR1 + 1 ∧
      S.dist2DB 1 0 r 0 0 = r - S.collinearCollisionR1 ∧
      S.dist2DB 1 1 r 0 0 = r - S.collinearCollisionR1 + S.ℓ₂ := by
  have hx₁₂ : S.x₁₂ = 1 - S.x₁₁ := by linarith [S.hx₁_sum]
  have hx₂₁ : S.x₂₁ = 1 - S.x₂₂ := by linarith [S.hx₂_sum]
  have hℓ₂ : S.ℓ₂ = 1 - S.ℓ₁ := by linarith [S.hℓ_sum]
  simp only [dist2DB_collinear, rodOffset₁_zero, rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one]
  refine ⟨by rw [show r + -S.x₂₂ * S.ℓ₂ - -S.x₁₂ * S.ℓ₁ = r - S.collinearCollisionR1 + S.ℓ₁ by
      rw [collinearCollisionR1_def, hx₁₂]; ring, abs_of_pos (by linarith [S.hℓ₁])], ?_, ?_, ?_⟩
  · rw [show r + S.x₂₁ * S.ℓ₂ - -S.x₁₂ * S.ℓ₁ = r - S.collinearCollisionR1 + 1 by
      rw [collinearCollisionR1_def, hx₁₂, hx₂₁, hℓ₂]; ring, abs_of_pos (by linarith)]
  · rw [show r + -S.x₂₂ * S.ℓ₂ - S.x₁₁ * S.ℓ₁ = r - S.collinearCollisionR1 by
      rw [collinearCollisionR1_def]; ring, abs_of_pos (sub_pos.mpr hr)]
  · rw [show r + S.x₂₁ * S.ℓ₂ - S.x₁₁ * S.ℓ₁ = r - S.collinearCollisionR1 + S.ℓ₂ by
      rw [collinearCollisionR1_def, hx₂₁]; ring, abs_of_pos (by linarith [S.hℓ₂])]
theorem mem_collisionFreeSet2DB_collinear_of_gt_R1 {r : ℝ} (hr : S.collinearCollisionR1 < r) :
    (![r, 0, 0] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB := by
  obtain ⟨h00, h01, h10, h11⟩ := S.collinear_dist2DB_of_gt_R1 hr
  have hR := sub_pos.mpr hr; have := S.hℓ₁; have := S.hℓ₂
  exact ⟨S.collinearCollisionR1_pos.trans hr,
    fun u v ↦ by fin_cases u <;> fin_cases v <;> dsimp <;> linarith⟩
/-- Non-overlapped collinear `L²(R)` formula `\eqref{eq:2DB_Colinear_NoOver}` (lines 1065–1068). -/
theorem nonOverlapAngMomSq2DB_eq {R : ℝ} (hR : 0 < R) : S.nonOverlapAngMomSq2DB R =
    ((R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 2 + S.moiSum) ^ 2 / (R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) *
      (S.x₁₁ * S.x₂₁ / (R + S.ℓ₁) ^ 2 + S.x₁₂ * S.x₂₂ / (R + S.ℓ₂) ^ 2 +
        S.x₁₁ * S.x₂₂ / (R + 1) ^ 2 + S.x₁₂ * S.x₂₁ / R ^ 2) := by
  obtain ⟨h00, h01, h10, h11⟩ :=
    S.collinear_dist2DB_of_gt_R1 (by linarith : S.collinearCollisionR1 < R + S.collinearCollisionR1)
  rw [nonOverlapAngMomSq2DB_def, S.angMomSq2DB_expand]
  simp only [Real.cos_zero, mul_one, h00, h01, h10, h11, add_sub_cancel_right]
  have hx₁₂ : S.x₁₂ = 1 - S.x₁₁ := by linarith [S.hx₁_sum]
  have hx₂₁ : S.x₂₁ = 1 - S.x₂₂ := by linarith [S.hx₂_sum]
  have hℓ₂ : S.ℓ₂ = 1 - S.ℓ₁ := by linarith [S.hℓ_sum]
  rw [show R + S.collinearCollisionR1 = R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂ by
      rw [collinearCollisionR1_def]; ring,
    show R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂ + S.x₁₂ * S.ℓ₁ - S.x₂₂ * S.ℓ₂ = R + S.ℓ₁ by
      rw [hx₁₂]; ring,
    show R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂ + S.x₁₂ * S.ℓ₁ + S.x₂₁ * S.ℓ₂ = R + 1 by
      rw [hx₁₂, hx₂₁, hℓ₂]; ring,
    show R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂ - S.x₁₁ * S.ℓ₁ - S.x₂₂ * S.ℓ₂ = R by ring,
    show R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂ - S.x₁₁ * S.ℓ₁ + S.x₂₁ * S.ℓ₂ = R + S.ℓ₂ by
      rw [hx₂₁]; ring,
    mul_div_cube_eq (by linarith [S.hℓ₁]), mul_div_cube_eq (by linarith), mul_div_cube_eq hR.ne',
    mul_div_cube_eq (by linarith [S.hℓ₂])]; ring
theorem nonOverlapAngMomSq2DB_pos {R : ℝ} (hR : 0 < R) : 0 < S.nonOverlapAngMomSq2DB R := by
  rw [S.nonOverlapAngMomSq2DB_eq hR]
  have := S.moiSum_pos; have := S.hx₁₁; have := S.hx₁₂; have := S.hx₂₁; have := S.hx₂₂
  have := S.hℓ₁; have := S.hℓ₂; have := S.collinearCollisionR1_pos
  rw [collinearCollisionR1_def] at *; positivity
private lemma nonOverlapAngMomSq2DB_eventuallyEq_sum {R : ℝ} (hR : 0 < R) :
    S.nonOverlapAngMomSq2DB =ᶠ[𝓝 R] fun t ↦
      S.x₁₁ * S.x₂₁ * nonOverlapTerm (S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) S.moiSum S.ℓ₁ t +
      S.x₁₂ * S.x₂₂ * nonOverlapTerm (S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) S.moiSum S.ℓ₂ t +
      S.x₁₁ * S.x₂₂ * nonOverlapTerm (S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) S.moiSum 1 t +
      S.x₁₂ * S.x₂₁ * nonOverlapTerm (S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) S.moiSum 0 t := by
  filter_upwards [Ioi_mem_nhds hR] with t (ht : 0 < t); rw [S.nonOverlapAngMomSq2DB_eq ht]
  simp only [nonOverlapTerm, add_zero, ← add_assoc, div_eq_mul_inv, mul_inv]; ring
private lemma deriv_deriv_nonOverlapAngMomSq2DB_sum {R : ℝ} (hR : 0 < R) :
    deriv (deriv S.nonOverlapAngMomSq2DB) R = S.x₁₁ * S.x₂₁ *
        deriv (deriv (nonOverlapTerm (S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) S.moiSum S.ℓ₁)) R +
      S.x₁₂ * S.x₂₂ *
        deriv (deriv (nonOverlapTerm (S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) S.moiSum S.ℓ₂)) R +
      S.x₁₁ * S.x₂₂ * deriv (deriv (nonOverlapTerm (S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) S.moiSum 1)) R +
      S.x₁₂ * S.x₂₁ *
        deriv (deriv (nonOverlapTerm (S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) S.moiSum 0)) R := by
  let c := S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂; have hev1 : deriv S.nonOverlapAngMomSq2DB =ᶠ[𝓝 R] fun t ↦
      S.x₁₁ * S.x₂₁ * deriv (nonOverlapTerm c S.moiSum S.ℓ₁) t +
      S.x₁₂ * S.x₂₂ * deriv (nonOverlapTerm c S.moiSum S.ℓ₂) t +
      S.x₁₁ * S.x₂₂ * deriv (nonOverlapTerm c S.moiSum 1) t +
      S.x₁₂ * S.x₂₁ * deriv (nonOverlapTerm c S.moiSum 0) t := by
    filter_upwards [Ioi_mem_nhds hR] with t (ht : 0 < t)
    have htc : t + c ≠ 0 := by linarith [S.collinearCollisionR1_pos, S.collinearCollisionR1_def]
    have hd1 := hasDerivAt_nonOverlapTerm (B := S.moiSum) (d := S.ℓ₁) htc (by linarith [S.hℓ₁])
    have hd2 := hasDerivAt_nonOverlapTerm (B := S.moiSum) (d := S.ℓ₂) htc (by linarith [S.hℓ₂])
    have hd3 := hasDerivAt_nonOverlapTerm (B := S.moiSum) (d := 1) htc (by linarith)
    have hd4 := hasDerivAt_nonOverlapTerm (B := S.moiSum) (d := 0) htc (by linarith)
    rw [(S.nonOverlapAngMomSq2DB_eventuallyEq_sum ht).deriv_eq,
      ((((hd1.const_mul (S.x₁₁ * S.x₂₁)).fun_add (hd2.const_mul (S.x₁₂ * S.x₂₂))).fun_add
        (hd3.const_mul (S.x₁₁ * S.x₂₂))).fun_add (hd4.const_mul (S.x₁₂ * S.x₂₁))).deriv,
      hd1.deriv, hd2.deriv, hd3.deriv, hd4.deriv]
  have hrc : R + c ≠ 0 := by linarith [S.collinearCollisionR1_pos, S.collinearCollisionR1_def]
  have hdd1 := hasDerivAt_deriv_nonOverlapTerm (B := S.moiSum) (d := S.ℓ₁) hrc (by linarith [S.hℓ₁])
  have hdd2 := hasDerivAt_deriv_nonOverlapTerm (B := S.moiSum) (d := S.ℓ₂) hrc (by linarith [S.hℓ₂])
  have hdd3 := hasDerivAt_deriv_nonOverlapTerm (B := S.moiSum) (d := 1) hrc (by linarith)
  have hdd4 := hasDerivAt_deriv_nonOverlapTerm (B := S.moiSum) (d := 0) hrc (by linarith)
  rw [hev1.deriv_eq,
    ((((hdd1.const_mul (S.x₁₁ * S.x₂₁)).fun_add (hdd2.const_mul (S.x₁₂ * S.x₂₂))).fun_add
      (hdd3.const_mul (S.x₁₁ * S.x₂₂))).fun_add (hdd4.const_mul (S.x₁₂ * S.x₂₁))).deriv,
    hdd1.deriv, hdd2.deriv, hdd3.deriv, hdd4.deriv]
/-- Exact curvature formula `\eqref{eq:2DB_Col_LS_Curvature_EQ}` (lines 1078–1085). -/
theorem nonOverlapAngMomSq2DB_curvature_eq {R : ℝ} (hR : 0 < R) :
    (R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 3 * deriv (deriv S.nonOverlapAngMomSq2DB) R =
      6 * (R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 2 * (S.x₁₂ * S.x₂₂ / (R + S.ℓ₂) ^ 4 +
        S.x₁₂ * S.x₂₁ / R ^ 4 + S.x₁₁ * S.x₂₁ / (R + S.ℓ₁) ^ 4 + S.x₁₁ * S.x₂₂ / (R + 1) ^ 4) *
        ((R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 2 + S.moiSum) ^ 2 -
      16 * (R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 3 * (S.x₁₂ * S.x₂₂ / (R + S.ℓ₂) ^ 3 +
        S.x₁₂ * S.x₂₁ / R ^ 3 + S.x₁₁ * S.x₂₁ / (R + S.ℓ₁) ^ 3 + S.x₁₁ * S.x₂₂ / (R + 1) ^ 3) *
        ((R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 2 + S.moiSum) +
      4 * (R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) * (S.x₁₂ * S.x₂₂ / (R + S.ℓ₂) ^ 3 +
        S.x₁₂ * S.x₂₁ / R ^ 3 + S.x₁₁ * S.x₂₁ / (R + S.ℓ₁) ^ 3 + S.x₁₁ * S.x₂₂ / (R + 1) ^ 3) *
        ((R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 2 + S.moiSum) ^ 2 +
      2 * (S.x₁₂ * S.x₂₂ / (R + S.ℓ₂) ^ 2 + S.x₁₂ * S.x₂₁ / R ^ 2 +
        S.x₁₁ * S.x₂₁ / (R + S.ℓ₁) ^ 2 + S.x₁₁ * S.x₂₂ / (R + 1) ^ 2) *
        ((R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 2 + S.moiSum) ^ 2 -
      4 * (R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 2 * (S.x₁₂ * S.x₂₂ / (R + S.ℓ₂) ^ 2 +
        S.x₁₂ * S.x₂₁ / R ^ 2 + S.x₁₁ * S.x₂₁ / (R + S.ℓ₁) ^ 2 + S.x₁₁ * S.x₂₂ / (R + 1) ^ 2) *
        ((R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 2 + S.moiSum) +
      8 * (R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ^ 4 * (S.x₁₂ * S.x₂₂ / (R + S.ℓ₂) ^ 2 +
        S.x₁₂ * S.x₂₁ / R ^ 2 + S.x₁₁ * S.x₂₁ / (R + S.ℓ₁) ^ 2 + S.x₁₁ * S.x₂₂ / (R + 1) ^ 2) := by
  have hrc : R + (S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) ≠ 0 := by
    linarith [S.collinearCollisionR1_pos, S.collinearCollisionR1_def]
  rw [S.deriv_deriv_nonOverlapAngMomSq2DB_sum hR,
    (hasDerivAt_deriv_nonOverlapTerm (B := S.moiSum) (d := S.ℓ₁) hrc (by linarith [S.hℓ₁])).deriv,
    (hasDerivAt_deriv_nonOverlapTerm (B := S.moiSum) (d := S.ℓ₂) hrc (by linarith [S.hℓ₂])).deriv,
    (hasDerivAt_deriv_nonOverlapTerm (B := S.moiSum) (d := 1) hrc (by linarith)).deriv,
    (hasDerivAt_deriv_nonOverlapTerm (B := S.moiSum) (d := 0) hrc (by linarith)).deriv]
  simp only [add_zero, ← add_assoc] at hrc ⊢
  simp only [← mul_div_assoc, ← add_div, mul_div_cancel₀ _ (pow_ne_zero 3 hrc)]; ring
theorem deriv_deriv_nonOverlapAngMomSq2DB_pos {R : ℝ} (hR : 0 < R) :
    0 < deriv (deriv S.nonOverlapAngMomSq2DB) R := by
  have hrc : 0 < R + (S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂) := by
    linarith [S.collinearCollisionR1_pos, S.collinearCollisionR1_def]
  rw [S.deriv_deriv_nonOverlapAngMomSq2DB_sum hR]
  have hp1 := deriv_deriv_nonOverlapTerm_pos S.moiSum_pos hrc (by linarith [S.hℓ₁] : 0 < R + S.ℓ₁)
  have hp2 := deriv_deriv_nonOverlapTerm_pos S.moiSum_pos hrc (by linarith [S.hℓ₂] : 0 < R + S.ℓ₂)
  have hp3 := deriv_deriv_nonOverlapTerm_pos S.moiSum_pos hrc (by linarith : 0 < R + 1)
  have hp4 := deriv_deriv_nonOverlapTerm_pos S.moiSum_pos hrc (by linarith : 0 < R + 0)
  have := S.hx₁₁; have := S.hx₁₂; have := S.hx₂₁; have := S.hx₂₂; positivity
private lemma pow_three_le_sq_add_div {R r B : ℝ} (hR : 0 ≤ R) (hRr : R ≤ r) (hr : 0 < r)
    (hB : 0 ≤ B) : R ^ 3 ≤ (r ^ 2 + B) ^ 2 / r := by
  rw [le_div_iff₀ hr]; have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hRr 3) hr.le
  nlinarith [sq_nonneg r, sq_nonneg B]
theorem tendsto_nonOverlapAngMomSq2DB_zero : Tendsto S.nonOverlapAngMomSq2DB (𝓝[>] 0) atTop := by
  let C := S.moiSum ^ 2 * (S.x₁₂ * S.x₂₁) / (1 + S.collinearCollisionR1)
  have hB := S.moiSum_pos; have hx12 := S.hx₁₂; have hx21 := S.hx₂₁
  have hr1 := S.collinearCollisionR1_pos; have hC : 0 < C := by dsimp [C]; positivity
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop hC)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with R ⟨hR0, hR1⟩
  rw [S.nonOverlapAngMomSq2DB_eq hR0, show R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂ =
    R + S.collinearCollisionR1 by rw [collinearCollisionR1_def]; ring]
  have hrc : 0 < R + S.collinearCollisionR1 := by linarith
  have hf1 : S.moiSum ^ 2 / (1 + S.collinearCollisionR1) ≤
      ((R + S.collinearCollisionR1) ^ 2 + S.moiSum) ^ 2 / (R + S.collinearCollisionR1) :=
    (div_le_div_iff₀ (by positivity) hrc).mpr <| mul_le_mul
      (by nlinarith [sq_nonneg (R + S.collinearCollisionR1), sq_pos_of_pos hB])
      (by linarith) (by positivity) (by positivity)
  have hx11 := S.hx₁₁; have hx22 := S.hx₂₂; have := S.hℓ₁; have := S.hℓ₂
  have hrem : 0 ≤ S.x₁₁ * S.x₂₁ / (R + S.ℓ₁) ^ 2 + S.x₁₂ * S.x₂₂ / (R + S.ℓ₂) ^ 2 +
      S.x₁₁ * S.x₂₂ / (R + 1) ^ 2 := by positivity
  have hf2 : S.x₁₂ * S.x₂₁ * R⁻¹ ≤ S.x₁₁ * S.x₂₁ / (R + S.ℓ₁) ^ 2 +
      S.x₁₂ * S.x₂₂ / (R + S.ℓ₂) ^ 2 + S.x₁₁ * S.x₂₂ / (R + 1) ^ 2 + S.x₁₂ * S.x₂₁ / R ^ 2 := by
    have hRinv : R⁻¹ ≤ 1 / R ^ 2 :=
      inv_eq_one_div R ▸ one_div_le_one_div_of_le (sq_pos_of_pos hR0) (by nlinarith)
    have := mul_le_mul_of_nonneg_left hRinv (mul_pos hx12 hx21).le
    linarith [show S.x₁₂ * S.x₂₁ * (1 / R ^ 2) = S.x₁₂ * S.x₂₁ / R ^ 2 by ring]
  exact (show C * R⁻¹ = (S.moiSum ^ 2 / (1 + S.collinearCollisionR1)) * (S.x₁₂ * S.x₂₁ * R⁻¹) by
    dsimp [C]; ring) ▸ mul_le_mul hf1 hf2 (by positivity) (by positivity)
theorem tendsto_nonOverlapAngMomSq2DB_atTop : Tendsto S.nonOverlapAngMomSq2DB atTop atTop := by
  have hx11 := S.hx₁₁; have hx12 := S.hx₁₂; have hx21 := S.hx₂₁; have hx22 := S.hx₂₂
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop (mul_pos hx12 hx21))
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R (hR : 0 < R)
  rw [S.nonOverlapAngMomSq2DB_eq hR]; set r := R + S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂
  have hr : R < r := by dsimp [r]; linarith [S.collinearCollisionR1_pos, S.collinearCollisionR1_def]
  have hB := S.moiSum_pos; have := S.hℓ₁; have := S.hℓ₂
  have hf1 := pow_three_le_sq_add_div hR.le hr.le (hR.trans hr) hB.le
  have hrem : 0 ≤ S.x₁₁ * S.x₂₁ / (R + S.ℓ₁) ^ 2 + S.x₁₂ * S.x₂₂ / (R + S.ℓ₂) ^ 2 +
      S.x₁₁ * S.x₂₂ / (R + 1) ^ 2 := by positivity
  exact (show S.x₁₂ * S.x₂₁ * id R = R ^ 3 * (S.x₁₂ * S.x₂₁ / R ^ 2) by
    simp only [id_eq]; field_simp [hR.ne']) ▸ mul_le_mul hf1 (by linarith) (by positivity)
      (by positivity)
/-- Non-overlap collinear bifurcation (`\label{2DB_Colinear_NonOverlapped_Bifurcation_Thm}`,
lines 1070–1106): single saddle-node bifurcation of non-overlapped collinear RE (`r > r₁`) as
the angular momentum `L ≥ 0` varies across `L_b = √(angMomSq2DB r_b 0 0) > 0`. -/
theorem collinear_nonOverlap_bifurcation_2DB :
    ∃ r_b L_b : ℝ, S.collinearCollisionR1 < r_b ∧ deriv (fun r' ↦ S.angMomSq2DB r' 0 0) r_b = 0 ∧
      (∀ r > S.collinearCollisionR1, deriv (fun r' ↦ S.angMomSq2DB r' 0 0) r = 0 → r = r_b) ∧
      L_b = Real.sqrt (S.angMomSq2DB r_b 0 0) ∧ 0 < L_b ∧ (∀ L : ℝ, 0 ≤ L → L < L_b →
        {r : ℝ | S.collinearCollisionR1 < r ∧ L ^ 2 = S.angMomSq2DB r 0 0} = ∅) ∧
      {r : ℝ | S.collinearCollisionR1 < r ∧ L_b ^ 2 = S.angMomSq2DB r 0 0} = {r_b} ∧
      (∀ L : ℝ, L_b < L → ∃ r_lo r_hi : ℝ,
        S.collinearCollisionR1 < r_lo ∧ r_lo < r_b ∧ r_b < r_hi ∧
        {r : ℝ | S.collinearCollisionR1 < r ∧ L ^ 2 = S.angMomSq2DB r 0 0} = {r_lo, r_hi} ∧
        deriv (fun r' ↦ S.angMomSq2DB r' 0 0) r_lo < 0 ∧
        0 < deriv (fun r' ↦ S.angMomSq2DB r' 0 0) r_hi) := by
  have hcd : ∀ R > 0, ContDiffAt ℝ 2 S.nonOverlapAngMomSq2DB R := fun R hR ↦ by
    let c := S.x₁₁ * S.ℓ₁ + S.x₂₂ * S.ℓ₂
    have hrc : R + c ≠ 0 := by linarith [S.collinearCollisionR1_pos, S.collinearCollisionR1_def]
    have hterm (d : ℝ) (hd : R + d ≠ 0) : ContDiffAt ℝ 2 (nonOverlapTerm c S.moiSum d) R :=
      (((((contDiffAt_id.add contDiffAt_const).pow 2).add contDiffAt_const).pow 2)).div
        ((contDiffAt_id.add contDiffAt_const).mul ((contDiffAt_id.add contDiffAt_const).pow 2))
        (mul_ne_zero hrc (pow_ne_zero 2 hd))
    exact (((((contDiffAt_const.mul (hterm S.ℓ₁ (by linarith [S.hℓ₁]))).add
      (contDiffAt_const.mul (hterm S.ℓ₂ (by linarith [S.hℓ₂])))).add
      (contDiffAt_const.mul (hterm 1 (by linarith)))).add
      (contDiffAt_const.mul (hterm 0 (by linarith))))).congr_of_eventuallyEq
        (S.nonOverlapAngMomSq2DB_eventuallyEq_sum hR)
  obtain ⟨R_b, hRb_pos, hRb_d0, hRb_uniq, hneg_lt, hpos_gt, hempty, hsingle, hpair⟩ :=
    strictConvex_bifurcation_Ioi hcd (fun _ ↦ S.deriv_deriv_nonOverlapAngMomSq2DB_pos)
      S.tendsto_nonOverlapAngMomSq2DB_zero S.tendsto_nonOverlapAngMomSq2DB_atTop
  let r_b := R_b + S.collinearCollisionR1; have hsh_d (R : ℝ) : deriv S.nonOverlapAngMomSq2DB R =
      deriv (fun r' ↦ S.angMomSq2DB r' 0 0) (R + S.collinearCollisionR1) :=
    deriv_comp_add_const (fun r' ↦ S.angMomSq2DB r' 0 0) S.collinearCollisionR1 R
  have hgb_pos : 0 < S.nonOverlapAngMomSq2DB R_b := S.nonOverlapAngMomSq2DB_pos hRb_pos
  let L_b := Real.sqrt (S.angMomSq2DB r_b 0 0); have hLb_pos : 0 < L_b := Real.sqrt_pos.mpr hgb_pos
  have hLb_sq : L_b ^ 2 = S.nonOverlapAngMomSq2DB R_b := Real.sq_sqrt hgb_pos.le
  have hset_eq (y : ℝ) : {r : ℝ | S.collinearCollisionR1 < r ∧ y = S.angMomSq2DB r 0 0} =
      (· + S.collinearCollisionR1) '' {R : ℝ | 0 < R ∧ y = S.nonOverlapAngMomSq2DB R} := by
    ext r; simp only [mem_ofPred, mem_image, nonOverlapAngMomSq2DB_def]
    exact ⟨fun ⟨hr, heq⟩ ↦ ⟨r - S.collinearCollisionR1,
        ⟨sub_pos.mpr hr, by rwa [sub_add_cancel]⟩, sub_add_cancel _ _⟩,
      by rintro ⟨R, ⟨hR, heq⟩, rfl⟩; exact ⟨by linarith, heq⟩⟩
  refine ⟨r_b, L_b, by dsimp [r_b]; linarith, by rwa [← hsh_d], fun r hr hd0 ↦ ?_, rfl, hLb_pos,
    fun L hL0 hLlt ↦ ?_, ?_, fun L hLgt ↦ ?_⟩
  · have := hRb_uniq (r - S.collinearCollisionR1) (sub_pos.mpr hr)
      (by rw [hsh_d, sub_add_cancel]; exact hd0); dsimp [r_b]; linarith
  · have hlt : L ^ 2 < S.nonOverlapAngMomSq2DB R_b :=
      hLb_sq ▸ pow_lt_pow_left₀ hLlt hL0 two_ne_zero
    rw [hset_eq, hempty (L ^ 2) hlt, image_empty]
  · rw [hset_eq, hLb_sq, hsingle, image_singleton]
  · have hgt : S.nonOverlapAngMomSq2DB R_b < L ^ 2 :=
      hLb_sq ▸ pow_lt_pow_left₀ hLgt hLb_pos.le two_ne_zero
    obtain ⟨R_lo, R_hi, hRlo_pos, hRlo_lt, hRhi_gt, hset⟩ := hpair (L ^ 2) hgt
    exact ⟨R_lo + S.collinearCollisionR1, R_hi + S.collinearCollisionR1, by linarith,
      by dsimp [r_b]; linarith, by dsimp [r_b]; linarith, by rw [hset_eq, hset, image_pair],
      by rw [← hsh_d]; exact hneg_lt R_lo hRlo_pos hRlo_lt,
      by rw [← hsh_d]; exact hpos_gt R_hi hRhi_gt⟩
/-! ### 5. Collinear Stability (`\label{2DB_Colinear_Stability_Thm}`) & Witness -/
/-- `1 ⊕ 2` block-diagonality of `coordHessian` at any positive non-collision collinear radius. -/
theorem coordHessian_collinear_offDiag_zero (L : ℝ) {r : ℝ} (hr : 0 < r)
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r 0 0) :
    let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, 0, 0]
    H 0 1 = 0 ∧ H 0 2 = 0 ∧ H 1 0 = 0 ∧ H 2 0 = 0 := by
  have hmem : (![r, 0, 0] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB := ⟨hr, hd⟩
  have hline := continuousAt_fin3 id (fun _ ↦ 0) (fun _ ↦ 0) r
    continuousAt_id continuousAt_const continuousAt_const
  refine coordHessian_offDiag_zero_of_eventually_deriv_zero
    (S.contDiffAt_amendedPotential_of_mem L hmem) ?_ ?_ <;>
  · filter_upwards [hline.eventually (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)] with s hs
    have hsd := hs.2; simp only [S.cyclicLagrangian2DB_amendedPotential]
    first | exact S.deriv_amendedPotential2DB_θ₁_collinear L hsd
          | exact S.deriv_amendedPotential2DB_θ₂_collinear L hsd
/-- Positive definiteness of the `2 × 2` angular sub-Hessian for all `r > r₁` (lines 1123–1125). -/
theorem collinear_subHessian_posDef (L : ℝ) {r : ℝ} (hr : S.collinearCollisionR1 < r) :
    ((coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, 0, 0]).submatrix
      Fin.succ Fin.succ).PosDef := by
  have hmem := S.mem_collisionFreeSet2DB_collinear_of_gt_R1 hr
  have hSymm := coordHessian_isSymm (S.contDiffAt_amendedPotential_of_mem L hmem)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (hSymm.submatrix Fin.succ), fun y hy ↦ ?_⟩
  let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, 0, 0]
  have h21 : H 2 1 = H 1 2 := congr_fun (congr_fun hSymm 1) 2
  have hq_exp : star y ⬝ᵥ ((H.submatrix Fin.succ Fin.succ) *ᵥ y) =
      H 1 1 * (y 0) ^ 2 + 2 * H 1 2 * (y 0) * (y 1) + H 2 2 * (y 1) ^ 2 := by
    simp [Fin.sum_univ_two, dotProduct, mulVec, h21]; ring
  let R := r - S.collinearCollisionR1; have hR : 0 < R := sub_pos.mpr hr
  let s : Fin 2 → Fin 2 → ℝ := fun u v ↦ r + S.rodOffset₂ v - S.rodOffset₁ u
  have hx₁₂ : S.x₁₂ = 1 - S.x₁₁ := by linarith [S.hx₁_sum]
  have hx₂₁ : S.x₂₁ = 1 - S.x₂₂ := by linarith [S.hx₂_sum]
  have hℓ₂ : S.ℓ₂ = 1 - S.ℓ₁ := by linarith [S.hℓ_sum]
  have hs00 : s 0 0 = R + S.ℓ₁ := by dsimp [s, R]; rw [collinearCollisionR1_def, hx₁₂]; ring
  have hs01 : s 0 1 = R + 1 := by dsimp [s, R]; rw [collinearCollisionR1_def, hx₁₂, hx₂₁, hℓ₂]; ring
  have hs10 : s 1 0 = R := by dsimp [s, R]; rw [collinearCollisionR1_def]; ring
  have hs11 : s 1 1 = R + S.ℓ₂ := by dsimp [s, R]; rw [collinearCollisionR1_def, hx₂₁]; ring
  have hs_pos (u v : Fin 2) : 0 < s u v := by
    have := S.hℓ₁; have := S.hℓ₂
    fin_cases u <;> fin_cases v <;> dsimp <;> [rw [hs00]; rw [hs01]; rw [hs10]; rw [hs11]] <;>
      linarith
  have hdist_eq (u v : Fin 2) : S.dist2DB u v r 0 0 = s u v :=
    (S.dist2DB_collinear u v r).trans (abs_of_pos (hs_pos u v))
  have h11 : H 1 1 = _ := S.coordHessian_amendedPotential2DB_11 L hmem
  have h22 : H 2 2 = _ := S.coordHessian_amendedPotential2DB_22 L hmem
  have h12 : H 1 2 = _ := S.coordHessian_amendedPotential2DB_12 L hmem
  simp only [Real.cos_zero, Real.sin_zero, sub_self, mul_one, mul_zero, add_zero, zero_div,
    hdist_eq] at h11 h22 h12
  have hsum_id : star y ⬝ᵥ ((H.submatrix Fin.succ Fin.succ) *ᵥ y) = (∑ u : Fin 2, ∑ v : Fin 2,
        S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₁ u / (s u v) ^ 2) * (y 0) ^ 2 +
      (∑ u : Fin 2, ∑ v : Fin 2,
        S.massRatio₁ u * S.massRatio₂ v * (-S.rodOffset₂ v) / (s u v) ^ 2) * (y 1) ^ 2 +
      ∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
        (S.rodOffset₁ u * y 0 - S.rodOffset₂ v * y 1) ^ 2 / (s u v) ^ 3 := by
    rw [hq_exp, h11, h12, h22]
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, sub_zero, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hsu := (hs_pos u v).ne'
    rw [show r + S.rodOffset₂ v = s u v + S.rodOffset₁ u by dsimp [s]; ring,
      show r - S.rodOffset₁ u = s u v - S.rodOffset₂ v by dsimp [s]; ring]; field_simp [hsu]; ring
  have inv_sub {u v : ℝ} (hu : 0 < u) (huv : u < v) : 0 < 1 / u ^ 2 - 1 / v ^ 2 := sub_pos.mpr
    (one_div_lt_one_div_of_lt (sq_pos_of_pos hu) (pow_lt_pow_left₀ huv hu.le two_ne_zero))
  have hx11 := S.hx₁₁; have hx12 := S.hx₁₂; have hx21 := S.hx₂₁; have hx22 := S.hx₂₂
  have hl1 := S.hℓ₁; have hl2 := S.hℓ₂; have hC1 : 0 < ∑ u : Fin 2, ∑ v : Fin 2,
      S.massRatio₁ u * S.massRatio₂ v * S.rodOffset₁ u / (s u v) ^ 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hs00, hs01, hs10, hs11]
    simp only [massRatio₁_zero, massRatio₁_one, massRatio₂_zero, massRatio₂_one,
      rodOffset₁_zero, rodOffset₁_one]
    rw [show S.x₁₁ * S.x₂₁ * (-S.x₁₂ * S.ℓ₁) / (R + S.ℓ₁) ^ 2 +
        S.x₁₁ * S.x₂₂ * (-S.x₁₂ * S.ℓ₁) / (R + 1) ^ 2 + (S.x₁₂ * S.x₂₁ * (S.x₁₁ * S.ℓ₁) / R ^ 2 +
        S.x₁₂ * S.x₂₂ * (S.x₁₁ * S.ℓ₁) / (R + S.ℓ₂) ^ 2) = S.x₁₁ * S.x₁₂ * S.ℓ₁ *
        (S.x₂₁ * (1 / R ^ 2 - 1 / (R + S.ℓ₁) ^ 2) +
          S.x₂₂ * (1 / (R + S.ℓ₂) ^ 2 - 1 / (R + 1) ^ 2)) by ring]
    have := inv_sub hR (by linarith : R < R + S.ℓ₁)
    have := inv_sub (by linarith : 0 < R + S.ℓ₂) (by linarith [S.hℓ_sum] : R + S.ℓ₂ < R + 1)
    positivity
  have hC2 : 0 < ∑ u : Fin 2, ∑ v : Fin 2,
      S.massRatio₁ u * S.massRatio₂ v * (-S.rodOffset₂ v) / (s u v) ^ 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hs00, hs01, hs10, hs11]
    simp only [massRatio₁_zero, massRatio₁_one, massRatio₂_zero, massRatio₂_one,
      rodOffset₂_zero, rodOffset₂_one]
    rw [show S.x₁₁ * S.x₂₁ * -(-S.x₂₂ * S.ℓ₂) / (R + S.ℓ₁) ^ 2 +
        S.x₁₁ * S.x₂₂ * -(S.x₂₁ * S.ℓ₂) / (R + 1) ^ 2 + (S.x₁₂ * S.x₂₁ * -(-S.x₂₂ * S.ℓ₂) / R ^ 2 +
        S.x₁₂ * S.x₂₂ * -(S.x₂₁ * S.ℓ₂) / (R + S.ℓ₂) ^ 2) = S.x₂₁ * S.x₂₂ * S.ℓ₂ *
        (S.x₁₁ * (1 / (R + S.ℓ₁) ^ 2 - 1 / (R + 1) ^ 2) +
          S.x₁₂ * (1 / R ^ 2 - 1 / (R + S.ℓ₂) ^ 2)) by ring]
    have := inv_sub (by linarith : 0 < R + S.ℓ₁) (by linarith [S.hℓ_sum] : R + S.ℓ₁ < R + 1)
    have := inv_sub hR (by linarith : R < R + S.ℓ₂); positivity
  have hC3 : 0 ≤ ∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
      (S.rodOffset₁ u * y 0 - S.rodOffset₂ v * y 1) ^ 2 / (s u v) ^ 3 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      have : 0 < S.massRatio₁ u := by fin_cases u <;> simp [hx11, hx12]
      have : 0 < S.massRatio₂ v := by fin_cases v <;> simp [hx21, hx22]
      have : 0 < (s u v) ^ 3 := pow_pos (hs_pos u v) 3; positivity
  rw [hsum_id]; by_cases hy0 : y 0 = 0
  · have hy1 : y 1 ≠ 0 := fun h1 ↦ hy (by ext i; fin_cases i <;> simp [hy0, h1])
    nlinarith [mul_pos hC2 (sq_pos_of_ne_zero hy1), sq_nonneg (y 0)]
  · nlinarith [mul_pos hC1 (sq_pos_of_ne_zero hy0), sq_nonneg (y 1)]
/-- Collinear energetic stability (`\label{2DB_Colinear_Stability_Thm}`, lines 1111–1125):
every non-overlapped collinear RE (`r > r₁`, `L² = angMomSq2DB r 0 0`) with
`0 < ∂_r (angMomSq2DB r 0 0)` has positive-definite Hessian, strict local minimum of
`amendedPotential L`, and full Smale–Dirichlet–Lagrange energetic stability. -/
theorem collinear_nonOverlap_energetic_stability_2DB (L : ℝ) {r : ℝ}
    (hr : S.collinearCollisionR1 < r) (hre : L ^ 2 = S.angMomSq2DB r 0 0)
    (hslope : 0 < deriv (fun r' ↦ S.angMomSq2DB r' 0 0) r) :
    (coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, 0, 0]).PosDef ∧
      Optimization.IsStrictLocalMinOn (S.cyclicLagrangian2DB.amendedPotential L)
        S.collisionFreeSet2DB ![r, 0, 0] ∧ ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0,
        Metric.ball (![r, 0, 0], (0 : Fin 3 → ℝ)) δ ⊆ S.collisionFreeSet2DB ×ˢ Set.univ ∧
        ∀ (J : Set ℝ), IsPreconnected J → ∀ t₀ ∈ J, ∀ (q dq : ℝ → Fin 3 → ℝ) (dφ : ℝ → ℝ),
          ContinuousOn q J → ContinuousOn dq J → (∀ t ∈ J, q t ∈ S.collisionFreeSet2DB) →
          (∀ t ∈ J, S.cyclicLagrangian2DB.angularMomentum (q t) (dq t) (dφ t) = L) →
          (∀ t ∈ J, S.cyclicLagrangian2DB.hamiltonian (q t) (dq t) (dφ t) ≤
            S.cyclicLagrangian2DB.hamiltonian (q t₀) (dq t₀) (dφ t₀)) →
          ‖(q t₀, dq t₀) - (![r, 0, 0], 0)‖ < δ → ∀ t ∈ J, ‖(q t, dq t) - (![r, 0, 0], 0)‖ < ε := by
  have hmem := S.mem_collisionFreeSet2DB_collinear_of_gt_R1 hr
  have hr0 := S.collinearCollisionR1_pos.trans hr
  have hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r 0 0 := hmem.2
  obtain ⟨h01, h02, h10, h20⟩ := S.coordHessian_collinear_offDiag_zero L hr0 hd
  have h00 := (S.coordHessian_amendedPotential2DB_00_pos_iff L hr0 hd hre).mp hslope; have hpd :=
    (posDef_fin3_blockDiag_iff h01 h02 h10 h20).mpr ⟨h00, S.collinear_subHessian_posDef L hr⟩
  have hI_diff : DifferentiableAt ℝ S.cyclicLagrangian2DB.rotInertia ![r, 0, 0] :=
    ((((differentiableAt_apply 0 ![r, 0, 0]).pow 2).add_const S.moi₁).add_const S.moi₂)
  have hUpot : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ S.potential2DB (q 0) (q 1) (q 2)) ![r, 0, 0] :=
    (S.contDiffOn_potential2DB.contDiffAt (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)).of_le
      (by simp)
  have hI0 : S.cyclicLagrangian2DB.rotInertia ![r, 0, 0] ≠ 0 := by
    change r ^ 2 + S.moi₁ + S.moi₂ ≠ 0; linarith [S.rotInertia_pos r, S.moiSum_def]
  have hcrit := ((S.cyclicLagrangian2DB.isRelativeEquilibrium_iff_fderiv_amendedPotential_eq_zero L
    hI_diff (hUpot.differentiableAt (by norm_num)) hI0).mp
      ((S.isRelativeEquilibrium_collinear_iff L hr0 hd).mpr ⟨rfl, hre⟩)).2.2
  have hmin := isStrictLocalMinOn_of_posDef_coordHessian hmem
    (S.contDiffAt_amendedPotential_of_mem L hmem) hcrit hpd
  refine ⟨hpd, hmin, fun hε ↦ S.cyclicLagrangian2DB.smale_energetic_stability
    S.isOpen_collisionFreeSet2DB continuousOn_const continuousOn_const
    ((((continuous_apply 0).pow 2).add continuous_const).add continuous_const).continuousOn
    S.contDiffOn_potential2DB.continuousOn (fun q _ ↦ by
      change q 0 ^ 2 + S.moi₁ + S.moi₂ ≠ 0; linarith [S.rotInertia_pos (q 0), S.moiSum_def])
    hmin (fun q hq dq hdq ↦ S.cyclicLagrangian2DB_reducedKinetic_pos hq.1 hdq) hε⟩
/-- Converse instability on the inner branch `∂_r (angMomSq2DB r 0 0) < 0` (`r₁ < r < r_b`). -/
theorem collinear_nonOverlap_instability_of_deriv_neg (L : ℝ) {r : ℝ}
    (hr : S.collinearCollisionR1 < r) (hre : L ^ 2 = S.angMomSq2DB r 0 0)
    (hslope : deriv (fun r' ↦ S.angMomSq2DB r' 0 0) r < 0) :
    let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, 0, 0]
    H 0 0 < 0 ∧ H.det < 0 ∧
      ¬ IsLocalMinOn (S.cyclicLagrangian2DB.amendedPotential L) S.collisionFreeSet2DB ![r, 0, 0] ∧
      charPolyC0_2DB S.moi₁ S.moi₂ r H < 0 ∧ ∃ z : ℂ, 0 < z.re ∧ z.im = 0 ∧
        Polynomial.aeval z (linearizedMatrix2DB S.moi₁ S.moi₂ r L H).charpoly = 0 := by
  have hmem := S.mem_collisionFreeSet2DB_collinear_of_gt_R1 hr
  have hr0 := S.collinearCollisionR1_pos.trans hr
  have hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r 0 0 := hmem.2
  let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, 0, 0]
  have hcd := S.contDiffAt_amendedPotential_of_mem L hmem
  obtain ⟨h01, h02, h10, h20⟩ := S.coordHessian_collinear_offDiag_zero L hr0 hd
  have h00 : H 0 0 < 0 := by
    change coordHessian _ _ 0 0 < 0; rw [S.coordHessian_amendedPotential2DB_00_at_re L hr0 hd hre]
    exact mul_neg_of_pos_of_neg (div_pos hr0 (sq_pos_of_pos (S.rotInertia_pos r))) hslope
  have hdet_eq : H.det = H 0 0 * (H.submatrix Fin.succ Fin.succ).det := by
    dsimp only [H]; rw [Matrix.det_fin_three, Matrix.det_fin_two, h01, h02]; simp; ring
  have hdet_neg : H.det < 0 :=
    hdet_eq ▸ mul_neg_of_neg_of_pos h00 (S.collinear_subHessian_posDef L hr).det_pos
  have hc0_neg : charPolyC0_2DB S.moi₁ S.moi₂ r H < 0 := by
    rw [charPolyC0_2DB_def]; have hB1 := S.moi₁_pos; have hB2 := S.moi₂_pos
    have : 0 < r ^ 2 + S.moi₁ + S.moi₂ := by linarith [sq_nonneg r]
    exact mul_neg_of_pos_of_neg (by positivity) hdet_neg
  obtain ⟨x, hx_pos, hx_root⟩ := exists_pos_real_root_of_c0_neg
    (c₂ := charPolyC2_2DB S.moi₁ S.moi₂ r L H) (c₁ := charPolyC1_2DB S.moi₁ S.moi₂ r L H) hc0_neg
  have hcp := linearizedMatrix2DB_charpoly (r := r) (L := L) (coordHessian_isSymm hcd)
    S.moi₁_pos.ne' S.moi₂_pos.ne' hr0.ne' (by linarith [sq_nonneg r, S.moi₁_pos, S.moi₂_pos])
  refine ⟨h00, hdet_neg, not_isLocalMinOn_of_coordHessian_diag_neg S.isOpen_collisionFreeSet2DB
    hmem hcd 0 h00, hc0_neg, (x : ℂ), by simpa using hx_pos, Complex.ofReal_im x, ?_⟩
  rw [hcp]; simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
  simpa using congr_arg (algebraMap ℝ ℂ) hx_root

/-! ### 6. Section 5.3.2 — Perpendicular Configuration `(θ₁, θ₂) = (π / 2, 0)` -/
theorem distSq2DB_perp_00 (r : ℝ) : S.distSq2DB 0 0 r (Real.pi / 2) 0 =
    (r - S.x₂₂ * S.ℓ₂) ^ 2 + S.x₁₂ ^ 2 * S.ℓ₁ ^ 2 := by simp [distSq2DB_00]; ring
theorem distSq2DB_perp_01 (r : ℝ) : S.distSq2DB 0 1 r (Real.pi / 2) 0 =
    (r + S.x₂₁ * S.ℓ₂) ^ 2 + S.x₁₂ ^ 2 * S.ℓ₁ ^ 2 := by simp [distSq2DB_01]; ring
theorem distSq2DB_perp_10 (r : ℝ) : S.distSq2DB 1 0 r (Real.pi / 2) 0 =
    (r - S.x₂₂ * S.ℓ₂) ^ 2 + S.x₁₁ ^ 2 * S.ℓ₁ ^ 2 := by simp [distSq2DB_10]; ring
theorem distSq2DB_perp_11 (r : ℝ) : S.distSq2DB 1 1 r (Real.pi / 2) 0 =
    (r + S.x₂₁ * S.ℓ₂) ^ 2 + S.x₁₁ ^ 2 * S.ℓ₁ ^ 2 := by simp [distSq2DB_11]; ring
theorem distSq2DB_perp_pos (u v : Fin 2) (r : ℝ) : 0 < S.distSq2DB u v r (Real.pi / 2) 0 := by
  have := S.hx₁₁; have := S.hx₁₂; have := S.hℓ₁
  fin_cases u <;> fin_cases v <;> dsimp <;> [rw [distSq2DB_perp_00]; rw [distSq2DB_perp_01];
    rw [distSq2DB_perp_10]; rw [distSq2DB_perp_11]] <;>
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
theorem dist2DB_perp_pos (u v : Fin 2) (r : ℝ) : 0 < S.dist2DB u v r (Real.pi / 2) 0 :=
  Real.sqrt_pos.mpr (S.distSq2DB_perp_pos u v r)
theorem mem_collisionFreeSet2DB_perp {r : ℝ} (hr : 0 < r) :
    (![r, Real.pi / 2, 0] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB :=
  ⟨hr, fun u v ↦ S.dist2DB_perp_pos u v r⟩
/-- First perpendicular angular requirement `\eqref{eq:2DB_Perp_Angular_REQa}` (line 1160). -/
theorem perp_angularReq₁_eq_zero_iff (L r : ℝ) :
    deriv (fun t ↦ S.amendedPotential2DB L r t 0) (Real.pi / 2) = 0 ↔
      S.x₂₁ * (S.x₂₂ * S.ℓ₂ - r) * (1 / (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 3 -
          1 / (S.dist2DB 1 0 r (Real.pi / 2) 0) ^ 3) +
        S.x₂₂ * (S.x₂₁ * S.ℓ₂ + r) * (1 / (S.dist2DB 1 1 r (Real.pi / 2) 0) ^ 3 -
          1 / (S.dist2DB 0 1 r (Real.pi / 2) 0) ^ 3) = 0 := by
  rw [S.angularReq₁_eq_zero_iff L (fun u v ↦ S.dist2DB_perp_pos u v r)]; simp
/-- Second perpendicular angular requirement `\eqref{eq:2DB_Perp_Angular_REQb}` (line 1163). -/
theorem perp_angularReq₂_eq_zero_iff (L r : ℝ) :
    deriv (fun t ↦ S.amendedPotential2DB L r (Real.pi / 2) t) 0 = 0 ↔
      S.x₁₁ * S.x₁₂ * S.ℓ₁ * (1 / (S.dist2DB 0 1 r (Real.pi / 2) 0) ^ 3 -
        1 / (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 3 + 1 / (S.dist2DB 1 0 r (Real.pi / 2) 0) ^ 3 -
        1 / (S.dist2DB 1 1 r (Real.pi / 2) 0) ^ 3) = 0 := by
  rw [(S.hasDerivAt_amendedPotential2DB_θ₂ L (fun u v ↦ S.dist2DB_perp_pos u v r)).deriv,
    show S.x₂₁ * S.x₂₂ * S.ℓ₂ *
      (S.x₁₁ * (S.x₁₂ * S.ℓ₁ * Real.sin (Real.pi / 2 - 0) - r * Real.sin 0) *
          (1 / (S.dist2DB 0 1 r (Real.pi / 2) 0) ^ 3 - 1 / (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 3) +
        S.x₁₂ * (S.x₁₁ * S.ℓ₁ * Real.sin (Real.pi / 2 - 0) + r * Real.sin 0) *
          (1 / (S.dist2DB 1 0 r (Real.pi / 2) 0) ^ 3 - 1 / (S.dist2DB 1 1 r (Real.pi / 2) 0) ^ 3)) =
      (S.x₂₁ * S.x₂₂ * S.ℓ₂) * (S.x₁₁ * S.x₁₂ * S.ℓ₁ * (1 / (S.dist2DB 0 1 r (Real.pi / 2) 0) ^ 3 -
        1 / (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 3 + 1 / (S.dist2DB 1 0 r (Real.pi / 2) 0) ^ 3 -
        1 / (S.dist2DB 1 1 r (Real.pi / 2) 0) ^ 3)) by
      simp only [sub_zero, Real.sin_pi_div_two, Real.sin_zero]; ring,
    mul_eq_zero, or_iff_right (mul_pos (mul_pos S.hx₂₁ S.hx₂₂) S.hℓ₂).ne']
theorem perp_isosceles_distances_iff (r : ℝ) :
    (S.dist2DB 0 0 r (Real.pi / 2) 0 = S.dist2DB 1 0 r (Real.pi / 2) 0 ∧
      S.dist2DB 0 1 r (Real.pi / 2) 0 = S.dist2DB 1 1 r (Real.pi / 2) 0) ↔
      S.x₁₁ = 1 / 2 ∧ S.x₁₂ = 1 / 2 := by
  refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦
    ⟨by simp [dist2DB_def, hx1, hx2], by simp [dist2DB_def, hx1, hx2]⟩⟩
  have hsq : S.distSq2DB 0 0 r (Real.pi / 2) 0 = S.distSq2DB 1 0 r (Real.pi / 2) 0 := by
    rw [← S.dist2DB_sq, ← S.dist2DB_sq, h1]
  simp only [distSq2DB_perp_00, distSq2DB_perp_10] at hsq
  have hdiff : (S.x₁₂ - S.x₁₁) * (S.x₁₁ + S.x₁₂) * S.ℓ₁ ^ 2 = 0 := by linear_combination hsq
  rw [S.hx₁_sum, mul_one, mul_eq_zero, or_iff_left (sq_pos_of_pos S.hℓ₁).ne'] at hdiff
  exact ⟨by linarith [S.hx₁_sum], by linarith [S.hx₁_sum]⟩
/-- Perpendicular-isosceles RE equivalence (`\label{2DB_Number_of_Rhombus_RE_Thm}`,
lines 1168–1197): at `(θ₁, θ₂) = (π / 2, 0)` and any `r > 0`, both angular relative equilibrium
equations hold iff `x₁₁ = 1 / 2 ∧ x₁₂ = 1 / 2` (the isosceles family). -/
theorem perp_angular_re_iff_isosceles (L : ℝ) {r : ℝ} (hr : 0 < r) :
    (deriv (fun t ↦ S.amendedPotential2DB L r t 0) (Real.pi / 2) = 0 ∧
      deriv (fun t ↦ S.amendedPotential2DB L r (Real.pi / 2) t) 0 = 0) ↔
      S.x₁₁ = 1 / 2 ∧ S.x₁₂ = 1 / 2 := by
  rw [S.perp_angularReq₁_eq_zero_iff, S.perp_angularReq₂_eq_zero_iff]
  refine ⟨fun ⟨hreq1, hreq2⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  · rw [mul_eq_zero, or_iff_right (mul_pos (mul_pos S.hx₁₁ S.hx₁₂) S.hℓ₁).ne'] at hreq2
    by_contra hnot
    have hx_ne : S.x₁₁ ≠ S.x₁₂ := fun he ↦ hnot ⟨by linarith [S.hx₁_sum], by linarith [S.hx₁_sum]⟩
    let a := S.x₁₂ ^ 2 * S.ℓ₁ ^ 2; let b := S.x₁₁ ^ 2 * S.ℓ₁ ^ 2
    have ha : 0 < a := by dsimp [a]; have := S.hx₁₂; have := S.hℓ₁; positivity
    have hb : 0 < b := by dsimp [b]; have := S.hx₁₁; have := S.hℓ₁; positivity
    have hab_ne : a ≠ b := fun he ↦ hx_ne <| by
      have h1 : (S.x₁₂ - S.x₁₁) * (S.x₁₁ + S.x₁₂) * S.ℓ₁ ^ 2 = 0 := by
        dsimp [a, b] at he; linear_combination he
      rw [S.hx₁_sum, mul_one, mul_eq_zero, or_iff_left (sq_pos_of_pos S.hℓ₁).ne'] at h1; linarith
    let A := (r - S.x₂₂ * S.ℓ₂) ^ 2; let B' := (r + S.x₂₁ * S.ℓ₂) ^ 2
    let φ : ℝ → ℝ := fun u ↦ 1 / (Real.sqrt (u + a)) ^ 3 - 1 / (Real.sqrt (u + b)) ^ 3
    have hφ_eq : φ A = φ B' := by
      dsimp only [φ, A, B', a, b]
      rw [← distSq2DB_perp_00, ← distSq2DB_perp_01, ← distSq2DB_perp_10, ← distSq2DB_perp_11,
        ← dist2DB_def, ← dist2DB_def, ← dist2DB_def, ← dist2DB_def]; linear_combination -hreq2
    have hφ_deriv (u : ℝ) (hu : 0 ≤ u) : HasDerivAt φ
        (-3 / (2 * (Real.sqrt (u + a)) ^ 5) + 3 / (2 * (Real.sqrt (u + b)) ^ 5)) u :=
      ((hasDerivAt_div_sqrt_cube (hasDerivAt_const u 1) ((hasDerivAt_id' u).add_const a)
        (Real.sqrt_pos.mpr (by linarith))).sub
      (hasDerivAt_div_sqrt_cube (hasDerivAt_const u 1) ((hasDerivAt_id' u).add_const b)
        (Real.sqrt_pos.mpr (by linarith)))).congr_deriv (by ring)
    have hAB : A = B' := by
      by_contra hAB_ne
      have hrolle {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hlt : u₁ < u₂) (heq : φ u₁ = φ u₂) : False := by
        obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope φ _ hlt
          (fun u hu ↦ (hφ_deriv u (hu₁.trans hu.1)).continuousAt.continuousWithinAt)
          (fun u hu ↦ hφ_deriv u (hu₁.trans hu.1.le))
        rw [heq, sub_self, zero_div] at hsl
        have hca : 0 < Real.sqrt (c + a) := Real.sqrt_pos.mpr (by linarith [hc.1])
        have hcb : 0 < Real.sqrt (c + b) := Real.sqrt_pos.mpr (by linarith [hc.1])
        have hp5 : (Real.sqrt (c + a)) ^ 5 = (Real.sqrt (c + b)) ^ 5 := by
          have h1 := hca.ne'; have h2 := hcb.ne'; field_simp [h1, h2] at hsl; linarith
        have hsq_eq := (pow_left_inj₀ hca.le hcb.le (by norm_num : 5 ≠ 0)).mp hp5
        rw [Real.sqrt_inj (by linarith [hc.1]) (by linarith [hc.1])] at hsq_eq
        exact hab_ne (by linear_combination hsq_eq)
      exact (lt_or_gt_of_ne hAB_ne).elim (fun h ↦ hrolle (sq_nonneg _) h hφ_eq)
        (fun h ↦ hrolle (sq_nonneg _) h hφ_eq.symm)
    have hr_val : 2 * r = (S.x₂₂ - S.x₂₁) * S.ℓ₂ := by
      have h1 : (-2 * r + (S.x₂₂ - S.x₂₁) * S.ℓ₂) * (S.x₂₁ + S.x₂₂) * S.ℓ₂ = 0 := by
        dsimp [A, B'] at hAB; linear_combination hAB
      rw [S.hx₂_sum, mul_one, mul_eq_zero, or_iff_left S.hℓ₂.ne'] at h1; linarith
    have hd01_eq : S.dist2DB 0 1 r (Real.pi / 2) 0 = S.dist2DB 0 0 r (Real.pi / 2) 0 := by
      simp only [dist2DB_def, distSq2DB_perp_01, distSq2DB_perp_00]; dsimp [A, B'] at hAB; rw [hAB]
    have hd11_eq : S.dist2DB 1 1 r (Real.pi / 2) 0 = S.dist2DB 1 0 r (Real.pi / 2) 0 := by
      simp only [dist2DB_def, distSq2DB_perp_11, distSq2DB_perp_10]; dsimp [A, B'] at hAB; rw [hAB]
    rw [hd01_eq, hd11_eq,
      show S.x₂₂ * S.ℓ₂ - r = S.ℓ₂ / 2 by linear_combination (S.ℓ₂ * S.hx₂_sum - hr_val) / 2,
      show S.x₂₁ * S.ℓ₂ + r = S.ℓ₂ / 2 by linear_combination (S.ℓ₂ * S.hx₂_sum + hr_val) / 2]
      at hreq1
    have hfac : (S.ℓ₂ / 2) * (S.x₂₁ - S.x₂₂) * (1 / (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 3 -
        1 / (S.dist2DB 1 0 r (Real.pi / 2) 0) ^ 3) = 0 := by linear_combination hreq1
    have hd_ne : 1 / (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 3 -
        1 / (S.dist2DB 1 0 r (Real.pi / 2) 0) ^ 3 ≠ 0 := fun h0 ↦ by
      have hp00 := S.dist2DB_perp_pos 0 0 r; have hp10 := S.dist2DB_perp_pos 1 0 r
      have h3 : (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 3 = (S.dist2DB 1 0 r (Real.pi / 2) 0) ^ 3 := by
        have h' := sub_eq_zero.mp h0; field_simp [hp00.ne', hp10.ne'] at h'; exact h'.symm
      have hsq_d : S.distSq2DB 0 0 r (Real.pi / 2) 0 = S.distSq2DB 1 0 r (Real.pi / 2) 0 := by
        rw [← S.dist2DB_sq, ← S.dist2DB_sq,
          (pow_left_inj₀ hp00.le hp10.le (by norm_num : 3 ≠ 0)).mp h3]
      simp only [distSq2DB_perp_00, distSq2DB_perp_10] at hsq_d
      exact hab_ne (by dsimp [a, b]; linear_combination hsq_d)
    rw [mul_eq_zero, or_iff_left hd_ne, mul_eq_zero, or_iff_right (half_pos S.hℓ₂).ne',
      sub_eq_zero] at hfac
    rw [hfac, sub_self, zero_mul] at hr_val; linarith only [hr_val, hr]
  · obtain ⟨hd1, hd2⟩ := (S.perp_isosceles_distances_iff r).mpr ⟨hx1, hx2⟩; rw [hd1, hd2]; simp
/-- Rhombus subfamily characterization (`\label{eq:2DB_Rhombus_REQ}`, lines 1178–1183). -/
theorem perp_rhombus_distances_iff (r : ℝ) :
    (S.dist2DB 0 0 r (Real.pi / 2) 0 = S.dist2DB 0 1 r (Real.pi / 2) 0 ∧
      S.dist2DB 0 0 r (Real.pi / 2) 0 = S.dist2DB 1 0 r (Real.pi / 2) 0 ∧
      S.dist2DB 0 0 r (Real.pi / 2) 0 = S.dist2DB 1 1 r (Real.pi / 2) 0) ↔
      S.x₁₁ = 1 / 2 ∧ S.x₁₂ = 1 / 2 ∧ r = (S.x₂₂ - S.x₂₁) / 2 * S.ℓ₂ := by
  refine ⟨fun ⟨h01, h10, h11⟩ ↦ ?_, fun ⟨hx1, hx2, hr⟩ ↦ ?_⟩
  · obtain ⟨hx1, hx2⟩ := (S.perp_isosceles_distances_iff r).mp ⟨h10, h01.symm.trans h11⟩
    have hsq : S.distSq2DB 0 0 r (Real.pi / 2) 0 = S.distSq2DB 0 1 r (Real.pi / 2) 0 := by
      rw [← S.dist2DB_sq, ← S.dist2DB_sq, h01]
    simp only [distSq2DB_perp_00, distSq2DB_perp_01] at hsq
    have hfac : (-2 * r + (S.x₂₂ - S.x₂₁) * S.ℓ₂) * (S.x₂₁ + S.x₂₂) * S.ℓ₂ = 0 := by
      linear_combination hsq
    rw [S.hx₂_sum, mul_one, mul_eq_zero, or_iff_left S.hℓ₂.ne'] at hfac
    exact ⟨hx1, hx2, by linarith only [hfac]⟩
  · subst hr; obtain ⟨hd1, hd2⟩ := (S.perp_isosceles_distances_iff _).mpr ⟨hx1, hx2⟩
    have h01 : S.dist2DB 0 0 ((S.x₂₂ - S.x₂₁) / 2 * S.ℓ₂) (Real.pi / 2) 0 =
        S.dist2DB 0 1 ((S.x₂₂ - S.x₂₁) / 2 * S.ℓ₂) (Real.pi / 2) 0 := by
      simp only [dist2DB_def, distSq2DB_perp_00, distSq2DB_perp_01]; congr 1
      rw [show S.x₂₂ = 1 - S.x₂₁ by linarith [S.hx₂_sum]]; ring
    exact ⟨h01, hd1, h01.trans hd2⟩
theorem perp_rhombus_overlap_bounds {r : ℝ} (hr : 0 < r)
    (hrhom : r = (S.x₂₂ - S.x₂₁) / 2 * S.ℓ₂) :
    S.x₂₁ < 1 / 2 ∧ r < S.ℓ₂ / 2 ∧ S.ℓ₂ / 2 < S.x₂₂ * S.ℓ₂ := by
  have : 0 < S.x₂₂ - S.x₂₁ := by nlinarith [S.hℓ₂]
  exact ⟨by linarith [S.hx₂_sum], by nlinarith [S.hx₂_sum, S.hx₂₁, S.hℓ₂],
    by nlinarith [S.hx₂_sum, S.hℓ₂]⟩
/-! ### 7. Perpendicular-Isosceles `L²` Curve, Energetic Instability & Linear Stability Witness -/
/-- Exact perpendicular-isosceles `angMomSq2DB` formula when `x₁₁ = x₁₂ = 1 / 2` (repairing the
missing `1 / 2` weight factor in line 1212). -/
theorem angMomSq2DB_perp_isosceles (hx₁ : S.x₁₁ = 1 / 2) (r : ℝ) :
    S.angMomSq2DB r (Real.pi / 2) 0 = ((r ^ 2 + S.moiSum) ^ 2 / r) *
      (S.x₂₁ * (r - S.x₂₂ * S.ℓ₂) / (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 3 +
        S.x₂₂ * (r + S.x₂₁ * S.ℓ₂) / (S.dist2DB 0 1 r (Real.pi / 2) 0) ^ 3) := by
  have hx₂ : S.x₁₂ = 1 / 2 := by linarith [S.hx₁_sum]
  obtain ⟨hd1, hd2⟩ := (S.perp_isosceles_distances_iff r).mpr ⟨hx₁, hx₂⟩; rw [S.angMomSq2DB_expand]
  simp only [Real.cos_pi_div_two, Real.cos_zero, mul_zero, add_zero, sub_zero, mul_one,
    ← hd1, ← hd2, hx₁, hx₂]; ring
private lemma angMomSq2DB_perp_nonOverlap_eq (hx₁ : S.x₁₁ = 1 / 2) (R : ℝ) :
    S.angMomSq2DB (R + S.x₂₂ * S.ℓ₂) (Real.pi / 2) 0 =
      (((R + S.x₂₂ * S.ℓ₂) ^ 2 + S.moiSum) ^ 2 / (R + S.x₂₂ * S.ℓ₂)) *
        (S.x₂₁ * R / (Real.sqrt (R ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3 +
          S.x₂₂ * (R + S.ℓ₂) / (Real.sqrt ((R + S.ℓ₂) ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3) := by
  have hx₂ : S.x₁₂ = 1 / 2 := by linarith [S.hx₁_sum]
  have hx₂₁ : S.x₂₁ = 1 - S.x₂₂ := by linarith [S.hx₂_sum]
  rw [S.angMomSq2DB_perp_isosceles hx₁, dist2DB_def, distSq2DB_perp_00, dist2DB_def,
    distSq2DB_perp_01, hx₂, add_sub_cancel_right, show R + S.x₂₂ * S.ℓ₂ + S.x₂₁ * S.ℓ₂ = R + S.ℓ₂
      by rw [hx₂₁]; ring, show (1 / 2 : ℝ) ^ 2 * S.ℓ₁ ^ 2 = S.ℓ₁ ^ 2 / 4 by ring]
theorem angMomSq2DB_perp_nonOverlap_pos (hx₁ : S.x₁₁ = 1 / 2) {R : ℝ} (hR : 0 < R) :
    S.angMomSq2DB (R + S.x₂₂ * S.ℓ₂) (Real.pi / 2) 0 =
      (((R + S.x₂₂ * S.ℓ₂) ^ 2 + S.moiSum) ^ 2 / (R + S.x₂₂ * S.ℓ₂)) *
        (S.x₂₁ * R / (Real.sqrt (R ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3 +
          S.x₂₂ * (R + S.ℓ₂) / (Real.sqrt ((R + S.ℓ₂) ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3) ∧
      0 < S.angMomSq2DB (R + S.x₂₂ * S.ℓ₂) (Real.pi / 2) 0 := by
  refine ⟨S.angMomSq2DB_perp_nonOverlap_eq hx₁ R, ?_⟩; rw [S.angMomSq2DB_perp_nonOverlap_eq hx₁ R]
  have := S.moiSum_pos; have := S.hx₂₁; have := S.hx₂₂; have := S.hℓ₁; have := S.hℓ₂
  have := Real.sqrt_pos.mpr (by positivity : 0 < R ^ 2 + S.ℓ₁ ^ 2 / 4)
  have := Real.sqrt_pos.mpr (by positivity : 0 < (R + S.ℓ₂) ^ 2 + S.ℓ₁ ^ 2 / 4); positivity
private lemma continuousAt_angMomSq2DB_perp_nonOverlap (hx₁ : S.x₁₁ = 1 / 2) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousAt (fun t ↦ S.angMomSq2DB (t + S.x₂₂ * S.ℓ₂) (Real.pi / 2) 0) R := by
  rw [funext (S.angMomSq2DB_perp_nonOverlap_eq hx₁)]; have := S.hℓ₁; have := S.hx₂₂; have := S.hℓ₂
  have hr : R + S.x₂₂ * S.ℓ₂ ≠ 0 := by positivity
  have hp0 : (Real.sqrt (R ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hp1 : (Real.sqrt ((R + S.ℓ₂) ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  fun_prop (disch := assumption)
private lemma angMomSq2DB_perp_nonOverlap_eval_zero (hx₁ : S.x₁₁ = 1 / 2) :
    S.angMomSq2DB (0 + S.x₂₂ * S.ℓ₂) (Real.pi / 2) 0 =
      (S.x₂₂ ^ 2 * S.ℓ₂ ^ 2 + S.x₂₁ * S.x₂₂ / S.M₁ * S.ℓ₂ ^ 2 +
        S.ℓ₁ ^ 2 / (4 * S.M₂)) ^ 2 / (Real.sqrt (S.ℓ₂ ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3 := by
  have hx₂ : S.x₁₂ = 1 / 2 := by linarith [S.hx₁_sum]
  have hd := (Real.sqrt_pos.mpr (by have := S.hℓ₁; positivity : 0 < S.ℓ₂ ^ 2 + S.ℓ₁ ^ 2 / 4)).ne'
  rw [S.angMomSq2DB_perp_nonOverlap_eq hx₁ 0, S.moiSum_def, S.moi₁_def, S.moi₂_def, hx₁, hx₂]
  simp only [zero_add, mul_zero, zero_div]
  field_simp [S.hx₂₂.ne', S.hℓ₂.ne', S.hM₁.ne', S.hM₂.ne', hd]; ring
theorem tendsto_angMomSq2DB_perp_nonOverlap_zero (hx₁ : S.x₁₁ = 1 / 2) :
    Tendsto (fun R ↦ S.angMomSq2DB (R + S.x₂₂ * S.ℓ₂) (Real.pi / 2) 0) (𝓝 0)
      (𝓝 ((S.x₂₂ ^ 2 * S.ℓ₂ ^ 2 + S.x₂₁ * S.x₂₂ / S.M₁ * S.ℓ₂ ^ 2 + S.ℓ₁ ^ 2 / (4 * S.M₂)) ^ 2 /
        (Real.sqrt (S.ℓ₂ ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3)) :=
  S.angMomSq2DB_perp_nonOverlap_eval_zero hx₁ ▸
    (S.continuousAt_angMomSq2DB_perp_nonOverlap hx₁ le_rfl).tendsto
theorem tendsto_angMomSq2DB_perp_nonOverlap_atTop (hx₁ : S.x₁₁ = 1 / 2) :
    Tendsto (fun R ↦ S.angMomSq2DB (R + S.x₂₂ * S.ℓ₂) (Real.pi / 2) 0) atTop atTop := by
  have hx21 := S.hx₂₁; have hx22 := S.hx₂₂; have hl1 := S.hℓ₁; have hl2 := S.hℓ₂
  refine tendsto_atTop_mono' _ ?_
    (tendsto_id.const_mul_atTop (div_pos hx21 (by norm_num : (0 : ℝ) < 8)))
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with R (hR1 : 1 ≤ R)
  have hR : 0 < R := zero_lt_one.trans_le hR1; rw [S.angMomSq2DB_perp_nonOverlap_eq hx₁ R]
  set r := R + S.x₂₂ * S.ℓ₂; have hr : R < r := by dsimp [r]; linarith [mul_pos hx22 hl2]
  have hf1 := pow_three_le_sq_add_div hR.le hr.le (hR.trans hr) S.moiSum_pos.le
  have hd_pos : 0 < Real.sqrt (R ^ 2 + S.ℓ₁ ^ 2 / 4) := Real.sqrt_pos.mpr (by positivity)
  have hd_le : Real.sqrt (R ^ 2 + S.ℓ₁ ^ 2 / 4) ≤ 2 * R :=
    Real.sqrt_sq (by positivity : 0 ≤ 2 * R) ▸ Real.sqrt_le_sqrt (by nlinarith [S.hℓ_sum])
  have ht1 : S.x₂₁ * R / (8 * R ^ 3) ≤ S.x₂₁ * R / (Real.sqrt (R ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3 :=
    div_le_div_of_nonneg_left (mul_pos hx21 hR).le (pow_pos hd_pos 3)
      ((pow_le_pow_left₀ hd_pos.le hd_le 3).trans_eq (by ring))
  have hp1 := Real.sqrt_pos.mpr (by positivity : 0 < (R + S.ℓ₂) ^ 2 + S.ℓ₁ ^ 2 / 4)
  have : 0 ≤ S.x₂₂ * (R + S.ℓ₂) / (Real.sqrt ((R + S.ℓ₂) ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3 := by positivity
  exact (show S.x₂₁ / 8 * id R = R ^ 3 * (S.x₂₁ * R / (8 * R ^ 3)) by
    simp only [id_eq]; field_simp [hR.ne']) ▸ mul_le_mul hf1 (by linarith) (by positivity)
      (by positivity)
theorem exists_nonOverlap_perp_re_of_large_L (hx₁ : S.x₁₁ = 1 / 2) {L : ℝ}
    (hL : (S.x₂₂ ^ 2 * S.ℓ₂ ^ 2 + S.x₂₁ * S.x₂₂ / S.M₁ * S.ℓ₂ ^ 2 + S.ℓ₁ ^ 2 / (4 * S.M₂)) ^ 2 /
      (Real.sqrt (S.ℓ₂ ^ 2 + S.ℓ₁ ^ 2 / 4)) ^ 3 < L ^ 2) :
    ∃ r > S.x₂₂ * S.ℓ₂, S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB L
      ![r, Real.pi / 2, 0] (L / (r ^ 2 + S.moiSum)) := by
  have hx₂ : S.x₁₂ = 1 / 2 := by linarith [S.hx₁_sum]
  let g : ℝ → ℝ := fun R ↦ S.angMomSq2DB (R + S.x₂₂ * S.ℓ₂) (Real.pi / 2) 0
  have hg0 : g 0 < L ^ 2 := by dsimp [g]; rwa [S.angMomSq2DB_perp_nonOverlap_eval_zero hx₁]
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((S.tendsto_angMomSq2DB_perp_nonOverlap_atTop hx₁).eventually_gt_atTop (L ^ 2))
  obtain ⟨R, hR_mem, hR_eq⟩ := intermediate_value_Icc (by linarith [le_max_right M 1] : 0 ≤ max M 1)
    (fun t ht ↦ (S.continuousAt_angMomSq2DB_perp_nonOverlap hx₁ ht.1).continuousWithinAt)
    ⟨hg0.le, (hM (max M 1) (le_max_left M 1)).le⟩
  have hR_pos : 0 < R := lt_of_le_of_ne hR_mem.1 fun h0 ↦ by subst h0; linarith
  let r := R + S.x₂₂ * S.ℓ₂; have hr_gt : S.x₂₂ * S.ℓ₂ < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := (mul_pos S.hx₂₂ S.hℓ₂).trans hr_gt
  exact ⟨r, hr_gt, (S.isRelativeEquilibrium_iff_angMomSq L (S.mem_collisionFreeSet2DB_perp
    hr_pos)).mpr ⟨rfl, hR_eq.symm, (S.perp_angular_re_iff_isosceles L hr_pos).mpr ⟨hx₁, hx₂⟩⟩⟩
/-- `1 ⊕ 2` block-diagonality of `coordHessian` at `(r, π / 2, 0)` when `x₁₁ = 1 / 2`. -/
theorem coordHessian_perp_isosceles_offDiag_zero (hx₁ : S.x₁₁ = 1 / 2) (L : ℝ) {r : ℝ}
    (hr : 0 < r) :
    let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, Real.pi / 2, 0]
    H 0 1 = 0 ∧ H 0 2 = 0 ∧ H 1 0 = 0 ∧ H 2 0 = 0 := by
  have hx₂ : S.x₁₂ = 1 / 2 := by linarith [S.hx₁_sum]
  refine coordHessian_offDiag_zero_of_eventually_deriv_zero
    (S.contDiffAt_amendedPotential_of_mem L (S.mem_collisionFreeSet2DB_perp hr)) ?_ ?_ <;>
  · filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    simp only [S.cyclicLagrangian2DB_amendedPotential]
    first | exact ((S.perp_angular_re_iff_isosceles L hs).mpr ⟨hx₁, hx₂⟩).1
          | exact ((S.perp_angular_re_iff_isosceles L hs).mpr ⟨hx₁, hx₂⟩).2
/-- Exact formula for `∂²_{θ₁} V` at `(r, π / 2, 0)` in both `dist2DB` and radical forms. -/
theorem coordHessian_perp_isosceles_11 (hx₁ : S.x₁₁ = 1 / 2) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, Real.pi / 2, 0] 1 1 =
      -(3 / 4) * S.ℓ₁ ^ 2 *
        (S.x₂₁ * (r - S.x₂₂ * S.ℓ₂) ^ 2 / (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 5 +
          S.x₂₂ * (r + S.x₂₁ * S.ℓ₂) ^ 2 / (S.dist2DB 0 1 r (Real.pi / 2) 0) ^ 5) ∧
    coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, Real.pi / 2, 0] 1 1 =
      -24 * S.ℓ₁ ^ 2 *
        (S.x₂₁ * (r - S.x₂₂ * S.ℓ₂) ^ 2 / (Real.sqrt (4 * (r - S.x₂₂ * S.ℓ₂) ^ 2 + S.ℓ₁ ^ 2)) ^ 5 +
          S.x₂₂ * (r + S.x₂₁ * S.ℓ₂) ^ 2 /
            (Real.sqrt (4 * (r + S.x₂₁ * S.ℓ₂) ^ 2 + S.ℓ₁ ^ 2)) ^ 5) := by
  have hx₂ : S.x₁₂ = 1 / 2 := by linarith [S.hx₁_sum]
  obtain ⟨hd1, hd2⟩ := (S.perp_isosceles_distances_iff r).mpr ⟨hx₁, hx₂⟩
  have h1 := S.coordHessian_amendedPotential2DB_11 L (S.mem_collisionFreeSet2DB_perp hr)
  repeat rw [Fin.sum_univ_two] at h1
  simp only [sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, add_zero, zero_div,
    zero_sub, mul_one, massRatio₁_zero, massRatio₁_one, massRatio₂_zero, massRatio₂_one,
    rodOffset₁_zero, rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one,
    ← hd1, ← hd2, hx₁, hx₂] at h1
  have hform1 : coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, Real.pi / 2, 0] 1 1 =
      -(3 / 4) * S.ℓ₁ ^ 2 *
        (S.x₂₁ * (r - S.x₂₂ * S.ℓ₂) ^ 2 / (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 5 +
          S.x₂₂ * (r + S.x₂₁ * S.ℓ₂) ^ 2 / (S.dist2DB 0 1 r (Real.pi / 2) 0) ^ 5) := by
    rw [h1]; ring
  have hrad (x : ℝ) : Real.sqrt (4 * x ^ 2 + S.ℓ₁ ^ 2) =
      2 * Real.sqrt (x ^ 2 + S.x₁₂ ^ 2 * S.ℓ₁ ^ 2) := by
    rw [hx₂, show 4 * x ^ 2 + S.ℓ₁ ^ 2 = 2 ^ 2 * (x ^ 2 + (1 / 2) ^ 2 * S.ℓ₁ ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]
  refine ⟨hform1, ?_⟩
  rw [hform1, hrad, hrad, ← distSq2DB_perp_00, ← distSq2DB_perp_01, ← dist2DB_def, ← dist2DB_def]
  have hp00 := (S.dist2DB_perp_pos 0 0 r).ne'; have hp01 := (S.dist2DB_perp_pos 0 1 r).ne'
  field_simp [hp00, hp01]; ring
theorem coordHessian_perp_isosceles_11_neg (hx₁ : S.x₁₁ = 1 / 2) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, Real.pi / 2, 0] 1 1 < 0 := by
  rw [(S.coordHessian_perp_isosceles_11 hx₁ L hr).1, neg_mul, neg_mul, neg_lt_zero]
  have := S.dist2DB_perp_pos 0 0 r; have := S.dist2DB_perp_pos 0 1 r
  have := S.hx₂₁; have := S.hx₂₂; have := S.hℓ₂; have := sq_pos_of_pos S.hℓ₁; positivity
/-- **Complete Energetic Instability of Perpendicular Relative Equilibria** (lines 1230–1239):
No perpendicular relative equilibrium `(r, π / 2, 0)` (`r > 0`) of ANY `TwoDumbbells` is a local
minimum of `amendedPotential L` on `collisionFreeSet2DB`. -/
theorem perp_re_not_isLocalMinOn (L : ℝ) {r ω : ℝ}
    (hre : S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB L
      ![r, Real.pi / 2, 0] ω) :
    ¬ IsLocalMinOn (S.cyclicLagrangian2DB.amendedPotential L) S.collisionFreeSet2DB
      ![r, Real.pi / 2, 0] := by
  obtain ⟨_, _, ha1, ha2⟩ := (S.isRelativeEquilibrium_iff_angMomSq L hre.1).mp hre
  obtain ⟨hx₁, _⟩ := (S.perp_angular_re_iff_isosceles L hre.1.1).mp ⟨ha1, ha2⟩
  exact not_isLocalMinOn_of_coordHessian_diag_neg S.isOpen_collisionFreeSet2DB hre.1
    (S.contDiffAt_amendedPotential_of_mem L hre.1) 1
    (S.coordHessian_perp_isosceles_11_neg hx₁ L hre.1.1)
end TwoDumbbells
/-! ### 8. Concrete Witnesses: Strengthened Erratum 5 & Linearly Stable Perpendicular RE -/
/-- Strengthened Erratum 5 witness + genuine non-overlapped collinear energetic and linear
stability witness on the actual `coordHessian` of `amendedPotential L` at
`S = TwoDumbbells.equalMass (1 / 2) (1 / 2)`, `r = 4` (lines 1025–1027, 1129–1141). -/
theorem collinear_equalMass_r4_stability_and_erratum5 :
    ∃ (S : TwoDumbbells) (r L : ℝ),
      let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, 0, 0]
      let c₂ := charPolyC2_2DB S.moi₁ S.moi₂ r L H; let c₁ := charPolyC1_2DB S.moi₁ S.moi₂ r L H
      let c₀ := charPolyC0_2DB S.moi₁ S.moi₂ r H; S.collinearCollisionR1 < r ∧ 0 < L ∧
      S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB L ![r, 0, 0]
        (L / (r ^ 2 + S.moiSum)) ∧ H.PosDef ∧
      Optimization.IsStrictLocalMinOn (S.cyclicLagrangian2DB.amendedPotential L)
        S.collisionFreeSet2DB ![r, 0, 0] ∧ (linearizedMatrix2DB S.moi₁ S.moi₂ r L H).charpoly =
        X ^ 6 + C c₂ * X ^ 4 + C c₁ * X ^ 2 + C c₀ ∧
      0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀ ∧ 0 < Cubic.discr ⟨1, c₂, c₁, c₀⟩ ∧
      (∀ z : ℂ, z ^ 6 + (c₂ : ℂ) * z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) = 0 → z.re = 0 ∧ z ≠ 0) ∧
      (4 * L ^ 2 / (S.moi₁ * S.moi₂ * (r ^ 2 + S.moiSum) ^ 3) *
          (S.moi₁ ^ 2 * H 2 2 + S.moi₂ ^ 2 * H 1 1 - 2 * S.moi₁ * S.moi₂ * H 1 2) +
        (r ^ 2 + S.moiSum) / (S.moi₁ * S.moi₂ * r ^ 2) * (H 1 1 * H 2 2 - (H 1 2) ^ 2) +
        (r ^ 2 + S.moi₁) / (S.moi₁ * r ^ 2) * (H 0 0 * H 1 1 - (H 1 1) ^ 2) +
        (r ^ 2 + S.moi₂) / (S.moi₂ * r ^ 2) * (H 0 0 * H 2 2 - (H 2 2) ^ 2) +
        2 / r ^ 2 * (H 0 0 * H 1 2 - H 1 1 * H 2 2)) ≠ c₁ ∧
      (-(r ^ 2 + S.moiSum) / (S.moi₁ * S.moi₂ * r ^ 2) *
          (H 1 1 * ((H 2 2) ^ 2 - H 0 0 * H 2 2) + H 0 0 * (H 1 2) ^ 2) -
        (r ^ 2 + S.moiSum) / (S.moi₁ * S.moi₂ * r ^ 2) *
          ((H 1 1) ^ 2 * H 2 2 - 2 * H 1 1 * H 2 2 * H 1 2)) ≠ c₀ ∧
      -27 * c₀ ^ 2 - 4 * c₁ ^ 2 + 18 * c₀ * c₁ * c₂ + c₁ ^ 2 * c₂ ^ 2 - 4 * c₀ * c₂ ^ 3 < 0 := by
  let S := TwoDumbbells.equalMass (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hB₁ : S.moi₁ = 1 / 8 := by rw [TwoDumbbells.moi₁_def]; simp [S]; norm_num
  have hB₂ : S.moi₂ = 1 / 8 := by rw [TwoDumbbells.moi₂_def]; simp [S]; norm_num
  have hBs : S.moiSum = 1 / 4 := by rw [TwoDumbbells.moiSum_def, hB₁, hB₂]; norm_num
  have hr1 : S.collinearCollisionR1 = 1 / 2 := by
    simp [TwoDumbbells.collinearCollisionR1_def, S]; norm_num
  have hr_gt : S.collinearCollisionR1 < 4 := by rw [hr1]; norm_num
  have hmem := S.mem_collisionFreeSet2DB_collinear_of_gt_R1 hr_gt
  have hd4 : ∀ u v : Fin 2, 0 < S.dist2DB u v 4 0 0 := hmem.2
  obtain ⟨hd00, hd01, hd10, hd11⟩ := S.collinear_dist2DB_of_gt_R1 hr_gt
  rw [hr1] at hd00 hd01 hd10 hd11; have hd00' : S.dist2DB 0 0 4 0 0 = 4 := by rw [hd00]; simp [S]
  have hd01' : S.dist2DB 0 1 4 0 0 = 9 / 2 := by rw [hd01]; norm_num
  have hd10' : S.dist2DB 1 0 4 0 0 = 7 / 2 := by rw [hd10]; norm_num
  have hd11' : S.dist2DB 1 1 4 0 0 = 4 := by rw [hd11]; simp [S]; norm_num
  have hg_val : S.angMomSq2DB 4 0 0 = 34345025 / 8128512 := by
    rw [S.angMomSq2DB_expand, hBs, hd00', hd01', hd10', hd11']; simp [S]; norm_num
  have hg_pos : 0 < S.angMomSq2DB 4 0 0 := by rw [hg_val]; norm_num
  let L := Real.sqrt (S.angMomSq2DB 4 0 0); have hL2 : L ^ 2 = _ := Real.sq_sqrt hg_pos.le
  have hdg : deriv (fun r' ↦ S.angMomSq2DB r' 0 0) 4 = 1926209155 / 2048385024 := by
    rw [S.deriv_angMomSq2DB (by norm_num) hd4]; repeat rw [Fin.sum_univ_two]
    rw [hBs, hd00', hd01', hd10', hd11']; simp [S]; norm_num
  let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![4, 0, 0]
  have hSymm : H.IsSymm := coordHessian_isSymm (S.contDiffAt_amendedPotential_of_mem L hmem)
  obtain ⟨h01, h02, h10, h20⟩ : H 0 1 = 0 ∧ H 0 2 = 0 ∧ H 1 0 = 0 ∧ H 2 0 = 0 :=
    S.coordHessian_collinear_offDiag_zero L (by norm_num) hd4
  have hH00 : H 0 0 = 29633987 / 2080391040 := by
    dsimp only [H]
    rw [S.coordHessian_amendedPotential2DB_00_at_re L (by norm_num) hd4 hL2, hBs, hdg]; norm_num
  have hH11 : H 1 1 = 1556671 / 512096256 := by
    dsimp only [H]; rw [S.coordHessian_amendedPotential2DB_11 L hmem, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, hd00', hd01', hd10', hd11']; simp [S]; norm_num
  have hH22 : H 2 2 = 1556671 / 512096256 := by
    dsimp only [H]; rw [S.coordHessian_amendedPotential2DB_22 L hmem, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, hd00', hd01', hd10', hd11']; simp [S]; norm_num
  have hH12 : H 1 2 = 24385 / 512096256 := by
    dsimp only [H]; rw [S.coordHessian_amendedPotential2DB_12 L hmem, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, hd00', hd01', hd10', hd11']; simp [S]; norm_num
  have hH21 : H 2 1 = H 1 2 := congr_fun (congr_fun hSymm 1) 2; obtain ⟨hpd, hmin, _⟩ :=
    S.collinear_nonOverlap_energetic_stability_2DB L hr_gt hL2 (by rw [hdg]; norm_num)
  have hcp := linearizedMatrix2DB_charpoly (r := (4 : ℝ)) (L := L) hSymm S.moi₁_pos.ne'
    S.moi₂_pos.ne' (by norm_num) (by linarith [S.moi₁_pos, S.moi₂_pos])
  let c₂ := charPolyC2_2DB S.moi₁ S.moi₂ 4 L H; let c₁ := charPolyC1_2DB S.moi₁ S.moi₂ 4 L H
  let c₀ := charPolyC0_2DB S.moi₁ S.moi₂ 4 H; have hc2 : c₂ = 16321 / 254016 := by
    dsimp only [c₂]; rw [charPolyC2_2DB_def, hB₁, hB₂, hL2, hg_val, hH00, hH11, hH22, hH12]
    norm_num
  have hc1 : c₁ = 1354595618753 / 1024385060192256 := by
    dsimp only [c₁]
    rw [charPolyC1_2DB_def, hB₁, hB₂, hL2, hg_val, hH00, hH11, hH22, hH12, h01, h02]; norm_num
  have hc0 : c₀ = 69553130770051 / 8131568607806128128 := by
    dsimp only [c₀]; rw [charPolyC0_2DB_def, Matrix.det_fin_three, hH21, hB₁, hB₂, hH00, hH11,
      hH22, hH12, h01, h02, h10, h20]; norm_num
  have hpos : 0 < Cubic.discr ⟨1, c₂, c₁, c₀⟩ ∧ 0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀ := by
    rw [cubicDiscr_monic_eq, hc2, hc1, hc0]; norm_num
  have herr1 : (4 * L ^ 2 / (S.moi₁ * S.moi₂ * (4 ^ 2 + S.moiSum) ^ 3) *
        (S.moi₁ ^ 2 * H 2 2 + S.moi₂ ^ 2 * H 1 1 - 2 * S.moi₁ * S.moi₂ * H 1 2) +
      (4 ^ 2 + S.moiSum) / (S.moi₁ * S.moi₂ * 4 ^ 2) * (H 1 1 * H 2 2 - (H 1 2) ^ 2) +
      (4 ^ 2 + S.moi₁) / (S.moi₁ * 4 ^ 2) * (H 0 0 * H 1 1 - (H 1 1) ^ 2) +
      (4 ^ 2 + S.moi₂) / (S.moi₂ * 4 ^ 2) * (H 0 0 * H 2 2 - (H 2 2) ^ 2) +
      2 / 4 ^ 2 * (H 0 0 * H 1 2 - H 1 1 * H 2 2)) ≠ c₁ := by
    rw [hc1, hB₁, hB₂, hBs, hL2, hg_val, hH00, hH11, hH22, hH12]; norm_num
  have herr2 : (-(4 ^ 2 + S.moiSum) / (S.moi₁ * S.moi₂ * 4 ^ 2) * (H 1 1 * ((H 2 2) ^ 2 -
      H 0 0 * H 2 2) + H 0 0 * (H 1 2) ^ 2) - (4 ^ 2 + S.moiSum) / (S.moi₁ * S.moi₂ * 4 ^ 2) *
      ((H 1 1) ^ 2 * H 2 2 - 2 * H 1 1 * H 2 2 * H 1 2)) ≠ c₀ := by
    rw [hc0, hB₁, hB₂, hBs, hH00, hH11, hH22, hH12]; norm_num
  have herr3 : -27 * c₀ ^ 2 - 4 * c₁ ^ 2 + 18 * c₀ * c₁ * c₂ + c₁ ^ 2 * c₂ ^ 2 -
      4 * c₀ * c₂ ^ 3 < 0 := by rw [hc2, hc1, hc0]; norm_num
  exact ⟨S, 4, L, hr_gt, Real.sqrt_pos.mpr hg_pos,
    (S.isRelativeEquilibrium_collinear_iff L (by norm_num) hd4).mpr ⟨rfl, hL2⟩, hpd, hmin, hcp,
    hpos.2.1, hpos.2.2.1, hpos.2.2.2, hpos.1, (sextic_purelyImaginary_roots_iff c₂ c₁ c₀).mpr
      ⟨hpos.1.le, hpos.2.1, hpos.2.2.1, hpos.2.2.2⟩, herr1, herr2, herr3⟩
/-- **Linearly Stable Non-Overlap Perpendicular RE Witness** (Section 5.3.2, lines 1240–1255,
`\label{fig:Linearization_Isos_By_M1}`): at `M₁ = 9 / 10`, `ℓ₁ = 144 / 253`, `xᵢⱼ = 1 / 2`, and
`r = 749 / 506 > x₂₂ ℓ₂`, the perpendicular-isosceles RE `(r, π / 2, 0)` is energetically unstable
(`¬ IsLocalMinOn`), yet its linearized matrix has 6 distinct purely imaginary eigenvalues. -/
theorem exists_linearlyStable_nonOverlap_perp_re :
    ∃ (S : TwoDumbbells) (r L : ℝ),
      let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, Real.pi / 2, 0]
      let c₂ := charPolyC2_2DB S.moi₁ S.moi₂ r L H; let c₁ := charPolyC1_2DB S.moi₁ S.moi₂ r L H
      let c₀ := charPolyC0_2DB S.moi₁ S.moi₂ r H; S.x₂₂ * S.ℓ₂ < r ∧ 0 < L ∧
      S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB L ![r, Real.pi / 2, 0]
        (L / (r ^ 2 + S.moiSum)) ∧
      ¬ IsLocalMinOn (S.cyclicLagrangian2DB.amendedPotential L) S.collisionFreeSet2DB
        ![r, Real.pi / 2, 0] ∧ (linearizedMatrix2DB S.moi₁ S.moi₂ r L H).charpoly =
        X ^ 6 + C c₂ * X ^ 4 + C c₁ * X ^ 2 + C c₀ ∧
      0 < Cubic.discr ⟨1, c₂, c₁, c₀⟩ ∧ 0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀ ∧
      ∀ z : ℂ, Polynomial.aeval z (linearizedMatrix2DB S.moi₁ S.moi₂ r L H).charpoly = 0 →
        z.re = 0 ∧ z ≠ 0 := by
  let S := TwoDumbbells.equalMass (9 / 10) (144 / 253) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let r : ℝ := 749 / 506; have hr : 0 < r := by norm_num [r]
  have hnonov : S.x₂₂ * S.ℓ₂ < r := by simp [S, r]; norm_num
  have hB₁ : S.moi₁ = 51840 / 64009 := by rw [TwoDumbbells.moi₁_def]; simp [S]; norm_num
  have hB₂ : S.moi₂ = 59405 / 1152162 := by rw [TwoDumbbells.moi₂_def]; simp [S]; norm_num
  have hBs : S.moiSum = S.moi₁ + S.moi₂ := S.moiSum_def; have hx₁ : S.x₁₁ = 1 / 2 := by simp [S]
  have hsq {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 2) : Real.sqrt a = b := by rw [h, Real.sqrt_sq hb]
  have hd00 : S.dist2DB 0 0 r (Real.pi / 2) 0 = 328 / 253 :=
    S.dist2DB_def .. ▸ hsq (by norm_num) (by simp [S, r]; norm_num)
  have hd01 : S.dist2DB 0 1 r (Real.pi / 2) 0 = 435 / 253 :=
    S.dist2DB_def .. ▸ hsq (by norm_num) (by simp [S, r]; norm_num)
  obtain ⟨hd10, hd11⟩ := (S.perp_isosceles_distances_iff r).mpr ⟨hx₁, by simp [S]⟩
  have hd10' := hd10.symm.trans hd00; have hd11' := hd11.symm.trans hd01
  have hg_pos := (S.angMomSq2DB_perp_nonOverlap_pos hx₁ (sub_pos.mpr hnonov)).2
  rw [sub_add_cancel] at hg_pos; let L := Real.sqrt (S.angMomSq2DB r (Real.pi / 2) 0)
  have hL2 : L ^ 2 = _ := Real.sq_sqrt hg_pos.le; have hmem := S.mem_collisionFreeSet2DB_perp hr
  have hd_perp : ∀ u v : Fin 2, 0 < S.dist2DB u v r (Real.pi / 2) 0 := hmem.2
  have hre := (S.isRelativeEquilibrium_iff_angMomSq L hmem).mpr
    ⟨rfl, hL2, (S.perp_angular_re_iff_isosceles L hr).mpr ⟨hx₁, by simp [S]⟩⟩
  let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, Real.pi / 2, 0]
  have hSymm : H.IsSymm := coordHessian_isSymm (S.contDiffAt_amendedPotential_of_mem L hmem)
  obtain ⟨h01, h02, h10, h20⟩ : H 0 1 = 0 ∧ H 0 2 = 0 ∧ H 1 0 = 0 ∧ H 2 0 = 0 :=
    S.coordHessian_perp_isosceles_offDiag_zero hx₁ L hr
  have hcp := linearizedMatrix2DB_charpoly (r := r) (L := L) hSymm S.moi₁_pos.ne' S.moi₂_pos.ne'
    hr.ne' (by linarith [S.moi₁_pos, S.moi₂_pos, sq_nonneg r])
  let c₂ := charPolyC2_2DB S.moi₁ S.moi₂ r L H; let c₁ := charPolyC1_2DB S.moi₁ S.moi₂ r L H
  let c₀ := charPolyC0_2DB S.moi₁ S.moi₂ r H
  have hstab : 0 < Cubic.discr ⟨1, c₂, c₁, c₀⟩ ∧ 0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀ := by
    have hL2_val : L ^ 2 = 99896400111158247367 / 34722551923533936000 := by
      rw [hL2, S.angMomSq2DB_perp_isosceles hx₁ r, hd00, hd01, hBs, hB₁, hB₂]; simp [S, r]; norm_num
    have hdL2 : deriv (fun r' ↦ S.angMomSq2DB r' (Real.pi / 2) 0) r =
        -1505034012398820853805671009 / 6519196947893734135987200000 := by
      rw [S.deriv_angMomSq2DB hr.ne' hd_perp]; repeat rw [Fin.sum_univ_two]
      rw [hd00, hd01, hd10', hd11', hBs, hB₁, hB₂]; simp [S, r]; norm_num
    have hH00 : H 0 0 = -370753832596406927159680183589 / 10109439145525672760768956800000 := by
      dsimp only [H]; rw [S.coordHessian_amendedPotential2DB_00_at_re L hr hd_perp hL2, hdL2,
        hBs, hB₁, hB₂]; norm_num [r]
    have hH11 : H 1 1 = -566689309078836636 / 7426074379015465625 := by
      dsimp only [H]; rw [(S.coordHessian_perp_isosceles_11 hx₁ L hr).1, hd00, hd01]; simp [S, r]
      norm_num
    have hH22 : H 2 2 = 16378517693661965227001 / 410632208862039187200000 := by
      dsimp only [H]; rw [S.coordHessian_amendedPotential2DB_22 L hmem]
      simp only [Fin.sum_univ_two, hd00, hd01, hd10', hd11', S, r]; norm_num
    have hH12 : H 1 2 = -1445881028432196279 / 237634380128494900000 := by
      dsimp only [H]; rw [S.coordHessian_amendedPotential2DB_12 L hmem]
      simp only [Fin.sum_univ_two, hd00, hd01, hd10', hd11', S, r]; norm_num
    have hH21 : H 2 1 = H 1 2 := congr_fun (congr_fun hSymm 1) 2
    have hc2 : 969 / 1000 < c₂ ∧ c₂ < 970 / 1000 := by
      dsimp only [c₂]; rw [charPolyC2_2DB_def, hL2_val, hB₁, hB₂, hH00, hH11, hH22, hH12]
      norm_num [r]
    have hc1 : 1295 / 10000 < c₁ ∧ c₁ < 1296 / 10000 := by
      dsimp only [c₁]; rw [charPolyC1_2DB_def, hL2_val, hB₁, hB₂, hH00, hH11, hH22, hH12, h01, h02]
      norm_num [r]
    have hc0 : 376 / 100000 < c₀ ∧ c₀ < 377 / 100000 := by
      dsimp only [c₀]; rw [charPolyC0_2DB_def, Matrix.det_fin_three, hH21, hB₁, hB₂, hH00, hH11,
        hH22, hH12, h01, h02, h10, h20]; norm_num [r]
    refine ⟨?_, by linarith, by linarith, by linarith⟩; rw [cubicDiscr_monic_eq]
    linarith [mul_lt_mul'' (mul_lt_mul'' hc2.1 hc1.1 (by norm_num) (by norm_num)) hc0.1
        (by norm_num) (by norm_num), pow_lt_pow_left₀ (mul_lt_mul'' hc1.1 hc2.1 (by norm_num)
      (by norm_num)) (by norm_num) two_ne_zero, pow_lt_pow_left₀ hc0.2 (by linarith) two_ne_zero,
      pow_lt_pow_left₀ hc1.2 (by linarith) (by norm_num : 3 ≠ 0), mul_lt_mul'' hc0.2
        (pow_lt_pow_left₀ hc2.2 (by linarith) (by norm_num : 3 ≠ 0)) (by linarith)
        (pow_nonneg (by linarith) 3), show c₀ * c₁ * c₂ = c₂ * c₁ * c₀ by ring,
      show c₁ ^ 2 * c₂ ^ 2 = (c₁ * c₂) ^ 2 by ring]
  refine ⟨S, r, L, hnonov, Real.sqrt_pos.mpr hg_pos, hre, S.perp_re_not_isLocalMinOn L hre, hcp,
    hstab.1, hstab.2.1, hstab.2.2.1, hstab.2.2.2, fun z hz ↦ ?_⟩
  rw [hcp] at hz; simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hz
  exact (sextic_purelyImaginary_roots_iff c₂ c₁ c₀).mpr
    ⟨hstab.1.le, hstab.2.1, hstab.2.2.1, hstab.2.2.2⟩ z hz
/-- **Erratum 6 Counterexample (Section 5.3.2, lines 1210–1220)**: at `S = TwoDumbbells.equalMass
(1 / 2) (1 / 2)` and `r = 2`, the true perpendicular-isosceles RE `L² = angMomSq2DB 2 (π / 2) 0`
differs by a factor of `2` from the printed formula omitting the `x₁₁ = x₁₂ = 1 / 2` weights. -/
theorem perp_angMomSq_paper_factor_counterexample :
    ∃ (S : TwoDumbbells) (r L : ℝ), S.x₁₁ = 1 / 2 ∧ S.x₁₂ = 1 / 2 ∧ S.x₂₂ * S.ℓ₂ < r ∧ 0 < L ∧
      S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB L ![r, Real.pi / 2, 0]
        (L / (r ^ 2 + S.moiSum)) ∧ 2 * (((r ^ 2 + S.moiSum) ^ 2 / r) *
        (S.x₂₁ * (r - S.x₂₂ * S.ℓ₂) / (S.dist2DB 0 0 r (Real.pi / 2) 0) ^ 3 +
          S.x₂₂ * (r + S.x₂₁ * S.ℓ₂) / (S.dist2DB 0 1 r (Real.pi / 2) 0) ^ 3)) ≠ L ^ 2 := by
  let S := TwoDumbbells.equalMass (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hx₁ : S.x₁₁ = 1 / 2 := rfl; have hx₂ : S.x₁₂ = 1 / 2 := by linarith [S.hx₁_sum]
  have hr_gt : S.x₂₂ * S.ℓ₂ < 2 := by simp [S]; norm_num
  have hg_pos : 0 < S.angMomSq2DB 2 (Real.pi / 2) 0 := by
    simpa using (S.angMomSq2DB_perp_nonOverlap_pos hx₁ (sub_pos.mpr hr_gt)).2
  let L := Real.sqrt (S.angMomSq2DB 2 (Real.pi / 2) 0); have hL2 := Real.sq_sqrt hg_pos.le
  refine ⟨S, 2, L, hx₁, hx₂, hr_gt, Real.sqrt_pos.mpr hg_pos,
    (S.isRelativeEquilibrium_iff_angMomSq L (S.mem_collisionFreeSet2DB_perp (by norm_num))).mpr
      ⟨rfl, hL2, (S.perp_angular_re_iff_isosceles L (by norm_num)).mpr ⟨hx₁, hx₂⟩⟩, ?_⟩
  rw [← S.angMomSq2DB_perp_isosceles hx₁ 2, ← hL2]
  linarith [sq_pos_of_pos (Real.sqrt_pos.mpr hg_pos)]
end Papers.arxiv_2307_01935
