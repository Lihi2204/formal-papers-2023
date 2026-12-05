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

public import Papers.arxiv_2311_05968.ParallelRaysSetup

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Uniform Directional Bounds and Parallel Rays Along a Polygon Side

Formalizes the Claim of Section 5 of Charalampos Charitos, Ioannis
Papadoperakis, and Georgios Tsapogas, *Geometries on Polygons in the unit disc*
(`arXiv:2311.05968`), together with the companion same-limit vanishing theorem needed for
Theorem `\ref{nonisometric}`, under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace unitInterval

namespace Papers.arxiv_2311_05968

/-! ### 4. Uniform Directional Bound Along Matching-Height Sequences -/

private lemma det2_side_v {u v : DiskPt} {n : ℂ} (huv : u ≠ v) (hn : ‖n‖ = 1)
    (horth : inner ℝ (sideUnitDir u v) n = 0) (θ : CirclePt) (z : DiskPt) :
    det2 (z.1 - θ.1) (v.1 - θ.1) = det2 (sideUnitDir u v) n *
      (inner ℝ (z.1 - u.1) n * (inner ℝ (θ.1 - u.1) (sideUnitDir u v) - ‖v.1 - u.1‖) +
        inner ℝ (θ.1 - u.1) n * (‖v.1 - u.1‖ - inner ℝ (z.1 - u.1) (sideUnitDir u v))) := by
  have he : ‖sideUnitDir u v‖ = 1 := norm_sideUnitDir huv
  have hv_e : inner ℝ (v.1 - u.1) (sideUnitDir u v) = ‖v.1 - u.1‖ := by
    conv_lhs => rw [sub_eq_norm_smul_sideUnitDir huv]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hv_n : inner ℝ (v.1 - u.1) n = 0 := by
    rw [sub_eq_norm_smul_sideUnitDir huv, real_inner_smul_left, horth, mul_zero]
  rw [det2_in_orth_coords he hn horth u.1 z.1 v.1 θ.1, hv_e, hv_n]; ring

private lemma det2_side_u {u v : DiskPt} {n : ℂ} (huv : u ≠ v) (hn : ‖n‖ = 1)
    (horth : inner ℝ (sideUnitDir u v) n = 0) (θ : CirclePt) (z : DiskPt) :
    det2 (z.1 - θ.1) (u.1 - θ.1) = det2 (sideUnitDir u v) n *
      (inner ℝ (z.1 - u.1) n * inner ℝ (θ.1 - u.1) (sideUnitDir u v) +
        (-inner ℝ (θ.1 - u.1) n) * inner ℝ (z.1 - u.1) (sideUnitDir u v)) := by
  rw [det2_in_orth_coords (norm_sideUnitDir huv) hn horth u.1 z.1 u.1 θ.1, sub_self,
    inner_zero_left, inner_zero_left]; ring

private lemma abs_log_div_le_of_le_pi {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haπ : a ≤ Real.pi) (hbπ : b ≤ Real.pi) (hr : 1 ≤ r)
    (hlo : r⁻¹ ≤ Real.sin (a / 2) / Real.sin (b / 2))
    (hhi : Real.sin (a / 2) / Real.sin (b / 2) ≤ r) :
    |Real.log (a / b)| ≤ Real.log (Real.pi / 2 * r) := by
  have hsa : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos ha) (by linarith)
  have hsb : 0 < Real.sin (b / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hb) (by linarith)
  have hbound : ∀ x y : ℝ, 0 < x → 0 < y → x ≤ Real.pi → y ≤ Real.pi →
      Real.sin (x / 2) / Real.sin (y / 2) ≤ r → x / y ≤ Real.pi / 2 * r := by
    intro x y hx hy hxπ hyπ hxy
    have hsy : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hy) (by linarith)
    have h1 := Real.mul_le_sin (half_pos hx).le (by linarith : x / 2 ≤ Real.pi / 2)
    have h2 := Real.sin_le (half_pos hy).le
    have h3 : Real.sin (x / 2) ≤ r * Real.sin (y / 2) := (div_le_iff₀ hsy).mp hxy
    have h4 : x / Real.pi ≤ r * (y / 2) := by
      have : 2 / Real.pi * (x / 2) = x / Real.pi := by ring
      nlinarith
    exact (div_le_iff₀ hy).mpr (by linarith [(div_le_iff₀ Real.pi_pos).mp h4])
  have hba_sin : Real.sin (b / 2) / Real.sin (a / 2) ≤ r := (div_le_iff₀ hsa).mpr (by
    have h1 : 1 / r ≤ Real.sin (a / 2) / Real.sin (b / 2) := by simpa [one_div] using hlo
    linarith [(div_le_div_iff₀ (lt_of_lt_of_le zero_lt_one hr) hsb).mp h1])
  rw [abs_le]
  refine ⟨?_, Real.log_le_log (div_pos ha hb) (hbound a b ha hb haπ hbπ hhi)⟩
  rw [neg_le, ← Real.log_inv, inv_div]
  exact Real.log_le_log (div_pos hb ha) (hbound b a hb ha hbπ haπ hba_sin)

private lemma thetaPseudoDist_le_add_abs_log
    (P : ConvexPolygonInDisk euclideanCurveSystem) (θ : CirclePt)
    {x y : DiskPt} (hx : x.1 ∈ P.carrier) (hy : y.1 ∈ P.carrier) :
    P.thetaPseudoDist θ x y ≤
      |Real.log (arcLenAvoiding (P.supportRight θ) (euclideanCurveSystem.projPt x θ) θ /
        arcLenAvoiding (P.supportRight θ) (euclideanCurveSystem.projPt y θ) θ)| +
      |Real.log (arcLenAvoiding (P.supportLeft θ) (euclideanCurveSystem.projPt x θ) θ /
        arcLenAvoiding (P.supportLeft θ) (euclideanCurveSystem.projPt y θ) θ)| := by
  set η := P.supportRight θ; set ξ := P.supportLeft θ
  set px := euclideanCurveSystem.projPt x θ; set py := euclideanCurveSystem.projPt y θ
  obtain ⟨hηξ, hpx_open, hθ_open⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp
    (P.strictCyclicOrder4_support_projPt θ hx).rotate
  obtain ⟨_, hpy_open, _⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp
    (P.strictCyclicOrder4_support_projPt θ hy).rotate
  have hθ_not : θ ∉ cwArc η ξ :=
    (not_mem_cwArc_iff hηξ (openCwArc.ne_right hθ_open) (openCwArc.ne_left hθ_open)).mpr hθ_open.1
  have hηp : ∀ p ∈ openCwArc η ξ, arcLenAvoiding η p ξ = arcLenAvoiding η p θ := fun p hp ↦ by
    have hξ_not : ξ ∉ cwArc η p := fun h ↦ by
      linarith [mem_cwArc_iff_le.mp h, (mem_openCwArc_iff.mp hp).2]
    rw [arcLenAvoiding_def, arcLenAvoiding_def, ite_eq_right hξ_not,
      ite_eq_right (fun h ↦ hθ_not ((cwArc_subset_cwArc_of_mem hp.1).1 h))]
  have hξp : ∀ p ∈ openCwArc η ξ, arcLenAvoiding ξ p η = arcLenAvoiding ξ p θ := fun p hp ↦ by
    have hη_not : η ∉ cwArc p ξ := fun h ↦ by
      have h1 := mem_openCwArc_iff.mp hp
      linarith [mem_cwArc_iff.mp h, cwArcLen_add_of_le h1.2.le,
        cwArcLen_add_symm (openCwArc.ne_left hp), cwArcLen_lt_two_pi η ξ]
    rw [arcLenAvoiding_symm (openCwArc.ne_right hp).symm hηξ (openCwArc.ne_left hp).symm,
      arcLenAvoiding_symm (openCwArc.ne_right hp).symm (openCwArc.ne_left hθ_open)
        (fun e ↦ hθ_not (e ▸ hp.1)),
      arcLenAvoiding_def, arcLenAvoiding_def, ite_eq_right hη_not,
      ite_eq_right (fun h ↦ hθ_not ((cwArc_subset_cwArc_of_mem hp.1).2 h))]
  have hstep : ∀ a b : DiskPt, a.1 ∈ P.carrier → b.1 ∈ P.carrier →
      euclideanCurveSystem.projPt a θ ∈ cwArc (euclideanCurveSystem.projPt b θ) ξ →
      P.thetaPseudoDist θ a b ≤
        |Real.log (arcLenAvoiding η (euclideanCurveSystem.projPt a θ) θ /
          arcLenAvoiding η (euclideanCurveSystem.projPt b θ) θ)| +
        |Real.log (arcLenAvoiding ξ (euclideanCurveSystem.projPt a θ) θ /
          arcLenAvoiding ξ (euclideanCurveSystem.projPt b θ) θ)| := fun a b ha hb hba ↦ by
    set pa := euclideanCurveSystem.projPt a θ; set pb := euclideanCurveSystem.projPt b θ
    have hpa := ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp
      (P.strictCyclicOrder4_support_projPt θ ha).rotate).2.1
    have hpb := ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp
      (P.strictCyclicOrder4_support_projPt θ hb).rotate).2.1
    rw [P.thetaPseudoDist_eq_log_boundaryCrossRatio θ ha hb hba, boundaryCrossRatio_def,
      hηp pa hpa, hηp pb hpb, hξp pa hpa, hξp pb hpb,
      show (arcLenAvoiding η pa θ * arcLenAvoiding ξ pb θ) /
        (arcLenAvoiding η pb θ * arcLenAvoiding ξ pa θ) =
        (arcLenAvoiding η pa θ / arcLenAvoiding η pb θ) *
        (arcLenAvoiding ξ pb θ / arcLenAvoiding ξ pa θ) by ring,
      Real.log_mul (div_pos (arcLenAvoiding_pos (openCwArc.ne_left hpa).symm θ)
          (arcLenAvoiding_pos (openCwArc.ne_left hpb).symm θ)).ne'
        (div_pos (arcLenAvoiding_pos (openCwArc.ne_right hpb).symm θ)
          (arcLenAvoiding_pos (openCwArc.ne_right hpa).symm θ)).ne']
    calc Real.log (arcLenAvoiding η pa θ / arcLenAvoiding η pb θ) +
          Real.log (arcLenAvoiding ξ pb θ / arcLenAvoiding ξ pa θ)
        ≤ |Real.log (arcLenAvoiding η pa θ / arcLenAvoiding η pb θ)| +
          |Real.log (arcLenAvoiding ξ pb θ / arcLenAvoiding ξ pa θ)| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ = _ := by rw [← inv_div (arcLenAvoiding ξ pa θ), Real.log_inv, abs_neg]
  by_cases hle : cwArcLen η py ≤ cwArcLen η px
  · exact hstep x y hx hy (mem_cwArc_iff_le.mpr (by
      linarith [cwArcLen_add_of_le hle, cwArcLen_add_of_le (mem_openCwArc_iff.mp hpy_open).2.le,
        (mem_openCwArc_iff.mp hpx_open).2]))
  · rw [P.thetaPseudoDist_symm]
    have h := hstep y x hy hx (mem_cwArc_iff_le.mpr (by
      linarith [cwArcLen_add_of_le (not_le.mp hle).le,
        cwArcLen_add_of_le (mem_openCwArc_iff.mp hpx_open).2.le,
        (mem_openCwArc_iff.mp hpy_open).2]))
    rwa [← inv_div (arcLenAvoiding η px θ), Real.log_inv, abs_neg,
      ← inv_div (arcLenAvoiding ξ px θ), Real.log_inv, abs_neg] at h

private lemma exists_radius_of_compact_continuousAt {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {K : Set α} (hK : IsCompact K) {f : α → β} {U : Set β}
    (hU : IsOpen U) (hcont : ∀ x ∈ K, ContinuousAt f x) (hmap : ∀ x ∈ K, f x ∈ U) :
    ∃ r > 0, ∀ x ∈ K, ∀ y : α, dist y x < r → f y ∈ U := by
  have hrad : ∀ x : K, ∃ ρ > 0, ∀ y : α, dist y x.1 < ρ → f y ∈ U := fun x ↦ by
    obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp
      ((hcont x.1 x.2).preimage_mem_nhds (hU.mem_nhds (hmap x.1 x.2)))
    exact ⟨ρ, hρ, fun y hy ↦ hb (Metric.mem_ball.mpr hy)⟩
  choose ρ hρ_pos hρ_mem using hrad
  obtain ⟨T, hT_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (ρ x / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hρ_pos ⟨x, hx⟩))⟩)
  by_cases hT_ne : T.Nonempty
  · refine ⟨T.inf' hT_ne (fun x ↦ ρ x / 2),
      (Finset.lt_inf'_iff hT_ne).mpr (fun x _ ↦ half_pos (hρ_pos x)), fun x hx y hyx ↦ ?_⟩
    obtain ⟨t, htT, hxt⟩ := mem_iUnion₂.mp (hT_cov hx)
    refine hρ_mem t y (lt_of_le_of_lt (dist_triangle y x t.1) ?_)
    linarith [lt_of_lt_of_le hyx (Finset.inf'_le _ htT), Metric.mem_ball.mp hxt]
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have hcov := hT_cov hx
    simp [Finset.not_nonempty_iff_eq_empty.mp hT_ne] at hcov

private lemma near_endpoint_support_setup
    (P : ConvexPolygonInDisk euclideanCurveSystem) (i : Fin P.numSides)
    {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {n_in : ℂ} (hn_norm : ‖n_in‖ = 1) (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0)
    (hn_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u.1) n_in)
    {θ_pos θ_neg : CirclePt} {R_pos R_neg : ℝ}
    (hR_pos : ‖v.1 - u.1‖ < R_pos) (hR_neg : 0 < R_neg)
    (hend : (P.sideLine i).endpoints = {θ_pos, θ_neg})
    (hθ_pos : θ_pos.1 = u.1 + R_pos • sideUnitDir u v)
    (hθ_neg : θ_neg.1 = u.1 - R_neg • sideUnitDir u v) :
    ∃ w_bot w_top : CirclePt → CirclePt, ∃ r₁ > 0,
      θ_pos ≠ θ_neg ∧
      ((w_bot = P.supportRight ∧ w_top = P.supportLeft) ∨
        (w_bot = P.supportLeft ∧ w_top = P.supportRight)) ∧
      Continuous w_bot ∧ Continuous w_top ∧ w_bot θ_pos = θ_neg ∧ w_top θ_pos ≠ θ_neg ∧
      (∀ z : DiskPt, z.1 ∈ segment ℝ u.1 v.1 → euclideanCurveSystem.projPt z θ_pos = θ_neg) ∧
      (∀ θ : CirclePt, dist θ θ_pos < r₁ →
        (R_pos - ‖v.1 - u.1‖) / 2 < inner ℝ (θ.1 - u.1) (sideUnitDir u v) - ‖v.1 - u.1‖ ∧
        (0 ≤ inner ℝ (θ.1 - u.1) n_in → w_bot θ = euclideanCurveSystem.projPt v θ) ∧
        (inner ℝ (θ.1 - u.1) n_in < 0 → w_bot θ = euclideanCurveSystem.projPt u θ)) := by
  set e := sideUnitDir u v; set L := ‖v.1 - u.1‖
  have he : ‖e‖ = 1 := norm_sideUnitDir huv
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv.symm))
  have hve : v.1 - u.1 = L • e := sub_eq_norm_smul_sideUnitDir huv
  obtain ⟨_, hε, hdec⟩ := orth_decomp he hn_norm hn_orth
  have hu_cl : u.1 ∈ closure P.carrier := (hface.symm ▸ left_mem_segment ℝ u.1 v.1).1
  have hv_cl : v.1 ∈ closure P.carrier := (hface.symm ▸ right_mem_segment ℝ u.1 v.1).1
  have hu_tr : u.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ left_mem_segment ℝ u.1 v.1).2
  have hv_tr : v.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ right_mem_segment ℝ u.1 v.1).2
  have hθ_ne : θ_pos ≠ θ_neg := fun h ↦ (by linarith : R_pos + R_neg ≠ 0) <|
    (smul_eq_zero.mp (show (R_pos + R_neg) • e = 0 by
      have : θ_pos.1 - θ_neg.1 = 0 := by rw [h, sub_self]
      rw [hθ_pos, hθ_neg] at this; convert this using 1; module)).resolve_right
      (fun h0 ↦ by rw [h0, norm_zero] at he; norm_num at he)
  have hline_eq := euclideanCurveSystem.unique_of_circle' (P.sideLine_represents i)
    (euclideanCurveSystem.line_represents hθ_ne) hθ_ne hend
    (euclideanCurveSystem.line_endpoints hθ_ne)
  have hproj_seg : ∀ z : DiskPt, z.1 ∈ segment ℝ u.1 v.1 →
      euclideanCurveSystem.projPt z θ_pos = θ_neg := fun z hz ↦
    (mem_diskTrace_line_iff_projPt_eq euclideanCurveSystem hθ_ne z).mp
      (by rw [ProperDiskCurve.diskTrace_def, ← hline_eq]; exact (hface.symm ▸ hz).2)
  have hcl_nonneg : ∀ z ∈ closure P.carrier, 0 ≤ inner ℝ (z - u.1) n_in :=
    closure_minimal (t := (fun z : ℂ ↦ inner ℝ (z - u.1) n_in) ⁻¹' Ici 0)
      (fun w hw ↦ (hn_pos w hw).le)
      (isClosed_Ici.preimage ((continuous_id.sub continuous_const).inner continuous_const))
  obtain ⟨_, _, _, _, _, _, _, _, _, hdet_iff⟩ :=
    euclidean_chord_endpoints_coords (P.sideLine_represents i) huv hu_tr hv_tr
  have hzero_seg : ∀ z ∈ closure P.carrier, inner ℝ (z - u.1) n_in = 0 →
      z ∈ segment ℝ u.1 v.1 ∧ 0 ≤ inner ℝ (z - u.1) e ∧ inner ℝ (z - u.1) e ≤ L := by
    intro z hz hh0
    have hdet0 : det2 e (z - u.1) = 0 := by
      conv_lhs => rw [hdec (z - u.1), hh0, zero_smul, add_zero]
      rw [det2_smul_right, det2_self, mul_zero]
    have hz_seg : z ∈ segment ℝ u.1 v.1 :=
      hface ▸ ⟨hz, (hdet_iff z (P.closure_subset_disk hz)).mpr hdet0⟩
    obtain ⟨t, ht, hzt⟩ := segment_eq_image' ℝ u.1 v.1 ▸ hz_seg
    rw [show z - u.1 = (t * L) • e by rw [← hzt, add_sub_cancel_left, hve, smul_smul],
      real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    exact ⟨hz_seg, mul_nonneg ht.1 hL.le, by nlinarith [ht.2]⟩
  let S_pos : Finset (Fin P.numSides) :=
    Finset.univ.filter fun j ↦ 0 < inner ℝ ((P.verts j).1 - u.1) n_in
  have hS_ne : S_pos.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ j, euclideanCurveSystem.projPt (P.verts j) θ_pos = θ_neg := fun j ↦ by
      have hj0 : inner ℝ ((P.verts j).1 - u.1) n_in = 0 := le_antisymm (by
        by_contra hlt
        have hm : j ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩
        rw [hne] at hm; exact Finset.notMem_empty j hm) (hcl_nonneg _ (P.vert_mem_closure j))
      exact hproj_seg (P.verts j) (hzero_seg _ (P.vert_mem_closure j) hj0).1
    obtain ⟨j₁, hj₁⟩ := P.exists_vert_supportRight θ_pos
    obtain ⟨j₂, hj₂⟩ := P.exists_vert_supportLeft θ_pos
    exact P.supportRight_ne_supportLeft θ_pos (by rw [hj₁, hj₂, hall j₁, hall j₂])
  let h_min : ℝ := S_pos.inf' hS_ne (fun j ↦ inner ℝ ((P.verts j).1 - u.1) n_in)
  have hh_min_pos : 0 < h_min :=
    (Finset.lt_inf'_iff hS_ne).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
  let r₁ : ℝ := min ((R_pos - L) / 2) (h_min * (R_pos - L) / 4)
  have hr₁_pos : 0 < r₁ := lt_min (by linarith) (by positivity)
  have hθ_coords : ∀ θ : CirclePt, dist θ θ_pos < r₁ →
      (R_pos - L) / 2 < inner ℝ (θ.1 - u.1) e - L ∧
      |inner ℝ (θ.1 - u.1) n_in| < h_min * (R_pos - L) / 4 := fun θ hθ ↦ by
    have hdist : ‖θ.1 - θ_pos.1‖ < r₁ := by simpa [Subtype.dist_eq, dist_eq_norm] using hθ
    have hsub : θ.1 - θ_pos.1 = (θ.1 - u.1) - R_pos • e := by rw [hθ_pos]; abel
    have hX : |inner ℝ (θ.1 - u.1) e - R_pos| < r₁ := by
      rw [show inner ℝ (θ.1 - u.1) e - R_pos = inner ℝ (θ.1 - θ_pos.1) e by
        simp only [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
          one_pow, mul_one]]
      exact lt_of_le_of_lt (by simpa [he] using abs_real_inner_le_norm (θ.1 - θ_pos.1) e) hdist
    have hH : |inner ℝ (θ.1 - u.1) n_in| < r₁ := by
      rw [show inner ℝ (θ.1 - u.1) n_in = inner ℝ (θ.1 - θ_pos.1) n_in by
        simp only [hsub, inner_sub_left, real_inner_smul_left, hn_orth, mul_zero, sub_zero]]
      exact lt_of_le_of_lt (by simpa [hn_norm] using abs_real_inner_le_norm (θ.1 - θ_pos.1) n_in)
        hdist
    exact ⟨by linarith [(abs_lt.mp (lt_of_lt_of_le hX (min_le_left _ _))).1],
      lt_of_lt_of_le hH (min_le_right _ _)⟩
  have hvert_nonneg : ∀ θ : CirclePt, dist θ θ_pos < r₁ →
      (0 ≤ inner ℝ (θ.1 - u.1) n_in → ∀ j : Fin P.numSides,
        0 ≤ inner ℝ ((P.verts j).1 - u.1) n_in * (inner ℝ (θ.1 - u.1) e - L) +
          inner ℝ (θ.1 - u.1) n_in * (L - inner ℝ ((P.verts j).1 - u.1) e)) ∧
      (inner ℝ (θ.1 - u.1) n_in < 0 → ∀ j : Fin P.numSides,
        0 ≤ inner ℝ ((P.verts j).1 - u.1) n_in * inner ℝ (θ.1 - u.1) e +
          (-inner ℝ (θ.1 - u.1) n_in) * inner ℝ ((P.verts j).1 - u.1) e) := fun θ hθ ↦ by
    obtain ⟨hXL, hH_lt⟩ := hθ_coords θ hθ
    have hH_le : |inner ℝ (θ.1 - u.1) n_in| ≤ h_min * (R_pos - L) / 4 := hH_lt.le
    refine ⟨fun hH0 j ↦ ?_, fun hHneg j ↦ ?_⟩
    · by_cases hj : 0 < inner ℝ ((P.verts j).1 - u.1) n_in
      · have hj_min : h_min ≤ inner ℝ ((P.verts j).1 - u.1) n_in :=
          Finset.inf'_le (s := S_pos) (f := fun k ↦ inner ℝ ((P.verts k).1 - u.1) n_in)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        have hLs : |L - inner ℝ ((P.verts j).1 - u.1) e| ≤ 2 := by
          rw [show L - inner ℝ ((P.verts j).1 - u.1) e = inner ℝ (v.1 - (P.verts j).1) e by
            simp only [show v.1 - (P.verts j).1 = L • e - ((P.verts j).1 - u.1) by rw [← hve]; abel,
              inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
              one_pow, mul_one]]
          calc |inner ℝ (v.1 - (P.verts j).1) e| ≤ ‖v.1 - (P.verts j).1‖ := by
                simpa [he] using abs_real_inner_le_norm (v.1 - (P.verts j).1) e
            _ ≤ ‖v.1‖ + ‖(P.verts j).1‖ := norm_sub_le _ _
            _ ≤ 2 := by linarith [mem_ball_zero_iff.mp v.2, mem_ball_zero_iff.mp (P.verts j).2]
        nlinarith [(abs_le.mp hH_le).2, (abs_le.mp hLs).1]
      · have hj0 := le_antisymm (not_lt.mp hj) (hcl_nonneg _ (P.vert_mem_closure j))
        rw [hj0, zero_mul, zero_add]
        exact mul_nonneg hH0 (by linarith [(hzero_seg _ (P.vert_mem_closure j) hj0).2.2])
    · by_cases hj : 0 < inner ℝ ((P.verts j).1 - u.1) n_in
      · have hj_min : h_min ≤ inner ℝ ((P.verts j).1 - u.1) n_in :=
          Finset.inf'_le (s := S_pos) (f := fun k ↦ inner ℝ ((P.verts k).1 - u.1) n_in)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        have hs : |inner ℝ ((P.verts j).1 - u.1) e| ≤ 2 :=
          calc |inner ℝ ((P.verts j).1 - u.1) e| ≤ ‖(P.verts j).1 - u.1‖ := by
                simpa [he] using abs_real_inner_le_norm ((P.verts j).1 - u.1) e
            _ ≤ ‖(P.verts j).1‖ + ‖u.1‖ := norm_sub_le _ _
            _ ≤ 2 := by linarith [mem_ball_zero_iff.mp (P.verts j).2, mem_ball_zero_iff.mp u.2]
        nlinarith [(abs_le.mp hH_le).1, (abs_le.mp hs).1]
      · have hj0 := le_antisymm (not_lt.mp hj) (hcl_nonneg _ (P.vert_mem_closure j))
        rw [hj0, zero_mul, zero_add]
        exact mul_nonneg (by linarith) (hzero_seg _ (P.vert_mem_closure j) hj0).2.1
  have hθ_pos_H : inner ℝ (θ_pos.1 - u.1) n_in = 0 := by
    rw [hθ_pos, add_sub_cancel_left, real_inner_smul_left, hn_orth, mul_zero]
  rcases hε with hε1 | hεm1
  · have hbot_eq_of : ∀ θ : CirclePt, dist θ θ_pos < r₁ →
        (0 ≤ inner ℝ (θ.1 - u.1) n_in → P.supportRight θ = euclideanCurveSystem.projPt v θ) ∧
        (inner ℝ (θ.1 - u.1) n_in < 0 → P.supportRight θ = euclideanCurveSystem.projPt u θ) :=
      fun θ hθ ↦ by
        obtain ⟨j, hj⟩ := P.exists_vert_supportRight θ
        refine ⟨fun hH0 ↦ eq_of_cwArcLen_eq (le_antisymm
            (P.cwArcLen_supportRight_le_of_mem_closure θ hv_cl) ?_),
          fun hHneg ↦ eq_of_cwArcLen_eq (le_antisymm
            (P.cwArcLen_supportRight_le_of_mem_closure θ hu_cl) ?_)⟩
        · rw [hj, cwArcLen_projPt_le_iff_det2_nonneg, det2_side_v huv hn_norm hn_orth, hε1, one_mul]
          exact (hvert_nonneg θ hθ).1 hH0 j
        · rw [hj, cwArcLen_projPt_le_iff_det2_nonneg, det2_side_u huv hn_norm hn_orth, hε1, one_mul]
          exact (hvert_nonneg θ hθ).2 hHneg j
    have hbot0 : P.supportRight θ_pos = θ_neg := by
      rw [(hbot_eq_of θ_pos (by simp [hr₁_pos])).1 hθ_pos_H.ge,
        hproj_seg v (right_mem_segment ℝ u.1 v.1)]
    exact ⟨P.supportRight, P.supportLeft, r₁, hr₁_pos, hθ_ne, Or.inl ⟨rfl, rfl⟩,
      P.continuous_supportRight, P.continuous_supportLeft, hbot0,
      fun h ↦ P.supportRight_ne_supportLeft θ_pos (hbot0.trans h.symm), hproj_seg,
      fun θ hθ ↦ ⟨(hθ_coords θ hθ).1, hbot_eq_of θ hθ⟩⟩
  · have hbot_eq_of : ∀ θ : CirclePt, dist θ θ_pos < r₁ →
        (0 ≤ inner ℝ (θ.1 - u.1) n_in → P.supportLeft θ = euclideanCurveSystem.projPt v θ) ∧
        (inner ℝ (θ.1 - u.1) n_in < 0 → P.supportLeft θ = euclideanCurveSystem.projPt u θ) :=
      fun θ hθ ↦ by
        obtain ⟨j, hj⟩ := P.exists_vert_supportLeft θ
        refine ⟨fun hH0 ↦ eq_of_cwArcLen_eq (le_antisymm ?_
            (P.le_cwArcLen_supportLeft_of_mem_closure θ hv_cl)),
          fun hHneg ↦ eq_of_cwArcLen_eq (le_antisymm ?_
            (P.le_cwArcLen_supportLeft_of_mem_closure θ hu_cl))⟩
        · rw [hj, cwArcLen_projPt_le_iff_det2_nonneg, det2_anticomm,
            det2_side_v huv hn_norm hn_orth, hεm1]; linarith [(hvert_nonneg θ hθ).1 hH0 j]
        · rw [hj, cwArcLen_projPt_le_iff_det2_nonneg, det2_anticomm,
            det2_side_u huv hn_norm hn_orth, hεm1]; linarith [(hvert_nonneg θ hθ).2 hHneg j]
    have hbot0 : P.supportLeft θ_pos = θ_neg := by
      rw [(hbot_eq_of θ_pos (by simp [hr₁_pos])).1 hθ_pos_H.ge,
        hproj_seg v (right_mem_segment ℝ u.1 v.1)]
    exact ⟨P.supportLeft, P.supportRight, r₁, hr₁_pos, hθ_ne, Or.inr ⟨rfl, rfl⟩,
      P.continuous_supportLeft, P.continuous_supportRight, hbot0,
      fun h ↦ P.supportRight_ne_supportLeft θ_pos (h.trans hbot0.symm), hproj_seg,
      fun θ hθ ↦ ⟨(hθ_coords θ hθ).1, hbot_eq_of θ hθ⟩⟩

private lemma ratio_comb_bounds {δ L ρ_P A B c₁ c₂ nx ny : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (h1ρ : 0 < 1 - ρ_P) (hA : 0 < A) (hB : 0 ≤ B)
    (hc₁l : δ ≤ c₁) (hc₁u : c₁ ≤ L) (hc₂l : δ ≤ c₂) (hc₂u : c₂ ≤ L)
    (hnx1 : 1 - ρ_P ≤ nx) (hnx2 : nx ≤ 2) (hny1 : 1 - ρ_P ≤ ny) (hny2 : ny ≤ 2) :
    (max 1 ((L / δ) * (2 / (1 - ρ_P))))⁻¹ ≤ ((A + B * c₁) / (A + B * c₂)) * (ny / nx) ∧
    ((A + B * c₁) / (A + B * c₂)) * (ny / nx) ≤ max 1 ((L / δ) * (2 / (1 - ρ_P))) := by
  have hδL : δ ≤ L := hc₁l.trans hc₁u
  have hnx0 : 0 < nx := by linarith
  have hny0 : 0 < ny := by linarith
  have hden : 0 < A + B * c₂ := by nlinarith
  have hd1 : δ / L ≤ (A + B * c₁) / (A + B * c₂) := (div_le_div_iff₀ hL hden).mpr (by
    have h1 : δ * c₂ ≤ c₁ * L := mul_le_mul hc₁l hc₂u (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hB])
  have hd2 : (A + B * c₁) / (A + B * c₂) ≤ L / δ := (div_le_div_iff₀ hden hδ).mpr (by
    have h1 : c₁ * δ ≤ L * c₂ := mul_le_mul hc₁u hc₂l (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hB])
  have hn1 : (1 - ρ_P) / 2 ≤ ny / nx := (div_le_div_iff₀ two_pos hnx0).mpr (by nlinarith)
  have hn2 : ny / nx ≤ 2 / (1 - ρ_P) := (div_le_div_iff₀ hnx0 h1ρ).mpr (by nlinarith)
  have hRge : (L / δ) * (2 / (1 - ρ_P)) ≤ max 1 ((L / δ) * (2 / (1 - ρ_P))) := le_max_right _ _
  refine ⟨?_, (mul_le_mul hd2 hn2 (div_nonneg hny0.le hnx0.le) (by positivity)).trans hRge⟩
  have hinv : (max 1 ((L / δ) * (2 / (1 - ρ_P))))⁻¹ ≤ (δ / L) * ((1 - ρ_P) / 2) :=
    (inv_anti₀ (by positivity) hRge).trans_eq (by field_simp [hL.ne', hδ.ne', h1ρ.ne'])
  exact hinv.trans (mul_le_mul hd1 hn1 (by positivity) (by linarith [div_pos hδ hL]))

private lemma near_endpoint_thetaPseudoDist_bound
    (P : ConvexPolygonInDisk euclideanCurveSystem) (i : Fin P.numSides)
    {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {n_in : ℂ} (hn_norm : ‖n_in‖ = 1) (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0)
    (hn_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u.1) n_in)
    {θ_pos θ_neg : CirclePt} {R_pos R_neg : ℝ}
    (hR_pos : ‖v.1 - u.1‖ < R_pos) (hR_neg : 0 < R_neg)
    (hend : (P.sideLine i).endpoints = {θ_pos, θ_neg})
    (hθ_pos : θ_pos.1 = u.1 + R_pos • sideUnitDir u v)
    (hθ_neg : θ_neg.1 = u.1 - R_neg • sideUnitDir u v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∃ h₀ > 0, ∃ M ≥ 0, ∀ θ : CirclePt, dist θ θ_pos < r →
      ∀ x y : DiskPt, x.1 ∈ P.carrier → y.1 ∈ P.carrier →
        inner ℝ (x.1 - u.1) n_in = inner ℝ (y.1 - u.1) n_in →
        inner ℝ (x.1 - u.1) n_in < h₀ →
        inner ℝ (x.1 - u.1) (sideUnitDir u v) ∈ Icc δ (‖v.1 - u.1‖ - δ) →
        inner ℝ (y.1 - u.1) (sideUnitDir u v) ∈ Icc δ (‖v.1 - u.1‖ - δ) →
        P.thetaPseudoDist θ x y ≤ M := by
  set e := sideUnitDir u v; set L := ‖v.1 - u.1‖
  have he : ‖e‖ = 1 := norm_sideUnitDir huv
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv.symm))
  have hve : v.1 - u.1 = L • e := sub_eq_norm_smul_sideUnitDir huv
  have hε_abs : |det2 e n_in| = 1 := by
    rcases (orth_decomp he hn_norm hn_orth).2.1 with h | h <;> rw [h] <;> norm_num
  obtain ⟨w_bot, w_top, r₁, hr₁, hθ_ne, hbot_top, hbot_cont, htop_cont, hbot_eq, htop_ne,
    hproj_seg, hnear⟩ := near_endpoint_support_setup P i huv hface hn_norm hn_orth hn_pos
      hR_pos hR_neg hend hθ_pos hθ_neg
  obtain ⟨zmax, hzmax_cl, hzmax_max⟩ := P.isCompact_closure.exists_isMaxOn
    (P.nonempty.mono subset_closure) continuous_norm.continuousOn
  set ρ_P : ℝ := ‖zmax‖
  have h1ρ : 0 < 1 - ρ_P := sub_pos.mpr (mem_ball_zero_iff.mp (P.closure_subset_disk hzmax_cl))
  have hseg_mem : ∀ t : Icc (0 : ℝ) L, u.1 + (t : ℝ) • e ∈ segment ℝ u.1 v.1 := fun t ↦ by
    rw [segment_eq_image']
    exact ⟨(t : ℝ) / L, ⟨div_nonneg t.2.1 hL.le, (div_le_one hL).mpr t.2.2⟩, by
      dsimp only; rw [hve, smul_smul, div_mul_cancel₀ _ hL.ne']⟩
  let segPt : Icc (0 : ℝ) L → DiskPt := fun t ↦
    ⟨u.1 + (t : ℝ) • e, P.closure_subset_disk (hface.symm ▸ hseg_mem t).1⟩
  let K₀ : Set (CirclePt × DiskPt) := {θ_pos} ×ˢ range segPt
  have hK₀ : IsCompact K₀ := isCompact_singleton.prod (isCompact_range
    (Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.smul continuous_const)) _))
  obtain ⟨r₂a, hr₂a, hbot_cw_close⟩ := Metric.continuousAt_iff.mp
    (ContinuousAt.comp (g := fun p : CirclePt × CirclePt ↦ cwArcLen p.1 p.2)
      (f := fun θ ↦ (θ, w_bot θ)) (continuousAt_cwArcLen (hbot_eq ▸ hθ_ne))
      (continuous_id.prodMk hbot_cont).continuousAt) (Real.pi / 4) (by positivity)
  obtain ⟨r₂b, hr₂b, hcw_proj_close⟩ := exists_radius_of_compact_continuousAt hK₀
    (f := fun q : CirclePt × DiskPt ↦ cwArcLen q.1 (euclideanCurveSystem.projPt q.2 q.1))
    (U := Ioo (cwArcLen θ_pos θ_neg - Real.pi / 4) (cwArcLen θ_pos θ_neg + Real.pi / 4))
    isOpen_Ioo (by
      rintro ⟨_, _⟩ ⟨rfl, ⟨t, rfl⟩⟩
      exact ContinuousAt.comp (g := fun p : CirclePt × CirclePt ↦ cwArcLen p.1 p.2)
        (f := fun q : CirclePt × DiskPt ↦ (q.1, euclideanCurveSystem.projPt q.2 q.1))
        (continuousAt_cwArcLen (by rw [hproj_seg _ (hseg_mem t)]; exact hθ_ne))
        (continuous_fst.prodMk continuous_projPt_pair).continuousAt)
    (by
      rintro ⟨_, _⟩ ⟨rfl, ⟨t, rfl⟩⟩
      rw [hproj_seg _ (hseg_mem t)]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  set c_top : ℝ := arcLenAvoiding (w_top θ_pos) θ_neg θ_pos
  have hc_top_pos : 0 < c_top := arcLenAvoiding_pos htop_ne θ_pos
  have htop_ne_self : w_top θ_pos ≠ θ_pos := by
    rcases hbot_top with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact P.supportLeft_ne_self θ_pos
    · exact P.supportRight_ne_self θ_pos
  obtain ⟨r₃, hr₃, htop_arc_close⟩ := exists_radius_of_compact_continuousAt hK₀
    (f := fun q : CirclePt × DiskPt ↦
      arcLenAvoiding (w_top q.1) (euclideanCurveSystem.projPt q.2 q.1) q.1)
    (U := Ioo (c_top / 2) (2 * c_top)) isOpen_Ioo (by
      rintro ⟨_, _⟩ ⟨rfl, ⟨t, rfl⟩⟩
      have hpt := hproj_seg (segPt t) (hseg_mem t)
      exact ContinuousAt.comp
        (g := fun p : CirclePt × CirclePt × CirclePt ↦ arcLenAvoiding p.1 p.2.1 p.2.2)
        (f := fun q : CirclePt × DiskPt ↦ (w_top q.1, euclideanCurveSystem.projPt q.2 q.1, q.1))
        (continuousAt_arcLenAvoiding (hpt ▸ htop_ne) htop_ne_self.symm (hpt ▸ hθ_ne))
        ((htop_cont.comp continuous_fst).prodMk
          (continuous_projPt_pair.prodMk continuous_fst)).continuousAt)
    (by rintro ⟨_, _⟩ ⟨rfl, ⟨t, rfl⟩⟩
        rw [hproj_seg _ (hseg_mem t)]; exact ⟨by linarith, by linarith⟩)
  let R : ℝ := max 1 ((L / δ) * (2 / (1 - ρ_P)))
  have hR1 : 1 ≤ R := le_max_left 1 _
  refine ⟨min r₁ (min r₂a (min r₂b r₃)), lt_min hr₁ (lt_min hr₂a (lt_min hr₂b hr₃)),
    min r₂b r₃, lt_min hr₂b hr₃, Real.log (Real.pi / 2 * R) + Real.log 4,
    add_nonneg (Real.log_nonneg (by nlinarith [Real.two_le_pi, hR1]))
      (Real.log_nonneg (by norm_num)), ?_⟩
  intro θ hθ x y hx hy hsame hhx hxs hys
  have hθ1 : dist θ θ_pos < r₁ := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ2a : dist θ θ_pos < r₂a := lt_of_lt_of_le hθ ((min_le_right _ _).trans (min_le_left _ _))
  have hθ2b : dist θ θ_pos < r₂b :=
    lt_of_lt_of_le hθ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hθ3 : dist θ θ_pos < r₃ :=
    lt_of_lt_of_le hθ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hfoot : ∀ z : DiskPt, z.1 ∈ P.carrier → inner ℝ (z.1 - u.1) n_in < min r₂b r₃ →
      inner ℝ (z.1 - u.1) e ∈ Icc δ (L - δ) →
      arcLenAvoiding (w_bot θ) (euclideanCurveSystem.projPt z θ) θ ≤ Real.pi ∧
      arcLenAvoiding (w_top θ) (euclideanCurveSystem.projPt z θ) θ ∈ Ioo (c_top / 2) (2 * c_top) :=
    fun z hz hhz hzs ↦ by
      let t : Icc (0 : ℝ) L := ⟨inner ℝ (z.1 - u.1) e, by linarith [hzs.1], by linarith [hzs.2]⟩
      have hdist_z := dist_foot_eq he hn_norm hn_orth (hn_pos z hz).le (w := segPt t) rfl
      have h1 := hcw_proj_close (θ_pos, segPt t) ⟨rfl, ⟨t, rfl⟩⟩ (θ, z)
        (by rw [Prod.dist_eq, hdist_z]; exact max_lt hθ2b (lt_of_lt_of_le hhz (min_le_left _ _)))
      have h2 := abs_lt.mp (by simpa [Real.dist_eq, hbot_eq] using hbot_cw_close hθ2a)
      have hbot_ne_θ : w_bot θ ≠ θ := by
        rcases hbot_top with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact P.supportRight_ne_self θ
        · exact P.supportLeft_ne_self θ
      refine ⟨?_, htop_arc_close (θ_pos, segPt t) ⟨rfl, ⟨t, rfl⟩⟩ (θ, z)
        (by rw [Prod.dist_eq, hdist_z]; exact max_lt hθ3 (lt_of_lt_of_le hhz (min_le_right _ _)))⟩
      rw [arcLenAvoiding_eq_abs_sub_cwArcLen hbot_ne_θ (euclideanCurveSystem.projPt_ne_self z θ),
        abs_le]
      exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  obtain ⟨hax_le, htop_x⟩ := hfoot x hx hhx hxs
  obtain ⟨hay_le, htop_y⟩ := hfoot y hy (hsame ▸ hhx) hys
  have htop_bound : |Real.log (arcLenAvoiding (w_top θ) (euclideanCurveSystem.projPt x θ) θ /
      arcLenAvoiding (w_top θ) (euclideanCurveSystem.projPt y θ) θ)| ≤ Real.log 4 := by
    have h1 : 0 < arcLenAvoiding (w_top θ) (euclideanCurveSystem.projPt x θ) θ := by
      linarith [htop_x.1]
    have h2 : 0 < arcLenAvoiding (w_top θ) (euclideanCurveSystem.projPt y θ) θ := by
      linarith [htop_y.1]
    rw [abs_le]
    refine ⟨?_, Real.log_le_log (div_pos h1 h2)
      ((div_le_iff₀ h2).mpr (by linarith [htop_x.2, htop_y.1]))⟩
    rw [neg_le, ← Real.log_inv, inv_div]
    exact Real.log_le_log (div_pos h2 h1) ((div_le_iff₀ h1).mpr (by linarith [htop_y.2, htop_x.1]))
  set ax := arcLenAvoiding (w_bot θ) (euclideanCurveSystem.projPt x θ) θ
  set ay := arcLenAvoiding (w_bot θ) (euclideanCurveSystem.projPt y θ) θ
  have hbot_pos_arc : ∀ z : DiskPt, z.1 ∈ P.carrier →
      0 < arcLenAvoiding (w_bot θ) (euclideanCurveSystem.projPt z θ) θ := fun z hz ↦ by
    have hc := ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp
      (P.strictCyclicOrder4_support_projPt θ hz).rotate).2.1
    rcases hbot_top with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact arcLenAvoiding_pos (openCwArc.ne_left hc).symm θ
    · exact arcLenAvoiding_pos (openCwArc.ne_right hc).symm θ
  obtain ⟨hXL, hbot_pos, hbot_neg⟩ := hnear θ hθ1
  have hsin_ratio : ∀ b : DiskPt, w_bot θ = euclideanCurveSystem.projPt b θ →
      Real.sin (ax / 2) / Real.sin (ay / 2) =
        (|det2 (x.1 - θ.1) (b.1 - θ.1)| / |det2 (y.1 - θ.1) (b.1 - θ.1)|) *
        (‖y.1 - θ.1‖ / ‖x.1 - θ.1‖) := fun b hb ↦ by
    dsimp only [ax, ay]
    rw [hb, sin_half_arcLenAvoiding_projPt, sin_half_arcLenAvoiding_projPt,
      det2_anticomm (b.1 - θ.1) (x.1 - θ.1), det2_anticomm (b.1 - θ.1) (y.1 - θ.1), abs_neg,
      abs_neg]
    field_simp [(diskPt_sub_circlePt_norm_pos b θ).ne', (diskPt_sub_circlePt_norm_pos x θ).ne',
      (diskPt_sub_circlePt_norm_pos y θ).ne']
  have hnb : ∀ z : DiskPt, z.1 ∈ P.carrier → 1 - ρ_P ≤ ‖z.1 - θ.1‖ ∧ ‖z.1 - θ.1‖ ≤ 2 := fun z hz ↦
    ⟨by have h1 := norm_sub_norm_le θ.1 z.1; have h2 : ‖z.1‖ ≤ ρ_P := hzmax_max (subset_closure hz)
        rw [norm_sub_rev, circlePt_norm] at h1; linarith,
      (norm_sub_le _ _).trans (by linarith [mem_ball_zero_iff.mp z.2, circlePt_norm θ])⟩
  obtain ⟨hnx1, hnx2⟩ := hnb x hx; obtain ⟨hny1, hny2⟩ := hnb y hy
  have hx_hpos := hn_pos x hx; have hy_hpos := hn_pos y hy
  have hXL_pos : 0 < inner ℝ (θ.1 - u.1) e - L := by linarith
  have hX_pos : 0 < inner ℝ (θ.1 - u.1) e := by linarith
  have hsin_bounds : R⁻¹ ≤ Real.sin (ax / 2) / Real.sin (ay / 2) ∧
      Real.sin (ax / 2) / Real.sin (ay / 2) ≤ R := by
    by_cases hH : 0 ≤ inner ℝ (θ.1 - u.1) n_in
    · rw [hsin_ratio v (hbot_pos hH), det2_side_v huv hn_norm hn_orth,
        det2_side_v huv hn_norm hn_orth, abs_mul, abs_mul, hε_abs, one_mul, one_mul,
        abs_of_nonneg (add_nonneg (mul_nonneg hx_hpos.le hXL_pos.le)
          (mul_nonneg hH (by linarith [hxs.2]))),
        abs_of_nonneg (add_nonneg (mul_nonneg hy_hpos.le hXL_pos.le)
          (mul_nonneg hH (by linarith [hys.2]))), ← hsame]
      exact ratio_comb_bounds hδ hL h1ρ (mul_pos hx_hpos hXL_pos) hH
        (by linarith [hxs.2]) (by linarith [hxs.1]) (by linarith [hys.2]) (by linarith [hys.1])
        hnx1 hnx2 hny1 hny2
    · push Not at hH
      have hH' : 0 ≤ -inner ℝ (θ.1 - u.1) n_in := by linarith
      rw [hsin_ratio u (hbot_neg hH), det2_side_u huv hn_norm hn_orth,
        det2_side_u huv hn_norm hn_orth, abs_mul, abs_mul, hε_abs, one_mul, one_mul,
        abs_of_nonneg (add_nonneg (mul_nonneg hx_hpos.le hX_pos.le)
          (mul_nonneg hH' (by linarith [hxs.1]))),
        abs_of_nonneg (add_nonneg (mul_nonneg hy_hpos.le hX_pos.le)
          (mul_nonneg hH' (by linarith [hys.1]))), ← hsame]
      exact ratio_comb_bounds hδ hL h1ρ (mul_pos hx_hpos hX_pos) hH'
        hxs.1 (by linarith [hxs.2]) hys.1 (by linarith [hys.2]) hnx1 hnx2 hny1 hny2
  have hbot_bound := abs_log_div_le_of_le_pi (hbot_pos_arc x hx) (hbot_pos_arc y hy)
    hax_le hay_le (le_max_left _ _) hsin_bounds.1 hsin_bounds.2
  have hdecouple := thetaPseudoDist_le_add_abs_log P θ hx hy
  rcases hbot_top with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hdecouple.trans (add_le_add hbot_bound htop_bound)
  · rw [add_comm] at hdecouple; exact hdecouple.trans (add_le_add hbot_bound htop_bound)

private lemma side_swap_coords {u v : DiskPt} (huv : u ≠ v) {n_in : ℂ}
    (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0) {θ_pos θ_neg : CirclePt} {R_pos R_neg : ℝ}
    (hθ_pos : θ_pos.1 = u.1 + R_pos • sideUnitDir u v)
    (hθ_neg : θ_neg.1 = u.1 - R_neg • sideUnitDir u v) :
    inner ℝ (sideUnitDir v u) n_in = 0 ∧
    (∀ z : ℂ, inner ℝ (z - v.1) n_in = inner ℝ (z - u.1) n_in) ∧
    (∀ z : ℂ, inner ℝ (z - v.1) (sideUnitDir v u) =
      ‖v.1 - u.1‖ - inner ℝ (z - u.1) (sideUnitDir u v)) ∧
    θ_neg.1 = v.1 + (R_neg + ‖v.1 - u.1‖) • sideUnitDir v u ∧
    θ_pos.1 = v.1 - (R_pos - ‖v.1 - u.1‖) • sideUnitDir v u := by
  have he : ‖sideUnitDir u v‖ = 1 := norm_sideUnitDir huv
  have hve := sub_eq_norm_smul_sideUnitDir huv
  have hv_eq : v.1 = u.1 + ‖v.1 - u.1‖ • sideUnitDir u v := by rw [← hve]; abel
  refine ⟨by rw [sideUnitDir_symm u v, inner_neg_left, hn_orth, neg_zero], fun z ↦ ?_, fun z ↦ ?_,
    by rw [sideUnitDir_symm u v, hθ_neg]; conv_rhs => lhs; rw [hv_eq]
       module,
    by rw [sideUnitDir_symm u v, hθ_pos]; conv_rhs => lhs; rw [hv_eq]
       module⟩
  · rw [show z - v.1 = (z - u.1) - ‖v.1 - u.1‖ • sideUnitDir u v by rw [← hve]; abel,
      inner_sub_left, real_inner_smul_left, hn_orth, mul_zero, sub_zero]
  · rw [sideUnitDir_symm u v,
      show z - v.1 = (z - u.1) - ‖v.1 - u.1‖ • sideUnitDir u v by rw [← hve]; abel,
      inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one]; ring

/-- Uniform directional bound along matching-height sequences: if $x_n, y_n \in P$ share the same
positive height $h(x_n) = h(y_n) \to 0$ above a side $[u, v]$ of $P$ and their longitudinal
coordinates stay inside $[\delta, \|v - u\| - \delta]$, then there exists $M \ge 0$ such that
$d_\theta(x_n, y_n) \le M$ for all $\theta \in \partial\mathbb{D}^2$ and all $n \in \mathbb{N}$. -/
theorem exists_bound_thetaPseudoDist_same_height
    (P : ConvexPolygonInDisk euclideanCurveSystem) (i : Fin P.numSides)
    {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {n_in : ℂ} (hn_norm : ‖n_in‖ = 1) (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0)
    (hn_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u.1) n_in)
    {δ : ℝ} (hδ : 0 < δ) {x y : ℕ → DiskPt}
    (hx_mem : ∀ n, (x n).1 ∈ P.carrier) (hy_mem : ∀ n, (y n).1 ∈ P.carrier)
    (h_same : ∀ n, inner ℝ ((x n).1 - u.1) n_in = inner ℝ ((y n).1 - u.1) n_in)
    (h_tendsto : Tendsto (fun n ↦ inner ℝ ((x n).1 - u.1) n_in) atTop (𝓝 0))
    (hx_s : ∀ n, inner ℝ ((x n).1 - u.1) (sideUnitDir u v) ∈ Icc δ (‖v.1 - u.1‖ - δ))
    (hy_s : ∀ n, inner ℝ ((y n).1 - u.1) (sideUnitDir u v) ∈ Icc δ (‖v.1 - u.1‖ - δ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : CirclePt, ∀ n : ℕ, P.thetaPseudoDist θ (x n) (y n) ≤ M := by
  set e := sideUnitDir u v; set L := ‖v.1 - u.1‖
  have he : ‖e‖ = 1 := norm_sideUnitDir huv
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv.symm))
  have hu_tr : u.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ left_mem_segment ℝ u.1 v.1).2
  have hv_tr : v.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ right_mem_segment ℝ u.1 v.1).2
  obtain ⟨θ_pos, θ_neg, R_pos, R_neg, hR_pos, hR_neg, hend, hθ_pos, hθ_neg, _⟩ :=
    euclidean_chord_endpoints_coords (P.sideLine_represents i) huv hu_tr hv_tr
  obtain ⟨r_pos, hr_pos, h_pos, hh_pos, M_pos, hM_pos0, hbound_pos⟩ :=
    near_endpoint_thetaPseudoDist_bound P i huv hface hn_norm hn_orth hn_pos
      hR_pos hR_neg hend hθ_pos hθ_neg hδ
  obtain ⟨hn_orth_sw, hn_inner_eq, hs_sw, hθ_neg_sw, hθ_pos_sw⟩ :=
    side_swap_coords huv hn_orth hθ_pos hθ_neg
  obtain ⟨r_neg, hr_neg, h_neg, hh_neg, M_neg, _, hbound_neg⟩ :=
    near_endpoint_thetaPseudoDist_bound P i huv.symm (by rw [hface, segment_symm]) hn_norm
      hn_orth_sw (fun z hz ↦ by rw [hn_inner_eq]; exact hn_pos z hz)
      (by rw [norm_sub_rev]; linarith) (by linarith) (by rw [hend, pair_comm])
      hθ_neg_sw hθ_pos_sw hδ
  let K_θ : Set CirclePt := {θ : CirclePt | r_pos ≤ dist θ θ_pos ∧ r_neg ≤ dist θ θ_neg}
  have hsegδ_mem : ∀ t : Icc δ (L - δ), u.1 + (t : ℝ) • e ∈ openSegment ℝ u.1 v.1 := fun t ↦
    (mem_openSegment_coords huv).mpr ⟨(t : ℝ) / L,
      ⟨div_pos (by linarith [t.2.1]) hL, (div_lt_one hL).mpr (by linarith [t.2.2])⟩,
      by rw [div_mul_cancel₀ _ hL.ne']⟩
  let segδ : Icc δ (L - δ) → DiskPt := fun t ↦
    ⟨u.1 + (t : ℝ) • e, P.closure_subset_disk (hface.symm ▸ openSegment_subset_segment ℝ u.1 v.1
      (hsegδ_mem t)).1⟩
  let S_δ : Set DiskPt := range segδ
  have hS_δ : IsCompact S_δ := isCompact_range
    (Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.smul continuous_const)) _)
  let K : Set (CirclePt × DiskPt × DiskPt) := K_θ ×ˢ (S_δ ×ˢ S_δ)
  have hK : IsCompact K :=
    (((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))).isCompact).prod
      (hS_δ.prod hS_δ)
  let F : CirclePt × DiskPt × DiskPt → ℝ := fun p ↦ P.thetaPseudoDist p.1 p.2.1 p.2.2
  have hF_cont : ∀ p ∈ K, ContinuousAt F p := by
    rintro ⟨θ, _, _⟩ ⟨⟨h1, h2⟩, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩⟩
    have hθ_not : θ ∉ (P.sideLine i).endpoints := by
      rw [hend]; rintro (rfl | rfl) <;> simp at h1 h2 <;> linarith
    exact continuousAt_thetaPseudoDist_of_mem_openSegment P i huv hface hθ_not
      (hsegδ_mem t₁) (hsegδ_mem t₂)
  obtain ⟨M_out, _, hF_lt⟩ : ∃ M_out ≥ 0, ∀ p ∈ K, F p < M_out := by
    by_cases hKne : K.Nonempty
    · obtain ⟨p₀, _, hp₀⟩ :=
        hK.exists_isMaxOn hKne (fun p hp ↦ (hF_cont p hp).continuousWithinAt)
      exact ⟨max 0 (F p₀) + 1, by linarith [le_max_left 0 (F p₀)],
        fun p hp ↦ lt_of_le_of_lt ((hp₀ hp).trans (le_max_right 0 (F p₀))) (lt_add_one _)⟩
    · exact ⟨1, zero_le_one, fun p hp ↦ absurd ⟨p, hp⟩ hKne⟩
  obtain ⟨h_out, hh_out, hbound_out⟩ :=
    exists_radius_of_compact_continuousAt hK (U := Iio M_out) isOpen_Iio hF_cont hF_lt
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_tendsto) (min h_pos (min h_neg h_out))
    (lt_min hh_pos (lt_min hh_neg hh_out))
  have htail : ∀ θ : CirclePt, ∀ n ≥ N,
      P.thetaPseudoDist θ (x n) (y n) ≤ max M_pos (max M_neg M_out) := fun θ n hn ↦ by
    have hhn : inner ℝ ((x n).1 - u.1) n_in < min h_pos (min h_neg h_out) := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hn_pos _ (hx_mem n))] at h
    by_cases h1 : dist θ θ_pos < r_pos
    · exact (hbound_pos θ h1 (x n) (y n) (hx_mem n) (hy_mem n) (h_same n)
        (lt_of_lt_of_le hhn (min_le_left _ _)) (hx_s n) (hy_s n)).trans (le_max_left _ _)
    · by_cases h2 : dist θ θ_neg < r_neg
      · exact (hbound_neg θ h2 (x n) (y n) (hx_mem n) (hy_mem n)
          (by rw [hn_inner_eq, hn_inner_eq]; exact h_same n)
          (by
            rw [hn_inner_eq]
            exact lt_of_lt_of_le hhn ((min_le_right _ _).trans (min_le_left _ _)))
          (by rw [hs_sw, norm_sub_rev]; exact ⟨by linarith [(hx_s n).2], by linarith [(hx_s n).1]⟩)
          (by
            rw [hs_sw, norm_sub_rev]
            exact ⟨by linarith [(hy_s n).2], by linarith [(hy_s n).1]⟩)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · push Not at h1 h2
        let tx : Icc δ (L - δ) := ⟨inner ℝ ((x n).1 - u.1) e, hx_s n⟩
        let ty : Icc δ (L - δ) := ⟨inner ℝ ((y n).1 - u.1) e, hy_s n⟩
        have hdp : dist (θ, x n, y n) (θ, segδ tx, segδ ty) < h_out := by
          rw [Prod.dist_eq, Prod.dist_eq, dist_self,
            dist_foot_eq he hn_norm hn_orth (hn_pos _ (hx_mem n)).le (w := segδ tx) rfl,
            dist_foot_eq he hn_norm hn_orth (hn_pos _ (hy_mem n)).le (w := segδ ty) rfl,
            ← h_same n, max_self, max_eq_right (hn_pos _ (hx_mem n)).le]
          exact lt_of_lt_of_le hhn ((min_le_right _ _).trans (min_le_right _ _))
        exact (hbound_out (θ, segδ tx, segδ ty) ⟨⟨h1, h2⟩, ⟨tx, rfl⟩, ⟨ty, rfl⟩⟩ (θ, x n, y n)
          hdp).le.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hinit_each : ∀ n : ℕ, ∃ Mn : ℝ, ∀ θ : CirclePt, P.thetaPseudoDist θ (x n) (y n) ≤ Mn :=
    fun n ↦ by
      have hc : Continuous (fun θ : CirclePt ↦ P.thetaPseudoDist θ (x n) (y n)) :=
        P.continuous_thetaPseudoDist.comp (continuous_id.prodMk
          (continuous_const.prodMk continuous_const) : Continuous (fun θ : CirclePt ↦
            (θ, (⟨(x n).1, hx_mem n⟩ : P.carrier), (⟨(y n).1, hy_mem n⟩ : P.carrier))))
      obtain ⟨θ₀, _, hθ₀⟩ := isCompact_univ.exists_isMaxOn ⟨θ_pos, mem_univ _⟩ hc.continuousOn
      exact ⟨P.thetaPseudoDist θ₀ (x n) (y n), fun θ ↦ hθ₀ (mem_univ θ)⟩
  choose Mn hMn using hinit_each
  refine ⟨max (max M_pos (max M_neg M_out))
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one Mn),
    le_trans hM_pos0 ((le_max_left _ _).trans (le_max_left _ _)), fun θ n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (htail θ n hn).trans (le_max_left _ _)
  · exact (hMn n θ).trans ((Finset.le_sup' Mn
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt (not_le.mp hn)))).trans (le_max_right _ _))

/-! ### 5. Claim `\ref{sequence}` and Same-Limit Vanishing -/

/-- Boundedness of `polyDist` along any two matching-height sequences approaching the interior
of a polygon side. -/
theorem polyDist_bounded_of_same_height
    (P : ConvexPolygonInDisk euclideanCurveSystem) (W : WeightedBoundarySet P)
    (i : Fin P.numSides) {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {n_in : ℂ} (hn_norm : ‖n_in‖ = 1) (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0)
    (hn_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u.1) n_in)
    {δ : ℝ} (hδ : 0 < δ) {x y : ℕ → PolyPoint P W}
    (h_same : ∀ n, inner ℝ ((x n).val - u.1) n_in = inner ℝ ((y n).val - u.1) n_in)
    (h_tendsto : Tendsto (fun n ↦ inner ℝ ((x n).val - u.1) n_in) atTop (𝓝 0))
    (hx_s : ∀ n, inner ℝ ((x n).val - u.1) (sideUnitDir u v) ∈ Icc δ (‖v.1 - u.1‖ - δ))
    (hy_s : ∀ n, inner ℝ ((y n).val - u.1) (sideUnitDir u v) ∈ Icc δ (‖v.1 - u.1‖ - δ)) :
    ∃ C : ℝ, ∀ n : ℕ, dist (x n) (y n) ≤ C := by
  obtain ⟨M, _, hM⟩ := exists_bound_thetaPseudoDist_same_height P i huv hface
    hn_norm hn_orth hn_pos hδ (x := fun n ↦ (x n).toDiskPt) (y := fun n ↦ (y n).toDiskPt)
    (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using (x n).mem)
    (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using (y n).mem)
    (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using h_same n)
    (by simpa only [PolyPoint.toDiskPt_val] using h_tendsto)
    (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using hx_s n)
    (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using hy_s n)
  refine ⟨(∑' k, W.weight k) * M, fun n ↦ ?_⟩
  rw [dist_polyPoint_eq, polyDist_def, ← tsum_mul_right]
  exact (summable_polyDistTerm (x n) (y n)).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (hM (W.theta k) n) (W.weight_pos k).le)
    (W.summable_weight.mul_right M)

private lemma openSegment_coords_mem {u v : DiskPt} (huv : u ≠ v) {n_in : ℂ}
    (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0) {z : DiskPt}
    (hz : z.1 ∈ openSegment ℝ u.1 v.1) :
    inner ℝ (z.1 - u.1) n_in = 0 ∧ 0 < inner ℝ (z.1 - u.1) (sideUnitDir u v) ∧
      inner ℝ (z.1 - u.1) (sideUnitDir u v) < ‖v.1 - u.1‖ := by
  obtain ⟨t, ht, hzt⟩ := (mem_openSegment_coords huv).mp hz
  have hL : 0 < ‖v.1 - u.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv.symm))
  rw [hzt, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_left, hn_orth, mul_zero,
    real_inner_self_eq_norm_sq, norm_sideUnitDir huv, one_pow, mul_one]
  exact ⟨rfl, mul_pos ht.1 hL, by nlinarith [ht.2]⟩

private lemma exists_shift_Icc_of_tendsto_openSegment {u v : DiskPt} (huv : u ≠ v) {n_in : ℂ}
    (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0) {x y : ℕ → ℂ} {x_inf y_inf : DiskPt}
    (hx_inf : x_inf.1 ∈ openSegment ℝ u.1 v.1) (hy_inf : y_inf.1 ∈ openSegment ℝ u.1 v.1)
    (hx_lim : Tendsto x atTop (𝓝 x_inf.1)) (hy_lim : Tendsto y atTop (𝓝 y_inf.1)) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      Tendsto (fun n ↦ inner ℝ (x (n + N) - u.1) n_in) atTop (𝓝 0) ∧
      (∀ n, inner ℝ (x (n + N) - u.1) (sideUnitDir u v) ∈ Icc δ (‖v.1 - u.1‖ - δ)) ∧
      (∀ n, inner ℝ (y (n + N) - u.1) (sideUnitDir u v) ∈ Icc δ (‖v.1 - u.1‖ - δ)) := by
  set e := sideUnitDir u v; set L := ‖v.1 - u.1‖
  obtain ⟨hx_h0, hx_s0, hx_sL⟩ := openSegment_coords_mem huv hn_orth hx_inf
  obtain ⟨_, hy_s0, hy_sL⟩ := openSegment_coords_mem huv hn_orth hy_inf
  set sx := inner ℝ (x_inf.1 - u.1) e; set sy := inner ℝ (y_inf.1 - u.1) e
  let δ : ℝ := min (min (sx / 2) ((L - sx) / 2)) (min (sy / 2) ((L - sy) / 2))
  have hδ : 0 < δ :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  have hs_cont : Continuous (fun z : ℂ ↦ inner ℝ (z - u.1) e) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hev : ∀ {w : ℕ → ℂ} {w_inf : ℂ}, Tendsto w atTop (𝓝 w_inf) →
      δ < inner ℝ (w_inf - u.1) e → inner ℝ (w_inf - u.1) e < L - δ →
      ∀ᶠ n in atTop, inner ℝ (w n - u.1) e ∈ Icc δ (L - δ) := fun hw h1 h2 ↦
    ((hs_cont.continuousAt.tendsto.comp hw).eventually (Ioo_mem_nhds h1 h2)).mono
      fun _ h ↦ ⟨h.1.le, h.2.le⟩
  have hxs_ev := hev hx_lim (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
    (by linarith)) (by linarith [((min_le_left _ _).trans (min_le_right _ _) : δ ≤ (L - sx) / 2)])
  have hys_ev := hev hy_lim (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith)) (by linarith [((min_le_right _ _).trans (min_le_right _ _) : δ ≤ (L - sy) / 2)])
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hxs_ev.and hys_ev)
  refine ⟨δ, N, hδ, ?_, fun n ↦ (hN (n + N) (Nat.le_add_left N n)).1,
    fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2⟩
  rw [← hx_h0]
  exact (((continuous_id.sub continuous_const).inner continuous_const).continuousAt.tendsto.comp
    hx_lim).comp (tendsto_add_atTop_nat N)

/-- Claim `\ref{sequence}`: if $x_n \to x_\infty$ and $y_n \to y_\infty$ in $P$ with
$x_\infty, y_\infty$ in the open side segment $(u, v)$ and $y_n - x_n$ parallel to $v - u$ for
every $n$, then the metric distances $d(x_n, y_n)$ are uniformly bounded. -/
theorem parallel_rays_polyDist_bounded
    (P : ConvexPolygonInDisk euclideanCurveSystem) (W : WeightedBoundarySet P)
    (i : Fin P.numSides) {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {x y : ℕ → PolyPoint P W} {x_inf y_inf : DiskPt}
    (hx_inf : x_inf.1 ∈ openSegment ℝ u.1 v.1) (hy_inf : y_inf.1 ∈ openSegment ℝ u.1 v.1)
    (hx_lim : Tendsto (fun n ↦ (x n).val) atTop (𝓝 x_inf.1))
    (hy_lim : Tendsto (fun n ↦ (y n).val) atTop (𝓝 y_inf.1))
    (hpar : ∀ n, ∃ t : ℝ, (y n).val - (x n).val = t • (v.1 - u.1)) :
    ∃ C : ℝ, ∀ n : ℕ, dist (x n) (y n) ≤ C := by
  obtain ⟨n_in, hn_norm, hn_orth, hn_pos⟩ := exists_inward_unit_normal P i huv hface
  have hL : 0 < ‖v.1 - u.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv.symm))
  have hve : v.1 - u.1 = ‖v.1 - u.1‖ • sideUnitDir u v := by
    rw [sideUnitDir_def, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have h_same : ∀ n, inner ℝ ((x n).val - u.1) n_in = inner ℝ ((y n).val - u.1) n_in := fun n ↦ by
    obtain ⟨t, ht⟩ := hpar n
    have hdiff : inner ℝ ((y n).val - (x n).val) n_in = 0 := by
      rw [ht, hve, smul_smul, real_inner_smul_left, hn_orth, mul_zero]
    rw [show (y n).val - (x n).val = ((y n).val - u.1) - ((x n).val - u.1) by abel,
      inner_sub_left] at hdiff; linarith
  obtain ⟨δ, N, hδ, hh_tend, hxs, hys⟩ :=
    exists_shift_Icc_of_tendsto_openSegment huv hn_orth hx_inf hy_inf hx_lim hy_lim
  obtain ⟨C₀, hC₀⟩ := polyDist_bounded_of_same_height P W i huv hface hn_norm hn_orth hn_pos hδ
    (x := fun n ↦ x (n + N)) (y := fun n ↦ y (n + N)) (fun n ↦ h_same (n + N)) hh_tend hxs hys
  refine ⟨max C₀ ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun n ↦ dist (x n) (y n))), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (hC₀ k).trans (le_max_left _ _)
  · exact (Finset.le_sup' (fun k ↦ dist (x k) (y k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt (not_le.mp hn)))).trans (le_max_right _ _)

/-- Boundedness formulation of Claim `\ref{sequence}` in terms of `Bornology.IsBounded`. -/
theorem isBounded_parallel_rays_polyDist
    (P : ConvexPolygonInDisk euclideanCurveSystem) (W : WeightedBoundarySet P)
    (i : Fin P.numSides) {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {x y : ℕ → PolyPoint P W} {x_inf y_inf : DiskPt}
    (hx_inf : x_inf.1 ∈ openSegment ℝ u.1 v.1) (hy_inf : y_inf.1 ∈ openSegment ℝ u.1 v.1)
    (hx_lim : Tendsto (fun n ↦ (x n).val) atTop (𝓝 x_inf.1))
    (hy_lim : Tendsto (fun n ↦ (y n).val) atTop (𝓝 y_inf.1))
    (hpar : ∀ n, ∃ t : ℝ, (y n).val - (x n).val = t • (v.1 - u.1)) :
    Bornology.IsBounded (range fun n ↦ dist (x n) (y n)) := by
  obtain ⟨C, hC⟩ :=
    parallel_rays_polyDist_bounded P W i huv hface hx_inf hy_inf hx_lim hy_lim hpar
  refine Metric.isBounded_iff.mpr ⟨max C 0, ?_⟩
  rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [dist_nonneg (x := x n) (y := y n), hC m, le_max_left C 0],
    by linarith [dist_nonneg (x := x m) (y := y m), hC n, le_max_left C 0]⟩

private lemma tendsto_thetaPseudoDist_zero_at_endpoint
    (P : ConvexPolygonInDisk euclideanCurveSystem) (i : Fin P.numSides)
    {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {n_in : ℂ} (hn_norm : ‖n_in‖ = 1) (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0)
    (hn_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u.1) n_in)
    {θ_pos θ_neg : CirclePt} {R_pos R_neg : ℝ}
    (hR_pos : ‖v.1 - u.1‖ < R_pos) (hR_neg : 0 < R_neg)
    (hend : (P.sideLine i).endpoints = {θ_pos, θ_neg})
    (hθ_pos : θ_pos.1 = u.1 + R_pos • sideUnitDir u v)
    (hθ_neg : θ_neg.1 = u.1 - R_neg • sideUnitDir u v)
    {x y : ℕ → DiskPt} {x_inf : DiskPt}
    (hx_mem : ∀ n, (x n).1 ∈ P.carrier) (hy_mem : ∀ n, (y n).1 ∈ P.carrier)
    (hx_inf : x_inf.1 ∈ openSegment ℝ u.1 v.1)
    (h_same : ∀ n, inner ℝ ((x n).1 - u.1) n_in = inner ℝ ((y n).1 - u.1) n_in)
    (hx_lim : Tendsto (fun n ↦ (x n).1) atTop (𝓝 x_inf.1))
    (hy_lim : Tendsto (fun n ↦ (y n).1) atTop (𝓝 x_inf.1)) :
    Tendsto (fun n ↦ P.thetaPseudoDist θ_pos (x n) (y n)) atTop (𝓝 0) := by
  set e := sideUnitDir u v
  have he : ‖e‖ = 1 := norm_sideUnitDir huv
  have hε_abs : |det2 e n_in| = 1 := by
    rcases (orth_decomp he hn_norm hn_orth).2.1 with h | h <;> rw [h] <;> norm_num
  obtain ⟨w_bot, w_top, _, _, hθ_ne, hbot_top, _, _, hbot_eq, htop_ne, hproj_seg, _⟩ :=
    near_endpoint_support_setup P i huv hface hn_norm hn_orth hn_pos hR_pos hR_neg
      hend hθ_pos hθ_neg
  have hproj_lim : ∀ z : ℕ → DiskPt, Tendsto (fun n ↦ (z n).1) atTop (𝓝 x_inf.1) →
      Tendsto (fun n ↦ euclideanCurveSystem.projPt (z n) θ_pos) atTop (𝓝 θ_neg) := fun z hz ↦ by
    have h1 := ((continuous_projFrom euclideanCurveSystem θ_pos).continuousAt.tendsto.comp
      (tendsto_subtype_rng.mpr hz)).congr (fun n ↦ projFrom_apply euclideanCurveSystem θ_pos (z n))
    rwa [projFrom_apply, hproj_seg x_inf (openSegment_subset_segment ℝ u.1 v.1 hx_inf)] at h1
  have hproj_x := hproj_lim x hx_lim; have hproj_y := hproj_lim y hy_lim
  set c_top : ℝ := arcLenAvoiding (w_top θ_pos) θ_neg θ_pos
  have hc_top_pos : 0 < c_top := arcLenAvoiding_pos htop_ne θ_pos
  have htop_ne_self : w_top θ_pos ≠ θ_pos := by
    rcases hbot_top with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact P.supportLeft_ne_self θ_pos
    · exact P.supportRight_ne_self θ_pos
  have htop_cont : ContinuousAt (fun q : CirclePt ↦ arcLenAvoiding (w_top θ_pos) q θ_pos) θ_neg :=
    ContinuousAt.comp (g := fun p : CirclePt × CirclePt × CirclePt ↦ arcLenAvoiding p.1 p.2.1 p.2.2)
      (f := fun q ↦ (w_top θ_pos, q, θ_pos))
      (continuousAt_arcLenAvoiding htop_ne htop_ne_self.symm hθ_ne)
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
  have htop_log : Tendsto (fun n ↦ |Real.log (arcLenAvoiding (w_top θ_pos)
      (euclideanCurveSystem.projPt (x n) θ_pos) θ_pos /
      arcLenAvoiding (w_top θ_pos) (euclideanCurveSystem.projPt (y n) θ_pos) θ_pos)|)
      atTop (𝓝 0) := by
    have hdiv := (htop_cont.tendsto.comp hproj_x).div
      (htop_cont.tendsto.comp hproj_y) hc_top_pos.ne'
    rw [div_self hc_top_pos.ne'] at hdiv
    simpa [Function.comp_def, Real.log_one, abs_zero] using
      (Real.continuousAt_log one_ne_zero).abs.tendsto.comp hdiv
  let ax : ℕ → ℝ := fun n ↦
    arcLenAvoiding (w_bot θ_pos) (euclideanCurveSystem.projPt (x n) θ_pos) θ_pos
  let ay : ℕ → ℝ := fun n ↦
    arcLenAvoiding (w_bot θ_pos) (euclideanCurveSystem.projPt (y n) θ_pos) θ_pos
  have hbot_pos_arc : ∀ z : DiskPt, z.1 ∈ P.carrier →
      0 < arcLenAvoiding (w_bot θ_pos) (euclideanCurveSystem.projPt z θ_pos) θ_pos := fun z hz ↦ by
    have hc := ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp
      (P.strictCyclicOrder4_support_projPt θ_pos hz).rotate).2.1
    rcases hbot_top with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact arcLenAvoiding_pos (openCwArc.ne_left hc).symm θ_pos
    · exact arcLenAvoiding_pos (openCwArc.ne_right hc).symm θ_pos
  have hax_pos : ∀ n, 0 < ax n := fun n ↦ hbot_pos_arc (x n) (hx_mem n)
  have hay_pos : ∀ n, 0 < ay n := fun n ↦ hbot_pos_arc (y n) (hy_mem n)
  have hcw_cont : ContinuousAt (fun q : CirclePt ↦ cwArcLen θ_pos q) θ_neg :=
    ContinuousAt.comp (g := fun p : CirclePt × CirclePt ↦ cwArcLen p.1 p.2)
      (f := fun q ↦ (θ_pos, q)) (continuousAt_cwArcLen hθ_ne)
      (continuous_const.prodMk continuous_id).continuousAt
  have hhalf_zero : ∀ z : ℕ → DiskPt,
      Tendsto (fun n ↦ euclideanCurveSystem.projPt (z n) θ_pos) atTop (𝓝 θ_neg) →
      Tendsto (fun n ↦ arcLenAvoiding (w_bot θ_pos)
        (euclideanCurveSystem.projPt (z n) θ_pos) θ_pos / 2) atTop (𝓝 0) := fun z hz ↦ by
    have h1 := ((tendsto_const_nhds (x := cwArcLen θ_pos θ_neg)).sub
      (hcw_cont.tendsto.comp hz)).abs.div_const 2
    simp only [sub_self, abs_zero, zero_div] at h1
    refine h1.congr fun n ↦ ?_
    rw [Function.comp_apply, hbot_eq, arcLenAvoiding_eq_abs_sub_cwArcLen hθ_ne.symm
      (euclideanCurveSystem.projPt_ne_self (z n) θ_pos)]
  have hax_zero := hhalf_zero x hproj_x; have hay_zero := hhalf_zero y hproj_y
  have hθ_X : inner ℝ (θ_pos.1 - u.1) e = R_pos := by
    rw [hθ_pos, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one]
  have hθ_H : inner ℝ (θ_pos.1 - u.1) n_in = 0 := by
    rw [hθ_pos, add_sub_cancel_left, real_inner_smul_left, hn_orth, mul_zero]
  have hsin_rat_one : Tendsto (fun n ↦ Real.sin (ax n / 2) / Real.sin (ay n / 2)) atTop (𝓝 1) := by
    have hne := (diskPt_sub_circlePt_norm_pos x_inf θ_pos).ne'
    have h1 := ((hy_lim.sub_const θ_pos.1).norm).div ((hx_lim.sub_const θ_pos.1).norm) hne
    rw [div_self hne] at h1
    refine h1.congr fun n ↦ (Eq.symm ?_)
    dsimp only [ax, ay]
    rw [hbot_eq, ← hproj_seg v (right_mem_segment ℝ u.1 v.1),
      sin_half_arcLenAvoiding_projPt, sin_half_arcLenAvoiding_projPt,
      det2_anticomm (v.1 - θ_pos.1) ((x n).1 - θ_pos.1),
      det2_anticomm (v.1 - θ_pos.1) ((y n).1 - θ_pos.1), abs_neg, abs_neg,
      det2_side_v huv hn_norm hn_orth, det2_side_v huv hn_norm hn_orth, hθ_X, hθ_H,
      zero_mul, add_zero, zero_mul, add_zero, ← h_same n, abs_mul, hε_abs, one_mul]
    have hdet_ne : |inner ℝ ((x n).1 - u.1) n_in * (R_pos - ‖v.1 - u.1‖)| ≠ 0 :=
      (abs_pos.mpr (mul_pos (hn_pos _ (hx_mem n)) (by linarith)).ne').ne'
    simp only [Pi.div_apply]
    field_simp [hdet_ne, (diskPt_sub_circlePt_norm_pos v θ_pos).ne',
      (diskPt_sub_circlePt_norm_pos (x n) θ_pos).ne',
      (diskPt_sub_circlePt_norm_pos (y n) θ_pos).ne']
  have hsinc_x := Real.tendsto_sin_div_nhdsNE_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hax_zero
      (Filter.Eventually.of_forall fun n ↦ (half_pos (hax_pos n)).ne'))
  have hsinc_y := Real.tendsto_sin_div_nhdsNE_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hay_zero
      (Filter.Eventually.of_forall fun n ↦ (half_pos (hay_pos n)).ne'))
  have hbot_rat : Tendsto (fun n ↦ ax n / ay n) atTop (𝓝 1) := by
    have h1 := (hsin_rat_one.mul hsinc_y).div hsinc_x one_ne_zero
    rw [mul_one, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hax_zero.eventually (Iio_mem_nhds Real.pi_pos),
      hay_zero.eventually (Iio_mem_nhds Real.pi_pos)] with n haxπ hayπ
    simp only [Pi.div_apply, Function.comp_apply]
    have hsx : Real.sin (ax n / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (half_pos (hax_pos n)) haxπ).ne'
    have hsy : Real.sin (ay n / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (half_pos (hay_pos n)) hayπ).ne'
    have hax_ne : ax n ≠ 0 := (hax_pos n).ne'
    have hay_ne : ay n ≠ 0 := (hay_pos n).ne'
    change Real.sin (ax n / 2) / Real.sin (ay n / 2) * (Real.sin (ay n / 2) / (ay n / 2)) /
      (Real.sin (ax n / 2) / (ax n / 2)) = ax n / ay n
    field_simp [hsx, hsy, hax_ne, hay_ne]
  have hbot_log : Tendsto (fun n ↦ |Real.log (ax n / ay n)|) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one, abs_zero] using
      (Real.continuousAt_log one_ne_zero).abs.tendsto.comp hbot_rat
  refine squeeze_zero (fun n ↦ P.thetaPseudoDist_nonneg θ_pos (x n) (y n)) (fun n ↦ ?_)
    (by simpa using hbot_log.add htop_log)
  have hdec := thetaPseudoDist_le_add_abs_log P θ_pos (hx_mem n) (hy_mem n)
  rcases hbot_top with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hdec
  · rwa [add_comm] at hdec

/-- Same-limit vanishing lemma: if $x_n, y_n \in P$ share the same height above a side $[u, v]$
and both converge to the same interior side point $x_\infty \in (u, v)$, then
$d(x_n, y_n) \to 0$. -/
theorem tendsto_polyDist_zero_of_same_height_same_limit
    (P : ConvexPolygonInDisk euclideanCurveSystem) (W : WeightedBoundarySet P)
    (i : Fin P.numSides) {u v : DiskPt} (huv : u ≠ v)
    (hface : closure P.carrier ∩ (P.sideLine i).diskTrace = segment ℝ u.1 v.1)
    {n_in : ℂ} (hn_norm : ‖n_in‖ = 1) (hn_orth : inner ℝ (sideUnitDir u v) n_in = 0)
    (hn_pos : ∀ z ∈ P.carrier, 0 < inner ℝ (z - u.1) n_in)
    {x y : ℕ → PolyPoint P W} {x_inf : DiskPt}
    (hx_inf : x_inf.1 ∈ openSegment ℝ u.1 v.1)
    (h_same : ∀ n, inner ℝ ((x n).val - u.1) n_in = inner ℝ ((y n).val - u.1) n_in)
    (hx_lim : Tendsto (fun n ↦ (x n).val) atTop (𝓝 x_inf.1))
    (hy_lim : Tendsto (fun n ↦ (y n).val) atTop (𝓝 x_inf.1)) :
    Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0) := by
  have hu_tr : u.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ left_mem_segment ℝ u.1 v.1).2
  have hv_tr : v.1 ∈ (P.sideLine i).diskTrace := (hface.symm ▸ right_mem_segment ℝ u.1 v.1).2
  obtain ⟨θ_pos, θ_neg, R_pos, R_neg, hR_pos, hR_neg, hend, hθ_pos, hθ_neg, _⟩ :=
    euclidean_chord_endpoints_coords (P.sideLine_represents i) huv hu_tr hv_tr
  obtain ⟨δ, N, hδ, hh_tend, hxs, hys⟩ :=
    exists_shift_Icc_of_tendsto_openSegment huv hn_orth hx_inf hx_inf hx_lim hy_lim
  obtain ⟨M, _, hM⟩ := exists_bound_thetaPseudoDist_same_height P i huv hface
    hn_norm hn_orth hn_pos hδ (x := fun n ↦ (x (n + N)).toDiskPt)
    (y := fun n ↦ (y (n + N)).toDiskPt)
    (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using (x (n + N)).mem)
    (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using (y (n + N)).mem)
    (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using h_same (n + N))
    (by simpa only [PolyPoint.toDiskPt_val] using hh_tend)
    (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using hxs n)
    (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using hys n)
  obtain ⟨hn_orth_sw, hn_inner_eq, _, hθ_neg_sw, hθ_pos_sw⟩ :=
    side_swap_coords huv hn_orth hθ_pos hθ_neg
  have hpt : ∀ k : ℕ, Tendsto (fun n ↦
      W.weight k * P.thetaPseudoDist (W.theta k) (x n).toDiskPt (y n).toDiskPt) atTop (𝓝 0) := by
    intro k
    have hdk : Tendsto (fun n ↦
        P.thetaPseudoDist (W.theta k) (x n).toDiskPt (y n).toDiskPt) atTop (𝓝 0) := by
      by_cases hk : W.theta k ∈ (P.sideLine i).endpoints
      · rw [hend] at hk
        rcases hk with rfl | rfl
        · exact tendsto_thetaPseudoDist_zero_at_endpoint P i huv hface hn_norm hn_orth hn_pos
            hR_pos hR_neg hend hθ_pos hθ_neg
            (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using (x n).mem)
            (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using (y n).mem) hx_inf
            (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using h_same n)
            (by simpa only [PolyPoint.toDiskPt_val] using hx_lim)
            (by simpa only [PolyPoint.toDiskPt_val] using hy_lim)
        · exact tendsto_thetaPseudoDist_zero_at_endpoint P i huv.symm (by rw [hface, segment_symm])
            hn_norm hn_orth_sw (fun z hz ↦ by rw [hn_inner_eq]; exact hn_pos z hz)
            (by rw [norm_sub_rev]; linarith) (by linarith) (by rw [hend, pair_comm])
            hθ_neg_sw hθ_pos_sw
            (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using (x n).mem)
            (fun n ↦ by simpa only [PolyPoint.toDiskPt_val] using (y n).mem)
            (by rw [openSegment_symm]; exact hx_inf)
            (fun n ↦ by simp only [PolyPoint.toDiskPt_val, hn_inner_eq]; exact h_same n)
            (by simpa only [PolyPoint.toDiskPt_val] using hx_lim)
            (by simpa only [PolyPoint.toDiskPt_val] using hy_lim)
      · have hcont :=
          continuousAt_thetaPseudoDist_of_mem_openSegment P i huv hface hk hx_inf hx_inf
        have hlim : Tendsto (fun n ↦ (W.theta k, (x n).toDiskPt, (y n).toDiskPt)) atTop
            (𝓝 (W.theta k, x_inf, x_inf)) :=
          tendsto_const_nhds.prodMk_nhds
            ((tendsto_subtype_rng.mpr
                (by simpa only [PolyPoint.toDiskPt_val] using hx_lim)).prodMk_nhds
              (tendsto_subtype_rng.mpr (by simpa only [PolyPoint.toDiskPt_val] using hy_lim)))
        simpa [Function.comp_def, P.thetaPseudoDist_self] using hcont.tendsto.comp hlim
    simpa [mul_zero] using tendsto_const_nhds.mul hdk
  have hdom : ∀ᶠ n in atTop, ∀ k : ℕ,
      ‖W.weight k * P.thetaPseudoDist (W.theta k) (x n).toDiskPt (y n).toDiskPt‖ ≤
        W.weight k * M :=
    eventually_atTop.mpr ⟨N, fun n hn k ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Real.norm_of_nonneg (mul_nonneg (W.weight_pos k).le (P.thetaPseudoDist_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_left (hM (W.theta k) m) (W.weight_pos k).le⟩
  have htsum := tendsto_tsum_of_dominated_convergence (W.summable_weight.mul_right M) hpt hdom
  rw [tsum_zero] at htsum
  exact htsum.congr fun n ↦ by rw [dist_polyPoint_eq, polyDist_def]

end Papers.arxiv_2311_05968

