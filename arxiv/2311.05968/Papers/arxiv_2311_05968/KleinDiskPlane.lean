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

public import Papers.arxiv_2311_05968.SurroundingPolygon

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2311_05968.HilbertBoundary

/-!
# Klein Hyperbolic Disk Instance of `GeodesicPlaneG123`

Constructs the Klein hyperbolic plane `(HilbertPoint unitDiskDomain, dist)` as a genuine
non-vacuity instance of `GeodesicPlaneG123` (Section 4 of `arXiv:2311.05968`), proving
properness, unique geodesicity, straightness, geodesic completeness, and equivalence of its
induced curve system with `euclideanCurveSystem`, under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

/-! ### 3. Non-Vacuity: The Klein Hyperbolic Plane on the Open Unit Disk -/

section KleinDiskNonVacuity

/-- The open unit disk `Disk2D` packaged as a `BoundedOpenConvexDomain`. -/
noncomputable def unitDiskDomain : BoundedOpenConvexDomain where
  carrier := Disk2D
  isOpen := Metric.isOpen_ball
  convex := convex_ball (0 : ℂ) 1
  isBounded := Metric.isBounded_ball
  nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩

@[simp]
theorem unitDiskDomain_carrier : unitDiskDomain.carrier = Disk2D := by rfl

/-- Every planar Hilbert geometry `(HilbertPoint U, dist)` on a bounded open convex domain is a
proper metric space. -/
theorem properSpace_hilbertPoint (U : BoundedOpenConvexDomain) : ProperSpace (HilbertPoint U) := by
  refine ⟨fun x r ↦ ?_⟩
  rw [isCompact_iff_isSeqCompact]
  intro y hy
  have hcl_cpt : IsCompact (closure U.carrier) := U.isBounded.isCompact_closure
  have hy_cl : ∀ n, (y n).val ∈ closure U.carrier := fun n ↦ subset_closure (y n).mem
  obtain ⟨p, hp_cl, φ, hφ_mono, hφ_lim⟩ := hcl_cpt.isSeqCompact hy_cl
  have hp_mem : p ∈ U.carrier := by
    by_contra hp_not
    have hp_fr : p ∈ frontier U.carrier := U.frontier_eq.symm ▸ ⟨hp_cl, hp_not⟩
    have hdiv := tendsto_hilbertDist_atTop_of_tendsto_frontier U x hp_fr hφ_lim
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hdiv (r + 1)).exists
    have hle : hilbertDist U x (y (φ N)) ≤ r := by
      have hmem := hy (φ N)
      rwa [Metric.mem_closedBall, dist_comm, dist_eq_hilbertDist] at hmem
    linarith
  let p' : HilbertPoint U := ⟨p, hp_mem⟩
  have hlim_H : Tendsto (y ∘ φ) atTop (𝓝 p') := by
    have hsub : Tendsto (fun n ↦ (⟨(y (φ n)).val, (y (φ n)).mem⟩ : ↥U.carrier)) atTop
        (𝓝 ⟨p, hp_mem⟩) :=
      tendsto_subtype_rng.mpr hφ_lim
    simpa [Function.comp_def, hilbertPointHomeomorph_symm_apply] using
      (hilbertPointHomeomorph U).symm.continuous.continuousAt.tendsto.comp hsub
  have hp'_mem : p' ∈ Metric.closedBall x r :=
    Metric.isClosed_closedBall.mem_of_tendsto hlim_H (Eventually.of_forall fun n ↦ hy (φ n))
  exact ⟨p', hp'_mem, φ, hφ_mono, hlim_H⟩

private lemma frontier_unitDiskDomain : frontier unitDiskDomain.carrier = Circle2D := by
  rw [unitDiskDomain_carrier, frontier_ball (0 : ℂ) one_ne_zero]

private lemma hilbertDist_strict_triangle_unitDisk {x y z : HilbertPoint unitDiskDomain}
    (hnc : ¬ Collinear ℝ ({x.val, y.val, z.val} : Set ℂ)) :
    dist x z < dist x y + dist y z := by
  have hxy : x ≠ y := fun h ↦ hnc (by rw [h]; simp [collinear_pair])
  have hyz : y ≠ z := fun h ↦ hnc (by rw [h]; simp [collinear_pair])
  have hxz : x ≠ z := fun h ↦ hnc (by rw [h]; simp [collinear_pair])
  set u₁ := tPos unitDiskDomain y x; set v₁ := tNeg unitDiskDomain y x
  set u₂ := tPos unitDiskDomain y z; set v₂ := tNeg unitDiskDomain y z
  set s₁ := tNeg unitDiskDomain x z; set s₂ := tPos unitDiskDomain x z - 1
  have hu₁ : 1 < u₁ := one_lt_tPos unitDiskDomain hxy.symm
  have hv₁ : 0 < v₁ := tNeg_pos unitDiskDomain hxy.symm
  have hu₂ : 1 < u₂ := one_lt_tPos unitDiskDomain hyz
  have hv₂ : 0 < v₂ := tNeg_pos unitDiskDomain hyz
  have hs₁ : 0 < s₁ := tNeg_pos unitDiskDomain hxz
  have hs₂ : 0 < s₂ := sub_pos.mpr (one_lt_tPos unitDiskDomain hxz)
  set sA : ℝ := (v₂ * (u₁ - 1)) / (u₁ + v₂)
  set sB : ℝ := (v₁ * (u₂ - 1)) / (u₂ + v₁)
  have hsA : 0 < sA := div_pos (mul_pos hv₂ (sub_pos.mpr hu₁)) (by linarith)
  have hsB : 0 < sB := div_pos (mul_pos hv₁ (sub_pos.mpr hu₂)) (by linarith)
  have hsA_lt : sA < s₁ := by
    have hsum : (1 + sA) / u₁ + sA / v₂ = 1 := by
      unfold sA; field_simp [show u₁ + v₂ ≠ 0 by linarith, show u₁ ≠ 0 by linarith, hv₂.ne']; ring
    have heq : z.val + (1 + sA) • (x.val - z.val) =
        ((1 + sA) / u₁) • frontierPos unitDiskDomain y x +
          (sA / v₂) • frontierNeg unitDiskDomain y z := by
      rw [frontierPos_def, frontierNeg_def]; dsimp only [u₁, v₂]
      rw [smul_add, smul_smul, div_mul_cancel₀ _ (show u₁ ≠ 0 by linarith),
        smul_sub (sA / tNeg unitDiskDomain y z), smul_smul, div_mul_cancel₀ _ hv₂.ne']
      calc z.val + (1 + sA) • (x.val - z.val)
          = (1 + sA) • x.val - sA • z.val := by module
        _ = (1 : ℝ) • y.val + (1 + sA) • (x.val - y.val) - sA • (z.val - y.val) := by module
        _ = ((1 + sA) / tPos unitDiskDomain y x + sA / tNeg unitDiskDomain y z) • y.val +
              (1 + sA) • (x.val - y.val) - sA • (z.val - y.val) := by
              rw [show (1 + sA) / tPos unitDiskDomain y x + sA / tNeg unitDiskDomain y z = 1 from
                hsum]
        _ = ((1 + sA) / tPos unitDiskDomain y x) • y.val + (1 + sA) • (x.val - y.val) +
              ((sA / tNeg unitDiskDomain y z) • y.val - sA • (z.val - y.val)) := by module
    let p₁ : CirclePt := ⟨frontierPos unitDiskDomain y x,
      frontier_unitDiskDomain ▸ frontierPos_mem_frontier unitDiskDomain hxy.symm⟩
    let p₂ : CirclePt := ⟨frontierNeg unitDiskDomain y z,
      frontier_unitDiskDomain ▸ frontierNeg_mem_frontier unitDiskDomain hyz⟩
    have hp12 : p₁ ≠ p₂ := by
      intro hp
      have hv : frontierPos unitDiskDomain y x = frontierNeg unitDiskDomain y z :=
        congrArg Subtype.val hp
      rw [frontierPos_def, frontierNeg_def] at hv
      have hsmul : u₁ • (x.val - y.val) = (-v₂) • (z.val - y.val) := by
        calc u₁ • (x.val - y.val)
            = y.val + u₁ • (x.val - y.val) - y.val := by module
          _ = y.val - v₂ • (z.val - y.val) - y.val := congrArg (· - y.val) hv
          _ = (-v₂) • (z.val - y.val) := by module
      apply hnc
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨y.val, z.val - y.val, fun w hw ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · refine ⟨-v₂ / u₁, ?_⟩
        rw [vadd_eq_add]
        have hx_sub : x.val - y.val = (-v₂ / u₁) • (z.val - y.val) := by
          rw [div_eq_inv_mul, mul_smul, ← hsmul, inv_smul_smul₀ (by linarith)]
        linear_combination hx_sub
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hmem_D : z.val + (1 + sA) • (x.val - z.val) ∈ unitDiskDomain.carrier := by
      rw [heq, show (1 + sA) / u₁ = 1 - sA / v₂ by linarith]
      have hα0 : 0 < sA / v₂ := div_pos hsA hv₂
      have hα1 : sA / v₂ < 1 := by
        have : 0 < (1 + sA) / u₁ := div_pos (by linarith) (by linarith)
        linarith
      have hsq : ‖(1 - sA / v₂) • p₁.1 + (sA / v₂) • p₂.1‖ ^ 2 < 1 := by
        rw [norm_sq_affineCombo_circlePt]
        have hne : 0 < ‖p₂.1 - p₁.1‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hp12.symm)))
        have hneg : (sA / v₂) * (sA / v₂ - 1) < 0 := mul_neg_of_pos_of_neg hα0 (sub_neg.mpr hα1)
        nlinarith
      rw [unitDiskDomain_carrier, mem_ball_zero_iff]
      nlinarith [norm_nonneg ((1 - sA / v₂) • p₁.1 + (sA / v₂) • p₂.1)]
    have hlt := (unitDiskDomain.mem_iff_lt_rayExitTime z.mem
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxz)) (by linarith)).mp hmem_D
    rw [← tPos_def, tPos_symm unitDiskDomain hxz] at hlt; linarith
  have hsB_le : sB ≤ s₂ := by
    have hsum : sB / v₁ + (1 + sB) / u₂ = 1 := by
      unfold sB; field_simp [show u₂ + v₁ ≠ 0 by linarith, show u₂ ≠ 0 by linarith, hv₁.ne']; ring
    have heq : x.val + (1 + sB) • (z.val - x.val) =
        (sB / v₁) • frontierNeg unitDiskDomain y x +
          ((1 + sB) / u₂) • frontierPos unitDiskDomain y z := by
      rw [frontierNeg_def, frontierPos_def]; dsimp only [v₁, u₂]
      rw [smul_sub (sB / tNeg unitDiskDomain y x), smul_smul, div_mul_cancel₀ _ hv₁.ne',
        smul_add, smul_smul, div_mul_cancel₀ _ (show u₂ ≠ 0 by linarith)]
      calc x.val + (1 + sB) • (z.val - x.val)
          = (1 + sB) • z.val - sB • x.val := by module
        _ = (1 : ℝ) • y.val - sB • (x.val - y.val) + (1 + sB) • (z.val - y.val) := by module
        _ = (sB / tNeg unitDiskDomain y x + (1 + sB) / tPos unitDiskDomain y z) • y.val -
              sB • (x.val - y.val) + (1 + sB) • (z.val - y.val) := by
              rw [show sB / tNeg unitDiskDomain y x + (1 + sB) / tPos unitDiskDomain y z = 1 from
                hsum]
        _ = (sB / tNeg unitDiskDomain y x) • y.val - sB • (x.val - y.val) +
              (((1 + sB) / tPos unitDiskDomain y z) • y.val + (1 + sB) • (z.val - y.val)) := by
              module
    have hmem_cl : x.val + (1 + sB) • (z.val - x.val) ∈ closure unitDiskDomain.carrier := by
      rw [heq]
      exact unitDiskDomain.convex.closure
        (frontier_subset_closure (frontierNeg_mem_frontier unitDiskDomain hxy.symm))
        (frontier_subset_closure (frontierPos_mem_frontier unitDiskDomain hyz))
        (div_nonneg hsB.le hv₁.le) (div_nonneg (by linarith) (by linarith)) hsum
    have hle := (unitDiskDomain.mem_closure_iff_le_rayExitTime x.mem
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxz.symm)) (by linarith)).mp hmem_cl
    rw [← tPos_def] at hle; linarith
  have hsA_ratio : (1 + sA) / sA = (u₁ * (1 + v₂)) / ((u₁ - 1) * v₂) := by
    unfold sA; field_simp [show u₁ + v₂ ≠ 0 by linarith, show u₁ - 1 ≠ 0 by linarith, hv₂.ne']; ring
  have hsB_ratio : (1 + sB) / sB = (u₂ * (1 + v₁)) / ((u₂ - 1) * v₁) := by
    unfold sB; field_simp [show u₂ + v₁ ≠ 0 by linarith, show u₂ - 1 ≠ 0 by linarith, hv₁.ne']; ring
  have h1 : (1 + s₁) / s₁ < (1 + sA) / sA := by rw [div_lt_div_iff₀ hs₁ hsA]; nlinarith
  have h2 : (1 + s₂) / s₂ ≤ (1 + sB) / sB := by rw [div_le_div_iff₀ hs₂ hsB]; nlinarith
  have hLHS : hilbertCrossRatio unitDiskDomain x z = ((1 + s₁) / s₁) * ((1 + s₂) / s₂) := by
    classical
    rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxz h))]
    dsimp only [s₁, s₂]
    field_simp [hs₁.ne', show tPos unitDiskDomain x z - 1 ≠ 0 by linarith]
    ring
  have hRHS : hilbertCrossRatio unitDiskDomain x y * hilbertCrossRatio unitDiskDomain y z =
      ((1 + sA) / sA) * ((1 + sB) / sB) := by
    classical
    rw [hilbertCrossRatio_symm unitDiskDomain x y, hilbertCrossRatio_def, hilbertCrossRatio_def,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy.symm h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hyz h)), hsA_ratio, hsB_ratio]
    dsimp only [u₁, v₁, u₂, v₂]
    field_simp [show tPos unitDiskDomain y x - 1 ≠ 0 by linarith, hv₂.ne',
      show tPos unitDiskDomain y z - 1 ≠ 0 by linarith, hv₁.ne']
  have hcr : hilbertCrossRatio unitDiskDomain x z <
      hilbertCrossRatio unitDiskDomain x y * hilbertCrossRatio unitDiskDomain y z := by
    rw [hLHS, hRHS]
    calc ((1 + s₁) / s₁) * ((1 + s₂) / s₂)
        < ((1 + sA) / sA) * ((1 + s₂) / s₂) :=
          mul_lt_mul_of_pos_right h1 (div_pos (by linarith) hs₂)
      _ ≤ ((1 + sA) / sA) * ((1 + sB) / sB) :=
          mul_le_mul_of_nonneg_left h2 (div_pos (by linarith) hsA).le
  rw [dist_eq_hilbertDist, dist_eq_hilbertDist, dist_eq_hilbertDist,
    hilbertDist_eq_half_log_crossRatio, hilbertDist_eq_half_log_crossRatio,
    hilbertDist_eq_half_log_crossRatio]
  have hlog := Real.log_lt_log (hilbertCrossRatio_pos unitDiskDomain x z) hcr
  rw [Real.log_mul (hilbertCrossRatio_pos unitDiskDomain x y).ne'
    (hilbertCrossRatio_pos unitDiskDomain y z).ne'] at hlog
  linarith

private noncomputable def kleinParam (t : ℝ) : ℝ := Real.exp (2 * t) / (1 + Real.exp (2 * t))

private lemma kleinParam_pos (t : ℝ) : 0 < kleinParam t := by
  unfold kleinParam; positivity

private lemma kleinParam_lt_one (t : ℝ) : kleinParam t < 1 := by
  unfold kleinParam; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (2 * t)]

private lemma one_sub_kleinParam (t : ℝ) : 1 - kleinParam t = 1 / (1 + Real.exp (2 * t)) := by
  unfold kleinParam; field_simp [show 1 + Real.exp (2 * t) ≠ 0 by positivity]; ring

private lemma kleinParam_strictMono : StrictMono kleinParam := by
  intro s t hst
  unfold kleinParam
  have hlt : Real.exp (2 * s) < Real.exp (2 * t) := Real.exp_lt_exp.mpr (by linarith)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma tendsto_kleinParam_atBot : Tendsto kleinParam atBot (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot zero_lt_two)
  have h := hexp.div (tendsto_const_nhds (x := (1 : ℝ)) |>.add hexp) (by norm_num)
  rw [zero_div] at h
  exact h

private lemma tendsto_kleinParam_atTop : Tendsto kleinParam atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hinv : Tendsto (fun t : ℝ ↦ 1 / (1 + Real.exp (2 * t))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 hexp)
  have hrew : kleinParam = fun t ↦ 1 - 1 / (1 + Real.exp (2 * t)) := by
    ext t; linarith [one_sub_kleinParam t]
  rw [hrew]; simpa using tendsto_const_nhds.sub hinv

private noncomputable def kleinChordLine (a b : CirclePt) (hab : a ≠ b) (t₀ : ℝ) (t : ℝ) :
    HilbertPoint unitDiskDomain :=
  ⟨(1 - kleinParam (t + t₀)) • a.1 + kleinParam (t + t₀) • b.1, by
    have h0 := kleinParam_pos (t + t₀); have h1 := kleinParam_lt_one (t + t₀)
    have hsq : ‖(1 - kleinParam (t + t₀)) • a.1 + kleinParam (t + t₀) • b.1‖ ^ 2 < 1 := by
      rw [norm_sq_affineCombo_circlePt]
      have hne : 0 < ‖b.1 - a.1‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab.symm)))
      have hneg : kleinParam (t + t₀) * (kleinParam (t + t₀) - 1) < 0 :=
        mul_neg_of_pos_of_neg h0 (sub_neg.mpr h1)
      nlinarith
    rw [unitDiskDomain_carrier, mem_ball_zero_iff]
    nlinarith [norm_nonneg ((1 - kleinParam (t + t₀)) • a.1 + kleinParam (t + t₀) • b.1)]⟩

private lemma isIsometricLine_kleinChordLine (a b : CirclePt) (hab : a ≠ b) (t₀ : ℝ) :
    Metric.IsIsometricLine (kleinChordLine a b hab t₀) := by
  have hlt_case : ∀ {s t : ℝ}, s < t →
      dist (kleinChordLine a b hab t₀ s) (kleinChordLine a b hab t₀ t) = t - s := by
    intro s t hst
    set p := kleinChordLine a b hab t₀ s
    set q := kleinChordLine a b hab t₀ t
    set ls := kleinParam (s + t₀); set lt := kleinParam (t + t₀)
    have hls0 : 0 < ls := kleinParam_pos _; have hlt1 : lt < 1 := kleinParam_lt_one _
    have hlslt : ls < lt := kleinParam_strictMono (by linarith)
    have hba : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab.symm)
    have hdiff : q.val - p.val = (lt - ls) • (b.1 - a.1) := by
      change (1 - lt) • a.1 + lt • b.1 - ((1 - ls) • a.1 + ls • b.1) = (lt - ls) • (b.1 - a.1)
      module
    have hpq : p ≠ q := fun h ↦ by
      have h0 : q.val - p.val = 0 := sub_eq_zero.mpr (congrArg HilbertPoint.val h.symm)
      rw [hdiff, smul_eq_zero] at h0
      exact h0.elim (fun h' ↦ by linarith) hba
    have htp : tPos unitDiskDomain p q = (1 - ls) / (lt - ls) := by
      rw [tPos_def]
      refine (unitDiskDomain.eq_rayExitTime_of_mem_frontier p.mem
        (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hpq.symm))
        (div_pos (show 0 < 1 - ls by linarith) (show 0 < lt - ls by linarith)).le ?_).symm
      have heq : p.val + ((1 - ls) / (lt - ls)) • (q.val - p.val) = b.1 := by
        rw [hdiff, smul_smul, div_mul_cancel₀ _ (by linarith)]
        change (1 - ls) • a.1 + ls • b.1 + (1 - ls) • (b.1 - a.1) = b.1; module
      rw [heq, frontier_unitDiskDomain]; exact b.2
    have htn : tNeg unitDiskDomain p q = ls / (lt - ls) := by
      rw [tNeg_def]
      refine (unitDiskDomain.eq_rayExitTime_of_mem_frontier p.mem
        (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hpq))
        (div_pos hls0 (show 0 < lt - ls by linarith)).le ?_).symm
      have heq : p.val + (ls / (lt - ls)) • (p.val - q.val) = a.1 := by
        have hdiff' : p.val - q.val = -(lt - ls) • (b.1 - a.1) := by
          rw [← neg_sub, hdiff, neg_smul]
        rw [hdiff', smul_smul, mul_neg, div_mul_cancel₀ _ (by linarith), neg_smul]
        change (1 - ls) • a.1 + ls • b.1 + -(ls • (b.1 - a.1)) = a.1; module
      rw [heq, frontier_unitDiskDomain]; exact a.2
    have hcr : hilbertCrossRatio unitDiskDomain p q = Real.exp (2 * (t - s)) := by
      classical
      rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)), htp, htn]
      have h1 : ((1 + ls / (lt - ls)) * ((1 - ls) / (lt - ls))) /
          (ls / (lt - ls) * ((1 - ls) / (lt - ls) - 1)) =
          (lt / (1 - lt)) / (ls / (1 - ls)) := by
        field_simp [show lt - ls ≠ 0 by linarith, hls0.ne', show 1 - lt ≠ 0 by linarith,
          show 1 - ls ≠ 0 by linarith]; ring
      rw [h1]
      have hrat : ∀ u : ℝ, kleinParam u / (1 - kleinParam u) = Real.exp (2 * u) := fun u ↦ by
        rw [one_sub_kleinParam]; unfold kleinParam
        field_simp [show 1 + Real.exp (2 * u) ≠ 0 by positivity]
      rw [hrat (t + t₀), hrat (s + t₀), ← Real.exp_sub]
      congr 1; ring
    rw [dist_eq_hilbertDist, hilbertDist_eq_half_log_crossRatio, hcr, Real.log_exp]; ring
  rw [Metric.isIsometricLine_iff]
  intro s t
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [hlt_case hlt, abs_of_neg (sub_neg.mpr hlt), neg_sub]
  · simp
  · rw [dist_comm, hlt_case hgt, abs_of_pos (sub_pos.mpr hgt)]

private lemma tendsto_kleinChordLine_atBot (a b : CirclePt) (hab : a ≠ b) (t₀ : ℝ) :
    Tendsto (fun t ↦ (kleinChordLine a b hab t₀ t).val) atBot (𝓝 a.1) := by
  have hlim : Tendsto (fun t ↦ kleinParam (t + t₀)) atBot (𝓝 0) :=
    tendsto_kleinParam_atBot.comp (tendsto_atBot_add_const_right atBot t₀ tendsto_id)
  have h := ((tendsto_const_nhds (x := (1 : ℝ)).sub hlim).smul
    (tendsto_const_nhds (x := a.1))).add (hlim.smul (tendsto_const_nhds (x := b.1)))
  simpa [kleinChordLine] using h

private lemma tendsto_kleinChordLine_atTop (a b : CirclePt) (hab : a ≠ b) (t₀ : ℝ) :
    Tendsto (fun t ↦ (kleinChordLine a b hab t₀ t).val) atTop (𝓝 b.1) := by
  have hlim : Tendsto (fun t ↦ kleinParam (t + t₀)) atTop (𝓝 1) :=
    tendsto_kleinParam_atTop.comp (tendsto_atTop_add_const_right atTop t₀ tendsto_id)
  have h := ((tendsto_const_nhds (x := (1 : ℝ)).sub hlim).smul
    (tendsto_const_nhds (x := a.1))).add (hlim.smul (tendsto_const_nhds (x := b.1)))
  simpa [kleinChordLine] using h

private lemma range_kleinChordLine_val (a b : CirclePt) (hab : a ≠ b) (t₀ : ℝ) :
    Set.range (fun t ↦ (kleinChordLine a b hab t₀ t).val) = (euclideanChord a b hab).diskTrace := by
  rw [(euclideanChord a b hab).diskTrace_eq_image_Ioo]
  ext z
  simp only [mem_range, mem_image, mem_Ioo, kleinChordLine, euclideanChord_apply]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨kleinParam (t + t₀), (kleinParam_pos _).le, (kleinParam_lt_one _).le⟩,
      ⟨kleinParam_pos _, kleinParam_lt_one _⟩, rfl⟩
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have hu0R : (0 : ℝ) < (u : ℝ) := hu0
    have hu1R : (u : ℝ) < 1 := hu1
    refine ⟨(1 / 2) * Real.log ((u : ℝ) / (1 - (u : ℝ))) - t₀, ?_⟩
    have hp : kleinParam ((1 / 2) * Real.log ((u : ℝ) / (1 - (u : ℝ))) - t₀ + t₀) = (u : ℝ) := by
      rw [sub_add_cancel]; unfold kleinParam
      rw [show 2 * ((1 / 2) * Real.log ((u : ℝ) / (1 - (u : ℝ)))) =
          Real.log ((u : ℝ) / (1 - (u : ℝ))) by ring,
        Real.exp_log (div_pos hu0R (sub_pos.mpr hu1R))]
      field_simp [show 1 - (u : ℝ) ≠ 0 by linarith]; ring
    rw [hp]

private lemma hilbertPoint_eq_of_collinear_dist_eq {x y w : HilbertPoint unitDiskDomain}
    (hxy : x ≠ y) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hw : w.val = x.val + s • (y.val - x.val))
    {z : HilbertPoint unitDiskDomain} (hz : z.val = x.val + t • (y.val - x.val))
    (hdist : dist x w = dist x z) : w = z := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exfalso
    have hwz : w.val = x.val + (s / t) • (z.val - x.val) := by
      rw [hz, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht0.ne', hw]
    have hadd : dist x z = dist x w + dist w z :=
      hilbertDist_collinear_add unitDiskDomain (div_pos hs0 ht0) ((div_lt_one ht0).mpr hlt) hwz
    have hwne : w ≠ z := fun h ↦ by
      have h0 : (t - s) • (y.val - x.val) = 0 := by
        have h1 : z.val - w.val = 0 := sub_eq_zero.mpr (congrArg HilbertPoint.val h.symm)
        rw [hz, hw] at h1; convert h1 using 1; module
      exact (smul_eq_zero.mp h0).elim (fun h' ↦ by linarith)
        (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy.symm))
    linarith [dist_pos.mpr hwne]
  · exact HilbertPoint.ext (hw.trans hz.symm)
  · exfalso
    have hzw : z.val = x.val + (t / s) • (w.val - x.val) := by
      rw [hw, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs0.ne', hz]
    have hadd : dist x w = dist x z + dist z w :=
      hilbertDist_collinear_add unitDiskDomain (div_pos ht0 hs0) ((div_lt_one hs0).mpr hgt) hzw
    have hzne : z ≠ w := fun h ↦ by
      have h0 : (s - t) • (y.val - x.val) = 0 := by
        have h1 : w.val - z.val = 0 := sub_eq_zero.mpr (congrArg HilbertPoint.val h.symm)
        rw [hw, hz] at h1; convert h1 using 1; module
      exact (smul_eq_zero.mp h0).elim (fun h' ↦ by linarith)
        (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy.symm))
    linarith [dist_pos.mpr hzne]

/-- The Klein hyperbolic disk `(HilbertPoint unitDiskDomain, dist)` is uniquely geodesic. -/
theorem isUniquelyGeodesicSpace_unitDisk :
    Metric.IsUniquelyGeodesicSpace (HilbertPoint unitDiskDomain) where
  unique_geodesic {x y γ₁ γ₂} h₁ h₂ t ht := by
    have hseg_eq : ∀ {γ : ℝ → HilbertPoint unitDiskDomain},
        TauCeti.IsGeodesicSegment γ x y → γ t = hilbertSegment unitDiskDomain x y t := by
      intro γ hγ
      by_cases hxy : x = y
      · subst hxy
        have h0 : dist x (γ t) = 0 := by
          have := hγ.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht
          simpa [hγ.source] using this
        have h1 : dist x (hilbertSegment unitDiskDomain x x t) = 0 := by
          have hs := isGeodesicSegment_hilbertSegment unitDiskDomain x x
          have := hs.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht
          simpa [hs.source] using this
        exact (dist_eq_zero.mp h0).symm.trans (dist_eq_zero.mp h1)
      · rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [hγ.source, hilbertSegment_zero]
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · rw [hγ.target, hilbertSegment_one]
          · have hdw1 : dist x (γ t) = t * dist x y := by
              have := hγ.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht
              simpa [hγ.source, abs_of_pos ht0] using this
            have hdw2 : dist (γ t) y = (1 - t) * dist x y := by
              have := hγ.dist_eq t ht 1 (right_mem_Icc.mpr zero_le_one)
              simpa [hγ.target, abs_of_neg (sub_neg.mpr ht1)] using this
            have hadd : dist x y = dist x (γ t) + dist (γ t) y := by linarith
            have hcol : Collinear ℝ ({x.val, (γ t).val, y.val} : Set ℂ) := by
              by_contra hnc; linarith [hilbertDist_strict_triangle_unitDisk hnc]
            rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
            obtain ⟨p₀, d, hd⟩ := hcol
            obtain ⟨tx, htx⟩ := hd x.val (by simp)
            obtain ⟨tw, htw⟩ := hd (γ t).val (by simp)
            obtain ⟨ty, hty⟩ := hd y.val (by simp)
            have htxy : tx ≠ ty := fun h ↦ hxy (HilbertPoint.ext (by rw [htx, hty, h]))
            set s : ℝ := (tw - tx) / (ty - tx)
            have hw_eq : (γ t).val = x.val + s • (y.val - x.val) := by
              rw [htx, htw, hty, vadd_eq_add, vadd_eq_add, vadd_eq_add]
              have hsub : ty • d + p₀ - (tx • d + p₀) = (ty - tx) • d := by rw [sub_smul]; abel
              rw [hsub, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr htxy.symm), sub_smul]; abel
            have hdxy : 0 < dist x y := dist_pos.mpr hxy
            have hs0 : 0 < s := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with hs_zero | hs_neg
              · have : γ t = x := HilbertPoint.ext (by simpa [hs_zero] using hw_eq)
                rw [this, dist_self] at hdw1; nlinarith
              · have hx_between : x.val = (γ t).val + (-s / (1 - s)) • (y.val - (γ t).val) := by
                  rw [hw_eq]; have h1s : 1 - s ≠ 0 := by linarith
                  have hrew : y.val - (x.val + s • (y.val - x.val)) =
                      (1 - s) • (y.val - x.val) := by
                    module
                  rw [hrew, smul_smul, div_mul_cancel₀ _ h1s]; module
                have hadd' : dist (γ t) y = dist (γ t) x + dist x y :=
                  hilbertDist_collinear_add unitDiskDomain (div_pos (by linarith) (by linarith))
                    ((div_lt_one (by linarith)).mpr (by linarith)) hx_between
                rw [dist_comm (γ t) x] at hadd'; nlinarith
            obtain ⟨α, β, hα, hβ, hαβ, hseg_mem⟩ :=
              hilbertSegment_val_mem_segment unitDiskDomain x y t
            have hseg_eq' : (hilbertSegment unitDiskDomain x y t).val =
                x.val + β • (y.val - x.val) := by
              have h1 : α = 1 - β := by linarith
              rw [← hseg_mem, h1]; module
            have hhs := isGeodesicSegment_hilbertSegment unitDiskDomain x y
            have hdhs : dist x (hilbertSegment unitDiskDomain x y t) = t * dist x y := by
              have := hhs.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht
              simpa [hhs.source, abs_of_pos ht0] using this
            have hβ0 : 0 < β := by
              rcases eq_or_lt_of_le hβ with rfl | hpos
              · exfalso
                have : hilbertSegment unitDiskDomain x y t = x :=
                  HilbertPoint.ext (by simpa using hseg_eq')
                rw [this, dist_self] at hdhs; nlinarith
              · exact hpos
            exact hilbertPoint_eq_of_collinear_dist_eq hxy hs0 hβ0 hw_eq hseg_eq'
              (hdw1.trans hdhs.symm)
    exact (hseg_eq h₁).trans (hseg_eq h₂).symm

/-- The Klein hyperbolic disk `(HilbertPoint unitDiskDomain, dist)` is a Busemann straight space. -/
theorem isStraightSpace_unitDisk : Metric.IsStraightSpace (HilbertPoint unitDiskDomain) := by
  have : Metric.IsUniquelyGeodesicSpace (HilbertPoint unitDiskDomain) :=
    isUniquelyGeodesicSpace_unitDisk
  refine ⟨fun {x y} hxy ↦ ?_, fun {x y γ₁ γ₂} hxy hγ₁ hγ₂ h₁0 h₁d h₂0 h₂d ↦ ?_⟩
  · let a : CirclePt := ⟨frontierNeg unitDiskDomain x y,
      frontier_unitDiskDomain ▸ frontierNeg_mem_frontier unitDiskDomain hxy⟩
    let b : CirclePt := ⟨frontierPos unitDiskDomain x y,
      frontier_unitDiskDomain ▸ frontierPos_mem_frontier unitDiskDomain hxy⟩
    have htn : 0 < tNeg unitDiskDomain x y := tNeg_pos unitDiskDomain hxy
    have htp : 1 < tPos unitDiskDomain x y := one_lt_tPos unitDiskDomain hxy
    have hab : a ≠ b := fun h ↦ by
      have hv : frontierNeg unitDiskDomain x y = frontierPos unitDiskDomain x y :=
        congrArg Subtype.val h
      rw [frontierNeg_def, frontierPos_def] at hv
      have h0 : (tPos unitDiskDomain x y + tNeg unitDiskDomain x y) • (y.val - x.val) = 0 := by
        have h1 : x.val + tPos unitDiskDomain x y • (y.val - x.val) -
            (x.val - tNeg unitDiskDomain x y • (y.val - x.val)) = 0 := sub_eq_zero.mpr hv.symm
        convert h1 using 1; module
      exact (smul_eq_zero.mp h0).elim (fun h' ↦ by linarith)
        (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne hxy.symm))
    let t₀ : ℝ := (1 / 2) * Real.log (tNeg unitDiskDomain x y / tPos unitDiskDomain x y)
    refine ⟨kleinChordLine a b hab t₀, isIsometricLine_kleinChordLine a b hab t₀, ?_, ?_⟩
    · apply HilbertPoint.ext
      change (1 - kleinParam (0 + t₀)) • frontierNeg unitDiskDomain x y +
        kleinParam (0 + t₀) • frontierPos unitDiskDomain x y = x.val
      have hp0 : kleinParam (0 + t₀) =
          tNeg unitDiskDomain x y / (tPos unitDiskDomain x y + tNeg unitDiskDomain x y) := by
        rw [zero_add]; unfold kleinParam t₀
        rw [show 2 * ((1 / 2) * Real.log (tNeg unitDiskDomain x y / tPos unitDiskDomain x y)) =
            Real.log (tNeg unitDiskDomain x y / tPos unitDiskDomain x y) by ring,
          Real.exp_log (div_pos htn (by linarith))]
        field_simp [show tPos unitDiskDomain x y ≠ 0 by linarith,
          show tPos unitDiskDomain x y + tNeg unitDiskDomain x y ≠ 0 by linarith]
      rw [hp0, frontierNeg_def, frontierPos_def]
      have hden : tPos unitDiskDomain x y + tNeg unitDiskDomain x y ≠ 0 := by linarith
      have hc1 :
          (1 - tNeg unitDiskDomain x y / (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) *
          (-tNeg unitDiskDomain x y) +
          (tNeg unitDiskDomain x y / (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) *
          tPos unitDiskDomain x y = 0 := by field_simp [hden]; ring
      calc (1 - tNeg unitDiskDomain x y / (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) •
              (x.val - tNeg unitDiskDomain x y • (y.val - x.val)) +
            (tNeg unitDiskDomain x y / (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) •
              (x.val + tPos unitDiskDomain x y • (y.val - x.val))
          = x.val + ((1 - tNeg unitDiskDomain x y /
              (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) * (-tNeg unitDiskDomain x y) +
              (tNeg unitDiskDomain x y / (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) *
              tPos unitDiskDomain x y) • (y.val - x.val) := by module
        _ = x.val := by rw [hc1, zero_smul, add_zero]
    · apply HilbertPoint.ext
      change (1 - kleinParam (dist x y + t₀)) • frontierNeg unitDiskDomain x y +
        kleinParam (dist x y + t₀) • frontierPos unitDiskDomain x y = y.val
      have hexp : Real.exp (2 * (dist x y + t₀)) =
          (1 + tNeg unitDiskDomain x y) / (tPos unitDiskDomain x y - 1) := by
        rw [mul_add, Real.exp_add, dist_eq_hilbertDist, hilbertDist_eq_half_log_crossRatio]
        unfold t₀
        rw [show 2 * (1 / 2 * Real.log (hilbertCrossRatio unitDiskDomain x y)) =
            Real.log (hilbertCrossRatio unitDiskDomain x y) by ring,
          show 2 * (1 / 2 * Real.log (tNeg unitDiskDomain x y / tPos unitDiskDomain x y)) =
            Real.log (tNeg unitDiskDomain x y / tPos unitDiskDomain x y) by ring,
          Real.exp_log (hilbertCrossRatio_pos unitDiskDomain x y),
          Real.exp_log (div_pos htn (by linarith))]
        classical
        rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))]
        field_simp [htn.ne', show tPos unitDiskDomain x y ≠ 0 by linarith,
          show tPos unitDiskDomain x y - 1 ≠ 0 by linarith]
      have hpd : kleinParam (dist x y + t₀) =
          (1 + tNeg unitDiskDomain x y) / (tPos unitDiskDomain x y + tNeg unitDiskDomain x y) := by
        unfold kleinParam; rw [hexp]
        field_simp [show tPos unitDiskDomain x y - 1 ≠ 0 by linarith,
          show tPos unitDiskDomain x y + tNeg unitDiskDomain x y ≠ 0 by linarith]; ring
      rw [hpd, frontierNeg_def, frontierPos_def]
      have hden : tPos unitDiskDomain x y + tNeg unitDiskDomain x y ≠ 0 := by linarith
      have hc1 : (1 - (1 + tNeg unitDiskDomain x y) /
            (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) * (-tNeg unitDiskDomain x y) +
          ((1 + tNeg unitDiskDomain x y) /
            (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) * tPos unitDiskDomain x y = 1 := by
        field_simp [hden]; ring
      calc (1 - (1 + tNeg unitDiskDomain x y) /
              (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) •
              (x.val - tNeg unitDiskDomain x y • (y.val - x.val)) +
            ((1 + tNeg unitDiskDomain x y) /
              (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) •
              (x.val + tPos unitDiskDomain x y • (y.val - x.val))
          = x.val + ((1 - (1 + tNeg unitDiskDomain x y) /
              (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) * (-tNeg unitDiskDomain x y) +
              ((1 + tNeg unitDiskDomain x y) /
                (tPos unitDiskDomain x y + tNeg unitDiskDomain x y)) *
                tPos unitDiskDomain x y) • (y.val - x.val) := by module
        _ = y.val := by rw [hc1, one_smul, add_sub_cancel]
  · -- Uniqueness of isometric line through x at 0 and y at dist x y
    ext t
    have hdxy : 0 < dist x y := dist_pos.mpr hxy
    have huniq_seg : ∀ {a b : ℝ}, a < b → ∀ u ∈ Icc a b,
        γ₁ a = γ₂ a → γ₁ b = γ₂ b → γ₁ u = γ₂ u := by
      intro a b hab u hu ha hb
      have hba : 0 < b - a := sub_pos.mpr hab
      have hseg : ∀ {γ : ℝ → HilbertPoint unitDiskDomain}, Metric.IsIsometricLine γ →
          TauCeti.IsGeodesicSegment (fun s ↦ γ (a + s * (b - a))) (γ a) (γ b) := fun hγ ↦ by
        refine ⟨by simp, by simp, fun s₁ _ s₂ _ ↦ ?_⟩
        rw [Metric.isIsometricLine_iff.mp hγ, Metric.isIsometricLine_iff.mp hγ,
          show a + s₁ * (b - a) - (a + s₂ * (b - a)) = (s₁ - s₂) * (b - a) by ring,
          abs_mul, abs_of_pos hba, abs_of_neg (sub_neg.mpr hab), neg_sub]
      have h1 := hseg hγ₁
      have h2 : TauCeti.IsGeodesicSegment (fun s ↦ γ₂ (a + s * (b - a))) (γ₁ a) (γ₁ b) := by
        rw [ha, hb]; exact hseg hγ₂
      have h := Metric.IsUniquelyGeodesicSpace.unique_geodesic h1 h2 ((u - a) / (b - a))
        ⟨div_nonneg (sub_nonneg.mpr hu.1) hba.le, (div_le_one hba).mpr (by linarith [hu.2])⟩
      simpa [div_mul_cancel₀ _ hba.ne'] using h
    have hgt_d : ∀ u : ℝ, dist x y < u → γ₁ u = γ₂ u := by
      intro u hu
      have hray : ∀ {γ : ℝ → HilbertPoint unitDiskDomain}, Metric.IsIsometricLine γ →
          γ 0 = x → γ (dist x y) = y →
          ∃ s : ℝ, 0 < s ∧ (γ u).val = x.val + s • (y.val - x.val) := by
        intro γ hγ h0 hd
        have hadd : dist x (γ u) = dist x y + dist y (γ u) := by
          rw [← h0, ← hd, Metric.isIsometricLine_iff.mp hγ, Metric.isIsometricLine_iff.mp hγ,
            Metric.isIsometricLine_iff.mp hγ, zero_sub, abs_neg, abs_of_pos (lt_trans hdxy hu),
            zero_sub, abs_neg, abs_of_pos hdxy, abs_of_neg (sub_neg.mpr hu), neg_sub]; ring
        have hcol : Collinear ℝ ({x.val, y.val, (γ u).val} : Set ℂ) := by
          by_contra hnc; linarith [hilbertDist_strict_triangle_unitDisk hnc]
        rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
        obtain ⟨p₀, d, hdp⟩ := hcol
        obtain ⟨tx, htx⟩ := hdp x.val (by simp); obtain ⟨ty, hty⟩ := hdp y.val (by simp)
        obtain ⟨tu, htu⟩ := hdp (γ u).val (by simp)
        have htxy : tx ≠ ty := fun h ↦ hxy (HilbertPoint.ext (by rw [htx, hty, h]))
        set s : ℝ := (tu - tx) / (ty - tx)
        have hu_eq : (γ u).val = x.val + s • (y.val - x.val) := by
          rw [htx, htu, hty, vadd_eq_add, vadd_eq_add, vadd_eq_add]
          have hsub : ty • d + p₀ - (tx • d + p₀) = (ty - tx) • d := by rw [sub_smul]; abel
          rw [hsub, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr htxy.symm), sub_smul]; abel
        refine ⟨s, ?_, hu_eq⟩
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with hs0 | hs_neg
        · have : γ u = x := HilbertPoint.ext (by simpa [hs0] using hu_eq)
          have hdu : dist x (γ u) = u := by
            rw [← h0, Metric.isIsometricLine_iff.mp hγ, zero_sub, abs_neg,
              abs_of_pos (lt_trans hdxy hu)]
          rw [this, dist_self] at hdu; linarith
        · have hx_between : x.val = (γ u).val + (-s / (1 - s)) • (y.val - (γ u).val) := by
            rw [hu_eq]; have h1s : 1 - s ≠ 0 := by linarith
            have hrew : y.val - (x.val + s • (y.val - x.val)) = (1 - s) • (y.val - x.val) := by
              module
            rw [hrew, smul_smul, div_mul_cancel₀ _ h1s]; module
          have hadd' : dist (γ u) y = dist (γ u) x + dist x y :=
            hilbertDist_collinear_add unitDiskDomain (div_pos (by linarith) (by linarith))
              ((div_lt_one (by linarith)).mpr (by linarith)) hx_between
          rw [dist_comm (γ u) y, dist_comm (γ u) x] at hadd'; linarith
      obtain ⟨s₁, hs₁, h1⟩ := hray hγ₁ h₁0 h₁d
      obtain ⟨s₂, hs₂, h2⟩ := hray hγ₂ h₂0 h₂d
      have hdist_eq : dist x (γ₁ u) = dist x (γ₂ u) := by
        calc dist x (γ₁ u) = dist (γ₁ 0) (γ₁ u) := by rw [h₁0]
          _ = |0 - u| := Metric.isIsometricLine_iff.mp hγ₁ 0 u
          _ = dist (γ₂ 0) (γ₂ u) := (Metric.isIsometricLine_iff.mp hγ₂ 0 u).symm
          _ = dist x (γ₂ u) := by rw [h₂0]
      exact hilbertPoint_eq_of_collinear_dist_eq hxy hs₁ hs₂ h1 h2 hdist_eq
    have hlt_0 : ∀ u : ℝ, u < 0 → γ₁ u = γ₂ u := by
      intro u hu
      have hγ₁' : Metric.IsIsometricLine (fun s ↦ γ₁ (dist x y - s)) := by
        simpa [sub_eq_add_neg] using GeodesicPlaneG123.isIsometricLine_reparam hγ₁ (dist x y) false
      have hγ₂' : Metric.IsIsometricLine (fun s ↦ γ₂ (dist x y - s)) := by
        simpa [sub_eq_add_neg] using GeodesicPlaneG123.isIsometricLine_reparam hγ₂ (dist x y) false
      have hray : ∀ {γ : ℝ → HilbertPoint unitDiskDomain}, Metric.IsIsometricLine γ →
          γ 0 = y → γ (dist y x) = x →
          ∃ s : ℝ, 0 < s ∧ (γ (dist x y - u)).val = y.val + s • (x.val - y.val) := by
        intro γ hγ h0 hd
        have hv : dist y x < dist x y - u := by rw [dist_comm]; linarith
        have hpos_v : 0 < dist x y - u := lt_trans (dist_pos.mpr hxy.symm) hv
        have hadd : dist y (γ (dist x y - u)) = dist y x + dist x (γ (dist x y - u)) := by
          have h1 : dist y (γ (dist x y - u)) = dist x y - u := by
            calc dist y (γ (dist x y - u))
                = dist (γ 0) (γ (dist x y - u)) := by rw [h0]
              _ = |0 - (dist x y - u)| := Metric.isIsometricLine_iff.mp hγ 0 (dist x y - u)
              _ = dist x y - u := by rw [zero_sub, abs_neg, abs_of_pos hpos_v]
          have h2 : dist x (γ (dist x y - u)) = -u := by
            calc dist x (γ (dist x y - u))
                = dist (γ (dist y x)) (γ (dist x y - u)) := by rw [hd]
              _ = |dist y x - (dist x y - u)| :=
                  Metric.isIsometricLine_iff.mp hγ (dist y x) (dist x y - u)
              _ = -u := by
                  rw [dist_comm y x, show dist x y - (dist x y - u) = u by ring, abs_of_neg hu]
          rw [h1, h2, dist_comm y x]; ring
        have hcol : Collinear ℝ ({y.val, x.val, (γ (dist x y - u)).val} : Set ℂ) := by
          by_contra hnc; linarith [hilbertDist_strict_triangle_unitDisk hnc]
        rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
        obtain ⟨p₀, d, hdp⟩ := hcol
        obtain ⟨ty, hty⟩ := hdp y.val (by simp); obtain ⟨tx, htx⟩ := hdp x.val (by simp)
        obtain ⟨tu, htu⟩ := hdp (γ (dist x y - u)).val (by simp)
        have htyx : ty ≠ tx := fun h ↦ hxy.symm (HilbertPoint.ext (by rw [hty, htx, h]))
        set s : ℝ := (tu - ty) / (tx - ty)
        have hu_eq : (γ (dist x y - u)).val = y.val + s • (x.val - y.val) := by
          rw [hty, htu, htx, vadd_eq_add, vadd_eq_add, vadd_eq_add]
          have hsub : tx • d + p₀ - (ty • d + p₀) = (tx - ty) • d := by rw [sub_smul]; abel
          rw [hsub, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr htyx.symm), sub_smul]; abel
        refine ⟨s, ?_, hu_eq⟩
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with hs0 | hs_neg
        · have : γ (dist x y - u) = y := HilbertPoint.ext (by simpa [hs0] using hu_eq)
          have hdu : dist y (γ (dist x y - u)) = dist x y - u := by
            calc dist y (γ (dist x y - u))
                = dist (γ 0) (γ (dist x y - u)) := by rw [h0]
              _ = |0 - (dist x y - u)| := Metric.isIsometricLine_iff.mp hγ 0 (dist x y - u)
              _ = dist x y - u := by rw [zero_sub, abs_neg, abs_of_pos hpos_v]
          rw [this, dist_self] at hdu; linarith
        · have hy_between : y.val =
              (γ (dist x y - u)).val + (-s / (1 - s)) • (x.val - (γ (dist x y - u)).val) := by
            rw [hu_eq]; have h1s : 1 - s ≠ 0 := by linarith
            have hrew : x.val - (y.val + s • (x.val - y.val)) = (1 - s) • (x.val - y.val) := by
              module
            rw [hrew, smul_smul, div_mul_cancel₀ _ h1s]; module
          have hadd' : dist (γ (dist x y - u)) x = dist (γ (dist x y - u)) y + dist y x :=
            hilbertDist_collinear_add unitDiskDomain (div_pos (by linarith) (by linarith))
              ((div_lt_one (by linarith)).mpr (by linarith)) hy_between
          rw [dist_comm (γ (dist x y - u)) x, dist_comm (γ (dist x y - u)) y] at hadd'
          linarith [dist_pos.mpr hxy.symm]
      obtain ⟨s₁, hs₁, h1⟩ := hray hγ₁' (by simpa using h₁d) (by simpa [dist_comm] using h₁0)
      obtain ⟨s₂, hs₂, h2⟩ := hray hγ₂' (by simpa using h₂d) (by simpa [dist_comm] using h₂0)
      have hdist_eq : dist y (γ₁ u) = dist y (γ₂ u) := by
        calc dist y (γ₁ u) = dist (γ₁ (dist x y)) (γ₁ u) := by rw [h₁d]
          _ = |dist x y - u| := Metric.isIsometricLine_iff.mp hγ₁ (dist x y) u
          _ = dist (γ₂ (dist x y)) (γ₂ u) := (Metric.isIsometricLine_iff.mp hγ₂ (dist x y) u).symm
          _ = dist y (γ₂ u) := by rw [h₂d]
      exact congrArg HilbertPoint.val
        (hilbertPoint_eq_of_collinear_dist_eq hxy.symm hs₁ hs₂
          (by simpa using h1) (by simpa using h2) hdist_eq) |> HilbertPoint.ext
    rcases lt_or_ge t 0 with hlt | hge
    · exact congrArg HilbertPoint.val (hlt_0 t hlt)
    · rcases le_or_gt t (dist x y) with hle | hgt
      · exact congrArg HilbertPoint.val (huniq_seg hdxy t ⟨hge, hle⟩ (h₁0.trans h₂0.symm)
          (h₁d.trans h₂d.symm))
      · exact congrArg HilbertPoint.val (hgt_d t hgt)

/-- The Klein hyperbolic disk `(HilbertPoint unitDiskDomain, dist)` is geodesically complete. -/
theorem isGeodesicallyComplete_unitDisk :
    TauCeti.IsGeodesicallyComplete (HilbertPoint unitDiskDomain) := by
  have : Metric.IsStraightSpace (HilbertPoint unitDiskDomain) := isStraightSpace_unitDisk
  rw [TauCeti.isGeodesicallyComplete_iff]
  intro x y γ hγ
  by_cases hxy : x = y
  · subst hxy
    have hex : ∃ z : HilbertPoint unitDiskDomain, z ≠ x := by
      by_cases hx0 : x.val = 0
      · exact ⟨⟨(1 / 2 : ℂ), by rw [unitDiskDomain_carrier, mem_ball_zero_iff]; norm_num⟩,
          fun h ↦ by have := congrArg HilbertPoint.val h; norm_num [hx0] at this⟩
      · exact ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩,
          fun h ↦ hx0 (congrArg HilbertPoint.val h).symm⟩
    obtain ⟨z, hzx⟩ := hex
    refine ⟨Metric.IsStraightSpace.geodesicLine x z hzx.symm,
      Metric.IsStraightSpace.isIsometricLine_geodesicLine x z hzx.symm, fun t ht ↦ ?_⟩
    rw [dist_self, mul_zero, Metric.IsStraightSpace.geodesicLine_zero]
    have h0 : dist x (γ t) = 0 := by
      have := hγ.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht
      simpa [hγ.source] using this
    exact dist_eq_zero.mp h0
  · let c := Metric.IsStraightSpace.geodesicLine x y hxy
    refine ⟨c, Metric.IsStraightSpace.isIsometricLine_geodesicLine x y hxy, fun t ht ↦ ?_⟩
    have hc_seg : TauCeti.IsGeodesicSegment (fun u ↦ c (u * dist x y)) x y := by
      refine ⟨by rw [zero_mul]; exact Metric.IsStraightSpace.geodesicLine_zero x y hxy,
        by rw [one_mul]; exact Metric.IsStraightSpace.geodesicLine_dist x y hxy, fun u _ v _ ↦ ?_⟩
      rw [Metric.IsStraightSpace.dist_geodesicLine, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    exact Metric.IsUniquelyGeodesicSpace.unique_geodesic hc_seg hγ t ht

private lemma klein_isIsometricLine_eq_kleinChordLine {γ : ℝ → HilbertPoint unitDiskDomain}
    (hγ : Metric.IsIsometricLine γ) :
    ∃ (a b : CirclePt) (hab : a ≠ b) (t₀ : ℝ), γ = kleinChordLine a b hab t₀ := by
  have : Metric.IsStraightSpace (HilbertPoint unitDiskDomain) := isStraightSpace_unitDisk
  have h01 : γ 0 ≠ γ 1 := fun h ↦ by
    have := Metric.isIsometricLine_iff.mp hγ 0 1
    rw [h, dist_self] at this; norm_num at this
  have hd01 : dist (γ 0) (γ 1) = 1 := by simpa using Metric.isIsometricLine_iff.mp hγ 0 1
  let a : CirclePt := ⟨frontierNeg unitDiskDomain (γ 0) (γ 1),
    frontier_unitDiskDomain ▸ frontierNeg_mem_frontier unitDiskDomain h01⟩
  let b : CirclePt := ⟨frontierPos unitDiskDomain (γ 0) (γ 1),
    frontier_unitDiskDomain ▸ frontierPos_mem_frontier unitDiskDomain h01⟩
  have htn : 0 < tNeg unitDiskDomain (γ 0) (γ 1) := tNeg_pos unitDiskDomain h01
  have htp : 1 < tPos unitDiskDomain (γ 0) (γ 1) := one_lt_tPos unitDiskDomain h01
  have hab : a ≠ b := fun h ↦ by
    have hv : frontierNeg unitDiskDomain (γ 0) (γ 1) = frontierPos unitDiskDomain (γ 0) (γ 1) :=
      congrArg Subtype.val h
    rw [frontierNeg_def, frontierPos_def] at hv
    have h0 : (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1)) •
        ((γ 1).val - (γ 0).val) = 0 := by
      have h1 : (γ 0).val + tPos unitDiskDomain (γ 0) (γ 1) • ((γ 1).val - (γ 0).val) -
          ((γ 0).val - tNeg unitDiskDomain (γ 0) (γ 1) • ((γ 1).val - (γ 0).val)) = 0 :=
        sub_eq_zero.mpr hv.symm
      convert h1 using 1; module
    exact (smul_eq_zero.mp h0).elim (fun h' ↦ by linarith)
      (sub_ne_zero.mpr (HilbertPoint.val_ne_of_ne h01.symm))
  let t₀ : ℝ :=
    (1 / 2) * Real.log (tNeg unitDiskDomain (γ 0) (γ 1) / tPos unitDiskDomain (γ 0) (γ 1))
  have hc0 : kleinChordLine a b hab t₀ 0 = γ 0 := by
    apply HilbertPoint.ext
    change (1 - kleinParam (0 + t₀)) • frontierNeg unitDiskDomain (γ 0) (γ 1) +
      kleinParam (0 + t₀) • frontierPos unitDiskDomain (γ 0) (γ 1) = (γ 0).val
    have hp0 : kleinParam (0 + t₀) = tNeg unitDiskDomain (γ 0) (γ 1) /
        (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1)) := by
      rw [zero_add]; unfold kleinParam t₀
      rw [show 2 * ((1 / 2) * Real.log (tNeg unitDiskDomain (γ 0) (γ 1) /
            tPos unitDiskDomain (γ 0) (γ 1))) =
          Real.log (tNeg unitDiskDomain (γ 0) (γ 1) / tPos unitDiskDomain (γ 0) (γ 1)) by ring,
        Real.exp_log (div_pos htn (by linarith))]
      field_simp [show tPos unitDiskDomain (γ 0) (γ 1) ≠ 0 by linarith,
        show tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1) ≠ 0 by linarith]
    rw [hp0, frontierNeg_def, frontierPos_def]
    have hden : tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1) ≠ 0 := by linarith
    have hc1 : (1 - tNeg unitDiskDomain (γ 0) (γ 1) /
          (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) *
          (-tNeg unitDiskDomain (γ 0) (γ 1)) +
        (tNeg unitDiskDomain (γ 0) (γ 1) /
          (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) *
          tPos unitDiskDomain (γ 0) (γ 1) = 0 := by field_simp [hden]; ring
    calc (1 - tNeg unitDiskDomain (γ 0) (γ 1) /
            (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) •
            ((γ 0).val - tNeg unitDiskDomain (γ 0) (γ 1) • ((γ 1).val - (γ 0).val)) +
          (tNeg unitDiskDomain (γ 0) (γ 1) /
            (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) •
            ((γ 0).val + tPos unitDiskDomain (γ 0) (γ 1) • ((γ 1).val - (γ 0).val))
        = (γ 0).val + ((1 - tNeg unitDiskDomain (γ 0) (γ 1) /
            (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) *
            (-tNeg unitDiskDomain (γ 0) (γ 1)) +
            (tNeg unitDiskDomain (γ 0) (γ 1) /
              (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) *
              tPos unitDiskDomain (γ 0) (γ 1)) • ((γ 1).val - (γ 0).val) := by module
      _ = (γ 0).val := by rw [hc1, zero_smul, add_zero]
  have hc1 : kleinChordLine a b hab t₀ 1 = γ 1 := by
    apply HilbertPoint.ext
    change (1 - kleinParam (1 + t₀)) • frontierNeg unitDiskDomain (γ 0) (γ 1) +
      kleinParam (1 + t₀) • frontierPos unitDiskDomain (γ 0) (γ 1) = (γ 1).val
    have hexp : Real.exp (2 * (1 + t₀)) =
        (1 + tNeg unitDiskDomain (γ 0) (γ 1)) / (tPos unitDiskDomain (γ 0) (γ 1) - 1) := by
      have hrew1 : Real.exp (2 * (1 + t₀)) = Real.exp (2 * (dist (γ 0) (γ 1) + t₀)) := by
        rw [hd01]
      rw [hrew1, mul_add, Real.exp_add, dist_eq_hilbertDist, hilbertDist_eq_half_log_crossRatio]
      unfold t₀
      rw [show 2 * (1 / 2 * Real.log (hilbertCrossRatio unitDiskDomain (γ 0) (γ 1))) =
          Real.log (hilbertCrossRatio unitDiskDomain (γ 0) (γ 1)) by ring,
        show 2 * (1 / 2 * Real.log (tNeg unitDiskDomain (γ 0) (γ 1) /
            tPos unitDiskDomain (γ 0) (γ 1))) =
          Real.log (tNeg unitDiskDomain (γ 0) (γ 1) / tPos unitDiskDomain (γ 0) (γ 1)) by ring,
        Real.exp_log (hilbertCrossRatio_pos unitDiskDomain (γ 0) (γ 1)),
        Real.exp_log (div_pos htn (by linarith))]
      classical
      rw [hilbertCrossRatio_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (h01 h))]
      field_simp [htn.ne', show tPos unitDiskDomain (γ 0) (γ 1) ≠ 0 by linarith,
        show tPos unitDiskDomain (γ 0) (γ 1) - 1 ≠ 0 by linarith]
    have hpd : kleinParam (1 + t₀) = (1 + tNeg unitDiskDomain (γ 0) (γ 1)) /
        (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1)) := by
      unfold kleinParam; rw [hexp]
      field_simp [show tPos unitDiskDomain (γ 0) (γ 1) - 1 ≠ 0 by linarith,
        show tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1) ≠ 0 by linarith]
      ring
    rw [hpd, frontierNeg_def, frontierPos_def]
    have hden : tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1) ≠ 0 := by linarith
    have hc1' : (1 - (1 + tNeg unitDiskDomain (γ 0) (γ 1)) /
          (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) *
          (-tNeg unitDiskDomain (γ 0) (γ 1)) +
        ((1 + tNeg unitDiskDomain (γ 0) (γ 1)) /
          (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) *
          tPos unitDiskDomain (γ 0) (γ 1) = 1 := by field_simp [hden]; ring
    calc (1 - (1 + tNeg unitDiskDomain (γ 0) (γ 1)) /
            (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) •
            ((γ 0).val - tNeg unitDiskDomain (γ 0) (γ 1) • ((γ 1).val - (γ 0).val)) +
          ((1 + tNeg unitDiskDomain (γ 0) (γ 1)) /
            (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) •
            ((γ 0).val + tPos unitDiskDomain (γ 0) (γ 1) • ((γ 1).val - (γ 0).val))
        = (γ 0).val + ((1 - (1 + tNeg unitDiskDomain (γ 0) (γ 1)) /
            (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) *
            (-tNeg unitDiskDomain (γ 0) (γ 1)) +
            ((1 + tNeg unitDiskDomain (γ 0) (γ 1)) /
              (tPos unitDiskDomain (γ 0) (γ 1) + tNeg unitDiskDomain (γ 0) (γ 1))) *
              tPos unitDiskDomain (γ 0) (γ 1)) • ((γ 1).val - (γ 0).val) := by module
      _ = (γ 1).val := by rw [hc1', one_smul, add_sub_cancel]
  exact ⟨a, b, hab, t₀, Metric.IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one
    hγ (isIsometricLine_kleinChordLine a b hab t₀) hc0.symm hc1.symm⟩

/-- Non-vacuity witness for `GeodesicPlaneG123`: the Klein hyperbolic plane
`(HilbertPoint unitDiskDomain, dist)` with visual compactification `ClosedDiskPt`. -/
noncomputable def kleinDiskPlane : GeodesicPlaneG123 (HilbertPoint unitDiskDomain) where
  properSpace := properSpace_hilbertPoint unitDiskDomain
  isStraight := isStraightSpace_unitDisk
  isGeodesicallyComplete := isGeodesicallyComplete_unitDisk
  Xbar := ClosedDiskPt
  topXbar := inferInstance
  emb x := ⟨x.val, Metric.ball_subset_closedBall x.mem⟩
  homeo := Homeomorph.refl ClosedDiskPt
  isOpenEmbedding_emb := by
    let incl : DiskPt → ClosedDiskPt := fun z ↦ ⟨z.1, Metric.ball_subset_closedBall z.2⟩
    have hincl_open : Topology.IsOpenEmbedding incl := by
      refine ⟨Topology.IsEmbedding.mk (Topology.IsInducing.mk ?_)
        (fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ClosedDiskPt → ℂ) h)), ?_⟩
      · simp only [instTopologicalSpaceSubtype, induced_compose]
        rfl
      · have hrng : Set.range incl = Subtype.val ⁻¹' Disk2D := by
          ext z; simp only [mem_range, mem_preimage, incl]
          exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z.1, hz⟩, Subtype.ext rfl⟩⟩
        rw [hrng]
        exact Metric.isOpen_ball.preimage continuous_subtype_val
    have heq : (fun x : HilbertPoint unitDiskDomain ↦
        (⟨x.val, Metric.ball_subset_closedBall x.mem⟩ : ClosedDiskPt)) =
        incl ∘ hilbertPointHomeomorph unitDiskDomain := by
      funext x
      apply Subtype.ext
      change x.val = ((hilbertPointHomeomorph unitDiskDomain) x).1
      simp [hilbertPointHomeomorph_apply]
    rw [heq]
    exact hincl_open.comp (hilbertPointHomeomorph unitDiskDomain).isOpenEmbedding
  range_homeo_emb := by
    ext z; simp only [Homeomorph.refl_apply, mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.mem, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
  line_compactifies {γ} hγ := by
    obtain ⟨a, b, hab, t₀, rfl⟩ := klein_isIsometricLine_eq_kleinChordLine hγ
    refine ⟨euclideanChord a b hab, ?_, ?_, ?_⟩
    · rw [← range_kleinChordLine_val a b hab t₀, ← Set.range_comp]; rfl
    · simpa [Homeomorph.refl_apply] using tendsto_kleinChordLine_atBot a b hab t₀
    · simpa [Homeomorph.refl_apply] using tendsto_kleinChordLine_atTop a b hab t₀
  exists_line_boundary {ξ η} hξη :=
    ⟨kleinChordLine ξ η hξη 0, isIsometricLine_kleinChordLine ξ η hξη 0,
      tendsto_kleinChordLine_atBot ξ η hξη 0, tendsto_kleinChordLine_atTop ξ η hξη 0⟩
  unique_line_boundary {γ₁ γ₂ ξ η} _ hγ₁ hγ₂ hb₁ ht₁ hb₂ ht₂ := by
    obtain ⟨a₁, b₁, hab₁, t₁, rfl⟩ := klein_isIsometricLine_eq_kleinChordLine hγ₁
    obtain ⟨a₂, b₂, hab₂, t₂, rfl⟩ := klein_isIsometricLine_eq_kleinChordLine hγ₂
    have ha₁ : a₁ = ξ :=
      Subtype.ext (tendsto_nhds_unique (tendsto_kleinChordLine_atBot a₁ b₁ hab₁ t₁) hb₁)
    have hb₁' : b₁ = η :=
      Subtype.ext (tendsto_nhds_unique (tendsto_kleinChordLine_atTop a₁ b₁ hab₁ t₁) ht₁)
    have ha₂ : a₂ = ξ :=
      Subtype.ext (tendsto_nhds_unique (tendsto_kleinChordLine_atBot a₂ b₂ hab₂ t₂) hb₂)
    have hb₂' : b₂ = η :=
      Subtype.ext (tendsto_nhds_unique (tendsto_kleinChordLine_atTop a₂ b₂ hab₂ t₂) ht₂)
    subst a₁ b₁ a₂ b₂
    have hval : Set.range (fun t ↦ (kleinChordLine ξ η hab₁ t₁ t).val) =
        Set.range (fun t ↦ (kleinChordLine ξ η hab₁ t₂ t).val) := by
      rw [range_kleinChordLine_val, range_kleinChordLine_val]
    ext p
    simp only [mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      have hmem : (kleinChordLine ξ η hab₁ t₁ t).val ∈
          Set.range (fun s ↦ (kleinChordLine ξ η hab₁ t₂ s).val) := hval ▸ ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hmem
      exact ⟨s, HilbertPoint.ext hs⟩
    · rintro ⟨t, rfl⟩
      have hmem : (kleinChordLine ξ η hab₁ t₂ t).val ∈
          Set.range (fun s ↦ (kleinChordLine ξ η hab₁ t₁ s).val) := hval.symm ▸ ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hmem
      exact ⟨s, HilbertPoint.ext hs⟩
  exists_ray_boundary x ξ := by
    have hxξ : x.val ≠ ξ.1 := fun h ↦ by
      have h1 : ‖x.val‖ < 1 := mem_ball_zero_iff.mp x.mem
      have h2 : ‖ξ.1‖ = 1 := circlePt_norm ξ
      rw [h] at h1; linarith
    set tE : ℝ := unitDiskDomain.rayExitTime x.val (x.val - ξ.1)
    have htE : 0 < tE := unitDiskDomain.rayExitTime_pos x.mem (sub_ne_zero.mpr hxξ)
    let a : CirclePt := ⟨x.val + tE • (x.val - ξ.1), by
      have hfr := unitDiskDomain.add_rayExitTime_smul_mem_frontier x.mem (sub_ne_zero.mpr hxξ)
      rwa [frontier_unitDiskDomain] at hfr⟩
    have haξ : a ≠ ξ := fun h ↦ by
      have hv : x.val + tE • (x.val - ξ.1) = ξ.1 := congrArg Subtype.val h
      have h0 : (1 + tE) • (x.val - ξ.1) = 0 := by
        have h1 : x.val + tE • (x.val - ξ.1) - ξ.1 = 0 := sub_eq_zero.mpr hv
        convert h1 using 1; module
      exact (smul_eq_zero.mp h0).elim (fun h' ↦ by linarith) (sub_ne_zero.mpr hxξ)
    let t₀ : ℝ := (1 / 2) * Real.log tE
    refine ⟨kleinChordLine a ξ haξ t₀, (isIsometricLine_kleinChordLine a ξ haξ t₀).isIsometricRay,
      ?_, tendsto_kleinChordLine_atTop a ξ haξ t₀⟩
    apply HilbertPoint.ext
    change (1 - kleinParam (0 + t₀)) • (x.val + tE • (x.val - ξ.1)) +
      kleinParam (0 + t₀) • ξ.1 = x.val
    have hp0 : kleinParam (0 + t₀) = tE / (1 + tE) := by
      rw [zero_add]; unfold kleinParam t₀
      rw [show 2 * ((1 / 2) * Real.log tE) = Real.log tE by ring, Real.exp_log htE]
    rw [hp0]
    have hden : 1 + tE ≠ 0 := by linarith
    have hc : (1 - tE / (1 + tE)) * tE - tE / (1 + tE) = 0 := by field_simp [hden]; ring
    calc (1 - tE / (1 + tE)) • (x.val + tE • (x.val - ξ.1)) + (tE / (1 + tE)) • ξ.1
        = x.val + ((1 - tE / (1 + tE)) * tE - tE / (1 + tE)) • (x.val - ξ.1) := by module
      _ = x.val := by rw [hc, zero_smul, add_zero]
  unique_ray_boundary {γ₁ γ₂ x ξ} h₁ h₂ h₁0 h₂0 ht₁ ht₂ t ht := by
    have : Metric.IsStraightSpace (HilbertPoint unitDiskDomain) := isStraightSpace_unitDisk
    obtain ⟨L₁, hL₁, hL₁_ext⟩ := GeodesicPlaneG123.isIsometricRay_extends_to_line h₁
    obtain ⟨L₂, hL₂, hL₂_ext⟩ := GeodesicPlaneG123.isIsometricRay_extends_to_line h₂
    obtain ⟨a₁, b₁, hab₁, t₁, rfl⟩ := klein_isIsometricLine_eq_kleinChordLine hL₁
    obtain ⟨a₂, b₂, hab₂, t₂, rfl⟩ := klein_isIsometricLine_eq_kleinChordLine hL₂
    have hL₁_top : Tendsto (fun s ↦ (kleinChordLine a₁ b₁ hab₁ t₁ s).val) atTop (𝓝 ξ.1) :=
      ht₁.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; simp [hL₁_ext s hs])
    have hL₂_top : Tendsto (fun s ↦ (kleinChordLine a₂ b₂ hab₂ t₂ s).val) atTop (𝓝 ξ.1) :=
      ht₂.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; simp [hL₂_ext s hs])
    have hb₁ : b₁ = ξ :=
      Subtype.ext (tendsto_nhds_unique (tendsto_kleinChordLine_atTop _ _ _ _) hL₁_top)
    have hb₂ : b₂ = ξ :=
      Subtype.ext (tendsto_nhds_unique (tendsto_kleinChordLine_atTop _ _ _ _) hL₂_top)
    subst b₁ b₂
    have hx₁ : (kleinChordLine a₁ ξ hab₁ t₁ 0).val = x.val :=
      congrArg HilbertPoint.val ((hL₁_ext 0 le_rfl).trans h₁0)
    have hx₂ : (kleinChordLine a₂ ξ hab₂ t₂ 0).val = x.val :=
      congrArg HilbertPoint.val ((hL₂_ext 0 le_rfl).trans h₂0)
    have hcol_exit : ∀ (a : CirclePt) (ha : a ≠ ξ) (s₀ : ℝ),
        (kleinChordLine a ξ ha s₀ 0).val = x.val →
        a.1 = x.val + unitDiskDomain.rayExitTime x.val (x.val - ξ.1) • (x.val - ξ.1) ∧
          kleinParam s₀ = unitDiskDomain.rayExitTime x.val (x.val - ξ.1) /
            (1 + unitDiskDomain.rayExitTime x.val (x.val - ξ.1)) := by
      intro a ha s₀ hx0
      change (1 - kleinParam (0 + s₀)) • a.1 + kleinParam (0 + s₀) • ξ.1 = x.val at hx0
      rw [zero_add] at hx0
      set lam₀ := kleinParam s₀
      have hlam0 : 0 < lam₀ := kleinParam_pos s₀
      have hlam1 : lam₀ < 1 := kleinParam_lt_one s₀
      have hxb : x.val ≠ ξ.1 := fun h ↦ by
        have h1 : ‖x.val‖ < 1 := mem_ball_zero_iff.mp x.mem
        have h2 : ‖ξ.1‖ = 1 := circlePt_norm ξ
        rw [h] at h1; linarith
      have ha_eq : a.1 = x.val + (lam₀ / (1 - lam₀)) • (x.val - ξ.1) := by
        have h1 : (1 - lam₀) • (a.1 - x.val) = lam₀ • (x.val - ξ.1) := by
          calc (1 - lam₀) • (a.1 - x.val)
              = ((1 - lam₀) • a.1 + lam₀ • ξ.1) - x.val + lam₀ • (x.val - ξ.1) := by module
            _ = lam₀ • (x.val - ξ.1) := by rw [hx0, sub_self, zero_add]
        have h2 : a.1 - x.val = (lam₀ / (1 - lam₀)) • (x.val - ξ.1) := by
          rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ (by linarith)]
        linear_combination h2
      have htE : unitDiskDomain.rayExitTime x.val (x.val - ξ.1) = lam₀ / (1 - lam₀) :=
        (unitDiskDomain.eq_rayExitTime_of_mem_frontier x.mem (sub_ne_zero.mpr hxb)
          (div_pos hlam0 (sub_pos.mpr hlam1)).le (by
            rw [frontier_unitDiskDomain, ← ha_eq]; exact a.2)).symm
      refine ⟨htE.symm ▸ ha_eq, ?_⟩
      rw [htE]; field_simp [show 1 - lam₀ ≠ 0 by linarith]; ring
    obtain ⟨ha₁_eq, ht₁_eq⟩ := hcol_exit a₁ hab₁ t₁ hx₁
    obtain ⟨ha₂_eq, ht₂_eq⟩ := hcol_exit a₂ hab₂ t₂ hx₂
    have ha_eq : a₁ = a₂ := Subtype.ext (ha₁_eq.trans ha₂_eq.symm)
    have ht_eq : t₁ = t₂ := kleinParam_strictMono.injective (ht₁_eq.trans ht₂_eq.symm)
    subst ha_eq ht_eq
    rw [← hL₁_ext t ht, ← hL₂_ext t ht]

/-- The visual compactification map of `kleinDiskPlane` sends each point to its complex
coordinate. -/
@[simp]
theorem kleinDiskPlane_homeo_emb (x : HilbertPoint unitDiskDomain) :
    (kleinDiskPlane.homeo (kleinDiskPlane.emb x) : ℂ) = x.val := by
  rfl

/-- The disk coordinate map of `kleinDiskPlane` is simply the underlying complex coordinate. -/
theorem kleinDiskPlane_diskMap_apply (x : HilbertPoint unitDiskDomain) :
    kleinDiskPlane.diskMap x = x.val := by
  rw [GeodesicPlaneG123.diskMap_apply, kleinDiskPlane_homeo_emb]

private lemma euclideanCurveSystem_line_image_eq_chord (a b : CirclePt) (hab : a ≠ b) :
    (euclideanCurveSystem.line hab).image = (euclideanChord a b hab).image := by
  set c := euclideanCurveSystem.line hab
  have htr : c.diskTrace = (euclideanChord a b hab).diskTrace := by
    ext z
    constructor
    · intro hz
      let zPt : DiskPt := ⟨z, hz.2⟩
      have hproj : euclideanCurveSystem.projPt zPt a = b :=
        euclideanCurveSystem.projPt_eq_of_represents (euclideanCurveSystem.line_represents hab)
          hz.1 (euclideanCurveSystem.line_endpoints hab)
      obtain ⟨s, hs1, hs_eq⟩ := euclideanCurveSystem_projPt_collinear zPt a
      rw [hproj] at hs_eq
      have hts : (1 / s) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by linarith)).mpr hs1⟩
      rw [(euclideanChord a b hab).diskTrace_eq_image_Ioo]
      refine ⟨⟨1 / s, hts.1.le, hts.2.le⟩, ⟨hts.1, hts.2⟩, ?_⟩
      rw [euclideanChord_apply]
      change (1 - 1 / s) • a.1 + (1 / s) • b.1 = z
      rw [hs_eq]
      have hs0 : s ≠ 0 := by linarith
      calc (1 - 1 / s) • a.1 + (1 / s) • (a.1 + s • (z - a.1))
          = a.1 + ((1 / s) * s) • (z - a.1) := by rw [smul_add, smul_smul]; module
        _ = z := by rw [one_div_mul_cancel hs0, one_smul, add_sub_cancel]
    · intro hz
      rw [(euclideanChord a b hab).diskTrace_eq_image_Ioo] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      have hu0 : (0 : ℝ) < (u : ℝ) := hu.1
      have hu1 : (u : ℝ) < 1 := hu.2
      have hmemD : (euclideanChord a b hab).toFun u ∈ Disk2D :=
        (euclideanChord a b hab).toFun_mem_disk_of_mem_Ioo hu
      let zPt : DiskPt := ⟨(euclideanChord a b hab).toFun u, hmemD⟩
      set η := euclideanCurveSystem.projPt zPt a
      obtain ⟨s, hs1, hs_eq⟩ := euclideanCurveSystem_projPt_collinear zPt a
      have hz_sub : zPt.1 - a.1 = (u : ℝ) • (b.1 - a.1) := by
        change (euclideanChord a b hab).toFun u - a.1 = (u : ℝ) • (b.1 - a.1)
        rw [euclideanChord_apply]; module
      have hη_eq : η.1 = (1 - s * (u : ℝ)) • a.1 + (s * (u : ℝ)) • b.1 := by
        rw [hs_eq, hz_sub, smul_smul]; module
      have hnorm : ‖η.1‖ ^ 2 = 1 := by rw [circlePt_norm η, one_pow]
      rw [hη_eq, norm_sq_affineCombo_circlePt] at hnorm
      have hba : 0 < ‖b.1 - a.1‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab.symm)))
      have hsu : s * (u : ℝ) = 1 := by
        have hmul : (s * (u : ℝ)) * (s * (u : ℝ) - 1) * ‖b.1 - a.1‖ ^ 2 = 0 := by linarith
        have h1 : (s * (u : ℝ)) * (s * (u : ℝ) - 1) = 0 :=
          (mul_eq_zero.mp hmul).resolve_right hba.ne'
        have h2 : s * (u : ℝ) - 1 = 0 :=
          (mul_eq_zero.mp h1).resolve_left (mul_pos (by linarith) hu0).ne'
        linarith
      have hηb : η = b := Subtype.ext (by rw [hη_eq, hsu]; module)
      have himg : (euclideanCurveSystem.curveFrom zPt a).image = c.image := by
        refine euclideanCurveSystem.unique_of_circle'
          (euclideanCurveSystem.curveFrom_represents zPt a)
          (euclideanCurveSystem.line_represents hab) hab ?_
          (euclideanCurveSystem.line_endpoints hab)
        rw [ProperDiskCurve.endpoints_def, euclideanCurveSystem.curveFrom_startPt,
          ← CurveSystem.projPt_def]
        change ({a, η} : Set CirclePt) = {a, b}
        rw [hηb]
      exact ⟨himg ▸ euclideanCurveSystem.mem_curveFrom zPt a, hmemD⟩
  rw [GeodesicPlaneG123.properDiskCurve_image_eq_closure_diskTrace c,
    GeodesicPlaneG123.properDiskCurve_image_eq_closure_diskTrace (euclideanChord a b hab), htr]

/-- The curve system induced by the Klein hyperbolic plane `kleinDiskPlane` has the exact same
represented curves as `euclideanCurveSystem`. -/
theorem kleinDiskPlane_represents_iff_euclideanCurveSystem (c : ProperDiskCurve) :
    kleinDiskPlane.toCurveSystem.Represents c ↔ euclideanCurveSystem.Represents c := by
  constructor
  · intro hc
    obtain ⟨c₀, hc₀, himg⟩ := (CurveSystem.represents_def _ _).mp hc
    rw [GeodesicPlaneG123.mem_toCurveSystem_curves_iff] at hc₀
    obtain ⟨γ, hγ, htr, _, _⟩ := hc₀
    obtain ⟨a, b, hab, t₀, rfl⟩ := klein_isIsometricLine_eq_kleinChordLine hγ
    have htr_eq : c₀.diskTrace = (euclideanChord a b hab).diskTrace := by
      rw [htr, ← range_kleinChordLine_val a b hab t₀, ← Set.range_comp]
      simp [Function.comp_def]
    have hc₀_img : c₀.image = (euclideanChord a b hab).image := by
      rw [GeodesicPlaneG123.properDiskCurve_image_eq_closure_diskTrace c₀,
        GeodesicPlaneG123.properDiskCurve_image_eq_closure_diskTrace (euclideanChord a b hab),
        htr_eq]
    exact (euclideanCurveSystem.line_represents hab).of_image_eq
      (himg.trans (hc₀_img.trans (euclideanCurveSystem_line_image_eq_chord a b hab).symm))
  · intro hc
    have hne : c.startPt ≠ c.endPt := c.startPt_ne_endPt
    have himg_line : c.image = (euclideanCurveSystem.line hne).image :=
      euclideanCurveSystem.unique_of_circle' hc (euclideanCurveSystem.line_represents hne) hne
        (ProperDiskCurve.endpoints_def c) (euclideanCurveSystem.line_endpoints hne)
    have himg : c.image = (euclideanChord c.startPt c.endPt hne).image :=
      himg_line.trans (euclideanCurveSystem_line_image_eq_chord c.startPt c.endPt hne)
    rw [CurveSystem.represents_def]
    refine ⟨euclideanChord c.startPt c.endPt hne, ?_, himg⟩
    rw [GeodesicPlaneG123.mem_toCurveSystem_curves_iff]
    refine ⟨kleinChordLine c.startPt c.endPt hne 0,
      isIsometricLine_kleinChordLine c.startPt c.endPt hne 0, ?_, ?_, ?_⟩
    · rw [← range_kleinChordLine_val c.startPt c.endPt hne 0, ← Set.range_comp]
      simp [Function.comp_def]
    · simpa using tendsto_kleinChordLine_atBot c.startPt c.endPt hne 0
    · simpa using tendsto_kleinChordLine_atTop c.startPt c.endPt hne 0

end KleinDiskNonVacuity

end Papers.arxiv_2311_05968
