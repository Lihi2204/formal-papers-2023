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

public import Papers.arxiv_2311_05968.CurveTransversality

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Compactness.Compact

/-!
# Continuity of Boundary Projections and Supporting Maps for Convex Polygons

Formalizes Section 3 (projection continuity Lemma `contin`, convex polygons in $\mathbb{D}^2$,
side-line disjointness $\sigma_i \cap P = \emptyset$, and continuity of the supporting boundary
maps $g_1, g_2$ in Lemma `continn`) of Charalampos Charitos, Ioannis Papadoperakis, and Georgios
Tsapogas, *Geometries on Polygons in the unit disc* (`arXiv:2311.05968`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2311_05968.projMap`, `Papers.arxiv_2311_05968.projAt`,
  `Papers.arxiv_2311_05968.projFrom`, `Papers.arxiv_2311_05968.continuous_projMap`,
  `Papers.arxiv_2311_05968.projAtHomeomorph`: the boundary projection $f(x, \theta) = x_\theta$,
  its joint continuity (Lemma `contin`), and the involutive homeomorphism $f_x$.
- `Papers.arxiv_2311_05968.mem_cwSide_line_iff_projPt_mem_openCwArc`,
  `Papers.arxiv_2311_05968.mem_ccwSide_line_iff_projPt_mem_openCwArc`,
  `Papers.arxiv_2311_05968.mem_diskTrace_line_iff_projPt_eq`,
  `Papers.arxiv_2311_05968.isConvex_cwSide`, `Papers.arxiv_2311_05968.isConvex_ccwSide`,
  `Papers.arxiv_2311_05968.isConvex_cwClosedSide_inter_disk`,
  `Papers.arxiv_2311_05968.isConvex_ccwClosedSide_inter_disk`: half-disk separation via boundary
  projections and $\mathcal{C}$-convexity of open and closed half-disks.
- `Papers.arxiv_2311_05968.ConvexPolygonInDisk`,
  `Papers.arxiv_2311_05968.ConvexPolygonInDisk.sideLine_disjoint_carrier`: convex polygons in
  $\mathbb{D}^2$, compactness of closure, connectedness, and side-line disjointness
  $\sigma_i \cap P = \emptyset$.
- `Papers.arxiv_2311_05968.ConvexPolygonInDisk.supportRight`,
  `Papers.arxiv_2311_05968.ConvexPolygonInDisk.supportLeft`,
  `Papers.arxiv_2311_05968.ConvexPolygonInDisk.strictCyclicOrder4_support_projPt`,
  `Papers.arxiv_2311_05968.ConvexPolygonInDisk.support_minimal_and_unique`,
  `Papers.arxiv_2311_05968.ConvexPolygonInDisk.sideLine_other_endpoint_eq_support`,
  `Papers.arxiv_2311_05968.ConvexPolygonInDisk.continuous_supportRight`,
  `Papers.arxiv_2311_05968.ConvexPolygonInDisk.continuous_supportLeft`: the supporting boundary
  maps $g_2(\theta) = \eta_\theta$ and $g_1(\theta) = \xi_\theta$, minimality and uniqueness,
  side-line support characterization, and continuity (Lemma `continn`).
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

/-! ### 1. Private Circle-Order and Rotation Helpers -/

private lemma cwArcLen_inj_right {θ u v : CirclePt} (h : cwArcLen θ u = cwArcLen θ v) :
    u = v := by
  have hadd := cwArcLen_add_of_le (le_of_eq h)
  exact cwArcLen_eq_zero_iff.mp (by linarith)

private lemma mem_cwArc_iff_cwArcLen_between {θ u v w : CirclePt}
    (huv : cwArcLen θ u ≤ cwArcLen θ v) :
    w ∈ cwArc u v ↔ cwArcLen θ u ≤ cwArcLen θ w ∧ cwArcLen θ w ≤ cwArcLen θ v := by
  have hadd_uv := cwArcLen_add_of_le huv
  rw [mem_cwArc_iff_le]
  constructor
  · intro hle
    have hge : cwArcLen θ u ≤ cwArcLen θ w := by
      by_contra hlt; push Not at hlt
      have hadd_wu := cwArcLen_add_of_le hlt.le
      have hsymm := cwArcLen_add_symm (show u ≠ w from fun e ↦ by subst e; exact hlt.false)
      linarith [cwArcLen_nonneg θ w, cwArcLen_lt_two_pi θ v]
    have hadd_uw := cwArcLen_add_of_le hge
    exact ⟨hge, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hadd_uw := cwArcLen_add_of_le h1
    linarith

private lemma mem_openCwArc_iff_cwArcLen_between {θ u v w : CirclePt}
    (huv : cwArcLen θ u < cwArcLen θ v) :
    w ∈ openCwArc u v ↔ cwArcLen θ u < cwArcLen θ w ∧ cwArcLen θ w < cwArcLen θ v := by
  have hadd_uv := cwArcLen_add_of_le huv.le
  rw [mem_openCwArc_iff]
  constructor
  · rintro ⟨hpos, hlt⟩
    have hmem := (mem_cwArc_iff_cwArcLen_between huv.le).mp (mem_cwArc_iff_le.mpr hlt.le)
    have hadd_uw := cwArcLen_add_of_le hmem.1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hadd_uw := cwArcLen_add_of_le h1.le
    exact ⟨by linarith, by linarith⟩

private lemma mem_openCwArc_iff_cwArcLen_outside {θ u v w : CirclePt}
    (hvu : cwArcLen θ v < cwArcLen θ u) :
    w ∈ openCwArc u v ↔ cwArcLen θ w < cwArcLen θ v ∨ cwArcLen θ u < cwArcLen θ w := by
  have hne : u ≠ v := fun e ↦ by subst e; exact hvu.false
  have hnot_iff : w ∈ openCwArc u v ↔ w ∉ cwArc v u := by
    by_cases hwu : w = u
    · subst hwu
      exact ⟨fun h ↦ (openCwArc.ne_left h rfl).elim, fun h ↦ (h (right_mem_cwArc _ _)).elim⟩
    · by_cases hwv : w = v
      · subst hwv
        exact ⟨fun h ↦ (openCwArc.ne_right h rfl).elim, fun h ↦ (h (left_mem_cwArc _ _)).elim⟩
      · have hopen_cw : w ∈ openCwArc u v ↔ w ∈ cwArc u v := by
          rw [mem_openCwArc_iff, mem_cwArc_iff_le]
          refine ⟨fun h ↦ h.2.le, fun hle ↦ ⟨cwArcLen_pos_iff.mpr (Ne.symm hwu),
            lt_of_le_of_ne hle (fun e ↦ hwv (cwArcLen_inj_right e))⟩⟩
        rw [hopen_cw]
        exact (not_mem_cwArc_iff hne.symm hwv hwu).symm
  rw [hnot_iff, mem_cwArc_iff_cwArcLen_between hvu.le]
  constructor
  · intro hnot
    by_cases h1 : cwArcLen θ w < cwArcLen θ v
    · exact Or.inl h1
    · right; push Not at h1
      by_contra h2; push Not at h2
      exact hnot ⟨h1, h2⟩
  · rintro (h1 | h2) ⟨ha, hb⟩ <;> linarith

private lemma mem_openCwArc_symm_iff {θ u w : CirclePt} (h : θ ≠ u) :
    w ∈ openCwArc u θ ↔ cwArcLen θ u < cwArcLen θ w := by
  have hlt : cwArcLen θ θ < cwArcLen θ u := by rw [cwArcLen_self]; exact cwArcLen_pos_iff.mpr h
  rw [mem_openCwArc_iff_cwArcLen_outside hlt, cwArcLen_self]
  exact ⟨fun h1 ↦ h1.resolve_left (not_lt.mpr (cwArcLen_nonneg θ w)), Or.inr⟩

private lemma strictCyclicOrder4_iff_cwArcLen {θ a b c : CirclePt} :
    StrictCyclicOrder4 θ a b c ↔
      0 < cwArcLen θ a ∧ cwArcLen θ a < cwArcLen θ b ∧ cwArcLen θ b < cwArcLen θ c := by
  constructor
  · intro h
    have hcyc : cwArcLen θ a + cwArcLen a b + cwArcLen b c + cwArcLen c θ = 2 * Real.pi := h.1
    have ⟨h1, h2, h3, h4⟩ := h.2
    have hab : cwArcLen θ a + cwArcLen a b = cwArcLen θ b := by
      rcases cwArcLen_add_cases θ a b with ⟨_, heq⟩ | ⟨_, hgt⟩
      · exact heq
      · exfalso; linarith [cwArcLen_nonneg θ b]
    have hbc : cwArcLen θ b + cwArcLen b c = cwArcLen θ c := by
      rcases cwArcLen_add_cases θ b c with ⟨_, heq⟩ | ⟨_, hgt⟩
      · exact heq
      · exfalso; linarith [cwArcLen_nonneg θ c]
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨ha, hab, hbc⟩
    rw [strictCyclicOrder4_iff_mem_openCwArc]
    have hθb : θ ≠ b := cwArcLen_pos_iff.mp (ha.trans hab)
    exact ⟨hθb, mem_openCwArc_iff.mpr ⟨ha, hab⟩, (mem_openCwArc_symm_iff hθb).mpr hbc⟩

private lemma isOpen_openCwArc (a b : CirclePt) : IsOpen (openCwArc a b) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hcont : ContinuousAt (fun u : CirclePt ↦ cwArcLen a u) w :=
    (continuousAt_cwArcLen (openCwArc.ne_left hw).symm).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hpre : (fun u : CirclePt ↦ cwArcLen a u) ⁻¹' Ioo 0 (cwArcLen a b) ∈ 𝓝 w :=
    hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (mem_openCwArc_iff.mp hw))
  have heq : (fun u : CirclePt ↦ cwArcLen a u) ⁻¹' Ioo 0 (cwArcLen a b) = openCwArc a b := by
    ext u; exact (mem_openCwArc_iff (θ₁ := a) (θ₂ := b) (θ := u)).symm
  rwa [heq] at hpre

private noncomputable def rotateCw (θ : CirclePt) (t : ℝ) : CirclePt :=
  ⟨θ.1 * Complex.exp (-(Complex.I * (t : ℂ))), by
    rw [mem_sphere_zero_iff_norm, norm_mul, circlePt_norm, one_mul,
      show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]⟩

private lemma continuous_rotateCw : Continuous (fun p : CirclePt × ℝ ↦ rotateCw p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine (continuous_subtype_val.comp continuous_fst).mul ?_
  exact Complex.continuous_exp.comp
    (Continuous.neg (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))

private lemma rotateCw_cwArcLen (θ η : CirclePt) : rotateCw θ (cwArcLen θ η) = η := by
  apply Subtype.ext
  change θ.1 * Complex.exp (-(Complex.I * (cwArcLen θ η : ℂ))) = η.1
  rw [Complex.exp_neg, exp_I_mul_cwArcLen, inv_div, mul_div_cancel₀ η.1 (circlePt_ne_zero θ)]

private lemma cwArcLen_rotateCw (θ : CirclePt) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * Real.pi)) :
    cwArcLen θ (rotateCw θ t) = t := by
  refine (eq_cwArcLen_of_mem_Ico ht ?_).symm
  change Complex.exp (Complex.I * (t : ℂ)) =
    θ.1 / (θ.1 * Complex.exp (-(Complex.I * (t : ℂ))))
  rw [div_mul_eq_div_div, div_self (circlePt_ne_zero θ), one_div, ← Complex.exp_neg, neg_neg]

private lemma dist_le_cwArcLen (u v : CirclePt) : dist u v ≤ cwArcLen u v := by
  set t := cwArcLen u v
  have ht : 0 ≤ t := cwArcLen_nonneg u v
  have hdist : dist u v = ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hmul : u.1 - v.1 = (u.1 / v.1 - 1) * v.1 := by
      rw [sub_mul, div_mul_cancel₀ _ (circlePt_ne_zero v), one_mul]
    rw [hmul, norm_mul, circlePt_norm, mul_one, ← exp_I_mul_cwArcLen u v, mul_comm]
  rw [hdist, Complex.exp_mul_I]
  have hre : ((Complex.cos t + Complex.sin t * Complex.I) - 1).re = Real.cos t - 1 := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : ((Complex.cos t + Complex.sin t * Complex.I) - 1).im = Real.sin t := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hsq : ‖Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1‖ ^ 2 =
      4 * Real.sin (t / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      have ht2 : 2 * (t / 2) = t := by ring
      rw [ht2] at h2; nlinarith
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith
  have hsin : |Real.sin (t / 2)| ≤ t / 2 :=
    Real.abs_sin_le_abs.trans (abs_of_nonneg (by linarith)).le
  have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2))]; nlinarith [abs_nonneg (Real.sin (t / 2))]
  have hle_sq : ‖Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1‖ ^ 2 ≤ t ^ 2 := by
    rw [hsq]; nlinarith
  nlinarith [norm_nonneg (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1)]

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.inf' hs (fun i ↦ f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_cons_self i t)
    have h2 : Continuous (fun a ↦ t.inf' ht (fun j ↦ f j a)) :=
      ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))
    convert h1.min h2 using 1
    ext a; rw [Finset.inf'_cons]

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_cons_self i t)
    have h2 : Continuous (fun a ↦ t.sup' ht (fun j ↦ f j a)) :=
      ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))
    convert h1.max h2 using 1
    ext a; rw [Finset.sup'_cons]

/-! ### 2. Half-Disk Separation via Boundary Projections and `𝒞`-Convexity -/

private lemma line_ccwSide_eq_line_symm_cwSide (𝒞 : CurveSystem) {θ ξ : CirclePt} (h : θ ≠ ξ) :
    (𝒞.line h).ccwSide = (𝒞.line h.symm).cwSide := by
  rw [← ProperDiskCurve.cwSide_reverse]
  exact ProperDiskCurve.cwSide_eq_of_image_eq_same_start
    (by rw [ProperDiskCurve.image_reverse, 𝒞.line_image_symm h]) (by simp)

/-- An interior point lies on the line $(\theta, \xi)$ if and only if its projection from $\theta$
equals $\xi$. -/
theorem mem_diskTrace_line_iff_projPt_eq (𝒞 : CurveSystem) {θ ξ : CirclePt} (h : θ ≠ ξ)
    (x : DiskPt) :
    x.1 ∈ (𝒞.line h).diskTrace ↔ 𝒞.projPt x θ = ξ := by
  constructor
  · intro hx
    exact 𝒞.projPt_eq_of_represents (𝒞.line_represents h) hx.1 (𝒞.line_endpoints h)
  · intro hproj
    have himg : (𝒞.curveFrom x θ).image = (𝒞.line h).image := by
      refine 𝒞.unique_of_circle' (𝒞.curveFrom_represents x θ) (𝒞.line_represents h) h ?_
        (𝒞.line_endpoints h)
      rw [ProperDiskCurve.endpoints_def, 𝒞.curveFrom_startPt, ← CurveSystem.projPt_def, hproj]
    exact ⟨himg ▸ 𝒞.mem_curveFrom x θ, x.2⟩

private lemma mem_cwSide_line_of_projPt_mem_openCwArc (𝒞 : CurveSystem) {θ ξ : CirclePt}
    (h : θ ≠ ξ) {x : DiskPt} (harc : 𝒞.projPt x θ ∈ openCwArc θ ξ) :
    x.1 ∈ (𝒞.line h).cwSide := by
  set L := 𝒞.line h
  set c := 𝒞.curveFrom x θ
  have hdisj : L.diskTrace ∩ c.diskTrace = ∅ := by
    rw [ProperDiskCurve.diskTrace_eq_of_image_eq (𝒞.curveFrom_image_eq_line x θ)]
    exact (𝒞.property_C5 h (𝒞.projPt_ne_self x θ).symm (openCwArc.ne_right harc).symm).1
  have hsub : c.diskTrace ⊆ L.cwSide ∪ L.ccwSide := fun z hz ↦ by
    rw [← L.disk_sdiff_image_eq_union]
    exact ⟨hz.2, fun hzL ↦ Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨⟨hzL, hz.2⟩, hz⟩⟩
  obtain ⟨δ, hδ, hnear⟩ := ProperDiskCurve.eventually_mem_cwSide_at_one (c₁ := L) (c₂ := c)
    (by rw [𝒞.line_startPt h, 𝒞.line_endPt h]; exact harc)
  let t : I := ⟨max (1 - δ / 2) (1 / 2), le_trans (by norm_num) (le_max_right _ _),
    max_le (by linarith) (by norm_num)⟩
  have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have ht1 : (t : ℝ) < 1 := max_lt (by linarith) (by norm_num)
  have hmeet : (c.diskTrace ∩ L.cwSide).Nonempty :=
    ⟨c.toFun t, ⟨⟨t, rfl⟩, c.toFun_mem_disk_of_mem_Ioo ⟨ht0, ht1⟩⟩,
      hnear t (lt_of_lt_of_le (by linarith) (le_max_left _ _)) ht1⟩
  exact c.isConnected_diskTrace.isPreconnected.subset_left_of_subset_union
    L.cwSide_isOpen L.ccwSide_isOpen L.disjoint_cwSide_ccwSide hsub hmeet
    ⟨𝒞.mem_curveFrom x θ, x.2⟩

private lemma mem_ccwSide_line_of_projPt_mem_openCwArc (𝒞 : CurveSystem) {θ ξ : CirclePt}
    (h : θ ≠ ξ) {x : DiskPt} (harc : 𝒞.projPt x θ ∈ openCwArc ξ θ) :
    x.1 ∈ (𝒞.line h).ccwSide := by
  set L := 𝒞.line h
  set c := 𝒞.curveFrom x θ
  have hdisj : L.diskTrace ∩ c.diskTrace = ∅ := by
    rw [ProperDiskCurve.diskTrace_eq_of_image_eq (𝒞.curveFrom_image_eq_line x θ)]
    exact (𝒞.property_C5 h (𝒞.projPt_ne_self x θ).symm (openCwArc.ne_left harc).symm).1
  have hsub : c.diskTrace ⊆ L.cwSide ∪ L.ccwSide := fun z hz ↦ by
    rw [← L.disk_sdiff_image_eq_union]
    exact ⟨hz.2, fun hzL ↦ Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨⟨hzL, hz.2⟩, hz⟩⟩
  obtain ⟨δ, hδ, hnear⟩ := ProperDiskCurve.eventually_mem_ccwSide_at_one (c₁ := L) (c₂ := c)
    (by rw [𝒞.line_startPt h, 𝒞.line_endPt h]; exact harc)
  let t : I := ⟨max (1 - δ / 2) (1 / 2), le_trans (by norm_num) (le_max_right _ _),
    max_le (by linarith) (by norm_num)⟩
  have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have ht1 : (t : ℝ) < 1 := max_lt (by linarith) (by norm_num)
  have hmeet : (c.diskTrace ∩ L.ccwSide).Nonempty :=
    ⟨c.toFun t, ⟨⟨t, rfl⟩, c.toFun_mem_disk_of_mem_Ioo ⟨ht0, ht1⟩⟩,
      hnear t (lt_of_lt_of_le (by linarith) (le_max_left _ _)) ht1⟩
  exact c.isConnected_diskTrace.isPreconnected.subset_right_of_subset_union
    L.cwSide_isOpen L.ccwSide_isOpen L.disjoint_cwSide_ccwSide hsub hmeet
    ⟨𝒞.mem_curveFrom x θ, x.2⟩

/-- An interior point lies in the clockwise open half-disk of $(\theta, \xi)$ if and only if its
projection from $\theta$ lies in the open clockwise arc from $\theta$ to $\xi$. -/
theorem mem_cwSide_line_iff_projPt_mem_openCwArc (𝒞 : CurveSystem) {θ ξ : CirclePt}
    (h : θ ≠ ξ) (x : DiskPt) :
    x.1 ∈ (𝒞.line h).cwSide ↔ 𝒞.projPt x θ ∈ openCwArc θ ξ := by
  refine ⟨fun hx ↦ ?_, mem_cwSide_line_of_projPt_mem_openCwArc 𝒞 h⟩
  have hy_ne_θ : 𝒞.projPt x θ ≠ θ := 𝒞.projPt_ne_self x θ
  have hy_ne_ξ : 𝒞.projPt x θ ≠ ξ := fun heq ↦
    disjoint_left.mp (𝒞.line h).cwSide_disjoint_image hx
      ((mem_diskTrace_line_iff_projPt_eq 𝒞 h x).mpr heq).1
  rcases (cwArc_union_cwArc_symm h ▸ mem_univ (𝒞.projPt x θ)) with h1 | h2
  · exact ⟨h1, by simp [hy_ne_θ, hy_ne_ξ]⟩
  · exfalso
    exact disjoint_left.mp (𝒞.line h).disjoint_cwSide_ccwSide hx
      (mem_ccwSide_line_of_projPt_mem_openCwArc 𝒞 h ⟨h2, by simp [hy_ne_θ, hy_ne_ξ]⟩)

/-- An interior point lies in the counterclockwise open half-disk of $(\theta, \xi)$ if and only if
its projection from $\theta$ lies in the open clockwise arc from $\xi$ to $\theta$. -/
theorem mem_ccwSide_line_iff_projPt_mem_openCwArc (𝒞 : CurveSystem) {θ ξ : CirclePt}
    (h : θ ≠ ξ) (x : DiskPt) :
    x.1 ∈ (𝒞.line h).ccwSide ↔ 𝒞.projPt x θ ∈ openCwArc ξ θ := by
  refine ⟨fun hx ↦ ?_, mem_ccwSide_line_of_projPt_mem_openCwArc 𝒞 h⟩
  have hy_ne_θ : 𝒞.projPt x θ ≠ θ := 𝒞.projPt_ne_self x θ
  have hy_ne_ξ : 𝒞.projPt x θ ≠ ξ := fun heq ↦
    disjoint_left.mp (𝒞.line h).ccwSide_disjoint_image hx
      ((mem_diskTrace_line_iff_projPt_eq 𝒞 h x).mpr heq).1
  rcases (cwArc_union_cwArc_symm h ▸ mem_univ (𝒞.projPt x θ)) with h1 | h2
  · exfalso
    exact disjoint_left.mp (𝒞.line h).disjoint_cwSide_ccwSide
      (mem_cwSide_line_of_projPt_mem_openCwArc 𝒞 h ⟨h1, by simp [hy_ne_θ, hy_ne_ξ]⟩) hx
  · exact ⟨h2, by simp [hy_ne_θ, hy_ne_ξ]⟩

private lemma cwClosedSide_inter_disk_eq (c : ProperDiskCurve) :
    c.cwClosedSide ∩ Disk2D = c.cwSide ∪ c.diskTrace := by
  ext z
  simp only [mem_inter_iff, mem_union, ProperDiskCurve.diskTrace_def]
  rw [← c.closure_cwSide, closure_eq_interior_union_frontier, c.cwSide_isOpen.interior_eq,
    c.frontier_cwSide]
  constructor
  · rintro ⟨hz | (⟨θ, _, rfl⟩ | hzi), hzD⟩
    · exact Or.inl hz
    · exfalso; linarith [circlePt_norm θ, mem_ball_zero_iff.mp hzD]
    · exact Or.inr ⟨hzi, hzD⟩
  · rintro (hz | ⟨hzi, hzD⟩)
    · exact ⟨Or.inl hz, c.cwSide_subset_disk hz⟩
    · exact ⟨Or.inr (Or.inr hzi), hzD⟩

private lemma ccwClosedSide_inter_disk_eq (c : ProperDiskCurve) :
    c.ccwClosedSide ∩ Disk2D = c.ccwSide ∪ c.diskTrace := by
  simpa using cwClosedSide_inter_disk_eq c.reverse

/-- The open clockwise half-disk of any curve in `𝒞` is `𝒞`-convex. -/
theorem isConvex_cwSide (𝒞 : CurveSystem) {c : ProperDiskCurve} (hc : 𝒞.Represents c) :
    𝒞.IsConvex c.cwSide := by
  refine ⟨c.cwSide_subset_disk, fun x y hx hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp [hx]
  · set d := 𝒞.curveThrough hxy
    have hd_rep : 𝒞.Represents d := 𝒞.curveThrough_represents hxy
    have hne_img : d.image ≠ c.image := fun heq ↦
      disjoint_left.mp c.cwSide_disjoint_image hx (heq ▸ 𝒞.left_mem_curveThrough hxy)
    obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
    have hseg_eq : 𝒞.seg x y = d.subsegment s t :=
      𝒞.seg_eq_subsegment_of_represents hd_rep hs ht
    have hno_inter : ∀ u ∈ uIcc s t, d.toFun u ∉ c.image := by
      intro u hu huc
      have hs_ioo : s ∈ Ioo (0 : I) 1 := (d.toFun_mem_disk_iff s).mp (hs ▸ x.2)
      have ht_ioo : t ∈ Ioo (0 : I) 1 := (d.toFun_mem_disk_iff t).mp (ht ▸ y.2)
      have hu_ioo : u ∈ Ioo (0 : I) 1 :=
        ⟨lt_of_lt_of_le (lt_min hs_ioo.1 ht_ioo.1) hu.1,
         lt_of_le_of_lt hu.2 (max_lt hs_ioo.2 ht_ioo.2)⟩
      have hus : u ≠ s := fun e ↦ disjoint_left.mp c.cwSide_disjoint_image hx (hs ▸ e ▸ huc)
      have hut : u ≠ t := fun e ↦ disjoint_left.mp c.cwSide_disjoint_image hy (ht ▸ e ▸ huc)
      have hsub := 𝒞.inter_subsingleton_of_image_ne hd_rep hc hne_img
      have hleft_sub : d.toFun '' Ioo (0 : I) u ⊆ c.cwSide ∪ c.ccwSide := by
        rintro _ ⟨v, hv, rfl⟩
        rw [← c.disk_sdiff_image_eq_union]
        refine ⟨d.toFun_mem_disk_of_mem_Ioo ⟨hv.1, hv.2.trans hu_ioo.2⟩, fun hvc ↦ ?_⟩
        exact hv.2.ne (d.injective_toFun (hsub ⟨⟨v, rfl⟩, hvc⟩ ⟨⟨u, rfl⟩, huc⟩))
      have hright_sub : d.toFun '' Ioo u (1 : I) ⊆ c.cwSide ∪ c.ccwSide := by
        rintro _ ⟨v, hv, rfl⟩
        rw [← c.disk_sdiff_image_eq_union]
        refine ⟨d.toFun_mem_disk_of_mem_Ioo ⟨hu_ioo.1.trans hv.1, hv.2⟩, fun hvc ↦ ?_⟩
        exact hv.1.ne' (d.injective_toFun (hsub ⟨⟨v, rfl⟩, hvc⟩ ⟨⟨u, rfl⟩, huc⟩))
      have hmeet_both : (d.toFun '' Ioo (0 : I) u ∩ c.cwSide).Nonempty ∧
          (d.toFun '' Ioo u (1 : I) ∩ c.cwSide).Nonempty := by
        rcases mem_uIcc.mp hu with ⟨hsu, hut'⟩ | ⟨htu, hus'⟩
        · exact ⟨⟨x.1, ⟨s, ⟨hs_ioo.1, lt_of_le_of_ne hsu hus.symm⟩, hs⟩, hx⟩,
            ⟨y.1, ⟨t, ⟨lt_of_le_of_ne hut' hut, ht_ioo.2⟩, ht⟩, hy⟩⟩
        · exact ⟨⟨y.1, ⟨t, ⟨ht_ioo.1, lt_of_le_of_ne htu hut.symm⟩, ht⟩, hy⟩,
            ⟨x.1, ⟨s, ⟨lt_of_le_of_ne hus' hus, hs_ioo.2⟩, hs⟩, hx⟩⟩
      have hleft_cw : d.toFun '' Ioo (0 : I) u ⊆ c.cwSide :=
        ((isConnected_Ioo hu_ioo.1).isPreconnected.image d.toFun
          d.continuous_toFun.continuousOn).subset_left_of_subset_union c.cwSide_isOpen
          c.ccwSide_isOpen c.disjoint_cwSide_ccwSide hleft_sub hmeet_both.1
      have hright_cw : d.toFun '' Ioo u (1 : I) ⊆ c.cwSide :=
        ((isConnected_Ioo hu_ioo.2).isPreconnected.image d.toFun
          d.continuous_toFun.continuousOn).subset_left_of_subset_union c.cwSide_isOpen
          c.ccwSide_isOpen c.disjoint_cwSide_ccwSide hright_sub hmeet_both.2
      have htr := 𝒞.property_C4 hd_rep hc hne_img
        ⟨d.toFun u, ⟨⟨u, rfl⟩, d.toFun_mem_disk_of_mem_Ioo hu_ioo⟩,
          ⟨huc, d.toFun_mem_disk_of_mem_Ioo hu_ioo⟩⟩
      rw [intersectsTransversely_def] at htr
      obtain ⟨z, hz_d, hz_ccw⟩ := htr.2
      obtain ⟨v, hv_ioo, rfl⟩ := (d.diskTrace_eq_image_Ioo ▸ hz_d)
      rcases lt_trichotomy v u with hlt | rfl | hgt
      · exact disjoint_left.mp c.disjoint_cwSide_ccwSide
          (hleft_cw ⟨v, ⟨hv_ioo.1, hlt⟩, rfl⟩) hz_ccw
      · exact disjoint_left.mp c.ccwSide_disjoint_image hz_ccw huc
      · exact disjoint_left.mp c.disjoint_cwSide_ccwSide
          (hright_cw ⟨v, ⟨hgt, hv_ioo.2⟩, rfl⟩) hz_ccw
    have hseg_sub : 𝒞.seg x y ⊆ c.cwSide ∪ c.ccwSide := fun z hz ↦ by
      rw [← c.disk_sdiff_image_eq_union]
      refine ⟨𝒞.seg_subset_disk x y hz, fun hzc ↦ ?_⟩
      rw [hseg_eq] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      exact hno_inter u hu hzc
    exact (𝒞.isConnected_seg x y).isPreconnected.subset_left_of_subset_union
      c.cwSide_isOpen c.ccwSide_isOpen c.disjoint_cwSide_ccwSide hseg_sub
      ⟨x.1, 𝒞.left_mem_seg x y, hx⟩

/-- The open counterclockwise half-disk of any curve in `𝒞` is `𝒞`-convex. -/
theorem isConvex_ccwSide (𝒞 : CurveSystem) {c : ProperDiskCurve} (hc : 𝒞.Represents c) :
    𝒞.IsConvex c.ccwSide := by
  simpa using isConvex_cwSide 𝒞 hc.reverse

/-- The closed clockwise half-disk intersected with $\mathbb{D}^2$ is `𝒞`-convex. -/
theorem isConvex_cwClosedSide_inter_disk (𝒞 : CurveSystem) {c : ProperDiskCurve}
    (hc : 𝒞.Represents c) :
    𝒞.IsConvex (c.cwClosedSide ∩ Disk2D) := by
  rw [cwClosedSide_inter_disk_eq]
  refine ⟨union_subset c.cwSide_subset_disk (fun _ h ↦ h.2), fun x y hx hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp [hx]
  · set d := 𝒞.curveThrough hxy
    have hd_rep : 𝒞.Represents d := 𝒞.curveThrough_represents hxy
    obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy
    have hseg_eq : 𝒞.seg x y = d.subsegment s t :=
      𝒞.seg_eq_subsegment_of_represents hd_rep hs ht
    by_cases himg : d.image = c.image
    · intro z hz
      obtain ⟨u, _, rfl⟩ := hseg_eq ▸ hz
      exact Or.inr ⟨himg ▸ ⟨u, rfl⟩, 𝒞.seg_subset_disk x y hz⟩
    · have hsub := 𝒞.inter_subsingleton_of_image_ne hd_rep hc himg
      have hhit : ∀ {a b : I}, a < b →
          (d.toFun a ∈ c.cwSide ∪ c.diskTrace) → d.toFun b ∈ c.ccwSide →
          ∃ v ∈ Ico a b, d.toFun v ∈ c.image := by
        intro a b hab ha hb
        rcases ha with ha_cw | ha_tr
        · have hsub_ab : d.toFun '' Icc a b ⊆ Disk2D := by
            rintro _ ⟨v, hv, rfl⟩
            have haD := (d.toFun_mem_disk_iff a).mp (c.cwSide_subset_disk ha_cw)
            have hbD := (d.toFun_mem_disk_iff b).mp (c.ccwSide_subset_disk hb)
            exact d.toFun_mem_disk_of_mem_Ioo
              ⟨lt_of_lt_of_le haD.1 hv.1, lt_of_le_of_lt hv.2 hbD.2⟩
          obtain ⟨_, ⟨v, hv, rfl⟩, hwc⟩ := c.connected_inter_image_of_meets_both_sides
            ((isConnected_Icc hab.le).isPreconnected.image d.toFun
              d.continuous_toFun.continuousOn)
            hsub_ab ⟨d.toFun a, ⟨a, left_mem_Icc.mpr hab.le, rfl⟩, ha_cw⟩
            ⟨d.toFun b, ⟨b, right_mem_Icc.mpr hab.le, rfl⟩, hb⟩
          exact ⟨v, ⟨hv.1, lt_of_le_of_ne hv.2 fun e ↦
            disjoint_left.mp c.ccwSide_disjoint_image hb (e ▸ hwc.1)⟩, hwc.1⟩
        · exact ⟨a, ⟨le_rfl, hab⟩, ha_tr.1⟩
      have hkill : ∀ {a u b : I}, a < u → u < b →
          d.toFun a ∈ c.cwSide ∪ c.diskTrace → d.toFun b ∈ c.cwSide ∪ c.diskTrace →
          d.toFun u ∈ c.ccwSide → False := by
        intro a u b hau hub ha hb hu
        obtain ⟨v₁, hv₁, hv₁c⟩ := hhit hau ha hu
        have hhit_rev : ∃ v ∈ Ioc u b, d.toFun v ∈ c.image := by
          rcases hb with hb_cw | hb_tr
          · have hsub_ub : d.toFun '' Icc u b ⊆ Disk2D := by
              rintro _ ⟨v, hv, rfl⟩
              have huD := (d.toFun_mem_disk_iff u).mp (c.ccwSide_subset_disk hu)
              have hbD := (d.toFun_mem_disk_iff b).mp (c.cwSide_subset_disk hb_cw)
              exact d.toFun_mem_disk_of_mem_Ioo
                ⟨lt_of_lt_of_le huD.1 hv.1, lt_of_le_of_lt hv.2 hbD.2⟩
            obtain ⟨_, ⟨v, hv, rfl⟩, hwc⟩ := c.connected_inter_image_of_meets_both_sides
              ((isConnected_Icc hub.le).isPreconnected.image d.toFun
                d.continuous_toFun.continuousOn)
              hsub_ub ⟨d.toFun b, ⟨b, right_mem_Icc.mpr hub.le, rfl⟩, hb_cw⟩
              ⟨d.toFun u, ⟨u, left_mem_Icc.mpr hub.le, rfl⟩, hu⟩
            exact ⟨v, ⟨lt_of_le_of_ne hv.1 fun e ↦
              disjoint_left.mp c.ccwSide_disjoint_image hu (e ▸ hwc.1), hv.2⟩, hwc.1⟩
          · exact ⟨b, ⟨hub, le_rfl⟩, hb_tr.1⟩
        obtain ⟨v₂, hv₂, hv₂c⟩ := hhit_rev
        exact (hv₁.2.trans hv₂.1).ne
          (d.injective_toFun (hsub ⟨⟨v₁, rfl⟩, hv₁c⟩ ⟨⟨v₂, rfl⟩, hv₂c⟩))
      intro z hz
      have hzD : z ∈ Disk2D := 𝒞.seg_subset_disk x y hz
      by_contra hnot
      have hz_ccw : z ∈ c.ccwSide := by
        rcases (c.disk_eq_union ▸ hzD) with (hcw | hccw) | htr
        · exact (hnot (Or.inl hcw)).elim
        · exact hccw
        · exact (hnot (Or.inr htr)).elim
      obtain ⟨u, hu, rfl⟩ := hseg_eq ▸ hz
      have hne_side : ∀ {w : I}, d.toFun w ∈ c.cwSide ∪ c.diskTrace → u ≠ w := fun hw e ↦ by
        subst e
        rcases hw with hcw | htr
        · exact disjoint_left.mp c.disjoint_cwSide_ccwSide hcw hz_ccw
        · exact disjoint_left.mp c.ccwSide_disjoint_image hz_ccw htr.1
      have hus : u ≠ s := hne_side (hs.symm ▸ hx)
      have hut : u ≠ t := hne_side (ht.symm ▸ hy)
      rcases mem_uIcc.mp hu with ⟨hsu, hut'⟩ | ⟨htu, hus'⟩
      · exact hkill (lt_of_le_of_ne hsu hus.symm) (lt_of_le_of_ne hut' hut)
          (hs.symm ▸ hx) (ht.symm ▸ hy) hz_ccw
      · exact hkill (lt_of_le_of_ne htu hut.symm) (lt_of_le_of_ne hus' hus)
          (ht.symm ▸ hy) (hs.symm ▸ hx) hz_ccw

/-- The closed counterclockwise half-disk intersected with $\mathbb{D}^2$ is `𝒞`-convex. -/
theorem isConvex_ccwClosedSide_inter_disk (𝒞 : CurveSystem) {c : ProperDiskCurve}
    (hc : 𝒞.Represents c) :
    𝒞.IsConvex (c.ccwClosedSide ∩ Disk2D) := by
  simpa using isConvex_cwClosedSide_inter_disk 𝒞 hc.reverse

/-! ### 3. Projection Maps and Lemma `contin` (Joint Continuity of `projMap`) -/

/-- The joint boundary projection map $f : \mathbb{D}^2 \times \partial\mathbb{D}^2 \to
\partial\mathbb{D}^2$, $(x, \theta) \mapsto x_\theta$. -/
noncomputable def projMap (𝒞 : CurveSystem) (p : DiskPt × CirclePt) : CirclePt :=
  𝒞.projPt p.1 p.2

theorem projMap_def (𝒞 : CurveSystem) :
    projMap 𝒞 = fun p : DiskPt × CirclePt ↦ 𝒞.projPt p.1 p.2 := by rfl

@[simp]
theorem projMap_apply (𝒞 : CurveSystem) (p : DiskPt × CirclePt) :
    projMap 𝒞 p = 𝒞.projPt p.1 p.2 := by rfl

/-- The projection map $f_x : \partial\mathbb{D}^2 \to \partial\mathbb{D}^2$ from a fixed interior
point $x \in \mathbb{D}^2$. -/
noncomputable def projAt (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) : CirclePt :=
  𝒞.projPt x θ

theorem projAt_def (𝒞 : CurveSystem) (x : DiskPt) :
    projAt 𝒞 x = fun θ : CirclePt ↦ 𝒞.projPt x θ := by rfl

@[simp]
theorem projAt_apply (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    projAt 𝒞 x θ = 𝒞.projPt x θ := by rfl

/-- The projection map $f_\theta : \mathbb{D}^2 \to \partial\mathbb{D}^2$ from a fixed boundary
point $\theta \in \partial\mathbb{D}^2$. -/
noncomputable def projFrom (𝒞 : CurveSystem) (θ : CirclePt) (x : DiskPt) : CirclePt :=
  𝒞.projPt x θ

theorem projFrom_def (𝒞 : CurveSystem) (θ : CirclePt) :
    projFrom 𝒞 θ = fun x : DiskPt ↦ 𝒞.projPt x θ := by rfl

@[simp]
theorem projFrom_apply (𝒞 : CurveSystem) (θ : CirclePt) (x : DiskPt) :
    projFrom 𝒞 θ x = 𝒞.projPt x θ := by rfl

private lemma projPt_mem_openCwArc_of_mem_ccwSide (𝒞 : CurveSystem) {u v : CirclePt} (h : u ≠ v)
    {x : DiskPt} {θ : CirclePt} (hθ : θ ∈ openCwArc u v) (hx : x.1 ∈ (𝒞.line h).ccwSide) :
    𝒞.projPt x θ ∈ openCwArc v u := by
  set M := 𝒞.line h
  set c := 𝒞.curveFrom x θ
  have hne_img : c.image ≠ M.image := fun heq ↦
    disjoint_left.mp M.ccwSide_disjoint_image hx (heq ▸ 𝒞.mem_curveFrom x θ)
  obtain ⟨δ, hδ, hnear⟩ := ProperDiskCurve.eventually_mem_cwSide_at_zero (c₁ := M) (c₂ := c)
    (by rw [𝒞.line_startPt h, 𝒞.line_endPt h, 𝒞.curveFrom_startPt]; exact hθ)
  let t : I := ⟨min (δ / 2) (1 / 2), by positivity, le_trans (min_le_right _ _) (by norm_num)⟩
  have ht0 : 0 < (t : ℝ) := lt_min (by linarith) (by norm_num)
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hmeet_cw : (c.diskTrace ∩ M.cwSide).Nonempty :=
    ⟨c.toFun t, ⟨⟨t, rfl⟩, c.toFun_mem_disk_of_mem_Ioo ⟨ht0, ht1⟩⟩,
      hnear t ht0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  have hinter : (M.diskTrace ∩ c.diskTrace).Nonempty := by
    obtain ⟨z, hzc, hzM⟩ := M.connected_inter_image_of_meets_both_sides
      c.isConnected_diskTrace.isPreconnected (fun _ hz ↦ hz.2) hmeet_cw
      ⟨x.1, ⟨𝒞.mem_curveFrom x θ, x.2⟩, hx⟩
    exact ⟨z, hzM, hzc⟩
  have halt := 𝒞.alternatingOnCircle_of_inter_diskTrace_nonempty (𝒞.line_represents h)
    (𝒞.curveFrom_represents x θ) hne_img.symm hinter
  rw [𝒞.line_startPt h, 𝒞.line_endPt h, 𝒞.curveFrom_startPt, ← CurveSystem.projPt_def] at halt
  rcases halt with h1 | h2
  · exact ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h1).2.2
  · exfalso
    have hθ' := ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h2).2.2
    exact (not_mem_cwArc_iff h (openCwArc.ne_left hθ) (openCwArc.ne_right hθ)).mpr hθ'.1 hθ.1

/-- Lemma `contin` of `arXiv:2311.05968`: the boundary projection map
$f : \mathbb{D}^2 \times \partial\mathbb{D}^2 \to \partial\mathbb{D}^2$ is jointly continuous. -/
theorem continuous_projMap (𝒞 : CurveSystem) : Continuous (projMap 𝒞) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, θ₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  set y₀ := 𝒞.projPt x₀ θ₀
  have hθy : θ₀ ≠ y₀ := (𝒞.projPt_ne_self x₀ θ₀).symm
  have hLy_pos : 0 < cwArcLen θ₀ y₀ := cwArcLen_pos_iff.mpr hθy
  have hLy_lt : cwArcLen θ₀ y₀ < 2 * Real.pi := cwArcLen_lt_two_pi θ₀ y₀
  let m₁ : ℝ := min (cwArcLen θ₀ y₀) (2 * Real.pi - cwArcLen θ₀ y₀)
  let m₂ : ℝ := min ε 1
  let δ : ℝ := min m₁ m₂ / 2
  have hδ_pos : 0 < δ :=
    half_pos (lt_min (lt_min hLy_pos (by linarith)) (lt_min hε zero_lt_one))
  have hδ_lt_Ly : δ < cwArcLen θ₀ y₀ := by
    dsimp only [δ]; linarith [(min_le_left m₁ m₂).trans (min_le_left _ _)]
  have hδ_lt_rem : δ < 2 * Real.pi - cwArcLen θ₀ y₀ := by
    dsimp only [δ]; linarith [(min_le_left m₁ m₂).trans (min_le_right _ _)]
  have hδ_lt_ε : δ < ε := by
    dsimp only [δ]; linarith [(min_le_right m₁ m₂).trans (min_le_left _ _)]
  let a : CirclePt := rotateCw θ₀ (cwArcLen θ₀ y₀ - δ)
  let b₀ : CirclePt := rotateCw θ₀ (cwArcLen θ₀ y₀ + δ)
  have hLa : cwArcLen θ₀ a = cwArcLen θ₀ y₀ - δ :=
    cwArcLen_rotateCw θ₀ ⟨by linarith, by linarith⟩
  have hLb₀ : cwArcLen θ₀ b₀ = cwArcLen θ₀ y₀ + δ :=
    cwArcLen_rotateCw θ₀ ⟨by linarith, by linarith⟩
  have ha_arc : a ∈ openCwArc θ₀ y₀ := mem_openCwArc_iff.mpr ⟨by linarith, by linarith⟩
  set η₁ := 𝒞.projPt x₀ a
  have hη₁_arc : η₁ ∈ openCwArc y₀ θ₀ := 𝒞.projPt_mem_openCwArc x₀ ha_arc
  have hLy_lt_η₁ : cwArcLen θ₀ y₀ < cwArcLen θ₀ η₁ :=
    (mem_openCwArc_symm_iff hθy).mp hη₁_arc
  let t_b : ℝ := (cwArcLen θ₀ y₀ + min (cwArcLen θ₀ b₀) (cwArcLen θ₀ η₁)) / 2
  let b : CirclePt := rotateCw θ₀ t_b
  have hmin_gt : cwArcLen θ₀ y₀ < min (cwArcLen θ₀ b₀) (cwArcLen θ₀ η₁) :=
    lt_min (by linarith) hLy_lt_η₁
  have hLb : cwArcLen θ₀ b = t_b :=
    cwArcLen_rotateCw θ₀ ⟨by dsimp only [t_b]; linarith,
      by dsimp only [t_b]; linarith [min_le_left (cwArcLen θ₀ b₀) (cwArcLen θ₀ η₁)]⟩
  have hLy_lt_b : cwArcLen θ₀ y₀ < cwArcLen θ₀ b := by rw [hLb]; dsimp only [t_b]; linarith
  have hb_lt_b₀ : cwArcLen θ₀ b < cwArcLen θ₀ b₀ := by
    rw [hLb]; dsimp only [t_b]; linarith [min_le_left (cwArcLen θ₀ b₀) (cwArcLen θ₀ η₁)]
  have hb_lt_η₁ : cwArcLen θ₀ b < cwArcLen θ₀ η₁ := by
    rw [hLb]; dsimp only [t_b]; linarith [min_le_right (cwArcLen θ₀ b₀) (cwArcLen θ₀ η₁)]
  have hb_arc : b ∈ openCwArc y₀ θ₀ := (mem_openCwArc_symm_iff hθy).mpr hLy_lt_b
  have hη₁_after_b : η₁ ∈ openCwArc b θ₀ :=
    (mem_openCwArc_symm_iff (cwArcLen_pos_iff.mp (hLy_pos.trans hLy_lt_b))).mpr hb_lt_η₁
  set η₂ := 𝒞.projPt x₀ b
  have hη₂_arc : η₂ ∈ openCwArc θ₀ y₀ := by
    have h := 𝒞.projPt_mem_openCwArc x₀ (θ₁ := y₀) (θ₂ := b)
    rw [𝒞.projPt_involutive x₀ θ₀] at h
    exact h hb_arc
  have ha_after_η₂ : a ∈ openCwArc η₂ y₀ := by
    have h := 𝒞.projPt_strictCyclicOrder x₀ (θ₁ := y₀) (θ₂ := b) (θ₃ := η₁)
    rw [𝒞.projPt_involutive x₀ θ₀, 𝒞.projPt_involutive x₀ a] at h
    exact h hb_arc hη₁_after_b
  have hLη₂_pos : 0 < cwArcLen θ₀ η₂ := (mem_openCwArc_iff.mp hη₂_arc).1
  have hLη₂_lt_a : cwArcLen θ₀ η₂ < cwArcLen θ₀ a :=
    ((mem_openCwArc_iff_cwArcLen_between (mem_openCwArc_iff.mp hη₂_arc).2).mp ha_after_η₂).1
  let ξ₁ : CirclePt := rotateCw θ₀ (cwArcLen θ₀ η₂ / 2)
  let ξ₂ : CirclePt := rotateCw θ₀ ((cwArcLen θ₀ η₁ + 2 * Real.pi) / 2)
  have hLξ₁ : cwArcLen θ₀ ξ₁ = cwArcLen θ₀ η₂ / 2 :=
    cwArcLen_rotateCw θ₀ ⟨by linarith, by linarith [cwArcLen_lt_two_pi θ₀ η₂]⟩
  have hLξ₂ : cwArcLen θ₀ ξ₂ = (cwArcLen θ₀ η₁ + 2 * Real.pi) / 2 :=
    cwArcLen_rotateCw θ₀ ⟨by linarith [cwArcLen_nonneg θ₀ η₁, Real.pi_pos],
      by linarith [cwArcLen_lt_two_pi θ₀ η₁]⟩
  have hξ₁_pos : 0 < cwArcLen θ₀ ξ₁ := by rw [hLξ₁]; linarith
  have hξ₁_lt_η₂ : cwArcLen θ₀ ξ₁ < cwArcLen θ₀ η₂ := by rw [hLξ₁]; linarith
  have hη₁_lt_ξ₂ : cwArcLen θ₀ η₁ < cwArcLen θ₀ ξ₂ := by
    rw [hLξ₂]; linarith [cwArcLen_lt_two_pi θ₀ η₁]
  have hξ₂a : ξ₂ ≠ a := fun e ↦ by have := congrArg (cwArcLen θ₀) e; linarith
  have hbξ₁ : b ≠ ξ₁ := fun e ↦ by have := congrArg (cwArcLen θ₀) e; linarith
  set M₁ := 𝒞.line hξ₂a
  set M₂ := 𝒞.line hbξ₁
  have hx₀_M₁ : x₀.1 ∈ M₁.ccwSide := by
    rw [line_ccwSide_eq_line_symm_cwSide 𝒞 hξ₂a,
      mem_cwSide_line_iff_projPt_mem_openCwArc 𝒞 hξ₂a.symm x₀,
      mem_openCwArc_iff_cwArcLen_between (by linarith : cwArcLen θ₀ a < cwArcLen θ₀ ξ₂)]
    exact ⟨by linarith, hη₁_lt_ξ₂⟩
  have hx₀_M₂ : x₀.1 ∈ M₂.ccwSide := by
    rw [mem_ccwSide_line_iff_projPt_mem_openCwArc 𝒞 hbξ₁ x₀,
      mem_openCwArc_iff_cwArcLen_between (by linarith : cwArcLen θ₀ ξ₁ < cwArcLen θ₀ b)]
    exact ⟨hξ₁_lt_η₂, by linarith⟩
  let U : Set DiskPt := Subtype.val ⁻¹' (M₁.ccwSide ∩ M₂.ccwSide)
  let W : Set CirclePt := openCwArc ξ₂ ξ₁
  have hU_open : IsOpen U :=
    (M₁.ccwSide_isOpen.inter M₂.ccwSide_isOpen).preimage continuous_subtype_val
  have hθ₀_W : θ₀ ∈ W := by
    rw [mem_openCwArc_iff_cwArcLen_outside (by linarith : cwArcLen θ₀ ξ₁ < cwArcLen θ₀ ξ₂)]
    exact Or.inl (by rw [cwArcLen_self]; exact hξ₁_pos)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU_open.prod (isOpen_openCwArc ξ₂ ξ₁))
    (x₀, θ₀) ⟨⟨hx₀_M₁, hx₀_M₂⟩, hθ₀_W⟩
  refine ⟨r, hr, fun ⟨x, θ⟩ hdist ↦ ?_⟩
  obtain ⟨⟨hxM₁, hxM₂⟩, hθW⟩ := hball hdist
  have hθ_out : cwArcLen θ₀ θ < cwArcLen θ₀ ξ₁ ∨ cwArcLen θ₀ ξ₂ < cwArcLen θ₀ θ :=
    (mem_openCwArc_iff_cwArcLen_outside (by linarith : cwArcLen θ₀ ξ₁ < cwArcLen θ₀ ξ₂)).mp hθW
  have hθ_in_M₁ : θ ∈ openCwArc ξ₂ a := by
    rw [mem_openCwArc_iff_cwArcLen_outside (by linarith : cwArcLen θ₀ a < cwArcLen θ₀ ξ₂)]
    exact hθ_out.imp (fun h1 ↦ by linarith) id
  have hθ_in_M₂ : θ ∈ openCwArc b ξ₁ := by
    rw [mem_openCwArc_iff_cwArcLen_outside (by linarith : cwArcLen θ₀ ξ₁ < cwArcLen θ₀ b)]
    exact hθ_out.imp id (fun h2 ↦ by linarith)
  have hL₁ := (mem_openCwArc_iff_cwArcLen_between
    (by linarith : cwArcLen θ₀ a < cwArcLen θ₀ ξ₂)).mp
    (projPt_mem_openCwArc_of_mem_ccwSide 𝒞 hξ₂a hθ_in_M₁ hxM₁)
  have hL₂ := (mem_openCwArc_iff_cwArcLen_between
    (by linarith : cwArcLen θ₀ ξ₁ < cwArcLen θ₀ b)).mp
    (projPt_mem_openCwArc_of_mem_ccwSide 𝒞 hbξ₁ hθ_in_M₂ hxM₂)
  rw [projMap_apply, projMap_apply]
  rcases le_or_gt (cwArcLen θ₀ (𝒞.projPt x θ)) (cwArcLen θ₀ y₀) with hle | hgt
  · have hadd := cwArcLen_add_of_le hle
    calc dist (𝒞.projPt x θ) y₀ ≤ cwArcLen (𝒞.projPt x θ) y₀ := dist_le_cwArcLen _ _
      _ < δ := by linarith
      _ < ε := hδ_lt_ε
  · have hadd := cwArcLen_add_of_le hgt.le
    calc dist (𝒞.projPt x θ) y₀ = dist y₀ (𝒞.projPt x θ) := dist_comm _ _
      _ ≤ cwArcLen y₀ (𝒞.projPt x θ) := dist_le_cwArcLen _ _
      _ < δ := by linarith
      _ < ε := hδ_lt_ε

/-- For fixed $x \in \mathbb{D}^2$, the projection map $f_x : \partial\mathbb{D}^2 \to
\partial\mathbb{D}^2$ is continuous. -/
theorem continuous_projAt (𝒞 : CurveSystem) (x : DiskPt) : Continuous (projAt 𝒞 x) :=
  (continuous_projMap 𝒞).comp (continuous_const.prodMk continuous_id)

/-- For fixed $\theta \in \partial\mathbb{D}^2$, the projection map $f_\theta : \mathbb{D}^2 \to
\partial\mathbb{D}^2$ is continuous. -/
theorem continuous_projFrom (𝒞 : CurveSystem) (θ : CirclePt) : Continuous (projFrom 𝒞 θ) :=
  (continuous_projMap 𝒞).comp (continuous_id.prodMk continuous_const)

/-- For fixed $x \in \mathbb{D}^2$, the projection $f_x : \partial\mathbb{D}^2 \to
\partial\mathbb{D}^2$ is an involutive homeomorphism. -/
noncomputable def projAtHomeomorph (𝒞 : CurveSystem) (x : DiskPt) : CirclePt ≃ₜ CirclePt where
  toFun := projAt 𝒞 x
  invFun := projAt 𝒞 x
  left_inv := 𝒞.projPt_involutive x
  right_inv := 𝒞.projPt_involutive x
  continuous_toFun := continuous_projAt 𝒞 x
  continuous_invFun := continuous_projAt 𝒞 x

@[simp]
theorem projAtHomeomorph_apply (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    projAtHomeomorph 𝒞 x θ = 𝒞.projPt x θ := by rfl

@[simp]
theorem projAtHomeomorph_symm_apply (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    (projAtHomeomorph 𝒞 x).symm θ = 𝒞.projPt x θ := by rfl

/-! ### 4. Convex Polygons in the Unit Disk and Side-Line Disjointness -/

/-- A convex polygon $P \subset \mathbb{D}^2$ with respect to a curve system `𝒞`: a nonempty open
`𝒞`-convex subset of $\mathbb{D}^2$ whose frontier is a finite cyclic union of at least $3$
non-degenerate `𝒞`-segments $[v_i, v_{i+1}]$. -/
structure ConvexPolygonInDisk (𝒞 : CurveSystem) where
  /-- The open interior region $P \subset \mathbb{D}^2$. -/
  carrier : Set ℂ
  /-- Containment $P \subseteq \mathbb{D}^2$. -/
  subset_disk : carrier ⊆ Disk2D
  /-- Openness of $P$ in $\mathbb{C}$. -/
  isOpen : IsOpen carrier
  /-- Nonemptiness of $P$. -/
  nonempty : carrier.Nonempty
  /-- Convexity of $P$ with respect to `𝒞`. -/
  isConvex : 𝒞.IsConvex carrier
  /-- Number of polygon sides / vertices. -/
  numSides : ℕ
  /-- A polygon has at least three sides. -/
  three_le : 3 ≤ numSides
  /-- Cyclic vertex sequence $v_0, \ldots, v_{k-1} \in \mathbb{D}^2$. -/
  verts : Fin numSides → DiskPt
  /-- Consecutive vertices are distinct. -/
  verts_ne_next : ∀ i : Fin numSides,
    verts i ≠ verts ⟨(i.val + 1) % numSides, Nat.mod_lt _ (by omega)⟩
  /-- The topological frontier $\partial P$ is the union of the side segments $[v_i, v_{i+1}]$. -/
  frontier_eq : frontier carrier =
    ⋃ i : Fin numSides,
      𝒞.seg (verts i) (verts ⟨(i.val + 1) % numSides, Nat.mod_lt _ (by omega)⟩)

namespace ConvexPolygonInDisk

variable {𝒞 : CurveSystem}

/-- Cyclic successor index $i + 1 \pmod{\mathrm{numSides}}$. -/
def nextIdx (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) : Fin P.numSides :=
  ⟨(i.val + 1) % P.numSides, Nat.mod_lt _ (by have := P.three_le; omega)⟩

theorem nextIdx_def (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) :
    P.nextIdx i = ⟨(i.val + 1) % P.numSides, Nat.mod_lt _ (by have := P.three_le; omega)⟩ := by
  rfl

/-- The $i$-th closed side segment $[v_i, v_{i+1}]$ of the polygon $P$. -/
noncomputable def sideSeg (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) : Set ℂ :=
  𝒞.seg (P.verts i) (P.verts (P.nextIdx i))

theorem sideSeg_def (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) :
    P.sideSeg i = 𝒞.seg (P.verts i) (P.verts (P.nextIdx i)) := by rfl

/-- The supporting curve $\sigma_i \in \mathcal{C}$ containing the $i$-th side segment
$[v_i, v_{i+1}]$. -/
noncomputable def sideLine (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) : ProperDiskCurve :=
  𝒞.curveThrough (P.verts_ne_next i)

theorem sideLine_def (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) :
    P.sideLine i = 𝒞.curveThrough (P.verts_ne_next i) := by rfl

theorem sideLine_represents (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) :
    𝒞.Represents (P.sideLine i) :=
  𝒞.curveThrough_represents (P.verts_ne_next i)

theorem sideSeg_subset_frontier (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) :
    P.sideSeg i ⊆ frontier P.carrier := by
  rw [P.frontier_eq]
  exact subset_iUnion (fun j : Fin P.numSides ↦ P.sideSeg j) i

theorem vert_mem_frontier (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) :
    (P.verts i).1 ∈ frontier P.carrier :=
  P.sideSeg_subset_frontier i (𝒞.left_mem_seg _ _)

theorem vert_mem_closure (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) :
    (P.verts i).1 ∈ closure P.carrier :=
  frontier_subset_closure (P.vert_mem_frontier i)

/-- The closure $\overline{P}$ of a convex polygon lies strictly inside the open unit disk
$\mathbb{D}^2$. -/
theorem closure_subset_disk (P : ConvexPolygonInDisk 𝒞) : closure P.carrier ⊆ Disk2D := by
  rw [closure_eq_interior_union_frontier, P.isOpen.interior_eq, P.frontier_eq]
  exact union_subset P.subset_disk (iUnion_subset fun i ↦ 𝒞.seg_subset_disk _ _)

/-- Every point in $\overline{P}$ lies in $\mathbb{D}^2$. -/
theorem mem_disk_of_mem_closure (P : ConvexPolygonInDisk 𝒞) {z : ℂ}
    (hz : z ∈ closure P.carrier) : z ∈ Disk2D :=
  P.closure_subset_disk hz

/-- The closure $\overline{P}$ of a convex polygon in $\mathbb{D}^2$ is compact. -/
theorem isCompact_closure (P : ConvexPolygonInDisk 𝒞) : IsCompact (closure P.carrier) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
    (P.closure_subset_disk.trans Metric.ball_subset_closedBall)

/-- Every convex polygon $P \subset \mathbb{D}^2$ is connected. -/
theorem isConnected_carrier (P : ConvexPolygonInDisk 𝒞) : IsConnected P.carrier := by
  refine ⟨P.nonempty, fun U V hU hV hcov ⟨x, hxP, hxU⟩ ⟨y, hyP, hyV⟩ ↦ ?_⟩
  let xPt : DiskPt := ⟨x, P.subset_disk hxP⟩
  let yPt : DiskPt := ⟨y, P.subset_disk hyP⟩
  have hseg_sub : 𝒞.seg xPt yPt ⊆ P.carrier := P.isConvex.2 xPt yPt hxP hyP
  obtain ⟨z, hzS, hzU, hzV⟩ := (𝒞.isConnected_seg xPt yPt).isPreconnected U V hU hV
    (hseg_sub.trans hcov) ⟨x, 𝒞.left_mem_seg xPt yPt, hxU⟩ ⟨y, 𝒞.right_mem_seg xPt yPt, hyV⟩
  exact ⟨z, hseg_sub hzS, hzU, hzV⟩

private lemma exists_oriented_cross (𝒞 : CurveSystem) {l c : ProperDiskCurve}
    (hl : 𝒞.Represents l) (hc : 𝒞.Represents c) (hne : c.image ≠ l.image)
    {s₂ : I} (hs₂ : s₂ ∈ Ioo (0 : I) 1) (hinter : l.toFun s₂ ∈ c.image) :
    ∃ d : ProperDiskCurve, 𝒞.Represents d ∧ d.image = c.image ∧
      l.toFun '' Ioo (0 : I) s₂ ⊆ d.cwSide ∧ l.toFun '' Ioo s₂ 1 ⊆ d.ccwSide := by
  have hsub := 𝒞.inter_subsingleton_of_image_ne hl hc hne.symm
  have hleft_sub : l.toFun '' Ioo (0 : I) s₂ ⊆ c.cwSide ∪ c.ccwSide := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← c.disk_sdiff_image_eq_union]
    refine ⟨l.toFun_mem_disk_of_mem_Ioo ⟨hu.1, hu.2.trans hs₂.2⟩, fun huc ↦ ?_⟩
    exact hu.2.ne (l.injective_toFun (hsub ⟨⟨u, rfl⟩, huc⟩ ⟨⟨s₂, rfl⟩, hinter⟩))
  have hright_sub : l.toFun '' Ioo s₂ 1 ⊆ c.cwSide ∪ c.ccwSide := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← c.disk_sdiff_image_eq_union]
    refine ⟨l.toFun_mem_disk_of_mem_Ioo ⟨hs₂.1.trans hu.1, hu.2⟩, fun huc ↦ ?_⟩
    exact hu.1.ne' (l.injective_toFun (hsub ⟨⟨u, rfl⟩, huc⟩ ⟨⟨s₂, rfl⟩, hinter⟩))
  have hleft_or := ((isConnected_Ioo hs₂.1).isPreconnected.image l.toFun
    l.continuous_toFun.continuousOn).subset_or_subset c.cwSide_isOpen c.ccwSide_isOpen
    c.disjoint_cwSide_ccwSide hleft_sub
  have hright_or := ((isConnected_Ioo hs₂.2).isPreconnected.image l.toFun
    l.continuous_toFun.continuousOn).subset_or_subset c.cwSide_isOpen c.ccwSide_isOpen
    c.disjoint_cwSide_ccwSide hright_sub
  have htr := 𝒞.property_C4 hl hc hne.symm
    ⟨l.toFun s₂, ⟨⟨s₂, rfl⟩, l.toFun_mem_disk_of_mem_Ioo hs₂⟩,
      ⟨hinter, l.toFun_mem_disk_of_mem_Ioo hs₂⟩⟩
  rw [intersectsTransversely_def] at htr
  rcases hleft_or with hl_cw | hl_ccw <;> rcases hright_or with hr_cw | hr_ccw
  · exfalso
    obtain ⟨z, hzl, hz_ccw⟩ := htr.2
    obtain ⟨u, hu, rfl⟩ := l.diskTrace_eq_image_Ioo ▸ hzl
    rcases lt_trichotomy u s₂ with hlt | rfl | hgt
    · exact disjoint_left.mp c.disjoint_cwSide_ccwSide (hl_cw ⟨u, ⟨hu.1, hlt⟩, rfl⟩) hz_ccw
    · exact disjoint_left.mp c.ccwSide_disjoint_image hz_ccw hinter
    · exact disjoint_left.mp c.disjoint_cwSide_ccwSide (hr_cw ⟨u, ⟨hgt, hu.2⟩, rfl⟩) hz_ccw
  · exact ⟨c, hc, rfl, hl_cw, hr_ccw⟩
  · exact ⟨c.reverse, hc.reverse, c.image_reverse, by simpa using hl_ccw, by simpa using hr_cw⟩
  · exfalso
    obtain ⟨z, hzl, hz_cw⟩ := htr.1
    obtain ⟨u, hu, rfl⟩ := l.diskTrace_eq_image_Ioo ▸ hzl
    rcases lt_trichotomy u s₂ with hlt | rfl | hgt
    · exact disjoint_left.mp c.disjoint_cwSide_ccwSide hz_cw (hl_ccw ⟨u, ⟨hu.1, hlt⟩, rfl⟩)
    · exact disjoint_left.mp c.cwSide_disjoint_image hz_cw hinter
    · exact disjoint_left.mp c.disjoint_cwSide_ccwSide hz_cw (hr_ccw ⟨u, ⟨hgt, hu.2⟩, rfl⟩)

private lemma sideLine_disjoint_carrier_aux (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides)
    (l : ProperDiskCurve) (hl_rep : 𝒞.Represents l)
    {s₁ s₂ t₀ : I} (hs₁ : l.toFun s₁ ∈ P.sideSeg i) (hs₂ : l.toFun s₂ ∈ P.sideSeg i)
    (hord₁ : s₁ < s₂) (hord₂ : s₂ < t₀) (ht₀ : l.toFun t₀ ∈ P.carrier) : False := by
  have hs₁_ioo : s₁ ∈ Ioo (0 : I) 1 :=
    (l.toFun_mem_disk_iff s₁).mp (P.closure_subset_disk (frontier_subset_closure
      (P.sideSeg_subset_frontier i hs₁)))
  have hs₂_ioo : s₂ ∈ Ioo (0 : I) 1 :=
    (l.toFun_mem_disk_iff s₂).mp (P.closure_subset_disk (frontier_subset_closure
      (P.sideSeg_subset_frontier i hs₂)))
  have hnotP_s₂ : l.toFun s₂ ∉ P.carrier := fun hmem ↦
    (P.sideSeg_subset_frontier i hs₂).2 (P.isOpen.interior_eq.symm ▸ hmem)
  have hp_cl_cw : l.toFun t₀ ∈ closure l.cwSide :=
    frontier_subset_closure (by rw [l.frontier_cwSide]; exact Or.inr ⟨t₀, rfl⟩)
  have hp_cl_ccw : l.toFun t₀ ∈ closure l.ccwSide :=
    frontier_subset_closure (by rw [l.frontier_ccwSide]; exact Or.inr ⟨t₀, rfl⟩)
  obtain ⟨q₁, hq₁P, hq₁_cw⟩ := mem_closure_iff.mp hp_cl_cw P.carrier P.isOpen ht₀
  obtain ⟨q₂, hq₂P, hq₂_ccw⟩ := mem_closure_iff.mp hp_cl_ccw P.carrier P.isOpen ht₀
  let vPt : DiskPt := ⟨l.toFun s₂, l.toFun_mem_disk_of_mem_Ioo hs₂_ioo⟩
  let pPt : DiskPt := ⟨l.toFun t₀, P.subset_disk ht₀⟩
  let q₁Pt : DiskPt := ⟨q₁, P.subset_disk hq₁P⟩
  let q₂Pt : DiskPt := ⟨q₂, P.subset_disk hq₂P⟩
  have hq₁_ne_v : q₁Pt ≠ vPt := fun e ↦
    disjoint_left.mp l.cwSide_disjoint_image hq₁_cw (show q₁ ∈ l.image by
      rw [show q₁ = l.toFun s₂ from congrArg Subtype.val e]; exact ⟨s₂, rfl⟩)
  have hq₂_ne_v : q₂Pt ≠ vPt := fun e ↦
    disjoint_left.mp l.ccwSide_disjoint_image hq₂_ccw (show q₂ ∈ l.image by
      rw [show q₂ = l.toFun s₂ from congrArg Subtype.val e]; exact ⟨s₂, rfl⟩)
  have hc₁_ne : (𝒞.curveThrough hq₁_ne_v).image ≠ l.image := fun heq ↦
    disjoint_left.mp l.cwSide_disjoint_image hq₁_cw (heq ▸ 𝒞.left_mem_curveThrough hq₁_ne_v)
  have hc₂_ne : (𝒞.curveThrough hq₂_ne_v).image ≠ l.image := fun heq ↦
    disjoint_left.mp l.ccwSide_disjoint_image hq₂_ccw (heq ▸ 𝒞.left_mem_curveThrough hq₂_ne_v)
  obtain ⟨c₁, hc₁_rep, hc₁_img, hc₁_left, hc₁_right⟩ :=
    exists_oriented_cross 𝒞 hl_rep (𝒞.curveThrough_represents hq₁_ne_v) hc₁_ne hs₂_ioo
      (𝒞.right_mem_curveThrough hq₁_ne_v)
  obtain ⟨c₂, hc₂_rep, hc₂_img, hc₂_left, hc₂_right⟩ :=
    exists_oriented_cross 𝒞 hl_rep (𝒞.curveThrough_represents hq₂_ne_v) hc₂_ne hs₂_ioo
      (𝒞.right_mem_curveThrough hq₂_ne_v)
  obtain ⟨a, ha_in, haP⟩ := mem_closure_iff.mp
    (frontier_subset_closure (P.sideSeg_subset_frontier i hs₁))
    (c₁.cwSide ∩ c₂.cwSide) (c₁.cwSide_isOpen.inter c₂.cwSide_isOpen)
    ⟨hc₁_left ⟨s₁, ⟨hs₁_ioo.1, hord₁⟩, rfl⟩, hc₂_left ⟨s₁, ⟨hs₁_ioo.1, hord₁⟩, rfl⟩⟩
  have hkill_u : ∀ u : I, u < s₂ → l.toFun u ∈ P.carrier → False := by
    intro u hu huP
    let uPt : DiskPt := ⟨l.toFun u, P.subset_disk huP⟩
    have hmem : l.toFun s₂ ∈ 𝒞.seg uPt pPt := by
      rw [𝒞.seg_eq_subsegment_of_represents hl_rep rfl rfl]
      exact ⟨s₂, mem_uIcc.mpr (Or.inl ⟨hu.le, hord₂.le⟩), rfl⟩
    exact hnotP_s₂ (P.isConvex.2 uPt pPt huP ht₀ hmem)
  let aPt : DiskPt := ⟨a, P.subset_disk haP⟩
  have hcross_kill : ∀ (qPt : DiskPt) (c : ProperDiskCurve), qPt.1 ∈ P.carrier →
      𝒞.Represents c → qPt.1 ∈ c.image → a ∈ c.cwSide → l.toFun '' Ioo s₂ 1 ⊆ c.ccwSide →
      (𝒞.seg aPt qPt ∩ l.diskTrace).Nonempty → False := by
    intro qPt c hqP hc_rep hqc hac hc_right ⟨w, hw_seg, hw_tr⟩
    have hwP : w ∈ P.carrier := P.isConvex.2 aPt qPt haP hqP hw_seg
    have hq_c : qPt.1 ∈ c.cwClosedSide ∩ Disk2D :=
      (cwClosedSide_inter_disk_eq c).symm ▸ Or.inr ⟨hqc, qPt.2⟩
    have ha_c : a ∈ c.cwClosedSide ∩ Disk2D :=
      (cwClosedSide_inter_disk_eq c).symm ▸ Or.inl hac
    have hw_c : w ∈ c.cwClosedSide ∩ Disk2D :=
      (isConvex_cwClosedSide_inter_disk 𝒞 hc_rep).2 aPt qPt ha_c hq_c hw_seg
    obtain ⟨u, hu_ioo, rfl⟩ := l.diskTrace_eq_image_Ioo ▸ hw_tr
    have hu_le : u ≤ s₂ := by
      by_contra hgt; push Not at hgt
      have hccw := hc_right ⟨u, ⟨hgt, hu_ioo.2⟩, rfl⟩
      rcases (cwClosedSide_inter_disk_eq c ▸ hw_c) with hcw | htr
      · exact disjoint_left.mp c.disjoint_cwSide_ccwSide hcw hccw
      · exact disjoint_left.mp c.ccwSide_disjoint_image hccw htr.1
    exact hkill_u u (lt_of_le_of_ne hu_le (fun e ↦ hnotP_s₂ (e ▸ hwP))) hwP
  rcases (l.disk_eq_union ▸ P.subset_disk haP) with (ha_cw | ha_ccw) | ha_tr
  · exact hcross_kill q₂Pt c₂ hq₂P hc₂_rep (hc₂_img.symm ▸ 𝒞.left_mem_curveThrough hq₂_ne_v)
      ha_in.2 hc₂_right (l.connected_inter_image_of_meets_both_sides
        (𝒞.isConnected_seg aPt q₂Pt).isPreconnected (𝒞.seg_subset_disk aPt q₂Pt)
        ⟨a, 𝒞.left_mem_seg aPt q₂Pt, ha_cw⟩ ⟨q₂, 𝒞.right_mem_seg aPt q₂Pt, hq₂_ccw⟩)
  · exact hcross_kill q₁Pt c₁ hq₁P hc₁_rep (hc₁_img.symm ▸ 𝒞.left_mem_curveThrough hq₁_ne_v)
      ha_in.1 hc₁_right (l.connected_inter_image_of_meets_both_sides
        (𝒞.isConnected_seg aPt q₁Pt).isPreconnected (𝒞.seg_subset_disk aPt q₁Pt)
        ⟨q₁, 𝒞.right_mem_seg aPt q₁Pt, hq₁_cw⟩ ⟨a, 𝒞.left_mem_seg aPt q₁Pt, ha_ccw⟩)
  · obtain ⟨u, hu_ioo, rfl⟩ := l.diskTrace_eq_image_Ioo ▸ ha_tr
    have hu_lt : u < s₂ := by
      by_contra hge; push Not at hge
      rcases hge.eq_or_lt with rfl | hgt
      · exact hnotP_s₂ haP
      · exact disjoint_left.mp c₁.disjoint_cwSide_ccwSide ha_in.1
          (hc₁_right ⟨u, ⟨hgt, hu_ioo.2⟩, rfl⟩)
    exact hkill_u u hu_lt haP

/-- Side-line disjointness Claim ($\sigma_i \cap P = \emptyset$): the supporting line of every side
of a convex polygon $P$ is disjoint from the open interior $P$. -/
theorem sideLine_disjoint_carrier (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) :
    Disjoint (P.sideLine i).image P.carrier := by
  rw [disjoint_left]
  intro p hp_line hp_P
  set l := P.sideLine i
  obtain ⟨s₁, hs₁⟩ := 𝒞.left_mem_curveThrough (P.verts_ne_next i)
  obtain ⟨s₂, hs₂⟩ := 𝒞.right_mem_curveThrough (P.verts_ne_next i)
  obtain ⟨t₀, ht₀⟩ := hp_line
  have hseg_eq : P.sideSeg i = l.subsegment s₁ s₂ :=
    𝒞.seg_eq_subsegment_of_represents (P.sideLine_represents i) hs₁ hs₂
  have ht₀_not : t₀ ∉ uIcc s₁ s₂ := fun hmem ↦
    (P.sideSeg_subset_frontier i (hseg_eq ▸ ⟨t₀, hmem, ht₀⟩)).2 (P.isOpen.interior_eq.symm ▸ hp_P)
  have hs₁_ne_s₂ : s₁ ≠ s₂ := fun e ↦
    P.verts_ne_next i (Subtype.ext (hs₁.symm.trans ((congrArg l.toFun e).trans hs₂)))
  have hs₁_mem : l.toFun s₁ ∈ P.sideSeg i := hs₁ ▸ 𝒞.left_mem_seg _ _
  have hs₂_mem : l.toFun s₂ ∈ P.sideSeg i := hs₂ ▸ 𝒞.right_mem_seg _ _
  have hcases : ∀ a b : I, a < b → l.toFun a ∈ P.sideSeg i → l.toFun b ∈ P.sideSeg i →
      (t₀ < a ∨ b < t₀) → False := by
    intro a b hab ha hb hside
    rcases hside with hlt | hgt
    · exact sideLine_disjoint_carrier_aux P i l.reverse (P.sideLine_represents i).reverse
        (s₁ := σ b) (s₂ := σ a) (t₀ := σ t₀) (by simpa using hb) (by simpa using ha)
        (unitInterval.symm_lt_symm.mpr hab) (unitInterval.symm_lt_symm.mpr hlt)
        (by simpa [ht₀] using hp_P)
    · exact sideLine_disjoint_carrier_aux P i l (P.sideLine_represents i)
        ha hb hab hgt (ht₀.symm ▸ hp_P)
  rcases lt_or_gt_of_ne hs₁_ne_s₂ with hlt | hgt
  · rw [uIcc_of_le hlt.le, mem_Icc, not_and_or, not_le, not_le] at ht₀_not
    exact hcases s₁ s₂ hlt hs₁_mem hs₂_mem ht₀_not
  · rw [uIcc_of_ge hgt.le, mem_Icc, not_and_or, not_le, not_le] at ht₀_not
    exact hcases s₂ s₁ hgt hs₂_mem hs₁_mem ht₀_not

/-! ### 5. Supporting Boundary Maps (`supportRight`, `supportLeft`) and Lemma `continn` -/

private lemma finset_univ_nonempty (P : ConvexPolygonInDisk 𝒞) :
    (Finset.univ : Finset (Fin P.numSides)).Nonempty := by
  have hpos : 0 < P.numSides := by have := P.three_le; omega
  exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩

private noncomputable def minCwArcLen (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) : ℝ :=
  Finset.univ.inf' P.finset_univ_nonempty (fun i ↦ cwArcLen θ (𝒞.projPt (P.verts i) θ))

private noncomputable def maxCwArcLen (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) : ℝ :=
  Finset.univ.sup' P.finset_univ_nonempty (fun i ↦ cwArcLen θ (𝒞.projPt (P.verts i) θ))

/-- The clockwise-first supporting boundary point $g_2(\theta) = \eta_\theta \in
\partial\mathbb{D}^2$, minimizing $\mathrm{cwArcLen}(\theta, (v_i)_\theta)$ over the polygon
vertices. -/
noncomputable def supportRight (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) : CirclePt :=
  rotateCw θ (P.minCwArcLen θ)

/-- The clockwise-last supporting boundary point $g_1(\theta) = \xi_\theta \in
\partial\mathbb{D}^2$, maximizing $\mathrm{cwArcLen}(\theta, (v_i)_\theta)$ over the polygon
vertices. -/
noncomputable def supportLeft (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) : CirclePt :=
  rotateCw θ (P.maxCwArcLen θ)

/-- There exists a vertex $v_i$ of $P$ whose projection from $\theta$ equals
$g_2(\theta) = \eta_\theta$. -/
theorem exists_vert_supportRight (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) :
    ∃ i : Fin P.numSides, P.supportRight θ = 𝒞.projPt (P.verts i) θ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' P.finset_univ_nonempty
    (fun i ↦ cwArcLen θ (𝒞.projPt (P.verts i) θ))
  refine ⟨i, ?_⟩
  change rotateCw θ (P.minCwArcLen θ) = _
  rw [minCwArcLen, hi, rotateCw_cwArcLen]

/-- There exists a vertex $v_i$ of $P$ whose projection from $\theta$ equals
$g_1(\theta) = \xi_\theta$. -/
theorem exists_vert_supportLeft (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) :
    ∃ i : Fin P.numSides, P.supportLeft θ = 𝒞.projPt (P.verts i) θ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' P.finset_univ_nonempty
    (fun i ↦ cwArcLen θ (𝒞.projPt (P.verts i) θ))
  refine ⟨i, ?_⟩
  change rotateCw θ (P.maxCwArcLen θ) = _
  rw [maxCwArcLen, hi, rotateCw_cwArcLen]

theorem supportRight_ne_self (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) :
    P.supportRight θ ≠ θ := by
  obtain ⟨i, hi⟩ := P.exists_vert_supportRight θ
  rw [hi]; exact 𝒞.projPt_ne_self (P.verts i) θ

theorem supportLeft_ne_self (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) :
    P.supportLeft θ ≠ θ := by
  obtain ⟨i, hi⟩ := P.exists_vert_supportLeft θ
  rw [hi]; exact 𝒞.projPt_ne_self (P.verts i) θ

theorem cwArcLen_supportRight_le_vert (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    (i : Fin P.numSides) :
    cwArcLen θ (P.supportRight θ) ≤ cwArcLen θ (𝒞.projPt (P.verts i) θ) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' P.finset_univ_nonempty
    (fun k ↦ cwArcLen θ (𝒞.projPt (P.verts k) θ))
  change cwArcLen θ (rotateCw θ (P.minCwArcLen θ)) ≤ _
  rw [minCwArcLen, hj, rotateCw_cwArcLen, ← hj]
  exact Finset.inf'_le (f := fun k ↦ cwArcLen θ (𝒞.projPt (P.verts k) θ)) (Finset.mem_univ i)

theorem cwArcLen_vert_le_supportLeft (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    (i : Fin P.numSides) :
    cwArcLen θ (𝒞.projPt (P.verts i) θ) ≤ cwArcLen θ (P.supportLeft θ) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' P.finset_univ_nonempty
    (fun k ↦ cwArcLen θ (𝒞.projPt (P.verts k) θ))
  change _ ≤ cwArcLen θ (rotateCw θ (P.maxCwArcLen θ))
  rw [maxCwArcLen, hj, rotateCw_cwArcLen, ← hj]
  exact Finset.le_sup' (f := fun k ↦ cwArcLen θ (𝒞.projPt (P.verts k) θ)) (Finset.mem_univ i)

private lemma disjoint_cwSide_closure_of_verts_in_ccwClosedSide (P : ConvexPolygonInDisk 𝒞)
    {c : ProperDiskCurve} (hc : 𝒞.Represents c)
    (hvert : ∀ i : Fin P.numSides, (P.verts i).1 ∈ c.ccwClosedSide ∩ Disk2D) :
    Disjoint c.cwSide (closure P.carrier) := by
  have hfr : frontier P.carrier ⊆ c.ccwClosedSide ∩ Disk2D := by
    rw [P.frontier_eq]
    exact iUnion_subset fun i ↦
      (isConvex_ccwClosedSide_inter_disk 𝒞 hc).2
        (P.verts i) (P.verts (P.nextIdx i)) (hvert i) (hvert (P.nextIdx i))
  have hfr_disj : Disjoint c.cwSide (frontier P.carrier) :=
    disjoint_left.mpr fun z hz hzf ↦ by
      rcases ccwClosedSide_inter_disk_eq c ▸ hfr hzf with hccw | htr
      · exact disjoint_left.mp c.disjoint_cwSide_ccwSide hz hccw
      · exact disjoint_left.mp c.cwSide_disjoint_image hz htr.1
  have hcov : c.cwSide ⊆ P.carrier ∪ (closure P.carrier)ᶜ := fun z hz ↦ by
    by_cases hcl : z ∈ closure P.carrier
    · left; by_contra hnotP
      exact disjoint_left.mp hfr_disj hz ⟨hcl, P.isOpen.interior_eq.symm ▸ hnotP⟩
    · exact Or.inr hcl
  rcases c.cwSide_isConnected.isPreconnected.subset_or_subset P.isOpen
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcov with
      hsubP | hsubC
  · exfalso
    have hs_cl : c.startPt.1 ∈ closure c.cwSide :=
      frontier_subset_closure (c.frontier_cwSide ▸ Or.inr c.startPt_mem_image)
    linarith [circlePt_norm c.startPt, mem_ball_zero_iff.mp
      (P.closure_subset_disk (closure_mono hsubP hs_cl))]
  · exact disjoint_left.mpr fun z hz hcl ↦ hsubC hz hcl

private lemma disjoint_cwSide_supportRight_closure (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) :
    Disjoint (𝒞.line (P.supportRight_ne_self θ).symm).cwSide (closure P.carrier) := by
  set h := (P.supportRight_ne_self θ).symm
  refine P.disjoint_cwSide_closure_of_verts_in_ccwClosedSide (𝒞.line_represents h) fun i ↦ ?_
  rw [ccwClosedSide_inter_disk_eq]
  rcases (P.cwArcLen_supportRight_le_vert θ i).eq_or_lt with heq | hlt
  · exact Or.inr ((mem_diskTrace_line_iff_projPt_eq 𝒞 h (P.verts i)).mpr
      (cwArcLen_inj_right heq.symm))
  · exact Or.inl ((mem_ccwSide_line_iff_projPt_mem_openCwArc 𝒞 h (P.verts i)).mpr
      ((mem_openCwArc_symm_iff h).mpr hlt))

private lemma disjoint_ccwSide_supportLeft_closure (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) :
    Disjoint (𝒞.line (P.supportLeft_ne_self θ).symm).ccwSide (closure P.carrier) := by
  set h := (P.supportLeft_ne_self θ).symm
  rw [← ProperDiskCurve.cwSide_reverse]
  refine P.disjoint_cwSide_closure_of_verts_in_ccwClosedSide
      (𝒞.line_represents h).reverse fun i ↦ ?_
  simp only [ProperDiskCurve.ccwClosedSide_reverse, cwClosedSide_inter_disk_eq]
  rcases (P.cwArcLen_vert_le_supportLeft θ i).eq_or_lt with heq | hlt
  · exact Or.inr ((mem_diskTrace_line_iff_projPt_eq 𝒞 h (P.verts i)).mpr
      (cwArcLen_inj_right heq))
  · exact Or.inl ((mem_cwSide_line_iff_projPt_mem_openCwArc 𝒞 h (P.verts i)).mpr
      (mem_openCwArc_iff.mpr ⟨cwArcLen_pos_iff.mpr (𝒞.projPt_ne_self (P.verts i) θ).symm, hlt⟩))

/-- Every point $z \in \overline{P}$ projects to a boundary point at clockwise distance at least
$\mathrm{cwArcLen}(\theta, g_2(\theta))$ from $\theta$. -/
theorem cwArcLen_supportRight_le_of_mem_closure (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    {z : DiskPt} (hz : z.1 ∈ closure P.carrier) :
    cwArcLen θ (P.supportRight θ) ≤ cwArcLen θ (𝒞.projPt z θ) := by
  by_contra hlt; push Not at hlt
  have hcw : z.1 ∈ (𝒞.line (P.supportRight_ne_self θ).symm).cwSide :=
    (mem_cwSide_line_iff_projPt_mem_openCwArc 𝒞 (P.supportRight_ne_self θ).symm z).mpr
      (mem_openCwArc_iff.mpr ⟨cwArcLen_pos_iff.mpr (𝒞.projPt_ne_self z θ).symm, hlt⟩)
  exact disjoint_left.mp (P.disjoint_cwSide_supportRight_closure θ) hcw hz

/-- Every point $z \in \overline{P}$ projects to a boundary point at clockwise distance at most
$\mathrm{cwArcLen}(\theta, g_1(\theta))$ from $\theta$. -/
theorem le_cwArcLen_supportLeft_of_mem_closure (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    {z : DiskPt} (hz : z.1 ∈ closure P.carrier) :
    cwArcLen θ (𝒞.projPt z θ) ≤ cwArcLen θ (P.supportLeft θ) := by
  by_contra hgt; push Not at hgt
  have hccw : z.1 ∈ (𝒞.line (P.supportLeft_ne_self θ).symm).ccwSide :=
    (mem_ccwSide_line_iff_projPt_mem_openCwArc 𝒞 (P.supportLeft_ne_self θ).symm z).mpr
      ((mem_openCwArc_symm_iff (P.supportLeft_ne_self θ).symm).mpr hgt)
  exact disjoint_left.mp (P.disjoint_ccwSide_supportLeft_closure θ) hccw hz

/-- For every interior point $x \in P$, the boundary points
$(\theta, g_2(\theta), x_\theta, g_1(\theta))$ lie in strict clockwise cyclic order. -/
theorem strictCyclicOrder4_support_projPt (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt)
    {x : DiskPt} (hx : x.1 ∈ P.carrier) :
    StrictCyclicOrder4 θ (P.supportRight θ) (𝒞.projPt x θ) (P.supportLeft θ) := by
  have hle₁ := P.cwArcLen_supportRight_le_of_mem_closure θ (subset_closure hx)
  have hle₂ := P.le_cwArcLen_supportLeft_of_mem_closure θ (subset_closure hx)
  have hne₁ : 𝒞.projPt x θ ≠ P.supportRight θ := fun heq ↦ by
    set L := 𝒞.line (P.supportRight_ne_self θ).symm
    have hxL := (mem_diskTrace_line_iff_projPt_eq 𝒞 (P.supportRight_ne_self θ).symm x).mpr heq
    have hx_cl : x.1 ∈ closure L.cwSide :=
      frontier_subset_closure (by rw [L.frontier_cwSide]; exact Or.inr hxL.1)
    obtain ⟨w, hwP, hwcw⟩ := mem_closure_iff.mp hx_cl P.carrier P.isOpen hx
    exact disjoint_left.mp (P.disjoint_cwSide_supportRight_closure θ) hwcw (subset_closure hwP)
  have hne₂ : 𝒞.projPt x θ ≠ P.supportLeft θ := fun heq ↦ by
    set L := 𝒞.line (P.supportLeft_ne_self θ).symm
    have hxL := (mem_diskTrace_line_iff_projPt_eq 𝒞 (P.supportLeft_ne_self θ).symm x).mpr heq
    have hx_cl : x.1 ∈ closure L.ccwSide :=
      frontier_subset_closure (by rw [L.frontier_ccwSide]; exact Or.inr hxL.1)
    obtain ⟨w, hwP, hwccw⟩ := mem_closure_iff.mp hx_cl P.carrier P.isOpen hx
    exact disjoint_left.mp (P.disjoint_ccwSide_supportLeft_closure θ) hwccw (subset_closure hwP)
  rw [strictCyclicOrder4_iff_cwArcLen]
  exact ⟨cwArcLen_pos_iff.mpr (P.supportRight_ne_self θ).symm,
    lt_of_le_of_ne hle₁ (fun e ↦ hne₁ (cwArcLen_inj_right e.symm)),
    lt_of_le_of_ne hle₂ (fun e ↦ hne₂ (cwArcLen_inj_right e))⟩

theorem supportRight_ne_supportLeft (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) :
    P.supportRight θ ≠ P.supportLeft θ := by
  obtain ⟨x, hx⟩ := P.nonempty
  exact (P.strictCyclicOrder4_support_projPt θ (x := ⟨x, P.subset_disk hx⟩) hx).ne₂₄

private lemma continuous_cwArcLen_projFrom (𝒞 : CurveSystem) (θ : CirclePt) :
    Continuous (fun z : DiskPt ↦ cwArcLen θ (𝒞.projPt z θ)) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hpf : ContinuousAt (fun x : DiskPt ↦ 𝒞.projPt x θ) z := by
    rw [← projFrom_def]; exact (continuous_projFrom 𝒞 θ).continuousAt
  exact ContinuousAt.comp (g := fun p : CirclePt × CirclePt ↦ cwArcLen p.1 p.2)
    (f := fun x : DiskPt ↦ (θ, 𝒞.projPt x θ))
    (continuousAt_cwArcLen (𝒞.projPt_ne_self z θ).symm) (continuousAt_const.prodMk hpf)

private lemma mem_closure_subtype_carrier (P : ConvexPolygonInDisk 𝒞) {z : DiskPt}
    (hz : z.1 ∈ closure P.carrier) :
    z ∈ closure {x : DiskPt | x.1 ∈ P.carrier} := by
  rw [Metric.mem_closure_iff] at hz ⊢
  intro ε hε
  obtain ⟨w, hwP, hwdist⟩ := hz ε hε
  exact ⟨⟨w, P.subset_disk hwP⟩, hwP, by simpa [Subtype.dist_eq] using hwdist⟩

/-- Minimality and uniqueness of the supporting boundary pair $(g_2(\theta), g_1(\theta))$:
any bounding pair $(\eta, \xi)$ with $(\theta, \eta, x_\theta, \xi)$ in strict clockwise cyclic
order for all $x \in P$ encloses $(g_2(\theta), g_1(\theta))$, and $(g_2(\theta), g_1(\theta))$ is
unique among minimal such pairs. -/
theorem support_minimal_and_unique (P : ConvexPolygonInDisk 𝒞) (θ : CirclePt) :
    (∀ η ξ : CirclePt,
      (∀ x : DiskPt, x.1 ∈ P.carrier → StrictCyclicOrder4 θ η (𝒞.projPt x θ) ξ) →
      cwArcLen θ η ≤ cwArcLen θ (P.supportRight θ) ∧
        cwArcLen θ (P.supportLeft θ) ≤ cwArcLen θ ξ) ∧
    (∀ η ξ : CirclePt,
      (∀ x : DiskPt, x.1 ∈ P.carrier → StrictCyclicOrder4 θ η (𝒞.projPt x θ) ξ) →
      (∀ η' ξ' : CirclePt,
        (∀ x : DiskPt, x.1 ∈ P.carrier → StrictCyclicOrder4 θ η' (𝒞.projPt x θ) ξ') →
        cwArcLen θ η' ≤ cwArcLen θ η ∧ cwArcLen θ ξ ≤ cwArcLen θ ξ') →
      η = P.supportRight θ ∧ ξ = P.supportLeft θ) := by
  have hmin : ∀ η ξ : CirclePt,
      (∀ x : DiskPt, x.1 ∈ P.carrier → StrictCyclicOrder4 θ η (𝒞.projPt x θ) ξ) →
      cwArcLen θ η ≤ cwArcLen θ (P.supportRight θ) ∧
        cwArcLen θ (P.supportLeft θ) ≤ cwArcLen θ ξ := by
    intro η ξ hbound
    have hcont := continuous_cwArcLen_projFrom 𝒞 θ
    obtain ⟨i, hi⟩ := P.exists_vert_supportRight θ
    obtain ⟨j, hj⟩ := P.exists_vert_supportLeft θ
    have hcl_lo : closure {x : DiskPt | x.1 ∈ P.carrier} ⊆
        {z : DiskPt | cwArcLen θ η ≤ cwArcLen θ (𝒞.projPt z θ)} :=
      closure_minimal (fun x hx ↦
        (strictCyclicOrder4_iff_cwArcLen.mp (hbound x hx)).2.1.le)
        (isClosed_le continuous_const hcont)
    have hcl_hi : closure {x : DiskPt | x.1 ∈ P.carrier} ⊆
        {z : DiskPt | cwArcLen θ (𝒞.projPt z θ) ≤ cwArcLen θ ξ} :=
      closure_minimal (fun x hx ↦
        (strictCyclicOrder4_iff_cwArcLen.mp (hbound x hx)).2.2.le)
        (isClosed_le hcont continuous_const)
    exact ⟨by rw [hi]; exact hcl_lo (P.mem_closure_subtype_carrier (P.vert_mem_closure i)),
      by rw [hj]; exact hcl_hi (P.mem_closure_subtype_carrier (P.vert_mem_closure j))⟩
  refine ⟨hmin, fun η ξ hbound hmin' ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hmin η ξ hbound
  obtain ⟨h3, h4⟩ := hmin' (P.supportRight θ) (P.supportLeft θ)
    (fun x hx ↦ P.strictCyclicOrder4_support_projPt θ hx)
  exact ⟨cwArcLen_inj_right (le_antisymm h1 h3), cwArcLen_inj_right (le_antisymm h4 h2)⟩

/-- If $\theta$ is an endpoint of a side line $\sigma_i$ of $P$, then the other endpoint $\zeta$
of $\sigma_i$ coincides with either $g_2(\theta)$ or $g_1(\theta)$. -/
theorem sideLine_other_endpoint_eq_support (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides)
    {θ ζ : CirclePt} (hend : (P.sideLine i).endpoints = {θ, ζ}) :
    ζ = P.supportRight θ ∨ ζ = P.supportLeft θ := by
  have hθζ : θ ≠ ζ := fun e ↦ by
    subst e
    have hs : (P.sideLine i).startPt ∈ ({θ, θ} : Set CirclePt) :=
      hend ▸ (P.sideLine i).startPt_mem_endpoints
    have he : (P.sideLine i).endPt ∈ ({θ, θ} : Set CirclePt) :=
      hend ▸ (P.sideLine i).endPt_mem_endpoints
    simp only [mem_insert_iff, mem_singleton_iff, or_self] at hs he
    exact (P.sideLine i).startPt_ne_endPt (hs.trans he.symm)
  set L := 𝒞.line hθζ
  have himg : (P.sideLine i).image = L.image :=
    𝒞.unique_of_circle' (P.sideLine_represents i) (𝒞.line_represents hθζ) hθζ hend
      (𝒞.line_endpoints hθζ)
  have hdisj : Disjoint L.image P.carrier := himg ▸ P.sideLine_disjoint_carrier i
  have hsub : P.carrier ⊆ L.cwSide ∪ L.ccwSide := fun z hz ↦ by
    rw [← L.disk_sdiff_image_eq_union]
    exact ⟨P.subset_disk hz, fun hzL ↦ disjoint_left.mp hdisj hzL hz⟩
  have hproj_i : 𝒞.projPt (P.verts i) θ = ζ :=
    𝒞.projPt_eq_of_represents (P.sideLine_represents i)
      (𝒞.left_mem_curveThrough (P.verts_ne_next i)) hend
  have hle_right : cwArcLen θ (P.supportRight θ) ≤ cwArcLen θ ζ :=
    hproj_i ▸ P.cwArcLen_supportRight_le_vert θ i
  have hle_left : cwArcLen θ ζ ≤ cwArcLen θ (P.supportLeft θ) :=
    hproj_i ▸ P.cwArcLen_vert_le_supportLeft θ i
  have hcont := continuous_cwArcLen_projFrom 𝒞 θ
  rcases P.isConnected_carrier.isPreconnected.subset_or_subset L.cwSide_isOpen L.ccwSide_isOpen
      L.disjoint_cwSide_ccwSide hsub with hcw | hccw
  · right
    obtain ⟨j, hj⟩ := P.exists_vert_supportLeft θ
    have hcl : closure {x : DiskPt | x.1 ∈ P.carrier} ⊆
        {z : DiskPt | cwArcLen θ (𝒞.projPt z θ) ≤ cwArcLen θ ζ} :=
      closure_minimal (fun x hx ↦
        (mem_openCwArc_iff.mp
          ((mem_cwSide_line_iff_projPt_mem_openCwArc 𝒞 hθζ x).mp (hcw hx))).2.le)
        (isClosed_le hcont continuous_const)
    have hge : cwArcLen θ (P.supportLeft θ) ≤ cwArcLen θ ζ := by
      rw [hj]; exact hcl (P.mem_closure_subtype_carrier (P.vert_mem_closure j))
    exact cwArcLen_inj_right (le_antisymm hle_left hge)
  · left
    obtain ⟨j, hj⟩ := P.exists_vert_supportRight θ
    have hcl : closure {x : DiskPt | x.1 ∈ P.carrier} ⊆
        {z : DiskPt | cwArcLen θ ζ ≤ cwArcLen θ (𝒞.projPt z θ)} :=
      closure_minimal (fun x hx ↦
        ((mem_openCwArc_symm_iff hθζ).mp
          ((mem_ccwSide_line_iff_projPt_mem_openCwArc 𝒞 hθζ x).mp (hccw hx))).le)
        (isClosed_le continuous_const hcont)
    have hle : cwArcLen θ ζ ≤ cwArcLen θ (P.supportRight θ) := by
      rw [hj]; exact hcl (P.mem_closure_subtype_carrier (P.vert_mem_closure j))
    exact cwArcLen_inj_right (le_antisymm hle hle_right)

private lemma continuous_cwArcLen_vert (P : ConvexPolygonInDisk 𝒞) (i : Fin P.numSides) :
    Continuous (fun θ : CirclePt ↦ cwArcLen θ (𝒞.projPt (P.verts i) θ)) := by
  rw [continuous_iff_continuousAt]
  intro θ
  have hpa : ContinuousAt (fun η : CirclePt ↦ 𝒞.projPt (P.verts i) η) θ := by
    rw [← projAt_def]; exact (continuous_projAt 𝒞 (P.verts i)).continuousAt
  exact ContinuousAt.comp (g := fun p : CirclePt × CirclePt ↦ cwArcLen p.1 p.2)
    (f := fun η : CirclePt ↦ (η, 𝒞.projPt (P.verts i) η))
    (continuousAt_cwArcLen (𝒞.projPt_ne_self (P.verts i) θ).symm) (continuousAt_id.prodMk hpa)

/-- Lemma `continn` of `arXiv:2311.05968` for $g_2(\theta) = \eta_\theta$: the right supporting
boundary map is continuous on $\partial\mathbb{D}^2$. -/
theorem continuous_supportRight (P : ConvexPolygonInDisk 𝒞) : Continuous P.supportRight := by
  change Continuous (fun θ ↦ rotateCw θ (P.minCwArcLen θ))
  refine continuous_rotateCw.comp (continuous_id.prodMk ?_)
  exact continuous_finset_inf' Finset.univ P.finset_univ_nonempty
    (fun i θ ↦ cwArcLen θ (𝒞.projPt (P.verts i) θ))
    (fun i _ ↦ P.continuous_cwArcLen_vert i)

/-- Lemma `continn` of `arXiv:2311.05968` for $g_1(\theta) = \xi_\theta$: the left supporting
boundary map is continuous on $\partial\mathbb{D}^2$. -/
theorem continuous_supportLeft (P : ConvexPolygonInDisk 𝒞) : Continuous P.supportLeft := by
  change Continuous (fun θ ↦ rotateCw θ (P.maxCwArcLen θ))
  refine continuous_rotateCw.comp (continuous_id.prodMk ?_)
  exact continuous_finset_sup' Finset.univ P.finset_univ_nonempty
    (fun i θ ↦ cwArcLen θ (𝒞.projPt (P.verts i) θ))
    (fun i _ ↦ P.continuous_cwArcLen_vert i)

end ConvexPolygonInDisk

end Papers.arxiv_2311_05968
