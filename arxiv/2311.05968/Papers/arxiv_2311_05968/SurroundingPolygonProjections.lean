module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2311_05968.SurroundingPolygonGeometry

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Compactness.Compact

/-!
# Boundary Projections, Transversality `(C4)`, and Supporting Maps for Surrounding Polygons

Formalizes Subsection 4.1 (`polygon_metic_charitos_etal_final.tex:913-938`) projection geometry
(Lemmas 2 and 3), transversality `(C4)` for `ρ`-isometric lines meeting `K`, half-disk convexity,
side-line disjointness `σ_i ∩ P = ∅`, and continuity of the supporting boundary maps `g₁, g₂`
in `SurroundingPolygonData X`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

/-! ### 1. Private Circle-Rotation and Finset Continuity Helpers -/

section Helpers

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

private lemma mem_openCwArc_iff_cwArcLen_between' {θ u v w : CirclePt}
    (huv : cwArcLen θ u < cwArcLen θ v) :
    w ∈ openCwArc u v ↔ cwArcLen θ u < cwArcLen θ w ∧ cwArcLen θ w < cwArcLen θ v := by
  have hadd_uv := cwArcLen_add_of_le huv.le
  rw [mem_openCwArc_iff]
  constructor
  · rintro ⟨_, hlt⟩
    have hmem := (mem_cwArc_iff_cwArcLen_between huv.le).mp (mem_cwArc_iff_le.mpr hlt.le)
    have hadd_uw := cwArcLen_add_of_le hmem.1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hadd_uw := cwArcLen_add_of_le h1.le
    exact ⟨by linarith, by linarith⟩

private lemma mem_openCwArc_iff_cwArcLen_outside' {θ u v w : CirclePt}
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

private lemma mem_openCwArc_symm_iff' {θ u w : CirclePt} (h : θ ≠ u) :
    w ∈ openCwArc u θ ↔ cwArcLen θ u < cwArcLen θ w := by
  have hlt : cwArcLen θ θ < cwArcLen θ u := by rw [cwArcLen_self]; exact cwArcLen_pos_iff.mpr h
  rw [mem_openCwArc_iff_cwArcLen_outside' hlt, cwArcLen_self]
  exact ⟨fun h1 ↦ h1.resolve_left (not_lt.mpr (cwArcLen_nonneg θ w)), Or.inr⟩

private lemma strictCyclicOrder4_iff_cwArcLen' {θ a b c : CirclePt} :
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
    exact ⟨hθb, mem_openCwArc_iff.mpr ⟨ha, hab⟩, (mem_openCwArc_symm_iff' hθb).mpr hbc⟩

private noncomputable def rotateCw' (θ : CirclePt) (t : ℝ) : CirclePt :=
  ⟨θ.1 * Complex.exp (-(Complex.I * (t : ℂ))), by
    rw [mem_sphere_zero_iff_norm, norm_mul, circlePt_norm, one_mul,
      show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]⟩

private lemma continuous_rotateCw' : Continuous (fun p : CirclePt × ℝ ↦ rotateCw' p.1 p.2) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg))) _

private lemma cwArcLen_rotateCw' (θ : CirclePt) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (2 * Real.pi)) :
    cwArcLen θ (rotateCw' θ t) = t := by
  refine (eq_cwArcLen_of_mem_Ico ht ?_).symm
  change Complex.exp (Complex.I * t) = θ.1 / (θ.1 * Complex.exp (-(Complex.I * t)))
  rw [div_mul_eq_div_div, div_self (circlePt_ne_zero θ), one_div, ← Complex.exp_neg, neg_neg]

private lemma rotateCw'_cwArcLen (θ η : CirclePt) : rotateCw' θ (cwArcLen θ η) = η := by
  apply Subtype.ext
  change θ.1 * Complex.exp (-(Complex.I * (cwArcLen θ η : ℂ))) = η.1
  rw [Complex.exp_neg, exp_I_mul_cwArcLen, inv_div, mul_div_cancel₀ η.1 (circlePt_ne_zero θ)]

private lemma continuous_finset_inf'' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.inf' hs (fun i ↦ f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_cons_self i t)
    have h2 : Continuous (fun a ↦ t.inf' ht (fun j ↦ f j a)) :=
      ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))
    convert h1.min h2 using 1
    ext a; rw [Finset.inf'_cons]

private lemma continuous_finset_sup'' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_cons_self i t)
    have h2 : Continuous (fun a ↦ t.sup' ht (fun j ↦ f j a)) :=
      ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))
    convert h1.max h2 using 1
    ext a; rw [Finset.sup'_cons]

private lemma isIsometricLine_isometry {X : Type*} [MetricSpace X] {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) : Isometry σ :=
  isometry_iff_dist_eq.mpr fun s t ↦ by
    rw [Metric.isIsometricLine_iff.mp hσ, Real.dist_eq]

private lemma isIsometricLine_continuous {X : Type*} [MetricSpace X] {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) : Continuous σ :=
  (isIsometricLine_isometry hσ).continuous

private lemma isIsometricLine_injective {X : Type*} [MetricSpace X] {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) : Function.Injective σ :=
  (isIsometricLine_isometry hσ).injective

end Helpers

namespace SurroundingPolygonData

variable {X : Type*} [MetricSpace X] (S : SurroundingPolygonData X)

/-! ### 2. Geodesic-Line Curves and Boundary Projections -/

/-- Every `ρ`-isometric line meeting `S.K` intersects `S.K` in an open interval `Ioo a b` and
`closure S.K` in `Icc a b`, with endpoints `σ a, σ b ∈ S.boundary.carrier`. -/
theorem exists_interval_of_isIsometricLine {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    (hne : (range σ ∩ S.K).Nonempty) :
    ∃ a b : ℝ, a < b ∧ σ ⁻¹' S.K = Ioo a b ∧ σ ⁻¹' closure S.K = Icc a b ∧
      σ a ∈ S.boundary.carrier ∧ σ b ∈ S.boundary.carrier := by
  have := S.properSpace
  have := S.isStraight
  let U : Set ℝ := σ ⁻¹' S.K
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀K⟩ := hne
  have hU_ne : U.Nonempty := ⟨t₀, ht₀K⟩
  have hU_open : IsOpen U := S.isOpen_K.preimage (isIsometricLine_continuous hσ)
  obtain ⟨R, hR⟩ := S.isBounded_K.subset_closedBall (σ t₀)
  have hU_bdd_lo : BddBelow U := ⟨t₀ - R, fun t ht ↦ by
    have h1 : dist (σ t) (σ t₀) ≤ R := hR ht
    rw [Metric.isIsometricLine_iff.mp hσ] at h1
    linarith [neg_le_abs (t - t₀)]⟩
  have hU_bdd_hi : BddAbove U := ⟨t₀ + R, fun t ht ↦ by
    have h1 : dist (σ t) (σ t₀) ≤ R := hR ht
    rw [Metric.isIsometricLine_iff.mp hσ] at h1
    linarith [le_abs_self (t - t₀)]⟩
  let a : ℝ := sInf U
  let b : ℝ := sSup U
  have hU_sub : U ⊆ Ioo a b := fun t ht ↦ by
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open t ht
    have hm : t - δ / 2 ∈ U := hδ_ball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
    have hp : t + δ / 2 ∈ U := hδ_ball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hU_bdd_lo hm) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hU_bdd_hi hp)⟩
  have hab : a < b := by
    have h := hU_sub ht₀K
    exact h.1.trans h.2
  have hIoo_sub : Ioo a b ⊆ U := fun t ht ↦ by
    obtain ⟨t₁, ht₁, ht₁_lt⟩ := (csInf_lt_iff hU_bdd_lo hU_ne).mp ht.1
    obtain ⟨t₂, ht₂, ht₂_gt⟩ := (lt_csSup_iff hU_bdd_hi hU_ne).mp ht.2
    have h12 : t₁ < t₂ := ht₁_lt.trans ht₂_gt
    have hbet : dist (σ t₁) (σ t) + dist (σ t) (σ t₂) = dist (σ t₁) (σ t₂) := by
      rw [Metric.isIsometricLine_iff.mp hσ, Metric.isIsometricLine_iff.mp hσ,
        Metric.isIsometricLine_iff.mp hσ, abs_of_nonpos (sub_nonpos.mpr ht₁_lt.le),
        abs_of_nonpos (sub_nonpos.mpr ht₂_gt.le), abs_of_nonpos (sub_nonpos.mpr h12.le)]
      ring
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (σ t₁) (σ t₂)
    obtain ⟨r, hr, hr_eq⟩ := mem_isGeodesicSegment_of_between hbet hγ
    change σ t ∈ S.K
    rw [← hr_eq]
    exact (Metric.isGeodesicallyConvex_iff.mp S.isConvex_K) hγ ht₁ ht₂ r hr
  have hU_eq : U = Ioo a b := Set.Subset.antisymm hU_sub hIoo_sub
  have ha_cl : σ a ∈ closure S.K := by
    have ha_in : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact left_mem_Icc.mpr hab.le
    rw [← hU_eq] at ha_in
    exact closure_mono (image_subset_iff.mpr fun _ hx ↦ hx)
      (image_closure_subset_closure_image (isIsometricLine_continuous hσ) ⟨a, ha_in, rfl⟩)
  have hb_cl : σ b ∈ closure S.K := by
    have hb_in : b ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact right_mem_Icc.mpr hab.le
    rw [← hU_eq] at hb_in
    exact closure_mono (image_subset_iff.mpr fun _ hx ↦ hx)
      (image_closure_subset_closure_image (isIsometricLine_continuous hσ) ⟨b, hb_in, rfl⟩)
  have ha_bd : σ a ∈ S.boundary.carrier := by
    rw [S.boundary_carrier, frontier, S.isOpen_K.interior_eq]
    exact ⟨ha_cl, fun haK ↦ by change a ∈ U at haK; rw [hU_eq] at haK; exact haK.1.ne rfl⟩
  have hb_bd : σ b ∈ S.boundary.carrier := by
    rw [S.boundary_carrier, frontier, S.isOpen_K.interior_eq]
    exact ⟨hb_cl, fun hbK ↦ by change b ∈ U at hbK; rw [hU_eq] at hbK; exact hbK.2.ne rfl⟩
  have hcl_eq : σ ⁻¹' closure S.K = Icc a b := by
    apply Set.Subset.antisymm
    · intro t ht
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      let m : ℝ := (a + b) / 2
      have hm_ioo : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
      have hmK : σ m ∈ S.K := hIoo_sub hm_ioo
      rcases hnot with hlt_a | hgt_b
      · have hbet : dist (σ t) (σ a) + dist (σ a) (σ m) = dist (σ t) (σ m) := by
          rw [Metric.isIsometricLine_iff.mp hσ, Metric.isIsometricLine_iff.mp hσ,
            Metric.isIsometricLine_iff.mp hσ, abs_of_nonpos (sub_nonpos.mpr hlt_a.le),
            abs_of_nonpos (sub_nonpos.mpr hm_ioo.1.le),
            abs_of_nonpos (sub_nonpos.mpr (hlt_a.trans hm_ioo.1).le)]
          ring
        have haK : σ a ∈ S.K := mem_of_between_closure_and_interior S.planeHomeo S.isOpen_K
          S.isConvex_K hmK ht hbet (fun e ↦ hlt_a.ne' (isIsometricLine_injective hσ e))
          (fun e ↦ hm_ioo.1.ne (isIsometricLine_injective hσ e))
        change a ∈ U at haK; rw [hU_eq] at haK; exact haK.1.ne rfl
      · have hbet : dist (σ t) (σ b) + dist (σ b) (σ m) = dist (σ t) (σ m) := by
          rw [Metric.isIsometricLine_iff.mp hσ, Metric.isIsometricLine_iff.mp hσ,
            Metric.isIsometricLine_iff.mp hσ, abs_of_nonneg (sub_nonneg.mpr hgt_b.le),
            abs_of_nonneg (sub_nonneg.mpr hm_ioo.2.le),
            abs_of_nonneg (sub_nonneg.mpr (hm_ioo.2.trans hgt_b).le)]
          ring
        have hbK : σ b ∈ S.K := mem_of_between_closure_and_interior S.planeHomeo S.isOpen_K
          S.isConvex_K hmK ht hbet (fun e ↦ hgt_b.ne (isIsometricLine_injective hσ e))
          (fun e ↦ hm_ioo.2.ne' (isIsometricLine_injective hσ e))
        change b ∈ U at hbK; rw [hU_eq] at hbK; exact hbK.2.ne rfl
    · rw [← closure_Ioo hab.ne, ← hU_eq]
      exact (isClosed_closure.preimage (isIsometricLine_continuous hσ)).closure_subset_iff.mpr
        (Set.preimage_mono subset_closure)
  exact ⟨a, b, hab, hU_eq, hcl_eq, ha_bd, hb_bd⟩

/-- Build a `ProperDiskCurve` from an isometric line `σ` with `σ ⁻¹' S.K = Ioo a b` and
`σ ⁻¹' closure S.K = Icc a b`, sending `[0, 1]` to `S.Φ (σ (a + t (b - a)))`. -/
noncomputable def curveOfInterval {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    {a b : ℝ} (hab : a < b) (hK : σ ⁻¹' S.K = Ioo a b)
    (hcl : σ ⁻¹' closure S.K = Icc a b) : ProperDiskCurve where
  toFun t := (S.Φ ⟨σ (a + (t : ℝ) * (b - a)),
    hcl.symm.subset ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩⟩).1
  continuous_toFun := by
    refine continuous_subtype_val.comp (S.Φ.continuous.comp (Continuous.subtype_mk ?_ _))
    exact (isIsometricLine_continuous hσ).comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const))
  injective_toFun t₁ t₂ h := by
    have h1 := S.Φ.injective (Subtype.ext h)
    have h2 : a + (t₁ : ℝ) * (b - a) = a + (t₂ : ℝ) * (b - a) :=
      isIsometricLine_injective hσ (congrArg Subtype.val h1)
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') (add_left_cancel h2))
  start_mem_circle := by
    have ha_bd : σ a ∈ S.boundary.carrier := by
      have ha_cl : σ a ∈ closure S.K := hcl.symm.subset ⟨le_rfl, hab.le⟩
      have ha_not : σ a ∉ S.K := fun h ↦ (hK ▸ (show a ∈ σ ⁻¹' S.K from h)).1.ne rfl
      rw [S.boundary_carrier, frontier, S.isOpen_K.interior_eq]
      exact ⟨ha_cl, ha_not⟩
    have h0 : a + ((0 : unitInterval) : ℝ) * (b - a) = a := by simp
    have heq := S.Φ_boundary ⟨σ a, ha_bd⟩
    simp [heq]
  end_mem_circle := by
    have hb_bd : σ b ∈ S.boundary.carrier := by
      have hb_cl : σ b ∈ closure S.K := hcl.symm.subset ⟨hab.le, le_rfl⟩
      have hb_not : σ b ∉ S.K := fun h ↦ (hK ▸ (show b ∈ σ ⁻¹' S.K from h)).2.ne rfl
      rw [S.boundary_carrier, frontier, S.isOpen_K.interior_eq]
      exact ⟨hb_cl, hb_not⟩
    have h1 : a + ((1 : unitInterval) : ℝ) * (b - a) = b := by simp
    have heq := S.Φ_boundary ⟨σ b, hb_bd⟩
    simp [heq]
  interior_mem_disk t ht0 ht1 := by
    have ht_gt : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun e ↦ ht0 (Subtype.ext e.symm))
    have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e ↦ ht1 (Subtype.ext e))
    have hmem : σ (a + (t : ℝ) * (b - a)) ∈ S.K := by
      rw [← Set.mem_preimage, hK]
      exact ⟨by nlinarith, by nlinarith⟩
    exact (S.Φ_interior ⟨σ (a + (t : ℝ) * (b - a)),
      hcl.symm.subset ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩⟩).mp hmem

@[simp]
theorem curveOfInterval_startPt {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    {a b : ℝ} (hab : a < b) (hK : σ ⁻¹' S.K = Ioo a b) (hcl : σ ⁻¹' closure S.K = Icc a b)
    (ha : σ a ∈ S.boundary.carrier) :
    (S.curveOfInterval hσ hab hK hcl).startPt = S.boundary.toCircle ⟨σ a, ha⟩ := by
  apply Subtype.ext
  have h0 : a + ((0 : unitInterval) : ℝ) * (b - a) = a := by simp
  rw [ProperDiskCurve.coe_startPt]
  dsimp only [curveOfInterval]
  simpa [h0] using S.Φ_boundary ⟨σ a, ha⟩

@[simp]
theorem curveOfInterval_endPt {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    {a b : ℝ} (hab : a < b) (hK : σ ⁻¹' S.K = Ioo a b) (hcl : σ ⁻¹' closure S.K = Icc a b)
    (hb : σ b ∈ S.boundary.carrier) :
    (S.curveOfInterval hσ hab hK hcl).endPt = S.boundary.toCircle ⟨σ b, hb⟩ := by
  apply Subtype.ext
  have h1 : a + ((1 : unitInterval) : ℝ) * (b - a) = b := by simp
  rw [ProperDiskCurve.coe_endPt]
  dsimp only [curveOfInterval]
  simpa [h1] using S.Φ_boundary ⟨σ b, hb⟩

theorem mem_diskTrace_curveOfInterval_iff {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    {a b : ℝ} (hab : a < b) (hK : σ ⁻¹' S.K = Ioo a b) (hcl : σ ⁻¹' closure S.K = Icc a b)
    {x : ↥S.K} :
    (S.KDiskPt x).1 ∈ (S.curveOfInterval hσ hab hK hcl).diskTrace ↔ x.1 ∈ range σ := by
  constructor
  · rintro ⟨⟨t, ht⟩, -⟩
    dsimp only [curveOfInterval] at ht
    rw [S.KDiskPt_val] at ht
    exact ⟨a + (t : ℝ) * (b - a), S.Φ_val_injective ht⟩
  · rintro ⟨s, hs⟩
    have hs_ioo : s ∈ Ioo a b := by rw [← hK, Set.mem_preimage, hs]; exact x.2
    let t : unitInterval := ⟨(s - a) / (b - a),
      div_nonneg (sub_nonneg.mpr hs_ioo.1.le) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hs_ioo.2])⟩
    have hts : a + (t : ℝ) * (b - a) = s := by
      dsimp only [t]; field_simp [(sub_pos.mpr hab).ne']; ring
    refine ⟨⟨t, ?_⟩, (S.KDiskPt x).2⟩
    have hsub_eq : (⟨σ (a + (t : ℝ) * (b - a)),
        hcl.symm.subset ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩⟩ : ↥(closure S.K)) =
        ⟨x.1, subset_closure x.2⟩ := Subtype.ext ((congrArg σ hts).trans hs)
    dsimp only [curveOfInterval]
    rw [S.KDiskPt_val]
    exact congrArg (fun p : ↥(closure S.K) ↦ (S.Φ p).1) hsub_eq

theorem curveOfInterval_toFun {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    {a b : ℝ} (hab : a < b) (hK : σ ⁻¹' S.K = Ioo a b) (hcl : σ ⁻¹' closure S.K = Icc a b)
    (t : unitInterval) :
    (S.curveOfInterval hσ hab hK hcl).toFun t =
      (S.Φ ⟨σ (a + (t : ℝ) * (b - a)),
        hcl.symm.subset ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩⟩).1 := by
  unfold curveOfInterval; rfl

/-- Canonical `ProperDiskCurve` obtained from an isometric line meeting `S.K`. -/
noncomputable def curveOfLine {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    (hne : (range σ ∩ S.K).Nonempty) : ProperDiskCurve :=
  let h := S.exists_interval_of_isIsometricLine hσ hne
  S.curveOfInterval hσ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
    h.choose_spec.choose_spec.2.2.1

theorem curveOfLine_eq {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    (hne : (range σ ∩ S.K).Nonempty) :
    S.curveOfLine hσ hne = S.curveOfInterval hσ
      (S.exists_interval_of_isIsometricLine hσ hne).choose_spec.choose_spec.1
      (S.exists_interval_of_isIsometricLine hσ hne).choose_spec.choose_spec.2.1
      (S.exists_interval_of_isIsometricLine hσ hne).choose_spec.choose_spec.2.2.1 := by
  unfold curveOfLine; rfl

theorem curveOfLine_startPt {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    (hne : (range σ ∩ S.K).Nonempty) :
    (S.curveOfLine hσ hne).startPt = S.boundary.toCircle
      ⟨σ (S.exists_interval_of_isIsometricLine hσ hne).choose,
        (S.exists_interval_of_isIsometricLine hσ hne).choose_spec.choose_spec.2.2.2.1⟩ := by
  let h := S.exists_interval_of_isIsometricLine hσ hne
  exact S.curveOfInterval_startPt hσ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
    h.choose_spec.choose_spec.2.2.1 h.choose_spec.choose_spec.2.2.2.1

theorem curveOfLine_endPt {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    (hne : (range σ ∩ S.K).Nonempty) :
    (S.curveOfLine hσ hne).endPt = S.boundary.toCircle
      ⟨σ (S.exists_interval_of_isIsometricLine hσ hne).choose_spec.choose,
        (S.exists_interval_of_isIsometricLine hσ hne).choose_spec.choose_spec.2.2.2.2⟩ := by
  let h := S.exists_interval_of_isIsometricLine hσ hne
  exact S.curveOfInterval_endPt hσ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
    h.choose_spec.choose_spec.2.2.1 h.choose_spec.choose_spec.2.2.2.2

theorem mem_diskTrace_curveOfLine_iff {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    (hne : (range σ ∩ S.K).Nonempty) (x : ↥S.K) :
    (S.KDiskPt x).1 ∈ (S.curveOfLine hσ hne).diskTrace ↔ x.1 ∈ range σ :=
  let h := S.exists_interval_of_isIsometricLine hσ hne
  S.mem_diskTrace_curveOfInterval_iff hσ h.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2.1

theorem endpoints_curveOfLine {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    (hne : (range σ ∩ S.K).Nonempty) (θ : S.boundary.BoundaryPt) :
    S.boundary.toCircle θ ∈ (S.curveOfLine hσ hne).endpoints ↔ θ.1 ∈ range σ := by
  let h := S.exists_interval_of_isIsometricLine hσ hne
  let a := h.choose
  let b := h.choose_spec.choose
  have hs := h.choose_spec.choose_spec
  change S.boundary.toCircle θ ∈ (S.curveOfInterval hσ hs.1 hs.2.1 hs.2.2.1).endpoints ↔
    θ.1 ∈ range σ
  rw [ProperDiskCurve.endpoints_def,
    S.curveOfInterval_startPt hσ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1,
    S.curveOfInterval_endPt hσ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2]
  constructor
  · rintro (he | he)
    · have hθ := congrArg Subtype.val (S.boundary.toCircle.injective he)
      exact ⟨a, hθ.symm⟩
    · have hθ := congrArg Subtype.val (S.boundary.toCircle.injective he)
      exact ⟨b, hθ.symm⟩
  · rintro ⟨s, hs_eq⟩
    have hs_cc : s ∈ Icc a b := by
      rw [← hs.2.2.1, Set.mem_preimage, hs_eq]
      exact frontier_subset_closure (S.boundary_carrier ▸ θ.2)
    have hs_not : s ∉ Ioo a b := by
      rw [← hs.2.1, Set.mem_preimage, hs_eq]
      exact fun hK' ↦ S.mem_K_ne_mem_frontier_K hK' θ.2 rfl
    rcases eq_or_lt_of_le hs_cc.1 with rfl | hlt
    · left; congr 1; exact Subtype.ext hs_eq.symm
    · have hsb : s = b := le_antisymm hs_cc.2 (le_of_not_gt fun h2 ↦ hs_not ⟨hlt, h2⟩)
      right; congr 1; exact Subtype.ext (hs_eq.symm.trans (congrArg σ hsb))

/-- Project a boundary point `θ ∈ ∂K` through an interior point `x ∈ K` to the opposite point of
`∂K` along the unique `ρ`-isometric line through `x` and `θ`. -/
noncomputable def projBoundary (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    S.boundary.BoundaryPt := by
  have := S.isStraight
  let hne := S.mem_K_ne_mem_frontier_K x.2 θ.2
  let σ := Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hne)
  have hspec := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hne)
  let h := S.exists_interval_of_isIsometricLine hspec.1 ⟨x.1, ⟨0, hspec.2.1⟩, x.2⟩
  exact ⟨σ h.choose, h.choose_spec.choose_spec.2.2.2.1⟩

theorem projBoundary_mem_range (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    (S.projBoundary x θ).1 ∈ range (Classical.choose
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1
        (S.mem_K_ne_mem_frontier_K x.2 θ.2))) := by
  unfold projBoundary; exact ⟨_, rfl⟩

theorem projBoundary_val (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    let hne := S.mem_K_ne_mem_frontier_K x.2 θ.2
    let σ := Classical.choose
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne)
    let hspec := Classical.choose_spec
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne)
    let h := S.exists_interval_of_isIsometricLine hspec.1 ⟨x.1, ⟨0, hspec.2.1⟩, x.2⟩
    (S.projBoundary x θ).1 = σ h.choose := by
  unfold projBoundary; rfl

theorem projBoundary_between_aux (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    let hne := S.mem_K_ne_mem_frontier_K x.2 θ.2
    let _σ := Classical.choose
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne)
    let hspec := Classical.choose_spec
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne)
    let h := S.exists_interval_of_isIsometricLine hspec.1 ⟨x.1, ⟨0, hspec.2.1⟩, x.2⟩
    h.choose < 0 ∧ h.choose_spec.choose = dist x.1 θ.1 ∧
      dist (S.projBoundary x θ).1 x.1 + dist x.1 θ.1 = dist (S.projBoundary x θ).1 θ.1 := by
  have := S.isStraight
  intro hne σ hspec h
  let a := h.choose
  let b := h.choose_spec.choose
  have hs := h.choose_spec.choose_spec
  have h0_ioo : (0 : ℝ) ∈ Ioo a b := by
    rw [← hs.2.1, Set.mem_preimage, hspec.2.1]; exact x.2
  have hd_cc : dist x.1 θ.1 ∈ Icc a b := by
    rw [← hs.2.2.1, Set.mem_preimage, hspec.2.2]
    exact frontier_subset_closure (S.boundary_carrier ▸ θ.2)
  have hd_not : dist x.1 θ.1 ∉ Ioo a b := by
    rw [← hs.2.1, Set.mem_preimage, hspec.2.2]
    exact fun hK' ↦ S.mem_K_ne_mem_frontier_K hK' θ.2 rfl
  have hd_pos : 0 < dist x.1 θ.1 := dist_pos.mpr hne
  have hb_eq : b = dist x.1 θ.1 := by
    refine le_antisymm ?_ hd_cc.2
    by_contra hlt; push Not at hlt
    exact hd_not ⟨h0_ioo.1.trans hd_pos, hlt⟩
  refine ⟨h0_ioo.1, hb_eq, ?_⟩
  change dist (σ a) x.1 + dist x.1 θ.1 = dist (σ a) θ.1
  conv_lhs => arg 1; arg 2; rw [← hspec.2.1]
  conv_lhs => arg 2; arg 1; rw [← hspec.2.1]
  conv_lhs => arg 2; arg 2; rw [← hspec.2.2]
  conv_rhs => arg 2; rw [← hspec.2.2]
  rw [Metric.isIsometricLine_iff.mp hspec.1, Metric.isIsometricLine_iff.mp hspec.1,
    Metric.isIsometricLine_iff.mp hspec.1,
    abs_of_nonpos (sub_nonpos.mpr h0_ioo.1.le),
    abs_of_nonpos (sub_nonpos.mpr (h0_ioo.1.le.trans hd_pos.le)),
    abs_of_nonpos (sub_nonpos.mpr hd_pos.le)]
  ring

theorem projBoundary_between (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    dist (S.projBoundary x θ).1 x.1 + dist x.1 θ.1 = dist (S.projBoundary x θ).1 θ.1 :=
  (S.projBoundary_between_aux x θ).2.2

theorem projBoundary_ne_self (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    S.projBoundary x θ ≠ θ := by
  intro heq
  have hbet := S.projBoundary_between x θ
  rw [heq, dist_self] at hbet
  have hpos : 0 < dist x.1 θ.1 := dist_pos.mpr (S.mem_K_ne_mem_frontier_K x.2 θ.2)
  linarith [dist_nonneg (x := θ.1) (y := x.1)]

theorem projBoundary_involutive (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    S.projBoundary x (S.projBoundary x θ) = θ := by
  have := S.isStraight
  let η := S.projBoundary x θ
  have hne₁ := S.mem_K_ne_mem_frontier_K x.2 θ.2
  have hne₂ := S.mem_K_ne_mem_frontier_K x.2 η.2
  let σ₁ := Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hne₁)
  have hspec₁ := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hne₁)
  let σ₂ := Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hne₂)
  have hspec₂ := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hne₂)
  let h₁ := S.exists_interval_of_isIsometricLine hspec₁.1 ⟨x.1, ⟨0, hspec₁.2.1⟩, x.2⟩
  let a₁ := h₁.choose
  have ha₁_neg : a₁ < 0 := (S.projBoundary_between_aux x θ).1
  have hb₁_eq : h₁.choose_spec.choose = dist x.1 θ.1 := (S.projBoundary_between_aux x θ).2.1
  let σ₁' : ℝ → X := fun t ↦ σ₁ (-t)
  have hσ₁' : Metric.IsIsometricLine σ₁' := by
    rw [Metric.isIsometricLine_iff]
    intro s t
    rw [Metric.isIsometricLine_iff.mp hspec₁.1, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
  have hσ₁'0 : σ₁' 0 = x.1 := by simpa [σ₁'] using hspec₁.2.1
  have hdist_η : dist x.1 η.1 = -a₁ := by
    change dist x.1 (σ₁ a₁) = -a₁
    conv_lhs => arg 1; rw [← hspec₁.2.1]
    rw [Metric.isIsometricLine_iff.mp hspec₁.1, zero_sub, abs_neg, abs_of_neg ha₁_neg]
  have hσ₁'d : σ₁' (dist x.1 η.1) = η.1 := by
    dsimp only [σ₁']; rw [hdist_η, neg_neg]; rfl
  have hline : σ₂ = σ₁' :=
    Metric.IsStraightSpace.unique_isIsometricLine hne₂ hspec₂.1 hσ₁'
      hspec₂.2.1 hspec₂.2.2 hσ₁'0 hσ₁'d
  let h₂ := S.exists_interval_of_isIsometricLine hspec₂.1 ⟨x.1, ⟨0, hspec₂.2.1⟩, x.2⟩
  have h2_pre : σ₂ ⁻¹' S.K = Ioo (-dist x.1 θ.1) (-a₁) := by
    ext t
    rw [Set.mem_preimage, hline]
    change -t ∈ σ₁ ⁻¹' S.K ↔ t ∈ Ioo (-dist x.1 θ.1) (-a₁)
    rw [h₁.choose_spec.choose_spec.2.1, hb₁_eq, mem_Ioo, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have ha₂_eq : h₂.choose = -dist x.1 θ.1 := by
    have heq : Ioo h₂.choose h₂.choose_spec.choose = Ioo (-dist x.1 θ.1) (-a₁) :=
      h₂.choose_spec.choose_spec.2.1.symm.trans h2_pre
    have hab₂ : h₂.choose < h₂.choose_spec.choose := h₂.choose_spec.choose_spec.1
    have hlt' : -dist x.1 θ.1 < -a₁ := by linarith [dist_pos.mpr hne₁]
    have hle1 : h₂.choose ≤ -dist x.1 θ.1 := by
      rw [← csInf_Ioo hab₂, heq, csInf_Ioo hlt']
    have hle2 : -dist x.1 θ.1 ≤ h₂.choose := by
      rw [← csInf_Ioo hlt', ← heq, csInf_Ioo hab₂]
    exact le_antisymm hle1 hle2
  apply Subtype.ext
  change σ₂ h₂.choose = θ.1
  rw [ha₂_eq, hline]
  dsimp only [σ₁']
  rw [neg_neg]
  exact hspec₁.2.2

/-- Circle-coordinate boundary projection `x ∈ K, α ∈ S¹ ↦ x_α ∈ S¹` via `boundary.toCircle`. -/
noncomputable def projCircle (x : ↥S.K) (α : CirclePt) : CirclePt :=
  S.boundary.toCircle (S.projBoundary x (S.boundary.toCircle.symm α))

theorem projCircle_def (x : ↥S.K) (α : CirclePt) :
    S.projCircle x α = S.boundary.toCircle (S.projBoundary x (S.boundary.toCircle.symm α)) := by
  unfold projCircle; rfl

theorem projCircle_ne_self (x : ↥S.K) (α : CirclePt) : S.projCircle x α ≠ α := fun h ↦ by
  rw [projCircle] at h
  conv_rhs at h => rw [← S.boundary.toCircle.apply_symm_apply α]
  exact S.projBoundary_ne_self x (S.boundary.toCircle.symm α) (S.boundary.toCircle.injective h)

theorem projCircle_involutive (x : ↥S.K) (α : CirclePt) :
    S.projCircle x (S.projCircle x α) = α := by
  simp [projCircle, projBoundary_involutive]

/-- Lemma 2 of `arXiv:2311.05968` for `projBoundary`: joint continuity of `(x, θ) ↦ x_θ`
on `K × ∂K`. -/
theorem continuous_projBoundary :
    Continuous (fun p : ↥S.K × S.boundary.BoundaryPt ↦ S.projBoundary p.1 p.2) := by
  have := S.properSpace
  have := S.isStraight
  have : CompactSpace S.boundary.BoundaryPt := isCompact_iff_compactSpace.mp S.isCompact_boundary
  rw [continuous_iff_isClosed]
  intro F hF
  rw [isSeqClosed_iff_isClosed.symm]
  intro p η₀ hmem hp_tend
  have hcomp : IsCompact (univ : Set S.boundary.BoundaryPt) := isCompact_univ
  have hsub : ∃ η : S.boundary.BoundaryPt, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ S.projBoundary (p (φ k)).1 (p (φ k)).2) atTop (𝓝 η) := by
    obtain ⟨η, -, φ, hφ, hη⟩ :=
      hcomp.tendsto_subseq (fun n ↦ mem_univ (S.projBoundary (p n).1 (p n).2))
    exact ⟨η, φ, hφ, hη⟩
  obtain ⟨η, φ, hφ_mono, hη_tend⟩ := hsub
  have hp_sub : Tendsto (fun k ↦ p (φ k)) atTop (𝓝 η₀) := hp_tend.comp hφ_mono.tendsto_atTop
  have hx_tend : Tendsto (fun k ↦ (p (φ k)).1.1) atTop (𝓝 η₀.1.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hp_sub)
  have hθ_tend : Tendsto (fun k ↦ (p (φ k)).2.1) atTop (𝓝 η₀.2.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hp_sub)
  have hη'_tend : Tendsto (fun k ↦ (S.projBoundary (p (φ k)).1 (p (φ k)).2).1) atTop (𝓝 η.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hη_tend
  have hbet : dist η.1 η₀.1.1 + dist η₀.1.1 η₀.2.1 = dist η.1 η₀.2.1 := by
    have h1 : Tendsto (fun k ↦ dist (S.projBoundary (p (φ k)).1 (p (φ k)).2).1 (p (φ k)).1.1 +
        dist (p (φ k)).1.1 (p (φ k)).2.1) atTop (𝓝 (dist η.1 η₀.1.1 + dist η₀.1.1 η₀.2.1)) :=
      (hη'_tend.dist hx_tend).add (hx_tend.dist hθ_tend)
    have h2 : Tendsto (fun k ↦ dist (S.projBoundary (p (φ k)).1 (p (φ k)).2).1 (p (φ k)).2.1)
        atTop (𝓝 (dist η.1 η₀.2.1)) := hη'_tend.dist hθ_tend
    have heq : (fun k ↦ dist (S.projBoundary (p (φ k)).1 (p (φ k)).2).1 (p (φ k)).1.1 +
        dist (p (φ k)).1.1 (p (φ k)).2.1) =
        (fun k ↦ dist (S.projBoundary (p (φ k)).1 (p (φ k)).2).1 (p (φ k)).2.1) :=
      funext fun k ↦ S.projBoundary_between (p (φ k)).1 (p (φ k)).2
    exact tendsto_nhds_unique h1 (heq ▸ h2)
  have hne_ηθ : η ≠ η₀.2 := by
    intro e
    have hpos : 0 < dist η₀.1.1 η₀.2.1 :=
      dist_pos.mpr (S.mem_K_ne_mem_frontier_K η₀.1.2 η₀.2.2)
    rw [e, dist_self] at hbet
    linarith [dist_nonneg (x := η₀.2.1) (y := η₀.1.1)]
  have hη_eq : η = S.projBoundary η₀.1 η₀.2 := by
    let hne₀ := S.mem_K_ne_mem_frontier_K η₀.1.2 η₀.2.2
    let σ₀ := Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hne₀)
    have hspec₀ := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hne₀)
    let h := S.exists_interval_of_isIsometricLine hspec₀.1 ⟨η₀.1.1, ⟨0, hspec₀.2.1⟩, η₀.1.2⟩
    let a := h.choose
    have hη_ne_θ' : η.1 ≠ η₀.2.1 := fun e ↦ hne_ηθ (Subtype.ext e)
    let σ₁ := Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hη_ne_θ')
    have hspec₁ := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hη_ne_θ')
    let γ₁ : ℝ → X := fun t ↦ σ₁ (t * dist η.1 η₀.2.1)
    have hγ₁ : TauCeti.IsGeodesicSegment γ₁ η.1 η₀.2.1 := by
      refine ⟨by simpa [γ₁] using hspec₁.2.1, by simpa [γ₁] using hspec₁.2.2, fun s _ t _ ↦ ?_⟩
      dsimp only [γ₁]
      rw [Metric.isIsometricLine_iff.mp hspec₁.1, show s * dist η.1 η₀.2.1 - t * dist η.1 η₀.2.1 =
        (s - t) * dist η.1 η₀.2.1 by ring, abs_mul, abs_of_pos (dist_pos.mpr hη_ne_θ')]
    obtain ⟨r, hr, hr_eq⟩ := mem_isGeodesicSegment_of_between hbet hγ₁
    have hdr : dist η.1 η₀.1.1 = r * dist η.1 η₀.2.1 := by
      rw [← hr_eq]
      exact hγ₁.dist_source_apply hr
    let d₀ : ℝ := dist η.1 η₀.1.1
    have hσ₁d : σ₁ d₀ = η₀.1.1 := by dsimp only [d₀]; rw [hdr]; exact hr_eq
    have hdd : d₀ + dist η₀.1.1 η₀.2.1 = dist η.1 η₀.2.1 := hbet
    let σ₁' : ℝ → X := fun t ↦ σ₁ (d₀ + t)
    have hσ₁' : Metric.IsIsometricLine σ₁' := by
      rw [Metric.isIsometricLine_iff]; intro s t
      rw [Metric.isIsometricLine_iff.mp hspec₁.1]; simp [sub_eq_add_neg]; ring_nf
    have hσ₁'0 : σ₁' 0 = η₀.1.1 := by simpa [σ₁'] using hσ₁d
    have hσ₁'L : σ₁' (dist η₀.1.1 η₀.2.1) = η₀.2.1 := by
      dsimp only [σ₁']; rw [hdd]; exact hspec₁.2.2
    have hline : σ₁' = σ₀ :=
      Metric.IsStraightSpace.unique_isIsometricLine hne₀ hσ₁' hspec₀.1
        hσ₁'0 hσ₁'L hspec₀.2.1 hspec₀.2.2
    have h_neg_d₀ : σ₀ (-d₀) = η.1 := by
      rw [← hline]; dsimp only [σ₁']; rw [add_neg_cancel]; exact hspec₁.2.1
    have h_cc : -d₀ ∈ Icc a h.choose_spec.choose := by
      rw [← h.choose_spec.choose_spec.2.2.1, Set.mem_preimage]
      change σ₀ (-d₀) ∈ closure S.K
      rw [h_neg_d₀]
      exact frontier_subset_closure (S.boundary_carrier ▸ η.2)
    have h_not : -d₀ ∉ Ioo a h.choose_spec.choose := by
      rw [← h.choose_spec.choose_spec.2.1, Set.mem_preimage]
      change σ₀ (-d₀) ∈ S.K → False
      rw [h_neg_d₀]
      exact fun hK' ↦ S.mem_K_ne_mem_frontier_K hK' η.2 rfl
    have hb_pos : 0 < h.choose_spec.choose := by
      have h0_mem : (0 : ℝ) ∈ Ioo a h.choose_spec.choose := by
        rw [← h.choose_spec.choose_spec.2.1, Set.mem_preimage]
        change σ₀ 0 ∈ S.K
        dsimp only [σ₀]
        rw [hspec₀.2.1]
        exact η₀.1.2
      exact h0_mem.2
    have h_d₀_pos : 0 < d₀ := dist_pos.mpr (S.mem_K_ne_mem_frontier_K η₀.1.2 η.2).symm
    have h_neg_eq : -d₀ = a :=
      le_antisymm (le_of_not_gt fun hlt ↦ h_not ⟨hlt, by linarith⟩) h_cc.1
    apply Subtype.ext
    change η.1 = σ₀ a
    rw [← h_neg_eq, h_neg_d₀]
  have hF_pre : S.projBoundary η₀.1 η₀.2 ∈ F := by
    rw [← hη_eq]
    exact hF.mem_of_tendsto hη_tend (Eventually.of_forall fun k ↦ hmem (φ k))
  exact hF_pre

/-- Continuity of `projCircle : K × CirclePt → CirclePt`. -/
theorem continuous_projCircle :
    Continuous (fun p : ↥S.K × CirclePt ↦ S.projCircle p.1 p.2) :=
  S.boundary.toCircle.continuous.comp (S.continuous_projBoundary.comp
    (continuous_fst.prodMk (S.boundary.toCircle.symm.continuous.comp continuous_snd)))

/-- The geodesic line from `θ ∈ ∂K` through `x ∈ K`, oriented from `θ` to `projBoundary x θ`. -/
noncomputable def curveFrom (x : ↥S.K) (θ : S.boundary.BoundaryPt) : ProperDiskCurve :=
  let hne := S.mem_K_ne_mem_frontier_K x.2 θ.2
  let σ := Classical.choose
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne)
  let hspec := Classical.choose_spec
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne)
  let h := S.exists_interval_of_isIsometricLine hspec.1 ⟨x.1, ⟨0, hspec.2.1⟩, x.2⟩
  let a := h.choose
  let b := h.choose_spec.choose
  have hs := h.choose_spec.choose_spec
  let σ' : ℝ → X := fun t ↦ σ (-t)
  have hσ' : Metric.IsIsometricLine σ' := by
    rw [Metric.isIsometricLine_iff]; intro s t
    rw [Metric.isIsometricLine_iff.mp hspec.1, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
  have hK' : σ' ⁻¹' S.K = Ioo (-b) (-a) := by
    ext t
    change -t ∈ σ ⁻¹' S.K ↔ t ∈ Ioo (-b) (-a)
    rw [hs.2.1, mem_Ioo, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hcl' : σ' ⁻¹' closure S.K = Icc (-b) (-a) := by
    ext t
    change -t ∈ σ ⁻¹' closure S.K ↔ t ∈ Icc (-b) (-a)
    rw [hs.2.2.1, mem_Icc, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  S.curveOfInterval hσ' (by linarith [hs.1]) hK' hcl'

theorem curveFrom_startPt (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    (S.curveFrom x θ).startPt = S.boundary.toCircle θ := by
  apply Subtype.ext
  rw [ProperDiskCurve.coe_startPt, curveFrom, curveOfInterval_toFun, ← S.Φ_boundary θ]
  congr 2; apply Subtype.ext
  have hb_eq := (S.projBoundary_between_aux x θ).2.1
  have hspec := Classical.choose_spec
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1
      (S.mem_K_ne_mem_frontier_K x.2 θ.2))
  simp only [Set.Icc.coe_zero, zero_mul, add_zero, neg_neg, hb_eq]
  exact hspec.2.2

theorem curveFrom_endPt (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    (S.curveFrom x θ).endPt = S.boundary.toCircle (S.projBoundary x θ) := by
  apply Subtype.ext
  rw [ProperDiskCurve.coe_endPt, curveFrom, curveOfInterval_toFun,
    ← S.Φ_boundary (S.projBoundary x θ)]
  congr 2; apply Subtype.ext
  simp only [Set.Icc.coe_one, one_mul, add_sub_cancel, neg_neg]
  exact (S.projBoundary_val x θ).symm

theorem mem_diskTrace_curveFrom_iff (x : ↥S.K) (θ : S.boundary.BoundaryPt) (y : ↥S.K) :
    (S.KDiskPt y).1 ∈ (S.curveFrom x θ).diskTrace ↔
      y.1 ∈ range (Classical.choose (@Metric.IsStraightSpace.exists_isIsometricLine
        X _ S.isStraight x.1 θ.1 (S.mem_K_ne_mem_frontier_K x.2 θ.2))) := by
  dsimp only [curveFrom]
  rw [S.mem_diskTrace_curveOfInterval_iff]
  constructor <;> rintro ⟨s, hs⟩ <;> exact ⟨-s, by simpa using hs⟩

theorem left_mem_diskTrace_curveFrom (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    (S.KDiskPt x).1 ∈ (S.curveFrom x θ).diskTrace := by
  rw [S.mem_diskTrace_curveFrom_iff]
  have hspec := Classical.choose_spec (@Metric.IsStraightSpace.exists_isIsometricLine
    X _ S.isStraight x.1 θ.1 (S.mem_K_ne_mem_frontier_K x.2 θ.2))
  exact ⟨0, hspec.2.1⟩

/-! ### 3. Transversality `(C4)`, Alternating Endpoints, and Half-Disk Convexity -/

include S in
/-- Every distinct pair of isometric lines meeting `S.K` meets in at most one point of `X`. -/
theorem inter_subsingleton_of_isIsometricLine_ne {σ₁ σ₂ : ℝ → X}
    (hσ₁ : Metric.IsIsometricLine σ₁) (hσ₂ : Metric.IsIsometricLine σ₂)
    (hne : range σ₁ ≠ range σ₂) :
    (range σ₁ ∩ range σ₂).Subsingleton := by
  have := S.isStraight
  intro p ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ q ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
  by_contra hpq
  have hpq' : p ≠ q := hpq
  let d := dist p q
  have hrange_eq : ∀ {σ : ℝ → X} {a b : ℝ}, Metric.IsIsometricLine σ →
      σ a = p → σ b = q →
      ∃ σ' : ℝ → X, Metric.IsIsometricLine σ' ∧ range σ' = range σ ∧ σ' 0 = p ∧ σ' d = q := by
    intro σ a b hσ ha hb
    have hdist : |a - b| = d := by
      dsimp only [d]; rw [← ha, ← hb, Metric.isIsometricLine_iff.mp hσ]
    rcases le_total a b with hab | hba
    · have hba_eq : b - a = d := by rw [← hdist, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      refine ⟨fun u ↦ σ (a + u), ?_, ?_, by simp [ha],
        by dsimp only; rw [← hba_eq, add_sub_cancel, hb]⟩
      · rw [Metric.isIsometricLine_iff]; intro u v
        rw [Metric.isIsometricLine_iff.mp hσ]; simp [sub_eq_add_neg]; ring_nf
      · ext z; exact ⟨fun ⟨u, hu⟩ ↦ ⟨a + u, hu⟩, fun ⟨v, hv⟩ ↦ ⟨v - a, by simpa⟩⟩
    · have hab_eq : a - b = d := by rw [← hdist, abs_of_nonneg (sub_nonneg.mpr hba)]
      refine ⟨fun u ↦ σ (a - u), ?_, ?_, by simp [ha],
        by dsimp only; rw [← hab_eq, sub_sub_cancel, hb]⟩
      · rw [Metric.isIsometricLine_iff]; intro u v
        rw [Metric.isIsometricLine_iff.mp hσ]; simp [abs_sub_comm]
      · ext z; exact ⟨fun ⟨u, hu⟩ ↦ ⟨a - u, hu⟩, fun ⟨v, hv⟩ ↦ ⟨a - v, by simp [hv]⟩⟩
  obtain ⟨σ₁', hσ₁', hr1, h1p, h1q⟩ := hrange_eq hσ₁ ht₁ hs₁
  obtain ⟨σ₂', hσ₂', hr2, h2p, h2q⟩ := hrange_eq hσ₂ ht₂ hs₂
  have hline := Metric.IsStraightSpace.unique_isIsometricLine hpq' hσ₁' hσ₂' h1p h1q h2p h2q
  exact hne (by rw [← hr1, ← hr2, hline])

/-- Transversality `(C4)` for distinct isometric lines meeting in `S.K`: both sides of `c₁` are
visited by `c₂`. -/
theorem intersectsTransversely_of_isIsometricLine {σ₁ σ₂ : ℝ → X}
    (hσ₁ : Metric.IsIsometricLine σ₁) (hσ₂ : Metric.IsIsometricLine σ₂)
    (hne₁ : (range σ₁ ∩ S.K).Nonempty) (hne₂ : (range σ₂ ∩ S.K).Nonempty)
    (hrange : range σ₁ ≠ range σ₂) (hinter : (range σ₁ ∩ range σ₂ ∩ S.K).Nonempty) :
    IntersectsTransversely (S.curveOfLine hσ₂ hne₂) (S.curveOfLine hσ₁ hne₁) := by
  have := S.properSpace
  have := S.isStraight
  let c₁ := S.curveOfLine hσ₁ hne₁
  let c₂ := S.curveOfLine hσ₂ hne₂
  obtain ⟨p, ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩, hpK⟩ := hinter
  have hp_disk : (S.KDiskPt ⟨p, hpK⟩).1 ∈ c₁.diskTrace ∩ c₂.diskTrace :=
    ⟨(S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨p, hpK⟩).mpr ⟨s₁, hs₁⟩,
      (S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ ⟨p, hpK⟩).mpr ⟨s₂, hs₂⟩⟩
  have hsub := S.inter_subsingleton_of_isIsometricLine_ne hσ₁ hσ₂ hrange
  let Dcw : Set DiskPt := {z : DiskPt | z.1 ∈ c₁.cwSide}
  let Dccw : Set DiskPt := {z : DiskPt | z.1 ∈ c₁.ccwSide}
  let Wcw : Set X := Subtype.val '' (S.KHomeoDisk.symm '' Dcw)
  let Wccw : Set X := Subtype.val '' (S.KHomeoDisk.symm '' Dccw)
  have hΦ_K : Continuous (fun z : ↥S.K ↦ (S.KDiskPt z).1) :=
    continuous_subtype_val.comp S.KDiskPt_continuous
  have hWcw_open : IsOpen Wcw := by
    have hpre : IsOpen (S.KHomeoDisk.symm '' Dcw) := by
      rw [← Homeomorph.preimage_symm]
      exact (c₁.cwSide_isOpen.preimage continuous_subtype_val).preimage S.KHomeoDisk.continuous
    exact S.isOpen_K.isOpenEmbedding_subtypeVal.isOpenMap _ hpre
  have hWccw_open : IsOpen Wccw := by
    have hpre : IsOpen (S.KHomeoDisk.symm '' Dccw) := by
      rw [← Homeomorph.preimage_symm]
      exact (c₁.ccwSide_isOpen.preimage continuous_subtype_val).preimage S.KHomeoDisk.continuous
    exact S.isOpen_K.isOpenEmbedding_subtypeVal.isOpenMap _ hpre
  have hWcw_mem : ∀ {z : X} (hz : z ∈ S.K), z ∈ Wcw ↔ (S.KDiskPt ⟨z, hz⟩).1 ∈ c₁.cwSide := by
    intro z hz
    constructor
    · rintro ⟨w, ⟨d, hd, rfl⟩, hweq⟩
      have hw_eq : S.KHomeoDisk.symm d = ⟨z, hz⟩ := Subtype.ext hweq
      change d.1 ∈ c₁.cwSide at hd
      rw [← S.KHomeoDisk_apply, ← hw_eq, S.KHomeoDisk.apply_symm_apply]
      exact hd
    · intro hcw
      refine ⟨⟨z, hz⟩, ⟨S.KHomeoDisk ⟨z, hz⟩, ?_, S.KHomeoDisk.symm_apply_apply _⟩, rfl⟩
      change (S.KHomeoDisk ⟨z, hz⟩).1 ∈ c₁.cwSide
      rw [S.KHomeoDisk_apply]; exact hcw
  have hWccw_mem : ∀ {z : X} (hz : z ∈ S.K), z ∈ Wccw ↔ (S.KDiskPt ⟨z, hz⟩).1 ∈ c₁.ccwSide := by
    intro z hz
    constructor
    · rintro ⟨w, ⟨d, hd, rfl⟩, hweq⟩
      have hw_eq : S.KHomeoDisk.symm d = ⟨z, hz⟩ := Subtype.ext hweq
      change d.1 ∈ c₁.ccwSide at hd
      rw [← S.KHomeoDisk_apply, ← hw_eq, S.KHomeoDisk.apply_symm_apply]
      exact hd
    · intro hccw
      refine ⟨⟨z, hz⟩, ⟨S.KHomeoDisk ⟨z, hz⟩, ?_, S.KHomeoDisk.symm_apply_apply _⟩, rfl⟩
      change (S.KHomeoDisk ⟨z, hz⟩).1 ∈ c₁.ccwSide
      rw [S.KHomeoDisk_apply]; exact hccw
  have hW_disj : Disjoint Wcw Wccw := Set.disjoint_left.mpr fun z h1 h2 ↦ by
    have hz1 : z ∈ S.K := by
      rcases h1 with ⟨⟨z1, hz1⟩, -, rfl⟩; exact hz1
    exact disjoint_left.mp c₁.disjoint_cwSide_ccwSide
      ((hWcw_mem hz1).mp h1) ((hWccw_mem hz1).mp h2)
  have hW_cov : Wcw ∪ Wccw = S.K \ range σ₁ := by
    ext z
    constructor
    · rintro (h1 | h2)
      · have hz1 : z ∈ S.K := by rcases h1 with ⟨⟨z1, hz1⟩, -, rfl⟩; exact hz1
        exact ⟨hz1, fun hσ ↦ disjoint_left.mp c₁.cwSide_disjoint_image
          ((hWcw_mem hz1).mp h1) ((S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨z, hz1⟩).mpr hσ).1⟩
      · have hz1 : z ∈ S.K := by rcases h2 with ⟨⟨z1, hz1⟩, -, rfl⟩; exact hz1
        exact ⟨hz1, fun hσ ↦ disjoint_left.mp c₁.ccwSide_disjoint_image
          ((hWccw_mem hz1).mp h2) ((S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨z, hz1⟩).mpr hσ).1⟩
    · rintro ⟨hzK, hz1⟩
      have hmemD : (S.KDiskPt ⟨z, hzK⟩).1 ∈ c₁.cwSide ∪ c₁.ccwSide ∪ c₁.diskTrace :=
        c₁.disk_eq_union.subset (S.KDiskPt ⟨z, hzK⟩).2
      rcases hmemD with (hcw | hccw) | htr
      · exact Or.inl ((hWcw_mem hzK).mpr hcw)
      · exact Or.inr ((hWccw_mem hzK).mpr hccw)
      · exact absurd ((S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨z, hzK⟩).mp htr) hz1
  have hkill : ∀ {sideA sideB : Set X}, IsOpen sideA → IsOpen sideB →
      Disjoint sideA sideB → sideA ∪ sideB = S.K \ range σ₁ → p ∈ closure sideB →
      ∀ {c d : X}, c ∈ sideA → d ∈ sideA →
      (∃ t : ℝ, σ₂ t = c) → (∃ t : ℝ, σ₂ t = d) →
      dist c p = dist p d → dist c p + dist p d = dist c d → False := by
    intro sideA sideB hA_open hB_open hAB hcov hp_cl c d hcA hdA hc₂ hd₂ hcp_pd hcd_bet
    have hcK : c ∈ S.K := (hcov.subset (Or.inl hcA)).1
    have hdK : d ∈ S.K := (hcov.subset (Or.inl hdA)).1
    have hc_not1 : c ∉ range σ₁ := (hcov.subset (Or.inl hcA)).2
    have hd_not1 : d ∉ range σ₁ := (hcov.subset (Or.inl hdA)).2
    have hcp : c ≠ p := fun e ↦ hc_not1 (e ▸ ⟨s₁, hs₁⟩)
    let r : ℝ := dist c p
    have hr_pos : 0 < r := dist_pos.mpr hcp
    have h2r_pos : 0 < 2 * r := by linarith
    have hcd_eq : dist c d = 2 * r := by linarith
    have hd_ext : d = extendPoint c p (2 * r) := by
      have hspec_cp := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hcp)
      let σ_cp := Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hcp)
      rcases hc₂, hd₂ with ⟨⟨tc, htc⟩, ⟨td, htd⟩⟩
      have hpc_dist : |tc - s₂| = r := by
        rw [← Metric.isIsometricLine_iff.mp hσ₂, htc, hs₂]
      have hpd_dist : |td - s₂| = r := by
        rw [← Metric.isIsometricLine_iff.mp hσ₂, htd, hs₂, dist_comm, ← hcp_pd]
      have hcd_dist : |tc - td| = 2 * r := by
        rw [← Metric.isIsometricLine_iff.mp hσ₂, htc, htd]; exact hcd_eq
      have hline_cp : σ_cp = fun u ↦ if tc < s₂ then σ₂ (tc + u) else σ₂ (tc - u) := by
        rcases lt_or_gt_of_ne (show tc ≠ s₂ from fun e ↦ hcp (by rw [← htc, ← hs₂, e])) with
            hcs | hsc
        · have hs2_tc : s₂ - tc = r := by
            rw [← hpc_dist, abs_of_neg (sub_neg.mpr hcs), neg_sub]
          refine Metric.IsStraightSpace.unique_isIsometricLine hcp hspec_cp.1 ?_
            hspec_cp.2.1 hspec_cp.2.2 ?_ ?_
          · rw [Metric.isIsometricLine_iff]; intro u v
            simp [Metric.isIsometricLine_iff.mp hσ₂, hcs, sub_eq_add_neg]; ring_nf
          · show (if tc < s₂ then σ₂ (tc + 0) else σ₂ (tc - 0)) = c
            simp only [hcs, ↓reduceIte, add_zero, htc]
          · show (if tc < s₂ then σ₂ (tc + dist c p) else σ₂ (tc - dist c p)) = p
            simp only [hcs, ↓reduceIte]
            rw [show (dist c p : ℝ) = r from rfl, ← hs2_tc, add_sub_cancel, hs₂]
        · have htc_s2 : tc - s₂ = r := by rw [← hpc_dist, abs_of_pos (sub_pos.mpr hsc)]
          refine Metric.IsStraightSpace.unique_isIsometricLine hcp hspec_cp.1 ?_
            hspec_cp.2.1 hspec_cp.2.2 ?_ ?_
          · rw [Metric.isIsometricLine_iff]; intro u v
            simp [Metric.isIsometricLine_iff.mp hσ₂, hsc.not_gt, abs_sub_comm]
          · show (if tc < s₂ then σ₂ (tc + 0) else σ₂ (tc - 0)) = c
            simp only [hsc.not_gt, ↓reduceIte, sub_zero, htc]
          · show (if tc < s₂ then σ₂ (tc + dist c p) else σ₂ (tc - dist c p)) = p
            simp only [hsc.not_gt, ↓reduceIte]
            rw [show (dist c p : ℝ) = r from rfl, ← htc_s2, sub_sub_cancel, hs₂]
      rw [extendPoint_eq_choose hcp (2 * r)]
      change d = σ_cp (2 * r)
      rw [hline_cp]
      rcases lt_or_gt_of_ne (show tc ≠ s₂ from fun e ↦ hcp (by rw [← htc, ← hs₂, e])) with
          hcs | hsc
      · simp only [hcs, ↓reduceIte]
        have hs2_tc : s₂ - tc = r := by
          rw [← hpc_dist, abs_of_neg (sub_neg.mpr hcs), neg_sub]
        have htd_eq : td = tc + 2 * r := by
          have : (td - s₂)^2 = r^2 := by rw [← hpd_dist, sq_abs]
          have h1 : (tc - td)^2 = (2 * r)^2 := by rw [← hcd_dist, sq_abs]
          nlinarith
        rw [← htd_eq, htd]
      · simp only [hsc.not_gt, ↓reduceIte]
        have htc_s2 : tc - s₂ = r := by rw [← hpc_dist, abs_of_pos (sub_pos.mpr hsc)]
        have htd_eq : td = tc - 2 * r := by
          have : (td - s₂)^2 = r^2 := by rw [← hpd_dist, sq_abs]
          have h1 : (tc - td)^2 = (2 * r)^2 := by rw [← hcd_dist, sq_abs]
          nlinarith
        rw [← htd_eq, htd]
    let N : Set X := {q : X | c ≠ q ∧ dist c q < 2 * r ∧ extendPoint c q (2 * r) ∈ sideA}
    have hN_open : IsOpen N := by
      have hdom_eq : {q : X | c ≠ q ∧ dist c q < 2 * r} =
          ({c}ᶜ : Set X) ∩ {q : X | dist c q < 2 * r} := by
        ext q; simp [ne_comm]
      have hopen_dom : IsOpen {q : X | c ≠ q ∧ dist c q < 2 * r} := by
        rw [hdom_eq]
        exact isClosed_singleton.isOpen_compl.inter
          (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
      have hpair : ContinuousOn (fun q : X ↦ extendPoint c q (2 * r))
          {q : X | c ≠ q ∧ dist c q < 2 * r} :=
        (continuousOn_extendPoint h2r_pos).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun q hq ↦ hq)
      have hpre := hpair.isOpen_inter_preimage hopen_dom hA_open
      convert hpre using 1; ext q; simp [N, and_assoc]
    have hpN : p ∈ N := ⟨hcp, by linarith, hd_ext ▸ hdA⟩
    obtain ⟨q, hqN, hqB⟩ := mem_closure_iff_nhds.mp hp_cl N (hN_open.mem_nhds hpN)
    have hcq : c ≠ q := hqN.1
    have hcq_lt : dist c q < 2 * r := hqN.2.1
    have hd'A : extendPoint c q (2 * r) ∈ sideA := hqN.2.2
    have hq_not1 : q ∉ range σ₁ := (hcov.subset (Or.inr hqB)).2
    have hspec_cq := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hcq)
    let σ_cq := Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hcq)
    have hseg_in_K : ∀ t ∈ Icc (0 : ℝ) (2 * r), σ_cq t ∈ S.K := fun t ht ↦ by
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment c (extendPoint c q (2 * r))
      have hd'_K : extendPoint c q (2 * r) ∈ S.K := (hcov.subset (Or.inl hd'A)).1
      have hbet_t : dist c (σ_cq t) + dist (σ_cq t) (extendPoint c q (2 * r)) =
          dist c (extendPoint c q (2 * r)) := by
        rw [extendPoint_eq_choose hcq (2 * r)]
        change dist c (σ_cq t) + dist (σ_cq t) (σ_cq (2 * r)) = dist c (σ_cq (2 * r))
        conv_lhs => arg 1; arg 1; rw [← hspec_cq.2.1]
        conv_rhs => arg 1; rw [← hspec_cq.2.1]
        rw [Metric.isIsometricLine_iff.mp hspec_cq.1, Metric.isIsometricLine_iff.mp hspec_cq.1,
          Metric.isIsometricLine_iff.mp hspec_cq.1, abs_of_nonpos (sub_nonpos.mpr ht.1),
          abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr h2r_pos.le)]
        ring
      obtain ⟨u, hu, hu_eq⟩ := mem_isGeodesicSegment_of_between hbet_t hγ
      rw [← hu_eq]
      exact (Metric.isGeodesicallyConvex_iff.mp S.isConvex_K) hγ hcK hd'_K u hu
    have hcross₁ : ∃ t₁ ∈ Ioo (0 : ℝ) (dist c q), σ_cq t₁ ∈ range σ₁ := by
      have hsub_u : σ_cq '' Icc 0 (dist c q) ⊆ sideA ∪ sideB ∪ range σ₁ := fun z hz ↦ by
        obtain ⟨t, ht, rfl⟩ := hz
        have hzK := hseg_in_K t ⟨ht.1, ht.2.trans hcq_lt.le⟩
        by_cases hz1 : σ_cq t ∈ range σ₁
        · exact Or.inr hz1
        · exact Or.inl (hcov.symm.subset ⟨hzK, hz1⟩)
      by_contra hno
      have hsub_AB : Icc 0 (dist c q) ⊆ σ_cq ⁻¹' sideA ∪ σ_cq ⁻¹' sideB := fun t ht ↦ by
        rcases hsub_u ⟨t, ht, rfl⟩ with (hA | hB) | h1
        · exact Or.inl hA
        · exact Or.inr hB
        · rcases eq_or_lt_of_le ht.1 with rfl | h0
          · dsimp only [σ_cq] at h1; rw [hspec_cq.2.1] at h1; exact absurd h1 hc_not1
          · rcases eq_or_lt_of_le ht.2 with rfl | h1'
            · dsimp only [σ_cq] at h1; rw [hspec_cq.2.2] at h1; exact absurd h1 hq_not1
            · exact absurd ⟨t, ⟨h0, h1'⟩, h1⟩ hno
      have h_sub_A :=
        (isConnected_Icc (dist_nonneg (x := c) (y := q))).isPreconnected.subset_left_of_subset_union
          (hA_open.preimage (isIsometricLine_continuous hspec_cq.1))
          (hB_open.preimage (isIsometricLine_continuous hspec_cq.1))
          (hAB.preimage σ_cq) hsub_AB
          ⟨0, left_mem_Icc.mpr dist_nonneg,
            by rw [Set.mem_preimage, hspec_cq.2.1]; exact hcA⟩
      have hqA := h_sub_A (right_mem_Icc.mpr dist_nonneg)
      rw [Set.mem_preimage, hspec_cq.2.2] at hqA
      exact disjoint_left.mp hAB hqA hqB
    have hcross₂ : ∃ t₂ ∈ Ioo (dist c q) (2 * r), σ_cq t₂ ∈ range σ₁ := by
      by_contra hno
      have hsub_u : σ_cq '' Icc (dist c q) (2 * r) ⊆ sideA ∪ sideB ∪ range σ₁ := fun z hz ↦ by
        obtain ⟨t, ht, rfl⟩ := hz
        have hzK := hseg_in_K t ⟨dist_nonneg.trans ht.1, ht.2⟩
        by_cases hz1 : σ_cq t ∈ range σ₁
        · exact Or.inr hz1
        · exact Or.inl (hcov.symm.subset ⟨hzK, hz1⟩)
      have hsub_AB : Icc (dist c q) (2 * r) ⊆ σ_cq ⁻¹' sideA ∪ σ_cq ⁻¹' sideB := fun t ht ↦ by
        rcases hsub_u ⟨t, ht, rfl⟩ with (hA | hB) | h1
        · exact Or.inl hA
        · exact Or.inr hB
        · rcases eq_or_lt_of_le ht.1 with rfl | h0
          · dsimp only [σ_cq] at h1; rw [hspec_cq.2.2] at h1; exact absurd h1 hq_not1
          · rcases eq_or_lt_of_le ht.2 with rfl | h1'
            · dsimp only [σ_cq] at h1; rw [← extendPoint_eq_choose hcq (2 * r)] at h1
              exact absurd h1 (hcov.subset (Or.inl hd'A)).2
            · exact absurd ⟨t, ⟨h0, h1'⟩, h1⟩ hno
      have h_sub_B := (isConnected_Icc hcq_lt.le).isPreconnected.subset_right_of_subset_union
        (hA_open.preimage (isIsometricLine_continuous hspec_cq.1))
        (hB_open.preimage (isIsometricLine_continuous hspec_cq.1))
        (hAB.preimage σ_cq) hsub_AB ⟨dist c q, left_mem_Icc.mpr hcq_lt.le, by
          rw [Set.mem_preimage, hspec_cq.2.2]; exact hqB⟩
      have hd'B : extendPoint c q (2 * r) ∈ sideB := by
        rw [extendPoint_eq_choose hcq (2 * r)]
        exact h_sub_B (right_mem_Icc.mpr hcq_lt.le)
      exact disjoint_left.mp hAB hd'A hd'B
    obtain ⟨t₁, ht₁, h1_in⟩ := hcross₁
    obtain ⟨t₂, ht₂, h2_in⟩ := hcross₂
    have hne_12 : σ_cq t₁ ≠ σ_cq t₂ :=
      fun e ↦ (ht₁.2.trans ht₂.1).ne (isIsometricLine_injective hspec_cq.1 e)
    have hsub_line := S.inter_subsingleton_of_isIsometricLine_ne hspec_cq.1 hσ₁
      (fun e ↦ hc_not1 (e ▸ ⟨0, hspec_cq.2.1⟩))
    exact hne_12 (hsub_line ⟨⟨t₁, rfl⟩, h1_in⟩ ⟨⟨t₂, rfl⟩, h2_in⟩)
  have hcl_of : ∀ {E : Set ℂ} {D : Set DiskPt} {W : Set X},
      (D = {z : DiskPt | z.1 ∈ E}) → (W = Subtype.val '' (S.KHomeoDisk.symm '' D)) →
      (S.KDiskPt ⟨p, hpK⟩).1 ∈ closure E → p ∈ closure W := by
    intro E D W hD hW hcl
    have hp_cl_D : S.KHomeoDisk ⟨p, hpK⟩ ∈ closure D := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let rad : ℝ := min ε (1 - ‖(S.KDiskPt ⟨p, hpK⟩).1‖)
      have hrad : 0 < rad :=
        lt_min hε (sub_pos.mpr (mem_ball_zero_iff.mp (S.KDiskPt ⟨p, hpK⟩).2))
      obtain ⟨z, hzE, hz_dist⟩ := Metric.mem_closure_iff.mp hcl rad hrad
      rw [dist_comm] at hz_dist
      have hzD : z ∈ Disk2D := by
        rw [mem_ball_zero_iff]
        have h1 : dist z (S.KDiskPt ⟨p, hpK⟩).1 < 1 - ‖(S.KDiskPt ⟨p, hpK⟩).1‖ :=
          lt_of_lt_of_le hz_dist (min_le_right _ _)
        calc ‖z‖ ≤ ‖(S.KDiskPt ⟨p, hpK⟩).1‖ + ‖z - (S.KDiskPt ⟨p, hpK⟩).1‖ := by
              simpa [norm_sub_rev] using
                norm_add_le (S.KDiskPt ⟨p, hpK⟩).1 (z - (S.KDiskPt ⟨p, hpK⟩).1)
          _ = ‖(S.KDiskPt ⟨p, hpK⟩).1‖ + dist z (S.KDiskPt ⟨p, hpK⟩).1 := by rw [dist_eq_norm]
          _ < 1 := by linarith
      refine ⟨⟨z, hzD⟩, hD ▸ hzE, ?_⟩
      simpa [S.KHomeoDisk_apply, Subtype.dist_eq, dist_comm] using
        lt_of_lt_of_le hz_dist (min_le_left _ _)
    have hp_cl_K : (⟨p, hpK⟩ : ↥S.K) ∈ closure (S.KHomeoDisk.symm '' D) := by
      rw [← S.KHomeoDisk.symm.image_closure D]
      exact ⟨S.KHomeoDisk ⟨p, hpK⟩, hp_cl_D, S.KHomeoDisk.symm_apply_apply _⟩
    rw [hW]
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨p, hpK⟩, hp_cl_K, rfl⟩
  have hp_cl_cw : p ∈ closure Wcw := hcl_of rfl rfl (by
    have hfr : (S.KDiskPt ⟨p, hpK⟩).1 ∈ frontier c₁.cwSide :=
      c₁.frontier_cwSide ▸ Or.inr hp_disk.1.1
    exact frontier_subset_closure hfr)
  have hp_cl_ccw : p ∈ closure Wccw := hcl_of rfl rfl (by
    have hfr : (S.KDiskPt ⟨p, hpK⟩).1 ∈ frontier c₁.ccwSide :=
      c₁.frontier_ccwSide ▸ Or.inr hp_disk.1.1
    exact frontier_subset_closure hfr)
  obtain ⟨a₂, b₂, _, hK₂, -, -, -⟩ := S.exists_interval_of_isIsometricLine hσ₂ hne₂
  have hs₂_ioo : s₂ ∈ Ioo a₂ b₂ := by rw [← hK₂, Set.mem_preimage, hs₂]; exact hpK
  let r₀ : ℝ := min (s₂ - a₂) (b₂ - s₂) / 2
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]
    exact half_pos (lt_min (sub_pos.mpr hs₂_ioo.1) (sub_pos.mpr hs₂_ioo.2))
  let c : X := σ₂ (s₂ - r₀)
  let d : X := σ₂ (s₂ + r₀)
  have hcK : c ∈ S.K := by
    rw [← Set.mem_preimage, hK₂]
    have hle₁ : r₀ ≤ (s₂ - a₂) / 2 := by dsimp only [r₀]; linarith [min_le_left (s₂ - a₂) (b₂ - s₂)]
    exact ⟨by linarith [hs₂_ioo.1], by linarith [hr₀_pos, hs₂_ioo.2]⟩
  have hdK : d ∈ S.K := by
    rw [← Set.mem_preimage, hK₂]
    have hle₂ : r₀ ≤ (b₂ - s₂) / 2 := by
      dsimp only [r₀]; linarith [min_le_right (s₂ - a₂) (b₂ - s₂)]
    exact ⟨by linarith [hr₀_pos, hs₂_ioo.1], by linarith [hs₂_ioo.2]⟩
  have hc_ne_p : c ≠ p := fun e ↦ by
    have := isIsometricLine_injective hσ₂ (e.trans hs₂.symm); linarith
  have hd_ne_p : d ≠ p := fun e ↦ by
    have := isIsometricLine_injective hσ₂ (e.trans hs₂.symm); linarith
  have hc_not1 : c ∉ range σ₁ := fun hc1 ↦
    hc_ne_p (hsub ⟨hc1, ⟨s₂ - r₀, rfl⟩⟩ ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩)
  have hd_not1 : d ∉ range σ₁ := fun hd1 ↦
    hd_ne_p (hsub ⟨hd1, ⟨s₂ + r₀, rfl⟩⟩ ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩)
  have hcp_pd : dist c p = dist p d := by
    dsimp only [c, d]
    rw [← hs₂, Metric.isIsometricLine_iff.mp hσ₂, Metric.isIsometricLine_iff.mp hσ₂]
    simp [abs_of_pos hr₀_pos]
  have hcd_bet : dist c p + dist p d = dist c d := by
    dsimp only [c, d]
    rw [← hs₂, Metric.isIsometricLine_iff.mp hσ₂, Metric.isIsometricLine_iff.mp hσ₂,
      Metric.isIsometricLine_iff.mp hσ₂, show s₂ - r₀ - s₂ = -r₀ by ring,
      show s₂ - (s₂ + r₀) = -r₀ by ring, show s₂ - r₀ - (s₂ + r₀) = -(2 * r₀) by ring,
      abs_neg, abs_neg, abs_of_pos hr₀_pos, abs_of_pos (by linarith)]
    ring
  rw [intersectsTransversely_def]
  constructor
  · by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc_ccw : c ∈ Wccw := by
      rcases hW_cov.symm.subset ⟨hcK, hc_not1⟩ with hcw | hccw
      · exfalso
        have hmem : (S.KDiskPt ⟨c, hcK⟩).1 ∈ c₂.diskTrace ∩ c₁.cwSide :=
          ⟨(S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ ⟨c, hcK⟩).mpr ⟨s₂ - r₀, rfl⟩,
            (hWcw_mem hcK).mp hcw⟩
        rw [hemp] at hmem; exact hmem
      · exact hccw
    have hd_ccw : d ∈ Wccw := by
      rcases hW_cov.symm.subset ⟨hdK, hd_not1⟩ with hcw | hccw
      · exfalso
        have hmem : (S.KDiskPt ⟨d, hdK⟩).1 ∈ c₂.diskTrace ∩ c₁.cwSide :=
          ⟨(S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ ⟨d, hdK⟩).mpr ⟨s₂ + r₀, rfl⟩,
            (hWcw_mem hdK).mp hcw⟩
        rw [hemp] at hmem; exact hmem
      · exact hccw
    exact hkill hWccw_open hWcw_open hW_disj.symm (Set.union_comm Wcw Wccw ▸ hW_cov) hp_cl_cw
      hc_ccw hd_ccw ⟨s₂ - r₀, rfl⟩ ⟨s₂ + r₀, rfl⟩ hcp_pd hcd_bet
  · by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc_cw : c ∈ Wcw := by
      rcases hW_cov.symm.subset ⟨hcK, hc_not1⟩ with hcw | hccw
      · exact hcw
      · exfalso
        have hmem : (S.KDiskPt ⟨c, hcK⟩).1 ∈ c₂.diskTrace ∩ c₁.ccwSide :=
          ⟨(S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ ⟨c, hcK⟩).mpr ⟨s₂ - r₀, rfl⟩,
            (hWccw_mem hcK).mp hccw⟩
        rw [hemp] at hmem; exact hmem
    have hd_cw : d ∈ Wcw := by
      rcases hW_cov.symm.subset ⟨hdK, hd_not1⟩ with hcw | hccw
      · exact hcw
      · exfalso
        have hmem : (S.KDiskPt ⟨d, hdK⟩).1 ∈ c₂.diskTrace ∩ c₁.ccwSide :=
          ⟨(S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ ⟨d, hdK⟩).mpr ⟨s₂ + r₀, rfl⟩,
            (hWccw_mem hdK).mp hccw⟩
        rw [hemp] at hmem; exact hmem
    exact hkill hWcw_open hWccw_open hW_disj hW_cov hp_cl_ccw
      hc_cw hd_cw ⟨s₂ - r₀, rfl⟩ ⟨s₂ + r₀, rfl⟩ hcp_pd hcd_bet

end SurroundingPolygonData

end Papers.arxiv_2311_05968
