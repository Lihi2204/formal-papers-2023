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

public import Papers.arxiv_2311_05968.SurroundingPolygonHalfSpaces

/-!
# Side-Line Disjointness and Supporting Boundary Maps for Surrounding Polygons

Develops Subsection 4.1 (`polygon_metic_charitos_etal_final.tex:913-938`) supporting geometry
for `SurroundingPolygonData X`: inner-polygon side-line disjointness `σ_i ∩ P = ∅`,
the clockwise-first and clockwise-last supporting boundary maps `supportRight` (`g₂`) and
`supportLeft` (`g₁`), strict cyclic order `(α, g₂(α), x_α, g₁(α))`, minimality and uniqueness
of `(g₂, g₁)`, and continuity of `supportRight` and `supportLeft` (Lemma 3 of
`arXiv:2311.05968`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

/-! ### 1. Private Helpers -/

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
  have hlt : cwArcLen θ θ < cwArcLen θ u := by
    rw [cwArcLen_self]; exact cwArcLen_pos_iff.mpr h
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

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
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

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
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

private lemma isIsometricLine_injective {X : Type*} [MetricSpace X] {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) : Function.Injective σ :=
  (Isometry.of_dist_eq fun s t ↦ by
    rw [Metric.isIsometricLine_iff.mp hσ s t, Real.dist_eq]).injective

private lemma Ioo_eq_Ioo_endpoints {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁)
    (heq : Ioo a₁ b₁ = Ioo a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hmid : (a₁ + b₁) / 2 ∈ Ioo a₂ b₂ := heq ▸ ⟨by linarith, by linarith⟩
  have h₂ : a₂ < b₂ := hmid.1.trans hmid.2
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (a₁ + min a₂ b₁) / 2 ∈ Ioo a₁ b₁ :=
        ⟨by linarith [lt_min hlt h₁], by linarith [min_le_right a₂ b₁]⟩
      have hm2 := heq ▸ hm
      linarith [hm2.1, min_le_left a₂ b₁]
    · have hm : (a₂ + min a₁ b₂) / 2 ∈ Ioo a₂ b₂ :=
        ⟨by linarith [lt_min hgt h₂], by linarith [min_le_right a₁ b₂]⟩
      have hm1 := heq.symm ▸ hm
      linarith [hm1.1, min_le_left a₁ b₂]
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (max a₂ b₁ + b₂) / 2 ∈ Ioo a₂ b₂ :=
        ⟨by linarith [le_max_left a₂ b₁], by linarith [max_lt h₂ hlt]⟩
      have hm1 := heq.symm ▸ hm
      linarith [hm1.2, le_max_right a₂ b₁]
    · have hm : (max a₁ b₂ + b₁) / 2 ∈ Ioo a₁ b₁ :=
        ⟨by linarith [le_max_left a₁ b₂], by linarith [max_lt h₁ hgt]⟩
      have hm2 := heq ▸ hm
      linarith [hm2.2, le_max_right a₁ b₂]
  exact ⟨ha, hb⟩

end Helpers

namespace SurroundingPolygonData

variable {X : Type*} [MetricSpace X] (S : SurroundingPolygonData X)

/-! ### 2. Inner Polygon `P` and Side-Line Disjointness -/

private def nextIdx' (i : Fin S.numSides) : Fin S.numSides :=
  ⟨(i.val + 1) % S.numSides, Nat.mod_lt _ (by have := S.three_le; omega)⟩

/-- The `i`-th closed side segment `[v_i, v_{i+1}]` of the inner polygon `S.P`. -/
def sideSeg (i : Fin S.numSides) : Set X :=
  S.geoSeg (S.verts i) (S.verts (nextIdx' S i))

theorem sideSeg_eq (i : Fin S.numSides) :
    S.sideSeg i = S.geoSeg (S.verts i) (S.verts
      ⟨(i.val + 1) % S.numSides, Nat.mod_lt _ (by have := S.three_le; omega)⟩) := by
  rfl

theorem sideSeg_subset_frontier_P (i : Fin S.numSides) : S.sideSeg i ⊆ frontier S.P := by
  rw [S.frontier_P_eq]
  exact subset_iUnion_of_subset i fun z hz ↦ (S.mem_geoSeg_iff).mp hz

theorem vert_mem_frontier_P (i : Fin S.numSides) : S.verts i ∈ frontier S.P :=
  S.sideSeg_subset_frontier_P i (S.left_mem_geoSeg _ _)

theorem vert_mem_closure_P (i : Fin S.numSides) : S.verts i ∈ closure S.P :=
  frontier_subset_closure (S.vert_mem_frontier_P i)

theorem vert_mem_K (i : Fin S.numSides) : S.verts i ∈ S.K :=
  S.closure_P_subset_K (S.vert_mem_closure_P i)

/-- The `i`-th vertex of `S.P` viewed as a point in `↥S.K`. -/
def vertK (i : Fin S.numSides) : ↥S.K := ⟨S.verts i, S.vert_mem_K i⟩

theorem isCompact_closure_P : IsCompact (closure S.P) :=
  S.isCompact_closure_K.of_isClosed_subset isClosed_closure
    (closure_minimal (S.P_subset_K.trans subset_closure) isClosed_closure)

theorem isConnected_P : IsConnected S.P := by
  have := S.isGeodesicallyComplete
  have := S.isStraight
  refine ⟨S.nonempty_P, fun U V hU hV hcov ⟨x, hxP, hxU⟩ ⟨y, hyP, hyV⟩ ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have hsub : γ '' Icc 0 1 ⊆ S.P := by
    rintro _ ⟨t, ht, rfl⟩
    exact (Metric.isGeodesicallyConvex_iff.mp S.isConvex_P) hγ hxP hyP t ht
  obtain ⟨z, hz, hzU, hzV⟩ :=
    ((isConnected_Icc zero_le_one).isPreconnected.image γ hγ.continuousOn)
      U V hU hV (hsub.trans hcov)
      ⟨x, ⟨0, ⟨le_rfl, zero_le_one⟩, hγ.source⟩, hxU⟩
      ⟨y, ⟨1, ⟨zero_le_one, le_rfl⟩, hγ.target⟩, hyV⟩
  exact ⟨z, hsub hz, hzU, hzV⟩

/-- The unique `ρ`-isometric line through `S.verts i` and `S.verts (nextIdx' S i)`. -/
noncomputable def sideLineFn (i : Fin S.numSides) : ℝ → X :=
  Classical.choose
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight
      (S.verts i) (S.verts (nextIdx' S i)) (S.verts_ne_next i))

theorem sideLineFn_spec (i : Fin S.numSides) :
    Metric.IsIsometricLine (S.sideLineFn i) ∧
      S.sideLineFn i 0 = S.verts i ∧
      S.sideLineFn i (dist (S.verts i)
        (S.verts ⟨(i.val + 1) % S.numSides, Nat.mod_lt _ (by have := S.three_le; omega)⟩)) =
        S.verts ⟨(i.val + 1) % S.numSides, Nat.mod_lt _ (by have := S.three_le; omega)⟩ :=
  Classical.choose_spec
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight
      (S.verts i) (S.verts (nextIdx' S i)) (S.verts_ne_next i))

theorem sideLineFn_isIsometricLine (i : Fin S.numSides) :
    Metric.IsIsometricLine (S.sideLineFn i) :=
  (S.sideLineFn_spec i).1

theorem sideLineFn_hne_K (i : Fin S.numSides) : (range (S.sideLineFn i) ∩ S.K).Nonempty :=
  ⟨S.verts i, ⟨0, (S.sideLineFn_spec i).2.1⟩, S.vert_mem_K i⟩

/-- The `ProperDiskCurve` corresponding to the `i`-th side line of `S.P`. -/
noncomputable def sideCurve (i : Fin S.numSides) : ProperDiskCurve :=
  S.curveOfLine (S.sideLineFn_isIsometricLine i) (S.sideLineFn_hne_K i)

theorem sideCurve_eq (i : Fin S.numSides) :
    S.sideCurve i = S.curveOfLine (S.sideLineFn_isIsometricLine i) (S.sideLineFn_hne_K i) := by
  rfl

/-- Side-line disjointness (`σ_i ∩ P = ∅`) for the inner polygon `S.P` inside `S.K`. -/
theorem sideLine_disjoint_P (i : Fin S.numSides) : Disjoint (range (S.sideLineFn i)) S.P := by
  have := S.properSpace
  have := S.isStraight
  rw [disjoint_left]
  rintro p ⟨t₀, rfl⟩ hp_P
  let l := S.sideLineFn i
  have hspec := S.sideLineFn_spec i
  set d₀ : ℝ := dist (S.verts i) (S.verts (nextIdx' S i))
  have hd₀ : 0 < d₀ := dist_pos.mpr (S.verts_ne_next i)
  have hseg_not : l t₀ ∉ S.sideSeg i := fun hm ↦
    (S.sideSeg_subset_frontier_P i hm).2 (S.isOpen_P.interior_eq.symm ▸ hp_P)
  have ht₀_out : t₀ < 0 ∨ d₀ < t₀ := by
    by_contra hle; push Not at hle
    apply hseg_not
    rw [sideSeg, mem_geoSeg_iff]; dsimp only [nextIdx']
    rw [← hspec.2.1, ← hspec.2.2]
    change dist (l 0) (l t₀) + dist (l t₀) (l d₀) = dist (l 0) (l d₀)
    rw [Metric.isIsometricLine_iff.mp hspec.1, Metric.isIsometricLine_iff.mp hspec.1,
      Metric.isIsometricLine_iff.mp hspec.1, zero_sub, zero_sub, abs_neg, abs_neg,
      abs_of_nonneg hle.1, abs_of_nonpos (sub_nonpos.mpr hle.2), abs_of_pos hd₀]
    ring
  rcases ht₀_out with hlt | hgt
  · have hbet : dist (S.verts (nextIdx' S i)) (S.verts i) + dist (S.verts i) (l t₀) =
        dist (S.verts (nextIdx' S i)) (l t₀) := by
      dsimp only [nextIdx']; rw [← hspec.2.1, ← hspec.2.2]
      change dist (l d₀) (l 0) + dist (l 0) (l t₀) = dist (l d₀) (l t₀)
      rw [Metric.isIsometricLine_iff.mp hspec.1, Metric.isIsometricLine_iff.mp hspec.1,
        Metric.isIsometricLine_iff.mp hspec.1, sub_zero, zero_sub, abs_neg,
        abs_of_pos hd₀, abs_of_neg hlt, abs_of_pos (by linarith)]
      ring
    have hmemP := mem_of_between_closure_and_interior S.planeHomeo S.isOpen_P S.isConvex_P
      hp_P (S.vert_mem_closure_P (nextIdx' S i)) hbet (S.verts_ne_next i)
      (fun e ↦ (hlt.ne (isIsometricLine_injective hspec.1 (hspec.2.1.trans e).symm)).elim)
    exact (S.vert_mem_frontier_P i).2 (S.isOpen_P.interior_eq.symm ▸ hmemP)
  · have hbet : dist (S.verts i) (S.verts (nextIdx' S i)) + dist (S.verts (nextIdx' S i)) (l t₀) =
        dist (S.verts i) (l t₀) := by
      dsimp only [nextIdx']; rw [← hspec.2.1, ← hspec.2.2]
      change dist (l 0) (l d₀) + dist (l d₀) (l t₀) = dist (l 0) (l t₀)
      rw [Metric.isIsometricLine_iff.mp hspec.1, Metric.isIsometricLine_iff.mp hspec.1,
        Metric.isIsometricLine_iff.mp hspec.1, zero_sub, zero_sub, abs_neg, abs_neg,
        abs_of_pos hd₀, abs_of_neg (sub_neg.mpr hgt), abs_of_pos (hd₀.trans hgt)]
      ring
    have hmemP := mem_of_between_closure_and_interior S.planeHomeo S.isOpen_P S.isConvex_P
      hp_P (S.vert_mem_closure_P i) hbet (S.verts_ne_next i).symm
      (fun e ↦ (hgt.ne' (isIsometricLine_injective hspec.1 (hspec.2.2.trans e).symm)).elim)
    exact (S.vert_mem_frontier_P (nextIdx' S i)).2 (S.isOpen_P.interior_eq.symm ▸ hmemP)

/-! ### 3. Supporting Boundary Maps (`supportRight`, `supportLeft`) and `Lemma 3` -/

private lemma finset_univ_nonempty_P :
    (Finset.univ : Finset (Fin S.numSides)).Nonempty := by
  have hpos : 0 < S.numSides := by have := S.three_le; omega
  exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩

private noncomputable def minCwArcLen (α : CirclePt) : ℝ :=
  Finset.univ.inf' S.finset_univ_nonempty_P (fun i ↦ cwArcLen α (S.projCircle (S.vertK i) α))

private noncomputable def maxCwArcLen (α : CirclePt) : ℝ :=
  Finset.univ.sup' S.finset_univ_nonempty_P (fun i ↦ cwArcLen α (S.projCircle (S.vertK i) α))

/-- The clockwise-first supporting circle point `g₂(α) = η_α ∈ S¹`. -/
noncomputable def supportRight (α : CirclePt) : CirclePt :=
  rotateCw α (S.minCwArcLen α)

/-- The clockwise-last supporting circle point `g₁(α) = ξ_α ∈ S¹`. -/
noncomputable def supportLeft (α : CirclePt) : CirclePt :=
  rotateCw α (S.maxCwArcLen α)

theorem exists_vert_supportRight (α : CirclePt) :
    ∃ i : Fin S.numSides, S.supportRight α = S.projCircle (S.vertK i) α := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' S.finset_univ_nonempty_P
    (fun i ↦ cwArcLen α (S.projCircle (S.vertK i) α))
  refine ⟨i, ?_⟩
  change rotateCw α (S.minCwArcLen α) = _
  rw [minCwArcLen, hi, rotateCw_cwArcLen]

theorem exists_vert_supportLeft (α : CirclePt) :
    ∃ i : Fin S.numSides, S.supportLeft α = S.projCircle (S.vertK i) α := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' S.finset_univ_nonempty_P
    (fun i ↦ cwArcLen α (S.projCircle (S.vertK i) α))
  refine ⟨i, ?_⟩
  change rotateCw α (S.maxCwArcLen α) = _
  rw [maxCwArcLen, hi, rotateCw_cwArcLen]

theorem supportRight_ne_self (α : CirclePt) : S.supportRight α ≠ α := by
  obtain ⟨i, hi⟩ := S.exists_vert_supportRight α
  rw [hi]; exact S.projCircle_ne_self (S.vertK i) α

theorem supportLeft_ne_self (α : CirclePt) : S.supportLeft α ≠ α := by
  obtain ⟨i, hi⟩ := S.exists_vert_supportLeft α
  rw [hi]; exact S.projCircle_ne_self (S.vertK i) α

theorem cwArcLen_supportRight_le_vert (α : CirclePt) (i : Fin S.numSides) :
    cwArcLen α (S.supportRight α) ≤ cwArcLen α (S.projCircle (S.vertK i) α) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' S.finset_univ_nonempty_P
    (fun k ↦ cwArcLen α (S.projCircle (S.vertK k) α))
  change cwArcLen α (rotateCw α (S.minCwArcLen α)) ≤ _
  rw [minCwArcLen, hj, rotateCw_cwArcLen, ← hj]
  exact Finset.inf'_le (f := fun k ↦ cwArcLen α (S.projCircle (S.vertK k) α)) (Finset.mem_univ i)

theorem cwArcLen_vert_le_supportLeft (α : CirclePt) (i : Fin S.numSides) :
    cwArcLen α (S.projCircle (S.vertK i) α) ≤ cwArcLen α (S.supportLeft α) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' S.finset_univ_nonempty_P
    (fun k ↦ cwArcLen α (S.projCircle (S.vertK k) α))
  change _ ≤ cwArcLen α (rotateCw α (S.maxCwArcLen α))
  rw [maxCwArcLen, hj, rotateCw_cwArcLen, ← hj]
  exact Finset.le_sup' (f := fun k ↦ cwArcLen α (S.projCircle (S.vertK k) α)) (Finset.mem_univ i)

theorem exists_oriented_curveOfLine_through (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    ∃ (σ : ℝ → X) (hσ : Metric.IsIsometricLine σ) (hne : (range σ ∩ S.K).Nonempty),
      (S.curveOfLine hσ hne).startPt = S.boundary.toCircle θ ∧
      (S.curveOfLine hσ hne).endPt = S.boundary.toCircle (S.projBoundary x θ) := by
  let hne_xθ := S.mem_K_ne_mem_frontier_K x.2 θ.2
  let σ₀ := Classical.choose
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne_xθ)
  have hspec := Classical.choose_spec
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne_xθ)
  let h₀ := S.exists_interval_of_isIsometricLine hspec.1 ⟨x.1, ⟨0, hspec.2.1⟩, x.2⟩
  set a := h₀.choose; set b := h₀.choose_spec.choose
  have hs := h₀.choose_spec.choose_spec
  have hb_eq : b = dist x.1 θ.1 := (S.projBoundary_between_aux x θ).2.1
  let σ : ℝ → X := fun t ↦ σ₀ (-t)
  have hσ : Metric.IsIsometricLine σ := by
    rw [Metric.isIsometricLine_iff]; intro s t
    rw [Metric.isIsometricLine_iff.mp hspec.1, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
  have hne : (range σ ∩ S.K).Nonempty :=
    ⟨x.1, ⟨0, by simp only [σ, neg_zero]; exact hspec.2.1⟩, x.2⟩
  let h' := S.exists_interval_of_isIsometricLine hσ hne
  have hK' : σ ⁻¹' S.K = Ioo (-b) (-a) := by
    ext t; change -t ∈ σ₀ ⁻¹' S.K ↔ t ∈ Ioo (-b) (-a)
    rw [hs.2.1, mem_Ioo, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hab' := Ioo_eq_Ioo_endpoints (by linarith [hs.1] : -b < -a)
    (hK'.symm.trans h'.choose_spec.choose_spec.2.1)
  refine ⟨σ, hσ, hne, ?_, ?_⟩
  · rw [S.curveOfLine_eq hσ hne, S.curveOfInterval_startPt hσ h'.choose_spec.choose_spec.1
      h'.choose_spec.choose_spec.2.1 h'.choose_spec.choose_spec.2.2.1
      h'.choose_spec.choose_spec.2.2.2.1]
    congr 1; apply Subtype.ext
    change σ h'.choose = θ.1
    rw [← hab'.1]; dsimp only [σ]; rw [neg_neg, hb_eq]; exact hspec.2.2
  · rw [S.curveOfLine_eq hσ hne, S.curveOfInterval_endPt hσ h'.choose_spec.choose_spec.1
      h'.choose_spec.choose_spec.2.1 h'.choose_spec.choose_spec.2.2.1
      h'.choose_spec.choose_spec.2.2.2.2]
    congr 1; apply Subtype.ext
    change σ h'.choose_spec.choose = (S.projBoundary x θ).1
    rw [← hab'.2]; dsimp only [σ]; rw [neg_neg]
    exact (S.projBoundary_val x θ).symm

private lemma disjoint_K_cwSide_closure_P_of_verts_ccwClosed {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) (hne : (range σ ∩ S.K).Nonempty)
    (hvert : ∀ i : Fin S.numSides,
      (S.KDiskPt (S.vertK i)).1 ∈ (S.curveOfLine hσ hne).ccwClosedSide) :
    Disjoint {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ (S.curveOfLine hσ hne).cwSide}
      (closure S.P) := by
  set c := S.curveOfLine hσ hne
  let Kcw := {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ c.cwSide}
  let W := {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ c.ccwClosedSide}
  have hW_conv := S.isConvex_K_ccwClosedSide hσ hne
  have hfr_W : frontier S.P ⊆ W := by
    have := S.isStraight
    rw [S.frontier_P_eq]
    refine iUnion_subset fun i z hz ↦ ?_
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment
      (S.verts i) (S.verts (nextIdx' S i))
    obtain ⟨t, ht, rfl⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg (S.mem_geoSeg_iff.mpr hz) hγ
    exact (Metric.isGeodesicallyConvex_iff.mp hW_conv) hγ
      ⟨S.vert_mem_K i, hvert i⟩ ⟨S.vert_mem_K (nextIdx' S i), hvert (nextIdx' S i)⟩ t ht
  have hcw_disj_ccw : Disjoint c.cwSide c.ccwClosedSide := by
    rw [← c.closure_ccwSide]
    exact c.disjoint_cwSide_ccwSide.closure_right c.cwSide_isOpen
  have hKcw_disj_fr : Disjoint Kcw (frontier S.P) := disjoint_left.mpr fun z ⟨_, hcw⟩ hzf ↦ by
    obtain ⟨_, hccw⟩ := hfr_W hzf
    exact disjoint_left.mp hcw_disj_ccw hcw hccw
  have hcov : Kcw ⊆ S.P ∪ (closure S.P)ᶜ := fun z hz ↦ by
    by_cases hcl : z ∈ closure S.P
    · left; by_contra hnotP
      exact disjoint_left.mp hKcw_disj_fr hz ⟨hcl, S.isOpen_P.interior_eq.symm ▸ hnotP⟩
    · exact Or.inr hcl
  have hKcw_eq : Kcw = Subtype.val '' (S.KHomeoDisk.symm '' {d : DiskPt | d.1 ∈ c.cwSide}) := by
    ext z; simp only [Kcw, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hz, hcw⟩
      refine ⟨⟨z, hz⟩, ⟨S.KDiskPt ⟨z, hz⟩, hcw, ?_⟩, rfl⟩
      rw [← S.KHomeoDisk_apply]; exact S.KHomeoDisk.symm_apply_apply _
    · rintro ⟨w, ⟨d, hd, rfl⟩, rfl⟩
      refine ⟨(S.KHomeoDisk.symm d).2, ?_⟩
      rw [← S.KHomeoDisk_apply, S.KHomeoDisk.apply_symm_apply]; exact hd
  have hKcw_conn : IsConnected Kcw := by
    rw [hKcw_eq]
    have himg : Subtype.val '' {d : DiskPt | d.1 ∈ c.cwSide} = c.cwSide := by
      ext z; constructor
      · rintro ⟨d, hd, rfl⟩; exact hd
      · intro hz; exact ⟨⟨z, c.cwSide_subset_disk hz⟩, hz, rfl⟩
    have hD_pre : IsPreconnected {d : DiskPt | d.1 ∈ c.cwSide} := by
      have h1 : IsPreconnected (Subtype.val '' {d : DiskPt | d.1 ∈ c.cwSide}) := by
        rw [himg]; exact c.cwSide_isConnected.isPreconnected
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp h1
    have hD_ne : {d : DiskPt | d.1 ∈ c.cwSide}.Nonempty := by
      obtain ⟨z, hz⟩ := c.cwSide_isConnected.nonempty
      exact ⟨⟨z, c.cwSide_subset_disk hz⟩, hz⟩
    exact ((IsConnected.image ⟨hD_ne, hD_pre⟩ S.KHomeoDisk.symm
      S.KHomeoDisk.symm.continuous.continuousOn).image Subtype.val
        continuous_subtype_val.continuousOn)
  rcases hKcw_conn.isPreconnected.subset_or_subset S.isOpen_P isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcov with hsubP | hsubC
  · exfalso
    have hs_cl : c.startPt.1 ∈ closure c.cwSide :=
      frontier_subset_closure (c.frontier_cwSide ▸ Or.inr c.startPt_mem_image)
    have hp_cl_D :
        (⟨c.startPt.1, Metric.sphere_subset_closedBall c.startPt.2⟩ : ClosedDiskPt) ∈
          closure (Subtype.val ⁻¹' c.cwSide : Set ClosedDiskPt) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨w, hw_cw, hw_d⟩ := Metric.mem_closure_iff.mp hs_cl ε hε
      exact ⟨⟨w, Metric.ball_subset_closedBall (c.cwSide_subset_disk hw_cw)⟩, hw_cw, hw_d⟩
    have h_bd_in_cl : (S.Φ.symm ⟨c.startPt.1,
        Metric.sphere_subset_closedBall c.startPt.2⟩).1 ∈ closure S.P := by
      have h3 : Subtype.val '' (S.Φ.symm '' (Subtype.val ⁻¹' c.cwSide : Set ClosedDiskPt)) ⊆
          Kcw := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        have hwD : w.1 ∈ Disk2D := c.cwSide_subset_disk hw
        have hxK : (S.Φ.symm w).1 ∈ S.K := (S.Φ_interior (S.Φ.symm w)).mpr (by
          simp only [Homeomorph.apply_symm_apply]; exact hwD)
        refine ⟨hxK, ?_⟩
        rw [S.KDiskPt_val]
        have heq_sub : (⟨(S.Φ.symm w).1, subset_closure hxK⟩ : ↥(closure S.K)) = S.Φ.symm w :=
          Subtype.ext rfl
        rw [heq_sub, S.Φ.apply_symm_apply]; exact hw
      have h_cl_sub := closure_mono (h3.trans hsubP)
      apply h_cl_sub
      exact image_closure_subset_closure_image continuous_subtype_val ⟨_, (by
        rw [← S.Φ.symm.image_closure]
        exact ⟨_, hp_cl_D, rfl⟩), rfl⟩
    let θ₀ := S.boundary.toCircle.symm c.startPt
    have hθ₀_eq : (S.Φ ⟨θ₀.1, frontier_subset_closure (S.boundary_carrier ▸ θ₀.2)⟩).1 =
        c.startPt.1 := by
      rw [S.Φ_boundary θ₀, S.boundary.toCircle.apply_symm_apply]
    have hΦ_eq : S.Φ.symm ⟨c.startPt.1, Metric.sphere_subset_closedBall c.startPt.2⟩ =
        ⟨θ₀.1, frontier_subset_closure (S.boundary_carrier ▸ θ₀.2)⟩ :=
      S.Φ.symm_apply_eq.mpr (Subtype.ext hθ₀_eq.symm)
    rw [hΦ_eq] at h_bd_in_cl
    exact S.mem_K_ne_mem_frontier_K (S.closure_P_subset_K h_bd_in_cl) θ₀.2 rfl
  · exact disjoint_left.mpr fun z hz hcl ↦ hsubC hz hcl

private lemma disjoint_K_ccwSide_closure_P_of_verts_cwClosed {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) (hne : (range σ ∩ S.K).Nonempty)
    (hvert : ∀ i : Fin S.numSides,
      (S.KDiskPt (S.vertK i)).1 ∈ (S.curveOfLine hσ hne).cwClosedSide) :
    Disjoint {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ (S.curveOfLine hσ hne).ccwSide}
      (closure S.P) := by
  set c := S.curveOfLine hσ hne
  let Kccw := {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ c.ccwSide}
  let W := {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ c.cwClosedSide}
  have hW_conv := S.isConvex_K_cwClosedSide hσ hne
  have hfr_W : frontier S.P ⊆ W := by
    have := S.isStraight
    rw [S.frontier_P_eq]
    refine iUnion_subset fun i z hz ↦ ?_
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment
      (S.verts i) (S.verts (nextIdx' S i))
    obtain ⟨t, ht, rfl⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg (S.mem_geoSeg_iff.mpr hz) hγ
    exact (Metric.isGeodesicallyConvex_iff.mp hW_conv) hγ
      ⟨S.vert_mem_K i, hvert i⟩ ⟨S.vert_mem_K (nextIdx' S i), hvert (nextIdx' S i)⟩ t ht
  have hccw_disj_cw : Disjoint c.ccwSide c.cwClosedSide := by
    rw [← c.closure_cwSide]
    exact c.disjoint_cwSide_ccwSide.symm.closure_right c.ccwSide_isOpen
  have hKccw_disj_fr : Disjoint Kccw (frontier S.P) := disjoint_left.mpr fun z ⟨_, hccw⟩ hzf ↦ by
    obtain ⟨_, hcw⟩ := hfr_W hzf
    exact disjoint_left.mp hccw_disj_cw hccw hcw
  have hcov : Kccw ⊆ S.P ∪ (closure S.P)ᶜ := fun z hz ↦ by
    by_cases hcl : z ∈ closure S.P
    · left; by_contra hnotP
      exact disjoint_left.mp hKccw_disj_fr hz ⟨hcl, S.isOpen_P.interior_eq.symm ▸ hnotP⟩
    · exact Or.inr hcl
  have hKccw_eq : Kccw =
      Subtype.val '' (S.KHomeoDisk.symm '' {d : DiskPt | d.1 ∈ c.ccwSide}) := by
    ext z; simp only [Kccw, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hz, hccw⟩
      refine ⟨⟨z, hz⟩, ⟨S.KDiskPt ⟨z, hz⟩, hccw, ?_⟩, rfl⟩
      rw [← S.KHomeoDisk_apply]; exact S.KHomeoDisk.symm_apply_apply _
    · rintro ⟨w, ⟨d, hd, rfl⟩, rfl⟩
      refine ⟨(S.KHomeoDisk.symm d).2, ?_⟩
      rw [← S.KHomeoDisk_apply, S.KHomeoDisk.apply_symm_apply]; exact hd
  have hKccw_conn : IsConnected Kccw := by
    rw [hKccw_eq]
    have himg : Subtype.val '' {d : DiskPt | d.1 ∈ c.ccwSide} = c.ccwSide := by
      ext z; constructor
      · rintro ⟨d, hd, rfl⟩; exact hd
      · intro hz; exact ⟨⟨z, c.ccwSide_subset_disk hz⟩, hz, rfl⟩
    have hD_pre : IsPreconnected {d : DiskPt | d.1 ∈ c.ccwSide} := by
      have h1 : IsPreconnected (Subtype.val '' {d : DiskPt | d.1 ∈ c.ccwSide}) := by
        rw [himg]; exact c.ccwSide_isConnected.isPreconnected
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp h1
    have hD_ne : {d : DiskPt | d.1 ∈ c.ccwSide}.Nonempty := by
      obtain ⟨z, hz⟩ := c.ccwSide_isConnected.nonempty
      exact ⟨⟨z, c.ccwSide_subset_disk hz⟩, hz⟩
    exact ((IsConnected.image ⟨hD_ne, hD_pre⟩ S.KHomeoDisk.symm
      S.KHomeoDisk.symm.continuous.continuousOn).image Subtype.val
        continuous_subtype_val.continuousOn)
  rcases hKccw_conn.isPreconnected.subset_or_subset S.isOpen_P isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcov with hsubP | hsubC
  · exfalso
    have hs_cl : c.startPt.1 ∈ closure c.ccwSide :=
      frontier_subset_closure (c.frontier_ccwSide ▸ Or.inr c.startPt_mem_image)
    have hp_cl_D :
        (⟨c.startPt.1, Metric.sphere_subset_closedBall c.startPt.2⟩ : ClosedDiskPt) ∈
          closure (Subtype.val ⁻¹' c.ccwSide : Set ClosedDiskPt) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨w, hw_ccw, hw_d⟩ := Metric.mem_closure_iff.mp hs_cl ε hε
      exact ⟨⟨w, Metric.ball_subset_closedBall (c.ccwSide_subset_disk hw_ccw)⟩, hw_ccw, hw_d⟩
    have h_bd_in_cl : (S.Φ.symm ⟨c.startPt.1,
        Metric.sphere_subset_closedBall c.startPt.2⟩).1 ∈ closure S.P := by
      have h3 : Subtype.val '' (S.Φ.symm '' (Subtype.val ⁻¹' c.ccwSide : Set ClosedDiskPt)) ⊆
          Kccw := by
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        have hwD : w.1 ∈ Disk2D := c.ccwSide_subset_disk hw
        have hxK : (S.Φ.symm w).1 ∈ S.K := (S.Φ_interior (S.Φ.symm w)).mpr (by
          simp only [Homeomorph.apply_symm_apply]; exact hwD)
        refine ⟨hxK, ?_⟩
        rw [S.KDiskPt_val]
        have heq_sub : (⟨(S.Φ.symm w).1, subset_closure hxK⟩ : ↥(closure S.K)) = S.Φ.symm w :=
          Subtype.ext rfl
        rw [heq_sub, S.Φ.apply_symm_apply]; exact hw
      have h_cl_sub := closure_mono (h3.trans hsubP)
      apply h_cl_sub
      exact image_closure_subset_closure_image continuous_subtype_val ⟨_, (by
        rw [← S.Φ.symm.image_closure]
        exact ⟨_, hp_cl_D, rfl⟩), rfl⟩
    let θ₀ := S.boundary.toCircle.symm c.startPt
    have hθ₀_eq : (S.Φ ⟨θ₀.1, frontier_subset_closure (S.boundary_carrier ▸ θ₀.2)⟩).1 =
        c.startPt.1 := by
      rw [S.Φ_boundary θ₀, S.boundary.toCircle.apply_symm_apply]
    have hΦ_eq : S.Φ.symm ⟨c.startPt.1, Metric.sphere_subset_closedBall c.startPt.2⟩ =
        ⟨θ₀.1, frontier_subset_closure (S.boundary_carrier ▸ θ₀.2)⟩ :=
      S.Φ.symm_apply_eq.mpr (Subtype.ext hθ₀_eq.symm)
    rw [hΦ_eq] at h_bd_in_cl
    exact S.mem_K_ne_mem_frontier_K (S.closure_P_subset_K h_bd_in_cl) θ₀.2 rfl
  · exact disjoint_left.mpr fun z hz hcl ↦ hsubC hz hcl

private lemma exists_supportRight_line (θ : S.boundary.BoundaryPt) :
    ∃ (σ : ℝ → X) (hσ : Metric.IsIsometricLine σ) (hne : (range σ ∩ S.K).Nonempty),
      (S.curveOfLine hσ hne).startPt = S.boundary.toCircle θ ∧
      (S.curveOfLine hσ hne).endPt = S.supportRight (S.boundary.toCircle θ) ∧
      Disjoint {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ (S.curveOfLine hσ hne).cwSide}
        (closure S.P) := by
  set α := S.boundary.toCircle θ
  obtain ⟨i, hi⟩ := S.exists_vert_supportRight α
  obtain ⟨σ, hσ, hne, hstart, hend⟩ := S.exists_oriented_curveOfLine_through (S.vertK i) θ
  have hend' : (S.curveOfLine hσ hne).endPt = S.supportRight α := by
    rw [hend, hi, S.projCircle_def, S.boundary.toCircle.symm_apply_apply]
  refine ⟨σ, hσ, hne, hstart, hend', S.disjoint_K_cwSide_closure_P_of_verts_ccwClosed hσ hne ?_⟩
  intro j
  set c := S.curveOfLine hσ hne
  have hle := S.cwArcLen_supportRight_le_vert α j
  rw [← hend'] at hle
  rw [show α = c.startPt from hstart.symm] at hle
  rcases hle.eq_or_lt with heq | hlt
  · have hproj : S.projCircle (S.vertK j) c.startPt = c.endPt := cwArcLen_inj_right heq.symm
    have htr := (S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσ hne (S.vertK j)).mpr hproj
    exact c.closure_ccwSide ▸ frontier_subset_closure (c.frontier_ccwSide ▸ Or.inr htr.1)
  · have hccw := (S.mem_ccwSide_curveOfLine_iff_projCircle_mem_openCwArc hσ hne (S.vertK j)).mpr
      ((mem_openCwArc_symm_iff c.startPt_ne_endPt).mpr hlt)
    exact c.closure_ccwSide ▸ subset_closure hccw

private lemma exists_supportLeft_line (θ : S.boundary.BoundaryPt) :
    ∃ (σ : ℝ → X) (hσ : Metric.IsIsometricLine σ) (hne : (range σ ∩ S.K).Nonempty),
      (S.curveOfLine hσ hne).startPt = S.boundary.toCircle θ ∧
      (S.curveOfLine hσ hne).endPt = S.supportLeft (S.boundary.toCircle θ) ∧
      Disjoint {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ (S.curveOfLine hσ hne).ccwSide}
        (closure S.P) := by
  set α := S.boundary.toCircle θ
  obtain ⟨i, hi⟩ := S.exists_vert_supportLeft α
  obtain ⟨σ, hσ, hne, hstart, hend⟩ := S.exists_oriented_curveOfLine_through (S.vertK i) θ
  have hend' : (S.curveOfLine hσ hne).endPt = S.supportLeft α := by
    rw [hend, hi, S.projCircle_def, S.boundary.toCircle.symm_apply_apply]
  refine ⟨σ, hσ, hne, hstart, hend', S.disjoint_K_ccwSide_closure_P_of_verts_cwClosed hσ hne ?_⟩
  intro j
  set c := S.curveOfLine hσ hne
  have hle := S.cwArcLen_vert_le_supportLeft α j
  rw [← hend'] at hle
  rw [show α = c.startPt from hstart.symm] at hle
  rcases hle.eq_or_lt with heq | hlt
  · have hproj : S.projCircle (S.vertK j) c.startPt = c.endPt := cwArcLen_inj_right heq
    have htr := (S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσ hne (S.vertK j)).mpr hproj
    exact c.closure_cwSide ▸ frontier_subset_closure (c.frontier_cwSide ▸ Or.inr htr.1)
  · have hcw := (S.mem_cwSide_curveOfLine_iff_projCircle_mem_openCwArc hσ hne (S.vertK j)).mpr
      (mem_openCwArc_iff.mpr
        ⟨cwArcLen_pos_iff.mpr (S.projCircle_ne_self (S.vertK j) c.startPt).symm, hlt⟩)
    exact c.closure_cwSide ▸ subset_closure hcw

theorem cwArcLen_supportRight_le_of_mem_closure_P (α : CirclePt) {z : ↥S.K}
    (hz : z.1 ∈ closure S.P) :
    cwArcLen α (S.supportRight α) ≤ cwArcLen α (S.projCircle z α) := by
  let θ := S.boundary.toCircle.symm α
  have hθ : S.boundary.toCircle θ = α := S.boundary.toCircle.apply_symm_apply α
  obtain ⟨σ, hσ, hne, hstart, hend, hdisj⟩ := S.exists_supportRight_line θ
  rw [hθ] at hstart hend
  by_contra hlt; push Not at hlt
  have hcw := (S.mem_cwSide_curveOfLine_iff_projCircle_mem_openCwArc hσ hne z).mpr
    (mem_openCwArc_iff.mpr ⟨by
      rw [hstart]; exact cwArcLen_pos_iff.mpr (S.projCircle_ne_self z α).symm,
      by rw [hstart, hend]; exact hlt⟩)
  exact disjoint_left.mp hdisj ⟨z.2, hcw⟩ hz

theorem le_cwArcLen_supportLeft_of_mem_closure_P (α : CirclePt) {z : ↥S.K}
    (hz : z.1 ∈ closure S.P) :
    cwArcLen α (S.projCircle z α) ≤ cwArcLen α (S.supportLeft α) := by
  let θ := S.boundary.toCircle.symm α
  have hθ : S.boundary.toCircle θ = α := S.boundary.toCircle.apply_symm_apply α
  obtain ⟨σ, hσ, hne, hstart, hend, hdisj⟩ := S.exists_supportLeft_line θ
  rw [hθ] at hstart hend
  by_contra hgt; push Not at hgt
  have hccw := (S.mem_ccwSide_curveOfLine_iff_projCircle_mem_openCwArc hσ hne z).mpr
    ((mem_openCwArc_symm_iff (S.curveOfLine hσ hne).startPt_ne_endPt).mpr
      (by rw [hstart, hend]; exact hgt))
  exact disjoint_left.mp hdisj ⟨z.2, hccw⟩ hz

/-- For every interior point `x ∈ P` and boundary direction `α ∈ S¹`, the circle coordinates
`(α, g₂(α), x_α, g₁(α))` lie in strict clockwise cyclic order. -/
theorem strictCyclicOrder4_support_projCircle (α : CirclePt) {x : ↥S.K} (hx : x.1 ∈ S.P) :
    StrictCyclicOrder4 α (S.supportRight α) (S.projCircle x α) (S.supportLeft α) := by
  let θ := S.boundary.toCircle.symm α
  have hθ : S.boundary.toCircle θ = α := S.boundary.toCircle.apply_symm_apply α
  have hle₁ := S.cwArcLen_supportRight_le_of_mem_closure_P α (subset_closure hx)
  have hle₂ := S.le_cwArcLen_supportLeft_of_mem_closure_P α (subset_closure hx)
  have hopen_P_K : IsOpen {u : ↥S.K | u.1 ∈ S.P} := S.isOpen_P.preimage continuous_subtype_val
  have hne₁ : S.projCircle x α ≠ S.supportRight α := fun heq ↦ by
    obtain ⟨σ, hσ, hne, hstart, hend, hdisj⟩ := S.exists_supportRight_line θ
    rw [hθ] at hstart hend
    set c := S.curveOfLine hσ hne
    have hxtr := (S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσ hne x).mpr
      (by rw [hstart, hend]; exact heq)
    have hx_cl : (S.KDiskPt x).1 ∈ closure c.cwSide :=
      frontier_subset_closure (c.frontier_cwSide ▸ Or.inr hxtr.1)
    have hU_open : IsOpen (S.KHomeoDisk '' {u : ↥S.K | u.1 ∈ S.P}) :=
      S.KHomeoDisk.isOpen_image.mpr hopen_P_K
    have hx_in_U : S.KHomeoDisk x ∈ S.KHomeoDisk '' {u : ↥S.K | u.1 ∈ S.P} := ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open _ hx_in_U
    obtain ⟨w, hw_cw, hw_d⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
    let wD : DiskPt := ⟨w, c.cwSide_subset_disk hw_cw⟩
    have hwD_ball : wD ∈ Metric.ball (S.KHomeoDisk x) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, S.KHomeoDisk_apply, dist_comm]
      exact hw_d
    obtain ⟨y, hyP, hy_eq⟩ := hball hwD_ball
    have hy_cw : (S.KDiskPt y).1 ∈ c.cwSide := by
      have hy_eq' : (S.KDiskPt y).1 = w := by
        rw [← S.KHomeoDisk_apply]; exact congrArg Subtype.val hy_eq
      exact hy_eq'.symm ▸ hw_cw
    exact disjoint_left.mp hdisj ⟨y.2, hy_cw⟩ (subset_closure hyP)
  have hne₂ : S.projCircle x α ≠ S.supportLeft α := fun heq ↦ by
    obtain ⟨σ, hσ, hne, hstart, hend, hdisj⟩ := S.exists_supportLeft_line θ
    rw [hθ] at hstart hend
    set c := S.curveOfLine hσ hne
    have hxtr := (S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσ hne x).mpr
      (by rw [hstart, hend]; exact heq)
    have hx_cl : (S.KDiskPt x).1 ∈ closure c.ccwSide :=
      frontier_subset_closure (c.frontier_ccwSide ▸ Or.inr hxtr.1)
    have hU_open : IsOpen (S.KHomeoDisk '' {u : ↥S.K | u.1 ∈ S.P}) :=
      S.KHomeoDisk.isOpen_image.mpr hopen_P_K
    have hx_in_U : S.KHomeoDisk x ∈ S.KHomeoDisk '' {u : ↥S.K | u.1 ∈ S.P} := ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open _ hx_in_U
    obtain ⟨w, hw_ccw, hw_d⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
    let wD : DiskPt := ⟨w, c.ccwSide_subset_disk hw_ccw⟩
    have hwD_ball : wD ∈ Metric.ball (S.KHomeoDisk x) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, S.KHomeoDisk_apply, dist_comm]
      exact hw_d
    obtain ⟨y, hyP, hy_eq⟩ := hball hwD_ball
    have hy_ccw : (S.KDiskPt y).1 ∈ c.ccwSide := by
      have hy_eq' : (S.KDiskPt y).1 = w := by
        rw [← S.KHomeoDisk_apply]; exact congrArg Subtype.val hy_eq
      exact hy_eq'.symm ▸ hw_ccw
    exact disjoint_left.mp hdisj ⟨y.2, hy_ccw⟩ (subset_closure hyP)
  rw [strictCyclicOrder4_iff_cwArcLen]
  exact ⟨cwArcLen_pos_iff.mpr (S.supportRight_ne_self α).symm,
    lt_of_le_of_ne hle₁ (fun e ↦ hne₁ (cwArcLen_inj_right e.symm)),
    lt_of_le_of_ne hle₂ (fun e ↦ hne₂ (cwArcLen_inj_right e))⟩

theorem supportRight_ne_supportLeft (α : CirclePt) : S.supportRight α ≠ S.supportLeft α := by
  obtain ⟨x, hx⟩ := S.nonempty_P
  exact (S.strictCyclicOrder4_support_projCircle α (x := ⟨x, S.P_subset_K hx⟩) hx).ne₂₄

private lemma continuous_cwArcLen_projCircle (α : CirclePt) :
    Continuous (fun z : ↥S.K ↦ cwArcLen α (S.projCircle z α)) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hpf : ContinuousAt (fun x : ↥S.K ↦ S.projCircle x α) z :=
    (S.continuous_projCircle.comp (continuous_id.prodMk continuous_const)).continuousAt
  exact ContinuousAt.comp (g := fun p : CirclePt × CirclePt ↦ cwArcLen p.1 p.2)
    (f := fun x : ↥S.K ↦ (α, S.projCircle x α))
    (continuousAt_cwArcLen (S.projCircle_ne_self z α).symm) (continuousAt_const.prodMk hpf)

private lemma vertK_mem_closure_P_in_K (i : Fin S.numSides) :
    S.vertK i ∈ closure {x : ↥S.K | x.1 ∈ S.P} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hwP, hwdist⟩ := Metric.mem_closure_iff.mp (S.vert_mem_closure_P i) ε hε
  exact ⟨⟨w, S.P_subset_K hwP⟩, hwP, by simpa [vertK, Subtype.dist_eq] using hwdist⟩

/-- Minimality and uniqueness of the supporting boundary pair `(g₂(α), g₁(α))` for `S.P`. -/
theorem support_minimal_and_unique (α : CirclePt) :
    (∀ η ξ : CirclePt,
      (∀ x : ↥S.K, x.1 ∈ S.P → StrictCyclicOrder4 α η (S.projCircle x α) ξ) →
      cwArcLen α η ≤ cwArcLen α (S.supportRight α) ∧
        cwArcLen α (S.supportLeft α) ≤ cwArcLen α ξ) ∧
    (∀ η ξ : CirclePt,
      (∀ x : ↥S.K, x.1 ∈ S.P → StrictCyclicOrder4 α η (S.projCircle x α) ξ) →
      (∀ η' ξ' : CirclePt,
        (∀ x : ↥S.K, x.1 ∈ S.P → StrictCyclicOrder4 α η' (S.projCircle x α) ξ') →
        cwArcLen α η' ≤ cwArcLen α η ∧ cwArcLen α ξ ≤ cwArcLen α ξ') →
      η = S.supportRight α ∧ ξ = S.supportLeft α) := by
  have hmin : ∀ η ξ : CirclePt,
      (∀ x : ↥S.K, x.1 ∈ S.P → StrictCyclicOrder4 α η (S.projCircle x α) ξ) →
      cwArcLen α η ≤ cwArcLen α (S.supportRight α) ∧
        cwArcLen α (S.supportLeft α) ≤ cwArcLen α ξ := by
    intro η ξ hbound
    have hcont := S.continuous_cwArcLen_projCircle α
    obtain ⟨i, hi⟩ := S.exists_vert_supportRight α
    obtain ⟨j, hj⟩ := S.exists_vert_supportLeft α
    have hcl_lo : closure {x : ↥S.K | x.1 ∈ S.P} ⊆
        {z : ↥S.K | cwArcLen α η ≤ cwArcLen α (S.projCircle z α)} :=
      closure_minimal (fun x hx ↦ (strictCyclicOrder4_iff_cwArcLen.mp (hbound x hx)).2.1.le)
        (isClosed_le continuous_const hcont)
    have hcl_hi : closure {x : ↥S.K | x.1 ∈ S.P} ⊆
        {z : ↥S.K | cwArcLen α (S.projCircle z α) ≤ cwArcLen α ξ} :=
      closure_minimal (fun x hx ↦ (strictCyclicOrder4_iff_cwArcLen.mp (hbound x hx)).2.2.le)
        (isClosed_le hcont continuous_const)
    exact ⟨by rw [hi]; exact hcl_lo (S.vertK_mem_closure_P_in_K i),
      by rw [hj]; exact hcl_hi (S.vertK_mem_closure_P_in_K j)⟩
  refine ⟨hmin, fun η ξ hbound hmin' ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hmin η ξ hbound
  obtain ⟨h3, h4⟩ := hmin' (S.supportRight α) (S.supportLeft α)
    (fun x hx ↦ S.strictCyclicOrder4_support_projCircle α hx)
  exact ⟨cwArcLen_inj_right (le_antisymm h1 h3), cwArcLen_inj_right (le_antisymm h4 h2)⟩

/-- If `θ ∈ ∂K` is an endpoint of the `i`-th side line `S.sideLineFn i` of `S.P`, then the
other endpoint of `S.sideCurve i` in `CirclePt` coincides with `g₂(α)` or `g₁(α)`. -/
theorem sideCurve_other_endpoint_eq_support (i : Fin S.numSides) {α ζ : CirclePt}
    (hend : (S.sideCurve i).endpoints = {α, ζ}) :
    ζ = S.supportRight α ∨ ζ = S.supportLeft α := by
  set c := S.sideCurve i
  have hαζ : α ≠ ζ := fun e ↦ by
    subst e
    have hs : c.startPt ∈ ({α, α} : Set CirclePt) := hend ▸ c.startPt_mem_endpoints
    have he : c.endPt ∈ ({α, α} : Set CirclePt) := hend ▸ c.endPt_mem_endpoints
    simp only [mem_insert_iff, mem_singleton_iff, or_self] at hs he
    exact c.startPt_ne_endPt (hs.trans he.symm)
  set θ := S.boundary.toCircle.symm α
  have hθ_eq : S.boundary.toCircle θ = α := S.boundary.toCircle.apply_symm_apply α
  have hθ_in : θ.1 ∈ range (S.sideLineFn i) :=
    (S.endpoints_curveOfLine (S.sideLineFn_isIsometricLine i) (S.sideLineFn_hne_K i) θ).mp
      (by rw [hθ_eq]; change _ ∈ c.endpoints; rw [hend]; exact Or.inl rfl)
  have hproj_i : S.projCircle (S.vertK i) α = ζ := by
    have hv_in : (S.vertK i).1 ∈ range (S.sideLineFn i) := ⟨0, (S.sideLineFn_spec i).2.1⟩
    let hne_vθ := S.mem_K_ne_mem_frontier_K (S.vertK i).2 θ.2
    let σ_vθ := Classical.choose
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight (S.vertK i).1 θ.1 hne_vθ)
    have hspec := Classical.choose_spec
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight (S.vertK i).1 θ.1 hne_vθ)
    have hrange_eq : range (S.sideLineFn i) = range σ_vθ := by
      by_contra hne_r
      exact hne_vθ (S.inter_subsingleton_of_isIsometricLine_ne (S.sideLineFn_isIsometricLine i)
        hspec.1 hne_r ⟨hv_in, ⟨0, hspec.2.1⟩⟩ ⟨hθ_in, ⟨dist (S.vertK i).1 θ.1, hspec.2.2⟩⟩)
    let η := S.projBoundary (S.vertK i) θ
    have hη_in : η.1 ∈ range (S.sideLineFn i) :=
      hrange_eq ▸ S.projBoundary_mem_range (S.vertK i) θ
    have hη_end : S.boundary.toCircle η ∈ ({α, ζ} : Set CirclePt) := by
      rw [← hend]
      exact (S.endpoints_curveOfLine (S.sideLineFn_isIsometricLine i)
        (S.sideLineFn_hne_K i) η).mpr hη_in
    have hne_ηα : S.boundary.toCircle η ≠ α := by
      rw [← hθ_eq]
      exact fun e ↦ S.projBoundary_ne_self (S.vertK i) θ (S.boundary.toCircle.injective e)
    rcases hη_end with h1 | h2
    · exact absurd h1 hne_ηα
    · rw [S.projCircle_def]
      exact mem_singleton_iff.mp h2
  have hle_right : cwArcLen α (S.supportRight α) ≤ cwArcLen α ζ :=
    hproj_i ▸ S.cwArcLen_supportRight_le_vert α i
  have hle_left : cwArcLen α ζ ≤ cwArcLen α (S.supportLeft α) :=
    hproj_i ▸ S.cwArcLen_vert_le_supportLeft α i
  have horient₀ : (c.startPt = α ∧ c.endPt = ζ) ∨ (c.startPt = ζ ∧ c.endPt = α) := by
    have hs : c.startPt ∈ ({α, ζ} : Set CirclePt) := hend ▸ c.startPt_mem_endpoints
    have he : c.endPt ∈ ({α, ζ} : Set CirclePt) := hend ▸ c.endPt_mem_endpoints
    rcases hs with h1 | h1 <;> rcases he with h2 | h2
    · exact absurd (h1.trans h2.symm) c.startPt_ne_endPt
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) c.startPt_ne_endPt
  have horient : ∃ (σ₁ : ℝ → X) (hσ₁ : Metric.IsIsometricLine σ₁)
      (hne₁ : (range σ₁ ∩ S.K).Nonempty),
      range σ₁ = range (S.sideLineFn i) ∧
      (S.curveOfLine hσ₁ hne₁).startPt = α ∧
      (S.curveOfLine hσ₁ hne₁).endPt = ζ := by
    rcases horient₀ with ⟨hs, he⟩ | ⟨hs, he⟩
    · exact ⟨S.sideLineFn i, S.sideLineFn_isIsometricLine i, S.sideLineFn_hne_K i, rfl, hs, he⟩
    · let σ₁ : ℝ → X := fun t ↦ S.sideLineFn i (-t)
      have hσ₁ : Metric.IsIsometricLine σ₁ := by
        rw [Metric.isIsometricLine_iff]; intro s t
        rw [Metric.isIsometricLine_iff.mp (S.sideLineFn_isIsometricLine i),
          sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
      have hne₁ : (range σ₁ ∩ S.K).Nonempty := by
        obtain ⟨w, ⟨t, rfl⟩, hwK⟩ := S.sideLineFn_hne_K i
        exact ⟨S.sideLineFn i t, ⟨-t, by simp [σ₁]⟩, hwK⟩
      let h := S.exists_interval_of_isIsometricLine (S.sideLineFn_isIsometricLine i)
        (S.sideLineFn_hne_K i)
      let h' := S.exists_interval_of_isIsometricLine hσ₁ hne₁
      set a := h.choose; set b := h.choose_spec.choose
      have hspec_i := h.choose_spec.choose_spec
      have hK' : σ₁ ⁻¹' S.K = Ioo (-b) (-a) := by
        ext t; change -t ∈ S.sideLineFn i ⁻¹' S.K ↔ t ∈ Ioo (-b) (-a)
        rw [hspec_i.2.1, mem_Ioo, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hab' := Ioo_eq_Ioo_endpoints (by linarith [hspec_i.1] : -b < -a)
        (hK'.symm.trans h'.choose_spec.choose_spec.2.1)
      refine ⟨σ₁, hσ₁, hne₁, ?_, ?_, ?_⟩
      · ext z; exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa [σ₁] using ht⟩⟩
      · rw [S.curveOfLine_startPt hσ₁ hne₁, ← he]
        change _ = (S.curveOfLine (S.sideLineFn_isIsometricLine i) (S.sideLineFn_hne_K i)).endPt
        rw [S.curveOfLine_endPt (S.sideLineFn_isIsometricLine i) (S.sideLineFn_hne_K i)]
        congr 1; apply Subtype.ext
        change σ₁ h'.choose = S.sideLineFn i b
        rw [← hab'.1]; dsimp only [σ₁]; rw [neg_neg]
      · rw [S.curveOfLine_endPt hσ₁ hne₁, ← hs]
        change _ = (S.curveOfLine (S.sideLineFn_isIsometricLine i) (S.sideLineFn_hne_K i)).startPt
        rw [S.curveOfLine_startPt (S.sideLineFn_isIsometricLine i) (S.sideLineFn_hne_K i)]
        congr 1; apply Subtype.ext
        change σ₁ h'.choose_spec.choose = S.sideLineFn i a
        rw [← hab'.2]; dsimp only [σ₁]; rw [neg_neg]
  obtain ⟨σ₁, hσ₁, hne₁, hrange₁, hc₁_start, hc₁_end⟩ := horient
  set c₁ := S.curveOfLine hσ₁ hne₁
  have hdisj : Disjoint c₁.diskTrace
      ((fun x : ↥S.K ↦ (S.KDiskPt x).1) '' {x : ↥S.K | x.1 ∈ S.P}) := by
    rw [disjoint_left]
    rintro z hz_tr ⟨x, hxP, rfl⟩
    have hx_on := (S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ x).mp hz_tr
    exact disjoint_left.mp (S.sideLine_disjoint_P i) (hrange₁ ▸ hx_on) hxP
  have hP_sub : (fun x : ↥S.K ↦ (S.KDiskPt x).1) '' {x : ↥S.K | x.1 ∈ S.P} ⊆
      c₁.cwSide ∪ c₁.ccwSide := by
    rintro _ ⟨x, hxP, rfl⟩
    rw [← c₁.disk_sdiff_image_eq_union]
    exact ⟨(S.KDiskPt x).2, fun hzc ↦
      disjoint_left.mp hdisj ⟨hzc, (S.KDiskPt x).2⟩ ⟨x, hxP, rfl⟩⟩
  have hP_K_conn : IsConnected {x : ↥S.K | x.1 ∈ S.P} := by
    have himg : Subtype.val '' {x : ↥S.K | x.1 ∈ S.P} = S.P := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hz; exact ⟨⟨z, S.P_subset_K hz⟩, hz, rfl⟩
    have hpre : IsPreconnected {x : ↥S.K | x.1 ∈ S.P} := by
      have h1 : IsPreconnected (Subtype.val '' {x : ↥S.K | x.1 ∈ S.P}) := by
        rw [himg]; exact S.isConnected_P.isPreconnected
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp h1
    obtain ⟨p₀, hp₀⟩ := S.nonempty_P
    exact ⟨⟨⟨p₀, S.P_subset_K hp₀⟩, hp₀⟩, hpre⟩
  have hP_disk_conn : IsPreconnected
      ((fun x : ↥S.K ↦ (S.KDiskPt x).1) '' {x : ↥S.K | x.1 ∈ S.P}) :=
    hP_K_conn.isPreconnected.image _ (continuous_subtype_val.comp S.KDiskPt_continuous).continuousOn
  have hcont := S.continuous_cwArcLen_projCircle α
  rcases hP_disk_conn.subset_or_subset c₁.cwSide_isOpen c₁.ccwSide_isOpen c₁.disjoint_cwSide_ccwSide
      hP_sub with hcw | hccw
  · right
    obtain ⟨j, hj⟩ := S.exists_vert_supportLeft α
    have hcl : closure {x : ↥S.K | x.1 ∈ S.P} ⊆
        {z : ↥S.K | cwArcLen α (S.projCircle z α) ≤ cwArcLen α ζ} :=
      closure_minimal (fun x hx ↦ by
        have harc := (S.mem_cwSide_curveOfLine_iff_projCircle_mem_openCwArc hσ₁ hne₁ x).mp
          (hcw ⟨x, hx, rfl⟩)
        rw [hc₁_start, hc₁_end] at harc
        exact (mem_openCwArc_iff.mp harc).2.le)
        (isClosed_le hcont continuous_const)
    have hge : cwArcLen α (S.supportLeft α) ≤ cwArcLen α ζ := by
      rw [hj]; exact hcl (S.vertK_mem_closure_P_in_K j)
    exact cwArcLen_inj_right (le_antisymm hle_left hge)
  · left
    obtain ⟨j, hj⟩ := S.exists_vert_supportRight α
    have hcl : closure {x : ↥S.K | x.1 ∈ S.P} ⊆
        {z : ↥S.K | cwArcLen α ζ ≤ cwArcLen α (S.projCircle z α)} :=
      closure_minimal (fun x hx ↦ by
        have harc := (S.mem_ccwSide_curveOfLine_iff_projCircle_mem_openCwArc hσ₁ hne₁ x).mp
          (hccw ⟨x, hx, rfl⟩)
        rw [hc₁_start, hc₁_end] at harc
        exact ((mem_openCwArc_symm_iff hαζ).mp harc).le)
        (isClosed_le continuous_const hcont)
    have hle : cwArcLen α ζ ≤ cwArcLen α (S.supportRight α) := by
      rw [hj]; exact hcl (S.vertK_mem_closure_P_in_K j)
    exact cwArcLen_inj_right (le_antisymm hle hle_right)

private lemma continuous_cwArcLen_vert (i : Fin S.numSides) :
    Continuous (fun α : CirclePt ↦ cwArcLen α (S.projCircle (S.vertK i) α)) := by
  rw [continuous_iff_continuousAt]
  intro α
  have hpa : ContinuousAt (fun β : CirclePt ↦ S.projCircle (S.vertK i) β) α :=
    (S.continuous_projCircle.comp (continuous_const.prodMk continuous_id)).continuousAt
  exact ContinuousAt.comp (g := fun p : CirclePt × CirclePt ↦ cwArcLen p.1 p.2)
    (f := fun β : CirclePt ↦ (β, S.projCircle (S.vertK i) β))
    (continuousAt_cwArcLen (S.projCircle_ne_self (S.vertK i) α).symm) (continuousAt_id.prodMk hpa)

/-- `Lemma 3` of `arXiv:2311.05968` for `g₂(α) = η_α`: the right supporting boundary map
is continuous on `S¹`. -/
theorem continuous_supportRight : Continuous S.supportRight := by
  change Continuous (fun α ↦ rotateCw α (S.minCwArcLen α))
  refine continuous_rotateCw.comp (continuous_id.prodMk ?_)
  exact continuous_finset_inf' Finset.univ S.finset_univ_nonempty_P
    (fun i α ↦ cwArcLen α (S.projCircle (S.vertK i) α))
    (fun i _ ↦ S.continuous_cwArcLen_vert i)

/-- `Lemma 3` of `arXiv:2311.05968` for `g₁(α) = ξ_α`: the left supporting boundary map
is continuous on `S¹`. -/
theorem continuous_supportLeft : Continuous S.supportLeft := by
  change Continuous (fun α ↦ rotateCw α (S.maxCwArcLen α))
  refine continuous_rotateCw.comp (continuous_id.prodMk ?_)
  exact continuous_finset_sup' Finset.univ S.finset_univ_nonempty_P
    (fun i α ↦ cwArcLen α (S.projCircle (S.vertK i) α))
    (fun i _ ↦ S.continuous_cwArcLen_vert i)

end SurroundingPolygonData

end Papers.arxiv_2311_05968
