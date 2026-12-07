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

public import Papers.arxiv_2311_05968.CurveSystem

import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Jordan Separation and Bent Curves for Curve Systems

Formalizes clockwise boundary arc paths, Jordan separation of $\mathbb{D}^2 \setminus c$ into two
open path-connected sides `cwSide` and `ccwSide`, the alternating-endpoints intersection theorem,
and bent curves $[x, \eta] \cup [x, \xi]$ in a curve system from Section 2 of Charalampos
Charitos, Ioannis Papadoperakis, and Georgios Tsapogas, *Geometries on Polygons in the unit disc*
(`arXiv:2311.05968`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_05968.ProperDiskCurve.cwSide`,
  `Papers.arxiv_2311_05968.ProperDiskCurve.ccwSide`,
  `Papers.arxiv_2311_05968.ProperDiskCurve.cwClosedSide`,
  `Papers.arxiv_2311_05968.ProperDiskCurve.ccwClosedSide`: the two open (and closed) Jordan
  components of $\mathbb{D}^2 \setminus c$ via `TauCeti.IsThetaTriad` and planar crosscut
  splitting, with openness, path-connectedness, frontiers, orientation reversal, boundary
  neighborhoods, and the alternating-endpoints intersection theorem
  `Papers.arxiv_2311_05968.ProperDiskCurve.inter_diskTrace_nonempty_of_alternating`.
- `Papers.arxiv_2311_05968.CurveSystem.closedRay_inter_closedRay_eq_singleton`,
  `Papers.arxiv_2311_05968.CurveSystem.bentCurve`: singleton intersection of distinct rays and
  the properly embedded bent curve $[x, \eta] \cup [x, \xi]$ built from two rays of a curve
  system.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

/-! ### 1. Clockwise Boundary Arcs and Jordan Separation of `Disk2D \ c.image` -/

private noncomputable def cwArcPath {ξ η : CirclePt} (_ : ξ ≠ η) : Path ξ.1 η.1 where
  toFun t := ξ.1 * Complex.exp (-(Complex.I * (((t : ℝ) * cwArcLen ξ η : ℝ) : ℂ)))
  continuous_toFun := by
    refine continuous_const.mul (Complex.continuous_exp.comp (Continuous.neg ?_))
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    exact continuous_subtype_val.mul continuous_const
  source' := by simp
  target' := by
    rw [show ((1 : I) : ℝ) = 1 from rfl, one_mul, Complex.exp_neg, exp_I_mul_cwArcLen, inv_div]
    exact mul_div_cancel₀ η.1 (circlePt_ne_zero ξ)

private lemma cwArcPath_mem_circle {ξ η : CirclePt} (h : ξ ≠ η) (t : I) :
    cwArcPath h t ∈ Circle2D := by
  rw [mem_sphere_zero_iff_norm, cwArcPath]
  change ‖ξ.1 * Complex.exp (-(Complex.I * (((t : ℝ) * cwArcLen ξ η : ℝ) : ℂ)))‖ = 1
  rw [norm_mul, circlePt_norm, one_mul,
    show -(Complex.I * (((t : ℝ) * cwArcLen ξ η : ℝ) : ℂ)) =
      ((-(t : ℝ) * cwArcLen ξ η : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma cwArcPath_injective {ξ η : CirclePt} (h : ξ ≠ η) :
    Function.Injective (cwArcPath h) := by
  intro s t hst
  have hL_pos : 0 < cwArcLen ξ η := cwArcLen_pos_iff.mpr h
  have hL_lt : cwArcLen ξ η < 2 * Real.pi := cwArcLen_lt_two_pi ξ η
  have hexp : Complex.exp (-(Complex.I * (((s : ℝ) * cwArcLen ξ η : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * (((t : ℝ) * cwArcLen ξ η : ℝ) : ℂ))) :=
    mul_left_cancel₀ (circlePt_ne_zero ξ) hst
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hre : -((s : ℝ) * cwArcLen ξ η) =
      -((t : ℝ) * cwArcLen ξ η) + (n : ℝ) * (2 * Real.pi) := by
    have hmul := congr_arg (fun z : ℂ ↦ (z / Complex.I).re) hn
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    simpa [neg_div, mul_div_cancel_left₀ _ hI, mul_div_assoc, mul_div_cancel_right₀ _ hI,
      add_div] using hmul
  have hdiff : ((t : ℝ) - (s : ℝ)) * cwArcLen ξ η = (n : ℝ) * (2 * Real.pi) := by linarith
  have habs_ts : |(t : ℝ) - (s : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [s.2.2, t.2.1], by linarith [s.2.1, t.2.2]⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have habs_n : |(n : ℝ)| < 1 := by
    have h1 : |(n : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      calc |(n : ℝ)| * (2 * Real.pi)
          = |(n : ℝ) * (2 * Real.pi)| := by rw [abs_mul, abs_of_pos hpi]
        _ = |((t : ℝ) - (s : ℝ)) * cwArcLen ξ η| := by rw [← hdiff]
        _ = |(t : ℝ) - (s : ℝ)| * cwArcLen ξ η := by rw [abs_mul, abs_of_pos hL_pos]
        _ ≤ 1 * cwArcLen ξ η := by gcongr
        _ < 1 * (2 * Real.pi) := by linarith
    nlinarith
  have hn0 : n = 0 := by
    have hlo : (-1 : ℤ) < n :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [(abs_lt.mp habs_n).1])
    have hhi : n < 1 :=
      (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith [(abs_lt.mp habs_n).2])
    omega
  subst hn0
  simp only [Int.cast_zero, zero_mul] at hdiff
  have hts : (t : ℝ) - (s : ℝ) = 0 := (mul_eq_zero.mp hdiff).resolve_right hL_pos.ne'
  exact Subtype.ext (by linarith)

private lemma range_cwArcPath {ξ η : CirclePt} (h : ξ ≠ η) :
    Set.range (cwArcPath h) = Subtype.val '' cwArc ξ η := by
  have hL_pos : 0 < cwArcLen ξ η := cwArcLen_pos_iff.mpr h
  have hL_lt : cwArcLen ξ η < 2 * Real.pi := cwArcLen_lt_two_pi ξ η
  ext z
  simp only [mem_range, mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    let θ : CirclePt := ⟨cwArcPath h t, cwArcPath_mem_circle h t⟩
    refine ⟨θ, ?_, rfl⟩
    have hexp : Complex.exp (Complex.I * (((t : ℝ) * cwArcLen ξ η : ℝ) : ℂ)) = ξ.1 / θ.1 := by
      change Complex.exp _ =
        ξ.1 / (ξ.1 * Complex.exp (-(Complex.I * (((t : ℝ) * cwArcLen ξ η : ℝ) : ℂ))))
      rw [div_mul_eq_div_div, div_self (circlePt_ne_zero ξ), one_div, ← Complex.exp_neg, neg_neg]
    have hmem : (t : ℝ) * cwArcLen ξ η ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨mul_nonneg t.2.1 hL_pos.le,
        lt_of_le_of_lt (mul_le_of_le_one_left hL_pos.le t.2.2) hL_lt⟩
    have hlen : (t : ℝ) * cwArcLen ξ η = cwArcLen ξ θ := eq_cwArcLen_of_mem_Ico hmem hexp
    rw [mem_cwArc_iff_le, ← hlen]
    exact mul_le_of_le_one_left hL_pos.le t.2.2
  · rintro ⟨θ, hθ, rfl⟩
    have hle : cwArcLen ξ θ ≤ cwArcLen ξ η := mem_cwArc_iff_le.mp hθ
    let t : I := ⟨cwArcLen ξ θ / cwArcLen ξ η,
      div_nonneg (cwArcLen_nonneg ξ θ) hL_pos.le,
      (div_le_one hL_pos).mpr hle⟩
    refine ⟨t, ?_⟩
    change ξ.1 * Complex.exp (-(Complex.I * ((cwArcLen ξ θ / cwArcLen ξ η *
      cwArcLen ξ η : ℝ) : ℂ))) = θ.1
    rw [div_mul_cancel₀ _ hL_pos.ne', Complex.exp_neg, exp_I_mul_cwArcLen, inv_div,
      mul_div_cancel₀ _ (circlePt_ne_zero ξ)]

/-- Every open clockwise arc between distinct boundary points contains at least two distinct
points. -/
theorem exists_two_mem_openCwArc {ξ η : CirclePt} (h : ξ ≠ η) :
    ∃ θ₁ θ₂ : CirclePt, θ₁ ∈ openCwArc ξ η ∧ θ₂ ∈ openCwArc ξ η ∧ θ₁ ≠ θ₂ := by
  let t₁ : I := ⟨1 / 3, by norm_num, by norm_num⟩
  let t₂ : I := ⟨2 / 3, by norm_num, by norm_num⟩
  let θ₁ : CirclePt := ⟨cwArcPath h t₁, cwArcPath_mem_circle h t₁⟩
  let θ₂ : CirclePt := ⟨cwArcPath h t₂, cwArcPath_mem_circle h t₂⟩
  have hmem : ∀ t : I, t ≠ 0 → t ≠ 1 →
      (⟨cwArcPath h t, cwArcPath_mem_circle h t⟩ : CirclePt) ∈ openCwArc ξ η := by
    intro t ht0 ht1
    have hcw : (⟨cwArcPath h t, cwArcPath_mem_circle h t⟩ : CirclePt) ∈ cwArc ξ η := by
      have hr : cwArcPath h t ∈ Subtype.val '' cwArc ξ η :=
        range_cwArcPath h ▸ mem_range_self t
      obtain ⟨w, hw, hweq⟩ := hr
      have : w = ⟨cwArcPath h t, cwArcPath_mem_circle h t⟩ := Subtype.ext hweq
      exact this ▸ hw
    refine ⟨hcw, ?_⟩
    rintro (heq | heq)
    · exact ht0 (cwArcPath_injective h (by simpa [Subtype.ext_iff] using heq))
    · exact ht1 (cwArcPath_injective h (by simpa [Subtype.ext_iff] using heq))
  refine ⟨θ₁, θ₂, hmem t₁ (by intro e; have := congrArg Subtype.val e; norm_num at this)
      (by intro e; have := congrArg Subtype.val e; norm_num at this),
    hmem t₂ (by intro e; have := congrArg Subtype.val e; norm_num at this)
      (by intro e; have := congrArg Subtype.val e; norm_num at this), ?_⟩
  intro heq
  have h12 : t₁ = t₂ := cwArcPath_injective h (congrArg Subtype.val heq)
  have : (1 / 3 : ℝ) = 2 / 3 := congrArg Subtype.val h12
  norm_num at this

/-- Every open clockwise arc between distinct boundary points is nonempty. -/
theorem exists_mem_openCwArc {ξ η : CirclePt} (h : ξ ≠ η) :
    (openCwArc ξ η).Nonempty := by
  obtain ⟨θ, _, hθ, _, _⟩ := exists_two_mem_openCwArc h
  exact ⟨θ, hθ⟩

namespace ProperDiskCurve

/-- The open region of $\mathbb{D}^2 \setminus c$ bounded by the clockwise boundary arc from
`c.startPt` to `c.endPt` together with `c`. -/
noncomputable def cwSide (c : ProperDiskCurve) : Set ℂ :=
  TauCeti.jordanInside ((Subtype.val '' cwArc c.startPt c.endPt) ∪ c.image)

theorem cwSide_def (c : ProperDiskCurve) :
    c.cwSide = TauCeti.jordanInside ((Subtype.val '' cwArc c.startPt c.endPt) ∪ c.image) := by rfl

/-- The open region of $\mathbb{D}^2 \setminus c$ bounded by the clockwise boundary arc from
`c.endPt` to `c.startPt` together with `c`. -/
noncomputable def ccwSide (c : ProperDiskCurve) : Set ℂ :=
  TauCeti.jordanInside ((Subtype.val '' cwArc c.endPt c.startPt) ∪ c.image)

theorem ccwSide_def (c : ProperDiskCurve) :
    c.ccwSide = TauCeti.jordanInside ((Subtype.val '' cwArc c.endPt c.startPt) ∪ c.image) := by rfl

/-- The closed region bounded by the clockwise boundary arc from `c.startPt` to `c.endPt` and
`c`. -/
noncomputable def cwClosedSide (c : ProperDiskCurve) : Set ℂ :=
  TauCeti.filledHull ((Subtype.val '' cwArc c.startPt c.endPt) ∪ c.image)

theorem cwClosedSide_def (c : ProperDiskCurve) :
    c.cwClosedSide =
      TauCeti.filledHull ((Subtype.val '' cwArc c.startPt c.endPt) ∪ c.image) := by rfl

/-- The closed region bounded by the clockwise boundary arc from `c.endPt` to `c.startPt` and
`c`. -/
noncomputable def ccwClosedSide (c : ProperDiskCurve) : Set ℂ :=
  TauCeti.filledHull ((Subtype.val '' cwArc c.endPt c.startPt) ∪ c.image)

theorem ccwClosedSide_def (c : ProperDiskCurve) :
    c.ccwClosedSide =
      TauCeti.filledHull ((Subtype.val '' cwArc c.endPt c.startPt) ∪ c.image) := by rfl

@[simp]
theorem cwSide_reverse (c : ProperDiskCurve) : c.reverse.cwSide = c.ccwSide := by
  rw [c.reverse.cwSide_def, c.ccwSide_def, c.startPt_reverse, c.endPt_reverse, c.image_reverse]

@[simp]
theorem ccwSide_reverse (c : ProperDiskCurve) : c.reverse.ccwSide = c.cwSide := by
  rw [c.reverse.ccwSide_def, c.cwSide_def, c.startPt_reverse, c.endPt_reverse, c.image_reverse]

@[simp]
theorem cwClosedSide_reverse (c : ProperDiskCurve) :
    c.reverse.cwClosedSide = c.ccwClosedSide := by
  rw [c.reverse.cwClosedSide_def, c.ccwClosedSide_def, c.startPt_reverse, c.endPt_reverse,
    c.image_reverse]

@[simp]
theorem ccwClosedSide_reverse (c : ProperDiskCurve) :
    c.reverse.ccwClosedSide = c.cwClosedSide := by
  rw [c.reverse.ccwClosedSide_def, c.cwClosedSide_def, c.startPt_reverse, c.endPt_reverse,
    c.image_reverse]

theorem cwSide_eq_of_image_eq_same_start {c₁ c₂ : ProperDiskCurve}
    (himg : c₁.image = c₂.image) (hstart : c₁.startPt = c₂.startPt) :
    c₁.cwSide = c₂.cwSide := by
  have hend : c₁.endPt = c₂.endPt := by
    have hmem : c₂.endPt ∈ c₁.endpoints :=
      (endpoints_eq_of_image_eq himg).symm ▸ c₂.endPt_mem_endpoints
    rcases hmem with h1 | h2
    · exact (c₂.startPt_ne_endPt (hstart.symm.trans h1.symm)).elim
    · exact h2.symm
  rw [cwSide_def, cwSide_def, hstart, hend, himg]

private lemma thetaTriad_of_curve (c : ProperDiskCurve) :
    let α₁ : Path c.startPt.1 c.endPt.1 := cwArcPath c.startPt_ne_endPt
    let α₂ : Path c.startPt.1 c.endPt.1 := (cwArcPath c.startPt_ne_endPt.symm).symm
    TauCeti.IsThetaTriad α₁ c.toPath α₂ ∧
      Set.range α₁ = Subtype.val '' cwArc c.startPt c.endPt ∧
      Set.range α₂ = Subtype.val '' cwArc c.endPt c.startPt ∧
      Set.range α₁ ∪ Set.range α₂ = Circle2D ∧
      c.toPath '' Ioo (0 : I) 1 ⊆
        TauCeti.filledHull (Set.range α₁ ∪ Set.range α₂) \ (Set.range α₁ ∪ Set.range α₂) := by
  intro α₁ α₂
  have hne := c.startPt_ne_endPt
  have hr₁ : Set.range α₁ = Subtype.val '' cwArc c.startPt c.endPt := range_cwArcPath hne
  have hr₂ : Set.range α₂ = Subtype.val '' cwArc c.endPt c.startPt := by
    have hsymm : Set.range α₂ = Set.range (cwArcPath hne.symm) := by
      ext z
      simp only [α₂, mem_range, Path.symm_apply]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨σ t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨σ t, by simpa using ht⟩⟩
    rw [hsymm, range_cwArcPath hne.symm]
  have hunion : Set.range α₁ ∪ Set.range α₂ = Circle2D := by
    rw [hr₁, hr₂, ← image_union, cwArc_union_cwArc_symm hne, image_univ, Subtype.range_coe]
  have hinter₁₂ : Set.range α₁ ∩ Set.range α₂ = {c.startPt.1, c.endPt.1} := by
    rw [hr₁, hr₂, ← image_inter Subtype.val_injective, cwArc_inter_cwArc_symm hne, image_pair]
  have hinter_c : ∀ δ : Path c.startPt.1 c.endPt.1, Set.range δ ⊆ Circle2D →
      Set.range δ ∩ Set.range c.toPath = {c.startPt.1, c.endPt.1} := by
    intro δ hδ
    refine Subset.antisymm ?_ ?_
    · intro z ⟨hzδ, hzc⟩
      have : z ∈ c.image ∩ Circle2D := ⟨hzc, hδ hzδ⟩
      rwa [c.image_inter_circle] at this
    · rintro z (rfl | rfl)
      · exact ⟨δ.source_mem_range, c.toPath.source_mem_range⟩
      · exact ⟨δ.target_mem_range, c.toPath.target_mem_range⟩
  have hα₁_inj : Function.Injective α₁ := cwArcPath_injective hne
  have hα₂_inj : Function.Injective α₂ := by
    intro s t hst
    exact unitInterval.symm_bijective.injective (cwArcPath_injective hne.symm hst)
  have htriad : TauCeti.IsThetaTriad α₁ c.toPath α₂ :=
    TauCeti.isThetaTriad_iff.mpr ⟨hα₁_inj, c.injective_toPath, hα₂_inj,
      hinter_c α₁ (subset_union_left.trans hunion.subset),
      by rw [inter_comm]; exact hinter_c α₂ (subset_union_right.trans hunion.subset),
      hinter₁₂⟩
  have hcross : c.toPath '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (Set.range α₁ ∪ Set.range α₂) \ (Set.range α₁ ∪ Set.range α₂) := by
    rw [hunion, TauCeti.filledHull_sphere 0 zero_le_one, Metric.closedBall_sdiff_sphere]
    rintro _ ⟨t, ht, rfl⟩
    exact c.toFun_mem_disk_of_mem_Ioo ht
  exact ⟨htriad, hr₁, hr₂, hunion, hcross⟩

private lemma isJordanCurve_cwBoundary (c : ProperDiskCurve) :
    TauCeti.IsJordanCurve ((Subtype.val '' cwArc c.startPt c.endPt) ∪ c.image) := by
  obtain ⟨htriad, hr₁, -, -, -⟩ := c.thetaTriad_of_curve
  simpa only [hr₁, range_toPath] using htriad.isJordanCurve_union_left

private lemma isJordanCurve_ccwBoundary (c : ProperDiskCurve) :
    TauCeti.IsJordanCurve ((Subtype.val '' cwArc c.endPt c.startPt) ∪ c.image) := by
  simpa using c.reverse.isJordanCurve_cwBoundary

theorem cwSide_isOpen (c : ProperDiskCurve) : IsOpen c.cwSide :=
  c.isJordanCurve_cwBoundary.isOpen_jordanInside

theorem ccwSide_isOpen (c : ProperDiskCurve) : IsOpen c.ccwSide :=
  c.isJordanCurve_ccwBoundary.isOpen_jordanInside

theorem cwSide_isConnected (c : ProperDiskCurve) : IsConnected c.cwSide :=
  c.isJordanCurve_cwBoundary.isConnected_jordanInside

theorem ccwSide_isConnected (c : ProperDiskCurve) : IsConnected c.ccwSide :=
  c.isJordanCurve_ccwBoundary.isConnected_jordanInside

theorem cwSide_nonempty (c : ProperDiskCurve) : c.cwSide.Nonempty :=
  c.cwSide_isConnected.nonempty

theorem ccwSide_nonempty (c : ProperDiskCurve) : c.ccwSide.Nonempty :=
  c.ccwSide_isConnected.nonempty

theorem cwSide_isPathConnected (c : ProperDiskCurve) : IsPathConnected c.cwSide :=
  c.isJordanCurve_cwBoundary.isPathConnected_jordanInside

theorem ccwSide_isPathConnected (c : ProperDiskCurve) : IsPathConnected c.ccwSide :=
  c.isJordanCurve_ccwBoundary.isPathConnected_jordanInside

private lemma disjoint_cwSide_ccwSide_aux (c : ProperDiskCurve) : Disjoint c.cwSide c.ccwSide := by
  obtain ⟨htriad, hr₁, hr₂, -, hcross⟩ := c.thetaTriad_of_curve
  simpa only [cwSide_def, ccwSide_def, TauCeti.jordanInside_def, hr₁, hr₂, range_toPath] using
    htriad.disjoint_inside_of_crosscut hcross

theorem disjoint_cwSide_ccwSide (c : ProperDiskCurve) : Disjoint c.cwSide c.ccwSide :=
  c.disjoint_cwSide_ccwSide_aux

private lemma disk_sdiff_image_eq_union_aux (c : ProperDiskCurve) :
    Disk2D \ c.image = c.cwSide ∪ c.ccwSide := by
  obtain ⟨htriad, hr₁, hr₂, hunion, hcross⟩ := c.thetaTriad_of_curve
  have h := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
  rw [hunion, TauCeti.filledHull_sphere 0 zero_le_one, Metric.closedBall_sdiff_sphere,
    hr₁, hr₂, range_toPath] at h
  simpa only [cwSide_def, ccwSide_def, TauCeti.jordanInside_def] using h

theorem disk_sdiff_image_eq_union (c : ProperDiskCurve) :
    Disk2D \ c.image = c.cwSide ∪ c.ccwSide :=
  c.disk_sdiff_image_eq_union_aux

theorem cwSide_subset_disk (c : ProperDiskCurve) : c.cwSide ⊆ Disk2D :=
  (subset_union_left.trans c.disk_sdiff_image_eq_union.symm.subset).trans sdiff_subset

theorem ccwSide_subset_disk (c : ProperDiskCurve) : c.ccwSide ⊆ Disk2D :=
  (subset_union_right.trans c.disk_sdiff_image_eq_union.symm.subset).trans sdiff_subset

theorem cwSide_disjoint_image (c : ProperDiskCurve) : Disjoint c.cwSide c.image :=
  disjoint_left.mpr fun _ hz hzc ↦
    (c.disk_sdiff_image_eq_union.symm.subset (Or.inl hz)).2 hzc

theorem ccwSide_disjoint_image (c : ProperDiskCurve) : Disjoint c.ccwSide c.image :=
  disjoint_left.mpr fun _ hz hzc ↦
    (c.disk_sdiff_image_eq_union.symm.subset (Or.inr hz)).2 hzc

theorem disk_eq_union (c : ProperDiskCurve) :
    Disk2D = c.cwSide ∪ c.ccwSide ∪ c.diskTrace := by
  rw [← c.disk_sdiff_image_eq_union, diskTrace_def, inter_comm, sdiff_union_inter]

theorem frontier_cwSide (c : ProperDiskCurve) :
    frontier c.cwSide = (Subtype.val '' cwArc c.startPt c.endPt) ∪ c.image :=
  c.isJordanCurve_cwBoundary.frontier_jordanInside

theorem frontier_ccwSide (c : ProperDiskCurve) :
    frontier c.ccwSide = (Subtype.val '' cwArc c.endPt c.startPt) ∪ c.image :=
  c.isJordanCurve_ccwBoundary.frontier_jordanInside

theorem closure_cwSide (c : ProperDiskCurve) : closure c.cwSide = c.cwClosedSide :=
  c.isJordanCurve_cwBoundary.closure_jordanInside

theorem closure_ccwSide (c : ProperDiskCurve) : closure c.ccwSide = c.ccwClosedSide :=
  c.isJordanCurve_ccwBoundary.closure_jordanInside

theorem closure_cwSide_inter_circle (c : ProperDiskCurve) :
    closure c.cwSide ∩ Circle2D = Subtype.val '' cwArc c.startPt c.endPt := by
  rw [c.closure_cwSide, cwClosedSide_def, ← TauCeti.jordanInside_union_self, ← cwSide_def]
  ext z
  simp only [mem_inter_iff, mem_union]
  constructor
  · rintro ⟨hz | (hz | hz), hC⟩
    · exfalso
      have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (c.cwSide_subset_disk hz)
      have h2 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hC
      linarith
    · exact hz
    · have hmem : z ∈ ({c.startPt.1, c.endPt.1} : Set ℂ) := c.image_inter_circle ▸ ⟨hz, hC⟩
      rcases hmem with rfl | rfl
      · exact ⟨c.startPt, left_mem_cwArc _ _, rfl⟩
      · exact ⟨c.endPt, right_mem_cwArc _ _, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨Or.inr (Or.inl ⟨θ, hθ, rfl⟩), θ.2⟩

theorem closure_ccwSide_inter_circle (c : ProperDiskCurve) :
    closure c.ccwSide ∩ Circle2D = Subtype.val '' cwArc c.endPt c.startPt := by
  simpa using c.reverse.closure_cwSide_inter_circle

theorem mem_cwSide_near_openCwArc (c : ProperDiskCurve) {θ : CirclePt}
    (hθ : θ ∈ openCwArc c.startPt c.endPt) :
    ∃ r > 0, Metric.ball θ.1 r ∩ Disk2D ⊆ c.cwSide := by
  have hnot_cl : θ.1 ∉ closure c.ccwSide := by
    intro hmem
    have hin : θ.1 ∈ Subtype.val '' cwArc c.endPt c.startPt :=
      c.closure_ccwSide_inter_circle ▸ ⟨hmem, θ.2⟩
    obtain ⟨w, hw, hweq⟩ := hin
    have hθw : θ ∈ cwArc c.endPt c.startPt := (Subtype.ext hweq.symm) ▸ hw
    exact ((not_mem_cwArc_iff c.startPt_ne_endPt (openCwArc.ne_left hθ)
      (openCwArc.ne_right hθ)).mpr hθw) hθ.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl θ.1 hnot_cl
  refine ⟨r, hr, fun z ⟨hzb, hzD⟩ ↦ ?_⟩
  have hnot : z ∉ closure c.ccwSide := hball hzb
  have hnot_img : z ∉ c.image := fun hzi ↦ hnot <| by
    rw [c.closure_ccwSide, ccwClosedSide_def]
    exact TauCeti.subset_filledHull (Or.inr hzi)
  have hmem_u : z ∈ c.cwSide ∪ c.ccwSide := c.disk_sdiff_image_eq_union ▸ ⟨hzD, hnot_img⟩
  exact hmem_u.resolve_right fun hz2 ↦ hnot (subset_closure hz2)

theorem mem_ccwSide_near_openCwArc (c : ProperDiskCurve) {θ : CirclePt}
    (hθ : θ ∈ openCwArc c.endPt c.startPt) :
    ∃ r > 0, Metric.ball θ.1 r ∩ Disk2D ⊆ c.ccwSide := by
  simpa using c.reverse.mem_cwSide_near_openCwArc (by simpa using hθ)

theorem connected_inter_image_of_meets_both_sides (c : ProperDiskCurve) {S : Set ℂ}
    (hS : IsPreconnected S) (hSD : S ⊆ Disk2D)
    (h1 : (S ∩ c.cwSide).Nonempty) (h2 : (S ∩ c.ccwSide).Nonempty) :
    (S ∩ c.diskTrace).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hcov : S ⊆ c.cwSide ∪ c.ccwSide := fun z hz ↦ by
    rw [← c.disk_sdiff_image_eq_union]
    exact ⟨hSD hz, fun hzi ↦ Set.eq_empty_iff_forall_notMem.mp hne z ⟨hz, hzi, hSD hz⟩⟩
  obtain ⟨z, _, hz1, hz2⟩ := hS c.cwSide c.ccwSide c.cwSide_isOpen c.ccwSide_isOpen hcov h1 h2
  exact disjoint_left.mp c.disjoint_cwSide_ccwSide hz1 hz2

/-- A curve whose start point lies on the open clockwise boundary arc of `c₁` enters `c₁.cwSide`
for all sufficiently small positive parameters. -/
theorem eventually_mem_cwSide_at_zero {c₁ c₂ : ProperDiskCurve}
    (h : c₂.startPt ∈ openCwArc c₁.startPt c₁.endPt) :
    ∃ δ > 0, ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < δ → c₂.toFun t ∈ c₁.cwSide := by
  obtain ⟨r, hr, hball⟩ := c₁.mem_cwSide_near_openCwArc h
  have hcont : ContinuousAt c₂.toFun 0 := c₂.continuous_toFun.continuousAt
  obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcont r hr
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht0 htδ ↦ ?_⟩
  have hdist : dist t (0 : I) < δ := by
    rw [Subtype.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_lt_of_le htδ (min_le_left _ _)
  have hlt1 : (t : ℝ) < 1 := lt_of_lt_of_le htδ (min_le_right _ _)
  exact hball ⟨hδball hdist, c₂.toFun_mem_disk_of_mem_Ioo ⟨ht0, hlt1⟩⟩

/-- A curve whose end point lies on the open clockwise boundary arc of `c₁` enters `c₁.cwSide`
for all parameters sufficiently close to `1`. -/
theorem eventually_mem_cwSide_at_one {c₁ c₂ : ProperDiskCurve}
    (h : c₂.endPt ∈ openCwArc c₁.startPt c₁.endPt) :
    ∃ δ > 0, ∀ t : I, 1 - δ < (t : ℝ) → (t : ℝ) < 1 → c₂.toFun t ∈ c₁.cwSide := by
  obtain ⟨δ, hδ, hzero⟩ :=
    eventually_mem_cwSide_at_zero (c₁ := c₁) (c₂ := c₂.reverse) (by simpa)
  refine ⟨δ, hδ, fun t ht0 ht1 ↦ ?_⟩
  have hmem := hzero (σ t) (by change 0 < 1 - (t : ℝ); linarith)
    (by change 1 - (t : ℝ) < δ; linarith)
  simpa using hmem

/-- A curve whose start point lies on the open counterclockwise boundary arc of `c₁` enters
`c₁.ccwSide` for all sufficiently small positive parameters. -/
theorem eventually_mem_ccwSide_at_zero {c₁ c₂ : ProperDiskCurve}
    (h : c₂.startPt ∈ openCwArc c₁.endPt c₁.startPt) :
    ∃ δ > 0, ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < δ → c₂.toFun t ∈ c₁.ccwSide := by
  simpa using eventually_mem_cwSide_at_zero (c₁ := c₁.reverse) (c₂ := c₂) (by simpa)

/-- A curve whose end point lies on the open counterclockwise boundary arc of `c₁` enters
`c₁.ccwSide` for all parameters sufficiently close to `1`. -/
theorem eventually_mem_ccwSide_at_one {c₁ c₂ : ProperDiskCurve}
    (h : c₂.endPt ∈ openCwArc c₁.endPt c₁.startPt) :
    ∃ δ > 0, ∀ t : I, 1 - δ < (t : ℝ) → (t : ℝ) < 1 → c₂.toFun t ∈ c₁.ccwSide := by
  simpa using eventually_mem_cwSide_at_one (c₁ := c₁.reverse) (c₂ := c₂) (by simpa)

theorem inter_diskTrace_nonempty_of_alternating {c₁ c₂ : ProperDiskCurve}
    (halt : AlternatingOnCircle c₁.startPt c₁.endPt c₂.startPt c₂.endPt) :
    (c₁.diskTrace ∩ c₂.diskTrace).Nonempty := by
  have hmeets : ∀ {d : ProperDiskCurve},
      d.startPt ∈ openCwArc c₁.startPt c₁.endPt → d.endPt ∈ openCwArc c₁.endPt c₁.startPt →
        (d.diskTrace ∩ c₁.cwSide).Nonempty ∧ (d.diskTrace ∩ c₁.ccwSide).Nonempty := by
    intro d hs he
    obtain ⟨δ₁, hδ₁, h1⟩ := eventually_mem_cwSide_at_zero hs
    obtain ⟨δ₂, hδ₂, h2⟩ := eventually_mem_ccwSide_at_one he
    let t₁ : I := ⟨min (δ₁ / 2) (1 / 2), by positivity, le_trans (min_le_right _ _) (by norm_num)⟩
    let t₂ : I := ⟨max (1 - δ₂ / 2) (1 / 2), le_trans (by norm_num) (le_max_right _ _),
      max_le (by linarith) (by norm_num)⟩
    have ht₁0 : 0 < (t₁ : ℝ) := lt_min (by linarith) (by norm_num)
    have ht₁1 : (t₁ : ℝ) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht₂0 : 0 < (t₂ : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have ht₂1 : (t₂ : ℝ) < 1 := max_lt (by linarith) (by norm_num)
    refine ⟨⟨d.toFun t₁, ⟨⟨t₁, rfl⟩, d.toFun_mem_disk_of_mem_Ioo ⟨ht₁0, ht₁1⟩⟩,
        h1 t₁ ht₁0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩,
      ⟨d.toFun t₂, ⟨⟨t₂, rfl⟩, d.toFun_mem_disk_of_mem_Ioo ⟨ht₂0, ht₂1⟩⟩,
        h2 t₂ (lt_of_lt_of_le (by linarith) (le_max_left _ _)) ht₂1⟩⟩
  have hboth : (c₂.diskTrace ∩ c₁.cwSide).Nonempty ∧ (c₂.diskTrace ∩ c₁.ccwSide).Nonempty := by
    rcases halt with h1 | h2
    · obtain ⟨-, hs, he⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h1
      exact hmeets hs he
    · obtain ⟨-, hs, he⟩ := (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h2
      have hrev := hmeets (d := c₂.reverse) (by simpa) (by simpa)
      simpa using hrev
  obtain ⟨z, hz2, hz1⟩ := c₁.connected_inter_image_of_meets_both_sides
    c₂.isConnected_diskTrace.isPreconnected (fun _ h ↦ h.2) hboth.1 hboth.2
  exact ⟨z, hz1, hz2⟩

end ProperDiskCurve

/-! ### 2. Bent Curves in a Curve System -/

namespace CurveSystem

theorem closedRay_inter_closedRay_eq_singleton (𝒞 : CurveSystem) (x : DiskPt)
    {η ξ : CirclePt} (h : η ≠ ξ) :
    𝒞.closedRay x η ∩ 𝒞.closedRay x ξ = {x.1} := by
  by_cases hopp : ξ = 𝒞.projPt x η
  · subst hopp; exact 𝒞.closedRay_inter_opposite x η
  · have hne : (𝒞.curveFrom x η).image ≠ (𝒞.curveFrom x ξ).image := by
      intro himg
      have hend := ProperDiskCurve.endpoints_eq_of_image_eq himg
      have hmem : ξ ∈ (𝒞.curveFrom x η).endpoints := by
        rw [hend, ProperDiskCurve.endpoints_def, curveFrom_startPt]
        exact Or.inl rfl
      rw [ProperDiskCurve.endpoints_def, curveFrom_startPt, ← projPt_def] at hmem
      rcases hmem with h1 | h2
      · exact h h1.symm
      · exact hopp h2
    have hsub := 𝒞.inter_subsingleton_of_image_ne
      (𝒞.curveFrom_represents x η) (𝒞.curveFrom_represents x ξ) hne
    refine Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨𝒞.self_mem_closedRay x η, 𝒞.self_mem_closedRay x ξ⟩, fun z hz ↦ ?_⟩
    have hz₁ : z ∈ (𝒞.curveFrom x η).image := by
      obtain ⟨u, _, rfl⟩ := hz.1; exact ⟨u, rfl⟩
    have hz₂ : z ∈ (𝒞.curveFrom x ξ).image := by
      obtain ⟨u, _, rfl⟩ := hz.2; exact ⟨u, rfl⟩
    exact hsub ⟨hz₁, hz₂⟩ ⟨𝒞.mem_curveFrom x η, 𝒞.mem_curveFrom x ξ⟩

private noncomputable def bentParam (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) : I :=
  Classical.choose (show ∃ t : I, (𝒞.curveFrom x θ).toFun t = x.1 from 𝒞.mem_curveFrom x θ)

private lemma bentParam_spec (𝒞 : CurveSystem) (x : DiskPt) (θ : CirclePt) :
    (𝒞.curveFrom x θ).toFun (bentParam 𝒞 x θ) = x.1 :=
  Classical.choose_spec (show ∃ t : I, (𝒞.curveFrom x θ).toFun t = x.1 from 𝒞.mem_curveFrom x θ)

private noncomputable def bentScaleLeft (s u : I) : I :=
  ⟨min (2 * (u : ℝ) * (s : ℝ)) 1,
    le_min (mul_nonneg (mul_nonneg zero_le_two u.2.1) s.2.1) zero_le_one,
    min_le_right _ _⟩

private noncomputable def bentScaleRight (s u : I) : I :=
  ⟨min (2 * (1 - (u : ℝ)) * (s : ℝ)) 1,
    le_min (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr u.2.2)) s.2.1) zero_le_one,
    min_le_right _ _⟩

private lemma bentScaleLeft_val_of_le (s u : I) (hu : (u : ℝ) ≤ 1 / 2) :
    (bentScaleLeft s u : ℝ) = 2 * (u : ℝ) * (s : ℝ) :=
  min_eq_left (by nlinarith [s.2.1, s.2.2, u.2.1])

private lemma bentScaleRight_val_of_ge (s u : I) (hu : 1 / 2 ≤ (u : ℝ)) :
    (bentScaleRight s u : ℝ) = 2 * (1 - (u : ℝ)) * (s : ℝ) :=
  min_eq_left (by nlinarith [s.2.1, s.2.2, u.2.2])

/-- The properly embedded bent curve $[x, \eta] \cup [x, \xi]$ in $\overline{\mathbb{D}^2}$
oriented from `η` through `x` to `ξ`. -/
noncomputable def bentCurve (𝒞 : CurveSystem) (x : DiskPt) {η ξ : CirclePt} (h : η ≠ ξ) :
    ProperDiskCurve := by
  let c₁ := 𝒞.curveFrom x η
  let c₂ := 𝒞.curveFrom x ξ
  let s₁ := bentParam 𝒞 x η
  let s₂ := bentParam 𝒞 x ξ
  have hs₁_eq : c₁.toFun s₁ = x.1 := bentParam_spec 𝒞 x η
  have hs₂_eq : c₂.toFun s₂ = x.1 := bentParam_spec 𝒞 x ξ
  have hs₁_ioo : s₁ ∈ Ioo (0 : I) 1 := (c₁.toFun_mem_disk_iff s₁).mp (hs₁_eq ▸ x.2)
  have hs₂_ioo : s₂ ∈ Ioo (0 : I) 1 := (c₂.toFun_mem_disk_iff s₂).mp (hs₂_eq ▸ x.2)
  have hs₁_pos : (0 : ℝ) < s₁ := hs₁_ioo.1
  have hs₁_lt1 : (s₁ : ℝ) < 1 := hs₁_ioo.2
  have hs₂_pos : (0 : ℝ) < s₂ := hs₂_ioo.1
  have hs₂_lt1 : (s₂ : ℝ) < 1 := hs₂_ioo.2
  have hp₁_half : bentScaleLeft s₁ ⟨1 / 2, by norm_num, by norm_num⟩ = s₁ := Subtype.ext (by
    rw [bentScaleLeft_val_of_le _ _ le_rfl]; norm_num)
  have hp₂_half : bentScaleRight s₂ ⟨1 / 2, by norm_num, by norm_num⟩ = s₂ := Subtype.ext (by
    rw [bentScaleRight_val_of_ge _ _ le_rfl]; norm_num)
  have hcont₁ : Continuous (fun u : I ↦ c₁.toFun (bentScaleLeft s₁ u)) :=
    c₁.continuous_toFun.comp (Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val |>.mul continuous_const).min continuous_const)
      _)
  have hcont₂ : Continuous (fun u : I ↦ c₂.toFun (bentScaleRight s₂ u)) :=
    c₂.continuous_toFun.comp (Continuous.subtype_mk
      (((continuous_const.mul (continuous_const.sub continuous_subtype_val)).mul
        continuous_const).min continuous_const) _)
  let f : I → ℂ := fun u ↦
    if (u : ℝ) ≤ 1 / 2 then c₁.toFun (bentScaleLeft s₁ u) else c₂.toFun (bentScaleRight s₂ u)
  have hf_cont : Continuous f := by
    refine Continuous.if_le hcont₁ hcont₂ continuous_subtype_val continuous_const ?_
    intro u hu
    have hu' : u = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hu
    subst hu'
    rw [hp₁_half, hp₂_half, hs₁_eq, hs₂_eq]
  have hf_inj : Function.Injective f := by
    have hcross : ∀ u v : I, (u : ℝ) ≤ 1 / 2 → ¬ (v : ℝ) ≤ 1 / 2 →
        c₁.toFun (bentScaleLeft s₁ u) = c₂.toFun (bentScaleRight s₂ v) → False := by
      intro u v hu hv heq
      push Not at hv
      have hm₁ : c₁.toFun (bentScaleLeft s₁ u) ∈ 𝒞.closedRay x η :=
        ⟨bentScaleLeft s₁ u, ⟨unitInterval.nonneg _, by
          change (bentScaleLeft s₁ u : ℝ) ≤ (s₁ : ℝ)
          rw [bentScaleLeft_val_of_le s₁ u hu]; nlinarith [s₁.2.1]⟩, rfl⟩
      have hm₂ : c₁.toFun (bentScaleLeft s₁ u) ∈ 𝒞.closedRay x ξ :=
        ⟨bentScaleRight s₂ v, ⟨unitInterval.nonneg _, by
          change (bentScaleRight s₂ v : ℝ) ≤ (s₂ : ℝ)
          rw [bentScaleRight_val_of_ge s₂ v hv.le]; nlinarith [s₂.2.1]⟩, heq.symm⟩
      have hxeq : c₁.toFun (bentScaleLeft s₁ u) = x.1 :=
        mem_singleton_iff.mp (𝒞.closedRay_inter_closedRay_eq_singleton x h ▸ ⟨hm₁, hm₂⟩)
      have hp₂_eq : bentScaleRight s₂ v = s₂ :=
        c₂.injective_toFun (heq.symm.trans (hxeq.trans hs₂_eq.symm))
      have hval : 2 * (1 - (v : ℝ)) * (s₂ : ℝ) = (s₂ : ℝ) := by
        rw [← bentScaleRight_val_of_ge s₂ v hv.le, hp₂_eq]
      nlinarith
    intro u v huv
    dsimp only [f] at huv
    split_ifs at huv with hu hv hv
    · have hp : bentScaleLeft s₁ u = bentScaleLeft s₁ v := c₁.injective_toFun huv
      have hval : 2 * (u : ℝ) * (s₁ : ℝ) = 2 * (v : ℝ) * (s₁ : ℝ) := by
        rw [← bentScaleLeft_val_of_le s₁ u hu, ← bentScaleLeft_val_of_le s₁ v hv, hp]
      exact Subtype.ext (by nlinarith)
    · exact (hcross u v hu hv huv).elim
    · exact (hcross v u hv hu huv.symm).elim
    · push Not at hu hv
      have hp : bentScaleRight s₂ u = bentScaleRight s₂ v := c₂.injective_toFun huv
      have hval : 2 * (1 - (u : ℝ)) * (s₂ : ℝ) = 2 * (1 - (v : ℝ)) * (s₂ : ℝ) := by
        rw [← bentScaleRight_val_of_ge s₂ u hu.le, ← bentScaleRight_val_of_ge s₂ v hv.le, hp]
      exact Subtype.ext (by nlinarith)
  refine
    { toFun := f
      continuous_toFun := hf_cont
      injective_toFun := hf_inj
      start_mem_circle := by
        have h0 : bentScaleLeft s₁ 0 = 0 := Subtype.ext (by
          rw [bentScaleLeft_val_of_le s₁ 0 (by norm_num)]; norm_num)
        have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
        dsimp only [f]
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hle).elim), h0]
        exact c₁.start_mem_circle
      end_mem_circle := by
        have h1 : bentScaleRight s₂ 1 = 0 := Subtype.ext (by
          rw [bentScaleRight_val_of_ge s₂ 1 (by norm_num)]; norm_num)
        have hnot : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
        dsimp only [f]
        rw [ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim), h1]
        exact c₂.start_mem_circle
      interior_mem_disk := fun u hu0 hu1 ↦ by
        have hu0' : (0 : ℝ) < u := lt_of_le_of_ne u.2.1 (fun e ↦ hu0 (Subtype.ext e.symm))
        have hu1' : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun e ↦ hu1 (Subtype.ext e))
        dsimp only [f]
        split_ifs with hu
        · apply c₁.toFun_mem_disk_of_mem_Ioo
          change (0 : ℝ) < (bentScaleLeft s₁ u : ℝ) ∧ (bentScaleLeft s₁ u : ℝ) < 1
          rw [bentScaleLeft_val_of_le s₁ u hu]
          exact ⟨by nlinarith, by nlinarith⟩
        · push Not at hu
          apply c₂.toFun_mem_disk_of_mem_Ioo
          change (0 : ℝ) < (bentScaleRight s₂ u : ℝ) ∧ (bentScaleRight s₂ u : ℝ) < 1
          rw [bentScaleRight_val_of_ge s₂ u hu.le]
          exact ⟨by nlinarith, by nlinarith⟩ }

private lemma bentCurve_toFun (𝒞 : CurveSystem) (x : DiskPt) {η ξ : CirclePt} (h : η ≠ ξ)
    (u : I) :
    (𝒞.bentCurve x h).toFun u =
      if (u : ℝ) ≤ 1 / 2 then (𝒞.curveFrom x η).toFun (bentScaleLeft (bentParam 𝒞 x η) u)
      else (𝒞.curveFrom x ξ).toFun (bentScaleRight (bentParam 𝒞 x ξ) u) := rfl

@[simp]
theorem bentCurve_startPt (𝒞 : CurveSystem) (x : DiskPt) {η ξ : CirclePt} (h : η ≠ ξ) :
    (𝒞.bentCurve x h).startPt = η := by
  apply Subtype.ext
  rw [ProperDiskCurve.coe_startPt, bentCurve_toFun]
  have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
  rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hle).elim)]
  have h0 : bentScaleLeft (bentParam 𝒞 x η) 0 = 0 := Subtype.ext (by
    rw [bentScaleLeft_val_of_le _ _ hle]; norm_num)
  rw [h0, ← ProperDiskCurve.coe_startPt, curveFrom_startPt]

@[simp]
theorem bentCurve_endPt (𝒞 : CurveSystem) (x : DiskPt) {η ξ : CirclePt} (h : η ≠ ξ) :
    (𝒞.bentCurve x h).endPt = ξ := by
  apply Subtype.ext
  rw [ProperDiskCurve.coe_endPt, bentCurve_toFun]
  have hle : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
  rw [ite_eq_right_iff.mpr (fun hp ↦ (hle hp).elim)]
  have h1 : bentScaleRight (bentParam 𝒞 x ξ) 1 = 0 := Subtype.ext (by
    rw [bentScaleRight_val_of_ge _ _ (by norm_num)]; norm_num)
  rw [h1, ← ProperDiskCurve.coe_startPt, curveFrom_startPt]

theorem bentCurve_image (𝒞 : CurveSystem) (x : DiskPt) {η ξ : CirclePt} (h : η ≠ ξ) :
    (𝒞.bentCurve x h).image = 𝒞.closedRay x η ∪ 𝒞.closedRay x ξ := by
  let s₁ := bentParam 𝒞 x η
  let s₂ := bentParam 𝒞 x ξ
  have hs₁_ioo : s₁ ∈ Ioo (0 : I) 1 :=
    ((𝒞.curveFrom x η).toFun_mem_disk_iff s₁).mp ((bentParam_spec 𝒞 x η).symm ▸ x.2)
  have hs₂_ioo : s₂ ∈ Ioo (0 : I) 1 :=
    ((𝒞.curveFrom x ξ).toFun_mem_disk_iff s₂).mp ((bentParam_spec 𝒞 x ξ).symm ▸ x.2)
  ext z
  simp only [ProperDiskCurve.image_def, mem_range, mem_union]
  constructor
  · rintro ⟨u, rfl⟩
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · left
      rw [bentCurve_toFun, ite_eq_left_iff.mpr (fun hn ↦ (hn hu).elim)]
      refine ⟨bentScaleLeft s₁ u, ⟨unitInterval.nonneg _, ?_⟩, rfl⟩
      change (bentScaleLeft s₁ u : ℝ) ≤ (s₁ : ℝ)
      rw [bentScaleLeft_val_of_le s₁ u hu]
      nlinarith [s₁.2.1]
    · right
      rw [bentCurve_toFun, ite_eq_right_iff.mpr (fun hp ↦ (hu hp).elim)]
      push Not at hu
      refine ⟨bentScaleRight s₂ u, ⟨unitInterval.nonneg _, ?_⟩, rfl⟩
      change (bentScaleRight s₂ u : ℝ) ≤ (s₂ : ℝ)
      rw [bentScaleRight_val_of_ge s₂ u hu.le]
      nlinarith [s₂.2.1]
  · rintro (⟨t, ⟨ht0, hts⟩, rfl⟩ | ⟨t, ⟨ht0, hts⟩, rfl⟩)
    · have hs₁_pos : (0 : ℝ) < s₁ := hs₁_ioo.1
      have hu_le : (t : ℝ) / (2 * (s₁ : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        change (t : ℝ) ≤ (s₁ : ℝ) at hts; linarith
      let u : I := ⟨(t : ℝ) / (2 * (s₁ : ℝ)), div_nonneg t.2.1 (by positivity),
        le_trans hu_le (by norm_num)⟩
      refine ⟨u, ?_⟩
      rw [bentCurve_toFun, ite_eq_left_iff.mpr (fun hn ↦ (hn hu_le).elim)]
      congr 1; apply Subtype.ext
      rw [bentScaleLeft_val_of_le s₁ u hu_le]
      change 2 * ((t : ℝ) / (2 * (s₁ : ℝ))) * (s₁ : ℝ) = (t : ℝ)
      field_simp [hs₁_pos.ne']
    · have hs₂_pos : (0 : ℝ) < s₂ := hs₂_ioo.1
      by_cases hteq : t = s₂
      · subst hteq
        let u : I := ⟨1 / 2, by norm_num, by norm_num⟩
        refine ⟨u, ?_⟩
        rw [bentCurve_toFun, ite_eq_left_iff.mpr (fun hn ↦ (hn le_rfl).elim)]
        have h1 : bentScaleLeft s₁ u = s₁ := Subtype.ext (by
          rw [bentScaleLeft_val_of_le s₁ u le_rfl]; norm_num)
        rw [h1, bentParam_spec 𝒞 x η, bentParam_spec 𝒞 x ξ]
      · have hlt : (t : ℝ) < (s₂ : ℝ) := lt_of_le_of_ne hts (fun e ↦ hteq (Subtype.ext e))
        have hu_gt : (1 / 2 : ℝ) < 1 - (t : ℝ) / (2 * (s₂ : ℝ)) := by
          have : (t : ℝ) / (2 * (s₂ : ℝ)) < 1 / 2 := by
            rw [div_lt_iff₀ (by positivity)]; linarith
          linarith
        let u : I := ⟨1 - (t : ℝ) / (2 * (s₂ : ℝ)), by linarith,
          sub_le_self 1 (div_nonneg t.2.1 (by positivity))⟩
        refine ⟨u, ?_⟩
        rw [bentCurve_toFun, ite_eq_right_iff.mpr (fun hp ↦ (not_le.mpr hu_gt hp).elim)]
        congr 1; apply Subtype.ext
        rw [bentScaleRight_val_of_ge s₂ u hu_gt.le]
        change 2 * (1 - (1 - (t : ℝ) / (2 * (s₂ : ℝ)))) * (s₂ : ℝ) = (t : ℝ)
        field_simp [hs₂_pos.ne']; ring

end CurveSystem

end Papers.arxiv_2311_05968
