module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import PaperLib.Geometry.Metric.ReshetnyakGluing.Gluing
public import PaperLib.Geometry.Metric.MedianCubeCompletion.CubeCompletion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Stick-Figure Hadamard Space Construction (`fig:stickfig`)

Formalization of the ambient subsets, one-point glued model `GluedStick` built via canonical
`Metric.MetricGlue` and Reshetnyak gluing (`Metric.MetricGlue.isCATZeroSpace`), plane subset
`StickPoint`, and coordinate map `gluedToStick` for the stick-figure Hadamard space
$Q_{\mathrm{stick}} \subset \mathbb{R}^2$ from Figure `fig:stickfig`
(`sec_varineq_hadamard_median.tex:362-506`) of Christof Schötz, *Variance Inequalities for
Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v4`.
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib
open scoped Topology ENNReal InnerProductSpace PaperLib.Metric

namespace Papers.arxiv_2310_13668

noncomputable section

section StickFigureSpace

/-- Ambient Euclidean plane $\mathbb{R}^2$. -/
abbrev StickE2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct `(x, y) : ℝ²`. -/
def mkStickE2 (x y : ℝ) : StickE2 := WithLp.toLp 2 ![x, y]

@[simp] lemma mkStickE2_apply_0 (x y : ℝ) : mkStickE2 x y 0 = x := rfl

@[simp] lemma mkStickE2_apply_1 (x y : ℝ) : mkStickE2 x y 1 = y := rfl

lemma mkStickE2_norm_sq (x y : ℝ) : ‖mkStickE2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two]

lemma mkStickE2_dist_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkStickE2 x₁ y₁) (mkStickE2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]; norm_num [Fin.sum_univ_two, Real.dist_eq]

lemma stickE2_eq_of_coords {p : StickE2} {a b : ℝ} (h0 : p 0 = a) (h1 : p 1 = b) :
    p = mkStickE2 a b := by
  ext i; fin_cases i <;> [exact h0; exact h1]

/-- Head closed disk $D = \overline{B}((0, 0), 1/2) \subset \mathbb{R}^2$. -/
def stickHeadSet : Set StickE2 := Metric.closedBall (0 : StickE2) (1 / 2)

lemma stickHeadSet_def : stickHeadSet = Metric.closedBall (0 : StickE2) (1 / 2) := rfl

/-- Torso segment $[(0, -5/2), (0, -1/2)] \subset \mathbb{R}^2$. -/
def stickTorsoSet : Set StickE2 := {p : StickE2 | p 0 = 0 ∧ p 1 ∈ Icc (-5 / 2 : ℝ) (-1 / 2)}

lemma stickTorsoSet_def :
    stickTorsoSet = {p : StickE2 | p 0 = 0 ∧ p 1 ∈ Icc (-5 / 2 : ℝ) (-1 / 2)} := rfl

/-- Left arm segment $[(-1/2, -1), (0, -1)] \subset \mathbb{R}^2$. -/
def stickLeftArmSet : Set StickE2 := {p : StickE2 | p 1 = -1 ∧ p 0 ∈ Icc (-1 / 2 : ℝ) 0}

lemma stickLeftArmSet_def :
    stickLeftArmSet = {p : StickE2 | p 1 = -1 ∧ p 0 ∈ Icc (-1 / 2 : ℝ) 0} := rfl

/-- Right arm segment $[(0, -1), (1/2, -1)] \subset \mathbb{R}^2$. -/
def stickRightArmSet : Set StickE2 := {p : StickE2 | p 1 = -1 ∧ p 0 ∈ Icc (0 : ℝ) (1 / 2)}

lemma stickRightArmSet_def :
    stickRightArmSet = {p : StickE2 | p 1 = -1 ∧ p 0 ∈ Icc (0 : ℝ) (1 / 2)} := rfl

/-- Left leg segment $[(0, -5/2), (-1/2, -4)] \subset \mathbb{R}^2$. -/
def stickLeftLegSet : Set StickE2 :=
  {p : StickE2 | ∃ t ∈ Icc (0 : ℝ) (1 / 2), p 0 = -t ∧ p 1 = -5 / 2 - 3 * t}

lemma stickLeftLegSet_def :
    stickLeftLegSet =
      {p : StickE2 | ∃ t ∈ Icc (0 : ℝ) (1 / 2), p 0 = -t ∧ p 1 = -5 / 2 - 3 * t} := rfl

/-- Right leg segment $[(0, -5/2), (1/2, -4)] \subset \mathbb{R}^2$. -/
def stickRightLegSet : Set StickE2 :=
  {p : StickE2 | ∃ t ∈ Icc (0 : ℝ) (1 / 2), p 0 = t ∧ p 1 = -5 / 2 - 3 * t}

lemma stickRightLegSet_def :
    stickRightLegSet =
      {p : StickE2 | ∃ t ∈ Icc (0 : ℝ) (1 / 2), p 0 = t ∧ p 1 = -5 / 2 - 3 * t} := rfl

/-- Plane subset $Q_{\mathrm{stick}} \subset \mathbb{R}^2$ from `fig:stickfig`. -/
def stickFigureSet : Set StickE2 :=
  stickHeadSet ∪ stickTorsoSet ∪ stickLeftArmSet ∪ stickRightArmSet ∪
    stickLeftLegSet ∪ stickRightLegSet

/-- Length $\sqrt{10}/2$ of each leg of $Q_{\mathrm{stick}}$. -/
def stickLegLen : ℝ := Real.sqrt 10 / 2

lemma stickLegLen_def : stickLegLen = Real.sqrt 10 / 2 := rfl

lemma stickLegLen_pos : 0 < stickLegLen := by
  rw [stickLegLen_def]; positivity

/-- Closed disk carrier for the head of $Q_{\mathrm{stick}}$. -/
abbrev HeadDisk : Type := {p : StickE2 // p ∈ stickHeadSet}

/-- Closed interval carrier `[0, L]` for a stick-figure segment. -/
abbrev Seg (L : ℝ) : Type := {t : ℝ // t ∈ Icc (0 : ℝ) L}

/-- Singleton seam `[0, 0] ⊂ ℝ` used for one-point `Metric.MetricGlue`. -/
abbrev PointSeam : Type := {t : ℝ // t ∈ Icc (0 : ℝ) 0}

/-- Constant embedding of the singleton seam `PointSeam` at a point `p : X`. -/
def ptEmb {X : Type*} (p : X) : PointSeam → X := fun _ ↦ p

/-- The singleton seam embedding `ptEmb p` is an isometry. -/
lemma isometry_ptEmb {X : Type*} [PseudoMetricSpace X] (p : X) : Isometry (ptEmb p) :=
  Isometry.of_dist_eq fun a b ↦ by
    have ha : a.1 = 0 := le_antisymm a.2.2 a.2.1
    have hb : b.1 = 0 := le_antisymm b.2.2 b.2.1
    simp [ptEmb, Subtype.dist_eq, ha, hb]

/-- The singleton range `Set.range (ptEmb p)` is geodesically convex. -/
lemma isGeodesicallyConvex_range_ptEmb {X : Type*} [MetricSpace X] (p : X) :
    Metric.IsGeodesicallyConvex (Set.range (ptEmb p)) := by
  rw [Metric.isGeodesicallyConvex_iff]
  intro γ x y hγ ⟨a, ha⟩ ⟨b, hb⟩ t ht
  refine ⟨⟨0, left_mem_Icc.2 le_rfl⟩, ?_⟩
  subst ha; subst hb
  have hd := hγ.dist_source_apply ht
  have h0 : dist (ptEmb p a) (ptEmb p b) = 0 := by simp [ptEmb]
  rw [h0, mul_zero] at hd
  dsimp [ptEmb] at hd ⊢
  exact dist_eq_zero.1 hd

/-- Canonical one-point metric gluing of `(X₁, p₁)` and `(X₂, p₂)` via `Metric.MetricGlue`. -/
abbrev OnePointGlue {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    (p₁ : X₁) (p₂ : X₂) : Type _ :=
  Metric.MetricGlue (isometry_ptEmb p₁) (isometry_ptEmb p₂)

/-- Canonical base point `0` in `PointSeam`. -/
private def ptSeam0 : PointSeam := ⟨0, left_mem_Icc.2 le_rfl⟩

/-- Left inclusion into a one-point `Metric.MetricGlue`. -/
def ptGlueInl {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {p₁ : X₁} {p₂ : X₂} (x : X₁) : OnePointGlue p₁ p₂ :=
  Metric.MetricGlue.inl (isometry_ptEmb p₁) (isometry_ptEmb p₂) x

/-- Right inclusion into a one-point `Metric.MetricGlue`. -/
def ptGlueInr {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {p₁ : X₁} {p₂ : X₂} (y : X₂) : OnePointGlue p₁ p₂ :=
  Metric.MetricGlue.inr (isometry_ptEmb p₁) (isometry_ptEmb p₂) y

lemma ptGlueInl_def {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {p₁ : X₁} {p₂ : X₂} (x : X₁) :
    (ptGlueInl x : OnePointGlue p₁ p₂) =
      Metric.MetricGlue.inl (isometry_ptEmb p₁) (isometry_ptEmb p₂) x := rfl

lemma ptGlueInr_def {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {p₁ : X₁} {p₂ : X₂} (y : X₂) :
    (ptGlueInr y : OnePointGlue p₁ p₂) =
      Metric.MetricGlue.inr (isometry_ptEmb p₁) (isometry_ptEmb p₂) y := rfl

lemma ptGlueInr_base {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {p₁ : X₁} {p₂ : X₂} :
    (ptGlueInr p₂ : OnePointGlue p₁ p₂) = ptGlueInl p₁ :=
  (Metric.MetricGlue.inl_map_eq_inr_map (isometry_ptEmb p₁) (isometry_ptEmb p₂) ptSeam0).symm

@[simp] lemma dist_ptGlueInl_inl {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {p₁ : X₁} {p₂ : X₂} (x₁ y₁ : X₁) :
    dist (ptGlueInl x₁ : OnePointGlue p₁ p₂) (ptGlueInl y₁) = dist x₁ y₁ :=
  Metric.MetricGlue.dist_inl_inl (isometry_ptEmb p₁) (isometry_ptEmb p₂) x₁ y₁

@[simp] lemma dist_ptGlueInr_inr {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {p₁ : X₁} {p₂ : X₂} (x₂ y₂ : X₂) :
    dist (ptGlueInr x₂ : OnePointGlue p₁ p₂) (ptGlueInr y₂) = dist x₂ y₂ :=
  Metric.MetricGlue.dist_inr_inr (isometry_ptEmb p₁) (isometry_ptEmb p₂) x₂ y₂

@[simp] lemma dist_ptGlueInl_inr {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {p₁ : X₁} {p₂ : X₂} (x₁ : X₁) (y₂ : X₂) :
    dist (ptGlueInl x₁ : OnePointGlue p₁ p₂) (ptGlueInr y₂) = dist x₁ p₁ + dist p₂ y₂ := by
  rw [ptGlueInl_def, ptGlueInr_def, Metric.MetricGlue.dist_inl_inr]
  exact le_antisymm
    (Metric.MetricGlue.seamDist_le (i₁ := ptEmb p₁) (i₂ := ptEmb p₂) x₁ y₂ ptSeam0)
    (Metric.MetricGlue.le_seamDist fun _ ↦ le_rfl)

@[simp] lemma dist_ptGlueInr_inl {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {p₁ : X₁} {p₂ : X₂} (x₂ : X₂) (y₁ : X₁) :
    dist (ptGlueInr x₂ : OnePointGlue p₁ p₂) (ptGlueInl y₁) = dist x₂ p₂ + dist p₁ y₁ := by
  rw [dist_comm, dist_ptGlueInl_inr, dist_comm p₁ y₁, dist_comm p₂ x₂, add_comm]

/-- Neck attachment point `(0, -1/2)` in `HeadDisk`. -/
def neckH : HeadDisk := ⟨mkStickE2 0 (-1 / 2), by
  rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖mkStickE2 0 (-1 / 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [mkStickE2_norm_sq]; norm_num
  nlinarith [norm_nonneg (mkStickE2 0 (-1 / 2))]⟩

lemma neckH_val : neckH.1 = mkStickE2 0 (-1 / 2) := rfl

/-- Left endpoint `0` of `Seg L`. -/
def seg0 (L : ℝ) (hL : 0 ≤ L) : Seg L := ⟨0, left_mem_Icc.2 hL⟩

/-- Right endpoint `L` of `Seg L`. -/
def segEnd (L : ℝ) (hL : 0 ≤ L) : Seg L := ⟨L, right_mem_Icc.2 hL⟩

lemma seg0_val (L : ℝ) (hL : 0 ≤ L) : (seg0 L hL).1 = 0 := rfl

lemma segEnd_val (L : ℝ) (hL : 0 ≤ L) : (segEnd L hL).1 = L := rfl

/-- Canonical left endpoint `0` of `Seg (1 / 2)`. -/
def seg0Half : Seg (1 / 2) := seg0 (1 / 2) (by norm_num)

/-- Canonical right endpoint `1 / 2` of `Seg (1 / 2)`. -/
def segEndHalf : Seg (1 / 2) := segEnd (1 / 2) (by norm_num)

/-- Canonical left endpoint `0` of `Seg (3 / 2)`. -/
def seg0ThreeHalf : Seg (3 / 2) := seg0 (3 / 2) (by norm_num)

/-- Canonical right endpoint `3 / 2` of `Seg (3 / 2)`. -/
def segEndThreeHalf : Seg (3 / 2) := segEnd (3 / 2) (by norm_num)

/-- Canonical left endpoint `0` of `Seg stickLegLen`. -/
def seg0Leg : Seg stickLegLen := seg0 stickLegLen stickLegLen_pos.le

/-- Glued pair of arms meeting at the arm junction. -/
abbrev StickArms : Type := OnePointGlue seg0Half seg0Half

/-- Arm junction point in `StickArms`. -/
def armBase : StickArms := ptGlueInl seg0Half

/-- Glued pair of legs meeting at the hip. -/
abbrev StickLegs : Type := OnePointGlue seg0Leg seg0Leg

/-- Hip attachment point in `StickLegs`. -/
def hipBase : StickLegs := ptGlueInl seg0Leg

/-- Glued lower torso and legs. -/
abbrev StickLowerBody : Type := OnePointGlue segEndThreeHalf hipBase

/-- Glued arms and lower body. -/
abbrev StickBodyAndLimbs : Type :=
  OnePointGlue (X₁ := StickArms) (X₂ := StickLowerBody)
    armBase (ptGlueInl seg0ThreeHalf)

/-- Glued upper torso, arms, and lower body. -/
abbrev StickTree : Type :=
  OnePointGlue (X₁ := Seg (1 / 2)) (X₂ := StickBodyAndLimbs)
    segEndHalf (ptGlueInl armBase)

/-- Full one-point glued model of $Q_{\mathrm{stick}}$ via `Metric.MetricGlue`. -/
abbrev GluedStick : Type :=
  OnePointGlue (X₁ := HeadDisk) (X₂ := StickTree)
    neckH (ptGlueInl seg0Half)

/-- `HeadDisk` is compact as the closed Euclidean ball of radius `1/2`. -/
private lemma compactSpace_headDisk : CompactSpace HeadDisk := by
  change CompactSpace {p : StickE2 // p ∈ Metric.closedBall (0 : StickE2) (1 / 2)}
  exact isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : StickE2) (1 / 2))

/-- `HeadDisk` is $\mathrm{CAT}(0)$ as a closed Euclidean ball. -/
private lemma isCATZeroSpace_headDisk : TauCeti.IsCATZeroSpace HeadDisk := by
  change TauCeti.IsCATZeroSpace {p : StickE2 // p ∈ Metric.closedBall (0 : StickE2) (1 / 2)}
  exact PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex
    (Metric.isGeodesicallyConvex_closedBall (0 : StickE2) (1 / 2))

/-- Reshetnyak gluing helper for one-point `OnePointGlue`. -/
private lemma isCATZeroSpace_onePointGlue {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    [TauCeti.IsCATZeroSpace X₁] [TauCeti.IsCATZeroSpace X₂] (p₁ : X₁) (p₂ : X₂) :
    TauCeti.IsCATZeroSpace (OnePointGlue p₁ p₂) :=
  Metric.MetricGlue.isCATZeroSpace (isometry_ptEmb p₁) (isometry_ptEmb p₂)
    (isGeodesicallyConvex_range_ptEmb p₁) (isGeodesicallyConvex_range_ptEmb p₂)

/-- Compactness of `GluedStick` from compactness of the closed head disk and closed intervals. -/
theorem compactSpace_gluedStick : CompactSpace GluedStick := by
  let _ : CompactSpace HeadDisk := compactSpace_headDisk
  let _ : CompactSpace StickArms := Metric.MetricGlue.compactSpace _ _
  let _ : CompactSpace StickLegs := Metric.MetricGlue.compactSpace _ _
  let _ : CompactSpace StickLowerBody := Metric.MetricGlue.compactSpace _ _
  let _ : CompactSpace StickBodyAndLimbs := Metric.MetricGlue.compactSpace _ _
  let _ : CompactSpace StickTree := Metric.MetricGlue.compactSpace _ _
  exact Metric.MetricGlue.compactSpace _ _

/-- Completeness of `GluedStick`. -/
theorem completeSpace_gluedStick : CompleteSpace GluedStick :=
  let _ : CompactSpace GluedStick := compactSpace_gluedStick
  inferInstance

/-- `GluedStick` is $\mathrm{CAT}(0)$ by Reshetnyak's gluing theorem. -/
theorem isCATZeroSpace_gluedStick : TauCeti.IsCATZeroSpace GluedStick := by
  let _ : TauCeti.IsCATZeroSpace HeadDisk := isCATZeroSpace_headDisk
  let _ : TauCeti.IsCATZeroSpace StickArms := isCATZeroSpace_onePointGlue _ _
  let _ : TauCeti.IsCATZeroSpace StickLegs := isCATZeroSpace_onePointGlue _ _
  let _ : TauCeti.IsCATZeroSpace StickLowerBody := isCATZeroSpace_onePointGlue _ _
  let _ : TauCeti.IsCATZeroSpace StickBodyAndLimbs := isCATZeroSpace_onePointGlue _ _
  let _ : TauCeti.IsCATZeroSpace StickTree := isCATZeroSpace_onePointGlue _ _
  exact isCATZeroSpace_onePointGlue _ _

/-- `GluedStick` satisfies the Hadamard CN condition `IsHadamardCN`. -/
theorem isHadamardCN_gluedStick : IsHadamardCN GluedStick :=
  (isHadamardCN_iff_nonempty_isCATZeroSpace).2
    ⟨completeSpace_gluedStick, ⟨isCATZeroSpace_gluedStick⟩⟩

/-- Inclusion of `HeadDisk` into `GluedStick`. -/
def gHead (p : HeadDisk) : GluedStick := ptGlueInl p

/-- Inclusion of upper torso `[0, 1/2]` into `GluedStick`. -/
def gUpperTorso (s : Seg (1 / 2)) : GluedStick :=
  ptGlueInr (ptGlueInl s : StickTree)

/-- Arm junction point in `GluedStick`. -/
def gArmJoint : GluedStick := gUpperTorso (segEnd (1 / 2) (by norm_num))

/-- Inclusion of lower torso `[0, 3/2]` into `GluedStick`. -/
def gLowerTorso (s : Seg (3 / 2)) : GluedStick :=
  ptGlueInr (ptGlueInr (ptGlueInr
    (ptGlueInl s : StickLowerBody) : StickBodyAndLimbs) : StickTree)

/-- Hip attachment point in `GluedStick`. -/
def gHip : GluedStick := gLowerTorso (segEnd (3 / 2) (by norm_num))

/-- Inclusion of left arm `[0, 1/2]` into `GluedStick`. -/
def gLeftArm (s : Seg (1 / 2)) : GluedStick :=
  ptGlueInr (ptGlueInr (ptGlueInl
    (ptGlueInl s : StickArms) : StickBodyAndLimbs) : StickTree)

/-- Inclusion of right arm `[0, 1/2]` into `GluedStick`. -/
def gRightArm (s : Seg (1 / 2)) : GluedStick :=
  ptGlueInr (ptGlueInr (ptGlueInl
    (ptGlueInr s : StickArms) : StickBodyAndLimbs) : StickTree)

/-- Inclusion of left leg `[0, stickLegLen]` into `GluedStick`. -/
def gLeftLeg (s : Seg stickLegLen) : GluedStick :=
  ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInr
    (ptGlueInl s : StickLegs) : StickLowerBody) : StickBodyAndLimbs) : StickTree)

/-- Inclusion of right leg `[0, stickLegLen]` into `GluedStick`. -/
def gRightLeg (s : Seg stickLegLen) : GluedStick :=
  ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInr
    (ptGlueInr s : StickLegs) : StickLowerBody) : StickBodyAndLimbs) : StickTree)

lemma gHead_def (p : HeadDisk) : gHead p = ptGlueInl p := rfl

lemma gUpperTorso_def (s : Seg (1 / 2)) :
    gUpperTorso s = ptGlueInr (ptGlueInl s : StickTree) := rfl

lemma gArmJoint_def : gArmJoint = gUpperTorso (segEnd (1 / 2) (by norm_num)) := rfl

lemma gLowerTorso_def (s : Seg (3 / 2)) :
    gLowerTorso s = ptGlueInr (ptGlueInr (ptGlueInr
      (ptGlueInl s : StickLowerBody) : StickBodyAndLimbs) : StickTree) := rfl

lemma gHip_def : gHip = gLowerTorso (segEnd (3 / 2) (by norm_num)) := rfl

lemma gLeftArm_def (s : Seg (1 / 2)) :
    gLeftArm s = ptGlueInr (ptGlueInr (ptGlueInl
      (ptGlueInl s : StickArms) : StickBodyAndLimbs) : StickTree) := rfl

lemma gRightArm_def (s : Seg (1 / 2)) :
    gRightArm s = ptGlueInr (ptGlueInr (ptGlueInl
      (ptGlueInr s : StickArms) : StickBodyAndLimbs) : StickTree) := rfl

lemma gLeftLeg_def (s : Seg stickLegLen) :
    gLeftLeg s = ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInr
      (ptGlueInl s : StickLegs) : StickLowerBody) : StickBodyAndLimbs) : StickTree) := rfl

lemma gRightLeg_def (s : Seg stickLegLen) :
    gRightLeg s = ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInr
      (ptGlueInr s : StickLegs) : StickLowerBody) : StickBodyAndLimbs) : StickTree) := rfl

lemma gUpperTorso_zero : gUpperTorso seg0Half = gHead neckH :=
  ptGlueInr_base

lemma gLowerTorso_zero : gLowerTorso seg0ThreeHalf = gArmJoint := by
  change ptGlueInr (ptGlueInr (ptGlueInr
    (ptGlueInl seg0ThreeHalf : StickLowerBody) : StickBodyAndLimbs) :
    StickTree) = gUpperTorso segEndHalf
  rw [ptGlueInr_base, ptGlueInr_base]; rfl

lemma gLeftArm_zero : gLeftArm seg0Half = gArmJoint := by
  change ptGlueInr (ptGlueInr (ptGlueInl armBase : StickBodyAndLimbs) :
    StickTree) = gUpperTorso segEndHalf
  rw [ptGlueInr_base]; rfl

lemma gRightArm_zero : gRightArm seg0Half = gArmJoint := by
  have h1 : (ptGlueInr seg0Half : StickArms) = armBase := ptGlueInr_base
  change ptGlueInr (ptGlueInr (ptGlueInl
    (ptGlueInr seg0Half : StickArms) : StickBodyAndLimbs) : StickTree) = gArmJoint
  rw [h1]; exact gLeftArm_zero

lemma gLeftLeg_zero : gLeftLeg seg0Leg = gHip := by
  change ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInr hipBase :
    StickLowerBody) : StickBodyAndLimbs) : StickTree) = gLowerTorso segEndThreeHalf
  rw [ptGlueInr_base]; rfl

lemma gRightLeg_zero : gRightLeg seg0Leg = gHip := by
  have h1 : (ptGlueInr seg0Leg : StickLegs) = hipBase := ptGlueInr_base
  change ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInr
    (ptGlueInr seg0Leg : StickLegs) : StickLowerBody) : StickBodyAndLimbs) :
    StickTree) = gHip
  rw [h1]; exact gLeftLeg_zero

/-- Points of the stick-figure Hadamard space $Q_{\mathrm{stick}} \subset \mathbb{R}^2$. -/
structure StickPoint where
  /-- Ambient coordinates in $\mathbb{R}^2$. -/
  val : StickE2
  /-- Membership in `stickFigureSet`. -/
  mem : val ∈ stickFigureSet

@[ext] lemma StickPoint.ext {a b : StickPoint} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- Map `StickLegs` into `StickE2`. -/
def legsToStickE2 (z : StickLegs) : StickE2 :=
  Metric.MetricGlue.lift (isometry_ptEmb seg0Leg) (isometry_ptEmb seg0Leg)
    (fun s ↦ mkStickE2 (-(s.1 / Real.sqrt 10)) (-5 / 2 - 3 * (s.1 / Real.sqrt 10)))
    (fun s ↦ mkStickE2 (s.1 / Real.sqrt 10) (-5 / 2 - 3 * (s.1 / Real.sqrt 10)))
    (fun _ ↦ by simp [ptEmb, seg0Leg, seg0]) z

lemma legsToStickE2_inl (s : Seg stickLegLen) :
    legsToStickE2 (ptGlueInl s) =
      mkStickE2 (-(s.1 / Real.sqrt 10)) (-5 / 2 - 3 * (s.1 / Real.sqrt 10)) := by
  rw [legsToStickE2, ptGlueInl_def, Metric.MetricGlue.lift_inl]

lemma legsToStickE2_inr (s : Seg stickLegLen) :
    legsToStickE2 (ptGlueInr s) =
      mkStickE2 (s.1 / Real.sqrt 10) (-5 / 2 - 3 * (s.1 / Real.sqrt 10)) := by
  rw [legsToStickE2, ptGlueInr_def, Metric.MetricGlue.lift_inr]

/-- Map `StickLowerBody` into `StickE2`. -/
def lowerBodyToStickE2 (z : StickLowerBody) : StickE2 :=
  Metric.MetricGlue.lift (isometry_ptEmb segEndThreeHalf) (isometry_ptEmb hipBase)
    (fun s ↦ mkStickE2 0 (-1 - s.1)) legsToStickE2
    (fun _ ↦ by
      change mkStickE2 0 (-1 - segEndThreeHalf.1) = legsToStickE2 (ptGlueInl seg0Leg)
      rw [legsToStickE2_inl]; simp [segEndThreeHalf, segEnd, seg0Leg, seg0]; norm_num) z

lemma lowerBodyToStickE2_inl (s : Seg (3 / 2)) :
    lowerBodyToStickE2 (ptGlueInl s) = mkStickE2 0 (-1 - s.1) := by
  rw [lowerBodyToStickE2, ptGlueInl_def, Metric.MetricGlue.lift_inl]

lemma lowerBodyToStickE2_inr (z : StickLegs) :
    lowerBodyToStickE2 (ptGlueInr z) = legsToStickE2 z := by
  rw [lowerBodyToStickE2, ptGlueInr_def, Metric.MetricGlue.lift_inr]

/-- Map `StickArms` into `StickE2`. -/
def armsToStickE2 (z : StickArms) : StickE2 :=
  Metric.MetricGlue.lift (isometry_ptEmb seg0Half) (isometry_ptEmb seg0Half)
    (fun s ↦ mkStickE2 (-s.1) (-1)) (fun s ↦ mkStickE2 s.1 (-1))
    (fun _ ↦ by simp [ptEmb, seg0Half, seg0]) z

lemma armsToStickE2_inl (s : Seg (1 / 2)) :
    armsToStickE2 (ptGlueInl s) = mkStickE2 (-s.1) (-1) := by
  rw [armsToStickE2, ptGlueInl_def, Metric.MetricGlue.lift_inl]

lemma armsToStickE2_inr (s : Seg (1 / 2)) :
    armsToStickE2 (ptGlueInr s) = mkStickE2 s.1 (-1) := by
  rw [armsToStickE2, ptGlueInr_def, Metric.MetricGlue.lift_inr]

/-- Map `StickBodyAndLimbs` into `StickE2`. -/
def bodyAndLimbsToStickE2 (z : StickBodyAndLimbs) : StickE2 :=
  Metric.MetricGlue.lift (isometry_ptEmb armBase) (isometry_ptEmb (ptGlueInl seg0ThreeHalf))
    armsToStickE2 lowerBodyToStickE2
    (fun _ ↦ by
      change armsToStickE2 (ptGlueInl seg0Half) = lowerBodyToStickE2 (ptGlueInl seg0ThreeHalf)
      rw [armsToStickE2_inl, lowerBodyToStickE2_inl]; simp [seg0Half, seg0ThreeHalf, seg0]) z

lemma bodyAndLimbsToStickE2_inl (z : StickArms) :
    bodyAndLimbsToStickE2 (ptGlueInl z) = armsToStickE2 z := by
  rw [bodyAndLimbsToStickE2]
  exact Metric.MetricGlue.lift_inl _ _ _ _ _ z

lemma bodyAndLimbsToStickE2_inr (z : StickLowerBody) :
    bodyAndLimbsToStickE2 (ptGlueInr z) = lowerBodyToStickE2 z := by
  rw [bodyAndLimbsToStickE2]
  exact Metric.MetricGlue.lift_inr _ _ _ _ _ z

/-- Map `StickTree` into `StickE2`. -/
def treeToStickE2 (z : StickTree) : StickE2 :=
  Metric.MetricGlue.lift (isometry_ptEmb segEndHalf) (isometry_ptEmb (ptGlueInl armBase))
    (fun s ↦ mkStickE2 0 (-1 / 2 - s.1)) bodyAndLimbsToStickE2
    (fun _ ↦ by
      change mkStickE2 0 (-1 / 2 - segEndHalf.1) = bodyAndLimbsToStickE2 (ptGlueInl armBase)
      rw [bodyAndLimbsToStickE2_inl]; change _ = armsToStickE2 (ptGlueInl seg0Half)
      rw [armsToStickE2_inl]; simp [segEndHalf, segEnd, seg0Half, seg0]; norm_num) z

lemma treeToStickE2_inl (s : Seg (1 / 2)) :
    treeToStickE2 (ptGlueInl s) = mkStickE2 0 (-1 / 2 - s.1) := by
  rw [treeToStickE2]
  exact Metric.MetricGlue.lift_inl _ _ _ _ _ s

lemma treeToStickE2_inr (z : StickBodyAndLimbs) :
    treeToStickE2 (ptGlueInr z) = bodyAndLimbsToStickE2 z := by
  rw [treeToStickE2]
  exact Metric.MetricGlue.lift_inr _ _ _ _ _ z

/-- Plane coordinates of a point in `GluedStick`. -/
def gluedToStickE2 (z : GluedStick) : StickE2 :=
  Metric.MetricGlue.lift (isometry_ptEmb neckH) (isometry_ptEmb (ptGlueInl seg0Half))
    Subtype.val treeToStickE2
    (fun _ ↦ by
      change neckH.1 = treeToStickE2 (ptGlueInl seg0Half)
      rw [treeToStickE2_inl, neckH_val]; simp [seg0Half, seg0]) z

lemma gluedToStickE2_inl (p : HeadDisk) : gluedToStickE2 (ptGlueInl p) = p.1 := by
  rw [gluedToStickE2]
  exact Metric.MetricGlue.lift_inl _ _ _ _ _ p

lemma gluedToStickE2_inr (z : StickTree) :
    gluedToStickE2 (ptGlueInr z) = treeToStickE2 z := by
  rw [gluedToStickE2]
  exact Metric.MetricGlue.lift_inr _ _ _ _ _ z

/-- Proof that `gluedToStickE2 z` lies in `stickFigureSet`. -/
lemma gluedToStickE2_mem (z : GluedStick) : gluedToStickE2 z ∈ stickFigureSet := by
  have hmem_leg : ∀ s : Seg stickLegLen, s.1 / Real.sqrt 10 ∈ Icc (0 : ℝ) (1 / 2) := fun s ↦ by
    have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    refine ⟨div_nonneg s.2.1 hsq10.le, (div_le_iff₀ hsq10).2 ?_⟩
    have h2 : s.1 ≤ Real.sqrt 10 / 2 := s.2.2.trans_eq stickLegLen_def
    linarith
  have hmem_legs : ∀ zleg : StickLegs, legsToStickE2 zleg ∈ stickFigureSet := by
    intro zleg
    induction zleg using Metric.MetricGlue.ind with
    | hl s =>
      change legsToStickE2 (ptGlueInl s) ∈ stickFigureSet
      rw [legsToStickE2_inl]
      exact Or.inl (Or.inr ⟨s.1 / Real.sqrt 10, hmem_leg s, rfl, rfl⟩)
    | hr s =>
      change legsToStickE2 (ptGlueInr s) ∈ stickFigureSet
      rw [legsToStickE2_inr]
      exact Or.inr ⟨s.1 / Real.sqrt 10, hmem_leg s, rfl, rfl⟩
  have hmem_lower : ∀ zl : StickLowerBody, lowerBodyToStickE2 zl ∈ stickFigureSet := by
    intro zl
    induction zl using Metric.MetricGlue.ind with
    | hl s =>
      change lowerBodyToStickE2 (ptGlueInl s) ∈ stickFigureSet
      rw [lowerBodyToStickE2_inl]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, ?_, ?_⟩)))) <;>
        simp <;> linarith [s.2.1, s.2.2]
    | hr zleg =>
      change lowerBodyToStickE2 (ptGlueInr zleg) ∈ stickFigureSet
      rw [lowerBodyToStickE2_inr]; exact hmem_legs zleg
  have hmem_arms : ∀ za : StickArms, armsToStickE2 za ∈ stickFigureSet := by
    intro za
    induction za using Metric.MetricGlue.ind with
    | hl s =>
      change armsToStickE2 (ptGlueInl s) ∈ stickFigureSet
      rw [armsToStickE2_inl]
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, ?_, ?_⟩))) <;>
        simp <;> linarith [s.2.1, s.2.2]
    | hr s =>
      change armsToStickE2 (ptGlueInr s) ∈ stickFigureSet
      rw [armsToStickE2_inr]
      exact Or.inl (Or.inl (Or.inr ⟨rfl, s.2.1, s.2.2⟩))
  have hmem_body : ∀ zb : StickBodyAndLimbs, bodyAndLimbsToStickE2 zb ∈ stickFigureSet := by
    intro zb
    induction zb using Metric.MetricGlue.ind with
    | hl za =>
      change bodyAndLimbsToStickE2 (ptGlueInl za) ∈ stickFigureSet
      rw [bodyAndLimbsToStickE2_inl]; exact hmem_arms za
    | hr zl =>
      change bodyAndLimbsToStickE2 (ptGlueInr zl) ∈ stickFigureSet
      rw [bodyAndLimbsToStickE2_inr]; exact hmem_lower zl
  have hmem_tree : ∀ zt : StickTree, treeToStickE2 zt ∈ stickFigureSet := by
    intro zt
    induction zt using Metric.MetricGlue.ind with
    | hl s =>
      change treeToStickE2 (ptGlueInl s) ∈ stickFigureSet
      rw [treeToStickE2_inl]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, ?_, ?_⟩)))) <;>
        simp <;> linarith [s.2.1, s.2.2]
    | hr zb =>
      change treeToStickE2 (ptGlueInr zb) ∈ stickFigureSet
      rw [treeToStickE2_inr]; exact hmem_body zb
  induction z using Metric.MetricGlue.ind with
  | hl p =>
    change gluedToStickE2 (ptGlueInl p) ∈ stickFigureSet
    rw [gluedToStickE2_inl]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl p.2))))
  | hr zt =>
    change gluedToStickE2 (ptGlueInr zt) ∈ stickFigureSet
    rw [gluedToStickE2_inr]; exact hmem_tree zt

/-- Inverse map from `GluedStick` to `StickPoint`. -/
def gluedToStick (z : GluedStick) : StickPoint :=
  ⟨gluedToStickE2 z, gluedToStickE2_mem z⟩

lemma gluedToStick_gHead (p : HeadDisk) :
    gluedToStick (gHead p) = ⟨p.1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl p.2))))⟩ :=
  StickPoint.ext (gluedToStickE2_inl p)

lemma gluedToStick_gUpperTorso (s : Seg (1 / 2)) :
    (gluedToStick (gUpperTorso s)).val = mkStickE2 0 (-1 / 2 - s.1) := by
  change gluedToStickE2 (ptGlueInr (ptGlueInl s : StickTree)) = _
  rw [gluedToStickE2_inr, treeToStickE2_inl]

lemma gluedToStick_gLowerTorso (s : Seg (3 / 2)) :
    (gluedToStick (gLowerTorso s)).val = mkStickE2 0 (-1 - s.1) := by
  change gluedToStickE2 (ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInl s)))) = _
  rw [gluedToStickE2_inr, treeToStickE2_inr, bodyAndLimbsToStickE2_inr, lowerBodyToStickE2_inl]

lemma gluedToStick_gLeftArm (s : Seg (1 / 2)) :
    (gluedToStick (gLeftArm s)).val = mkStickE2 (-s.1) (-1) := by
  change gluedToStickE2 (ptGlueInr (ptGlueInr (ptGlueInl (ptGlueInl s)))) = _
  rw [gluedToStickE2_inr, treeToStickE2_inr, bodyAndLimbsToStickE2_inl, armsToStickE2_inl]

lemma gluedToStick_gRightArm (s : Seg (1 / 2)) :
    (gluedToStick (gRightArm s)).val = mkStickE2 s.1 (-1) := by
  change gluedToStickE2 (ptGlueInr (ptGlueInr (ptGlueInl (ptGlueInr s)))) = _
  rw [gluedToStickE2_inr, treeToStickE2_inr, bodyAndLimbsToStickE2_inl, armsToStickE2_inr]

lemma gluedToStick_gLeftLeg (s : Seg stickLegLen) :
    (gluedToStick (gLeftLeg s)).val =
      mkStickE2 (-(s.1 / Real.sqrt 10)) (-5 / 2 - 3 * (s.1 / Real.sqrt 10)) := by
  change gluedToStickE2 (ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInl s))))) = _
  rw [gluedToStickE2_inr, treeToStickE2_inr, bodyAndLimbsToStickE2_inr, lowerBodyToStickE2_inr,
    legsToStickE2_inl]

lemma gluedToStick_gRightLeg (s : Seg stickLegLen) :
    (gluedToStick (gRightLeg s)).val =
      mkStickE2 (s.1 / Real.sqrt 10) (-5 / 2 - 3 * (s.1 / Real.sqrt 10)) := by
  change gluedToStickE2 (ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInr (ptGlueInr s))))) = _
  rw [gluedToStickE2_inr, treeToStickE2_inr, bodyAndLimbsToStickE2_inr, lowerBodyToStickE2_inr,
    legsToStickE2_inr]

end StickFigureSpace

end

end Papers.arxiv_2310_13668
