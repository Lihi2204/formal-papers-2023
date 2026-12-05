module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najam Us Saqib, Shumei Hou, Sung Ho Chae,
   Sang-Woon Jeon, "Reconfigurable Intelligent Surface Aided Hybrid Beamforming: Optimal
   Placement and Beamforming Design", arXiv:2303.11763 (v1), https://arxiv.org/abs/2303.11763v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2303_11763.Defs

/-!
# Section III & Section V-A: RIS Placement Optimization and Coverage Area Analysis

This module formalizes Section III-A and the coverage and boundary-quantization analysis of
Section V-A of `arXiv:2303.11763v1` using standard Lean axioms:
- **Obstacle Regions (Section III, lines 276–285)**: Circular and wall-type obstacle regions in
  $\mathcal{S} = [0, S_x] \times [0, S_y]$, total obstacle region $\mathcal{O} \subseteq
  \mathcal{S}$, and unobstructed region $\mathcal{S} \setminus \mathcal{O}$.
- **LoS, Wall-Deployed RIS Segments, and Unconditional Coverage Area Bounds (Section III,
  lines 285–303 & Section V-A, line 627)**: Direct BS LoS, reflected LoS via a wall-tangent RIS
  segment of length $\Delta_{\mathrm{RIS}}$, coverage region $\mathcal{C}(\{\mathbf{q}_j\})$,
  Lebesgue coverage area $C(\{\mathbf{q}_j\})$, finite indoor measure, and unconditional bounds
  $0 \le \mathrm{Area}(\mathcal{C}) / \mathrm{Area}(\mathcal{S}\setminus\mathcal{O}) \le 1$.
- **Candidate-Set RIS Placement Optimization & Deep Learning Rewards (Section III-A,
  eqs. 14–15, 17, lines 307–348, 367)**: Combinatorial optimization wired to wall-deployed coverage
  area, existence of optimal placements for $J \le |\mathcal{Q}|$, neural-network input layer
  `PlacementNNInput` (eq. 17), top-$J$ and prefix top-$J$ Q-value selections with existence, and
  supervised/unsupervised rewards.
- **Boundary Quantization Perimeter Formula (Section V-A, line 595)**: Comparison of the true
  boundary quantization count $2(S_x + S_y)/\delta$ for $\partial([0, S_x] \times [0, S_y])$
  against the formula $2 S_x S_y / \delta$ stated in Section V-A, including the Table II
  counterexample $(S_x, S_y) = (10, 10)$.
-/

public section

namespace Papers.arxiv_2303_11763

open scoped BigOperators ENNReal
open MeasureTheory

/-! ## Obstacle Regions (Section III, lines 276–285) -/

/-- Closed disk of radius $X_i$ at $\mathbf{q}_i^{[\mathrm{o}]}$ (Section III, line 281). -/
noncomputable def CircularObstacle.region (c : CircularObstacle) : Set Point2D :=
  Metric.closedBall c.center c.radius
@[simp] theorem CircularObstacle.region_eq (c : CircularObstacle) :
    c.region = Metric.closedBall c.center c.radius := by rfl

/-- Unit direction vector $(\cos\vartheta, \sin\vartheta) \in \mathbb{R}^2$. -/
noncomputable def unitDir2D (ϑ : ℝ) : Point2D := mkPoint2D (Real.cos ϑ) (Real.sin ϑ)
theorem unitDir2D_def (ϑ : ℝ) : unitDir2D ϑ = mkPoint2D (Real.cos ϑ) (Real.sin ϑ) := by rfl
@[simp] theorem unitDir2D_apply_zero (ϑ : ℝ) : unitDir2D ϑ 0 = Real.cos ϑ := by rfl
@[simp] theorem unitDir2D_apply_one (ϑ : ℝ) : unitDir2D ϑ 1 = Real.sin ϑ := by rfl

/-- The direction vector `unitDir2D ϑ` has unit Euclidean norm for every angle $\vartheta$. -/
@[simp] theorem norm_unitDir2D (ϑ : ℝ) : ‖unitDir2D ϑ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Left endpoint of a wall-type obstacle (Section III, line 282). -/
noncomputable def WallObstacle.endpointLeft (w : WallObstacle) : Point2D :=
  w.center - (w.length / 2) • unitDir2D w.angle
theorem WallObstacle.endpointLeft_def (w : WallObstacle) :
    w.endpointLeft = w.center - (w.length / 2) • unitDir2D w.angle := by rfl

/-- Right endpoint of a wall-type obstacle (Section III, line 282). -/
noncomputable def WallObstacle.endpointRight (w : WallObstacle) : Point2D :=
  w.center + (w.length / 2) • unitDir2D w.angle
theorem WallObstacle.endpointRight_def (w : WallObstacle) :
    w.endpointRight = w.center + (w.length / 2) • unitDir2D w.angle := by rfl

/-- Closed line segment occupied by a wall obstacle (Section III, line 282). -/
noncomputable def WallObstacle.region (w : WallObstacle) : Set Point2D :=
  segment ℝ w.endpointLeft w.endpointRight
@[simp] theorem WallObstacle.region_eq (w : WallObstacle) :
    w.region = segment ℝ w.endpointLeft w.endpointRight := by rfl

/-- Spatial subset of $\mathbb{R}^2$ occupied by a single obstacle $i$. -/
noncomputable def Obstacle.region : Obstacle → Set Point2D
  | Obstacle.circular c => c.region
  | Obstacle.wall w => w.region
@[simp] theorem Obstacle.region_circular (c : CircularObstacle) :
    (Obstacle.circular c).region = c.region := by rfl
@[simp] theorem Obstacle.region_wall (w : WallObstacle) :
    (Obstacle.wall w).region = w.region := by rfl

/-- Total obstacle region $\mathcal{O} \subseteq \mathcal{S}$ (Section III, line 284). -/
noncomputable def obstacleRegion {I : ℕ} (Sx Sy : ℝ) (obs : Fin I → Obstacle) : Set Point2D :=
  (⋃ i : Fin I, (obs i).region) ∩ indoorRegion2D Sx Sy
@[simp] theorem mem_obstacleRegion_iff {I : ℕ} (Sx Sy : ℝ) (obs : Fin I → Obstacle) (q : Point2D) :
    q ∈ obstacleRegion Sx Sy obs ↔
      (∃ i : Fin I, q ∈ (obs i).region) ∧ q ∈ indoorRegion2D Sx Sy := by
  simp [obstacleRegion]
theorem obstacleRegion_subset_indoorRegion2D {I : ℕ} (Sx Sy : ℝ) (obs : Fin I → Obstacle) :
    obstacleRegion Sx Sy obs ⊆ indoorRegion2D Sx Sy := Set.inter_subset_right

/-- Unobstructed indoor network region $\mathcal{S} \setminus \mathcal{O}$ (Section III,
line 285). -/
def unobstructedRegion (Sx Sy : ℝ) (O : Set Point2D) : Set Point2D := indoorRegion2D Sx Sy \ O
@[simp] theorem mem_unobstructedRegion_iff (Sx Sy : ℝ) (O : Set Point2D) (q : Point2D) :
    q ∈ unobstructedRegion Sx Sy O ↔ q ∈ indoorRegion2D Sx Sy ∧ q ∉ O := by rfl
theorem unobstructedRegion_subset_indoorRegion2D (Sx Sy : ℝ) (O : Set Point2D) :
    unobstructedRegion Sx Sy O ⊆ indoorRegion2D Sx Sy := Set.sdiff_subset

/-! ## Line-of-Sight, RIS Segment, Coverage Region, and Area Bounds -/

/-- Direct line-of-sight (LoS) between $\mathbf{p}$ and $\mathbf{q}$ (Section III, line 287;
Fig. 4a): no obstacle point lies on the closed segment connecting $\mathbf{p}$ and $\mathbf{q}$. -/
def HasLineOfSight (O : Set Point2D) (p q : Point2D) : Prop := Disjoint (segment ℝ p q) O
@[simp] theorem hasLineOfSight_iff (O : Set Point2D) (p q : Point2D) :
    HasLineOfSight O p q ↔ Disjoint (segment ℝ p q) O := by rfl

theorem HasLineOfSight.symm {O : Set Point2D} {p q : Point2D} (h : HasLineOfSight O p q) :
    HasLineOfSight O q p := by
  rw [hasLineOfSight_iff] at h ⊢; rwa [segment_symm]

/-- Physical segment occupied by RIS $j$ of length $\Delta_{\mathrm{RIS}}$ centered at
$\mathbf{q}_j$ along unit tangent direction $\mathbf{u}_j$ (Section III, lines 279, 288). -/
noncomputable def risSegment (qj uj : Point2D) (ΔRIS : ℝ) : Set Point2D :=
  segment ℝ (qj - (ΔRIS / 2) • uj) (qj + (ΔRIS / 2) • uj)
theorem risSegment_def (qj uj : Point2D) (ΔRIS : ℝ) :
    risSegment qj uj ΔRIS = segment ℝ (qj - (ΔRIS / 2) • uj) (qj + (ΔRIS / 2) • uj) := by rfl

/-- The center position $\mathbf{q}_j$ always lies in `risSegment qj uj ΔRIS`. -/
theorem center_mem_risSegment (qj uj : Point2D) (ΔRIS : ℝ) : qj ∈ risSegment qj uj ΔRIS := by
  rw [risSegment_def, mem_segment_iff_div]
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Unit vector tangent to the side wall of $\partial([0, S_x] \times [0, S_y])$ containing
$\mathbf{q}$: $(0, 1)$ on vertical walls $x \in \{0, S_x\}$, $(1, 0)$ on horizontal walls
$y \in \{0, S_y\}$, and $\mathbf{0}$ away from the side walls. -/
noncomputable def wallTangentDir (Sx Sy : ℝ) (q : Point2D) : Point2D := by
  classical
  exact if q 0 = 0 ∨ q 0 = Sx then mkPoint2D 0 1
    else if q 1 = 0 ∨ q 1 = Sy then mkPoint2D 1 0 else 0

theorem wallTangentDir_of_vertical {Sx Sy : ℝ} {q : Point2D} (h : q 0 = 0 ∨ q 0 = Sx) :
    wallTangentDir Sx Sy q = mkPoint2D 0 1 := by
  classical
  change (if q 0 = 0 ∨ q 0 = Sx then mkPoint2D 0 1
    else if q 1 = 0 ∨ q 1 = Sy then mkPoint2D 1 0 else 0) = mkPoint2D 0 1
  exact ite_eq_left_iff.mpr fun hnot => absurd h hnot

theorem wallTangentDir_of_horizontal {Sx Sy : ℝ} {q : Point2D} (hv : ¬(q 0 = 0 ∨ q 0 = Sx))
    (hh : q 1 = 0 ∨ q 1 = Sy) : wallTangentDir Sx Sy q = mkPoint2D 1 0 := by
  classical
  change (if q 0 = 0 ∨ q 0 = Sx then mkPoint2D 0 1
    else if q 1 = 0 ∨ q 1 = Sy then mkPoint2D 1 0 else 0) = mkPoint2D 1 0
  split_ifs; rfl

/-- On any of the four side walls $\partial\mathcal{S}$, `wallTangentDir` has unit norm. -/
theorem norm_wallTangentDir_of_mem_fourSideWalls2D {Sx Sy : ℝ} {q : Point2D}
    (hq : q ∈ fourSideWalls2D Sx Sy) : ‖wallTangentDir Sx Sy q‖ = 1 := by
  rw [mem_fourSideWalls2D_iff] at hq
  by_cases hv : q 0 = 0 ∨ q 0 = Sx
  · rw [wallTangentDir_of_vertical hv, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  · have hh : q 1 = 0 ∨ q 1 = Sy := by
      rcases hq.2 with h | h | h | h
      · exact absurd (Or.inl h) hv
      · exact absurd (Or.inr h) hv
      · exact Or.inl h
      · exact Or.inr h
    rw [wallTangentDir_of_horizontal hv hh, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

/-- Physical RIS segment of length $\Delta_{\mathrm{RIS}}$ centered at side-wall position
$\mathbf{q}$ along the tangent direction of its side wall. -/
noncomputable def risSegmentOnWall (Sx Sy ΔRIS : ℝ) (q : Point2D) : Set Point2D :=
  risSegment q (wallTangentDir Sx Sy q) ΔRIS
theorem risSegmentOnWall_def (Sx Sy ΔRIS : ℝ) (q : Point2D) :
    risSegmentOnWall Sx Sy ΔRIS q = risSegment q (wallTangentDir Sx Sy q) ΔRIS := by rfl

/-- Reflected LoS via RIS $j$ from BS $\mathbf{q}_0$ to $\mathbf{q}$ (Section III, line 288;
Fig. 4a): some $\mathbf{r}$ on RIS $j$ has unobstructed segments from $\mathbf{q}_0$ and to
$\mathbf{q}$. -/
def HasRisLineOfSight (O : Set Point2D) (q0 : Point2D) (risSeg : Set Point2D) (q : Point2D) :
    Prop :=
  ∃ r ∈ risSeg, HasLineOfSight O q0 r ∧ HasLineOfSight O r q
@[simp] theorem hasRisLineOfSight_iff (O : Set Point2D) (q0 : Point2D) (risSeg : Set Point2D)
    (q : Point2D) : HasRisLineOfSight O q0 risSeg q ↔
      ∃ r ∈ risSeg, HasLineOfSight O q0 r ∧ HasLineOfSight O r q := by rfl

/-- A point $\mathbf{q}$ is covered if it has direct LoS from the BS $\mathbf{q}_0$ or reflected
LoS via one of the $J$ RISs (Section III, line 285). -/
def IsCoveredPoint {J : ℕ} (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) (q : Point2D) : Prop :=
  HasLineOfSight O q0 q ∨ ∃ j : Fin J, HasRisLineOfSight O q0 (risSegs j) q
@[simp] theorem isCoveredPoint_iff {J : ℕ} (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) (q : Point2D) : IsCoveredPoint O q0 risSegs q ↔
      HasLineOfSight O q0 q ∨ ∃ j : Fin J, HasRisLineOfSight O q0 (risSegs j) q := by rfl

/-- Coverage region $\mathcal{C}(\{\mathbf{q}_j\}) \subseteq \mathcal{S}\setminus\mathcal{O}$
(Section III, lines 285–286). -/
def coverageRegion {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) : Set Point2D :=
  {q ∈ unobstructedRegion Sx Sy O | IsCoveredPoint O q0 risSegs q}
@[simp] theorem mem_coverageRegion_iff {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) (q : Point2D) : q ∈ coverageRegion Sx Sy O q0 risSegs ↔
      q ∈ unobstructedRegion Sx Sy O ∧ IsCoveredPoint O q0 risSegs q := by rfl

/-- Direct BS-only coverage region (`No RIS`, $J = 0$, Section V-A). -/
def directCoverageRegion (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D) : Set Point2D :=
  {q ∈ unobstructedRegion Sx Sy O | HasLineOfSight O q0 q}
@[simp] theorem mem_directCoverageRegion_iff (Sx Sy : ℝ) (O : Set Point2D) (q0 q : Point2D) :
    q ∈ directCoverageRegion Sx Sy O q0 ↔
      q ∈ unobstructedRegion Sx Sy O ∧ HasLineOfSight O q0 q := by rfl

theorem coverageRegion_subset_unobstructedRegion {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D)
    (q0 : Point2D) (risSegs : Fin J → Set Point2D) :
    coverageRegion Sx Sy O q0 risSegs ⊆ unobstructedRegion Sx Sy O := fun _ hq => hq.1

theorem directCoverageRegion_subset_coverageRegion {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D)
    (q0 : Point2D) (risSegs : Fin J → Set Point2D) :
    directCoverageRegion Sx Sy O q0 ⊆ coverageRegion Sx Sy O q0 risSegs :=
  fun _ hq => ⟨hq.1, Or.inl hq.2⟩

/-- Coverage area $C(\{\mathbf{q}_j\}) = \mathrm{Area}(\mathcal{C})$ via 2D Lebesgue volume
(Section III, line 286). -/
noncomputable def coverageArea {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) : ℝ :=
  (volume (coverageRegion Sx Sy O q0 risSegs)).toReal
theorem coverageArea_def {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) :
    coverageArea Sx Sy O q0 risSegs = (volume (coverageRegion Sx Sy O q0 risSegs)).toReal := by rfl

/-- Wall-placement coverage area obtained by mounting each length-$\Delta_{\mathrm{RIS}}$ RIS
tangent to its side wall at $\mathbf{q}_j$. -/
noncomputable def placementCoverageArea {J : ℕ} (Sx Sy ΔRIS : ℝ) (O : Set Point2D) (q0 : Point2D)
    (q : Fin J → Point2D) : ℝ :=
  coverageArea Sx Sy O q0 (fun j => risSegmentOnWall Sx Sy ΔRIS (q j))
theorem placementCoverageArea_def {J : ℕ} (Sx Sy ΔRIS : ℝ) (O : Set Point2D) (q0 : Point2D)
    (q : Fin J → Point2D) : placementCoverageArea Sx Sy ΔRIS O q0 q =
      coverageArea Sx Sy O q0 (fun j => risSegmentOnWall Sx Sy ΔRIS (q j)) := by rfl

/-- Area $\mathrm{Area}(\mathcal{S} \setminus \mathcal{O})$ of the unobstructed region. -/
noncomputable def unobstructedArea (Sx Sy : ℝ) (O : Set Point2D) : ℝ :=
  (volume (unobstructedRegion Sx Sy O)).toReal
theorem unobstructedArea_def (Sx Sy : ℝ) (O : Set Point2D) :
    unobstructedArea Sx Sy O = (volume (unobstructedRegion Sx Sy O)).toReal := by rfl

/-- Normalized coverage area $\mathrm{Area}(\mathcal{C}) /
\mathrm{Area}(\mathcal{S} \setminus \mathcal{O})$ (Section V-A, line 627). -/
noncomputable def normalizedCoverageArea {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) : ℝ :=
  coverageArea Sx Sy O q0 risSegs / unobstructedArea Sx Sy O
theorem normalizedCoverageArea_def {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) : normalizedCoverageArea Sx Sy O q0 risSegs =
      coverageArea Sx Sy O q0 risSegs / unobstructedArea Sx Sy O := by rfl

theorem coverageArea_nonneg {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) : 0 ≤ coverageArea Sx Sy O q0 risSegs := by
  rw [coverageArea_def]; exact ENNReal.toReal_nonneg

theorem unobstructedArea_nonneg (Sx Sy : ℝ) (O : Set Point2D) : 0 ≤ unobstructedArea Sx Sy O := by
  rw [unobstructedArea_def]; exact ENNReal.toReal_nonneg

/-- The 2D indoor space $\mathcal{S} = [0, S_x] \times [0, S_y]$ is bounded and has finite 2D
Lebesgue measure. -/
theorem volume_indoorRegion2D_ne_top (Sx Sy : ℝ) : volume (indoorRegion2D Sx Sy) ≠ ⊤ := by
  have hsub : indoorRegion2D Sx Sy ⊆ Metric.closedBall (0 : Point2D) (|Sx| + |Sy|) := by
    intro q hq
    rw [mem_indoorRegion2D_iff] at hq
    rcases hq with ⟨hq0, hq0S, hq1, hq1S⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : ‖q 0‖ ≤ |Sx| := by
      rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq0S.trans (le_abs_self Sx)
    have h1 : ‖q 1‖ ≤ |Sy| := by
      rw [Real.norm_eq_abs, abs_of_nonneg hq1]; exact hq1S.trans (le_abs_self Sy)
    have hsq : ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 ≤ (|Sx| + |Sy|) ^ 2 := by
      nlinarith [abs_nonneg Sx, abs_nonneg Sy, norm_nonneg (q 0), norm_nonneg (q 1)]
    calc Real.sqrt (‖q 0‖ ^ 2 + ‖q 1‖ ^ 2)
      _ ≤ Real.sqrt ((|Sx| + |Sy|) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |Sx| + |Sy| := Real.sqrt_sq (by positivity)
  exact ne_top_of_le_ne_top (isCompact_closedBall (0 : Point2D) (|Sx| + |Sy|)).measure_lt_top.ne
    (measure_mono hsub)

/-- The unobstructed indoor region $\mathcal{S} \setminus \mathcal{O}$ has finite 2D Lebesgue
measure for every obstacle set $\mathcal{O}$. -/
theorem volume_unobstructedRegion_ne_top (Sx Sy : ℝ) (O : Set Point2D) :
    volume (unobstructedRegion Sx Sy O) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_indoorRegion2D_ne_top Sx Sy)
    (measure_mono (unobstructedRegion_subset_indoorRegion2D Sx Sy O))

/-- Unconditional upper bound: the coverage area never exceeds the unobstructed area. -/
theorem coverageArea_le_unobstructedArea {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) :
    coverageArea Sx Sy O q0 risSegs ≤ unobstructedArea Sx Sy O := by
  rw [coverageArea_def, unobstructedArea_def]
  exact ENNReal.toReal_mono (volume_unobstructedRegion_ne_top Sx Sy O)
    (measure_mono (coverageRegion_subset_unobstructedRegion Sx Sy O q0 risSegs))

theorem normalizedCoverageArea_nonneg {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) : 0 ≤ normalizedCoverageArea Sx Sy O q0 risSegs :=
  div_nonneg (coverageArea_nonneg Sx Sy O q0 risSegs) (unobstructedArea_nonneg Sx Sy O)

/-- Section V-A (line 627): Unconditional upper bound showing that the normalized coverage area
$\mathrm{Area}(\mathcal{C}(\{\mathbf{q}_j\})) / \mathrm{Area}(\mathcal{S} \setminus \mathcal{O})$
is at most $1$. -/
theorem normalizedCoverageArea_le_one {J : ℕ} (Sx Sy : ℝ) (O : Set Point2D) (q0 : Point2D)
    (risSegs : Fin J → Set Point2D) : normalizedCoverageArea Sx Sy O q0 risSegs ≤ 1 := by
  rw [normalizedCoverageArea_def]
  by_cases hpos : 0 < unobstructedArea Sx Sy O
  · exact (div_le_one hpos).mpr (coverageArea_le_unobstructedArea Sx Sy O q0 risSegs)
  · have hzero : unobstructedArea Sx Sy O = 0 :=
      le_antisymm (not_lt.mp hpos) (unobstructedArea_nonneg Sx Sy O)
    rw [hzero, div_zero]; exact zero_le_one

/-! ## Section III-A: Candidate-Set Placement Optimization and Deep Learning Rewards -/

/-- Feasibility condition in eqs. (14)–(15) (`\label{eq:12_1}`, Section III,
lines 309–315): $J$ pairwise distinct positions in $\mathcal{Q}$. -/
def IsValidCandidatePlacement {J : ℕ} (Q : Finset Point2D) (q : Fin J → Point2D) : Prop :=
  (∀ j : Fin J, q j ∈ Q) ∧ Function.Injective q
@[simp] theorem isValidCandidatePlacement_iff {J : ℕ} (Q : Finset Point2D) (q : Fin J → Point2D) :
    IsValidCandidatePlacement Q q ↔ (∀ j : Fin J, q j ∈ Q) ∧ Function.Injective q := by rfl

/-- Equations (14)–(15) (Section III, lines 309–315): optimal candidate-set RIS placement
maximizing objective $C$ over valid placements in $\mathcal{Q}$. -/
def IsOptimalCandidatePlacement {J : ℕ} (Q : Finset Point2D)
    (C : (Fin J → Point2D) → ℝ) (qStar : Fin J → Point2D) : Prop :=
  IsValidCandidatePlacement Q qStar ∧
    ∀ q : Fin J → Point2D, IsValidCandidatePlacement Q q → C q ≤ C qStar
theorem isOptimalCandidatePlacement_def {J : ℕ} (Q : Finset Point2D)
    (C : (Fin J → Point2D) → ℝ) (qStar : Fin J → Point2D) :
    IsOptimalCandidatePlacement Q C qStar ↔ IsValidCandidatePlacement Q qStar ∧
      ∀ q : Fin J → Point2D, IsValidCandidatePlacement Q q → C q ≤ C qStar := by rfl

/-- Equations (14)–(15) wired to the geometric wall-deployed coverage area. -/
def IsOptimalWallPlacement {J : ℕ} (Sx Sy ΔRIS : ℝ) (O : Set Point2D) (q0 : Point2D)
    (Q : Finset Point2D) (qStar : Fin J → Point2D) : Prop :=
  IsOptimalCandidatePlacement Q (placementCoverageArea Sx Sy ΔRIS O q0) qStar
theorem isOptimalWallPlacement_def {J : ℕ} (Sx Sy ΔRIS : ℝ) (O : Set Point2D) (q0 : Point2D)
    (Q : Finset Point2D) (qStar : Fin J → Point2D) :
    IsOptimalWallPlacement Sx Sy ΔRIS O q0 Q qStar ↔
      IsOptimalCandidatePlacement Q (placementCoverageArea Sx Sy ΔRIS O q0) qStar := by rfl

/-- Existence of an optimal candidate-set RIS placement (eqs. 14–15) whenever $J \le |\mathcal{Q}|$
for any objective $C$. -/
theorem exists_isOptimalCandidatePlacement {J : ℕ} (Q : Finset Point2D) (hJ : J ≤ Q.card)
    (C : (Fin J → Point2D) → ℝ) :
    ∃ qStar : Fin J → Point2D, IsOptimalCandidatePlacement Q C qStar := by
  classical
  let valid : Finset (Fin J → Q) := Finset.univ.filter Function.Injective
  have hcard : Fintype.card (Fin J) ≤ Fintype.card Q := by
    simpa [Fintype.card_fin, Fintype.card_coe] using hJ
  have hne : valid.Nonempty := by
    rcases Function.Embedding.nonempty_of_card_le hcard with ⟨e⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩⟩
  rcases Finset.exists_max_image valid (fun f => C (fun j => (f j).1)) hne with
    ⟨fStar, hfStar, hmax⟩
  refine ⟨fun j => (fStar j).1, ⟨fun j => (fStar j).2, fun j₁ j₂ hEq =>
    (Finset.mem_filter.mp hfStar).2 (Subtype.ext hEq)⟩, fun q hq => ?_⟩
  let fq : Fin J → Q := fun j => ⟨q j, hq.1 j⟩
  exact hmax fq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun _ _ hEq => hq.2 (congrArg Subtype.val hEq)⟩)

/-- Existence of an optimal wall-deployed RIS placement maximizing geometric coverage area over
any finite candidate set $\mathcal{Q}$ with $J \le |\mathcal{Q}|$. -/
theorem exists_isOptimalWallPlacement {J : ℕ} (Sx Sy ΔRIS : ℝ) (O : Set Point2D) (q0 : Point2D)
    (Q : Finset Point2D) (hJ : J ≤ Q.card) :
    ∃ qStar : Fin J → Point2D, IsOptimalWallPlacement Sx Sy ΔRIS O q0 Q qStar :=
  exists_isOptimalCandidatePlacement Q hJ (placementCoverageArea Sx Sy ΔRIS O q0)

/-- Equation (17) (`\label{eq:input_layer}`, Section III-A, lines 338–340):
Input layer $[\mathbf{q}_0, (\mathbf{q}_1^{[\mathrm{RIS}]}, \dots, \mathbf{q}_T^{[\mathrm{RIS}]}),
(\mathbf{e}_1, \dots, \mathbf{e}_I)]$ of the feed-forward neural network for RIS placement
optimization, comprising the BS position $\mathbf{q}_0$, $T$ RIS candidate positions, and $I$
obstacle feature tuples $\mathbf{e}_i$ from equation (16). -/
@[ext]
structure PlacementNNInput (T I : ℕ) where
  /-- Base station position $\mathbf{q}_0 \in \mathbb{R}^2$. -/
  bsPos : Point2D
  /-- Sequence of $T$ RIS candidate positions $(\mathbf{q}_1^{[\mathrm{RIS}]}, \dots,
  \mathbf{q}_T^{[\mathrm{RIS}]})$. -/
  candidates : Fin T → Point2D
  /-- Sequence of $I$ obstacle feature tuples $(\mathbf{e}_1, \dots, \mathbf{e}_I)$. -/
  obstacles : Fin I → Obstacle

/-- Helper constructor assembling the equation (17) neural-network input layer
$[\mathbf{q}_0, (\mathbf{q}_1^{[\mathrm{RIS}]}, \dots, \mathbf{q}_T^{[\mathrm{RIS}]}),
(\mathbf{e}_1, \dots, \mathbf{e}_I)]$. -/
def mkPlacementNNInput {T I : ℕ} (bsPos : Point2D) (candidates : Fin T → Point2D)
    (obstacles : Fin I → Obstacle) : PlacementNNInput T I :=
  ⟨bsPos, candidates, obstacles⟩

@[simp]
theorem mkPlacementNNInput_bsPos {T I : ℕ} (bsPos : Point2D) (candidates : Fin T → Point2D)
    (obstacles : Fin I → Obstacle) :
    (mkPlacementNNInput bsPos candidates obstacles).bsPos = bsPos := by
  rfl

@[simp]
theorem mkPlacementNNInput_candidates {T I : ℕ} (bsPos : Point2D) (candidates : Fin T → Point2D)
    (obstacles : Fin I → Obstacle) :
    (mkPlacementNNInput bsPos candidates obstacles).candidates = candidates := by
  rfl

@[simp]
theorem mkPlacementNNInput_obstacles {T I : ℕ} (bsPos : Point2D) (candidates : Fin T → Point2D)
    (obstacles : Fin I → Obstacle) :
    (mkPlacementNNInput bsPos candidates obstacles).obstacles = obstacles := by
  rfl

/-- Selection of $J$ distinct candidate indices from $T$ output nodes whose Q-values dominate
all unselected Q-values (Section III-A, lines 341–342). -/
def IsTopJSelection {T J : ℕ} (qVal : Fin T → ℝ) (sel : Fin J → Fin T) : Prop :=
  Function.Injective sel ∧
    ∀ (j : Fin J) (t : Fin T), (∀ j' : Fin J, sel j' ≠ t) → qVal t ≤ qVal (sel j)
@[simp] theorem isTopJSelection_iff {T J : ℕ} (qVal : Fin T → ℝ) (sel : Fin J → Fin T) :
    IsTopJSelection qVal sel ↔ Function.Injective sel ∧
      ∀ (j : Fin J) (t : Fin T), (∀ j' : Fin J, sel j' ≠ t) → qVal t ≤ qVal (sel j) := by rfl

/-- Selection of $J$ distinct indices from the first $m \le T$ output-layer nodes dominating all
unselected indices in $\{t : \mathrm{Fin}\,T \mid t < m\}$ (Section III-B, line 367). -/
def IsTopJFromPrefixSelection {T J : ℕ} (m : ℕ) (hm : m ≤ T) (qVal : Fin T → ℝ)
    (sel : Fin J → Fin T) : Prop :=
  Function.Injective sel ∧ (∀ j : Fin J, (sel j).val < m) ∧
    ∀ (j : Fin J) (i : Fin m),
      (∀ j' : Fin J, sel j' ≠ Fin.castLE hm i) → qVal (Fin.castLE hm i) ≤ qVal (sel j)

theorem isTopJFromPrefixSelection_iff {T J : ℕ} (m : ℕ) (hm : m ≤ T) (qVal : Fin T → ℝ)
    (sel : Fin J → Fin T) : IsTopJFromPrefixSelection m hm qVal sel ↔
      Function.Injective sel ∧ (∀ j : Fin J, (sel j).val < m) ∧
        ∀ (j : Fin J) (t : Fin T), t.val < m → (∀ j' : Fin J, sel j' ≠ t) →
          qVal t ≤ qVal (sel j) := by
  constructor
  · rintro ⟨hinj, hlt, hdom⟩
    refine ⟨hinj, hlt, fun j t ht hne => ?_⟩
    have hEq : Fin.castLE hm ⟨t.val, ht⟩ = t := Fin.ext rfl
    simpa [hEq] using hdom j ⟨t.val, ht⟩ (by simpa [hEq] using hne)
  · rintro ⟨hinj, hlt, hdom⟩
    exact ⟨hinj, hlt, fun j i hne => hdom j (Fin.castLE hm i) i.isLt hne⟩

/-- Existence of a top-$J$ Q-value selection whenever $J \le T$ (Section III-A, line 341). -/
theorem exists_isTopJSelection {T J : ℕ} (hJT : J ≤ T) (qVal : Fin T → ℝ) :
    ∃ sel : Fin J → Fin T, IsTopJSelection qVal sel := by
  classical
  let valid : Finset (Fin J → Fin T) := Finset.univ.filter Function.Injective
  have hne : valid.Nonempty :=
    ⟨Fin.castLE hJT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castLE_injective hJT⟩⟩
  rcases Finset.exists_max_image valid (fun sel => ∑ k : Fin J, qVal (sel k)) hne with
    ⟨sel, hsel, hmax⟩
  have hinj : Function.Injective sel := (Finset.mem_filter.mp hsel).2
  refine ⟨sel, hinj, fun j t ht => ?_⟩
  let sel' : Fin J → Fin T := Function.update sel j t
  have hsel'_inj : Function.Injective sel' := by
    intro j₁ j₂ hEq
    by_cases h1 : j₁ = j <;> by_cases h2 : j₂ = j
    · exact h1.trans h2.symm
    · exfalso; dsimp only [sel'] at hEq
      rw [h1, Function.update_self, Function.update_of_ne h2] at hEq; exact ht j₂ hEq.symm
    · exfalso; dsimp only [sel'] at hEq
      rw [h2, Function.update_self, Function.update_of_ne h1] at hEq; exact ht j₁ hEq
    · dsimp only [sel'] at hEq
      rw [Function.update_of_ne h1, Function.update_of_ne h2] at hEq; exact hinj hEq
  have hle : ∑ k : Fin J, qVal (sel' k) ≤ ∑ k : Fin J, qVal (sel k) :=
    hmax sel' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsel'_inj⟩)
  have hsum_sel' :
      ∑ k : Fin J, qVal (sel' k) = qVal t + ∑ k ∈ Finset.univ.erase j, qVal (sel k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [sel', Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsum_sel :
      ∑ k : Fin J, qVal (sel k) = qVal (sel j) + ∑ k ∈ Finset.univ.erase j, qVal (sel k) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  linarith

/-- Existence of a top-$J$ Q-value selection restricted to the first $m$ nodes whenever
$J \le m \le T$ (Section III-B, line 367). -/
theorem exists_isTopJFromPrefixSelection {T J m : ℕ} (hJm : J ≤ m) (hm : m ≤ T)
    (qVal : Fin T → ℝ) : ∃ sel : Fin J → Fin T, IsTopJFromPrefixSelection m hm qVal sel := by
  rcases exists_isTopJSelection hJm (fun i : Fin m => qVal (Fin.castLE hm i)) with
    ⟨sel', hsel'_inj, hsel'_dom⟩
  refine ⟨fun j => Fin.castLE hm (sel' j), (Fin.castLE_injective hm).comp hsel'_inj,
    fun j => (sel' j).isLt, fun j i hne =>
      hsel'_dom j i fun j' hEq => hne j' (congrArg (Fin.castLE hm) hEq)⟩

/-- Supervised learning indicator reward (Section III-A, line 344; Table I, line 572): $1$ if
$\hat{\mathbf{q}} = \mathbf{q}^*$ and $0$ otherwise. -/
noncomputable def supervisedReward {J : ℕ} (qStar qHat : Fin J → Point2D) : ℝ := by
  classical exact if qHat = qStar then 1 else 0

@[simp] theorem supervisedReward_self {J : ℕ} (qStar : Fin J → Point2D) :
    supervisedReward qStar qStar = 1 := by
  classical
  change (if qStar = qStar then (1 : ℝ) else 0) = 1; simp

theorem supervisedReward_of_ne {J : ℕ} {qStar qHat : Fin J → Point2D} (h : qHat ≠ qStar) :
    supervisedReward qStar qHat = 0 := by
  classical
  change (if qHat = qStar then (1 : ℝ) else 0) = 0
  exact ite_eq_right_iff.mpr fun hEq => absurd hEq h

/-- Unsupervised learning reward (Section III-A, line 347; Table I, line 574): coverage area
$C(\{\hat{\mathbf{q}}_j\}_{j\in[1:J]})$. -/
def unsupervisedReward {J : ℕ} (C : (Fin J → Point2D) → ℝ) (qHat : Fin J → Point2D) : ℝ := C qHat
theorem unsupervisedReward_def {J : ℕ} (C : (Fin J → Point2D) → ℝ) (qHat : Fin J → Point2D) :
    unsupervisedReward C qHat = C qHat := by rfl

theorem supervisedReward_nonneg {J : ℕ} (qStar qHat : Fin J → Point2D) :
    0 ≤ supervisedReward qStar qHat := by
  by_cases h : qHat = qStar
  · rw [h, supervisedReward_self]; exact zero_le_one
  · rw [supervisedReward_of_ne h]

theorem supervisedReward_le_one {J : ℕ} (qStar qHat : Fin J → Point2D) :
    supervisedReward qStar qHat ≤ 1 := by
  by_cases h : qHat = qStar
  · rw [h, supervisedReward_self]
  · rw [supervisedReward_of_ne h]; exact zero_le_one

/-- Whenever the supervised indicator reward equals $1$, the unsupervised coverage-area reward
attains the optimal candidate-set coverage area $C(\{\mathbf{q}_j^*\})$. -/
theorem unsupervisedReward_eq_optimal_of_supervisedReward_eq_one {J : ℕ}
    (C : (Fin J → Point2D) → ℝ) (qStar qHat : Fin J → Point2D)
    (h : supervisedReward qStar qHat = 1) : unsupervisedReward C qHat = C qStar := by
  by_cases heq : qHat = qStar
  · rw [unsupervisedReward_def, heq]
  · rw [supervisedReward_of_ne heq] at h; norm_num at h

/-! ## Section V-A: Boundary Quantization Perimeter Formula (Line 595) -/

/-- Perimeter $2(S_x + S_y)$ of the four side walls $\partial([0, S_x] \times [0, S_y])$. -/
def boundaryPerimeter (Sx Sy : ℝ) : ℝ := 2 * (Sx + Sy)
theorem boundaryPerimeter_def (Sx Sy : ℝ) : boundaryPerimeter Sx Sy = 2 * (Sx + Sy) := by rfl

/-- True uniform boundary quantization count $2(S_x + S_y) / \delta$ for step $\delta > 0$. -/
noncomputable def boundaryQuantizationCount (Sx Sy δ : ℝ) : ℝ := boundaryPerimeter Sx Sy / δ
theorem boundaryQuantizationCount_def (Sx Sy δ : ℝ) :
    boundaryQuantizationCount Sx Sy δ = boundaryPerimeter Sx Sy / δ := by rfl

/-- Boundary quantization count formula $2 S_x S_y / \delta$ stated in Section V-A (line 595). -/
noncomputable def paperBoundaryQuantizationFormula (Sx Sy δ : ℝ) : ℝ := 2 * Sx * Sy / δ
theorem paperBoundaryQuantizationFormula_def (Sx Sy δ : ℝ) :
    paperBoundaryQuantizationFormula Sx Sy δ = 2 * Sx * Sy / δ := by rfl

/-- Counterexample on Table II parameters ($S_x = 10$, $S_y = 10$): for any step $\delta > 0$,
the Section V-A (line 595) formula $2 S_x S_y / \delta = 200 / \delta$ disagrees with the true
boundary quantization count $2(S_x + S_y) / \delta = 40 / \delta$. -/
theorem paperBoundaryQuantizationFormula_ne_true_table2 {δ : ℝ} (hδ : 0 < δ) :
    paperBoundaryQuantizationFormula 10 10 δ ≠ boundaryQuantizationCount 10 10 δ := by
  rw [paperBoundaryQuantizationFormula_def, boundaryQuantizationCount_def, boundaryPerimeter_def]
  intro hEq
  have hmul : 2 * (10 : ℝ) * 10 = 2 * (10 + 10) := by
    have := congrArg (· * δ) hEq
    simpa [div_mul_cancel₀ _ (ne_of_gt hδ)] using this
  norm_num at hmul

/-- Exact coincidence characterization: for any $\delta > 0$, the Section V-A (line 595) formula
$2 S_x S_y / \delta$ equals the true boundary quantization count $2(S_x + S_y) / \delta$ if and
only if $S_x S_y = S_x + S_y$. -/
theorem boundaryQuantizationCount_eq_iff (Sx Sy δ : ℝ) (hδ : 0 < δ) :
    paperBoundaryQuantizationFormula Sx Sy δ = boundaryQuantizationCount Sx Sy δ ↔
      Sx * Sy = Sx + Sy := by
  rw [paperBoundaryQuantizationFormula_def, boundaryQuantizationCount_def, boundaryPerimeter_def]
  constructor
  · intro hEq
    have hmul : 2 * Sx * Sy = 2 * (Sx + Sy) := by
      have := congrArg (· * δ) hEq
      simpa [div_mul_cancel₀ _ (ne_of_gt hδ)] using this
    linarith
  · intro hEq; congr 1; linarith

end Papers.arxiv_2303_11763
