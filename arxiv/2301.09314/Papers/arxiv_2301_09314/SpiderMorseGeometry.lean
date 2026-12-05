module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09314.Basic
public import Papers.arxiv_2301_09314.HookeWorkspace
public import Papers.arxiv_2301_09314.SpiderAtlas

/-!
# Hooke Energy, Proposition 3 Workspace Geometry, and Rational Witness (`arXiv:2301.09314v1`)

This module defines `spiderHookeEnergy` on `SpiderConfiguration`, formulates the Section 2.5
Proposition 3 geometric workspace hypothesis `IsProposition3Spider` (covering `IsThreeHoleSpider`,
non-collinearity of the foot points, the 3 outer-boundary ray intersections, and the 3 unique
outer corners), proves corner uniqueness and strict interior barycentric positivity, establishes
pairwise distinctness of the 9 smooth boundary points and 3 corners, and verifies the concrete
rational witness `example_isProposition3Spider`.

## Main declarations

- `Papers.arxiv_2301_09314.spiderHookeEnergy`: Hooke potential lifted to `SpiderConfiguration`.
- `Papers.arxiv_2301_09314.IsProposition3Spider`: Section 2.5 Proposition 3 workspace
  hypothesis and cyclic $C_3$ rotation symmetry.
- `Papers.arxiv_2301_09314.cornerAB`, `Papers.arxiv_2301_09314.cornerBC`,
  `Papers.arxiv_2301_09314.cornerCA`: the 3 outer corners with exact distances, uniqueness, and
  positive barycentric representation of `centroid A B C - K`.
- `Papers.arxiv_2301_09314.smoothBoundaryPoint`, `Papers.arxiv_2301_09314.cornerPoint`:
  indexed enumerations of the 9 smooth boundary points and 3 corner points with injectivity.
- `Papers.arxiv_2301_09314.example_isProposition3Spider`: concrete rational witness at
  $A = (-4, 0)$, $B = (4, 0)$, $C = (0, 3)$, $a_i = 11/2$, $b_i = 9/2$.

## Source correspondence

- Section 2.5 (`Spider3Leg_Jan12.tex`, lines 233–265; `vrijdag2a.png`): workspace boundary strata,
  special boundary/corner points, and Hooke potential $H \circ \pi$ on $\mathcal{C}$.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace ContDiff Manifold

namespace Papers.arxiv_2301_09314

/-! ### Section 1: Hooke Energy on `SpiderConfiguration` -/

section HookeEnergy

/-- Hooke potential energy lifted to the 3-leg spider configuration space via `spiderProj`. -/
noncomputable def spiderHookeEnergy (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) : ℝ :=
  hookeEnergy A B C (spiderProj c)

/-- Definitional unfolding of `spiderHookeEnergy`. -/
theorem spiderHookeEnergy_def (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    spiderHookeEnergy A B C c = hookeEnergy A B C (spiderProj c) := by
  rfl

/-- Cyclic leg rotation preserves `hookeEnergy`. -/
theorem hookeEnergy_rotate (A B C x : Plane) :
    hookeEnergy B C A x = hookeEnergy A B C x := by
  simp only [hookeEnergy_def]
  ring

/-- Cyclic leg rotation preserves `spiderHookeEnergy`. -/
theorem spiderHookeEnergy_rotate {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    spiderHookeEnergy B C A (rotateConfig c) = spiderHookeEnergy A B C c := by
  rw [spiderHookeEnergy_def, spiderHookeEnergy_def, spiderProj_def, spiderProj_def,
    rotateConfig_X, hookeEnergy_rotate]

/-- `spiderHookeEnergy` is smooth ($C^\infty$) on `SpiderConfiguration`. -/
theorem contMDiff_spiderHookeEnergy (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    [Fact (IsGenericSpider A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ) ∞
      (spiderHookeEnergy A B C (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
        (a₃ := a₃) (b₃ := b₃)) :=
  (contDiff_hookeEnergy A B C).contMDiff.comp (contMDiff_spiderProj A B C a₁ b₁ a₂ b₂ a₃ b₃)

end HookeEnergy

/-! ### Section 2: `IsProposition3Spider` and Smooth Boundary Points -/

section Proposition3Hypothesis

/-- Geometric hypothesis of Section 2.5 Proposition 3 (`Spider3Leg_Jan12.tex`, lines 233–265;
`vrijdag2a.png`): a 3-hole disc workspace around non-collinear foot points `A, B, C` whose three
outer circular arcs intersect `ZA, ZB, ZC` at `circleRayPoint P Z R_P` inside the workspace (with
opposite intersections `circleOppRayPoint P Z R_P` outside) and meet pairwise in three unique outer
corners `K_{AB}, K_{BC}, K_{CA}`. -/
structure IsProposition3Spider (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Prop extends
    IsThreeHoleSpider A B C a₁ b₁ a₂ b₂ a₃ b₃ where
  not_collinear : ¬Collinear ℝ ({A, B, C} : Set Plane)
  outer_ray_A_dist_B :
    dist (circleRayPoint A (centroid A B C) (a₁ + b₁)) B < a₂ + b₂
  outer_ray_A_dist_C :
    dist (circleRayPoint A (centroid A B C) (a₁ + b₁)) C < a₃ + b₃
  outer_ray_B_dist_C :
    dist (circleRayPoint B (centroid A B C) (a₂ + b₂)) C < a₃ + b₃
  outer_ray_B_dist_A :
    dist (circleRayPoint B (centroid A B C) (a₂ + b₂)) A < a₁ + b₁
  outer_ray_C_dist_A :
    dist (circleRayPoint C (centroid A B C) (a₃ + b₃)) A < a₁ + b₁
  outer_ray_C_dist_B :
    dist (circleRayPoint C (centroid A B C) (a₃ + b₃)) B < a₂ + b₂
  outer_opp_A_notMem :
    circleOppRayPoint A (centroid A B C) (a₁ + b₁) ∉
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|
  outer_opp_B_notMem :
    circleOppRayPoint B (centroid A B C) (a₂ + b₂) ∉
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|
  outer_opp_C_notMem :
    circleOppRayPoint C (centroid A B C) (a₃ + b₃) ∉
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|
  corner_AB_unique :
    (dist (EuclideanGeometry.circleInterPos A B (a₁ + b₁) (a₂ + b₂)) C < a₃ + b₃ ∧
      a₃ + b₃ < dist (EuclideanGeometry.circleInterNeg A B (a₁ + b₁) (a₂ + b₂)) C) ∨
    (dist (EuclideanGeometry.circleInterNeg A B (a₁ + b₁) (a₂ + b₂)) C < a₃ + b₃ ∧
      a₃ + b₃ < dist (EuclideanGeometry.circleInterPos A B (a₁ + b₁) (a₂ + b₂)) C)
  corner_BC_unique :
    (dist (EuclideanGeometry.circleInterPos B C (a₂ + b₂) (a₃ + b₃)) A < a₁ + b₁ ∧
      a₁ + b₁ < dist (EuclideanGeometry.circleInterNeg B C (a₂ + b₂) (a₃ + b₃)) A) ∨
    (dist (EuclideanGeometry.circleInterNeg B C (a₂ + b₂) (a₃ + b₃)) A < a₁ + b₁ ∧
      a₁ + b₁ < dist (EuclideanGeometry.circleInterPos B C (a₂ + b₂) (a₃ + b₃)) A)
  corner_CA_unique :
    (dist (EuclideanGeometry.circleInterPos C A (a₃ + b₃) (a₁ + b₁)) B < a₂ + b₂ ∧
      a₂ + b₂ < dist (EuclideanGeometry.circleInterNeg C A (a₃ + b₃) (a₁ + b₁)) B) ∨
    (dist (EuclideanGeometry.circleInterNeg C A (a₃ + b₃) (a₁ + b₁)) B < a₂ + b₂ ∧
      a₂ + b₂ < dist (EuclideanGeometry.circleInterPos C A (a₃ + b₃) (a₁ + b₁)) B)

private lemma centroid_rot (A B C : Plane) : centroid B C A = centroid A B C := by
  simp only [centroid_def]
  congr 1
  abel

private lemma mem_threeHoleWorkspace_rot {A B C X : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hX : X ∈ threeHoleWorkspace B C A (a₂ + b₂) (a₃ + b₃) (a₁ + b₁)
      |a₂ - b₂| |a₃ - b₃| |a₁ - b₁|) :
    X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
  rw [mem_threeHoleWorkspace_iff] at hX ⊢
  tauto

/-- Cyclic $C_3$ leg rotation preserves `IsProposition3Spider`. -/
theorem IsProposition3Spider.rotate {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    IsProposition3Spider B C A a₂ b₂ a₃ b₃ a₁ b₁ where
  toIsThreeHoleSpider := h.toIsThreeHoleSpider.rotate
  not_collinear := by
    have hset : ({B, C, A} : Set Plane) = {A, B, C} := by
      ext x; simp [or_comm, or_left_comm]
    rw [hset]
    exact h.not_collinear
  outer_ray_A_dist_B := by rw [centroid_rot]; exact h.outer_ray_B_dist_C
  outer_ray_A_dist_C := by rw [centroid_rot]; exact h.outer_ray_B_dist_A
  outer_ray_B_dist_C := by rw [centroid_rot]; exact h.outer_ray_C_dist_A
  outer_ray_B_dist_A := by rw [centroid_rot]; exact h.outer_ray_C_dist_B
  outer_ray_C_dist_A := by rw [centroid_rot]; exact h.outer_ray_A_dist_B
  outer_ray_C_dist_B := by rw [centroid_rot]; exact h.outer_ray_A_dist_C
  outer_opp_A_notMem := fun hx ↦ by
    rw [centroid_rot] at hx
    exact h.outer_opp_B_notMem (mem_threeHoleWorkspace_rot hx)
  outer_opp_B_notMem := fun hx ↦ by
    rw [centroid_rot] at hx
    exact h.outer_opp_C_notMem (mem_threeHoleWorkspace_rot hx)
  outer_opp_C_notMem := fun hx ↦ by
    rw [centroid_rot] at hx
    exact h.outer_opp_A_notMem (mem_threeHoleWorkspace_rot hx)
  corner_AB_unique := h.corner_BC_unique
  corner_BC_unique := h.corner_CA_unique
  corner_CA_unique := h.corner_AB_unique

/-- Convert `IsProposition3Spider` into `ThreeHoleHypothesis` centered at `centroid A B C`. -/
theorem IsProposition3Spider.toThreeHoleHypothesis {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    ThreeHoleHypothesis A B C (centroid A B C)
      (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| where
  rA_pos := abs_pos.mpr (sub_ne_zero.mpr h.a₁_ne_b₁)
  rB_pos := abs_pos.mpr (sub_ne_zero.mpr h.a₂_ne_b₂)
  rC_pos := abs_pos.mpr (sub_ne_zero.mpr h.a₃_ne_b₃)
  dist_ZA_lt := h.centroid_A.2
  dist_ZB_lt := h.centroid_B.2
  dist_ZC_lt := h.centroid_C.2
  rA_lt_dist_ZA := h.centroid_A.1
  rB_lt_dist_ZB := h.centroid_B.1
  rC_lt_dist_ZC := h.centroid_C.1
  holes_disjoint_AB := h.disjoint_AB
  holes_disjoint_BC := h.disjoint_BC
  holes_disjoint_CA := h.disjoint_CA
  holeA_in_B := h.hole_A_in_B
  holeA_in_C := h.hole_A_in_C
  holeB_in_A := h.hole_B_in_A
  holeB_in_C := h.hole_B_in_C
  holeC_in_A := h.hole_C_in_A
  holeC_in_B := h.hole_C_in_B

private lemma r_lt_R_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |a - b| < a + b := by
  rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

theorem IsProposition3Spider.outer_ray_A_strict {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    let X := circleRayPoint A (centroid A B C) (a₁ + b₁)
    dist X A = a₁ + b₁ ∧
    |a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂ ∧
    |a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃ := by
  intro X
  have hZA : centroid A B C ≠ A :=
    dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_A.1)
  have hXA : dist X A = a₁ + b₁ :=
    mem_boundaryCircle_iff.mp (circleRayPoint_mem_boundaryCircle (add_pos h.a₁_pos h.b₁_pos).le hZA)
  have htB := dist_triangle X B A
  have htC := dist_triangle X C A
  refine ⟨hXA, ?_, h.outer_ray_A_dist_B, ?_, h.outer_ray_A_dist_C⟩
  · linarith [h.hole_B_in_A]
  · linarith [h.hole_C_in_A]

theorem IsProposition3Spider.outer_ray_A_mem_workspace {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    circleRayPoint A (centroid A B C) (a₁ + b₁) ∈
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
  obtain ⟨hXA, hB1, hB2, hC1, hC2⟩ := h.outer_ray_A_strict
  have hr₁ : |a₁ - b₁| < a₁ + b₁ := r_lt_R_of_pos h.a₁_pos h.b₁_pos
  exact mem_threeHoleWorkspace_iff.mpr
    ⟨by linarith, hXA.le, hB1.le, hB2.le, hC1.le, hC2.le⟩

theorem IsProposition3Spider.inner_ray_A_strict {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    let X := circleRayPoint A (centroid A B C) |a₁ - b₁|
    dist X A = |a₁ - b₁| ∧
    |a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂ ∧
    |a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃ := by
  intro X
  have hZA : centroid A B C ≠ A :=
    dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_A.1)
  have hXA : dist X A = |a₁ - b₁| :=
    mem_boundaryCircle_iff.mp (circleRayPoint_mem_boundaryCircle (abs_nonneg _) hZA)
  have ht1 := dist_triangle A X B
  have ht2 := dist_triangle X A B
  have ht3 := dist_triangle C X A
  have ht4 := dist_triangle X A C
  rw [dist_comm A X] at ht1
  rw [dist_comm C X] at ht3
  refine ⟨hXA, ?_, ?_, ?_, ?_⟩
  · linarith [h.disjoint_AB]
  · linarith [h.hole_A_in_B]
  · linarith [h.disjoint_CA]
  · linarith [h.hole_A_in_C]

theorem IsProposition3Spider.inner_opp_A_strict {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    let X := circleOppRayPoint A (centroid A B C) |a₁ - b₁|
    dist X A = |a₁ - b₁| ∧
    |a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂ ∧
    |a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃ := by
  intro X
  have hZA : centroid A B C ≠ A :=
    dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_A.1)
  have hXA : dist X A = |a₁ - b₁| :=
    mem_boundaryCircle_iff.mp (circleOppRayPoint_mem_boundaryCircle (abs_nonneg _) hZA)
  have ht1 := dist_triangle A X B
  have ht2 := dist_triangle X A B
  have ht3 := dist_triangle C X A
  have ht4 := dist_triangle X A C
  rw [dist_comm A X] at ht1
  rw [dist_comm C X] at ht3
  refine ⟨hXA, ?_, ?_, ?_, ?_⟩
  · linarith [h.disjoint_AB]
  · linarith [h.hole_A_in_B]
  · linarith [h.disjoint_CA]
  · linarith [h.hole_A_in_C]

theorem IsProposition3Spider.inner_ray_A_mem_workspace {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    circleRayPoint A (centroid A B C) |a₁ - b₁| ∈
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| :=
  h.toThreeHoleHypothesis.boundaryCircles_subset_workspace.1
    (circleRayPoint_mem_boundaryCircle (abs_nonneg _)
      (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_A.1)))

theorem IsProposition3Spider.inner_opp_A_mem_workspace {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    circleOppRayPoint A (centroid A B C) |a₁ - b₁| ∈
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| :=
  h.toThreeHoleHypothesis.boundaryCircles_subset_workspace.1
    (circleOppRayPoint_mem_boundaryCircle (abs_nonneg _)
      (dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_A.1)))

end Proposition3Hypothesis

/-! ### Section 3: Outer Corners and Barycentric Positivity -/

section OuterCorners

/-- The unique outer corner point on $\partial D_A(R_1) \cap \partial D_B(R_2)$ lying inside the
third outer disc $D_C(R_3)$. -/
noncomputable def cornerAB (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Plane :=
  if dist (EuclideanGeometry.circleInterPos A B (a₁ + b₁) (a₂ + b₂)) C < a₃ + b₃ then
    EuclideanGeometry.circleInterPos A B (a₁ + b₁) (a₂ + b₂)
  else EuclideanGeometry.circleInterNeg A B (a₁ + b₁) (a₂ + b₂)

/-- Definitional unfolding of `cornerAB`. -/
theorem cornerAB_def (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃ =
      if dist (EuclideanGeometry.circleInterPos A B (a₁ + b₁) (a₂ + b₂)) C < a₃ + b₃ then
        EuclideanGeometry.circleInterPos A B (a₁ + b₁) (a₂ + b₂)
      else EuclideanGeometry.circleInterNeg A B (a₁ + b₁) (a₂ + b₂) := by
  rfl

/-- The unique outer corner point on $\partial D_B(R_2) \cap \partial D_C(R_3)$ lying inside the
first outer disc $D_A(R_1)$. -/
noncomputable def cornerBC (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Plane :=
  cornerAB B C A a₂ b₂ a₃ b₃ a₁ b₁

/-- Definitional unfolding of `cornerBC`. -/
theorem cornerBC_def (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃ = cornerAB B C A a₂ b₂ a₃ b₃ a₁ b₁ := by
  rfl

/-- The unique outer corner point on $\partial D_C(R_3) \cap \partial D_A(R_1)$ lying inside the
second outer disc $D_B(R_2)$. -/
noncomputable def cornerCA (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Plane :=
  cornerAB C A B a₃ b₃ a₁ b₁ a₂ b₂

/-- Definitional unfolding of `cornerCA`. -/
theorem cornerCA_def (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃ = cornerAB C A B a₃ b₃ a₁ b₁ a₂ b₂ := by
  rfl

private lemma strict_inter_of_circleInterPos_ne_circleInterNeg {P Q : Plane} {R₁ R₂ : ℝ}
    (hPQ : P ≠ Q) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hne : EuclideanGeometry.circleInterPos P Q R₁ R₂ ≠
      EuclideanGeometry.circleInterNeg P Q R₁ R₂) :
    |R₁ - R₂| < dist P Q ∧ dist P Q < R₁ + R₂ := by
  set d := dist P Q
  set a := (d ^ 2 + R₁ ^ 2 - R₂ ^ 2) / (2 * d)
  have hd : 0 < d := dist_pos.mpr hPQ
  have hdisc : 0 < R₁ ^ 2 - a ^ 2 := by
    by_contra hle
    push Not at hle
    have hz : Real.sqrt (max 0 (R₁ ^ 2 - a ^ 2)) = 0 := by
      rw [max_eq_left hle, Real.sqrt_zero]
    apply hne
    simp only [EuclideanGeometry.circleInterPos_def, EuclideanGeometry.circleInterNeg_def]
    change P + a • (d⁻¹ • (Q - P)) + Real.sqrt (max 0 (R₁ ^ 2 - a ^ 2)) • _ =
      P + a • (d⁻¹ • (Q - P)) - Real.sqrt (max 0 (R₁ ^ 2 - a ^ 2)) • _
    rw [hz, zero_smul, add_zero, sub_zero]
  have hid : 4 * d ^ 2 * (R₁ ^ 2 - a ^ 2) =
      ((R₁ + R₂) ^ 2 - d ^ 2) * (d ^ 2 - (R₁ - R₂) ^ 2) := by
    dsimp [a]; field_simp [hd.ne']; ring
  have hprod : 0 < ((R₁ + R₂) ^ 2 - d ^ 2) * (d ^ 2 - (R₁ - R₂) ^ 2) := by
    rw [← hid]; positivity
  rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hlt1 : d < R₁ + R₂ := by
      have : d ^ 2 < (R₁ + R₂) ^ 2 := by linarith
      nlinarith
    have hlt2 : |R₁ - R₂| < d := by
      have : |R₁ - R₂| ^ 2 < d ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (R₁ - R₂)]
    exact ⟨hlt2, hlt1⟩
  · exfalso
    have hlt1 : R₁ + R₂ < d := by
      have : (R₁ + R₂) ^ 2 < d ^ 2 := by linarith
      nlinarith
    have hlt2 : d < |R₁ - R₂| := by
      have : d ^ 2 < |R₁ - R₂| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (R₁ - R₂)]
    have htri : |R₁ - R₂| ≤ R₁ + R₂ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith

private lemma cornerAB_pos_ne_neg {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    EuclideanGeometry.circleInterPos A B (a₁ + b₁) (a₂ + b₂) ≠
      EuclideanGeometry.circleInterNeg A B (a₁ + b₁) (a₂ + b₂) := by
  intro heq
  rcases h.corner_AB_unique with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [heq] at h1; linarith
  · rw [heq] at h2; linarith

private lemma cornerAB_dist_bounds {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    dist A B ≠ 0 ∧
      |(a₁ + b₁) - (a₂ + b₂)| < dist A B ∧ dist A B < (a₁ + b₁) + (a₂ + b₂) := by
  have hr1 : 0 < |a₁ - b₁| := abs_pos.mpr (sub_ne_zero.mpr h.a₁_ne_b₁)
  have hr2 : 0 < |a₂ - b₂| := abs_pos.mpr (sub_ne_zero.mpr h.a₂_ne_b₂)
  have hd : 0 < dist A B := lt_trans (add_pos hr1 hr2) h.disjoint_AB
  have hAB : A ≠ B := dist_pos.mp hd
  have hR₁ : 0 < a₁ + b₁ := add_pos h.a₁_pos h.b₁_pos
  have hR₂ : 0 < a₂ + b₂ := add_pos h.a₂_pos h.b₂_pos
  have hst := strict_inter_of_circleInterPos_ne_circleInterNeg hAB hR₁.le hR₂.le
    (cornerAB_pos_ne_neg h)
  exact ⟨hd.ne', hst.1, hst.2⟩

/-- Exact distances from `cornerAB` to `A, B, C`. -/
theorem cornerAB_dist {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    let K := cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃
    dist K A = a₁ + b₁ ∧ dist K B = a₂ + b₂ ∧
      |a₃ - b₃| < dist K C ∧ dist K C < a₃ + b₃ := by
  intro K
  obtain ⟨hd, hlo, hhi⟩ := cornerAB_dist_bounds h
  have hAB : A ≠ B := dist_ne_zero.mp hd
  have hR₁ : 0 ≤ a₁ + b₁ := (add_pos h.a₁_pos h.b₁_pos).le
  have hR₂ : 0 ≤ a₂ + b₂ := (add_pos h.a₂_pos h.b₂_pos).le
  have hKA : dist K A = a₁ + b₁ := by
    dsimp [K, cornerAB]
    split_ifs
    · exact EuclideanGeometry.dist_circleInterPos_left hAB hR₁ hR₂ hlo.le hhi.le
    · exact EuclideanGeometry.dist_circleInterNeg_left hAB hR₁ hR₂ hlo.le hhi.le
  have hKB : dist K B = a₂ + b₂ := by
    dsimp [K, cornerAB]
    split_ifs
    · exact EuclideanGeometry.dist_circleInterPos_right hAB hR₁ hR₂ hlo.le hhi.le
    · exact EuclideanGeometry.dist_circleInterNeg_right hAB hR₁ hR₂ hlo.le hhi.le
  have hKC_lt : dist K C < a₃ + b₃ := by
    dsimp [K, cornerAB]
    rcases h.corner_AB_unique with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;>
      first | exact h1 | linarith
  have hr₃_lt : |a₃ - b₃| < dist K C := by
    have ht := dist_triangle K C A
    linarith [h.hole_C_in_A]
  exact ⟨hKA, hKB, hr₃_lt, hKC_lt⟩

/-- `cornerAB` belongs to the 3-hole workspace. -/
theorem cornerAB_mem_workspace {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃ ∈
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
  obtain ⟨hKA, hKB, hKC1, hKC2⟩ := cornerAB_dist h
  have hr₁ : |a₁ - b₁| < a₁ + b₁ := r_lt_R_of_pos h.a₁_pos h.b₁_pos
  have hr₂ : |a₂ - b₂| < a₂ + b₂ := r_lt_R_of_pos h.a₂_pos h.b₂_pos
  exact mem_threeHoleWorkspace_iff.mpr
    ⟨by linarith, hKA.le, by linarith, hKB.le, hKC1.le, hKC2.le⟩

/-- `cornerAB` is the unique workspace point on $\partial D_A(R_1) \cap \partial D_B(R_2)$. -/
theorem eq_cornerAB_of_mem_workspace {A B C X : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (hX : X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|)
    (hXA : dist X A = a₁ + b₁) (hXB : dist X B = a₂ + b₂) :
    X = cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃ := by
  have hAB : A ≠ B := dist_ne_zero.mp (cornerAB_dist_bounds h).1
  have hXC : dist X C ≤ a₃ + b₃ := (mem_threeHoleWorkspace_iff.mp hX).2.2.2.2.2
  rw [cornerAB_def]
  rcases EuclideanGeometry.eq_circleInterPos_or_circleInterNeg_of_dist_eq hAB hXA hXB with rfl | rfl
  · rcases h.corner_AB_unique with ⟨h1, _⟩ | ⟨_, h2⟩ <;> split_ifs <;> first | rfl | linarith
  · rcases h.corner_AB_unique with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> first | rfl | linarith

/-- Exact distances from `cornerBC` to `A, B, C`. -/
theorem cornerBC_dist {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    let K := cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃
    |a₁ - b₁| < dist K A ∧ dist K A < a₁ + b₁ ∧
      dist K B = a₂ + b₂ ∧ dist K C = a₃ + b₃ := by
  obtain ⟨hKB, hKC, hKA1, hKA2⟩ := cornerAB_dist h.rotate
  exact ⟨hKA1, hKA2, hKB, hKC⟩

/-- `cornerBC` belongs to the 3-hole workspace. -/
theorem cornerBC_mem_workspace {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃ ∈
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| :=
  mem_threeHoleWorkspace_rot (cornerAB_mem_workspace h.rotate)

/-- `cornerBC` is the unique workspace point on $\partial D_B(R_2) \cap \partial D_C(R_3)$. -/
theorem eq_cornerBC_of_mem_workspace {A B C X : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (hX : X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|)
    (hXB : dist X B = a₂ + b₂) (hXC : dist X C = a₃ + b₃) :
    X = cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃ :=
  eq_cornerAB_of_mem_workspace h.rotate (mem_threeHoleWorkspace_rot (mem_threeHoleWorkspace_rot hX))
    hXB hXC

/-- Exact distances from `cornerCA` to `A, B, C`. -/
theorem cornerCA_dist {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    let K := cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃
    dist K A = a₁ + b₁ ∧ |a₂ - b₂| < dist K B ∧ dist K B < a₂ + b₂ ∧
      dist K C = a₃ + b₃ := by
  obtain ⟨hKC, hKA, hKB1, hKB2⟩ := cornerAB_dist h.rotate.rotate
  exact ⟨hKA, hKB1, hKB2, hKC⟩

/-- `cornerCA` belongs to the 3-hole workspace. -/
theorem cornerCA_mem_workspace {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃ ∈
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| :=
  mem_threeHoleWorkspace_rot (mem_threeHoleWorkspace_rot (cornerAB_mem_workspace h.rotate.rotate))

/-- `cornerCA` is the unique workspace point on $\partial D_C(R_3) \cap \partial D_A(R_1)$. -/
theorem eq_cornerCA_of_mem_workspace {A B C X : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃)
    (hX : X ∈ threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      |a₁ - b₁| |a₂ - b₂| |a₃ - b₃|)
    (hXC : dist X C = a₃ + b₃) (hXA : dist X A = a₁ + b₁) :
    X = cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃ :=
  eq_cornerAB_of_mem_workspace h.rotate.rotate (mem_threeHoleWorkspace_rot hX) hXC hXA

private lemma planarCross_neg_left (u v : Plane) :
    EuclideanGeometry.planarCross (-u) v = -EuclideanGeometry.planarCross u v := by
  simp only [EuclideanGeometry.planarCross_def, PiLp.neg_apply]
  ring

private lemma planarCross_neg_right (u v : Plane) :
    EuclideanGeometry.planarCross u (-v) = -EuclideanGeometry.planarCross u v := by
  simp only [EuclideanGeometry.planarCross_def, PiLp.neg_apply]
  ring

private lemma planarCross_decomp {u : Plane} (hu : ‖u‖ = 1) (a b c d : ℝ) :
    EuclideanGeometry.planarCross (a • u + b • EuclideanGeometry.rot90 u)
      (c • u + d • EuclideanGeometry.rot90 u) = a * d - b * c := by
  simp only [EuclideanGeometry.planarCross_add_left, EuclideanGeometry.planarCross_add_right,
    EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
    EuclideanGeometry.planarCross_self, EuclideanGeometry.planarCross_self_rot90, hu, one_pow,
    EuclideanGeometry.planarCross_antisymm (EuclideanGeometry.rot90 u) u]
  ring

private lemma planarCross_cramer (v₁ v₂ w : Plane) :
    EuclideanGeometry.planarCross v₁ v₂ • w =
      EuclideanGeometry.planarCross w v₂ • v₁ + EuclideanGeometry.planarCross v₁ w • v₂ := by
  ext i
  rcases i with ⟨i, hi⟩
  interval_cases i <;> simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    EuclideanGeometry.planarCross_def, Fin.mk_zero, Fin.mk_one] <;> ring

private lemma chord_unit_norm {P Q : Plane} (hPQ : P ≠ Q) :
    ‖(dist P Q)⁻¹ • (Q - P)‖ = 1 := by
  have hd : 0 < dist P Q := dist_pos.mpr hPQ
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm, dist_comm Q P,
    inv_mul_cancel₀ hd.ne']

private lemma planarCross_ray_corner_pos {P Q K Z : Plane} {R₁ R₂ sgn : ℝ}
    (hsgn : sgn ^ 2 = 1) (hPQ : P ≠ Q) (hR₁ : 0 < R₁) (hZP : Z ≠ P)
    (hKP : dist K P = R₁) (hKQ : dist K Q = R₂)
    (hXQ : dist (circleRayPoint P Z R₁) Q < R₂)
    (hK_side : 0 < sgn * EuclideanGeometry.planarCross (Q - P) (K - P))
    (hZ_side : 0 < sgn * EuclideanGeometry.planarCross (Q - P) (Z - P)) :
    0 < sgn * EuclideanGeometry.planarCross (Z - P) (K - P) := by
  let d := dist P Q
  have hd : 0 < d := dist_pos.mpr hPQ
  let u := d⁻¹ • (Q - P)
  have hu : ‖u‖ = 1 := chord_unit_norm hPQ
  have hdu : Q - P = d • u := by
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  let X := circleRayPoint P Z R₁
  have hXP : dist X P = R₁ :=
    mem_boundaryCircle_iff.mp (circleRayPoint_mem_boundaryCircle hR₁.le hZP)
  have hXZ : X - P = (R₁ / dist Z P) • (Z - P) := by
    simp [X, circleRayPoint_def]
  have hrZ : 0 < R₁ / dist Z P := div_pos hR₁ (dist_pos.mpr hZP)
  let xK := R₁⁻¹ * ⟪K - P, u⟫
  let yK := R₁⁻¹ * (sgn * ⟪K - P, EuclideanGeometry.rot90 u⟫)
  let xZ := R₁⁻¹ * ⟪X - P, u⟫
  let yZ := R₁⁻¹ * (sgn * ⟪X - P, EuclideanGeometry.rot90 u⟫)
  have hsqK : xK ^ 2 + yK ^ 2 = 1 := by
    have hpy := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu (K - P)
    rw [← dist_eq_norm, hKP] at hpy
    dsimp [xK, yK]
    have h1 : (R₁⁻¹ * ⟪K - P, u⟫) ^ 2 + (R₁⁻¹ * (sgn * ⟪K - P, EuclideanGeometry.rot90 u⟫)) ^ 2 =
        R₁⁻¹ ^ 2 * (⟪K - P, u⟫ ^ 2 + sgn ^ 2 * ⟪K - P, EuclideanGeometry.rot90 u⟫ ^ 2) := by
      ring
    rw [h1, hsgn, one_mul, ← hpy, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hR₁.ne')]
  have hsqZ : xZ ^ 2 + yZ ^ 2 = 1 := by
    have hpy := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu (X - P)
    rw [← dist_eq_norm, hXP] at hpy
    dsimp [xZ, yZ]
    have h1 : (R₁⁻¹ * ⟪X - P, u⟫) ^ 2 + (R₁⁻¹ * (sgn * ⟪X - P, EuclideanGeometry.rot90 u⟫)) ^ 2 =
        R₁⁻¹ ^ 2 * (⟪X - P, u⟫ ^ 2 + sgn ^ 2 * ⟪X - P, EuclideanGeometry.rot90 u⟫ ^ 2) := by
      ring
    rw [h1, hsgn, one_mul, ← hpy, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hR₁.ne')]
  have hyK_pos : 0 < yK := by
    have hcr : sgn * EuclideanGeometry.planarCross (Q - P) (K - P) = (d * R₁) * yK := by
      rw [hdu, EuclideanGeometry.planarCross_smul_left,
        EuclideanGeometry.planarCross_eq_inner_rot90, real_inner_comm]
      dsimp [yK]; field_simp [hR₁.ne']
    rw [hcr] at hK_side
    exact pos_of_mul_pos_right hK_side (mul_pos hd hR₁).le
  have hyZ_pos : 0 < yZ := by
    have hX_side : 0 < sgn * EuclideanGeometry.planarCross (Q - P) (X - P) := by
      rw [hXZ, EuclideanGeometry.planarCross_smul_right]
      have : sgn * (R₁ / dist Z P * EuclideanGeometry.planarCross (Q - P) (Z - P)) =
          (R₁ / dist Z P) * (sgn * EuclideanGeometry.planarCross (Q - P) (Z - P)) := by ring
      rw [this]
      exact mul_pos hrZ hZ_side
    have hcr : sgn * EuclideanGeometry.planarCross (Q - P) (X - P) = (d * R₁) * yZ := by
      rw [hdu, EuclideanGeometry.planarCross_smul_left,
        EuclideanGeometry.planarCross_eq_inner_rot90, real_inner_comm]
      dsimp [yZ]; field_simp [hR₁.ne']
    rw [hcr] at hX_side
    exact pos_of_mul_pos_right hX_side (mul_pos hd hR₁).le
  have hxK_lt_xZ : xK < xZ := by
    have hsq_lt : dist X Q ^ 2 < dist K Q ^ 2 := by
      rw [hKQ]; exact sq_lt_sq' (by linarith [dist_nonneg (x := X) (y := Q)]) hXQ
    have hX_sq : dist X Q ^ 2 = R₁ ^ 2 - 2 * ⟪X - P, Q - P⟫ + d ^ 2 := by
      rw [dist_eq_norm, show X - Q = (X - P) - (Q - P) by abel, norm_sub_sq_real,
        ← dist_eq_norm, ← dist_eq_norm, hXP, dist_comm Q P]
    have hK_sq : dist K Q ^ 2 = R₁ ^ 2 - 2 * ⟪K - P, Q - P⟫ + d ^ 2 := by
      rw [dist_eq_norm, show K - Q = (K - P) - (Q - P) by abel, norm_sub_sq_real,
        ← dist_eq_norm, ← dist_eq_norm, hKP, dist_comm Q P]
    have hin_lt : ⟪K - P, Q - P⟫ < ⟪X - P, Q - P⟫ := by linarith
    have h1 : ⟪K - P, Q - P⟫ = d * R₁ * xK := by
      rw [hdu, real_inner_smul_right]; dsimp [xK]; field_simp [hR₁.ne']
    have h2 : ⟪X - P, Q - P⟫ = d * R₁ * xZ := by
      rw [hdu, real_inner_smul_right]; dsimp [xZ]; field_simp [hR₁.ne']
    rw [h1, h2] at hin_lt
    nlinarith [mul_pos hd hR₁]
  have hsemi : (yK + yZ) * (yK * xZ - xK * yZ) = (xZ - xK) * (1 + xK * xZ + yK * yZ) := by
    linear_combination xZ * hsqK - xK * hsqZ
  have hpos2 : 2 * (1 + xK * xZ + yK * yZ) = (xK + xZ) ^ 2 + (yK + yZ) ^ 2 := by
    linear_combination -hsqK - hsqZ
  have hpos_sum : 0 < 1 + xK * xZ + yK * yZ := by
    have hsq_pos : 0 < (xK + xZ) ^ 2 + (yK + yZ) ^ 2 := by nlinarith
    linarith
  have hcross_unit : 0 < yK * xZ - xK * yZ := by nlinarith
  have hdecX := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu (X - P)
  have hdecK := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu (K - P)
  have hX_eq : X - P = (R₁ * xZ) • u + (R₁ * (sgn * yZ)) • EuclideanGeometry.rot90 u := by
    have h1 : R₁ * xZ = ⟪X - P, u⟫ := by dsimp [xZ]; field_simp [hR₁.ne']
    have h2 : R₁ * (sgn * yZ) = ⟪X - P, EuclideanGeometry.rot90 u⟫ := by
      dsimp [yZ]
      calc
        R₁ * (sgn * (R₁⁻¹ * (sgn * ⟪X - P, EuclideanGeometry.rot90 u⟫)))
            = (R₁ * R₁⁻¹) * sgn ^ 2 * ⟪X - P, EuclideanGeometry.rot90 u⟫ := by ring
        _ = ⟪X - P, EuclideanGeometry.rot90 u⟫ := by
            rw [mul_inv_cancel₀ hR₁.ne', hsgn, one_mul, one_mul]
    rw [h1, h2]
    exact hdecX
  have hK_eq : K - P = (R₁ * xK) • u + (R₁ * (sgn * yK)) • EuclideanGeometry.rot90 u := by
    have h1 : R₁ * xK = ⟪K - P, u⟫ := by dsimp [xK]; field_simp [hR₁.ne']
    have h2 : R₁ * (sgn * yK) = ⟪K - P, EuclideanGeometry.rot90 u⟫ := by
      dsimp [yK]
      calc
        R₁ * (sgn * (R₁⁻¹ * (sgn * ⟪K - P, EuclideanGeometry.rot90 u⟫)))
            = (R₁ * R₁⁻¹) * sgn ^ 2 * ⟪K - P, EuclideanGeometry.rot90 u⟫ := by ring
        _ = ⟪K - P, EuclideanGeometry.rot90 u⟫ := by
            rw [mul_inv_cancel₀ hR₁.ne', hsgn, one_mul, one_mul]
    rw [h1, h2]
    exact hdecK
  have hcr_XK : sgn * EuclideanGeometry.planarCross (X - P) (K - P) =
      R₁ ^ 2 * (yK * xZ - xK * yZ) := by
    rw [hX_eq, hK_eq, planarCross_decomp hu]
    linear_combination (R₁ ^ 2 * (xZ * yK - yZ * xK)) * hsgn
  have hX_pos : 0 < sgn * EuclideanGeometry.planarCross (X - P) (K - P) := by
    rw [hcr_XK]; exact mul_pos (sq_pos_of_pos hR₁) hcross_unit
  rw [hXZ, EuclideanGeometry.planarCross_smul_left] at hX_pos
  have heq : sgn * (R₁ / dist Z P * EuclideanGeometry.planarCross (Z - P) (K - P)) =
      (R₁ / dist Z P) * (sgn * EuclideanGeometry.planarCross (Z - P) (K - P)) := by ring
  rw [heq] at hX_pos
  exact pos_of_mul_pos_right hX_pos hrZ.le

/-- Strict positive barycentric coordinates for `centroid A B C - K` in `(A - K, B - K)` at
`K = cornerAB`. -/
theorem cornerAB_centroid_barycentric {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    let K := cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃
    ∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧
      centroid A B C - K = lam₁ • (A - K) + lam₂ • (B - K) := by
  intro K
  set Z := centroid A B C
  set R₁ := a₁ + b₁
  set R₂ := a₂ + b₂
  set R₃ := a₃ + b₃
  have hR₁ : 0 < R₁ := add_pos h.a₁_pos h.b₁_pos
  have hR₂ : 0 < R₂ := add_pos h.a₂_pos h.b₂_pos
  have hAB : A ≠ B := dist_ne_zero.mp (cornerAB_dist_bounds h).1
  have hZA : Z ≠ A := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_A.1)
  have hZB : Z ≠ B := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_B.1)
  have hKC : dist K C < R₃ := (cornerAB_dist h).2.2.2
  let K' :=
    if dist (EuclideanGeometry.circleInterPos A B R₁ R₂) C < R₃ then
      EuclideanGeometry.circleInterNeg A B R₁ R₂
    else EuclideanGeometry.circleInterPos A B R₁ R₂
  let sK : ℝ := if dist (EuclideanGeometry.circleInterPos A B R₁ R₂) C < R₃ then 1 else -1
  have hsK : sK ^ 2 = 1 := by dsimp [sK]; split_ifs <;> norm_num
  have hR₃_K' : R₃ < dist K' C := by
    dsimp only [K', R₁, R₂, R₃]
    rcases h.corner_AB_unique with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> first | exact h2 | linarith
  set d := dist A B
  have hd : 0 < d := dist_pos.mpr hAB
  let u := d⁻¹ • (B - A)
  have hu : ‖u‖ = 1 := chord_unit_norm hAB
  have hdu : B - A = d • u := by
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  set a := (d ^ 2 + R₁ ^ 2 - R₂ ^ 2) / (2 * d)
  set hh := Real.sqrt (max 0 (R₁ ^ 2 - a ^ 2))
  have hh_pos : 0 < hh := by
    have hK_ne : K ≠ K' := fun heq ↦ by rw [heq] at hKC; linarith
    dsimp [K, K', cornerAB, hh, a, d] at hK_ne ⊢
    by_contra hle
    have h0 : Real.sqrt (max 0 (R₁ ^ 2 - ((dist A B ^ 2 + R₁ ^ 2 - R₂ ^ 2) /
        (2 * dist A B)) ^ 2)) = 0 := le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
    apply hK_ne
    split_ifs <;> simp only [EuclideanGeometry.circleInterPos_def,
      EuclideanGeometry.circleInterNeg_def] <;> rw [h0, zero_smul, add_zero, sub_zero]
  let M := A + a • u
  have hK_eq : K = M + (sK * hh) • EuclideanGeometry.rot90 u := by
    dsimp only [K, cornerAB, M, sK, hh, a, u, d, R₁, R₂, R₃]
    split_ifs <;> simp only [EuclideanGeometry.circleInterPos_def,
      EuclideanGeometry.circleInterNeg_def] <;> module
  have hK'_eq : K' = M - (sK * hh) • EuclideanGeometry.rot90 u := by
    dsimp only [K', M, sK, hh, a, u, d, R₁, R₂, R₃]
    split_ifs <;> simp only [EuclideanGeometry.circleInterPos_def,
      EuclideanGeometry.circleInterNeg_def] <;> module
  have hC_sq_lt : dist K C ^ 2 < dist K' C ^ 2 := by
    have : dist K C < dist K' C := hKC.trans hR₃_K'
    exact sq_lt_sq' (by linarith [dist_nonneg (x := K) (y := C)]) this
  have hK_diff : dist K C ^ 2 - dist K' C ^ 2 =
      4 * sK * hh * ⟪M - C, EuclideanGeometry.rot90 u⟫ := by
    set v := (sK * hh) • EuclideanGeometry.rot90 u
    have h1 : dist K C ^ 2 = ‖M - C‖ ^ 2 + 2 * ⟪M - C, v⟫ + ‖v‖ ^ 2 := by
      rw [dist_eq_norm, hK_eq, show M + v - C = (M - C) + v by abel, norm_add_sq_real]
    have h2 : dist K' C ^ 2 = ‖M - C‖ ^ 2 - 2 * ⟪M - C, v⟫ + ‖v‖ ^ 2 := by
      rw [dist_eq_norm, hK'_eq, show M - v - C = (M - C) - v by abel, norm_sub_sq_real]
    have hin : ⟪M - C, v⟫ = (sK * hh) * ⟪M - C, EuclideanGeometry.rot90 u⟫ := by
      simp only [v, inner_smul_right]
    linarith
  have hMC_inner : ⟪M - C, EuclideanGeometry.rot90 u⟫ =
      -d⁻¹ * EuclideanGeometry.planarCross (B - A) (C - A) := by
    have hMA : M - C = (A - C) + a • u := by dsimp [M]; abel
    have hAC_cr : ⟪A - C, EuclideanGeometry.rot90 u⟫ =
        -d⁻¹ * EuclideanGeometry.planarCross (B - A) (C - A) := by
      rw [real_inner_comm, ← EuclideanGeometry.planarCross_eq_inner_rot90]
      have hu_def : u = d⁻¹ • (B - A) := rfl
      rw [hu_def, show A - C = -(C - A) by abel, EuclideanGeometry.planarCross_smul_left,
        planarCross_neg_right]
      ring
    rw [hMA, inner_add_left, real_inner_smul_left, EuclideanGeometry.inner_self_rot90,
      mul_zero, add_zero, hAC_cr]
  rw [hMC_inner] at hK_diff
  have hC_side : 0 < sK * EuclideanGeometry.planarCross (B - A) (C - A) := by
    have hlt : 4 * sK * hh * (-d⁻¹ * EuclideanGeometry.planarCross (B - A) (C - A)) < 0 := by
      linarith
    have hpos : 0 < (4 * hh * d⁻¹) * (sK * EuclideanGeometry.planarCross (B - A) (C - A)) := by
      linarith
    exact pos_of_mul_pos_right hpos (by positivity)
  have hZ_side : 0 < sK * EuclideanGeometry.planarCross (B - A) (Z - A) := by
    have hZA_eq : Z - A = (3 : ℝ)⁻¹ • ((B - A) + (C - A)) := centroid_sub_eq A B C
    rw [hZA_eq, EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_add_right,
      EuclideanGeometry.planarCross_self, zero_add]
    have : sK * ((3 : ℝ)⁻¹ * EuclideanGeometry.planarCross (B - A) (C - A)) =
        (3 : ℝ)⁻¹ * (sK * EuclideanGeometry.planarCross (B - A) (C - A)) := by ring
    rw [this]
    exact mul_pos (by norm_num) hC_side
  have hK_side : 0 < sK * EuclideanGeometry.planarCross (B - A) (K - A) := by
    have hKA_eq : K - A = a • u + (sK * hh) • EuclideanGeometry.rot90 u := by
      rw [hK_eq]; dsimp [M]; abel
    have hcr : EuclideanGeometry.planarCross (B - A) (K - A) = d * (sK * hh) := by
      rw [hKA_eq, hdu, EuclideanGeometry.planarCross_add_right,
        EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
        EuclideanGeometry.planarCross_self, mul_zero, mul_zero, zero_add,
        EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
        EuclideanGeometry.planarCross_self_rot90, hu, one_pow, mul_one]
    rw [hcr, show sK * (d * (sK * hh)) = d * hh * sK ^ 2 by ring, hsK, mul_one]
    exact mul_pos hd hh_pos
  have hAK_ZK : 0 < sK * EuclideanGeometry.planarCross (A - K) (Z - K) := by
    have hpos := planarCross_ray_corner_pos hsK hAB hR₁ hZA (cornerAB_dist h).1
      (cornerAB_dist h).2.1 h.outer_ray_A_dist_B hK_side hZ_side
    have hcr : EuclideanGeometry.planarCross (A - K) (Z - K) =
        EuclideanGeometry.planarCross (Z - A) (K - A) := by
      rw [show A - K = -(K - A) by abel,
        show Z - K = (Z - A) - (K - A) by abel,
        planarCross_neg_left, EuclideanGeometry.planarCross_sub_right,
        EuclideanGeometry.planarCross_self, sub_zero,
        EuclideanGeometry.planarCross_antisymm (K - A) (Z - A), neg_neg]
    rwa [hcr]
  have hZK_BK : 0 < sK * EuclideanGeometry.planarCross (Z - K) (B - K) := by
    have hK_side' : 0 < (-sK) * EuclideanGeometry.planarCross (A - B) (K - B) := by
      have hcr : EuclideanGeometry.planarCross (A - B) (K - B) =
          -EuclideanGeometry.planarCross (B - A) (K - A) := by
        rw [show A - B = -(B - A) by abel, show K - B = (K - A) - (B - A) by abel,
          planarCross_neg_left, EuclideanGeometry.planarCross_sub_right,
          EuclideanGeometry.planarCross_self, sub_zero]
      rw [hcr]; nlinarith
    have hZ_side' : 0 < (-sK) * EuclideanGeometry.planarCross (A - B) (Z - B) := by
      have hcr : EuclideanGeometry.planarCross (A - B) (Z - B) =
          -EuclideanGeometry.planarCross (B - A) (Z - A) := by
        rw [show A - B = -(B - A) by abel, show Z - B = (Z - A) - (B - A) by abel,
          planarCross_neg_left, EuclideanGeometry.planarCross_sub_right,
          EuclideanGeometry.planarCross_self, sub_zero]
      rw [hcr]; nlinarith
    have hpos := planarCross_ray_corner_pos (sgn := -sK) (by linear_combination hsK) hAB.symm hR₂
      hZB (cornerAB_dist h).2.1 (cornerAB_dist h).1 h.outer_ray_B_dist_A hK_side' hZ_side'
    have hcr : EuclideanGeometry.planarCross (Z - B) (K - B) =
        -EuclideanGeometry.planarCross (Z - K) (B - K) := by
      rw [show Z - B = (Z - K) - (B - K) by abel, show K - B = -(B - K) by abel,
        planarCross_neg_right, EuclideanGeometry.planarCross_sub_left,
        EuclideanGeometry.planarCross_self, sub_zero]
    rw [hcr] at hpos
    nlinarith
  have hAK_BK : 0 < sK * EuclideanGeometry.planarCross (A - K) (B - K) := by
    have hcr : EuclideanGeometry.planarCross (A - K) (B - K) =
        EuclideanGeometry.planarCross (B - A) (K - A) := by
      rw [show A - K = -(K - A) by abel, show B - K = (B - A) - (K - A) by abel,
        planarCross_neg_left, EuclideanGeometry.planarCross_sub_right,
        EuclideanGeometry.planarCross_self, sub_zero,
        EuclideanGeometry.planarCross_antisymm (K - A) (B - A), neg_neg]
    rwa [hcr]
  let Δ := sK * EuclideanGeometry.planarCross (A - K) (B - K)
  refine ⟨(sK * EuclideanGeometry.planarCross (Z - K) (B - K)) / Δ,
    (sK * EuclideanGeometry.planarCross (A - K) (Z - K)) / Δ,
    div_pos hZK_BK hAK_BK, div_pos hAK_ZK hAK_BK, ?_⟩
  have hcram := congrArg (sK • ·) (planarCross_cramer (A - K) (B - K) (Z - K))
  rw [smul_smul, smul_add, smul_smul, smul_smul] at hcram
  have hvec := congrArg (Δ⁻¹ • ·) hcram
  rw [smul_smul, inv_mul_cancel₀ hAK_BK.ne', one_smul, smul_add, smul_smul, smul_smul] at hvec
  simpa only [div_eq_inv_mul, Δ] using hvec

/-- Cyclic counterpart of `cornerAB_centroid_barycentric` at `cornerBC`. -/
theorem cornerBC_centroid_barycentric {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    let K := cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃
    ∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧
      centroid A B C - K = lam₁ • (B - K) + lam₂ • (C - K) := by
  simpa only [centroid_rot, cornerBC_def] using cornerAB_centroid_barycentric h.rotate

/-- Cyclic counterpart of `cornerAB_centroid_barycentric` at `cornerCA`. -/
theorem cornerCA_centroid_barycentric {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    let K := cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃
    ∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧
      centroid A B C - K = lam₁ • (C - K) + lam₂ • (A - K) := by
  simpa only [centroid_rot, cornerCA_def] using cornerAB_centroid_barycentric h.rotate.rotate

end OuterCorners

/-! ### Section 4: Indexed Special Boundary and Corner Strata -/

section BoundaryEnumeration

/-- Indexed enumeration of the 9 smooth boundary saddle projections in the workspace. -/
noncomputable def smoothBoundaryPoint (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Fin 9 → Plane :=
  let Z := centroid A B C
  ![circleRayPoint A Z (a₁ + b₁), circleRayPoint A Z |a₁ - b₁|, circleOppRayPoint A Z |a₁ - b₁|,
    circleRayPoint B Z (a₂ + b₂), circleRayPoint B Z |a₂ - b₂|, circleOppRayPoint B Z |a₂ - b₂|,
    circleRayPoint C Z (a₃ + b₃), circleRayPoint C Z |a₃ - b₃|, circleOppRayPoint C Z |a₃ - b₃|]

/-- Definitional unfolding of `smoothBoundaryPoint`. -/
theorem smoothBoundaryPoint_def (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (i : Fin 9) :
    smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i =
      let Z := centroid A B C
      ![circleRayPoint A Z (a₁ + b₁), circleRayPoint A Z |a₁ - b₁|,
        circleOppRayPoint A Z |a₁ - b₁|,
        circleRayPoint B Z (a₂ + b₂), circleRayPoint B Z |a₂ - b₂|,
        circleOppRayPoint B Z |a₂ - b₂|,
        circleRayPoint C Z (a₃ + b₃), circleRayPoint C Z |a₃ - b₃|,
        circleOppRayPoint C Z |a₃ - b₃|] i := by
  rfl

/-- Indexed enumeration of the 3 outer corner points in the workspace. -/
noncomputable def cornerPoint (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : Fin 3 → Plane :=
  ![cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃,
    cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃,
    cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃]

/-- Definitional unfolding of `cornerPoint`. -/
theorem cornerPoint_def (A B C : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (i : Fin 3) :
    cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i =
      ![cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃,
        cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃,
        cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃] i := by
  rfl

/-- Exact 1-leg boundary conditions satisfied by each of the 9 smooth boundary points. -/
theorem smoothBoundaryPoint_stratum {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) (i : Fin 9) :
    let X := smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i
    ((dist X A = |a₁ - b₁| ∨ dist X A = a₁ + b₁) ∧
      (|a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂) ∧
      (|a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃)) ∨
    ((dist X B = |a₂ - b₂| ∨ dist X B = a₂ + b₂) ∧
      (|a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃) ∧
      (|a₁ - b₁| < dist X A ∧ dist X A < a₁ + b₁)) ∨
    ((dist X C = |a₃ - b₃| ∨ dist X C = a₃ + b₃) ∧
      (|a₁ - b₁| < dist X A ∧ dist X A < a₁ + b₁) ∧
      (|a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂)) := by
  have h1 := h.outer_ray_A_strict
  have h2 := h.inner_ray_A_strict
  have h3 := h.inner_opp_A_strict
  have h4 := h.rotate.outer_ray_A_strict
  have h5 := h.rotate.inner_ray_A_strict
  have h6 := h.rotate.inner_opp_A_strict
  have h7 := h.rotate.rotate.outer_ray_A_strict
  have h8 := h.rotate.rotate.inner_ray_A_strict
  have h9 := h.rotate.rotate.inner_opp_A_strict
  simp only [centroid_rot] at h4 h5 h6 h7 h8 h9
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact Or.inl ⟨Or.inr h1.1, ⟨h1.2.1, h1.2.2.1⟩, ⟨h1.2.2.2.1, h1.2.2.2.2⟩⟩
  · exact Or.inl ⟨Or.inl h2.1, ⟨h2.2.1, h2.2.2.1⟩, ⟨h2.2.2.2.1, h2.2.2.2.2⟩⟩
  · exact Or.inl ⟨Or.inl h3.1, ⟨h3.2.1, h3.2.2.1⟩, ⟨h3.2.2.2.1, h3.2.2.2.2⟩⟩
  · exact Or.inr (Or.inl ⟨Or.inr h4.1, ⟨h4.2.1, h4.2.2.1⟩, ⟨h4.2.2.2.1, h4.2.2.2.2⟩⟩)
  · exact Or.inr (Or.inl ⟨Or.inl h5.1, ⟨h5.2.1, h5.2.2.1⟩, ⟨h5.2.2.2.1, h5.2.2.2.2⟩⟩)
  · exact Or.inr (Or.inl ⟨Or.inl h6.1, ⟨h6.2.1, h6.2.2.1⟩, ⟨h6.2.2.2.1, h6.2.2.2.2⟩⟩)
  · exact Or.inr (Or.inr ⟨Or.inr h7.1, ⟨h7.2.1, h7.2.2.1⟩, ⟨h7.2.2.2.1, h7.2.2.2.2⟩⟩)
  · exact Or.inr (Or.inr ⟨Or.inl h8.1, ⟨h8.2.1, h8.2.2.1⟩, ⟨h8.2.2.2.1, h8.2.2.2.2⟩⟩)
  · exact Or.inr (Or.inr ⟨Or.inl h9.1, ⟨h9.2.1, h9.2.2.1⟩, ⟨h9.2.2.2.1, h9.2.2.2.2⟩⟩)

/-- Every smooth boundary point lies in `threeHoleWorkspace`. -/
theorem smoothBoundaryPoint_mem_workspace {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) (i : Fin 9) :
    smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i ∈
      threeHoleWorkspace A B C (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
        |a₁ - b₁| |a₂ - b₂| |a₃ - b₃| := by
  have hr₁ := r_lt_R_of_pos h.a₁_pos h.b₁_pos
  have hr₂ := r_lt_R_of_pos h.a₂_pos h.b₂_pos
  have hr₃ := r_lt_R_of_pos h.a₃_pos h.b₃_pos
  rcases smoothBoundaryPoint_stratum h i with
    ⟨hA | hA, hB, hC⟩ | ⟨hB | hB, hC, hA⟩ | ⟨hC | hC, hA, hB⟩ <;>
    rw [mem_threeHoleWorkspace_iff] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The 9 smooth boundary points are pairwise distinct. -/
theorem smoothBoundaryPoint_injective {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    Function.Injective (smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  intro i j hij
  have hneA : centroid A B C ≠ A := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_A.1)
  have hneB : centroid A B C ≠ B := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_B.1)
  have hneC : centroid A B C ≠ C := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h.centroid_C.1)
  have hr₁_pos : 0 < |a₁ - b₁| := abs_pos.mpr (sub_ne_zero.mpr h.a₁_ne_b₁)
  have hr₂_pos : 0 < |a₂ - b₂| := abs_pos.mpr (sub_ne_zero.mpr h.a₂_ne_b₂)
  have hr₃_pos : 0 < |a₃ - b₃| := abs_pos.mpr (sub_ne_zero.mpr h.a₃_ne_b₃)
  have hr₁ : |a₁ - b₁| < a₁ + b₁ := r_lt_R_of_pos h.a₁_pos h.b₁_pos
  have hr₂ : |a₂ - b₂| < a₂ + b₂ := r_lt_R_of_pos h.a₂_pos h.b₂_pos
  have hr₃ : |a₃ - b₃| < a₃ + b₃ := r_lt_R_of_pos h.a₃_pos h.b₃_pos
  have h0 := h.outer_ray_A_strict
  have h1 := h.inner_ray_A_strict
  have h2 := h.inner_opp_A_strict
  have h3 := h.rotate.outer_ray_A_strict
  have h4 := h.rotate.inner_ray_A_strict
  have h5 := h.rotate.inner_opp_A_strict
  have h6 := h.rotate.rotate.outer_ray_A_strict
  have h7 := h.rotate.rotate.inner_ray_A_strict
  have h8 := h.rotate.rotate.inner_opp_A_strict
  rw [centroid_rot] at h3 h4 h5
  rw [centroid_rot, centroid_rot] at h6 h7 h8
  have h12 : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 1 ≠
      smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 2 :=
    circleRayPoint_ne_circleOppRayPoint hr₁_pos hneA
  have h45 : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 4 ≠
      smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 5 :=
    circleRayPoint_ne_circleOppRayPoint hr₂_pos hneB
  have h78 : smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 7 ≠
      smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ 8 :=
    circleRayPoint_ne_circleOppRayPoint hr₃_pos hneC
  have hA1 : ∀ k : Fin 9,
      dist (smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ k) A = a₁ + b₁ → k = 0 := by
    intro k hk
    fin_cases k
    · rfl
    · exact absurd (h1.1.symm.trans hk) hr₁.ne
    · exact absurd (h2.1.symm.trans hk) hr₁.ne
    · exact absurd hk (ne_of_lt h3.2.2.2.2)
    · exact absurd hk (ne_of_lt h4.2.2.2.2)
    · exact absurd hk (ne_of_lt h5.2.2.2.2)
    · exact absurd hk (ne_of_lt h6.2.2.1)
    · exact absurd hk (ne_of_lt h7.2.2.1)
    · exact absurd hk (ne_of_lt h8.2.2.1)
  have hA0 : ∀ k : Fin 9,
      dist (smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ k) A = |a₁ - b₁| → k = 1 ∨ k = 2 := by
    intro k hk
    fin_cases k
    · exact absurd (h0.1.symm.trans hk) hr₁.ne'
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hk (ne_of_gt h3.2.2.2.1)
    · exact absurd hk (ne_of_gt h4.2.2.2.1)
    · exact absurd hk (ne_of_gt h5.2.2.2.1)
    · exact absurd hk (ne_of_gt h6.2.1)
    · exact absurd hk (ne_of_gt h7.2.1)
    · exact absurd hk (ne_of_gt h8.2.1)
  have hB1 : ∀ k : Fin 9,
      dist (smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ k) B = a₂ + b₂ → k = 3 := by
    intro k hk
    fin_cases k
    · exact absurd hk (ne_of_lt h0.2.2.1)
    · exact absurd hk (ne_of_lt h1.2.2.1)
    · exact absurd hk (ne_of_lt h2.2.2.1)
    · rfl
    · exact absurd (h4.1.symm.trans hk) hr₂.ne
    · exact absurd (h5.1.symm.trans hk) hr₂.ne
    · exact absurd hk (ne_of_lt h6.2.2.2.2)
    · exact absurd hk (ne_of_lt h7.2.2.2.2)
    · exact absurd hk (ne_of_lt h8.2.2.2.2)
  have hB0 : ∀ k : Fin 9,
      dist (smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ k) B = |a₂ - b₂| → k = 4 ∨ k = 5 := by
    intro k hk
    fin_cases k
    · exact absurd hk (ne_of_gt h0.2.1)
    · exact absurd hk (ne_of_gt h1.2.1)
    · exact absurd hk (ne_of_gt h2.2.1)
    · exact absurd (h3.1.symm.trans hk) hr₂.ne'
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hk (ne_of_gt h6.2.2.2.1)
    · exact absurd hk (ne_of_gt h7.2.2.2.1)
    · exact absurd hk (ne_of_gt h8.2.2.2.1)
  have hC1 : ∀ k : Fin 9,
      dist (smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ k) C = a₃ + b₃ → k = 6 := by
    intro k hk
    fin_cases k
    · exact absurd hk (ne_of_lt h0.2.2.2.2)
    · exact absurd hk (ne_of_lt h1.2.2.2.2)
    · exact absurd hk (ne_of_lt h2.2.2.2.2)
    · exact absurd hk (ne_of_lt h3.2.2.1)
    · exact absurd hk (ne_of_lt h4.2.2.1)
    · exact absurd hk (ne_of_lt h5.2.2.1)
    · rfl
    · exact absurd (h7.1.symm.trans hk) hr₃.ne
    · exact absurd (h8.1.symm.trans hk) hr₃.ne
  have hC0 : ∀ k : Fin 9,
      dist (smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ k) C = |a₃ - b₃| → k = 7 ∨ k = 8 := by
    intro k hk
    fin_cases k
    · exact absurd hk (ne_of_gt h0.2.2.2.1)
    · exact absurd hk (ne_of_gt h1.2.2.2.1)
    · exact absurd hk (ne_of_gt h2.2.2.2.1)
    · exact absurd hk (ne_of_gt h3.2.1)
    · exact absurd hk (ne_of_gt h4.2.1)
    · exact absurd hk (ne_of_gt h5.2.1)
    · exact absurd (h6.1.symm.trans hk) hr₃.ne'
    · exact Or.inl rfl
    · exact Or.inr rfl
  fin_cases i
  · exact (hA1 j (hij ▸ h0.1)).symm
  · rcases hA0 j (hij ▸ h1.1) with rfl | rfl
    · rfl
    · exact absurd hij h12
  · rcases hA0 j (hij ▸ h2.1) with rfl | rfl
    · exact absurd hij.symm h12
    · rfl
  · exact (hB1 j (hij ▸ h3.1)).symm
  · rcases hB0 j (hij ▸ h4.1) with rfl | rfl
    · rfl
    · exact absurd hij h45
  · rcases hB0 j (hij ▸ h5.1) with rfl | rfl
    · exact absurd hij.symm h45
    · rfl
  · exact (hC1 j (hij ▸ h6.1)).symm
  · rcases hC0 j (hij ▸ h7.1) with rfl | rfl
    · rfl
    · exact absurd hij h78
  · rcases hC0 j (hij ▸ h8.1) with rfl | rfl
    · exact absurd hij.symm h78
    · rfl

/-- Exact corner conditions satisfied by each of the 3 corner points. -/
theorem cornerPoint_stratum {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) (i : Fin 3) :
    let X := cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i
    (dist X A = a₁ + b₁ ∧ dist X B = a₂ + b₂ ∧ |a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃) ∨
    (dist X B = a₂ + b₂ ∧ dist X C = a₃ + b₃ ∧ |a₁ - b₁| < dist X A ∧ dist X A < a₁ + b₁) ∨
    (dist X C = a₃ + b₃ ∧ dist X A = a₁ + b₁ ∧ |a₂ - b₂| < dist X B ∧ dist X B < a₂ + b₂) := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact Or.inl (cornerAB_dist h)
  · obtain ⟨h1, h2, h3, h4⟩ := cornerBC_dist h
    exact Or.inr (Or.inl ⟨h3, h4, h1, h2⟩)
  · obtain ⟨h1, h2, h3, h4⟩ := cornerCA_dist h
    exact Or.inr (Or.inr ⟨h4, h1, h2, h3⟩)

/-- The 3 outer corner points are pairwise distinct. -/
theorem cornerPoint_injective {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    Function.Injective (cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃) := by
  intro i j hij
  rcases i with ⟨i, hi_lt⟩
  rcases j with ⟨j, hj_lt⟩
  interval_cases i <;> interval_cases j
  · rfl
  · exfalso
    change cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃ = cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃ at hij
    have h1 := (cornerAB_dist h).2.2.2; have h2 := (cornerBC_dist h).2.2.2
    rw [hij] at h1; linarith
  · exfalso
    change cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃ = cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃ at hij
    have h1 := (cornerAB_dist h).2.2.2; have h2 := (cornerCA_dist h).2.2.2
    rw [hij] at h1; linarith
  · exfalso
    change cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃ = cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃ at hij
    have h1 := (cornerBC_dist h).2.1; have h2 := (cornerAB_dist h).1
    rw [hij] at h1; linarith
  · rfl
  · exfalso
    change cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃ = cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃ at hij
    have h1 := (cornerBC_dist h).2.1; have h2 := (cornerCA_dist h).1
    rw [hij] at h1; linarith
  · exfalso
    change cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃ = cornerAB A B C a₁ b₁ a₂ b₂ a₃ b₃ at hij
    have h1 := (cornerCA_dist h).2.2.1; have h2 := (cornerAB_dist h).2.1
    rw [hij] at h1; linarith
  · exfalso
    change cornerCA A B C a₁ b₁ a₂ b₂ a₃ b₃ = cornerBC A B C a₁ b₁ a₂ b₂ a₃ b₃ at hij
    have h1 := (cornerCA_dist h).2.2.1; have h2 := (cornerBC_dist h).2.2.1
    rw [hij] at h1; linarith
  · rfl

/-- The 9 smooth boundary points are distinct from `centroid A B C`. -/
theorem smoothBoundaryPoint_ne_centroid {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) (i : Fin 9) :
    smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i ≠ centroid A B C := by
  intro heq
  rcases smoothBoundaryPoint_stratum h i with ⟨hA | hA, _⟩ | ⟨hB | hB, _⟩ | ⟨hC | hC, _⟩
  · rw [heq] at hA; linarith [h.centroid_A.1]
  · rw [heq] at hA; linarith [h.centroid_A.2]
  · rw [heq] at hB; linarith [h.centroid_B.1]
  · rw [heq] at hB; linarith [h.centroid_B.2]
  · rw [heq] at hC; linarith [h.centroid_C.1]
  · rw [heq] at hC; linarith [h.centroid_C.2]

/-- The 3 outer corners are distinct from `centroid A B C`. -/
theorem cornerPoint_ne_centroid {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) (i : Fin 3) :
    cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i ≠ centroid A B C := by
  intro heq
  rcases cornerPoint_stratum h i with ⟨hA, _⟩ | ⟨hB, _⟩ | ⟨hC, _⟩
  · rw [heq] at hA; linarith [h.centroid_A.2]
  · rw [heq] at hB; linarith [h.centroid_B.2]
  · rw [heq] at hC; linarith [h.centroid_C.2]

/-- No outer corner coincides with any smooth boundary point. -/
theorem cornerPoint_ne_smoothBoundaryPoint {A B C : Plane} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h : IsProposition3Spider A B C a₁ b₁ a₂ b₂ a₃ b₃) (i : Fin 3) (j : Fin 9) :
    cornerPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ i ≠ smoothBoundaryPoint A B C a₁ b₁ a₂ b₂ a₃ b₃ j := by
  intro heq
  have hi := cornerPoint_stratum h i
  have hj := smoothBoundaryPoint_stratum h j
  rw [heq] at hi
  rcases hi with ⟨hA, hB, hC1, hC2⟩ | ⟨hB, hC, hA1, hA2⟩ | ⟨hC, hA, hB1, hB2⟩ <;>
    rcases hj with ⟨hA' | hA', ⟨hB1', hB2'⟩, ⟨hC1', hC2'⟩⟩ |
      ⟨hB' | hB', ⟨hC1', hC2'⟩, ⟨hA1', hA2'⟩⟩ |
      ⟨hC' | hC', ⟨hA1', hA2'⟩, ⟨hB1', hB2'⟩⟩ <;>
    linarith [r_lt_R_of_pos h.a₁_pos h.b₁_pos, r_lt_R_of_pos h.a₂_pos h.b₂_pos,
      r_lt_R_of_pos h.a₃_pos h.b₃_pos]

end BoundaryEnumeration

/-! ### Section 5: Rational Non-Vacuity Witness for `IsProposition3Spider` -/

section Witness

private lemma witness_dist_sq_eq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Fin.isValue, RCLike.inner_apply, conj_trivial]
  ring

private lemma witness_ray_dist_sq {P Q Z : Plane} {R : ℝ} (hZP : Z ≠ P) :
    dist (circleRayPoint P Z R) Q ^ 2 =
      dist P Q ^ 2 + 2 * (R / dist Z P) * ⟪P - Q, Z - P⟫ + R ^ 2 := by
  have hd : dist P Z ≠ 0 := dist_ne_zero.mpr hZP.symm
  rw [circleRayPoint_def, dist_eq_norm,
    show P + (R / dist Z P) • (Z - P) - Q = (P - Q) + (R / dist Z P) • (Z - P) by abel,
    norm_add_sq_real, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm,
    real_inner_smul_right, mul_pow, abs_div, div_pow, sq_abs, sq_abs, dist_comm Z P]
  field_simp [hd]

private lemma witness_opp_ray_dist_sq {P Q Z : Plane} {R : ℝ} (hZP : Z ≠ P) :
    dist (circleOppRayPoint P Z R) Q ^ 2 =
      dist P Q ^ 2 - 2 * (R / dist Z P) * ⟪P - Q, Z - P⟫ + R ^ 2 := by
  have hd : dist P Z ≠ 0 := dist_ne_zero.mpr hZP.symm
  rw [circleOppRayPoint_def, dist_eq_norm,
    show P - (R / dist Z P) • (Z - P) - Q = (P - Q) - (R / dist Z P) • (Z - P) by abel,
    norm_sub_sq_real, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm,
    real_inner_smul_right, mul_pow, abs_div, div_pow, sq_abs, sq_abs, dist_comm Z P]
  field_simp [hd]

private lemma witness_inner_eq (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma dist_lt_of_sq_lt {x y : Plane} {r : ℝ} (hr : 0 ≤ r) (hsq : dist x y ^ 2 < r ^ 2) :
    dist x y < r := by
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma lt_dist_of_lt_sq {x y : Plane} {r : ℝ} (hsq : r ^ 2 < dist x y ^ 2) :
    r < dist x y := by
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma not_dist_le_of_sq_lt {x y : Plane} {r : ℝ}
    (hle : dist x y ≤ r) (hgt : r ^ 2 < dist x y ^ 2) : False := by
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma witness_AB_inter :
    let A : Plane := WithLp.toLp 2 ![(-4 : ℝ), 0]
    let B : Plane := WithLp.toLp 2 ![(4 : ℝ), 0]
    let C : Plane := WithLp.toLp 2 ![(0 : ℝ), 3]
    dist (EuclideanGeometry.circleInterPos A B 10 10) C < 10 ∧
      10 < dist (EuclideanGeometry.circleInterNeg A B 10 10) C := by
  set A : Plane := WithLp.toLp 2 ![(-4 : ℝ), 0]
  set B : Plane := WithLp.toLp 2 ![(4 : ℝ), 0]
  set C : Plane := WithLp.toLp 2 ![(0 : ℝ), 3]
  have hAB : dist A B = 8 := by
    have hsq : dist A B ^ 2 = 8 ^ 2 := by rw [witness_dist_sq_eq]; norm_num [A, B]
    nlinarith [dist_nonneg (x := A) (y := B)]
  have hrad84 : max 0 ((10 : ℝ) ^ 2 - ((8 ^ 2 + 10 ^ 2 - 10 ^ 2) / (2 * 8)) ^ 2) = 84 := by
    norm_num
  have hAB_pos : EuclideanGeometry.circleInterPos A B 10 10 =
      WithLp.toLp 2 ![0, Real.sqrt 84] := by
    rw [EuclideanGeometry.circleInterPos_def, hAB, hrad84]
    ext i; fin_cases i <;> simp [A, B] <;> norm_num
  have hAB_neg : EuclideanGeometry.circleInterNeg A B 10 10 =
      WithLp.toLp 2 ![0, -Real.sqrt 84] := by
    rw [EuclideanGeometry.circleInterNeg_def, hAB, hrad84]
    ext i; fin_cases i <;> simp [A, B] <;> norm_num
  have hs84 : Real.sqrt 84 ^ 2 = 84 := Real.sq_sqrt (by norm_num)
  have h84_gt : 9 < Real.sqrt 84 := by nlinarith [Real.sqrt_nonneg 84]
  refine ⟨dist_lt_of_sq_lt (by norm_num) ?_, lt_dist_of_lt_sq ?_⟩
  · rw [hAB_pos, witness_dist_sq_eq]; simp [C]; nlinarith [hs84, h84_gt]
  · rw [hAB_neg, witness_dist_sq_eq]; simp [C]; nlinarith [hs84, h84_gt]

private lemma witness_BC_inter :
    let A : Plane := WithLp.toLp 2 ![(-4 : ℝ), 0]
    let B : Plane := WithLp.toLp 2 ![(4 : ℝ), 0]
    let C : Plane := WithLp.toLp 2 ![(0 : ℝ), 3]
    dist (EuclideanGeometry.circleInterPos B C 10 10) A < 10 ∧
      10 < dist (EuclideanGeometry.circleInterNeg B C 10 10) A := by
  set A : Plane := WithLp.toLp 2 ![(-4 : ℝ), 0]
  set B : Plane := WithLp.toLp 2 ![(4 : ℝ), 0]
  set C : Plane := WithLp.toLp 2 ![(0 : ℝ), 3]
  have hBC : dist B C = 5 := by
    have hsq : dist B C ^ 2 = 5 ^ 2 := by rw [witness_dist_sq_eq]; norm_num [B, C]
    nlinarith [dist_nonneg (x := B) (y := C)]
  have hrad : max 0 ((10 : ℝ) ^ 2 - ((5 ^ 2 + 10 ^ 2 - 10 ^ 2) / (2 * 5)) ^ 2) = 375 / 4 := by
    norm_num
  have h15 : Real.sqrt (375 / 4) = (5 / 2) * Real.sqrt 15 := by
    rw [show (375 / 4 : ℝ) = (5 / 2) ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h15_gt : 4 < 3 * Real.sqrt 15 := by nlinarith [Real.sqrt_nonneg 15, hs15]
  have h1 : dist (EuclideanGeometry.circleInterPos B C 10 10) A ^ 2 =
      132 - 24 * Real.sqrt 15 := by
    rw [EuclideanGeometry.circleInterPos_def, hBC, hrad, witness_dist_sq_eq]
    simp only [B, C, A, EuclideanGeometry.rot90_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h15]
    nlinarith [hs15]
  have h2 : dist (EuclideanGeometry.circleInterNeg B C 10 10) A ^ 2 =
      132 + 24 * Real.sqrt 15 := by
    rw [EuclideanGeometry.circleInterNeg_def, hBC, hrad, witness_dist_sq_eq]
    simp only [B, C, A, EuclideanGeometry.rot90_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h15]
    nlinarith [hs15]
  refine ⟨dist_lt_of_sq_lt (by norm_num) ?_, lt_dist_of_lt_sq ?_⟩
  · rw [h1]; nlinarith
  · rw [h2]; nlinarith [Real.sqrt_nonneg 15]

private lemma witness_CA_inter :
    let A : Plane := WithLp.toLp 2 ![(-4 : ℝ), 0]
    let B : Plane := WithLp.toLp 2 ![(4 : ℝ), 0]
    let C : Plane := WithLp.toLp 2 ![(0 : ℝ), 3]
    dist (EuclideanGeometry.circleInterPos C A 10 10) B < 10 ∧
      10 < dist (EuclideanGeometry.circleInterNeg C A 10 10) B := by
  set A : Plane := WithLp.toLp 2 ![(-4 : ℝ), 0]
  set B : Plane := WithLp.toLp 2 ![(4 : ℝ), 0]
  set C : Plane := WithLp.toLp 2 ![(0 : ℝ), 3]
  have hCA : dist C A = 5 := by
    have hsq : dist C A ^ 2 = 5 ^ 2 := by rw [witness_dist_sq_eq]; norm_num [C, A]
    nlinarith [dist_nonneg (x := C) (y := A)]
  have hrad : max 0 ((10 : ℝ) ^ 2 - ((5 ^ 2 + 10 ^ 2 - 10 ^ 2) / (2 * 5)) ^ 2) = 375 / 4 := by
    norm_num
  have h15 : Real.sqrt (375 / 4) = (5 / 2) * Real.sqrt 15 := by
    rw [show (375 / 4 : ℝ) = (5 / 2) ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h15_gt : 4 < 3 * Real.sqrt 15 := by nlinarith [Real.sqrt_nonneg 15, hs15]
  have h1 : dist (EuclideanGeometry.circleInterPos C A 10 10) B ^ 2 =
      132 - 24 * Real.sqrt 15 := by
    rw [EuclideanGeometry.circleInterPos_def, hCA, hrad, witness_dist_sq_eq]
    simp only [C, A, B, EuclideanGeometry.rot90_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h15]
    nlinarith [hs15]
  have h2 : dist (EuclideanGeometry.circleInterNeg C A 10 10) B ^ 2 =
      132 + 24 * Real.sqrt 15 := by
    rw [EuclideanGeometry.circleInterNeg_def, hCA, hrad, witness_dist_sq_eq]
    simp only [C, A, B, EuclideanGeometry.rot90_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, h15]
    nlinarith [hs15]
  refine ⟨dist_lt_of_sq_lt (by norm_num) ?_, lt_dist_of_lt_sq ?_⟩
  · rw [h1]; nlinarith
  · rw [h2]; nlinarith [Real.sqrt_nonneg 15]

/-- Concrete rational non-vacuity witness for `IsProposition3Spider`: foot triangle
$A = (-4, 0)$, $B = (4, 0)$, $C = (0, 3)$ and uniform link lengths $a_i = 11/2$, $b_i = 9/2$
($r_i = 1$, $R_i = 10$). -/
theorem example_isProposition3Spider :
    IsProposition3Spider
      (WithLp.toLp 2 ![(-4 : ℝ), 0])
      (WithLp.toLp 2 ![(4 : ℝ), 0])
      (WithLp.toLp 2 ![(0 : ℝ), 3])
      (11 / 2) (9 / 2) (11 / 2) (9 / 2) (11 / 2) (9 / 2) := by
  let A : Plane := WithLp.toLp 2 ![(-4 : ℝ), 0]
  let B : Plane := WithLp.toLp 2 ![(4 : ℝ), 0]
  let C : Plane := WithLp.toLp 2 ![(0 : ℝ), 3]
  let Z : Plane := centroid A B C
  have h3 := example_isThreeHoleSpider
  have hZ0 : Z 0 = 0 := by simp [Z, centroid_def, A, B, C]
  have hZ1 : Z 1 = 1 := by simp [Z, centroid_def, A, B, C]
  have hAB : dist A B = 8 := by
    have hsq : dist A B ^ 2 = 8 ^ 2 := by rw [witness_dist_sq_eq]; norm_num [A, B]
    nlinarith [dist_nonneg (x := A) (y := B)]
  have hBC : dist B C = 5 := by
    have hsq : dist B C ^ 2 = 5 ^ 2 := by rw [witness_dist_sq_eq]; norm_num [B, C]
    nlinarith [dist_nonneg (x := B) (y := C)]
  have hCA : dist C A = 5 := by
    have hsq : dist C A ^ 2 = 5 ^ 2 := by rw [witness_dist_sq_eq]; norm_num [C, A]
    nlinarith [dist_nonneg (x := C) (y := A)]
  have hZA_sq : dist Z A ^ 2 = 17 := by rw [witness_dist_sq_eq, hZ0, hZ1]; norm_num [A]
  have hZB_sq : dist Z B ^ 2 = 17 := by rw [witness_dist_sq_eq, hZ0, hZ1]; norm_num [B]
  have hZC_sq : dist Z C ^ 2 = 4 := by rw [witness_dist_sq_eq, hZ0, hZ1]; norm_num [C]
  have hZA_eq : dist Z A = Real.sqrt 17 := by rw [← Real.sqrt_sq dist_nonneg, hZA_sq]
  have hZB_eq : dist Z B = Real.sqrt 17 := by rw [← Real.sqrt_sq dist_nonneg, hZB_sq]
  have hZC_eq : dist Z C = 2 := by nlinarith [dist_nonneg (x := Z) (y := C)]
  have hZA_ne : Z ≠ A := dist_pos.mp (by rw [hZA_eq]; positivity)
  have hZB_ne : Z ≠ B := dist_pos.mp (by rw [hZB_eq]; positivity)
  have hZC_ne : Z ≠ C := dist_pos.mp (by rw [hZC_eq]; norm_num)
  have hsum : (11 / 2 : ℝ) + 9 / 2 = 10 := by norm_num
  have hsqrt17_pos : 0 < Real.sqrt 17 := by positivity
  have hsqrt17_lt76 : 5 * Real.sqrt 17 < 76 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
  have hsqrt17_lt10 : Real.sqrt 17 < 10 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
  have h_not_coll : ¬Collinear ℝ ({A, B, C} : Set Plane) := by
    rw [← EuclideanGeometry.planarCross_ne_zero_iff_not_collinear,
      EuclideanGeometry.planarCross_def]
    simp only [A, B, C]
    norm_num
  have hin_AB : ⟪A - B, Z - A⟫ = -32 := by
    rw [witness_inner_eq, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      hZ0, hZ1]
    norm_num [A, B]
  have hin_AC : ⟪A - C, Z - A⟫ = -19 := by
    rw [witness_inner_eq, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      hZ0, hZ1]
    norm_num [A, C]
  have hin_BC : ⟪B - C, Z - B⟫ = -19 := by
    rw [witness_inner_eq, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      hZ0, hZ1]
    norm_num [B, C]
  have hin_BA : ⟪B - A, Z - B⟫ = -32 := by
    rw [witness_inner_eq, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      hZ0, hZ1]
    norm_num [A, B]
  have hin_CA : ⟪C - A, Z - C⟫ = -6 := by
    rw [witness_inner_eq, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      hZ0, hZ1]
    norm_num [C, A]
  have hin_CB : ⟪C - B, Z - C⟫ = -6 := by
    rw [witness_inner_eq, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      hZ0, hZ1]
    norm_num [C, B]
  have h640_pos : 0 < 640 / Real.sqrt 17 - 64 := by
    rw [sub_pos, lt_div_iff₀ hsqrt17_pos]; linarith
  have h380_pos : 0 < 380 / Real.sqrt 17 - 25 := by
    rw [sub_pos, lt_div_iff₀ hsqrt17_pos]; linarith
  have h640_gt0 : 0 < 640 / Real.sqrt 17 := div_pos (by norm_num) hsqrt17_pos
  have h_AB_ray : dist (circleRayPoint A Z 10) B < 10 := by
    refine dist_lt_of_sq_lt (by norm_num) ?_
    rw [witness_ray_dist_sq hZA_ne, hAB, hin_AB, hZA_eq]
    rw [show (8 : ℝ) ^ 2 + 2 * (10 / Real.sqrt 17) * (-32) + 10 ^ 2 =
      10 ^ 2 - (640 / Real.sqrt 17 - 64) by ring]
    linarith
  have h_AC_ray : dist (circleRayPoint A Z 10) C < 10 := by
    refine dist_lt_of_sq_lt (by norm_num) ?_
    rw [witness_ray_dist_sq hZA_ne, dist_comm A C, hCA, hin_AC, hZA_eq]
    rw [show (5 : ℝ) ^ 2 + 2 * (10 / Real.sqrt 17) * (-19) + 10 ^ 2 =
      10 ^ 2 - (380 / Real.sqrt 17 - 25) by ring]
    linarith
  have h_BC_ray : dist (circleRayPoint B Z 10) C < 10 := by
    refine dist_lt_of_sq_lt (by norm_num) ?_
    rw [witness_ray_dist_sq hZB_ne, hBC, hin_BC, hZB_eq]
    rw [show (5 : ℝ) ^ 2 + 2 * (10 / Real.sqrt 17) * (-19) + 10 ^ 2 =
      10 ^ 2 - (380 / Real.sqrt 17 - 25) by ring]
    linarith
  have h_BA_ray : dist (circleRayPoint B Z 10) A < 10 := by
    refine dist_lt_of_sq_lt (by norm_num) ?_
    rw [witness_ray_dist_sq hZB_ne, dist_comm B A, hAB, hin_BA, hZB_eq]
    rw [show (8 : ℝ) ^ 2 + 2 * (10 / Real.sqrt 17) * (-32) + 10 ^ 2 =
      10 ^ 2 - (640 / Real.sqrt 17 - 64) by ring]
    linarith
  have h_CA_ray : dist (circleRayPoint C Z 10) A < 10 := by
    refine dist_lt_of_sq_lt (by norm_num) ?_
    rw [witness_ray_dist_sq hZC_ne, hCA, hin_CA, hZC_eq]; norm_num
  have h_CB_ray : dist (circleRayPoint C Z 10) B < 10 := by
    refine dist_lt_of_sq_lt (by norm_num) ?_
    rw [witness_ray_dist_sq hZC_ne, dist_comm C B, hBC, hin_CB, hZC_eq]; norm_num
  have h_opp_A : circleOppRayPoint A Z 10 ∉
      threeHoleWorkspace A B C 10 10 10 1 1 1 := by
    intro hm
    have hle := (mem_threeHoleWorkspace_iff.mp hm).2.2.2.1
    refine not_dist_le_of_sq_lt hle ?_
    rw [witness_opp_ray_dist_sq hZA_ne, hAB, hin_AB, hZA_eq]
    rw [show (8 : ℝ) ^ 2 - 2 * (10 / Real.sqrt 17) * (-32) + 10 ^ 2 =
      10 ^ 2 + (64 + 640 / Real.sqrt 17) by ring]
    linarith
  have h_opp_B : circleOppRayPoint B Z 10 ∉
      threeHoleWorkspace A B C 10 10 10 1 1 1 := by
    intro hm
    have hle := (mem_threeHoleWorkspace_iff.mp hm).2.1
    refine not_dist_le_of_sq_lt hle ?_
    rw [witness_opp_ray_dist_sq hZB_ne, dist_comm B A, hAB, hin_BA, hZB_eq]
    rw [show (8 : ℝ) ^ 2 - 2 * (10 / Real.sqrt 17) * (-32) + 10 ^ 2 =
      10 ^ 2 + (64 + 640 / Real.sqrt 17) by ring]
    linarith
  have h_opp_C : circleOppRayPoint C Z 10 ∉
      threeHoleWorkspace A B C 10 10 10 1 1 1 := by
    intro hm
    have hle := (mem_threeHoleWorkspace_iff.mp hm).2.1
    refine not_dist_le_of_sq_lt hle ?_
    rw [witness_opp_ray_dist_sq hZC_ne, hCA, hin_CA, hZC_eq]; norm_num
  refine
    { toIsThreeHoleSpider := h3
      not_collinear := h_not_coll
      outer_ray_A_dist_B := by simpa only [hsum] using h_AB_ray
      outer_ray_A_dist_C := by simpa only [hsum] using h_AC_ray
      outer_ray_B_dist_C := by simpa only [hsum] using h_BC_ray
      outer_ray_B_dist_A := by simpa only [hsum] using h_BA_ray
      outer_ray_C_dist_A := by simpa only [hsum] using h_CA_ray
      outer_ray_C_dist_B := by simpa only [hsum] using h_CB_ray
      outer_opp_A_notMem := by simpa only [hsum, show |(11 / 2 : ℝ) - 9 / 2| = 1 by norm_num]
        using h_opp_A
      outer_opp_B_notMem := by simpa only [hsum, show |(11 / 2 : ℝ) - 9 / 2| = 1 by norm_num]
        using h_opp_B
      outer_opp_C_notMem := by simpa only [hsum, show |(11 / 2 : ℝ) - 9 / 2| = 1 by norm_num]
        using h_opp_C
      corner_AB_unique := by simpa only [hsum] using Or.inl witness_AB_inter
      corner_BC_unique := by simpa only [hsum] using Or.inl witness_BC_inter
      corner_CA_unique := by simpa only [hsum] using Or.inl witness_CA_inter }

end Witness

end Papers.arxiv_2301_09314
