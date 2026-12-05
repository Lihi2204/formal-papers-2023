module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Comăneci, "Tropical convexity in
   location problems", arXiv:2307.04465, https://arxiv.org/abs/2307.04465, DOI:
   https://doi.org/10.1007/s00186-024-00869-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.TropicalConvexity.ConvexHull

/-!
# Geodesic Segment Vertices, Strict Tropical Convexity, and $\triangle$-Star-Convexity

Formalization of Sections 2 and 3 (`\label{sec:tropConv}` and `\label{sec:starConv}`) of
Andrei Comăneci, *Tropical convexity in location problems* (`arXiv:2307.04465v1`), building on
`PaperLib.Geometry.TropicalConvexity.ConvexHull`:
(1) min-tropical vertices of `geodesicSeg`; (2) strict min-tropical convexity, open-segment
interior characterization, pure-dimensionality, and boundary exposedness; (3) `△`-star-convex sets
and tropical $L^p$ unit balls; and (4) equivalence of strict `△`-star-convexity with strict
min-tropical convexity (for `3 ≤ Fintype.card ι` or `v ∈ interior K`) and sector exposedness.

## Main declarations

* `Papers.arxiv_2307_04465.geodesicSegVertex`,
  `Papers.arxiv_2307_04465.geodesicSegVertex_mem_geodesicSeg`,
  `Papers.arxiv_2307_04465.geodesicSegVertex_eq_right_of_canonCoord_eq_zero`,
  `Papers.arxiv_2307_04465.geodesicSeg_eq_minTropHull_vertices`.
* `Papers.arxiv_2307_04465.IsStrictMinTropCone`,
  `Papers.arxiv_2307_04465.IsStrictMinTropConvex`,
  `Papers.arxiv_2307_04465.isStrictMinTropConvex_iff_openMinTropSeg_subset_interior`,
  `Papers.arxiv_2307_04465.IsStrictMinTropConvex.subsingleton_or_closure_eq_closure_interior`,
  `Papers.arxiv_2307_04465.IsStrictMinTropConvex.isExposed_of_mem_frontier`,
  `Papers.arxiv_2307_04465.IsStrictMinTropConvex.isExposed_of_mem_frontier_of_isClosed`,
  `Papers.arxiv_2307_04465.exists_strictMinTropConvex_frontier_not_isExposed`.
* `Papers.arxiv_2307_04465.IsTriangStarConvex`,
  `Papers.arxiv_2307_04465.IsStrictTriangStarConvex`,
  `Papers.arxiv_2307_04465.IsTriangStarConvex.starConvex`,
  `Papers.arxiv_2307_04465.IsTriangStarConvex.isMinTropConvex`,
  `Papers.arxiv_2307_04465.projTorusMk_image_stdSimplex_eq`,
  `Papers.arxiv_2307_04465.exists_triangStarConvex_not_isMaxTropConvex`,
  `Papers.arxiv_2307_04465.isTriangStarConvex_minHyperplane`,
  `Papers.arxiv_2307_04465.lpUnitBall_subset_of_le`,
  `Papers.arxiv_2307_04465.isStrictTriangStarConvex_lpUnitBall`,
  `Papers.arxiv_2307_04465.isTriangStarConvex_lpUnitBall_top`,
  `Papers.arxiv_2307_04465.not_isStrictTriangStarConvex_lpUnitBall_top_fin_three`,
  `Papers.arxiv_2307_04465.exists_complicated_triangStarConvex_fin_three`.
* `Papers.arxiv_2307_04465.isStrictTriangStarConvex_iff_isStrictMinTropConvex_and_mem_interior`,
  `Papers.arxiv_2307_04465.IsTriangStarConvex.kernel_mem_interior_of_isStrictMinTropConvex`,
  `Papers.arxiv_2307_04465.isStrictTriangStarConvex_iff_isStrictMinTropConvex_of_three_le_card`,
  `Papers.arxiv_2307_04465.exists_fin_two_strictMinTropConvex_not_strictTriangStarConvex`,
  `Papers.arxiv_2307_04465.IsExposed.not_mem_interior`,
  `Papers.arxiv_2307_04465.IsStrictTriangStarConvex.isCoordExposed_of_isExposed`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.04465v1`):

* Section 2 (`\label{sec:tropConv}`, lines 346–474): basic tropical cones, hulls, sectors,
  exposed points, hyperplanes, order segments, box polytropes, `asymDist`, Definition 1, and
  Remark 3 come from
  `PaperLib.Geometry.TropicalConvexity.ConvexHull`; Remark 2 (`\label{rmk:geoSegment}`,
  line 435), Definition 4 (line 452), Remark 5 (`\label{rmk:strictTropConvSeg}`, line 458), and
  Proposition 6 (`\label{prop:fullDimStrictTropConv}`, line 462) are formalized here.
* Section 3 (`\label{sec:starConv}`, lines 475–648): Definition 7 (line 477), ordinary
  star-convexity (line 482), Proposition 8 (line 485) & line 496 counterexample, Example 9
  (line 498), Proposition 10 (line 552), Remark 11 (line 580), and Lemma 12
  (`\label{lem:extStarConv}`, line 584).
## Formalization Notes

* **Statement discrepancy in Proposition 6 (`\label{prop:fullDimStrictTropConv}`,
  `arXiv:2307.04465v1`, lines 465–473)**: Proposition 6 states that every boundary point of a
  strictly min-tropically convex set `L` is exposed (`v ∈ frontier L → IsExposed L v`), without
  assuming `L` is closed or `v ∈ L` (the proof implicitly applies the non-exposedness dichotomy to
  `v ∈ L`). When `L` is not closed (such as the open tropical $L^2$ unit ball in
  `ProjTorus (Fin 3)`), boundary points lie outside `L` and cannot be exposed
  (`Papers.arxiv_2307_04465.exists_strictMinTropConvex_frontier_not_isExposed`). Adding `v ∈ L`
  (or `IsClosed L`) yields the sharp statements
  `Papers.arxiv_2307_04465.IsStrictMinTropConvex.isExposed_of_mem_frontier` and
  `Papers.arxiv_2307_04465.IsStrictMinTropConvex.isExposed_of_mem_frontier_of_isClosed`.
- **Formalization note on Remark 2 (`\label{rmk:geoSegment}`, `arXiv:2307.04465v1`, line 435)**:
  When `canonCoord (b - a) j = 0`, `geodesicSegVertex a b j` equals the right endpoint `b`
  (`Papers.arxiv_2307_04465.geodesicSegVertex_eq_right_of_canonCoord_eq_zero`).
-/

public section

namespace Papers.arxiv_2307_04465

open PaperLib.Tropical

open scoped ENNReal NNReal Pointwise

private lemma image_add_left_interior {ι : Type*} (c : ProjTorus ι) (K : Set (ProjTorus ι)) :
    (c + ·) '' interior K = interior ((c + ·) '' K) :=
  (Homeomorph.addLeft c).image_interior K

private lemma image_add_left_closure {ι : Type*} (c : ProjTorus ι) (K : Set (ProjTorus ι)) :
    (c + ·) '' closure K = closure ((c + ·) '' K) :=
  (Homeomorph.addLeft c).image_closure K

private lemma exists_pos_add_smul_mem_interior {ι : Type*} {S : Set (ι → ℝ)}
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ interior S) (v : ι → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ x₀ + δ • v ∈ S := by
  have hg : Continuous fun δ : ℝ ↦ x₀ + δ • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hg) 0
    (by simpa using hx₀)
  refine ⟨ε / 2, half_pos hε, interior_subset (hball ?_)⟩
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

private lemma tendsto_inv_add_zero (k : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + k)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma not_mem_interior_of_tendsto_compl {α : Type*} [TopologicalSpace α]
    {S : Set α} {a : α} {u : ℕ → α} (hu_not : ∀ n, u n ∉ S)
    (hu_lim : Filter.Tendsto u Filter.atTop (nhds a)) :
    a ∉ interior S := by
  have hcl : a ∈ closure Sᶜ := mem_closure_of_tendsto hu_lim (Filter.Eventually.of_forall hu_not)
  rwa [closure_compl] at hcl

private lemma canonCoord_fin3 {x : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ x i) {i₀ : Fin 3} (hi₀ : x i₀ = 0) :
    canonCoord (projTorusMk x) = x :=
  canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr ⟨h0, i₀, hi₀⟩)

private lemma canonCoord_fin2 {x : Fin 2 → ℝ} (h0 : ∀ i, 0 ≤ x i) {i₀ : Fin 2} (hi₀ : x i₀ = 0) :
    canonCoord (projTorusMk x) = x :=
  canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr ⟨h0, i₀, hi₀⟩)

private lemma lpGauge_one_fin3 (u : ProjTorus (Fin 3)) :
    lpGauge 1 u = canonCoord u 0 + canonCoord u 1 + canonCoord u 2 := by
  rw [lpGauge_one_eq_asymDist, asymDist_def, sub_zero, simplexGauge_def]
  simp [Fin.sum_univ_three, add_assoc]

private lemma tendsto_projTorusMk_fin3 {f : ℕ → Fin 3 → ℝ} {a : Fin 3 → ℝ}
    (h0 : Filter.Tendsto (fun n ↦ f n 0) Filter.atTop (nhds (a 0)))
    (h1 : Filter.Tendsto (fun n ↦ f n 1) Filter.atTop (nhds (a 1)))
    (h2 : Filter.Tendsto (fun n ↦ f n 2) Filter.atTop (nhds (a 2))) :
    Filter.Tendsto (fun n ↦ projTorusMk (f n)) Filter.atTop (nhds (projTorusMk a)) :=
  (continuous_projTorusMk.tendsto a).comp
    (tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> assumption)

/-! ### 1. Min-Tropical Vertices of Oriented Geodesic Segments -/

section GeodesicSegVertices

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The `j`-th min-tropical vertex `b - projTorusMk (e_j * canonCoord (b - a) j)` of the oriented
geodesic segment `geodesicSeg a b`. -/
noncomputable def geodesicSegVertex (a b : ProjTorus ι) (j : ι) : ProjTorus ι :=
  b - projTorusMk (by classical exact Pi.single j (canonCoord (b - a) j))

/-- Definitional expansion of `Tropical.geodesicSegVertex`. -/
theorem geodesicSegVertex_def (a b : ProjTorus ι) (j : ι) :
    geodesicSegVertex a b j =
      b - projTorusMk (by classical exact Pi.single j (canonCoord (b - a) j)) := by rfl

private lemma geodesicSegVertex_sub_left_spec (a b : ProjTorus ι) (j : ι) :
    canonCoord (geodesicSegVertex a b j - a) j = 0 ∧
      ∀ k, k ≠ j → canonCoord (geodesicSegVertex a b j - a) k = canonCoord (b - a) k := by
  classical
  set v : ι → ℝ := fun k ↦ if k = j then 0 else canonCoord (b - a) k
  have heq : geodesicSegVertex a b j - a = projTorusMk v := by
    rw [geodesicSegVertex_def, sub_right_comm]
    conv_lhs => arg 1; rw [← projTorusMk_canonCoord (b - a)]
    rw [← map_sub]
    congr 1
    ext k
    by_cases hk : k = j
    · subst hk; simp [v, Pi.single_eq_same]
    · simp [v, hk]
  have hv_ob : v ∈ orthantBoundary ι := mem_orthantBoundary_iff.mpr
    ⟨fun k ↦ by by_cases hk : k = j <;> simp [v, hk, canonCoord_nonneg], j, by simp [v]⟩
  rw [heq, canonCoord_projTorusMk_eq_self hv_ob]
  exact ⟨by simp [v], fun k hk ↦ by simp [v, hk]⟩
@[simp] theorem canonCoord_geodesicSegVertex_sub_left_self (a b : ProjTorus ι) (j : ι) :
    canonCoord (geodesicSegVertex a b j - a) j = 0 :=
  (geodesicSegVertex_sub_left_spec a b j).1
theorem canonCoord_geodesicSegVertex_sub_left_of_ne (a b : ProjTorus ι) {j k : ι} (hk : k ≠ j) :
    canonCoord (geodesicSegVertex a b j - a) k = canonCoord (b - a) k :=
  (geodesicSegVertex_sub_left_spec a b j).2 k hk
/-- Coordinatewise upper bound `canonCoord (geodesicSegVertex a b j - a) ≤ canonCoord (b - a)`. -/
theorem canonCoord_geodesicSegVertex_sub_left_le (a b : ProjTorus ι) (j : ι) :
    canonCoord (geodesicSegVertex a b j - a) ≤ canonCoord (b - a) := fun k ↦ by
  by_cases hk : k = j
  · subst hk; rw [canonCoord_geodesicSegVertex_sub_left_self]; exact canonCoord_nonneg (b - a) k
  · rw [canonCoord_geodesicSegVertex_sub_left_of_ne a b hk]
/-- Representative formula for `geodesicSegVertex (projTorusMk x) (projTorusMk y) j`. -/
theorem geodesicSegVertex_projTorusMk (x y : ι → ℝ) (j : ι) :
    geodesicSegVertex (projTorusMk x) (projTorusMk y) j = projTorusMk (by
      classical
      exact y - Pi.single j (y j - x j - Finset.univ.inf' Finset.univ_nonempty (y - x))) := by
  classical
  rw [geodesicSegVertex_def, ← map_sub projTorusMk y x, canonCoord_projTorusMk, ← map_sub]; rfl
/-- Every vertex `geodesicSegVertex a b j` lies in `geodesicSeg a b`. -/
theorem geodesicSegVertex_mem_geodesicSeg (a b : ProjTorus ι) (j : ι) :
    geodesicSegVertex a b j ∈ geodesicSeg a b :=
  mem_geodesicSeg_iff_canonCoord_le.mpr (canonCoord_geodesicSegVertex_sub_left_le a b j)
/-- Whenever `canonCoord (b - a) j = 0`, the `j`-th vertex `geodesicSegVertex a b j` equals `b`. -/
theorem geodesicSegVertex_eq_right_of_canonCoord_eq_zero {a b : ProjTorus ι} {j : ι}
    (hj : canonCoord (b - a) j = 0) : geodesicSegVertex a b j = b := by
  classical
  rw [geodesicSegVertex_def, hj, Pi.single_zero, map_zero, sub_zero]
@[simp] theorem geodesicSegVertex_eq_right_iff {a b : ProjTorus ι} {j : ι} :
    geodesicSegVertex a b j = b ↔ canonCoord (b - a) j = 0 := by
  refine ⟨fun h ↦ ?_, geodesicSegVertex_eq_right_of_canonCoord_eq_zero⟩
  rcases subsingleton_or_nontrivial ι with hsub | hnt
  · obtain ⟨i₀, hi₀⟩ := exists_canonCoord_eq_zero (b - a); rwa [Subsingleton.elim j i₀]
  · classical
    rw [geodesicSegVertex_def, sub_eq_self] at h
    obtain ⟨c, hc⟩ := projTorusMk_eq_zero_iff.mp h
    obtain ⟨k, hkj⟩ := exists_ne j
    have hck : (0 : ℝ) = c := by simpa [hkj] using congrFun hc k
    have hcj : canonCoord (b - a) j = c := by simpa using congrFun hc j
    linarith
@[simp] theorem geodesicSegVertex_eq_left_iff {a b : ProjTorus ι} {j : ι} :
    geodesicSegVertex a b j = a ↔ ∀ k, k ≠ j → canonCoord (b - a) k = 0 := by
  rw [← sub_eq_zero, ← canonCoord_eq_zero_iff]
  refine ⟨fun h k hk ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩
  · have := congrFun h k; rwa [canonCoord_geodesicSegVertex_sub_left_of_ne a b hk] at this
  · by_cases hk : k = j
    · subst hk; simp [canonCoord_geodesicSegVertex_sub_left_self]
    · simp [canonCoord_geodesicSegVertex_sub_left_of_ne a b hk, h k hk]
@[simp] theorem geodesicSegVertex_add_right (a b c : ProjTorus ι) (j : ι) :
    geodesicSegVertex (a + c) (b + c) j = geodesicSegVertex a b j + c := by
  classical
  rw [geodesicSegVertex_def, geodesicSegVertex_def, add_sub_add_right_eq_sub]; abel
@[simp] theorem geodesicSegVertex_add_left (c a b : ProjTorus ι) (j : ι) :
    geodesicSegVertex (c + a) (c + b) j = c + geodesicSegVertex a b j := by
  rw [add_comm c a, add_comm c b, geodesicSegVertex_add_right, add_comm]

/-- The oriented geodesic segment `geodesicSeg a b` equals the min-tropical convex hull of its
vertices `geodesicSegVertex a b j`. -/
theorem geodesicSeg_eq_minTropHull_vertices (a b : ProjTorus ι) :
    geodesicSeg a b = minTropHull (Set.range (geodesicSegVertex a b)) := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_)
    (minTropHull_min (Set.range_subset_iff.mpr (geodesicSegVertex_mem_geodesicSeg a b))
      (isMinTropConvex_geodesicSeg a b))
  rw [mem_minTropHull_iff_forall_exists_maxSector]; intro k
  refine ⟨geodesicSegVertex a b k, Set.mem_range_self k, ?_⟩
  have hsub : u - geodesicSegVertex a b k =
      projTorusMk (canonCoord (u - a) - canonCoord (geodesicSegVertex a b k - a)) := by
    rw [map_sub, projTorusMk_canonCoord, projTorusMk_canonCoord]; abel
  rw [hsub, projTorusMk_mem_maxSector_iff]; intro ℓ
  simp only [Pi.sub_apply]; rw [canonCoord_geodesicSegVertex_sub_left_self]
  by_cases hℓ : ℓ = k
  · subst hℓ; simp [canonCoord_geodesicSegVertex_sub_left_self]
  · rw [canonCoord_geodesicSegVertex_sub_left_of_ne a b hℓ]
    have hle := mem_geodesicSeg_iff_canonCoord_le.mp hu ℓ
    linarith [canonCoord_nonneg (u - a) k]

end GeodesicSegVertices

/-! ### 2. Strict Min-Tropical Convexity and Boundary Exposedness -/

section StrictMinTropGeneral

variable {ι : Type*}

/-- A subset `K ⊆ (ι → ℝ)` is a strictly min-tropically convex cone if it is a min-tropical cone
and whenever `x ⊓ y` differs from both `x` and `y` modulo `constLine ι`, we have `x ⊓ y ∈
interior K`. -/
def IsStrictMinTropCone (K : Set (ι → ℝ)) : Prop :=
  IsMinTropCone K ∧ ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K →
    projTorusMk (x ⊓ y) ≠ projTorusMk x → projTorusMk (x ⊓ y) ≠ projTorusMk y → x ⊓ y ∈ interior K

/-- Definitional expansion of `Tropical.IsStrictMinTropCone`. -/
theorem isStrictMinTropCone_def (K : Set (ι → ℝ)) :
    IsStrictMinTropCone K = (IsMinTropCone K ∧ ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K →
      projTorusMk (x ⊓ y) ≠ projTorusMk x → projTorusMk (x ⊓ y) ≠ projTorusMk y →
        x ⊓ y ∈ interior K) := by rfl

@[simp, grind =]
theorem isStrictMinTropCone_iff {K : Set (ι → ℝ)} :
    IsStrictMinTropCone K ↔ IsMinTropCone K ∧ ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K →
      projTorusMk (x ⊓ y) ≠ projTorusMk x → projTorusMk (x ⊓ y) ≠ projTorusMk y →
        x ⊓ y ∈ interior K := Iff.rfl

/-- Every strictly min-tropically convex cone is a min-tropical cone. -/
theorem IsStrictMinTropCone.isMinTropCone {K : Set (ι → ℝ)} (hK : IsStrictMinTropCone K) :
    IsMinTropCone K := hK.1
/-- The empty set in `ι → ℝ` is a strictly min-tropically convex cone. -/
theorem isStrictMinTropCone_empty : IsStrictMinTropCone (∅ : Set (ι → ℝ)) :=
  ⟨isMinTropCone_empty, fun _ hx ↦ False.elim hx⟩
/-- The full space `Set.univ : Set (ι → ℝ)` is a strictly min-tropically convex cone. -/
theorem isStrictMinTropCone_univ : IsStrictMinTropCone (Set.univ : Set (ι → ℝ)) :=
  ⟨isMinTropCone_univ, fun _ _ _ _ _ _ ↦ by simp⟩

/-- A subset `L ⊆ ProjTorus ι` is strictly min-tropically convex if it is the quotient image of a
strictly min-tropically convex cone in `ι → ℝ`. -/
def IsStrictMinTropConvex (L : Set (ProjTorus ι)) : Prop :=
  ∃ K : Set (ι → ℝ), IsStrictMinTropCone K ∧ projTorusMk '' K = L
/-- Definitional expansion of `Tropical.IsStrictMinTropConvex`. -/
theorem isStrictMinTropConvex_def (L : Set (ProjTorus ι)) :
    IsStrictMinTropConvex L =
      (∃ K : Set (ι → ℝ), IsStrictMinTropCone K ∧ projTorusMk '' K = L) := by rfl
@[simp, grind =] theorem isStrictMinTropConvex_iff_preimage {L : Set (ProjTorus ι)} :
    IsStrictMinTropConvex L ↔ IsStrictMinTropCone (projTorusMk ⁻¹' L) := by
  refine ⟨?_, fun h ↦ ⟨projTorusMk ⁻¹' L, h, Set.image_preimage_eq L projTorusMk_surjective⟩⟩
  rintro ⟨K, hK, rfl⟩; rwa [hK.isMinTropCone.preimage_projTorusMk_image]

/-- Every strictly min-tropically convex set is min-tropically convex. -/
theorem IsStrictMinTropConvex.isMinTropConvex {L : Set (ProjTorus ι)}
    (hL : IsStrictMinTropConvex L) : IsMinTropConvex L := by
  obtain ⟨K, hK, hKL⟩ := hL; rw [isMinTropConvex_def]; exact ⟨K, hK.isMinTropCone, hKL⟩
/-- The empty set in `ProjTorus ι` is strictly min-tropically convex. -/
theorem isStrictMinTropConvex_empty : IsStrictMinTropConvex (∅ : Set (ProjTorus ι)) :=
  isStrictMinTropConvex_iff_preimage.mpr isStrictMinTropCone_empty
/-- The full torus `Set.univ : Set (ProjTorus ι)` is strictly min-tropically convex. -/
theorem isStrictMinTropConvex_univ : IsStrictMinTropConvex (Set.univ : Set (ProjTorus ι)) :=
  isStrictMinTropConvex_iff_preimage.mpr isStrictMinTropCone_univ

/-- Every singleton `{a}` in `ProjTorus ι` is strictly min-tropically convex. -/
theorem isStrictMinTropConvex_singleton (a : ProjTorus ι) :
    IsStrictMinTropConvex ({a} : Set (ProjTorus ι)) := by
  rw [isStrictMinTropConvex_iff_preimage, isStrictMinTropCone_iff]
  have hcone : IsMinTropCone (projTorusMk ⁻¹' ({a} : Set (ProjTorus ι))) :=
    isMinTropConvex_iff_preimage.mp (isMinTropConvex_singleton a)
  refine ⟨hcone, fun x hx y hy hne _ ↦ False.elim (hne ?_)⟩
  have hmem : x ⊓ y ∈ projTorusMk ⁻¹' ({a} : Set (ProjTorus ι)) := hcone.inf_mem hx hy
  exact (Set.mem_singleton_iff.mp hmem).trans (Set.mem_singleton_iff.mp hx).symm

/-- Any open min-tropically convex set in `ProjTorus ι` is strictly min-tropically convex. -/
theorem IsStrictMinTropConvex.of_isOpen {L : Set (ProjTorus ι)} (hL : IsMinTropConvex L)
    (ho : IsOpen L) : IsStrictMinTropConvex L := by
  rw [isStrictMinTropConvex_iff_preimage, isStrictMinTropCone_iff]
  have hcone := isMinTropConvex_iff_preimage.mp hL
  refine ⟨hcone, fun x hx y hy _ _ ↦ ?_⟩
  rw [(ho.preimage continuous_projTorusMk).interior_eq]; exact hcone.inf_mem hx hy

/-- Preimages under `projTorusMk` commute with topological `interior`. -/
theorem preimage_interior_projTorusMk (L : Set (ProjTorus ι)) :
    projTorusMk ⁻¹' interior L = interior (projTorusMk ⁻¹' L) := by
  refine Set.Subset.antisymm (interior_maximal (Set.preimage_mono interior_subset)
      (isOpen_interior.preimage continuous_projTorusMk)) ?_
  have hint : projTorusMk '' interior (projTorusMk ⁻¹' L) ⊆ interior L :=
    interior_maximal ((Set.image_mono interior_subset).trans (Set.image_preimage_subset _ _))
      (isOpenMap_projTorusMk _ isOpen_interior)
  exact (Set.subset_preimage_image projTorusMk _).trans (Set.preimage_mono hint)

/-- Translation `(v + ·) '' L` preserves strict min-tropical convexity. -/
theorem IsStrictMinTropConvex.image_add_left {L : Set (ProjTorus ι)}
    (hL : IsStrictMinTropConvex L) (v : ProjTorus ι) :
    IsStrictMinTropConvex ((v + ·) '' L) := by
  rw [isStrictMinTropConvex_iff_preimage, isStrictMinTropCone_iff]
  refine ⟨isMinTropConvex_iff_preimage.mp (hL.isMinTropConvex.image_add_left v), ?_⟩
  obtain ⟨z, rfl⟩ := projTorusMk_surjective v
  rw [isStrictMinTropConvex_iff_preimage, isStrictMinTropCone_iff] at hL
  intro x hx y hy hxne hyne
  have hpre : ∀ w : ι → ℝ, w ∈ projTorusMk ⁻¹' ((projTorusMk z + ·) '' L) →
      w - z ∈ projTorusMk ⁻¹' L := by
    rintro w ⟨u, hu, huw⟩
    have hsub : projTorusMk (w - z) = u := by rw [map_sub, ← huw, add_sub_cancel_left]
    simpa [hsub] using hu
  have hinf_eq : (x - z) ⊓ (y - z) = (x ⊓ y) - z :=
    funext fun i ↦ min_sub_sub_right (x i) (y i) (z i)
  have hxne' : projTorusMk ((x - z) ⊓ (y - z)) ≠ projTorusMk (x - z) := by
    rw [hinf_eq, map_sub, map_sub]; exact fun h ↦ hxne (sub_left_inj.mp h)
  have hyne' : projTorusMk ((x - z) ⊓ (y - z)) ≠ projTorusMk (y - z) := by
    rw [hinf_eq, map_sub, map_sub]; exact fun h ↦ hyne (sub_left_inj.mp h)
  have hint_sub : (x ⊓ y) - z ∈ interior (projTorusMk ⁻¹' L) :=
    hinf_eq ▸ hL.2 (hpre x hx) (hpre y hy) hxne' hyne'
  rw [← preimage_interior_projTorusMk] at hint_sub ⊢
  rw [Set.mem_preimage, map_sub] at hint_sub
  rw [Set.mem_preimage, ← image_add_left_interior]
  exact ⟨projTorusMk (x ⊓ y) - projTorusMk z, hint_sub, add_sub_cancel _ _⟩

@[grind =] theorem isStrictMinTropConvex_image_add_left_iff {L : Set (ProjTorus ι)}
    {v : ProjTorus ι} : IsStrictMinTropConvex ((v + ·) '' L) ↔ IsStrictMinTropConvex L := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_left v⟩
  have hEq : ((-v) + ·) '' ((v + ·) '' L) = L := by ext x; simp
  rw [← hEq]; exact h.image_add_left (-v)

/-- Pointwise translation `{v} + L` preserves strict min-tropical convexity. -/
theorem IsStrictMinTropConvex.singleton_add {L : Set (ProjTorus ι)}
    (hL : IsStrictMinTropConvex L) (v : ProjTorus ι) :
    IsStrictMinTropConvex (({v} : Set (ProjTorus ι)) + L) := by
  rw [Set.singleton_add]; exact hL.image_add_left v

/-- Every exposed point of a set in `ProjTorus ι` avoids the interior when `ι` is nontrivial. -/
theorem IsExposed.not_mem_interior [Nontrivial ι] {A : Set (ProjTorus ι)} {a : ProjTorus ι}
    (ha : IsExposed A a) : a ∉ interior A := by
  intro hint
  obtain ⟨j, hj⟩ := isExposed_iff.mp ha
  obtain ⟨i₀, hi₀⟩ := exists_ne j
  have himg : (0 : ProjTorus ι) ∈ interior (((-a) + ·) '' A) := by
    rw [← image_add_left_interior]
    exact ⟨a, hint, neg_add_cancel a⟩
  have hpre0 : (0 : ι → ℝ) ∈ interior (projTorusMk ⁻¹' (((-a) + ·) '' A)) := by
    rw [← preimage_interior_projTorusMk, Set.mem_preimage, map_zero]
    exact himg
  classical
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_add_smul_mem_interior hpre0 (Pi.single i₀ (1 : ℝ))
  have hmem' : a + projTorusMk (δ • Pi.single i₀ (1 : ℝ)) ∈ A := by
    rw [Set.mem_preimage, Set.mem_image, map_add, map_zero, zero_add] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    have hEq : b = a + projTorusMk (δ • Pi.single i₀ (1 : ℝ)) := by rw [← hba]; abel
    rwa [← hEq]
  have hsec : (a + projTorusMk (δ • Pi.single i₀ (1 : ℝ))) - a ∈ minSector j := by
    rw [add_sub_cancel_left, projTorusMk_mem_minSector_iff]
    intro k
    by_cases hk : k = i₀
    · subst hk; simp [hi₀, hδ.le]
    · simp [hi₀, hk]
  have h0 : projTorusMk (δ • Pi.single i₀ (1 : ℝ)) = 0 := by
    simpa using congrArg (· - a) ((isCoordExposed_iff.mp hj).2 _ hmem' hsec)
  obtain ⟨c, hc⟩ := projTorusMk_eq_zero_iff.mp h0
  have hcj : (0 : ℝ) = c := by simpa [hi₀.symm] using congrFun hc j
  have hci₀ : δ = c := by simpa using congrFun hc i₀
  linarith

end StrictMinTropGeneral

section StrictMinTropFinite

variable {ι : Type*} [Finite ι] [Nonempty ι]

/-- Open-segment characterization of strict min-tropical convexity: `L` is strictly min-tropically
convex if and only if `L` is min-tropically convex and `openMinTropSeg a b ⊆ interior L` for all
distinct `a, b ∈ L`. -/
theorem isStrictMinTropConvex_iff_openMinTropSeg_subset_interior {L : Set (ProjTorus ι)} :
    IsStrictMinTropConvex L ↔ IsMinTropConvex L ∧
      ∀ ⦃a⦄, a ∈ L → ∀ ⦃b⦄, b ∈ L → a ≠ b → openMinTropSeg a b ⊆ interior L := by
  refine ⟨fun hL ↦ ⟨hL.isMinTropConvex, fun a ha b hb _ u hu ↦ ?_⟩, fun ⟨hL, hseg⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := projTorusMk_surjective a; obtain ⟨y, rfl⟩ := projTorusMk_surjective b
    rw [openMinTropSeg_def, Set.mem_sdiff, mem_minTropSeg_projTorusMk_iff] at hu
    obtain ⟨⟨c, d, rfl⟩, hu_not⟩ := hu
    rw [isStrictMinTropConvex_iff_preimage, isStrictMinTropCone_iff] at hL
    have hint := hL.2 (hL.1.add_smul_one_mem ha c) (hL.1.add_smul_one_mem hb d)
      (by simpa using fun h ↦ hu_not (Set.mem_insert_iff.mpr (Or.inl h)))
      (by simpa using fun h ↦ hu_not (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h)))
    rwa [← preimage_interior_projTorusMk] at hint
  · rw [isStrictMinTropConvex_iff_preimage, isStrictMinTropCone_iff]
    refine ⟨isMinTropConvex_iff_preimage.mp hL, fun x hx y hy hxne hyne ↦ ?_⟩
    have hxy_ne : projTorusMk x ≠ projTorusMk y := fun heq ↦ by
      obtain ⟨c, rfl⟩ := projTorusMk_eq_iff.mp heq
      have hinf_eq : (y + c • (1 : ι → ℝ)) ⊓ y = y + (min c 0) • (1 : ι → ℝ) := by
        ext i; simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one, min_def]; split_ifs <;> linarith
      exact hyne (by rw [hinf_eq, projTorusMk_add_smul_one])
    have hu_mem : projTorusMk (x ⊓ y) ∈ openMinTropSeg (projTorusMk x) (projTorusMk y) := by
      rw [openMinTropSeg_def, Set.mem_sdiff]
      refine ⟨mem_minTropSeg_projTorusMk_iff.mpr ⟨0, 0, by simp⟩, ?_⟩
      rintro (h | h)
      · exact hxne h
      · exact hyne h
    have hint := hseg hx hy hxy_ne hu_mem; rwa [← preimage_interior_projTorusMk]

/-- Every strictly min-tropically convex set in `ProjTorus ι` is either a subsingleton or
pure-dimensional in the sense that `closure L = closure (interior L)`. -/
theorem IsStrictMinTropConvex.subsingleton_or_closure_eq_closure_interior
    {L : Set (ProjTorus ι)} (hL : IsStrictMinTropConvex L) :
    L.Subsingleton ∨ closure L = closure (interior L) := by
  by_cases hsub : L.Subsingleton
  · exact Or.inl hsub
  · right
    refine Set.Subset.antisymm (closure_minimal (fun x hx ↦ ?_) isClosed_closure)
      (closure_mono interior_subset)
    have hex_ne : ∃ y ∈ L, y ≠ x := by
      by_contra hall; push Not at hall
      exact hsub fun a ha b hb ↦ (hall a ha).trans (hall b hb).symm
    obtain ⟨y, hyL, hyx⟩ := hex_ne
    set L₀ : Set (ProjTorus ι) := ((-x) + ·) '' L
    have hL₀ : IsStrictMinTropConvex L₀ := hL.image_add_left (-x)
    have h0L₀ : (0 : ProjTorus ι) ∈ L₀ := ⟨x, hx, neg_add_cancel x⟩
    set y₀ : ProjTorus ι := -x + y
    have hy₀L₀ : y₀ ∈ L₀ := ⟨y, hyL, rfl⟩
    have hy₀_ne : (0 : ProjTorus ι) ≠ y₀ := fun h0 ↦
      hyx (by simpa [y₀] using congrArg (x + ·) h0.symm)
    cases nonempty_fintype ι
    set yh : ι → ℝ := canonCoord y₀
    have hyh_ne : yh ≠ 0 := mt canonCoord_eq_zero_iff.mp hy₀_ne.symm
    have hyh_pos : ∃ i₁ : ι, 0 < yh i₁ := by
      by_contra hall; push Not at hall
      exact hyh_ne (funext fun i ↦ le_antisymm (hall i) (canonCoord_nonneg y₀ i))
    obtain ⟨i₁, hi₁⟩ := hyh_pos
    obtain ⟨i₀, hi₀⟩ := exists_canonCoord_eq_zero y₀
    change yh i₀ = 0 at hi₀
    let f : ℝ → ProjTorus ι := fun ε ↦ projTorusMk fun j ↦ min 0 (yh j - ε)
    have hf_cont : Continuous f := continuous_projTorusMk.comp
      (continuous_pi fun j ↦ continuous_const.min (continuous_const.sub continuous_id))
    have hf0 : f 0 = 0 := by
      have hmin : (fun j ↦ min 0 (yh j - 0)) = 0 := funext fun j ↦ by
        rw [sub_zero, min_eq_left (canonCoord_nonneg y₀ j)]; rfl
      change projTorusMk (fun j ↦ min 0 (yh j - 0)) = 0; rw [hmin, map_zero]
    have hseq : ∀ n : ℕ, f (yh i₁ / ((n : ℝ) + 2)) ∈ interior L₀ := fun n ↦ by
      set ε : ℝ := yh i₁ / ((n : ℝ) + 2)
      have hε0 : 0 < ε := div_pos hi₁ (by positivity)
      have hε1 : ε < yh i₁ := div_lt_self hi₁ (by linarith)
      have hseg : f ε ∈ openMinTropSeg 0 y₀ := by
        rw [openMinTropSeg_def, Set.mem_sdiff]
        refine ⟨?_, ?_⟩
        · rw [show (0 : ProjTorus ι) = projTorusMk 0 from (map_zero projTorusMk).symm,
            ← projTorusMk_canonCoord y₀, mem_minTropSeg_projTorusMk_iff]
          exact ⟨0, -ε, congrArg projTorusMk (funext fun j ↦ by simp [yh, sub_eq_add_neg])⟩
        · rintro (h0 | hy)
          · change projTorusMk (fun j ↦ min 0 (yh j - ε)) = 0 at h0
            rw [← map_zero projTorusMk] at h0
            obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp h0
            have hci₀ : min 0 (yh i₀ - ε) = c := by simpa using congrFun hc i₀
            have hci₁ : min 0 (yh i₁ - ε) = c := by simpa using congrFun hc i₁
            rw [hi₀, zero_sub, min_eq_right (by linarith)] at hci₀
            rw [min_eq_left (sub_nonneg.mpr hε1.le)] at hci₁; linarith
          · have hy' : f ε = y₀ := Set.mem_singleton_iff.mp hy
            dsimp [f] at hy'; rw [← projTorusMk_canonCoord y₀] at hy'
            obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp hy'
            have hci₀ : min 0 (yh i₀ - ε) = yh i₀ + c := by simpa using congrFun hc i₀
            have hci₁ : min 0 (yh i₁ - ε) = yh i₁ + c := by simpa using congrFun hc i₁
            rw [hi₀, zero_sub, min_eq_right (by linarith), zero_add] at hci₀
            rw [min_eq_left (sub_nonneg.mpr hε1.le)] at hci₁; linarith
      exact (isStrictMinTropConvex_iff_openMinTropSeg_subset_interior.mp hL₀).2
        h0L₀ hy₀L₀ hy₀_ne hseg
    have hlim : Filter.Tendsto (fun n : ℕ ↦ f (yh i₁ / ((n : ℝ) + 2))) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, hf0] using (hf_cont.tendsto 0).comp
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h0_cl : (0 : ProjTorus ι) ∈ closure (interior L₀) :=
      mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hseq)
    have himg_cl : (x + ·) '' closure (interior L₀) = closure (interior L) := by
      rw [image_add_left_closure, image_add_left_interior]; congr 2; ext z; simp [L₀]
    rw [← himg_cl]; exact ⟨0, h0_cl, add_zero x⟩

/-- Every boundary point of a strictly min-tropically convex set `L` that lies in `L` is exposed
in `L`. -/
theorem IsStrictMinTropConvex.isExposed_of_mem_frontier {L : Set (ProjTorus ι)}
    (hL : IsStrictMinTropConvex L) {v : ProjTorus ι} (hvL : v ∈ L) (hvf : v ∈ frontier L) :
    IsExposed L v := by
  by_contra hnot
  obtain ⟨p, hpL, q, hqL, hvpq⟩ :=
    exists_mem_openMinTropSeg_of_not_isExposed hL.isMinTropConvex hvL hnot
  have hpq : p ≠ q := by rintro rfl; simp at hvpq
  exact hvf.2 ((isStrictMinTropConvex_iff_openMinTropSeg_subset_interior.mp hL).2
    hpL hqL hpq hvpq)

/-- Every boundary point of a closed strictly min-tropically convex set is exposed. -/
theorem IsStrictMinTropConvex.isExposed_of_mem_frontier_of_isClosed {L : Set (ProjTorus ι)}
    (hL : IsStrictMinTropConvex L) (hclosed : IsClosed L) {v : ProjTorus ι}
    (hvf : v ∈ frontier L) : IsExposed L v :=
  hL.isExposed_of_mem_frontier (hclosed.closure_eq ▸ frontier_subset_closure hvf) hvf

end StrictMinTropFinite

/-! ### 3. Monotonicity of Tropical $L^p$ Gauges and $\triangle$-Star-Convex Sets -/

section TriangStarConvex

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Coordinatewise monotonicity of `lpGauge p` in canonical coordinates when `p ≠ 0`. -/
theorem lpGauge_mono_of_canonCoord_le {p : ℝ≥0∞} (hp : p ≠ 0) {u v : ProjTorus ι}
    (huv : canonCoord u ≤ canonCoord v) : lpGauge p u ≤ lpGauge p v := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [lpGauge_top_eq_sup', lpGauge_top_eq_sup']
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      (huv i).trans (Finset.le_sup' (canonCoord v) (Finset.mem_univ i))
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp hpt
    rw [lpGauge_of_lt_top hp hpt, lpGauge_of_lt_top hp hpt]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦
        Real.rpow_nonneg (canonCoord_nonneg u i) _)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (canonCoord_nonneg u i) (huv i) hr.le)
      (by positivity)

/-- Strict coordinatewise monotonicity of `lpGauge p` when `0 < p < ⊤` and `u ≠ v`. -/
theorem lpGauge_lt_of_canonCoord_le_of_ne {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    {u v : ProjTorus ι} (huv : canonCoord u ≤ canonCoord v) (hne : u ≠ v) :
    lpGauge p u < lpGauge p v := by
  have hc_ne : canonCoord u ≠ canonCoord v := fun h ↦ hne (canonCoord_injective h)
  have hex : ∃ j₀ : ι, canonCoord u j₀ < canonCoord v j₀ := by
    by_contra hall; push Not at hall
    exact hc_ne (funext fun i ↦ le_antisymm (huv i) (hall i))
  obtain ⟨j₀, hj₀⟩ := hex
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [lpGauge_of_lt_top hp0 hpt, lpGauge_of_lt_top hp0 hpt]
  refine Real.rpow_lt_rpow (Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (canonCoord_nonneg u i) _) ?_ (by positivity)
  exact Finset.sum_lt_sum (fun i _ ↦ Real.rpow_le_rpow (canonCoord_nonneg u i) (huv i) hr.le)
    ⟨j₀, Finset.mem_univ j₀, Real.rpow_lt_rpow (canonCoord_nonneg u j₀) hj₀ hr⟩

/-- Counterexample on `ProjTorus (Fin 3)` to the unguarded boundary-exposedness statement:
the open tropical $L^2$ unit ball is nonempty and strictly min-tropically convex, yet has a
frontier point that is not exposed. -/
theorem exists_strictMinTropConvex_frontier_not_isExposed :
    ∃ (L : Set (ProjTorus (Fin 3))) (v : ProjTorus (Fin 3)),
      L.Nonempty ∧ IsStrictMinTropConvex L ∧ v ∈ frontier L ∧ ¬IsExposed L v := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set L : Set (ProjTorus (Fin 3)) := {u | lpGauge 2 u < 1}
  set v : ProjTorus (Fin 3) := projTorusMk ![0, 1, 0]
  have hv_coord : canonCoord v = ![0, 1, 0] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hv_gauge : lpGauge 2 v = 1 := by
    rw [lpGauge_of_lt_top (by norm_num) (by simp), hv_coord, Fin.sum_univ_three]; norm_num
  have hL_open : IsOpen L := isOpen_lt (continuous_lpGauge (p := 2)) continuous_const
  have hL_min : IsMinTropConvex L := by
    rw [isMinTropConvex_iff_minTropSeg_subset]; intro a ha b hb u hu
    rcases minTropSeg_subset_geodesicSeg_union a b 0 hu with hua | hub
    · exact (lpGauge_mono_of_canonCoord_le (by norm_num)
        (by simpa using mem_geodesicSeg_iff_canonCoord_le.mp hua)).trans_lt ha
    · exact (lpGauge_mono_of_canonCoord_le (by norm_num)
        (by simpa using mem_geodesicSeg_iff_canonCoord_le.mp hub)).trans_lt hb
  have hL_strict : IsStrictMinTropConvex L := IsStrictMinTropConvex.of_isOpen hL_min hL_open
  have hv_not_int : v ∉ interior L := by
    rw [hL_open.interior_eq]; change ¬lpGauge 2 v < 1; rw [hv_gauge]; exact lt_irrefl 1
  have hv_cl : v ∈ closure L := by
    let s : ℕ → ProjTorus (Fin 3) := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) • v
    have hs_mem : ∀ n : ℕ, s n ∈ L := fun n ↦ by
      have hc0 : 0 ≤ 1 - ((n : ℝ) + 2)⁻¹ := by
        have h1 : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith
      change lpGauge 2 ((1 - ((n : ℝ) + 2)⁻¹) • v) < 1
      rw [(isGauge_lpGauge (p := 2)).posHom v hc0, hv_gauge, mul_one]
      exact sub_lt_self 1 (by positivity)
    have hcoef_lim : Filter.Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_add_zero 2)
    exact mem_closure_of_tendsto (by simpa [s, one_smul] using hcoef_lim.smul_const v)
      (Filter.Eventually.of_forall hs_mem)
  have hv_not_exp : ¬IsExposed L v := fun h ↦ by
    obtain ⟨i, hi⟩ := isExposed_iff.mp h
    have hvL : v ∈ L := (isCoordExposed_iff.mp hi).1
    rw [hL_open.interior_eq] at hv_not_int; exact hv_not_int hvL
  exact ⟨L, v, ⟨0, by simp [L]⟩, hL_strict, ⟨hv_cl, hv_not_int⟩, hv_not_exp⟩

/-- A subset `K ⊆ ProjTorus ι` is `△`-star-convex with kernel `v` if `K` is nonempty and
contains `geodesicSeg v w` for every `w ∈ K`. -/
def IsTriangStarConvex (v : ProjTorus ι) (K : Set (ProjTorus ι)) : Prop :=
  K.Nonempty ∧ ∀ ⦃w⦄, w ∈ K → geodesicSeg v w ⊆ K

/-- Definitional expansion of `Papers.arxiv_2307_04465.IsTriangStarConvex`. -/
theorem isTriangStarConvex_def (v : ProjTorus ι) (K : Set (ProjTorus ι)) :
    IsTriangStarConvex v K = (K.Nonempty ∧ ∀ ⦃w⦄, w ∈ K → geodesicSeg v w ⊆ K) := by rfl
@[simp, grind =]
theorem isTriangStarConvex_iff {v : ProjTorus ι} {K : Set (ProjTorus ι)} :
    IsTriangStarConvex v K ↔ K.Nonempty ∧ ∀ ⦃w⦄, w ∈ K → geodesicSeg v w ⊆ K := Iff.rfl
/-- A subset `K ⊆ ProjTorus ι` is strictly `△`-star-convex with kernel `v` if `K` is nonempty
and `geodesicSeg v w \ {w} ⊆ interior K` for every `w ∈ K`. -/
def IsStrictTriangStarConvex (v : ProjTorus ι) (K : Set (ProjTorus ι)) : Prop :=
  K.Nonempty ∧ ∀ ⦃w⦄, w ∈ K → geodesicSeg v w \ {w} ⊆ interior K
/-- Definitional expansion of `Papers.arxiv_2307_04465.IsStrictTriangStarConvex`. -/
theorem isStrictTriangStarConvex_def (v : ProjTorus ι) (K : Set (ProjTorus ι)) :
    IsStrictTriangStarConvex v K =
      (K.Nonempty ∧ ∀ ⦃w⦄, w ∈ K → geodesicSeg v w \ {w} ⊆ interior K) := by rfl
@[simp, grind =]
theorem isStrictTriangStarConvex_iff {v : ProjTorus ι} {K : Set (ProjTorus ι)} :
    IsStrictTriangStarConvex v K ↔ K.Nonempty ∧ ∀ ⦃w⦄, w ∈ K → geodesicSeg v w \ {w} ⊆ interior K :=
  Iff.rfl

/-- Any `△`-star-convex set is nonempty. -/
theorem IsTriangStarConvex.nonempty {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsTriangStarConvex v K) : K.Nonempty := hK.1
/-- The kernel of a `△`-star-convex set belongs to the set. -/
theorem IsTriangStarConvex.kernel_mem {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsTriangStarConvex v K) : v ∈ K :=
  let ⟨_, hw⟩ := hK.1; hK.2 hw (left_mem_geodesicSeg v _)
/-- Any strictly `△`-star-convex set is nonempty. -/
theorem IsStrictTriangStarConvex.nonempty {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsStrictTriangStarConvex v K) : K.Nonempty := hK.1
/-- Every strictly `△`-star-convex set is `△`-star-convex with the same kernel. -/
theorem IsStrictTriangStarConvex.isTriangStarConvex {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsStrictTriangStarConvex v K) : IsTriangStarConvex v K := by
  refine ⟨hK.1, fun w hw x hx ↦ ?_⟩
  by_cases hxw : x = w
  · rwa [hxw]
  · exact interior_subset (hK.2 hw ⟨hx, hxw⟩)
/-- The kernel of a strictly `△`-star-convex set belongs to the set. -/
theorem IsStrictTriangStarConvex.kernel_mem {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsStrictTriangStarConvex v K) : v ∈ K := hK.isTriangStarConvex.kernel_mem
/-- Every singleton `{v}` is `△`-star-convex with kernel `v`. -/
theorem isTriangStarConvex_singleton (v : ProjTorus ι) :
    IsTriangStarConvex v ({v} : Set (ProjTorus ι)) :=
  ⟨⟨v, Set.mem_singleton v⟩, fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw, geodesicSeg_self]⟩
/-- Every singleton `{v}` is strictly `△`-star-convex with kernel `v`. -/
theorem isStrictTriangStarConvex_singleton (v : ProjTorus ι) :
    IsStrictTriangStarConvex v ({v} : Set (ProjTorus ι)) :=
  ⟨⟨v, Set.mem_singleton v⟩, fun w hw ↦ by
    rw [Set.mem_singleton_iff.mp hw, geodesicSeg_self, Set.sdiff_self]; exact Set.empty_subset _⟩
/-- The full torus `Set.univ` is `△`-star-convex with any kernel `v`. -/
theorem isTriangStarConvex_univ (v : ProjTorus ι) :
    IsTriangStarConvex v (Set.univ : Set (ProjTorus ι)) :=
  ⟨⟨v, Set.mem_univ v⟩, fun _ _ ↦ Set.subset_univ _⟩
/-- The full torus `Set.univ` is strictly `△`-star-convex with any kernel `v`. -/
theorem isStrictTriangStarConvex_univ (v : ProjTorus ι) :
    IsStrictTriangStarConvex v (Set.univ : Set (ProjTorus ι)) :=
  ⟨⟨v, Set.mem_univ v⟩, fun _ _ ↦ by simp⟩
/-- Any open `△`-star-convex set is strictly `△`-star-convex. -/
theorem IsStrictTriangStarConvex.of_isOpen {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsTriangStarConvex v K) (ho : IsOpen K) : IsStrictTriangStarConvex v K :=
  ⟨hK.1, fun _ hw ↦ by rw [ho.interior_eq]; exact Set.sdiff_subset.trans (hK.2 hw)⟩
/-- Left translation `(c + ·) '' K` preserves `△`-star-convexity with shifted kernel `c + v`. -/
theorem IsTriangStarConvex.image_add_left {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsTriangStarConvex v K) (c : ProjTorus ι) :
    IsTriangStarConvex (c + v) ((c + ·) '' K) := by
  refine ⟨hK.1.image (c + ·), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [geodesicSeg_add_left, Set.singleton_add]
  exact Set.image_mono (hK.2 hw)
@[grind =] theorem isTriangStarConvex_image_add_left_iff {v c : ProjTorus ι}
    {K : Set (ProjTorus ι)} :
    IsTriangStarConvex (c + v) ((c + ·) '' K) ↔ IsTriangStarConvex v K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_left c⟩
  have hK : ((-c) + ·) '' ((c + ·) '' K) = K := by ext x; simp
  have hv : (-c) + (c + v) = v := by abel
  rw [← hv, ← hK]; exact h.image_add_left (-c)
/-- Left translation `(c + ·) '' K` preserves strict `△`-star-convexity with shifted kernel
`c + v`. -/
theorem IsStrictTriangStarConvex.image_add_left {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsStrictTriangStarConvex v K) (c : ProjTorus ι) :
    IsStrictTriangStarConvex (c + v) ((c + ·) '' K) := by
  refine ⟨hK.1.image (c + ·), ?_⟩
  rintro _ ⟨w, hw, rfl⟩ x ⟨hx, hxw⟩
  rw [geodesicSeg_add_left, Set.singleton_add, Set.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx; rw [← image_add_left_interior]
  exact ⟨y, hK.2 hw ⟨hy, fun h ↦ hxw (by
    rw [Set.mem_singleton_iff.mp h]; exact Set.mem_singleton _)⟩, rfl⟩
@[grind =] theorem isStrictTriangStarConvex_image_add_left_iff {v c : ProjTorus ι}
    {K : Set (ProjTorus ι)} :
    IsStrictTriangStarConvex (c + v) ((c + ·) '' K) ↔ IsStrictTriangStarConvex v K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_left c⟩
  have hK : ((-c) + ·) '' ((c + ·) '' K) = K := by ext x; simp
  have hv : (-c) + (c + v) = v := by abel
  rw [← hv, ← hK]; exact h.image_add_left (-c)

/-- Every `△`-star-convex set with kernel `v` is star-convex at `v` in the real vector space
`ProjTorus ι`. -/
theorem IsTriangStarConvex.starConvex {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsTriangStarConvex v K) : StarConvex ℝ v K :=
  starConvex_iff_segment_subset.mpr fun _ hw ↦ (segment_subset_geodesicSeg v _).trans (hK.2 hw)

/-- Every `△`-star-convex set is min-tropically convex. -/
theorem IsTriangStarConvex.isMinTropConvex {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsTriangStarConvex v K) : IsMinTropConvex K :=
  isMinTropConvex_iff_minTropSeg_subset.mpr fun a ha b hb ↦
    (minTropSeg_subset_geodesicSeg_union a b v).trans (Set.union_subset (hK.2 ha) (hK.2 hb))

/-- The quotient image of the standard simplex in `ι → ℝ` equals the unit `asymDist` ball around
`0` in `ProjTorus ι`. -/
theorem projTorusMk_image_stdSimplex_eq :
    projTorusMk '' {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} =
      {u : ProjTorus ι | asymDist 0 u ≤ 1} := by
  ext u; refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨x, ⟨hx0, hxsum⟩, rfl⟩
    have hinf : 0 ≤ Finset.univ.inf' Finset.univ_nonempty x :=
      Finset.le_inf' Finset.univ_nonempty x fun i _ ↦ hx0 i
    have hcard : 0 ≤ (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty x :=
      mul_nonneg (Nat.cast_nonneg _) hinf
    change asymDist 0 (projTorusMk x) ≤ 1
    rw [← map_zero projTorusMk, asymDist_projTorusMk]; simp only [Pi.zero_apply, sub_zero, hxsum]
    linarith
  · change asymDist 0 u ≤ 1 at hu
    rw [asymDist_def, sub_zero, simplexGauge_def] at hu; simp only [Pi.one_apply, one_mul] at hu
    set m : ℝ := (1 - ∑ i, canonCoord u i) / (Fintype.card ι : ℝ)
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hm0 : 0 ≤ m := div_nonneg (sub_nonneg.mpr hu) (Nat.cast_nonneg _)
    refine ⟨canonCoord u + m • (1 : ι → ℝ), ⟨fun i ↦ add_nonneg (canonCoord_nonneg u i)
      (by simpa using hm0), ?_⟩, by rw [projTorusMk_add_smul_one, projTorusMk_canonCoord]⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm (Fintype.card ι : ℝ) m, div_mul_cancel₀ _ hcard]; ring

/-- Every min-tropical hyperplane `minHyperplane v` is `△`-star-convex with kernel `v` when `ι`
has at least two elements. -/
theorem isTriangStarConvex_minHyperplane [Nontrivial ι] (v : ProjTorus ι) :
    IsTriangStarConvex v (minHyperplane v) := by
  refine ⟨⟨v, ?_⟩, fun w hw u hu ↦ ?_⟩
  · obtain ⟨i, j, hij⟩ := exists_pair_ne ι; exact mem_minHyperplane_iff.mpr ⟨i, j, hij, by simp⟩
  · obtain ⟨i, j, hij, hwi, hwj⟩ := mem_minHyperplane_iff.mp hw
    have hle := mem_geodesicSeg_iff_canonCoord_le.mp hu
    exact mem_minHyperplane_iff.mpr ⟨i, j, hij,
      le_antisymm ((hle i).trans_eq hwi) (canonCoord_nonneg _ i),
      le_antisymm ((hle j).trans_eq hwj) (canonCoord_nonneg _ j)⟩

/-- Nesting of tropical $L^p$ unit balls: `{u | lpGauge p u ≤ 1} ⊆ {u | lpGauge q u ≤ 1}`
whenever `1 ≤ p ≤ q`. -/
theorem lpUnitBall_subset_of_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    {u : ProjTorus ι | lpGauge p u ≤ 1} ⊆ {u : ProjTorus ι | lpGauge q u ≤ 1} :=
  fun u hu ↦ (lpGauge_antitone hp hpq u).trans hu

/-- For `1 ≤ p < ⊤`, the unit `lpGauge p` ball is strictly `△`-star-convex with kernel `0`. -/
theorem isStrictTriangStarConvex_lpUnitBall {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) :
    IsStrictTriangStarConvex 0 {u : ProjTorus ι | lpGauge p u ≤ 1} := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'; have : Fact (1 ≤ p) := ⟨hp1⟩
  have hsub : {u : ProjTorus ι | lpGauge p u < 1} ⊆ interior {u : ProjTorus ι | lpGauge p u ≤ 1} :=
    interior_maximal (fun u (hu : lpGauge p u < 1) ↦ hu.le)
      (isOpen_lt (continuous_lpGauge (p := p)) continuous_const)
  refine ⟨⟨0, by simp⟩, fun w hw u ⟨hu, huw⟩ ↦ hsub ?_⟩
  exact (lpGauge_lt_of_canonCoord_le_of_ne hp0 hpt
    (by simpa using mem_geodesicSeg_iff_canonCoord_le.mp hu) huw).trans_le hw

/-- The unit `lpGauge ⊤` ball is `△`-star-convex with kernel `0`. -/
theorem isTriangStarConvex_lpUnitBall_top :
    IsTriangStarConvex 0 {u : ProjTorus ι | lpGauge ⊤ u ≤ 1} :=
  ⟨⟨0, by simp⟩, fun _ hw _ hu ↦ (lpGauge_mono_of_canonCoord_le ENNReal.top_ne_zero
    (by simpa using mem_geodesicSeg_iff_canonCoord_le.mp hu)).trans hw⟩

/-- The unit `asymDist` ball (equivalently the quotient image of the standard simplex) in
`ProjTorus (Fin 3)` is `△`-star-convex at `0`, yet not max-tropically convex. -/
theorem exists_triangStarConvex_not_isMaxTropConvex :
    ∃ K : Set (ProjTorus (Fin 3)),
      K = projTorusMk '' {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} ∧
      K = {u : ProjTorus (Fin 3) | asymDist 0 u ≤ 1} ∧
      IsTriangStarConvex 0 K ∧ ¬IsMaxTropConvex K := by
  set K : Set (ProjTorus (Fin 3)) := {u | asymDist 0 u ≤ 1}
  have hstar : IsTriangStarConvex 0 K := by
    rw [show K = {u : ProjTorus (Fin 3) | lpGauge 1 u ≤ 1} by
      ext u; simp [K, lpGauge_one_eq_asymDist]]
    exact (isStrictTriangStarConvex_lpUnitBall le_rfl ENNReal.one_ne_top).isTriangStarConvex
  have hnot_max : ¬IsMaxTropConvex K := fun hmax ↦ by
    set a : ProjTorus (Fin 3) := projTorusMk ![1, 0, 0]
    set b : ProjTorus (Fin 3) := projTorusMk ![0, 1, 0]
    have ha_coord : canonCoord a = ![1, 0, 0] :=
      canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 1) rfl
    have hb_coord : canonCoord b = ![0, 1, 0] :=
      canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
    have haK : a ∈ K := by simp [K, asymDist_def, simplexGauge_def, ha_coord, Fin.sum_univ_three]
    have hbK : b ∈ K := by simp [K, asymDist_def, simplexGauge_def, hb_coord, Fin.sum_univ_three]
    have hab_mem : projTorusMk ![1, 1, 0] ∈ maxTropSeg a b := by
      rw [mem_maxTropSeg_projTorusMk_iff]
      exact ⟨0, 0, congrArg projTorusMk (funext fun i ↦ by fin_cases i <;> norm_num)⟩
    have hmem : projTorusMk ![1, 1, 0] ∈ K :=
      (isMaxTropConvex_iff_maxTropSeg_subset.mp hmax) a haK b hbK hab_mem
    have hcoord : canonCoord (projTorusMk ![1, 1, 0]) = ![1, 1, 0] :=
      canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 2) rfl
    change asymDist 0 (projTorusMk ![1, 1, 0]) ≤ 1 at hmem
    simp only [asymDist_def, sub_zero, simplexGauge_def, Pi.one_apply, one_mul, hcoord,
      Fin.sum_univ_three] at hmem; norm_num at hmem
  exact ⟨K, projTorusMk_image_stdSimplex_eq.symm, rfl, hstar, hnot_max⟩

/-- In `ProjTorus (Fin 3)`, the unit `lpGauge ⊤` ball is not strictly `△`-star-convex at `0`. -/
theorem not_isStrictTriangStarConvex_lpUnitBall_top_fin_three :
    ¬IsStrictTriangStarConvex 0 {u : ProjTorus (Fin 3) | lpGauge ⊤ u ≤ 1} := fun hstrict ↦ by
  set B : Set (ProjTorus (Fin 3)) := {u | lpGauge ⊤ u ≤ 1}
  set w : ProjTorus (Fin 3) := projTorusMk ![0, 1, 1]
  set u : ProjTorus (Fin 3) := projTorusMk ![0, 1, 0]
  have hw_coord : canonCoord w = ![0, 1, 1] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hu_coord : canonCoord u = ![0, 1, 0] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hwB : w ∈ B := by
    change lpGauge ⊤ w ≤ 1; rw [lpGauge_top_eq_sup', hw_coord]
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num
  have hu_seg : u ∈ geodesicSeg 0 w := by
    rw [mem_geodesicSeg_iff_canonCoord_le, sub_zero, sub_zero, hu_coord, hw_coord]
    intro i; fin_cases i <;> norm_num
  have huw : u ≠ w := fun h ↦ by
    have h2 := congrFun (congrArg canonCoord h) 2; simp [hu_coord, hw_coord] at h2
  have hu_int : u ∈ interior B := hstrict.2 hwB ⟨hu_seg, huw⟩
  let seq : ℕ → ProjTorus (Fin 3) := fun n ↦ (1 + ((n : ℝ) + 1)⁻¹) • u
  have hseq_not : ∀ n : ℕ, seq n ∉ B := fun n ↦ by
    have hc0 : 0 ≤ 1 + ((n : ℝ) + 1)⁻¹ := by positivity
    change ¬lpGauge ⊤ ((1 + ((n : ℝ) + 1)⁻¹) • u) ≤ 1
    have hu_top : lpGauge ⊤ u = 1 := by
      rw [lpGauge_top_eq_sup', hu_coord]
      exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
          fin_cases i <;> norm_num)
        (Finset.le_sup' (f := (![0, 1, 0] : Fin 3 → ℝ)) (Finset.mem_univ 1))
    rw [(isGauge_lpGauge (p := ⊤)).posHom u hc0, hu_top, mul_one]
    linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds u) := by
    simpa [seq, one_smul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_add_zero 1)).smul_const u
  exact not_mem_interior_of_tendsto_compl hseq_not hseq_lim hu_int

private lemma complicatedFin3_not_pure :
    closure ({u : ProjTorus (Fin 3) | lpGauge 1 u ≤ 1} ∪
      geodesicSeg 0 (projTorusMk ![0, 0, 2])) ≠
      closure (interior ({u : ProjTorus (Fin 3) | lpGauge 1 u ≤ 1} ∪
        geodesicSeg 0 (projTorusMk ![0, 0, 2]))) := by
  intro heq
  set B : Set (ProjTorus (Fin 3)) := {u | lpGauge 1 u ≤ 1}
  set z : ProjTorus (Fin 3) := projTorusMk ![0, 0, 2]
  set S : Set (ProjTorus (Fin 3)) := geodesicSeg 0 z
  set K : Set (ProjTorus (Fin 3)) := B ∪ S
  have hz_coord : canonCoord z = ![0, 0, 2] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hz_cl : z ∈ closure (interior K) := heq ▸ subset_closure (Or.inr (right_mem_geodesicSeg 0 z))
  have hopen : IsOpen {u : ProjTorus (Fin 3) | 1 < lpGauge 1 u} :=
    isOpen_lt continuous_const (continuous_lpGauge (p := 1))
  have hz_gt : 1 < lpGauge 1 z := by rw [lpGauge_one_fin3, hz_coord]; norm_num
  obtain ⟨y, hy_gt, hy_int⟩ := mem_closure_iff.mp hz_cl _ hopen hz_gt
  change 1 < lpGauge 1 y at hy_gt
  have hyS : y ∈ S := (interior_subset hy_int).resolve_left fun hyB ↦ by
    change lpGauge 1 y ≤ 1 at hyB; linarith
  have hy_le : canonCoord y ≤ ![0, 0, 2] := by
    simpa [hz_coord] using mem_geodesicSeg_iff_canonCoord_le.mp hyS
  have hy0 : canonCoord y 0 = 0 := le_antisymm (hy_le 0) (canonCoord_nonneg y 0)
  have hy1 : canonCoord y 1 = 0 := le_antisymm (hy_le 1) (canonCoord_nonneg y 1)
  have hy2 : 1 < canonCoord y 2 := by rw [lpGauge_one_fin3, hy0, hy1] at hy_gt; linarith
  let f : ℕ → Fin 3 → ℝ := fun n ↦ canonCoord y + ![0, ((n : ℝ) + 1)⁻¹, 0]
  have hseq_not : ∀ n : ℕ, projTorusMk (f n) ∉ K := fun n ↦ by
    have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hcoord : canonCoord (projTorusMk (f n)) = f n := canonCoord_fin3 (fun i ↦ by
      fin_cases i <;> dsimp [f] <;> linarith [canonCoord_nonneg y 2]) (i₀ := 0)
      (by dsimp [f]; linarith)
    rintro (hB | hS)
    · change lpGauge 1 _ ≤ 1 at hB; rw [lpGauge_one_fin3, hcoord] at hB; dsimp [f] at hB; linarith
    · have h1 := mem_geodesicSeg_iff_canonCoord_le.mp hS 1
      rw [sub_zero, sub_zero, hcoord, hz_coord] at h1; dsimp [f] at h1; linarith
  have hseq_lim : Filter.Tendsto (fun n ↦ projTorusMk (f n)) Filter.atTop (nhds y) := by
    simpa [projTorusMk_canonCoord] using tendsto_projTorusMk_fin3 (f := f) (a := canonCoord y)
      (by dsimp [f]; simp) (by dsimp [f]; simpa [hy1] using tendsto_inv_add_zero 1)
      (by dsimp [f]; simp)
  exact not_mem_interior_of_tendsto_compl hseq_not hseq_lim hy_int

private lemma complicatedFin3_not_closed_exp :
    ¬IsClosed {a : ProjTorus (Fin 3) | IsExposed
      ({u : ProjTorus (Fin 3) | lpGauge 1 u ≤ 1} ∪
        geodesicSeg 0 (projTorusMk ![0, 0, 2])) a} := by
  intro hclosed
  set B : Set (ProjTorus (Fin 3)) := {u | lpGauge 1 u ≤ 1}
  set z : ProjTorus (Fin 3) := projTorusMk ![0, 0, 2]
  set K : Set (ProjTorus (Fin 3)) := B ∪ geodesicSeg 0 z
  have hz_coord : canonCoord z = ![0, 0, 2] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  let g : ℕ → Fin 3 → ℝ := fun n ↦ ![0, ((n : ℝ) + 2)⁻¹, 1 - ((n : ℝ) + 2)⁻¹]
  set p : ProjTorus (Fin 3) := projTorusMk ![0, 0, 1]
  have ha_exp : ∀ n : ℕ, IsExposed K (projTorusMk (g n)) := fun n ↦ by
    set ε : ℝ := ((n : ℝ) + 2)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have ha_coord : canonCoord (projTorusMk (g n)) = ![0, ε, 1 - ε] :=
      canonCoord_fin3 (fun i ↦ by fin_cases i <;> dsimp [g] <;> linarith) (i₀ := 0) rfl
    have haB : projTorusMk (g n) ∈ B := by
      change lpGauge 1 _ ≤ 1; rw [lpGauge_one_fin3, ha_coord]; norm_num
    refine isExposed_iff.mpr ⟨0, isCoordExposed_iff.mpr ⟨Or.inl haB, fun b hbK hba ↦ ?_⟩⟩
    have hba' : b - projTorusMk (g n) =
        projTorusMk (canonCoord b - canonCoord (projTorusMk (g n))) := by
      rw [map_sub, projTorusMk_canonCoord, projTorusMk_canonCoord]
    rw [hba', projTorusMk_mem_minSector_iff] at hba
    have hb01 : canonCoord b 0 ≤ canonCoord b 1 - ε := by simpa [ha_coord] using hba 1
    have hb02 : canonCoord b 0 ≤ canonCoord b 2 - (1 - ε) := by simpa [ha_coord] using hba 2
    have hb1_pos : 0 < canonCoord b 1 := by linarith [canonCoord_nonneg b 0]
    have hb2_pos : 0 < canonCoord b 2 := by linarith [canonCoord_nonneg b 0]
    have hb0_zero : canonCoord b 0 = 0 := by
      obtain ⟨i₀, hi₀⟩ := exists_canonCoord_eq_zero b; fin_cases i₀ <;> dsimp at hi₀ <;> linarith
    have hbB : b ∈ B := hbK.resolve_right fun hbS ↦ by
      have h1 := mem_geodesicSeg_iff_canonCoord_le.mp hbS 1
      simp only [sub_zero, hz_coord] at h1; dsimp at h1; linarith
    change lpGauge 1 b ≤ 1 at hbB; rw [lpGauge_one_fin3, hb0_zero] at hbB
    refine canonCoord_injective (funext fun i ↦ ?_)
    rw [ha_coord]; fin_cases i <;> simp [hb0_zero] <;> linarith
  have ha_lim : Filter.Tendsto (fun n ↦ projTorusMk (g n)) Filter.atTop (nhds p) :=
    tendsto_projTorusMk_fin3 (f := g) (a := ![0, 0, 1]) (by simp [g])
      (by simpa [g] using tendsto_inv_add_zero 2)
      (by simpa [g] using tendsto_const_nhds.sub (tendsto_inv_add_zero 2))
  obtain ⟨i, hi⟩ := isExposed_iff.mp
    (hclosed.mem_of_tendsto ha_lim (Filter.Eventually.of_forall ha_exp))
  have hp_coord : canonCoord p = ![0, 0, 1] :=
    canonCoord_fin3 (fun j ↦ by fin_cases j <;> norm_num) (i₀ := 0) rfl
  have hzp_ne : z ≠ p := fun h ↦ by
    have h2 := congrFun (congrArg canonCoord h) 2; simp [hz_coord, hp_coord] at h2
  have h0p_ne : (0 : ProjTorus (Fin 3)) ≠ p := fun h ↦ by
    have h2 := congrFun (congrArg canonCoord h) 2; simp [hp_coord] at h2
  have hz_sub : z - p = projTorusMk ![0, 0, 1] := by
    rw [← map_sub]; exact congrArg projTorusMk (funext fun j ↦ by fin_cases j <;> norm_num)
  have h0_sub : (0 : ProjTorus (Fin 3)) - p = projTorusMk ![0, 0, -1] := by
    rw [zero_sub, ← map_neg]
    exact congrArg projTorusMk (funext fun j ↦ by fin_cases j <;> norm_num)
  fin_cases i
  · exact hzp_ne ((isCoordExposed_iff.mp hi).2 z (Or.inr (right_mem_geodesicSeg 0 z))
      (by rw [hz_sub, projTorusMk_mem_minSector_iff]; intro j; fin_cases j <;> norm_num))
  · exact hzp_ne ((isCoordExposed_iff.mp hi).2 z (Or.inr (right_mem_geodesicSeg 0 z))
      (by rw [hz_sub, projTorusMk_mem_minSector_iff]; intro j; fin_cases j <;> norm_num))
  · exact h0p_ne ((isCoordExposed_iff.mp hi).2 0 (Or.inl (by simp [B]))
      (by rw [h0_sub, projTorusMk_mem_minSector_iff]; intro j; fin_cases j <;> norm_num))

/-- Witness in `ProjTorus (Fin 3)` of a `△`-star-convex set that is not pure-dimensional, whose
set of exposed points is not closed, and that is neither ordinarily convex nor strictly
`△`-star-convex. -/
theorem exists_complicated_triangStarConvex_fin_three :
    ∃ K : Set (ProjTorus (Fin 3)),
      IsTriangStarConvex 0 K ∧ closure K ≠ closure (interior K) ∧
      ¬IsClosed {a : ProjTorus (Fin 3) | IsExposed K a} ∧ ¬Convex ℝ K ∧
      ¬IsStrictTriangStarConvex 0 K := by
  set B : Set (ProjTorus (Fin 3)) := {u | lpGauge 1 u ≤ 1}
  set z : ProjTorus (Fin 3) := projTorusMk ![0, 0, 2]
  set K : Set (ProjTorus (Fin 3)) := B ∪ geodesicSeg 0 z
  have hz_coord : canonCoord z = ![0, 0, 2] :=
    canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
  have hB_star : IsTriangStarConvex 0 B :=
    (isStrictTriangStarConvex_lpUnitBall le_rfl ENNReal.one_ne_top).isTriangStarConvex
  have hK_star : IsTriangStarConvex 0 K := by
    refine ⟨⟨0, Or.inl (by simp [B])⟩, fun w hw u hu ↦ ?_⟩
    rcases hw with hwB | hwS; · exact Or.inl (hB_star.2 hwB hu)
    · right; rw [mem_geodesicSeg_iff_canonCoord_le] at hu hwS ⊢
      simp only [sub_zero] at hu hwS ⊢; exact hu.trans hwS
  have hz_mem_K : z ∈ K := Or.inr (right_mem_geodesicSeg 0 z)
  have hnot_conv : ¬Convex ℝ K := fun hconv ↦ by
    set e₁ : ProjTorus (Fin 3) := projTorusMk ![0, 1, 0]
    have he₁_coord : canonCoord e₁ = ![0, 1, 0] :=
      canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
    have he₁K : e₁ ∈ K := Or.inl (by
      change lpGauge 1 e₁ ≤ 1; rw [lpGauge_one_fin3, he₁_coord]; norm_num)
    have hmid : (2⁻¹ : ℝ) • e₁ + (2⁻¹ : ℝ) • z ∈ K :=
      hconv he₁K hz_mem_K (by norm_num) (by norm_num) (by norm_num)
    have hmid_coord : canonCoord ((2⁻¹ : ℝ) • e₁ + (2⁻¹ : ℝ) • z) = ![0, 2⁻¹, 1] := by
      have hEq : (2⁻¹ : ℝ) • e₁ + (2⁻¹ : ℝ) • z = projTorusMk ![0, 2⁻¹, 1] := by
        rw [← map_smul, ← map_smul, ← map_add]
        exact congrArg projTorusMk (funext fun i ↦ by fin_cases i <;> norm_num)
      rw [hEq]; exact canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
    rcases hmid with hB | hS
    · change lpGauge 1 _ ≤ 1 at hB; rw [lpGauge_one_fin3, hmid_coord] at hB; norm_num at hB
    · have h1 := mem_geodesicSeg_iff_canonCoord_le.mp hS 1
      simp [hmid_coord, hz_coord] at h1; norm_num at h1
  have hnot_strict : ¬IsStrictTriangStarConvex 0 K := fun hstrict ↦ by
    set m : ProjTorus (Fin 3) := projTorusMk ![0, 0, 3 / 2]
    have hm_coord : canonCoord m = ![0, 0, 3 / 2] :=
      canonCoord_fin3 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
    have hm_seg : m ∈ geodesicSeg 0 z := by
      rw [mem_geodesicSeg_iff_canonCoord_le, sub_zero, sub_zero, hm_coord, hz_coord]
      intro i; fin_cases i <;> norm_num
    have hmz : m ≠ z := fun h ↦ by
      have h2 := congrFun (congrArg canonCoord h) 2; simp [hm_coord, hz_coord] at h2; norm_num at h2
    have hm_int : m ∈ interior K := hstrict.2 hz_mem_K ⟨hm_seg, hmz⟩
    let f : ℕ → Fin 3 → ℝ := fun n ↦ ![0, ((n : ℝ) + 1)⁻¹, 3 / 2]
    have hseq_not : ∀ n : ℕ, projTorusMk (f n) ∉ K := fun n ↦ by
      have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hcoord : canonCoord (projTorusMk (f n)) = f n := canonCoord_fin3
        (fun i ↦ by fin_cases i <;> dsimp [f] <;> [norm_num; exact hinv.le; norm_num]) (i₀ := 0) rfl
      rintro (hB | hS)
      · change lpGauge 1 _ ≤ 1 at hB; rw [lpGauge_one_fin3, hcoord] at hB; simp [f] at hB; linarith
      · have h1 := mem_geodesicSeg_iff_canonCoord_le.mp hS 1
        rw [sub_zero, sub_zero, hcoord, hz_coord] at h1; dsimp [f] at h1; linarith
    exact not_mem_interior_of_tendsto_compl hseq_not (tendsto_projTorusMk_fin3 (f := f)
      (a := ![0, 0, 3 / 2]) (by simp [f]) (by simpa [f] using tendsto_inv_add_zero 1)
      (by simp [f])) hm_int
  exact ⟨K, hK_star, complicatedFin3_not_pure, complicatedFin3_not_closed_exp,
    hnot_conv, hnot_strict⟩

end TriangStarConvex

/-! ### 4. Equivalence with Strict Min-Tropical Convexity and Exposed Points -/

section StrictEquivalenceAndExposed

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma not_isCoordExposed_of_witness
    {K : Set (ProjTorus ι)} (hK : IsTriangStarConvex 0 K) {x u : ProjTorus ι} {k : ι}
    (hk : IsCoordExposed K k x) (hu : u ∈ K) (y : ι → ℝ) (hy_ob : y ∈ orthantBoundary ι)
    (hy_le : y ≤ canonCoord u) (hy_ne : y ≠ canonCoord x)
    (hy_min : ∀ m, (y - canonCoord x) k ≤ (y - canonCoord x) m) : False := by
  set b : ProjTorus ι := projTorusMk y
  have hb_coord : canonCoord b = y := canonCoord_projTorusMk_eq_self hy_ob
  have hbK : b ∈ K := hK.2 hu (mem_geodesicSeg_iff_canonCoord_le.mpr (by simpa [hb_coord]))
  have hbx : b ≠ x := fun h ↦ hy_ne (hb_coord.symm.trans (congrArg canonCoord h))
  have hbk : b - x ∈ minSector k := by
    have hsub : b - x = projTorusMk (y - canonCoord x) := by rw [map_sub, projTorusMk_canonCoord]
    rw [hsub, projTorusMk_mem_minSector_iff]
    exact hy_min
  exact hbx ((isCoordExposed_iff.mp hk).2 b hbK hbk)

private lemma isStrictTriangStarConvex_zero_of_isStrictMinTropConvex
    {K : Set (ProjTorus ι)} (hK : IsTriangStarConvex 0 K) (hstrict : IsStrictMinTropConvex K)
    (h0_int : (0 : ProjTorus ι) ∈ interior K) :
    IsStrictTriangStarConvex 0 K := by
  classical
  refine ⟨hK.1, fun w hw x ⟨hx_seg, hxw⟩ ↦ ?_⟩
  by_cases hx0 : x = 0
  · rwa [hx0]
  · have hxK : x ∈ K := hK.2 hw hx_seg
    suffices hnot_exp : ¬IsExposed K x by
      obtain ⟨p, hpK, q, hqK, hxpq⟩ :=
        exists_mem_openMinTropSeg_of_not_isExposed hstrict.isMinTropConvex hxK hnot_exp
      have hpq : p ≠ q := by rintro rfl; simp at hxpq
      exact (isStrictMinTropConvex_iff_openMinTropSeg_subset_interior.mp hstrict).2
        hpK hqK hpq hxpq
    rintro h_exp
    obtain ⟨k, hk⟩ := isExposed_iff.mp h_exp
    set xh : ι → ℝ := canonCoord x; set wh : ι → ℝ := canonCoord w
    have hxw_le : xh ≤ wh := by simpa [xh, wh] using mem_geodesicSeg_iff_canonCoord_le.mp hx_seg
    have hxh_ne0 : xh ≠ 0 := mt canonCoord_eq_zero_iff.mp hx0
    have hxh_ne_wh : xh ≠ wh := fun h ↦ hxw (canonCoord_injective h)
    obtain ⟨i₀, hi₀⟩ := exists_canonCoord_eq_zero w; change wh i₀ = 0 at hi₀
    have hxi₀ : xh i₀ = 0 := le_antisymm ((hxw_le i₀).trans_eq hi₀) (canonCoord_nonneg x i₀)
    by_cases hxk_pos : 0 < xh k
    · set y : ι → ℝ := Function.update xh k 0
      refine not_isCoordExposed_of_witness hK hk hw y
        (mem_orthantBoundary_iff.mpr ⟨fun j ↦ by
          by_cases hj : j = k
          · subst hj; simp [y]
          · dsimp [y]; rw [Function.update_of_ne hj]; exact canonCoord_nonneg x j, k, by simp [y]⟩)
        (fun j ↦ by
          by_cases hj : j = k
          · subst hj; simpa [y] using canonCoord_nonneg w j
          · dsimp [y]; rw [Function.update_of_ne hj]; exact hxw_le j)
        (fun h ↦ by have hk0 := congrFun h k; simp [y] at hk0; linarith)
        (fun j ↦ by
          by_cases hj : j = k
          · subst hj; exact le_rfl
          · change y k - xh k ≤ y j - xh j
            dsimp [y]; rw [Function.update_self, Function.update_of_ne hj]; linarith)
    · have hxk0 : xh k = 0 := le_antisymm (not_lt.mp hxk_pos) (canonCoord_nonneg x k)
      by_cases hex_lt : ∃ j₁ : ι, j₁ ≠ k ∧ xh j₁ < wh j₁
      · obtain ⟨j₁, hj₁k, hj₁_lt⟩ := hex_lt
        set y : ι → ℝ := Function.update xh j₁ (wh j₁)
        refine not_isCoordExposed_of_witness hK hk hw y
          (mem_orthantBoundary_iff.mpr ⟨fun j ↦ by
            by_cases hj : j = j₁
            · subst hj; simpa [y] using canonCoord_nonneg w j
            · dsimp [y]; rw [Function.update_of_ne hj]; exact canonCoord_nonneg x j,
            k, by dsimp [y]; rw [Function.update_of_ne hj₁k.symm]; exact hxk0⟩)
          (fun j ↦ by
            by_cases hj : j = j₁
            · subst hj; dsimp [y]; rw [Function.update_self]
            · dsimp [y]; rw [Function.update_of_ne hj]; exact hxw_le j)
          (fun h ↦ by have hj0 := congrFun h j₁; simp [y] at hj0; linarith)
          (fun j ↦ by
            change y k - xh k ≤ y j - xh j; dsimp [y]; rw [Function.update_of_ne hj₁k.symm]
            by_cases hj : j = j₁
            · subst hj; rw [Function.update_self]; linarith
            · rw [Function.update_of_ne hj]; linarith)
      · push Not at hex_lt
        have hall_eq : ∀ ℓ : ι, ℓ ≠ k → xh ℓ = wh ℓ :=
          fun ℓ hℓ ↦ le_antisymm (hxw_le ℓ) (hex_lt ℓ hℓ)
        have hwk_pos : 0 < wh k := by
          by_contra hle
          have hwk0 : wh k = 0 := le_antisymm (not_lt.mp hle) (canonCoord_nonneg w k)
          exact hxh_ne_wh (funext fun ℓ ↦ by
            by_cases hℓ : ℓ = k
            · subst hℓ; rw [hxk0, hwk0]
            · exact hall_eq ℓ hℓ)
        have hi₀k : i₀ ≠ k := by rintro rfl; linarith
        have hex_pos : ∃ j₂ : ι, 0 < xh j₂ := by
          by_contra hall; push Not at hall
          exact hxh_ne0 (funext fun j ↦ le_antisymm (hall j) (canonCoord_nonneg x j))
        obtain ⟨j₂, hj₂⟩ := hex_pos
        have hj₂k : j₂ ≠ k := by rintro rfl; linarith
        have hj₂i₀ : j₂ ≠ i₀ := by rintro rfl; linarith
        set mh : ι → ℝ := (2⁻¹ : ℝ) • (xh + wh)
        have hmh_ob : mh ∈ orthantBoundary ι := mem_orthantBoundary_iff.mpr
          ⟨fun j ↦ mul_nonneg (by norm_num) (add_nonneg (canonCoord_nonneg x j)
            (canonCoord_nonneg w j)), i₀, by simp [mh, hxi₀, hi₀]⟩
        set m : ProjTorus ι := projTorusMk mh
        have hm_coord : canonCoord m = mh := canonCoord_projTorusMk_eq_self hmh_ob
        have hm_seg : m ∈ openMinTropSeg x w := by
          rw [openMinTropSeg_def, Set.mem_sdiff]; refine ⟨?_, ?_⟩
          · rw [← projTorusMk_canonCoord x, ← projTorusMk_canonCoord w,
              mem_minTropSeg_projTorusMk_iff]
            refine ⟨2⁻¹ * wh k, 0, congrArg projTorusMk (funext fun ℓ ↦ ?_)⟩
            simp only [mh, Pi.inf_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
              mul_one, add_zero]
            by_cases hℓ : ℓ = k
            · subst hℓ; change 2⁻¹ * (xh ℓ + wh ℓ) = min (xh ℓ + 2⁻¹ * wh ℓ) (wh ℓ)
              rw [hxk0, zero_add, min_eq_left (by linarith)]; ring
            · change 2⁻¹ * (xh ℓ + wh ℓ) = min (xh ℓ + 2⁻¹ * wh k) (wh ℓ)
              rw [hall_eq ℓ hℓ, min_eq_right (by linarith)]; ring
          · rintro (hmx | hmw)
            · have hmk := congrFun (congrArg canonCoord (Set.mem_singleton_iff.mp hmx)) k
              rw [hm_coord] at hmk; change mh k = xh k at hmk
              dsimp [mh] at hmk; rw [hxk0, zero_add] at hmk; linarith
            · have hmk := congrFun (congrArg canonCoord (Set.mem_singleton_iff.mp hmw)) k
              rw [hm_coord] at hmk; change mh k = wh k at hmk
              dsimp [mh] at hmk; rw [hxk0, zero_add] at hmk; linarith
        have hxw_ne : x ≠ w := fun h ↦ hxh_ne_wh (congrArg canonCoord h)
        have hmh_int : mh ∈ interior (projTorusMk ⁻¹' K) := by
          rw [← preimage_interior_projTorusMk, Set.mem_preimage]
          exact (isStrictMinTropConvex_iff_openMinTropSeg_subset_interior.mp hstrict).2
            hxK hw hxw_ne hm_seg
        obtain ⟨δ, hδ, hc_mem⟩ :=
          exists_pos_add_smul_mem_interior hmh_int (-Pi.single i₀ (1 : ℝ))
        set c : ι → ℝ := mh + δ • (-Pi.single i₀ (1 : ℝ))
        have hc_inf : Finset.univ.inf' Finset.univ_nonempty c = -δ := by
          refine le_antisymm ((Finset.inf'_le c (Finset.mem_univ i₀)).trans_eq
              (by simp [c, mh, hxi₀, hi₀])) (Finset.le_inf' Finset.univ_nonempty c fun j _ ↦ ?_)
          by_cases hj : j = i₀
          · subst hj; simp [c, mh, hxi₀, hi₀]
          · simp only [c, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, hj,
              ↓reduceIte, neg_zero, smul_zero, add_zero]
            linarith [(mem_orthantBoundary_iff.mp hmh_ob).1 j]
        set b_vec : ι → ℝ := xh + Pi.single j₂ δ
        refine not_isCoordExposed_of_witness hK hk hc_mem b_vec
          (mem_orthantBoundary_iff.mpr ⟨fun j ↦ by
            by_cases hj : j = j₂
            · subst hj; simp [b_vec]; linarith [canonCoord_nonneg x j]
            · dsimp [b_vec]; rw [Pi.single_eq_of_ne hj, add_zero]; exact canonCoord_nonneg x j,
            i₀, by simp [b_vec, hxi₀, hj₂i₀.symm]⟩)
          (fun j ↦ by
            rw [canonCoord_projTorusMk, hc_inf, sub_neg_eq_add]
            by_cases hjj₂ : j = j₂
            · subst hjj₂; have hmj₂ : mh j = xh j := by simp [mh, hall_eq j hj₂k]; ring
              simp [b_vec, c, hmj₂, hj₂i₀]
            · by_cases hji₀ : j = i₀
              · subst hji₀; simp [b_vec, c, hxi₀, mh, hi₀, hj₂i₀.symm]
              · by_cases hjk : j = k
                · subst hjk; simp [b_vec, c, hxk0, mh, hi₀k.symm, hj₂k.symm]; linarith
                · have hmj : mh j = xh j := by simp [mh, hall_eq j hjk]; ring
                  simp [b_vec, c, hjj₂, hji₀, hmj, hδ.le])
          (fun h ↦ by have hj2 := congrFun h j₂; simp [b_vec] at hj2; linarith)
          (fun j ↦ by
            change b_vec k - xh k ≤ b_vec j - xh j
            dsimp [b_vec]; rw [Pi.single_eq_of_ne hj₂k.symm]
            by_cases hj : j = j₂
            · subst hj; rw [Pi.single_eq_same]; linarith
            · rw [Pi.single_eq_of_ne hj]; linarith)

/-- A `△`-star-convex set `K ≠ {v}` with kernel `v` is strictly `△`-star-convex if and only if
it is strictly min-tropically convex and `v ∈ interior K`. -/
theorem isStrictTriangStarConvex_iff_isStrictMinTropConvex_and_mem_interior
    {v : ProjTorus ι} {K : Set (ProjTorus ι)} (hK : IsTriangStarConvex v K) (hne : K ≠ {v}) :
    IsStrictTriangStarConvex v K ↔ IsStrictMinTropConvex K ∧ v ∈ interior K := by
  refine ⟨fun hstrict ↦ ⟨?_, ?_⟩, fun ⟨hstrict, hv_int⟩ ↦ ?_⟩
  · rw [isStrictMinTropConvex_iff_openMinTropSeg_subset_interior]
    refine ⟨hK.isMinTropConvex, fun a ha b hb hab u hu ↦ ?_⟩
    rw [openMinTropSeg_def, Set.mem_sdiff] at hu
    rcases minTropSeg_subset_geodesicSeg_union a b v hu.1 with hua | hub
    · exact hstrict.2 ha ⟨hua, fun h ↦ hu.2 (Set.mem_insert_iff.mpr (Or.inl h))⟩
    · exact hstrict.2 hb ⟨hub, fun h ↦ hu.2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h))⟩
  · have hex : ∃ w ∈ K, w ≠ v := by
      by_contra hall; push Not at hall
      exact hne (Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx))
        (Set.singleton_subset_iff.mpr hK.kernel_mem))
    obtain ⟨w, hwK, hwv⟩ := hex
    exact hstrict.2 hwK ⟨left_mem_geodesicSeg v w, hwv.symm⟩
  · set K₀ : Set (ProjTorus ι) := ((-v) + ·) '' K
    have hK₀ : IsTriangStarConvex 0 K₀ := by simpa [K₀, neg_add_cancel] using hK.image_add_left (-v)
    have h0_int : (0 : ProjTorus ι) ∈ interior K₀ := by
      rw [← image_add_left_interior]; exact ⟨v, hv_int, neg_add_cancel v⟩
    have hback := (isStrictTriangStarConvex_zero_of_isStrictMinTropConvex hK₀
      (hstrict.image_add_left (-v)) h0_int).image_add_left v
    have hK_eq : (v + ·) '' K₀ = K := by ext x; simp [K₀]
    rwa [add_zero, hK_eq] at hback

/-- In dimension `3 ≤ Fintype.card ι`, the kernel `v` of any `△`-star-convex, strictly
min-tropically convex set `K ≠ {v}` automatically lies in `interior K`. -/
theorem IsTriangStarConvex.kernel_mem_interior_of_isStrictMinTropConvex
    (hcard : 3 ≤ Fintype.card ι) {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsTriangStarConvex v K) (hne : K ≠ {v}) (hstrict : IsStrictMinTropConvex K) :
    v ∈ interior K := by
  classical
  set K₀ : Set (ProjTorus ι) := ((-v) + ·) '' K
  have hK₀ : IsTriangStarConvex 0 K₀ := by simpa [K₀, neg_add_cancel] using hK.image_add_left (-v)
  have hstrict₀ : IsStrictMinTropConvex K₀ := hstrict.image_add_left (-v)
  have hK₀_ne : K₀ ≠ {0} := fun h ↦ hne (by
    have hEq : (v + ·) '' K₀ = K := by ext x; simp [K₀]
    rw [← hEq, h, Set.image_singleton, add_zero])
  suffices h0_int : (0 : ProjTorus ι) ∈ interior K₀ by
    rw [← image_add_left_interior] at h0_int
    obtain ⟨y, hy, hy0⟩ := h0_int
    have hvy : v = y := by simpa using congrArg (v + ·) hy0.symm
    rwa [hvy]
  have htwo_pos : ∀ {u : ProjTorus ι}, u ∈ K₀ → ∀ {j₁ j₂ : ι}, j₁ ≠ j₂ →
      0 < canonCoord u j₁ → 0 < canonCoord u j₂ → (0 : ProjTorus ι) ∈ interior K₀ := by
    intro u hu j₁ j₂ hj₁₂ hj₁ hj₂
    set p₁ : ProjTorus ι := projTorusMk (Pi.single j₁ (canonCoord u j₁))
    set p₂ : ProjTorus ι := projTorusMk (Pi.single j₂ (canonCoord u j₂))
    have hp₁_coord : canonCoord p₁ = Pi.single j₁ (canonCoord u j₁) :=
      canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr
        ⟨fun k ↦ by by_cases hk : k = j₁ <;> simp [hk, hj₁.le], j₂, by simp [hj₁₂.symm]⟩)
    have hp₂_coord : canonCoord p₂ = Pi.single j₂ (canonCoord u j₂) :=
      canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr
        ⟨fun k ↦ by by_cases hk : k = j₂ <;> simp [hk, hj₂.le], j₁, by simp [hj₁₂]⟩)
    have hp₁K : p₁ ∈ K₀ := hK₀.2 hu (mem_geodesicSeg_iff_canonCoord_le.mpr (fun k ↦ by
      rw [sub_zero, sub_zero, hp₁_coord]
      by_cases hk : k = j₁
      · subst hk; simp
      · simp [hk, canonCoord_nonneg]))
    have hp₂K : p₂ ∈ K₀ := hK₀.2 hu (mem_geodesicSeg_iff_canonCoord_le.mpr (fun k ↦ by
      rw [sub_zero, sub_zero, hp₂_coord]
      by_cases hk : k = j₂
      · subst hk; simp
      · simp [hk, canonCoord_nonneg]))
    have hp₁₂_ne : p₁ ≠ p₂ := fun h ↦ by
      have h1 := congrFun (congrArg canonCoord h) j₁
      simp [hp₁_coord, hp₂_coord, hj₁₂] at h1; linarith
    have h0_seg : (0 : ProjTorus ι) ∈ openMinTropSeg p₁ p₂ := by
      rw [openMinTropSeg_def, Set.mem_sdiff]; refine ⟨?_, ?_⟩
      · rw [mem_minTropSeg_projTorusMk_iff]; refine ⟨0, 0, ?_⟩
        rw [← map_zero projTorusMk]; congr 1; ext k
        by_cases hk1 : k = j₁
        · subst hk1; simp [hj₁₂, hj₁.le]
        · by_cases hk2 : k = j₂
          · subst hk2; simp [hk1, hj₂.le]
          · simp [hk1, hk2]
      · rintro (h | h)
        · have h1 := congrFun (congrArg canonCoord h) j₁; simp [hp₁_coord] at h1; linarith
        · have h2 := congrFun (congrArg canonCoord h) j₂; simp [hp₂_coord] at h2; linarith
    exact (isStrictMinTropConvex_iff_openMinTropSeg_subset_interior.mp hstrict₀).2
      hp₁K hp₂K hp₁₂_ne h0_seg
  have hex_w : ∃ w ∈ K₀, w ≠ 0 := by
    by_contra hall; push Not at hall
    exact hK₀_ne (Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx))
      (Set.singleton_subset_iff.mpr hK₀.kernel_mem))
  obtain ⟨w, hwK, hw0⟩ := hex_w
  have hw_pos : ∃ j₁ : ι, 0 < canonCoord w j₁ := by
    by_contra hall; push Not at hall
    exact hw0 (canonCoord_eq_zero_iff.mp (funext fun j ↦
      le_antisymm (hall j) (canonCoord_nonneg w j)))
  obtain ⟨j₁, hj₁⟩ := hw_pos
  by_cases hex2 : ∃ j₂ : ι, j₂ ≠ j₁ ∧ 0 < canonCoord w j₂
  · obtain ⟨j₂, hj₂₁, hj₂⟩ := hex2; exact htwo_pos hwK hj₂₁.symm hj₁ hj₂
  · push Not at hex2
    have hcard_erase : 1 < (Finset.univ.erase j₁).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ]; omega
    obtain ⟨i₀, hi₀, i₁, hi₁, hi₀₁⟩ := Finset.one_lt_card.mp hcard_erase
    rw [Finset.mem_erase] at hi₀ hi₁
    set mh : ι → ℝ := Pi.single j₁ ((2⁻¹ : ℝ) * canonCoord w j₁)
    have hmh_coord : canonCoord (projTorusMk mh) = mh := canonCoord_projTorusMk_eq_self
      (mem_orthantBoundary_iff.mpr ⟨fun k ↦ by by_cases hk : k = j₁ <;> simp [mh, hk, hj₁.le],
        i₀, by simp [mh, hi₀.1]⟩)
    have hm_seg : projTorusMk mh ∈ openMinTropSeg 0 w := by
      rw [openMinTropSeg_def, Set.mem_sdiff]; refine ⟨?_, ?_⟩
      · rw [show (0 : ProjTorus ι) = projTorusMk 0 from (map_zero projTorusMk).symm,
          ← projTorusMk_canonCoord w, mem_minTropSeg_projTorusMk_iff]
        refine ⟨(2⁻¹ : ℝ) * canonCoord w j₁, 0, congrArg projTorusMk (funext fun k ↦ ?_)⟩
        by_cases hk : k = j₁
        · subst hk; simp [mh]; linarith
        · have hwk0 : canonCoord w k = 0 := le_antisymm (hex2 k hk) (canonCoord_nonneg w k)
          change mh k = ((0 + (2⁻¹ * canonCoord w j₁) • (1 : ι → ℝ)) ⊓ (canonCoord w + 0 • 1)) k
          simpa [mh, hk, hwk0] using canonCoord_nonneg w j₁
      · rintro (h | h)
        · have h1 := congrFun (congrArg canonCoord h) j₁
          rw [hmh_coord, canonCoord_zero] at h1; simp [mh] at h1; linarith
        · have h1 := congrFun (congrArg canonCoord h) j₁
          rw [hmh_coord] at h1; simp [mh] at h1; linarith
    have hmh_int : mh ∈ interior (projTorusMk ⁻¹' K₀) := by
      rw [← preimage_interior_projTorusMk, Set.mem_preimage]
      exact (isStrictMinTropConvex_iff_openMinTropSeg_subset_interior.mp hstrict₀).2
        hK₀.kernel_mem hwK hw0.symm hm_seg
    obtain ⟨δ, hδ, hu_mem⟩ := exists_pos_add_smul_mem_interior hmh_int (Pi.single i₁ (1 : ℝ))
    set uh : ι → ℝ := mh + δ • Pi.single i₁ (1 : ℝ)
    have huh_coord : canonCoord (projTorusMk uh) = uh := canonCoord_projTorusMk_eq_self
      (mem_orthantBoundary_iff.mpr ⟨fun k ↦ by
        by_cases hkj₁ : k = j₁
        · subst hkj₁; simp [uh, mh, hi₁.1.symm]; linarith
        · by_cases hki₁ : k = i₁
          · subst hki₁; simp [uh, mh, hi₁.1, hδ.le]
          · simp [uh, mh, hkj₁, hki₁], i₀, by simp [uh, mh, hi₀.1, hi₀₁.symm]⟩)
    exact htwo_pos hu_mem hi₁.1.symm
      (by rw [huh_coord]; simpa [uh, mh, hi₁.1.symm] using hj₁)
      (by rw [huh_coord]; simp [uh, mh, hi₁.1, hδ])

/-- In dimension `3 ≤ Fintype.card ι`, a `△`-star-convex set `K ≠ {v}` is strictly
`△`-star-convex if and only if it is strictly min-tropically convex. -/
theorem isStrictTriangStarConvex_iff_isStrictMinTropConvex_of_three_le_card
    (hcard : 3 ≤ Fintype.card ι) {v : ProjTorus ι} {K : Set (ProjTorus ι)}
    (hK : IsTriangStarConvex v K) (hne : K ≠ {v}) :
    IsStrictTriangStarConvex v K ↔ IsStrictMinTropConvex K := by
  rw [isStrictTriangStarConvex_iff_isStrictMinTropConvex_and_mem_interior hK hne]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hK.kernel_mem_interior_of_isStrictMinTropConvex hcard hne h⟩⟩

/-- Sharpness of `3 ≤ Fintype.card ι`: in `ProjTorus (Fin 2)`, the half-open ray image
`projTorusMk '' {x : Fin 2 → ℝ | 0 ≤ x 1 - x 0 ∧ x 1 - x 0 < 1}` is `△`-star-convex at `0`,
distinct from `{0}`, and strictly min-tropically convex, yet not strictly `△`-star-convex
at `0`. -/
theorem exists_fin_two_strictMinTropConvex_not_strictTriangStarConvex :
    ∃ K : Set (ProjTorus (Fin 2)),
      K = projTorusMk '' {x : Fin 2 → ℝ | 0 ≤ x 1 - x 0 ∧ x 1 - x 0 < 1} ∧
      IsTriangStarConvex 0 K ∧ K ≠ {0} ∧ IsStrictMinTropConvex K ∧
        ¬IsStrictTriangStarConvex 0 K := by
  set K : Set (ProjTorus (Fin 2)) :=
    projTorusMk '' {x : Fin 2 → ℝ | 0 ≤ x 1 - x 0 ∧ x 1 - x 0 < 1}
  have hmem_iff : ∀ u : ProjTorus (Fin 2), u ∈ K ↔ canonCoord u 0 = 0 ∧ canonCoord u 1 < 1 :=
    fun u ↦ ⟨by
      rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      have hinf : Finset.univ.inf' Finset.univ_nonempty x = x 0 :=
        le_antisymm (Finset.inf'_le x (Finset.mem_univ 0)) (Finset.le_inf' Finset.univ_nonempty x
          fun i _ ↦ by
            fin_cases i
            · exact le_rfl
            · dsimp; linarith)
      simp only [canonCoord_projTorusMk, hinf, sub_self, true_and]; linarith,
    fun ⟨h0, h1⟩ ↦ ⟨canonCoord u, ⟨by linarith [canonCoord_nonneg u 1], by linarith⟩,
      projTorusMk_canonCoord u⟩⟩
  have hK_star : IsTriangStarConvex 0 K := by
    refine ⟨⟨0, (hmem_iff 0).mpr (by simp)⟩, fun w hw u hu ↦ ?_⟩
    have hw' := (hmem_iff w).mp hw
    have hle : canonCoord u ≤ canonCoord w := by
      simpa using mem_geodesicSeg_iff_canonCoord_le.mp hu
    exact (hmem_iff u).mpr ⟨le_antisymm ((hle 0).trans_eq hw'.1) (canonCoord_nonneg u 0),
      (hle 1).trans_lt hw'.2⟩
  have hK_ne : K ≠ {0} := fun h ↦ by
    set p : ProjTorus (Fin 2) := projTorusMk ![0, 2⁻¹]
    have hp_coord : canonCoord p = ![0, 2⁻¹] :=
      canonCoord_fin2 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
    have hpK : p ∈ K := (hmem_iff p).mpr (by simp [hp_coord]; norm_num)
    rw [h, Set.mem_singleton_iff] at hpK
    have h1 := congrFun (congrArg canonCoord hpK) 1; simp [hp_coord] at h1
  have hopen_sub : ∀ {a b u : ProjTorus (Fin 2)},
      a ∈ K → b ∈ K → canonCoord a 1 < canonCoord b 1 → u ∈ openMinTropSeg a b →
        u ∈ interior K := by
    intro a b u ha hb hab hu
    have ha' := (hmem_iff a).mp ha; have hb' := (hmem_iff b).mp hb
    rw [openMinTropSeg_def, Set.mem_sdiff, ← projTorusMk_canonCoord a, ← projTorusMk_canonCoord b,
      mem_minTropSeg_projTorusMk_iff] at hu
    obtain ⟨⟨c, d, rfl⟩, hu_not⟩ := hu
    set z : Fin 2 → ℝ := (canonCoord a + c • (1 : Fin 2 → ℝ)) ⊓ (canonCoord b + d • (1 : Fin 2 → ℝ))
    have hz0 : z 0 = min c d := by simp [z, ha'.1, hb'.1]
    have hz1 : z 1 = min (canonCoord a 1 + c) (canonCoord b 1 + d) := by simp [z]
    have hlow : canonCoord a 1 ≤ z 1 - z 0 := by
      rw [hz0, hz1, le_sub_iff_add_le, le_inf_iff]
      exact ⟨by linarith [min_le_left c d], by linarith [min_le_right c d]⟩
    have hhigh : z 1 - z 0 ≤ canonCoord b 1 := by
      rw [hz0, hz1, sub_le_iff_le_add]
      rcases le_total c d with hcd | hdc
      · rw [min_eq_left hcd]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right hdc]; exact (min_le_right _ _).trans le_rfl
    have hne_a : z 1 - z 0 ≠ canonCoord a 1 := fun hEq ↦ by
      apply hu_not
      have hvec : z = canonCoord a + (z 0) • (1 : Fin 2 → ℝ) := funext fun i ↦ by
        fin_cases i <;> [simp [ha'.1]; (simp; linarith)]
      rw [hvec, projTorusMk_add_smul_one, projTorusMk_canonCoord]; exact Set.mem_insert _ _
    have hne_b : z 1 - z 0 ≠ canonCoord b 1 := fun hEq ↦ by
      apply hu_not
      have hvec : z = canonCoord b + (z 0) • (1 : Fin 2 → ℝ) := funext fun i ↦ by
        fin_cases i <;> [simp [hb'.1]; (simp; linarith)]
      rw [hvec, projTorusMk_add_smul_one, projTorusMk_canonCoord]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    set V : Set (Fin 2 → ℝ) := {x | 0 < x 1 - x 0 ∧ x 1 - x 0 < 1}
    have hV_open : IsOpen V := IsOpen.inter
      (isOpen_lt continuous_const ((continuous_apply 1).sub (continuous_apply 0)))
      (isOpen_lt ((continuous_apply 1).sub (continuous_apply 0)) continuous_const)
    have hzV : z ∈ V := ⟨(canonCoord_nonneg a 1).trans_lt (lt_of_le_of_ne hlow hne_a.symm),
      (lt_of_le_of_ne hhigh hne_b).trans hb'.2⟩
    exact interior_maximal (fun u hu ↦ by
        rcases hu with ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨x, ⟨hx0.le, hx1⟩, rfl⟩)
      (isOpenMap_projTorusMk _ hV_open) ⟨z, hzV, rfl⟩
  have hK_strict : IsStrictMinTropConvex K := by
    rw [isStrictMinTropConvex_iff_openMinTropSeg_subset_interior]
    refine ⟨hK_star.isMinTropConvex, fun a ha b hb hab u hu ↦ ?_⟩
    have ha' := (hmem_iff a).mp ha; have hb' := (hmem_iff b).mp hb
    have h1_ne : canonCoord a 1 ≠ canonCoord b 1 := fun h ↦ hab (canonCoord_injective
      (funext fun i ↦ by
        fin_cases i
        · exact ha'.1.trans hb'.1.symm
        · exact h))
    rcases lt_or_gt_of_ne h1_ne with hlt | hgt
    · exact hopen_sub ha hb hlt hu
    · exact hopen_sub hb ha hgt (openMinTropSeg_comm a b ▸ hu)
  have hnot_star : ¬IsStrictTriangStarConvex 0 K := by
    intro hstrict
    set w : ProjTorus (Fin 2) := projTorusMk ![0, 2⁻¹]
    have hw_coord : canonCoord w = ![0, 2⁻¹] :=
      canonCoord_fin2 (fun i ↦ by fin_cases i <;> norm_num) (i₀ := 0) rfl
    have hwK : w ∈ K := (hmem_iff w).mpr (by simp [hw_coord]; norm_num)
    have hw0 : (0 : ProjTorus (Fin 2)) ≠ w := fun h ↦ by
      have h1 := congrFun (congrArg canonCoord h) 1; simp [hw_coord] at h1
    have h0_int : (0 : ProjTorus (Fin 2)) ∈ interior K :=
      hstrict.2 hwK ⟨left_mem_geodesicSeg 0 w, hw0⟩
    let seq : ℕ → ProjTorus (Fin 2) := fun n ↦ projTorusMk ![((n : ℝ) + 1)⁻¹, 0]
    have hseq_not : ∀ n : ℕ, seq n ∉ K := fun n hmem ↦ by
      have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hcoord : canonCoord (seq n) = ![((n : ℝ) + 1)⁻¹, 0] :=
        canonCoord_fin2 (fun i ↦ by fin_cases i <;> [exact hinv.le; norm_num]) (i₀ := 1) rfl
      have h0 := ((hmem_iff (seq n)).mp hmem).1; simp [hcoord] at h0; linarith
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 0) := by
      have hvec : Filter.Tendsto (fun n : ℕ ↦ (![((n : ℝ) + 1)⁻¹, 0] : Fin 2 → ℝ))
          Filter.atTop (nhds 0) := tendsto_pi_nhds.mpr fun i ↦ by
        fin_cases i
        · exact tendsto_inv_add_zero 1
        · exact tendsto_const_nhds
      simpa only [Function.comp_def, map_zero] using (continuous_projTorusMk.tendsto 0).comp hvec
    exact not_mem_interior_of_tendsto_compl hseq_not hseq_lim h0_int
  exact ⟨K, rfl, hK_star, hK_ne, hK_strict, hnot_star⟩

/-- In a strictly `△`-star-convex set `K` with kernel `v`, every exposed point of `K` lying in
`v + minSector i` is `i`-exposed. -/
theorem IsStrictTriangStarConvex.isCoordExposed_of_isExposed {v : ProjTorus ι}
    {K : Set (ProjTorus ι)} (hK : IsStrictTriangStarConvex v K) {i : ι} {a : ProjTorus ι}
    (ha_sec : a - v ∈ minSector i) (ha_exp : IsExposed K a) : IsCoordExposed K i a := by
  obtain ⟨j, hj⟩ := isExposed_iff.mp ha_exp
  have haK : a ∈ K := (isCoordExposed_iff.mp hj).1
  rcases subsingleton_or_nontrivial ι with hsub | hnt
  · exact isCoordExposed_iff.mpr ⟨haK, fun b _ _ ↦ Subsingleton.elim b a⟩
  · refine isCoordExposed_iff.mpr ⟨haK, fun b hbK hba ↦ ?_⟩
    by_contra hba_ne
    have ha_seg : a ∈ geodesicSeg v b := by
      rw [mem_geodesicSeg_iff_canonCoord_le]
      have hbv_eq : b - v = projTorusMk (canonCoord (b - a) + canonCoord (a - v)) := by
        rw [map_add, projTorusMk_canonCoord, projTorusMk_canonCoord]; abel
      have hbv_ob : canonCoord (b - a) + canonCoord (a - v) ∈ orthantBoundary ι :=
        mem_orthantBoundary_iff.mpr
          ⟨fun k ↦ add_nonneg (canonCoord_nonneg _ k) (canonCoord_nonneg _ k), i, by
            simp [mem_minSector_iff_canonCoord.mp hba, mem_minSector_iff_canonCoord.mp ha_sec]⟩
      rw [hbv_eq, canonCoord_projTorusMk_eq_self hbv_ob]
      intro k
      simp [canonCoord_nonneg]
    exact IsExposed.not_mem_interior ha_exp (hK.2 hbK ⟨ha_seg, Ne.symm hba_ne⟩)

end StrictEquivalenceAndExposed

end Papers.arxiv_2307_04465
