module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamalakar Karlapalem, "Scenic Routes in
   $R^d$", arXiv:2306.14569, https://arxiv.org/abs/2306.14569. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Arith.Defs
public import CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall
public import CslibFrontier.Algorithms.ShortestPaths.FloydWarshall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2306_14569.Defs

import Mathlib.Analysis.Convex.Between
import Mathlib.Basic.ENNReal.Operations
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scenic Routes over Unweighted Points in $\mathbb{R}^2$ (Section 2)

Formalization of Section 2 of *Scenic Routes in $R^d$* (`arXiv:2306.14569`), covering:

* **Requirement 1 (Only Scenic)** (`paper.md:25, 45`): every point along any segment edge of
  `scenicGraph R B` is a scenic point (`scenicGraph_edge_only_scenic`), and a consecutive
  bisector segment views a red-blue pair `(r, b)` if and only if one of its endpoints views
  `(r, b)` (`scenicGraph_edge_views_pair_iff_endpoint`).
* **Figure 1 Configuration** (`paper.md:27–41`): for one red point `R₁` and three blue points
  `B₀, B₁, B₂` in `ℝ²` with no two blue points collinear with `R₁` and `{R₁, B₀, B₁, B₂}` not
  concyclic, the bisector intersection set `I_P` consists of three distinct circumcenters
  forming a triangle `K₃` in `scenicGraph`, and **any single edge** gives a complete,
  zero-repeated-edge scenic route (`one_red_three_blue_scenic_triangle`), paired with a
  concrete non-degenerate planar witness (`fig1_concrete_nonvacuity`).
* **Requirement 4 (Repeated Edges, Degree-1 Vertices, Bridges, and Cycles)**
  (`paper.md:52, 76, 149`): any closed walk visiting a degree-1 vertex (other than its base
  vertex) or traversing a bridge must traverse that edge at least twice, whereas any simple
  cycle (modeling convex scenic routes such as Min-Max Hull) has zero repeated edges.
* **Section 2.2 (Floyd–Warshall APSP on the Scenic Graph)** (`paper.md:73`): exact shortest
  distances and `O(|V|^3)` query complexity via `CslibFrontier`'s
  `Cslib.Algorithms.ShortestPaths.isShortestDistances_foldl_fwStep` and
  `Cslib.Query.floydWarshall`, together with the Euclidean straight-line lower bound.
-/

public section

namespace Papers.arxiv_2306_14569

open scoped ENNReal

/-! ### Section 2.1: Only-Scenic Edges and Segment-Endpoint Coverage Equivalence -/

/-- Any point weakly between two points on `scenicBisector r b` remains on `scenicBisector r b`. -/
theorem wbtw_mem_scenicBisector {d : ℕ} {r b u v p : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ scenicBisector r b) (hv : v ∈ scenicBisector r b) (hp : Wbtw ℝ u p v) :
    p ∈ scenicBisector r b :=
  AffineSubspace.mem_of_wbtw hp hu hv

/-- Requirement 1 (Only Scenic, `paper.md:45`): every point along any segment edge of
`scenicGraph R B` is a scenic point for `(R, B)`. -/
theorem scenicGraph_edge_only_scenic {d : ℕ} {R B : Set (EuclideanSpace ℝ (Fin d))}
    {u v : scenicIntersections R B} (hadj : (scenicGraph R B).Adj u v)
    {p : EuclideanSpace ℝ (Fin d)} (hp : Wbtw ℝ (u : EuclideanSpace ℝ (Fin d)) p v) :
    IsScenicPoint R B p := by
  rw [scenicGraph_adj_iff] at hadj
  rcases hadj with ⟨_, ⟨r, hr, b, hb, hu, hv⟩, _⟩
  rw [isScenicPoint_iff]
  exact ⟨r, hr, b, hb, isScenicPointFor_iff_mem_scenicBisector.mpr
    (wbtw_mem_scenicBisector hu hv hp)⟩

/-- On any consecutive bisector edge `[u, v]` of `scenicGraph R B`, a red-blue pair `(r, b)` in
`R × B` is viewed at some point along the closed segment `[u, v]` if and only if it is viewed at
`u` or at `v`. -/
theorem scenicGraph_edge_views_pair_iff_endpoint {d : ℕ} {R B : Set (EuclideanSpace ℝ (Fin d))}
    {u v : scenicIntersections R B} (hadj : (scenicGraph R B).Adj u v)
    {r b : EuclideanSpace ℝ (Fin d)} (hr : r ∈ R) (hb : b ∈ B) :
    (∃ p : EuclideanSpace ℝ (Fin d),
      Wbtw ℝ (u : EuclideanSpace ℝ (Fin d)) p v ∧ IsScenicPointFor r b p) ↔
      IsScenicPointFor r b u.1 ∨ IsScenicPointFor r b v.1 := by
  constructor
  · rintro ⟨p, hp_wbtw, hp_scenic⟩
    by_cases hpu : p = u.1
    · exact Or.inl (hpu ▸ hp_scenic)
    by_cases hpv : p = v.1
    · exact Or.inr (hpv ▸ hp_scenic)
    have hp_sbtw : Sbtw ℝ (u : EuclideanSpace ℝ (Fin d)) p v := ⟨hp_wbtw, hpu, hpv⟩
    rw [scenicGraph_adj_iff] at hadj
    rcases hadj with ⟨_, ⟨r₀, hr₀, b₀, hb₀, hu₀, hv₀⟩, hconsec⟩
    have hp₀ : p ∈ scenicBisector r₀ b₀ := wbtw_mem_scenicBisector hu₀ hv₀ hp_wbtw
    have hp₁ : p ∈ scenicBisector r b := isScenicPointFor_iff_mem_scenicBisector.mp hp_scenic
    by_cases hsame : scenicBisector r b = scenicBisector r₀ b₀
    · left
      rw [isScenicPointFor_iff_mem_scenicBisector, hsame]
      exact hu₀
    · exfalso
      have hpI : p ∈ scenicIntersections R B := by
        rw [mem_scenicIntersections_iff]
        exact ⟨r, hr, b, hb, r₀, hr₀, b₀, hb₀, hsame, hp₁, hp₀⟩
      exact hconsec p hpI hp_sbtw
  · rintro (hu | hv)
    · exact ⟨u.1, wbtw_self_left ℝ u.1 v.1, hu⟩
    · exact ⟨v.1, wbtw_self_right ℝ u.1 v.1, hv⟩

/-! ### Section 2.2: Figure 1 Configuration (1 Red, 3 Blue Points in `ℝ²`) -/

/-- Helper: unique circumcenter intersection of two bisectors `scenicBisector R₁ (B i)` and
`scenicBisector R₁ (B j)` when `![R₁, B i, B j]` is affinely independent in `ℝ²`. -/
private theorem unique_inter_bisectors_of_affineIndependent
    {R₁ B₁ B₂ : EuclideanSpace ℝ (Fin 2)}
    (haff : AffineIndependent ℝ ![R₁, B₁, B₂]) :
    let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![R₁, B₁, B₂], haff⟩
    (∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ scenicBisector R₁ B₁ ∧ p ∈ scenicBisector R₁ B₂ ↔ p = s.circumcenter) ∧
    scenicBisector R₁ B₁ ≠ scenicBisector R₁ B₂ := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![R₁, B₁, B₂], haff⟩
  have hspan_top : affineSpan ℝ (Set.range s.points) = ⊤ := by
    rw [haff.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  have hd0 : dist s.circumcenter R₁ = s.circumradius := s.dist_circumcenter_eq_circumradius' 0
  have hd1 : dist s.circumcenter B₁ = s.circumradius := s.dist_circumcenter_eq_circumradius' 1
  have hd2 : dist s.circumcenter B₂ = s.circumradius := s.dist_circumcenter_eq_circumradius' 2
  have huniq : ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ scenicBisector R₁ B₁ ∧ p ∈ scenicBisector R₁ B₂ ↔ p = s.circumcenter := by
    intro p
    constructor
    · rintro ⟨hp₁, hp₂⟩
      rw [mem_scenicBisector_iff_dist_eq] at hp₁ hp₂
      have hp_span : p ∈ affineSpan ℝ (Set.range s.points) := by
        rw [hspan_top]
        exact AffineSubspace.mem_top ℝ _ p
      refine s.eq_circumcenter_of_dist_eq hp_span (r := dist R₁ p) (fun k ↦ ?_)
      fin_cases k
      · rfl
      · exact (dist_comm B₁ p).trans (hp₁.symm.trans (dist_comm p R₁))
      · exact (dist_comm B₂ p).trans (hp₂.symm.trans (dist_comm p R₁))
    · rintro rfl
      exact ⟨mem_scenicBisector_iff_dist_eq.mpr (hd0.trans hd1.symm),
        mem_scenicBisector_iff_dist_eq.mpr (hd0.trans hd2.symm)⟩
  refine ⟨huniq, ?_⟩
  intro heq
  -- If both bisectors were equal, the whole bisector would lie in the intersection, which is
  -- a singleton `{s.circumcenter}`, contradicting `finrank = 1`.
  have hne_RB : R₁ ≠ B₁ := by
    have hinj := haff.injective
    intro h
    have h01 : (0 : Fin 3) = 1 := hinj h
    exact absurd h01 (by decide)
  have hmid : midpoint ℝ R₁ B₁ ∈ scenicBisector R₁ B₁ := midpoint_mem_scenicBisector R₁ B₁
  have hsub : ∀ p ∈ scenicBisector R₁ B₁, p = s.circumcenter := fun p hp ↦
    (huniq p).mp ⟨hp, heq ▸ hp⟩
  have hdir_bot : (scenicBisector R₁ B₁).direction = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hp1 : v +ᵥ midpoint ℝ R₁ B₁ ∈ scenicBisector R₁ B₁ :=
      AffineSubspace.vadd_mem_of_mem_direction hv hmid
    have heq1 : v +ᵥ midpoint ℝ R₁ B₁ = s.circumcenter := hsub _ hp1
    have heq2 : midpoint ℝ R₁ B₁ = s.circumcenter := hsub _ hmid
    rw [← heq2] at heq1
    have hsub0 := congrArg (· -ᵥ midpoint ℝ R₁ B₁) heq1
    simpa only [vadd_vsub, vsub_self] using hsub0
  have hfin : Module.finrank ℝ (scenicBisector R₁ B₁).direction = 0 := by
    rw [hdir_bot, finrank_bot]
  have hfin1 : Module.finrank ℝ (scenicBisector R₁ B₁).direction = 1 := by
    rw [direction_scenicBisector]
    have hv : B₁ -ᵥ R₁ ≠ 0 := vsub_ne_zero.mpr hne_RB.symm
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (B₁ -ᵥ R₁))
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at hsum
    omega
  omega

/-- Figure 1 Theorem (`paper.md:27–41`): Given one red point `R₁` and three blue points
`B 0, B 1, B 2` in `ℝ²` such that each triple `(R₁, B i, B j)` (`i ≠ j`) is non-collinear and
`{R₁, B 0, B 1, B 2}` is not concyclic:
1. The three pairwise bisector intersections `IP₀₁, IP₁₂, IP₂₀` are pairwise distinct and
   exhaust `I_P = scenicIntersections {R₁} {B 0, B 1, B 2}`.
2. Every two distinct points in `I_P` are adjacent in `scenicGraph {R₁} {B 0, B 1, B 2}`
   (forming the complete triangle `K₃`).
3. Every single edge walk between two distinct vertices of `scenicGraph {R₁} {B 0, B 1, B 2}`
   is a **complete** scenic route covering all 3 red-blue pairs and has **zero repeated edges**
   (`IsTrail`). -/
theorem one_red_three_blue_scenic_triangle
    {R₁ : EuclideanSpace ℝ (Fin 2)} {B : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (haff : ∀ i j : Fin 3, i ≠ j → AffineIndependent ℝ ![R₁, B i, B j])
    (hnc : ¬ EuclideanGeometry.Concyclic ({R₁, B 0, B 1, B 2} : Set (EuclideanSpace ℝ (Fin 2)))) :
    let R : Set (EuclideanSpace ℝ (Fin 2)) := {R₁}
    let Bset : Set (EuclideanSpace ℝ (Fin 2)) := {B 0, B 1, B 2}
    let ip01 := (Affine.Simplex.mk ![R₁, B 0, B 1] (haff 0 1 (by decide))).circumcenter
    let ip12 := (Affine.Simplex.mk ![R₁, B 1, B 2] (haff 1 2 (by decide))).circumcenter
    let ip20 := (Affine.Simplex.mk ![R₁, B 2, B 0] (haff 2 0 (by decide))).circumcenter
    ip01 ≠ ip12 ∧ ip12 ≠ ip20 ∧ ip20 ≠ ip01 ∧
      scenicIntersections R Bset = {ip01, ip12, ip20} ∧
      (∀ u v : scenicIntersections R Bset, u ≠ v → (scenicGraph R Bset).Adj u v) ∧
      (∀ (u v : scenicIntersections R Bset) (h : (scenicGraph R Bset).Adj u v),
        IsCompleteScenicRoute (SimpleGraph.Walk.cons h .nil) ∧
        (SimpleGraph.Walk.cons h .nil).IsTrail) := by
  let R : Set (EuclideanSpace ℝ (Fin 2)) := {R₁}
  let Bset : Set (EuclideanSpace ℝ (Fin 2)) := {B 0, B 1, B 2}
  let s01 : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
    ⟨![R₁, B 0, B 1], haff 0 1 (by decide)⟩
  let s12 : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
    ⟨![R₁, B 1, B 2], haff 1 2 (by decide)⟩
  let s20 : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
    ⟨![R₁, B 2, B 0], haff 2 0 (by decide)⟩
  let ip01 := s01.circumcenter
  let ip12 := s12.circumcenter
  let ip20 := s20.circumcenter
  have hu01 := unique_inter_bisectors_of_affineIndependent (haff 0 1 (by decide))
  have hu12 := unique_inter_bisectors_of_affineIndependent (haff 1 2 (by decide))
  have hu20 := unique_inter_bisectors_of_affineIndependent (haff 2 0 (by decide))
  have hmem01 : ip01 ∈ scenicBisector R₁ (B 0) ∧ ip01 ∈ scenicBisector R₁ (B 1) :=
    (hu01.1 ip01).mpr rfl
  have hmem12 : ip12 ∈ scenicBisector R₁ (B 1) ∧ ip12 ∈ scenicBisector R₁ (B 2) :=
    (hu12.1 ip12).mpr rfl
  have hmem20 : ip20 ∈ scenicBisector R₁ (B 2) ∧ ip20 ∈ scenicBisector R₁ (B 0) :=
    (hu20.1 ip20).mpr rfl
  -- Helper: no point can lie on all three bisectors simultaneously (else concyclic!)
  have hnot_all_three : ∀ p : EuclideanSpace ℝ (Fin 2),
      ¬ (p ∈ scenicBisector R₁ (B 0) ∧ p ∈ scenicBisector R₁ (B 1) ∧
        p ∈ scenicBisector R₁ (B 2)) := by
    intro p ⟨h0, h1, h2⟩
    rw [mem_scenicBisector_iff_dist_eq] at h0 h1 h2
    apply hnc
    refine ⟨?_, ?_⟩
    · rw [EuclideanGeometry.cospherical_def]
      refine ⟨p, dist R₁ p, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · rw [dist_comm, ← h0, dist_comm]
      · rw [dist_comm, ← h1, dist_comm]
      · rw [dist_comm, ← h2, dist_comm]
    · -- Every set in ℝ² is coplanar (`Module.rank ≤ 2`)
      rw [Coplanar, ← Module.finrank_eq_rank]
      have hle : Module.finrank ℝ (vectorSpan ℝ ({R₁, B 0, B 1, B 2} :
          Set (EuclideanSpace ℝ (Fin 2)))) ≤ 2 := by
        calc
          Module.finrank ℝ (vectorSpan ℝ ({R₁, B 0, B 1, B 2} :
              Set (EuclideanSpace ℝ (Fin 2))))
              ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.finrank_le _
          _ = 2 := finrank_euclideanSpace_fin
      exact_mod_cast hle
  have hne01_12 : ip01 ≠ ip12 := fun h ↦
    hnot_all_three ip01 ⟨hmem01.1, hmem01.2, h ▸ hmem12.2⟩
  have hne12_20 : ip12 ≠ ip20 := fun h ↦
    hnot_all_three ip12 ⟨h ▸ hmem20.2, hmem12.1, hmem12.2⟩
  have hne20_01 : ip20 ≠ ip01 := fun h ↦
    hnot_all_three ip20 ⟨hmem20.2, h ▸ hmem01.2, hmem20.1⟩
  have hIP_eq : scenicIntersections R Bset = {ip01, ip12, ip20} := by
    ext p
    rw [mem_scenicIntersections_iff]
    constructor
    · rintro ⟨r₁, hr₁, b₁, hb₁, r₂, hr₂, b₂, hb₂, hne, hp₁, hp₂⟩
      rw [Set.mem_singleton_iff] at hr₁ hr₂
      subst hr₁; subst hr₂
      simp only [Bset, Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁ hb₂
      rcases hb₁ with rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ((hu01.1 p).mp ⟨hp₁, hp₂⟩)
      · exact Or.inr (Or.inr ((hu20.1 p).mp ⟨hp₂, hp₁⟩))
      · exact Or.inl ((hu01.1 p).mp ⟨hp₂, hp₁⟩)
      · exact absurd rfl hne
      · exact Or.inr (Or.inl ((hu12.1 p).mp ⟨hp₁, hp₂⟩))
      · exact Or.inr (Or.inr ((hu20.1 p).mp ⟨hp₁, hp₂⟩))
      · exact Or.inr (Or.inl ((hu12.1 p).mp ⟨hp₂, hp₁⟩))
      · exact absurd rfl hne
    · intro hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨R₁, rfl, B 0, by simp [Bset], R₁, rfl, B 1, by simp [Bset],
          hu01.2, hmem01.1, hmem01.2⟩
      · exact ⟨R₁, rfl, B 1, by simp [Bset], R₁, rfl, B 2, by simp [Bset],
          hu12.2, hmem12.1, hmem12.2⟩
      · exact ⟨R₁, rfl, B 2, by simp [Bset], R₁, rfl, B 0, by simp [Bset],
          hu20.2, hmem20.1, hmem20.2⟩
  -- Non-collinearity of ip01, ip12, ip20: no third point lies on the bisector of the other two
  have hno_sbtw : ∀ u v w : EuclideanSpace ℝ (Fin 2),
      u ∈ ({ip01, ip12, ip20} : Set _) → v ∈ ({ip01, ip12, ip20} : Set _) →
      w ∈ ({ip01, ip12, ip20} : Set _) → ¬ Sbtw ℝ u w v := by
    intro u v w hu hv hw hbtw
    have hwu : w ≠ u := hbtw.2.1
    have hwv : w ≠ v := hbtw.2.2
    have huv : u ≠ v := hbtw.left_ne_right
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv hw
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl
    all_goals try exact absurd rfl huv
    all_goals try exact absurd rfl hwu
    all_goals try exact absurd rfl hwv
    · exact hnot_all_three ip20
        ⟨hmem20.2, wbtw_mem_scenicBisector hmem01.2 hmem12.1 hbtw.1, hmem20.1⟩
    · exact hnot_all_three ip12
        ⟨wbtw_mem_scenicBisector hmem01.1 hmem20.2 hbtw.1, hmem12.1, hmem12.2⟩
    · exact hnot_all_three ip20
        ⟨hmem20.2, wbtw_mem_scenicBisector hmem12.1 hmem01.2 hbtw.1, hmem20.1⟩
    · exact hnot_all_three ip01
        ⟨hmem01.1, hmem01.2, wbtw_mem_scenicBisector hmem12.2 hmem20.1 hbtw.1⟩
    · exact hnot_all_three ip12
        ⟨wbtw_mem_scenicBisector hmem20.2 hmem01.1 hbtw.1, hmem12.1, hmem12.2⟩
    · exact hnot_all_three ip01
        ⟨hmem01.1, hmem01.2, wbtw_mem_scenicBisector hmem20.1 hmem12.2 hbtw.1⟩
  have hadj_all : ∀ u v : scenicIntersections R Bset, u ≠ v → (scenicGraph R Bset).Adj u v := by
    intro u v huv
    rw [scenicGraph_adj_iff]
    have huv_val : (u : EuclideanSpace ℝ (Fin 2)) ≠ v := fun h ↦ huv (Subtype.ext h)
    have hu_mem : u.1 ∈ ({ip01, ip12, ip20} : Set _) := hIP_eq ▸ u.2
    have hv_mem : v.1 ∈ ({ip01, ip12, ip20} : Set _) := hIP_eq ▸ v.2
    refine ⟨huv_val, ?_, fun w hw ↦ hno_sbtw u.1 v.1 w hu_mem hv_mem (hIP_eq ▸ hw)⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_mem hv_mem
    rcases hu_mem with hu1 | hu2 | hu3 <;> rcases hv_mem with hv1 | hv2 | hv3
    · exact absurd (hu1.trans hv1.symm) huv_val
    · exact ⟨R₁, rfl, B 1, by simp [Bset], hu1 ▸ hmem01.2, hv2 ▸ hmem12.1⟩
    · exact ⟨R₁, rfl, B 0, by simp [Bset], hu1 ▸ hmem01.1, hv3 ▸ hmem20.2⟩
    · exact ⟨R₁, rfl, B 1, by simp [Bset], hu2 ▸ hmem12.1, hv1 ▸ hmem01.2⟩
    · exact absurd (hu2.trans hv2.symm) huv_val
    · exact ⟨R₁, rfl, B 2, by simp [Bset], hu2 ▸ hmem12.2, hv3 ▸ hmem20.1⟩
    · exact ⟨R₁, rfl, B 0, by simp [Bset], hu3 ▸ hmem20.2, hv1 ▸ hmem01.1⟩
    · exact ⟨R₁, rfl, B 2, by simp [Bset], hu3 ▸ hmem20.1, hv2 ▸ hmem12.2⟩
    · exact absurd (hu3.trans hv3.symm) huv_val
  refine ⟨hne01_12, hne12_20, hne20_01, hIP_eq, hadj_all, ?_⟩
  intro u v hadj
  refine ⟨?_, ?_⟩
  · rw [isCompleteScenicRoute_iff]
    intro r hr b hb
    rw [Set.mem_singleton_iff] at hr
    subst hr
    rw [routeCoversPair_iff]
    have hu_mem : u.1 ∈ ({ip01, ip12, ip20} : Set _) := hIP_eq ▸ u.2
    have hv_mem : v.1 ∈ ({ip01, ip12, ip20} : Set _) := hIP_eq ▸ v.2
    have huv_val : (u : EuclideanSpace ℝ (Fin 2)) ≠ v := (scenicGraph_adj_iff.mp hadj).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb hu_mem hv_mem
    rcases hu_mem with hu1 | hu2 | hu3 <;> rcases hv_mem with hv1 | hv2 | hv3
    · exact absurd (hu1.trans hv1.symm) huv_val
    · rcases hb with rfl | rfl | rfl
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu1 ▸ hmem01.1)⟩
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu1 ▸ hmem01.2)⟩
      · exact ⟨v, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hv2 ▸ hmem12.2)⟩
    · rcases hb with rfl | rfl | rfl
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu1 ▸ hmem01.1)⟩
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu1 ▸ hmem01.2)⟩
      · exact ⟨v, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hv3 ▸ hmem20.1)⟩
    · rcases hb with rfl | rfl | rfl
      · exact ⟨v, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hv1 ▸ hmem01.1)⟩
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu2 ▸ hmem12.1)⟩
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu2 ▸ hmem12.2)⟩
    · exact absurd (hu2.trans hv2.symm) huv_val
    · rcases hb with rfl | rfl | rfl
      · exact ⟨v, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hv3 ▸ hmem20.2)⟩
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu2 ▸ hmem12.1)⟩
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu2 ▸ hmem12.2)⟩
    · rcases hb with rfl | rfl | rfl
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu3 ▸ hmem20.2)⟩
      · exact ⟨v, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hv1 ▸ hmem01.2)⟩
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu3 ▸ hmem20.1)⟩
    · rcases hb with rfl | rfl | rfl
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu3 ▸ hmem20.2)⟩
      · exact ⟨v, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hv2 ▸ hmem12.1)⟩
      · exact ⟨u, by simp, isScenicPointFor_iff_mem_scenicBisector.mpr (hu3 ▸ hmem20.1)⟩
    · exact absurd (hu3.trans hv3.symm) huv_val
  · constructor
    simp

/-- Concrete non-degenerate planar witness proving joint non-vacuity of
`one_red_three_blue_scenic_triangle` (`R₁ = (0, 0)`, `B = [(2, 0), (0, 2), (-2, -4)]`). -/
theorem fig1_concrete_nonvacuity :
    ∃ (R₁ : EuclideanSpace ℝ (Fin 2)) (B : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ i j : Fin 3, i ≠ j → AffineIndependent ℝ ![R₁, B i, B j]) ∧
      ¬ EuclideanGeometry.Concyclic
        ({R₁, B 0, B 1, B 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let R₁ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let B : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[(2 : ℝ), 0], !₂[(0 : ℝ), 2], !₂[(-2 : ℝ), -4]]
  have haff_det : ∀ (u v : EuclideanSpace ℝ (Fin 2)),
      u 0 * v 1 - u 1 * v 0 ≠ 0 → AffineIndependent ℝ ![R₁, u, v] := by
    intro u v hdet
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : ∑ x : {x : Fin 3 // x ≠ 0},
        g x • (![R₁, u, v] x -ᵥ ![R₁, u, v] 0) =
        g ⟨1, by decide⟩ • (u - R₁) + g ⟨2, by decide⟩ • (v - R₁) := by
      have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      rfl
    rw [hsum] at hg
    have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hg
    have h1' := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
      R₁, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h0' h1'
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      have hmul : (u 0 * v 1 - u 1 * v 0) * g ⟨1, by decide⟩ = 0 := by
        linear_combination v 1 * h0' - v 0 * h1'
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      have hmul : (u 0 * v 1 - u 1 * v 0) * g ⟨2, by decide⟩ = 0 := by
        linear_combination -u 1 * h0' + u 0 * h1'
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    rcases i with ⟨k, hk⟩
    fin_cases k
    · exact absurd rfl hk
    · exact hg1
    · exact hg2
  refine ⟨R₁, B, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals
      apply haff_det
      norm_num [B]
  · intro ⟨hcosph, _⟩
    rw [EuclideanGeometry.cospherical_def] at hcosph
    rcases hcosph with ⟨c, r, hr⟩
    have hR := hr R₁ (by simp)
    have hB0 := hr (B 0) (by simp)
    have hB1 := hr (B 1) (by simp)
    have hB2 := hr (B 2) (by simp)
    have hsq : ∀ p : EuclideanSpace ℝ (Fin 2),
        dist p c ^ 2 = (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 := by
      intro p
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp only [Real.dist_eq, sq_abs]
    have eR : (0 - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hR
      simpa [hsq, R₁] using this
    have e0 : (2 - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hB0
      simpa [hsq, B] using this
    have e1 : (0 - c 0) ^ 2 + (2 - c 1) ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hB1
      simpa [hsq, B] using this
    have e2 : (-2 - c 0) ^ 2 + (-4 - c 1) ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hB2
      simpa [hsq, B] using this
    linarith

/-! ### Section 2.3: Repeated Edges, Degree-1 Vertices, Bridges, and Cycles -/

/-- Requirement 4 (`paper.md:149`): a closed walk that visits a vertex `x ≠ u` of degree `≤ 1`
cannot be a trail (it must repeat an edge). -/
theorem closed_walk_visiting_degree_one_not_isTrail {V : Type*} {G : SimpleGraph V}
    {u x : V} (w : G.Walk u u) (hxu : x ≠ u) (hx_deg : (G.neighborSet x).Subsingleton)
    (hx_mem : x ∈ w.support) : ¬ w.IsTrail :=
  fun htrail ↦ htrail.notMem_support_of_subsingleton_neighborSet hxu hxu hx_deg hx_mem

/-- Stronger degree-1 repeated-edge theorem (`paper.md:52, 149`): if `x` has unique neighbor `y`,
then any closed walk based at `u ≠ x` that visits `x` must traverse the incident edge `s(x, y)`
at least twice (once to enter `x` and once to return). -/
theorem closed_walk_visiting_degree_one_repeats_edge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u x y : V} (w : G.Walk u u) (hxu : x ≠ u)
    (hnbr : G.neighborSet x = {y}) (hx_mem : x ∈ w.support) :
    2 ≤ w.edges.count s(x, y) := by
  let w₁ : G.Walk u x := w.takeUntil x hx_mem
  let w₂ : G.Walk x u := w.dropUntil x hx_mem
  have happ : w₁.append w₂ = w := SimpleGraph.Walk.take_spec w hx_mem
  have hedges : w.edges = w₁.edges ++ w₂.edges := by
    rw [← happ, SimpleGraph.Walk.edges_append]
  have hmem₁ : s(x, y) ∈ w₁.edges := by
    -- Look at the reverse walk w₁.reverse : Walk x u, whose first step leaves x to y
    have hrev_ne : ¬ w₁.reverse.Nil := by
      intro hnil
      exact hxu (SimpleGraph.Walk.Nil.eq hnil)
    cases hr : w₁.reverse with
    | nil => exact absurd (by simp [hr]) hrev_ne
    | cons hadj tail =>
      rename_i z
      have hzy : z = y := by
        have hz : z ∈ G.neighborSet x := hadj
        rw [hnbr, Set.mem_singleton_iff] at hz
        exact hz
      subst hzy
      have hmem_rev : s(x, z) ∈ w₁.reverse.edges := by
        rw [hr]
        exact List.mem_cons_self
      rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_rev
  have hmem₂ : s(x, y) ∈ w₂.edges := by
    have hw₂_ne : ¬ w₂.Nil := by
      intro hnil
      exact hxu (SimpleGraph.Walk.Nil.eq hnil)
    cases h2 : w₂ with
    | nil => exact absurd (by simp [h2]) hw₂_ne
    | cons hadj tail =>
      rename_i z
      have hzy : z = y := by
        have hz : z ∈ G.neighborSet x := hadj
        rw [hnbr, Set.mem_singleton_iff] at hz
        exact hz
      subst hzy
      exact List.mem_cons_self
  have hc1 : 1 ≤ w₁.edges.count s(x, y) := List.count_pos_iff.mpr hmem₁
  have hc2 : 1 ≤ w₂.edges.count s(x, y) := List.count_pos_iff.mpr hmem₂
  rw [hedges, List.count_append]
  omega

/-- Helper: decomposing a walk at an edge `e ∈ w.edges`. -/
private theorem exists_walk_split_at_edge {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) {e : Sym2 V}, e ∈ w.edges →
      ∃ (a b : V) (h : G.Adj a b) (p : G.Walk u a) (q : G.Walk b v),
        s(a, b) = e ∧ w = p.append (SimpleGraph.Walk.cons h q)
  | _, _, .nil, _, he => by cases he
  | u, v, .cons hadj tail, e, he => by
    rename_i z
    rcases List.mem_cons.mp he with rfl | htail
    · exact ⟨u, z, hadj, .nil, tail, rfl, rfl⟩
    · obtain ⟨a, b, h, p, q, hs, rfl⟩ := exists_walk_split_at_edge tail htail
      exact ⟨a, b, h, SimpleGraph.Walk.cons hadj p, q, hs, rfl⟩

/-- Bridge repeated-edge theorem (`paper.md:52`, Figure 2): any closed walk traversing a bridge
edge `e = s(x, y)` must traverse `e` at least twice. -/
theorem closed_walk_using_bridge_repeats_edge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u x y : V} (w : G.Walk u u) (hbridge : G.IsBridge s(x, y))
    (he : s(x, y) ∈ w.edges) : 2 ≤ w.edges.count s(x, y) := by
  by_contra hlt
  have hpos : 1 ≤ w.edges.count s(x, y) := List.count_pos_iff.mpr he
  have hcount1 : w.edges.count s(x, y) = 1 := by omega
  obtain ⟨a, b, hadj, p, q, hab, hw_eq⟩ := exists_walk_split_at_edge w he
  have hsum : p.edges.count s(x, y) + (1 + q.edges.count s(x, y)) = 1 := by
    have := congrArg (List.count s(x, y)) (congrArg SimpleGraph.Walk.edges hw_eq)
    simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons, List.count_append,
      List.count_cons, hab, beq_self_eq_true, ↓reduceIte] at this
    omega
  have hp0 : s(x, y) ∉ p.edges := by
    intro hmem
    have := List.count_pos_iff.mpr hmem
    omega
  have hq0 : s(x, y) ∉ q.edges := by
    intro hmem
    have := List.count_pos_iff.mpr hmem
    omega
  let qp : G.Walk b a := q.append p
  have hqp0 : s(x, y) ∉ qp.edges := by
    rw [SimpleGraph.Walk.edges_append, List.mem_append]
    rintro (h | h)
    · exact hq0 h
    · exact hp0 h
  have hqp_del : (G.deleteEdges {s(x, y)}).Walk b a :=
    qp.toDeleteEdges {s(x, y)} (fun e he' ↦ by
      simp only [Set.mem_singleton_iff]
      rintro rfl
      exact hqp0 he')
  have hreach_ba : (G.deleteEdges {s(x, y)}).Reachable b a := ⟨hqp_del⟩
  have hnot_reach : ¬ (G.deleteEdges {s(x, y)}).Reachable x y :=
    SimpleGraph.isBridge_iff.mp hbridge
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnot_reach hreach_ba.symm
  · exact hnot_reach hreach_ba

/-- Requirement 4 for convex/simple-cycle scenic routes (`paper.md:76`, Min-Max Hull): every
simple cycle in a scenic graph is a trail and traverses each edge at most once (zero repeated
edges). -/
theorem cycle_has_no_repeated_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {w : G.Walk u u} (hc : w.IsCycle) :
    w.IsTrail ∧ ∀ e : Sym2 V, w.edges.count e ≤ 1 :=
  ⟨hc.isTrail, fun e ↦ hc.isTrail.count_edges_le_one e⟩

/-! ### Section 2.4: Floyd–Warshall All-Pairs Shortest Paths on Weighted Scenic Graphs -/

/-- Tropical Euclidean weight matrix of a finite graph embedded in `ℝ^d` (`paper.md:27, 73`):
adjacent vertices carry their Euclidean distance `edist (pos u) (pos v)` in `MinTropical ℝ≥0∞`,
while non-adjacent pairs carry tropical zero `0` (`⊤`). -/
noncomputable def scenicWeightMatrix {d : ℕ} {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (pos : V → EuclideanSpace ℝ (Fin d)) : Matrix V V (MinTropical ℝ≥0∞) :=
  fun u v ↦ if G.Adj u v then MinTropical.trop (edist (pos u) (pos v)) else 0

/-- Every Euclidean-weighted scenic graph has no negative cycles (`NoNegCycle`). -/
theorem noNegCycle_scenicWeightMatrix {d : ℕ} {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → EuclideanSpace ℝ (Fin d)) :
    Cslib.Algorithms.ShortestPaths.NoNegCycle (scenicWeightMatrix G pos) := by
  intro i l _
  rw [← MinTropical.untrop_le_iff, MinTropical.untrop_one]
  exact zero_le

/-- Triangle-inequality lower bound: the tropical weight of every walk in `scenicWeightMatrix`
is at least the direct Euclidean distance between its endpoints. -/
theorem edist_le_walkWeight_scenicWeightMatrix {d : ℕ} {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (pos : V → EuclideanSpace ℝ (Fin d)) :
    ∀ (u : V) (l : List V),
      MinTropical.trop (edist (pos u) (pos (l.getLastD u))) ≤
        Cslib.Algorithms.ShortestPaths.walkWeight (scenicWeightMatrix G pos) u l
  | u, [] => by
    simp only [List.getLastD_nil, edist_self, Cslib.Algorithms.ShortestPaths.walkWeight_nil]
    rfl
  | u, v :: l => by
    simp only [List.getLastD_cons, Cslib.Algorithms.ShortestPaths.walkWeight_cons]
    have ih := edist_le_walkWeight_scenicWeightMatrix G pos v l
    by_cases huv : G.Adj u v
    · have hstep : scenicWeightMatrix G pos u v = MinTropical.trop (edist (pos u) (pos v)) := by
        simp [scenicWeightMatrix, huv]
      rw [hstep]
      calc
        MinTropical.trop (edist (pos u) (pos (l.getLastD v)))
            ≤ MinTropical.trop (edist (pos u) (pos v) + edist (pos v) (pos (l.getLastD v))) := by
              rw [← MinTropical.untrop_le_iff, MinTropical.untrop_trop, MinTropical.untrop_trop]
              exact edist_triangle (pos u) (pos v) (pos (l.getLastD v))
        _ = MinTropical.trop (edist (pos u) (pos v)) *
              MinTropical.trop (edist (pos v) (pos (l.getLastD v))) := rfl
        _ ≤ MinTropical.trop (edist (pos u) (pos v)) *
              Cslib.Algorithms.ShortestPaths.walkWeight (scenicWeightMatrix G pos) v l :=
              mul_le_mul_right ih _
    · have hstep : scenicWeightMatrix G pos u v = 0 := by
        simp [scenicWeightMatrix, huv]
      rw [hstep, zero_mul, ← MinTropical.untrop_le_iff, MinTropical.untrop_zero]
      exact le_top

/-- Floyd–Warshall APSP correctness on any finite scenic graph (`paper.md:73`), directly
reusing `CslibFrontier.Algorithms.ShortestPaths.FloydWarshall`: folding `fwStep` over all
vertices yields the exact shortest-distance matrix `D`, and every entry satisfies
`edist (pos u) (pos v) ≤ D u v`. -/
theorem scenicGraph_floydWarshall_correct {d : ℕ} {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pos : V → EuclideanSpace ℝ (Fin d))
    {ks : List V} (hks : ∀ v : V, v ∈ ks) :
    let W := scenicWeightMatrix G pos
    let D := ks.foldl Cslib.Algorithms.ShortestPaths.fwStep
      (Cslib.Algorithms.ShortestPaths.withOneDiag W)
    Cslib.Algorithms.ShortestPaths.IsShortestDistances W D ∧
      ∀ u v : V, MinTropical.trop (edist (pos u) (pos v)) ≤ D u v := by
  let W := scenicWeightMatrix G pos
  let D := ks.foldl Cslib.Algorithms.ShortestPaths.fwStep
    (Cslib.Algorithms.ShortestPaths.withOneDiag W)
  have hsd : Cslib.Algorithms.ShortestPaths.IsShortestDistances W D :=
    Cslib.Algorithms.ShortestPaths.isShortestDistances_foldl_fwStep
      (noNegCycle_scenicWeightMatrix G pos) hks
  refine ⟨hsd, fun u v ↦ ?_⟩
  exact (hsd u v).2 (by
    rintro _ ⟨l, rfl, rfl⟩
    exact edist_le_walkWeight_scenicWeightMatrix G pos u l)

/-- Arithmetic-query Floyd–Warshall correctness and exact `n^3 (cAdd + cMul)` query complexity
on any `n`-vertex scenic graph (`paper.md:73`), directly reusing
`CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall`. -/
theorem scenicGraph_floydWarshall_query_correct_and_cost {d n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (pos : Fin n → EuclideanSpace ℝ (Fin d))
    (oracle : {ι : Type} → Cslib.Query.ArithQuery (MinTropical ℝ≥0∞) ι → ι)
    (hadd : ∀ a b, oracle (.add a b) = a + b)
    (hmul : ∀ a b, oracle (.mul a b) = a * b) (cAdd cMul : ℕ) :
    let W := scenicWeightMatrix G pos
    Cslib.Algorithms.ShortestPaths.IsShortestDistances W
        ((Cslib.Query.floydWarshall n W).eval oracle) ∧
      (Cslib.Query.floydWarshall n W).cost oracle (Cslib.Query.ArithQuery.weight cAdd cMul) =
        n ^ 3 * (cAdd + cMul) :=
  ⟨Cslib.Query.isShortestDistances_floydWarshall oracle hadd hmul
      (noNegCycle_scenicWeightMatrix G pos),
    Cslib.Query.cost_floydWarshall oracle cAdd cMul n (scenicWeightMatrix G pos)⟩

end Papers.arxiv_2306_14569
