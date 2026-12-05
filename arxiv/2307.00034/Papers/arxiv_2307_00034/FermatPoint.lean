module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios N. Zachos, "A fundamental
   property of the Fermat-Torricelli point for tetrahedra in the three dimensional Euclidean
   Space", arXiv:2307.00034 (arXiv:2307.00034v1), https://arxiv.org/abs/2307.00034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Metric.FermatSteiner.SteinerProblem
public import Mathlib.LinearAlgebra.AffineSpace.Basis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The Fermat--Torricelli Point and Kupitz--Martini Dichotomy for Tetrahedra in $\mathbb{R}^3$

This module formalizes the Fermat--Torricelli location problem for non-degenerate tetrahedra in
$\mathbb{R}^3$, strict convexity and unique existence of the Fermat point $A_0$, Euclidean
rigid-motion and vertex-permutation invariance, unit direction calculus, the complete
Sturm--Lindelöf / Kupitz--Martini dichotomy separating the interior Fermat--Torricelli regime from
the vertex-absorbing Fermat--Cavallieri regime, strict interiority and ray non-degeneracy in the
Fermat--Torricelli case, and explicit three-dimensional witnesses for both regimes.

## Main declarations

* `Papers.arxiv_2307_00034.Space3`, `Papers.arxiv_2307_00034.Tetrahedron`
* `Papers.arxiv_2307_00034.fermatSteinerSum_eq_sum_sqrt`
* `Papers.arxiv_2307_00034.affineSpan_tetrahedron_eq_top`,
  `Papers.arxiv_2307_00034.not_coplanar_tetrahedron_points`,
  `Papers.arxiv_2307_00034.not_collinear_tetrahedron_points`,
  `Papers.arxiv_2307_00034.not_collinear_tetrahedron_triple`
* `Papers.arxiv_2307_00034.strictConvexOn_fermatSteinerSum`,
  `Papers.arxiv_2307_00034.strictConvexOn_fermatSteinerSum_tetrahedron`,
  `Papers.arxiv_2307_00034.existsUnique_mem_fermatSteinerSet`
* `Papers.arxiv_2307_00034.fermatPoint`,
  `Papers.arxiv_2307_00034.fermatPoint_mem_fermatSteinerSet`,
  `Papers.arxiv_2307_00034.fermatSteinerSum_fermatPoint_le`,
  `Papers.arxiv_2307_00034.isMinOn_fermatPoint`,
  `Papers.arxiv_2307_00034.eq_fermatPoint_of_mem_fermatSteinerSet`,
  `Papers.arxiv_2307_00034.eq_fermatPoint_of_forall_le`,
  `Papers.arxiv_2307_00034.fermatPoint_map_affineIsometryEquiv`,
  `Papers.arxiv_2307_00034.fermatPoint_reindex`
* `Papers.arxiv_2307_00034.unitDir`, `Papers.arxiv_2307_00034.norm_unitDir`,
  `Papers.arxiv_2307_00034.unitDir_swap`, `Papers.arxiv_2307_00034.dist_smul_unitDir`,
  `Papers.arxiv_2307_00034.inner_unitDir_eq_cos_angle`,
  `Papers.arxiv_2307_00034.dist_sub_inner_unitDir_le_dist`,
  `Papers.arxiv_2307_00034.hasDerivAt_dist_line`,
  `Papers.arxiv_2307_00034.hasFDerivAt_dist`
* `Papers.arxiv_2307_00034.IsFermatTorricelliCase`,
  `Papers.arxiv_2307_00034.IsFermatCavallieriVertex`,
  `Papers.arxiv_2307_00034.fermatPoint_eq_vertex_iff`,
  `Papers.arxiv_2307_00034.isFermatTorricelliCase_iff_forall_fermatPoint_ne_vertex`,
  `Papers.arxiv_2307_00034.sum_unitDir_fermatPoint_eq_zero`,
  `Papers.arxiv_2307_00034.eq_fermatPoint_of_sum_unitDir_eq_zero`,
  `Papers.arxiv_2307_00034.fermatTorricelli_characterization`
* `Papers.arxiv_2307_00034.fermatBarycentricWeights`,
  `Papers.arxiv_2307_00034.tetrahedronAffineBasis`,
  `Papers.arxiv_2307_00034.affineCoordinates`,
  `Papers.arxiv_2307_00034.fermatPoint_mem_convexHull`,
  `Papers.arxiv_2307_00034.fermatPoint_mem_interior_convexHull`,
  `Papers.arxiv_2307_00034.unitDir_fermatPoint_ne`,
  `Papers.arxiv_2307_00034.add_unitDir_fermatPoint_ne_zero`,
  `Papers.arxiv_2307_00034.not_collinear_fermatPoint_pair`,
  `Papers.arxiv_2307_00034.angle_fermatPoint_pos`,
  `Papers.arxiv_2307_00034.angle_fermatPoint_lt_pi`
* `Papers.arxiv_2307_00034.fermatPoint_regularTetrahedron`,
  `Papers.arxiv_2307_00034.isFermatTorricelliCase_regularTetrahedron`,
  `Papers.arxiv_2307_00034.obtuseCavallieriTetrahedron`,
  `Papers.arxiv_2307_00034.isFermatCavallieriVertex_obtuseCavallieriTetrahedron`,
  `Papers.arxiv_2307_00034.fermatPoint_obtuseCavallieriTetrahedron`

## Source correspondence

* `main.tex` (`arXiv:2307.00034v1`), Section 1:
  - Problem `\label{WFN}` and equation `\label{objectivewfrn}`:
    `fermatSteinerSum_eq_sum_sqrt`, `affineSpan_tetrahedron_eq_top`,
    `not_coplanar_tetrahedron_points`, `not_collinear_tetrahedron_points`,
    `not_collinear_tetrahedron_triple`.
  - Existence, strict convexity, uniqueness, and Euclidean equivariance of $A_0$:
    `strictConvexOn_fermatSteinerSum`, `existsUnique_mem_fermatSteinerSet`, `fermatPoint`,
    `fermatPoint_map_affineIsometryEquiv`, `fermatPoint_reindex`.
  - Unit direction vector $\vec{u}(A_j, A_i)$ and first-order / subgradient calculus:
    `unitDir`, `inner_unitDir_eq_cos_angle`, `dist_sub_inner_unitDir_le_dist`,
    `hasDerivAt_dist_line`, `hasFDerivAt_dist`.
  - Sturm--Lindelöf / Kupitz--Martini Cases (I) and (II):
    `IsFermatTorricelliCase`, `IsFermatCavallieriVertex`, `fermatPoint_eq_vertex_iff`,
    `isFermatTorricelliCase_iff_forall_fermatPoint_ne_vertex`,
    `sum_unitDir_fermatPoint_eq_zero`, `eq_fermatPoint_of_sum_unitDir_eq_zero`,
    `fermatTorricelli_characterization`.
  - Section 2 standing interiority and ray non-degeneracy of $A_0$ in Case (I):
    `fermatBarycentricWeights`, `affineCoordinates`, `fermatPoint_mem_interior_convexHull`,
    `unitDir_fermatPoint_ne`, `add_unitDir_fermatPoint_ne_zero`,
    `not_collinear_fermatPoint_pair`, `angle_fermatPoint_pos`, `angle_fermatPoint_lt_pi`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric PaperLib Set Topology
open scoped Affine EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2307_00034

/-! ### 1. Ambient Space, Tetrahedra, Coordinate Objective, and Non-Degeneracy -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A non-degenerate tetrahedron ($3$-simplex) in $\mathbb{R}^3$. -/
abbrev Tetrahedron : Type := Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3

/-- Coordinate expansion of the four-point Euclidean Fermat--Steiner objective functional
$f(x) = \sum_{i=0}^{3} \sqrt{(x_0 - A_{i,0})^2 + (x_1 - A_{i,1})^2 + (x_2 - A_{i,2})^2}$. -/
theorem fermatSteinerSum_eq_sum_sqrt (A : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    Metric.fermatSteinerSum A x =
      ∑ i : Fin 4,
        Real.sqrt ((x 0 - A i 0) ^ 2 + (x 1 - A i 1) ^ 2 + (x 2 - A i 2) ^ 2) := by
  rw [Metric.fermatSteinerSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  congr 1
  simp [Real.dist_eq, sq_abs]

/-- The affine span of the four vertices of any tetrahedron in $\mathbb{R}^3$ is the whole space. -/
theorem affineSpan_tetrahedron_eq_top (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    affineSpan ℝ (Set.range s.points) = ⊤ :=
  s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)

/-- The four vertices of a tetrahedron in $\mathbb{R}^3$ are not coplanar. -/
theorem not_coplanar_tetrahedron_points (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    ¬ Coplanar ℝ (Set.range s.points) := by
  intro hcop
  have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range s.points)) ≤ 2 := hcop.finrank_le_two
  have htop := affineSpan_tetrahedron_eq_top s
  have hdir : (affineSpan ℝ (Set.range s.points)).direction = ⊤ := by
    rw [htop, AffineSubspace.direction_top]
  rw [direction_affineSpan] at hdir
  have hrank : Module.finrank ℝ (vectorSpan ℝ (Set.range s.points)) = 3 := by
    rw [hdir, finrank_top, finrank_euclideanSpace_fin]
  omega

/-- The four vertices of a tetrahedron in $\mathbb{R}^3$ are not collinear. -/
theorem not_collinear_tetrahedron_points (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    ¬ Collinear ℝ (Set.range s.points) :=
  fun hcol ↦ not_coplanar_tetrahedron_points s hcol.coplanar

/-- Any three distinct vertices of a tetrahedron in $\mathbb{R}^3$ are not collinear. -/
theorem not_collinear_tetrahedron_triple (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({s.points i, s.points j, s.points k} : Set (EuclideanSpace ℝ (Fin 3))) := by
  let f : Fin 3 ↪ Fin 4 :=
    ⟨![i, j, k], by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hind : AffineIndependent ℝ (s.points ∘ f) := s.independent.comp_embedding f
  have hrange : Set.range (s.points ∘ f) = {s.points i, s.points j, s.points k} := by
    ext p
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← hrange]
  intro hcol
  have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range (s.points ∘ f))) ≤ 1 :=
    hcol.finrank_le_one
  have hrank : Module.finrank ℝ (vectorSpan ℝ (Set.range (s.points ∘ f))) = 2 := by
    simpa using hind.finrank_vectorSpan (Fintype.card_fin 3)
  omega

/-! ### 2. Strict Convexity, Existence, Uniqueness, and Symmetries of the Fermat Point -/

private lemma dist_combo_le (z x y : EuclideanSpace ℝ (Fin 3)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    dist z (a • x + b • y) ≤ a * dist z x + b * dist z y := by
  have hdecomp : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
    calc
      (a • x + b • y) - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [dist_comm z (a • x + b • y), dist_comm z x, dist_comm z y,
    dist_eq_norm, dist_eq_norm, dist_eq_norm, hdecomp]
  calc
    ‖a • (x - z) + b • (y - z)‖ ≤ ‖a • (x - z)‖ + ‖b • (y - z)‖ := norm_add_le _ _
    _ = a * ‖x - z‖ + b * ‖y - z‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma mem_line_of_dist_combo_eq {z x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (heq : dist z (a • x + b • y) = a * dist z x + b * dist z y) :
    z ∈ line[ℝ, x, y] := by
  have hdecomp : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
    calc
      (a • x + b • y) - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
      _ = a • (x - z) + b • (y - z) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm_eq : ‖a • (x - z) + b • (y - z)‖ = ‖a • (x - z)‖ + ‖b • (y - z)‖ := by
    rw [← hdecomp, norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
      ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm _ z, dist_comm x z, dist_comm y z]
    exact heq
  have hprop := norm_add_eq_iff_real.mp hnorm_eq
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
    smul_smul, smul_smul] at hprop
  by_cases hxz : x = z
  · subst hxz
    exact left_mem_affineSpan_pair ℝ x y
  · have hnx : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    let r : ℝ := ‖y - z‖
    have hab_pos : 0 < a * b := mul_pos ha hb
    have h3 : r • (x - z) = ‖x - z‖ • (y - z) := by
      apply smul_right_injective (EuclideanSpace ℝ (Fin 3)) hab_pos.ne'
      change (a * b) • (r • (x - z)) = (a * b) • (‖x - z‖ • (y - z))
      rw [smul_smul, smul_smul, show a * b * r = b * r * a by ring,
        show a * b * ‖x - z‖ = a * ‖x - z‖ * b by ring]
      exact hprop
    have hyz_eq : y - z = (r / ‖x - z‖) • (x - z) := by
      calc
        y - z = (‖x - z‖⁻¹ * ‖x - z‖) • (y - z) := by
          rw [inv_mul_cancel₀ hnx.ne', one_smul]
        _ = ‖x - z‖⁻¹ • (‖x - z‖ • (y - z)) := by rw [mul_smul]
        _ = ‖x - z‖⁻¹ • (r • (x - z)) := by rw [← h3]
        _ = (r / ‖x - z‖) • (x - z) := by rw [smul_smul, div_eq_inv_mul]
    let t : ℝ := r / ‖x - z‖
    have h1mt : 1 - t ≠ 0 := by
      intro h0
      have ht1 : t = 1 := by linarith
      have hsub0 : y - x = 0 := by
        calc
          y - x = (y - z) - (x - z) := by abel
          _ = t • (x - z) - (x - z) := by rw [hyz_eq]
          _ = 0 := by rw [ht1, one_smul, sub_self]
      exact hxy (sub_eq_zero.mp hsub0).symm
    have hz_eq : z = (1 - t)⁻¹ • (y -ᵥ x) +ᵥ x := by
      have hdiff : y - x = (t - 1) • (x - z) := by
        calc
          y - x = (y - z) - (x - z) := by abel
          _ = t • (x - z) - (1 : ℝ) • (x - z) := by rw [hyz_eq, one_smul]
          _ = (t - 1) • (x - z) := by rw [← sub_smul]
      have hzx : z - x = (1 - t)⁻¹ • (y - x) := by
        rw [hdiff, smul_smul]
        have hinv : (1 - t)⁻¹ * (t - 1) = -1 := by
          field_simp [h1mt]
          ring
        rw [hinv, neg_one_smul, neg_sub]
      simp [vsub_eq_sub, vadd_eq_add, ← hzx]
    rw [hz_eq]
    exact AffineSubspace.smul_vsub_vadd_mem (line[ℝ, x, y]) (1 - t)⁻¹
      (right_mem_affineSpan_pair ℝ x y)
      (left_mem_affineSpan_pair ℝ x y)
      (left_mem_affineSpan_pair ℝ x y)

/-- For any four non-collinear points `A : Fin 4 → ℝ³`, the Fermat--Steiner distance sum
`Metric.fermatSteinerSum A` is strictly convex on all of `ℝ³`. -/
theorem strictConvexOn_fermatSteinerSum {A : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ (Set.range A)) :
    StrictConvexOn ℝ Set.univ (Metric.fermatSteinerSum A) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hex : ∃ i : Fin 4,
      dist (A i) (a • x + b • y) < a * dist (A i) x + b * dist (A i) y := by
    by_contra hall
    push Not at hall
    apply hnc
    have hmem : ∀ i : Fin 4, A i ∈ line[ℝ, x, y] := fun i ↦
      mem_line_of_dist_combo_eq hxy ha hb hab
        (le_antisymm (dist_combo_le (A i) x y ha.le hb.le hab) (hall i))
    have hsub : Set.range A ⊆ (line[ℝ, x, y] : Set (EuclideanSpace ℝ (Fin 3))) := by
      rintro _ ⟨i, rfl⟩
      exact hmem i
    have hvs : vectorSpan ℝ (Set.range A) ≤ vectorSpan ℝ ({x, y} : Set _) := by
      rw [← direction_affineSpan, ← direction_affineSpan]
      exact AffineSubspace.direction_le (affineSpan_le.mpr hsub)
    exact (Submodule.rank_mono hvs).trans (collinear_pair ℝ x y)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [Metric.fermatSteinerSum_def, Metric.fermatSteinerSum_def, Metric.fermatSteinerSum_def,
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun j _ ↦ dist_combo_le (A j) x y ha.le hb.le hab)
    ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- For any tetrahedron `s` in `ℝ³`, `Metric.fermatSteinerSum s.points` is strictly convex on
`ℝ³`. -/
theorem strictConvexOn_fermatSteinerSum_tetrahedron
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    StrictConvexOn ℝ Set.univ (Metric.fermatSteinerSum s.points) :=
  strictConvexOn_fermatSteinerSum (not_collinear_tetrahedron_points s)

/-- Existence and uniqueness of the Fermat point of any tetrahedron `s` in `ℝ³`. -/
theorem existsUnique_mem_fermatSteinerSet
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    ∃! x : EuclideanSpace ℝ (Fin 3), x ∈ Metric.fermatSteinerSet s.points := by
  obtain ⟨x₀, hx₀⟩ := Metric.nonempty_fermatSteinerSet s.points
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  by_contra hyx
  have hsc := strictConvexOn_fermatSteinerSum_tetrahedron s
  have hlt : Metric.fermatSteinerSum s.points ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x₀) <
      (1 / 2 : ℝ) • Metric.fermatSteinerSum s.points y +
        (1 / 2 : ℝ) • Metric.fermatSteinerSum s.points x₀ :=
    hsc.2 (Set.mem_univ y) (Set.mem_univ x₀) hyx (by positivity) (by positivity) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul] at hlt
  have hx₀_eq := Metric.mem_fermatSteinerSet_iff_eq_fermatSteinerInf.mp hx₀
  have hy_eq := Metric.mem_fermatSteinerSet_iff_eq_fermatSteinerInf.mp hy
  have hle := Metric.fermatSteinerInf_le s.points ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x₀)
  linarith

/-- The unique Fermat point $A_0 \in \mathbb{R}^3$ of a tetrahedron `s`, minimizing the sum of
Euclidean distances to the four vertices of `s`. -/
noncomputable def fermatPoint (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    EuclideanSpace ℝ (Fin 3) :=
  (existsUnique_mem_fermatSteinerSet s).choose

/-- Definitional unfolding of `fermatPoint`. -/
theorem fermatPoint_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    fermatPoint s = (existsUnique_mem_fermatSteinerSet s).choose :=
  rfl

/-- `fermatPoint s` belongs to the Fermat--Steiner solution set
`Metric.fermatSteinerSet s.points`. -/
theorem fermatPoint_mem_fermatSteinerSet
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    fermatPoint s ∈ Metric.fermatSteinerSet s.points :=
  (existsUnique_mem_fermatSteinerSet s).choose_spec.1

/-- `fermatPoint s` globally minimizes `Metric.fermatSteinerSum s.points` on `Set.univ`. -/
theorem isMinOn_fermatPoint (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    IsMinOn (Metric.fermatSteinerSum s.points) Set.univ (fermatPoint s) :=
  Metric.mem_fermatSteinerSet_iff.mp (fermatPoint_mem_fermatSteinerSet s)

/-- The Fermat--Steiner distance sum at `fermatPoint s` bounds the distance sum at any point `x`
from below. -/
theorem fermatSteinerSum_fermatPoint_le
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (x : EuclideanSpace ℝ (Fin 3)) :
    Metric.fermatSteinerSum s.points (fermatPoint s) ≤ Metric.fermatSteinerSum s.points x :=
  isMinOn_univ_iff.mp (isMinOn_fermatPoint s) x

/-- Any point in `Metric.fermatSteinerSet s.points` equals `fermatPoint s`. -/
theorem eq_fermatPoint_of_mem_fermatSteinerSet
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.fermatSteinerSet s.points) :
    x = fermatPoint s :=
  (existsUnique_mem_fermatSteinerSet s).choose_spec.2 x hx

/-- Uniqueness criterion for `fermatPoint s`: any point `p` whose distance sum is at most the
distance sum at every point of `ℝ³` coincides with `fermatPoint s`. -/
theorem eq_fermatPoint_of_forall_le
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} {p : EuclideanSpace ℝ (Fin 3)}
    (hle : ∀ x : EuclideanSpace ℝ (Fin 3),
      Metric.fermatSteinerSum s.points p ≤ Metric.fermatSteinerSum s.points x) :
    fermatPoint s = p :=
  (eq_fermatPoint_of_mem_fermatSteinerSet
    (Metric.mem_fermatSteinerSet_iff.mpr (isMinOn_univ_iff.mpr hle))).symm

/-- Euclidean rigid-motion equivariance of `fermatPoint`: pushing a tetrahedron `s` forward by an
affine isometry equivalence `f` maps `fermatPoint s` to `f (fermatPoint s)`. -/
@[simp]
theorem fermatPoint_map_affineIsometryEquiv
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    fermatPoint (s.map f.toAffineEquiv.toAffineMap f.injective) = f (fermatPoint s) := by
  apply eq_fermatPoint_of_forall_le
  intro x
  have hsum (z : EuclideanSpace ℝ (Fin 3)) :
      Metric.fermatSteinerSum (s.map f.toAffineEquiv.toAffineMap f.injective).points (f z) =
        Metric.fermatSteinerSum s.points z := by
    simp_rw [Metric.fermatSteinerSum_def]
    exact Finset.sum_congr rfl fun i _ ↦ f.dist_map (s.points i) z
  rw [← f.apply_symm_apply x, hsum (fermatPoint s), hsum (f.symm x)]
  exact fermatSteinerSum_fermatPoint_le s (f.symm x)

/-- Variant of `fermatPoint_map_affineIsometryEquiv` written via
`f.toAffineIsometry.toAffineMap`. -/
@[simp]
theorem fermatPoint_map_affineIsometry
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    fermatPoint (s.map f.toAffineIsometry.toAffineMap f.injective) = f (fermatPoint s) :=
  fermatPoint_map_affineIsometryEquiv s f

/-- Vertex-permutation invariance of `fermatPoint`: reindexing the vertices of `s` leaves
`fermatPoint s` unchanged. -/
@[simp]
theorem fermatPoint_reindex (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (e : Fin 4 ≃ Fin 4) :
    fermatPoint (s.reindex e) = fermatPoint s := by
  apply eq_fermatPoint_of_forall_le
  intro x
  have hsum (z : EuclideanSpace ℝ (Fin 3)) :
      Metric.fermatSteinerSum (s.reindex e).points z = Metric.fermatSteinerSum s.points z := by
    simp_rw [Metric.fermatSteinerSum_def]
    exact Equiv.sum_comp e.symm fun i ↦ dist (s.points i) z
  rw [hsum, hsum]
  exact fermatSteinerSum_fermatPoint_le s x

/-! ### 3. Unit Direction Vector $\vec{u}(p, q)$ and First-Order / Subgradient Calculus -/

/-- The unit direction vector $\vec{u}(p, q) = \|q - p\|^{-1}(q - p)$ from `p` to `q` in `ℝ³`
(returning `0` when `p = q`). -/
noncomputable def unitDir (p q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖q - p‖⁻¹ • (q - p)

/-- Definitional unfolding of `unitDir`. -/
theorem unitDir_def (p q : EuclideanSpace ℝ (Fin 3)) :
    unitDir p q = ‖q - p‖⁻¹ • (q - p) :=
  rfl

@[simp, grind =]
theorem unitDir_self (p : EuclideanSpace ℝ (Fin 3)) : unitDir p p = 0 := by
  simp [unitDir_def]

/-- For distinct points `p ≠ q`, `unitDir p q` has Euclidean norm `1`. -/
@[simp]
theorem norm_unitDir {p q : EuclideanSpace ℝ (Fin 3)} (hpq : p ≠ q) :
    ‖unitDir p q‖ = 1 := by
  have hne : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  rw [unitDir_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- Reversing the endpoints negates `unitDir`. -/
theorem unitDir_swap (p q : EuclideanSpace ℝ (Fin 3)) :
    unitDir q p = -unitDir p q := by
  rw [unitDir_def, unitDir_def, norm_sub_rev p q, ← smul_neg, neg_sub]

/-- Scaling `unitDir p q` by `dist p q` recovers the displacement vector `q - p` for all `p, q`. -/
@[simp]
theorem dist_smul_unitDir (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q • unitDir p q = q - p := by
  by_cases hpq : p = q
  · subst hpq
    simp
  · have hne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))
    rw [unitDir_def, dist_comm, dist_eq_norm, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- For `p ≠ q` and `p ≠ r`, the inner product of `unitDir p q` and `unitDir p r` equals the cosine
of the Euclidean angle $\angle qpr$. -/
theorem inner_unitDir_eq_cos_angle {p q r : EuclideanSpace ℝ (Fin 3)}
    (hpq : p ≠ q) (hpr : p ≠ r) :
    ⟪unitDir p q, unitDir p r⟫ = Real.cos (∠ q p r) := by
  have hnq : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hpq))
  have hnr : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hpr))
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle,
    unitDir_def, unitDir_def, real_inner_smul_left, real_inner_smul_right]
  field_simp [hnq, hnr]

/-- Exact subgradient lower bound for the Euclidean distance function `x ↦ dist a x` at any point
`p ≠ a`. -/
theorem dist_sub_inner_unitDir_le_dist {a p : EuclideanSpace ℝ (Fin 3)} (hpa : p ≠ a)
    (x : EuclideanSpace ℝ (Fin 3)) :
    dist a p - ⟪unitDir p a, x - p⟫ ≤ dist a x := by
  have hu : ‖unitDir p a‖ = 1 := norm_unitDir hpa
  have hinner_pa : ⟪unitDir p a, p - a⟫ = -dist a p := by
    have hsub : p - a = -(dist p a • unitDir p a) := by
      rw [dist_smul_unitDir, neg_sub]
    rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, dist_comm]
  have hcs : ⟪unitDir p a, a - x⟫ ≤ dist a x := by
    calc
      ⟪unitDir p a, a - x⟫ ≤ ‖unitDir p a‖ * ‖a - x‖ := real_inner_le_norm _ _
      _ = dist a x := by rw [hu, one_mul, dist_eq_norm]
  have hax : a - x = -(p - a) - (x - p) := by abel
  rw [hax, inner_sub_right, inner_neg_right, hinner_pa, neg_neg] at hcs
  exact hcs

/-- Fréchet derivative of `x ↦ dist a x` at any point `p ≠ a` in `ℝ³`: the derivative is the
continuous linear functional `-innerSL ℝ (unitDir p a)`. -/
theorem hasFDerivAt_dist {a p : EuclideanSpace ℝ (Fin 3)} (hpa : p ≠ a) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ dist a x)
      (-innerSL ℝ (unitDir p a)) p := by
  have hsq_pos : 0 < ‖p - a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpa))
  have hf_sub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - a)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p :=
    (hasFDerivAt_id p).sub_const a
  have hf_sqrt := (HasFDerivAt.norm_sq hf_sub).sqrt hsq_pos.ne'
  have hfun_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ √(‖y - a‖ ^ 2)) = fun y ↦ dist a y := by
    ext y
    rw [Real.sqrt_sq (norm_nonneg _), dist_comm, dist_eq_norm]
  have hlin_eq :
      (1 / (2 * √(‖p - a‖ ^ 2))) •
          (2 : ℕ) • (innerSL ℝ (p - a)).comp (ContinuousLinearMap.id ℝ _) =
        -innerSL ℝ (unitDir p a) := by
    ext v
    have hnp : ‖p - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpa)
    rw [Real.sqrt_sq (norm_nonneg _)]
    simp only [smul_apply, ContinuousLinearMap.comp_id, neg_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, unitDir_def, real_inner_smul_left,
      norm_sub_rev a p]
    have hsub : ⟪a - p, v⟫ = -⟪p - a, v⟫ := by
      rw [← neg_sub p a, inner_neg_left]
    rw [hsub]
    field_simp [hnp]
  rwa [hfun_eq, hlin_eq] at hf_sqrt

/-- Directional derivative of `t ↦ dist a (p + t • v)` at `t = 0` for `p ≠ a`. -/
theorem hasDerivAt_dist_line {a p : EuclideanSpace ℝ (Fin 3)} (hpa : p ≠ a)
    (v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ ↦ dist a (p + t • v)) (-⟪unitDir p a, v⟫) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
    have hL : HasDerivAt L (L 1) 0 := L.hasFDerivAt.hasDerivAt
    have hL1 : L 1 = v := by simp [L]
    rw [hL1] at hL
    simpa [L] using hL.const_add p
  have hp0 : p + (0 : ℝ) • v = p := by simp
  have hcomp := (hasFDerivAt_dist (a := a) (p := p + (0 : ℝ) • v) (hp0.symm ▸ hpa)).comp_hasDerivAt
    0 hline
  simpa [Function.comp_def, hp0] using hcomp

/-! ### 4. Sturm--Lindelöf / Kupitz--Martini Dichotomy (Cases I and II) -/

/-- Case (I) of the Sturm--Lindelöf / Kupitz--Martini classification (the *Fermat--Torricelli*
case): at every vertex $A_i$ of the tetrahedron `s`, the resultant of the three incoming unit edge
vectors satisfies $\|\sum_{j \ne i} \vec{u}(A_j, A_i)\| > 1$. -/
def IsFermatTorricelliCase (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) : Prop :=
  ∀ i : Fin 4, 1 < ‖∑ j ∈ Finset.univ.erase i, unitDir (s.points j) (s.points i)‖

/-- Definitional unfolding of `IsFermatTorricelliCase`. -/
theorem isFermatTorricelliCase_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    IsFermatTorricelliCase s =
      (∀ i : Fin 4, 1 < ‖∑ j ∈ Finset.univ.erase i, unitDir (s.points j) (s.points i)‖) :=
  rfl

@[simp, grind =]
theorem isFermatTorricelliCase_iff (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    IsFermatTorricelliCase s ↔
      ∀ i : Fin 4, 1 < ‖∑ j ∈ Finset.univ.erase i, unitDir (s.points j) (s.points i)‖ :=
  Iff.rfl

/-- Case (II) of the Sturm--Lindelöf / Kupitz--Martini classification at vertex `i` (the
*Fermat--Cavallieri* vertex condition): $\|\sum_{j \ne i} \vec{u}(A_j, A_i)\| \le 1$. -/
def IsFermatCavallieriVertex (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    Prop :=
  ‖∑ j ∈ Finset.univ.erase i, unitDir (s.points j) (s.points i)‖ ≤ 1

/-- Definitional unfolding of `IsFermatCavallieriVertex`. -/
theorem isFermatCavallieriVertex_def
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    IsFermatCavallieriVertex s i =
      (‖∑ j ∈ Finset.univ.erase i, unitDir (s.points j) (s.points i)‖ ≤ 1) :=
  rfl

@[simp, grind =]
theorem isFermatCavallieriVertex_iff
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    IsFermatCavallieriVertex s i ↔
      ‖∑ j ∈ Finset.univ.erase i, unitDir (s.points j) (s.points i)‖ ≤ 1 :=
  Iff.rfl

/-- `IsFermatTorricelliCase s` holds if and only if no vertex of `s` satisfies
`IsFermatCavallieriVertex s i`. -/
theorem isFermatTorricelliCase_iff_forall_not_cavallieri
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    IsFermatTorricelliCase s ↔ ∀ i : Fin 4, ¬ IsFermatCavallieriVertex s i := by
  simp [IsFermatTorricelliCase, IsFermatCavallieriVertex]

/-- **Sturm--Lindelöf / Kupitz--Martini Case (II) characterization**: the Fermat point of a
tetrahedron `s` coincides with vertex `s.points i` if and only if `IsFermatCavallieriVertex s i`
holds. -/
theorem fermatPoint_eq_vertex_iff (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (i : Fin 4) :
    fermatPoint s = s.points i ↔ IsFermatCavallieriVertex s i := by
  constructor
  · intro hfp
    rw [isFermatCavallieriVertex_iff]
    by_contra hgt
    push Not at hgt
    let g : EuclideanSpace ℝ (Fin 3) :=
      ∑ j ∈ Finset.univ.erase i, unitDir (s.points j) (s.points i)
    have hg_gt : 1 < ‖g‖ := hgt
    have hg_pos : 0 < ‖g‖ := zero_lt_one.trans hg_gt
    let d : EuclideanSpace ℝ (Fin 3) := -(‖g‖⁻¹ • g)
    have hd_norm : ‖d‖ = 1 := by
      rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg_pos.ne']
    let φ : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.univ.erase i, dist (s.points j) (s.points i + t • d)
    have hderiv_φ : HasDerivAt φ (-‖g‖) 0 := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          HasDerivAt (fun t : ℝ ↦ dist (s.points j) (s.points i + t • d))
            (-⟪unitDir (s.points i) (s.points j), d⟫) 0 := by
        intro j hj
        have hij : s.points i ≠ s.points j :=
          s.independent.injective.ne (Finset.ne_of_mem_erase hj).symm
        exact hasDerivAt_dist_line hij d
      have hsum_d : HasDerivAt φ
          (∑ j ∈ Finset.univ.erase i, -⟪unitDir (s.points i) (s.points j), d⟫) 0 :=
        HasDerivAt.fun_sum hterm
      have hval : (∑ j ∈ Finset.univ.erase i, -⟪unitDir (s.points i) (s.points j), d⟫) = -‖g‖ := by
        have hswap : ∀ j ∈ Finset.univ.erase i,
            -⟪unitDir (s.points i) (s.points j), d⟫ = ⟪unitDir (s.points j) (s.points i), d⟫ := by
          intro j _
          rw [unitDir_swap (s.points j) (s.points i), inner_neg_left, neg_neg]
        rw [Finset.sum_congr rfl hswap, ← sum_inner]
        change ⟪g, -(‖g‖⁻¹ • g)⟫ = -‖g‖
        rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hg_pos.ne', one_mul]
      rwa [hval] at hsum_d
    have hlim := hderiv_φ.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (φ (0 + t) - φ 0) < -1 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht_slope, ht_pos⟩ := (hev.and hev_pos).exists
    rw [zero_add] at ht_slope
    have hφ_lt : φ t - φ 0 < -t := by
      rw [smul_eq_mul] at ht_slope
      have := mul_lt_mul_of_pos_left ht_slope ht_pos
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_neg, mul_one] at this
    have hsum_t :
        Metric.fermatSteinerSum s.points (s.points i + t • d) = t + φ t := by
      rw [Metric.fermatSteinerSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdi : dist (s.points i) (s.points i + t • d) = t := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le, hd_norm, mul_one]
      rw [hdi]
    have hsum_0 : Metric.fermatSteinerSum s.points (s.points i) = φ 0 := by
      rw [Metric.fermatSteinerSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), dist_self,
        zero_add]
      simp [φ]
    have hmin := fermatSteinerSum_fermatPoint_le s (s.points i + t • d)
    rw [hfp, hsum_0, hsum_t] at hmin
    linarith
  · intro hcav
    rw [isFermatCavallieriVertex_iff] at hcav
    apply eq_fermatPoint_of_forall_le
    intro x
    let g : EuclideanSpace ℝ (Fin 3) :=
      ∑ j ∈ Finset.univ.erase i, unitDir (s.points j) (s.points i)
    have hlow : ∀ j ∈ Finset.univ.erase i,
        dist (s.points j) (s.points i) -
            ⟪unitDir (s.points i) (s.points j), x - s.points i⟫ ≤
          dist (s.points j) x := by
      intro j hj
      have hij : s.points i ≠ s.points j :=
        s.independent.injective.ne (Finset.ne_of_mem_erase hj).symm
      exact dist_sub_inner_unitDir_le_dist hij x
    have hsum_low := Finset.sum_le_sum hlow
    rw [Finset.sum_sub_distrib, ← sum_inner] at hsum_low
    have hsum_swap :
        (∑ j ∈ Finset.univ.erase i, unitDir (s.points i) (s.points j)) = -g := by
      have hcongr : ∑ j ∈ Finset.univ.erase i, unitDir (s.points i) (s.points j) =
          ∑ j ∈ Finset.univ.erase i, -unitDir (s.points j) (s.points i) :=
        Finset.sum_congr rfl fun j _ ↦ unitDir_swap (s.points j) (s.points i)
      rw [hcongr, Finset.sum_neg_distrib]
    rw [hsum_swap, inner_neg_left, sub_neg_eq_add] at hsum_low
    have hcs : |⟪g, x - s.points i⟫| ≤ dist (s.points i) x := by
      calc
        |⟪g, x - s.points i⟫| ≤ ‖g‖ * ‖x - s.points i‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖x - s.points i‖ :=
          mul_le_mul_of_nonneg_right hcav (norm_nonneg _)
        _ = dist (s.points i) x := by rw [one_mul, dist_comm, dist_eq_norm]
    have hneg_le : -dist (s.points i) x ≤ ⟪g, x - s.points i⟫ := (abs_le.mp hcs).1
    rw [Metric.fermatSteinerSum_def, Metric.fermatSteinerSum_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ dist (s.points j) x) (Finset.mem_univ i),
      dist_self, zero_add]
    linarith

/-- `IsFermatTorricelliCase s` holds if and only if the Fermat point `fermatPoint s` is distinct
from all four vertices of `s`. -/
theorem isFermatTorricelliCase_iff_forall_fermatPoint_ne_vertex
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    IsFermatTorricelliCase s ↔ ∀ i : Fin 4, fermatPoint s ≠ s.points i := by
  rw [isFermatTorricelliCase_iff_forall_not_cavallieri]
  exact forall_congr' fun i ↦ (fermatPoint_eq_vertex_iff s i).not.symm

/-- In Case (I) (`IsFermatTorricelliCase s`), `fermatPoint s` is distinct from every vertex of
`s`. -/
theorem fermatPoint_ne_vertex_of_isFermatTorricelliCase
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    (i : Fin 4) :
    fermatPoint s ≠ s.points i :=
  (isFermatTorricelliCase_iff_forall_fermatPoint_ne_vertex s).mp hs i

/-- **Balancing equation in Case (I)**: when `IsFermatTorricelliCase s` holds, the four unit
direction vectors from `fermatPoint s` to the vertices of `s` sum to zero:
$\sum_{i=0}^{3} \vec{u}(A_0, A_i) = 0$. -/
theorem sum_unitDir_fermatPoint_eq_zero
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    ∑ i : Fin 4, unitDir (fermatPoint s) (s.points i) = 0 := by
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  have hfderiv :
      HasFDerivAt (Metric.fermatSteinerSum s.points)
        (∑ i : Fin 4, -innerSL ℝ (unitDir (fermatPoint s) (s.points i))) (fermatPoint s) := by
    rw [show Metric.fermatSteinerSum s.points = fun a ↦ ∑ c, dist (s.points c) a from
      funext (Metric.fermatSteinerSum_def s.points)]
    exact HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hasFDerivAt_dist (hne i)
  have hloc : IsLocalMin (Metric.fermatSteinerSum s.points) (fermatPoint s) :=
    (isMinOn_fermatPoint s).isLocalMin Filter.univ_mem
  have hf0 : fderiv ℝ (Metric.fermatSteinerSum s.points) (fermatPoint s) = 0 :=
    hloc.fderiv_eq_zero
  rw [hfderiv.fderiv] at hf0
  let u : EuclideanSpace ℝ (Fin 3) := ∑ i : Fin 4, unitDir (fermatPoint s) (s.points i)
  have happ := ContinuousLinearMap.ext_iff.mp hf0 u
  simp only [sum_apply, neg_apply, innerSL_apply_apply, zero_apply] at happ
  rw [Finset.sum_neg_distrib, neg_eq_zero, ← sum_inner] at happ
  exact inner_self_eq_zero.mp happ

/-- **Sufficiency of the balancing equation**: if a point `p` distinct from all vertices of `s`
satisfies $\sum_{i=0}^{3} \vec{u}(p, A_i) = 0$, then `fermatPoint s = p`. -/
theorem eq_fermatPoint_of_sum_unitDir_eq_zero
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} {p : EuclideanSpace ℝ (Fin 3)}
    (hne : ∀ i : Fin 4, p ≠ s.points i)
    (hsum : ∑ i : Fin 4, unitDir p (s.points i) = 0) :
    fermatPoint s = p := by
  apply eq_fermatPoint_of_forall_le
  intro x
  have hlow := Finset.sum_le_sum fun (i : Fin 4) (_ : i ∈ Finset.univ) ↦
    dist_sub_inner_unitDir_le_dist (hne i) x
  rw [Finset.sum_sub_distrib, ← sum_inner, hsum, inner_zero_left, sub_zero] at hlow
  simpa [Metric.fermatSteinerSum_def] using hlow

/-- **Complete Sturm--Lindelöf / Kupitz--Martini Case (I) characterization**:
`IsFermatTorricelliCase s` holds if and only if `fermatPoint s` is distinct from all four vertices
and satisfies the zero-sum unit-vector balancing identity
$\sum_{i=0}^{3} \vec{u}(A_0, A_i) = 0$. -/
theorem fermatTorricelli_characterization
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    IsFermatTorricelliCase s ↔
      (∀ i : Fin 4, fermatPoint s ≠ s.points i) ∧
        ∑ i : Fin 4, unitDir (fermatPoint s) (s.points i) = 0 :=
  ⟨fun hs ↦ ⟨fermatPoint_ne_vertex_of_isFermatTorricelliCase hs,
    sum_unitDir_fermatPoint_eq_zero hs⟩,
   fun ⟨hne, _⟩ ↦ (isFermatTorricelliCase_iff_forall_fermatPoint_ne_vertex s).mpr hne⟩

/-! ### 5. Barycentric Coordinates, Strict Interiority, and Ray Non-Degeneracy in Case (I) -/

/-- A tetrahedron `s` in `ℝ³` as an `AffineBasis` of `ℝ³` indexed by `Fin 4`. -/
noncomputable def tetrahedronAffineBasis
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ⟨s.points, s.independent, affineSpan_tetrahedron_eq_top s⟩

/-- Definitional unfolding of `tetrahedronAffineBasis`. -/
theorem tetrahedronAffineBasis_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    tetrahedronAffineBasis s = ⟨s.points, s.independent, affineSpan_tetrahedron_eq_top s⟩ :=
  rfl

@[simp, grind =]
theorem coe_tetrahedronAffineBasis (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    (tetrahedronAffineBasis s : Fin 4 → EuclideanSpace ℝ (Fin 3)) = s.points :=
  rfl

/-- The barycentric coordinate map `x ↦ (λ_0(x), λ_1(x), λ_2(x), λ_3(x))` of a tetrahedron `s` in
`ℝ³`. -/
noncomputable def affineCoordinates (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (x : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  (tetrahedronAffineBasis s).coords x

/-- Definitional unfolding of `affineCoordinates`. -/
theorem affineCoordinates_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    affineCoordinates s x = (tetrahedronAffineBasis s).coords x :=
  rfl

@[simp, grind =]
theorem affineCoordinates_apply (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
    affineCoordinates s x i = (tetrahedronAffineBasis s).coord i x :=
  rfl

/-- Explicit normalized inverse-distance weights
$w_i = d(A_0, A_i)^{-1} / \sum_{k=0}^{3} d(A_0, A_k)^{-1}$ of `fermatPoint s`. -/
noncomputable def fermatBarycentricWeights
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) : ℝ :=
  (dist (fermatPoint s) (s.points i))⁻¹ /
    ∑ k : Fin 4, (dist (fermatPoint s) (s.points k))⁻¹

/-- Definitional unfolding of `fermatBarycentricWeights`. -/
theorem fermatBarycentricWeights_def
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
    fermatBarycentricWeights s i =
      (dist (fermatPoint s) (s.points i))⁻¹ /
        ∑ k : Fin 4, (dist (fermatPoint s) (s.points k))⁻¹ :=
  rfl

/-- In Case (I), every `fermatBarycentricWeights s i` is strictly positive. -/
theorem fermatBarycentricWeights_pos
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    (i : Fin 4) :
    0 < fermatBarycentricWeights s i := by
  have hpos : ∀ k : Fin 4, 0 < (dist (fermatPoint s) (s.points k))⁻¹ := fun k ↦
    inv_pos.mpr (dist_pos.mpr (fermatPoint_ne_vertex_of_isFermatTorricelliCase hs k))
  rw [fermatBarycentricWeights_def]
  exact div_pos (hpos i) (Finset.sum_pos (fun k _ ↦ hpos k) Finset.univ_nonempty)

/-- In Case (I), the weights `fermatBarycentricWeights s` sum to `1`. -/
theorem sum_fermatBarycentricWeights
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    ∑ i : Fin 4, fermatBarycentricWeights s i = 1 := by
  have hpos : ∀ k : Fin 4, 0 < (dist (fermatPoint s) (s.points k))⁻¹ := fun k ↦
    inv_pos.mpr (dist_pos.mpr (fermatPoint_ne_vertex_of_isFermatTorricelliCase hs k))
  have hsum_pos : 0 < ∑ k : Fin 4, (dist (fermatPoint s) (s.points k))⁻¹ :=
    Finset.sum_pos (fun k _ ↦ hpos k) Finset.univ_nonempty
  simp_rw [fermatBarycentricWeights_def, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- In Case (I), the convex linear combination of the vertices of `s` with weights
`fermatBarycentricWeights s` equals `fermatPoint s`. -/
theorem sum_fermatBarycentricWeights_smul_eq_fermatPoint
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    ∑ i : Fin 4, fermatBarycentricWeights s i • s.points i = fermatPoint s := by
  have hbal := sum_unitDir_fermatPoint_eq_zero hs
  have hu : ∀ i : Fin 4,
      unitDir (fermatPoint s) (s.points i) =
        (dist (fermatPoint s) (s.points i))⁻¹ • (s.points i - fermatPoint s) := fun i ↦ by
    rw [unitDir_def, dist_comm, dist_eq_norm]
  simp_rw [hu, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hbal
  have hsum_eq := sub_eq_zero.mp hbal
  let S : ℝ := ∑ k : Fin 4, (dist (fermatPoint s) (s.points k))⁻¹
  have hS_pos : 0 < S :=
    Finset.sum_pos
      (fun k _ ↦ inv_pos.mpr (dist_pos.mpr (fermatPoint_ne_vertex_of_isFermatTorricelliCase hs k)))
      Finset.univ_nonempty
  calc
    ∑ i : Fin 4, fermatBarycentricWeights s i • s.points i
      = S⁻¹ • ∑ i : Fin 4, (dist (fermatPoint s) (s.points i))⁻¹ • s.points i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [fermatBarycentricWeights_def, div_eq_inv_mul, mul_smul]
    _ = S⁻¹ • (S • fermatPoint s) := by rw [hsum_eq]
    _ = fermatPoint s := by rw [smul_smul, inv_mul_cancel₀ hS_pos.ne', one_smul]

/-- In Case (I), the affine combination of `s.points` with weights `fermatBarycentricWeights s`
equals `fermatPoint s`. -/
theorem affineCombination_fermatBarycentricWeights
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    Finset.univ.affineCombination ℝ s.points (fermatBarycentricWeights s) = fermatPoint s := by
  rw [Finset.univ.affineCombination_eq_linear_combination s.points (fermatBarycentricWeights s)
    (sum_fermatBarycentricWeights hs)]
  exact sum_fermatBarycentricWeights_smul_eq_fermatPoint hs

/-- In Case (I), the barycentric coordinates of `fermatPoint s` with respect to `s` are given
explicitly by `fermatBarycentricWeights s`. -/
theorem affineCoordinates_fermatPoint_eq
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    affineCoordinates s (fermatPoint s) = fermatBarycentricWeights s := by
  ext i
  rw [affineCoordinates_apply, ← affineCombination_fermatBarycentricWeights hs]
  exact (tetrahedronAffineBasis s).coord_apply_combination_of_mem (Finset.mem_univ i)
    (sum_fermatBarycentricWeights hs)

/-- In Case (I), every barycentric coordinate of `fermatPoint s` with respect to `s` is strictly
positive. -/
theorem affineCoordinates_fermatPoint_pos
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    (i : Fin 4) :
    0 < affineCoordinates s (fermatPoint s) i := by
  rw [affineCoordinates_fermatPoint_eq hs]
  exact fermatBarycentricWeights_pos hs i

/-- The Fermat point of any tetrahedron `s` (in either Case I or Case II) lies in the convex hull
`convexHull ℝ (Set.range s.points)`. -/
theorem fermatPoint_mem_convexHull
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    fermatPoint s ∈ convexHull ℝ (Set.range s.points) := by
  by_cases hs : IsFermatTorricelliCase s
  · rw [← sum_fermatBarycentricWeights_smul_eq_fermatPoint hs]
    exact (convex_convexHull ℝ (Set.range s.points)).sum_mem
      (fun i _ ↦ (fermatBarycentricWeights_pos hs i).le)
      (sum_fermatBarycentricWeights hs)
      (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)
  · rw [isFermatTorricelliCase_iff_forall_fermatPoint_ne_vertex] at hs
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    rw [hi]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩

/-- **Strict interiority of the Fermat--Torricelli point**: in Case (I), `fermatPoint s` lies in the
topological interior of the tetrahedron `convexHull ℝ (Set.range s.points)`. -/
theorem fermatPoint_mem_interior_convexHull
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s) :
    fermatPoint s ∈ interior (convexHull ℝ (Set.range s.points)) := by
  have hb := (tetrahedronAffineBasis s).interior_convexHull
  rw [coe_tetrahedronAffineBasis] at hb
  rw [hb, Set.mem_ofPred_eq]
  exact affineCoordinates_fermatPoint_pos hs

private lemma exists_compl_pair_fin4 {i j : Fin 4} (hij : i ≠ j) :
    ∃ k l : Fin 4, k ≠ l ∧ (Finset.univ : Finset (Fin 4)) = {i, j, k, l} ∧
      i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  revert i j hij
  decide

/-- **Ray non-coincidence in Case (I)**: for distinct vertices `i ≠ j`, the unit vectors from
`fermatPoint s` to `s.points i` and `s.points j` are distinct. -/
theorem unitDir_fermatPoint_ne
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    {i j : Fin 4} (hij : i ≠ j) :
    unitDir (fermatPoint s) (s.points i) ≠ unitDir (fermatPoint s) (s.points j) := by
  intro heq
  obtain ⟨k, l, hkl, huniv, hik, hil, hjk, hjl⟩ := exists_compl_pair_fin4 hij
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  let u : EuclideanSpace ℝ (Fin 3) := unitDir (fermatPoint s) (s.points i)
  have hu_norm : ‖u‖ = 1 := norm_unitDir (hne i)
  have hbal := sum_unitDir_fermatPoint_eq_zero hs
  rw [huniv, Finset.sum_insert (by simp [hij, hik, hil]),
    Finset.sum_insert (by simp [hjk, hjl]), Finset.sum_pair hkl] at hbal
  have hkl_sum :
      unitDir (fermatPoint s) (s.points k) + unitDir (fermatPoint s) (s.points l) =
        -(2 : ℝ) • u := by
    have h2u : unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j) =
        (2 : ℝ) • u := by
      change u + unitDir (fermatPoint s) (s.points j) = (2 : ℝ) • u
      rw [← heq, two_smul]
    have hrearr :
        (unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j)) +
          (unitDir (fermatPoint s) (s.points k) + unitDir (fermatPoint s) (s.points l)) = 0 := by
      rw [← hbal]; abel
    rw [eq_neg_of_add_eq_zero_right hrearr, h2u, neg_smul]
  have huk_norm : ‖unitDir (fermatPoint s) (s.points k)‖ = 1 := norm_unitDir (hne k)
  have hul_norm : ‖unitDir (fermatPoint s) (s.points l)‖ = 1 := norm_unitDir (hne l)
  have huk_eq : unitDir (fermatPoint s) (s.points k) = -u := by
    have hinner_sum :
        ⟪unitDir (fermatPoint s) (s.points k) + unitDir (fermatPoint s) (s.points l), -u⟫ = 2 := by
      rw [hkl_sum, neg_smul, ← smul_neg, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_neg, hu_norm]
      norm_num
    rw [inner_add_left] at hinner_sum
    have hle_k : ⟪unitDir (fermatPoint s) (s.points k), -u⟫ ≤ 1 :=
      (real_inner_le_norm _ _).trans_eq (by rw [huk_norm, norm_neg, hu_norm, mul_one])
    have hle_l : ⟪unitDir (fermatPoint s) (s.points l), -u⟫ ≤ 1 :=
      (real_inner_le_norm _ _).trans_eq (by rw [hul_norm, norm_neg, hu_norm, mul_one])
    by_contra hne_ku
    exact ((inner_lt_one_iff_real_of_norm_eq_one huk_norm (by rw [norm_neg, hu_norm])).mpr
      hne_ku).ne (by linarith)
  have hul_eq : unitDir (fermatPoint s) (s.points l) = -u := by
    calc
      unitDir (fermatPoint s) (s.points l)
        = (unitDir (fermatPoint s) (s.points k) + unitDir (fermatPoint s) (s.points l)) -
            unitDir (fermatPoint s) (s.points k) := by abel
      _ = -(2 : ℝ) • u - (-u) := by rw [hkl_sum, huk_eq]
      _ = -u := by rw [neg_smul, two_smul]; abel
  apply not_collinear_tetrahedron_points s
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨fermatPoint s, u, ?_⟩
  rintro p ⟨m, rfl⟩
  have hmem : (m : Fin 4) ∈ ({i, j, k, l} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ m
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hexpr (q : Fin 4) : s.points q =
      dist (fermatPoint s) (s.points q) • unitDir (fermatPoint s) (s.points q) +ᵥ fermatPoint s :=
    by rw [dist_smul_unitDir, vadd_eq_add, sub_add_cancel]
  rcases hmem with hm | hm | hm | hm
  · exact hm ▸ ⟨dist (fermatPoint s) (s.points i), hexpr i⟩
  · rw [hm]
    refine ⟨dist (fermatPoint s) (s.points j), ?_⟩
    change s.points j = dist (fermatPoint s) (s.points j) • unitDir (fermatPoint s) (s.points i) +ᵥ
      fermatPoint s
    exact heq ▸ hexpr j
  · rw [hm]
    refine ⟨-dist (fermatPoint s) (s.points k), ?_⟩
    rw [neg_smul, ← smul_neg, ← huk_eq]
    exact hexpr k
  · rw [hm]
    refine ⟨-dist (fermatPoint s) (s.points l), ?_⟩
    rw [neg_smul, ← smul_neg, ← hul_eq]
    exact hexpr l

/-- **Ray non-opposition in Case (I)**: for distinct vertices `i ≠ j`, the sum of the unit vectors
from `fermatPoint s` to `s.points i` and `s.points j` is nonzero. -/
theorem add_unitDir_fermatPoint_ne_zero
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    {i j : Fin 4} (hij : i ≠ j) :
    unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j) ≠ 0 := by
  intro hzero
  obtain ⟨k, l, hkl, huniv, hik, hil, hjk, hjl⟩ := exists_compl_pair_fin4 hij
  have hbal := sum_unitDir_fermatPoint_eq_zero hs
  rw [huniv, Finset.sum_insert (by simp [hij, hik, hil]),
    Finset.sum_insert (by simp [hjk, hjl]), Finset.sum_pair hkl] at hbal
  have hkl_zero :
      unitDir (fermatPoint s) (s.points k) + unitDir (fermatPoint s) (s.points l) = 0 := by
    have hrearr :
        (unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j)) +
          (unitDir (fermatPoint s) (s.points k) + unitDir (fermatPoint s) (s.points l)) = 0 := by
      rw [← hbal]; abel
    rwa [hzero, zero_add] at hrearr
  have huj : unitDir (fermatPoint s) (s.points j) = -unitDir (fermatPoint s) (s.points i) :=
    eq_neg_of_add_eq_zero_right hzero
  have hul : unitDir (fermatPoint s) (s.points l) = -unitDir (fermatPoint s) (s.points k) :=
    eq_neg_of_add_eq_zero_right hkl_zero
  let S_fin : Finset (EuclideanSpace ℝ (Fin 3)) :=
    {unitDir (fermatPoint s) (s.points i), unitDir (fermatPoint s) (s.points k)}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (S_fin : Set _)
  have hW_dim : Module.finrank ℝ W ≤ 2 :=
    (finrank_span_finset_le_card S_fin).trans Finset.card_le_two
  have hdisp_mem (m : Fin 4) : s.points m - fermatPoint s ∈ W := by
    rw [← dist_smul_unitDir (fermatPoint s) (s.points m)]
    have hm : m ∈ ({i, j, k, l} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ m
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact Submodule.smul_mem W _ (Submodule.subset_span (by simp [S_fin]))
    · rw [huj, smul_neg]
      exact Submodule.neg_mem W (Submodule.smul_mem W _ (Submodule.subset_span (by simp [S_fin])))
    · exact Submodule.smul_mem W _ (Submodule.subset_span (by simp [S_fin]))
    · rw [hul, smul_neg]
      exact Submodule.neg_mem W (Submodule.smul_mem W _ (Submodule.subset_span (by simp [S_fin])))
  have hvs_le : vectorSpan ℝ (Set.range s.points) ≤ W := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨_, ⟨m₁, rfl⟩, _, ⟨m₂, rfl⟩, rfl⟩
    change s.points m₁ -ᵥ s.points m₂ ∈ W
    rw [show s.points m₁ -ᵥ s.points m₂ =
      (s.points m₁ - fermatPoint s) - (s.points m₂ - fermatPoint s) by simp [vsub_eq_sub]]
    exact Submodule.sub_mem W (hdisp_mem m₁) (hdisp_mem m₂)
  apply not_coplanar_tetrahedron_points s
  rw [coplanar_iff_finrank_le_two]
  exact (Submodule.finrank_mono hvs_le).trans hW_dim

/-- In Case (I), for any two distinct vertices `i ≠ j`, the angle $\angle A_i A_0 A_j$ is strictly
positive. -/
theorem angle_fermatPoint_pos
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    {i j : Fin 4} (hij : i ≠ j) :
    0 < ∠ (s.points i) (fermatPoint s) (s.points j) := by
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  have hcos_lt :
      Real.cos (∠ (s.points i) (fermatPoint s) (s.points j)) < 1 := by
    rw [← inner_unitDir_eq_cos_angle (hne i) (hne j)]
    exact (inner_lt_one_iff_real_of_norm_eq_one (norm_unitDir (hne i))
      (norm_unitDir (hne j))).mpr (unitDir_fermatPoint_ne hs hij)
  have hne0 : ∠ (s.points i) (fermatPoint s) (s.points j) ≠ 0 := by
    intro h0
    rw [h0, Real.cos_zero] at hcos_lt
    exact lt_irrefl 1 hcos_lt
  exact (EuclideanGeometry.angle_nonneg _ _ _).lt_of_ne hne0.symm

/-- In Case (I), for any two distinct vertices `i ≠ j`, the angle $\angle A_i A_0 A_j$ is strictly
less than $\pi$. -/
theorem angle_fermatPoint_lt_pi
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    {i j : Fin 4} (hij : i ≠ j) :
    ∠ (s.points i) (fermatPoint s) (s.points j) < Real.pi := by
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  have hne_pi : ∠ (s.points i) (fermatPoint s) (s.points j) ≠ Real.pi := by
    intro hpi
    have hcos : ⟪unitDir (fermatPoint s) (s.points i), unitDir (fermatPoint s) (s.points j)⟫ =
        -1 := by
      rw [inner_unitDir_eq_cos_angle (hne i) (hne j), hpi, Real.cos_pi]
    have hnorm_sq :
        ‖unitDir (fermatPoint s) (s.points i) + unitDir (fermatPoint s) (s.points j)‖ ^ 2 = 0 := by
      have hcomm :
          ⟪unitDir (fermatPoint s) (s.points j), unitDir (fermatPoint s) (s.points i)⟫ = -1 := by
        rw [real_inner_comm]
        exact hcos
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_unitDir (hne i),
        norm_unitDir (hne j), hcos, hcomm]
      ring
    exact add_unitDir_fermatPoint_ne_zero hs hij
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  exact (EuclideanGeometry.angle_le_pi _ _ _).lt_of_ne hne_pi

/-- In Case (I), for any two distinct vertices `i ≠ j`, the triple
`{fermatPoint s, s.points i, s.points j}` is not collinear. -/
theorem not_collinear_fermatPoint_pair
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} (hs : IsFermatTorricelliCase s)
    {i j : Fin 4} (hij : i ≠ j) :
    ¬ Collinear ℝ ({fermatPoint s, s.points i, s.points j} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hset : ({fermatPoint s, s.points i, s.points j} : Set (EuclideanSpace ℝ (Fin 3))) =
      {s.points i, fermatPoint s, s.points j} := by
    ext x
    simp [or_left_comm]
  rw [hset, EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase hs
  push Not
  exact ⟨(hne i).symm, (hne j).symm, (angle_fermatPoint_pos hs hij).ne',
    (angle_fermatPoint_lt_pi hs hij).ne⟩

/-! ### 6. Concrete Non-Vacuity Witnesses for Case (I) and Case (II) -/

private lemma norm_regularTetrahedron_vertex (i : Fin 4) :
    ‖EuclideanGeometry.regularTetrahedron.points i‖ = Real.sqrt 3 := by
  have hsq : ‖EuclideanGeometry.regularTetrahedron.points i‖ ^ 2 = Real.sqrt 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    fin_cases i <;> simp <;> norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- For `EuclideanGeometry.regularTetrahedron` on `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)`, the
Fermat point is the origin `0`. -/
theorem fermatPoint_regularTetrahedron :
    fermatPoint EuclideanGeometry.regularTetrahedron = 0 := by
  apply eq_fermatPoint_of_sum_unitDir_eq_zero
  · intro i h0
    have hn := norm_regularTetrahedron_vertex i
    rw [← h0, norm_zero] at hn
    have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
    linarith
  · have hsum_pts : ∑ i : Fin 4, EuclideanGeometry.regularTetrahedron.points i = 0 := by
      ext c
      rw [Fin.sum_univ_four]
      fin_cases c <;> simp
    have hu : ∀ i : Fin 4,
        unitDir 0 (EuclideanGeometry.regularTetrahedron.points i) =
          (Real.sqrt 3)⁻¹ • EuclideanGeometry.regularTetrahedron.points i := fun i ↦ by
      rw [unitDir_def, sub_zero, norm_regularTetrahedron_vertex i]
    simp_rw [hu, ← Finset.smul_sum, hsum_pts, smul_zero]

/-- `EuclideanGeometry.regularTetrahedron` lies in the Fermat--Torricelli Case (I). -/
theorem isFermatTorricelliCase_regularTetrahedron :
    IsFermatTorricelliCase EuclideanGeometry.regularTetrahedron := by
  rw [isFermatTorricelliCase_iff_forall_fermatPoint_ne_vertex, fermatPoint_regularTetrahedron]
  intro i h0
  have hn := norm_regularTetrahedron_vertex i
  rw [← h0, norm_zero] at hn
  have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
  linarith

/-- Vertices `(0,0,0), (4,0,1), (-2,3,1), (-2,-3,1)` of an obtuse Fermat--Cavallieri tetrahedron in
`ℝ³`. -/
noncomputable def obtuseCavallieriVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[4, 0, 1], !₂[-2, 3, 1], !₂[-2, -3, 1]]

/-- Definitional unfolding of `obtuseCavallieriVertices`. -/
theorem obtuseCavallieriVertices_def :
    obtuseCavallieriVertices =
      ![!₂[0, 0, 0], !₂[4, 0, 1], !₂[-2, 3, 1], !₂[-2, -3, 1]] :=
  rfl

@[simp, grind =]
theorem obtuseCavallieriVertices_zero : obtuseCavallieriVertices 0 = !₂[0, 0, 0] := rfl

@[simp, grind =]
theorem obtuseCavallieriVertices_one : obtuseCavallieriVertices 1 = !₂[4, 0, 1] := rfl

@[simp, grind =]
theorem obtuseCavallieriVertices_two : obtuseCavallieriVertices 2 = !₂[-2, 3, 1] := rfl

@[simp, grind =]
theorem obtuseCavallieriVertices_three : obtuseCavallieriVertices 3 = !₂[-2, -3, 1] := rfl

/-- The four vertices `obtuseCavallieriVertices` are affinely independent in `ℝ³`. -/
theorem affineIndependent_obtuseCavallieriVertices :
    AffineIndependent ℝ obtuseCavallieriVertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 4 // x ≠ 0}),
    g x • (obtuseCavallieriVertices x -ᵥ obtuseCavallieriVertices 0) = 0 at hg
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hg
  have hc0 : 4 * g ⟨1, by decide⟩ - 2 * g ⟨2, by decide⟩ - 2 * g ⟨3, by decide⟩ = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, obtuseCavallieriVertices_zero, obtuseCavallieriVertices_one,
      obtuseCavallieriVertices_two, obtuseCavallieriVertices_three, Matrix.cons_val_zero] at this
    linarith
  have hc1 : 3 * g ⟨2, by decide⟩ - 3 * g ⟨3, by decide⟩ = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, obtuseCavallieriVertices_zero, obtuseCavallieriVertices_one,
      obtuseCavallieriVertices_two, obtuseCavallieriVertices_three, Matrix.cons_val_one,
      Matrix.cons_val_zero] at this
    linarith
  have hc2 : g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, obtuseCavallieriVertices_zero, obtuseCavallieriVertices_one,
      obtuseCavallieriVertices_two, obtuseCavallieriVertices_three, Matrix.cons_val_two] at this
    change g ⟨1, _⟩ * (1 - 0) + (g ⟨2, _⟩ * (1 - 0) + g ⟨3, _⟩ * (1 - 0)) = 0 at this
    linarith
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · change g ⟨1, _⟩ = 0; linarith
  · change g ⟨2, _⟩ = 0; linarith
  · change g ⟨3, _⟩ = 0; linarith

/-- Concrete obtuse tetrahedron on `(0,0,0), (4,0,1), (-2,3,1), (-2,-3,1)` witnessing the
Fermat--Cavallieri Case (II) at vertex `0`. -/
noncomputable def obtuseCavallieriTetrahedron :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨obtuseCavallieriVertices, affineIndependent_obtuseCavallieriVertices⟩

/-- Definitional unfolding of `obtuseCavallieriTetrahedron`. -/
theorem obtuseCavallieriTetrahedron_def :
    obtuseCavallieriTetrahedron =
      ⟨obtuseCavallieriVertices, affineIndependent_obtuseCavallieriVertices⟩ :=
  rfl

@[simp, grind =]
theorem obtuseCavallieriTetrahedron_points :
    obtuseCavallieriTetrahedron.points = obtuseCavallieriVertices :=
  rfl

/-- Vertex `0` of `obtuseCavallieriTetrahedron` satisfies the Fermat--Cavallieri condition
`IsFermatCavallieriVertex obtuseCavallieriTetrahedron 0`. -/
theorem isFermatCavallieriVertex_obtuseCavallieriTetrahedron :
    IsFermatCavallieriVertex obtuseCavallieriTetrahedron 0 := by
  rw [isFermatCavallieriVertex_iff]
  have herase : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  rw [herase, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hn1 : ‖obtuseCavallieriTetrahedron.points 0 - obtuseCavallieriTetrahedron.points 1‖ =
      Real.sqrt 17 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp; norm_num
  have hn2 : ‖obtuseCavallieriTetrahedron.points 0 - obtuseCavallieriTetrahedron.points 2‖ =
      Real.sqrt 14 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp; norm_num
  have hn3 : ‖obtuseCavallieriTetrahedron.points 0 - obtuseCavallieriTetrahedron.points 3‖ =
      Real.sqrt 14 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp; norm_num
  have hu1 : unitDir (obtuseCavallieriTetrahedron.points 1)
      (obtuseCavallieriTetrahedron.points 0) =
      (Real.sqrt 17)⁻¹ • (!₂[0, 0, 0] - !₂[4, 0, 1]) := by rw [unitDir_def, hn1]; rfl
  have hu2 : unitDir (obtuseCavallieriTetrahedron.points 2)
      (obtuseCavallieriTetrahedron.points 0) =
      (Real.sqrt 14)⁻¹ • (!₂[0, 0, 0] - !₂[-2, 3, 1]) := by rw [unitDir_def, hn2]; rfl
  have hu3 : unitDir (obtuseCavallieriTetrahedron.points 3)
      (obtuseCavallieriTetrahedron.points 0) =
      (Real.sqrt 14)⁻¹ • (!₂[0, 0, 0] - !₂[-2, -3, 1]) := by rw [unitDir_def, hn3]; rfl
  rw [hu1, hu2, hu3]
  let v : EuclideanSpace ℝ (Fin 3) :=
    (Real.sqrt 17)⁻¹ • (!₂[0, 0, 0] - !₂[4, 0, 1]) +
      ((Real.sqrt 14)⁻¹ • (!₂[0, 0, 0] - !₂[-2, 3, 1]) +
        (Real.sqrt 14)⁻¹ • (!₂[0, 0, 0] - !₂[-2, -3, 1]))
  change ‖v‖ ≤ 1
  have hv0 : v 0 = -4 * (Real.sqrt 17)⁻¹ + 4 * (Real.sqrt 14)⁻¹ := by
    simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero]; ring
  have hv1 : v 1 = 0 := by
    simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hv2 : v 2 = -(Real.sqrt 17)⁻¹ - 2 * (Real.sqrt 14)⁻¹ := by
    simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hinv_gt : (Real.sqrt 17)⁻¹ < (Real.sqrt 14)⁻¹ :=
    inv_strictAnti₀ (by positivity) (Real.sqrt_lt_sqrt (by positivity) (by norm_num))
  have hv0_pos : 0 ≤ v 0 := by rw [hv0]; linarith
  have hi14 : (Real.sqrt 14)⁻¹ < 10 / 37 := by
    have h14 : (37 / 10 : ℝ) < Real.sqrt 14 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 37 / 10)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    simpa using inv_strictAnti₀ (by positivity) h14
  have hv0_le : v 0 ≤ 1 / 5 := by
    have hi17 : 10 / 42 < (Real.sqrt 17)⁻¹ := by
      have h17 : Real.sqrt 17 < (42 / 10 : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 42 / 10)]
        exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      simpa using inv_strictAnti₀ (by positivity) h17
    rw [hv0]; linarith
  have hv2_abs : |v 2| ≤ 4 / 5 := by
    have hi17 : (Real.sqrt 17)⁻¹ < 1 / 4 := by
      have h17 : (4 : ℝ) < Real.sqrt 17 := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      simpa using inv_strictAnti₀ (by positivity) h17
    have hi14_pos : 0 < (Real.sqrt 14)⁻¹ := by positivity
    have hi17_pos : 0 < (Real.sqrt 17)⁻¹ := by positivity
    rw [hv2, abs_le]; constructor <;> linarith
  have hsq_le : ‖v‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, hv1, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [abs_of_nonneg hv0_pos]
    have h0_sq : v 0 ^ 2 ≤ (1 / 5) ^ 2 := sq_le_sq' (by linarith) hv0_le
    have h2_sq : |v 2| ^ 2 ≤ (4 / 5) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (v 2)]) hv2_abs
    linarith
  nlinarith [norm_nonneg v]

/-- The Fermat point of `obtuseCavallieriTetrahedron` equals its obtuse vertex `0`. -/
theorem fermatPoint_obtuseCavallieriTetrahedron :
    fermatPoint obtuseCavallieriTetrahedron = obtuseCavallieriTetrahedron.points 0 :=
  (fermatPoint_eq_vertex_iff obtuseCavallieriTetrahedron 0).mpr
    isFermatCavallieriVertex_obtuseCavallieriTetrahedron

end Papers.arxiv_2307_00034

end
