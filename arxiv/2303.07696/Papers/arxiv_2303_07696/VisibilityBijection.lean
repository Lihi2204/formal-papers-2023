module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, "Convex Covering
   Using Collections of Convex Polygons and Set Cover", arXiv:2303.07696,
   https://arxiv.org/abs/2303.07696, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2023.67. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07696.Defs
public import Papers.arxiv_2303_07696.BronKerbosch

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Visibility-Graph Maximal Cliques and `S`-Maximal Convex Polygons (`arXiv:2303.07696`)

This module formalizes the geometric equivalence and counterexample from Section 2
(`main.tex`, line 146) and Section 5 (line 330):

* If a polygon `P` has **no holes** (`TauCeti.filledHull P = P`, in particular every
  `SimplePolygon`), then for every finite `S ⊆ P` there is an explicit bijection between the
  maximal cliques of `visibilityGraph P S` and the `S`-maximal convex polygons in `P`.
* Consequently, on a polygon without holes, enumerating `S`-maximal convex polygons via
  Listing 2 (`modifiedBronKerbosch`) produces the same polygons as applying `convexHull ℝ` to
  Listing 1 (`bronKerbosch`) on `visibilityGraph P S`.
* When `P` **has holes**, the bijection fails: we construct a concrete `PolygonWithHoles`
  `holeFramePolygon` (`[0, 10]² \ (4, 6)²`) and a 3-point set `S ⊆ P` whose visibility graph
  has a single maximal clique while `P` admits three distinct `S`-maximal convex polygons, so
  no bijection exists.

## Main definitions

* `Papers.arxiv_2303_07696.visibilityMaximalCliquesEquivSMaximal`: explicit equivalence
  between maximal cliques in `visibilityGraph P S` and `S`-maximal convex polygons in `P`
  whenever `TauCeti.filledHull P = P`.
* `Papers.arxiv_2303_07696.axisSquarePolygon`: simple 4-gon `[a, b] × [c, d]`.
* `Papers.arxiv_2303_07696.holeFramePolygon`: concrete polygon with one square hole
  `[0, 10]² \ (4, 6)²`.
* `Papers.arxiv_2303_07696.holeCounterexamplePoints`: 3-point visibility clique enclosing
  the hole of `holeFramePolygon`.

## Main results

* `Papers.arxiv_2303_07696.convexHull_triple_subset_filledHull_edges`: every triangle
  lies in `TauCeti.filledHull` of its three boundary edges.
* `Papers.arxiv_2303_07696.convexHull_subset_of_pairwise_segment_subset`: Carathéodory +
  filled-hull theorem showing pairwise visibility inside a hole-free `P` implies convex hull
  inclusion in `P`.
* `Papers.arxiv_2303_07696.SimplePolygon.visibilityMaximalCliquesEquivSMaximal`:
  specialization to any `SimplePolygon`.
* `Papers.arxiv_2303_07696.no_bijection_with_hole`: formal refutation of the bijection
  when `P` has holes (`IsEmpty` of the equivalence on `holeFramePolygon`).
-/

public section

namespace Papers.arxiv_2303_07696

open Bornology Set Topology

/-! ### Planar Triangles and `TauCeti.filledHull` -/

private lemma mem_convexHull_triple_iff_exists_weights
    {a b c x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        x = w₀ • a + w₁ • b + w₂ • c := by
  constructor
  · intro hx
    have hsub : convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {y | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          y = w₀ • a + w₁ • b + w₂ • c} := by
      refine convexHull_min ?_ ?_
      · intro y hy
        rcases mem_insert_iff.mp hy with rfl | hy
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · rcases mem_insert_iff.mp hy with rfl | hy
          · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
          · rw [mem_singleton_iff.mp hy]
            exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      · rintro y₁ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, rfl⟩
          y₂ ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, rfl⟩ s t hs ht hst
        refine ⟨s * u₀ + t * v₀, s * u₁ + t * v₁, s * u₂ + t * v₂,
          add_nonneg (mul_nonneg hs hu₀) (mul_nonneg ht hv₀),
          add_nonneg (mul_nonneg hs hu₁) (mul_nonneg ht hv₁),
          add_nonneg (mul_nonneg hs hu₂) (mul_nonneg ht hv₂),
          by nlinarith, ?_⟩
        apply plane_ext <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    exact hsub hx
  · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {a, b, c}
    have ha : a ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hb : b ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hc : c ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hconv := convex_convexHull ℝ S
    by_cases h12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hw₀1 : w₀ = 1 := by linarith
      simpa [hw₀1, hw₁0, hw₂0] using ha
    · have hpos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm h12)
      have hbc : (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c ∈ convexHull ℝ S :=
        hconv hb hc (div_nonneg hw₁ hpos.le) (div_nonneg hw₂ hpos.le) (by
          rw [← add_div, div_self hpos.ne'])
      have hcomb := hconv ha hbc hw₀ hpos.le (by linarith)
      convert hcomb using 1
      apply plane_ext <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp [hpos.ne'] <;> ring

private lemma mem_segment_of_collinear_weights {a b c x : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarDet (b - a) (c - a) = 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hx : x = w₀ • a + w₁ • b + w₂ • c) :
    x ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
  by_cases hba : b = a
  · right
    rw [segment_symm]
    refine ⟨w₀ + w₁, w₂, add_nonneg hw₀ hw₁, hw₂, by linarith, ?_⟩
    subst hba
    rw [hx]
    apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  · have hscale : ∃ t : ℝ, c - a = t • (b - a) := by
      have hne01 : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hba (plane_ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
      rcases hne01 with h0 | h1
      · refine ⟨(c 0 - a 0) / (b 0 - a 0), plane_ext ?_ ?_⟩
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [h0]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          have hdet' : (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0) := by
            rw [planarDet_eq] at hdet
            simp only [PiLp.sub_apply] at hdet
            linarith
          field_simp [h0]
          linarith
      · refine ⟨(c 1 - a 1) / (b 1 - a 1), plane_ext ?_ ?_⟩
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          have hdet' : (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0) := by
            rw [planarDet_eq] at hdet
            simp only [PiLp.sub_apply] at hdet
            linarith
          field_simp [h1]
          linarith
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [h1]
    rcases hscale with ⟨t, ht⟩
    have hc0 : c 0 = a 0 + t * (b 0 - a 0) := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ht
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    have hc1 : c 1 = a 1 + t * (b 1 - a 1) := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) ht
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    let s : ℝ := w₁ + w₂ * t
    have hw₀' : w₀ = 1 - w₁ - w₂ := by linarith
    have hx0 : x 0 = a 0 + s * (b 0 - a 0) := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      rw [this, hc0, hw₀']
      dsimp only [s]
      ring
    have hx1 : x 1 = a 1 + s * (b 1 - a 1) := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      rw [this, hc1, hw₀']
      dsimp only [s]
      ring
    by_cases ht0 : t ≤ 0
    · left; right
      have h1mt : 0 < 1 - t := by linarith
      have hs_lo : t ≤ s := by dsimp only [s]; nlinarith
      have hs_hi : s ≤ 1 := by dsimp only [s]; nlinarith
      refine ⟨(s - t) / (1 - t), (1 - s) / (1 - t),
        div_nonneg (sub_nonneg.mpr hs_lo) h1mt.le,
        div_nonneg (sub_nonneg.mpr hs_hi) h1mt.le,
        by field_simp [h1mt.ne']; ring, ?_⟩
      apply plane_ext
      · rw [hx0]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hc0]
        field_simp [h1mt.ne']; ring
      · rw [hx1]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hc1]
        field_simp [h1mt.ne']; ring
    · push Not at ht0
      by_cases ht1 : t ≤ 1
      · left; left
        have hs_lo : 0 ≤ s := by dsimp only [s]; nlinarith
        have hs_hi : s ≤ 1 := by dsimp only [s]; nlinarith
        refine ⟨1 - s, s, sub_nonneg.mpr hs_hi, hs_lo, by ring, ?_⟩
        apply plane_ext
        · rw [hx0]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        · rw [hx1]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · push Not at ht1
        right
        rw [segment_symm]
        have hs_lo : 0 ≤ s := by dsimp only [s]; nlinarith
        have hs_hi : s ≤ t := by dsimp only [s]; nlinarith
        refine ⟨(t - s) / t, s / t,
          div_nonneg (sub_nonneg.mpr hs_hi) ht0.le,
          div_nonneg hs_lo ht0.le,
          by field_simp [ht0.ne']; ring, ?_⟩
        apply plane_ext
        · rw [hx0]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hc0]
          field_simp [ht0.ne']; ring
        · rw [hx1]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hc1]
          field_simp [ht0.ne']; ring

private lemma mem_interior_convexHull_triple_of_pos_weights
    {a b c x : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarDet (b - a) (c - a) ≠ 0)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hx : x = w₀ • a + w₁ • b + w₂ • c) :
    x ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let D : ℝ := planarDet (b - a) (c - a)
  let u₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ planarDet (y - a) (c - a) / D
  let u₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ planarDet (b - a) (y - a) / D
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 - u₁ y - u₂ y
  have hu₁_cont : Continuous u₁ := by
    change Continuous fun y ↦ (planarDet (y - a) (c - a)) / D
    simp only [planarDet_eq, PiLp.sub_apply]
    have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
      PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
    exact ((((h0.sub continuous_const).mul continuous_const).sub
      ((h1.sub continuous_const).mul continuous_const))).div_const D
  have hu₂_cont : Continuous u₂ := by
    change Continuous fun y ↦ (planarDet (b - a) (y - a)) / D
    simp only [planarDet_eq, PiLp.sub_apply]
    have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
      PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
    exact (((continuous_const.mul (h1.sub continuous_const)).sub
      (continuous_const.mul (h0.sub continuous_const)))).div_const D
  have hu₀_cont : Continuous u₀ := (continuous_const.sub hu₁_cont).sub hu₂_cont
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | 0 < u₀ y} ∩ ({y | 0 < u₁ y} ∩ {y | 0 < u₂ y})
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hu₀_cont).inter
      ((isOpen_lt continuous_const hu₁_cont).inter (isOpen_lt continuous_const hu₂_cont))
  have hD : D ≠ 0 := hdet
  have hD_eq : D = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
    simp only [D, planarDet_eq, PiLp.sub_apply]
  have hcramer : ∀ y : EuclideanSpace ℝ (Fin 2), y = u₀ y • a + u₁ y • b + u₂ y • c := by
    intro y
    apply plane_ext <;>
      · simp only [u₀, u₁, u₂, planarDet_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        field_simp [hD]
        rw [hD_eq]
        ring
  have hx_u₁ : u₁ x = w₁ := by
    simp only [u₁, planarDet_eq, hx, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hw₀' : w₀ = 1 - w₁ - w₂ := by linarith
    rw [hw₀']
    field_simp [hD]
    rw [hD_eq]
    ring
  have hx_u₂ : u₂ x = w₂ := by
    simp only [u₂, planarDet_eq, hx, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hw₀' : w₀ = 1 - w₁ - w₂ := by linarith
    rw [hw₀']
    field_simp [hD]
    rw [hD_eq]
    ring
  have hx_u₀ : u₀ x = w₀ := by
    simp only [u₀, hx_u₁, hx_u₂]
    linarith
  have hxU : x ∈ U := ⟨by simpa [hx_u₀] using hw₀, by simpa [hx_u₁] using hw₁,
    by simpa [hx_u₂] using hw₂⟩
  have hU_sub : U ⊆ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro y ⟨hy₀, hy₁, hy₂⟩
    exact mem_convexHull_triple_iff_exists_weights.mpr
      ⟨u₀ y, u₁ y, u₂ y, hy₀.le, hy₁.le, hy₂.le, by dsimp only [u₀]; ring, hcramer y⟩
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, hxU⟩

/-- Every planar triangle `convexHull ℝ {a, b, c}` has its frontier contained in the union
of its three boundary edges. -/
theorem frontier_convexHull_triple_subset_edges (a b c : EuclideanSpace ℝ (Fin 2)) :
    frontier (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
      segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
  intro x hx
  have hclosed : IsClosed (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((toFinite ({a, b, c} : Set _)).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hxT : x ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [hclosed.closure_eq] using hx.1
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hx_eq⟩ :=
    mem_convexHull_triple_iff_exists_weights.mp hxT
  by_cases hdet : planarDet (b - a) (c - a) = 0
  · exact mem_segment_of_collinear_weights hdet hw₀ hw₁ hw₂ hsum hx_eq
  · rcases eq_or_lt_of_le hw₀ with rfl | hw₀_pos
    · left; right
      exact ⟨w₁, w₂, hw₁, hw₂, by linarith, by simpa using hx_eq.symm⟩
    · rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
      · right
        rw [segment_symm]
        exact ⟨w₀, w₂, hw₀, hw₂, by linarith, by simpa using hx_eq.symm⟩
      · rcases eq_or_lt_of_le hw₂ with rfl | hw₂_pos
        · left; left
          exact ⟨w₀, w₁, hw₀, hw₁, by linarith, by simpa using hx_eq.symm⟩
        · exact (hx.2 (mem_interior_convexHull_triple_of_pos_weights hdet
            hw₀_pos hw₁_pos hw₂_pos hsum hx_eq)).elim

/-- Every planar triangle lies inside `TauCeti.filledHull` of its three boundary edges. -/
theorem convexHull_triple_subset_filledHull_edges (a b c : EuclideanSpace ℝ (Fin 2)) :
    convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      TauCeti.filledHull (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) :=
  TauCeti.subset_filledHull_of_frontier_subset
    ((toFinite ({a, b, c} : Set _)).isCompact_convexHull (𝕜 := ℝ)).isBounded
    (frontier_convexHull_triple_subset_edges a b c)

/-! ### Carathéodory + Hole-Free Visibility Implies Convex Hull Inclusion -/

/-- **Pairwise visibility implies convex hull inclusion on hole-free planar regions**:
if `TauCeti.filledHull P = P` (in particular, if `P` is a simple polygon without holes) and
every pair of points in `K ⊆ P` sees each other inside `P`, then `convexHull ℝ K ⊆ P`. -/
theorem convexHull_subset_of_pairwise_segment_subset {P K : Set (EuclideanSpace ℝ (Fin 2))}
    (hnoholes : TauCeti.filledHull P = P) (hKP : K ⊆ P)
    (hvis : ∀ u ∈ K, ∀ v ∈ K, segment ℝ u v ⊆ P) :
    convexHull ℝ K ⊆ P := by
  intro x hx
  rw [convexHull_eq_union] at hx
  rcases mem_iUnion.mp hx with ⟨t, hx⟩
  rcases mem_iUnion.mp hx with ⟨htK, hx⟩
  rcases mem_iUnion.mp hx with ⟨htInd, hxt⟩
  have hcard : t.card ≤ 3 := by
    have hle1 : Fintype.card t ≤
        Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin 2)))) + 1 :=
      AffineIndependent.card_le_finrank_succ htInd
    have hle2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin 2)))) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.finrank_le _
    rw [Fintype.card_coe] at hle1
    rw [finrank_euclideanSpace_fin] at hle2
    omega
  interval_cases htc : t.card
  · have ht_empty : t = ∅ := Finset.card_eq_zero.mp htc
    subst ht_empty
    simp at hxt
  · rcases Finset.card_eq_one.mp htc with ⟨a, rfl⟩
    have haK : a ∈ K := htK (by simp)
    have hxa : x = a := by simpa using hxt
    exact hxa ▸ hKP haK
  · rcases Finset.card_eq_two.mp htc with ⟨a, b, _, rfl⟩
    have haK : a ∈ K := htK (by simp)
    have hbK : b ∈ K := htK (by simp)
    have hseg : convexHull ℝ (({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) =
        segment ℝ a b := by
      rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    rw [hseg] at hxt
    exact hvis a haK b hbK hxt
  · rcases Finset.card_eq_three.mp htc with ⟨a, b, c, _, _, _, rfl⟩
    have haK : a ∈ K := htK (by simp)
    have hbK : b ∈ K := htK (by simp)
    have hcK : c ∈ K := htK (by simp)
    have hcoe : (({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) = {a, b, c} := by
      simp
    rw [hcoe] at hxt
    have htri := convexHull_triple_subset_filledHull_edges a b c hxt
    have hedges : segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a ⊆ P :=
      union_subset (union_subset (hvis a haK b hbK) (hvis b hbK c hcK)) (hvis c hcK a haK)
    rw [← hnoholes]
    exact TauCeti.filledHull_mono hedges htri

/-! ### Bijection Theorem for Polygons Without Holes (`main.tex`, line 146) -/

/-- **Main Bijection Theorem (`main.tex`, Section 2, line 146)**:
if `P ⊆ ℝ²` has no holes (`TauCeti.filledHull P = P`) and `S ⊆ P` is finite, there is an
explicit bijection between maximal cliques of `visibilityGraph P S` and `S`-maximal convex
polygons in `P`. -/
noncomputable def visibilityMaximalCliquesEquivSMaximal
    (P : Set (EuclideanSpace ℝ (Fin 2))) (hnoholes : TauCeti.filledHull P = P)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hSP : (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P) :
    {K : Finset {p // p ∈ S} // Maximal (visibilityGraph P S).IsClique (K : Set _)} ≃
      {C : Set (EuclideanSpace ℝ (Fin 2)) //
        IsSMaximalConvexPolygon P (S : Set (EuclideanSpace ℝ (Fin 2))) C} := by
  classical
  let eSub : {K : Finset {p // p ∈ S} // Maximal (visibilityGraph P S).IsClique (K : Set _)} ≃
      {R : Finset (EuclideanSpace ℝ (Fin 2)) //
        Maximal (fun T : Finset (EuclideanSpace ℝ (Fin 2)) ↦
          T ⊆ S ∧ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P) R} :=
    { toFun := fun K ↦
        ⟨K.1.image Subtype.val, by
          have hR_sub : K.1.image Subtype.val ⊆ S := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
            exact u.2
          have hR_conv : convexHull ℝ ((K.1.image Subtype.val : Finset _) : Set _) ⊆ P := by
            refine convexHull_subset_of_pairwise_segment_subset hnoholes
              (Subset.trans (by exact_mod_cast hR_sub) hSP) ?_
            intro u hu v hv
            rcases Finset.mem_image.mp (by exact_mod_cast hu) with ⟨u', hu'K, rfl⟩
            rcases Finset.mem_image.mp (by exact_mod_cast hv) with ⟨v', hv'K, rfl⟩
            by_cases heq : u' = v'
            · subst heq
              simpa [segment_same] using hSP u'.2
            · exact (visibilityGraph_adj_iff.mp (K.2.1 hu'K hv'K heq)).2
          refine ⟨⟨hR_sub, hR_conv⟩, fun T ⟨hTS, hTP⟩ hsub x hxT ↦ ?_⟩
          let liftT : {p // p ∈ T} → {p // p ∈ S} := fun a ↦ ⟨a.1, hTS a.2⟩
          let T' : Finset {p // p ∈ S} := T.attach.image liftT
          have hT'_clique : (visibilityGraph P S).IsClique (T' : Set _) := by
            intro u hu v hv huv
            refine visibilityGraph_adj_iff.mpr ⟨huv, ?_⟩
            have huT : u.1 ∈ T := by
              rcases Finset.mem_image.mp (by exact_mod_cast hu) with ⟨a, _, ha⟩
              exact congrArg Subtype.val ha ▸ a.2
            have hvT : v.1 ∈ T := by
              rcases Finset.mem_image.mp (by exact_mod_cast hv) with ⟨a, _, ha⟩
              exact congrArg Subtype.val ha ▸ a.2
            have hseg_sub : segment ℝ u.1 v.1 ⊆ convexHull ℝ (T : Set _) := by
              rw [← convexHull_pair]
              exact convexHull_mono (pair_subset huT hvT)
            exact hseg_sub.trans hTP
          have hKT' : (K.1 : Set {p // p ∈ S}) ⊆ (T' : Set _) := by
            intro u huK
            have huT : u.1 ∈ T := hsub (Finset.mem_image_of_mem Subtype.val huK)
            exact_mod_cast Finset.mem_image.mpr
              ⟨(⟨u.1, huT⟩ : {p // p ∈ T}), Finset.mem_attach _ _, Subtype.ext rfl⟩
          have hback := K.2.2 hT'_clique hKT'
          have hxT' : (⟨x, hTS hxT⟩ : {p // p ∈ S}) ∈ (T' : Set _) := by
            exact_mod_cast Finset.mem_image.mpr
              ⟨(⟨x, hxT⟩ : {p // p ∈ T}), Finset.mem_attach _ _, rfl⟩
          have hxK : (⟨x, hTS hxT⟩ : {p // p ∈ S}) ∈ K.1 := by exact_mod_cast hback hxT'
          exact Finset.mem_image_of_mem Subtype.val hxK⟩
      invFun := fun R ↦
        let liftR : {p // p ∈ R.1} → {p // p ∈ S} := fun a ↦ ⟨a.1, R.2.1.1 a.2⟩
        let K_R : Finset {p // p ∈ S} := R.1.attach.image liftR
        ⟨K_R, by
          have hclique : (visibilityGraph P S).IsClique (K_R : Set {p // p ∈ S}) := by
            intro u hu v hv huv
            refine visibilityGraph_adj_iff.mpr ⟨huv, ?_⟩
            have huR : u.1 ∈ R.1 := by
              rcases Finset.mem_image.mp (by exact_mod_cast hu) with ⟨a, _, ha⟩
              exact congrArg Subtype.val ha ▸ a.2
            have hvR : v.1 ∈ R.1 := by
              rcases Finset.mem_image.mp (by exact_mod_cast hv) with ⟨a, _, ha⟩
              exact congrArg Subtype.val ha ▸ a.2
            have hseg_sub : segment ℝ u.1 v.1 ⊆ convexHull ℝ (R.1 : Set _) := by
              rw [← convexHull_pair]
              exact convexHull_mono (pair_subset huR hvR)
            exact hseg_sub.trans R.2.1.2
          refine ⟨hclique, fun T hT hsub u huT ↦ ?_⟩
          have hT_fin : T.Finite := Set.toFinite T
          let Tfin : Finset {p // p ∈ S} := hT_fin.toFinset
          let Tvals : Finset (EuclideanSpace ℝ (Fin 2)) := Tfin.image Subtype.val
          have hTvals_sub : Tvals ⊆ S := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            exact a.2
          have hTvals_conv : convexHull ℝ (Tvals : Set _) ⊆ P := by
            refine convexHull_subset_of_pairwise_segment_subset hnoholes
              (Subset.trans (by exact_mod_cast hTvals_sub) hSP) ?_
            intro x hx y hy
            rcases Finset.mem_image.mp (by exact_mod_cast hx) with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp (by exact_mod_cast hy) with ⟨b, hb, rfl⟩
            have haT : a ∈ T := hT_fin.mem_toFinset.mp ha
            have hbT : b ∈ T := hT_fin.mem_toFinset.mp hb
            by_cases hab : a = b
            · subst hab; simpa [segment_same] using hSP a.2
            · exact (visibilityGraph_adj_iff.mp (hT haT hbT hab)).2
          have hR_sub_Tvals : R.1 ⊆ Tvals := by
            intro x hxR
            have hx_mem : (⟨x, R.2.1.1 hxR⟩ : {p // p ∈ S}) ∈ T :=
              hsub (by
                exact_mod_cast (Finset.mem_image.mpr
                  ⟨(⟨x, hxR⟩ : {p // p ∈ R.1}), Finset.mem_attach _ _, rfl⟩ :
                    (⟨x, R.2.1.1 hxR⟩ : {p // p ∈ S}) ∈ K_R))
            exact Finset.mem_image.mpr ⟨⟨x, R.2.1.1 hxR⟩, hT_fin.mem_toFinset.mpr hx_mem, rfl⟩
          have hback := R.2.2 ⟨hTvals_sub, hTvals_conv⟩ hR_sub_Tvals
          have huR : u.1 ∈ R.1 := hback (Finset.mem_image.mpr ⟨u, hT_fin.mem_toFinset.mpr huT, rfl⟩)
          exact_mod_cast Finset.mem_image.mpr
            ⟨(⟨u.1, huR⟩ : {p // p ∈ R.1}), Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
      left_inv := fun K ↦ by
        apply Subtype.ext
        ext u
        simp only [Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨⟨x, hxImg⟩, hxu⟩
          rcases Finset.mem_image.mp hxImg with ⟨v, hvK, hvx⟩
          have : v = u := Subtype.ext (hvx.trans (congrArg Subtype.val hxu))
          exact this ▸ hvK
        · intro huK
          exact ⟨⟨u.1, Finset.mem_image_of_mem Subtype.val huK⟩, Subtype.ext rfl⟩
      right_inv := fun R ↦ by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨u, ⟨⟨y, hyR⟩, hyu⟩, rfl⟩
          exact congrArg Subtype.val hyu ▸ hyR
        · intro hxR
          exact ⟨⟨x, R.2.1.1 hxR⟩, ⟨⟨x, hxR⟩, rfl⟩, rfl⟩ }
  exact eSub.trans (maximalConvexSubsetEquivSMaximal P S)

/-- Forward map of `visibilityMaximalCliquesEquivSMaximal` evaluates to `convexHull ℝ`. -/
theorem visibilityMaximalCliquesEquivSMaximal_apply
    (P : Set (EuclideanSpace ℝ (Fin 2))) (hnoholes : TauCeti.filledHull P = P)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hSP : (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P)
    (K : {K : Finset {p // p ∈ S} // Maximal (visibilityGraph P S).IsClique (K : Set _)}) :
    (visibilityMaximalCliquesEquivSMaximal P hnoholes S hSP K).1 =
      convexHull ℝ ((K.1.image Subtype.val : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  change (maximalConvexSubsetEquivSMaximal P S _).1 = _
  exact maximalConvexSubsetEquivSMaximal_apply P S _

/-- Specialization of the visibility-clique bijection (`main.tex`, line 146) to any
`SimplePolygon`. -/
noncomputable def SimplePolygon.visibilityMaximalCliquesEquivSMaximal {n : ℕ}
    (P : SimplePolygon n) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hSP : (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P.region) :
    {K : Finset {p // p ∈ S} // Maximal (visibilityGraph P.region S).IsClique (K : Set _)} ≃
      {C : Set (EuclideanSpace ℝ (Fin 2)) //
        IsSMaximalConvexPolygon P.region (S : Set (EuclideanSpace ℝ (Fin 2))) C} :=
  Papers.arxiv_2303_07696.visibilityMaximalCliquesEquivSMaximal P.region P.filledHull_region S hSP

/-- **Algorithmic equivalence on hole-free polygons (`main.tex`, lines 146 and 330)**:
when `P` has no holes (`TauCeti.filledHull P = P`), applying `convexHull ℝ` to every maximal
clique output by Listing 1 (`bronKerbosch`) on `visibilityGraph P S` yields the exact same
set of polygons as Listing 2 (`modifiedBronKerbosch`). -/
theorem bronKerbosch_visibility_eq_modifiedBronKerbosch
    (P : Set (EuclideanSpace ℝ (Fin 2))) (hnoholes : TauCeti.filledHull P = P)
    {order : List (EuclideanSpace ℝ (Fin 2))} (hnodup : order.Nodup)
    (hsub : ∀ v ∈ order, v ∈ P)
    [DecidableRel (visibilityGraph P order.toFinset).Adj]
    {vOrder : List {p // p ∈ order.toFinset}}
    (hvNodup : vOrder.Nodup) (hvFull : vOrder.toFinset = Finset.univ)
    (C : Set (EuclideanSpace ℝ (Fin 2))) :
    C ∈ (bronKerbosch (visibilityGraph P order.toFinset) vOrder).map
        (fun K ↦ convexHull ℝ ((K.image Subtype.val : Finset _) : Set _)) ↔
      C ∈ modifiedBronKerbosch P order := by
  classical
  have hSP : (order.toFinset : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P := by
    intro x hx
    exact hsub x (List.mem_toFinset.mp hx)
  rw [mem_modifiedBronKerbosch_iff P hnodup hsub C, List.mem_map]
  let e := visibilityMaximalCliquesEquivSMaximal P hnoholes order.toFinset hSP
  constructor
  · rintro ⟨K, hKmem, rfl⟩
    have hKmax : Maximal (visibilityGraph P order.toFinset).IsClique (K : Set _) :=
      (mem_bronKerbosch_iff (visibilityGraph P order.toFinset) hvNodup hvFull K).mp hKmem
    have hval := visibilityMaximalCliquesEquivSMaximal_apply P hnoholes order.toFinset hSP
      ⟨K, hKmax⟩
    exact hval ▸ (e ⟨K, hKmax⟩).2
  · intro hC
    let K := (e.symm ⟨C, hC⟩).1
    have hKmax := (e.symm ⟨C, hC⟩).2
    refine ⟨K, (mem_bronKerbosch_iff (visibilityGraph P order.toFinset) hvNodup hvFull K).mpr hKmax,
      ?_⟩
    rw [← visibilityMaximalCliquesEquivSMaximal_apply P hnoholes order.toFinset hSP
      (e.symm ⟨C, hC⟩)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨C, hC⟩)

/-! ### Axis-Aligned Squares and the Hole Counterexample (`main.tex`, line 146) -/

private lemma affineIndependent_three_of_det_ne_zero {a b c : EuclideanSpace ℝ (Fin 2)}
    (hdet : planarDet (b - a) (c - a) ≠ 0) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hsum : g ⟨1, by decide⟩ • (b - a) + g ⟨2, by decide⟩ • (c - a) = 0 := by
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    simpa [vsub_eq_sub] using hg
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hsum
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    smul_eq_mul] at h0 h1
  rw [planarDet_eq] at hdet
  simp only [PiLp.sub_apply] at hdet
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    have hmul : g ⟨1, by decide⟩ *
        ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
      have hcomb := congrArg ((c 1 - a 1) * ·) h0
      have hcomb2 := congrArg ((c 0 - a 0) * ·) h1
      nlinarith
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    have hmul : g ⟨2, by decide⟩ *
        ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
      have hcomb := congrArg ((b 0 - a 0) * ·) h1
      have hcomb2 := congrArg ((b 1 - a 1) * ·) h0
      nlinarith
    exact (mul_eq_zero.mp hmul).resolve_right hdet
  rcases j with ⟨k, hk⟩
  fin_cases k
  · exact (hk rfl).elim
  · exact hg1
  · exact hg2

/-- The four counter-clockwise corners of the axis-aligned rectangle `[x₀, x₁] × [y₀, y₁]`. -/
private def rectVert (x₀ x₁ y₀ y₁ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => pt x₀ y₀
  | ⟨1, _⟩ => pt x₁ y₀
  | ⟨2, _⟩ => pt x₁ y₁
  | ⟨3, _⟩ => pt x₀ y₁

/-- The 4-vertex axis-aligned closed rectangle `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`)
as a `SimplePolygon 4`. -/
def axisRectPolygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) : SimplePolygon 4 where
  toPolygon := ⟨rectVert x₀ x₁ y₀ y₁⟩
  neZero := inferInstance
  hasNondegenerateVertices := by
    intro _ i
    have hprod : (x₁ - x₀) * (y₁ - y₀) ≠ 0 := mul_ne_zero (sub_pos.mpr hx).ne' (sub_pos.mpr hy).ne'
    rcases i with ⟨i, hi⟩
    interval_cases i
    · apply affineIndependent_three_of_det_ne_zero
      rw [show (⟨0, hi⟩ : Fin 4) + 1 = ⟨1, by decide⟩ by apply Fin.ext; simp,
        show (⟨0, hi⟩ : Fin 4) + 2 = ⟨2, by decide⟩ by apply Fin.ext; simp,
        planarDet_eq]
      dsimp only [rectVert, PiLp.sub_apply]
      simp only [pt_zero, pt_one]
      intro h0; apply hprod; linarith
    · apply affineIndependent_three_of_det_ne_zero
      rw [show (⟨1, hi⟩ : Fin 4) + 1 = ⟨2, by decide⟩ by apply Fin.ext; simp,
        show (⟨1, hi⟩ : Fin 4) + 2 = ⟨3, by decide⟩ by apply Fin.ext; simp,
        planarDet_eq]
      dsimp only [rectVert, PiLp.sub_apply]
      simp only [pt_zero, pt_one]
      intro h0; apply hprod; linarith
    · apply affineIndependent_three_of_det_ne_zero
      rw [show (⟨2, hi⟩ : Fin 4) + 1 = ⟨3, by decide⟩ by apply Fin.ext; simp,
        show (⟨2, hi⟩ : Fin 4) + 2 = ⟨0, by decide⟩ by apply Fin.ext; simp,
        planarDet_eq]
      dsimp only [rectVert, PiLp.sub_apply]
      simp only [pt_zero, pt_one]
      intro h0; apply hprod; linarith
    · apply affineIndependent_three_of_det_ne_zero
      rw [show (⟨3, hi⟩ : Fin 4) + 1 = ⟨0, by decide⟩ by apply Fin.ext; simp,
        show (⟨3, hi⟩ : Fin 4) + 2 = ⟨1, by decide⟩ by apply Fin.ext; simp,
        planarDet_eq]
      dsimp only [rectVert, PiLp.sub_apply]
      simp only [pt_zero, pt_one]
      intro h0; apply hprod; linarith
  vertices_injective := by
    intro i j hij
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      · dsimp only [rectVert] at h0 h1
        simp only [pt_zero, pt_one] at h0 h1
        first | rfl | linarith

/-- The boundary of `axisRectPolygon hx hy` consists of the points of `axisRect x₀ x₁ y₀ y₁`
where at least one coordinate hits a boundary value. -/
theorem axisRectPolygon_boundary {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (axisRectPolygon hx hy).boundary =
      {p ∈ axisRect x₀ x₁ y₀ y₁ | p 0 = x₀ ∨ p 0 = x₁ ∨ p 1 = y₀ ∨ p 1 = y₁} := by
  have hr0 : finRotate 4 ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
  have hr1 : finRotate 4 ⟨1, by decide⟩ = ⟨2, by decide⟩ := by decide
  have hr2 : finRotate 4 ⟨2, by decide⟩ = ⟨3, by decide⟩ := by decide
  have hr3 : finRotate 4 ⟨3, by decide⟩ = ⟨0, by decide⟩ := by decide
  ext p
  simp only [SimplePolygon.mem_boundary_iff, mem_ofPred_eq, mem_axisRect_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, hp⟩
    interval_cases i
    · have hp' : p ∈ segment ℝ (pt x₀ y₀) (pt x₁ y₀) := by
        simpa only [axisRectPolygon, hr0, rectVert] using hp
      rcases hp' with ⟨a, b, ha, hb, hab, hpeq⟩
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hpeq
      have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hpeq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at h0 h1
      have ha' : a = 1 - b := by linarith
      rw [ha'] at h0 h1
      exact ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inr (Or.inr (Or.inl (by linarith)))⟩
    · have hp' : p ∈ segment ℝ (pt x₁ y₀) (pt x₁ y₁) := by
        simpa only [axisRectPolygon, hr1, rectVert] using hp
      rcases hp' with ⟨a, b, ha, hb, hab, hpeq⟩
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hpeq
      have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hpeq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at h0 h1
      have ha' : a = 1 - b := by linarith
      rw [ha'] at h0 h1
      exact ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inr (Or.inl (by linarith))⟩
    · have hp' : p ∈ segment ℝ (pt x₁ y₁) (pt x₀ y₁) := by
        simpa only [axisRectPolygon, hr2, rectVert] using hp
      rcases hp' with ⟨a, b, ha, hb, hab, hpeq⟩
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hpeq
      have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hpeq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at h0 h1
      have ha' : a = 1 - b := by linarith
      rw [ha'] at h0 h1
      exact ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inr (Or.inr (Or.inr (by linarith)))⟩
    · have hp' : p ∈ segment ℝ (pt x₀ y₁) (pt x₀ y₀) := by
        simpa only [axisRectPolygon, hr3, rectVert] using hp
      rcases hp' with ⟨a, b, ha, hb, hab, hpeq⟩
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hpeq
      have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hpeq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at h0 h1
      have ha' : a = 1 - b := by linarith
      rw [ha'] at h0 h1
      exact ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        Or.inl (by linarith)⟩
  · rintro ⟨⟨hx0, hx1, hy0, hy1⟩, hside⟩
    rcases hside with hpx | hpx | hpy | hpy
    · refine ⟨⟨3, by decide⟩, (p 1 - y₀) / (y₁ - y₀), (y₁ - p 1) / (y₁ - y₀),
        div_nonneg (sub_nonneg.mpr hy0) (sub_pos.mpr hy).le,
        div_nonneg (sub_nonneg.mpr hy1) (sub_pos.mpr hy).le,
        by field_simp [(sub_pos.mpr hy).ne']; ring, ?_⟩
      apply plane_ext <;>
        · simp only [axisRectPolygon, hr3, rectVert, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, pt_zero, pt_one, hpx]
          field_simp [(sub_pos.mpr hy).ne']; ring
    · refine ⟨⟨1, by decide⟩, (y₁ - p 1) / (y₁ - y₀), (p 1 - y₀) / (y₁ - y₀),
        div_nonneg (sub_nonneg.mpr hy1) (sub_pos.mpr hy).le,
        div_nonneg (sub_nonneg.mpr hy0) (sub_pos.mpr hy).le,
        by field_simp [(sub_pos.mpr hy).ne']; ring, ?_⟩
      apply plane_ext <;>
        · simp only [axisRectPolygon, hr1, rectVert, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, pt_zero, pt_one, hpx]
          field_simp [(sub_pos.mpr hy).ne']; ring
    · refine ⟨⟨0, by decide⟩, (x₁ - p 0) / (x₁ - x₀), (p 0 - x₀) / (x₁ - x₀),
        div_nonneg (sub_nonneg.mpr hx1) (sub_pos.mpr hx).le,
        div_nonneg (sub_nonneg.mpr hx0) (sub_pos.mpr hx).le,
        by field_simp [(sub_pos.mpr hx).ne']; ring, ?_⟩
      apply plane_ext <;>
        · simp only [axisRectPolygon, hr0, rectVert, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, pt_zero, pt_one, hpy]
          field_simp [(sub_pos.mpr hx).ne']; ring
    · refine ⟨⟨2, by decide⟩, (p 0 - x₀) / (x₁ - x₀), (x₁ - p 0) / (x₁ - x₀),
        div_nonneg (sub_nonneg.mpr hx0) (sub_pos.mpr hx).le,
        div_nonneg (sub_nonneg.mpr hx1) (sub_pos.mpr hx).le,
        by field_simp [(sub_pos.mpr hx).ne']; ring, ?_⟩
      apply plane_ext <;>
        · simp only [axisRectPolygon, hr2, rectVert, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, pt_zero, pt_one, hpy]
          field_simp [(sub_pos.mpr hx).ne']; ring

/-- The filled region of `axisRectPolygon hx hy` equals the closed rectangle
`axisRect x₀ x₁ y₀ y₁`. -/
theorem axisRectPolygon_region {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (axisRectPolygon hx hy).region = axisRect x₀ x₁ y₀ y₁ := by
  have hclosed : IsClosed (axisRect x₀ x₁ y₀ y₁) :=
    (isConvexPolygon_axisRect hx.le hy.le).isClosed
  have hbdd : IsBounded (axisRect x₀ x₁ y₀ y₁) :=
    (isConvexPolygon_axisRect hx.le hy.le).isBounded
  have hfr : frontier (axisRect x₀ x₁ y₀ y₁) ⊆ (axisRectPolygon hx hy).boundary := by
    intro p hp
    rw [axisRectPolygon_boundary hx hy]
    have hpR : p ∈ axisRect x₀ x₁ y₀ y₁ := by simpa [hclosed.closure_eq] using hp.1
    refine ⟨hpR, ?_⟩
    by_contra hnot
    push Not at hnot
    rw [mem_axisRect_iff] at hpR
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) |
        x₀ < q 0 ∧ q 0 < x₁ ∧ y₀ < q 1 ∧ q 1 < y₁} := by
      have h0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
        PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
      have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
        PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
      have hset : {q : EuclideanSpace ℝ (Fin 2) |
            x₀ < q 0 ∧ q 0 < x₁ ∧ y₀ < q 1 ∧ q 1 < y₁} =
          {q | x₀ < q 0} ∩ ({q | q 0 < x₁} ∩ ({q | y₀ < q 1} ∩ {q | q 1 < y₁})) := by
        ext q; simp
      rw [hset]
      let cX₀ : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ x₀) := continuous_const
      let cX₁ : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ x₁) := continuous_const
      let cY₀ : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ y₀) := continuous_const
      let cY₁ : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ y₁) := continuous_const
      exact (isOpen_lt cX₀ h0).inter
        ((isOpen_lt h0 cX₁).inter ((isOpen_lt cY₀ h1).inter (isOpen_lt h1 cY₁)))
    have hp_int : p ∈ interior (axisRect x₀ x₁ y₀ y₁) :=
      mem_interior.mpr ⟨{q : EuclideanSpace ℝ (Fin 2) |
          x₀ < q 0 ∧ q 0 < x₁ ∧ y₀ < q 1 ∧ q 1 < y₁},
        fun q hq ↦ mem_axisRect_iff.mpr ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩, hopen,
        ⟨lt_of_le_of_ne hpR.1 (Ne.symm hnot.1), lt_of_le_of_ne hpR.2.1 hnot.2.1,
          lt_of_le_of_ne hpR.2.2.1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne hpR.2.2.2 hnot.2.2.2⟩⟩
    exact hp.2 hp_int
  refine Subset.antisymm ?_
    ((axisRectPolygon hx hy).region_eq_filledHull.symm ▸
      TauCeti.subset_filledHull_of_frontier_subset hbdd hfr)
  intro p hp
  by_contra hpR
  rw [SimplePolygon.mem_region_iff, TauCeti.mem_filledHull_iff] at hp
  have hray_unbdd : ∀ d : EuclideanSpace ℝ (Fin 2), d ≠ 0 →
      (∀ t : ℝ, 0 ≤ t → p + t • d ∉ (axisRectPolygon hx hy).boundary) → False := by
    intro d hd hray
    let R : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ ↦ p + t • d) '' Ici 0
    have hR_conn : IsPreconnected R :=
      isPreconnected_Ici.image _
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hR_sub : R ⊆ (axisRectPolygon hx hy).boundaryᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact hray t ht
    have hpR_mem : p ∈ R := ⟨0, le_rfl, by simp⟩
    have hR_comp : R ⊆ connectedComponentIn (axisRectPolygon hx hy).boundaryᶜ p :=
      hR_conn.subset_connectedComponentIn hpR_mem hR_sub
    have hR_bdd : IsBounded R := hp.subset hR_comp
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hR_bdd
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let t₀ : ℝ := (max C 0 + 1) / ‖d‖
    have ht₀ : 0 ≤ t₀ := div_nonneg (by linarith [le_max_right C 0]) hd_pos.le
    have hmem := hC ⟨t₀, ht₀, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht₀] at hmem
    have hcalc : t₀ * ‖d‖ = max C 0 + 1 := div_mul_cancel₀ _ hd_pos.ne'
    linarith [le_max_left C 0]
  rw [mem_axisRect_iff] at hpR
  push Not at hpR
  by_cases hlt0 : p 0 < x₀
  · exact hray_unbdd (pt (-1) 0) (fun h ↦ by
      have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; simp at this)
      fun t ht hmem ↦ by
        rw [axisRectPolygon_boundary hx hy] at hmem
        have h0 := (mem_axisRect_iff.mp hmem.1).1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero] at h0
        linarith
  · push Not at hlt0
    by_cases hgt0 : x₁ < p 0
    · exact hray_unbdd (pt 1 0) (fun h ↦ by
        have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; simp at this)
        fun t ht hmem ↦ by
          rw [axisRectPolygon_boundary hx hy] at hmem
          have h0 := (mem_axisRect_iff.mp hmem.1).2.1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero] at h0
          linarith
    · push Not at hgt0
      by_cases hlt1 : p 1 < y₀
      · exact hray_unbdd (pt 0 (-1)) (fun h ↦ by
          have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h; simp at this)
          fun t ht hmem ↦ by
            rw [axisRectPolygon_boundary hx hy] at hmem
            have h1 := (mem_axisRect_iff.mp hmem.1).2.2.1
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one] at h1
            linarith
      · push Not at hlt1
        have hgt1 : y₁ < p 1 := hpR hlt0 hgt0 hlt1
        exact hray_unbdd (pt 0 1) (fun h ↦ by
          have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h; simp at this)
          fun t ht hmem ↦ by
            rw [axisRectPolygon_boundary hx hy] at hmem
            have h1 := (mem_axisRect_iff.mp hmem.1).2.2.2
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one] at h1
            linarith

/-- The interior of `axisRect x₀ x₁ y₀ y₁` is the open rectangle `(x₀, x₁) × (y₀, y₁)`. -/
theorem interior_axisRect (x₀ x₁ y₀ y₁ : ℝ) :
    interior (axisRect x₀ x₁ y₀ y₁) =
      {p : EuclideanSpace ℝ (Fin 2) | x₀ < p 0 ∧ p 0 < x₁ ∧ y₀ < p 1 ∧ p 1 < y₁} := by
  refine Subset.antisymm ?_ ?_
  · intro p hp
    have hpR := interior_subset hp
    rw [mem_axisRect_iff] at hpR
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hstep : ∀ d : EuclideanSpace ℝ (Fin 2), ‖d‖ = 1 →
      p + (r / 2) • d ∈ axisRect x₀ x₁ y₀ y₁ := by
      intro d hd
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    have hnorm_e0 : ‖pt 1 0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    have hnorm_e1 : ‖pt 0 1‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    have hnorm_ne0 : ‖pt (-1) 0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    have hnorm_ne1 : ‖pt 0 (-1)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    have hL := (mem_axisRect_iff.mp (hstep (pt (-1) 0) hnorm_ne0)).1
    have hR := (mem_axisRect_iff.mp (hstep (pt 1 0) hnorm_e0)).2.1
    have hB := (mem_axisRect_iff.mp (hstep (pt 0 (-1)) hnorm_ne1)).2.2.1
    have hT := (mem_axisRect_iff.mp (hstep (pt 0 1) hnorm_e1)).2.2.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at hL hR hB hT
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro p hp
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) |
        x₀ < q 0 ∧ q 0 < x₁ ∧ y₀ < q 1 ∧ q 1 < y₁} := by
      have h0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
        PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
      have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
        PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
      have hset : {q : EuclideanSpace ℝ (Fin 2) |
            x₀ < q 0 ∧ q 0 < x₁ ∧ y₀ < q 1 ∧ q 1 < y₁} =
          {q | x₀ < q 0} ∩ ({q | q 0 < x₁} ∩ ({q | y₀ < q 1} ∩ {q | q 1 < y₁})) := by
        ext q; simp
      rw [hset]
      let cX₀ : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ x₀) := continuous_const
      let cX₁ : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ x₁) := continuous_const
      let cY₀ : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ y₀) := continuous_const
      let cY₁ : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ y₁) := continuous_const
      exact (isOpen_lt cX₀ h0).inter
        ((isOpen_lt h0 cX₁).inter ((isOpen_lt cY₀ h1).inter (isOpen_lt h1 cY₁)))
    exact mem_interior.mpr ⟨{q : EuclideanSpace ℝ (Fin 2) |
        x₀ < q 0 ∧ q 0 < x₁ ∧ y₀ < q 1 ∧ q 1 < y₁},
      fun q hq ↦ mem_axisRect_iff.mpr ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩, hopen, hp⟩

/-- Concrete polygon with one square hole (`[0, 10]² \ (4, 6)²`), with 8 vertices and
8 boundary edges. -/
def holeFramePolygon : PolygonWithHoles where
  outerCount := 4
  outer := axisRectPolygon (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 10)
  holeCount := 1
  holeSize := fun _ ↦ 4
  hole := fun _ ↦ axisRectPolygon (by norm_num : (4 : ℝ) < 6) (by norm_num : (4 : ℝ) < 6)
  hole_subset_outer := fun _ p hp ↦ by
    rw [axisRectPolygon_region] at hp ⊢
    rw [mem_axisRect_iff] at hp ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  holes_disjoint_interior := fun j₁ j₂ hne ↦ (hne (Subsingleton.elim j₁ j₂)).elim
  outer_boundary_disjoint_hole_interior := fun _ ↦ by
    rw [disjoint_left]
    intro p hpO hpH
    rw [axisRectPolygon_boundary] at hpO
    rw [axisRectPolygon_region, interior_axisRect] at hpH
    rcases hpO.2 with h | h | h | h <;> linarith [hpH.1, hpH.2.1, hpH.2.2.1, hpH.2.2.2]
  hole_boundary_disjoint_hole_interior := fun _ _ ↦ by
    rw [disjoint_left]
    intro p hpB hpI
    rw [axisRectPolygon_boundary] at hpB
    rw [axisRectPolygon_region, interior_axisRect] at hpI
    rcases hpB.2 with h | h | h | h <;> linarith [hpI.1, hpI.2.1, hpI.2.2.1, hpI.2.2.2]
  outer_hole_vertices_disjoint := fun _ ↦ by
    classical
    rw [Finset.disjoint_left]
    intro p hpO hpH
    rw [SimplePolygon.mem_vertexFinset_iff] at hpO hpH
    rcases hpO with ⟨⟨i, hi⟩, rfl⟩
    rcases hpH with ⟨⟨j, hj⟩, heq⟩
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
    interval_cases i <;> interval_cases j <;>
      · dsimp only [axisRectPolygon, rectVert] at h0
        simp only [pt_zero] at h0
        norm_num at h0
  hole_vertices_disjoint := fun j₁ j₂ hne ↦ (hne (Subsingleton.elim j₁ j₂)).elim

/-- `holeFramePolygon` has 1 hole. -/
theorem holeFramePolygon_holeCount : holeFramePolygon.holeCount = 1 := by
  rfl

/-- `holeFramePolygon` has 8 boundary edges (4 outer + 4 hole edges). -/
theorem holeFramePolygon_card_edgeIndex : Fintype.card holeFramePolygon.EdgeIndex = 8 := by
  rw [PolygonWithHoles.card_edgeIndex_eq]
  dsimp only [holeFramePolygon]
  decide

/-- Explicit point membership characterization for `holeFramePolygon.region`. -/
theorem mem_holeFramePolygon_region_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ holeFramePolygon.region ↔
      (0 ≤ p 0 ∧ p 0 ≤ 10 ∧ 0 ≤ p 1 ∧ p 1 ≤ 10) ∧
      ¬ (4 < p 0 ∧ p 0 < 6 ∧ 4 < p 1 ∧ p 1 < 6) := by
  rw [PolygonWithHoles.mem_region_iff]
  simp only [holeFramePolygon, axisRectPolygon_region, mem_axisRect_iff, forall_const]
  rw [interior_axisRect]
  rfl

/-- Three points inside `holeFramePolygon.region` whose pairwise segments avoid the hole
`(4, 6)²` while their convex hull contains the center `(5, 5)` of the hole. -/
noncomputable def holeCounterexamplePoints : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {pt 1 1, pt 9 1, pt 5 9}

/-- All three counterexample points lie inside `holeFramePolygon.region`. -/
theorem holeCounterexamplePoints_subset :
    (holeCounterexamplePoints : Set (EuclideanSpace ℝ (Fin 2))) ⊆ holeFramePolygon.region := by
  classical
  intro p hp
  simp only [holeCounterexamplePoints, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
    mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;>
    · rw [mem_holeFramePolygon_region_iff]
      norm_num

private lemma hole_seg_ab : segment ℝ (pt 1 1) (pt 9 1) ⊆ holeFramePolygon.region := by
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  rw [mem_holeFramePolygon_region_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
  refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, fun h ↦ by linarith⟩

private lemma hole_seg_ac : segment ℝ (pt 1 1) (pt 5 9) ⊆ holeFramePolygon.region := by
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  rw [mem_holeFramePolygon_region_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
  refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, fun h ↦ ?_⟩
  linarith

private lemma hole_seg_bc : segment ℝ (pt 9 1) (pt 5 9) ⊆ holeFramePolygon.region := by
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  rw [mem_holeFramePolygon_region_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
  refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, fun h ↦ ?_⟩
  linarith

/-- The center `(5, 5)` of the hole lies in `convexHull ℝ holeCounterexamplePoints` but
not in `holeFramePolygon.region`. -/
theorem not_convexHull_holeCounterexamplePoints_subset :
    ¬ convexHull ℝ (holeCounterexamplePoints : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        holeFramePolygon.region := by
  classical
  intro hsub
  have h55_conv : pt 5 5 ∈ convexHull ℝ (holeCounterexamplePoints : Set _) := by
    have hcoe : (holeCounterexamplePoints : Set (EuclideanSpace ℝ (Fin 2))) =
        {pt 1 1, pt 9 1, pt 5 9} := by
      simp [holeCounterexamplePoints]
    rw [hcoe, mem_convexHull_triple_iff_exists_weights]
    refine ⟨1 / 4, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    apply plane_ext <;> simp [PiLp.add_apply, PiLp.smul_apply] <;> norm_num
  have h55_reg := hsub h55_conv
  rw [mem_holeFramePolygon_region_iff] at h55_reg
  exact h55_reg.2 (by norm_num)

/-- **Refutation of the visibility-clique bijection when `P` has holes (`main.tex`, line 146)**:
on `holeFramePolygon` (`[0, 10]² \ (4, 6)²`) with `S = {(1, 1), (9, 1), (5, 9)}`, the
visibility graph is a complete triangle (1 maximal clique) while there are 3 distinct
`S`-maximal convex polygons (the 3 sides of the triangle), so no bijection exists. -/
theorem no_bijection_with_hole :
    IsEmpty
      ({K : Finset {p // p ∈ holeCounterexamplePoints} //
          Maximal (visibilityGraph holeFramePolygon.region holeCounterexamplePoints).IsClique
            (K : Set _)} ≃
        {C : Set (EuclideanSpace ℝ (Fin 2)) //
          IsSMaximalConvexPolygon holeFramePolygon.region
            (holeCounterexamplePoints : Set (EuclideanSpace ℝ (Fin 2))) C}) := by
  classical
  let P := holeFramePolygon.region
  let S := holeCounterexamplePoints
  let G := visibilityGraph P S
  -- Step 1: Every two distinct points in S are adjacent in G, so Finset.univ is the unique
  -- maximal clique.
  have hG_complete : G.IsClique (Set.univ : Set {p // p ∈ S}) := by
    intro u _ v _ huv
    refine visibilityGraph_adj_iff.mpr ⟨huv, ?_⟩
    have hu : u.1 ∈ ({pt 1 1, pt 9 1, pt 5 9} : Set _) := by
      simpa [S, holeCounterexamplePoints] using u.2
    have hv : v.1 ∈ ({pt 1 1, pt 9 1, pt 5 9} : Set _) := by
      simpa [S, holeCounterexamplePoints] using v.2
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    · exact (huv (Subtype.ext (hu.trans hv.symm))).elim
    · rw [hu, hv]; exact hole_seg_ab
    · rw [hu, hv]; exact hole_seg_ac
    · rw [hu, hv, segment_symm]; exact hole_seg_ab
    · exact (huv (Subtype.ext (hu.trans hv.symm))).elim
    · rw [hu, hv]; exact hole_seg_bc
    · rw [hu, hv, segment_symm]; exact hole_seg_ac
    · rw [hu, hv, segment_symm]; exact hole_seg_bc
    · exact (huv (Subtype.ext (hu.trans hv.symm))).elim
  have hsubsing : Subsingleton {K : Finset {p // p ∈ S} // Maximal G.IsClique (K : Set _)} := by
    refine ⟨fun K₁ K₂ ↦ Subtype.ext ?_⟩
    have hEqUniv : ∀ K : Finset {p // p ∈ S}, Maximal G.IsClique (K : Set _) → K = Finset.univ := by
      intro K hK
      ext u
      simp only [Finset.mem_univ, iff_true]
      exact_mod_cast hK.2 hG_complete (subset_univ _) (mem_univ u)
    rw [hEqUniv K₁.1 K₁.2, hEqUniv K₂.1 K₂.2]
  -- Step 2: The two distinct edges [pt 1 1, pt 9 1] and [pt 1 1, pt 5 9] are both S-maximal.
  have hS_max_ab : IsSMaximalConvexPolygon P (S : Set _) (segment ℝ (pt 1 1) (pt 9 1)) := by
    rw [isSMaximalConvexPolygon_iff]
    refine ⟨⟨{pt 1 1, pt 9 1}, ?_, by rw [Finset.coe_insert, Finset.coe_singleton,
        convexHull_pair]⟩, hole_seg_ab, ?_⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [S, holeCounterexamplePoints]
    · intro s hs hins
      simp only [S, holeCounterexamplePoints, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
      · exfalso
        apply not_convexHull_holeCounterexamplePoints_subset
        refine Subset.trans ?_ hins
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro x hx
        simp only [holeCounterexamplePoints, Finset.coe_insert, Finset.coe_singleton,
          mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (mem_insert_of_mem _ (left_mem_segment ℝ _ _))
        · exact subset_convexHull ℝ _ (mem_insert_of_mem _ (right_mem_segment ℝ _ _))
        · exact subset_convexHull ℝ _ (mem_insert _ _)
  have hS_max_ac : IsSMaximalConvexPolygon P (S : Set _) (segment ℝ (pt 1 1) (pt 5 9)) := by
    rw [isSMaximalConvexPolygon_iff]
    refine ⟨⟨{pt 1 1, pt 5 9}, ?_, by rw [Finset.coe_insert, Finset.coe_singleton,
        convexHull_pair]⟩, hole_seg_ac, ?_⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [S, holeCounterexamplePoints]
    · intro s hs hins
      simp only [S, holeCounterexamplePoints, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exfalso
        apply not_convexHull_holeCounterexamplePoints_subset
        refine Subset.trans ?_ hins
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro x hx
        simp only [holeCounterexamplePoints, Finset.coe_insert, Finset.coe_singleton,
          mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact subset_convexHull ℝ _ (mem_insert_of_mem _ (left_mem_segment ℝ _ _))
        · exact subset_convexHull ℝ _ (mem_insert _ _)
        · exact subset_convexHull ℝ _ (mem_insert_of_mem _ (right_mem_segment ℝ _ _))
      · exact right_mem_segment ℝ _ _
  have hne_segs : segment ℝ (pt 1 1) (pt 9 1) ≠ segment ℝ (pt 1 1) (pt 5 9) := by
    intro heq
    have h91 : pt 9 1 ∈ segment ℝ (pt 1 1) (pt 5 9) := heq ▸ right_mem_segment ℝ (pt 1 1) (pt 9 1)
    rcases h91 with ⟨a, b, ha, hb, hab, hpeq⟩
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hpeq
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hpeq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] at h0 h1
    linarith
  refine ⟨fun e ↦ ?_⟩
  have hsub_rhs : Subsingleton {C : Set (EuclideanSpace ℝ (Fin 2)) //
      IsSMaximalConvexPolygon P (S : Set _) C} := e.symm.injective.subsingleton
  have heq := @Subsingleton.elim _ hsub_rhs
    ⟨segment ℝ (pt 1 1) (pt 9 1), hS_max_ab⟩ ⟨segment ℝ (pt 1 1) (pt 5 9), hS_max_ac⟩
  exact hne_segs (congrArg Subtype.val heq)

end Papers.arxiv_2303_07696

end
