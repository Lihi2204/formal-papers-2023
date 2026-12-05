module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry

import Mathlib.Analysis.Complex.Arg
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Crossing-Free Straight-Line Graphs and Empty-Triangle Triangulations

Establishes the structural theory of maximal crossing-free straight-line graphs on a planar
point set `P` enclosed inside a positively oriented outer triangle `(A, B, C)`:

* Any crossing-free straight-line graph on `P` extends to a maximal crossing-free graph `E`
  on `V = P ∪ {A, B, C}` containing the outer boundary edges `AB, BC, CA`.
* On the left side of every directed edge `(u, v)` of `E` that has at least one vertex of `V`
  strictly to its left, there exists a unique empty triangle `{u, v, w}` of `E`.
* The empty triangles of `E` have pairwise disjoint interiors and tile `convexHull ℝ {A, B, C}`.
* By summing interior triangle angles (`Complex.arg`), `|emptyTriangles E| = 2 * P.card + 1`
  and `|E| = 3 * P.card + 3`.

## Main definitions

* `IsCrossingFreeGraph`: predicate for a crossing-free straight-line graph on a finite point set.
* `crossingFreeGraphs`: the `Finset` of all crossing-free straight-line graphs on `P`.
* `IsMaxCF` / `maxCrossingFreeGraphs`: maximal crossing-free straight-line graphs inside `Δ(A,B,C)`.
* `IsEmptyTriangle` / `emptyTriangles`: empty triangular faces of a maximal crossing-free graph.

## Main results

* `exists_enclosingTriangle`: encloses any finite planar point set `P` strictly inside a triangle.
* `exists_superset_isMaxCF`: extends any crossing-free graph on `P` to a maximal one in `Δ(A,B,C)`.
* `exists_unique_emptyTriangle_on_left_of_edge`: unique empty triangle on the left of each edge.
* `emptyTriangles_disjoint_interior` and `union_emptyTriangles_eq_convexHull`.
* `card_emptyTriangles_eq` and `card_edges_isMaxCF_eq`: Euler face and edge counts.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- All unordered pairs of distinct points in a finite planar point set `V`. -/
noncomputable def allPairs (V : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  V.offDiag.image (fun p ↦ s(p.1, p.2))

/-- Membership characterization for `allPairs V`. -/
theorem mem_allPairs_iff {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} :
    s(u, v) ∈ allPairs V ↔ u ∈ V ∧ v ∈ V ∧ u ≠ v := by
  classical
  simp only [allPairs, Finset.mem_image, Finset.mem_offDiag, Sym2.eq, Sym2.rel_iff',
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- A crossing-free straight-line graph `E` on a finite planar point set `V`:
every edge connects two distinct points of `V`, its open segment avoids all points of `V`,
and any two distinct edges are non-crossing (`SegmentsNoncrossing`). -/
def IsCrossingFreeGraph (V : Finset (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  E ⊆ allPairs V ∧
  (∀ u v, s(u, v) ∈ E → Disjoint (openSegment ℝ u v) (V : Set (EuclideanSpace ℝ (Fin 2)))) ∧
  (∀ u₁ v₁ u₂ v₂, s(u₁, v₁) ∈ E → s(u₂, v₂) ∈ E → s(u₁, v₁) ≠ s(u₂, v₂) →
    SegmentsNoncrossing u₁ v₁ u₂ v₂)

/-- Characterization of `IsCrossingFreeGraph`. -/
theorem isCrossingFreeGraph_iff {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} :
    IsCrossingFreeGraph V E ↔
      E ⊆ allPairs V ∧
      (∀ u v, s(u, v) ∈ E → Disjoint (openSegment ℝ u v) (V : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ u₁ v₁ u₂ v₂, s(u₁, v₁) ∈ E → s(u₂, v₂) ∈ E → s(u₁, v₁) ≠ s(u₂, v₂) →
        SegmentsNoncrossing u₁ v₁ u₂ v₂) :=
  Iff.rfl

/-- The finite set of all crossing-free straight-line graphs on `P`. -/
noncomputable def crossingFreeGraphs (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  exact (allPairs P).powerset.filter (IsCrossingFreeGraph P)

/-- Membership in `crossingFreeGraphs P`. -/
theorem mem_crossingFreeGraphs_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} :
    E ∈ crossingFreeGraphs P ↔ IsCrossingFreeGraph P E := by
  classical
  simp only [crossingFreeGraphs, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Vertex set `P ∪ {A, B, C}` for a point set `P` enclosed in triangle `(A, B, C)`. -/
noncomputable def enclosedVerts (A B C : EuclideanSpace ℝ (Fin 2))
    (P : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  insert A (insert B (insert C P))

/-- Membership characterization for `enclosedVerts A B C P`. -/
theorem mem_enclosedVerts_iff {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ enclosedVerts A B C P ↔ x = A ∨ x = B ∨ x = C ∨ x ∈ P := by
  classical
  simp [enclosedVerts]

/-- Maximal crossing-free straight-line graph on `V = P ∪ {A, B, C}` containing the outer
triangle edges `AB, BC, CA`. -/
def IsMaxCF (A B C : EuclideanSpace ℝ (Fin 2))
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  IsCrossingFreeGraph (enclosedVerts A B C P) E ∧
  s(A, B) ∈ E ∧ s(B, C) ∈ E ∧ s(C, A) ∈ E ∧
  ∀ u v, u ∈ enclosedVerts A B C P → v ∈ enclosedVerts A B C P → u ≠ v →
    Disjoint (openSegment ℝ u v) (enclosedVerts A B C P : Set (EuclideanSpace ℝ (Fin 2))) →
    (∀ x y, s(x, y) ∈ E → s(u, v) ≠ s(x, y) → SegmentsNoncrossing u v x y) →
    s(u, v) ∈ E

/-- Characterization of `IsMaxCF`. -/
theorem isMaxCF_iff {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} :
    IsMaxCF A B C P E ↔
      IsCrossingFreeGraph (enclosedVerts A B C P) E ∧
      s(A, B) ∈ E ∧ s(B, C) ∈ E ∧ s(C, A) ∈ E ∧
      ∀ u v, u ∈ enclosedVerts A B C P → v ∈ enclosedVerts A B C P → u ≠ v →
        Disjoint (openSegment ℝ u v) (enclosedVerts A B C P : Set (EuclideanSpace ℝ (Fin 2))) →
        (∀ x y, s(x, y) ∈ E → s(u, v) ≠ s(x, y) → SegmentsNoncrossing u v x y) →
        s(u, v) ∈ E :=
  Iff.rfl

/-- The finite set of all maximal crossing-free straight-line graphs on `P ∪ {A, B, C}`. -/
noncomputable def maxCrossingFreeGraphs (A B C : EuclideanSpace ℝ (Fin 2))
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  exact (allPairs (enclosedVerts A B C P)).powerset.filter (IsMaxCF A B C P)

/-- Membership in `maxCrossingFreeGraphs A B C P`. -/
theorem mem_maxCrossingFreeGraphs_iff {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} :
    E ∈ maxCrossingFreeGraphs A B C P ↔ IsMaxCF A B C P E := by
  classical
  simp only [maxCrossingFreeGraphs, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

/-- Every finite planar point set `P` can be enclosed strictly in the interior of a positively
oriented triangle `(A, B, C)`. -/
theorem exists_enclosingTriangle (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ A B C : EuclideanSpace ℝ (Fin 2),
      0 < orient2D A B C ∧
      ∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let M : ℝ := 1 + ∑ p ∈ P, (|p 0| + |p 1| + 1)
  have hM : 1 ≤ M := by
    have hnn : 0 ≤ ∑ p ∈ P, (|p 0| + |p 1| + 1) :=
      Finset.sum_nonneg fun p _ ↦ by positivity
    linarith
  let A : EuclideanSpace ℝ (Fin 2) := !₂[-2 * M, -M]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[2 * M, -M]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 3 * M]
  have hABC : 0 < orient2D A B C := by
    rw [orient2D_eq]; simp [A, B, C]; nlinarith
  refine ⟨A, B, C, hABC, fun p hp ↦ ?_⟩
  have hle : |p 0| + |p 1| + 1 ≤ ∑ q ∈ P, (|q 0| + |q 1| + 1) :=
    Finset.single_le_sum (f := fun q : EuclideanSpace ℝ (Fin 2) ↦ |q 0| + |q 1| + 1)
      (fun q _ ↦ by positivity) hp
  have hp0 : |p 0| < M := by linarith [abs_nonneg (p 1)]
  have hp1 : |p 1| < M := by linarith [abs_nonneg (p 0)]
  have hsum : |p 0| + |p 1| < M := by linarith
  have habs0 := abs_lt.mp hp0
  have habs1 := abs_lt.mp hp1
  rw [mem_interior_convexHull_triple_iff hABC.ne']
  have h1 : 0 < orient2D B C p := by
    rw [orient2D_eq]; simp only [B, C, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : 2 * p 0 + p 1 < 3 * M := by linarith [habs0.2, habs1.2]
    nlinarith
  have h2 : 0 < orient2D C A p := by
    rw [orient2D_eq]; simp only [C, A, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : -2 * p 0 + p 1 < 3 * M := by linarith [habs0.1, habs1.2]
    nlinarith
  have h3 : 0 < orient2D A B p := by
    rw [orient2D_eq]; simp only [A, B, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [habs1.1]
  have hBC_pos : 0 < orient2D B C A := by rwa [orient2D_cyclic]
  have hCA_pos : 0 < orient2D C A B := by rwa [orient2D_cyclic, orient2D_cyclic]
  refine ⟨?_, ?_, ?_⟩
  · rw [baryWeight_eq, ← orient2D_eq]; exact div_pos h1 hABC
  · rw [baryWeight_eq, ← orient2D_eq]; exact div_pos h2 hBC_pos
  · rw [baryWeight_eq, ← orient2D_eq]; exact div_pos h3 hCA_pos

/-- Helper: every point of `P ∪ {A, B, C}` lies in `convexHull ℝ {A, B, C}`, and `A, B, C ∉ P`. -/
private theorem enclosedVerts_props {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hABC : 0 < orient2D A B C)
    (hP : ∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))) :
    A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ A ∉ P ∧ B ∉ P ∧ C ∉ P ∧
    (enclosedVerts A B C P : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hAB : A ≠ B := fun h ↦ by rw [h, orient2D_self_left] at hABC; exact lt_irrefl 0 hABC
  have hBC : B ≠ C := fun h ↦ by rw [h, orient2D_self_right] at hABC; exact lt_irrefl 0 hABC
  have hCA : C ≠ A := fun h ↦ by rw [h, orient2D_self_outer] at hABC; exact lt_irrefl 0 hABC
  have hA_not : A ∉ P := fun hA ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP A hA)
    rw [baryWeight_third] at this; exact lt_irrefl 0 this.2.1
  have hB_not : B ∉ P := fun hB ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP B hB)
    rw [baryWeight_second] at this; exact lt_irrefl 0 this.1
  have hC_not : C ∉ P := fun hC ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP C hC)
    rw [baryWeight_third] at this; exact lt_irrefl 0 this.1
  refine ⟨hAB, hBC, hCA, hA_not, hB_not, hC_not, fun x hx ↦ ?_⟩
  rcases mem_enclosedVerts_iff.mp (Finset.mem_coe.mp hx) with rfl | rfl | rfl | hp
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact interior_subset (hP x hp)

/-- Every crossing-free straight-line graph on `P` extends to a maximal crossing-free graph on
`P ∪ {A, B, C}` containing the outer edges `AB, BC, CA`. -/
theorem exists_superset_isMaxCF {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hABC : 0 < orient2D A B C)
    (hP : ∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} (hE : IsCrossingFreeGraph P E) :
    ∃ E_max : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))),
      E ⊆ E_max ∧ IsMaxCF A B C P E_max := by
  classical
  obtain ⟨hAB, hBC, hCA, hA_not, hB_not, hC_not, _⟩ := enclosedVerts_props hABC hP
  let V := enclosedVerts A B C P
  let E₀ : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
    insert s(A, B) (insert s(B, C) (insert s(C, A) E))
  have hE_sub : E ⊆ E₀ := fun e he ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem he))
  have hP_sub_V : ∀ p ∈ P, p ∈ V := fun p hp ↦
    mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inr hp)))
  have hopen_side_disj : ∀ (X Y Z : EuclideanSpace ℝ (Fin 2)),
      orient2D X Y Z ≠ 0 → ({X, Y, Z} : Set _) = {A, B, C} →
      Disjoint (openSegment ℝ X Y) (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro X Y Z hXYZ hset
    rw [Set.disjoint_left]
    intro q hq hqV
    have hq_bwZ : baryWeight Z X Y q = 0 := by
      rw [openSegment_eq_image_lineMap] at hq; rcases hq with ⟨t, _, rfl⟩
      rw [baryWeight_lineMap, baryWeight_second, baryWeight_third]; ring
    have hXY : X ≠ Y := fun h ↦ hXYZ (by rw [h, orient2D_self_left])
    have hXZ : X ≠ Z := fun h ↦ hXYZ (by rw [h, orient2D_self_outer])
    have hYZ : Y ≠ Z := fun h ↦ hXYZ (by rw [h, orient2D_self_right])
    have hq_ne_X : q ≠ X := left_notMem_openSegment_of_ne hXY |> fun h h' ↦ h (h' ▸ hq)
    have hq_ne_Y : q ≠ Y := right_notMem_openSegment_of_ne hXY |> fun h h' ↦ h (h' ▸ hq)
    have hq_ne_Z : q ≠ Z := fun h ↦ by
      rw [h, baryWeight_self (by rw [orient2D_cyclic, orient2D_cyclic]; exact hXYZ)] at hq_bwZ
      norm_num at hq_bwZ
    rcases mem_enclosedVerts_iff.mp (Finset.mem_coe.mp hqV) with rfl | rfl | rfl | hp
    · have : q ∈ ({X, Y, Z} : Set _) := hset.symm ▸ by simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with rfl | rfl | rfl <;> contradiction
    · have : q ∈ ({X, Y, Z} : Set _) := hset.symm ▸ by simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with rfl | rfl | rfl <;> contradiction
    · have : q ∈ ({X, Y, Z} : Set _) := hset.symm ▸ by simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with rfl | rfl | rfl <;> contradiction
    · have hq_int := hP q hp
      rw [← hset, mem_interior_convexHull_triple_iff hXYZ] at hq_int
      linarith [hq_int.2.2]
  have hseg_P_int : ∀ u v, s(u, v) ∈ E →
      segment ℝ u v ⊆ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro u v huv
    have hmem := mem_allPairs_iff.mp (hE.1 huv)
    exact (convex_convexHull ℝ _).interior.segment_subset (hP u hmem.1) (hP v hmem.2.1)
  have hE₀_cf : IsCrossingFreeGraph V E₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact mem_allPairs_iff.mpr ⟨mem_enclosedVerts_iff.mpr (Or.inl rfl),
          mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl)), hAB⟩
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact mem_allPairs_iff.mpr ⟨mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl)),
            mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), hBC⟩
        · rcases Finset.mem_insert.mp he with rfl | he
          · exact mem_allPairs_iff.mpr ⟨mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl))),
              mem_enclosedVerts_iff.mpr (Or.inl rfl), hCA⟩
          · induction e using Sym2.ind with
            | _ u v =>
              have h := mem_allPairs_iff.mp (hE.1 he)
              exact mem_allPairs_iff.mpr ⟨hP_sub_V u h.1, hP_sub_V v h.2.1, h.2.2⟩
    · intro u v huv
      have hsym_eq : ∀ a b : EuclideanSpace ℝ (Fin 2), s(u, v) = s(a, b) →
          openSegment ℝ u v = openSegment ℝ a b := by
        intro a b h; rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact openSegment_symm ℝ u v
      rcases Finset.mem_insert.mp huv with h | huv
      · rw [hsym_eq A B h]; exact hopen_side_disj A B C hABC.ne' rfl
      · rcases Finset.mem_insert.mp huv with h | huv
        · rw [hsym_eq B C h]
          exact hopen_side_disj B C A (by rw [orient2D_cyclic]; exact hABC.ne')
            (by ext x; simp; tauto)
        · rcases Finset.mem_insert.mp huv with h | huv
          · rw [hsym_eq C A h]
            exact hopen_side_disj C A B (by rw [orient2D_cyclic, orient2D_cyclic]; exact hABC.ne')
              (by ext x; simp; tauto)
          · rw [Set.disjoint_left]; intro q hq hqV
            have hq_int := hseg_P_int u v huv (openSegment_subset_segment _ _ _ hq)
            rcases mem_enclosedVerts_iff.mp (Finset.mem_coe.mp hqV) with rfl | rfl | rfl | hp
            · have := (mem_interior_convexHull_triple_iff hABC.ne').mp hq_int
              rw [baryWeight_third] at this; exact lt_irrefl 0 this.2.1
            · have := (mem_interior_convexHull_triple_iff hABC.ne').mp hq_int
              rw [baryWeight_second] at this; exact lt_irrefl 0 this.1
            · have := (mem_interior_convexHull_triple_iff hABC.ne').mp hq_int
              rw [baryWeight_third] at this; exact lt_irrefl 0 this.1
            · exact Set.disjoint_left.mp (hE.2.1 u v huv) hq (Finset.mem_coe.mpr hp)
    · -- Pairwise non-crossing: outer edges meet only at `{A, B, C}` and avoid `interior Δ(A,B,C)`.
      have htri_nc : ∀ (X₁ Y₁ X₂ Y₂ : EuclideanSpace ℝ (Fin 2)),
          s(X₁, Y₁) ∈ ({s(A, B), s(B, C), s(C, A)} : Finset _) →
          s(X₂, Y₂) ∈ ({s(A, B), s(B, C), s(C, A)} : Finset _) →
          s(X₁, Y₁) ≠ s(X₂, Y₂) → SegmentsNoncrossing X₁ Y₁ X₂ Y₂ := by
        intro X₁ Y₁ X₂ Y₂ h1 h2 hne
        have htri := isSimplePolygonList_triple hABC.ne'
        have hidx : ∀ X Y, s(X, Y) ∈ ({s(A, B), s(B, C), s(C, A)} : Finset _) →
            ∃ i : Fin [A, B, C].length,
              s(X, Y) = s(polyOfList [A, B, C] i,
                polyOfList [A, B, C] (finRotate [A, B, C].length i)) := by
          intro X Y h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h
          · refine ⟨⟨0, by simp⟩, ?_⟩
            have hrot : finRotate [A, B, C].length ⟨0, by simp⟩ = ⟨1, by simp⟩ := by
              ext; rw [finRotate_val_eq]; simp
            rw [hrot, polyOfList_apply, polyOfList_apply]; simpa using h
          · refine ⟨⟨1, by simp⟩, ?_⟩
            have hrot : finRotate [A, B, C].length ⟨1, by simp⟩ = ⟨2, by simp⟩ := by
              ext; rw [finRotate_val_eq]; simp
            rw [hrot, polyOfList_apply, polyOfList_apply]; simpa using h
          · refine ⟨⟨2, by simp⟩, ?_⟩
            have hrot : finRotate [A, B, C].length ⟨2, by simp⟩ = ⟨0, by simp⟩ := by
              ext; rw [finRotate_val_eq]; simp
            rw [hrot, polyOfList_apply, polyOfList_apply]; simpa using h
        obtain ⟨i₁, hi₁⟩ := hidx X₁ Y₁ h1
        obtain ⟨i₂, hi₂⟩ := hidx X₂ Y₂ h2
        have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (hi₁.trans (h ▸ hi₂.symm))
        have hnc := htri.segmentsNoncrossing hi_ne
        rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.mk.injEq] at hi₁ hi₂
        rw [segmentsNoncrossing_iff] at hnc ⊢
        rcases hi₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnc
        · intro x ⟨hx1, hx2⟩
          rw [segment_symm] at hx2
          have := hnc ⟨hx1, hx2⟩; simp only [Set.mem_inter_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff] at this ⊢; tauto
        · intro x ⟨hx1, hx2⟩
          rw [segment_symm] at hx1
          have := hnc ⟨hx1, hx2⟩; simp only [Set.mem_inter_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff] at this ⊢; tauto
        · intro x ⟨hx1, hx2⟩
          rw [segment_symm] at hx1 hx2
          have := hnc ⟨hx1, hx2⟩; simp only [Set.mem_inter_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff] at this ⊢; tauto
      have houter_not_int : ∀ X Y, s(X, Y) ∈ ({s(A, B), s(B, C), s(C, A)} : Finset _) →
          ∀ q ∈ segment ℝ X Y,
            q ∉ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
        intro X Y hXY q hq hq_int
        have hbw := (mem_interior_convexHull_triple_iff hABC.ne').mp hq_int
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff',
          Prod.mk.injEq] at hXY
        rw [segment_eq_image_lineMap] at hq; rcases hq with ⟨t, _, rfl⟩
        rcases hXY with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · have := hbw.2.2
          rw [baryWeight_lineMap, baryWeight_second, baryWeight_third] at this; linarith
        · have := hbw.2.2
          rw [baryWeight_lineMap, baryWeight_third, baryWeight_second] at this; linarith
        · have := hbw.1
          rw [baryWeight_lineMap, baryWeight_second, baryWeight_third] at this; linarith
        · have := hbw.1
          rw [baryWeight_lineMap, baryWeight_third, baryWeight_second] at this; linarith
        · have := hbw.2.1
          rw [baryWeight_lineMap, baryWeight_second, baryWeight_third] at this; linarith
        · have := hbw.2.1
          rw [baryWeight_lineMap, baryWeight_third, baryWeight_second] at this; linarith
      intro u₁ v₁ u₂ v₂ h1 h2 hne
      have hsplit : ∀ e ∈ E₀, e ∈ ({s(A, B), s(B, C), s(C, A)} : Finset _) ∨ e ∈ E := by
        intro e he; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto
      rcases hsplit _ h1 with h1o | h1e <;> rcases hsplit _ h2 with h2o | h2e
      · exact htri_nc u₁ v₁ u₂ v₂ h1o h2o hne
      · rw [segmentsNoncrossing_iff]; intro x ⟨hx1, hx2⟩
        exact False.elim (houter_not_int u₁ v₁ h1o x hx1 (hseg_P_int u₂ v₂ h2e hx2))
      · rw [segmentsNoncrossing_iff]; intro x ⟨hx1, hx2⟩
        exact False.elim (houter_not_int u₂ v₂ h2o x hx2 (hseg_P_int u₁ v₁ h1e hx1))
      · exact hE.2.2 u₁ v₁ u₂ v₂ h1e h2e hne
  -- Extend `E₀` greedily to a maximal crossing-free graph on `V` by induction on remaining pairs.
  have hext : ∀ (k : ℕ) (F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))),
      (allPairs V).card - F.card = k →
      IsCrossingFreeGraph V F → s(A, B) ∈ F → s(B, C) ∈ F → s(C, A) ∈ F →
      ∃ E_max, F ⊆ E_max ∧ IsMaxCF A B C P E_max := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro F hk hF hAB_F hBC_F hCA_F
      by_cases hmax : IsMaxCF A B C P F
      · exact ⟨F, Finset.Subset.refl F, hmax⟩
      · have hex : ∃ u v, u ∈ V ∧ v ∈ V ∧ u ≠ v ∧
            Disjoint (openSegment ℝ u v) (V : Set (EuclideanSpace ℝ (Fin 2))) ∧
            (∀ x y, s(x, y) ∈ F → s(u, v) ≠ s(x, y) → SegmentsNoncrossing u v x y) ∧
            s(u, v) ∉ F := by
          by_contra hnone; push Not at hnone
          exact hmax (isMaxCF_iff.mpr ⟨hF, hAB_F, hBC_F, hCA_F, hnone⟩)
        obtain ⟨u, v, huV, hvV, huv, hdisj, hnc, hnot⟩ := hex
        let F' := insert s(u, v) F
        have hF'_cf : IsCrossingFreeGraph V F' := by
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he
            · exact mem_allPairs_iff.mpr ⟨huV, hvV, huv⟩
            · exact hF.1 he
          · intro x y hxy
            rcases Finset.mem_insert.mp hxy with heq | hxy
            · rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hdisj
              · rw [openSegment_symm]; exact hdisj
            · exact hF.2.1 x y hxy
          · intro x₁ y₁ x₂ y₂ h1 h2 hne
            rcases Finset.mem_insert.mp h1 with he1 | h1 <;>
            rcases Finset.mem_insert.mp h2 with he2 | h2
            · exact False.elim (hne (he1.trans he2.symm))
            · have hnc' := hnc x₂ y₂ h2 (by intro heq; exact hne (he1.trans heq))
              rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.mk.injEq] at he1
              rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnc'
              · rw [segmentsNoncrossing_iff] at hnc' ⊢
                intro q ⟨hq1, hq2⟩; rw [segment_symm] at hq1
                have := hnc' ⟨hq1, hq2⟩; simp only [Set.mem_inter_iff, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at this ⊢; tauto
            · have hnc' := hnc x₁ y₁ h1 (by intro heq; exact hne (heq.symm.trans he2.symm))
              rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.mk.injEq] at he2
              rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact segmentsNoncrossing_iff.mpr fun q ⟨hq1, hq2⟩ ↦
                  (segmentsNoncrossing_iff.mp hnc' ⟨hq2, hq1⟩).symm
              · rw [segmentsNoncrossing_iff] at hnc' ⊢
                intro q ⟨hq1, hq2⟩; rw [segment_symm] at hq2
                have := hnc' ⟨hq2, hq1⟩; simp only [Set.mem_inter_iff, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at this ⊢; tauto
            · exact hF.2.2 x₁ y₁ x₂ y₂ h1 h2 hne
        have hcard_lt : (allPairs V).card - F'.card < k := by
          have hsub : F' ⊆ allPairs V := hF'_cf.1
          have hle : F'.card ≤ (allPairs V).card := Finset.card_le_card hsub
          have hinc : F'.card = F.card + 1 := Finset.card_insert_of_notMem hnot
          omega
        obtain ⟨E_max, hsub', hmax'⟩ := ih _ hcard_lt F' rfl hF'_cf
          (Finset.mem_insert_of_mem hAB_F) (Finset.mem_insert_of_mem hBC_F)
          (Finset.mem_insert_of_mem hCA_F)
        exact ⟨E_max, (Finset.subset_insert _ _).trans hsub', hmax'⟩
  obtain ⟨E_max, hsub, hmax⟩ := hext _ E₀ rfl hE₀_cf (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  exact ⟨E_max, hE_sub.trans hsub, hmax⟩

/-- An empty triangle of a crossing-free graph `E` on `V`: a 3-element subset `t ⊆ V` whose
vertices are non-collinear, whose 3 edges all belong to `E`, whose closed convex hull contains no
other vertex of `V`, and whose open interior intersects no open edge of `E`. -/
def IsEmptyTriangle (V : Finset (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))))
    (t : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  t.card = 3 ∧ t ⊆ V ∧ ¬ Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) ∧
  (∀ u ∈ t, ∀ v ∈ t, u ≠ v → s(u, v) ∈ E) ∧
  (∀ x ∈ V, x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ t) ∧
  (∀ u v, s(u, v) ∈ E →
    Disjoint (openSegment ℝ u v) (interior (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))))))

/-- Characterization of `IsEmptyTriangle`. -/
theorem isEmptyTriangle_iff {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} {t : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsEmptyTriangle V E t ↔
      t.card = 3 ∧ t ⊆ V ∧ ¬ Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ u ∈ t, ∀ v ∈ t, u ≠ v → s(u, v) ∈ E) ∧
      (∀ x ∈ V, x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) → x ∈ t) ∧
      (∀ u v, s(u, v) ∈ E →
        Disjoint (openSegment ℝ u v)
          (interior (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))))) :=
  Iff.rfl

/-- The finite set of all empty triangles of `E` on `V = P ∪ {A, B, C}`. -/
noncomputable def emptyTriangles (A B C : EuclideanSpace ℝ (Fin 2))
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let V := enclosedVerts A B C P
  exact (V.powersetCard 3).filter (IsEmptyTriangle V E)

/-- Membership in `emptyTriangles A B C P E`. -/
theorem mem_emptyTriangles_iff {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    {t : Finset (EuclideanSpace ℝ (Fin 2))} :
    t ∈ emptyTriangles A B C P E ↔ IsEmptyTriangle (enclosedVerts A B C P) E t := by
  classical
  simp only [emptyTriangles, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.2.1, h.1⟩, h⟩⟩

/-- Closed planar line segments are closed sets. -/
theorem isClosed_segment_cf (a b : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (AffineMap.lineMap_continuous (p := a) (q := b))).isClosed

/-- Helper: exiting a non-degenerate triangle `Δ(a, b, c)` along `openSegment q p` when
`0 < baryWeight a b c q`, `0 ≤ baryWeight b c a q`, `0 ≤ baryWeight c a b q`,
`0 ≤ baryWeight a b c p`, `p ∉ convexHull ℝ {a, b, c}`, and the ray from `q` to `p` does not
immediately leave across a side where `q` already sits (`0 < λ_b(q) ∨ 0 ≤ λ_b(p)` and
`0 < λ_c(q) ∨ 0 ≤ λ_c(p)`), must hit `{a} ∪ openSegment a b ∪ openSegment a c` at a point with
`0 < baryWeight a b c`. -/
theorem exists_exit_on_incident_sides {a b c q p : EuclideanSpace ℝ (Fin 2)}
    (habc : orient2D a b c ≠ 0)
    (hqa : 0 < baryWeight a b c q) (hqb : 0 ≤ baryWeight b c a q) (hqc : 0 ≤ baryWeight c a b q)
    (hpa : 0 ≤ baryWeight a b c p)
    (hnb : 0 < baryWeight b c a q ∨ 0 ≤ baryWeight b c a p)
    (hnc : 0 < baryWeight c a b q ∨ 0 ≤ baryWeight c a b p)
    (hp_out : p ∉ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ r ∈ openSegment ℝ q p,
      0 < baryWeight a b c r ∧
      (r = a ∨ r ∈ openSegment ℝ a b ∨ r ∈ openSegment ℝ a c) := by
  have hbca : orient2D b c a ≠ 0 := by rwa [orient2D_cyclic]
  have hcab : orient2D c a b ≠ 0 := by rw [orient2D_cyclic, orient2D_cyclic]; exact habc
  have hneg : baryWeight b c a p < 0 ∨ baryWeight c a b p < 0 := by
    by_contra h; push Not at h
    exact hp_out ((mem_convexHull_triple_iff habc).mpr ⟨hpa, h.1, h.2⟩)
  let tb : ℝ :=
    if baryWeight b c a p < 0 then baryWeight b c a q / (baryWeight b c a q - baryWeight b c a p)
    else 1
  let tc : ℝ :=
    if baryWeight c a b p < 0 then baryWeight c a b q / (baryWeight c a b q - baryWeight c a b p)
    else 1
  have htb_pos : 0 < tb := by
    dsimp only [tb]; split_ifs with h
    · have hqpos : 0 < baryWeight b c a q := hnb.resolve_right (not_le.mpr h)
      exact div_pos hqpos (by linarith)
    · norm_num
  have htc_pos : 0 < tc := by
    dsimp only [tc]; split_ifs with h
    · have hqpos : 0 < baryWeight c a b q := hnc.resolve_right (not_le.mpr h)
      exact div_pos hqpos (by linarith)
    · norm_num
  have htb_le1 : tb ≤ 1 := by
    dsimp only [tb]; split_ifs with h
    · exact (div_le_one (by linarith)).mpr (by linarith)
    · exact le_rfl
  have htc_le1 : tc ≤ 1 := by
    dsimp only [tc]; split_ifs with h
    · exact (div_le_one (by linarith)).mpr (by linarith)
    · exact le_rfl
  let t : ℝ := min tb tc
  have ht0 : 0 < t := lt_min htb_pos htc_pos
  have ht1 : t < 1 := by
    rcases hneg with h | h
    · refine lt_of_le_of_lt (min_le_left _ _) ?_
      dsimp only [tb]; rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))]
      exact (div_lt_one (by linarith)).mpr (by linarith)
    · refine lt_of_le_of_lt (min_le_right _ _) ?_
      dsimp only [tc]; rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))]
      exact (div_lt_one (by linarith)).mpr (by linarith)
  let r := AffineMap.lineMap q p t
  have hr_open : r ∈ openSegment ℝ q p := by
    rw [openSegment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hra : 0 < baryWeight a b c r := by
    rw [baryWeight_lineMap]; nlinarith
  have hrb_nn : 0 ≤ baryWeight b c a r := by
    rw [baryWeight_lineMap]
    by_cases h : baryWeight b c a p < 0
    · have ht_le : t ≤ baryWeight b c a q / (baryWeight b c a q - baryWeight b c a p) := by
        have htb_eq : tb = baryWeight b c a q / (baryWeight b c a q - baryWeight b c a p) := by
          dsimp only [tb]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))
        exact (min_le_left tb tc).trans_eq htb_eq
      have hden : 0 < baryWeight b c a q - baryWeight b c a p := by linarith
      have hmul : t * (baryWeight b c a q - baryWeight b c a p) ≤ baryWeight b c a q :=
        (le_div_iff₀ hden).mp ht_le
      linarith
    · push Not at h; nlinarith
  have hrc_nn : 0 ≤ baryWeight c a b r := by
    rw [baryWeight_lineMap]
    by_cases h : baryWeight c a b p < 0
    · have ht_le : t ≤ baryWeight c a b q / (baryWeight c a b q - baryWeight c a b p) := by
        have htc_eq : tc = baryWeight c a b q / (baryWeight c a b q - baryWeight c a b p) := by
          dsimp only [tc]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))
        exact (min_le_right tb tc).trans_eq htc_eq
      have hden : 0 < baryWeight c a b q - baryWeight c a b p := by linarith
      have hmul : t * (baryWeight c a b q - baryWeight c a b p) ≤ baryWeight c a b q :=
        (le_div_iff₀ hden).mp ht_le
      linarith
    · push Not at h; nlinarith
  have hzero : baryWeight b c a r = 0 ∨ baryWeight c a b r = 0 := by
    rcases le_total tb tc with hle | hle
    · have ht_eq : t = tb := min_eq_left hle
      have hlt : tb < 1 := ht_eq ▸ ht1
      have hnegb : baryWeight b c a p < 0 := by
        by_contra hge; dsimp only [tb] at hlt
        rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hge h'))] at hlt; linarith
      refine Or.inl ?_
      rw [baryWeight_lineMap, ht_eq]; dsimp only [tb]
      rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hnegb))]
      field_simp [show baryWeight b c a q - baryWeight b c a p ≠ 0 by linarith]; ring
    · have ht_eq : t = tc := min_eq_right hle
      have hlt : tc < 1 := ht_eq ▸ ht1
      have hnegc : baryWeight c a b p < 0 := by
        by_contra hge; dsimp only [tc] at hlt
        rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hge h'))] at hlt; linarith
      refine Or.inr ?_
      rw [baryWeight_lineMap, ht_eq]; dsimp only [tc]
      rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hnegc))]
      field_simp [show baryWeight c a b q - baryWeight c a b p ≠ 0 by linarith]; ring
  have hrec := baryWeight_reconstruct habc r
  have hsum := baryWeight_sum habc r
  refine ⟨r, hr_open, hra, ?_⟩
  rcases hzero with hrb0 | hrc0
  · by_cases hrc0' : baryWeight c a b r = 0
    · refine Or.inl ?_
      rw [hrb0, hrc0', zero_smul, zero_smul, add_zero, add_zero] at hrec
      rw [hrb0, hrc0', add_zero, add_zero] at hsum
      rw [← hrec, hsum, one_smul]
    · have hrc_pos : 0 < baryWeight c a b r := lt_of_le_of_ne hrc_nn (Ne.symm hrc0')
      refine Or.inr (Or.inr ?_)
      rw [hrb0, zero_smul, add_zero] at hrec; rw [hrb0, add_zero] at hsum
      exact ⟨baryWeight a b c r, baryWeight c a b r, hra, hrc_pos, hsum, hrec⟩
  · by_cases hrb0' : baryWeight b c a r = 0
    · refine Or.inl ?_
      rw [hrb0', hrc0, zero_smul, zero_smul, add_zero, add_zero] at hrec
      rw [hrb0', hrc0, add_zero, add_zero] at hsum
      rw [← hrec, hsum, one_smul]
    · have hrb_pos : 0 < baryWeight b c a r := lt_of_le_of_ne hrb_nn (Ne.symm hrb0')
      refine Or.inr (Or.inl ?_)
      rw [hrc0, zero_smul, add_zero] at hrec; rw [hrc0, add_zero] at hsum
      exact ⟨baryWeight a b c r, baryWeight b c a r, hra, hrb_pos, hsum, hrec⟩

/-- Any point `r ∈ openSegment a b ∩ openSegment c d` contradicts `SegmentsNoncrossing a b c d`. -/
theorem not_mem_openSegment_inter_of_segmentsNoncrossing
    {a b c d r : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hnc : SegmentsNoncrossing a b c d)
    (hr1 : r ∈ openSegment ℝ a b) (hr2 : r ∈ openSegment ℝ c d) : False := by
  have hmem := (segmentsNoncrossing_iff.mp hnc)
    ⟨openSegment_subset_segment _ _ _ hr1, openSegment_subset_segment _ _ _ hr2⟩
  rcases hmem.1 with rfl | rfl
  · exact left_notMem_openSegment_of_ne hab hr1
  · exact right_notMem_openSegment_of_ne hab hr1

end Papers.arxiv_2303_00147
