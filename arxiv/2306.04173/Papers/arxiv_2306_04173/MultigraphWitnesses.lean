module

/- Source paper attribution (adapted work):
   Adapted from: Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   "Local version of Vizing's theorem for multi-graphs", arXiv:2306.04173v2,
   https://arxiv.org/abs/2306.04173 (J. Graph Theory, https://doi.org/10.1002/jgt.23155).
   Copyright (c) 2023-2024 Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2306_04173.PartialColoring

import PaperLib.Combinatorics.Graph.Bipartite

/-!
# Sharpness and Locality-Separation Constructions for Multigraph Edge Colouring

Concrete multigraph constructions witnessing sharpness of the local bound `d(x) + π(x)` and strict
separation from the global Vizing bound `Δ + π` in Section 1 of Clinton T. Conley, Jan Grebík,
and Oleg Pikhurko, *"Local version of Vizing's theorem for multi-graphs"* (`arXiv:2306.04173v2`):

1. **Uniform-$m$ $3$-vertex multigraph (`uniformTriangle`, `main.tex:117`)**: every pair of
   distinct vertices in `Fin 3` has multiplicity `m`, giving `d(x) + π(x) = 3 * m`, complete line
   graph `⊤`, chromatic index `3 * m`, and sharp local colouring `uniformTriangleLocalColoring`.
2. **Inhomogeneous $4$-vertex multigraph (`inhomogeneousBanner`, `main.tex:105–108`)**: loopless
   $4$-vertex multigraph with local bounds `4, 5, 3, 2` and `Δ + π = 5`, separating
   `inhomogeneousBannerLocalColoring` from `inhomogeneousBannerGlobalColoring`.

## Main declarations

- `uniformTriangle`, `uniformTriangle_edgeMultiplicity_of_ne`, `uniformTriangle_degree`,
  `uniformTriangle_maxMultiplicityAt`, `uniformTriangle_local_bound`,
  `uniformTriangle_lineGraph_eq_top`, `chromaticNumber_lineGraph_uniformTriangle`,
  `not_exists_edgeColoring_le_pred_uniformTriangle`, `not_exists_edgeColoring_lt_uniformTriangle`,
  `uniformTriangleLocalColoring`, `isLocalEdgeColoring_uniformTriangleLocalColoring`.
- `inhomogeneousBanner`, `inhomogeneousBanner_global_vizing_bound`,
  `inhomogeneousBanner_edge_three_local_bound_lt_global`, `inhomogeneousBannerLocalColoring`,
  `isLocalEdgeColoring_inhomogeneousBannerLocalColoring`, `inhomogeneousBannerGlobalColoring`,
  `inhomogeneousBannerGlobalColoring_le_global_and_not_local`.

## Source correspondence

- Sec. 1, lines 105–117 (`eq:main`): `uniformTriangle`,
  `not_exists_edgeColoring_lt_uniformTriangle`, `isLocalEdgeColoring_uniformTriangleLocalColoring`,
  `inhomogeneousBanner`, `inhomogeneousBanner_edge_three_local_bound_lt_global`,
  `inhomogeneousBannerGlobalColoring_le_global_and_not_local`.
-/

public section

namespace Papers.arxiv_2306_04173

open Finset Set
open scoped Graph

/-! ### 1. Uniform-$m$ $3$-Vertex Multigraph (`uniformTriangle`) -/

section UniformTriangle

/-- The uniform-$m$ $3$-vertex multigraph on `Fin 3` with edge type `Fin 3 × Fin m`: each edge
`(i, r)` links the two vertices of `Fin 3` distinct from `i`, so every unordered pair of distinct
vertices has edge multiplicity `m`. -/
@[nolint defsWithUnderscore]
def uniformTriangle (m : ℕ) : Graph (Fin 3) (Fin 3 × Fin m) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := x ≠ y ∧ x ≠ e.1 ∧ y ≠ e.1
  isLink_symm _ _ := ⟨fun _ _ ⟨hxy, hx, hy⟩ ↦ ⟨hxy.symm, hy, hx⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨hxy, hxi, hyi⟩
    rcases h₂ with ⟨hvw, hvi, hwi⟩
    omega
  edge_mem_iff_exists_isLink e := by
    rcases e with ⟨i, _⟩
    simp only [Set.mem_univ, true_iff]
    fin_cases i
    · exact ⟨1, 2, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 1, by decide⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `uniformTriangle m` is `Set.univ`. -/
@[simp, grind =]
theorem uniformTriangle_vertexSet (m : ℕ) : V(uniformTriangle m) = Set.univ := by
  unfold uniformTriangle; rfl

/-- The edge set of `uniformTriangle m` is `Set.univ`. -/
@[simp, grind =]
theorem uniformTriangle_edgeSet (m : ℕ) : E(uniformTriangle m) = Set.univ := by
  unfold uniformTriangle; rfl

/-- Link relation of `uniformTriangle m`: `e` links `x` and `y` iff `x ≠ y`, `x ≠ e.1`, and
`y ≠ e.1`. -/
@[simp, grind =]
theorem uniformTriangle_isLink {m : ℕ} (e : Fin 3 × Fin m) (x y : Fin 3) :
    (uniformTriangle m).IsLink e x y ↔ x ≠ y ∧ x ≠ e.1 ∧ y ≠ e.1 := by
  unfold uniformTriangle; rfl

/-- Incidence relation of `uniformTriangle m`: `e` is incident to `x` iff `x ≠ e.1`. -/
@[simp, grind =]
theorem uniformTriangle_inc {m : ℕ} (e : Fin 3 × Fin m) (x : Fin 3) :
    (uniformTriangle m).Inc e x ↔ x ≠ e.1 := by
  rcases e with ⟨i, r⟩
  refine ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨-(x + i), ?_⟩⟩
  rw [uniformTriangle_isLink]
  dsimp only
  fin_cases i <;> fin_cases x <;> first | exact (hx rfl).elim | decide

/-- For every `m : ℕ`, `uniformTriangle m` is loopless. -/
instance instLooplessUniformTriangle (m : ℕ) : (uniformTriangle m).Loopless where
  not_isLoopAt _ _ h := h.1 rfl

private lemma ncard_prod_fst_eq (i₀ : Fin 3) (m : ℕ) :
    {e : Fin 3 × Fin m | e.1 = i₀}.ncard = m := by
  have hEq : {e : Fin 3 × Fin m | e.1 = i₀} = (fun r : Fin m ↦ (i₀, r)) '' Set.univ := by
    ext ⟨i, r⟩
    simp [eq_comm]
  rw [hEq, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every pair of distinct vertices `x ≠ y` in `uniformTriangle m` has edge multiplicity `m`. -/
theorem uniformTriangle_edgeMultiplicity_of_ne {m : ℕ} {x y : Fin 3} (hxy : x ≠ y) :
    (uniformTriangle m).edgeMultiplicity x y = m := by
  rw [(uniformTriangle m).edgeMultiplicity_def]
  have hSet : (uniformTriangle m).linkEdgeSet x y = {e : Fin 3 × Fin m | e.1 = -(x + y)} := by
    ext ⟨i, _⟩
    rw [Graph.mem_linkEdgeSet_iff, uniformTriangle_isLink, mem_ofPred_eq]
    dsimp only
    fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | (fin_cases i <;> decide)
  rw [hSet, ncard_prod_fst_eq]

/-- Every vertex of `uniformTriangle m` has incidence count `2 * m`. -/
theorem uniformTriangle_incidenceCount (m : ℕ) (x : Fin 3) :
    (uniformTriangle m).incidenceCount x = 2 * m := by
  rw [Graph.incidenceCount_def]
  have hSet : (uniformTriangle m).incidenceSet x =
      {e : Fin 3 × Fin m | e.1 = x + 1} ∪ {e : Fin 3 × Fin m | e.1 = x + 2} := by
    ext ⟨i, _⟩
    simp only [Graph.mem_incidenceSet, uniformTriangle_inc, Set.mem_union, mem_ofPred_eq]
    fin_cases x <;> fin_cases i <;> decide
  have hDisj : Disjoint {e : Fin 3 × Fin m | e.1 = x + 1} {e : Fin 3 × Fin m | e.1 = x + 2} := by
    rw [Set.disjoint_left]
    intro ⟨i, _⟩ h₁ h₂
    simp only [mem_ofPred_eq] at h₁ h₂
    have hne : x + 1 ≠ x + 2 := by fin_cases x <;> decide
    exact hne (h₁.symm.trans h₂)
  rw [hSet, Set.ncard_union_eq hDisj (Set.toFinite _) (Set.toFinite _), ncard_prod_fst_eq,
    ncard_prod_fst_eq, two_mul]

/-- Every vertex of `uniformTriangle m` has degree `2 * m`. -/
theorem uniformTriangle_degree (m : ℕ) (x : Fin 3) :
    (uniformTriangle m).degree x = 2 * m := by
  rw [(uniformTriangle m).degree_eq_incidenceCount, uniformTriangle_incidenceCount]

/-- Every vertex of `uniformTriangle m` has vertex maximum multiplicity `m`. -/
theorem uniformTriangle_maxMultiplicityAt (m : ℕ) (x : Fin 3) :
    maxMultiplicityAt (uniformTriangle m) x = m := by
  refine le_antisymm (maxMultiplicityAt_le_iff.mpr fun y _ hyx ↦ ?_) ?_
  · rw [uniformTriangle_edgeMultiplicity_of_ne hyx.symm]
  · have hne : x + 1 ≠ x := by fin_cases x <;> decide
    have hle := edgeMultiplicity_le_maxMultiplicityAt (G := uniformTriangle m)
      (y := x + 1) (by simp) hne
    rwa [uniformTriangle_edgeMultiplicity_of_ne hne.symm] at hle

/-- At every vertex `x` of `uniformTriangle m`, the local degree-plus-multiplicity bound equals
`3 * m`. -/
theorem uniformTriangle_local_bound (m : ℕ) (x : Fin 3) :
    (uniformTriangle m).degree x + maxMultiplicityAt (uniformTriangle m) x = 3 * m := by
  rw [uniformTriangle_degree, uniformTriangle_maxMultiplicityAt]; omega

/-- Any two distinct edges of `uniformTriangle m` share a common vertex in `Fin 3`, so its line
graph is the complete graph `⊤`. -/
theorem uniformTriangle_lineGraph_eq_top (m : ℕ) : (uniformTriangle m).lineGraph = ⊤ := by
  ext ⟨⟨i₁, _⟩, _⟩ ⟨⟨i₂, _⟩, _⟩
  simp only [Graph.lineGraph_adj, SimpleGraph.top_adj, ne_eq, and_iff_left_iff_imp,
    uniformTriangle_inc]
  refine fun _ ↦ ⟨if i₁ = i₂ then i₁ + 1 else -(i₁ + i₂), ?_⟩
  fin_cases i₁ <;> fin_cases i₂ <;> decide

/-- The line graph of `uniformTriangle m` has chromatic number `3 * m`. -/
theorem chromaticNumber_lineGraph_uniformTriangle (m : ℕ) :
    (uniformTriangle m).lineGraph.chromaticNumber = (3 * m : ℕ) := by
  rw [uniformTriangle_lineGraph_eq_top, SimpleGraph.chromaticNumber_top_eq_enat_card,
    ENat.card_coe_set_eq, uniformTriangle_edgeSet, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- For every `1 ≤ m`, `uniformTriangle m` admits no proper edge colouring into `ℕ+` whose values
are all at most `3 * m - 1`. -/
theorem not_exists_edgeColoring_le_pred_uniformTriangle {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ ϕ : (uniformTriangle m).EdgeColoring ℕ+,
      ∀ e : E(uniformTriangle m), (ϕ e : ℕ) ≤ 3 * m - 1 := by
  rintro ⟨ϕ, hϕ⟩
  have hcol : (uniformTriangle m).lineGraph.Colorable (3 * m - 1) := by
    refine ⟨Graph.EdgeColoring.mk
      (fun e ↦ ⟨(ϕ e : ℕ) - 1, by have := (ϕ e).pos; have := hϕ e; omega⟩) ?_⟩
    intro e₁ e₂ x hne h₁ h₂ heq
    have hval : (ϕ e₁ : ℕ) - 1 = (ϕ e₂ : ℕ) - 1 := congrArg Fin.val heq
    have hcoe : (ϕ e₁ : ℕ) = (ϕ e₂ : ℕ) := by
      have := (ϕ e₁).pos; have := (ϕ e₂).pos; omega
    exact ϕ.ne_of_inc hne h₁ h₂ (PNat.coe_injective hcoe)
  have hle : (uniformTriangle m).lineGraph.chromaticNumber ≤ ((3 * m - 1 : ℕ) : ℕ∞) :=
    hcol.chromaticNumber_le
  rw [chromaticNumber_lineGraph_uniformTriangle, Nat.cast_le] at hle
  omega

/-- **Sharpness of the local multigraph edge-colouring bound**: for every `1 ≤ m`, there is no
proper edge colouring `ϕ : (uniformTriangle m).EdgeColoring ℕ+` satisfying the strict inequality
`(ϕ e : ℕ) < max (degree x + maxMultiplicityAt x) (degree y + maxMultiplicityAt y)` on every link
`IsLink e.1 x y`. -/
theorem not_exists_edgeColoring_lt_uniformTriangle {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ ϕ : (uniformTriangle m).EdgeColoring ℕ+,
      ∀ ⦃e : E(uniformTriangle m)⦄ ⦃x y : Fin 3⦄, (uniformTriangle m).IsLink e.1 x y →
        (ϕ e : ℕ) < max ((uniformTriangle m).degree x + maxMultiplicityAt (uniformTriangle m) x)
          ((uniformTriangle m).degree y + maxMultiplicityAt (uniformTriangle m) y) := by
  rintro ⟨ϕ, hϕ⟩
  apply not_exists_edgeColoring_le_pred_uniformTriangle hm
  refine ⟨ϕ, fun e ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := (uniformTriangle m).exists_isLink_of_mem_edgeSet e.2
  have hlt := hϕ hxy
  rw [uniformTriangle_local_bound, uniformTriangle_local_bound, max_self] at hlt
  omega

/-- Explicit proper edge colouring of `uniformTriangle m` sending each edge `(i, r)` to
`i.1 * m + r.1 + 1 : ℕ+`. -/
@[nolint defsWithUnderscore]
def uniformTriangleLocalColoring (m : ℕ) : (uniformTriangle m).EdgeColoring ℕ+ :=
  Graph.EdgeColoring.mk (fun e ↦ ⟨e.1.1.1 * m + e.1.2.1 + 1, Nat.succ_pos _⟩) <| by
    rintro ⟨⟨i₁, r₁⟩, h₁⟩ ⟨⟨i₂, r₂⟩, h₂⟩ _ hne _ _ heq
    apply hne
    have hval : i₁.1 * m + r₁.1 + 1 = i₂.1 * m + r₂.1 + 1 := congrArg PNat.val heq
    have hr₁ := r₁.2
    have hr₂ := r₂.2
    have hi : i₁ = i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> dsimp at hval <;> first | rfl | omega
    subst hi
    have hr : r₁ = r₂ := Fin.ext (by omega)
    subst hr
    rfl

/-- Evaluation of `uniformTriangleLocalColoring` on an edge `e`. -/
@[grind =]
theorem uniformTriangleLocalColoring_apply (m : ℕ) (e : E(uniformTriangle m)) :
    (uniformTriangleLocalColoring m e : ℕ) = e.1.1.1 * m + e.1.2.1 + 1 :=
  congrArg PNat.val (congrFun (Graph.EdgeColoring.coe_mk _ _) e)

/-- Every edge value of `uniformTriangleLocalColoring m` is at most `3 * m`. -/
theorem uniformTriangleLocalColoring_le (m : ℕ) (e : E(uniformTriangle m)) :
    (uniformTriangleLocalColoring m e : ℕ) ≤ 3 * m := by
  rw [uniformTriangleLocalColoring_apply]
  rcases e with ⟨⟨i, r⟩, _⟩
  have hr := r.2
  fin_cases i <;> dsimp <;> omega

/-- `uniformTriangleLocalColoring m` is a proper local edge colouring of `uniformTriangle m`. -/
theorem isLocalEdgeColoring_uniformTriangleLocalColoring (m : ℕ) :
    IsLocalEdgeColoring (uniformTriangle m) (uniformTriangleLocalColoring m) := by
  rw [isLocalEdgeColoring_iff]
  intro e x y _
  rw [uniformTriangle_local_bound, uniformTriangle_local_bound, max_self]
  exact uniformTriangleLocalColoring_le m e

end UniformTriangle

/-! ### 2. Inhomogeneous Banner Multigraph (`inhomogeneousBanner`) -/

section InhomogeneousBanner

/-- A loopless $4$-vertex multigraph on `Fin 4` with $4$ edges: edges `0` and `1` form a double
edge between vertices `0` and `1`, edge `2` links `1` and `2`, and edge `3` links `2` and `3`. -/
@[nolint defsWithUnderscore]
def inhomogeneousBanner : Graph (Fin 4) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    ((e = 0 ∨ e = 1) ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
    (e = 2 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))) ∨
    (e = 3 ∧ ((x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h₁ h₂ := by
    fin_cases e <;> simp at h₁ h₂ <;> omega
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    fin_cases e
    · exact ⟨0, 1, by decide⟩
    · exact ⟨0, 1, by decide⟩
    · exact ⟨1, 2, by decide⟩
    · exact ⟨2, 3, by decide⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `inhomogeneousBanner` is `Set.univ`. -/
@[simp, grind =]
theorem inhomogeneousBanner_vertexSet : V(inhomogeneousBanner) = Set.univ := by
  unfold inhomogeneousBanner; rfl

/-- The edge set of `inhomogeneousBanner` is `Set.univ`. -/
@[simp, grind =]
theorem inhomogeneousBanner_edgeSet : E(inhomogeneousBanner) = Set.univ := by
  unfold inhomogeneousBanner; rfl

/-- Characterization of `inhomogeneousBanner.IsLink`. -/
@[simp, grind =]
theorem inhomogeneousBanner_isLink (e x y : Fin 4) :
    inhomogeneousBanner.IsLink e x y ↔
      ((e = 0 ∨ e = 1) ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
      (e = 2 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))) ∨
      (e = 3 ∧ ((x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2))) := by
  unfold inhomogeneousBanner; rfl

/-- Computable decidability instance for `inhomogeneousBanner.IsLink`. -/
@[nolint defsWithUnderscore]
instance instDecidableInhomogeneousBannerIsLink (e x y : Fin 4) :
    Decidable (inhomogeneousBanner.IsLink e x y) :=
  decidable_of_iff' _ (inhomogeneousBanner_isLink e x y)

/-- Characterization of `inhomogeneousBanner.Inc`. -/
@[simp, grind =]
theorem inhomogeneousBanner_inc (e x : Fin 4) :
    inhomogeneousBanner.Inc e x ↔
      ((e = 0 ∨ e = 1) ∧ (x = 0 ∨ x = 1)) ∨
      (e = 2 ∧ (x = 1 ∨ x = 2)) ∨
      (e = 3 ∧ (x = 2 ∨ x = 3)) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [inhomogeneousBanner_isLink] at hy; tauto
  · rcases h with ⟨he, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact ⟨1, by rw [inhomogeneousBanner_isLink]; tauto⟩
    · exact ⟨0, by rw [inhomogeneousBanner_isLink]; tauto⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩

/-- Computable decidability instance for `inhomogeneousBanner.Inc`. -/
@[nolint defsWithUnderscore]
instance instDecidableInhomogeneousBannerInc (e x : Fin 4) :
    Decidable (inhomogeneousBanner.Inc e x) :=
  decidable_of_iff' _ (inhomogeneousBanner_inc e x)

/-- `inhomogeneousBanner` is loopless. -/
instance instLooplessInhomogeneousBanner : inhomogeneousBanner.Loopless where
  not_isLoopAt e x h := by rw [Graph.IsLoopAt, inhomogeneousBanner_isLink] at h; omega

/-- `inhomogeneousBanner` is not simple because edges `0` and `1` are parallel between vertices
`0` and `1`. -/
theorem inhomogeneousBanner_not_simple : ¬ inhomogeneousBanner.Simple := by
  intro hS
  have h₀ : inhomogeneousBanner.IsLink 0 0 1 := by decide
  have h₁ : inhomogeneousBanner.IsLink 1 0 1 := by decide
  exact absurd (hS.eq_of_isLink h₀ h₁) (by decide)

private lemma inhomogeneousBanner_incidenceCount_eq (x : Fin 4) :
    inhomogeneousBanner.incidenceCount x =
      ((Finset.univ : Finset (Fin 4)).filter fun e ↦ inhomogeneousBanner.Inc e x).card := by
  rw [Graph.incidenceCount_def, ← Set.ncard_coe_finset]; congr 1; ext e
  simp [Graph.mem_incidenceSet]

private lemma inhomogeneousBanner_edgeMultiplicity_eq (x y : Fin 4) :
    inhomogeneousBanner.edgeMultiplicity x y =
      ((Finset.univ : Finset (Fin 4)).filter fun e ↦ inhomogeneousBanner.IsLink e x y).card := by
  rw [Graph.edgeMultiplicity_def, ← Set.ncard_coe_finset]; congr 1; ext e; simp

/-- Vertex `0` of `inhomogeneousBanner` has degree `2`. -/
theorem inhomogeneousBanner_degree_zero : inhomogeneousBanner.degree 0 = 2 := by
  rw [inhomogeneousBanner.degree_eq_incidenceCount, inhomogeneousBanner_incidenceCount_eq]; decide

/-- Vertex `1` of `inhomogeneousBanner` has degree `3`. -/
theorem inhomogeneousBanner_degree_one : inhomogeneousBanner.degree 1 = 3 := by
  rw [inhomogeneousBanner.degree_eq_incidenceCount, inhomogeneousBanner_incidenceCount_eq]; decide

/-- Vertex `2` of `inhomogeneousBanner` has degree `2`. -/
theorem inhomogeneousBanner_degree_two : inhomogeneousBanner.degree 2 = 2 := by
  rw [inhomogeneousBanner.degree_eq_incidenceCount, inhomogeneousBanner_incidenceCount_eq]; decide

/-- Vertex `3` of `inhomogeneousBanner` has degree `1`. -/
theorem inhomogeneousBanner_degree_three : inhomogeneousBanner.degree 3 = 1 := by
  rw [inhomogeneousBanner.degree_eq_incidenceCount, inhomogeneousBanner_incidenceCount_eq]; decide

private lemma inhomogeneousBanner_maxMultiplicityAt_of_witness {x w : Fin 4} {m : ℕ} (hwx : w ≠ x)
    (hle : ∀ y : Fin 4, ((Finset.univ : Finset (Fin 4)).filter
      fun e ↦ inhomogeneousBanner.IsLink e x y).card ≤ m)
    (hge : m ≤ ((Finset.univ : Finset (Fin 4)).filter
      fun e ↦ inhomogeneousBanner.IsLink e x w).card) :
    maxMultiplicityAt inhomogeneousBanner x = m := by
  refine le_antisymm (maxMultiplicityAt_le_iff.mpr fun y _ _ ↦ ?_) ?_
  · rw [inhomogeneousBanner_edgeMultiplicity_eq]; exact hle y
  · have hm := edgeMultiplicity_le_maxMultiplicityAt (G := inhomogeneousBanner) (by simp) hwx
    rw [inhomogeneousBanner_edgeMultiplicity_eq] at hm; exact hge.trans hm

/-- Vertex `0` of `inhomogeneousBanner` has maximum edge multiplicity `2`. -/
theorem inhomogeneousBanner_maxMultiplicityAt_zero : maxMultiplicityAt inhomogeneousBanner 0 = 2 :=
  inhomogeneousBanner_maxMultiplicityAt_of_witness (w := 1) (by decide)
    (fun y ↦ by fin_cases y <;> decide) (by decide)

/-- Vertex `1` of `inhomogeneousBanner` has maximum edge multiplicity `2`. -/
theorem inhomogeneousBanner_maxMultiplicityAt_one : maxMultiplicityAt inhomogeneousBanner 1 = 2 :=
  inhomogeneousBanner_maxMultiplicityAt_of_witness (w := 0) (by decide)
    (fun y ↦ by fin_cases y <;> decide) (by decide)

/-- Vertex `2` of `inhomogeneousBanner` has maximum edge multiplicity `1`. -/
theorem inhomogeneousBanner_maxMultiplicityAt_two : maxMultiplicityAt inhomogeneousBanner 2 = 1 :=
  inhomogeneousBanner_maxMultiplicityAt_of_witness (w := 1) (by decide)
    (fun y ↦ by fin_cases y <;> decide) (by decide)

/-- Vertex `3` of `inhomogeneousBanner` has maximum edge multiplicity `1`. -/
theorem inhomogeneousBanner_maxMultiplicityAt_three : maxMultiplicityAt inhomogeneousBanner 3 = 1 :=
  inhomogeneousBanner_maxMultiplicityAt_of_witness (w := 2) (by decide)
    (fun y ↦ by fin_cases y <;> decide) (by decide)

/-- At vertex `0` of `inhomogeneousBanner`, `d(0) + π(0) = 4`. -/
theorem inhomogeneousBanner_local_bound_zero :
    inhomogeneousBanner.degree 0 + maxMultiplicityAt inhomogeneousBanner 0 = 4 := by
  rw [inhomogeneousBanner_degree_zero, inhomogeneousBanner_maxMultiplicityAt_zero]

/-- At vertex `1` of `inhomogeneousBanner`, `d(1) + π(1) = 5`. -/
theorem inhomogeneousBanner_local_bound_one :
    inhomogeneousBanner.degree 1 + maxMultiplicityAt inhomogeneousBanner 1 = 5 := by
  rw [inhomogeneousBanner_degree_one, inhomogeneousBanner_maxMultiplicityAt_one]

/-- At vertex `2` of `inhomogeneousBanner`, `d(2) + π(2) = 3`. -/
theorem inhomogeneousBanner_local_bound_two :
    inhomogeneousBanner.degree 2 + maxMultiplicityAt inhomogeneousBanner 2 = 3 := by
  rw [inhomogeneousBanner_degree_two, inhomogeneousBanner_maxMultiplicityAt_two]

/-- At vertex `3` of `inhomogeneousBanner`, `d(3) + π(3) = 2`. -/
theorem inhomogeneousBanner_local_bound_three :
    inhomogeneousBanner.degree 3 + maxMultiplicityAt inhomogeneousBanner 3 = 2 := by
  rw [inhomogeneousBanner_degree_three, inhomogeneousBanner_maxMultiplicityAt_three]

/-- `inhomogeneousBanner` has global maximum incidence count `Δ = 3`. -/
theorem inhomogeneousBanner_maxIncidenceCount :
    inhomogeneousBanner.maxIncidenceCount = 3 := by
  refine le_antisymm (Graph.maxIncidenceCount_le_iff.mpr fun x _ ↦ ?_) ?_
  · rw [inhomogeneousBanner_incidenceCount_eq]; fin_cases x <;> decide
  · have hle := inhomogeneousBanner.incidenceCount_le_maxIncidenceCount 1
    rwa [← inhomogeneousBanner.degree_eq_incidenceCount, inhomogeneousBanner_degree_one] at hle

/-- `inhomogeneousBanner` has global maximum edge multiplicity `π = 2`. -/
theorem inhomogeneousBanner_maxMultiplicity :
    inhomogeneousBanner.maxMultiplicity = 2 := by
  refine le_antisymm (Graph.maxMultiplicity_le_iff.mpr fun x _ y _ ↦ ?_) ?_
  · rw [inhomogeneousBanner_edgeMultiplicity_eq]; fin_cases x <;> fin_cases y <;> decide
  · have hle := inhomogeneousBanner.edgeMultiplicity_le_maxMultiplicity 0 1
    rw [inhomogeneousBanner_edgeMultiplicity_eq] at hle; exact le_trans (by decide) hle

/-- The global Vizing bound `Δ + π` of `inhomogeneousBanner` equals `5`. -/
theorem inhomogeneousBanner_global_vizing_bound :
    inhomogeneousBanner.maxIncidenceCount + inhomogeneousBanner.maxMultiplicity = 5 := by
  rw [inhomogeneousBanner_maxIncidenceCount, inhomogeneousBanner_maxMultiplicity]

/-- On edge `3` (linking `2` and `3`), the local bound `max (d(2) + π(2)) (d(3) + π(3))` equals
`3`, which is strictly smaller than the global Vizing bound `Δ + π = 5`. -/
theorem inhomogeneousBanner_edge_three_local_bound_lt_global :
    inhomogeneousBanner.IsLink 3 2 3 ∧
      max (inhomogeneousBanner.degree 2 + maxMultiplicityAt inhomogeneousBanner 2)
        (inhomogeneousBanner.degree 3 + maxMultiplicityAt inhomogeneousBanner 3) = 3 ∧
      max (inhomogeneousBanner.degree 2 + maxMultiplicityAt inhomogeneousBanner 2)
        (inhomogeneousBanner.degree 3 + maxMultiplicityAt inhomogeneousBanner 3) <
        inhomogeneousBanner.maxIncidenceCount + inhomogeneousBanner.maxMultiplicity := by
  rw [inhomogeneousBanner_local_bound_two, inhomogeneousBanner_local_bound_three,
    inhomogeneousBanner_global_vizing_bound]
  exact ⟨by decide, by decide, by decide⟩

private def mkInhomogeneousBannerColoring (c₀ c₁ c₂ c₃ : ℕ+)
    (hc₀₁ : c₀ ≠ c₁) (hc₀₂ : c₀ ≠ c₂) (hc₁₂ : c₁ ≠ c₂) (hc₂₃ : c₂ ≠ c₃) :
    inhomogeneousBanner.EdgeColoring ℕ+ :=
  Graph.EdgeColoring.mk
    (fun e ↦ if e.1 = 0 then c₀ else if e.1 = 1 then c₁ else if e.1 = 2 then c₂ else c₃) <| by
    rintro ⟨e₁, _⟩ ⟨e₂, _⟩ x hne h₁ h₂ heq
    rw [ne_eq, Subtype.ext_iff] at hne
    dsimp only at hne h₁ h₂ heq
    rw [inhomogeneousBanner_inc] at h₁ h₂
    fin_cases e₁ <;> fin_cases e₂ <;> fin_cases x <;> simp_all

private lemma mkInhomogeneousBannerColoring_apply (c₀ c₁ c₂ c₃ : ℕ+)
    (hc₀₁ : c₀ ≠ c₁) (hc₀₂ : c₀ ≠ c₂) (hc₁₂ : c₁ ≠ c₂) (hc₂₃ : c₂ ≠ c₃)
    (e : E(inhomogeneousBanner)) :
    mkInhomogeneousBannerColoring c₀ c₁ c₂ c₃ hc₀₁ hc₀₂ hc₁₂ hc₂₃ e =
      if e.1 = 0 then c₀ else if e.1 = 1 then c₁ else if e.1 = 2 then c₂ else c₃ :=
  congrFun (Graph.EdgeColoring.coe_mk _ _) e

/-- Explicit proper local edge colouring of `inhomogeneousBanner` assigning colours `1, 2, 3, 1` to
edges `0, 1, 2, 3`. -/
@[nolint defsWithUnderscore]
def inhomogeneousBannerLocalColoring : inhomogeneousBanner.EdgeColoring ℕ+ :=
  mkInhomogeneousBannerColoring 1 2 3 1 (by decide) (by decide) (by decide) (by decide)

/-- Evaluation of `inhomogeneousBannerLocalColoring`. -/
@[grind =]
theorem inhomogeneousBannerLocalColoring_apply (e : E(inhomogeneousBanner)) :
    inhomogeneousBannerLocalColoring e =
      if e.1 = 0 then 1 else if e.1 = 1 then 2 else if e.1 = 2 then 3 else 1 :=
  mkInhomogeneousBannerColoring_apply 1 2 3 1 (by decide) (by decide) (by decide) (by decide) e

/-- `inhomogeneousBannerLocalColoring` is a proper local edge colouring of `inhomogeneousBanner`
whose value on edge `3` is strictly below `Δ + π`. -/
theorem isLocalEdgeColoring_inhomogeneousBannerLocalColoring :
    IsLocalEdgeColoring inhomogeneousBanner inhomogeneousBannerLocalColoring ∧
      (inhomogeneousBannerLocalColoring ⟨3, by simp⟩ : ℕ) <
        inhomogeneousBanner.maxIncidenceCount + inhomogeneousBanner.maxMultiplicity := by
  refine ⟨isLocalEdgeColoring_iff.mpr fun ⟨e, he⟩ x y hxy ↦ ?_, ?_⟩
  · rw [inhomogeneousBannerLocalColoring_apply]
    dsimp only at hxy ⊢
    rw [inhomogeneousBanner_isLink] at hxy
    rcases hxy with h01 | h2 | h3
    · rcases h01 with ⟨rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (rw [inhomogeneousBanner_local_bound_zero, inhomogeneousBanner_local_bound_one];
          split_ifs <;> decide)
    · rcases h2 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (rw [inhomogeneousBanner_local_bound_one, inhomogeneousBanner_local_bound_two];
          split_ifs <;> decide)
    · rcases h3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (rw [inhomogeneousBanner_local_bound_two, inhomogeneousBanner_local_bound_three];
          split_ifs <;> decide)
  · rw [inhomogeneousBannerLocalColoring_apply, inhomogeneousBanner_global_vizing_bound]
    dsimp only
    decide

/-- Proper global `(Δ + π)`-bounded edge colouring of `inhomogeneousBanner` assigning colours
`1, 2, 3, 5` to edges `0, 1, 2, 3`, violating the locality bound on edge `3`. -/
@[nolint defsWithUnderscore]
def inhomogeneousBannerGlobalColoring : inhomogeneousBanner.EdgeColoring ℕ+ :=
  mkInhomogeneousBannerColoring 1 2 3 5 (by decide) (by decide) (by decide) (by decide)

/-- Evaluation of `inhomogeneousBannerGlobalColoring`. -/
@[grind =]
theorem inhomogeneousBannerGlobalColoring_apply (e : E(inhomogeneousBanner)) :
    inhomogeneousBannerGlobalColoring e =
      if e.1 = 0 then 1 else if e.1 = 1 then 2 else if e.1 = 2 then 3 else 5 :=
  mkInhomogeneousBannerColoring_apply 1 2 3 5 (by decide) (by decide) (by decide) (by decide) e

/-- Strict separation between global Vizing `(Δ + π)`-colourings and local edge colourings on
`inhomogeneousBanner`: `inhomogeneousBannerGlobalColoring` takes values in `{1, ..., Δ + π}` on
every edge, yet is not a local edge colouring. -/
theorem inhomogeneousBannerGlobalColoring_le_global_and_not_local :
    (∀ e : E(inhomogeneousBanner),
      (inhomogeneousBannerGlobalColoring e : ℕ) ≤
        inhomogeneousBanner.maxIncidenceCount + inhomogeneousBanner.maxMultiplicity) ∧
    ¬ IsLocalEdgeColoring inhomogeneousBanner inhomogeneousBannerGlobalColoring := by
  rw [inhomogeneousBanner_global_vizing_bound]
  refine ⟨fun ⟨e, _⟩ ↦ ?_, fun hloc ↦ ?_⟩
  · rw [inhomogeneousBannerGlobalColoring_apply]
    split_ifs <;> decide
  · have hlink : inhomogeneousBanner.IsLink (⟨3, by simp⟩ : E(inhomogeneousBanner)).1 2 3 := by
      dsimp only; decide
    have hle := isLocalEdgeColoring_iff.mp hloc hlink
    rw [inhomogeneousBannerGlobalColoring_apply, inhomogeneousBanner_local_bound_two,
      inhomogeneousBanner_local_bound_three] at hle
    dsimp only at hle
    exact absurd hle (by decide)

end InhomogeneousBanner

end Papers.arxiv_2306_04173
