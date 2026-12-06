module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00434.ProductUnion
public import Papers.arxiv_2308_00434.ProductUnionRouting
import Papers.arxiv_2308_00434.CommonODReduction
import Papers.arxiv_2308_00434.ProductUnionCongruence

/-!
# Series-Parallel Routing Characterization of Product-Union Games (Theorem 27)

Formalization of Theorem 27 forward and repaired single-commodity converse results from Section 5
of Roberto Cominetti, Valerio Dose, and Marco Scarsini, *"Monotonicity of Equilibria in Nonatomic
Congestion Games"* (`arXiv:2308.00434v2`), under standard Lean axioms. The common-OD reduction and
Remark 29 parallel-link characterization live in `Papers.arxiv_2308_00434.CommonODReduction`, and
game-equivalence transport and congruence under product and union live in
`Papers.arxiv_2308_00434.ProductUnionCongruence`.

## Main declarations

- Theorem 27 forward: `singletonCRG`, `seriesCRG`, `parallelCRG`,
  `exists_commonOD_routing_equiv_of_isProductUnionGame`,
  `exists_commonOD_routing_equiv_of_isCarrierProductUnionGame`.
- Theorem 27 single-commodity converse: `isEquivalentGame_isProductUnionGame_of_subsingleton`,
  `hasMES_of_subsingleton_of_seriesParallel_of_fixed_and_exchange`.

## Source correspondence

- Section 5, Theorem 27.

## Formalization Notes

- Theorem 27 states its routing converse without
  restricting to a single commodity (`|H| = 1`); under `[Subsingleton H]` the converse holds
  (`isEquivalentGame_isProductUnionGame_of_subsingleton`), whereas the multi-commodity converse
  fails (`Theorem11Counterexample.lean`).
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators
open CongestionGame
attribute [local instance] Classical.propDecidable
universe u v w

/-! ### Forward Routing Characterization of Product-Union Games -/

section Theorem11Forward

open ConstrainedRoutingGame

private theorem isSeriesParallelSubgraph_map {V E V' E' : Type*}
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    (fV : V → V') (fE : E → E') (hfV : Function.Injective fV) (hfE : Function.Injective fE)
    {verts : Set V} {edges : Set E} {O D : V}
    (hsrc : ∀ e ∈ edges, G'.src (fE e) = fV (G.src e))
    (hdst : ∀ e ∈ edges, G'.tgt (fE e) = fV (G.tgt e))
    (hSP : IsSeriesParallelSubgraph G verts edges O D) :
    IsSeriesParallelSubgraph G' (fV '' verts) (fE '' edges) (fV O) (fV D) := by
  induction hSP with
  | @parallel _ _ _ hne hedges hsrc₀ hdst₀ =>
    rw [Set.image_pair]; exact IsSeriesParallelSubgraph.parallel (hfV.ne hne) (hedges.image fE)
      (by rintro _ ⟨e, he, rfl⟩; rw [hsrc e he, hsrc₀ e he])
      (by rintro _ ⟨e, he, rfl⟩; rw [hdst e he, hdst₀ e he])
  | @series _ _ _ _ _ _ _ _ _ hV hE ih₁ ih₂ =>
    rw [Set.image_union, Set.image_union]; exact IsSeriesParallelSubgraph.series
      (ih₁ (fun _ he ↦ hsrc _ (Or.inl he)) (fun _ he ↦ hdst _ (Or.inl he)))
      (ih₂ (fun _ he ↦ hsrc _ (Or.inr he)) (fun _ he ↦ hdst _ (Or.inr he)))
      (by rw [← Set.image_inter hfV, hV, Set.image_singleton])
      ((Set.disjoint_image_iff hfE).mpr hE)
  | @parallelComp _ _ _ _ _ _ _ _ hV hE ih₁ ih₂ =>
    rw [Set.image_union, Set.image_union]; exact IsSeriesParallelSubgraph.parallelComp
      (ih₁ (fun _ he ↦ hsrc _ (Or.inl he)) (fun _ he ↦ hdst _ (Or.inl he)))
      (ih₂ (fun _ he ↦ hsrc _ (Or.inr he)) (fun _ he ↦ hdst _ (Or.inr he)))
      (by rw [← Set.image_inter hfV, hV, Set.image_pair]) ((Set.disjoint_image_iff hfE).mpr hE)

private theorem toFinset_append_map {E₁ E₂ : Type*} [DecidableEq E₁] [DecidableEq E₂]
    (a : List E₁) (b : List E₂) :
    (a.map Sum.inl ++ b.map Sum.inr).toFinset = joinStrat a.toFinset b.toFinset := by
  ext (e₁ | e₂) <;> simp

private theorem disjoint_range_sum {E₁ E₂ : Type*} :
    Disjoint (Set.range (Sum.inl : E₁ → E₁ ⊕ E₂)) (Set.range (Sum.inr : E₂ → E₁ ⊕ E₂)) :=
  Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Sum.inl_ne_inr (h₁.trans h₂.symm)

private theorem range_sum_union {E₁ E₂ : Type*} :
    Set.range (Sum.inl : E₁ → E₁ ⊕ E₂) ∪ Set.range (Sum.inr : E₂ → E₁ ⊕ E₂) = Set.univ := by
  ext (e₁ | e₂) <;> simp

private theorem map_tgt_eq_of_walkVertices {V E V' E' : Type*} {G : DirectedMultigraph V E}
    (G' : DirectedMultigraph V' E') (fV : V → V') (fE : E → E')
    (htgt : ∀ e, G'.tgt (fE e) = fV (G.tgt e)) {O : V} {p q : List E}
    (h : walkVertices G O p = walkVertices G O q) :
    (p.map fE).map G'.tgt = (q.map fE).map G'.tgt := by
  rw [walkVertices_def, walkVertices_def] at h
  simpa [List.map_map, Function.comp_def, htgt] using
    congrArg (List.map fV) (List.tail_eq_of_cons_eq h)

/-- Two-terminal parallel-link constrained routing game representing a singleton congestion game
`G`, with dummy zero-cost edge `none` ensuring a nonempty edge type even when `R` is empty. -/
def singletonCRG {R : Type u} {H : Type v} [DecidableEq R]
    (G : CongestionGame R H) (_hSing : G.IsSingletonGame) :
    ConstrainedRoutingGame (PUnit.{u + 1} ⊕ PUnit.{u + 1}) (Option R) H where
  graph := ⟨fun _ ↦ Sum.inl PUnit.unit, fun _ ↦ Sum.inr PUnit.unit⟩
  cost | none => fun _ ↦ 0 | some r => G.cost r
  cost_continuousOn | none => continuousOn_const | some r => G.cost_continuousOn r
  cost_monotoneOn | none => monotoneOn_const | some r => G.cost_monotoneOn r
  cost_nonneg | none => fun _ _ ↦ le_rfl | some r => G.cost_nonneg r
  origin _ := Sum.inl PUnit.unit; destination _ := Sum.inr PUnit.unit
  routes h := (G.singletonResources h).image (fun r ↦ [some r])
  routes_nonempty h := (_hSing.singletonResources_nonempty h).image _
  routes_isDirectedPath _ _ hp := by
    rw [isDirectedPath_def]
    rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩
    refine ⟨(isDirectedWalk_singleton_iff _ _ _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    simp [walkVertices_def]
  routes_ne_nil _ _ hp := by
    rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩
    simp
  routes_toFinset_injOn _ _ hp₁ _ hp₂ hfin := by
    rcases Finset.mem_image.mp hp₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨r₂, _, rfl⟩
    have hm : some r₁ ∈ ([some r₂] : List (Option R)).toFinset := by rw [← hfin]; simp
    simp only [List.mem_toFinset, List.mem_singleton, Option.some.injEq] at hm; rw [hm]

@[simp] theorem singletonCRG_routes {R : Type u} {H : Type v} [DecidableEq R]
    (G : CongestionGame R H) (hSing : G.IsSingletonGame) (h : H) :
    (singletonCRG G hSing).routes h = (G.singletonResources h).image (fun r ↦ [some r]) := by rfl

/-- `singletonCRG G hSing` is a common-OD constrained routing game. -/
theorem singletonCRG_isCommonOD {R : Type u} {H : Type v} [DecidableEq R]
    (G : CongestionGame R H) (hSing : G.IsSingletonGame) :
    (singletonCRG G hSing).IsCommonOD (Sum.inl PUnit.unit) (Sum.inr PUnit.unit) :=
  (isCommonOD_def _ _ _).mpr fun _ ↦ ⟨rfl, rfl⟩

/-- The underlying graph of `singletonCRG G hSing` is series-parallel. -/
theorem singletonCRG_isSeriesParallelGraph {R : Type u} {H : Type v} [DecidableEq R]
    (G : CongestionGame R H) (hSing : G.IsSingletonGame) :
    IsSeriesParallelGraph (singletonCRG G hSing).graph
      (Sum.inl PUnit.unit) (Sum.inr PUnit.unit) := by
  rw [isSeriesParallelGraph_def, show (Set.univ : Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) =
      {Sum.inl PUnit.unit, Sum.inr PUnit.unit} from by ext (⟨⟩ | ⟨⟩) <;> simp]
  exact IsSeriesParallelSubgraph.parallel Sum.inl_ne_inr ⟨none, Set.mem_univ _⟩
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `singletonCRG G hSing` satisfies fixed vertex sequences. -/
theorem singletonCRG_hasFixedVertexSequence {R : Type u} {H : Type v} [DecidableEq R]
    (G : CongestionGame R H) (hSing : G.IsSingletonGame) :
    (singletonCRG G hSing).HasFixedVertexSequence := by
  rw [hasFixedVertexSequence_def]; rintro _ _ hp₁ _ hp₂
  simp only [singletonCRG_routes, Finset.mem_image] at hp₁ hp₂
  rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, rfl⟩; simp [walkVertices_def, singletonCRG]

/-- `singletonCRG G hSing` satisfies edge-exchange closure. -/
theorem singletonCRG_hasEdgeExchangeClosure {R : Type u} {H : Type v} [DecidableEq R]
    (G : CongestionGame R H) (hSing : G.IsSingletonGame) :
    (singletonCRG G hSing).HasEdgeExchangeClosure := by
  rw [hasEdgeExchangeClosure_def]; intro _ _ hp₁ _ hp₂ ⟨i, hi⟩ ⟨j, hj⟩ _ _
  simp only [singletonCRG_routes, Finset.mem_image] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨r₂, hr₂, rfl⟩
  cases i <;> [skip; simp at hi]; cases j <;> [skip; simp at hj]; exact ⟨r₂, hr₂, rfl⟩

/-- Explicit equivalence between a singleton congestion game `G` and
`(singletonCRG G hSing).toCongestionGame`. -/
noncomputable def singletonCRGEquiv {R : Type u} {H : Type v}
    [Fintype H] [DecidableEq R] (G : CongestionGame R H) (hSing : G.IsSingletonGame) :
    GameEquiv G (singletonCRG G hSing).toCongestionGame :=
  gameEquivOfEmbedding (Equiv.refl H) ⟨Option.some, Option.some_injective R⟩
    (fun _ _ ↦ by simp [toCongestionGame_cost, singletonCRG]) fun h ↦ by
    ext s'; simp only [Equiv.refl_apply, toCongestionGame_strategies, singletonCRG_routes,
      Finset.mem_image]
    exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hp⟩ ↦ ⟨{r}, (hSing.singleton_mem_strategies_iff h r).mpr hr,
        by rw [← hp]; ext (x | x) <;> simp⟩,
      fun ⟨s, hs, hss⟩ ↦ let ⟨r, hr, hsr⟩ := (hSing.mem_strategies_iff h s).mp hs
        ⟨[some r], ⟨r, hr, rfl⟩, by rw [← hss, hsr]; ext (x | x) <;> simp⟩⟩

/-- Canonical map of left component vertices into `Option ({v₁ // v₁ ≠ D₁} ⊕ {v₂ // v₂ ≠ O₂})`,
sending `D₁` to `none`. -/
noncomputable def seriesGlueL {V₁ V₂ : Type*} (D₁ : V₁) (_O₂ : V₂) (v₁ : V₁) :
    Option ({v₁ : V₁ // v₁ ≠ D₁} ⊕ {v₂ : V₂ // v₂ ≠ _O₂}) :=
  if h : v₁ = D₁ then none else some (Sum.inl ⟨v₁, h⟩)

/-- Canonical map of right component vertices into `Option ({v₁ // v₁ ≠ D₁} ⊕ {v₂ // v₂ ≠ O₂})`,
sending `O₂` to `none`. -/
noncomputable def seriesGlueR {V₁ V₂ : Type*} (_D₁ : V₁) (O₂ : V₂) (v₂ : V₂) :
    Option ({v₁ : V₁ // v₁ ≠ _D₁} ⊕ {v₂ : V₂ // v₂ ≠ O₂}) :=
  if h : v₂ = O₂ then none else some (Sum.inr ⟨v₂, h⟩)

@[simp] theorem seriesGlueL_self {V₁ V₂ : Type*} (D₁ : V₁) (O₂ : V₂) :
    seriesGlueL D₁ O₂ D₁ = none := by simp [seriesGlueL]

@[simp] theorem seriesGlueR_self {V₁ V₂ : Type*} (D₁ : V₁) (O₂ : V₂) :
    seriesGlueR D₁ O₂ O₂ = none := by simp [seriesGlueR]

private theorem seriesGlueL_injective {V₁ V₂ : Type*} (D₁ : V₁) (O₂ : V₂) :
    Function.Injective (seriesGlueL D₁ O₂) := fun a b h ↦ by
  by_cases ha : a = D₁ <;> by_cases hb : b = D₁ <;> simp_all [seriesGlueL]

private theorem seriesGlueR_injective {V₁ V₂ : Type*} (D₁ : V₁) (O₂ : V₂) :
    Function.Injective (seriesGlueR D₁ O₂) := fun a b h ↦ by
  by_cases ha : a = O₂ <;> by_cases hb : b = O₂ <;> simp_all [seriesGlueR]

private theorem seriesGlueL_eq_seriesGlueR_iff {V₁ V₂ : Type*} (D₁ : V₁) (O₂ : V₂)
    (v₁ : V₁) (v₂ : V₂) : seriesGlueL D₁ O₂ v₁ = seriesGlueR D₁ O₂ v₂ ↔ v₁ = D₁ ∧ v₂ = O₂ := by
  by_cases h₁ : v₁ = D₁ <;> by_cases h₂ : v₂ = O₂ <;> simp [seriesGlueL, seriesGlueR, h₁, h₂]

private theorem range_seriesGlue_inter {V₁ V₂ : Type*} (D₁ : V₁) (O₂ : V₂) :
    Set.range (seriesGlueL D₁ O₂) ∩ Set.range (seriesGlueR D₁ O₂) = {none} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ ↦ by
      rw [← hv₁, ((seriesGlueL_eq_seriesGlueR_iff D₁ O₂ v₁ v₂).mp (hv₁.trans hv₂.symm)).1,
        seriesGlueL_self],
    fun hx ↦ hx ▸ ⟨⟨D₁, seriesGlueL_self D₁ O₂⟩, ⟨O₂, seriesGlueR_self D₁ O₂⟩⟩⟩

private theorem range_seriesGlue_union {V₁ V₂ : Type*} (D₁ : V₁) (O₂ : V₂) :
    Set.range (seriesGlueL D₁ O₂) ∪ Set.range (seriesGlueR D₁ O₂) = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  rcases x with _ | (⟨v₁, hv₁⟩ | ⟨v₂, hv₂⟩)
  · exact Or.inl ⟨D₁, seriesGlueL_self D₁ O₂⟩
  · exact Or.inl ⟨v₁, by simp [seriesGlueL, hv₁]⟩
  · exact Or.inr ⟨v₂, by simp [seriesGlueR, hv₂]⟩

private noncomputable def seriesGraph {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : DirectedMultigraph V₁ E₁) (G₂ : DirectedMultigraph V₂ E₂) (D₁ : V₁) (O₂ : V₂) :
    DirectedMultigraph (Option ({v₁ : V₁ // v₁ ≠ D₁} ⊕ {v₂ : V₂ // v₂ ≠ O₂})) (E₁ ⊕ E₂) where
  src := Sum.elim (seriesGlueL D₁ O₂ ∘ G₁.src) (seriesGlueR D₁ O₂ ∘ G₂.src)
  tgt := Sum.elim (seriesGlueL D₁ O₂ ∘ G₁.tgt) (seriesGlueR D₁ O₂ ∘ G₂.tgt)

/-- Series composition of two common-OD constrained routing games `R₁` and `R₂`, identifying
`D₁` and `O₂` at `none`. -/
noncomputable def seriesCRG {V₁ E₁ H₁ V₂ E₂ H₂ : Type*} [DecidableEq E₁] [DecidableEq E₂]
    (R₁ : ConstrainedRoutingGame V₁ E₁ H₁) (R₂ : ConstrainedRoutingGame V₂ E₂ H₂)
    (O₁ D₁ : V₁) (O₂ D₂ : V₂) (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂) :
    ConstrainedRoutingGame (Option ({v₁ : V₁ // v₁ ≠ D₁} ⊕ {v₂ : V₂ // v₂ ≠ O₂}))
      (E₁ ⊕ E₂) (H₁ × H₂) where
  graph := seriesGraph R₁.graph R₂.graph D₁ O₂; cost := Sum.elim R₁.cost R₂.cost
  cost_continuousOn := Sum.rec R₁.cost_continuousOn R₂.cost_continuousOn
  cost_monotoneOn := Sum.rec R₁.cost_monotoneOn R₂.cost_monotoneOn
  cost_nonneg := Sum.rec R₁.cost_nonneg R₂.cost_nonneg
  origin _ := seriesGlueL D₁ O₂ O₁; destination _ := seriesGlueR D₁ O₂ D₂
  routes p := (R₁.routes p.1 ×ˢ R₂.routes p.2).image (fun q ↦ q.1.map Sum.inl ++ q.2.map Sum.inr)
  routes_nonempty p := ((R₁.routes_nonempty p.1).product (R₂.routes_nonempty p.2)).image _
  routes_isDirectedPath p _ hr := by
    rcases Finset.mem_image.mp hr with ⟨⟨q₁, q₂⟩, hq, rfl⟩; rw [Finset.mem_product] at hq
    have hdp₁ := R₁.routes_isDirectedPath p.1 q₁ hq.1
    have hdp₂ := R₂.routes_isDirectedPath p.2 q₂ hq.2
    rw [isDirectedPath_def] at hdp₁ hdp₂ ⊢
    rcases hdp₁ with ⟨hw₁, hnd₁⟩
    rcases hdp₂ with ⟨hw₂, hnd₂⟩
    rw [hOD₁.origin_eq p.1, hOD₁.destination_eq p.1] at hw₁
    rw [hOD₂.origin_eq p.2, hOD₂.destination_eq p.2] at hw₂
    refine ⟨(seriesGlueL_self D₁ O₂ ▸ hw₁.map (G' := seriesGraph R₁.graph R₂.graph D₁ O₂)
        (seriesGlueL D₁ O₂) Sum.inl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).append
      (seriesGlueR_self D₁ O₂ ▸ hw₂.map (G' := seriesGraph R₁.graph R₂.graph D₁ O₂)
        (seriesGlueR D₁ O₂) Sum.inr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)), ?_⟩
    rw [walkVertices_append]
    have hwv₁ : walkVertices (seriesGraph R₁.graph R₂.graph D₁ O₂)
        (seriesGlueL D₁ O₂ O₁) (q₁.map Sum.inl) =
        (walkVertices R₁.graph (R₁.origin p.1) q₁).map (seriesGlueL D₁ O₂) := by
      simp only [walkVertices_def, hOD₁.origin_eq p.1, List.map_cons, List.map_map]
      rfl
    have hwv₂ : (q₂.map Sum.inr).map (seriesGraph R₁.graph R₂.graph D₁ O₂).tgt =
        (q₂.map R₂.graph.tgt).map (seriesGlueR D₁ O₂) := by
      rw [List.map_map, List.map_map]
      rfl
    rw [hwv₁, hwv₂]
    have hnd₂' := hnd₂
    rw [walkVertices_def, List.nodup_cons, hOD₂.origin_eq p.2] at hnd₂'
    refine (hnd₁.map (seriesGlueL_injective D₁ O₂)).append
      (hnd₂'.2.map (seriesGlueR_injective D₁ O₂)) fun v hv₁ hv₂ ↦ ?_
    rcases List.mem_map.mp hv₁ with ⟨v₁, _, rfl⟩
    rcases List.mem_map.mp hv₂ with ⟨v₂, hv₂_mem, hv_eq⟩
    exact hnd₂'.1 (((seriesGlueL_eq_seriesGlueR_iff D₁ O₂ v₁ v₂).mp hv_eq.symm).2 ▸ hv₂_mem)
  routes_ne_nil p _ hr := by
    rcases Finset.mem_image.mp hr with ⟨⟨q₁, q₂⟩, hq, rfl⟩
    rw [Finset.mem_product] at hq
    intro hnil
    exact R₁.routes_ne_nil p.1 q₁ hq.1 (by simpa using (List.append_eq_nil_iff.mp hnil).1)
  routes_toFinset_injOn p _ hr₁ _ hr₂ hfin := by
    rcases Finset.mem_image.mp hr₁ with ⟨⟨q₁, q₂⟩, hq, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨⟨s₁, s₂⟩, hs, rfl⟩
    rw [Finset.mem_product] at hq hs; rw [toFinset_append_map, toFinset_append_map] at hfin
    obtain ⟨hf₁, hf₂⟩ := Prod.mk.inj (joinStrat_injective hfin)
    rw [R₁.routes_toFinset_injOn p.1 hq.1 hs.1 hf₁, R₂.routes_toFinset_injOn p.2 hq.2 hs.2 hf₂]

/-- `seriesCRG` is a common-OD constrained routing game with origin `seriesGlueL D₁ O₂ O₁`
and destination `seriesGlueR D₁ O₂ D₂`. -/
theorem seriesCRG_isCommonOD {V₁ E₁ H₁ V₂ E₂ H₂ : Type*} [DecidableEq E₁] [DecidableEq E₂]
    (R₁ : ConstrainedRoutingGame V₁ E₁ H₁) (R₂ : ConstrainedRoutingGame V₂ E₂ H₂)
    (O₁ D₁ : V₁) (O₂ D₂ : V₂) (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂) :
    (seriesCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂).IsCommonOD
      (seriesGlueL D₁ O₂ O₁) (seriesGlueR D₁ O₂ D₂) :=
  (isCommonOD_def _ _ _).mpr fun _ ↦ ⟨rfl, rfl⟩

/-- Series composition preserves `IsSeriesParallelGraph`. -/
theorem seriesCRG_isSeriesParallelGraph {V₁ E₁ H₁ V₂ E₂ H₂ : Type*}
    [DecidableEq E₁] [DecidableEq E₂] (R₁ : ConstrainedRoutingGame V₁ E₁ H₁)
    (R₂ : ConstrainedRoutingGame V₂ E₂ H₂) (O₁ D₁ : V₁) (O₂ D₂ : V₂)
    (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂)
    (hSP₁ : IsSeriesParallelGraph R₁.graph O₁ D₁) (hSP₂ : IsSeriesParallelGraph R₂.graph O₂ D₂) :
    IsSeriesParallelGraph (seriesCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂).graph
      (seriesGlueL D₁ O₂ O₁) (seriesGlueR D₁ O₂ D₂) := by
  rw [isSeriesParallelGraph_def] at hSP₁ hSP₂ ⊢
  set G' := (seriesCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂).graph
  have hm₁ := isSeriesParallelSubgraph_map (G' := G') (seriesGlueL D₁ O₂)
    (Sum.inl : E₁ → E₁ ⊕ E₂) (seriesGlueL_injective D₁ O₂) Sum.inl_injective
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hSP₁
  have hm₂ := isSeriesParallelSubgraph_map (G' := G') (seriesGlueR D₁ O₂)
    (Sum.inr : E₂ → E₁ ⊕ E₂) (seriesGlueR_injective D₁ O₂) Sum.inr_injective
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hSP₂
  simp only [Set.image_univ, seriesGlueL_self, seriesGlueR_self] at hm₁ hm₂
  rw [← range_seriesGlue_union D₁ O₂, ← range_sum_union (E₁ := E₁) (E₂ := E₂)]
  exact IsSeriesParallelSubgraph.series hm₁ hm₂ (range_seriesGlue_inter D₁ O₂) disjoint_range_sum

/-- Series composition preserves `HasFixedVertexSequence`. -/
theorem seriesCRG_hasFixedVertexSequence {V₁ E₁ H₁ V₂ E₂ H₂ : Type*}
    [DecidableEq E₁] [DecidableEq E₂] (R₁ : ConstrainedRoutingGame V₁ E₁ H₁)
    (R₂ : ConstrainedRoutingGame V₂ E₂ H₂) (O₁ D₁ : V₁) (O₂ D₂ : V₂)
    (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂)
    (hFixed₁ : R₁.HasFixedVertexSequence) (hFixed₂ : R₂.HasFixedVertexSequence) :
    (seriesCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂).HasFixedVertexSequence := by
  rw [hasFixedVertexSequence_def] at hFixed₁ hFixed₂ ⊢; rintro ⟨h₁, h₂⟩ _ hp _ hq
  rcases Finset.mem_image.mp hp with ⟨⟨p₁, p₂⟩, hp₁₂, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨⟨q₁, q₂⟩, hq₁₂, rfl⟩; rw [Finset.mem_product] at hp₁₂ hq₁₂
  have h₁' := map_tgt_eq_of_walkVertices (seriesCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂).graph
    (seriesGlueL D₁ O₂) (Sum.inl : E₁ → E₁ ⊕ E₂) (fun _ ↦ rfl)
    (hOD₁.origin_eq h₁ ▸ hFixed₁ h₁ p₁ hp₁₂.1 q₁ hq₁₂.1)
  have h₂' := map_tgt_eq_of_walkVertices (seriesCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂).graph
    (seriesGlueR D₁ O₂) (Sum.inr : E₂ → E₁ ⊕ E₂) (fun _ ↦ rfl)
    (hOD₂.origin_eq h₂ ▸ hFixed₂ h₂ p₂ hp₁₂.2 q₂ hq₁₂.2)
  change walkVertices _ (seriesGlueL D₁ O₂ O₁) _ = walkVertices _ (seriesGlueL D₁ O₂ O₁) _
  simp only [walkVertices_def, List.map_append] at h₁' h₂' ⊢; rw [h₁', h₂']

/-- Series composition preserves `HasEdgeExchangeClosure` when the left component graph is
series-parallel. -/
theorem seriesCRG_hasEdgeExchangeClosure {V₁ E₁ H₁ V₂ E₂ H₂ : Type*}
    [DecidableEq E₁] [DecidableEq E₂] (R₁ : ConstrainedRoutingGame V₁ E₁ H₁)
    (R₂ : ConstrainedRoutingGame V₂ E₂ H₂) (O₁ D₁ : V₁) (O₂ D₂ : V₂)
    (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂)
    (hSP₁ : IsSeriesParallelGraph R₁.graph O₁ D₁)
    (hExch₁ : R₁.HasEdgeExchangeClosure) (hExch₂ : R₂.HasEdgeExchangeClosure) :
    (seriesCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂).HasEdgeExchangeClosure := by
  rw [hasEdgeExchangeClosure_def] at hExch₁ hExch₂ ⊢; rw [isSeriesParallelGraph_def] at hSP₁
  rintro ⟨h₁, h₂⟩ _ hp _ hq i j hsrc hdst
  rcases Finset.mem_image.mp hp with ⟨⟨p₁, p₂⟩, hp₁₂, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨⟨q₁, q₂⟩, hq₁₂, rfl⟩; rw [Finset.mem_product] at hp₁₂ hq₁₂
  dsimp only [seriesCRG, seriesGraph] at hsrc hdst ⊢; simp only [Fin.getElem_fin] at hsrc hdst ⊢
  by_cases hi : i.1 < p₁.length <;> by_cases hj : j.1 < q₁.length
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_map,
      List.getElem_append_left (by simpa using hj), List.getElem_map] at hsrc hdst
    exact Finset.mem_image.mpr ⟨(p₁.set i.1 q₁[j.1], p₂), Finset.mem_product.mpr
      ⟨hExch₁ h₁ p₁ hp₁₂.1 q₁ hq₁₂.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩
        (seriesGlueL_injective D₁ O₂ hsrc) (seriesGlueL_injective D₁ O₂ hdst), hp₁₂.2⟩,
      by dsimp; rw [List.getElem_append_left (by simpa using hj), List.getElem_map,
        List.set_append_left _ _ (by simpa using hi), List.map_set]⟩
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_map,
      List.getElem_append_right (by simpa using not_lt.mp hj), List.getElem_map] at hsrc
    exact False.elim ((hSP₁.edge_endpoints (Set.mem_univ (p₁[i.1]'hi))).2.2.1
      ((seriesGlueL_eq_seriesGlueR_iff D₁ O₂ _ _).mp hsrc).1)
  · rw [List.getElem_append_right (by simpa using not_lt.mp hi), List.getElem_map,
      List.getElem_append_left (by simpa using hj), List.getElem_map] at hsrc
    exact False.elim ((hSP₁.edge_endpoints (Set.mem_univ (q₁[j.1]'hj))).2.2.1
      ((seriesGlueL_eq_seriesGlueR_iff D₁ O₂ _ _).mp hsrc.symm).1)
  · have hi₂ : i.1 - p₁.length < p₂.length := by have := i.2; simp at this; omega
    have hj₂ : j.1 - q₁.length < q₂.length := by have := j.2; simp at this; omega
    rw [List.getElem_append_right (by simpa using not_lt.mp hi), List.getElem_map,
      List.getElem_append_right (by simpa using not_lt.mp hj), List.getElem_map] at hsrc hdst
    simp only [List.length_map] at hsrc hdst
    exact Finset.mem_image.mpr ⟨(p₁, p₂.set (i.1 - p₁.length) (q₂[j.1 - q₁.length]'hj₂)),
      Finset.mem_product.mpr ⟨hp₁₂.1, hExch₂ h₂ p₂ hp₁₂.2 q₂ hq₁₂.2 ⟨i.1 - p₁.length, hi₂⟩
        ⟨j.1 - q₁.length, hj₂⟩ (seriesGlueR_injective D₁ O₂ hsrc)
        (seriesGlueR_injective D₁ O₂ hdst)⟩,
      by dsimp; rw [List.getElem_append_right (by simpa using not_lt.mp hj), List.getElem_map,
        List.set_append_right _ _ (by simpa using not_lt.mp hi)]; simp⟩

/-- Explicit game equivalence between `productGame R₁.toCongestionGame R₂.toCongestionGame` and
`(seriesCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂).toCongestionGame`. -/
noncomputable def seriesCRGEquiv {V₁ E₁ H₁ V₂ E₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq E₁] [DecidableEq E₂]
    (R₁ : ConstrainedRoutingGame V₁ E₁ H₁) (R₂ : ConstrainedRoutingGame V₂ E₂ H₂)
    (O₁ D₁ : V₁) (O₂ D₂ : V₂) (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂) :
    GameEquiv (productGame R₁.toCongestionGame R₂.toCongestionGame)
      (seriesCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂).toCongestionGame :=
  gameEquivOfEq (fun r _ ↦ by cases r <;> simp [toCongestionGame_cost, productGame_cost,
      seriesCRG]) fun ⟨h₁, h₂⟩ ↦ by
    ext s; simp only [toCongestionGame_strategies, seriesCRG, productGame_strategies,
      Finset.mem_image, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨_, ⟨p₁, p₂, ⟨hp₁, hp₂⟩, rfl⟩, hq⟩ ↦ ⟨p₁.toFinset, p₂.toFinset,
        ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩⟩, hq ▸ (toFinset_append_map p₁ p₂).symm⟩,
      fun ⟨_, _, ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩⟩, hs⟩ ↦
        ⟨p₁.map Sum.inl ++ p₂.map Sum.inr, ⟨p₁, p₂, ⟨hp₁, hp₂⟩, rfl⟩,
          hs ▸ toFinset_append_map p₁ p₂⟩⟩

/-- Common origin vertex in the parallel composition of two graphs. -/
def parO {V₁ : Type u} {V₂ : Type w} {O₁ D₁ : V₁} {O₂ D₂ : V₂} :
    (PUnit.{max u w + 1} ⊕ PUnit.{max u w + 1}) ⊕
      ({v₁ : V₁ // v₁ ≠ O₁ ∧ v₁ ≠ D₁} ⊕ {v₂ : V₂ // v₂ ≠ O₂ ∧ v₂ ≠ D₂}) :=
  Sum.inl (Sum.inl PUnit.unit)

/-- Common destination vertex in the parallel composition of two graphs. -/
def parD {V₁ : Type u} {V₂ : Type w} {O₁ D₁ : V₁} {O₂ D₂ : V₂} :
    (PUnit.{max u w + 1} ⊕ PUnit.{max u w + 1}) ⊕
      ({v₁ : V₁ // v₁ ≠ O₁ ∧ v₁ ≠ D₁} ⊕ {v₂ : V₂ // v₂ ≠ O₂ ∧ v₂ ≠ D₂}) :=
  Sum.inl (Sum.inr PUnit.unit)

/-- Canonical map of left component vertices into the parallel-composition vertex type. -/
noncomputable def parGlueL {V₁ : Type u} {V₂ : Type w} (O₁ D₁ : V₁) (O₂ D₂ : V₂) (v₁ : V₁) :
    (PUnit.{max u w + 1} ⊕ PUnit.{max u w + 1}) ⊕
      ({v₁ : V₁ // v₁ ≠ O₁ ∧ v₁ ≠ D₁} ⊕ {v₂ : V₂ // v₂ ≠ O₂ ∧ v₂ ≠ D₂}) :=
  if hO : v₁ = O₁ then parO else if hD : v₁ = D₁ then parD else Sum.inr (Sum.inl ⟨v₁, hO, hD⟩)

/-- Canonical map of right component vertices into the parallel-composition vertex type. -/
noncomputable def parGlueR {V₁ : Type u} {V₂ : Type w} (O₁ D₁ : V₁) (O₂ D₂ : V₂) (v₂ : V₂) :
    (PUnit.{max u w + 1} ⊕ PUnit.{max u w + 1}) ⊕
      ({v₁ : V₁ // v₁ ≠ O₁ ∧ v₁ ≠ D₁} ⊕ {v₂ : V₂ // v₂ ≠ O₂ ∧ v₂ ≠ D₂}) :=
  if hO : v₂ = O₂ then parO else if hD : v₂ = D₂ then parD else Sum.inr (Sum.inr ⟨v₂, hO, hD⟩)

@[simp] theorem parGlueL_origin {V₁ : Type u} {V₂ : Type w} (O₁ D₁ : V₁) (O₂ D₂ : V₂) :
    parGlueL O₁ D₁ O₂ D₂ O₁ = parO := by simp [parGlueL]

@[simp] theorem parGlueL_destination {V₁ : Type u} {V₂ : Type w} {O₁ D₁ : V₁} (O₂ D₂ : V₂)
    (hne : O₁ ≠ D₁) : parGlueL O₁ D₁ O₂ D₂ D₁ = parD := by simp [parGlueL, hne.symm]

@[simp] theorem parGlueR_origin {V₁ : Type u} {V₂ : Type w} (O₁ D₁ : V₁) (O₂ D₂ : V₂) :
    parGlueR O₁ D₁ O₂ D₂ O₂ = parO := by simp [parGlueR]

@[simp] theorem parGlueR_destination {V₁ : Type u} {V₂ : Type w} (O₁ D₁ : V₁) {O₂ D₂ : V₂}
    (hne : O₂ ≠ D₂) : parGlueR O₁ D₁ O₂ D₂ D₂ = parD := by simp [parGlueR, hne.symm]

private theorem parGlueL_injective {V₁ : Type u} {V₂ : Type w} (O₁ D₁ : V₁) (O₂ D₂ : V₂) :
    Function.Injective (parGlueL O₁ D₁ O₂ D₂) := fun a b h ↦ by
  by_cases haO : a = O₁ <;> by_cases haD : a = D₁ <;>
    by_cases hbO : b = O₁ <;> by_cases hbD : b = D₁ <;> simp_all [parGlueL, parO, parD]

private theorem parGlueR_injective {V₁ : Type u} {V₂ : Type w} (O₁ D₁ : V₁) (O₂ D₂ : V₂) :
    Function.Injective (parGlueR O₁ D₁ O₂ D₂) := fun a b h ↦ by
  by_cases haO : a = O₂ <;> by_cases haD : a = D₂ <;>
    by_cases hbO : b = O₂ <;> by_cases hbD : b = D₂ <;> simp_all [parGlueR, parO, parD]

private theorem range_parGlue_inter {V₁ : Type u} {V₂ : Type w}
    {O₁ D₁ : V₁} {O₂ D₂ : V₂} (hne₁ : O₁ ≠ D₁) (hne₂ : O₂ ≠ D₂) :
    Set.range (parGlueL O₁ D₁ O₂ D₂) ∩ Set.range (parGlueR O₁ D₁ O₂ D₂) = {parO, parD} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
    by_cases h₁O : v₁ = O₁ <;> by_cases h₁D : v₁ = D₁ <;>
      by_cases h₂O : v₂ = O₂ <;> by_cases h₂D : v₂ = D₂ <;>
      simp_all [parGlueL, parGlueR, parO, parD]; cases hv₁.trans hv₂.symm
  · rintro (rfl | rfl)
    · exact ⟨⟨O₁, parGlueL_origin O₁ D₁ O₂ D₂⟩, ⟨O₂, parGlueR_origin O₁ D₁ O₂ D₂⟩⟩
    · exact ⟨⟨D₁, parGlueL_destination O₂ D₂ hne₁⟩, ⟨D₂, parGlueR_destination O₁ D₁ hne₂⟩⟩

private theorem range_parGlue_union {V₁ : Type u} {V₂ : Type w} {O₁ D₁ : V₁} {O₂ D₂ : V₂}
    (hne₁ : O₁ ≠ D₁) :
    Set.range (parGlueL O₁ D₁ O₂ D₂) ∪ Set.range (parGlueR O₁ D₁ O₂ D₂) = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  rcases x with (⟨⟩ | ⟨⟩) | (⟨v₁, h₁O, h₁D⟩ | ⟨v₂, h₂O, h₂D⟩)
  · exact Or.inl ⟨O₁, parGlueL_origin O₁ D₁ O₂ D₂⟩
  · exact Or.inl ⟨D₁, parGlueL_destination O₂ D₂ hne₁⟩
  · exact Or.inl ⟨v₁, by simp [parGlueL, h₁O, h₁D]⟩
  · exact Or.inr ⟨v₂, by simp [parGlueR, h₂O, h₂D]⟩

/-- Parallel composition of two common-OD constrained routing games `R₁` and `R₂` with distinct
terminals, identifying their origins at `parO` and destinations at `parD`. -/
noncomputable def parallelCRG {V₁ : Type u} {V₂ : Type w} {E₁ H₁ E₂ H₂ : Type*}
    [DecidableEq E₁] [DecidableEq E₂] (R₁ : ConstrainedRoutingGame V₁ E₁ H₁)
    (R₂ : ConstrainedRoutingGame V₂ E₂ H₂) (O₁ D₁ : V₁) (O₂ D₂ : V₂)
    (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂) (hne₁ : O₁ ≠ D₁) (hne₂ : O₂ ≠ D₂) :
    ConstrainedRoutingGame ((PUnit.{max u w + 1} ⊕ PUnit.{max u w + 1}) ⊕
        ({v₁ : V₁ // v₁ ≠ O₁ ∧ v₁ ≠ D₁} ⊕ {v₂ : V₂ // v₂ ≠ O₂ ∧ v₂ ≠ D₂}))
      (E₁ ⊕ E₂) (H₁ ⊕ H₂) where
  graph := ⟨Sum.elim (parGlueL O₁ D₁ O₂ D₂ ∘ R₁.graph.src) (parGlueR O₁ D₁ O₂ D₂ ∘ R₂.graph.src),
    Sum.elim (parGlueL O₁ D₁ O₂ D₂ ∘ R₁.graph.tgt) (parGlueR O₁ D₁ O₂ D₂ ∘ R₂.graph.tgt)⟩
  cost := Sum.elim R₁.cost R₂.cost
  cost_continuousOn := Sum.rec R₁.cost_continuousOn R₂.cost_continuousOn
  cost_monotoneOn := Sum.rec R₁.cost_monotoneOn R₂.cost_monotoneOn
  cost_nonneg := Sum.rec R₁.cost_nonneg R₂.cost_nonneg; origin _ := parO; destination _ := parD
  routes
    | Sum.inl h₁ => (R₁.routes h₁).image (List.map Sum.inl)
    | Sum.inr h₂ => (R₂.routes h₂).image (List.map Sum.inr)
  routes_nonempty
    | Sum.inl h₁ => (R₁.routes_nonempty h₁).image _
    | Sum.inr h₂ => (R₂.routes_nonempty h₂).image _
  routes_isDirectedPath
    | Sum.inl h₁, _, hp => by
      rcases Finset.mem_image.mp hp with ⟨p₁, hp₁, rfl⟩
      have hdp₁ := R₁.routes_isDirectedPath h₁ p₁ hp₁
      rw [isDirectedPath_def] at hdp₁ ⊢
      rcases hdp₁ with ⟨hw₁, hnd₁⟩
      rw [hOD₁.origin_eq h₁, hOD₁.destination_eq h₁] at hw₁
      refine ⟨?_, ?_⟩
      · simpa [parGlueL_origin, parGlueL_destination O₂ D₂ hne₁] using
          hw₁.map (parGlueL O₁ D₁ O₂ D₂) (Sum.inl : E₁ → E₁ ⊕ E₂) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · have hwv : walkVertices (Sum.elim (parGlueL O₁ D₁ O₂ D₂ ∘ R₁.graph.src)
              (parGlueR O₁ D₁ O₂ D₂ ∘ R₂.graph.src) |> fun s ↦
              ⟨s, Sum.elim (parGlueL O₁ D₁ O₂ D₂ ∘ R₁.graph.tgt)
                (parGlueR O₁ D₁ O₂ D₂ ∘ R₂.graph.tgt)⟩)
            parO (p₁.map Sum.inl) =
            (walkVertices R₁.graph (R₁.origin h₁) p₁).map (parGlueL O₁ D₁ O₂ D₂) := by
          simp only [walkVertices_def, hOD₁.origin_eq h₁, List.map_cons, List.map_map,
            parGlueL_origin]
          rfl
        rw [hwv]
        exact hnd₁.map (parGlueL_injective O₁ D₁ O₂ D₂)
    | Sum.inr h₂, _, hp => by
      rcases Finset.mem_image.mp hp with ⟨p₂, hp₂, rfl⟩
      have hdp₂ := R₂.routes_isDirectedPath h₂ p₂ hp₂
      rw [isDirectedPath_def] at hdp₂ ⊢
      rcases hdp₂ with ⟨hw₂, hnd₂⟩
      rw [hOD₂.origin_eq h₂, hOD₂.destination_eq h₂] at hw₂
      refine ⟨?_, ?_⟩
      · simpa [parGlueR_origin, parGlueR_destination O₁ D₁ hne₂] using
          hw₂.map (parGlueR O₁ D₁ O₂ D₂) (Sum.inr : E₂ → E₁ ⊕ E₂) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · have hwv : walkVertices (Sum.elim (parGlueL O₁ D₁ O₂ D₂ ∘ R₁.graph.src)
              (parGlueR O₁ D₁ O₂ D₂ ∘ R₂.graph.src) |> fun s ↦
              ⟨s, Sum.elim (parGlueL O₁ D₁ O₂ D₂ ∘ R₁.graph.tgt)
                (parGlueR O₁ D₁ O₂ D₂ ∘ R₂.graph.tgt)⟩)
            parO (p₂.map Sum.inr) =
            (walkVertices R₂.graph (R₂.origin h₂) p₂).map (parGlueR O₁ D₁ O₂ D₂) := by
          simp only [walkVertices_def, hOD₂.origin_eq h₂, List.map_cons, List.map_map,
            parGlueR_origin]
          rfl
        rw [hwv]
        exact hnd₂.map (parGlueR_injective O₁ D₁ O₂ D₂)
  routes_ne_nil
    | Sum.inl h₁, _, hp => by
      rcases Finset.mem_image.mp hp with ⟨p₁, hp₁, rfl⟩
      simp [R₁.routes_ne_nil h₁ p₁ hp₁]
    | Sum.inr h₂, _, hp => by
      rcases Finset.mem_image.mp hp with ⟨p₂, hp₂, rfl⟩
      simp [R₂.routes_ne_nil h₂ p₂ hp₂]
  routes_toFinset_injOn
    | Sum.inl h₁, _, hp, _, hq, hfin => by
      rcases Finset.mem_image.mp hp with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨q₁, hq₁, rfl⟩
      rw [R₁.routes_toFinset_injOn h₁ hp₁ hq₁
        (by ext e₁; simpa using congrArg (Sum.inl e₁ ∈ ·) hfin)]
    | Sum.inr h₂, _, hp, _, hq, hfin => by
      rcases Finset.mem_image.mp hp with ⟨p₂, hp₂, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨q₂, hq₂, rfl⟩
      rw [R₂.routes_toFinset_injOn h₂ hp₂ hq₂
        (by ext e₂; simpa using congrArg (Sum.inr e₂ ∈ ·) hfin)]

/-- `parallelCRG` is a common-OD constrained routing game with origin `parO` and destination
`parD`. -/
theorem parallelCRG_isCommonOD {V₁ : Type u} {V₂ : Type w} {E₁ H₁ E₂ H₂ : Type*}
    [DecidableEq E₁] [DecidableEq E₂] (R₁ : ConstrainedRoutingGame V₁ E₁ H₁)
    (R₂ : ConstrainedRoutingGame V₂ E₂ H₂) (O₁ D₁ : V₁) (O₂ D₂ : V₂)
    (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂) (hne₁ : O₁ ≠ D₁) (hne₂ : O₂ ≠ D₂) :
    (parallelCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂).IsCommonOD parO parD :=
  (isCommonOD_def _ _ _).mpr fun _ ↦ ⟨rfl, rfl⟩

/-- Parallel composition preserves `IsSeriesParallelGraph`. -/
theorem parallelCRG_isSeriesParallelGraph {V₁ : Type u} {V₂ : Type w} {E₁ H₁ E₂ H₂ : Type*}
    [DecidableEq E₁] [DecidableEq E₂] (R₁ : ConstrainedRoutingGame V₁ E₁ H₁)
    (R₂ : ConstrainedRoutingGame V₂ E₂ H₂) (O₁ D₁ : V₁) (O₂ D₂ : V₂)
    (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂) (hne₁ : O₁ ≠ D₁) (hne₂ : O₂ ≠ D₂)
    (hSP₁ : IsSeriesParallelGraph R₁.graph O₁ D₁) (hSP₂ : IsSeriesParallelGraph R₂.graph O₂ D₂) :
    IsSeriesParallelGraph (parallelCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂).graph
      parO parD := by
  rw [isSeriesParallelGraph_def] at hSP₁ hSP₂ ⊢
  set G' := (parallelCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂).graph
  have hm₁ := isSeriesParallelSubgraph_map (G' := G') (parGlueL O₁ D₁ O₂ D₂)
    (Sum.inl : E₁ → E₁ ⊕ E₂) (parGlueL_injective O₁ D₁ O₂ D₂) Sum.inl_injective
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hSP₁
  have hm₂ := isSeriesParallelSubgraph_map (G' := G') (parGlueR O₁ D₁ O₂ D₂)
    (Sum.inr : E₂ → E₁ ⊕ E₂) (parGlueR_injective O₁ D₁ O₂ D₂) Sum.inr_injective
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hSP₂
  simp only [Set.image_univ, parGlueL_origin, parGlueL_destination O₂ D₂ hne₁,
    parGlueR_origin, parGlueR_destination O₁ D₁ hne₂] at hm₁ hm₂
  rw [← range_parGlue_union hne₁, ← range_sum_union (E₁ := E₁) (E₂ := E₂)]
  exact IsSeriesParallelSubgraph.parallelComp hm₁ hm₂ (range_parGlue_inter hne₁ hne₂)
    disjoint_range_sum

/-- Parallel composition preserves `HasFixedVertexSequence`. -/
theorem parallelCRG_hasFixedVertexSequence {V₁ : Type u} {V₂ : Type w} {E₁ H₁ E₂ H₂ : Type*}
    [DecidableEq E₁] [DecidableEq E₂] (R₁ : ConstrainedRoutingGame V₁ E₁ H₁)
    (R₂ : ConstrainedRoutingGame V₂ E₂ H₂) (O₁ D₁ : V₁) (O₂ D₂ : V₂)
    (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂) (hne₁ : O₁ ≠ D₁) (hne₂ : O₂ ≠ D₂)
    (hFixed₁ : R₁.HasFixedVertexSequence) (hFixed₂ : R₂.HasFixedVertexSequence) :
    (parallelCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂).HasFixedVertexSequence := by
  rw [hasFixedVertexSequence_def] at hFixed₁ hFixed₂ ⊢
  rintro (h₁ | h₂) _ hp _ hq <;> rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩ <;>
    rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩ <;> rw [walkVertices_def, walkVertices_def]
  · exact congrArg (parO :: ·) (map_tgt_eq_of_walkVertices
      (parallelCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂).graph (parGlueL O₁ D₁ O₂ D₂)
      (Sum.inl : E₁ → E₁ ⊕ E₂) (fun _ ↦ rfl) (hOD₁.origin_eq h₁ ▸ hFixed₁ h₁ p₀ hp₀ q₀ hq₀))
  · exact congrArg (parO :: ·) (map_tgt_eq_of_walkVertices
      (parallelCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂).graph (parGlueR O₁ D₁ O₂ D₂)
      (Sum.inr : E₂ → E₁ ⊕ E₂) (fun _ ↦ rfl) (hOD₂.origin_eq h₂ ▸ hFixed₂ h₂ p₀ hp₀ q₀ hq₀))

/-- Parallel composition preserves `HasEdgeExchangeClosure`. -/
theorem parallelCRG_hasEdgeExchangeClosure {V₁ : Type u} {V₂ : Type w} {E₁ H₁ E₂ H₂ : Type*}
    [DecidableEq E₁] [DecidableEq E₂] (R₁ : ConstrainedRoutingGame V₁ E₁ H₁)
    (R₂ : ConstrainedRoutingGame V₂ E₂ H₂) (O₁ D₁ : V₁) (O₂ D₂ : V₂)
    (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂) (hne₁ : O₁ ≠ D₁) (hne₂ : O₂ ≠ D₂)
    (hExch₁ : R₁.HasEdgeExchangeClosure) (hExch₂ : R₂.HasEdgeExchangeClosure) :
    (parallelCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂).HasEdgeExchangeClosure := by
  rw [hasEdgeExchangeClosure_def] at hExch₁ hExch₂ ⊢
  rintro (h₁ | h₂) _ hp _ hq i j hsrc hdst <;>
    rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩ <;>
    rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩ <;>
    simp only [Fin.getElem_fin, List.getElem_map, parallelCRG] at hsrc hdst ⊢
  · exact Finset.mem_image.mpr ⟨p₀.set i.1 q₀[j.1], hExch₁ h₁ p₀ hp₀ q₀ hq₀
      ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩
      (parGlueL_injective O₁ D₁ O₂ D₂ hsrc) (parGlueL_injective O₁ D₁ O₂ D₂ hdst), by simp⟩
  · exact Finset.mem_image.mpr ⟨p₀.set i.1 q₀[j.1], hExch₂ h₂ p₀ hp₀ q₀ hq₀
      ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩
      (parGlueR_injective O₁ D₁ O₂ D₂ hsrc) (parGlueR_injective O₁ D₁ O₂ D₂ hdst), by simp⟩

/-- Explicit game equivalence between `unionGame R₁.toCongestionGame R₂.toCongestionGame` and
`(parallelCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂).toCongestionGame`. -/
noncomputable def parallelCRGEquiv {V₁ : Type u} {V₂ : Type w} {E₁ H₁ E₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq E₁] [DecidableEq E₂]
    (R₁ : ConstrainedRoutingGame V₁ E₁ H₁) (R₂ : ConstrainedRoutingGame V₂ E₂ H₂)
    (O₁ D₁ : V₁) (O₂ D₂ : V₂) (hOD₁ : R₁.IsCommonOD O₁ D₁) (hOD₂ : R₂.IsCommonOD O₂ D₂)
    (hne₁ : O₁ ≠ D₁) (hne₂ : O₂ ≠ D₂) :
    GameEquiv (unionGame R₁.toCongestionGame R₂.toCongestionGame)
      (parallelCRG R₁ R₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂).toCongestionGame :=
  gameEquivOfEq (fun r _ ↦ by cases r <;> simp [toCongestionGame_cost, unionGame_cost,
      parallelCRG]) fun h ↦ by
    rcases h with h₁ | h₂ <;> ext s <;> simp only [toCongestionGame_strategies, parallelCRG,
      unionGame_strategies_inl, unionGame_strategies_inr, Finset.mem_image]
    · exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, e⟩ ↦ ⟨p.toFinset, ⟨p, hp, rfl⟩,
          e ▸ by simpa using (toFinset_append_map p ([] : List E₂)).symm⟩,
        fun ⟨_, ⟨p, hp, rfl⟩, e⟩ ↦ ⟨p.map Sum.inl, ⟨p, hp, rfl⟩,
          e ▸ by simpa using toFinset_append_map p ([] : List E₂)⟩⟩
    · exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, e⟩ ↦ ⟨p.toFinset, ⟨p, hp, rfl⟩,
          e ▸ by simpa using (toFinset_append_map ([] : List E₁) p).symm⟩,
        fun ⟨_, ⟨p, hp, rfl⟩, e⟩ ↦ ⟨p.map Sum.inr, ⟨p, hp, rfl⟩,
          e ▸ by simpa using toFinset_append_map ([] : List E₁) p⟩⟩

/-- Every product-union congestion game is equivalent to a common-OD constrained routing game
over a series-parallel network satisfying fixed vertex sequences and edge-exchange closure. -/
theorem exists_commonOD_routing_equiv_of_isProductUnionGame
    {R : Type u} {H : Type v} [Fintype R] [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : IsProductUnionGame G) :
    ∃ (V E : Type u) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E) (O D : V)
      (CRG : ConstrainedRoutingGame V E H),
      CRG.IsCommonOD O D ∧ IsSeriesParallelGraph CRG.graph O D ∧
        CRG.HasFixedVertexSequence ∧ CRG.HasEdgeExchangeClosure ∧
        IsEquivalentGame G CRG.toCongestionGame := by
  induction hG with
  | @singleton R H _ _ _ G hSing =>
    exact ⟨PUnit.{u + 1} ⊕ PUnit.{u + 1}, Option R, inferInstance, inferInstance, inferInstance,
      Sum.inl PUnit.unit, Sum.inr PUnit.unit, singletonCRG G hSing,
      singletonCRG_isCommonOD G hSing, singletonCRG_isSeriesParallelGraph G hSing,
      singletonCRG_hasFixedVertexSequence G hSing, singletonCRG_hasEdgeExchangeClosure G hSing,
      (isEquivalentGame_def _ _).mpr ⟨singletonCRGEquiv G hSing⟩⟩
  | @product _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨V₁, E₁, _, _, _, O₁, D₁, CRG₁, hOD₁, hSP₁, hFix₁, hEx₁, he₁⟩
    rcases ih₂ with ⟨V₂, E₂, _, _, _, O₂, D₂, CRG₂, hOD₂, hSP₂, hFix₂, hEx₂, he₂⟩
    obtain ⟨e₁⟩ := (isEquivalentGame_def _ _).mp he₁
    obtain ⟨e₂⟩ := (isEquivalentGame_def _ _).mp he₂
    exact ⟨Option ({v₁ : V₁ // v₁ ≠ D₁} ⊕ {v₂ : V₂ // v₂ ≠ O₂}), E₁ ⊕ E₂, inferInstance,
      inferInstance, inferInstance, seriesGlueL D₁ O₂ O₁, seriesGlueR D₁ O₂ D₂,
      seriesCRG CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂,
      seriesCRG_isCommonOD CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂,
      seriesCRG_isSeriesParallelGraph CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hSP₁ hSP₂,
      seriesCRG_hasFixedVertexSequence CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hFix₁ hFix₂,
      seriesCRG_hasEdgeExchangeClosure CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hSP₁ hEx₁ hEx₂,
      (isEquivalentGame_def _ _).mpr
        ⟨(e₁.product e₂).trans (seriesCRGEquiv CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂)⟩⟩
  | @union _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨V₁, E₁, _, _, _, O₁, D₁, CRG₁, hOD₁, hSP₁, hFix₁, hEx₁, he₁⟩
    rcases ih₂ with ⟨V₂, E₂, _, _, _, O₂, D₂, CRG₂, hOD₂, hSP₂, hFix₂, hEx₂, he₂⟩
    obtain ⟨e₁⟩ := (isEquivalentGame_def _ _).mp he₁
    obtain ⟨e₂⟩ := (isEquivalentGame_def _ _).mp he₂
    have hne₁ : O₁ ≠ D₁ := ((isSeriesParallelGraph_def _ _ _).mp hSP₁).terminals_mem_and_ne.2.2.1
    have hne₂ : O₂ ≠ D₂ := ((isSeriesParallelGraph_def _ _ _).mp hSP₂).terminals_mem_and_ne.2.2.1
    exact ⟨(PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⊕
        ({v₁ : V₁ // v₁ ≠ O₁ ∧ v₁ ≠ D₁} ⊕ {v₂ : V₂ // v₂ ≠ O₂ ∧ v₂ ≠ D₂}),
      E₁ ⊕ E₂, inferInstance, inferInstance, inferInstance, parO, parD,
      parallelCRG CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂,
      parallelCRG_isCommonOD CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂,
      parallelCRG_isSeriesParallelGraph CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂ hSP₁ hSP₂,
      parallelCRG_hasFixedVertexSequence CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂ hFix₁ hFix₂,
      parallelCRG_hasEdgeExchangeClosure CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂ hEx₁ hEx₂,
      (isEquivalentGame_def _ _).mpr
        ⟨(e₁.union e₂).trans (parallelCRGEquiv CRG₁ CRG₂ O₁ D₁ O₂ D₂ hOD₁ hOD₂ hne₁ hne₂)⟩⟩

private def reindexCRG {V E H H' : Type*} [DecidableEq E]
    (R : ConstrainedRoutingGame V E H') (eH : H ≃ H') : ConstrainedRoutingGame V E H where
  graph := R.graph; cost := R.cost; cost_continuousOn := R.cost_continuousOn
  cost_monotoneOn := R.cost_monotoneOn; cost_nonneg := R.cost_nonneg
  origin h := R.origin (eH h); destination h := R.destination (eH h)
  routes h := R.routes (eH h); routes_nonempty h := R.routes_nonempty (eH h)
  routes_isDirectedPath h := R.routes_isDirectedPath (eH h)
  routes_ne_nil h := R.routes_ne_nil (eH h)
  routes_toFinset_injOn h := R.routes_toFinset_injOn (eH h)

/-- Every on-carrier product-union congestion game is equivalent to a common-OD constrained
routing game over a series-parallel network satisfying fixed vertex sequences and edge-exchange
closure. -/
theorem exists_commonOD_routing_equiv_of_isCarrierProductUnionGame
    {R : Type u} {H : Type v} [Fintype H] [DecidableEq R]
    {G : CongestionGame R H} (hG : IsCarrierProductUnionGame G) :
    ∃ (V E : Type u) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E) (O D : V)
      (CRG : ConstrainedRoutingGame V E H),
      CRG.IsCommonOD O D ∧ IsSeriesParallelGraph CRG.graph O D ∧
        CRG.HasFixedVertexSequence ∧ CRG.HasEdgeExchangeClosure ∧
        IsEquivalentGame G CRG.toCongestionGame := by
  rcases (isCarrierProductUnionGame_def G).mp hG with
    ⟨R', H', _, _, _, G', eR, eH, hPU, hcost, hstrat⟩
  rcases exists_commonOD_routing_equiv_of_isProductUnionGame hPU with
    ⟨V, E, _, _, _, O, D, CRG', hOD, hSP, hFix, hEx, he'⟩
  obtain ⟨e'⟩ := (isEquivalentGame_def _ _).mp he'; let CRG := reindexCRG CRG' eH
  let eGG' : GameEquiv G G' := gameEquivOfEmbedding eH eR.toEmbedding hcost hstrat
  let eCRG : GameEquiv CRG'.toCongestionGame CRG.toCongestionGame :=
    gameEquivOfEmbedding eH.symm (Function.Embedding.refl E)
      (fun _ _ ↦ by simp [CRG, reindexCRG, toCongestionGame_cost]) fun h' ↦ by
        ext s; simp [CRG, reindexCRG, toCongestionGame_strategies]
  exact ⟨V, E, inferInstance, inferInstance, inferInstance, O, D, CRG,
    (isCommonOD_def _ _ _).mpr (fun h ↦ ((isCommonOD_def _ _ _).mp hOD) (eH h)), hSP,
    (hasFixedVertexSequence_def _).mpr (fun h ↦ ((hasFixedVertexSequence_def _).mp hFix) (eH h)),
    (hasEdgeExchangeClosure_def _).mpr
      (fun h ↦ ((hasEdgeExchangeClosure_def _).mp hEx) (eH h)),
    (isEquivalentGame_def _ _).mpr ⟨(eGG'.trans e').trans eCRG⟩⟩

end Theorem11Forward

/-! ### Single-Commodity Converse of Theorem 27 (`[Subsingleton H]`) -/

section Theorem11Converse

open ConstrainedRoutingGame

private abbrev IterRes {E : Type w} {n : ℕ} (L : Fin (n + 1) → Finset E) :
    (m : ℕ) → m ≤ n → Type w
  | 0, _ => {e : E // e ∈ L ⟨0, Nat.zero_lt_succ n⟩}
  | m + 1, hm =>
    IterRes L m (Nat.le_of_succ_le hm) ⊕ {e : E // e ∈ L ⟨m + 1, Nat.lt_succ_of_le hm⟩}

private instance instFintypeIterRes {E : Type w} {n : ℕ} (L : Fin (n + 1) → Finset E) :
    (m : ℕ) → (hm : m ≤ n) → Fintype (IterRes L m hm)
  | 0, _ => inferInstanceAs (Fintype {e : E // e ∈ L ⟨0, Nat.zero_lt_succ n⟩})
  | m + 1, hm =>
    have := instFintypeIterRes L m (Nat.le_of_succ_le hm); inferInstanceAs (Fintype (_ ⊕ _))

private instance instDecidableEqIterRes {E : Type w} [DecidableEq E] {n : ℕ}
    (L : Fin (n + 1) → Finset E) : (m : ℕ) → (hm : m ≤ n) → DecidableEq (IterRes L m hm)
  | 0, _ => inferInstanceAs (DecidableEq {e : E // e ∈ L ⟨0, Nat.zero_lt_succ n⟩})
  | m + 1, hm =>
    have := instDecidableEqIterRes L m (Nat.le_of_succ_le hm)
    inferInstanceAs (DecidableEq (_ ⊕ _))

private abbrev IterComm : ℕ → Type v
  | 0 => PUnit.{v + 1} | m + 1 => IterComm m × PUnit.{v + 1}

private instance instFintypeIterComm : (m : ℕ) → Fintype (IterComm m)
  | 0 => inferInstanceAs (Fintype PUnit.{v + 1})
  | m + 1 => have := instFintypeIterComm m; inferInstanceAs (Fintype (_ × PUnit.{v + 1}))

private instance instUniqueIterComm : (m : ℕ) → Unique (IterComm m)
  | 0 => inferInstanceAs (Unique PUnit.{v + 1})
  | m + 1 =>
    let h := instUniqueIterComm m
    ⟨⟨(h.default, PUnit.unit)⟩, fun ⟨a, _⟩ ↦ Prod.ext (h.uniq a) rfl⟩

private def stageSingleton {V : Type u} {E : Type w} {H : Type v} [DecidableEq E]
    (R : ConstrainedRoutingGame V E H) {n : ℕ} (L : Fin (n + 1) → Finset E)
    (i : Fin (n + 1)) (hi : (L i).Nonempty) :
    CongestionGame {e : E // e ∈ L i} PUnit.{v + 1} where
  cost e := R.cost e.1; cost_continuousOn e := R.cost_continuousOn e.1
  cost_monotoneOn e := R.cost_monotoneOn e.1; cost_nonneg e := R.cost_nonneg e.1
  strategies _ := (L i).attach.image fun e ↦ ({e} : Finset {e : E // e ∈ L i})
  strategies_nonempty _ :=
    let ⟨e, he⟩ := hi; ⟨{⟨e, he⟩}, Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩
  strategy_nonempty _ s hs := by
    rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
    exact Finset.singleton_nonempty e

private theorem stageSingleton_isSingleton {V : Type u} {E : Type w} {H : Type v} [DecidableEq E]
    (R : ConstrainedRoutingGame V E H) {n : ℕ} (L : Fin (n + 1) → Finset E)
    (i : Fin (n + 1)) (hi : (L i).Nonempty) : (stageSingleton R L i hi).IsSingletonGame :=
  (isSingletonGame_def _).mpr fun _ _ hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩; exact Finset.card_singleton e

private theorem mem_stageSingleton_strategies_iff {V : Type u} {E : Type w} {H : Type v}
    [DecidableEq E] (R : ConstrainedRoutingGame V E H) {n : ℕ} (L : Fin (n + 1) → Finset E)
    (i : Fin (n + 1)) (hi : (L i).Nonempty) (u : PUnit.{v + 1})
    (s : Finset {e : E // e ∈ L i}) :
    s ∈ (stageSingleton R L i hi).strategies u ↔ ∃ e : {e : E // e ∈ L i}, s = {e} := by
  simp [stageSingleton, eq_comm]

private def iterGame {V : Type u} {E : Type w} {H : Type v} [DecidableEq E]
    (R : ConstrainedRoutingGame V E H) {n : ℕ} (L : Fin (n + 1) → Finset E)
    (hLne : ∀ i : Fin (n + 1), (L i).Nonempty) :
    (m : ℕ) → (hm : m ≤ n) → CongestionGame (IterRes L m hm) (IterComm m)
  | 0, _ => stageSingleton R L ⟨0, Nat.zero_lt_succ n⟩ (hLne _)
  | m + 1, hm => productGame (iterGame R L hLne m (Nat.le_of_succ_le hm))
      (stageSingleton R L ⟨m + 1, Nat.lt_succ_of_le hm⟩ (hLne _))

private theorem iterGame_isProductUnionGame {V : Type u} {E : Type w} {H : Type v} [DecidableEq E]
    (R : ConstrainedRoutingGame V E H) {n : ℕ} (L : Fin (n + 1) → Finset E)
    (hLne : ∀ i : Fin (n + 1), (L i).Nonempty) :
    ∀ (m : ℕ) (hm : m ≤ n), IsProductUnionGame (iterGame R L hLne m hm)
  | 0, _ => IsProductUnionGame.singleton (stageSingleton_isSingleton R L _ _)
  | m + 1, _ => IsProductUnionGame.product (iterGame_isProductUnionGame R L hLne m _)
      (IsProductUnionGame.singleton (stageSingleton_isSingleton R L _ _))

private def iterVal {E : Type w} {n : ℕ} (L : Fin (n + 1) → Finset E) :
    {m : ℕ} → {hm : m ≤ n} → IterRes L m hm → E
  | 0, _, e => e.1 | _ + 1, _, Sum.inl x => iterVal L x | _ + 1, _, Sum.inr e => e.1

private theorem iterVal_cost {V : Type u} {E : Type w} {H : Type v} [DecidableEq E]
    (R : ConstrainedRoutingGame V E H) {n : ℕ} (L : Fin (n + 1) → Finset E)
    (hLne : ∀ i : Fin (n + 1), (L i).Nonempty) : ∀ {m : ℕ} {hm : m ≤ n} (x : IterRes L m hm),
      (iterGame R L hLne m hm).cost x = R.cost (iterVal L x)
  | 0, _, _ => rfl
  | _ + 1, _, Sum.inl x => by
    dsimp [iterGame]; rw [productGame_cost]; exact iterVal_cost R L hLne x
  | _ + 1, _, Sum.inr _ => by dsimp [iterGame]; rw [productGame_cost]; rfl

private theorem iterVal_mem {E : Type w} {n : ℕ} (L : Fin (n + 1) → Finset E) :
    ∀ {m : ℕ} {hm : m ≤ n} (x : IterRes L m hm), ∃ j : Fin (n + 1), j.1 ≤ m ∧ iterVal L x ∈ L j
  | 0, _, e => ⟨⟨0, Nat.zero_lt_succ n⟩, le_rfl, e.2⟩
  | _ + 1, _, Sum.inl x => let ⟨j, hj, hx⟩ := iterVal_mem L x; ⟨j, Nat.le_succ_of_le hj, hx⟩
  | m + 1, hm, Sum.inr e => ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, le_rfl, e.2⟩

private theorem iterVal_injective {E : Type w} {n : ℕ} (L : Fin (n + 1) → Finset E)
    (hdisj : ∀ {i j : Fin (n + 1)} {e : E}, e ∈ L i → e ∈ L j → i = j) :
    ∀ (m : ℕ) (hm : m ≤ n), Function.Injective (iterVal L (m := m) (hm := hm))
  | 0, _, _, _, h => Subtype.ext h
  | m + 1, hm, x, y, h => by
    rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂ <;> dsimp [iterVal] at h
    · exact congrArg Sum.inl (iterVal_injective L hdisj m (Nat.le_of_succ_le hm) h)
    · obtain ⟨j, _, hxj⟩ := iterVal_mem L x₁
      have : j.1 = m + 1 := congrArg Fin.val (hdisj hxj (h ▸ y₂.2)); omega
    · obtain ⟨j, _, hyj⟩ := iterVal_mem L y₁
      have : j.1 = m + 1 := congrArg Fin.val (hdisj hyj (h.symm ▸ x₂.2)); omega
    · exact congrArg Sum.inr (Subtype.ext h)

private theorem map_iterVal_joinStrat_singleton {E : Type w} [DecidableEq E] {n : ℕ}
    (L : Fin (n + 1) → Finset E)
    (hdisj : ∀ {i j : Fin (n + 1)} {e : E}, e ∈ L i → e ∈ L j → i = j)
    {m : ℕ} (hm : m + 1 ≤ n) (s₁ : Finset (IterRes L m (Nat.le_of_succ_le hm)))
    (e : {e : E // e ∈ L ⟨m + 1, Nat.lt_succ_of_le hm⟩}) :
    (joinStrat s₁ {e}).map ⟨iterVal L, iterVal_injective L hdisj (m + 1) hm⟩ =
      insert e.1 (s₁.map ⟨iterVal L, iterVal_injective L hdisj m (Nat.le_of_succ_le hm)⟩) := by
  ext x; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_insert]; refine ⟨?_, ?_⟩
  · rintro ⟨y₁ | y₂, hy, rfl⟩
    · exact Or.inr ⟨y₁, (inl_mem_joinStrat_iff s₁ {e} y₁).mp hy, rfl⟩
    · obtain rfl : y₂ = e := by simpa using (inr_mem_joinStrat_iff s₁ {e} y₂).mp hy
      exact Or.inl rfl
  · rintro (rfl | ⟨y₁, hy₁, rfl⟩)
    · exact ⟨Sum.inr e, (inr_mem_joinStrat_iff s₁ {e} e).mpr (Finset.mem_singleton_self e), rfl⟩
    · exact ⟨Sum.inl y₁, (inl_mem_joinStrat_iff s₁ {e} y₁).mpr hy₁, rfl⟩

private theorem image_fin_succ_eq {E : Type*} [DecidableEq E] {m : ℕ} (g₁ : Fin (m + 1) → E)
    (e : E) (g : Fin (m + 2) → E)
    (h₁ : ∀ j : Fin (m + 1), g ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = g₁ j)
    (h₂ : g ⟨m + 1, Nat.lt_succ_self _⟩ = e) :
    Finset.univ.image g = insert e (Finset.univ.image g₁) := by
  ext x; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨j, hj⟩, rfl⟩; by_cases hjm : j < m + 1
    · exact Or.inr ⟨⟨j, hjm⟩, (h₁ ⟨j, hjm⟩).symm⟩
    · exact Or.inl (by rw [show (⟨j, hj⟩ : Fin (m + 2)) = ⟨m + 1, Nat.lt_succ_self _⟩ from
        Fin.ext (show j = m + 1 by omega), h₂])
  · rintro (rfl | ⟨j, rfl⟩); exacts [⟨_, h₂⟩, ⟨_, h₁ j⟩]

private theorem iterGame_strategies_image_iff {V : Type u} {E : Type w} {H : Type v}
    [DecidableEq E] (R : ConstrainedRoutingGame V E H) {n : ℕ} (L : Fin (n + 1) → Finset E)
    (hLne : ∀ i : Fin (n + 1), (L i).Nonempty)
    (hdisj : ∀ {i j : Fin (n + 1)} {e : E}, e ∈ L i → e ∈ L j → i = j) :
    ∀ (m : ℕ) (hm : m ≤ n) (u : IterComm m) (t : Finset E),
      (∃ s ∈ (iterGame R L hLne m hm).strategies u,
          s.map ⟨iterVal L, iterVal_injective L hdisj m hm⟩ = t) ↔
        ∃ g : Fin (m + 1) → E,
          (∀ j : Fin (m + 1), g j ∈ L ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.lt_succ_of_le hm)⟩) ∧
          t = Finset.univ.image g
  | 0, hm, u, t => by
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      rcases (mem_stageSingleton_strategies_iff R L _ _ u s).mp hs with ⟨e, rfl⟩
      exact ⟨fun _ ↦ e.1, fun ⟨j, hj⟩ ↦ by obtain rfl : j = 0 := (by omega); exact e.2,
        by rw [Finset.map_singleton]; ext x; simp [iterVal]⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨{⟨g 0, hg 0⟩}, (mem_stageSingleton_strategies_iff R L _ _ u _).mpr ⟨_, rfl⟩, ?_⟩
      rw [Finset.map_singleton]; ext x
      simp only [Finset.mem_singleton, Function.Embedding.coeFn_mk, Finset.mem_image,
        Finset.mem_univ, true_and, iterVal]
      exact ⟨fun h ↦ ⟨0, h.symm⟩, fun ⟨⟨j, hj⟩, h⟩ ↦ by
        obtain rfl : j = 0 := (by omega)
        exact h.symm⟩
  | m + 1, hm, ⟨u₁, u₂⟩, t => by
    have ih := iterGame_strategies_image_iff R L hLne hdisj m (Nat.le_of_succ_le hm) u₁
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩; rw [iterGame, mem_productGame_strategies_iff] at hs
      rcases (ih ((projL s).map ⟨iterVal L, _⟩)).mp ⟨projL s, hs.1, rfl⟩ with ⟨g₁, hg₁, hg₁_eq⟩
      rcases (mem_stageSingleton_strategies_iff R L _ _ u₂ (projR s)).mp hs.2 with ⟨e, he_eq⟩
      let g : Fin (m + 2) → E := fun j ↦ if hj : j.1 < m + 1 then g₁ ⟨j.1, hj⟩ else e.1
      refine ⟨g, fun ⟨j, hj⟩ ↦ ?_, ?_⟩
      · dsimp [g]; split_ifs with hjm
        · exact hg₁ ⟨j, hjm⟩
        · rw [show (⟨j, Nat.lt_of_lt_of_le hj (Nat.lt_succ_of_le hm)⟩ : Fin (n + 1)) =
            ⟨m + 1, Nat.lt_succ_of_le hm⟩ from Fin.ext (show j = m + 1 by omega)]; exact e.2
      · rw [image_fin_succ_eq g₁ e.1 g (fun j ↦ by dsimp [g]; simp [j.2]) (by dsimp [g]; simp),
          ← joinStrat_projL_projR s, he_eq, map_iterVal_joinStrat_singleton L hdisj hm, hg₁_eq]
    · rintro ⟨g, hg, rfl⟩
      let g₁ : Fin (m + 1) → E := fun j ↦ g ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      obtain ⟨s₁, hs₁, hs₁_eq⟩ := (ih (Finset.univ.image g₁)).mpr ⟨g₁, fun j ↦ hg _, rfl⟩
      let e : {e : E // e ∈ L ⟨m + 1, Nat.lt_succ_of_le hm⟩} :=
        ⟨g ⟨m + 1, Nat.lt_succ_self _⟩, hg ⟨m + 1, Nat.lt_succ_self _⟩⟩
      refine ⟨joinStrat s₁ {e}, (mem_productGame_strategies_iff _ _ (u₁, u₂) _).mpr
        ⟨by simp [hs₁], by simp [(mem_stageSingleton_strategies_iff R L _ _ u₂ {e}).mpr ⟨e, rfl⟩]⟩,
        ?_⟩
      rw [image_fin_succ_eq g₁ e.1 g (fun _ ↦ rfl) rfl,
        map_iterVal_joinStrat_singleton L hdisj hm, hs₁_eq]

private theorem parallelLink_subsingleton_data {V : Type u} {E : Type w} {H : Type v}
    [DecidableEq E] (R : ConstrainedRoutingGame V E H) {O D : V} (hOD : R.IsCommonOD O D)
    (hSP : IsSeriesParallelGraph R.graph O D) (hFix : R.HasFixedVertexSequence)
    (hEx : R.HasEdgeExchangeClosure) (h₀ : H) :
    ∃ (n : ℕ) (L : Fin (n + 1) → Finset E), (∀ i, (L i).Nonempty) ∧
      (∀ {i j : Fin (n + 1)} {e : E}, e ∈ L i → e ∈ L j → i = j) ∧ ∀ p : List E,
        p ∈ R.routes h₀ ↔ ∃ _ : p.length = n + 1, ∀ i : Fin (n + 1), p[i.1] ∈ L i := by
  have hpar :=
    (R.hasFixedVertexSequence_and_hasEdgeExchangeClosure_iff_hasParallelLinkSubnetwork
      hOD hSP).mp ⟨hFix, hEx⟩
  rw [hasParallelLinkSubnetwork_def] at hpar
  rcases hpar h₀ with ⟨k, vs, _, L, hnd, hv0, hvk, hLne, hLend, hroutes⟩
  have hne : O ≠ D := ((isSeriesParallelGraph_def _ _ _).mp hSP).terminals_mem_and_ne.2.2.1
  cases k with
  | zero => exact False.elim (hne ((hOD.origin_eq h₀).symm.trans
      (hv0.symm.trans (hvk.trans (hOD.destination_eq h₀)))))
  | succ n => exact ⟨n, L, hLne, fun {i j e} hei hej ↦ Fin.ext (hnd.getElem_inj_iff.mp
      ((hLend i e hei).1.symm.trans (hLend j e hej).1)), hroutes⟩

private theorem subsingleton_converse_embedding {V : Type u} {E : Type w} {H : Type v}
    [DecidableEq E] [Subsingleton H] (R : ConstrainedRoutingGame V E H)
    {O D : V} (hOD : R.IsCommonOD O D) (hSP : IsSeriesParallelGraph R.graph O D)
    (hFix : R.HasFixedVertexSequence) (hEx : R.HasEdgeExchangeClosure) (h₀ : H) :
    ∃ (n : ℕ) (L : Fin (n + 1) → Finset E) (hLne : ∀ i, (L i).Nonempty)
      (eH : IterComm n ≃ H) (ι : IterRes L n le_rfl ↪ E),
      (∀ x r, R.toCongestionGame.cost (ι x) r = (iterGame R L hLne n le_rfl).cost x r) ∧
      (∀ u, R.toCongestionGame.strategies (eH u) =
        ((iterGame R L hLne n le_rfl).strategies u).image (Finset.map ι)) := by
  obtain ⟨n, L, hLne, hdisj, hroutes⟩ := parallelLink_subsingleton_data R hOD hSP hFix hEx h₀
  let ι : IterRes L n le_rfl ↪ E := ⟨iterVal L, iterVal_injective L hdisj n le_rfl⟩
  let eH : IterComm n ≃ H := ⟨fun _ ↦ h₀, fun _ ↦ default,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  refine ⟨n, L, hLne, eH, ι, fun x _ ↦ by rw [R.toCongestionGame_cost, iterVal_cost]; rfl,
    fun u ↦ ?_⟩
  rw [Subsingleton.elim (eH u) h₀]; ext t
  simp only [Finset.mem_image, toCongestionGame_strategies]; refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩; obtain ⟨hp_len, hp_mem⟩ := (hroutes p).mp hp
    let g : Fin (n + 1) → E := fun i ↦ p[i.1]'(by omega)
    rw [show p.toFinset = Finset.univ.image g from by
      ext e; simp only [List.mem_toFinset, List.mem_iff_getElem, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, he⟩ ↦ ⟨⟨i, by omega⟩, he⟩, fun ⟨⟨i, hi⟩, he⟩ ↦ ⟨i, by omega, he⟩⟩]
    exact (iterGame_strategies_image_iff R L hLne hdisj n le_rfl u _).mpr ⟨g, hp_mem, rfl⟩
  · intro ht
    obtain ⟨g, hg, hgt⟩ := (iterGame_strategies_image_iff R L hLne hdisj n le_rfl u t).mp ht
    exact ⟨List.ofFn g, (hroutes _).mpr ⟨List.length_ofFn, fun i ↦ by
        rw [List.getElem_ofFn]; exact hg i⟩,
      by rw [hgt]; ext e; rw [List.mem_toFinset, List.mem_ofFn]; simp⟩

/-- Repaired single-commodity (`[Subsingleton H]`) converse of Theorem 27: every common-OD
constrained routing game over a two-terminal series-parallel network satisfying fixed vertex
sequences and edge-exchange closure is equivalent to a product-union congestion game. -/
theorem isEquivalentGame_isProductUnionGame_of_subsingleton
    {V : Type u} {E : Type w} {H : Type v} [Fintype H] [DecidableEq E] [Subsingleton H]
    (R : ConstrainedRoutingGame V E H) {O D : V} (hOD : R.IsCommonOD O D)
    (hSP : IsSeriesParallelGraph R.graph O D) (hFix : R.HasFixedVertexSequence)
    (hEx : R.HasEdgeExchangeClosure) :
    ∃ (R' : Type w) (H' : Type v) (_ : Fintype R') (_ : Fintype H') (_ : DecidableEq R')
      (G' : CongestionGame R' H'),
      IsProductUnionGame G' ∧ IsEquivalentGame R.toCongestionGame G' := by
  rcases isEmpty_or_nonempty H with hEmp | ⟨⟨h₀⟩⟩
  · exact ⟨PUnit.{w + 1}, H, inferInstance, inferInstance, inferInstance,
      ⟨fun _ _ ↦ 0, fun _ ↦ continuousOn_const, fun _ ↦ monotoneOn_const,
        fun _ _ _ ↦ le_rfl, fun h ↦ hEmp.elim h, fun h ↦ hEmp.elim h, fun h ↦ hEmp.elim h⟩,
      IsProductUnionGame.singleton ((isSingletonGame_def _).mpr fun h ↦ hEmp.elim h),
      (isEquivalentGame_def _ _).mpr ⟨⟨Equiv.refl H, fun h ↦ hEmp.elim h, fun _ h ↦ hEmp.elim h⟩⟩⟩
  · obtain ⟨n, L, hLne, eH, ι, hcost, hstrat⟩ :=
      subsingleton_converse_embedding R hOD hSP hFix hEx h₀
    exact ⟨IterRes L n le_rfl, IterComm n, inferInstance, inferInstance, inferInstance,
      iterGame R L hLne n le_rfl, iterGame_isProductUnionGame R L hLne n le_rfl,
      (isEquivalentGame_def _ _).mpr ⟨(gameEquivOfEmbedding eH ι hcost hstrat).symm⟩⟩

/-- Unconditional existence of a monotonic equilibrium selection (MES) for any single-commodity
common-OD constrained routing game over a series-parallel network satisfying fixed vertex
sequences and edge-exchange closure. -/
theorem hasMES_of_subsingleton_of_seriesParallel_of_fixed_and_exchange
    {V : Type u} {E : Type w} {H : Type v} [Fintype H] [DecidableEq E] [Subsingleton H]
    (R : ConstrainedRoutingGame V E H) {O D : V} (hOD : R.IsCommonOD O D)
    (hSP : IsSeriesParallelGraph R.graph O D) (hFix : R.HasFixedVertexSequence)
    (hEx : R.HasEdgeExchangeClosure) : R.toCongestionGame.HasMES := by
  rcases isEmpty_or_nonempty H with hEmp | ⟨⟨h₀⟩⟩
  · exact (R.toCongestionGame.hasMES_def).mpr ⟨fun _ _ ↦ 0,
      (R.toCongestionGame.isMES_def _).mpr ⟨fun μ _ ↦ (R.toCongestionGame.isEquilibriumLoad_def
        _ _).mpr ⟨fun h _ ↦ hEmp.elim h, (R.toCongestionGame.isWardropEquilibrium_def _ _).mpr
          ⟨(R.toCongestionGame.isFeasibleFlow_def _ _).mpr ⟨fun h ↦ hEmp.elim h,
            fun h ↦ hEmp.elim h, fun h ↦ hEmp.elim h⟩, fun h ↦ hEmp.elim h⟩,
          by ext e; rw [CongestionGame.flowLoad_def, Fintype.sum_empty]⟩,
        fun _ _ _ _ _ _ ↦ le_rfl⟩⟩
  · obtain ⟨n, L, hLne, eH, ι, hcost, hstrat⟩ :=
      subsingleton_converse_embedding R hOD hSP hFix hEx h₀
    exact hasMES_of_embedding_equiv eH ι hcost hstrat
      (iterGame_isProductUnionGame R L hLne n le_rfl).hasMES

end Theorem11Converse

attribute [nolint defsWithUnderscore] singletonCRG singletonCRGEquiv seriesGlueL seriesGlueR
  seriesCRG seriesCRGEquiv parO parD parGlueL parGlueR parallelCRG parallelCRGEquiv

end Papers.arxiv_2308_00434
