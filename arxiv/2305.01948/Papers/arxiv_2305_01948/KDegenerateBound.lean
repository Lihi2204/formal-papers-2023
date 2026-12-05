module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevil Anto, Manu Basavaraju, Suresh
   Manjanath Hegde, Shashanka Kulamarva, "Upper bounds on the acyclic chromatic index of
   degenerate graphs", arXiv:2305.01948, https://arxiv.org/abs/2305.01948, DOI:
   https://doi.org/10.1016/j.disc.2024.113898. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01948.KDegenerateClaims
import Mathlib.Tactic.Linarith

/-!
# Acyclic Chromatic Index Upper Bound for `k`-Degenerate Graphs (`k ≥ 4`)

This module completes the recoloring and double-counting argument for `k`-degenerate finite simple
graphs with `k ≥ 4` and establishes the acyclic chromatic index upper bound
`a'(G) ≤ ⌈((k + 1) / 2) * Δ(G)⌉ + 1` under standard Lean axioms:

- Single-edge unique-tail recoloring (`isAcyclicEdgeColoring_recolorEdge_of_mem_uniqueTailColors`)
  and bichromatic subgraph invariance under recoloring an unrelated edge
  (`labelGraph_recolorEdge_eq_of_ne`, `labelGraph_recolorEdge_sup_eq_of_ne`).
- Nonemptiness of candidate colors outside a single neighbor's tail colors
  (`candidateColorFinset_sdiff_tailColors_nonempty`).
- Existence of at least two vertices in `commonColorNeighbors g x y` whose incident edges see
  colors from `uniqueTailColors g x y`
  (`two_le_card_commonColorNeighbors_seeing_uniqueTailColors`,
  `exists_two_commonColorNeighbors_uniqueTailColors`).
- Inductive recoloring extension across a deleted low-degree edge
  (`exists_extend_of_le_maxDegree`) and the resulting global bounds
  `isAcyclicEdgeColorable_of_isDegenerate`, `acyclicChromaticIndex_le_of_isDegenerate`, and
  `acyclicChromaticIndex_le_of_isSubgraphDegenerate`, together with a concrete non-vacuity
  witness on the complete graph on five vertices
  (`kDegenerateBound_witness_completeGraph_fin_five`).

## Main declarations

- `Papers.arxiv_2305_01948.isAcyclicEdgeColoring_recolorEdge_of_mem_uniqueTailColors`,
  `Papers.arxiv_2305_01948.labelGraph_recolorEdge_sup_eq_of_ne`.
- `Papers.arxiv_2305_01948.candidateColorFinset_sdiff_tailColors_nonempty`.
- `Papers.arxiv_2305_01948.two_le_card_commonColorNeighbors_seeing_uniqueTailColors`,
  `Papers.arxiv_2305_01948.exists_two_commonColorNeighbors_uniqueTailColors`.
- `Papers.arxiv_2305_01948.exists_extend_of_le_maxDegree`,
  `Papers.arxiv_2305_01948.isAcyclicEdgeColorable_of_isDegenerate`,
  `Papers.arxiv_2305_01948.isAcyclicEdgeColorable_of_isSubgraphDegenerate`,
  `Papers.arxiv_2305_01948.acyclicChromaticIndex_le_of_isDegenerate`,
  `Papers.arxiv_2305_01948.acyclicChromaticIndex_le_of_isSubgraphDegenerate`.
- `Papers.arxiv_2305_01948.kDegenerateBound_witness_completeGraph_fin_five`.

## Source correspondence

Corresponds to `Degenerate.tex` (`arXiv:2305.01948`), Section 1
(lines 57–59) and Section 3 (`prf:ACIkdegThm`, lines 253–327):
- `subclm:C'MinusFxxTildeIsNonEmpty` (Subclaim 4.1, lines 260–285):
  `candidateColorFinset_sdiff_tailColors_nonempty`.
- `clm:TwoVertInSSeeTildeCColors` (Claim 4, lines 253–322):
  `two_le_card_commonColorNeighbors_seeing_uniqueTailColors`,
  `exists_two_commonColorNeighbors_uniqueTailColors`.
- Final single-edge recoloring and `thm:ACIkdeg` (lines 57–59, 324–327):
  `exists_extend_of_le_maxDegree`, `isAcyclicEdgeColorable_of_isDegenerate`,
  `acyclicChromaticIndex_le_of_isDegenerate`,
  `acyclicChromaticIndex_le_of_isSubgraphDegenerate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01948

open SimpleGraph
open scoped Finset

section RecolorInvariance

variable {V α : Type*} [DecidableEq V] {H : SimpleGraph V}

private lemma sym2_mk_left_ne {V : Type*} {x a b : V} (hab : a ≠ b) (hxa : x ≠ a) :
    s(x, a) ≠ s(x, b) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
  · exact hab h
  · exact hxa h.symm

private lemma ne_and_get_eq_of_recolorEdge_get (f : H.EdgeLabeling α) {u v w : V}
    (hw : H.Adj u w) {c d : α} (hcol : (recolorEdge f u v c).get u w hw = d) (hne : d ≠ c) :
    w ≠ v ∧ f.get u w hw = d := by
  have hwv : w ≠ v := by
    intro rfl
    rw [recolorEdge_get_self] at hcol
    exact hne hcol.symm
  rw [recolorEdge_get_of_ne f c hw (sym2_mk_left_ne hwv hw.ne)] at hcol
  exact ⟨hwv, hcol⟩

/-- Recoloring an edge `s(u, v)` to `c` leaves the `a`-monochromatic subgraph unchanged whenever
`a` is distinct from both the old color `f.get u v huv` and the new color `c`. -/
theorem labelGraph_recolorEdge_eq_of_ne (f : H.EdgeLabeling α) {u v : V} (huv : H.Adj u v)
    {a c : α} (ha_old : a ≠ f.get u v huv) (ha_new : a ≠ c) :
    (recolorEdge f u v c).labelGraph a = f.labelGraph a := by
  ext w₁ w₂
  simp only [EdgeLabeling.labelGraph_adj]
  refine exists_congr fun hw ↦ ?_
  change (recolorEdge f u v c).get w₁ w₂ hw = a ↔ f.get w₁ w₂ hw = a
  by_cases hs : s(w₁, w₂) = s(u, v)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [recolorEdge_get_self]
      exact iff_of_false ha_new.symm ha_old.symm
    · rw [recolorEdge_get_symm, f.get_comm]
      exact iff_of_false ha_new.symm ha_old.symm
  · rw [recolorEdge_get_of_ne f c hw hs]

/-- Recoloring an edge `s(u, v)` to `c` preserves any two-color subgraph whose colors `a` and
`b` avoid both the old color `f.get u v huv` and the new color `c`. -/
theorem labelGraph_recolorEdge_sup_eq_of_ne (f : H.EdgeLabeling α) {u v : V} (huv : H.Adj u v)
    {a b c : α} (ha_old : a ≠ f.get u v huv) (hb_old : b ≠ f.get u v huv)
    (ha_new : a ≠ c) (hb_new : b ≠ c) :
    (recolorEdge f u v c).labelGraph a ⊔ (recolorEdge f u v c).labelGraph b =
      f.labelGraph a ⊔ f.labelGraph b := by
  rw [labelGraph_recolorEdge_eq_of_ne f huv ha_old ha_new,
    labelGraph_recolorEdge_eq_of_ne f huv hb_old hb_new]

end RecolorInvariance

section UniqueTailRecoloring

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `γ ∈ uniqueTailColors g x y` appears in `tailColors g x x'` and does not extend `g`
acyclically to `s(x, y)`, then recoloring any other incident `G'`-edge `s(x, u)` (`u ≠ x'`) to `γ`
preserves acyclicity on `G' = G.deleteEdges {s(x, y)}`. -/
theorem isAcyclicEdgeColoring_recolorEdge_of_mem_uniqueTailColors {x y x' u : V}
    (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hx' : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x x')
    (hu : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x u)
    (hu_ne : u ≠ x') {γ : α} (hγ : γ ∈ uniqueTailColors g x y)
    (hγx' : γ ∈ tailColors g x x')
    (hnot : ¬ G.IsAcyclicEdgeColoring (extendDelete g γ)) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring (recolorEdge g x u γ) := by
  let G' := G.deleteEdges ({s(x, y)} : Set (Sym2 V))
  obtain ⟨hγx, hγy⟩ :=
    mem_candidateColorFinset.mp (uniqueTailColors_subset_candidateColorFinset g x y hγ)
  have hγ_ne_gxu : γ ≠ g.get x u hu := fun heq ↦
    hγx (mem_incidentColors.mpr ⟨u, hu, heq.symm⟩)
  have hγ_not_ux : γ ∉ tailColors g u x := fun hm ↦
    hγx (tailColors_subset_incidentColors g u x hm)
  have hγ_not_xu : γ ∉ tailColors g x u :=
    notMem_tailColors_of_mem_uniqueTailColors hγ hx' hγx' hu hu_ne
  have hγ_not_u : γ ∉ incidentColors g u := by
    intro hm
    have her : γ ∈ (incidentColors g u).erase (g.get x u hu) :=
      Finset.mem_erase.mpr ⟨hγ_ne_gxu, hm⟩
    rw [← tailColors_eq_incidentColors_erase hg.isProperEdgeColoring hu] at her
    exact hγ_not_xu her
  have hu_ne_y : u ≠ y := by
    intro rfl
    exact (deleteEdges_adj.mp hu).2 rfl
  have hcrit : HasCriticalPath g (g.get x x' hx') γ x y :=
    hasCriticalPath_of_mem_uniqueTailColors hxy hg hγ hx' hγx' hnot
  refine (isAcyclicEdgeColoring_recolorEdge_iff_of_ne hg hu hγ_ne_gxu).mpr
    ⟨hγ_not_ux, hγ_not_xu, fun θ hθ ↦ ?_⟩
  obtain ⟨hθ_ux, _⟩ := Finset.mem_inter.mp hθ
  by_cases hθ_eq : θ = g.get x x' hx'
  · rw [hθ_eq]
    exact not_reachable_third_vertex_of_not_mem hg.isProperEdgeColoring
      hu.ne hxy.ne hu_ne_y hγx hγ_not_u hγy hcrit.reachable
  · refine not_reachable_of_not_mem_tailColors hg.isProperEdgeColoring hu.ne hγx ?_ ?_
    · intro h heq
      rw [tailColors_eq_incidentColors_erase hg.isProperEdgeColoring hu.symm] at hθ_ux
      exact (Finset.mem_erase.mp hθ_ux).1 (heq.symm.trans (g.get_comm u x h))
    · intro w hw hcol
      have hw_ne_x' : w ≠ x' := by
        intro rfl
        exact hθ_eq hcol.symm
      exact notMem_tailColors_of_mem_uniqueTailColors hγ hx' hγx' hw hw_ne_x'

/-- Under non-extendability on `s(x, y)` with `4 ≤ k ≤ G.maxDegree` and `G.degree x ≤ k`, the
candidate color finset is not contained in `tailColors g x x'` for any `G'`-neighbor `x'` of
`x`. -/
theorem candidateColorFinset_sdiff_tailColors_nonempty {x y x' : V} {k : ℕ}
    (hk : 4 ≤ k) (hkΔ : k ≤ G.maxDegree) (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hp : Fintype.card α = kDegPaletteSize k G.maxDegree)
    (hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c))
    (hx' : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x x') :
    (candidateColorFinset g x y \ tailColors g x x').Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  have hC' : #(candidateColorFinset g x y) ≤ G.maxDegree - 1 :=
    (Finset.card_le_card hemp).trans (card_tailColors_deleteEdges_le_maxDegree_sub_one g hx')
  have hC'' : 2 * #(incidentUnionColors g x y) ≤ 2 * G.maxDegree + k - 1 :=
    two_mul_card_incidentUnionColors_le hk hkΔ hxy hx hg hp hno
  have hsum : #(candidateColorFinset g x y) + #(incidentUnionColors g x y) = Fintype.card α :=
    card_candidateColorFinset_add_card_incidentUnionColors g x y
  have hp_low : (k + 1) * G.maxDegree + 2 ≤ 2 * Fintype.card α := by
    rw [hp]
    exact two_mul_kDegPaletteSize_ge k G.maxDegree
  have h5Δ : 5 * G.maxDegree ≤ (k + 1) * G.maxDegree :=
    Nat.mul_le_mul_right G.maxDegree (by omega)
  omega

omit [Fintype α] in
private lemma notMem_incidentColors_recolorEdge_left {H : SimpleGraph V} [DecidableRel H.Adj]
    (f : H.EdgeLabeling α) {u v : V} (huv : H.Adj u v) {c d : α}
    (hne : d ≠ c) (hd : d ∉ incidentColors f u) :
    d ∉ incidentColors (recolorEdge f u v c) u := by
  rw [incidentColors_recolorEdge_left f huv c, Finset.mem_insert, not_or]
  exact ⟨hne, fun hm ↦ hd (tailColors_subset_incidentColors f v u hm)⟩

omit [Fintype α] in
private lemma isAcyclicEdgeColoring_extendDelete_of_forall_tailColors {x y : V}
    (hxy : G.Adj x y)
    {h : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hh : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring h) {c : α}
    (hcx : c ∉ incidentColors h x) (hcy : c ∉ incidentColors h y)
    (htail : ∀ w (hw : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x w),
      h.get x w hw ∈ incidentColors h y → c ∉ tailColors h x w) :
    G.IsAcyclicEdgeColoring (extendDelete h c) := by
  refine (isAcyclicEdgeColoring_extendDelete_iff hxy hh c).mpr ⟨hcx, hcy, fun η hη ↦ ?_⟩
  refine not_reachable_of_not_mem_tailColors hh.isProperEdgeColoring hxy.ne hcx
    (fun hadj ↦ False.elim ((deleteEdges_adj.mp hadj).2 rfl)) fun w hw hcol ↦ ?_
  exact htail w hw (hcol.symm ▸ (Finset.mem_inter.mp hη).2)

private lemma double_recolor_contradiction {x y x' x₁ x₂ : V} {α_col β_col γ : α}
    (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hno_G : ∀ f : G.EdgeLabeling α, ¬ G.IsAcyclicEdgeColoring f)
    (hx' : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x x')
    (hx₁ : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x x₁)
    (hx₂ : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x x₂)
    (hx₁_ne_x' : x₁ ≠ x') (hx₂_ne_x' : x₂ ≠ x')
    (hα : α_col ∈ uniqueTailColors g x y) (hβ : β_col ∈ uniqueTailColors g x y)
    (hαβ : α_col ≠ β_col)
    (hαx' : α_col ∈ tailColors g x x') (hβx' : β_col ∈ tailColors g x x')
    (hγD : γ ∈ candidateColorFinset g x y \ tailColors g x x')
    (hγ_only : ∀ w, (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj x w →
      w ≠ x₁ → w ≠ x₂ → γ ∉ tailColors g x w) :
    False := by
  let G' := G.deleteEdges ({s(x, y)} : Set (Sym2 V))
  have hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c) :=
    fun c ↦ hno_G (extendDelete g c)
  obtain ⟨hαx, hαy⟩ :=
    mem_candidateColorFinset.mp (uniqueTailColors_subset_candidateColorFinset g x y hα)
  obtain ⟨hβx, hβy⟩ :=
    mem_candidateColorFinset.mp (uniqueTailColors_subset_candidateColorFinset g x y hβ)
  obtain ⟨hγC', hγ_not_x'⟩ := Finset.mem_sdiff.mp hγD
  obtain ⟨hγx, hγy⟩ := mem_candidateColorFinset.mp hγC'
  have hγ_ne_α : γ ≠ α_col := fun heq ↦ hγ_not_x' (heq ▸ hαx')
  have hγ_ne_β : γ ≠ β_col := fun heq ↦ hγ_not_x' (heq ▸ hβx')
  let g₁ := recolorEdge g x x₁ α_col
  have hg₁ : G'.IsAcyclicEdgeColoring g₁ :=
    isAcyclicEdgeColoring_recolorEdge_of_mem_uniqueTailColors hxy hg hx' hx₁ hx₁_ne_x' hα hαx'
      (hno α_col)
  have hg_β : G'.IsAcyclicEdgeColoring (recolorEdge g x x₂ β_col) :=
    isAcyclicEdgeColoring_recolorEdge_of_mem_uniqueTailColors hxy hg hx' hx₂ hx₂_ne_x' hβ hβx'
      (hno β_col)
  have hβ_ne_gx₂ : β_col ≠ g.get x x₂ hx₂ := fun heq ↦
    hβx (mem_incidentColors.mpr ⟨x₂, hx₂, heq.symm⟩)
  have hβ_ne_gx₁ : β_col ≠ g.get x x₁ hx₁ := fun heq ↦
    hβx (mem_incidentColors.mpr ⟨x₁, hx₁, heq.symm⟩)
  obtain ⟨_, _, hreach_β⟩ :=
    (isAcyclicEdgeColoring_recolorEdge_iff_of_ne hg hx₂ hβ_ne_gx₂).mp hg_β
  have hβ_not_g₁x : β_col ∉ incidentColors g₁ x :=
    notMem_incidentColors_recolorEdge_left g hx₁ hαβ.symm hβx
  have hβ_ne_g₁x₂ : β_col ≠ g₁.get x x₂ hx₂ := fun heq ↦
    hβ_not_g₁x (mem_incidentColors.mpr ⟨x₂, hx₂, heq.symm⟩)
  have hβ_not_g₁_x₂x : β_col ∉ tailColors g₁ x₂ x := fun hm ↦
    hβ_not_g₁x (tailColors_subset_incidentColors g₁ x₂ x hm)
  have htail_g₁_xx₂ : tailColors g₁ x x₂ = tailColors g x x₂ :=
    tailColors_recolorEdge_of_ne_left g hx₂.ne.symm α_col
  have hβ_not_g₁_xx₂ : β_col ∉ tailColors g₁ x x₂ :=
    htail_g₁_xx₂ ▸ notMem_tailColors_of_mem_uniqueTailColors hβ hx' hβx' hx₂ hx₂_ne_x'
  let g₂ := recolorEdge g₁ x x₂ β_col
  have hg₂ : G'.IsAcyclicEdgeColoring g₂ := by
    refine (isAcyclicEdgeColoring_recolorEdge_iff_of_ne hg₁ hx₂ hβ_ne_g₁x₂).mpr
      ⟨hβ_not_g₁_x₂x, hβ_not_g₁_xx₂, fun θ hθ ↦ ?_⟩
    obtain ⟨hθ_left, hθ_right⟩ := Finset.mem_inter.mp hθ
    rw [htail_g₁_xx₂] at hθ_right
    have hθ_ne_α : θ ≠ α_col := fun heq ↦
      notMem_tailColors_of_mem_uniqueTailColors hα hx' hαx' hx₂ hx₂_ne_x' (heq ▸ hθ_right)
    obtain ⟨w, hw, hwx₂, hcol⟩ := mem_tailColors.mp hθ_left
    obtain ⟨hwx₁, hcol_g⟩ := ne_and_get_eq_of_recolorEdge_get g hw hcol hθ_ne_α
    have hθ_ne_gx₁ : θ ≠ g.get x x₁ hx₁ := fun heq ↦
      hwx₁ (get_injOn_neighborFinset hg.isProperEdgeColoring hw hx₁ (hcol_g.trans heq))
    rw [labelGraph_recolorEdge_sup_eq_of_ne g hx₁ hθ_ne_gx₁ hβ_ne_gx₁ hθ_ne_α hαβ.symm]
    exact hreach_β θ (Finset.mem_inter.mpr ⟨mem_tailColors.mpr ⟨w, hw, hwx₂, hcol_g⟩, hθ_right⟩)
  have hy_ne_x₁ : y ≠ x₁ := fun heq ↦ (deleteEdges_adj.mp hx₁).2 (heq ▸ rfl)
  have hy_ne_x₂ : y ≠ x₂ := fun heq ↦ (deleteEdges_adj.mp hx₂).2 (heq ▸ rfl)
  have hinc_g₂_y : incidentColors g₂ y = incidentColors g y :=
    (incidentColors_recolorEdge_of_ne g₁ hxy.ne.symm hy_ne_x₂ β_col).trans
      (incidentColors_recolorEdge_of_ne g hxy.ne.symm hy_ne_x₁ α_col)
  have hγ_not_g₂x : γ ∉ incidentColors g₂ x :=
    notMem_incidentColors_recolorEdge_left g₁ hx₂ hγ_ne_β
      (notMem_incidentColors_recolorEdge_left g hx₁ hγ_ne_α hγx)
  refine hno_G (extendDelete g₂ γ)
    (isAcyclicEdgeColoring_extendDelete_of_forall_tailColors hxy hg₂ hγ_not_g₂x
      (hinc_g₂_y ▸ hγy) fun w hw hmem_y ↦ ?_)
  rw [hinc_g₂_y] at hmem_y
  have hne_β : g₂.get x w hw ≠ β_col := fun heq ↦ hβy (heq ▸ hmem_y)
  obtain ⟨hwx₂, hcol₁⟩ := ne_and_get_eq_of_recolorEdge_get g₁ hw rfl hne_β
  obtain ⟨hwx₁, _⟩ :=
    ne_and_get_eq_of_recolorEdge_get g hw hcol₁ (fun heq ↦ hαy (heq ▸ hmem_y))
  change γ ∉ tailColors (recolorEdge g₁ x x₂ β_col) x w
  rw [tailColors_recolorEdge_of_ne_left g₁ hw.ne.symm β_col,
    tailColors_recolorEdge_of_ne_left g hw.ne.symm α_col]
  exact hγ_only w hw hwx₁ hwx₂

/-- When `G` admits no acyclic edge coloring with palette `α` of size
`kDegPaletteSize k G.maxDegree` (`4 ≤ k ≤ G.maxDegree`, `G.degree x ≤ k`), at least two vertices
in `commonColorNeighbors g x y` see colors from `uniqueTailColors g x y`. -/
theorem two_le_card_commonColorNeighbors_seeing_uniqueTailColors {x y : V} {k : ℕ}
    (hk : 4 ≤ k) (hkΔ : k ≤ G.maxDegree) (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hp : Fintype.card α = kDegPaletteSize k G.maxDegree)
    (hno_G : ∀ f : G.EdgeLabeling α, ¬ G.IsAcyclicEdgeColoring f) :
    2 ≤ #((commonColorNeighbors g x y).filter fun u ↦
      (tailColors g x u ∩ uniqueTailColors g x y).Nonempty) := by
  let G' := G.deleteEdges ({s(x, y)} : Set (Sym2 V))
  have hno : ∀ c : α, ¬ G.IsAcyclicEdgeColoring (extendDelete g c) :=
    fun c ↦ hno_G (extendDelete g c)
  set Sstar := (commonColorNeighbors g x y).filter fun u ↦
    (tailColors g x u ∩ uniqueTailColors g x y).Nonempty
  by_contra hlt2
  have hle1 : #Sstar ≤ 1 := by omega
  have h2C : 1 < #(uniqueTailColors g x y) :=
    Nat.one_lt_two.trans_le (two_le_card_uniqueTailColors hk hkΔ hxy hx hg hp hno)
  obtain ⟨α_col, β_col, hα, hβ, hαβ⟩ := Finset.one_lt_card_iff.mp h2C
  obtain ⟨x', hx'S, hαx'⟩ :=
    exists_mem_commonColorNeighbors_of_mem_uniqueTailColors hxy hg hno hα
  have hx' : G'.Adj x x' := adj_of_mem_commonColorNeighbors hx'S
  have hx'_mem : x' ∈ Sstar :=
    Finset.mem_filter.mpr ⟨hx'S, ⟨α_col, Finset.mem_inter.mpr ⟨hαx', hα⟩⟩⟩
  have hCstar_sub : uniqueTailColors g x y ⊆ tailColors g x x' := by
    intro η hη
    obtain ⟨u, huS, hηu⟩ :=
      exists_mem_commonColorNeighbors_of_mem_uniqueTailColors hxy hg hno hη
    have hu_mem : u ∈ Sstar := Finset.mem_filter.mpr ⟨huS, ⟨η, Finset.mem_inter.mpr ⟨hηu, hη⟩⟩⟩
    exact (Finset.card_le_one_iff.mp hle1 hu_mem hx'_mem) ▸ hηu
  let U := (G'.neighborFinset x).erase x'
  let D := candidateColorFinset g x y \ tailColors g x x'
  have hD_ne : D.Nonempty :=
    candidateColorFinset_sdiff_tailColors_nonempty hk hkΔ hxy hx hg hp hno hx'
  have hfilter_eq : ∀ {γ : α}, γ ∈ D →
      U.filter (fun u ↦ γ ∈ tailColors g x u) =
        (G'.neighborFinset x).filter (fun u ↦ γ ∈ tailColors g x u) := by
    intro γ hγD
    have hγ_not_x' : γ ∉ tailColors g x x' := (Finset.mem_sdiff.mp hγD).2
    ext u
    simp only [U, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hu⟩, hγu⟩ ↦ ⟨hu, hγu⟩,
      fun ⟨hu, hγu⟩ ↦ ⟨⟨fun heq ↦ hγ_not_x' (heq ▸ hγu), hu⟩, hγu⟩⟩
  by_cases hcase : ∃ γ ∈ D, #(U.filter fun u ↦ γ ∈ tailColors g x u) ≤ 2
  · obtain ⟨γ, hγD, hle2⟩ := hcase
    obtain ⟨hγC', hγ_not_x'⟩ := Finset.mem_sdiff.mp hγD
    have hmult_ge1 : 1 ≤ tailColorMultiplicity g x γ :=
      one_le_tailColorMultiplicity_of_mem_candidateColorFinset hxy hg hno hγC'
    have hmult_ne1 : tailColorMultiplicity g x γ ≠ 1 := fun heq ↦
      hγ_not_x' (hCstar_sub (mem_uniqueTailColors.mpr ⟨hγC', heq⟩))
    have hcard_eq2 : #(U.filter fun u ↦ γ ∈ tailColors g x u) = 2 := by
      have hfm : #(U.filter fun u ↦ γ ∈ tailColors g x u) = tailColorMultiplicity g x γ := by
        rw [hfilter_eq hγD, tailColorMultiplicity_def]
      omega
    obtain ⟨x₁, x₂, _, hpair⟩ := Finset.card_eq_two.mp hcard_eq2
    obtain ⟨hx₁_ne_x', hx₁_nbr⟩ := Finset.mem_erase.mp
      (Finset.mem_filter.mp (hpair ▸ Finset.mem_insert_self x₁ {x₂})).1
    obtain ⟨hx₂_ne_x', hx₂_nbr⟩ := Finset.mem_erase.mp
      (Finset.mem_filter.mp
        (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))).1
    refine double_recolor_contradiction hxy hg hno_G hx'
      ((G'.mem_neighborFinset x x₁).mp hx₁_nbr) ((G'.mem_neighborFinset x x₂).mp hx₂_nbr)
      hx₁_ne_x' hx₂_ne_x' hα hβ hαβ hαx' (hCstar_sub hβ) hγD fun w hw hwx₁ hwx₂ hγw ↦ ?_
    have hw_filt : w ∈ ({x₁, x₂} : Finset V) := by
      rw [← hpair, hfilter_eq hγD]
      exact Finset.mem_filter.mpr ⟨(G'.mem_neighborFinset x w).mpr hw, hγw⟩
    rcases Finset.mem_insert.mp hw_filt with rfl | hw_s
    · exact hwx₁ rfl
    · exact hwx₂ (Finset.mem_singleton.mp hw_s)
  · push Not at hcase
    obtain ⟨γ₀, hγ₀⟩ := hD_ne
    have h3_le_U : 3 ≤ #U :=
      (Nat.succ_le_of_lt (hcase γ₀ hγ₀)).trans (Finset.card_filter_le _ _)
    have hU_add : #U + 1 ≤ k - 1 := by
      have hcard_erase := Finset.card_erase_add_one ((G'.mem_neighborFinset x x').mpr hx')
      change #U + 1 = #(G'.neighborFinset x) at hcard_erase
      rw [hcard_erase, card_neighborFinset_eq_degree]
      exact degree_deleteEdges_le_sub_one_of_le hxy hx
    have hk5 : 5 ≤ k := by omega
    have hU_le : #U ≤ k - 2 := by omega
    have h3D : 3 * #D ≤ (k - 2) * (G.maxDegree - 1) := by
      calc 3 * #D
          = ∑ _γ ∈ D, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ γ ∈ D, #(U.filter fun u ↦ γ ∈ tailColors g x u) :=
            Finset.sum_le_sum fun γ hγ ↦ Nat.succ_le_of_lt (hcase γ hγ)
        _ ≤ #U * (G.maxDegree - 1) :=
            sum_card_filter_tailColors_le g x U D fun u hu ↦
              card_tailColors_deleteEdges_le_maxDegree_sub_one g
                ((G'.mem_neighborFinset x u).mp (Finset.mem_of_mem_erase hu))
        _ ≤ (k - 2) * (G.maxDegree - 1) := Nat.mul_le_mul_right _ hU_le
    have hC'_le : #(candidateColorFinset g x y) ≤ #D + (G.maxDegree - 1) := by
      have hsub : candidateColorFinset g x y ⊆ D ∪ tailColors g x x' := by
        change candidateColorFinset g x y ⊆
          (candidateColorFinset g x y \ tailColors g x x') ∪ tailColors g x x'
        rw [Finset.sdiff_union_self_eq_union]
        exact Finset.subset_union_left
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (card_tailColors_deleteEdges_le_maxDegree_sub_one g hx') _))
    have hC'' : 2 * #(incidentUnionColors g x y) ≤ 2 * G.maxDegree + k - 1 :=
      two_mul_card_incidentUnionColors_le hk hkΔ hxy hx hg hp hno
    have hsum : #(candidateColorFinset g x y) + #(incidentUnionColors g x y) = Fintype.card α :=
      card_candidateColorFinset_add_card_incidentUnionColors g x y
    have hp_low : (k + 1) * G.maxDegree + 2 ≤ 2 * Fintype.card α :=
      hp ▸ two_mul_kDegPaletteSize_ge k G.maxDegree
    have h6_ineq : 3 * ((k + 1) * G.maxDegree + 2) ≤
        2 * ((k - 2) * (G.maxDegree - 1)) + 6 * (G.maxDegree - 1) +
          3 * (2 * G.maxDegree + k - 1) := by
      omega
    obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le hk5
    obtain ⟨d₀, hd₀⟩ := Nat.exists_eq_add_of_le hkΔ
    rw [hd₀] at h6_ineq
    have hpoly :
        3 * ((5 + k₀ + 1) * (5 + k₀ + d₀) + 2) =
          (2 * ((5 + k₀ - 2) * (5 + k₀ + d₀ - 1)) + 6 * (5 + k₀ + d₀ - 1) +
            3 * (2 * (5 + k₀ + d₀) + (5 + k₀) - 1)) +
          (k₀ * k₀ + k₀ * d₀ + 4 * k₀ + 6) := by
      rw [show 5 + k₀ - 2 = k₀ + 3 by omega,
        show 5 + k₀ + d₀ - 1 = k₀ + d₀ + 4 by omega,
        show 2 * (5 + k₀ + d₀) + (5 + k₀) - 1 = 3 * k₀ + 2 * d₀ + 14 by omega]
      ring
    omega

/-- Existential form of `two_le_card_commonColorNeighbors_seeing_uniqueTailColors`: there exist
two distinct vertices `x₁, x₂ ∈ commonColorNeighbors g x y` seeing colors in
`uniqueTailColors g x y`. -/
theorem exists_two_commonColorNeighbors_uniqueTailColors {x y : V} {k : ℕ}
    (hk : 4 ≤ k) (hkΔ : k ≤ G.maxDegree) (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hp : Fintype.card α = kDegPaletteSize k G.maxDegree)
    (hno_G : ∀ f : G.EdgeLabeling α, ¬ G.IsAcyclicEdgeColoring f) :
    ∃ x₁ ∈ commonColorNeighbors g x y, ∃ x₂ ∈ commonColorNeighbors g x y,
      x₁ ≠ x₂ ∧
      ∃ γ ∈ uniqueTailColors g x y, ∃ η ∈ uniqueTailColors g x y,
        γ ∈ tailColors g x x₁ ∧ η ∈ tailColors g x x₂ := by
  have h2 := two_le_card_commonColorNeighbors_seeing_uniqueTailColors hk hkΔ hxy hx hg hp hno_G
  obtain ⟨x₁, x₂, hx₁, hx₂, hx₁₂⟩ := Finset.one_lt_card_iff.mp (Nat.one_lt_two.trans_le h2)
  obtain ⟨hx₁S, γ, hγ⟩ := Finset.mem_filter.mp hx₁
  obtain ⟨hx₂S, η, hη⟩ := Finset.mem_filter.mp hx₂
  exact ⟨x₁, hx₁S, x₂, hx₂S, hx₁₂, γ, (Finset.mem_inter.mp hγ).2, η,
    (Finset.mem_inter.mp hη).2, (Finset.mem_inter.mp hγ).1, (Finset.mem_inter.mp hη).1⟩

omit [DecidableEq V] [DecidableEq α] in
/-- Given an acyclic edge coloring `g` of `G.deleteEdges {s(x, y)}` using a palette `α` of size
`kDegPaletteSize k G.maxDegree` with `4 ≤ k ≤ G.maxDegree` and `G.degree x ≤ k`, `G` admits an
acyclic edge coloring with palette `α`. -/
theorem exists_extend_of_le_maxDegree {x y : V} {k : ℕ}
    (hk : 4 ≤ k) (hkΔ : k ≤ G.maxDegree) (hxy : G.Adj x y) (hx : G.degree x ≤ k)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hp : Fintype.card α = kDegPaletteSize k G.maxDegree) :
    ∃ f : G.EdgeLabeling α, G.IsAcyclicEdgeColoring f := by
  classical
  let G' := G.deleteEdges ({s(x, y)} : Set (Sym2 V))
  by_contra hnone
  push Not at hnone
  obtain ⟨x₁, hx₁S, x₂, hx₂S, hx₁₂, γ, hγ, η, hη, hγx₁, hηx₂⟩ :=
    exists_two_commonColorNeighbors_uniqueTailColors hk hkΔ hxy hx hg hp hnone
  have hx₁ : G'.Adj x x₁ := adj_of_mem_commonColorNeighbors hx₁S
  have hx₂ : G'.Adj x x₂ := adj_of_mem_commonColorNeighbors hx₂S
  obtain ⟨_, hγy⟩ :=
    mem_candidateColorFinset.mp (uniqueTailColors_subset_candidateColorFinset g x y hγ)
  obtain ⟨hηx, hηy⟩ :=
    mem_candidateColorFinset.mp (uniqueTailColors_subset_candidateColorFinset g x y hη)
  have hη_ne_γ : η ≠ γ := fun heq ↦
    notMem_tailColors_of_mem_uniqueTailColors hγ hx₁ hγx₁ hx₂ hx₁₂.symm (heq ▸ hηx₂)
  let g' := recolorEdge g x x₂ γ
  have hg' : G'.IsAcyclicEdgeColoring g' :=
    isAcyclicEdgeColoring_recolorEdge_of_mem_uniqueTailColors hxy hg hx₁ hx₂ hx₁₂.symm hγ hγx₁
      (hnone (extendDelete g γ))
  have hy_ne_x₂ : y ≠ x₂ := fun heq ↦ (deleteEdges_adj.mp hx₂).2 (heq ▸ rfl)
  have hinc_g'_y : incidentColors g' y = incidentColors g y :=
    incidentColors_recolorEdge_of_ne g hxy.ne.symm hy_ne_x₂ γ
  refine hnone (extendDelete g' η)
    (isAcyclicEdgeColoring_extendDelete_of_forall_tailColors hxy hg'
      (notMem_incidentColors_recolorEdge_left g hx₂ hη_ne_γ hηx)
      (hinc_g'_y ▸ hηy) fun w hw hmem_y ↦ ?_)
  rw [hinc_g'_y] at hmem_y
  have hne_γ : g'.get x w hw ≠ γ := fun heq ↦ hγy (heq ▸ hmem_y)
  obtain ⟨hwx₂, _⟩ := ne_and_get_eq_of_recolorEdge_get g hw rfl hne_γ
  change η ∉ tailColors (recolorEdge g x x₂ γ) x w
  rw [tailColors_recolorEdge_of_ne_left g hw.ne.symm γ]
  exact notMem_tailColors_of_mem_uniqueTailColors hη hx₂ hηx₂ hw hwx₂

omit [DecidableEq V] [DecidableEq α] in
private lemma exists_extend_of_maxDegree_le_three {x y : V} {k : ℕ}
    (hk : 4 ≤ k) (hΔ : G.maxDegree ≤ 3) (hxy : G.Adj x y)
    {g : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).EdgeLabeling α}
    (hg : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColoring g)
    (hp : Fintype.card α = kDegPaletteSize k G.maxDegree) :
    ∃ f : G.EdgeLabeling α, G.IsAcyclicEdgeColoring f := by
  classical
  let G' := G.deleteEdges ({s(x, y)} : Set (Sym2 V))
  set Δ := G.maxDegree
  have hΔ_pos : 1 ≤ Δ :=
    Nat.succ_le_of_lt (hxy.degree_pos_left.trans_le (G.degree_le_maxDegree x))
  have hx_deg : G'.degree x ≤ Δ - 1 :=
    degree_deleteEdges_le_sub_one_of_le hxy (G.degree_le_maxDegree x)
  have hy_deg : G'.degree y ≤ Δ - 1 :=
    degree_deleteEdges_right_le_maxDegree_sub_one hxy
  have hS_le : #(commonColorNeighbors g x y) ≤ Δ - 1 :=
    (Finset.card_le_card (commonColorNeighbors_subset_neighborFinset g x y)).trans
      ((G'.card_neighborFinset_eq_degree x).trans_le hx_deg)
  have hbi_le :
      #((commonColorNeighbors g x y).biUnion (tailColors g x)) ≤ (Δ - 1) * (Δ - 1) := by
    calc #((commonColorNeighbors g x y).biUnion (tailColors g x))
        ≤ ∑ u ∈ commonColorNeighbors g x y, #(tailColors g x u) := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ commonColorNeighbors g x y, (Δ - 1) :=
          Finset.sum_le_sum fun u hu ↦
            card_tailColors_deleteEdges_le_maxDegree_sub_one g
              (adj_of_mem_commonColorNeighbors hu)
      _ = #(commonColorNeighbors g x y) * (Δ - 1) := by simp
      _ ≤ (Δ - 1) * (Δ - 1) := Nat.mul_le_mul_right _ hS_le
  have hloc_le : #(localEdgeColors g x y) ≤ (Δ - 1) + (Δ - 1) + (Δ - 1) * (Δ - 1) := by
    rw [localEdgeColors_eq]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((card_incidentColors_le_degree g y).trans hy_deg)
        ((card_incidentColors_le_degree g x).trans hx_deg))) hbi_le)
  have hp_ge4 : kDegPaletteSize 4 Δ ≤ #(Finset.univ : Finset α) := by
    rw [Finset.card_univ, hp]
    exact kDegPaletteSize_mono_left hk Δ
  have hlt_univ : #(localEdgeColors g x y) < #(Finset.univ : Finset α) := by
    rw [kDegPaletteSize_eq] at hp_ge4
    have hcases : Δ = 1 ∨ Δ = 2 ∨ Δ = 3 := by omega
    rcases hcases with h | h | h <;> (rw [h] at hloc_le hp_ge4; omega)
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  exact ⟨extendDelete g c,
    isAcyclicEdgeColoring_extendDelete_of_notMem_localEdgeColors hxy hg hc⟩

end UniqueTailRecoloring

section MainBound

private lemma isAcyclicEdgeColorable_kDegPaletteSize_aux {V : Type*} [Fintype V] :
    ∀ (m : ℕ) {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ},
      #G.edgeFinset = m → 4 ≤ k → G.IsDegenerate k →
      G.IsAcyclicEdgeColorable (kDegPaletteSize k G.maxDegree) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hcore : ∀ {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ},
        #G.edgeFinset = m → 4 ≤ k → G.IsDegenerate k →
        (k ≤ G.maxDegree ∨ G.maxDegree ≤ 3) →
        G.IsAcyclicEdgeColorable (kDegPaletteSize k G.maxDegree) := by
      intro G _ k hm hk hG hcase
      by_cases hbot : G = ⊥
      · subst hbot; exact isAcyclicEdgeColorable_bot _
      · obtain ⟨x, y, hxy, hx, _⟩ := exists_specialEdge hG hbot
        have hlt : #(G.deleteEdges ({s(x, y)} : Set (Sym2 V))).edgeFinset < m :=
          hm ▸ card_edgeFinset_deleteEdges_singleton_lt hxy
        have hG'_col : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).IsAcyclicEdgeColorable
            (kDegPaletteSize k G.maxDegree) :=
          (ih _ hlt rfl hk (hG.mono_graph (G.deleteEdges_le _))).mono
            (kDegPaletteSize_mono_right k (maxDegree_deleteEdges_singleton_le x y))
        obtain ⟨g, hg⟩ := isAcyclicEdgeColorable_iff.mp hG'_col
        rcases hcase with hkΔ | hΔ3
        · exact isAcyclicEdgeColorable_iff.mpr
            (exists_extend_of_le_maxDegree hk hkΔ hxy hx hg (Fintype.card_fin _))
        · exact isAcyclicEdgeColorable_iff.mpr
            (exists_extend_of_maxDegree_le_three hk hΔ3 hxy hg (Fintype.card_fin _))
    intro G _ k hm hk hG
    by_cases hkΔ : k ≤ G.maxDegree
    · exact hcore hm hk hG (Or.inl hkΔ)
    · by_cases hΔ3 : G.maxDegree ≤ 3
      · exact hcore hm hk hG (Or.inr hΔ3)
      · exact (hcore hm (by omega) (isSubgraphDegenerate_maxDegree G).isDegenerate
          (Or.inl le_rfl)).mono (kDegPaletteSize_mono_left (by omega) G.maxDegree)

/-- Every `k`-degenerate finite simple graph with `4 ≤ k` is acyclically edge-colorable with
`⌈((k + 1) / 2) * G.maxDegree⌉₊ + 1` colors. -/
theorem isAcyclicEdgeColorable_of_isDegenerate {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k) (hG : G.IsDegenerate k) :
    G.IsAcyclicEdgeColorable (⌈((k + 1 : ℝ) / 2) * (G.maxDegree : ℝ)⌉₊ + 1) :=
  kDegPaletteSize_def k G.maxDegree ▸
    isAcyclicEdgeColorable_kDegPaletteSize_aux #G.edgeFinset rfl hk hG

/-- Every `k`-subgraph-degenerate finite simple graph with `4 ≤ k` is acyclically edge-colorable
with `⌈((k + 1) / 2) * G.maxDegree⌉₊ + 1` colors. -/
theorem isAcyclicEdgeColorable_of_isSubgraphDegenerate {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k)
    (hG : G.IsSubgraphDegenerate k) :
    G.IsAcyclicEdgeColorable (⌈((k + 1 : ℝ) / 2) * (G.maxDegree : ℝ)⌉₊ + 1) :=
  isAcyclicEdgeColorable_of_isDegenerate hk hG.isDegenerate

/-- Upper bound on the acyclic chromatic index of a `k`-degenerate finite simple graph (`4 ≤ k`):
`G.acyclicChromaticIndex ≤ ⌈((k + 1) / 2) * G.maxDegree⌉₊ + 1`. -/
theorem acyclicChromaticIndex_le_of_isDegenerate {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k) (hG : G.IsDegenerate k) :
    G.acyclicChromaticIndex ≤ (⌈((k + 1 : ℝ) / 2) * (G.maxDegree : ℝ)⌉₊ : ℕ∞) + 1 := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (isAcyclicEdgeColorable_of_isDegenerate hk hG).acyclicChromaticIndex_le

/-- Upper bound on the acyclic chromatic index of a `k`-subgraph-degenerate finite simple graph
(`4 ≤ k`): `G.acyclicChromaticIndex ≤ ⌈((k + 1) / 2) * G.maxDegree⌉₊ + 1`. -/
theorem acyclicChromaticIndex_le_of_isSubgraphDegenerate {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k)
    (hG : G.IsSubgraphDegenerate k) :
    G.acyclicChromaticIndex ≤ (⌈((k + 1 : ℝ) / 2) * (G.maxDegree : ℝ)⌉₊ : ℕ∞) + 1 :=
  acyclicChromaticIndex_le_of_isDegenerate hk hG.isDegenerate

end MainBound

section Witness

/-- Non-vacuity witness on the complete graph `(⊤ : SimpleGraph (Fin 5))`: it is `4`-degenerate,
not `3`-degenerate, has maximum degree `4`, and satisfies `acyclicChromaticIndex ≤ 11` via
`acyclicChromaticIndex_le_of_isDegenerate`. -/
theorem kDegenerateBound_witness_completeGraph_fin_five :
    (⊤ : SimpleGraph (Fin 5)).IsDegenerate 4 ∧
    ¬ (⊤ : SimpleGraph (Fin 5)).IsDegenerate 3 ∧
    (⊤ : SimpleGraph (Fin 5)).maxDegree = 4 ∧
    (⊤ : SimpleGraph (Fin 5)).acyclicChromaticIndex ≤ 11 := by
  have hdeg_eq : (⊤ : SimpleGraph (Fin 5)).degeneracy = 4 := by
    rw [degeneracy_top_of_finite]; simp
  have his4 : (⊤ : SimpleGraph (Fin 5)).IsDegenerate 4 :=
    hdeg_eq ▸ isDegenerate_degeneracy_of_finite (⊤ : SimpleGraph (Fin 5))
  have hnot3 : ¬ (⊤ : SimpleGraph (Fin 5)).IsDegenerate 3 := fun h3 ↦ by
    have hle := h3.isSubgraphDegenerate.degeneracy_le; omega
  have hmax : (⊤ : SimpleGraph (Fin 5)).maxDegree = 4 := by decide
  have haci : (⊤ : SimpleGraph (Fin 5)).acyclicChromaticIndex ≤ 11 := by
    have hbound := acyclicChromaticIndex_le_of_isDegenerate (le_refl 4) his4
    rw [hmax, ceil_half_add_one_mul] at hbound
    exact hbound.trans (by decide)
  exact ⟨his4, hnot3, hmax, haci⟩

end Witness

end Papers.arxiv_2305_01948
