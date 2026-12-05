module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13342.ClassicalCriticalGroup

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Graph.Connectivity.Bond

/-!
# The Classical Critical Group, Loop Deletion, Matrix--Tree Theorem, and Order Formula

Completes the classical abstract-graph critical group theory from Sections 2.1, 3, and 5 of
Merino--Moffatt--Noble under standard Lean axioms:

1. **Laplacian zero-sum property & vertex independence**: row/column sums of
   `G.weightedLaplacian (fun _ ↦ (1 : ℤ))` vanish, identifying `zeroSumCokernel` with
   `rowCokernel (G.reducedLaplacian (fun _ ↦ 1) q)` independently of the choice of root `q`.
2. **The classical critical group `K(G)`**: defined for every finite multigraph `G` as the direct
   product of component critical groups over `G.ConnectedComponent`, together with canonical
   additive isomorphisms to `zeroSumCokernel (Δ(G))`, `rowCokernel (Δ^q(G))`, and
   `rowCokernel (M(G⃗, T))` when `G` is connected.
3. **Loop-deletion invariance**: deleting any set of loop edges (in particular a single loop)
   leaves `G.weightedLaplacian`, `G.reducedLaplacian`, `zeroSumCokernel`, and
   `classicalCriticalGroup G` invariant.
4. **Kirchhoff's Matrix--Tree Theorem (`\label{kmt}`) and order (`\label{classicalorder}`)**:
   `det (G.reducedLaplacian 1 q) = G.spanningTreeCount`, `classicalCriticalGroup G` is finite,
   its order on a general finite multigraph is `∏ C : G.ConnectedComponent, C.1.spanningTreeCount`,
   and on a connected finite multigraph `Nat.card (classicalCriticalGroup G) = G.spanningTreeCount`.

## Source correspondence

Corresponds to `AAM_arxiv.tex` (§2.1, §3, §5):
- `\label{kmt}`: `matrixTreeTheorem_reducedLaplacian`,
  `matrixTreeTheorem_reducedLaplacian_of_connected`.
- `\label{thm:classicalcritgroups}`: `classicalCriticalGroupEquivReducedLaplacian`,
  `classicalCriticalGroupEquivZeroSumLaplacian`, `classicalCriticalGroupEquivCycleCocycle`.
- §2.1 loop-deletion & disconnected definition: `classicalCriticalGroupDeleteLoopsEquiv`,
  `classicalCriticalGroupDeleteLoopEquiv`, `classicalCriticalGroupEquivPiConnectedComponent`.
- `\label{classicalorder}`: `natCard_classicalCriticalGroup_eq_spanningTreeCount`,
  `natCard_classicalCriticalGroup_eq_prod`.
-/

public section

namespace Papers.arxiv_2308_13342

open scoped Matrix Graph

/-! ### 1. Laplacian row/column sums and root-vertex independence -/

section LaplacianCokernel

variable {α β : Type*}

/-- Every row sum of the unweighted multigraph Laplacian `G.weightedLaplacian (fun _ ↦ (1 : ℤ))`
vanishes. -/
theorem sum_weightedLaplacian_one_row (G : Graph α β) [Fintype V(G)] [Finite E(G)] (u : V(G)) :
    ∑ v : V(G), G.weightedLaplacian (fun _ ↦ (1 : ℤ)) u v = 0 := by
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let o := Graph.Orientation.ofEdgeEnds G
  rw [← incidenceMatrix_mul_transpose_eq_weightedLaplacian o]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.mul_sum, o.sum_incidenceMatrix_col e, mul_zero]

/-- Every column sum of the unweighted multigraph Laplacian `G.weightedLaplacian (fun _ ↦ (1 : ℤ))`
vanishes. -/
theorem sum_weightedLaplacian_one_col (G : Graph α β) [Fintype V(G)] [Finite E(G)] (v : V(G)) :
    ∑ u : V(G), G.weightedLaplacian (fun _ ↦ (1 : ℤ)) u v = 0 := by
  simp_rw [G.weightedLaplacian_symm _ _ v]
  exact sum_weightedLaplacian_one_row G v

/-- Isomorphism between the zero-sum Laplacian cokernel `(ℤ^{V(G)} ∩ 1^⊥) / ⟨Δ(G)⟩` and the
reduced Laplacian cokernel `ℤ^{V(G) \ {q}} / ⟨Δ^q(G)⟩` for any root `q`. -/
noncomputable def zeroSumCokernel_weightedLaplacian_equiv_reducedLaplacian (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] [DecidableEq α] (q : V(G)) :
    zeroSumCokernel (G.weightedLaplacian (fun _ ↦ (1 : ℤ))) ≃+
      rowCokernel (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q) := by
  rw [G.reducedLaplacian_def]
  exact zeroSumCokernelEquivReduced (sum_weightedLaplacian_one_row G)
    (sum_weightedLaplacian_one_col G) q q

/-- Independence of the reduced Laplacian cokernel from the deleted vertex `q`. -/
noncomputable def rowCokernelReducedLaplacianEquiv (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    [DecidableEq α] (p q : V(G)) :
    rowCokernel (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) p) ≃+
      rowCokernel (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q) :=
  (zeroSumCokernel_weightedLaplacian_equiv_reducedLaplacian G p).symm.trans
    (zeroSumCokernel_weightedLaplacian_equiv_reducedLaplacian G q)

end LaplacianCokernel

/-! ### 2. The classical critical group `K(G)` and canonical equivalences -/

section ClassicalCriticalGroupDef

variable {α β : Type*}

private def zeroSumCokernelEquivOfMatrixEq {n : Type*} (F₁ F₂ : Fintype n)
    {A₁ A₂ : Matrix n n ℤ} (hA : A₁ = A₂) :
    @zeroSumCokernel n F₁ A₁ ≃+ @zeroSumCokernel n F₂ A₂ := by
  cases Subsingleton.elim F₁ F₂
  subst hA
  exact AddEquiv.refl _

private def rowCokernelEquivOfMatrixEq {m n : Type*} (F₁ F₂ : Fintype m)
    {A₁ A₂ : Matrix m n ℤ} (hA : A₁ = A₂) :
    @rowCokernel m n F₁ A₁ ≃+ @rowCokernel m n F₂ A₂ := by
  cases Subsingleton.elim F₁ F₂
  subst hA
  exact AddEquiv.refl _

private noncomputable def addEquivPiCongrLeft {ι₁ ι₂ : Type*} (M : ι₂ → Type*)
    [∀ j, AddCommMonoid (M j)] (e : ι₁ ≃ ι₂) :
    (∀ i, M (e i)) ≃+ (∀ j, M j) where
  toEquiv := Equiv.piCongrLeft M e
  map_add' x y := by
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp [Equiv.piCongrLeft_apply_apply]

/-- The classical critical group `K(G)` of a finite multigraph `G`, defined as the direct product
over connected components `C : G.ConnectedComponent` of the zero-sum Laplacian cokernel
`(ℤ^{V(C)} ∩ 1^⊥) / ⟨Δ(C)⟩`. -/
noncomputable abbrev classicalCriticalGroup (G : Graph α β) [Finite V(G)] : Type _ :=
  ∀ C : G.ConnectedComponent,
    let _ : Fintype V(C.1) := ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono).fintype
    zeroSumCokernel (C.1.weightedLaplacian (fun _ ↦ (1 : ℤ)))

private lemma unique_connectedComponent_of_connected {G : Graph α β} (hG : G.Connected) :
    Nonempty (Unique G.ConnectedComponent) :=
  ⟨{ default := ⟨G, Graph.connected_iff_isConnectedComponentOf_self.mp hG⟩
     uniq := fun C ↦ Subtype.ext (hG.ext_of_isClosedSubgraph C.property.isClosedSubgraph
       C.property.nonempty) }⟩

/-- For a connected finite multigraph `G`, `classicalCriticalGroup G` is canonically isomorphic to
`zeroSumCokernel (G.weightedLaplacian (fun _ ↦ 1))`. -/
noncomputable def classicalCriticalGroupEquivZeroSumLaplacian (G : Graph α β) [Fintype V(G)]
    (hG : G.Connected) :
    classicalCriticalGroup G ≃+ zeroSumCokernel (G.weightedLaplacian (fun _ ↦ (1 : ℤ))) := by
  let _ : Unique G.ConnectedComponent := (unique_connectedComponent_of_connected hG).some
  have hdef : (default : G.ConnectedComponent) =
      ⟨G, Graph.connected_iff_isConnectedComponentOf_self.mp hG⟩ := Subsingleton.elim _ _
  let e1 : classicalCriticalGroup G ≃+
      @zeroSumCokernel V((default : G.ConnectedComponent).1)
        ((Set.toFinite V(G)).subset
          (default : G.ConnectedComponent).property.le.vertexSet_mono).fintype
        ((default : G.ConnectedComponent).1.weightedLaplacian (fun _ ↦ (1 : ℤ))) :=
    AddEquiv.piUnique fun C : G.ConnectedComponent ↦
      @zeroSumCokernel V(C.1)
        ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono).fintype
        (C.1.weightedLaplacian (fun _ ↦ (1 : ℤ)))
  refine e1.trans ?_
  rw [hdef]
  exact zeroSumCokernelEquivOfMatrixEq _ _ rfl

/-- For a connected finite multigraph `G` and root vertex `q`, `classicalCriticalGroup G` is
canonically isomorphic to `rowCokernel (G.reducedLaplacian (fun _ ↦ 1) q)`. -/
noncomputable def classicalCriticalGroupEquivReducedLaplacian (G : Graph α β) [Fintype V(G)]
    [Finite E(G)] [DecidableEq α] (hG : G.Connected) (q : V(G)) :
    classicalCriticalGroup G ≃+ rowCokernel (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q) :=
  (classicalCriticalGroupEquivZeroSumLaplacian G hG).trans
    (zeroSumCokernel_weightedLaplacian_equiv_reducedLaplacian G q)

/-- **Theorem (`\label{thm:classicalcritgroups}`)**: for any connected finite multigraph `G`,
orientation `o`, and spanning tree `T`, `classicalCriticalGroup G` is canonically isomorphic to
`rowCokernel (signedCycleCocycleMatrix G o hT)`. -/
noncomputable def classicalCriticalGroupEquivCycleCocycle {G : Graph α β} {T : Set β}
    [Finite V(G)] [Fintype E(G)] (o : G.Orientation) (hT : T ∈ G.spanningTreeSets) :
    classicalCriticalGroup G ≃+ rowCokernel (signedCycleCocycleMatrix G o hT) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let q : V(G) := ⟨hT.2.connected.nonempty.some, hT.2.connected.nonempty.some_mem⟩
  exact (classicalCriticalGroupEquivReducedLaplacian G hT.2.connected q).trans
    (rowCokernelReducedLaplacianEquivCycleCocycle o hT q)

/-- Independence of `rowCokernel (signedCycleCocycleMatrix G o hT)` from the choice of orientation
`o` and spanning tree `T`. -/
noncomputable def rowCokernelSignedCycleCocycleEquiv {G : Graph α β} {T₁ T₂ : Set β}
    [Finite V(G)] [Fintype E(G)] (o₁ o₂ : G.Orientation)
    (hT₁ : T₁ ∈ G.spanningTreeSets) (hT₂ : T₂ ∈ G.spanningTreeSets) :
    rowCokernel (signedCycleCocycleMatrix G o₁ hT₁) ≃+
      rowCokernel (signedCycleCocycleMatrix G o₂ hT₂) :=
  (classicalCriticalGroupEquivCycleCocycle o₁ hT₁).symm.trans
    (classicalCriticalGroupEquivCycleCocycle o₂ hT₂)

/-- **Proposition (`\label{prop:criel}`, cotree-indexed Schur form)**: `classicalCriticalGroup G`
is isomorphic to `rowCokernel ((Bᵀ * B) + 1)` where `B = fundCocycleCotreeBlock G o hT`. -/
noncomputable def classicalCriticalGroupEquivSchurRight {G : Graph α β} {T : Set β}
    [Finite V(G)] [Fintype E(G)] [DecidableEq β] [DecidablePred (· ∈ T)] (o : G.Orientation)
    (hT : T ∈ G.spanningTreeSets) :
    classicalCriticalGroup G ≃+
      rowCokernel ((fundCocycleCotreeBlock G o hT)ᵀ * fundCocycleCotreeBlock G o hT + 1) :=
  (classicalCriticalGroupEquivCycleCocycle o hT).trans
    (rowCokernelSignedCycleCocycleEquivRight o hT)

/-- **Proposition (`\label{prop:criel}`, tree-indexed Schur form)**: `classicalCriticalGroup G`
is isomorphic to `rowCokernel (1 + B * Bᵀ)` where `B = fundCocycleCotreeBlock G o hT`. -/
noncomputable def classicalCriticalGroupEquivSchurLeft {G : Graph α β} {T : Set β}
    [Finite V(G)] [Fintype E(G)] [DecidableEq β] [DecidablePred (· ∈ T)] (o : G.Orientation)
    (hT : T ∈ G.spanningTreeSets) :
    classicalCriticalGroup G ≃+
      rowCokernel (1 + fundCocycleCotreeBlock G o hT * (fundCocycleCotreeBlock G o hT)ᵀ) :=
  (classicalCriticalGroupEquivCycleCocycle o hT).trans
    (rowCokernelSignedCycleCocycleEquivLeft o hT)

/-- Decomposition of `classicalCriticalGroup G` as the direct product of the classical critical
groups of the connected components of `G`. -/
noncomputable def classicalCriticalGroupEquivPiConnectedComponent (G : Graph α β) [Finite V(G)] :
    classicalCriticalGroup G ≃+
      ∀ C : G.ConnectedComponent,
        let _ : Finite V(C.1) :=
          ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono).to_subtype
        classicalCriticalGroup C.1 := by
  refine AddEquiv.piCongrRight fun C ↦ ?_
  let _ : Finite V(C.1) := ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono).to_subtype
  let F₁ : Fintype V(C.1) := ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono).fintype
  let F₂ : Fintype V(C.1) := Fintype.ofFinite V(C.1)
  refine (zeroSumCokernelEquivOfMatrixEq F₁ F₂ rfl).trans ?_
  exact (@classicalCriticalGroupEquivZeroSumLaplacian α β C.1 F₂ C.property.connected).symm

end ClassicalCriticalGroupDef

/-! ### 3. Loop-deletion invariance -/

section LoopDeletion

variable {α β R : Type*}

private lemma isLink_deleteEdges_iff_of_subset_loops {H G : Graph α β} (hHG : H ≤ G)
    {F : Set β} (hF : ∀ e ∈ F, ∃ x : α, G.IsLoopAt e x) {e : β} {u v : α} (huv : u ≠ v) :
    (H.deleteEdges F).IsLink e u v ↔ H.IsLink e u v := by
  rw [Graph.deleteEdges_isLink]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heF ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hF e heF
  have hG : G.IsLink e u v := hHG.isLink_mono h
  exact huv ((hx.eq_of_inc ⟨v, hG⟩).symm.trans (hx.eq_of_inc ⟨u, hG.symm⟩))

private lemma isNonloopAt_deleteEdges_iff_of_subset_loops {H G : Graph α β} (hHG : H ≤ G)
    {F : Set β} (hF : ∀ e ∈ F, ∃ x : α, G.IsLoopAt e x) {e : β} {x : α} :
    (H.deleteEdges F).IsNonloopAt e x ↔ H.IsNonloopAt e x := by
  constructor
  · rintro ⟨y, hyx, he⟩
    exact ⟨y, hyx, Graph.deleteEdges_le.isLink_mono he⟩
  · rintro ⟨y, hyx, he⟩
    exact ⟨y, hyx, (isLink_deleteEdges_iff_of_subset_loops hHG hF hyx.symm).mpr he⟩

private lemma weightedLaplacian_deleteEdges_of_subset_loops_ambient [CommRing R]
    {H G : Graph α β} (hHG : H ≤ G) (c : β → R) {F : Set β}
    (hF : ∀ e ∈ F, ∃ x : α, G.IsLoopAt e x) :
    (H.deleteEdges F).weightedLaplacian c = H.weightedLaplacian c := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst hxy
    change (H.deleteEdges F).weightedLaplacian c x x = H.weightedLaplacian c ⟨x.1, x.2⟩ ⟨x.1, x.2⟩
    rw [Graph.weightedLaplacian_apply_self, Graph.weightedLaplacian_apply_self]
    refine finsum_congr fun e ↦ ?_
    by_cases heF : e ∈ F
    · have hnl : ¬ H.IsNonloopAt e x.1 := fun h ↦
        (((isNonloopAt_deleteEdges_iff_of_subset_loops hHG hF).mpr h).edge_mem).2 heF
      simp [heF, hnl]
    · simp only [Graph.edgeSet_deleteEdges, Set.mem_sdiff, heF, not_false_eq_true, and_true,
        isNonloopAt_deleteEdges_iff_of_subset_loops hHG hF]
  · have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hxyH : (⟨x.1, x.2⟩ : V(H)) ≠ ⟨y.1, y.2⟩ := fun h ↦ hxy' (congrArg Subtype.val h)
    change (H.deleteEdges F).weightedLaplacian c x y = H.weightedLaplacian c ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
    rw [Graph.weightedLaplacian_apply_of_ne _ _ hxy, Graph.weightedLaplacian_apply_of_ne _ _ hxyH]
    congr 1
    refine finsum_congr fun e ↦ ?_
    by_cases heF : e ∈ F
    · have hlk : ¬ H.IsLink e x.1 y.1 := fun h ↦
        (((isLink_deleteEdges_iff_of_subset_loops hHG hF hxy').mpr h).edge_mem).2 heF
      simp [heF, hlk]
    · simp only [Graph.edgeSet_deleteEdges, Set.mem_sdiff, heF, not_false_eq_true, and_true,
        isLink_deleteEdges_iff_of_subset_loops hHG hF hxy']

/-- Deleting any set `F` of loop edges of `G` leaves `G.weightedLaplacian c` unchanged. -/
theorem weightedLaplacian_deleteEdges_of_subset_loops [CommRing R] (G : Graph α β) (c : β → R)
    {F : Set β} (hF : ∀ e ∈ F, ∃ x : α, G.IsLoopAt e x) :
    (G.deleteEdges F).weightedLaplacian c = G.weightedLaplacian c :=
  weightedLaplacian_deleteEdges_of_subset_loops_ambient le_rfl c hF

/-- Deleting a single loop edge leaves `G.weightedLaplacian c` unchanged. -/
theorem weightedLaplacian_deleteEdges_of_isLoopAt [CommRing R] {G : Graph α β} (c : β → R)
    {f : β} {x : α} (hloop : G.IsLoopAt f x) :
    (G.deleteEdges {f}).weightedLaplacian c = G.weightedLaplacian c :=
  weightedLaplacian_deleteEdges_of_subset_loops G c (by rintro _ rfl; exact ⟨x, hloop⟩)

/-- Deleting a set of loop edges leaves `G.reducedLaplacian c q` unchanged. -/
theorem reducedLaplacian_deleteEdges_of_subset_loops [CommRing R] (G : Graph α β) (c : β → R)
    {F : Set β} (hF : ∀ e ∈ F, ∃ x : α, G.IsLoopAt e x) (q : V(G)) :
    (G.deleteEdges F).reducedLaplacian c ⟨q.1, q.2⟩ = G.reducedLaplacian c q := by
  ext x y
  exact (Graph.reducedLaplacian_apply (G.deleteEdges F) c ⟨q.1, q.2⟩ x y).trans
    ((congrFun (congrFun (weightedLaplacian_deleteEdges_of_subset_loops G c hF) x.1) y.1).trans
      (Graph.reducedLaplacian_apply G c q ⟨x.1, x.2⟩ ⟨y.1, y.2⟩).symm)

/-- Deleting a single loop edge leaves `G.reducedLaplacian c q` unchanged. -/
theorem reducedLaplacian_deleteEdges_of_isLoopAt [CommRing R] {G : Graph α β} (c : β → R)
    {f : β} {x : α} (hloop : G.IsLoopAt f x) (q : V(G)) :
    (G.deleteEdges {f}).reducedLaplacian c ⟨q.1, q.2⟩ = G.reducedLaplacian c q :=
  reducedLaplacian_deleteEdges_of_subset_loops G c (by rintro _ rfl; exact ⟨x, hloop⟩) q

/-- Deleting a loop edge leaves `zeroSumCokernel (G.weightedLaplacian 1)` invariant. -/
noncomputable def zeroSumCokernel_deleteEdges_of_isLoopAt {G : Graph α β} [Fintype V(G)]
    {f : β} {x : α} (hloop : G.IsLoopAt f x) :
    let _ : Fintype V(G.deleteEdges {f}) := ‹Fintype V(G)›
    zeroSumCokernel ((G.deleteEdges {f}).weightedLaplacian (fun _ ↦ (1 : ℤ))) ≃+
      zeroSumCokernel (G.weightedLaplacian (fun _ ↦ (1 : ℤ))) := by
  let _ : Fintype V(G.deleteEdges {f}) := ‹Fintype V(G)›
  exact zeroSumCokernelEquivOfMatrixEq _ _
    (weightedLaplacian_deleteEdges_of_isLoopAt (R := ℤ) _ hloop)

/-- Deleting a loop edge leaves `rowCokernel (G.reducedLaplacian 1 q)` invariant. -/
noncomputable def rowCokernelReducedLaplacian_deleteEdges_of_isLoopAt {G : Graph α β}
    [Fintype V(G)] [DecidableEq α] {f : β} {x : α} (hloop : G.IsLoopAt f x) (q : V(G)) :
    let _ : Fintype V(G.deleteEdges {f}) := ‹Fintype V(G)›
    rowCokernel ((G.deleteEdges {f}).reducedLaplacian (fun _ ↦ (1 : ℤ)) ⟨q.1, q.2⟩) ≃+
      rowCokernel (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q) := by
  let _ : Fintype V(G.deleteEdges {f}) := ‹Fintype V(G)›
  exact rowCokernelEquivOfMatrixEq _ _
    (reducedLaplacian_deleteEdges_of_isLoopAt (R := ℤ) _ hloop q)

private lemma reachable_deleteEdges_of_subset_loops {H G : Graph α β} (hHG : H ≤ G)
    {F : Set β} (hF : ∀ e ∈ F, ∃ x : α, G.IsLoopAt e x) {u v : α} :
    (H.deleteEdges F).Reachable u v ↔ H.Reachable u v := by
  refine ⟨fun h ↦ Graph.Reachable.mono Graph.deleteEdges_le h, fun h ↦ ?_⟩
  obtain ⟨hu, ⟨w⟩⟩ := Graph.reachable_def.mp h
  clear h
  induction w with
  | nil => exact Graph.Reachable.refl hu
  | @cons a b c e hab _ ih =>
    have hb : b ∈ V(H) := hab.right_mem
    by_cases heq : a = b
    · subst heq; exact ih hb
    · exact ((isLink_deleteEdges_iff_of_subset_loops hHG hF heq).mpr hab).reachable.trans (ih hb)

private lemma isConnectedComponentOf_deleteEdges_of_subset_loops {G : Graph α β}
    {F : Set β} (hF : ∀ e ∈ F, ∃ x : α, G.IsLoopAt e x) (C : G.ConnectedComponent) :
    (C.1.deleteEdges F).IsConnectedComponentOf (G.deleteEdges F) := by
  have hclosed : C.1.deleteEdges F ≤c G.deleteEdges F := by
    refine Graph.IsClosedSubgraph.mk' (Graph.deleteEdges_mono_left C.property.le F) ?_
    intro e x hex hx
    have hxC : x ∈ V(C.1) := hx
    exact ⟨((C.property.isClosedSubgraph.inc_congr hxC).mpr
      (hex.mono Graph.deleteEdges_le)).edge_mem, (Graph.deleteEdges_inc.mp hex).2⟩
  have hne : V(C.1.deleteEdges F).Nonempty := C.property.nonempty
  have hconn : (C.1.deleteEdges F).Connected := by
    rw [Graph.connected_iff_forall_reachable]
    exact ⟨hne, fun x y hx hy ↦
      (reachable_deleteEdges_of_subset_loops C.property.le hF).mpr
        (C.property.connected.reachable hx hy)⟩
  rw [Graph.isConnectedComponentOf_iff]
  refine ⟨hclosed, hne, fun K hK_closed hK_ne hK_le ↦ ?_⟩
  exact hconn.ext_of_isClosedSubgraph
    (hK_closed.anti_right hK_le (Graph.deleteEdges_mono_left C.property.le F)) hK_ne

private noncomputable def connectedComponentEquivDeleteLoops {G : Graph α β}
    {F : Set β} (hF : ∀ e ∈ F, ∃ x : α, G.IsLoopAt e x) :
    G.ConnectedComponent ≃ (G.deleteEdges F).ConnectedComponent :=
  let φ : G.ConnectedComponent → (G.deleteEdges F).ConnectedComponent := fun C ↦
    ⟨C.1.deleteEdges F, isConnectedComponentOf_deleteEdges_of_subset_loops hF C⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun C₁ C₂ hEq ↦ ?_, fun D ↦ ?_⟩
    · obtain ⟨x, hx₁⟩ := C₁.property.nonempty
      have hx₂ : x ∈ V(C₂.1) := by
        have hV := congrArg (fun D : (G.deleteEdges F).ConnectedComponent ↦ V(D.1)) hEq
        simpa [φ, Graph.vertexSet_deleteEdges] using hV ▸ hx₁
      exact Graph.ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂
    · obtain ⟨x, hxD⟩ := D.property.nonempty
      have hxG : x ∈ V(G) := D.property.le.vertexSet_mono hxD
      refine ⟨G.connectedComponentOf x hxG, ?_⟩
      exact Graph.ConnectedComponent.eq_of_mem_of_mem
        (G.mem_vertexSet_connectedComponentOf_self hxG) hxD
  Equiv.ofBijective φ hbij

private lemma connectedComponentEquivDeleteLoops_coe {G : Graph α β}
    {F : Set β} (hF : ∀ e ∈ F, ∃ x : α, G.IsLoopAt e x) (C : G.ConnectedComponent) :
    (connectedComponentEquivDeleteLoops hF C).1 = C.1.deleteEdges F :=
  rfl

/-- Deleting any set of loop edges leaves `classicalCriticalGroup G` invariant up to additive
group isomorphism (for both connected and disconnected finite multigraphs). -/
noncomputable def classicalCriticalGroupDeleteLoopsEquiv (G : Graph α β) [Finite V(G)]
    {F : Set β} (hF : ∀ e ∈ F, ∃ x : α, G.IsLoopAt e x) :
    let _ : Finite V(G.deleteEdges F) := ‹Finite V(G)›
    classicalCriticalGroup (G.deleteEdges F) ≃+ classicalCriticalGroup G := by
  let _ : Finite V(G.deleteEdges F) := ‹Finite V(G)›
  let eComp := connectedComponentEquivDeleteLoops hF
  let e1 : classicalCriticalGroup (G.deleteEdges F) ≃+
      ∀ C : G.ConnectedComponent,
        @zeroSumCokernel V((eComp C).1)
          ((Set.toFinite V(G.deleteEdges F)).subset
            (eComp C).property.le.vertexSet_mono).fintype
          ((eComp C).1.weightedLaplacian (fun _ ↦ (1 : ℤ))) :=
    (addEquivPiCongrLeft (fun D : (G.deleteEdges F).ConnectedComponent ↦
      @zeroSumCokernel V(D.1)
        ((Set.toFinite V(G.deleteEdges F)).subset D.property.le.vertexSet_mono).fintype
        (D.1.weightedLaplacian (fun _ ↦ (1 : ℤ)))) eComp).symm
  refine e1.trans (AddEquiv.piCongrRight fun C ↦ ?_)
  exact zeroSumCokernelEquivOfMatrixEq
    ((Set.toFinite V(G.deleteEdges F)).subset (eComp C).property.le.vertexSet_mono).fintype
    ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono).fintype
    (weightedLaplacian_deleteEdges_of_subset_loops_ambient C.property.le _ hF)

/-- Deleting a single loop edge leaves `classicalCriticalGroup G` invariant up to additive group
isomorphism. -/
noncomputable def classicalCriticalGroupDeleteLoopEquiv (G : Graph α β) [Finite V(G)]
    {f : β} {x : α} (hloop : G.IsLoopAt f x) :
    let _ : Finite V(G.deleteEdges {f}) := ‹Finite V(G)›
    classicalCriticalGroup (G.deleteEdges {f}) ≃+ classicalCriticalGroup G :=
  classicalCriticalGroupDeleteLoopsEquiv G (by rintro _ rfl; exact ⟨x, hloop⟩)

end LoopDeletion

/-! ### 4. Kirchhoff's Matrix--Tree Theorem (`\label{kmt}`) and order (`\label{classicalorder}`) -/

section MatrixTreeAndOrder

variable {α β : Type*}

/-- **Kirchhoff's Matrix--Tree Theorem (`\label{kmt}`)**: for any finite multigraph `G` and root
vertex `q`, `det (G.reducedLaplacian (fun _ ↦ 1) q) = G.spanningTreeCount`. -/
theorem matrixTreeTheorem_reducedLaplacian [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (q : V(G)) :
    (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q).det = (G.spanningTreeCount : ℤ) :=
  G.det_reducedLaplacian_one q

/-- Connected specialization of Kirchhoff's Matrix--Tree Theorem (`\label{kmt}`), including strict
positivity of the reduced-Laplacian determinant. -/
theorem matrixTreeTheorem_reducedLaplacian_of_connected [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (hG : G.Connected) (q : V(G)) :
    (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q).det = (G.spanningTreeCount : ℤ) ∧
      0 < (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) q).det :=
  ⟨matrixTreeTheorem_reducedLaplacian G q, by
    rw [matrixTreeTheorem_reducedLaplacian]
    exact_mod_cast hG.spanningTreeCount_pos⟩

private lemma finite_and_natCard_component {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (C : G.ConnectedComponent) :
    Finite (@zeroSumCokernel V(C.1)
      ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono).fintype
      (C.1.weightedLaplacian (fun _ ↦ (1 : ℤ)))) ∧
    Nat.card (@zeroSumCokernel V(C.1)
      ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono).fintype
      (C.1.weightedLaplacian (fun _ ↦ (1 : ℤ)))) = C.1.spanningTreeCount := by
  classical
  let F : Fintype V(C.1) := ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono).fintype
  have hEC : Finite E(C.1) := ((Set.toFinite E(G)).subset C.property.le.edgeSet_mono).to_subtype
  obtain ⟨q, hq⟩ := C.property.nonempty
  let q' : V(C.1) := ⟨q, hq⟩
  have hdet_eq : (C.1.reducedLaplacian (fun _ ↦ (1 : ℤ)) q').det =
      (C.1.spanningTreeCount : ℤ) :=
    C.1.det_reducedLaplacian_one q'
  have hdet_ne : (C.1.reducedLaplacian (fun _ ↦ (1 : ℤ)) q').det ≠ 0 := by
    rw [hdet_eq]
    exact_mod_cast C.property.connected.spanningTreeCount_pos.ne'
  let e : @zeroSumCokernel V(C.1) F (C.1.weightedLaplacian (fun _ ↦ (1 : ℤ))) ≃+
      rowCokernel (C.1.reducedLaplacian (fun _ ↦ (1 : ℤ)) q') :=
    @zeroSumCokernel_weightedLaplacian_equiv_reducedLaplacian α β C.1 F hEC _ q'
  have hfin : Finite (rowCokernel (C.1.reducedLaplacian (fun _ ↦ (1 : ℤ)) q')) :=
    finite_rowCokernel_of_det_ne_zero hdet_ne
  refine ⟨Finite.of_equiv _ e.symm.toEquiv, ?_⟩
  rw [Nat.card_congr e.toEquiv, natCard_rowCokernel_of_det_ne_zero hdet_ne, hdet_eq,
    Int.natAbs_natCast]

/-- The classical critical group of any finite multigraph is finite. -/
noncomputable instance instFiniteClassicalCriticalGroup (G : Graph α β)
    [Finite V(G)] [Finite E(G)] : Finite (classicalCriticalGroup G) := by
  have : ∀ C : G.ConnectedComponent,
      Finite (@zeroSumCokernel V(C.1)
        ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono).fintype
        (C.1.weightedLaplacian (fun _ ↦ (1 : ℤ)))) := fun C ↦
    (finite_and_natCard_component C).1
  exact @Pi.finite _ _ inferInstance this

/-- Explicit finiteness theorem for `classicalCriticalGroup G`. -/
theorem finite_classicalCriticalGroup (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    Finite (classicalCriticalGroup G) :=
  inferInstance

/-- **General order formula**: for any finite multigraph `G` (connected or disconnected),
`Nat.card (classicalCriticalGroup G)` is the product of the spanning-tree counts of its
connected components. -/
theorem natCard_classicalCriticalGroup_eq_prod (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [Fintype G.ConnectedComponent] :
    Nat.card (classicalCriticalGroup G) =
      ∏ C : G.ConnectedComponent, C.1.spanningTreeCount := by
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun C _ ↦ (finite_and_natCard_component C).2

/-- Finprod form of the general order formula requiring no `Fintype` instance on components. -/
theorem natCard_classicalCriticalGroup_eq_finprod (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    Nat.card (classicalCriticalGroup G) =
      ∏ᶠ C : G.ConnectedComponent, C.1.spanningTreeCount := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [finprod_eq_prod_of_fintype]
  exact natCard_classicalCriticalGroup_eq_prod G

/-- The cardinality of `classicalCriticalGroup G` is strictly positive for any finite multigraph
`G`. -/
theorem natCard_classicalCriticalGroup_pos (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    0 < Nat.card (classicalCriticalGroup G) := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [natCard_classicalCriticalGroup_eq_prod G]
  refine Finset.prod_pos fun C _ ↦ ?_
  have _ : Finite E(C.1) := ((Set.toFinite E(G)).subset C.property.le.edgeSet_mono).to_subtype
  exact C.property.connected.spanningTreeCount_pos

/-- **Theorem (`\label{classicalorder}`)**: for any connected finite multigraph `G`, the order
`Nat.card (classicalCriticalGroup G)` equals `G.spanningTreeCount`. -/
theorem natCard_classicalCriticalGroup_eq_spanningTreeCount (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hG : G.Connected) :
    Nat.card (classicalCriticalGroup G) = G.spanningTreeCount := by
  let _ : Unique G.ConnectedComponent := (unique_connectedComponent_of_connected hG).some
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [natCard_classicalCriticalGroup_eq_prod G, Fintype.prod_unique]
  have hdef : (default : G.ConnectedComponent) =
      ⟨G, Graph.connected_iff_isConnectedComponentOf_self.mp hG⟩ := Subsingleton.elim _ _
  rw [hdef]

end MatrixTreeAndOrder

end Papers.arxiv_2308_13342
