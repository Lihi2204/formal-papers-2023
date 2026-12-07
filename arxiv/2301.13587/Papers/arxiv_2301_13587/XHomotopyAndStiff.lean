module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchita Goyal, Rekha Santhanam,
   "Cofibration category structures on the category of graphs", arXiv:2301.13587,
   https://arxiv.org/abs/2301.13587. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13587.GraphCategory

/-!
# Vertex Folding, Stiff Subgraphs, and `\times`-Homotopy Equivalences

This module formalizes Definition 2.1 (folds and stiff graphs), Definition 2.3 (`\times`-homotopy
and `\times`-homotopy equivalences `\mathcal{W}_\times`), contractibility of interval graphs
`I_n`, and uniqueness of stiff subgraphs up to isomorphism from Section 2 of Goyal and Santhanam
(`arXiv:2301.13587`).

## Main declarations

- `FinSymGraph.neighborSet`, `FinSymGraph.FoldsTo`, `FinSymGraph.deleteVertex`,
  `FinSymGraph.foldHom`, `FinSymGraph.unfoldHom`, `FinSymGraph.IsStiff`: vertex folding and stiff
  graphs (Definition 2.1).
- `FinSymGraph.FoldsDownTo`, `FinSymGraph.IsStiffSubgraph`: multi-step folding sequences and
  stiff subgraphs.
- `FinSymGraph.foldsDownTo_intervalGraph_loopPoint`: contractibility of `I_n`.
- `FinSymGraph.XHomotopic`, `FinSymGraph.IsXHomotopyEquiv`,
  `FinSymGraph.xHomotopyEquivProperty`: `\times`-homotopy and the class `\mathcal{W}_\times`
  (Definition 2.3).
- `FinSymGraph.isXHomotopyEquiv_foldHom`, `FinSymGraph.isXHomotopyEquiv_unfoldHom`: folds and
  unfolds belong to `\mathcal{W}_\times`.
- `FinSymGraph.eq_id_of_xHomotopic_id_of_isStiff`,
  `FinSymGraph.isIso_of_isXHomotopyEquiv_of_isStiff`, `FinSymGraph.exists_isStiffSubgraph`,
  `FinSymGraph.stiffSubgraph_iso_of_isXHomotopyEquiv`: rigidity of stiff graphs and isomorphism
  of stiff subgraphs under `\times`-homotopy equivalence.

## Source correspondence

- `main.tex`:
  - Section 2, Definition 2.1 (`main.tex:165–172`): `FoldsTo`, `deleteVertex`,
    `foldHom`, `IsStiff`.
  - Section 2, contractibility of `I_n` (`main.tex:179`): `foldsDownTo_intervalGraph_loopPoint`.
  - Section 2, Definition 2.3 (`main.tex:182–184`): `XHomotopic`, `IsXHomotopyEquiv`,
    `xHomotopyEquivProperty`.
  - Section 2, stiff subgraphs (`main.tex:187`; Dochtermann 2009, Proposition 6.6):
    `exists_isStiffSubgraph`, `stiffSubgraph_iso_of_isXHomotopyEquiv`.
-/

public section

namespace Papers.arxiv_2301_13587

open CategoryTheory CategoryTheory.Limits

namespace FinSymGraph

/-- The neighborhood set `N(v) = {w \in V(G) | vw \in E(G)}` of a vertex `v` in `G`. -/
@[expose] def neighborSet (G : FinSymGraph) (v : G.V) : Set G.V :=
  {w : G.V | G.Adj v w}

/-- Membership characterization for `neighborSet`. -/
@[simp] theorem mem_neighborSet_iff (G : FinSymGraph) (v w : G.V) :
    w ∈ G.neighborSet v ↔ G.Adj v w := by rfl

/-- Vertex `v` folds to vertex `v'` in `G` (Definition 2.1) if `v \neq v'` and
`N(v) \subseteq N(v')`. -/
@[expose] def FoldsTo (G : FinSymGraph) (v v' : G.V) : Prop :=
  v ≠ v' ∧ G.neighborSet v ⊆ G.neighborSet v'

/-- Definitional unfolding of `FoldsTo`. -/
lemma foldsTo_def (G : FinSymGraph) (v v' : G.V) :
    G.FoldsTo v v' = (v ≠ v' ∧ G.neighborSet v ⊆ G.neighborSet v') := rfl

/-- If `v` folds to `v'` and `v` is looped, then `v'` is also looped. -/
theorem FoldsTo.isLoopedAt_target {G : FinSymGraph} {v v' : G.V}
    (h : G.FoldsTo v v') (hv : G.IsLoopedAt v) : G.IsLoopedAt v' := by
  have h1 : G.Adj v' v := h.2 hv
  have h2 : G.Adj v v' := G.symm h1
  exact h.2 h2

/-- The vertex-deleted induced subgraph `G - v` on `{x : G.V | x \neq v}`. -/
@[expose] noncomputable def deleteVertex (G : FinSymGraph) (v : G.V) : FinSymGraph :=
  @FinSymGraph.induce G {x : G.V | x ≠ v} (by classical exact inferInstance)

/-- Adjacency in `G.deleteVertex v` coincides with adjacency in `G`. -/
@[simp] theorem deleteVertex_adj (G : FinSymGraph) (v : G.V)
    (x y : (G.deleteVertex v).V) :
    (G.deleteVertex v).Adj x y ↔ G.Adj x.1 y.1 := by
  dsimp [deleteVertex]
  exact Digraph.induce_adj

/-- Auxiliary vertex map for `foldHom`: sends `v` to `v'` and fixes `x ≠ v`. -/
@[expose] noncomputable def foldVertex (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v')
    (x : G.V) : (G.deleteVertex v).V := by
  classical
  exact if hx : x = v then ⟨v', h.1.symm⟩ else ⟨x, hx⟩

private theorem foldVertex_self (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v') :
    (foldVertex G v v' h v).1 = v' := by
  classical
  change (if hx : v = v then (⟨v', h.1.symm⟩ : (G.deleteVertex v).V) else ⟨v, hx⟩).1 = v'
  simp only [dite_eq_left_of_eq_true, eq_true]

private theorem foldVertex_of_ne (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v')
    {x : G.V} (hx : x ≠ v) :
    (foldVertex G v v' h x).1 = x := by
  classical
  change (if hxv : x = v then (⟨v', h.1.symm⟩ : (G.deleteVertex v).V) else ⟨x, hxv⟩).1 = x
  simp only [dite_eq_right_of_eq_false, eq_false, hx, not_false_eq_true]

/-- The canonical fold morphism `f : G ⟶ G - v` mapping `v \mapsto v'` and fixing all other
vertices (Definition 2.1). -/
@[expose] noncomputable def foldHom (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v') :
    G ⟶ G.deleteVertex v where
  toFun := foldVertex G v v' h
  map_rel' {x y} hadj := by
    change (G.deleteVertex v).Adj _ _
    rw [deleteVertex_adj]
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst hx hy
      rw [foldVertex_self]
      exact h.isLoopedAt_target hadj
    · subst hx
      rw [foldVertex_self, foldVertex_of_ne G x v' h hy]
      exact h.2 hadj
    · subst hy
      rw [foldVertex_of_ne G y v' h hx, foldVertex_self]
      exact G.symm (h.2 (G.symm hadj))
    · rw [foldVertex_of_ne G v v' h hx, foldVertex_of_ne G v v' h hy]
      exact hadj

/-- Evaluation of `foldHom` at `v`. -/
theorem foldHom_apply_self (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v') :
    (G.foldHom v v' h v).1 = v' :=
  foldVertex_self G v v' h

/-- Evaluation of `foldHom` at `x \neq v`. -/
theorem foldHom_apply_of_ne (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v')
    {x : G.V} (hx : x ≠ v) :
    (G.foldHom v v' h x).1 = x :=
  foldVertex_of_ne G v v' h hx

/-- The canonical unfold inclusion `G - v ⟶ G`. -/
@[expose] noncomputable def unfoldHom (G : FinSymGraph) (v : G.V) : G.deleteVertex v ⟶ G :=
  @FinSymGraph.induceHom G {x : G.V | x ≠ v} (by classical exact inferInstance)

/-- Evaluation of `unfoldHom`. -/
@[simp] theorem unfoldHom_apply (G : FinSymGraph) (v : G.V) (x : (G.deleteVertex v).V) :
    G.unfoldHom v x = x.1 := rfl

/-- `unfoldHom` is an induced embedding. -/
theorem isInducedEmbedding_unfoldHom (G : FinSymGraph) (v : G.V) :
    IsInducedEmbedding (G.unfoldHom v) :=
  @FinSymGraph.isInducedEmbedding_induceHom G {x : G.V | x ≠ v} (by classical exact inferInstance)

/-- `unfoldHom ≫ foldHom` is the identity on `G - v`. -/
theorem unfoldHom_comp_foldHom (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v') :
    G.unfoldHom v ≫ G.foldHom v v' h = 𝟙 (G.deleteVertex v) := by
  ext x
  apply Subtype.ext
  have hx : x.1 ≠ v := x.2
  exact foldHom_apply_of_ne G v v' h hx

/-- A graph `G` is stiff (Definition 2.1) if no vertex in `G` folds to another vertex. -/
@[expose] def IsStiff (G : FinSymGraph) : Prop :=
  ∀ ⦃v v' : G.V⦄, ¬ G.FoldsTo v v'

/-- Definitional unfolding of `IsStiff`. -/
lemma isStiff_def (G : FinSymGraph) : G.IsStiff = ∀ ⦃v v' : G.V⦄, ¬ G.FoldsTo v v' := rfl

/-- Characterization of `IsStiff`. -/
theorem isStiff_iff (G : FinSymGraph) : G.IsStiff ↔ ∀ ⦃v v' : G.V⦄, ¬ G.FoldsTo v v' := by rfl

/-- Isomorphisms preserve and reflect `IsStiff`. -/
theorem isStiff_iff_of_iso {G H : FinSymGraph} (e : G ≅ H) : G.IsStiff ↔ H.IsStiff := by
  have hstep : ∀ {A B : FinSymGraph} (φ : A ≅ B), B.IsStiff → A.IsStiff := by
    intro A B φ hB v v' ⟨hne, hsub⟩
    apply hB (v := φ.hom v) (v' := φ.hom v')
    refine ⟨fun heq ↦ hne ?_, fun w hw ↦ ?_⟩
    · have hv : φ.inv (φ.hom v) = v := congrArg (fun k : A ⟶ A ↦ k v) φ.hom_inv_id
      have hv' : φ.inv (φ.hom v') = v' := congrArg (fun k : A ⟶ A ↦ k v') φ.hom_inv_id
      rw [← hv, ← hv', heq]
    · have hw' : A.Adj v (φ.inv w) := by
        have h1 := map_adj φ.inv hw
        have hv : φ.inv (φ.hom v) = v := congrArg (fun k : A ⟶ A ↦ k v) φ.hom_inv_id
        rwa [hv] at h1
      have h2 := map_adj φ.hom (hsub hw')
      have hw'' : φ.hom (φ.inv w) = w := congrArg (fun k : B ⟶ B ↦ k w) φ.inv_hom_id
      rwa [hw''] at h2
  exact ⟨fun hG ↦ hstep e.symm hG, fun hH ↦ hstep e hH⟩

/-- Graph-level adjacency in `G.induce S`. -/
theorem induce_graph_adj (G : FinSymGraph) (S : Set G.V) [Fintype S] (u v : S) :
    (G.induce S).graph.Adj u v ↔ G.graph.Adj u.1 v.1 :=
  Digraph.induce_adj

private def mkInduceIso {G H : FinSymGraph} (S : Set G.V) [Fintype S]
    (T : Set H.V) [Fintype T] (e : S ≃ T)
    (he : ∀ u v : S, H.Adj (e u).1 (e v).1 ↔ G.Adj u.1 v.1) :
    G.induce S ≅ H.induce T :=
  digraphIsoToIso
    { toFun := e.toFun
      invFun := e.invFun
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_rel_iff' := fun {u v} ↦ by
        change (H.induce T).Adj (e u) (e v) ↔ (G.induce S).Adj u v
        rw [induce_adj]
        exact (he u v).trans (induce_adj G S u v).symm }

/-- Multi-step fold reduction relation: `FoldsDownTo G H` means `H` is obtained from `G` by a
finite sequence of single-vertex folds and isomorphisms. -/
inductive FoldsDownTo : FinSymGraph → FinSymGraph → Prop
  | iso {G H : FinSymGraph} (e : G ≅ H) : FoldsDownTo G H
  | step {G K : FinSymGraph} {v v' : G.V} (hf : G.FoldsTo v v')
      (hrest : FoldsDownTo (G.deleteVertex v) K) : FoldsDownTo G K

/-- Reflexivity of `FoldsDownTo`. -/
theorem FoldsDownTo.refl (G : FinSymGraph) : FoldsDownTo G G :=
  .iso (Iso.refl G)

private theorem FoldsDownTo.iso_trans {G H K : FinSymGraph} (e : G ≅ H)
    (h : FoldsDownTo H K) : FoldsDownTo G K := by
  induction h generalizing G with
  | iso e' => exact .iso (e ≪≫ e')
  | step hf hrest ih =>
    rename_i B C v v'
    let φ := isoToDigraphIso e
    have hfA : G.FoldsTo (φ.symm v) (φ.symm v') := by
      refine ⟨fun heq ↦ hf.1 (φ.symm.injective heq), fun w hw ↦ ?_⟩
      have hw' : B.Adj v (φ w) := by
        have h1 := φ.map_rel_iff.mpr hw
        rwa [φ.apply_symm_apply v] at h1
      have h2 := φ.symm.map_rel_iff.mpr (hf.2 hw')
      rwa [φ.symm_apply_apply w] at h2
    have hdel : Nonempty (G.deleteVertex (φ.symm v) ≅ B.deleteVertex v) := by
      classical
      refine ⟨mkInduceIso {x : G.V | x ≠ φ.symm v} {y : B.V | y ≠ v}
        { toFun := fun x ↦ ⟨φ x.1, fun hxv ↦ x.2 (by
            have h1 := congrArg φ.symm hxv
            rw [φ.symm_apply_apply] at h1
            exact h1)⟩
          invFun := fun y ↦ ⟨φ.symm y.1, fun hyv ↦ y.2 (by
            have h1 := congrArg φ hyv
            rw [φ.apply_symm_apply, φ.apply_symm_apply] at h1
            exact h1)⟩
          left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
        (fun _ _ ↦ φ.map_rel_iff)⟩
    obtain ⟨ed⟩ := hdel
    exact .step hfA (ih ed)

/-- Transitivity of `FoldsDownTo`. -/
theorem FoldsDownTo.trans {G H K : FinSymGraph} (h₁ : FoldsDownTo G H) (h₂ : FoldsDownTo H K) :
    FoldsDownTo G K := by
  induction h₁ with
  | iso e => exact FoldsDownTo.iso_trans e h₂
  | step hf _ ih => exact .step hf (ih h₂)

/-- Multi-step fold reduction onto an explicit vertex subset: `FoldsDownToSubset G S` means `G`
folds down to the induced subgraph on `S : Set G.V` via a finite sequence of single-vertex folds
deleting only vertices outside `S`. -/
inductive FoldsDownToSubset : (G : FinSymGraph) → Set G.V → Prop
  | univ (G : FinSymGraph) (S : Set G.V) (hS : S = Set.univ) : FoldsDownToSubset G S
  | step {G : FinSymGraph} {S : Set G.V} {v v' : G.V}
      (hv : v ∉ S) (hf : G.FoldsTo v v')
      (hrest : FoldsDownToSubset (G.deleteVertex v) (Subtype.val ⁻¹' S)) :
      FoldsDownToSubset G S

/-- `FoldsDownToSubset` transfers along graph isomorphisms matching vertex subsets. -/
theorem FoldsDownToSubset.of_iso {G H : FinSymGraph} (e : G ≅ H)
    {S : Set G.V} {T : Set H.V} (hST : ∀ v : G.V, v ∈ S ↔ e.hom v ∈ T)
    (h : FoldsDownToSubset H T) : FoldsDownToSubset G S := by
  induction h generalizing G S with
  | univ B T hT =>
    refine .univ G S ?_
    ext v
    simp [hST v, hT]
  | @step B T v v' hv hf _ ih =>
    let φ := isoToDigraphIso e
    have hvG : φ.symm v ∉ S := fun hmem ↦ by
      have h1 : e.hom (φ.symm v) ∈ T := (hST (φ.symm v)).mp hmem
      have h2 : e.hom (φ.symm v) = v := φ.apply_symm_apply v
      exact hv (h2 ▸ h1)
    have hfG : G.FoldsTo (φ.symm v) (φ.symm v') := by
      refine ⟨fun heq ↦ hf.1 (φ.symm.injective heq), fun w hw ↦ ?_⟩
      have hw' : B.Adj v (φ w) := by
        have h1 := φ.map_rel_iff.mpr hw
        rwa [φ.apply_symm_apply v] at h1
      have h2 := φ.symm.map_rel_iff.mpr (hf.2 hw')
      rwa [φ.symm_apply_apply w] at h2
    classical
    let ed : G.deleteVertex (φ.symm v) ≅ B.deleteVertex v :=
      mkInduceIso {x : G.V | x ≠ φ.symm v} {y : B.V | y ≠ v}
        { toFun := fun x ↦ ⟨φ x.1, fun hxv ↦ x.2 (by
            have h1 := congrArg φ.symm hxv
            rw [φ.symm_apply_apply] at h1
            exact h1)⟩
          invFun := fun y ↦ ⟨φ.symm y.1, fun hyv ↦ y.2 (by
            have h1 := congrArg φ hyv
            rw [φ.apply_symm_apply, φ.apply_symm_apply] at h1
            exact h1)⟩
          left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
        (fun _ _ ↦ φ.map_rel_iff)
    refine .step hvG hfG (ih ed fun x ↦ ?_)
    exact hST x.1

/-- Folding down to a vertex subset `S` implies `FoldsDownTo G (G.induce S)`. -/
theorem FoldsDownToSubset.toFoldsDownTo {G : FinSymGraph} {S : Set G.V}
    (h : FoldsDownToSubset G S) : ∀ [Fintype S], FoldsDownTo G (G.induce S) := by
  induction h with
  | univ G S hS =>
    intro _
    subst hS
    exact .iso (digraphIsoToIso
      { toFun := fun v ↦ ⟨v, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Digraph.induce_adj })
  | @step G S v v' hv hf _ ih =>
    intro _
    classical
    have e : (G.deleteVertex v).induce (Subtype.val ⁻¹' S) ≅ G.induce S :=
      mkInduceIso (G := G.deleteVertex v) (H := G) (Subtype.val ⁻¹' S) S
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, fun hvy ↦ hv (hvy ▸ y.2)⟩, y.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
        (fun u w ↦ by
          simp only [deleteVertex]
          exact (induce_adj G {x | x ≠ v} u.1 w.1).symm)
    exact .step hf (.trans ih (.iso e))

/-- A stiff subgraph of `G` (Section 2, `main.tex:187`): a vertex subset `S \subseteq V(G)` whose
induced subgraph is stiff and to which `G` itself folds down by deleting vertices outside `S`. -/
@[expose] def IsStiffSubgraph (G : FinSymGraph) (S : Set G.V) [Fintype S] : Prop :=
  (G.induce S).IsStiff ∧ FoldsDownToSubset G S

/-- Two morphisms `f, g : A ⟶ B` are `\times`-homotopic (Definition 2.3) if there exists
`n \in \mathbb{N}` and a graph map `F : A \times I_n ⟶ B` with `F(a, 0) = f(a)` and
`F(a, n) = g(a)`. -/
@[expose] def XHomotopic {A B : FinSymGraph} (f g : A ⟶ B) : Prop :=
  ∃ (n : ℕ) (F : A.prod (intervalGraph n) ⟶ B),
    (∀ a : A.V, F (a, (0 : Fin (n + 1))) = f a) ∧ (∀ a : A.V, F (a, Fin.last n) = g a)

/-- Reflexivity of `XHomotopic`. -/
theorem XHomotopic.refl {A B : FinSymGraph} (f : A ⟶ B) : XHomotopic f f :=
  ⟨0, prodFst A (intervalGraph 0) ≫ f, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Symmetry of `XHomotopic` via reversing `I_n`. -/
theorem XHomotopic.symm {A B : FinSymGraph} {f g : A ⟶ B} (h : XHomotopic f g) :
    XHomotopic g f := by
  obtain ⟨n, F, h0, hn⟩ := h
  refine ⟨n, ⟨fun p ↦ F (p.1, (p.2 : Fin (n + 1)).rev), fun {p q} hpq ↦ map_adj F ⟨hpq.1, ?_⟩⟩,
    fun a ↦ by
      change F (a, (0 : Fin (n + 1)).rev) = g a
      rw [Fin.rev_zero]
      exact hn a,
    fun a ↦ by
      change F (a, (Fin.last n).rev) = f a
      rw [Fin.rev_last]
      exact h0 a⟩
  let i : Fin (n + 1) := p.2
  let j : Fin (n + 1) := q.2
  change i.rev.1 ≤ j.rev.1 + 1 ∧ j.rev.1 ≤ i.rev.1 + 1
  have h1 : i.1 ≤ j.1 + 1 := hpq.2.1
  have h2 : j.1 ≤ i.1 + 1 := hpq.2.2
  simp only [Fin.val_rev]
  omega

/-- Transitivity of `XHomotopic` by concatenating `I_n` and `I_m` into `I_{n + m + 1}`. -/
theorem XHomotopic.trans {A B : FinSymGraph} {f g k : A ⟶ B}
    (h₁ : XHomotopic f g) (h₂ : XHomotopic g k) : XHomotopic f k := by
  obtain ⟨n, F, hF0, hFn⟩ := h₁
  obtain ⟨m, G, hG0, hGm⟩ := h₂
  let N := n + m + 1
  let mapIdx : Fin (N + 1) → A.V → B.V := fun i a ↦
    if hi : i.1 ≤ n then F (a, ⟨i.1, Nat.lt_succ_of_le hi⟩)
    else G (a, ⟨i.1 - (n + 1), by omega⟩)
  refine ⟨N, ⟨fun p ↦ mapIdx p.2 p.1, fun {p q} hpq ↦ ?_⟩, fun a ↦ ?_, fun a ↦ ?_⟩
  · have h1 : p.2.1 ≤ q.2.1 + 1 := hpq.2.1
    have h2 : q.2.1 ≤ p.2.1 + 1 := hpq.2.2
    dsimp only [mapIdx]
    split_ifs with hp hq hq
    · exact map_adj F ⟨hpq.1, hpq.2⟩
    · have hpn : p.2.1 = n := by omega
      have hq0 : q.2.1 - (n + 1) = 0 := by omega
      have hpeq : (⟨p.2.1, Nat.lt_succ_of_le hp⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hpn
      have hqeq : (⟨q.2.1 - (n + 1), by omega⟩ : Fin (m + 1)) = (0 : Fin (m + 1)) := Fin.ext hq0
      rw [hpeq, hqeq, hFn p.1, hG0 q.1]
      exact map_adj g hpq.1
    · have hqn : q.2.1 = n := by omega
      have hp0 : p.2.1 - (n + 1) = 0 := by omega
      have hpeq : (⟨p.2.1 - (n + 1), by omega⟩ : Fin (m + 1)) = (0 : Fin (m + 1)) := Fin.ext hp0
      have hqeq : (⟨q.2.1, Nat.lt_succ_of_le hq⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hqn
      rw [hpeq, hqeq, hG0 p.1, hFn q.1]
      exact map_adj g hpq.1
    · refine map_adj G ⟨hpq.1, ?_⟩
      change p.2.1 - (n + 1) ≤ (q.2.1 - (n + 1)) + 1 ∧ q.2.1 - (n + 1) ≤ (p.2.1 - (n + 1)) + 1
      omega
  · change mapIdx (0 : Fin (N + 1)) a = f a
    have h0le : (0 : Fin (N + 1)).1 ≤ n := Nat.zero_le n
    simp only [mapIdx, h0le, ↓reduceDIte]
    exact hF0 a
  · change mapIdx (Fin.last N) a = k a
    have hnot : ¬ (Fin.last N).1 ≤ n := by simp [N]
    have hsub : (Fin.last N).1 - (n + 1) = m := by simp [N]
    have hlast : (⟨(Fin.last N).1 - (n + 1), by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hsub
    simp only [mapIdx, hnot, ↓reduceDIte, hlast]
    exact hGm a

/-- Post-composition preserves `XHomotopic`. -/
theorem XHomotopic.whiskerRight {A B C : FinSymGraph} {f g : A ⟶ B}
    (h : XHomotopic f g) (k : B ⟶ C) : XHomotopic (f ≫ k) (g ≫ k) := by
  obtain ⟨n, F, h0, hn⟩ := h
  exact ⟨n, F ≫ k, fun a ↦ congrArg k (h0 a), fun a ↦ congrArg k (hn a)⟩

/-- Pre-composition preserves `XHomotopic`. -/
theorem XHomotopic.whiskerLeft {A B C : FinSymGraph} (e : A ⟶ B) {f g : B ⟶ C}
    (h : XHomotopic f g) : XHomotopic (e ≫ f) (e ≫ g) := by
  obtain ⟨n, F, h0, hn⟩ := h
  let eId : A.prod (intervalGraph n) ⟶ B.prod (intervalGraph n) :=
    prodLift (prodFst A (intervalGraph n) ≫ e) (prodSnd A (intervalGraph n))
  exact ⟨n, eId ≫ F, fun a ↦ h0 (e a), fun a ↦ hn (e a)⟩

/-- Composition preserves `XHomotopic`. -/
theorem XHomotopic.comp {A B C : FinSymGraph} {f₁ f₂ : A ⟶ B} {g₁ g₂ : B ⟶ C}
    (hf : XHomotopic f₁ f₂) (hg : XHomotopic g₁ g₂) : XHomotopic (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  (hf.whiskerRight g₁).trans (hg.whiskerLeft f₂)

/-- A morphism `f : A ⟶ B` is a `\times`-homotopy equivalence (Definition 2.3) if it admits a
two-sided `\times`-homotopy inverse `g : B ⟶ A`. -/
@[expose] def IsXHomotopyEquiv {A B : FinSymGraph} (f : A ⟶ B) : Prop :=
  ∃ g : B ⟶ A, XHomotopic (f ≫ g) (𝟙 A) ∧ XHomotopic (g ≫ f) (𝟙 B)

/-- Definitional unfolding of `IsXHomotopyEquiv`. -/
lemma isXHomotopyEquiv_def {A B : FinSymGraph} (f : A ⟶ B) :
    IsXHomotopyEquiv f =
      ∃ g : B ⟶ A, XHomotopic (f ≫ g) (𝟙 A) ∧ XHomotopic (g ≫ f) (𝟙 B) := rfl

/-- The class `\mathcal{W}_\times` of `\times`-homotopy equivalences in `FinSymGraph`. -/
@[expose] def xHomotopyEquivProperty : MorphismProperty FinSymGraph :=
  fun _ _ f ↦ IsXHomotopyEquiv f

/-- Every isomorphism is a `\times`-homotopy equivalence. -/
theorem isXHomotopyEquiv_of_isIso {A B : FinSymGraph} (f : A ⟶ B) [IsIso f] :
    IsXHomotopyEquiv f :=
  ⟨inv f, by rw [IsIso.hom_inv_id]; exact .refl _, by rw [IsIso.inv_hom_id]; exact .refl _⟩

/-- Composition of `\times`-homotopy equivalences is a `\times`-homotopy equivalence. -/
theorem IsXHomotopyEquiv.comp {A B C : FinSymGraph} {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsXHomotopyEquiv f) (hg : IsXHomotopyEquiv g) : IsXHomotopyEquiv (f ≫ g) := by
  obtain ⟨f', hf1, hf2⟩ := hf
  obtain ⟨g', hg1, hg2⟩ := hg
  refine ⟨g' ≫ f', ?_, ?_⟩
  · have h1 : (f ≫ g) ≫ (g' ≫ f') = f ≫ (g ≫ g') ≫ f' := by simp [Category.assoc]
    rw [h1]
    exact ((hg1.whiskerLeft f).whiskerRight f').trans (by simpa using hf1)
  · have h1 : (g' ≫ f') ≫ (f ≫ g) = g' ≫ (f' ≫ f) ≫ g := by simp [Category.assoc]
    rw [h1]
    exact ((hf2.whiskerLeft g').whiskerRight g).trans (by simpa using hg2)

/-- The `\times`-homotopy inverse of a `\times`-homotopy equivalence is a `\times`-homotopy
equivalence. -/
theorem IsXHomotopyEquiv.symm {A B : FinSymGraph} {f : A ⟶ B} (hf : IsXHomotopyEquiv f) :
    IsXHomotopyEquiv hf.choose :=
  ⟨f, hf.choose_spec.2, hf.choose_spec.1⟩

/-- Being a `\times`-homotopy equivalence is invariant under `\times`-homotopy. -/
theorem IsXHomotopyEquiv.of_xHomotopic {A B : FinSymGraph} {f g : A ⟶ B}
    (hfg : XHomotopic f g) (hf : IsXHomotopyEquiv f) : IsXHomotopyEquiv g := by
  obtain ⟨k, hk1, hk2⟩ := hf
  exact ⟨k, (hfg.symm.whiskerRight k).trans hk1, (hfg.symm.whiskerLeft k).trans hk2⟩

/-- Explicit `\times`-homotopy between `𝟙 G` and `foldHom G v v' h ≫ unfoldHom G v`. -/
theorem xHomotopic_id_foldHom_comp_unfoldHom (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v') :
    XHomotopic (𝟙 G) (G.foldHom v v' h ≫ G.unfoldHom v) := by
  refine ⟨1, ⟨fun p ↦ if p.2.1 = 0 then p.1 else (G.foldHom v v' h p.1).1,
    fun {p q} hpq ↦ ?_⟩,
    fun a ↦ rfl,
    fun a ↦ by
      change (if (Fin.last 1).1 = 0 then a else (G.foldHom v v' h a).1) =
        (G.unfoldHom v) (G.foldHom v v' h a)
      simp⟩
  change G.Adj (if p.2.1 = 0 then p.1 else (G.foldHom v v' h p.1).1)
    (if q.2.1 = 0 then q.1 else (G.foldHom v v' h q.1).1)
  split_ifs with hp hq hq
  · exact hpq.1
  · by_cases hqv : q.1 = v
    · subst hqv
      rw [foldHom_apply_self]
      exact G.symm (h.2 (G.symm hpq.1))
    · rw [foldHom_apply_of_ne G v v' h hqv]
      exact hpq.1
  · by_cases hpv : p.1 = v
    · subst hpv
      rw [foldHom_apply_self]
      exact h.2 hpq.1
    · rw [foldHom_apply_of_ne G v v' h hpv]
      exact hpq.1
  · exact map_adj (G.foldHom v v' h ≫ G.unfoldHom v) hpq.1

/-- Every fold morphism `foldHom G v v' h` is a `\times`-homotopy equivalence. -/
theorem isXHomotopyEquiv_foldHom (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v') :
    IsXHomotopyEquiv (G.foldHom v v' h) :=
  ⟨G.unfoldHom v,
    (xHomotopic_id_foldHom_comp_unfoldHom G v v' h).symm,
    by rw [unfoldHom_comp_foldHom]; exact .refl _⟩

/-- Every unfold inclusion `unfoldHom G v` (when `v` folds to `v'`) is a `\times`-homotopy
equivalence. -/
theorem isXHomotopyEquiv_unfoldHom (G : FinSymGraph) (v v' : G.V) (h : G.FoldsTo v v') :
    IsXHomotopyEquiv (G.unfoldHom v) :=
  ⟨G.foldHom v v' h,
    by rw [unfoldHom_comp_foldHom]; exact .refl _,
    (xHomotopic_id_foldHom_comp_unfoldHom G v v' h).symm⟩

/-- `I_n` folds down to `loopPoint` (`I_n` is contractible, Section 2). -/
theorem foldsDownTo_intervalGraph_loopPoint (n : ℕ) :
    FoldsDownTo (intervalGraph n) loopPoint := by
  induction n with
  | zero =>
    refine .iso (digraphIsoToIso ?_)
    exact
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ (0 : Fin 1)
        left_inv := fun i ↦ Fin.ext (by omega)
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro a b
          simp
          omega }
  | succ n ih =>
    have hfold : FoldsTo (intervalGraph (n + 1))
        (Fin.last (n + 1)) (Fin.castSucc (Fin.last n)) := by
      refine ⟨Fin.ne_of_gt (Fin.castSucc_lt_last _), fun w hw ↦ ?_⟩
      change (intervalGraph (n + 1)).Adj (Fin.last (n + 1)) w at hw
      have hw1 : (Fin.last (n + 1)).1 ≤ w.1 + 1 := hw.1
      have hw2 : w.1 ≤ (Fin.last (n + 1)).1 + 1 := hw.2
      simp only [Fin.val_last] at hw1 hw2
      refine ⟨?_, ?_⟩
      · simp only [Fin.val_castSucc, Fin.val_last]; omega
      · simp only [Fin.val_castSucc, Fin.val_last]; omega
    refine .step hfold (.trans (.iso (digraphIsoToIso ?_)) ih)
    classical
    refine
      { toFun := fun x ↦ ⟨x.1.1, by
          have hx : x.1 ≠ Fin.last (n + 1) := x.2
          have hlt : x.1.1 < n + 2 := x.1.2
          have hne : x.1.1 ≠ n + 1 := fun h ↦ hx (Fin.ext h)
          omega⟩
        invFun := fun i ↦ ⟨Fin.castSucc i, Fin.ne_of_lt (Fin.castSucc_lt_last i)⟩
        left_inv := fun x ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun i ↦ Fin.ext rfl
        map_rel_iff' := fun {x y} ↦ by
          change (intervalGraph n).Adj _ _ ↔ ((intervalGraph (n + 1)).deleteVertex _).Adj x y
          simp only [deleteVertex]
          exact (induce_adj (intervalGraph (n + 1)) {x | x ≠ Fin.last (n + 1)} x y).symm }

/-- On a stiff graph `T`, any morphism `\times`-homotopic to `𝟙 T` equals `𝟙 T`. -/
theorem eq_id_of_xHomotopic_id_of_isStiff {T : FinSymGraph} (hT : T.IsStiff) {f : T ⟶ T}
    (hf : XHomotopic (𝟙 T) f) : f = 𝟙 T := by
  obtain ⟨n, F, h0, hn⟩ := hf
  have hstep : ∀ k : Fin (n + 1), ∀ x : T.V, F (x, k) = x := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro x
      have ihk : ∀ y : T.V, F (y, ⟨k, Nat.lt_of_succ_lt hk⟩) = y := ih (Nat.lt_of_succ_lt hk)
      by_contra hne
      apply hT (v := x) (v' := F (x, ⟨k + 1, hk⟩))
      refine ⟨Ne.symm hne, fun y hy ↦ ?_⟩
      have hadjI : (intervalGraph n).Adj ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ := by
        change k ≤ (k + 1) + 1 ∧ (k + 1) ≤ k + 1
        omega
      have hF : T.Adj (F (y, ⟨k, Nat.lt_of_succ_lt hk⟩)) (F (x, ⟨k + 1, hk⟩)) :=
        map_adj F ⟨T.symm hy, hadjI⟩
      rw [ihk y] at hF
      exact T.symm hF
  ext x
  rw [← hn x, hstep (Fin.last n) x, id_apply]

/-- Any `\times`-homotopy equivalence between stiff graphs is an isomorphism. -/
theorem isIso_of_isXHomotopyEquiv_of_isStiff {T U : FinSymGraph} (hT : T.IsStiff) (hU : U.IsStiff)
    {f : T ⟶ U} (hf : IsXHomotopyEquiv f) : IsIso f := by
  obtain ⟨g, hfg, hgf⟩ := hf
  exact
    ⟨⟨g,
      eq_id_of_xHomotopic_id_of_isStiff hT hfg.symm,
      eq_id_of_xHomotopic_id_of_isStiff hU hgf.symm⟩⟩

/-- If `G` folds down to `H`, there exist a `\times`-homotopy equivalence `G ⟶ H` and an induced
embedding `H ⟶ G` which is also a `\times`-homotopy equivalence. -/
theorem exists_xHomotopyEquiv_of_foldsDownTo {G H : FinSymGraph} (h : FoldsDownTo G H) :
    (∃ r : G ⟶ H, IsXHomotopyEquiv r) ∧
      (∃ i : H ⟶ G, IsInducedEmbedding i ∧ IsXHomotopyEquiv i) := by
  induction h with
  | iso e =>
    exact ⟨⟨e.hom, isXHomotopyEquiv_of_isIso e.hom⟩,
      ⟨e.inv, isInducedEmbedding_of_isIso e.inv, isXHomotopyEquiv_of_isIso e.inv⟩⟩
  | @step A C v v' hf _ ih =>
    obtain ⟨⟨r, hr⟩, ⟨i, hi_emb, hi_we⟩⟩ := ih
    exact ⟨⟨A.foldHom v v' hf ≫ r, (isXHomotopyEquiv_foldHom A v v' hf).comp hr⟩,
      ⟨i ≫ A.unfoldHom v, hi_emb.comp (A.isInducedEmbedding_unfoldHom v),
        hi_we.comp (isXHomotopyEquiv_unfoldHom A v v' hf)⟩⟩

/-- Every finite symmetric graph `G` admits a stiff induced subgraph `G.induce S` to which `G`
folds down. -/
theorem exists_isStiffSubgraph (G : FinSymGraph) :
    ∃ (S : Set G.V) (_ : Fintype S), G.IsStiffSubgraph S := by
  classical
  suffices h : ∀ n : ℕ, ∀ H : FinSymGraph, Fintype.card H.V = n →
      ∃ (S : Set H.V) (_ : Fintype S), H.IsStiffSubgraph S from
    h (Fintype.card G.V) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hcard
    by_cases hstiff : H.IsStiff
    · have e : H ≅ H.induce Set.univ := digraphIsoToIso
        { toFun := fun v ↦ ⟨v, trivial⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {_ _} ↦ Digraph.induce_adj }
      exact ⟨Set.univ, inferInstance, (isStiff_iff_of_iso e).mp hstiff, .univ H Set.univ rfl⟩
    · simp only [IsStiff, not_forall, Classical.not_not] at hstiff
      obtain ⟨v, v', hfold⟩ := hstiff
      have hcard_del : Fintype.card (H.deleteVertex v).V < n := by
        rw [← hcard]
        have hlt : (Finset.univ.filter fun x : H.V ↦ x ≠ v) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
          have hv : v ∈ Finset.univ.filter fun x : H.V ↦ x ≠ v := by
            rw [heq]; exact Finset.mem_univ v
          exact (Finset.mem_filter.mp hv).2 rfl
        have hsub : Fintype.card (H.deleteVertex v).V =
            (Finset.univ.filter fun x : H.V ↦ x ≠ v).card :=
          Fintype.card_subtype _
        rw [hsub]
        exact Finset.card_lt_card hlt
      obtain ⟨S', _, hS'_stiff, hS'_folds⟩ := ih _ hcard_del (H.deleteVertex v) rfl
      let S : Set H.V := {y : H.V | ∃ hy : y ≠ v, (⟨y, hy⟩ : (H.deleteVertex v).V) ∈ S'}
      have e : (H.deleteVertex v).induce S' ≅ H.induce S :=
        mkInduceIso S' S
          { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
            invFun := fun y ↦ ⟨⟨y.1, y.2.choose⟩, y.2.choose_spec⟩
            left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun y ↦ Subtype.ext rfl }
          (fun u v' ↦ by
            simp only [deleteVertex]
            exact (induce_adj H {x | x ≠ v} u.1 v'.1).symm)
      have hpre : (Subtype.val ⁻¹' S : Set (H.deleteVertex v).V) = S' := by
        ext x
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.2, hx⟩⟩
      refine ⟨S, inferInstance, (isStiff_iff_of_iso e).mp hS'_stiff,
        .step (fun ⟨h, _⟩ ↦ h rfl) hfold (hpre.symm ▸ hS'_folds)⟩

/-- Any two stiff subgraphs of `\times`-homotopy equivalent graphs are isomorphic
(`main.tex:187`; Dochtermann 2009, Proposition 6.6). -/
theorem stiffSubgraph_iso_of_isXHomotopyEquiv {G H : FinSymGraph} {f : G ⟶ H}
    (hf : IsXHomotopyEquiv f) {S : Set G.V} [Fintype S] (hS : G.IsStiffSubgraph S)
    {T : Set H.V} [Fintype T] (hT : H.IsStiffSubgraph T) :
    Nonempty (G.induce S ≅ H.induce T) := by
  obtain ⟨_, iS, _, hiS⟩ := exists_xHomotopyEquiv_of_foldsDownTo hS.2.toFoldsDownTo
  obtain ⟨⟨rT, hrT⟩, _⟩ := exists_xHomotopyEquiv_of_foldsDownTo hT.2.toFoldsDownTo
  have hcomp : IsXHomotopyEquiv (iS ≫ f ≫ rT) := hiS.comp (hf.comp hrT)
  have hiso : IsIso (iS ≫ f ≫ rT) := isIso_of_isXHomotopyEquiv_of_isStiff hS.1 hT.1 hcomp
  exact ⟨asIso (iS ≫ f ≫ rT)⟩

/-- All stiff subgraphs of a single graph `G` are isomorphic (`main.tex:187`; Dochtermann 2009,
Proposition 6.6). -/
theorem stiffSubgraph_iso_self {G : FinSymGraph} {S T : Set G.V} [Fintype S] [Fintype T]
    (hS : G.IsStiffSubgraph S) (hT : G.IsStiffSubgraph T) :
    Nonempty (G.induce S ≅ G.induce T) :=
  stiffSubgraph_iso_of_isXHomotopyEquiv (isXHomotopyEquiv_of_isIso (𝟙 G)) hS hT

end FinSymGraph

end Papers.arxiv_2301_13587
