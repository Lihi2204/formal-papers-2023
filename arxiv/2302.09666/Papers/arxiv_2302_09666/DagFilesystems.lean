module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz,
   "Synchronizing Many Filesystems in Near Linear Time", arXiv:2302.09666 (v2),
   https://arxiv.org/abs/2302.09666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2302_09666.ConflictResolution
public import Papers.arxiv_2302_09666.UpdateAndRefluence
public import PaperLib.Combinatorics.Digraph.Acyclic
public import TauCeti.Combinatorics.Digraph.ArrowWalk

/-!
# Filesystems on Directed Acyclic Graphs

Unfolding directed graphs into `ForestNamespace`s via source-rooted directed walks, quotient
recovery, the Section 8.2 finite-indegree counterexample and sharp well-founded repair, and
`≃`-invariant commands, mergers, operational/asynchronous synchronization, and quotient DAG
commands from `arXiv:2302.09666v2`, proved under standard Lean axioms.

## Source correspondence

* Section 8.2 (`synchronizing-v2.tex`, lines 2849–2886): `DagPath`, `instForestNamespaceDagPath`,
  `endEquiv`, `quotientEndEquiv`, `quotientParentDigraphIso`, `infClassesDigraph`,
  `finite_endEquiv_class_of_wellFounded`, `DagFilesystem`, `IsEquivInvariantFS`,
  `IsEquivInvariantCmdFinset`, `IsDagMerger`, `setApplicable_of_isDagMerger`,
  `operational_sync_dag`, `async_sync_dag`, `DagCmd`, `dagCmdFinsetEquiv`.

## Formalization Notes

* Section 8.2 (`synchronizing-v2.tex`, lines 2869–2870): the paper states that if every vertex in
  the DAG has finite indegree, then the equivalence classes are finite. On infinite DAGs this
  fails without ruling out infinite backwards walks: `infClassesDigraph` is an acyclic,
  source-reachable digraph on `ℕ ⊕ ℕ` with every indegree `≤ 2` and an infinite `endEquiv` class at
  `.inr 0`. The sharp repair `finite_endEquiv_class_of_wellFounded` assumes `WellFounded D.Adj` and
  finite in-neighborhoods (yielding `finite_endEquiv_class_of_finite_isAcyclic` for every finite
  acyclic digraph).
-/

public section

namespace Papers.arxiv_2302_09666

/-! ### 1. DAG Unfolding into `ForestNamespace` and Quotient Recovery -/

section DagUnfolding

/-- A directed walk in `D` starting at a directed source `source` and ending at `target`. -/
structure DagPath {V : Type*} (D : Digraph V) where
  /-- The starting source vertex of the directed walk. -/
  source : V
  /-- The target vertex at which the walk ends. -/
  target : V
  /-- Witness that `source` has no incoming arcs in `D`. -/
  isSource : D.IsSource source
  /-- The underlying directed walk from `source` to `target`. -/
  walk : TauCeti.ArrowWalk D.AdjHom source target

@[ext]
theorem DagPath.ext {V : Type*} {D : Digraph V} {p₁ p₂ : DagPath D}
    (hs : p₁.source = p₂.source) (ht : p₁.target = p₂.target)
    (hw : p₁.walk.vertices = p₂.walk.vertices) : p₁ = p₂ := by
  rcases p₁ with ⟨s₁, t₁, h₁, w₁⟩; rcases p₂ with ⟨s₂, t₂, h₂, w₂⟩
  dsimp only at hs ht hw; subst hs ht
  cases TauCeti.ArrowWalk.vertices_injective hw; rfl

/-- Extend a `DagPath` by one directed arc `D.Adj p.target v`. -/
def DagPath.snoc {V : Type*} {D : Digraph V} (p : DagPath D) {v : V} (h : D.Adj p.target v) :
    DagPath D where
  source := p.source
  target := v
  isSource := p.isSource
  walk := p.walk.cons ⟨h⟩

@[simp] theorem DagPath.snoc_source {V : Type*} {D : Digraph V} (p : DagPath D) {v : V}
    (h : D.Adj p.target v) : (p.snoc h).source = p.source := by
  cases p; unfold DagPath.snoc; rfl

@[simp] theorem DagPath.snoc_target {V : Type*} {D : Digraph V} (p : DagPath D) {v : V}
    (h : D.Adj p.target v) : (p.snoc h).target = v := by
  cases p; unfold DagPath.snoc; rfl

/-- Decidable equality on `DagPath D` inherited from `[DecidableEq V]` via vertex lists. -/
instance instDecidableEqDagPath {V : Type*} (D : Digraph V) [DecidableEq V] :
    DecidableEq (DagPath D) := fun p₁ p₂ ↦
  if hs : p₁.source = p₂.source then
    if ht : p₁.target = p₂.target then
      if hw : p₁.walk.vertices = p₂.walk.vertices then isTrue (DagPath.ext hs ht hw)
      else isFalse fun h ↦ hw (congrArg (fun p ↦ p.walk.vertices) h)
    else isFalse fun h ↦ ht (congrArg DagPath.target h)
  else isFalse fun h ↦ hs (congrArg DagPath.source h)

/-- The parent of a `DagPath` drops the last arc of `walk`, returning `none` at a source. -/
def DagPath.parent {V : Type*} {D : Digraph V} : DagPath D → Option (DagPath D)
  | ⟨_, _, _, @Quiver.Path.nil _ ⟨D.AdjHom⟩ _⟩ => none
  | ⟨s, _, hs, @Quiver.Path.cons _ ⟨D.AdjHom⟩ _ u _ q _⟩ => some ⟨s, u, hs, q⟩

theorem DagPath.parent_def {V : Type*} {D : Digraph V} (p : DagPath D) :
    p.parent = match p with
      | ⟨_, _, _, @Quiver.Path.nil _ ⟨D.AdjHom⟩ _⟩ => none
      | ⟨s, _, hs, @Quiver.Path.cons _ ⟨D.AdjHom⟩ _ u _ q _⟩ => some ⟨s, u, hs, q⟩ := by
  rcases p with ⟨s, t, hs, w⟩; cases w <;> unfold DagPath.parent <;> rfl

@[simp] theorem DagPath.parent_nil {V : Type*} {D : Digraph V} (s : V) (hs : D.IsSource s) :
    (⟨s, s, hs, @Quiver.Path.nil _ ⟨D.AdjHom⟩ s⟩ : DagPath D).parent = none := by
  unfold DagPath.parent; rfl

@[simp] theorem DagPath.parent_cons {V : Type*} {D : Digraph V} {s u v : V} (hs : D.IsSource s)
    (q : TauCeti.ArrowWalk D.AdjHom s u) (e : D.AdjHom u v) :
    (⟨s, v, hs, q.cons e⟩ : DagPath D).parent = some ⟨s, u, hs, q⟩ := by
  unfold DagPath.parent; rfl

@[simp] theorem DagPath.parent_snoc {V : Type*} {D : Digraph V} (p : DagPath D) {v : V}
    (h : D.Adj p.target v) : (p.snoc h).parent = some p := by
  cases p; unfold DagPath.snoc DagPath.parent; rfl

/-- Every `DagPath D` type forms a `ForestNamespace` under dropping the final arc. -/
instance instForestNamespaceDagPath {V : Type*} (D : Digraph V) : ForestNamespace (DagPath D) where
  parent := DagPath.parent
  exists_parentIter_eq_none p := by
    rcases p with ⟨s, t, hs, w⟩; refine ⟨w.length + 1, ?_⟩
    induction w with
    | nil =>
      change (fun o ↦ o.bind DagPath.parent)^[1]
        (some ⟨s, s, hs, @Quiver.Path.nil _ ⟨D.AdjHom⟩ s⟩) = none
      rw [Function.iterate_one, Option.bind_some]
      unfold DagPath.parent; rfl
    | @cons u v q e ih =>
      rw [show @TauCeti.ArrowWalk.length V D.AdjHom s v
          (@Quiver.Path.cons V ⟨D.AdjHom⟩ s u v q e) =
        @TauCeti.ArrowWalk.length V D.AdjHom s u q + 1 from rfl]
      rw [Function.iterate_succ_apply, Option.bind_some]
      have hp : DagPath.parent ⟨s, v, hs, @Quiver.Path.cons V ⟨D.AdjHom⟩ s u v q e⟩ =
          some ⟨s, u, hs, q⟩ := by
        unfold DagPath.parent; rfl
      rw [hp]; exact ih

/-- The `ForestNamespace` depth of a `DagPath` equals the length of its directed walk. -/
theorem DagPath.depth_eq_length {V : Type*} {D : Digraph V} (p : DagPath D) :
    depth p = p.walk.length := by
  rcases p with ⟨s, t, hs, w⟩
  induction w with
  | nil =>
    exact depth_eq_zero_of_parent_eq_none
      (by change DagPath.parent _ = none; unfold DagPath.parent; rfl)
  | @cons u v q e ih =>
    rw [depth_of_parent_eq_some
      (by change DagPath.parent _ = some ⟨s, u, hs, q⟩; unfold DagPath.parent; rfl), ih]
    rfl

/-- In an acyclic digraph `D`, every `DagPath D` has a simple directed path as its walk. -/
theorem DagPath.isPath_walk_of_isAcyclic {V : Type*} {D : Digraph V} (hD : D.IsAcyclic)
    (p : DagPath D) : p.walk.IsPath := hD.isPath_arrowWalk p.walk

/-- If `p₁` is the parent of `p₂`, then `D.Adj p₁.target p₂.target`. -/
theorem DagPath.adj_of_parent_eq_some {V : Type*} {D : Digraph V} {p₁ p₂ : DagPath D}
    (h : ForestNamespace.parent p₂ = some p₁) : D.Adj p₁.target p₂.target := by
  rcases p₂ with ⟨s, t, hs, w⟩
  change DagPath.parent ⟨s, t, hs, w⟩ = some p₁ at h
  cases w with
  | nil => unfold DagPath.parent at h; cases h
  | @cons u _ q e =>
    unfold DagPath.parent at h
    exact (congrArg DagPath.target (Option.some.inj h)) ▸ e.down

/-- Two `DagPath`s are target-equivalent (`p₁ ≃ p₂`) iff their walks end at the same vertex. -/
def endEquiv {V : Type*} {D : Digraph V} (p₁ p₂ : DagPath D) : Prop := p₁.target = p₂.target

theorem endEquiv_iff {V : Type*} {D : Digraph V} {p₁ p₂ : DagPath D} :
    endEquiv p₁ p₂ ↔ p₁.target = p₂.target := Iff.rfl

@[simp] theorem endEquiv_refl {V : Type*} {D : Digraph V} (p : DagPath D) : endEquiv p p := by
  cases p; unfold endEquiv; rfl
theorem endEquiv_symm {V : Type*} {D : Digraph V} {p₁ p₂ : DagPath D}
    (h : endEquiv p₁ p₂) : endEquiv p₂ p₁ := h.symm
theorem endEquiv_trans {V : Type*} {D : Digraph V} {p₁ p₂ p₃ : DagPath D}
    (h₁ : endEquiv p₁ p₂) (h₂ : endEquiv p₂ p₃) : endEquiv p₁ p₃ := h₁.trans h₂

/-- Target equivalence `endEquiv` is an equivalence relation on `DagPath D`. -/
theorem isEquivalence_endEquiv {V : Type*} {D : Digraph V} : Equivalence (endEquiv (D := D)) where
  refl := endEquiv_refl
  symm := endEquiv_symm
  trans := endEquiv_trans

/-- Setoid on `DagPath D` induced by `endEquiv`. -/
def endEquivSetoid {V : Type*} (D : Digraph V) : Setoid (DagPath D) :=
  ⟨endEquiv, isEquivalence_endEquiv⟩

/-- Suffix extension preserves `endEquiv`: if `q₁ ≺ q₂` and `q₁ ≃ p₁`, then some `p₂ ≻ p₁`
satisfies `q₂ ≃ p₂`. -/
theorem DagPath.exists_descendant_of_endEquiv_of_isProperAncestor {V : Type*} {D : Digraph V}
    {q₁ q₂ p₁ : DagPath D} (hanc : IsProperAncestor q₁ q₂) (heq : endEquiv q₁ p₁) :
    ∃ p₂ : DagPath D, endEquiv q₂ p₂ ∧ IsProperAncestor p₁ p₂ := by
  rcases isProperAncestor_iff.mp hanc with ⟨i, hi, hiter⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi; clear hi
  rw [Nat.add_comm 1 k] at hiter
  induction k generalizing q₂ with
  | zero =>
    rw [parentIter_one] at hiter
    exact ⟨p₁.snoc (heq ▸ DagPath.adj_of_parent_eq_some hiter), rfl,
      isProperAncestor_of_parent_eq_some (p₁.parent_snoc _)⟩
  | succ j ih =>
    rw [parentIter_succ_apply] at hiter
    cases hp : ForestNamespace.parent q₂ with
    | none => simp [hp] at hiter
    | some q =>
      rw [hp, Option.bind_some] at hiter
      obtain ⟨p', hp'eq, hp₁p'⟩ :=
        ih (isProperAncestor_iff.mpr ⟨j + 1, Nat.zero_lt_succ j, hiter⟩) hiter
      exact ⟨p'.snoc (hp'eq ▸ DagPath.adj_of_parent_eq_some hp), rfl,
        isProperAncestor_trans hp₁p' (isProperAncestor_of_parent_eq_some (p'.parent_snoc _))⟩

private noncomputable def dagPathToVertex {V : Type*} {D : Digraph V}
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v) (v : V) :
    DagPath D :=
  let r := (hreach v).choose; let hr := (hreach v).choose_spec
  ⟨r, v, hr.1, (Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hr.2).some⟩

private lemma dagPathToVertex_target {V : Type*} {D : Digraph V}
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v) (v : V) :
    (dagPathToVertex hreach v).target = v := rfl

/-- When every vertex of `D` is reachable from a source, `Quotient (endEquivSetoid D)` is in
bijection with `V`. -/
noncomputable def quotientEndEquiv {V : Type*} (D : Digraph V)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v) :
    Quotient (endEquivSetoid D) ≃ V where
  toFun := Quotient.lift DagPath.target (fun _ _ h ↦ h)
  invFun v := Quotient.mk (endEquivSetoid D) (dagPathToVertex hreach v)
  left_inv q := Quotient.inductionOn q fun _ ↦ Quotient.sound (dagPathToVertex_target hreach _)
  right_inv v := dagPathToVertex_target hreach v

@[simp] theorem quotientEndEquiv_mk {V : Type*} (D : Digraph V)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v) (p : DagPath D) :
    quotientEndEquiv D hreach (Quotient.mk (endEquivSetoid D) p) = p.target := by
  cases p; unfold quotientEndEquiv; rfl

/-- Digraph induced on `Quotient (endEquivSetoid D)` by parent-child arcs of `DagPath D`. -/
def quotientParentDigraph {V : Type*} (D : Digraph V) :
    Digraph (Quotient (endEquivSetoid D)) where
  Adj q₁ q₂ := ∃ p₁ p₂ : DagPath D,
    Quotient.mk (endEquivSetoid D) p₁ = q₁ ∧
    Quotient.mk (endEquivSetoid D) p₂ = q₂ ∧ ForestNamespace.parent p₂ = some p₁

theorem quotientParentDigraph_adj {V : Type*} {D : Digraph V}
    {q₁ q₂ : Quotient (endEquivSetoid D)} :
    (quotientParentDigraph D).Adj q₁ q₂ ↔ ∃ p₁ p₂ : DagPath D,
      Quotient.mk (endEquivSetoid D) p₁ = q₁ ∧
      Quotient.mk (endEquivSetoid D) p₂ = q₂ ∧ ForestNamespace.parent p₂ = some p₁ := Iff.rfl

/-- Parent-child pairs in `DagPath D` above `u` and `v` recover adjacency `D.Adj u v`. -/
theorem quotient_parentDigraph_iff {V : Type*} {D : Digraph V}
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v) (u v : V) :
    (quotientParentDigraph D).Adj ((quotientEndEquiv D hreach).symm u)
      ((quotientEndEquiv D hreach).symm v) ↔ D.Adj u v := by
  refine ⟨fun ⟨p₁, p₂, hp₁, hp₂, hpar⟩ ↦ ?_, fun huv ↦ ?_⟩
  · have h₁ : p₁.target = u := (quotientEndEquiv_mk D hreach p₁).symm.trans
      ((congrArg (quotientEndEquiv D hreach) hp₁).trans
        ((quotientEndEquiv D hreach).apply_symm_apply u))
    have h₂ : p₂.target = v := (quotientEndEquiv_mk D hreach p₂).symm.trans
      ((congrArg (quotientEndEquiv D hreach) hp₂).trans
        ((quotientEndEquiv D hreach).apply_symm_apply v))
    rw [← h₁, ← h₂]; exact DagPath.adj_of_parent_eq_some hpar
  · let p₁ := dagPathToVertex hreach u
    exact ⟨p₁, p₁.snoc huv, Quotient.sound rfl, Quotient.sound rfl, p₁.parent_snoc huv⟩

/-- Isomorphism between `quotientParentDigraph D` and the original digraph `D`. -/
noncomputable def quotientParentDigraphIso {V : Type*} (D : Digraph V)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v) :
    (quotientParentDigraph D).Iso D where
  toEquiv := quotientEndEquiv D hreach
  map_rel_iff' {q₁ q₂} := by
    have h := quotient_parentDigraph_iff hreach (quotientEndEquiv D hreach q₁)
      (quotientEndEquiv D hreach q₂)
    simpa only [Equiv.symm_apply_apply] using h.symm

end DagUnfolding

/-! ### 2. Source Erratum and Sharp Well-Founded Finiteness Repair -/

section EquivalenceClassFiniteness

/-- Counterexample digraph on `ℕ ⊕ ℕ` with arcs `.inl n → .inr n` and `.inr (n + 1) → .inr n`:
acyclic, source-reachable, and of indegree `≤ 2`, yet with an infinite `endEquiv` class at
`.inr 0`. -/
def infClassesDigraph : Digraph (ℕ ⊕ ℕ) where
  Adj u v := match u, v with
    | .inl n, .inr m => n = m
    | .inr m, .inr n => m = n + 1
    | _, _ => False

@[simp] theorem infClassesDigraph_adj_inl_inr (n m : ℕ) :
    infClassesDigraph.Adj (.inl n) (.inr m) ↔ n = m := Iff.rfl
@[simp] theorem infClassesDigraph_adj_inr_inr (m n : ℕ) :
    infClassesDigraph.Adj (.inr m) (.inr n) ↔ m = n + 1 := Iff.rfl
@[simp] theorem infClassesDigraph_adj_inl_left (u : ℕ ⊕ ℕ) (m : ℕ) :
    ¬ infClassesDigraph.Adj u (.inl m) := by cases u <;> simp [infClassesDigraph]

private def infClassesRank : ℕ ⊕ ℕ → ℕ
  | .inl n => 2 * n + 1
  | .inr n => 2 * n

private lemma infClassesRank_lt_of_adj {u v : ℕ ⊕ ℕ} (h : infClassesDigraph.Adj u v) :
    infClassesRank v < infClassesRank u := by
  cases u <;> cases v <;> simp only [infClassesDigraph] at h <;> subst h <;>
    simp [infClassesRank]

/-- `infClassesDigraph` is directed acyclic. -/
theorem isAcyclic_infClassesDigraph : infClassesDigraph.IsAcyclic := by
  have hlt : ∀ {u v : ℕ ⊕ ℕ}, Relation.TransGen infClassesDigraph.Adj u v →
      infClassesRank v < infClassesRank u := fun h ↦ by
    induction h with
    | single hadj => exact infClassesRank_lt_of_adj hadj
    | tail _ hadj ih => exact lt_trans (infClassesRank_lt_of_adj hadj) ih
  exact fun _ hv ↦ lt_irrefl _ (hlt hv)

/-- Every vertex `.inl k` is a source in `infClassesDigraph`. -/
theorem isSource_inl_infClassesDigraph (k : ℕ) : infClassesDigraph.IsSource (.inl k) := by
  rw [Digraph.isSource_iff]; exact fun u ↦ infClassesDigraph_adj_inl_left u k

/-- Every vertex in `infClassesDigraph` is reachable from a source. -/
theorem forall_source_reachable_infClassesDigraph (v : ℕ ⊕ ℕ) :
    ∃ r, infClassesDigraph.IsSource r ∧ Relation.ReflTransGen infClassesDigraph.Adj r v := by
  cases v with
  | inl k => exact ⟨.inl k, isSource_inl_infClassesDigraph k, .refl⟩
  | inr k => exact ⟨.inl k, isSource_inl_infClassesDigraph k, .single rfl⟩

/-- Every vertex in `infClassesDigraph` has a finite in-neighborhood of cardinality at most `2`. -/
theorem finite_inNeighborSet_infClassesDigraph (v : ℕ ⊕ ℕ) :
    (infClassesDigraph.inNeighborSet v).Finite ∧
      (infClassesDigraph.inNeighborSet v).ncard ≤ 2 := by
  cases v with
  | inl k =>
    have heq : infClassesDigraph.inNeighborSet (.inl k) = ∅ := by
      ext u; simp [Digraph.mem_inNeighborSet_iff]
    simp [heq]
  | inr k =>
    have hsub : infClassesDigraph.inNeighborSet (.inr k) ⊆
        (({.inl k, .inr (k + 1)} : Finset (ℕ ⊕ ℕ)) : Set (ℕ ⊕ ℕ)) := by
      intro u hu; rw [Digraph.mem_inNeighborSet_iff] at hu
      cases u <;> simp only [infClassesDigraph_adj_inl_inr, infClassesDigraph_adj_inr_inr] at hu <;>
        subst hu <;> simp
    refine ⟨(({.inl k, .inr (k + 1)} : Finset (ℕ ⊕ ℕ)).finite_toSet).subset hsub, ?_⟩
    exact (Set.ncard_le_ncard hsub (by simp)).trans (by simp)

private def downWalkInf : (k : ℕ) → TauCeti.ArrowWalk infClassesDigraph.AdjHom (.inr k) (.inr 0)
  | 0 => TauCeti.ArrowWalk.nil (Sum.inr 0)
  | k + 1 => ((TauCeti.ArrowWalk.nil (Sum.inr (k + 1))).cons ⟨rfl⟩).comp (downWalkInf k)

private def infClassPath (k : ℕ) : DagPath infClassesDigraph where
  source := .inl k
  target := .inr 0
  isSource := isSource_inl_infClassesDigraph k
  walk := ((TauCeti.ArrowWalk.nil (Sum.inl k)).cons ⟨rfl⟩).comp (downWalkInf k)

/-- Counterexample to Section 8.2 (lines 2869–2870): in `infClassesDigraph`, the target
equivalence class at `.inr 0` is infinite even though the digraph is acyclic, source-reachable, and
has finite indegree `≤ 2`. -/
theorem infinite_endEquiv_class_infClassesDigraph :
    {p : DagPath infClassesDigraph | p.target = .inr 0}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := infClassPath)
    (fun _ _ h ↦ Sum.inl.inj (congrArg DagPath.source h)) (fun _ ↦ rfl)

/-- In a well-founded digraph `D` with finite in-neighborhoods, every `endEquiv` target class is
finite. -/
theorem finite_endEquiv_class_of_wellFounded {V : Type*} {D : Digraph V}
    (hwf : WellFounded D.Adj) (hfin : ∀ v : V, (D.inNeighborSet v).Finite) (v : V) :
    {p : DagPath D | p.target = v}.Finite := by
  induction v using hwf.induction with
  | h v ih =>
    have hfinIn : Finite (D.inNeighborSet v) := (hfin v).to_subtype
    have hfinSub : ∀ u : D.inNeighborSet v, Finite {q : DagPath D // q.target = u.1} := fun u ↦
      (ih u.1 ((Digraph.mem_inNeighborSet_iff).mp u.2)).to_subtype
    let f : {p : DagPath D // p.target = v} →
        Option (Σ u : D.inNeighborSet v, {q : DagPath D // q.target = u.1})
      | ⟨⟨_, _, _, @Quiver.Path.nil _ ⟨D.AdjHom⟩ _⟩, _⟩ => none
      | ⟨⟨s, _, hs, @Quiver.Path.cons _ ⟨D.AdjHom⟩ _ u _ q e⟩, hp⟩ =>
        some ⟨⟨u, (Digraph.mem_inNeighborSet_iff).mpr (hp ▸ e.down)⟩, ⟨⟨s, u, hs, q⟩, rfl⟩⟩
    have hinj : Function.Injective f := by
      rintro ⟨⟨s₁, t₁, hs₁, w₁⟩, ht₁⟩ ⟨⟨s₂, t₂, hs₂, w₂⟩, ht₂⟩ h
      dsimp only at ht₁ ht₂; subst ht₁ ht₂
      cases w₁ with
      | nil =>
        cases w₂ with
        | nil => rfl
        | cons _ _ => dsimp only [f] at h; cases h
      | @cons u₁ _ q₁ e₁ =>
        cases w₂ with
        | nil => dsimp only [f] at h; cases h
        | @cons u₂ _ q₂ e₂ =>
          dsimp only [f] at h
          rcases Sigma.mk.inj_iff.mp (Option.some.inj h) with ⟨hu', hq⟩
          have hu'' : u₁ = u₂ := congrArg Subtype.val hu'; subst hu''
          have hq_eq : (⟨s₁, u₁, hs₁, q₁⟩ : DagPath D) = ⟨s₂, u₁, hs₂, q₂⟩ :=
            congrArg Subtype.val (eq_of_heq hq)
          cases hq_eq; rcases e₁ with ⟨_⟩; rcases e₂ with ⟨_⟩; rfl
    exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

/-- Every finite acyclic digraph has well-founded adjacency `D.Adj`. -/
theorem wellFounded_adj_of_finite_isAcyclic {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) : WellFounded D.Adj := by
  have : IsTrans V (Relation.TransGen D.Adj) := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen D.Adj) := ⟨hD⟩
  exact Subrelation.wf (fun h ↦ Relation.TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen D.Adj))

/-- In any well-founded digraph, every vertex is reachable from a directed source. -/
theorem forall_source_reachable_of_wellFounded {V : Type*} {D : Digraph V}
    (hwf : WellFounded D.Adj) (v : V) :
    ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v := by
  induction v using hwf.induction with
  | h v ih =>
    by_cases hv : D.IsSource v
    · exact ⟨v, hv, .refl⟩
    · rw [Digraph.isSource_iff] at hv; push Not at hv
      obtain ⟨u, huv⟩ := hv; obtain ⟨r, hr, hru⟩ := ih u huv
      exact ⟨r, hr, hru.tail huv⟩

/-- In any finite acyclic digraph, every `endEquiv` target equivalence class is finite. -/
theorem finite_endEquiv_class_of_finite_isAcyclic {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) (v : V) : {p : DagPath D | p.target = v}.Finite :=
  finite_endEquiv_class_of_wellFounded (wellFounded_adj_of_finite_isAcyclic hD)
    (fun _ ↦ Set.toFinite _) v

end EquivalenceClassFiniteness

/-! ### 3. DAG Filesystems, `≃`-Invariant Commands, Mergers, and Quotient Commands -/

section DagFilesystemsAndMergers

/-- A vertex valuation on `D` satisfies the DAG tree property if every non-empty vertex has `.dir`
at all its in-neighbors. -/
def HasDagTreeProperty {V C : Type*} (D : Digraph V) (ψ : V → NodeVal C) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → ψ v ≠ .empty → ψ u = .dir

theorem hasDagTreeProperty_iff {V C : Type*} {D : Digraph V} {ψ : V → NodeVal C} :
    HasDagTreeProperty D ψ ↔ ∀ ⦃u v : V⦄, D.Adj u v → ψ v ≠ .empty → ψ u = .dir := Iff.rfl

/-- A valid filesystem indexed directly by the vertices of a digraph `D`. -/
@[ext]
structure DagFilesystem {V : Type*} (D : Digraph V) (C : Type*) where
  /-- The value stored at each vertex of `D`. -/
  val : V → NodeVal C
  /-- Every non-empty vertex has `.dir` at all incoming neighbors in `D`. -/
  hasTreeProperty : HasDagTreeProperty D val

instance instCoeFunDagFilesystem {V : Type*} {D : Digraph V} {C : Type*} :
    CoeFun (DagFilesystem D C) (fun _ ↦ V → NodeVal C) := ⟨DagFilesystem.val⟩

@[simp] theorem DagFilesystem.coe_mk {V C : Type*} {D : Digraph V} (val : V → NodeVal C)
    (h : HasDagTreeProperty D val) :
    ((⟨val, h⟩ : DagFilesystem D C) : V → NodeVal C) = val := rfl

/-- A filesystem on `DagPath D` is `≃`-invariant if it agrees on walks with the same target. -/
def IsEquivInvariantFS {V C : Type*} (D : Digraph V) (Φ : Filesystem (DagPath D) C) : Prop :=
  ∀ ⦃p₁ p₂ : DagPath D⦄, endEquiv p₁ p₂ → Φ p₁ = Φ p₂

theorem isEquivInvariantFS_iff {V C : Type*} {D : Digraph V} {Φ : Filesystem (DagPath D) C} :
    IsEquivInvariantFS D Φ ↔ ∀ ⦃p₁ p₂ : DagPath D⦄, endEquiv p₁ p₂ → Φ p₁ = Φ p₂ := Iff.rfl

/-- Equivalence between `DagFilesystem D C` and `≃`-invariant filesystems on `DagPath D`. -/
noncomputable def dagFilesystemEquiv {V : Type*} (D : Digraph V) (C : Type*)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v) :
    DagFilesystem D C ≃ {Φ : Filesystem (DagPath D) C // IsEquivInvariantFS D Φ} where
  toFun ψ :=
    ⟨⟨fun p ↦ ψ p.target, hasTreeProperty_iff.mpr fun _ _ hp hn ↦
      ψ.hasTreeProperty (DagPath.adj_of_parent_eq_some hp) hn⟩, fun _ _ heq ↦ congrArg ψ heq⟩
  invFun Φ :=
    ⟨fun v ↦ Φ.1 (dagPathToVertex hreach v), hasDagTreeProperty_iff.mpr fun u v huv hn ↦ by
      let p₁ := dagPathToVertex hreach u; let p₂ := p₁.snoc huv
      have hp₂ : Φ.1 p₂ ≠ .empty := by
        rwa [Φ.2 (show endEquiv p₂ (dagPathToVertex hreach v) from rfl)]
      exact Φ.1.parent_eq_dir_of_ne_empty (p₁.parent_snoc huv) hp₂⟩
  left_inv ψ := DagFilesystem.ext (funext fun v ↦ congrArg ψ (dagPathToVertex_target hreach v))
  right_inv Φ := Subtype.ext (Filesystem.ext (funext fun p ↦ Φ.2 (dagPathToVertex_target hreach _)))

@[simp] theorem dagFilesystemEquiv_apply {V C : Type*} (D : Digraph V)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v)
    (ψ : DagFilesystem D C) (p : DagPath D) :
    ((dagFilesystemEquiv D C hreach ψ).1 p) = ψ p.target := by
  cases p; unfold dagFilesystemEquiv; rfl

@[simp] theorem dagFilesystemEquiv_symm_apply {V C : Type*} (D : Digraph V)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v)
    (Φ : {Φ : Filesystem (DagPath D) C // IsEquivInvariantFS D Φ}) (p : DagPath D) :
    (dagFilesystemEquiv D C hreach).symm Φ p.target = Φ.1 p := by
  unfold dagFilesystemEquiv
  exact Φ.2 (dagPathToVertex_target hreach _)

/-- A set of commands on `DagPath D` is `≃`-invariant if closed under replacing `σ.node` by any
`endEquiv` path. -/
def IsEquivInvariantCmdSet {V C : Type*} (D : Digraph V) (A : Set (Cmd (DagPath D) C)) : Prop :=
  ∀ ⦃σ : Cmd (DagPath D) C⦄ ⦃p : DagPath D⦄,
    σ ∈ A → endEquiv σ.node p → (⟨p, σ.input, σ.output⟩ : Cmd (DagPath D) C) ∈ A

/-- A `Finset` of commands on `DagPath D` is `≃`-invariant if closed under replacing `σ.node` by
any `endEquiv` path. -/
def IsEquivInvariantCmdFinset {V C : Type*} (D : Digraph V)
    (A : Finset (Cmd (DagPath D) C)) : Prop :=
  ∀ ⦃σ : Cmd (DagPath D) C⦄ ⦃p : DagPath D⦄,
    σ ∈ A → endEquiv σ.node p → (⟨p, σ.input, σ.output⟩ : Cmd (DagPath D) C) ∈ A

theorem isEquivInvariantCmdFinset_iff {V C : Type*} {D : Digraph V}
    {A : Finset (Cmd (DagPath D) C)} :
    IsEquivInvariantCmdFinset D A ↔ IsEquivInvariantCmdSet D (A : Set (Cmd (DagPath D) C)) := by
  unfold IsEquivInvariantCmdFinset IsEquivInvariantCmdSet; rfl

@[simp] theorem isEquivInvariantCmdFinset_empty {V C : Type*} (D : Digraph V) :
    IsEquivInvariantCmdFinset D (∅ : Finset (Cmd (DagPath D) C)) :=
  fun _ _ h ↦ absurd h (Finset.notMem_empty _)

theorem isEquivInvariantCmdFinset_image_inv {V C : Type*} {D : Digraph V}
    [DecidableEq (DagPath D)] [DecidableEq C] {A : Finset (Cmd (DagPath D) C)}
    (hA : IsEquivInvariantCmdFinset D A) : IsEquivInvariantCmdFinset D (A.image Cmd.inv) := by
  intro τ p hτ heq; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
  exact Finset.mem_image.mpr ⟨⟨p, σ.input, σ.output⟩, hA hσ heq, rfl⟩

theorem isEquivInvariantCmdFinset_inter {V C : Type*} {D : Digraph V}
    [DecidableEq (DagPath D)] [DecidableEq C] {A B : Finset (Cmd (DagPath D) C)}
    (hA : IsEquivInvariantCmdFinset D A) (hB : IsEquivInvariantCmdFinset D B) :
    IsEquivInvariantCmdFinset D (A ∩ B) := fun _ _ h heq ↦
  let ⟨hA', hB'⟩ := Finset.mem_inter.mp h
  Finset.mem_inter.mpr ⟨hA hA' heq, hB hB' heq⟩

theorem isEquivInvariantCmdFinset_sdiff {V C : Type*} {D : Digraph V}
    [DecidableEq (DagPath D)] [DecidableEq C] {A B : Finset (Cmd (DagPath D) C)}
    (hA : IsEquivInvariantCmdFinset D A) (hB : IsEquivInvariantCmdFinset D B) :
    IsEquivInvariantCmdFinset D (A \ B) := fun σ p h heq ↦
  let ⟨hA', hnB⟩ := Finset.mem_sdiff.mp h
  Finset.mem_sdiff.mpr ⟨hA hA' heq, fun hpB ↦
    hnB (hB (σ := ⟨p, σ.input, σ.output⟩) (p := σ.node) hpB (endEquiv_symm heq))⟩

theorem isEquivInvariantCmdFinset_union {V C : Type*} {D : Digraph V}
    [DecidableEq (DagPath D)] [DecidableEq C] {A B : Finset (Cmd (DagPath D) C)}
    (hA : IsEquivInvariantCmdFinset D A) (hB : IsEquivInvariantCmdFinset D B) :
    IsEquivInvariantCmdFinset D (A ∪ B) := fun _ _ h heq ↦
  (Finset.mem_union.mp h).elim (fun h1 ↦ Finset.mem_union_left B (hA h1 heq))
    (fun h2 ↦ Finset.mem_union_right A (hB h2 heq))

theorem isEquivInvariantCmdFinset_biUnion {V C ι : Type*} {D : Digraph V}
    [DecidableEq (DagPath D)] [DecidableEq C] (s : Finset ι) {A : ι → Finset (Cmd (DagPath D) C)}
    (hA : ∀ i ∈ s, IsEquivInvariantCmdFinset D (A i)) :
    IsEquivInvariantCmdFinset D (s.biUnion A) := fun _ _ h heq ↦
  let ⟨i, hi, hσi⟩ := Finset.mem_biUnion.mp h
  Finset.mem_biUnion.mpr ⟨i, hi, hA i hi hσi heq⟩

/-- The `≃`-equivalence class of commands in `A` whose nodes end at the same vertex as `q`. -/
noncomputable def equivClassFinset {V C : Type*} {D : Digraph V} (A : Finset (Cmd (DagPath D) C))
    (q : DagPath D) : Finset (Cmd (DagPath D) C) := by
  classical exact A.filter (fun ξ ↦ endEquiv ξ.node q)

@[simp] theorem mem_equivClassFinset_iff {V C : Type*} {D : Digraph V}
    {A : Finset (Cmd (DagPath D) C)} {q : DagPath D} {ξ : Cmd (DagPath D) C} :
    ξ ∈ equivClassFinset A q ↔ ξ ∈ A ∧ endEquiv ξ.node q := by
  classical simp [equivClassFinset]

theorem isEquivInvariantCmdFinset_equivClassFinset {V C : Type*} {D : Digraph V}
    {A : Finset (Cmd (DagPath D) C)} (hA : IsEquivInvariantCmdFinset D A) (q : DagPath D) :
    IsEquivInvariantCmdFinset D (equivClassFinset A q) := fun _ _ h heq ↦
  let ⟨hσA, hσq⟩ := mem_equivClassFinset_iff.mp h
  mem_equivClassFinset_iff.mpr ⟨hA hσA heq, endEquiv_trans (endEquiv_symm heq) hσq⟩

/-- Executing an `≃`-invariant command set on an `≃`-invariant filesystem produces an
`≃`-invariant filesystem. -/
theorem isEquivInvariantFS_of_execSet {V C : Type*} {D : Digraph V}
    [DecidableEq (DagPath D)] [DecidableEq C] {A : Finset (Cmd (DagPath D) C)}
    {Φ Ψ : Filesystem (DagPath D) C} (hΦ : IsEquivInvariantFS D Φ)
    (hA : IsEquivInvariantCmdFinset D A) (hexec : execSet A Φ = some Ψ) :
    IsEquivInvariantFS D Ψ := by
  intro p₁ p₂ heq
  by_cases hmem : ∃ σ ∈ A, σ.node = p₁
  · obtain ⟨σ, hσ, rfl⟩ := hmem
    exact (val_eq_output_of_execSet_eq_some hexec hσ).trans
      (val_eq_output_of_execSet_eq_some hexec (hA hσ heq)).symm
  · push Not at hmem
    have hmem₂ : ∀ σ ∈ A, σ.node ≠ p₂ := fun σ hσ hp₂ ↦
      hmem ⟨p₁, σ.input, σ.output⟩ (hA hσ (hp₂ ▸ endEquiv_symm heq)) rfl
    exact (val_eq_of_execSet_eq_some_of_forall_node_ne hexec hmem).trans
      ((hΦ heq).trans (val_eq_of_execSet_eq_some_of_forall_node_ne hexec hmem₂).symm)

/-- The state-based update detector between two `≃`-invariant filesystems is `≃`-invariant. -/
theorem isEquivInvariantCmdFinset_updateDetector {V C : Type*} {D : Digraph V}
    {Φ Ψ : Filesystem (DagPath D) C} (hΦ : IsEquivInvariantFS D Φ) (hΨ : IsEquivInvariantFS D Ψ)
    (hfin : {p : DagPath D | Φ p ≠ Ψ p}.Finite) :
    IsEquivInvariantCmdFinset D (updateDetector Φ Ψ hfin) := by
  intro σ p hσ heq; rcases mem_updateDetector_iff.mp hσ with ⟨hin, hout, hne⟩
  exact mem_updateDetector_iff.mpr ⟨hin.trans (hΦ heq), hout.trans (hΨ heq),
    by rwa [← hΦ heq, ← hΨ heq]⟩

/-- A `≃`-invariant merger of `A` is a maximal canonical `≃`-invariant subset of `⋃ᵢ Aᵢ`. -/
def IsDagMerger {V C ι : Type*} {D : Digraph V} [DecidableEq (DagPath D)] [DecidableEq C]
    [Fintype ι] (A : ι → Finset (Cmd (DagPath D) C)) (M : Finset (Cmd (DagPath D) C)) : Prop :=
  M ⊆ Finset.univ.biUnion A ∧ IsCanonicalSet M ∧ IsEquivInvariantCmdFinset D M ∧
    ∀ M' : Finset (Cmd (DagPath D) C), M' ⊆ Finset.univ.biUnion A → IsCanonicalSet M' →
      IsEquivInvariantCmdFinset D M' → M ⊆ M' → M' = M

theorem isDagMerger_iff {V C ι : Type*} {D : Digraph V} [DecidableEq (DagPath D)] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd (DagPath D) C)} {M : Finset (Cmd (DagPath D) C)} :
    IsDagMerger A M ↔ M ⊆ Finset.univ.biUnion A ∧ IsCanonicalSet M ∧
      IsEquivInvariantCmdFinset D M ∧ ∀ M' : Finset (Cmd (DagPath D) C),
        M' ⊆ Finset.univ.biUnion A → IsCanonicalSet M' → IsEquivInvariantCmdFinset D M' →
        M ⊆ M' → M' = M := Iff.rfl

private lemma exists_maximal_isEquivInvariant_isConflictFree_superset {V C : Type*} {D : Digraph V}
    (U C₀ : Finset (Cmd (DagPath D) C)) (hsub : C₀ ⊆ U) (hcf : IsConflictFree C₀)
    (hinv : IsEquivInvariantCmdFinset D C₀) :
    ∃ M : Finset (Cmd (DagPath D) C), C₀ ⊆ M ∧ M ⊆ U ∧ IsConflictFree M ∧
      IsEquivInvariantCmdFinset D M ∧ ∀ M' : Finset (Cmd (DagPath D) C),
        M' ⊆ U → IsConflictFree M' → IsEquivInvariantCmdFinset D M' → M ⊆ M' → M' = M := by
  classical
  let S := U.powerset.filter (fun M ↦ C₀ ⊆ M ∧ IsConflictFree M ∧ IsEquivInvariantCmdFinset D M)
  have hC₀ : C₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, Finset.Subset.rfl, hcf, hinv⟩
  obtain ⟨M, hMS, hmax⟩ := S.exists_max_image Finset.card ⟨C₀, hC₀⟩
  rcases Finset.mem_filter.mp hMS with ⟨hMU, hC₀M, hMcf, hMinv⟩
  refine ⟨M, hC₀M, Finset.mem_powerset.mp hMU, hMcf, hMinv, fun M' hM'U hM'cf hM'inv hMM' ↦ ?_⟩
  exact (Finset.eq_of_subset_of_card_le hMM' (hmax M' (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hM'U, hC₀M.trans hMM', hM'cf, hM'inv⟩))).symm

private lemma equivClass_no_conflict_of_below {V C : Type*} {D : Digraph V}
    {M Aj : Finset (Cmd (DagPath D) C)} (hAj : IsCanonicalSet Aj)
    (hAjInv : IsEquivInvariantCmdFinset D Aj) (hMcf : IsConflictFree M)
    (hMinv : IsEquivInvariantCmdFinset D M) {τ τ' : Cmd (DagPath D) C} (hτM : τ ∈ M)
    (hτ'Aj : τ' ∈ Aj) (hno : ∀ μ ∈ M, μ.node ≠ τ'.node) (hτ'dir : τ'.output = .dir)
    (hτnemp : τ.output ≠ .empty) (hanc : IsProperAncestor τ'.node τ.node) :
    ∀ μ ∈ M, ∀ ξ ∈ equivClassFinset Aj τ'.node, ¬ InConflict μ ξ := by
  intro μ hμ ξ hξ hconf
  rcases mem_equivClassFinset_iff.mp hξ with ⟨hξAj, hξeq⟩
  have hξout : ξ.output = .dir := by
    have heq := (isCanonicalSet_iff.mp hAj).2.1 hξAj (hAjInv hτ'Aj (endEquiv_symm hξeq)) rfl
    exact (congrArg Cmd.output heq).trans hτ'dir
  rcases inConflict_iff.mp hconf with ⟨_, hnode⟩ | ⟨hμξ, hμo, _⟩ | ⟨_, hξndir, _⟩
  · exact hno ⟨τ'.node, μ.input, μ.output⟩ (hMinv hμ (hnode.symm ▸ hξeq)) rfl
  · obtain ⟨τ₁, hτ₁eq, hξτ₁⟩ :=
      DagPath.exists_descendant_of_endEquiv_of_isProperAncestor hanc (endEquiv_symm hξeq)
    exact (isConflictFree_iff.mp hMcf) hμ (hMinv hτM hτ₁eq)
      (inConflict_iff.mpr (Or.inr (Or.inl ⟨isProperAncestor_trans hμξ hξτ₁, hμo, hτnemp⟩)))
  · exact hξndir hξout

private lemma equivClass_no_conflict_of_above {V C : Type*} {D : Digraph V}
    {M Ai : Finset (Cmd (DagPath D) C)} (hAi : IsCanonicalSet Ai)
    (hAiInv : IsEquivInvariantCmdFinset D Ai) (hMcf : IsConflictFree M)
    (hMinv : IsEquivInvariantCmdFinset D M) {σ τ' : Cmd (DagPath D) C} (hσM : σ ∈ M)
    (hτ'Ai : τ' ∈ Ai) (hno : ∀ μ ∈ M, μ.node ≠ τ'.node) (hτ'emp : τ'.output = .empty)
    (hσndir : σ.output ≠ .dir) (hσp : IsProperAncestor σ.node τ'.node) :
    ∀ μ ∈ M, ∀ ξ ∈ equivClassFinset Ai τ'.node, ¬ InConflict μ ξ := by
  intro μ hμ ξ hξ hconf
  rcases mem_equivClassFinset_iff.mp hξ with ⟨hξAi, hξeq⟩
  have hξout : ξ.output = .empty := by
    have heq := (isCanonicalSet_iff.mp hAi).2.1 hξAi (hAiInv hτ'Ai (endEquiv_symm hξeq)) rfl
    exact (congrArg Cmd.output heq).trans hτ'emp
  rcases inConflict_iff.mp hconf with ⟨_, hnode⟩ | ⟨_, _, hξne⟩ | ⟨hξμ, _, hμne⟩
  · exact hno ⟨τ'.node, μ.input, μ.output⟩ (hMinv hμ (hnode.symm ▸ hξeq)) rfl
  · exact hξne hξout
  · obtain ⟨μ₁, hμ₁eq, hτ'μ₁⟩ :=
      DagPath.exists_descendant_of_endEquiv_of_isProperAncestor hξμ hξeq
    exact (isConflictFree_iff.mp hMcf) hσM (hMinv hμ hμ₁eq)
      (inConflict_iff.mpr (Or.inr (Or.inl ⟨isProperAncestor_trans hσp hτ'μ₁, hσndir, hμne⟩)))

private lemma exists_mem_inConflict_equivClass {V C : Type*} {D : Digraph V}
    {U M A : Finset (Cmd (DagPath D) C)}
    (hAU : A ⊆ U) (hAcan : IsCanonicalSet A) (hAinv : IsEquivInvariantCmdFinset D A)
    (hMU : M ⊆ U) (hMcf : IsConflictFree M) (hMinv : IsEquivInvariantCmdFinset D M)
    (hMmax : ∀ M' : Finset (Cmd (DagPath D) C), M' ⊆ U → IsConflictFree M' →
      IsEquivInvariantCmdFinset D M' → M ⊆ M' → M' = M)
    {τ' : Cmd (DagPath D) C} (hτ'A : τ' ∈ A) (hno : ∀ μ ∈ M, μ.node ≠ τ'.node) :
    ∃ μ ∈ M, ∃ ξ ∈ equivClassFinset A τ'.node, InConflict μ ξ := by
  classical
  let cls := equivClassFinset A τ'.node
  have hclsU : cls ⊆ U := fun x hx ↦ hAU (mem_equivClassFinset_iff.mp hx).1
  have hclscf : IsConflictFree cls := isConflictFree_iff.mpr fun _ _ ha hb ↦
    (isConflictFree_iff.mp (isConflictFree_of_isCanonicalSet hAcan))
      (mem_equivClassFinset_iff.mp ha).1 (mem_equivClassFinset_iff.mp hb).1
  have hnot_cf : ¬ IsConflictFree (M ∪ cls) := fun hcf' ↦ by
    have heq := hMmax (M ∪ cls) (Finset.union_subset hMU hclsU) hcf'
      (isEquivInvariantCmdFinset_union hMinv (isEquivInvariantCmdFinset_equivClassFinset hAinv _))
      Finset.subset_union_left
    exact hno τ' (heq ▸ Finset.mem_union_right M
      (mem_equivClassFinset_iff.mpr ⟨hτ'A, endEquiv_refl _⟩)) rfl
  rw [isConflictFree_iff] at hnot_cf; push Not at hnot_cf
  obtain ⟨a, b, ha, hb, hconf⟩ := hnot_cf
  rcases Finset.mem_union.mp ha with haM | haC <;> rcases Finset.mem_union.mp hb with hbM | hbC
  · exact absurd hconf ((isConflictFree_iff.mp hMcf) haM hbM)
  · exact ⟨a, haM, b, hbC, hconf⟩
  · exact ⟨b, hbM, a, haC, inConflict_symm.mp hconf⟩
  · exact absurd hconf ((isConflictFree_iff.mp hclscf) haC hbC)

private lemma isCanonicalSet_of_maximal_isEquivInvariant_isConflictFree {V C ι : Type*}
    {D : Digraph V} [DecidableEq (DagPath D)] [DecidableEq C] [Fintype ι]
    {A : ι → Finset (Cmd (DagPath D) C)} (hjr : AreJointlyRefluent A)
    (hAinv : ∀ i, IsEquivInvariantCmdFinset D (A i))
    {M : Finset (Cmd (DagPath D) C)} (hMU : M ⊆ Finset.univ.biUnion A)
    (hMcf : IsConflictFree M) (hMinv : IsEquivInvariantCmdFinset D M)
    (hMmax : ∀ M' : Finset (Cmd (DagPath D) C), M' ⊆ Finset.univ.biUnion A →
      IsConflictFree M' → IsEquivInvariantCmdFinset D M' → M ⊆ M' → M' = M) :
    IsCanonicalSet M := by
  classical
  have hcan : ∀ i, IsCanonicalSet (A i) := (areJointlyRefluent_iff.mp hjr).1
  obtain ⟨Φ, hΦ⟩ := (areJointlyRefluent_iff.mp hjr).2
  have hΦ_node : ∀ {i : ι} {ξ : Cmd (DagPath D) C}, ξ ∈ A i → Φ ξ.node = ξ.input := fun hξ ↦
    (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan _)).mp (hΦ _)) _ hξ).1
  have hnot_conf : ∀ {σ τ : Cmd (DagPath D) C}, σ ∈ M → τ ∈ M →
      IsProperAncestor σ.node τ.node → σ.output = .dir ∨ τ.output = .empty := by
    intro σ τ hσ hτ hanc; by_contra hboth; push Not at hboth
    exact (isConflictFree_iff.mp hMcf) hσ hτ (inConflict_iff.mpr (Or.inr (Or.inl ⟨hanc, hboth⟩)))
  refine isCanonicalSet_iff_parent_connected.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro σ hσ; obtain ⟨i, _, hσi⟩ := Finset.mem_biUnion.mp (hMU hσ)
    exact (isCanonicalSet_iff.mp (hcan i)).1 σ hσi
  · intro σ τ hσ hτ hnode; by_contra hne
    exact (isConflictFree_iff.mp hMcf) hσ hτ (inConflict_iff.mpr (Or.inl ⟨hne, hnode⟩))
  · intro σ τ p hσ hτ hanc hp; by_contra hno; push Not at hno
    rcases isAncestor_iff_isProperAncestor_or_eq.mp
        (isAncestor_parent_of_isProperAncestor hanc hp) with hσp | rfl
    · obtain ⟨i, _, hσi⟩ := Finset.mem_biUnion.mp (hMU hσ)
      obtain ⟨j, _, hτj⟩ := Finset.mem_biUnion.mp (hMU hτ)
      have hΦσ := hΦ_node hσi; have hΦτ := hΦ_node hτj
      rcases hnot_conf hσ hτ hanc with hσdir | hτemp
      · have hσnull : ¬ σ.IsNull := (isCanonicalSet_iff.mp (hcan i)).1 σ hσi
        have hσndir : σ.input ≠ .dir := fun h ↦ hσnull ((Cmd.isNull_iff σ).mpr (h.trans hσdir.symm))
        have hΦp : Φ p = .empty := Φ.descendant_eq_empty_of_ne_dir hσp (hΦσ ▸ hσndir)
        have hτin : τ.input = .empty :=
          hΦτ.symm.trans (Φ.descendant_eq_empty_of_ne_dir hanc (hΦσ ▸ hσndir))
        have hτne : τ.output ≠ .empty := fun h ↦
          (isCanonicalSet_iff.mp (hcan j)).1 τ hτj ((Cmd.isNull_iff τ).mpr (hτin.trans h.symm))
        have hτc : τ.IsConstructor := (Cmd.isConstructor_iff τ).mpr <| by
          rw [hτin, NodeVal.tp_empty, NodeVal.empty_lt_tp_iff]; exact hτne
        obtain ⟨τ', hτ'j, hτ'p⟩ : ∃ τ' ∈ A j, τ'.node = p := by
          by_contra hnoAj; push Not at hnoAj
          have hdir := (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan j)).mp (hΦ j))
            τ hτj).2.2 hτc p (isProperAncestor_of_parent_eq_some hp) hnoAj
          rw [hΦp] at hdir; cases hdir
        have hτ'dir : τ'.output = .dir := by
          rcases isConstructorPair_or_isDestructorPair_of_parent_of_isCanonicalSet
              (hcan j) hτ'j hτj (hτ'p ▸ hp) with hcp | hdp
          · exact (isConstructorPair_iff.mp hcp).2.2.1
          · exact absurd ⟨hτc, (isDestructor_and_isDestructor_of_isDestructorPair hdp).1⟩
              (Cmd.not_isConstructor_and_isDestructor τ)
        obtain ⟨μ, hμ, ξ, hξ, hconf⟩ := exists_mem_inConflict_equivClass
          (fun _ hx ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩) (hcan j) (hAinv j)
          hMU hMcf hMinv hMmax hτ'j (hτ'p ▸ hno)
        exact equivClass_no_conflict_of_below (hcan j) (hAinv j) hMcf hMinv hτ hτ'j
          (hτ'p ▸ hno) hτ'dir hτne (isProperAncestor_of_parent_eq_some (hτ'p ▸ hp)) μ hμ ξ hξ hconf
      · have hτnemp : τ.input ≠ .empty := fun h ↦
          (isCanonicalSet_iff.mp (hcan j)).1 τ hτj ((Cmd.isNull_iff τ).mpr (h.trans hτemp.symm))
        have hΦp : Φ p = .dir :=
          Φ.ancestor_eq_dir_of_ne_empty (isProperAncestor_of_parent_eq_some hp) (hΦτ ▸ hτnemp)
        have hσin : σ.input = .dir :=
          hΦσ.symm.trans (Φ.ancestor_eq_dir_of_ne_empty hanc (hΦτ ▸ hτnemp))
        have hσndir : σ.output ≠ .dir := fun h ↦
          (isCanonicalSet_iff.mp (hcan i)).1 σ hσi ((Cmd.isNull_iff σ).mpr (hσin.trans h.symm))
        have hσd : σ.IsDestructor := (Cmd.isDestructor_iff σ).mpr <| by
          rw [hσin, NodeVal.tp_dir, NodeVal.tp_lt_dir_iff]; exact hσndir
        obtain ⟨τ', hτ'i, hτ'p⟩ : ∃ τ' ∈ A i, τ'.node = p := by
          by_contra hnoAi; push Not at hnoAi
          have hemp := (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan i)).mp (hΦ i))
            σ hσi).2.1 hσd p hσp hnoAi
          rw [hΦp] at hemp; cases hemp
        have hτ'emp : τ'.output = .empty := by
          have hcmp := comparable_iff.mpr (Or.inl (isAncestor_of_isProperAncestor (hτ'p ▸ hσp)))
          have hne := (isProperAncestor_iff_isAncestor_and_ne.mp (hτ'p ▸ hσp)).2
          rcases execChain_iff.mp
              (isExecConnected_iff.mp (isCanonicalSet_iff.mp (hcan i)).2.2 hσi hτ'i hne hcmp)
              with hpath | hpath
          · rcases (execPath_cases hpath).2.2 with ⟨hσc, _⟩ | ⟨_, _, _, _, hrev⟩
            · exact absurd ⟨hσc, hσd⟩ (Cmd.not_isConstructor_and_isDestructor σ)
            · exact absurd (hτ'p ▸ hσp) (isProperAncestor_asymm hrev)
          · rcases (execPath_cases hpath).2.2 with ⟨_, _, _, _, hrev⟩ | ⟨_, _, hτ'o, _, _⟩
            · exact absurd (hτ'p ▸ hσp) (isProperAncestor_asymm hrev)
            · exact hτ'o
        obtain ⟨μ, hμ, ξ, hξ, hconf⟩ := exists_mem_inConflict_equivClass
          (fun _ hx ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩) (hcan i) (hAinv i)
          hMU hMcf hMinv hMmax hτ'i (hτ'p ▸ hno)
        exact equivClass_no_conflict_of_above (hcan i) (hAinv i) hMcf hMinv hσ hτ'i
          (hτ'p ▸ hno) hτ'emp hσndir (hτ'p ▸ hσp) μ hμ ξ hξ hconf
    · exact hno σ hσ rfl
  · intro σ τ hσ hτ hp
    obtain ⟨i, _, hσi⟩ := Finset.mem_biUnion.mp (hMU hσ)
    obtain ⟨j, _, hτj⟩ := Finset.mem_biUnion.mp (hMU hτ)
    have hΦσ := hΦ_node hσi; have hΦτ := hΦ_node hτj
    have hanc := isProperAncestor_of_parent_eq_some hp
    rcases hnot_conf hσ hτ hanc with hσdir | hτemp
    · have hσndir : σ.input ≠ .dir := fun h ↦
        (isCanonicalSet_iff.mp (hcan i)).1 σ hσi ((Cmd.isNull_iff σ).mpr (h.trans hσdir.symm))
      have hτin : τ.input = .empty :=
        hΦτ.symm.trans (Φ.descendant_eq_empty_of_ne_dir hanc (hΦσ ▸ hσndir))
      have hτne : τ.output ≠ .empty := fun h ↦
        (isCanonicalSet_iff.mp (hcan j)).1 τ hτj ((Cmd.isNull_iff τ).mpr (hτin.trans h.symm))
      exact Or.inl (execOrder_iff.mpr (Or.inr
        (isConstructorPair_iff.mpr ⟨hp, hσndir, hσdir, hτin, hτne⟩)))
    · have hτnemp : τ.input ≠ .empty := fun h ↦
        (isCanonicalSet_iff.mp (hcan j)).1 τ hτj ((Cmd.isNull_iff τ).mpr (h.trans hτemp.symm))
      have hσin : σ.input = .dir :=
        hΦσ.symm.trans (Φ.ancestor_eq_dir_of_ne_empty hanc (hΦτ ▸ hτnemp))
      have hσndir : σ.output ≠ .dir := fun h ↦
        (isCanonicalSet_iff.mp (hcan i)).1 σ hσi ((Cmd.isNull_iff σ).mpr (hσin.trans h.symm))
      exact Or.inr (execOrder_iff.mpr (Or.inl
        (isDestructorPair_iff.mpr ⟨hp, hτnemp, hτemp, hσin, hσndir⟩)))

/-- A `≃`-invariant subset `M ⊆ ⋃ᵢ Aᵢ` is a DAG merger iff it is maximal conflict-free among
`≃`-invariant subsets of `⋃ᵢ Aᵢ`. -/
theorem isDagMerger_iff_maximal_isConflictFree {V C ι : Type*} {D : Digraph V}
    [DecidableEq (DagPath D)] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd (DagPath D) C)}
    (hjr : AreJointlyRefluent A) (hAinv : ∀ i, IsEquivInvariantCmdFinset D (A i))
    {M : Finset (Cmd (DagPath D) C)} (hMU : M ⊆ Finset.univ.biUnion A)
    (hMinv : IsEquivInvariantCmdFinset D M) :
    IsDagMerger A M ↔ IsConflictFree M ∧ ∀ M' : Finset (Cmd (DagPath D) C),
      M' ⊆ Finset.univ.biUnion A → IsConflictFree M' → IsEquivInvariantCmdFinset D M' →
        M ⊆ M' → M' = M := by
  constructor
  · intro hM; rcases isDagMerger_iff.mp hM with ⟨_, hMcan, _, hMmax⟩
    refine ⟨isConflictFree_of_isCanonicalSet hMcan, fun M' hM'U hM'cf hM'inv hMM' ↦ ?_⟩
    obtain ⟨M'', hM'M'', hM''U, hM''cf, hM''inv, hM''max⟩ :=
      exists_maximal_isEquivInvariant_isConflictFree_superset (Finset.univ.biUnion A) M' hM'U
        hM'cf hM'inv
    have hM''can := isCanonicalSet_of_maximal_isEquivInvariant_isConflictFree hjr hAinv hM''U
      hM''cf hM''inv hM''max
    exact Finset.Subset.antisymm (hMmax M'' hM''U hM''can hM''inv (hMM'.trans hM'M'') ▸ hM'M'') hMM'
  · rintro ⟨hMcf, hMmax⟩
    exact isDagMerger_iff.mpr ⟨hMU,
      isCanonicalSet_of_maximal_isEquivInvariant_isConflictFree hjr hAinv hMU hMcf hMinv hMmax,
      hMinv, fun M' hM'U hM'can hM'inv hMM' ↦
        hMmax M' hM'U (isConflictFree_of_isCanonicalSet hM'can) hM'inv hMM'⟩

/-- Any canonical `≃`-invariant subset `C₀ ⊆ ⋃ᵢ Aᵢ` extends to a `≃`-invariant merger. -/
theorem exists_isDagMerger_superset {V C ι : Type*} {D : Digraph V} [DecidableEq (DagPath D)]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd (DagPath D) C)}
    (hjr : AreJointlyRefluent A) (hAinv : ∀ i, IsEquivInvariantCmdFinset D (A i))
    {C₀ : Finset (Cmd (DagPath D) C)} (hsub : C₀ ⊆ Finset.univ.biUnion A)
    (hcan : IsCanonicalSet C₀) (hinv : IsEquivInvariantCmdFinset D C₀) :
    ∃ M : Finset (Cmd (DagPath D) C), C₀ ⊆ M ∧ IsDagMerger A M := by
  obtain ⟨M, hC₀M, hMU, hMcf, hMinv, hMmax⟩ :=
    exists_maximal_isEquivInvariant_isConflictFree_superset (Finset.univ.biUnion A) C₀ hsub
      (isConflictFree_of_isCanonicalSet hcan) hinv
  exact ⟨M, hC₀M, (isDagMerger_iff_maximal_isConflictFree hjr hAinv hMU hMinv).mpr ⟨hMcf, hMmax⟩⟩

/-- Every jointly refluent family of `≃`-invariant canonical command sets admits a DAG merger. -/
theorem exists_isDagMerger {V C ι : Type*} {D : Digraph V} [DecidableEq (DagPath D)]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd (DagPath D) C)}
    (hjr : AreJointlyRefluent A) (hAinv : ∀ i, IsEquivInvariantCmdFinset D (A i)) :
    ∃ M : Finset (Cmd (DagPath D) C), IsDagMerger A M := by
  obtain ⟨M, _, hM⟩ := exists_isDagMerger_superset hjr hAinv (Finset.empty_subset _)
    isCanonicalSet_empty (isEquivInvariantCmdFinset_empty D)
  exact ⟨M, hM⟩

private lemma not_isProperAncestor_and_notMem_of_isDagMerger {V C ι : Type*} {D : Digraph V}
    [DecidableEq (DagPath D)] [DecidableEq C] [Fintype ι]
    {A : ι → Finset (Cmd (DagPath D) C)} {M : Finset (Cmd (DagPath D) C)}
    {Φ : Filesystem (DagPath D) C} (hcan : ∀ i, IsCanonicalSet (A i))
    (hAinv : ∀ i, IsEquivInvariantCmdFinset D (A i)) (hM : IsDagMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) {σ τ' : Cmd (DagPath D) C} {i : ι}
    (hσM : σ ∈ M) (hσi : σ ∈ A i) (hτ'i : τ' ∈ A i) :
    (σ.IsDestructor → IsProperAncestor σ.node τ'.node → (∀ μ ∈ M, μ.node ≠ τ'.node) → False) ∧
    (σ.IsConstructor → IsProperAncestor τ'.node σ.node → (∀ μ ∈ M, μ.node ≠ τ'.node) → False) := by
  have hjr : AreJointlyRefluent A := areJointlyRefluent_iff.mpr ⟨hcan, Φ, happ⟩
  rcases isDagMerger_iff.mp hM with ⟨hMU, _, hMinv, _⟩
  obtain ⟨hMcf, hMmax⟩ := (isDagMerger_iff_maximal_isConflictFree hjr hAinv hMU hMinv).mp hM
  have hAiU : A i ⊆ Finset.univ.biUnion A := fun _ hx ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  refine ⟨fun hσd hστ' hno ↦ ?_, fun hσc hτ'σ hno ↦ ?_⟩
  · have hσ_ndir : σ.output ≠ .dir := fun h ↦
      ne_of_lt (lt_of_lt_of_le ((Cmd.isDestructor_iff σ).mp hσd) (ValType.le_dir _))
        (congrArg NodeVal.tp h)
    have hτ'o : τ'.output = .empty := by
      by_contra hne
      exact (isConflictFree_iff.mp (isConflictFree_of_isCanonicalSet (hcan i))) hσi hτ'i
        (inConflict_iff.mpr (Or.inr (Or.inl ⟨hστ', hσ_ndir, hne⟩)))
    obtain ⟨μ, hμ, ξ, hξ, hconf⟩ :=
      exists_mem_inConflict_equivClass hAiU (hcan i) (hAinv i) hMU hMcf hMinv hMmax hτ'i hno
    exact equivClass_no_conflict_of_above (hcan i) (hAinv i) hMcf hMinv hσM hτ'i hno
      hτ'o hσ_ndir hστ' μ hμ ξ hξ hconf
  · have hσ_nemp : σ.output ≠ .empty := fun h ↦
      ne_of_gt (lt_of_le_of_lt (ValType.empty_le _) ((Cmd.isConstructor_iff σ).mp hσc))
        (congrArg NodeVal.tp h)
    have hτ'd : τ'.output = .dir := by
      by_contra hne
      exact (isConflictFree_iff.mp (isConflictFree_of_isCanonicalSet (hcan i))) hτ'i hσi
        (inConflict_iff.mpr (Or.inr (Or.inl ⟨hτ'σ, hne, hσ_nemp⟩)))
    obtain ⟨μ, hμ, ξ, hξ, hconf⟩ :=
      exists_mem_inConflict_equivClass hAiU (hcan i) (hAinv i) hMU hMcf hMinv hMmax hτ'i hno
    exact equivClass_no_conflict_of_below (hcan i) (hAinv i) hMcf hMinv hσM hτ'i hno
      hτ'd hσ_nemp hτ'σ μ hμ ξ hξ hconf

/-- Any `≃`-invariant DAG merger `M` of canonical `≃`-invariant sets `Aᵢ` applicable to `Φ` is
itself applicable to `Φ`. -/
theorem setApplicable_of_isDagMerger {V C ι : Type*} {D : Digraph V} [DecidableEq (DagPath D)]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd (DagPath D) C)}
    {M : Finset (Cmd (DagPath D) C)} {Φ : Filesystem (DagPath D) C}
    (hcan : ∀ i, IsCanonicalSet (A i)) (hAinv : ∀ i, IsEquivInvariantCmdFinset D (A i))
    (hM : IsDagMerger A M) (happ : ∀ i, SetApplicable (A i) Φ) : SetApplicable M Φ := by
  classical
  rcases isDagMerger_iff.mp hM with ⟨hMU, hMcan, _, _⟩
  refine (setApplicable_iff_claim1Cond hMcan).mpr (claim1Cond_iff.mpr fun σ hσM ↦ ?_)
  obtain ⟨i, _, hσi⟩ := Finset.mem_biUnion.mp (hMU hσM)
  rcases claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan i)).mp (happ i)) σ hσi
    with ⟨hin, hdest, hcons⟩
  refine ⟨hin, fun hσd n' hστ' hnoM ↦ ?_, fun hσc n' hn'σ hnoM ↦ ?_⟩
  · by_cases hAi : ∃ τ' ∈ A i, τ'.node = n'
    · obtain ⟨τ', hτ'i, rfl⟩ := hAi
      exact absurd hnoM ((not_isProperAncestor_and_notMem_of_isDagMerger
        hcan hAinv hM happ hσM hσi hτ'i).1 hσd hστ')
    · push Not at hAi; exact hdest hσd n' hστ' hAi
  · by_cases hAi : ∃ τ' ∈ A i, τ'.node = n'
    · obtain ⟨τ', hτ'i, rfl⟩ := hAi
      exact absurd hnoM ((not_isProperAncestor_and_notMem_of_isDagMerger
        hcan hAinv hM happ hσM hσi hτ'i).2 hσc hn'σ)
    · push Not at hAi; exact hcons hσc n' hn'σ hAi

/-- Executing a `≃`-invariant DAG merger `M` on `Φ` always succeeds (`isSome = true`). -/
theorem isSome_execSet_of_isDagMerger {V C ι : Type*} {D : Digraph V} [DecidableEq (DagPath D)]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd (DagPath D) C)}
    {M : Finset (Cmd (DagPath D) C)} {Φ : Filesystem (DagPath D) C}
    (hcan : ∀ i, IsCanonicalSet (A i)) (hAinv : ∀ i, IsEquivInvariantCmdFinset D (A i))
    (hM : IsDagMerger A M) (happ : ∀ i, SetApplicable (A i) Φ) :
    (execSet M Φ).isSome = true :=
  isSome_execSet_iff_setApplicable.mpr (setApplicable_of_isDagMerger hcan hAinv hM happ)

/-- Operational characterization of synchronization via a `≃`-invariant DAG merger `M`:
`M ∩ Aᵢ` is an initial segment of `Aᵢ` and `M`, the merged state `Ψ` is `≃`-invariant, each
replica `Φᵢ` reaches `Ψ` via `(Aᵢ \ M)⁻¹` followed by `M \ Aᵢ`, and the `≃`-equivalence class in
`Aᵢ` of every rolled-back command `σ ∈ Aᵢ \ M` cannot be applied to `Ψ`. -/
theorem operational_sync_dag {V C ι : Type*} {D : Digraph V} [DecidableEq (DagPath D)]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd (DagPath D) C)}
    {M : Finset (Cmd (DagPath D) C)} {Φ : Filesystem (DagPath D) C}
    {Φi : ι → Filesystem (DagPath D) C} (hΦ : IsEquivInvariantFS D Φ)
    (hcan : ∀ i, IsCanonicalSet (A i)) (hAinv : ∀ i, IsEquivInvariantCmdFinset D (A i))
    (hM : IsDagMerger A M) (hexec : ∀ i, execSet (A i) Φ = some (Φi i)) :
    ∃ Ψ : Filesystem (DagPath D) C, execSet M Φ = some Ψ ∧ IsEquivInvariantFS D Ψ ∧
      (∀ i, IsInitialSegment (M ∩ A i) (A i) ∧ IsInitialSegment (M ∩ A i) M ∧
        ((execSet ((A i \ M).image Cmd.inv) (Φi i)).bind (execSet (M \ A i))) = some Ψ ∧
        ∀ σ ∈ A i \ M, ¬ SetApplicable (equivClassFinset (A i) σ.node) Ψ) := by
  have happ : ∀ i, SetApplicable (A i) Φ := fun i ↦
    isSome_execSet_iff_setApplicable.mp (Option.isSome_iff_exists.mpr ⟨Φi i, hexec i⟩)
  have hMapp := setApplicable_of_isDagMerger hcan hAinv hM happ
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (isSome_execSet_iff_setApplicable.mpr hMapp)
  rcases isDagMerger_iff.mp hM with ⟨hMU, hMcan, hMinv, _⟩
  have hjr : AreJointlyRefluent A := areJointlyRefluent_iff.mpr ⟨hcan, Φ, happ⟩
  obtain ⟨hMcf, hMmax⟩ := (isDagMerger_iff_maximal_isConflictFree hjr hAinv hMU hMinv).mp hM
  refine ⟨Ψ, hΨ, isEquivInvariantFS_of_execSet hΦ hMinv hΨ, fun i ↦ ?_⟩
  have href : AreRefluent (A i) M := areRefluent_iff.mpr ⟨hcan i, hMcan, Φ, happ i, hMapp⟩
  have hbind : ((execSet ((A i \ M).image Cmd.inv) (Φi i)).bind (execSet (M \ A i))) = some Ψ := by
    have hAi := execSet_inter_sdiff_of_areRefluent href Φ
    rw [hexec i, Finset.inter_comm (A i) M] at hAi
    obtain ⟨Θ, hΘ, hdiff⟩ := Option.bind_eq_some_iff.mp hAi.symm
    rw [execSet_image_inv_of_execSet_eq_some hdiff, Option.bind_some]
    have hMdec := execSet_inter_sdiff_of_areRefluent (areRefluent_symm href) Φ
    rw [hΨ, hΘ, Option.bind_some] at hMdec; exact hMdec.symm
  refine ⟨Finset.inter_comm (A i) M ▸ isInitialSegment_inter_of_areRefluent href,
    isInitialSegment_inter_of_areRefluent (areRefluent_symm href), hbind, fun σ hσ hclsApp ↦ ?_⟩
  rcases Finset.mem_sdiff.mp hσ with ⟨hσi, hσnM⟩
  let cls := equivClassFinset (A i) σ.node
  obtain ⟨Θ, hΘ⟩ := Option.isSome_iff_exists.mp (isSome_execSet_iff_setApplicable.mpr hclsApp)
  rcases execSet_eq_some_iff.mp hΘ with ⟨hclsCan, _, hΘ_out, hΘ_fix⟩
  have hΨ_cls : ∀ ξ ∈ cls, Ψ ξ.node = ξ.input := fun ξ hξ ↦
    (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond hclsCan).mp hclsApp) ξ hξ).1
  have hclsU : cls ⊆ Finset.univ.biUnion A := fun x hx ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (mem_equivClassFinset_iff.mp hx).1⟩
  have hnot_cf : ¬ IsConflictFree (M ∪ cls) := fun hcf' ↦ by
    have heq := hMmax (M ∪ cls) (Finset.union_subset hMU hclsU) hcf'
      (isEquivInvariantCmdFinset_union hMinv
        (isEquivInvariantCmdFinset_equivClassFinset (hAinv i) _))
      Finset.subset_union_left
    exact hσnM (heq ▸ Finset.mem_union_right M
      (mem_equivClassFinset_iff.mpr ⟨hσi, endEquiv_refl _⟩))
  rw [isConflictFree_iff] at hnot_cf; push Not at hnot_cf
  obtain ⟨a, b, ha, hb, hconf⟩ := hnot_cf
  have hdisj : ∀ μ ∈ M, ∀ η ∈ cls, μ.node ≠ η.node := fun μ hμ η hη hnode ↦ by
    obtain ⟨j, _, hμj⟩ := Finset.mem_biUnion.mp (hMU hμ)
    have hΦμ := (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan j)).mp (happ j)) μ hμj).1
    have hΦη := (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan i)).mp (happ i)) η
      (mem_equivClassFinset_iff.mp hη).1).1
    have hΨμ := val_eq_output_of_execSet_eq_some hΨ hμ
    have hnull : μ.input = μ.output :=
      hΦμ.symm.trans ((congrArg Φ hnode).trans (hΦη.trans ((hΨ_cls η hη).symm.trans
        ((congrArg Ψ hnode.symm).trans hΨμ))))
    exact (isCanonicalSet_iff.mp hMcan).1 μ hμ ((Cmd.isNull_iff μ).mpr hnull)
  have hcross : ∀ μ ∈ M, ∀ ξ ∈ cls, ¬ InConflict μ ξ := fun μ hμ ξ hξ hc ↦ by
    have hnoμ : ∀ η ∈ cls, η.node ≠ μ.node := fun η hη hne ↦ hdisj μ hμ η hη hne.symm
    have hΘμ : Θ μ.node = μ.output :=
      (hΘ_fix μ.node hnoμ).trans (val_eq_output_of_execSet_eq_some hΨ hμ)
    rcases inConflict_iff.mp hc with ⟨_, hn⟩ | ⟨hanc, hμo, hξo⟩ | ⟨hanc, hξo, hμo⟩
    · exact hdisj μ hμ ξ hξ hn
    · exact hξo ((hΘ_out ξ hξ).symm.trans (Θ.descendant_eq_empty_of_ne_dir hanc (hΘμ ▸ hμo)))
    · exact hμo (hΘμ.symm.trans (Θ.descendant_eq_empty_of_ne_dir hanc ((hΘ_out ξ hξ) ▸ hξo)))
  rcases Finset.mem_union.mp ha with haM | haC <;> rcases Finset.mem_union.mp hb with hbM | hbC
  · exact (isConflictFree_iff.mp hMcf) haM hbM hconf
  · exact hcross a haM b hbC hconf
  · exact hcross b hbM a haC (inConflict_symm.mp hconf)
  · exact (isConflictFree_iff.mp (isConflictFree_of_isCanonicalSet hclsCan)) haC hbC hconf

/-- Asynchronous/offline synchronization commutes on `DagPath D` for any `≃`-invariant DAG merger
`Mstar` of `(A'_i, M)` containing `M`. -/
theorem async_sync_dag_of_isDagMerger {V C : Type*} {D : Digraph V} [DecidableEq (DagPath D)]
    [DecidableEq C] {A'_i M Mstar : Finset (Cmd (DagPath D) C)}
    {Φ Φ'_i Ψ : Filesystem (DagPath D) C} (hΦ : IsEquivInvariantFS D Φ)
    (hA'inv : IsEquivInvariantCmdFinset D A'_i) (hMinv : IsEquivInvariantCmdFinset D M)
    (hMstar : IsDagMerger (fun b : Bool ↦ cond b A'_i M) Mstar) (hsub : M ⊆ Mstar)
    (hA'exec : execSet A'_i Φ = some Φ'_i) (hMexec : execSet M Φ = some Ψ) :
    ∃ Ψstar : Filesystem (DagPath D) C, execSet Mstar Φ = some Ψstar ∧
      IsEquivInvariantFS D Ψstar ∧ IsEquivInvariantCmdFinset D Mstar ∧
      IsInitialSegment M Mstar ∧ IsCanonicalSet (Mstar \ M) ∧
      ((execSet ((A'_i \ Mstar).image Cmd.inv) Φ'_i).bind (execSet (Mstar \ A'_i))) =
        some Ψstar ∧ execSet (Mstar \ M) Ψ = some Ψstar ∧
      ∀ σ ∈ A'_i \ Mstar, ¬ SetApplicable (equivClassFinset A'_i σ.node) Ψstar := by
  have hcanB : ∀ b : Bool, IsCanonicalSet (cond b A'_i M) :=
    Bool.rec (execSet_eq_some_iff.mp hMexec).1 (execSet_eq_some_iff.mp hA'exec).1
  have happB : ∀ b : Bool, SetApplicable (cond b A'_i M) Φ :=
    Bool.rec (execSet_eq_some_iff.mp hMexec).2.1 (execSet_eq_some_iff.mp hA'exec).2.1
  have hinvB : ∀ b : Bool, IsEquivInvariantCmdFinset D (cond b A'_i M) := Bool.rec hMinv hA'inv
  have hexecB : ∀ b : Bool, execSet (cond b A'_i M) Φ = some (cond b Φ'_i Ψ) :=
    Bool.rec hMexec hA'exec
  obtain ⟨Ψstar, hΨstar, hΨinv, hsync⟩ :=
    operational_sync_dag hΦ hcanB hinvB hMstar hexecB
  rcases hsync false with ⟨_, hsegF, _, _⟩
  rcases hsync true with ⟨_, _, hbindT, hnoappT⟩
  have hseg : IsInitialSegment M Mstar := by
    change IsInitialSegment (Mstar ∩ M) Mstar at hsegF
    rwa [Finset.inter_eq_right.mpr hsub] at hsegF
  have hres : execSet (Mstar \ M) Ψ = some Ψstar := by
    have h := execSet_eq_bind_of_isInitialSegment hseg Φ
    rw [hΨstar, hMexec, Option.bind_some] at h; exact h.symm
  exact ⟨Ψstar, hΨstar, hΨinv, (isDagMerger_iff.mp hMstar).2.2.1, hseg,
    isCanonicalSet_sdiff_of_isInitialSegment hseg, hbindT, hres, hnoappT⟩

/-- Existence of a `≃`-invariant merger `Mstar ⊇ M` for an offline/asynchronous replica `A'_i`
satisfying the full commutation laws. -/
theorem async_sync_dag {V C : Type*} {D : Digraph V} [DecidableEq (DagPath D)] [DecidableEq C]
    {A'_i M : Finset (Cmd (DagPath D) C)} {Φ Φ'_i Ψ : Filesystem (DagPath D) C}
    (hΦ : IsEquivInvariantFS D Φ) (hA'inv : IsEquivInvariantCmdFinset D A'_i)
    (hMinv : IsEquivInvariantCmdFinset D M) (hA'exec : execSet A'_i Φ = some Φ'_i)
    (hMexec : execSet M Φ = some Ψ) :
    ∃ Mstar : Finset (Cmd (DagPath D) C), M ⊆ Mstar ∧
      IsDagMerger (fun b : Bool ↦ cond b A'_i M) Mstar ∧
      ∃ Ψstar : Filesystem (DagPath D) C, execSet Mstar Φ = some Ψstar ∧
        IsEquivInvariantFS D Ψstar ∧ IsInitialSegment M Mstar ∧
        ((execSet ((A'_i \ Mstar).image Cmd.inv) Φ'_i).bind (execSet (Mstar \ A'_i))) =
          some Ψstar ∧ execSet (Mstar \ M) Ψ = some Ψstar ∧
        ∀ σ ∈ A'_i \ Mstar, ¬ SetApplicable (equivClassFinset A'_i σ.node) Ψstar := by
  have hjr : AreJointlyRefluent (fun b : Bool ↦ cond b A'_i M) :=
    areJointlyRefluent_iff.mpr
      ⟨Bool.rec (execSet_eq_some_iff.mp hMexec).1 (execSet_eq_some_iff.mp hA'exec).1, Φ,
       Bool.rec (execSet_eq_some_iff.mp hMexec).2.1 (execSet_eq_some_iff.mp hA'exec).2.1⟩
  have hsubU : M ⊆ Finset.univ.biUnion (fun b : Bool ↦ cond b A'_i M) := fun _ hσ ↦
    Finset.mem_biUnion.mpr ⟨false, Finset.mem_univ false, hσ⟩
  obtain ⟨Mstar, hsub, hMstar⟩ := exists_isDagMerger_superset hjr
    (Bool.rec hMinv hA'inv) hsubU (execSet_eq_some_iff.mp hMexec).1 hMinv
  obtain ⟨Ψstar, h1, h2, _, h3, _, h4, h5, h6⟩ :=
    async_sync_dag_of_isDagMerger hΦ hA'inv hMinv hMstar hsub hA'exec hMexec
  exact ⟨Mstar, hsub, hMstar, Ψstar, h1, h2, h3, h4, h5, h6⟩

/-- A quotient command on a DAG vertex `v` updating `v` from `input` to `output`. -/
@[ext]
structure DagCmd (V C : Type*) where
  /-- The DAG vertex at which the command acts. -/
  vertex : V
  /-- Expected pre-state value at `vertex`. -/
  input : NodeVal C
  /-- Resulting post-state value at `vertex`. -/
  output : NodeVal C
  deriving DecidableEq

/-- Inverse of a DAG command `⟨v, x, y⟩` is `⟨v, y, x⟩`. -/
def DagCmd.inv {V C : Type*} (c : DagCmd V C) : DagCmd V C := ⟨c.vertex, c.output, c.input⟩

@[simp] theorem DagCmd.inv_vertex {V C : Type*} (c : DagCmd V C) : c.inv.vertex = c.vertex := by
  cases c; unfold DagCmd.inv; rfl
@[simp] theorem DagCmd.inv_input {V C : Type*} (c : DagCmd V C) : c.inv.input = c.output := by
  cases c; unfold DagCmd.inv; rfl
@[simp] theorem DagCmd.inv_output {V C : Type*} (c : DagCmd V C) : c.inv.output = c.input := by
  cases c; unfold DagCmd.inv; rfl
@[simp] theorem DagCmd.inv_inv {V C : Type*} (c : DagCmd V C) : c.inv.inv = c := by
  cases c; unfold DagCmd.inv; rfl

/-- Lift a finite set of DAG commands to a `≃`-invariant `Finset (Cmd (DagPath D) C)` when each
`endEquiv` class is finite. -/
noncomputable def liftDagCmds {V C : Type*} {D : Digraph V}
    (hfin_cls : ∀ v : V, {p : DagPath D | p.target = v}.Finite)
    (B : Finset (DagCmd V C)) : Finset (Cmd (DagPath D) C) := by
  classical
  exact B.biUnion fun c ↦ (hfin_cls c.vertex).toFinset.image fun p ↦ ⟨p, c.input, c.output⟩

@[simp] theorem mem_liftDagCmds_iff {V C : Type*} {D : Digraph V}
    (hfin_cls : ∀ v : V, {p : DagPath D | p.target = v}.Finite)
    {B : Finset (DagCmd V C)} {σ : Cmd (DagPath D) C} :
    σ ∈ liftDagCmds hfin_cls B ↔ (⟨σ.node.target, σ.input, σ.output⟩ : DagCmd V C) ∈ B := by
  classical
  simp only [liftDagCmds, Finset.mem_biUnion, Finset.mem_image, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨c, hcB, p, hp, hσ⟩ ↦ ?_, fun hmem ↦
    ⟨⟨σ.node.target, σ.input, σ.output⟩, hmem, σ.node, rfl, rfl⟩⟩
  cases hσ; simpa [hp] using hcB

theorem isEquivInvariantCmdFinset_liftDagCmds {V C : Type*} {D : Digraph V}
    (hfin_cls : ∀ v : V, {p : DagPath D | p.target = v}.Finite)
    (B : Finset (DagCmd V C)) : IsEquivInvariantCmdFinset D (liftDagCmds hfin_cls B) := by
  intro σ p hσ heq; rw [mem_liftDagCmds_iff] at hσ ⊢; rwa [← endEquiv_iff.mp heq]

theorem liftDagCmds_image_inv {V C : Type*} {D : Digraph V} [DecidableEq V] [DecidableEq C]
    (hfin_cls : ∀ v : V, {p : DagPath D | p.target = v}.Finite)
    (B : Finset (DagCmd V C)) :
    liftDagCmds hfin_cls (B.image DagCmd.inv) = (liftDagCmds hfin_cls B).image Cmd.inv := by
  ext σ; simp only [mem_liftDagCmds_iff, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, h⟩
    have hv : c.vertex = σ.node.target := by
      simpa [DagCmd.inv_vertex] using congrArg DagCmd.vertex h
    have hc_eq : c = (⟨σ.node.target, c.input, c.output⟩ : DagCmd V C) :=
      DagCmd.ext hv rfl rfl
    refine ⟨⟨σ.node, c.input, c.output⟩, hc_eq ▸ hc, ?_⟩
    exact Cmd.ext (Cmd.inv_node _)
      ((Cmd.inv_input _).trans (by simpa [DagCmd.inv_input] using congrArg DagCmd.input h))
      ((Cmd.inv_output _).trans (by simpa [DagCmd.inv_output] using congrArg DagCmd.output h))
  · rintro ⟨τ, hτ, h⟩
    have hn : τ.node.target = σ.node.target := by rw [← h, Cmd.inv_node]
    have hi : τ.output = σ.input := by rw [← h, Cmd.inv_input]
    have ho : τ.input = σ.output := by rw [← h, Cmd.inv_output]
    exact ⟨⟨τ.node.target, τ.input, τ.output⟩, hτ,
      DagCmd.ext (by simp [hn]) (by simp [hi]) (by simp [ho])⟩

/-- Project a command set on `DagPath D` down to quotient DAG commands on `V`. -/
noncomputable def projDagCmds {V C : Type*} {D : Digraph V}
    (A : Finset (Cmd (DagPath D) C)) : Finset (DagCmd V C) := by
  classical exact A.image fun σ ↦ ⟨σ.node.target, σ.input, σ.output⟩

@[simp] theorem mem_projDagCmds_iff {V C : Type*} {D : Digraph V}
    {A : Finset (Cmd (DagPath D) C)} {c : DagCmd V C} :
    c ∈ projDagCmds A ↔
      ∃ σ ∈ A, σ.node.target = c.vertex ∧ σ.input = c.input ∧ σ.output = c.output := by
  classical
  simp only [projDagCmds, Finset.mem_image]
  exact ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨σ, hσ, by cases h; exact ⟨rfl, rfl, rfl⟩⟩,
    fun ⟨σ, hσ, h1, h2, h3⟩ ↦ ⟨σ, hσ, DagCmd.ext h1 h2 h3⟩⟩

/-- Quotient correspondence between `Finset (DagCmd V C)` and `≃`-invariant
`Finset (Cmd (DagPath D) C)` whenever every vertex is source-reachable and all `endEquiv` classes
are finite. -/
noncomputable def dagCmdFinsetEquiv {V C : Type*} (D : Digraph V)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v)
    (hfin_cls : ∀ v : V, {p : DagPath D | p.target = v}.Finite) :
    Finset (DagCmd V C) ≃ {A : Finset (Cmd (DagPath D) C) // IsEquivInvariantCmdFinset D A} where
  toFun B := ⟨liftDagCmds hfin_cls B, isEquivInvariantCmdFinset_liftDagCmds hfin_cls B⟩
  invFun A := projDagCmds A.1
  left_inv B := by
    ext c; simp only [mem_projDagCmds_iff, mem_liftDagCmds_iff]
    refine ⟨fun ⟨σ, hσ, h1, h2, h3⟩ ↦ ?_, fun hc ↦
      ⟨⟨dagPathToVertex hreach c.vertex, c.input, c.output⟩,
        by simpa [dagPathToVertex_target] using hc, rfl, rfl, rfl⟩⟩
    exact (DagCmd.ext h1 h2 h3 : (⟨σ.node.target, σ.input, σ.output⟩ : DagCmd V C) = c) ▸ hσ
  right_inv A := Subtype.ext <| Finset.ext fun σ ↦ by
    simp only [mem_liftDagCmds_iff, mem_projDagCmds_iff]
    exact ⟨fun ⟨τ, hτ, h1, h2, h3⟩ ↦
      (show (⟨σ.node, τ.input, τ.output⟩ : Cmd (DagPath D) C) = σ from Cmd.ext rfl h2 h3) ▸
        A.2 hτ (endEquiv_iff.mpr h1),
      fun hσ ↦ ⟨σ, hσ, rfl, rfl, rfl⟩⟩

@[simp] theorem dagCmdFinsetEquiv_apply {V C : Type*} (D : Digraph V)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v)
    (hfin_cls : ∀ v : V, {p : DagPath D | p.target = v}.Finite) (B : Finset (DagCmd V C)) :
    (dagCmdFinsetEquiv D hreach hfin_cls B).1 = liftDagCmds hfin_cls B := by
  unfold dagCmdFinsetEquiv; rfl

@[simp] theorem dagCmdFinsetEquiv_symm_apply {V C : Type*} (D : Digraph V)
    (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v)
    (hfin_cls : ∀ v : V, {p : DagPath D | p.target = v}.Finite)
    (A : {A : Finset (Cmd (DagPath D) C) // IsEquivInvariantCmdFinset D A}) :
    (dagCmdFinsetEquiv D hreach hfin_cls).symm A = projDagCmds A.1 := by
  unfold dagCmdFinsetEquiv; rfl

/-- Well-founded quotient correspondence for DAG commands assuming finite in-neighborhoods. -/
noncomputable def dagCmdFinsetEquivOfWellFounded {V C : Type*} (D : Digraph V)
    (hwf : WellFounded D.Adj) (hfin : ∀ v : V, (D.inNeighborSet v).Finite) :
    Finset (DagCmd V C) ≃ {A : Finset (Cmd (DagPath D) C) // IsEquivInvariantCmdFinset D A} :=
  dagCmdFinsetEquiv D (forall_source_reachable_of_wellFounded hwf)
    (finite_endEquiv_class_of_wellFounded hwf hfin)

/-- Finite acyclic quotient correspondence for DAG commands. -/
noncomputable def dagCmdFinsetEquivOfFiniteIsAcyclic {V C : Type*} [Finite V] (D : Digraph V)
    (hD : D.IsAcyclic) :
    Finset (DagCmd V C) ≃ {A : Finset (Cmd (DagPath D) C) // IsEquivInvariantCmdFinset D A} :=
  dagCmdFinsetEquivOfWellFounded D (wellFounded_adj_of_finite_isAcyclic hD)
    (fun _ ↦ Set.toFinite _)

/-- Executing `liftDagCmds hfin_cls B` on the unfolded `DagFilesystem` updates all vertices in
`B` simultaneously and preserves all untouched vertices. -/
theorem execSet_liftDagCmds_spec {V C : Type*} {D : Digraph V} [DecidableEq (DagPath D)]
    [DecidableEq C] (hreach : ∀ v : V, ∃ r, D.IsSource r ∧ Relation.ReflTransGen D.Adj r v)
    (hfin_cls : ∀ v : V, {p : DagPath D | p.target = v}.Finite)
    {B : Finset (DagCmd V C)} {ψ : DagFilesystem D C} {Ψ : Filesystem (DagPath D) C}
    (hexec : execSet (liftDagCmds hfin_cls B) (dagFilesystemEquiv D C hreach ψ).1 = some Ψ) :
    ∃ hΨ : IsEquivInvariantFS D Ψ,
      let ψ' := (dagFilesystemEquiv D C hreach).symm ⟨Ψ, hΨ⟩
      (∀ c ∈ B, ψ' c.vertex = c.output) ∧
      (∀ v : V, (∀ c ∈ B, c.vertex ≠ v) → ψ' v = ψ v) := by
  have hΨ : IsEquivInvariantFS D Ψ :=
    isEquivInvariantFS_of_execSet (dagFilesystemEquiv D C hreach ψ).2
      (isEquivInvariantCmdFinset_liftDagCmds hfin_cls B) hexec
  refine ⟨hΨ, fun c hc ↦ ?_, fun v hv ↦ ?_⟩
  · have hsig : (⟨dagPathToVertex hreach c.vertex, c.input, c.output⟩ : Cmd (DagPath D) C) ∈
        liftDagCmds hfin_cls B :=
      (mem_liftDagCmds_iff hfin_cls).mpr (by simpa [dagPathToVertex_target] using hc)
    have hval := val_eq_output_of_execSet_eq_some hexec hsig
    change ((dagFilesystemEquiv D C hreach).symm ⟨Ψ, hΨ⟩).val c.vertex = c.output
    conv_lhs => rw [← dagPathToVertex_target hreach c.vertex]
    exact (dagFilesystemEquiv_symm_apply D hreach ⟨Ψ, hΨ⟩ _).trans hval
  · have hno : ∀ σ ∈ liftDagCmds hfin_cls B, σ.node ≠ dagPathToVertex hreach v := by
      intro σ hσ hnode; rw [mem_liftDagCmds_iff] at hσ
      exact hv _ hσ (by rw [hnode, dagPathToVertex_target])
    have hval := val_eq_of_execSet_eq_some_of_forall_node_ne hexec hno
    change ((dagFilesystemEquiv D C hreach).symm ⟨Ψ, hΨ⟩).val v = ψ.val v
    have h1 : ((dagFilesystemEquiv D C hreach).symm ⟨Ψ, hΨ⟩).val v =
        Ψ (dagPathToVertex hreach v) := by
      conv_lhs => rw [← dagPathToVertex_target hreach v]
      exact dagFilesystemEquiv_symm_apply D hreach ⟨Ψ, hΨ⟩ _
    have h2 : (dagFilesystemEquiv D C hreach ψ).1 (dagPathToVertex hreach v) = ψ.val v := by
      rw [dagFilesystemEquiv_apply, dagPathToVertex_target]
    exact h1.trans (hval.trans h2)

private def diamondDag : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)

private lemma diamondDag_isAcyclic : diamondDag.IsAcyclic := by
  have hstep : ∀ {u v : Fin 4}, diamondDag.Adj u v → u < v := by
    rintro u v (⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide
  have hlt : ∀ {u v : Fin 4}, Relation.TransGen diamondDag.Adj u v → u < v := by
    intro u v h
    induction h with
    | single hadj => exact hstep hadj
    | tail _ hadj ih => exact lt_trans ih (hstep hadj)
  exact fun _ hv ↦ lt_irrefl _ (hlt hv)

private theorem diamondDag_nonvac_witness :
    ∃ (p₁ p₂ : DagPath diamondDag), p₁ ≠ p₂ ∧ endEquiv p₁ p₂ ∧
      ∃ A : Finset (Cmd (DagPath diamondDag) String),
        A.Nonempty ∧ IsCanonicalSet A ∧ IsEquivInvariantCmdFinset diamondDag A ∧
          IsDagMerger (fun _ : Fin 1 ↦ A) A := by
  have hs0 : diamondDag.IsSource 0 := by
    rw [Digraph.isSource_iff]; rintro u (⟨_, h | h⟩ | ⟨_, h⟩) <;> cases h
  let p₁ : DagPath diamondDag :=
    ⟨0, 3, hs0, ((TauCeti.ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, Or.inl rfl⟩⟩).cons
      ⟨Or.inr ⟨Or.inl rfl, rfl⟩⟩⟩
  let p₂ : DagPath diamondDag :=
    ⟨0, 3, hs0, ((TauCeti.ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, Or.inr rfl⟩⟩).cons
      ⟨Or.inr ⟨Or.inr rfl, rfl⟩⟩⟩
  have hpne : p₁ ≠ p₂ := by
    intro h; have hv := congrArg (fun p ↦ p.walk.vertices) h; simp [p₁, p₂] at hv
  have hwf := wellFounded_adj_of_finite_isAcyclic diamondDag_isAcyclic
  have hreach := forall_source_reachable_of_wellFounded hwf
  have hcls := finite_endEquiv_class_of_finite_isAcyclic diamondDag_isAcyclic
  let ψ₀ : DagFilesystem diamondDag String :=
    ⟨fun _ ↦ .empty, hasDagTreeProperty_iff.mpr fun _ _ _ h ↦ absurd rfl h⟩
  let ψ₁ : DagFilesystem diamondDag String :=
    ⟨fun v ↦ if v = 3 then .file "a" else .dir,
      hasDagTreeProperty_iff.mpr fun u v hadj _ ↦ by
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> simp⟩
  let Φ₀ := (dagFilesystemEquiv diamondDag String hreach ψ₀).1
  let Φ₁ := (dagFilesystemEquiv diamondDag String hreach ψ₁).1
  have hfin : {p : DagPath diamondDag | Φ₀ p ≠ Φ₁ p}.Finite :=
    (Set.finite_iUnion fun v : Fin 4 ↦ hcls v).subset fun p _ ↦ Set.mem_iUnion.mpr ⟨p.target, rfl⟩
  let A := updateDetector Φ₀ Φ₁ hfin
  refine ⟨p₁, p₂, hpne, rfl, A, ⟨⟨p₁, .empty, .file "a"⟩, mem_updateDetector_iff.mpr
    ⟨rfl, rfl, by simp [Φ₀, Φ₁, ψ₀, ψ₁, p₁]⟩⟩, isCanonicalSet_updateDetector Φ₀ Φ₁ hfin,
    isEquivInvariantCmdFinset_updateDetector
      (dagFilesystemEquiv diamondDag String hreach ψ₀).2
      (dagFilesystemEquiv diamondDag String hreach ψ₁).2 hfin, ?_⟩
  refine isDagMerger_iff.mpr ⟨fun σ hσ ↦ Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hσ⟩,
    isCanonicalSet_updateDetector Φ₀ Φ₁ hfin,
    isEquivInvariantCmdFinset_updateDetector
      (dagFilesystemEquiv diamondDag String hreach ψ₀).2
      (dagFilesystemEquiv diamondDag String hreach ψ₁).2 hfin,
    fun M' hM' _ _ hsub ↦ Finset.Subset.antisymm (fun σ hσ ↦ ?_) hsub⟩
  rcases Finset.mem_biUnion.mp (hM' hσ) with ⟨_, _, hmem⟩; exact hmem

end DagFilesystemsAndMergers

end Papers.arxiv_2302_09666
end
