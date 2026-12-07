module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Bilabelled Graphs, Homomorphism Tensors, and Lasserre Graph Classes

This module defines undirected graphs possibly with self-loops (`LoopGraph`), homomorphism counts
into simple graphs, `(k, l)`-bilabelled graphs and their series, parallel, permutation, swap,
and trace operations, homomorphism tensors $\boldsymbol{F}_G$, atomic graphs $\mathcal{A}_t$,
and the inductive classes $\mathcal{L}_t$ and $\mathcal{L}_t^+$ with their underlying unlabelled
simple graphs.

## Main declarations

* `Papers.arxiv_2302_10538.LoopGraph`, `homCount`, `HomIndistSimple`: undirected graphs
  allowing self-loops, homomorphism counts into simple graphs, and homomorphism
  indistinguishability.
* `Papers.arxiv_2302_10538.BilabelledGraph`, `series`, `parallel`, `permAct`, `swap`,
  `traceGraph`, `homTensor`: bilabelled graphs, combinatorial operations, and homomorphism tensor
  identities.
* `Papers.arxiv_2302_10538.atomicJ`, `atomicA`, `atomicI`, `IsAtomic`: atomic $(t, t)$-bilabelled
  graphs.
* `Papers.arxiv_2302_10538.InLasserre`, `InLasserrePlus`, `HomIndistBilabelled`,
  `UnderlyingSimple`: the classes $\mathcal{L}_t$ and $\mathcal{L}_t^+$ and equivalence between
  bilabelled and underlying simple homomorphism indistinguishability.

## Source correspondence

Corresponds to Sections 2.1, 2.2, 3.2 (Definition 3.5 / `def:atomic`), and 4 (Definition 4.1 /
`def:l-lplus`) of `final-theoretics.tex` (`arXiv:2302.10538v3`).
-/

public section

namespace Papers.arxiv_2302_10538

open scoped Matrix

section LoopGraph

/-- An undirected graph on `V` without multiple edges, allowing self-loops. -/
@[ext]
structure LoopGraph (V : Type*) where
  /-- Adjacency relation on `V`. -/
  adj : V → V → Prop
  /-- Symmetry of adjacency. -/
  symm : ∀ {u v : V}, adj u v → adj v u

namespace LoopGraph

/-- `F` is simple (loopless) when no vertex is adjacent to itself. -/
@[expose] def IsSimple {V : Type*} (F : LoopGraph V) : Prop :=
  ∀ v : V, ¬ F.adj v v

lemma isSimple_def {V : Type*} (F : LoopGraph V) :
    F.IsSimple = (∀ v : V, ¬ F.adj v v) := rfl

@[simp, grind =]
lemma isSimple_iff {V : Type*} {F : LoopGraph V} :
    F.IsSimple ↔ ∀ v : V, ¬ F.adj v v := Iff.rfl

/-- Underlying loopless `SimpleGraph` obtained by dropping self-loops of `F`. -/
@[expose] def toSimpleGraph {V : Type*} (F : LoopGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ F.adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, F.symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma toSimpleGraph_adj {V : Type*} (F : LoopGraph V) (u v : V) :
    F.toSimpleGraph.Adj u v ↔ u ≠ v ∧ F.adj u v := Iff.rfl

/-- View a `SimpleGraph` as a `LoopGraph`. -/
@[expose] def ofSimpleGraph {V : Type*} (G : SimpleGraph V) : LoopGraph V where
  adj := G.Adj
  symm h := h.symm

@[simp]
lemma ofSimpleGraph_adj {V : Type*} (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).adj u v ↔ G.Adj u v := Iff.rfl

lemma isSimple_ofSimpleGraph {V : Type*} (G : SimpleGraph V) :
    (ofSimpleGraph G).IsSimple :=
  fun _ h ↦ G.ne_of_adj h rfl

@[simp]
lemma toSimpleGraph_ofSimpleGraph {V : Type*} (G : SimpleGraph V) :
    (ofSimpleGraph G).toSimpleGraph = G := by
  ext u v; exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

lemma ofSimpleGraph_toSimpleGraph {V : Type*} {F : LoopGraph V} (hF : F.IsSimple) :
    ofSimpleGraph F.toSimpleGraph = F := by
  ext u v; exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun huv ↦ hF u (huv ▸ h), h⟩⟩

/-- Empty (edgeless) `LoopGraph` on `V`. -/
@[expose] def bot (V : Type*) : LoopGraph V where
  adj _ _ := False
  symm h := h

@[simp]
lemma bot_adj {V : Type*} (u v : V) : (bot V).adj u v ↔ False := Iff.rfl

/-- Homomorphism from a `LoopGraph` `F` to a `SimpleGraph` `G`. -/
structure Hom {V W : Type*} (F : LoopGraph V) (G : SimpleGraph W) where
  /-- Underlying vertex map. -/
  toFun : V → W
  /-- Adjacency preservation. -/
  map_adj' : ∀ {a b : V}, F.adj a b → G.Adj (toFun a) (toFun b)

instance {V W : Type*} {F : LoopGraph V} {G : SimpleGraph W} :
    FunLike (Hom F G) V W where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[ext]
lemma Hom.ext {V W : Type*} {F : LoopGraph V} {G : SimpleGraph W} {f g : Hom F G}
    (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h

@[simp]
lemma Hom.mk_apply {V W : Type*} {F : LoopGraph V} {G : SimpleGraph W}
    (f : V → W) (hf : ∀ {a b : V}, F.adj a b → G.Adj (f a) (f b)) (v : V) :
    ({ toFun := f, map_adj' := hf } : Hom F G) v = f v := rfl

lemma Hom.map_adj {V W : Type*} {F : LoopGraph V} {G : SimpleGraph W}
    (f : Hom F G) {a b : V} (hab : F.adj a b) : G.Adj (f a) (f b) :=
  f.map_adj' hab

/-- Any self-loop in `F` prevents homomorphisms from `F` to a simple graph `G`. -/
lemma Hom.isEmpty_of_loop {V W : Type*} {F : LoopGraph V} {G : SimpleGraph W}
    (hloop : ¬ F.IsSimple) : IsEmpty (Hom F G) := by
  classical
  refine ⟨fun f ↦ ?_⟩
  simp only [isSimple_iff, not_forall, not_not] at hloop
  obtain ⟨v, hv⟩ := hloop
  exact G.ne_of_adj (f.map_adj hv) rfl

/-- Equivalence between `LoopGraph.Hom` and `SimpleGraph.Hom` when `F` is simple. -/
@[expose] def Hom.equivSimpleGraphHom {V W : Type*} {F : LoopGraph V} {G : SimpleGraph W}
    (hF : F.IsSimple) : Hom F G ≃ (F.toSimpleGraph →g G) where
  toFun f := ⟨f, fun hab ↦ f.map_adj hab.2⟩
  invFun f := ⟨f, fun {a _} hab ↦ f.map_rel ⟨fun h ↦ hF a (h ▸ hab), hab⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Graph isomorphism between two `LoopGraph`s. -/
structure Iso {V W : Type*} (F : LoopGraph V) (F' : LoopGraph W) where
  /-- Underlying vertex bijection. -/
  toEquiv : V ≃ W
  /-- Adjacency equivalence. -/
  map_adj_iff' : ∀ {a b : V}, F'.adj (toEquiv a) (toEquiv b) ↔ F.adj a b

/-- Number of graph homomorphisms from `F` to a simple graph `G`. -/
@[expose] noncomputable def homCount {V W : Type*} (F : LoopGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card (Hom F G)

lemma homCount_def {V W : Type*} (F : LoopGraph V) (G : SimpleGraph W) :
    homCount F G = Nat.card (Hom F G) := rfl

lemma homCount_eq_zero_of_not_isSimple {V W : Type*} {F : LoopGraph V} {G : SimpleGraph W}
    (hF : ¬ F.IsSimple) : homCount F G = 0 := by
  have := Hom.isEmpty_of_loop (G := G) hF
  simp [homCount]

lemma homCount_eq_card_simpleGraphHom {V W : Type*} {F : LoopGraph V} {G : SimpleGraph W}
    (hF : F.IsSimple) : homCount F G = Nat.card (F.toSimpleGraph →g G) :=
  Nat.card_congr (Hom.equivSimpleGraphHom hF)

@[simp]
lemma homCount_ofSimpleGraph {V W : Type*} (F : SimpleGraph V) (G : SimpleGraph W) :
    homCount (ofSimpleGraph F) G = Nat.card (F →g G) := by
  simpa [toSimpleGraph_ofSimpleGraph] using
    homCount_eq_card_simpleGraphHom (isSimple_ofSimpleGraph F) (G := G)

lemma Iso.homCount_eq {V V' W : Type*} {F : LoopGraph V} {F' : LoopGraph V'}
    (e : Iso F F') (G : SimpleGraph W) : homCount F G = homCount F' G := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun f ↦
        ⟨fun w ↦ f (e.toEquiv.symm w), fun hab ↦ f.map_adj (by
          rw [← e.map_adj_iff']
          simpa using hab)⟩
      invFun := fun f' ↦
        ⟨fun v ↦ f' (e.toEquiv v), fun hab ↦ f'.map_adj (e.map_adj_iff'.mpr hab)⟩
      left_inv := fun f ↦ by ext v; exact congrArg f (e.toEquiv.symm_apply_apply v)
      right_inv := fun f' ↦ by ext w; exact congrArg f' (e.toEquiv.apply_symm_apply w) }

end LoopGraph

/-- Two simple graphs `G` and `H` are homomorphism indistinguishable over a class `C` of simple
graphs if they admit equally many homomorphisms from every finite member of `C`. -/
@[expose] def HomIndistSimple {V W : Type*} (C : ∀ {U : Type}, SimpleGraph U → Prop)
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ {U : Type} [Finite U] (F : SimpleGraph U), C F → Nat.card (F →g G) = Nat.card (F →g H)

lemma homIndistSimple_def {V W : Type*} (C : ∀ {U : Type}, SimpleGraph U → Prop)
    (G : SimpleGraph V) (H : SimpleGraph W) :
    HomIndistSimple C G H =
      (∀ {U : Type} [Finite U] (F : SimpleGraph U), C F →
        Nat.card (F →g G) = Nat.card (F →g H)) := rfl

end LoopGraph

section TupleOps

/-- Canonical equivalence `Fin t ⊕ Fin t ≃ Fin (2 * t)`. -/
@[expose] def joinFin (t : ℕ) : Fin t ⊕ Fin t ≃ Fin (2 * t) :=
  finSumFinEquiv.trans (finCongr (two_mul t).symm)

lemma joinFin_inl (t : ℕ) (i : Fin t) :
    joinFin t (.inl i) = Fin.cast (two_mul t).symm (Fin.castAdd t i) := rfl

lemma joinFin_inr (t : ℕ) (i : Fin t) :
    joinFin t (.inr i) = Fin.cast (two_mul t).symm (Fin.natAdd t i) := rfl

/-- Concatenate two `t`-tuples `u, v : Fin t → α` into a `(2 * t)`-tuple. -/
@[expose] def concatTuple {α : Type*} {t : ℕ} (u v : Fin t → α) : Fin (2 * t) → α :=
  fun i ↦ Sum.elim u v ((joinFin t).symm i)

@[simp]
lemma concatTuple_inl {α : Type*} {t : ℕ} (u v : Fin t → α) (i : Fin t) :
    concatTuple u v (joinFin t (.inl i)) = u i := by
  simp [concatTuple]

@[simp]
lemma concatTuple_inr {α : Type*} {t : ℕ} (u v : Fin t → α) (i : Fin t) :
    concatTuple u v (joinFin t (.inr i)) = v i := by
  simp [concatTuple]

/-- Left half of a `(2 * t)`-tuple. -/
@[expose] def splitLeft {α : Type*} {t : ℕ} (w : Fin (2 * t) → α) : Fin t → α :=
  fun i ↦ w (joinFin t (.inl i))

/-- Right half of a `(2 * t)`-tuple. -/
@[expose] def splitRight {α : Type*} {t : ℕ} (w : Fin (2 * t) → α) : Fin t → α :=
  fun i ↦ w (joinFin t (.inr i))

lemma splitLeft_def {α : Type*} {t : ℕ} (w : Fin (2 * t) → α) :
    splitLeft w = fun i ↦ w (joinFin t (.inl i)) := rfl

lemma splitRight_def {α : Type*} {t : ℕ} (w : Fin (2 * t) → α) :
    splitRight w = fun i ↦ w (joinFin t (.inr i)) := rfl

lemma splitLeft_apply {α : Type*} {t : ℕ} (w : Fin (2 * t) → α) (i : Fin t) :
    splitLeft w i = w (joinFin t (.inl i)) := rfl

lemma splitRight_apply {α : Type*} {t : ℕ} (w : Fin (2 * t) → α) (i : Fin t) :
    splitRight w i = w (joinFin t (.inr i)) := rfl

@[simp]
lemma splitLeft_concatTuple {α : Type*} {t : ℕ} (u v : Fin t → α) :
    splitLeft (concatTuple u v) = u := by
  ext i; simp [splitLeft]

@[simp]
lemma splitRight_concatTuple {α : Type*} {t : ℕ} (u v : Fin t → α) :
    splitRight (concatTuple u v) = v := by
  ext i; simp [splitRight]

@[simp]
lemma concatTuple_split {α : Type*} {t : ℕ} (w : Fin (2 * t) → α) :
    concatTuple (splitLeft w) (splitRight w) = w := by
  ext i
  rcases h : (joinFin t).symm i with a | b
  · have hi : i = joinFin t (.inl a) := (Equiv.symm_apply_eq (joinFin t)).mp h
    rw [hi]; simp [splitLeft]
  · have hi : i = joinFin t (.inr b) := (Equiv.symm_apply_eq (joinFin t)).mp h
    rw [hi]; simp [splitRight]

/-- Action of $\mathfrak{S}_{2t}$ on `(Fin t → α) × (Fin t → α)`-indexed matrices:
`permActMatrix σ A u v = A x y` where `(xy)_k = (uv)_{σ⁻¹(k)}`. -/
@[expose] def permActMatrix {α R : Type*} {t : ℕ} (σ : Equiv.Perm (Fin (2 * t)))
    (A : Matrix (Fin t → α) (Fin t → α) R) : Matrix (Fin t → α) (Fin t → α) R :=
  Matrix.of fun u v ↦
    A (splitLeft (fun k ↦ concatTuple u v (σ⁻¹ k)))
      (splitRight (fun k ↦ concatTuple u v (σ⁻¹ k)))

@[simp]
lemma permActMatrix_apply {α R : Type*} {t : ℕ} (σ : Equiv.Perm (Fin (2 * t)))
    (A : Matrix (Fin t → α) (Fin t → α) R) (u v : Fin t → α) :
    permActMatrix σ A u v =
      A (splitLeft (fun k ↦ concatTuple u v (σ⁻¹ k)))
        (splitRight (fun k ↦ concatTuple u v (σ⁻¹ k))) := rfl

@[simp]
lemma permActMatrix_one {α R : Type*} {t : ℕ} (A : Matrix (Fin t → α) (Fin t → α) R) :
    permActMatrix 1 A = A := by
  ext u v; simp

lemma permActMatrix_mul {α R : Type*} {t : ℕ} (σ τ : Equiv.Perm (Fin (2 * t)))
    (A : Matrix (Fin t → α) (Fin t → α) R) :
    permActMatrix τ (permActMatrix σ A) = permActMatrix (σ * τ) A := by
  ext u v
  simp only [permActMatrix_apply, mul_inv_rev]
  congr 1
  · ext i
    simp [splitLeft, concatTuple_split, Equiv.Perm.mul_apply]
  · ext i
    simp [splitRight, concatTuple_split, Equiv.Perm.mul_apply]

/-- Involution in $\mathfrak{S}_{2t}$ swapping the first `t` and last `t` coordinates. -/
@[expose] def swapPerm (t : ℕ) : Equiv.Perm (Fin (2 * t)) :=
  (joinFin t).symm.trans ((Equiv.sumComm (Fin t) (Fin t)).trans (joinFin t))

@[simp]
lemma swapPerm_inl (t : ℕ) (i : Fin t) :
    swapPerm t (joinFin t (.inl i)) = joinFin t (.inr i) := by
  simp [swapPerm]

@[simp]
lemma swapPerm_inr (t : ℕ) (j : Fin t) :
    swapPerm t (joinFin t (.inr j)) = joinFin t (.inl j) := by
  simp [swapPerm]

@[simp]
lemma swapPerm_symm (t : ℕ) : (swapPerm t)⁻¹ = swapPerm t := by
  refine Equiv.Perm.ext fun i ↦ ?_
  rcases h : (joinFin t).symm i with a | b
  · have hi : i = joinFin t (.inl a) := (Equiv.symm_apply_eq (joinFin t)).mp h
    rw [hi, Equiv.Perm.inv_eq_iff_eq]
    simp
  · have hi : i = joinFin t (.inr b) := (Equiv.symm_apply_eq (joinFin t)).mp h
    rw [hi, Equiv.Perm.inv_eq_iff_eq]
    simp

@[simp]
lemma permActMatrix_swapPerm {α R : Type*} {t : ℕ}
    (A : Matrix (Fin t → α) (Fin t → α) R) :
    permActMatrix (swapPerm t) A = Aᵀ := by
  ext u v
  simp only [permActMatrix_apply, swapPerm_symm, Matrix.transpose_apply]
  congr 1
  · ext i; simp [splitLeft]
  · ext i; simp [splitRight]

end TupleOps

section Bilabelled

/-- A `(k, l)`-bilabelled undirected finite graph (possibly with self-loops). -/
structure BilabelledGraph (k l : ℕ) where
  /-- Finite vertex type. -/
  Vertex : Type
  /-- Finiteness of the vertex set. -/
  finite : Finite Vertex
  /-- Underlying undirected graph (allowing loops). -/
  graph : LoopGraph Vertex
  /-- In-labelled vertices. -/
  inLabel : Fin k → Vertex
  /-- Out-labelled vertices. -/
  outLabel : Fin l → Vertex

namespace BilabelledGraph

instance instFiniteVertex {k l : ℕ} (F : BilabelledGraph k l) : Finite F.Vertex := F.finite

/-- `F` is simple if its underlying `LoopGraph` has no self-loops. -/
@[expose] def IsSimple {k l : ℕ} (F : BilabelledGraph k l) : Prop :=
  F.graph.IsSimple

lemma isSimple_def {k l : ℕ} (F : BilabelledGraph k l) :
    F.IsSimple = F.graph.IsSimple := rfl

@[simp, grind =]
lemma isSimple_iff {k l : ℕ} {F : BilabelledGraph k l} :
    F.IsSimple ↔ F.graph.IsSimple := Iff.rfl

/-- Underlying simple graph obtained by forgetting labels and dropping loops. -/
@[expose] def toSimpleGraph {k l : ℕ} (F : BilabelledGraph k l) : SimpleGraph F.Vertex :=
  F.graph.toSimpleGraph

lemma toSimpleGraph_adj {k l : ℕ} (F : BilabelledGraph k l) (u v : F.Vertex) :
    F.toSimpleGraph.Adj u v ↔ u ≠ v ∧ F.graph.adj u v := Iff.rfl

/-- Construct a `(k, l)`-bilabelled graph from a finite `SimpleGraph` and label tuples. -/
@[expose] def ofSimpleGraph {k l : ℕ} {V : Type} [Finite V] (G : SimpleGraph V)
    (inLabel : Fin k → V) (outLabel : Fin l → V) : BilabelledGraph k l where
  Vertex := V
  finite := ‹Finite V›
  graph := LoopGraph.ofSimpleGraph G
  inLabel := inLabel
  outLabel := outLabel

@[simp]
lemma ofSimpleGraph_inLabel {k l : ℕ} {V : Type} [Finite V] (G : SimpleGraph V)
    (inLabel : Fin k → V) (outLabel : Fin l → V) (i : Fin k) :
    (ofSimpleGraph G inLabel outLabel).inLabel i = inLabel i := rfl

@[simp]
lemma ofSimpleGraph_outLabel {k l : ℕ} {V : Type} [Finite V] (G : SimpleGraph V)
    (inLabel : Fin k → V) (outLabel : Fin l → V) (j : Fin l) :
    (ofSimpleGraph G inLabel outLabel).outLabel j = outLabel j := rfl

lemma ofSimpleGraph_graph_adj {k l : ℕ} {V : Type} [Finite V] (G : SimpleGraph V)
    (inLabel : Fin k → V) (outLabel : Fin l → V) (u v : V) :
    (ofSimpleGraph G inLabel outLabel).graph.adj u v ↔ G.Adj u v := Iff.rfl

lemma ofSimpleGraph_isSimple {k l : ℕ} {V : Type} [Finite V] (G : SimpleGraph V)
    (inLabel : Fin k → V) (outLabel : Fin l → V) :
    (ofSimpleGraph G inLabel outLabel).IsSimple :=
  LoopGraph.isSimple_ofSimpleGraph G

@[simp]
lemma ofSimpleGraph_toSimpleGraph {k l : ℕ} {V : Type} [Finite V] (G : SimpleGraph V)
    (inLabel : Fin k → V) (outLabel : Fin l → V) :
    (ofSimpleGraph G inLabel outLabel).toSimpleGraph = G :=
  LoopGraph.toSimpleGraph_ofSimpleGraph G

/-- Bilabelled graph isomorphism preserving adjacency, in-labels, and out-labels. -/
structure Iso {k l : ℕ} (F F' : BilabelledGraph k l) where
  /-- Underlying vertex bijection. -/
  toEquiv : F.Vertex ≃ F'.Vertex
  /-- Preservation of adjacency. -/
  map_adj_iff' : ∀ {a b : F.Vertex}, F'.graph.adj (toEquiv a) (toEquiv b) ↔ F.graph.adj a b
  /-- Preservation of in-labels. -/
  map_inLabel' : ∀ i : Fin k, toEquiv (F.inLabel i) = F'.inLabel i
  /-- Preservation of out-labels. -/
  map_outLabel' : ∀ j : Fin l, toEquiv (F.outLabel j) = F'.outLabel j

/-- Reflexive bilabelled isomorphism. -/
@[expose] def Iso.refl {k l : ℕ} (F : BilabelledGraph k l) : Iso F F where
  toEquiv := Equiv.refl _
  map_adj_iff' := Iff.rfl
  map_inLabel' _ := rfl
  map_outLabel' _ := rfl

/-- Symmetric bilabelled isomorphism. -/
@[expose] def Iso.symm {k l : ℕ} {F F' : BilabelledGraph k l} (e : Iso F F') : Iso F' F where
  toEquiv := e.toEquiv.symm
  map_adj_iff' {a b} := by
    have h := e.map_adj_iff' (a := e.toEquiv.symm a) (b := e.toEquiv.symm b)
    simpa using h.symm
  map_inLabel' i := by rw [← e.map_inLabel' i, Equiv.symm_apply_apply]
  map_outLabel' j := by rw [← e.map_outLabel' j, Equiv.symm_apply_apply]

/-- Transitive bilabelled isomorphism. -/
@[expose] def Iso.trans {k l : ℕ} {F₁ F₂ F₃ : BilabelledGraph k l}
    (e₁ : Iso F₁ F₂) (e₂ : Iso F₂ F₃) : Iso F₁ F₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_adj_iff' := by
    intro a b
    simp [e₂.map_adj_iff', e₁.map_adj_iff']
  map_inLabel' i := by simp [e₁.map_inLabel', e₂.map_inLabel']
  map_outLabel' j := by simp [e₁.map_outLabel', e₂.map_outLabel']

/-- Setoid on `F₁.Vertex ⊕ F₂.Vertex` identifying out-labels of `F₁` with in-labels of `F₂`. -/
@[expose] def seriesSetoid {k l m : ℕ} (F₁ : BilabelledGraph k l) (F₂ : BilabelledGraph l m) :
    Setoid (F₁.Vertex ⊕ F₂.Vertex) :=
  Relation.EqvGen.setoid
    (fun a b ↦ ∃ i : Fin l, a = .inl (F₁.outLabel i) ∧ b = .inr (F₂.inLabel i))

/-- Series composition `F₁ · F₂` of a `(k, l)`- and an `(l, m)`-bilabelled graph. -/
@[expose] def series {k l m : ℕ} (F₁ : BilabelledGraph k l) (F₂ : BilabelledGraph l m) :
    BilabelledGraph k m where
  Vertex := Quotient (seriesSetoid F₁ F₂)
  finite := by
    have := F₁.finite
    have := F₂.finite
    exact Finite.of_surjective (Quotient.mk (seriesSetoid F₁ F₂))
      (fun q ↦ Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩)
  graph :=
    { adj := fun x y ↦
        ∃ a b : F₁.Vertex ⊕ F₂.Vertex,
          Quotient.mk (seriesSetoid F₁ F₂) a = x ∧
          Quotient.mk (seriesSetoid F₁ F₂) b = y ∧
          ((∃ u v : F₁.Vertex, a = .inl u ∧ b = .inl v ∧ F₁.graph.adj u v) ∨
           (∃ u v : F₂.Vertex, a = .inr u ∧ b = .inr v ∧ F₂.graph.adj u v))
      symm := by
        rintro x y ⟨a, b, rfl, rfl, ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩⟩
        · exact ⟨.inl v, .inl u, rfl, rfl, .inl ⟨v, u, rfl, rfl, F₁.graph.symm h⟩⟩
        · exact ⟨.inr v, .inr u, rfl, rfl, .inr ⟨v, u, rfl, rfl, F₂.graph.symm h⟩⟩ }
  inLabel i := Quotient.mk (seriesSetoid F₁ F₂) (.inl (F₁.inLabel i))
  outLabel j := Quotient.mk (seriesSetoid F₁ F₂) (.inr (F₂.outLabel j))

@[simp]
lemma series_inLabel {k l m : ℕ} (F₁ : BilabelledGraph k l) (F₂ : BilabelledGraph l m)
    (i : Fin k) :
    (F₁.series F₂).inLabel i = Quotient.mk (seriesSetoid F₁ F₂) (.inl (F₁.inLabel i)) := rfl

@[simp]
lemma series_outLabel {k l m : ℕ} (F₁ : BilabelledGraph k l) (F₂ : BilabelledGraph l m)
    (j : Fin m) :
    (F₁.series F₂).outLabel j = Quotient.mk (seriesSetoid F₁ F₂) (.inr (F₂.outLabel j)) := rfl

lemma series_adj {k l m : ℕ} (F₁ : BilabelledGraph k l) (F₂ : BilabelledGraph l m)
    (x y : (F₁.series F₂).Vertex) :
    (F₁.series F₂).graph.adj x y ↔
      ∃ a b : F₁.Vertex ⊕ F₂.Vertex,
        Quotient.mk (seriesSetoid F₁ F₂) a = x ∧
        Quotient.mk (seriesSetoid F₁ F₂) b = y ∧
        ((∃ u v : F₁.Vertex, a = .inl u ∧ b = .inl v ∧ F₁.graph.adj u v) ∨
         (∃ u v : F₂.Vertex, a = .inr u ∧ b = .inr v ∧ F₂.graph.adj u v)) := Iff.rfl

/-- Setoid on `F₁.Vertex ⊕ F₂.Vertex` identifying corresponding in-labels and out-labels. -/
@[expose] def parallelSetoid {k l : ℕ} (F₁ F₂ : BilabelledGraph k l) :
    Setoid (F₁.Vertex ⊕ F₂.Vertex) :=
  Relation.EqvGen.setoid (fun a b ↦
    (∃ i : Fin k, a = .inl (F₁.inLabel i) ∧ b = .inr (F₂.inLabel i)) ∨
    (∃ j : Fin l, a = .inl (F₁.outLabel j) ∧ b = .inr (F₂.outLabel j)))

/-- Parallel (gluing) composition `F₁ ⊙ F₂` of two `(k, l)`-bilabelled graphs. -/
@[expose] def parallel {k l : ℕ} (F₁ F₂ : BilabelledGraph k l) : BilabelledGraph k l where
  Vertex := Quotient (parallelSetoid F₁ F₂)
  finite := by
    have := F₁.finite
    have := F₂.finite
    exact Finite.of_surjective (Quotient.mk (parallelSetoid F₁ F₂))
      (fun q ↦ Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩)
  graph :=
    { adj := fun x y ↦
        ∃ a b : F₁.Vertex ⊕ F₂.Vertex,
          Quotient.mk (parallelSetoid F₁ F₂) a = x ∧
          Quotient.mk (parallelSetoid F₁ F₂) b = y ∧
          ((∃ u v : F₁.Vertex, a = .inl u ∧ b = .inl v ∧ F₁.graph.adj u v) ∨
           (∃ u v : F₂.Vertex, a = .inr u ∧ b = .inr v ∧ F₂.graph.adj u v))
      symm := by
        rintro x y ⟨a, b, rfl, rfl, ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩⟩
        · exact ⟨.inl v, .inl u, rfl, rfl, .inl ⟨v, u, rfl, rfl, F₁.graph.symm h⟩⟩
        · exact ⟨.inr v, .inr u, rfl, rfl, .inr ⟨v, u, rfl, rfl, F₂.graph.symm h⟩⟩ }
  inLabel i := Quotient.mk (parallelSetoid F₁ F₂) (.inl (F₁.inLabel i))
  outLabel j := Quotient.mk (parallelSetoid F₁ F₂) (.inl (F₁.outLabel j))

@[simp]
lemma parallel_inLabel {k l : ℕ} (F₁ F₂ : BilabelledGraph k l) (i : Fin k) :
    (F₁.parallel F₂).inLabel i = Quotient.mk (parallelSetoid F₁ F₂) (.inl (F₁.inLabel i)) := rfl

@[simp]
lemma parallel_outLabel {k l : ℕ} (F₁ F₂ : BilabelledGraph k l) (j : Fin l) :
    (F₁.parallel F₂).outLabel j = Quotient.mk (parallelSetoid F₁ F₂) (.inl (F₁.outLabel j)) := rfl

lemma parallel_adj {k l : ℕ} (F₁ F₂ : BilabelledGraph k l) (x y : (F₁.parallel F₂).Vertex) :
    (F₁.parallel F₂).graph.adj x y ↔
      ∃ a b : F₁.Vertex ⊕ F₂.Vertex,
        Quotient.mk (parallelSetoid F₁ F₂) a = x ∧
        Quotient.mk (parallelSetoid F₁ F₂) b = y ∧
        ((∃ u v : F₁.Vertex, a = .inl u ∧ b = .inl v ∧ F₁.graph.adj u v) ∨
         (∃ u v : F₂.Vertex, a = .inr u ∧ b = .inr v ∧ F₂.graph.adj u v)) := Iff.rfl

/-- Permute the `2 * t` labels of a `(t, t)`-bilabelled graph by `σ : Perm (Fin (2 * t))`. -/
@[expose] def permAct {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) (F : BilabelledGraph t t) :
    BilabelledGraph t t where
  Vertex := F.Vertex
  finite := F.finite
  graph := F.graph
  inLabel := splitLeft (fun k ↦ concatTuple F.inLabel F.outLabel (σ k))
  outLabel := splitRight (fun k ↦ concatTuple F.inLabel F.outLabel (σ k))

@[simp]
lemma permAct_inLabel {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) (F : BilabelledGraph t t)
    (i : Fin t) :
    (F.permAct σ).inLabel i = splitLeft (fun k ↦ concatTuple F.inLabel F.outLabel (σ k)) i := rfl

@[simp]
lemma permAct_outLabel {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) (F : BilabelledGraph t t)
    (j : Fin t) :
    (F.permAct σ).outLabel j = splitRight (fun k ↦ concatTuple F.inLabel F.outLabel (σ k)) j :=
  rfl

@[simp]
lemma permAct_graph {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) (F : BilabelledGraph t t) :
    (F.permAct σ).graph = F.graph := rfl

/-- Swap in-labels and out-labels of a `(k, l)`-bilabelled graph. -/
@[expose] def swap {k l : ℕ} (F : BilabelledGraph k l) : BilabelledGraph l k where
  Vertex := F.Vertex
  finite := F.finite
  graph := F.graph
  inLabel := F.outLabel
  outLabel := F.inLabel

@[simp]
lemma swap_inLabel {k l : ℕ} (F : BilabelledGraph k l) (i : Fin l) :
    F.swap.inLabel i = F.outLabel i := rfl

@[simp]
lemma swap_outLabel {k l : ℕ} (F : BilabelledGraph k l) (j : Fin k) :
    F.swap.outLabel j = F.inLabel j := rfl

@[simp]
lemma swap_graph {k l : ℕ} (F : BilabelledGraph k l) :
    F.swap.graph = F.graph := rfl

/-- Setoid identifying corresponding in-labels and out-labels in `traceGraph`. -/
@[expose] def traceSetoid {t : ℕ} (F : BilabelledGraph t t) : Setoid F.Vertex :=
  Relation.EqvGen.setoid (fun a b ↦ ∃ i : Fin t, a = F.inLabel i ∧ b = F.outLabel i)

/-- Unlabelled graph `tr F` obtained from a `(t, t)`-bilabelled graph by identifying in-labels
and out-labels pairwise. -/
@[expose] def traceGraph {t : ℕ} (F : BilabelledGraph t t) :
    LoopGraph (Quotient (traceSetoid F)) where
  adj x y := ∃ a b : F.Vertex,
    Quotient.mk (traceSetoid F) a = x ∧
    Quotient.mk (traceSetoid F) b = y ∧
    F.graph.adj a b
  symm := by
    rintro x y ⟨a, b, rfl, rfl, h⟩
    exact ⟨b, a, rfl, rfl, F.graph.symm h⟩

/-- Homomorphism tensor `F_G : Matrix (Fin k → V) (Fin l → V) ℂ` of a `(k, l)`-bilabelled graph
`F` with respect to a simple graph `G`. -/
@[expose] noncomputable def homTensor {k l : ℕ} {V : Type*} (F : BilabelledGraph k l)
    (G : SimpleGraph V) : Matrix (Fin k → V) (Fin l → V) ℂ :=
  Matrix.of fun x y ↦
    (Nat.card {h : F.graph.Hom G //
      (∀ i, h (F.inLabel i) = x i) ∧ (∀ j, h (F.outLabel j) = y j)} : ℂ)

lemma homTensor_apply {k l : ℕ} {V : Type*} (F : BilabelledGraph k l)
    (G : SimpleGraph V) (x : Fin k → V) (y : Fin l → V) :
    homTensor F G x y =
      (Nat.card {h : F.graph.Hom G //
        (∀ i, h (F.inLabel i) = x i) ∧ (∀ j, h (F.outLabel j) = y j)} : ℂ) := rfl

lemma Iso.homTensor_eq {k l : ℕ} {V : Type*} {F F' : BilabelledGraph k l}
    (e : Iso F F') (G : SimpleGraph V) : homTensor F G = homTensor F' G := by
  ext x y
  simp only [homTensor_apply]
  congr 1
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨h, hi, ho⟩ ↦
        ⟨⟨fun w ↦ h (e.toEquiv.symm w), fun hab ↦ h.map_adj (by
            rw [← e.map_adj_iff']; simpa using hab)⟩,
          fun i ↦ by rw [← e.map_inLabel' i]; simp [hi i],
          fun j ↦ by rw [← e.map_outLabel' j]; simp [ho j]⟩
      invFun := fun ⟨h', hi', ho'⟩ ↦
        ⟨⟨fun v ↦ h' (e.toEquiv v), fun hab ↦ h'.map_adj (e.map_adj_iff'.mpr hab)⟩,
          fun i ↦ by simpa [e.map_inLabel' i] using hi' i,
          fun j ↦ by simpa [e.map_outLabel' j] using ho' j⟩
      left_inv := fun ⟨h, _, _⟩ ↦ by ext v; exact congrArg h (e.toEquiv.symm_apply_apply v)
      right_inv := fun ⟨h', _, _⟩ ↦ by ext w; exact congrArg h' (e.toEquiv.apply_symm_apply w) }

/-- View a bilabelled isomorphism as an isomorphism of underlying `LoopGraph`s. -/
@[expose] def Iso.toLoopGraphIso {k l : ℕ} {F F' : BilabelledGraph k l} (e : Iso F F') :
    LoopGraph.Iso F.graph F'.graph :=
  ⟨e.toEquiv, e.map_adj_iff'⟩

/-- View a bilabelled isomorphism as an isomorphism of underlying `SimpleGraph`s. -/
@[expose] def Iso.toSimpleGraphIso {k l : ℕ} {F F' : BilabelledGraph k l} (e : Iso F F') :
    F.toSimpleGraph ≃g F'.toSimpleGraph where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp [toSimpleGraph, e.map_adj_iff']

lemma Iso.isSimple_iff {k l : ℕ} {F F' : BilabelledGraph k l} (e : Iso F F') :
    F.IsSimple ↔ F'.IsSimple := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have := h (e.toEquiv.symm w)
    rwa [← e.map_adj_iff', Equiv.apply_symm_apply] at this
  · have := h (e.toEquiv v)
    rwa [e.map_adj_iff'] at this

lemma permAct_permAct {t : ℕ} (σ τ : Equiv.Perm (Fin (2 * t))) (F : BilabelledGraph t t) :
    permAct τ (permAct σ F) = permAct (σ * τ) F := by
  cases F with
  | mk V fin g inL outL =>
    dsimp [permAct]
    congr 1
    · ext i; simp [splitLeft, concatTuple_split]
    · ext j; simp [splitRight, concatTuple_split]

lemma homTensor_soe {k l : ℕ} {V : Type*} [Fintype V] (F : BilabelledGraph k l)
    (G : SimpleGraph V) :
    (∑ x : Fin k → V, ∑ y : Fin l → V, homTensor F G x y) = (F.graph.homCount G : ℂ) := by
  classical
  let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex
  have : Finite (F.graph.Hom G) := by
    have hinj : Function.Injective (fun h : F.graph.Hom G ↦ (h : F.Vertex → V)) :=
      DFunLike.coe_injective
    exact Finite.of_injective _ hinj
  let _ : Fintype (F.graph.Hom G) := Fintype.ofFinite _
  let e : (Σ p : (Fin k → V) × (Fin l → V),
      {h : F.graph.Hom G // (∀ i, h (F.inLabel i) = p.1 i) ∧
        (∀ j, h (F.outLabel j) = p.2 j)}) ≃ F.graph.Hom G :=
    { toFun := fun ⟨_, h⟩ ↦ h.1
      invFun := fun h ↦ ⟨(fun i ↦ h (F.inLabel i), fun j ↦ h (F.outLabel j)),
        ⟨h, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
      left_inv := fun ⟨⟨x, y⟩, ⟨h, hx, hy⟩⟩ ↦ by
        have hxy : (fun i ↦ h (F.inLabel i), fun j ↦ h (F.outLabel j)) = (x, y) :=
          Prod.ext (funext hx) (funext hy)
        cases hxy; rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Nat.card (F.graph.Hom G) =
      ∑ x : Fin k → V, ∑ y : Fin l → V,
        Nat.card {h : F.graph.Hom G //
          (∀ i, h (F.inLabel i) = x i) ∧ (∀ j, h (F.outLabel j) = y j)} := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    simp only [Fintype.card_sigma, Fintype.sum_prod_type]
    congr 1; ext x; congr 1; ext y; rw [Nat.card_eq_fintype_card]
  rw [LoopGraph.homCount, hcard]
  push_cast
  rfl

lemma homTensor_trace {t : ℕ} {V : Type*} [Fintype V] (F : BilabelledGraph t t)
    (G : SimpleGraph V) :
    (homTensor F G).trace = (F.traceGraph.homCount G : ℂ) := by
  classical
  let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex
  have : Finite (F.graph.Hom G) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype (F.graph.Hom G) := Fintype.ofFinite _
  have : Finite (F.traceGraph.Hom G) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype (F.traceGraph.Hom G) := Fintype.ofFinite _
  let equivHom : F.traceGraph.Hom G ≃
      Σ x : Fin t → V,
        {h : F.graph.Hom G // (∀ i, h (F.inLabel i) = x i) ∧ (∀ j, h (F.outLabel j) = x j)} :=
    { toFun := fun f ↦
        ⟨fun i ↦ f (Quotient.mk (traceSetoid F) (F.inLabel i)),
          ⟨⟨fun v ↦ f (Quotient.mk (traceSetoid F) v),
            fun hab ↦ f.map_adj ⟨_, _, rfl, rfl, hab⟩⟩,
          fun _ ↦ rfl,
          fun j ↦ congrArg f (Quotient.sound (Relation.EqvGen.rel _ _ ⟨j, rfl, rfl⟩)).symm⟩⟩
      invFun := fun ⟨x, ⟨h, hi, ho⟩⟩ ↦
        have hinv : ∀ a b : F.Vertex, (traceSetoid F).r a b → h a = h b := by
          intro a b hab
          change Relation.EqvGen _ a b at hab
          induction hab with
          | rel _ _ hrel =>
            rcases hrel with ⟨i, rfl, rfl⟩
            exact (hi i).trans (ho i).symm
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        ⟨Quotient.lift h hinv,
          by
            rintro ⟨a⟩ ⟨b⟩ ⟨u, v, ha, hb, huv⟩
            have ha' : h a = h u := hinv _ _ (Quotient.exact ha).symm
            have hb' : h b = h v := hinv _ _ (Quotient.exact hb).symm
            change G.Adj (h a) (h b)
            rw [ha', hb']; exact h.map_adj huv⟩
      left_inv := fun f ↦ by ext ⟨v⟩; rfl
      right_inv := fun ⟨x, ⟨h, hi, ho⟩⟩ ↦ by
        have hx : (fun i ↦ h (F.inLabel i)) = x := funext hi
        cases hx; rfl }
  have hcard : Nat.card (F.traceGraph.Hom G) =
      ∑ x : Fin t → V,
        Nat.card {h : F.graph.Hom G //
          (∀ i, h (F.inLabel i) = x i) ∧ (∀ j, h (F.outLabel j) = x j)} := by
    rw [Nat.card_congr equivHom, Nat.card_eq_fintype_card, Fintype.card_sigma]
    congr 1; ext x; rw [Nat.card_eq_fintype_card]
  rw [LoopGraph.homCount, hcard]
  push_cast
  rfl

lemma homTensor_permAct {t : ℕ} {V : Type*} (σ : Equiv.Perm (Fin (2 * t)))
    (F : BilabelledGraph t t) (G : SimpleGraph V) :
    homTensor (permAct σ F) G = permActMatrix σ (homTensor F G) := by
  ext x y
  simp only [homTensor_apply, permActMatrix_apply]
  congr 1
  refine Nat.card_congr ?_
  have hiff (h : F.graph.Hom G) :
      ((∀ i, h ((permAct σ F).inLabel i) = x i) ∧
        (∀ j, h ((permAct σ F).outLabel j) = y j)) ↔
      ((∀ i, h (F.inLabel i) = splitLeft (fun k ↦ concatTuple x y (σ⁻¹ k)) i) ∧
        (∀ j, h (F.outLabel j) = splitRight (fun k ↦ concatTuple x y (σ⁻¹ k)) j)) := by
    constructor
    · rintro ⟨hi, ho⟩
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have h1 : h (concatTuple F.inLabel F.outLabel (σ (σ⁻¹ (joinFin t (.inl i))))) =
            concatTuple x y (σ⁻¹ (joinFin t (.inl i))) := by
          rcases hs : (joinFin t).symm (σ⁻¹ (joinFin t (.inl i))) with a | b
          · have hinv : σ⁻¹ (joinFin t (.inl i)) = joinFin t (.inl a) :=
              (Equiv.symm_apply_eq (joinFin t)).mp hs
            rw [hinv]; simpa [permAct, splitLeft] using hi a
          · have hinv : σ⁻¹ (joinFin t (.inl i)) = joinFin t (.inr b) :=
              (Equiv.symm_apply_eq (joinFin t)).mp hs
            rw [hinv]; simpa [permAct, splitRight] using ho b
        simpa [splitLeft] using h1
      · have h1 : h (concatTuple F.inLabel F.outLabel (σ (σ⁻¹ (joinFin t (.inr j))))) =
            concatTuple x y (σ⁻¹ (joinFin t (.inr j))) := by
          rcases hs : (joinFin t).symm (σ⁻¹ (joinFin t (.inr j))) with a | b
          · have hinv : σ⁻¹ (joinFin t (.inr j)) = joinFin t (.inl a) :=
              (Equiv.symm_apply_eq (joinFin t)).mp hs
            rw [hinv]; simpa [permAct, splitLeft] using hi a
          · have hinv : σ⁻¹ (joinFin t (.inr j)) = joinFin t (.inr b) :=
              (Equiv.symm_apply_eq (joinFin t)).mp hs
            rw [hinv]; simpa [permAct, splitRight] using ho b
        simpa [splitRight] using h1
    · rintro ⟨hi, ho⟩
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have h1 : h (concatTuple F.inLabel F.outLabel (σ (joinFin t (.inl i)))) =
            concatTuple x y (σ⁻¹ (σ (joinFin t (.inl i)))) := by
          rcases hs : (joinFin t).symm (σ (joinFin t (.inl i))) with a | b
          · have hs' : σ (joinFin t (.inl i)) = joinFin t (.inl a) :=
              (Equiv.symm_apply_eq (joinFin t)).mp hs
            rw [hs']; simpa [splitLeft] using hi a
          · have hs' : σ (joinFin t (.inl i)) = joinFin t (.inr b) :=
              (Equiv.symm_apply_eq (joinFin t)).mp hs
            rw [hs']; simpa [splitRight] using ho b
        simpa [permAct, splitLeft] using h1
      · have h1 : h (concatTuple F.inLabel F.outLabel (σ (joinFin t (.inr j)))) =
            concatTuple x y (σ⁻¹ (σ (joinFin t (.inr j)))) := by
          rcases hs : (joinFin t).symm (σ (joinFin t (.inr j))) with a | b
          · have hs' : σ (joinFin t (.inr j)) = joinFin t (.inl a) :=
              (Equiv.symm_apply_eq (joinFin t)).mp hs
            rw [hs']; simpa [splitLeft] using hi a
          · have hs' : σ (joinFin t (.inr j)) = joinFin t (.inr b) :=
              (Equiv.symm_apply_eq (joinFin t)).mp hs
            rw [hs']; simpa [splitRight] using ho b
        simpa [permAct, splitRight] using h1
  exact Equiv.subtypeEquivRight hiff

lemma homTensor_swap {k l : ℕ} {V : Type*} (F : BilabelledGraph k l) (G : SimpleGraph V) :
    homTensor F.swap G = (homTensor F G)ᵀ := by
  ext y x
  simp only [homTensor_apply, Matrix.transpose_apply]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_comm)

lemma homTensor_swap_conjTranspose {k l : ℕ} {V : Type*} (F : BilabelledGraph k l)
    (G : SimpleGraph V) :
    homTensor F.swap G = (homTensor F G)ᴴ := by
  rw [homTensor_swap]
  ext x y
  simp [homTensor_apply, Matrix.conjTranspose_apply]

lemma homTensor_series {k l m : ℕ} {V : Type*} [Fintype V]
    (F₁ : BilabelledGraph k l) (F₂ : BilabelledGraph l m) (G : SimpleGraph V) :
    homTensor (F₁.series F₂) G = homTensor F₁ G * homTensor F₂ G := by
  classical
  let _ : Fintype F₁.Vertex := Fintype.ofFinite F₁.Vertex
  let _ : Fintype F₂.Vertex := Fintype.ofFinite F₂.Vertex
  have : Finite (F₁.graph.Hom G) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite (F₂.graph.Hom G) := Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype (F₁.graph.Hom G) := Fintype.ofFinite _
  let _ : Fintype (F₂.graph.Hom G) := Fintype.ofFinite _
  ext x z
  rw [Matrix.mul_apply, homTensor_apply]
  let S (y : Fin l → V) :=
    {h : F₁.graph.Hom G // (∀ i, h (F₁.inLabel i) = x i) ∧ (∀ j, h (F₁.outLabel j) = y j)} ×
    {h : F₂.graph.Hom G // (∀ i, h (F₂.inLabel i) = y i) ∧ (∀ j, h (F₂.outLabel j) = z j)}
  let e : {h : (F₁.series F₂).graph.Hom G //
      (∀ i, h ((F₁.series F₂).inLabel i) = x i) ∧
      (∀ j, h ((F₁.series F₂).outLabel j) = z j)} ≃ Σ y : Fin l → V, S y :=
    { toFun := fun ⟨h, hx, hz⟩ ↦
        ⟨fun i ↦ h (Quotient.mk (seriesSetoid F₁ F₂) (.inl (F₁.outLabel i))),
          ⟨⟨⟨fun u ↦ h (Quotient.mk _ (.inl u)), fun hab ↦
              h.map_adj ⟨_, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, hab⟩⟩⟩,
            hx, fun _ ↦ rfl⟩,
          ⟨⟨fun v ↦ h (Quotient.mk _ (.inr v)), fun hab ↦
              h.map_adj ⟨_, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, hab⟩⟩⟩,
            fun i ↦ congrArg h (Quotient.sound
              (Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩)).symm, hz⟩⟩⟩
      invFun := fun ⟨y, ⟨⟨h₁, hx₁, hy₁⟩, ⟨h₂, hy₂, hz₂⟩⟩⟩ ↦
        have hinv : ∀ a b : F₁.Vertex ⊕ F₂.Vertex,
            (seriesSetoid F₁ F₂).r a b → Sum.elim h₁ h₂ a = Sum.elim h₁ h₂ b := by
          intro a b hab
          change Relation.EqvGen _ a b at hab
          induction hab with
          | rel _ _ r => rcases r with ⟨i, rfl, rfl⟩; exact (hy₁ i).trans (hy₂ i).symm
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
        ⟨⟨Quotient.lift (Sum.elim h₁ h₂) hinv,
          by
            rintro ⟨a⟩ ⟨b⟩ ⟨u, v, ha, hb, huv⟩
            have ha' : Sum.elim h₁ h₂ a = Sum.elim h₁ h₂ u := hinv _ _ (Quotient.exact ha).symm
            have hb' : Sum.elim h₁ h₂ b = Sum.elim h₁ h₂ v := hinv _ _ (Quotient.exact hb).symm
            change G.Adj (Sum.elim h₁ h₂ a) (Sum.elim h₁ h₂ b)
            rw [ha', hb']
            rcases huv with ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂, v₂, rfl, rfl, h2⟩
            · exact h₁.map_adj h1
            · exact h₂.map_adj h2⟩,
          hx₁, hz₂⟩
      left_inv := fun ⟨h, _, _⟩ ↦ by ext ⟨a⟩; cases a <;> rfl
      right_inv := fun ⟨y, ⟨⟨h₁, hx₁, hy₁⟩, ⟨h₂, hy₂, hz₂⟩⟩⟩ ↦ by
        have hy : (fun i ↦ h₁ (F₁.outLabel i)) = y := funext hy₁
        cases hy; rfl }
  have hcard : Nat.card {h : (F₁.series F₂).graph.Hom G //
      (∀ i, h ((F₁.series F₂).inLabel i) = x i) ∧
      (∀ j, h ((F₁.series F₂).outLabel j) = z j)} =
      ∑ y : Fin l → V, Nat.card (S y) := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    congr 1; ext y; rw [Nat.card_eq_fintype_card]
  rw [hcard]
  push_cast
  congr 1; ext y
  simp only [S, Nat.card_prod, Nat.cast_mul, homTensor_apply]

lemma homTensor_parallel {k l : ℕ} {V : Type*}
    (F₁ F₂ : BilabelledGraph k l) (G : SimpleGraph V) :
    homTensor (F₁.parallel F₂) G = homTensor F₁ G ⊙ homTensor F₂ G := by
  ext x y
  simp only [Matrix.hadamard_apply, homTensor_apply]
  let S :=
    {h : F₁.graph.Hom G // (∀ i, h (F₁.inLabel i) = x i) ∧ (∀ j, h (F₁.outLabel j) = y j)} ×
    {h : F₂.graph.Hom G // (∀ i, h (F₂.inLabel i) = x i) ∧ (∀ j, h (F₂.outLabel j) = y j)}
  let e : {h : (F₁.parallel F₂).graph.Hom G //
      (∀ i, h ((F₁.parallel F₂).inLabel i) = x i) ∧
      (∀ j, h ((F₁.parallel F₂).outLabel j) = y j)} ≃ S :=
    { toFun := fun ⟨h, hx, hy⟩ ↦
        ⟨⟨⟨fun u ↦ h (Quotient.mk _ (.inl u)), fun hab ↦
            h.map_adj ⟨_, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, hab⟩⟩⟩, hx, hy⟩,
        ⟨⟨fun v ↦ h (Quotient.mk _ (.inr v)), fun hab ↦
            h.map_adj ⟨_, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, hab⟩⟩⟩,
          fun i ↦ (congrArg h (Quotient.sound
            (Relation.EqvGen.rel _ _ (Or.inl ⟨i, rfl, rfl⟩)))).symm.trans (hx i),
          fun j ↦ (congrArg h (Quotient.sound
            (Relation.EqvGen.rel _ _ (Or.inr ⟨j, rfl, rfl⟩)))).symm.trans (hy j)⟩⟩
      invFun := fun ⟨⟨h₁, hx₁, hy₁⟩, ⟨h₂, hx₂, hy₂⟩⟩ ↦
        have hinv : ∀ a b : F₁.Vertex ⊕ F₂.Vertex,
            (parallelSetoid F₁ F₂).r a b → Sum.elim h₁ h₂ a = Sum.elim h₁ h₂ b := by
          intro a b hab
          change Relation.EqvGen _ a b at hab
          induction hab with
          | rel _ _ r =>
            rcases r with ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
            · exact (hx₁ i).trans (hx₂ i).symm
            · exact (hy₁ j).trans (hy₂ j).symm
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
        ⟨⟨Quotient.lift (Sum.elim h₁ h₂) hinv,
          by
            rintro ⟨a⟩ ⟨b⟩ ⟨u, v, ha, hb, huv⟩
            have ha' : Sum.elim h₁ h₂ a = Sum.elim h₁ h₂ u := hinv _ _ (Quotient.exact ha).symm
            have hb' : Sum.elim h₁ h₂ b = Sum.elim h₁ h₂ v := hinv _ _ (Quotient.exact hb).symm
            change G.Adj (Sum.elim h₁ h₂ a) (Sum.elim h₁ h₂ b)
            rw [ha', hb']
            rcases huv with ⟨u₁, v₁, rfl, rfl, h1⟩ | ⟨u₂, v₂, rfl, rfl, h2⟩
            · exact h₁.map_adj h1
            · exact h₂.map_adj h2⟩,
          hx₁, hy₁⟩
      left_inv := fun ⟨h, _, _⟩ ↦ by ext ⟨a⟩; cases a <;> rfl
      right_inv := fun ⟨⟨h₁, _, _⟩, ⟨h₂, _, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod]
  push_cast
  rfl

end BilabelledGraph

end Bilabelled

section AtomicAndLasserreClass

/-- The `(t, t)`-bilabelled atomic graph $\boldsymbol{J}$ on `2 * t` isolated labelled
vertices. -/
@[expose] def atomicJ (t : ℕ) : BilabelledGraph t t where
  Vertex := Fin (2 * t)
  finite := inferInstance
  graph := LoopGraph.bot (Fin (2 * t))
  inLabel i := joinFin t (.inl i)
  outLabel j := joinFin t (.inr j)

/-- The `(t, t)`-bilabelled atomic graph $\boldsymbol{A}^{ij}$ with a single edge between
label indices `i, j : Fin (2 * t)`. -/
@[expose] def atomicA (t : ℕ) (i j : Fin (2 * t)) : BilabelledGraph t t where
  Vertex := Fin (2 * t)
  finite := inferInstance
  graph :=
    { adj := fun a b ↦ (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      symm := by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        [exact .inr ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl⟩] }
  inLabel p := joinFin t (.inl p)
  outLabel q := joinFin t (.inr q)

/-- Setoid defining vertex identification in `atomicI`. -/
@[expose] def atomicISetoid (t : ℕ) (i j : Fin (2 * t)) : Setoid (Fin (2 * t)) :=
  Relation.EqvGen.setoid (fun a b ↦ a = i ∧ b = j)

/-- The `(t, t)`-bilabelled atomic graph $\boldsymbol{I}^{ij}$ identifying label indices `i` and
`j`. -/
@[expose] def atomicI (t : ℕ) (i j : Fin (2 * t)) : BilabelledGraph t t where
  Vertex := Quotient (atomicISetoid t i j)
  finite := Finite.of_surjective (Quotient.mk (atomicISetoid t i j))
    (fun q ↦ Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩)
  graph := LoopGraph.bot _
  inLabel p := Quotient.mk (atomicISetoid t i j) (joinFin t (.inl p))
  outLabel q := Quotient.mk (atomicISetoid t i j) (joinFin t (.inr q))

@[simp]
lemma atomicJ_inLabel (t : ℕ) (i : Fin t) :
    (atomicJ t).inLabel i = joinFin t (.inl i) := rfl

@[simp]
lemma atomicJ_outLabel (t : ℕ) (j : Fin t) :
    (atomicJ t).outLabel j = joinFin t (.inr j) := rfl

@[simp]
lemma atomicJ_adj (t : ℕ) (a b : Fin (2 * t)) :
    (atomicJ t).graph.adj a b ↔ False := Iff.rfl

@[simp]
lemma atomicA_inLabel (t : ℕ) (i j : Fin (2 * t)) (p : Fin t) :
    (atomicA t i j).inLabel p = joinFin t (.inl p) := rfl

@[simp]
lemma atomicA_outLabel (t : ℕ) (i j : Fin (2 * t)) (q : Fin t) :
    (atomicA t i j).outLabel q = joinFin t (.inr q) := rfl

lemma atomicA_adj (t : ℕ) (i j a b : Fin (2 * t)) :
    (atomicA t i j).graph.adj a b ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := Iff.rfl

@[simp]
lemma atomicI_inLabel (t : ℕ) (i j : Fin (2 * t)) (p : Fin t) :
    (atomicI t i j).inLabel p = Quotient.mk (atomicISetoid t i j) (joinFin t (.inl p)) := rfl

@[simp]
lemma atomicI_outLabel (t : ℕ) (i j : Fin (2 * t)) (q : Fin t) :
    (atomicI t i j).outLabel q = Quotient.mk (atomicISetoid t i j) (joinFin t (.inr q)) := rfl

@[simp]
lemma atomicI_adj (t : ℕ) (i j : Fin (2 * t)) (a b : (atomicI t i j).Vertex) :
    (atomicI t i j).graph.adj a b ↔ False := Iff.rfl

/-- A `(t, t)`-bilabelled graph is atomic if all of its vertices carry at least one label. -/
@[expose] def IsAtomic {t : ℕ} (F : BilabelledGraph t t) : Prop :=
  ∀ x : F.Vertex, x ∈ Set.range F.inLabel ∪ Set.range F.outLabel

lemma isAtomic_def {t : ℕ} (F : BilabelledGraph t t) :
    IsAtomic F = (∀ x : F.Vertex, x ∈ Set.range F.inLabel ∪ Set.range F.outLabel) := rfl

@[simp, grind =]
lemma isAtomic_iff {t : ℕ} {F : BilabelledGraph t t} :
    IsAtomic F ↔ ∀ x : F.Vertex, x ∈ Set.range F.inLabel ∪ Set.range F.outLabel := Iff.rfl

lemma isAtomic_atomicJ (t : ℕ) : IsAtomic (atomicJ t) := by
  intro x
  rcases h : (joinFin t).symm x with a | b
  · left; exact ⟨a, by simp [atomicJ, (Equiv.symm_apply_eq (joinFin t)).mp h]⟩
  · right; exact ⟨b, by simp [atomicJ, (Equiv.symm_apply_eq (joinFin t)).mp h]⟩

lemma isAtomic_atomicA (t : ℕ) (i j : Fin (2 * t)) : IsAtomic (atomicA t i j) := by
  intro x
  rcases h : (joinFin t).symm x with a | b
  · left; exact ⟨a, by simp [atomicA, (Equiv.symm_apply_eq (joinFin t)).mp h]⟩
  · right; exact ⟨b, by simp [atomicA, (Equiv.symm_apply_eq (joinFin t)).mp h]⟩

lemma isAtomic_atomicI (t : ℕ) (i j : Fin (2 * t)) : IsAtomic (atomicI t i j) := by
  rintro ⟨x⟩
  rcases h : (joinFin t).symm x with a | b
  · left
    exact ⟨a, congrArg (Quotient.mk (atomicISetoid t i j))
      ((Equiv.symm_apply_eq (joinFin t)).mp h).symm⟩
  · right
    exact ⟨b, congrArg (Quotient.mk (atomicISetoid t i j))
      ((Equiv.symm_apply_eq (joinFin t)).mp h).symm⟩

lemma isAtomic_parallel {t : ℕ} {F₁ F₂ : BilabelledGraph t t}
    (h₁ : IsAtomic F₁) (h₂ : IsAtomic F₂) : IsAtomic (F₁.parallel F₂) := by
  rintro ⟨a⟩
  rcases a with u | v
  · rcases h₁ u with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact .inl ⟨i, rfl⟩
    · exact .inr ⟨j, rfl⟩
  · rcases h₂ v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · left
      exact ⟨i, Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨i, rfl, rfl⟩))⟩
    · right
      exact ⟨j, Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨j, rfl, rfl⟩))⟩

lemma isAtomic_permAct {t : ℕ} (σ : Equiv.Perm (Fin (2 * t))) {F : BilabelledGraph t t}
    (hF : IsAtomic F) : IsAtomic (F.permAct σ) := by
  intro x
  rcases hF x with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨k, hk⟩ := (σ.surjective (joinFin t (.inl i)))
    rcases hjk : (joinFin t).symm k with a | b
    · have hk' : k = joinFin t (.inl a) := (Equiv.symm_apply_eq (joinFin t)).mp hjk
      left; refine ⟨a, ?_⟩
      change concatTuple F.inLabel F.outLabel (σ (joinFin t (.inl a))) = F.inLabel i
      rw [← hk', hk, concatTuple_inl]
    · have hk' : k = joinFin t (.inr b) := (Equiv.symm_apply_eq (joinFin t)).mp hjk
      right; refine ⟨b, ?_⟩
      change concatTuple F.inLabel F.outLabel (σ (joinFin t (.inr b))) = F.inLabel i
      rw [← hk', hk, concatTuple_inl]
  · obtain ⟨k, hk⟩ := (σ.surjective (joinFin t (.inr j)))
    rcases hjk : (joinFin t).symm k with a | b
    · have hk' : k = joinFin t (.inl a) := (Equiv.symm_apply_eq (joinFin t)).mp hjk
      left; refine ⟨a, ?_⟩
      change concatTuple F.inLabel F.outLabel (σ (joinFin t (.inl a))) = F.outLabel j
      rw [← hk', hk, concatTuple_inr]
    · have hk' : k = joinFin t (.inr b) := (Equiv.symm_apply_eq (joinFin t)).mp hjk
      right; refine ⟨b, ?_⟩
      change concatTuple F.inLabel F.outLabel (σ (joinFin t (.inr b))) = F.outLabel j
      rw [← hk', hk, concatTuple_inr]

@[simp]
lemma homTensor_atomicJ {t : ℕ} {V : Type*} (G : SimpleGraph V) (u v : Fin t → V) :
    (atomicJ t).homTensor G u v = 1 := by
  rw [BilabelledGraph.homTensor_apply]
  have huniq : Unique {h : (atomicJ t).graph.Hom G //
      (∀ i, h ((atomicJ t).inLabel i) = u i) ∧
      (∀ j, h ((atomicJ t).outLabel j) = v j)} :=
    { default :=
        ⟨⟨concatTuple u v, fun hab ↦ hab.elim⟩,
          fun i ↦ concatTuple_inl u v i, fun j ↦ concatTuple_inr u v j⟩
      uniq := fun ⟨h, hi, ho⟩ ↦ by
        ext x
        rcases hxy : (joinFin t).symm x with a | b
        · have hx : x = joinFin t (.inl a) := (Equiv.symm_apply_eq (joinFin t)).mp hxy
          rw [hx]; change h (joinFin t (.inl a)) = concatTuple u v (joinFin t (.inl a))
          rw [concatTuple_inl]; exact hi a
        · have hx : x = joinFin t (.inr b) := (Equiv.symm_apply_eq (joinFin t)).mp hxy
          rw [hx]; change h (joinFin t (.inr b)) = concatTuple u v (joinFin t (.inr b))
          rw [concatTuple_inr]; exact ho b }
  rw [Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ (huniq.uniq a).trans (huniq.uniq b).symm⟩, ⟨huniq.default⟩⟩, Nat.cast_one]

@[simp]
lemma homTensor_atomicA {t : ℕ} {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : Fin (2 * t)) (u v : Fin t → V) :
    (atomicA t i j).homTensor G u v =
      if G.Adj (concatTuple u v i) (concatTuple u v j) then 1 else 0 := by
  rw [BilabelledGraph.homTensor_apply]
  by_cases hadj : G.Adj (concatTuple u v i) (concatTuple u v j)
  · simp only [hadj, ↓reduceIte]
    have huniq : Unique {h : (atomicA t i j).graph.Hom G //
        (∀ p, h ((atomicA t i j).inLabel p) = u p) ∧
        (∀ q, h ((atomicA t i j).outLabel q) = v q)} :=
      { default :=
          ⟨⟨concatTuple u v, fun {a b} hab ↦ by
              rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [ha, hb]; exact hadj
              · rw [ha, hb]; exact hadj.symm⟩,
            fun p ↦ concatTuple_inl u v p, fun q ↦ concatTuple_inr u v q⟩
        uniq := fun ⟨h, hi, ho⟩ ↦ by
          ext x
          rcases hxy : (joinFin t).symm x with a | b
          · have hx : x = joinFin t (.inl a) := (Equiv.symm_apply_eq (joinFin t)).mp hxy
            rw [hx]; change h (joinFin t (.inl a)) = concatTuple u v (joinFin t (.inl a))
            rw [concatTuple_inl]; exact hi a
          · have hx : x = joinFin t (.inr b) := (Equiv.symm_apply_eq (joinFin t)).mp hxy
            rw [hx]; change h (joinFin t (.inr b)) = concatTuple u v (joinFin t (.inr b))
            rw [concatTuple_inr]; exact ho b }
    rw [Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b ↦ (huniq.uniq a).trans (huniq.uniq b).symm⟩, ⟨huniq.default⟩⟩, Nat.cast_one]
  · simp only [hadj, ↓reduceIte]
    have hemp : IsEmpty {h : (atomicA t i j).graph.Hom G //
        (∀ p, h ((atomicA t i j).inLabel p) = u p) ∧
        (∀ q, h ((atomicA t i j).outLabel q) = v q)} := by
      refine ⟨fun ⟨h, hi, ho⟩ ↦ hadj ?_⟩
      have hval : ∀ x : Fin (2 * t), h x = concatTuple u v x := by
        intro x
        rcases hxy : (joinFin t).symm x with a | b
        · have hx : x = joinFin t (.inl a) := (Equiv.symm_apply_eq (joinFin t)).mp hxy
          rw [hx, concatTuple_inl]; exact hi a
        · have hx : x = joinFin t (.inr b) := (Equiv.symm_apply_eq (joinFin t)).mp hxy
          rw [hx, concatTuple_inr]; exact ho b
      rw [← hval i, ← hval j]
      exact h.map_adj (.inl ⟨rfl, rfl⟩)
    rw [@Nat.card_of_isEmpty _ hemp, Nat.cast_zero]

@[simp]
lemma homTensor_atomicI {t : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (i j : Fin (2 * t)) (u v : Fin t → V) :
    (atomicI t i j).homTensor G u v =
      if concatTuple u v i = concatTuple u v j then 1 else 0 := by
  rw [BilabelledGraph.homTensor_apply]
  by_cases heq : concatTuple u v i = concatTuple u v j
  · simp only [heq, ↓reduceIte]
    have huniq : Unique {h : (atomicI t i j).graph.Hom G //
        (∀ p, h ((atomicI t i j).inLabel p) = u p) ∧
        (∀ q, h ((atomicI t i j).outLabel q) = v q)} :=
      { default :=
          ⟨⟨Quotient.lift (concatTuple u v) (by
              intro a b hab
              dsimp only [HasEquiv.Equiv, Setoid.r, atomicISetoid,
                Relation.EqvGen.setoid] at hab
              induction hab with
              | rel _ _ r => rcases r with ⟨rfl, rfl⟩; exact heq
              | refl _ => rfl
              | symm _ _ _ ih => exact ih.symm
              | trans _ _ _ _ _ i1 i2 => exact i1.trans i2),
            fun hab ↦ hab.elim⟩,
          fun p ↦ concatTuple_inl u v p, fun q ↦ concatTuple_inr u v q⟩
        uniq := fun ⟨h, hi, ho⟩ ↦ by
          ext ⟨x⟩
          rcases hxy : (joinFin t).symm x with a | b
          · have hx : x = joinFin t (.inl a) := (Equiv.symm_apply_eq (joinFin t)).mp hxy
            rw [hx]; change h (Quotient.mk (atomicISetoid t i j) (joinFin t (.inl a))) =
              concatTuple u v (joinFin t (.inl a))
            rw [concatTuple_inl]; exact hi a
          · have hx : x = joinFin t (.inr b) := (Equiv.symm_apply_eq (joinFin t)).mp hxy
            rw [hx]; change h (Quotient.mk (atomicISetoid t i j) (joinFin t (.inr b))) =
              concatTuple u v (joinFin t (.inr b))
            rw [concatTuple_inr]; exact ho b }
    rw [Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b ↦ (huniq.uniq a).trans (huniq.uniq b).symm⟩, ⟨huniq.default⟩⟩, Nat.cast_one]
  · simp only [heq, ↓reduceIte]
    have hemp : IsEmpty {h : (atomicI t i j).graph.Hom G //
        (∀ p, h ((atomicI t i j).inLabel p) = u p) ∧
        (∀ q, h ((atomicI t i j).outLabel q) = v q)} := by
      refine ⟨fun ⟨h, hi, ho⟩ ↦ heq ?_⟩
      have hval : ∀ x : Fin (2 * t),
          h (Quotient.mk (atomicISetoid t i j) x) = concatTuple u v x := by
        intro x
        rcases hxy : (joinFin t).symm x with a | b
        · have hx : x = joinFin t (.inl a) := (Equiv.symm_apply_eq (joinFin t)).mp hxy
          rw [hx, concatTuple_inl]; exact hi a
        · have hx : x = joinFin t (.inr b) := (Equiv.symm_apply_eq (joinFin t)).mp hxy
          rw [hx, concatTuple_inr]; exact ho b
      rw [← hval i, ← hval j]
      exact congrArg h (Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩))
    rw [@Nat.card_of_isEmpty _ hemp, Nat.cast_zero]

/-- The class $\mathcal{L}_t^+$ of `(t, t)`-bilabelled graphs generated by atomic graphs under
series composition, parallel composition, label permutation, and bilabelled isomorphism. -/
inductive InLasserrePlus (t : ℕ) : BilabelledGraph t t → Prop where
  | atomic {F : BilabelledGraph t t} : IsAtomic F → InLasserrePlus t F
  | series {F₁ F₂ : BilabelledGraph t t} :
      InLasserrePlus t F₁ → InLasserrePlus t F₂ → InLasserrePlus t (F₁.series F₂)
  | parallel {F₁ F₂ : BilabelledGraph t t} :
      InLasserrePlus t F₁ → InLasserrePlus t F₂ → InLasserrePlus t (F₁.parallel F₂)
  | permAct (σ : Equiv.Perm (Fin (2 * t))) {F : BilabelledGraph t t} :
      InLasserrePlus t F → InLasserrePlus t (F.permAct σ)
  | iso {F F' : BilabelledGraph t t} :
      F.Iso F' → InLasserrePlus t F → InLasserrePlus t F'

/-- The class $\mathcal{L}_t$ of `(t, t)`-bilabelled graphs generated by atomic graphs under
series composition, parallel composition with atomic graphs, label permutation, and
bilabelled isomorphism. -/
inductive InLasserre (t : ℕ) : BilabelledGraph t t → Prop where
  | atomic {F : BilabelledGraph t t} : IsAtomic F → InLasserre t F
  | series {F₁ F₂ : BilabelledGraph t t} :
      InLasserre t F₁ → InLasserre t F₂ → InLasserre t (F₁.series F₂)
  | parallelAtomic {A F : BilabelledGraph t t} :
      IsAtomic A → InLasserre t F → InLasserre t (A.parallel F)
  | permAct (σ : Equiv.Perm (Fin (2 * t))) {F : BilabelledGraph t t} :
      InLasserre t F → InLasserre t (F.permAct σ)
  | iso {F F' : BilabelledGraph t t} :
      F.Iso F' → InLasserre t F → InLasserre t F'

lemma InLasserre.toPlus {t : ℕ} {F : BilabelledGraph t t} (h : InLasserre t F) :
    InLasserrePlus t F := by
  induction h with
  | atomic hA => exact .atomic hA
  | series _ _ ih1 ih2 => exact .series ih1 ih2
  | parallelAtomic hA _ ih => exact .parallel (.atomic hA) ih
  | permAct σ _ ih => exact .permAct σ ih
  | iso e _ ih => exact .iso e ih

lemma InLasserre.swap {t : ℕ} {F : BilabelledGraph t t} (h : InLasserre t F) :
    InLasserre t F.swap := by
  refine .iso (F := F.permAct (swapPerm t)) (F' := F.swap)
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl, fun i ↦ ?_, fun j ↦ ?_⟩
    (.permAct (swapPerm t) h)
  · simp [BilabelledGraph.permAct, splitLeft]; rfl
  · simp [BilabelledGraph.permAct, splitRight]; rfl

lemma InLasserrePlus.swap {t : ℕ} {F : BilabelledGraph t t} (h : InLasserrePlus t F) :
    InLasserrePlus t F.swap := by
  refine .iso (F := F.permAct (swapPerm t)) (F' := F.swap)
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl, fun i ↦ ?_, fun j ↦ ?_⟩
    (.permAct (swapPerm t) h)
  · simp [BilabelledGraph.permAct, splitLeft]; rfl
  · simp [BilabelledGraph.permAct, splitRight]; rfl

/-- Homomorphism indistinguishability over a family of `(t, t)`-bilabelled graphs. -/
@[expose] def HomIndistBilabelled {t : ℕ} (S : BilabelledGraph t t → Prop)
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ F : BilabelledGraph t t, S F → F.graph.homCount G = F.graph.homCount H

lemma homIndistBilabelled_def {t : ℕ} (S : BilabelledGraph t t → Prop)
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    HomIndistBilabelled S G H =
      (∀ F : BilabelledGraph t t, S F → F.graph.homCount G = F.graph.homCount H) := rfl

/-- Unlabelled simple graphs underlying a class `S` of `(t, t)`-bilabelled graphs (including the
empty graph so the class is minor-closed and union-closed without changing homomorphism
indistinguishability). -/
@[expose] def UnderlyingSimple {t : ℕ} (S : BilabelledGraph t t → Prop)
    {U : Type} (F : SimpleGraph U) : Prop :=
  IsEmpty U ∨ ∃ B : BilabelledGraph t t, S B ∧ B.IsSimple ∧ Nonempty (F ≃g B.toSimpleGraph)

lemma UnderlyingSimple.of_iso {t : ℕ} {S : BilabelledGraph t t → Prop}
    {U U' : Type} {F : SimpleGraph U} {F' : SimpleGraph U'}
    (e : F' ≃g F) (hF : UnderlyingSimple S F) : UnderlyingSimple S F' := by
  rcases hF with hU | ⟨B, hB, hsimp, ⟨eB⟩⟩
  · exact .inl ⟨fun u' ↦ hU.false (e u')⟩
  · exact .inr ⟨B, hB, hsimp, ⟨e.trans eB⟩⟩

lemma homIndistSimple_underlyingSimple_iff {t : ℕ} (S : BilabelledGraph t t → Prop)
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    HomIndistSimple (UnderlyingSimple S) G H ↔ HomIndistBilabelled S G H := by
  constructor
  · intro h B hB
    by_cases hsimp : B.IsSimple
    · rw [LoopGraph.homCount_eq_card_simpleGraphHom hsimp,
        LoopGraph.homCount_eq_card_simpleGraphHom hsimp]
      exact h B.toSimpleGraph (.inr ⟨B, hB, hsimp, ⟨SimpleGraph.Iso.refl⟩⟩)
    · rw [LoopGraph.homCount_eq_zero_of_not_isSimple hsimp,
        LoopGraph.homCount_eq_zero_of_not_isSimple hsimp]
  · intro h U hfin F hF
    rcases hF with hU | ⟨B, hB, hsimp, ⟨e⟩⟩
    · have huniq1 : Unique (F →g G) :=
        { default := ⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩
          uniq := fun f ↦ by ext a; exact isEmptyElim a }
      have huniq2 : Unique (F →g H) :=
        { default := ⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩
          uniq := fun f ↦ by ext a; exact isEmptyElim a }
      exact (Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun a b ↦ (huniq1.uniq a).trans (huniq1.uniq b).symm⟩, ⟨huniq1.default⟩⟩).trans
        (Nat.card_eq_one_iff_unique.mpr
          ⟨⟨fun a b ↦ (huniq2.uniq a).trans (huniq2.uniq b).symm⟩, ⟨huniq2.default⟩⟩).symm
    · have hIsoG : Nat.card (F →g G) = Nat.card (B.toSimpleGraph →g G) :=
        Nat.card_congr
          { toFun := fun f ↦ f.comp e.symm.toHom
            invFun := fun g ↦ g.comp e.toHom
            left_inv := fun f ↦ by ext u; simp
            right_inv := fun g ↦ by ext b; simp }
      have hIsoH : Nat.card (F →g H) = Nat.card (B.toSimpleGraph →g H) :=
        Nat.card_congr
          { toFun := fun f ↦ f.comp e.symm.toHom
            invFun := fun g ↦ g.comp e.toHom
            left_inv := fun f ↦ by ext u; simp
            right_inv := fun g ↦ by ext b; simp }
      rw [hIsoG, hIsoH]
      change Nat.card (B.graph.toSimpleGraph →g G) = Nat.card (B.graph.toSimpleGraph →g H)
      rw [← LoopGraph.homCount_eq_card_simpleGraphHom hsimp,
        ← LoopGraph.homCount_eq_card_simpleGraphHom hsimp]
      exact h B hB

end AtomicAndLasserreClass

end Papers.arxiv_2302_10538
