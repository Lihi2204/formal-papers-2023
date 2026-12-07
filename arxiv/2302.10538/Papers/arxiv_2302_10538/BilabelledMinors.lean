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

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2302_10538.Bilabelled

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.OfMap

/-!
# Bilabelled Minors, Unlabelling/Labelling, and Parallel Composition

This module formalizes bilabelled graph minors (`BilabelledGraph.IsMinor`), the minor unlabelling
and labelling lemmas (`lem:mul`, `lem:mll`), and the minor parallel composition lemma (`lem:mppl`).
Series composition (`lem:mpl`) and minor-closedness of $\mathcal{L}_t$ and $\mathcal{L}_t^+$
(`lem:minor-closed`) are developed in `Papers.arxiv_2302_10538.LasserreMinors` and
`Papers.arxiv_2302_10538.UnderlyingMinors`.

## Main declarations

* `Papers.arxiv_2302_10538.LoopGraph.contractEdge`, `LoopGraph.deleteEdge`,
  `LoopGraph.deleteEdges`, `LoopGraph.deleteLoops`: minor operations on `LoopGraph`.
* `Papers.arxiv_2302_10538.BilabelledGraph.contractEdge`, `BilabelledGraph.deleteEdge`,
  `BilabelledGraph.deleteUnlabelled`, `BilabelledGraph.IsMinorStep`,
  `Papers.arxiv_2302_10538.BilabelledGraph.IsMinor`: bilabelled minor operations and closure.
* `Papers.arxiv_2302_10538.isAtomic_of_isMinor`,
  `Papers.arxiv_2302_10538.isMinor_toSimpleGraph_of_bilabelledMinor`,
  `Papers.arxiv_2302_10538.exists_bilabelledMinor_of_simpleGraph_isMinor`: Example 4.11
  (`ex:atomic-minor`), Lemma 4.12 (`lem:mul`), and Lemma 4.13 (`lem:mll`).
* `Papers.arxiv_2302_10538.isMinor_parallel_of_isMinor`,
  `Papers.arxiv_2302_10538.exists_parallel_iso_of_isMinor_parallel`: Lemma 4.14 (`lem:mppl`).

## Source correspondence

Corresponds to Section 4.2 (Definition 4.10 / `def:bminor`, Example 4.11 / `ex:atomic-minor`,
Lemmas 4.12, 4.13, 4.14 / `lem:mul`, `lem:mll`, `lem:mppl`) of `final-theoretics.tex`
(`arXiv:2302.10538v3`).

Note on Lemma 4.14 (1) (`lem:mppl`): contraction removes the contracted edge without creating a
self-loop, so parallel edges can collapse (`not_isMinor_atomicI_parallel_atomicA`); the repaired
statement holds assuming `(M₁.parallel M₂).IsSimple`.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

section MinorOperations

namespace LoopGraph

/-- Contract `s(u, v)` in a `LoopGraph`, excluding `s(x, y) = s(u, v)` so `IsSimple` holds. -/
@[expose] def contractEdge {V : Type*} (F : LoopGraph V) (u v : V) :
    LoopGraph (Quotient (edgeSetoid s(u, v))) :=
  ⟨fun c₁ c₂ ↦ ∃ x y : V, contractProj s(u, v) x = c₁ ∧ contractProj s(u, v) y = c₂ ∧
      F.adj x y ∧ s(x, y) ≠ s(u, v),
   fun ⟨x, y, hx, hy, h, hne⟩ ↦ ⟨y, x, hy, hx, F.symm h, fun e ↦ hne (Sym2.eq_swap.trans e)⟩⟩

lemma contractEdge_adj {V : Type*} (F : LoopGraph V) (u v : V)
    (c₁ c₂ : Quotient (edgeSetoid s(u, v))) :
    (F.contractEdge u v).adj c₁ c₂ ↔ ∃ x y : V, contractProj s(u, v) x = c₁ ∧
      contractProj s(u, v) y = c₂ ∧ F.adj x y ∧ s(x, y) ≠ s(u, v) := Iff.rfl

lemma isSimple_contractEdge {V : Type*} {F : LoopGraph V} (hF : F.IsSimple) (u v : V) :
    (F.contractEdge u v).IsSimple := fun _ ⟨x, _, hx, hy, hadj, hne⟩ ↦
  (contractProj_eq_iff.mp (hx.trans hy.symm)).elim (fun h ↦ hF x (h ▸ hadj)) hne

lemma toSimpleGraph_contractEdge {V : Type*} (F : LoopGraph V) (u v : V) :
    (F.contractEdge u v).toSimpleGraph = F.toSimpleGraph.contractEdge s(u, v) := by
  ext c₁ c₂; simp only [toSimpleGraph_adj, contractEdge_adj, contractEdge_adj_iff]
  exact ⟨fun ⟨hne, x, y, hx, hy, hadj, _⟩ ↦
      ⟨hne, x, y, ⟨fun hxy ↦ hne (hx.symm.trans (congrArg _ hxy |>.trans hy)), hadj⟩, hx, hy⟩,
    fun ⟨hne, x, y, ⟨_, hadj⟩, hx, hy⟩ ↦ ⟨hne, x, y, hx, hy, hadj, fun hp ↦
      hne (hx.symm.trans ((contractProj_eq_iff.mpr (.inr hp)).trans hy))⟩⟩

/-- Delete the unordered pair `s(u, v)` from a `LoopGraph`. -/
@[expose] def deleteEdge {V : Type*} (F : LoopGraph V) (u v : V) : LoopGraph V :=
  ⟨fun x y ↦ F.adj x y ∧ s(x, y) ≠ s(u, v),
   fun ⟨h, hne⟩ ↦ ⟨F.symm h, fun heq ↦ hne (Sym2.eq_swap.trans heq)⟩⟩

@[simp] lemma deleteEdge_adj {V : Type*} (F : LoopGraph V) (u v x y : V) :
    (F.deleteEdge u v).adj x y ↔ F.adj x y ∧ s(x, y) ≠ s(u, v) := Iff.rfl

lemma isSimple_deleteEdge {V : Type*} {F : LoopGraph V} (hF : F.IsSimple) (u v : V) :
    (F.deleteEdge u v).IsSimple := fun x h ↦ hF x h.1

lemma toSimpleGraph_deleteEdge {V : Type*} (F : LoopGraph V) (u v x y : V) :
    (F.deleteEdge u v).toSimpleGraph.Adj x y ↔ F.toSimpleGraph.Adj x y ∧ s(x, y) ≠ s(u, v) := by
  simp only [toSimpleGraph_adj, deleteEdge_adj]; tauto

/-- Retain only those edges `s(x, y)` of a `LoopGraph` satisfying `P`. -/
@[expose] def deleteEdges {V : Type*} (F : LoopGraph V) (P : Sym2 V → Prop) : LoopGraph V :=
  ⟨fun x y ↦ F.adj x y ∧ P s(x, y), fun ⟨h, hp⟩ ↦ ⟨F.symm h, Sym2.eq_swap ▸ hp⟩⟩

@[simp] lemma deleteEdges_adj {V : Type*} (F : LoopGraph V) (P : Sym2 V → Prop) (x y : V) :
    (F.deleteEdges P).adj x y ↔ F.adj x y ∧ P s(x, y) := Iff.rfl

lemma isSimple_deleteEdges {V : Type*} {F : LoopGraph V} (hF : F.IsSimple)
    (P : Sym2 V → Prop) : (F.deleteEdges P).IsSimple := fun x h ↦ hF x h.1

/-- Delete all self-loops of a `LoopGraph`. -/
@[expose]
def deleteLoops {V : Type*} (F : LoopGraph V) : LoopGraph V := ofSimpleGraph F.toSimpleGraph

@[simp] lemma deleteLoops_adj {V : Type*} (F : LoopGraph V) (x y : V) :
    F.deleteLoops.adj x y ↔ x ≠ y ∧ F.adj x y := Iff.rfl

lemma isSimple_deleteLoops {V : Type*} (F : LoopGraph V) : F.deleteLoops.IsSimple :=
  isSimple_ofSimpleGraph F.toSimpleGraph

@[simp] lemma toSimpleGraph_deleteLoops {V : Type*} (F : LoopGraph V) :
    F.deleteLoops.toSimpleGraph = F.toSimpleGraph := toSimpleGraph_ofSimpleGraph F.toSimpleGraph

end LoopGraph

namespace BilabelledGraph

/-- Contract the edge `s(u, v)` in a bilabelled graph, projecting labels along the quotient. -/
@[expose]
def contractEdge {k l : ℕ} (F : BilabelledGraph k l) (u v : F.Vertex) : BilabelledGraph k l :=
  ⟨Quotient (edgeSetoid s(u, v)),
   have := F.finite; Finite.of_surjective (contractProj s(u, v))
     (fun q ↦ Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩),
   F.graph.contractEdge u v, fun i ↦ contractProj s(u, v) (F.inLabel i),
   fun j ↦ contractProj s(u, v) (F.outLabel j)⟩

@[simp] lemma contractEdge_inLabel {k l : ℕ} (F : BilabelledGraph k l) (u v : F.Vertex)
    (i : Fin k) : (F.contractEdge u v).inLabel i = contractProj s(u, v) (F.inLabel i) := rfl

@[simp] lemma contractEdge_outLabel {k l : ℕ} (F : BilabelledGraph k l) (u v : F.Vertex)
    (j : Fin l) : (F.contractEdge u v).outLabel j = contractProj s(u, v) (F.outLabel j) := rfl

lemma isSimple_contractEdge {k l : ℕ} {F : BilabelledGraph k l} (hF : F.IsSimple)
    (u v : F.Vertex) : (F.contractEdge u v).IsSimple := LoopGraph.isSimple_contractEdge hF u v

lemma toSimpleGraph_contractEdge {k l : ℕ} (F : BilabelledGraph k l) (u v : F.Vertex) :
    (F.contractEdge u v).toSimpleGraph = F.toSimpleGraph.contractEdge s(u, v) :=
  LoopGraph.toSimpleGraph_contractEdge F.graph u v

/-- Delete the edge `s(u, v)` from a bilabelled graph. -/
@[expose]
def deleteEdge {k l : ℕ} (F : BilabelledGraph k l) (u v : F.Vertex) : BilabelledGraph k l :=
  ⟨F.Vertex, F.finite, F.graph.deleteEdge u v, F.inLabel, F.outLabel⟩

lemma isSimple_deleteEdge {k l : ℕ} {F : BilabelledGraph k l} (hF : F.IsSimple)
    (u v : F.Vertex) : (F.deleteEdge u v).IsSimple := LoopGraph.isSimple_deleteEdge hF u v

/-- Retain only those edges `s(x, y)` of a bilabelled graph satisfying `P s(x, y)`. -/
@[expose] def deleteEdges {k l : ℕ} (F : BilabelledGraph k l) (P : Sym2 F.Vertex → Prop) :
    BilabelledGraph k l := ⟨F.Vertex, F.finite, F.graph.deleteEdges P, F.inLabel, F.outLabel⟩

/-- Delete all self-loops of a bilabelled graph. -/
@[expose] def deleteLoops {k l : ℕ} (F : BilabelledGraph k l) : BilabelledGraph k l :=
  ⟨F.Vertex, F.finite, F.graph.deleteLoops, F.inLabel, F.outLabel⟩

lemma isSimple_deleteLoops {k l : ℕ} (F : BilabelledGraph k l) : F.deleteLoops.IsSimple :=
  LoopGraph.isSimple_deleteLoops F.graph

@[simp] lemma toSimpleGraph_deleteLoops {k l : ℕ} (F : BilabelledGraph k l) :
    F.deleteLoops.toSimpleGraph = F.toSimpleGraph := LoopGraph.toSimpleGraph_deleteLoops F.graph

/-- Delete a single unlabelled vertex `v` from a bilabelled graph. -/
@[expose] def deleteUnlabelled {k l : ℕ} (F : BilabelledGraph k l) (v : F.Vertex)
    (hv : v ∉ Set.range F.inLabel ∧ v ∉ Set.range F.outLabel) : BilabelledGraph k l :=
  ⟨{w : F.Vertex // w ≠ v}, inferInstance,
   ⟨fun x y ↦ F.graph.adj x.1 y.1, fun h ↦ F.graph.symm h⟩,
   fun i ↦ ⟨F.inLabel i, fun h ↦ hv.1 ⟨i, h⟩⟩, fun j ↦ ⟨F.outLabel j, fun h ↦ hv.2 ⟨j, h⟩⟩⟩

lemma isSimple_deleteUnlabelled {k l : ℕ} {F : BilabelledGraph k l} (hF : F.IsSimple)
    (v : F.Vertex) (hv : v ∉ Set.range F.inLabel ∧ v ∉ Set.range F.outLabel) :
    (F.deleteUnlabelled v hv).IsSimple := fun x h ↦ hF x.1 h

/-- Single-step bilabelled minor relation: edge contraction, edge deletion, unlabelled vertex
deletion, or bilabelled isomorphism. -/
inductive IsMinorStep {k l : ℕ} : BilabelledGraph k l → BilabelledGraph k l → Prop where
  | contractEdge {F : BilabelledGraph k l} (u v : F.Vertex) (hne : u ≠ v)
      (hadj : F.graph.adj u v) : IsMinorStep (F.contractEdge u v) F
  | deleteEdge {F : BilabelledGraph k l} (u v : F.Vertex) (hadj : F.graph.adj u v) :
      IsMinorStep (F.deleteEdge u v) F
  | deleteUnlabelled {F : BilabelledGraph k l} (v : F.Vertex)
      (hv : v ∉ Set.range F.inLabel ∧ v ∉ Set.range F.outLabel) :
      IsMinorStep (F.deleteUnlabelled v hv) F
  | iso {M F : BilabelledGraph k l} (e : M.Iso F) : IsMinorStep M F

/-- Bilabelled minor relation `M ≤ F`, the reflexive-transitive closure of `IsMinorStep`. -/
@[expose]
def IsMinor {k l : ℕ} (M F : BilabelledGraph k l) : Prop := Relation.ReflTransGen IsMinorStep M F

lemma isMinor_def {k l : ℕ} (M F : BilabelledGraph k l) :
    IsMinor M F = Relation.ReflTransGen IsMinorStep M F := rfl

@[refl] lemma IsMinor.refl {k l : ℕ} (F : BilabelledGraph k l) : IsMinor F F :=
  Relation.ReflTransGen.refl

@[trans] lemma IsMinor.trans {k l : ℕ} {M K F : BilabelledGraph k l}
    (hMK : IsMinor M K) (hKF : IsMinor K F) : IsMinor M F := Relation.ReflTransGen.trans hMK hKF

lemma IsMinor.of_iso {k l : ℕ} {M F : BilabelledGraph k l} (e : M.Iso F) : IsMinor M F :=
  Relation.ReflTransGen.single (.iso e)

lemma IsMinor.iso_congr_left {k l : ℕ} {M M' F : BilabelledGraph k l} (e : M.Iso M') :
    IsMinor M F ↔ IsMinor M' F := ⟨(IsMinor.of_iso e.symm).trans, (IsMinor.of_iso e).trans⟩

lemma IsMinor.iso_congr_right {k l : ℕ} {M F' F : BilabelledGraph k l} (e : F'.Iso F) :
    IsMinor M F' ↔ IsMinor M F :=
  ⟨fun h ↦ h.trans (IsMinor.of_iso e), fun h ↦ h.trans (IsMinor.of_iso e.symm)⟩

lemma IsMinor.isSimple {k l : ℕ} {M F : BilabelledGraph k l}
    (hMF : M.IsMinor F) (hF : F.IsSimple) : M.IsSimple := by
  induction hMF using Relation.ReflTransGen.head_induction_on with
  | refl => exact hF
  | head hstep _ ih => cases hstep with
    | contractEdge u v _ _ => exact isSimple_contractEdge ih u v
    | deleteEdge u v _ => exact isSimple_deleteEdge ih u v
    | deleteUnlabelled v hv => exact isSimple_deleteUnlabelled ih v hv
    | iso e => exact e.isSimple_iff.mpr ih

lemma IsMinor.deleteEdges {k l : ℕ} (F : BilabelledGraph k l) (P : Sym2 F.Vertex → Prop) :
    (F.deleteEdges P).IsMinor F := by
  classical
  let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex
  let bad (H : LoopGraph F.Vertex) :=
    Finset.univ.filter fun e ↦ ∃ a b, s(a, b) = e ∧ H.adj a b ∧ ¬ P e
  suffices h : ∀ n (H : LoopGraph F.Vertex), (bad H).card = n →
      (BilabelledGraph.mk F.Vertex F.finite (H.deleteEdges P) F.inLabel F.outLabel).IsMinor
        ⟨F.Vertex, F.finite, H, F.inLabel, F.outLabel⟩ from h _ F.graph rfl
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro H hn; let FH : BilabelledGraph k l := ⟨F.Vertex, F.finite, H, F.inLabel, F.outLabel⟩
    rcases (bad H).eq_empty_or_nonempty with hemp | ⟨_, he⟩
    · exact .of_iso ⟨Equiv.refl _, @fun a b ↦ ⟨fun h ↦ ⟨h, by_contra fun hP ↦
        Finset.eq_empty_iff_forall_notMem.mp hemp s(a, b)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, rfl, h, hP⟩)⟩, fun h ↦ h.1⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    · obtain ⟨_, u, v, rfl, huv, hP⟩ := Finset.mem_filter.mp he
      have hiso : (FH.deleteEdges P).Iso ((FH.deleteEdge u v).deleteEdges P) :=
        ⟨Equiv.refl _, @fun _ _ ↦ ⟨fun ⟨⟨h, _⟩, hp⟩ ↦ ⟨h, hp⟩,
          fun ⟨h, hp⟩ ↦ ⟨⟨h, fun e ↦ hP (e ▸ hp)⟩, hp⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact (IsMinor.of_iso hiso).trans ((ih _ (hn ▸ Finset.card_lt_card ⟨fun _ hx ↦ by
            obtain ⟨_, a, b, rfl, ⟨hab, _⟩, hp⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, rfl, hab, hp⟩,
          fun hs ↦ by obtain ⟨_, _, _, e, ⟨_, h⟩, _⟩ := Finset.mem_filter.mp (hs he); exact h e⟩)
          _ rfl).trans (Relation.ReflTransGen.single (.deleteEdge (F := FH) u v huv)))

lemma IsMinor.deleteLoops {k l : ℕ} (F : BilabelledGraph k l) : F.deleteLoops.IsMinor F :=
  (IsMinor.of_iso (M := F.deleteLoops) (F := F.deleteEdges (fun e ↦ ¬ e.IsDiag))
    ⟨Equiv.refl _, @fun _ _ ↦ ⟨fun ⟨h, hd⟩ ↦ ⟨fun heq ↦ hd (by cases heq; exact rfl), h⟩,
      fun ⟨hne, h⟩ ↦ ⟨h, fun hd ↦ hne (Sym2.mk_isDiag_iff.mp hd)⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (IsMinor.deleteEdges F _)

/-- Restrict a bilabelled graph to the complement of a set `T` of unlabelled vertices. -/
@[expose] def deleteUnlabelledSet {k l : ℕ} (F : BilabelledGraph k l) (T : Set F.Vertex)
    (hT : ∀ v ∈ T, v ∉ Set.range F.inLabel ∧ v ∉ Set.range F.outLabel) :
    BilabelledGraph k l :=
  ⟨{w : F.Vertex // w ∉ T}, inferInstance,
   ⟨fun x y ↦ F.graph.adj x.1 y.1, fun h ↦ F.graph.symm h⟩,
   fun i ↦ ⟨F.inLabel i, fun h ↦ (hT _ h).1 ⟨i, rfl⟩⟩,
   fun j ↦ ⟨F.outLabel j, fun h ↦ (hT _ h).2 ⟨j, rfl⟩⟩⟩

lemma IsMinor.deleteUnlabelledSet {k l : ℕ} (F : BilabelledGraph k l) (T : Set F.Vertex)
    (hT : ∀ v ∈ T, v ∉ Set.range F.inLabel ∧ v ∉ Set.range F.outLabel) :
    (F.deleteUnlabelledSet T hT).IsMinor F := by
  classical
  let _ : Fintype F.Vertex := Fintype.ofFinite F.Vertex
  suffices h : ∀ (S : Finset F.Vertex) (G : BilabelledGraph k l) (f : G.Vertex ↪ F.Vertex)
      (R : Set G.Vertex) (hR : ∀ v ∈ R, v ∉ Set.range G.inLabel ∧ v ∉ Set.range G.outLabel),
      (∀ v, v ∈ R → f v ∈ S) → (G.deleteUnlabelledSet R hR).IsMinor G from
    h Finset.univ F (Function.Embedding.refl _) T hT fun _ _ ↦ Finset.mem_univ _
  intro S; induction S using Finset.induction with
  | empty => exact fun G f R hR hsub ↦ .of_iso ⟨Equiv.subtypeUnivEquiv fun w hw ↦
      Finset.notMem_empty (f w) (hsub w hw), fun {_ _} ↦ Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | @insert v S _ ih =>
    intro G f R hR hsub; by_cases hv : ∃ w, f w = v ∧ w ∈ R
    · obtain ⟨w, rfl, hwR⟩ := hv; let G' := G.deleteUnlabelled w (hR w hwR)
      let R' : Set G'.Vertex := {u | u.1 ∈ R}
      have hR' : ∀ u ∈ R', u ∉ Set.range G'.inLabel ∧ u ∉ Set.range G'.outLabel := fun u hu ↦
        ⟨fun ⟨i, hi⟩ ↦ (hR u.1 hu).1 ⟨i, congrArg Subtype.val hi⟩,
         fun ⟨j, hj⟩ ↦ (hR u.1 hu).2 ⟨j, congrArg Subtype.val hj⟩⟩
      let eD : (G.deleteUnlabelledSet R hR).Iso (G'.deleteUnlabelledSet R' hR') :=
        ⟨⟨fun ⟨u, hu⟩ ↦ ⟨⟨u, fun h ↦ hu (h ▸ hwR)⟩, hu⟩, fun ⟨⟨u, _⟩, hu⟩ ↦ ⟨u, hu⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩, fun {_ _} ↦ Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact (IsMinor.of_iso eD).trans ((ih G' (Function.Embedding.trans ⟨Subtype.val,
          Subtype.val_injective⟩ f) R' hR' fun u hu ↦ (Finset.mem_insert.mp
          (hsub u.1 hu)).resolve_left fun h ↦ u.2 (f.injective h)).trans
        (Relation.ReflTransGen.single (.deleteUnlabelled w (hR w hwR))))
    · exact ih G f R hR fun u hu ↦ (Finset.mem_insert.mp (hsub u hu)).resolve_left
        fun h ↦ hv ⟨u, h, hu⟩

end BilabelledGraph

end MinorOperations

section AtomicAndLabellingLemmas

/-- Example `ex:atomic-minor`: the class `IsAtomic` is closed under bilabelled minors. -/
theorem isAtomic_of_isMinor {t : ℕ} {M F : BilabelledGraph t t}
    (hMF : M.IsMinor F) (hF : IsAtomic F) : IsAtomic M := by
  induction hMF using Relation.ReflTransGen.head_induction_on with
  | refl => exact hF
  | head hstep _ ih => cases hstep with
    | contractEdge u v _ _ =>
      exact fun q ↦ Quotient.inductionOn q fun x ↦ (ih x).imp
        (fun ⟨i, hi⟩ ↦ ⟨i, congrArg (contractProj s(u, v)) hi⟩)
        (fun ⟨j, hj⟩ ↦ ⟨j, congrArg (contractProj s(u, v)) hj⟩)
    | deleteEdge _ _ _ => exact ih
    | deleteUnlabelled v hv => exact (ih v).elim (fun h ↦ absurd h hv.1) (fun h ↦ absurd h hv.2)
    | iso e =>
      exact fun w ↦ (ih (e.toEquiv w)).imp
        (fun ⟨i, hi⟩ ↦ ⟨i, e.toEquiv.injective ((e.map_inLabel' i).trans hi)⟩)
        (fun ⟨j, hj⟩ ↦ ⟨j, e.toEquiv.injective ((e.map_outLabel' j).trans hj)⟩)

/-- Lemma `lem:mul` (Minor Unlabelling Lemma): a bilabelled minor induces a minor of the
underlying simple graphs. -/
theorem isMinor_toSimpleGraph_of_bilabelledMinor {k l : ℕ} {M F : BilabelledGraph k l}
    (hMF : M.IsMinor F) : M.toSimpleGraph.IsMinor F.toSimpleGraph := by
  induction hMF using Relation.ReflTransGen.head_induction_on with
  | refl => exact IsMinor.refl _
  | head hstep _ ih =>
    refine IsMinor.trans ?_ ih; cases hstep with
    | contractEdge u v _ hadj =>
      rw [BilabelledGraph.toSimpleGraph_contractEdge]; exact Adj.isMinor_contractEdge ⟨‹_›, hadj⟩
    | deleteEdge u v _ =>
      exact IsMinor.of_le fun x y h ↦ (LoopGraph.toSimpleGraph_deleteEdge _ u v x y).mp h |>.1
    | deleteUnlabelled _ _ =>
      exact IsMinor.of_injective_of_adj Subtype.val_injective
        fun _ _ h ↦ ⟨fun heq ↦ h.ne (Subtype.ext heq), h.2⟩
    | iso e => exact e.toSimpleGraphIso.isMinor_congr_left.mpr (IsMinor.refl _)

private lemma exists_bilabelledMinor_of_isStepMinor_aux {k l : ℕ}
    {U W : Type} {M : SimpleGraph U} {G : SimpleGraph W} (hMG : IsStepMinor M G) :
    ∀ (F : BilabelledGraph k l), F.IsSimple → ∀ (e₀ : G ↪g F.toSimpleGraph),
      (∀ v : F.Vertex, v ∉ Set.range e₀ → (∀ w : F.Vertex, ¬ F.toSimpleGraph.Adj v w) ∧
        (v ∈ Set.range F.inLabel ∪ Set.range F.outLabel)) →
      ∃ (M' : BilabelledGraph k l) (e : M ↪g M'.toSimpleGraph), M'.IsMinor F ∧ M'.IsSimple ∧
        (∀ v : M'.Vertex, v ∉ Set.range e → (∀ w : M'.Vertex, ¬ M'.toSimpleGraph.Adj v w) ∧
          (v ∈ Set.range M'.inLabel ∪ Set.range M'.outLabel)) := by
  induction hMG with
  | refl => exact fun F hF e₀ hS₀ ↦ ⟨F, e₀, .refl F, hF, hS₀⟩
  | trans _ _ ih₁ ih₂ =>
    intro F hF e₀ hS₀; obtain ⟨MK, eK, hMKF, hMK_s, hSK⟩ := ih₂ F hF e₀ hS₀
    obtain ⟨MM, eM, hMMK, hMM_s, hSM⟩ := ih₁ MK hMK_s eK hSK
    exact ⟨MM, eM, hMMK.trans hMKF, hMM_s, hSM⟩
  | @of_copy U₀ W₀ M₀ G₀ f =>
    intro F hF e₀ _; classical
    let g := fun u ↦ e₀ (f u); have hg_inj : Function.Injective g := e₀.injective.comp f.injective
    let keepEdge : Sym2 F.Vertex → Prop := fun p ↦ ∃ u v : U₀, s(g u, g v) = p ∧ M₀.Adj u v
    let F₁ := F.deleteEdges keepEdge
    let T : Set F₁.Vertex :=
      {v | v ∉ Set.range g ∧ v ∉ Set.range F₁.inLabel ∧ v ∉ Set.range F₁.outLabel}
    refine ⟨F₁.deleteUnlabelledSet T (fun _ hv ↦ hv.2), ⟨⟨fun u ↦ ⟨g u, fun h ↦ h.1 ⟨u, rfl⟩⟩,
        fun _ _ h ↦ hg_inj (congrArg Subtype.val h)⟩, @fun u v ↦ ⟨fun ⟨_, _, a, b, hab, hM⟩ ↦ by
          rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [hg_inj h1.symm, hg_inj h2.symm]
          · rw [hg_inj h1.symm, hg_inj h2.symm]; exact hM.symm,
        fun hM ↦ let hs := e₀.map_rel_iff.mpr (f.toHom.map_adj hM);
          ⟨fun h ↦ hs.ne (congrArg Subtype.val h), hs.2, u, v, rfl, hM⟩⟩⟩,
      (BilabelledGraph.IsMinor.deleteUnlabelledSet F₁ T _).trans
        (BilabelledGraph.IsMinor.deleteEdges F keepEdge), fun x hx ↦ hF x.1 hx.1, fun x hx ↦ ?_⟩
    have hx_ng : x.1 ∉ Set.range g := fun ⟨u, hu⟩ ↦ hx ⟨u, Subtype.ext hu⟩
    exact ⟨fun _ ⟨_, _, u, v, huv, _⟩ ↦ (Sym2.eq_iff.mp huv).elim
        (fun ⟨h1, _⟩ ↦ hx_ng ⟨u, h1⟩) (fun ⟨_, h2⟩ ↦ hx_ng ⟨v, h2⟩),
      by_contra fun hn ↦ x.2 ⟨hx_ng, fun ⟨i, hi⟩ ↦ hn (.inl ⟨i, Subtype.ext hi⟩),
        fun ⟨j, hj⟩ ↦ hn (.inr ⟨j, Subtype.ext hj⟩)⟩⟩
  | @contract W₀ G₀ edge he =>
    intro F hF e₀ hS₀; induction edge using Sym2.ind with | _ w₁ w₂ =>
      have hu_sg := e₀.map_rel_iff.mpr (G₀.mem_edgeSet.mp he)
      let π := contractProj s(e₀ w₁, e₀ w₂)
      have hπ (a b : W₀) : π (e₀ a) = π (e₀ b) ↔
          contractProj s(w₁, w₂) a = contractProj s(w₁, w₂) b := by
        simp only [π, contractProj_eq_iff, e₀.injective.eq_iff, Sym2.eq_iff]
      refine ⟨F.contractEdge (e₀ w₁) (e₀ w₂), ⟨⟨Quotient.lift (fun w ↦ π (e₀ w))
            fun _ _ hab ↦ (hπ _ _).mpr (Quotient.sound hab),
          fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦ (hπ _ _).mp h⟩,
        @fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦ by
          change (F.contractEdge _ _).toSimpleGraph.Adj (π (e₀ a)) (π (e₀ b)) ↔ _
          rw [BilabelledGraph.toSimpleGraph_contractEdge, contractEdge_adj_iff,
            contractEdge_adj_iff]
          refine ⟨fun ⟨hne, x, y, hxy, hx, hy⟩ ↦ ?_, fun ⟨hne, x, y, hxy, hx, hy⟩ ↦
            ⟨fun h ↦ hne ((hπ _ _).mp h), e₀ x, e₀ y, e₀.map_rel_iff.mpr hxy,
              (hπ _ _).mpr hx, (hπ _ _).mpr hy⟩⟩
          obtain ⟨x', rfl⟩ : x ∈ Set.range e₀ := by_contra fun hn ↦ (hS₀ x hn).1 y hxy
          obtain ⟨y', rfl⟩ : y ∈ Set.range e₀ := by_contra fun hn ↦ (hS₀ y hn).1 _ hxy.symm
          exact ⟨fun h ↦ hne ((hπ a b).mpr h), x', y', e₀.map_rel_iff.mp hxy,
            (hπ _ _).mp hx, (hπ _ _).mp hy⟩⟩,
        Relation.ReflTransGen.single (.contractEdge _ _ hu_sg.ne hu_sg.2),
        BilabelledGraph.isSimple_contractEdge hF _ _, fun c hc ↦ ?_⟩
      obtain ⟨v, rfl⟩ := Quotient.exists_rep c
      have hv : v ∉ Set.range e₀ := fun ⟨w, hw⟩ ↦ hc ⟨Quotient.mk _ w, hw ▸ rfl⟩
      refine ⟨fun d hd ↦ ?_, (hS₀ v hv).2.imp (fun ⟨i, hi⟩ ↦ ⟨i, congrArg π hi⟩)
        (fun ⟨j, hj⟩ ↦ ⟨j, congrArg π hj⟩)⟩
      obtain ⟨_, x, y, hxy, hx, _⟩ := contractEdge_adj_iff.mp
        (BilabelledGraph.toSimpleGraph_contractEdge F (e₀ w₁) (e₀ w₂) ▸ hd)
      rcases contractProj_eq_iff.mp hx with rfl | hpair
      · exact (hS₀ x hv).1 y hxy
      · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          [exact hv ⟨w₂, rfl⟩; exact hv ⟨w₁, rfl⟩]

/-- Lemma `lem:mll` (Minor Labelling Lemma): if a finite simple graph `M` is a minor of
`F.toSimpleGraph`, then `F` has a simple bilabelled minor `M'` whose underlying simple graph
is the disjoint union of an isomorphic copy of `M` and isolated labelled vertices. -/
theorem exists_bilabelledMinor_of_simpleGraph_isMinor {k l : ℕ} {U : Type*} [Finite U]
    {M : SimpleGraph U} {F : BilabelledGraph k l} (hMF : M.IsMinor F.toSimpleGraph) :
    ∃ (M' : BilabelledGraph k l) (S : Set M'.Vertex),
      M'.IsMinor F ∧ M'.IsSimple ∧ Nonempty (M'.toSimpleGraph.induce S ≃g M) ∧
      (∀ v : M'.Vertex, v ∉ S →
        (∀ w : M'.Vertex, ¬ M'.toSimpleGraph.Adj v w) ∧
        (v ∈ Set.range M'.inLabel ∪ Set.range M'.outLabel)) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let eM : M ≃g M.map (Fintype.equivFin U) := Iso.map (Fintype.equivFin U) M
  have hM₀ : (M.map (Fintype.equivFin U)).IsMinor F.deleteLoops.toSimpleGraph := by
    rw [BilabelledGraph.toSimpleGraph_deleteLoops]; exact eM.isMinor_congr_left.mp hMF
  obtain ⟨M', e, hM'F₀, hsimp, hcompl⟩ :=
    exists_bilabelledMinor_of_isStepMinor_aux (isMinor_iff_isStepMinor.mp hM₀)
      F.deleteLoops (BilabelledGraph.isSimple_deleteLoops F) Embedding.refl
      (fun _ hv ↦ absurd (Set.mem_range_self _) hv)
  exact ⟨M', Set.range e, hM'F₀.trans (BilabelledGraph.IsMinor.deleteLoops F), hsimp,
    ⟨(Iso.symm ⟨Equiv.ofInjective e e.injective, @fun _ _ ↦ e.map_rel_iff⟩).trans eM.symm⟩,
    hcompl⟩

end AtomicAndLabellingLemmas

section CompositionLemmas

open BilabelledGraph (parallelSetoid seriesSetoid deleteUnlabelledSet)

lemma pSoundIn {k l : ℕ} (F₁ F₂ : BilabelledGraph k l) (i : Fin k) :
    Quotient.mk (parallelSetoid F₁ F₂) (.inl (F₁.inLabel i)) =
      Quotient.mk (parallelSetoid F₁ F₂) (.inr (F₂.inLabel i)) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (.inl ⟨i, rfl, rfl⟩))

lemma pSoundOut {k l : ℕ} (F₁ F₂ : BilabelledGraph k l) (j : Fin l) :
    Quotient.mk (parallelSetoid F₁ F₂) (.inl (F₁.outLabel j)) =
      Quotient.mk (parallelSetoid F₁ F₂) (.inr (F₂.outLabel j)) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (.inr ⟨j, rfl, rfl⟩))

lemma sSound {k l m : ℕ} (F₁ : BilabelledGraph k l) (F₂ : BilabelledGraph l m)
    (i : Fin l) :
    Quotient.mk (seriesSetoid F₁ F₂) (.inl (F₁.outLabel i)) =
      Quotient.mk (seriesSetoid F₁ F₂) (.inr (F₂.inLabel i)) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩)

lemma parallel_lift_eq {k l : ℕ} {F₁ F₂ : BilabelledGraph k l} {α : Type*}
    (φ : F₁.Vertex ⊕ F₂.Vertex → α)
    (hin : ∀ i, φ (.inl (F₁.inLabel i)) = φ (.inr (F₂.inLabel i)))
    (hout : ∀ j, φ (.inl (F₁.outLabel j)) = φ (.inr (F₂.outLabel j)))
    (a b : F₁.Vertex ⊕ F₂.Vertex) (hab : (parallelSetoid F₁ F₂).r a b) : φ a = φ b := by
  change Relation.EqvGen _ a b at hab
  induction hab with
  | rel _ _ r => rcases r with ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ <;> [exact hin i; exact hout j]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

lemma series_lift_eq {k l m : ℕ} {F₁ : BilabelledGraph k l} {F₂ : BilabelledGraph l m}
    {α : Type*} (φ : F₁.Vertex ⊕ F₂.Vertex → α)
    (hglue : ∀ i, φ (.inl (F₁.outLabel i)) = φ (.inr (F₂.inLabel i)))
    (a b : F₁.Vertex ⊕ F₂.Vertex) (hab : (seriesSetoid F₁ F₂).r a b) : φ a = φ b := by
  change Relation.EqvGen _ a b at hab
  induction hab with
  | rel _ _ r => rcases r with ⟨i, rfl, rfl⟩; exact hglue i
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

lemma edgeSetoid_lift_eq {V α : Type*} {u v : V} (f : V → α) (h : f u = f v)
    (a b : V) (hab : (edgeSetoid s(u, v)).r a b) : f a = f b := by
  rcases hab with rfl | hpair
  · rfl
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h; exact h.symm]

lemma sym2_forall_iff {V : Type*} (P : V → V → Prop) (hsym : ∀ {a b}, P a b → P b a)
    (a b : V) : (∀ c d, s(c, d) = s(a, b) → P c d) ↔ P a b :=
  ⟨fun h ↦ h a b rfl, fun h _ _ hcd ↦
    (Sym2.eq_iff.mp hcd).elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ h) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hsym h)⟩

lemma isMinor_of_equiv_adj_le {k l : ℕ} {M F : BilabelledGraph k l}
    (e : M.Vertex ≃ F.Vertex) (hin : ∀ i, e (M.inLabel i) = F.inLabel i)
    (hout : ∀ j, e (M.outLabel j) = F.outLabel j)
    (hadj : ∀ a b : M.Vertex, M.graph.adj a b → F.graph.adj (e a) (e b)) : M.IsMinor F := by
  let P : Sym2 F.Vertex → Prop := fun p ↦ ∃ a b : M.Vertex, s(e a, e b) = p ∧ M.graph.adj a b
  exact (BilabelledGraph.IsMinor.of_iso (F := F.deleteEdges P)
    ⟨e, @fun a b ↦ ⟨fun ⟨_, x, y, hxy, hM⟩ ↦ (Sym2.eq_iff.mp hxy).elim
        (fun ⟨hx, hy⟩ ↦ by rwa [e.injective hx, e.injective hy] at hM)
        (fun ⟨hx, hy⟩ ↦ by rw [e.injective hy, e.injective hx] at hM; exact M.graph.symm hM),
      fun h ↦ ⟨hadj a b h, a, b, rfl, h⟩⟩, hin, hout⟩).trans
    (BilabelledGraph.IsMinor.deleteEdges F P)

/-- Self-loop removal isomorphism on a simple bilabelled graph. -/
@[expose] def iso_deleteLoops_of_isSimple {k l : ℕ} {F : BilabelledGraph k l} (hF : F.IsSimple) :
    F.Iso F.deleteLoops :=
  ⟨Equiv.refl _, @fun a b ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun (e : a = b) ↦ hF a (e ▸ h), h⟩⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Swap isomorphism induced by a bilabelled isomorphism. -/
@[expose] def swapIso {k l : ℕ} {F F' : BilabelledGraph k l} (e : F.Iso F') : F.swap.Iso F'.swap :=
  ⟨e.toEquiv, e.map_adj_iff', e.map_outLabel', e.map_inLabel'⟩

/-- Loop-deletion isomorphism induced by a bilabelled isomorphism. -/
@[expose] def deleteLoopsIsoOfIso {k l : ℕ} {F F' : BilabelledGraph k l} (e : F.Iso F') :
    F.deleteLoops.Iso F'.deleteLoops :=
  ⟨e.toEquiv, @fun _ _ ↦ and_congr e.toEquiv.injective.ne_iff e.map_adj_iff',
   e.map_inLabel', e.map_outLabel'⟩

/-- Unlabelled-vertex deletion isomorphism induced by a bilabelled isomorphism. -/
@[expose] def delUnlabIsoOfIso {k l : ℕ} {M N : BilabelledGraph k l} (e : M.Iso N)
    {v : M.Vertex} (hv : v ∉ Set.range M.inLabel ∧ v ∉ Set.range M.outLabel)
    {w : N.Vertex} (hw : w ∉ Set.range N.inLabel ∧ w ∉ Set.range N.outLabel)
    (hvw : e.toEquiv v = w) : (M.deleteUnlabelled v hv).Iso (N.deleteUnlabelled w hw) :=
  ⟨Equiv.subtypeEquiv e.toEquiv (fun _ ↦ by rw [← hvw]; exact e.toEquiv.injective.ne_iff.symm),
   @fun _ _ ↦ e.map_adj_iff', fun i ↦ Subtype.ext (e.map_inLabel' i),
   fun j ↦ Subtype.ext (e.map_outLabel' j)⟩

/-- Edge-contraction isomorphism induced by a bilabelled isomorphism sending `s(u, v)` to
`s(u', v')`. -/
@[expose] def contractEdgeIsoOfSym2Map {k l : ℕ} {F F' : BilabelledGraph k l} (e : F.Iso F')
    {u v : F.Vertex} {u' v' : F'.Vertex} (hs : Sym2.map e.toEquiv s(u, v) = s(u', v')) :
    (F.contractEdge u v).Iso (F'.contractEdge u' v') :=
  have hiff : ∀ x y : F.Vertex, contractProj s(u, v) x = contractProj s(u, v) y ↔
      contractProj s(u', v') (e.toEquiv x) = contractProj s(u', v') (e.toEquiv y) := fun x y ↦ by
    simp only [contractProj_eq_iff, e.toEquiv.injective.eq_iff, ← hs]
    exact or_congr_right (by
      rw [← Sym2.map_mk (f := e.toEquiv), (Sym2.map.injective e.toEquiv.injective).eq_iff])
  ⟨Quotient.congr e.toEquiv fun a b ↦
      ⟨fun h ↦ Quotient.exact ((hiff a b).mp (Quotient.sound h)),
       fun h ↦ Quotient.exact ((hiff a b).mpr (Quotient.sound h))⟩,
   @fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
      ⟨fun ⟨p, q, hp, hq, hg, hns⟩ ↦ ⟨e.toEquiv.symm p, e.toEquiv.symm q,
        (hiff _ _).mpr ((congrArg _ (e.toEquiv.apply_symm_apply p)).trans hp),
        (hiff _ _).mpr ((congrArg _ (e.toEquiv.apply_symm_apply q)).trans hq),
        e.map_adj_iff'.mp (by simpa using hg), fun hpq ↦ hns (by
          have h := congrArg (Sym2.map e.toEquiv) hpq; simpa [hs] using h)⟩,
       fun ⟨p, q, hp, hq, hg, hns⟩ ↦ ⟨e.toEquiv p, e.toEquiv q,
        (hiff _ _).mp hp, (hiff _ _).mp hq, e.map_adj_iff'.mpr hg, fun hpq ↦ hns (by
          apply Sym2.map.injective e.toEquiv.injective; simpa [hs] using hpq)⟩⟩,
   fun i ↦ contractProj_eq_iff.mpr (.inl (e.map_inLabel' i)),
   fun j ↦ contractProj_eq_iff.mpr (.inl (e.map_outLabel' j))⟩

/-- Edge-contraction isomorphism for equal unordered endpoint pairs. -/
@[expose] def contractEdgeIsoOfEq {k l : ℕ} (F : BilabelledGraph k l) {u v u' v' : F.Vertex}
    (hs : s(u, v) = s(u', v')) : (F.contractEdge u v).Iso (F.contractEdge u' v') :=
  contractEdgeIsoOfSym2Map (BilabelledGraph.Iso.refl F) ((congrFun Sym2.map_id s(u, v)).trans hs)

lemma exists_step_across_iso {k l : ℕ} {K K' G : BilabelledGraph k l}
    (hstep : BilabelledGraph.IsMinorStep K K') (e : K'.Iso G) :
    ∃ G' : BilabelledGraph k l, Nonempty (K.Iso G') ∧
      (Nonempty (G'.Iso G) ∨
       (∃ u v, u ≠ v ∧ G.graph.adj u v ∧ G' = G.contractEdge u v) ∨
       (∃ u v, G.graph.adj u v ∧ G' = G.deleteEdge u v) ∨
       (∃ (v : G.Vertex) (hv : v ∉ Set.range G.inLabel ∧ v ∉ Set.range G.outLabel),
         G' = G.deleteUnlabelled v hv)) := by
  cases hstep with
  | iso eK => exact ⟨G, ⟨eK.trans e⟩, .inl ⟨BilabelledGraph.Iso.refl G⟩⟩
  | deleteEdge u v hadj => exact ⟨G.deleteEdge (e.toEquiv u) (e.toEquiv v),
      ⟨⟨e.toEquiv, and_congr e.map_adj_iff' (not_congr ((Sym2.map.injective
          e.toEquiv.injective).eq_iff (a := s(_, _)) (b := s(u, v)))),
        e.map_inLabel', e.map_outLabel'⟩⟩, .inr (.inr (.inl ⟨_, _, e.map_adj_iff'.mpr hadj, rfl⟩))⟩
  | deleteUnlabelled v hv =>
    have hvG : e.toEquiv v ∉ Set.range G.inLabel ∧ e.toEquiv v ∉ Set.range G.outLabel :=
      ⟨fun ⟨i, hi⟩ ↦ hv.1 ⟨i, e.toEquiv.injective ((e.map_inLabel' i).trans hi)⟩,
       fun ⟨j, hj⟩ ↦ hv.2 ⟨j, e.toEquiv.injective ((e.map_outLabel' j).trans hj)⟩⟩
    exact ⟨G.deleteUnlabelled (e.toEquiv v) hvG, ⟨delUnlabIsoOfIso e hv hvG rfl⟩,
      .inr (.inr (.inr ⟨_, hvG, rfl⟩))⟩
  | contractEdge u v hne hadj => exact ⟨G.contractEdge (e.toEquiv u) (e.toEquiv v),
      ⟨contractEdgeIsoOfSym2Map e rfl⟩,
      .inr (.inl ⟨_, _, e.toEquiv.injective.ne hne, e.map_adj_iff'.mpr hadj, rfl⟩)⟩

/-- Disjoint-sum edge relation before gluing in parallel or series composition. -/
abbrev SumBr {k₁ l₁ k₂ l₂ : ℕ} (F₁ : BilabelledGraph k₁ l₁) (F₂ : BilabelledGraph k₂ l₂)
    (a b : F₁.Vertex ⊕ F₂.Vertex) : Prop :=
  (∃ u v : F₁.Vertex, a = .inl u ∧ b = .inl v ∧ F₁.graph.adj u v) ∨
  (∃ u v : F₂.Vertex, a = .inr u ∧ b = .inr v ∧ F₂.graph.adj u v)

/-- Generic quotient bilabelled graph built from a setoid on `F₁.Vertex ⊕ F₂.Vertex`. -/
abbrev mkSumQuotient {k₁ l₁ k₂ l₂ k₃ l₃ : ℕ}
    (F₁ : BilabelledGraph k₁ l₁) (F₂ : BilabelledGraph k₂ l₂)
    (s : Setoid (F₁.Vertex ⊕ F₂.Vertex))
    (inL : Fin k₃ → Quotient s) (outL : Fin l₃ → Quotient s) : BilabelledGraph k₃ l₃ :=
  ⟨Quotient s, have := F₁.finite; have := F₂.finite
   Finite.of_surjective (Quotient.mk s) (fun q ↦ Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩),
   ⟨fun x y ↦ ∃ a b, Quotient.mk s a = x ∧ Quotient.mk s b = y ∧ SumBr F₁ F₂ a b,
    by rintro x y ⟨a, b, rfl, rfl, ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h⟩⟩
       · exact ⟨.inl v, .inl u, rfl, rfl, .inl ⟨v, u, rfl, rfl, F₁.graph.symm h⟩⟩
       · exact ⟨.inr v, .inr u, rfl, rfl, .inr ⟨v, u, rfl, rfl, F₂.graph.symm h⟩⟩⟩,
   inL, outL⟩

/-- Equivalence between quotient vertex types induced by a compatible underlying equivalence. -/
@[expose] def sumQuotientEquiv {α β : Type*} (s : Setoid α) (s' : Setoid β) (e : α ≃ β)
    (hs : ∀ a b, s.r a b → Quotient.mk s' (e a) = Quotient.mk s' (e b))
    (hs' : ∀ a b, s'.r a b → Quotient.mk s (e.symm a) = Quotient.mk s (e.symm b)) :
    Quotient s ≃ Quotient s' :=
  ⟨Quotient.lift (fun a ↦ Quotient.mk s' (e a)) hs,
   Quotient.lift (fun b ↦ Quotient.mk s (e.symm b)) hs',
   fun q ↦ Quotient.inductionOn q fun _ ↦ by simp, fun q ↦ Quotient.inductionOn q fun _ ↦ by simp⟩

lemma sumQuotientEquiv_adj {k₁ l₁ k₂ l₂ k'₁ l'₁ k'₂ l'₂ : ℕ}
    (F₁ : BilabelledGraph k₁ l₁) (F₂ : BilabelledGraph k₂ l₂)
    (G₁ : BilabelledGraph k'₁ l'₁) (G₂ : BilabelledGraph k'₂ l'₂)
    (s : Setoid (F₁.Vertex ⊕ F₂.Vertex)) (s' : Setoid (G₁.Vertex ⊕ G₂.Vertex))
    (e : (F₁.Vertex ⊕ F₂.Vertex) ≃ (G₁.Vertex ⊕ G₂.Vertex)) (hs hs')
    (hadj : ∀ a b, SumBr F₁ F₂ a b ↔ SumBr G₁ G₂ (e a) (e b))
    {k₃ l₃ k'₃ l'₃ : ℕ} (inL : Fin k₃ → Quotient s) (outL : Fin l₃ → Quotient s)
    (inL' : Fin k'₃ → Quotient s') (outL' : Fin l'₃ → Quotient s') (x y : Quotient s) :
    let eqv := sumQuotientEquiv s s' e hs hs'
    (mkSumQuotient G₁ G₂ s' inL' outL').graph.adj (eqv x) (eqv y) ↔
      (mkSumQuotient F₁ F₂ s inL outL).graph.adj x y :=
  let eqv := sumQuotientEquiv s s' e hs hs'
  ⟨fun ⟨a', b', ha', hb', hr⟩ ↦ ⟨e.symm a', e.symm b',
      (congrArg eqv.symm ha').trans (eqv.left_inv _),
      (congrArg eqv.symm hb').trans (eqv.left_inv _), (hadj _ _).mpr (by simpa using hr)⟩,
   fun ⟨a', b', ha', hb', hr⟩ ↦
      ⟨e a', e b', congrArg eqv ha', congrArg eqv hb', (hadj _ _).mp hr⟩⟩

/-- Commutativity isomorphism for parallel composition. -/
@[expose] def parallel_comm_iso {k l : ℕ} (F₁ F₂ : BilabelledGraph k l) :
    (F₁.parallel F₂).Iso (F₂.parallel F₁) :=
  ⟨sumQuotientEquiv _ _ (Equiv.sumComm F₁.Vertex F₂.Vertex)
    (parallel_lift_eq _ (fun i ↦ (pSoundIn F₂ F₁ i).symm) (fun j ↦ (pSoundOut F₂ F₁ j).symm))
    (parallel_lift_eq _ (fun i ↦ (pSoundIn F₁ F₂ i).symm) (fun j ↦ (pSoundOut F₁ F₂ j).symm)),
   @fun x y ↦ sumQuotientEquiv_adj F₁ F₂ F₂ F₁ _ _ _ _ _
    (fun a b ↦ by rcases a with _ | _ <;> rcases b with _ | _ <;> simp [SumBr, Equiv.sumComm])
    _ _ _ _ x y,
   fun i ↦ (pSoundIn F₂ F₁ i).symm, fun j ↦ (pSoundOut F₂ F₁ j).symm⟩

lemma sumBr_swap {k₁ l₁ k₂ l₂ : ℕ} (F₁ : BilabelledGraph k₁ l₁)
    (F₂ : BilabelledGraph k₂ l₂) (a b : F₁.Vertex ⊕ F₂.Vertex) :
    SumBr F₁ F₂ a b ↔ SumBr F₂.swap F₁.swap a.swap b.swap := by
  rcases a with u | u <;> rcases b with v | v <;> constructor
  · rintro (⟨_, _, h1, h2, hadj⟩ | ⟨_, _, h1, _⟩)
    · exact .inr ⟨_, _, congrArg Sum.swap h1, congrArg Sum.swap h2, hadj⟩
    · cases h1
  · rintro (⟨_, _, h1, _⟩ | ⟨_, _, h1, h2, hadj⟩)
    · cases h1
    · exact .inl ⟨_, _, Sum.inr.inj h1 ▸ rfl, Sum.inr.inj h2 ▸ rfl, hadj⟩
  · rintro (⟨_, _, _, h2, _⟩ | ⟨_, _, h1, _⟩)
    · cases h2
    · cases h1
  · rintro (⟨_, _, h1, _⟩ | ⟨_, _, _, h2, _⟩)
    · cases h1
    · cases h2
  · rintro (⟨_, _, h1, _⟩ | ⟨_, _, _, h2, _⟩)
    · cases h1
    · cases h2
  · rintro (⟨_, _, _, h2, _⟩ | ⟨_, _, h1, _⟩)
    · cases h2
    · cases h1
  · rintro (⟨_, _, h1, _⟩ | ⟨_, _, h1, h2, hadj⟩)
    · cases h1
    · exact .inl ⟨_, _, congrArg Sum.swap h1, congrArg Sum.swap h2, hadj⟩
  · rintro (⟨_, _, h1, h2, hadj⟩ | ⟨_, _, h1, _⟩)
    · exact .inr ⟨_, _, Sum.inl.inj h1 ▸ rfl, Sum.inl.inj h2 ▸ rfl, hadj⟩
    · cases h1

/-- Anti-distributivity isomorphism `(F₁ · F₂).swap ≃ F₂.swap · F₁.swap`. -/
@[expose] def series_swap_iso {k l m : ℕ} (F₁ : BilabelledGraph k l) (F₂ : BilabelledGraph l m) :
    (F₁.series F₂).swap.Iso (F₂.swap.series F₁.swap) :=
  let sw : (F₁.Vertex ⊕ F₂.Vertex) ≃ (F₂.swap.Vertex ⊕ F₁.swap.Vertex) :=
    ⟨Sum.swap, Sum.swap, fun x ↦ by cases x <;> rfl, fun x ↦ by cases x <;> rfl⟩
  ⟨sumQuotientEquiv _ _ sw (series_lift_eq (F₁ := F₁) (F₂ := F₂) _ fun i ↦ (sSound _ _ i).symm)
    (series_lift_eq (F₁ := F₂.swap) (F₂ := F₁.swap) _ fun i ↦ (sSound _ _ i).symm),
   @fun x y ↦ sumQuotientEquiv_adj F₁ F₂ F₂.swap F₁.swap _ _ sw _ _ (sumBr_swap F₁ F₂)
    _ _ _ _ x y, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Left congruence isomorphism for parallel composition. -/
@[expose] def parallel_iso_left {k l : ℕ} {F₁ F₁' : BilabelledGraph k l} (e : F₁.Iso F₁')
    (F₂ : BilabelledGraph k l) : (F₁.parallel F₂).Iso (F₁'.parallel F₂) :=
  let mkR := fun z ↦ Quotient.mk (parallelSetoid F₁' F₂) (.inl z)
  let mkL := fun z ↦ Quotient.mk (parallelSetoid F₁ F₂) (.inl z)
  ⟨sumQuotientEquiv _ _ (Equiv.sumCongr e.toEquiv (Equiv.refl F₂.Vertex))
    (parallel_lift_eq (F₁ := F₁) (F₂ := F₂) _
      (fun i ↦ (congrArg mkR (e.map_inLabel' i)).trans (pSoundIn F₁' F₂ i))
      (fun j ↦ (congrArg mkR (e.map_outLabel' j)).trans (pSoundOut F₁' F₂ j)))
    (parallel_lift_eq (F₁ := F₁') (F₂ := F₂) _
      (fun i ↦ (congrArg mkL (e.symm.map_inLabel' i)).trans (pSoundIn F₁ F₂ i))
      (fun j ↦ (congrArg mkL (e.symm.map_outLabel' j)).trans (pSoundOut F₁ F₂ j))),
   @fun x y ↦ sumQuotientEquiv_adj F₁ F₂ F₁' F₂ _ _ _ _ _
    (fun a b ↦ by rcases a with _ | _ <;> rcases b with _ | _ <;> simp [SumBr, e.map_adj_iff'])
    _ _ _ _ x y, fun i ↦ congrArg mkR (e.map_inLabel' i), fun j ↦ congrArg mkR (e.map_outLabel' j)⟩

/-- Left congruence isomorphism for series composition. -/
@[expose] def series_iso_left {k l m : ℕ} {F₁ F₁' : BilabelledGraph k l} (e : F₁.Iso F₁')
    (F₂ : BilabelledGraph l m) : (F₁.series F₂).Iso (F₁'.series F₂) :=
  let mkR := fun z ↦ Quotient.mk (seriesSetoid F₁' F₂) (.inl z)
  let mkL := fun z ↦ Quotient.mk (seriesSetoid F₁ F₂) (.inl z)
  ⟨sumQuotientEquiv _ _ (Equiv.sumCongr e.toEquiv (Equiv.refl F₂.Vertex))
    (series_lift_eq (F₁ := F₁) (F₂ := F₂) _
      (fun i ↦ (congrArg mkR (e.map_outLabel' i)).trans (sSound F₁' F₂ i)))
    (series_lift_eq (F₁ := F₁') (F₂ := F₂) _
      (fun i ↦ (congrArg mkL (e.symm.map_outLabel' i)).trans (sSound F₁ F₂ i))),
   @fun x y ↦ sumQuotientEquiv_adj F₁ F₂ F₁' F₂ _ _ _ _ _
    (fun a b ↦ by rcases a with _ | _ <;> rcases b with _ | _ <;> simp [SumBr, e.map_adj_iff'])
    _ _ _ _ x y, fun i ↦ congrArg mkR (e.map_inLabel' i), fun _ ↦ rfl⟩

lemma isMinor_swap_of_isMinor {k l : ℕ} {M F : BilabelledGraph k l} (hMF : M.IsMinor F) :
    M.swap.IsMinor F.swap := by
  induction hMF using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | @head A B hstep _ ih => refine .trans (Relation.ReflTransGen.single ?_) ih; cases hstep with
    | contractEdge u v hne hadj => exact .contractEdge (F := B.swap) u v hne hadj
    | deleteEdge u v hadj => exact .deleteEdge (F := B.swap) u v hadj
    | deleteUnlabelled v hv => exact .deleteUnlabelled (F := B.swap) v ⟨hv.2, hv.1⟩
    | iso e => exact .iso (swapIso e)

private lemma concatTuple_comp {α β : Type*} {t : ℕ} (f : α → β) (u v : Fin t → α)
    (k : Fin (2 * t)) : concatTuple (f ∘ u) (f ∘ v) k = f (concatTuple u v k) := by
  rcases h : (joinFin t).symm k with a | b <;>
    simp [(Equiv.symm_apply_eq (joinFin t)).mp h]

lemma isMinor_permAct_of_isMinor {t : ℕ} (σ : Equiv.Perm (Fin (2 * t)))
    {M F : BilabelledGraph t t} (hMF : M.IsMinor F) :
    (M.permAct σ).IsMinor (F.permAct σ) := by
  induction hMF using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | @head A B hstep _ ih =>
    refine .trans ?_ ih; cases hstep with
    | contractEdge u v hne hadj =>
      exact (BilabelledGraph.IsMinor.of_iso (M := (B.contractEdge u v).permAct σ)
        (F := (B.permAct σ).contractEdge u v) ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl,
          fun _ ↦ concatTuple_comp _ B.inLabel B.outLabel _,
          fun _ ↦ concatTuple_comp _ B.inLabel B.outLabel _⟩).trans
        (Relation.ReflTransGen.single (.contractEdge (F := B.permAct σ) u v hne hadj))
    | deleteEdge u v hadj =>
      exact Relation.ReflTransGen.single (.deleteEdge (F := B.permAct σ) u v hadj)
    | deleteUnlabelled v hv =>
      have hperm (k : Fin (2 * t)) : concatTuple B.inLabel B.outLabel (σ k) ∈
          Set.range B.inLabel ∪ Set.range B.outLabel := by
        rcases h : (joinFin t).symm (σ k) with a | b <;>
          [exact .inl ⟨a, by rw [(Equiv.symm_apply_eq (joinFin t)).mp h, concatTuple_inl]⟩;
           exact .inr ⟨b, by rw [(Equiv.symm_apply_eq (joinFin t)).mp h, concatTuple_inr]⟩]
      have hv' : v ∉ Set.range (B.permAct σ).inLabel ∧ v ∉ Set.range (B.permAct σ).outLabel :=
        ⟨fun ⟨_, hi⟩ ↦ (hperm _).elim (fun h ↦ hv.1 (hi ▸ h)) (fun h ↦ hv.2 (hi ▸ h)),
         fun ⟨_, hj⟩ ↦ (hperm _).elim (fun h ↦ hv.1 (hj ▸ h)) (fun h ↦ hv.2 (hj ▸ h))⟩
      exact (BilabelledGraph.IsMinor.of_iso (M := (B.deleteUnlabelled v hv).permAct σ)
        (F := (B.permAct σ).deleteUnlabelled v hv') ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl,
          fun _ ↦ Subtype.ext (concatTuple_comp Subtype.val _ _ _).symm,
          fun _ ↦ Subtype.ext (concatTuple_comp Subtype.val _ _ _).symm⟩).trans
        (Relation.ReflTransGen.single (.deleteUnlabelled (F := B.permAct σ) v hv'))
    | iso e =>
      refine .of_iso ⟨e.toEquiv, e.map_adj_iff', fun i ↦ ?_, fun j ↦ ?_⟩ <;>
      · change e.toEquiv (concatTuple _ _ (σ _)) = concatTuple _ _ (σ _)
        rcases h : (joinFin t).symm (σ _) with a | b <;>
          rw [(Equiv.symm_apply_eq (joinFin t)).mp h] <;> simp [e.map_inLabel', e.map_outLabel']

/-- Counterexample showing that the unguarded claim `M₁ ≤ P₁ → M₂ ≤ P₂ → M₁ ⊙ M₂ ≤ P₁ ⊙ P₂` in
`lem:mppl` (1) fails when parallel edges merge into a self-loop: `I^{1,2} ⊙ A^{1,2}` has a
self-loop while `A^{1,2} ⊙ A^{1,2}` is simple. -/
theorem not_isMinor_atomicI_parallel_atomicA :
    ¬ ((atomicI 1 0 1).parallel (atomicA 1 0 1)).IsMinor
      ((atomicA 1 0 1).parallel (atomicA 1 0 1)) := by
  let P := atomicA 1 0 1; let I := atomicI 1 0 1
  have hP_simp : (P.parallel P).IsSimple := by
    have hproj := parallel_lift_eq (F₁ := P) (F₂ := P) (Sum.elim id id) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rintro ⟨c⟩ ⟨a, b, ha, hb, ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩⟩ <;>
    · have h1 := congrArg Fin.val (hproj _ _ (Quotient.exact (ha.trans hb.symm)))
      dsimp only [Sum.elim_inl, Sum.elim_inr, id_eq] at h1
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd h1 (by simp)
  refine fun hm ↦ hm.isSimple hP_simp (Quotient.mk _ (.inr (P.inLabel 0)))
    ⟨.inr (P.inLabel 0), .inr (P.outLabel 0), rfl, ?_,
     .inr ⟨P.inLabel 0, P.outLabel 0, rfl, rfl, .inl ⟨rfl, rfl⟩⟩⟩
  have hI : I.inLabel 0 = I.outLabel 0 := Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
  exact (((pSoundIn I P 0).symm.trans (congrArg (fun z ↦ Quotient.mk (parallelSetoid I P) (.inl z))
    hI)).trans (pSoundOut I P 0)).symm

private lemma eqvGen_ne_inl_of_rel {α β : Type*} {R : α ⊕ β → α ⊕ β → Prop} {v : α}
    (hR : ∀ x y, R x y → x ≠ .inl v ∧ y ≠ .inl v) {b : α ⊕ β}
    (hab : Relation.EqvGen R (.inl v) b) : b = .inl v := by
  have hinv : ∀ x y, Relation.EqvGen R x y → (x = .inl v ↔ y = .inl v) := fun x y hxy ↦ by
    induction hxy with
    | rel _ _ r => exact ⟨fun h ↦ absurd h (hR _ _ r).1, fun h ↦ absurd h (hR _ _ r).2⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  exact (hinv (.inl v) b hab).mp rfl

private lemma eqvGen_ne_inr_of_rel {α β : Type*} {R : α ⊕ β → α ⊕ β → Prop} {v : β}
    (hR : ∀ x y, R x y → x ≠ .inr v ∧ y ≠ .inr v) {b : α ⊕ β}
    (hab : Relation.EqvGen R (.inr v) b) : b = .inr v := by
  have hinv : ∀ x y, Relation.EqvGen R x y → (x = .inr v ↔ y = .inr v) := fun x y hxy ↦ by
    induction hxy with
    | rel _ _ r => exact ⟨fun h ↦ absurd h (hR _ _ r).1, fun h ↦ absurd h (hR _ _ r).2⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  exact (hinv (.inr v) b hab).mp rfl

private lemma parallelSetoid_eq_inl_of_unlabelled {k l : ℕ} {F₁ F₂ : BilabelledGraph k l}
    {v : F₁.Vertex} (hv : v ∉ Set.range F₁.inLabel ∧ v ∉ Set.range F₁.outLabel)
    {b : F₁.Vertex ⊕ F₂.Vertex} (hab : (parallelSetoid F₁ F₂).r (.inl v) b) : b = .inl v :=
  eqvGen_ne_inl_of_rel (fun _ _ r ↦ by
    rcases r with ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · exact ⟨fun h ↦ hv.1 ⟨i, Sum.inl.inj h⟩, by simp⟩
    · exact ⟨fun h ↦ hv.2 ⟨j, Sum.inl.inj h⟩, by simp⟩) hab

lemma seriesSetoid_eq_inl_of_not_outLabel {k l m : ℕ}
    {F₁ : BilabelledGraph k l} {F₂ : BilabelledGraph l m}
    {v : F₁.Vertex} (hv : v ∉ Set.range F₁.outLabel)
    {b : F₁.Vertex ⊕ F₂.Vertex} (hab : (seriesSetoid F₁ F₂).r (.inl v) b) : b = .inl v :=
  eqvGen_ne_inl_of_rel (fun _ _ ⟨i, h1, h2⟩ ↦ ⟨fun h ↦ hv ⟨i, Sum.inl.inj (h1 ▸ h)⟩,
    fun h ↦ by cases h2.symm.trans h⟩) hab

/-- Isomorphism lifting deletion of an unlabelled left vertex through a sum-quotient graph. -/
@[expose] noncomputable def sumQuotientDelUnlabLeftIso {k₁ l₁ k₂ l₂ k₃ l₃ : ℕ}
    (B : BilabelledGraph k₁ l₁) (P₂ : BilabelledGraph k₂ l₂) (v : B.Vertex) [DecidableEq B.Vertex]
    (hv : v ∉ Set.range B.inLabel ∧ v ∉ Set.range B.outLabel)
    (s : Setoid (B.Vertex ⊕ P₂.Vertex))
    (s' : Setoid ((B.deleteUnlabelled v hv).Vertex ⊕ P₂.Vertex))
    (inL : Fin k₃ → Quotient s) (outL : Fin l₃ → Quotient s)
    (inL' : Fin k₃ → Quotient s') (outL' : Fin l₃ → Quotient s')
    (hs_to : ∀ a b, s'.r a b →
      Quotient.mk s (Sum.map Subtype.val id a) = Quotient.mk s (Sum.map Subtype.val id b))
    (hs_iso : ∀ b, s.r (.inl v) b → b = .inl v)
    (hs_opt : ∀ a b, s.r a b →
      Sum.elim (fun w ↦ if hw : w = v then none else some (Quotient.mk s' (.inl ⟨w, hw⟩)))
          (fun y ↦ some (Quotient.mk s' (.inr y))) a =
        Sum.elim (fun w ↦ if hw : w = v then none else some (Quotient.mk s' (.inl ⟨w, hw⟩)))
          (fun y ↦ some (Quotient.mk s' (.inr y))) b)
    (hv₀ : Quotient.mk s (.inl v) ∉ Set.range inL ∧ Quotient.mk s (.inl v) ∉ Set.range outL)
    (hin : ∀ i, ∃ a, inL' i = Quotient.mk s' a ∧ Quotient.mk s (Sum.map Subtype.val id a) = inL i)
    (hout : ∀ j, ∃ b, outL' j = Quotient.mk s' b ∧
      Quotient.mk s (Sum.map Subtype.val id b) = outL j) :
    (mkSumQuotient (B.deleteUnlabelled v hv) P₂ s' inL' outL').Iso
      ((mkSumQuotient B P₂ s inL outL).deleteUnlabelled _ hv₀) :=
  let optMap : Quotient s → Option (Quotient s') := Quotient.lift _ hs_opt
  have hsome : ∀ x : {q : Quotient s // q ≠ Quotient.mk s (.inl v)}, (optMap x.1).isSome := by
    rintro ⟨q, hq⟩; obtain ⟨w | _, rfl⟩ := Quotient.exists_rep q
    · have hw : w ≠ v := fun hw ↦ hq (by rw [hw])
      change (if hw : w = v then none else some _).isSome = true; simp [hw]
    · rfl
  let fwd : Quotient s' → {q : Quotient s // q ≠ Quotient.mk s (.inl v)} :=
    Quotient.lift (fun a ↦ ⟨Quotient.mk s (Sum.map Subtype.val id a), fun h ↦ by
      rcases a with ⟨w, hw⟩ | _
      · exact hw (Sum.inl.inj (hs_iso _ (Quotient.exact h.symm)))
      · cases hs_iso _ (Quotient.exact h.symm)⟩) fun _ _ hab ↦ Subtype.ext (hs_to _ _ hab)
  let eqv : Quotient s' ≃ {q : Quotient s // q ≠ Quotient.mk s (.inl v)} :=
    ⟨fwd, fun x ↦ (optMap x.1).get (hsome x),
     fun q ↦ Quotient.inductionOn q fun a ↦ by
       rcases a with ⟨w, hw⟩ | _
       · change (if hw' : w = v then none else some _).get _ = _
         split_ifs; · contradiction
         · rfl
       · rfl,
     fun ⟨q, hq⟩ ↦ by
       obtain ⟨w | _, rfl⟩ := Quotient.exists_rep q
       · apply Subtype.ext; have hw : w ≠ v := fun hw ↦ hq (by rw [hw])
         have hget : (optMap (Quotient.mk s (.inl w))).get
             (hsome ⟨Quotient.mk s (.inl w), hq⟩) = Quotient.mk s' (.inl ⟨w, hw⟩) := by
           change (if hw' : w = v then none else some _).get _ = _
           split_ifs; · contradiction
           · rfl
         change (fwd ((optMap _).get _)).1 = _; rw [hget]; rfl
       · rfl⟩
  ⟨eqv, @fun a b ↦ ⟨fun ⟨_, _, hp, hq, hbr⟩ ↦ by
      rcases hbr with ⟨u, w, rfl, rfl, huv⟩ | ⟨u, w, rfl, rfl, huv⟩
      · exact ⟨.inl ⟨u, fun h ↦ (eqv a).2 (hp.symm.trans (by rw [h]))⟩,
          .inl ⟨w, fun h ↦ (eqv b).2 (hq.symm.trans (by rw [h]))⟩,
          (eqv.injective (Subtype.ext hp.symm)).symm, (eqv.injective (Subtype.ext hq.symm)).symm,
          .inl ⟨_, _, rfl, rfl, huv⟩⟩
      · exact ⟨.inr u, .inr w, (eqv.injective (Subtype.ext hp.symm)).symm,
          (eqv.injective (Subtype.ext hq.symm)).symm, .inr ⟨u, w, rfl, rfl, huv⟩⟩,
     fun ⟨_, _, hp, hq, hbr⟩ ↦ by
      rcases hbr with ⟨u, w, rfl, rfl, huv⟩ | ⟨u, w, rfl, rfl, huv⟩
      · exact ⟨.inl u.1, .inl w.1, congrArg (fun z ↦ (eqv z).1) hp,
          congrArg (fun z ↦ (eqv z).1) hq, .inl ⟨u.1, w.1, rfl, rfl, huv⟩⟩
      · exact ⟨.inr u, .inr w, congrArg (fun z ↦ (eqv z).1) hp,
          congrArg (fun z ↦ (eqv z).1) hq, .inr ⟨u, w, rfl, rfl, huv⟩⟩⟩,
   fun i ↦ Subtype.ext
     (by let ⟨_, ha, h⟩ := hin i; exact (congrArg (fun q ↦ (eqv q).1) ha).trans h),
   fun j ↦ Subtype.ext
     (by let ⟨_, hb, h⟩ := hout j; exact (congrArg (fun q ↦ (eqv q).1) hb).trans h)⟩

private lemma parallel_delUnlab_hv₀ {k l : ℕ} (B P₂ : BilabelledGraph k l) (v : B.Vertex)
    (hv : v ∉ Set.range B.inLabel ∧ v ∉ Set.range B.outLabel) :
    Quotient.mk (parallelSetoid B P₂) (.inl v) ∉ Set.range (B.parallel P₂).inLabel ∧
      Quotient.mk (parallelSetoid B P₂) (.inl v) ∉ Set.range (B.parallel P₂).outLabel :=
  ⟨fun ⟨i, hi⟩ ↦ hv.1 ⟨i, Sum.inl.inj (parallelSetoid_eq_inl_of_unlabelled hv
      (Quotient.exact hi.symm))⟩,
   fun ⟨j, hj⟩ ↦ hv.2 ⟨j, Sum.inl.inj (parallelSetoid_eq_inl_of_unlabelled hv
      (Quotient.exact hj.symm))⟩⟩

private noncomputable def parallelDelUnlabLeftIso {k l : ℕ}
    (B P₂ : BilabelledGraph k l) (v : B.Vertex) [DecidableEq B.Vertex]
    (hv : v ∉ Set.range B.inLabel ∧ v ∉ Set.range B.outLabel) :
    ((B.deleteUnlabelled v hv).parallel P₂).Iso
      ((B.parallel P₂).deleteUnlabelled _ (parallel_delUnlab_hv₀ B P₂ v hv)) :=
  sumQuotientDelUnlabLeftIso B P₂ v hv _ _ _ _ _ _
    (parallel_lift_eq _ (fun i ↦ pSoundIn _ _ i) (fun j ↦ pSoundOut _ _ j))
    (fun _ hab ↦ parallelSetoid_eq_inl_of_unlabelled hv hab)
    (parallel_lift_eq _
      (fun i ↦ by
        simp only [Sum.elim_inl, show B.inLabel i ≠ v from fun h ↦ hv.1 ⟨i, h⟩, ↓reduceDIte]
        exact congrArg some (pSoundIn _ _ i))
      (fun j ↦ by
        simp only [Sum.elim_inl, show B.outLabel j ≠ v from fun h ↦ hv.2 ⟨j, h⟩, ↓reduceDIte]
        exact congrArg some (pSoundOut _ _ j)))
    (parallel_delUnlab_hv₀ B P₂ v hv) (fun _ ↦ ⟨_, rfl, rfl⟩) (fun _ ↦ ⟨_, rfl, rfl⟩)

lemma series_delUnlab_hv₀ {k l m : ℕ} (B : BilabelledGraph k l) (P₂ : BilabelledGraph l m)
    (v : B.Vertex) (hv : v ∉ Set.range B.inLabel ∧ v ∉ Set.range B.outLabel) :
    Quotient.mk (seriesSetoid B P₂) (.inl v) ∉ Set.range (B.series P₂).inLabel ∧
      Quotient.mk (seriesSetoid B P₂) (.inl v) ∉ Set.range (B.series P₂).outLabel :=
  ⟨fun ⟨i, hi⟩ ↦ hv.1 ⟨i, Sum.inl.inj (seriesSetoid_eq_inl_of_not_outLabel hv.2
      (Quotient.exact hi.symm))⟩,
   fun ⟨_, hj⟩ ↦ by cases seriesSetoid_eq_inl_of_not_outLabel hv.2 (Quotient.exact hj.symm)⟩

/-- Isomorphism commuting left unlabelled-vertex deletion with series composition. -/
@[expose] noncomputable def seriesDelUnlabLeftIso {k l m : ℕ}
    (B : BilabelledGraph k l) (P₂ : BilabelledGraph l m) (v : B.Vertex) [DecidableEq B.Vertex]
    (hv : v ∉ Set.range B.inLabel ∧ v ∉ Set.range B.outLabel) :
    ((B.deleteUnlabelled v hv).series P₂).Iso
      ((B.series P₂).deleteUnlabelled _ (series_delUnlab_hv₀ B P₂ v hv)) :=
  sumQuotientDelUnlabLeftIso B P₂ v hv _ _ _ _ _ _
    (series_lift_eq _ (fun i ↦ sSound _ _ i))
    (fun _ hab ↦ seriesSetoid_eq_inl_of_not_outLabel hv.2 hab)
    (series_lift_eq _ (fun i ↦ by
      simp only [Sum.elim_inl, show B.outLabel i ≠ v from fun h ↦ hv.2 ⟨i, h⟩, ↓reduceDIte]
      exact congrArg some (sSound _ _ i)))
    (series_delUnlab_hv₀ B P₂ v hv) (fun _ ↦ ⟨_, rfl, rfl⟩) (fun _ ↦ ⟨_, rfl, rfl⟩)

/-- Quotient equivalence identifying a contracted left vertex pair inside a sum quotient. -/
@[expose] def sumQuotientContractEquiv {k₁ l₁ k₂ l₂ : ℕ}
    (F₁ : BilabelledGraph k₁ l₁) (F₂ : BilabelledGraph k₂ l₂) (u v : F₁.Vertex)
    (s : Setoid (F₁.Vertex ⊕ F₂.Vertex))
    (s' : Setoid ((F₁.contractEdge u v).Vertex ⊕ F₂.Vertex))
    (hs' : ∀ a b, s'.r a b →
      Sum.elim (Quotient.lift (fun x ↦ contractProj
          s(Quotient.mk s (.inl u), Quotient.mk s (.inl v)) (Quotient.mk s (.inl x)))
          (edgeSetoid_lift_eq _ (Quotient.sound (.inr rfl))))
        (fun y ↦ contractProj
          s(Quotient.mk s (.inl u), Quotient.mk s (.inl v)) (Quotient.mk s (.inr y))) a =
      Sum.elim (Quotient.lift (fun x ↦ contractProj
          s(Quotient.mk s (.inl u), Quotient.mk s (.inl v)) (Quotient.mk s (.inl x)))
          (edgeSetoid_lift_eq _ (Quotient.sound (.inr rfl))))
        (fun y ↦ contractProj
          s(Quotient.mk s (.inl u), Quotient.mk s (.inl v)) (Quotient.mk s (.inr y))) b)
    (hs : ∀ a b, s.r a b →
      Sum.elim (fun x ↦ Quotient.mk s' (.inl (contractProj s(u, v) x)))
        (fun y ↦ Quotient.mk s' (.inr y)) a =
      Sum.elim (fun x ↦ Quotient.mk s' (.inl (contractProj s(u, v) x)))
        (fun y ↦ Quotient.mk s' (.inr y)) b) :
    Quotient s' ≃ Quotient (edgeSetoid s(Quotient.mk s (.inl u), Quotient.mk s (.inl v))) :=
  ⟨Quotient.lift _ hs', Quotient.lift (Quotient.lift _ hs) (edgeSetoid_lift_eq _
     (congrArg (fun z ↦ Quotient.mk s' (.inl z)) (Quotient.sound (.inr rfl)))),
   fun q ↦ Quotient.inductionOn q fun x ↦ by
     rcases x with c | _; · exact Quotient.inductionOn c fun _ ↦ rfl
     · rfl,
   fun q ↦ Quotient.inductionOn q fun p ↦ Quotient.inductionOn p fun x ↦ by cases x <;> rfl⟩

lemma isMinor_deleteLoops_sumQuotient_left {k₁ l₁ k₂ l₂ k₃ l₃ : ℕ}
    {M₁ P₁ : BilabelledGraph k₁ l₁} (P₂ : BilabelledGraph k₂ l₂)
    (S : ∀ B : BilabelledGraph k₁ l₁, Setoid (B.Vertex ⊕ P₂.Vertex))
    (inL : ∀ B : BilabelledGraph k₁ l₁, Fin k₃ → Quotient (S B))
    (outL : ∀ B : BilabelledGraph k₁ l₁, Fin l₃ → Quotient (S B))
    (h_iso : ∀ {A B : BilabelledGraph k₁ l₁}, A.Iso B →
      (mkSumQuotient A P₂ (S A) (inL A) (outL A)).Iso (mkSumQuotient B P₂ (S B) (inL B) (outL B)))
    (h_unlab : ∀ (B : BilabelledGraph k₁ l₁) (v : B.Vertex) [DecidableEq B.Vertex]
      (hv : v ∉ Set.range B.inLabel ∧ v ∉ Set.range B.outLabel),
      ∃ hv₀ : Quotient.mk (S B) (.inl v) ∉ Set.range (inL B) ∧
          Quotient.mk (S B) (.inl v) ∉ Set.range (outL B),
        Nonempty ((mkSumQuotient (B.deleteUnlabelled v hv) P₂ (S _) (inL _) (outL _)).Iso
          ((mkSumQuotient B P₂ (S B) (inL B) (outL B)).deleteUnlabelled _ hv₀)))
    (h_del : ∀ (B : BilabelledGraph k₁ l₁) (u v : B.Vertex),
      {eqv : Quotient (S (B.deleteEdge u v)) ≃ Quotient (S B) //
        (∀ z, eqv (Quotient.mk _ z) = Quotient.mk (S B) z) ∧
        (∀ i, eqv (inL _ i) = inL B i) ∧ (∀ j, eqv (outL _ j) = outL B j)})
    (h_con : ∀ (B : BilabelledGraph k₁ l₁) (u v : B.Vertex),
      {eqv : Quotient (S (B.contractEdge u v)) ≃ Quotient (edgeSetoid
          s(Quotient.mk (S B) (.inl u), Quotient.mk (S B) (.inl v))) //
        (∀ x, eqv (Quotient.mk _ (.inl (contractProj s(u, v) x))) =
          contractProj _ (Quotient.mk (S B) (.inl x))) ∧
        (∀ y, eqv (Quotient.mk _ (.inr y)) = contractProj _ (Quotient.mk (S B) (.inr y))) ∧
        (∀ i, eqv (inL _ i) = contractProj _ (inL B i)) ∧
        (∀ j, eqv (outL _ j) = contractProj _ (outL B j))})
    (h₁ : M₁.IsMinor P₁) :
    (mkSumQuotient M₁ P₂ (S M₁) (inL M₁) (outL M₁)).deleteLoops.IsMinor
      (mkSumQuotient P₁ P₂ (S P₁) (inL P₁) (outL P₁)).deleteLoops := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | @head A B hstep _ ih =>
    refine .trans ?_ ih; cases hstep with
    | iso e => exact .of_iso (deleteLoopsIsoOfIso (h_iso e))
    | deleteEdge u v _ =>
      obtain ⟨eqv, hmk, hinL, houtL⟩ := h_del B u v
      refine isMinor_of_equiv_adj_le eqv hinL houtL fun a b ⟨hne, _, _, hp, hq, hbr⟩ ↦
        ⟨eqv.injective.ne hne, _, _, (hmk _).symm.trans (congrArg eqv hp),
          (hmk _).symm.trans (congrArg eqv hq),
          hbr.imp (fun ⟨x, y, hx, hy, hxy, _⟩ ↦ ⟨x, y, hx, hy, hxy⟩) id⟩
    | deleteUnlabelled v hv =>
      classical
      obtain ⟨hv₀, ⟨iso₀⟩⟩ := h_unlab B v hv
      let GB := mkSumQuotient B P₂ (S B) (inL B) (outL B)
      exact (BilabelledGraph.IsMinor.of_iso (F := GB.deleteLoops.deleteUnlabelled _ hv₀)
        ⟨(deleteLoopsIsoOfIso iso₀).toEquiv,
         @fun _ _ ↦ (and_congr Subtype.val_injective.ne_iff Iff.rfl).trans
           (deleteLoopsIsoOfIso iso₀).map_adj_iff',
         (deleteLoopsIsoOfIso iso₀).map_inLabel', (deleteLoopsIsoOfIso iso₀).map_outLabel'⟩).trans
        (Relation.ReflTransGen.single (.deleteUnlabelled (F := GB.deleteLoops) _ hv₀))
    | contractEdge u v _ hadj =>
      let u₀ := Quotient.mk (S B) (.inl u); let v₀ := Quotient.mk (S B) (.inl v)
      obtain ⟨eqv, heq_inl, heq_inr, hinL, houtL⟩ := h_con B u v
      by_cases heq : u₀ = v₀
      · let diagEqv : Quotient (edgeSetoid s(u₀, v₀)) ≃ Quotient (S B) :=
          ⟨Quotient.lift id (edgeSetoid_lift_eq id heq), contractProj _,
           fun q ↦ Quotient.inductionOn q fun _ ↦ Quotient.sound (.inl rfl), fun _ ↦ rfl⟩
        refine isMinor_of_equiv_adj_le (eqv.trans diagEqv)
          (fun i ↦ congrArg diagEqv (hinL i)) (fun j ↦ congrArg diagEqv (houtL j)) ?_
        rintro a b ⟨hne, _, _, hp, hq, ⟨_, _, rfl, rfl, x₀, y₀, hx₀, hy₀, hxy₀, _⟩ |
            ⟨x, y, rfl, rfl, hxy⟩⟩
        · exact ⟨(eqv.trans diagEqv).injective.ne hne, .inl x₀, .inl y₀,
            (by rw [← hx₀, heq_inl]; rfl : Quotient.mk (S B) (.inl x₀) = diagEqv (eqv _)).trans
              (congrArg (eqv.trans diagEqv) hp),
            (by rw [← hy₀, heq_inl]; rfl : Quotient.mk (S B) (.inl y₀) = diagEqv (eqv _)).trans
              (congrArg (eqv.trans diagEqv) hq), .inl ⟨x₀, y₀, rfl, rfl, hxy₀⟩⟩
        · exact ⟨(eqv.trans diagEqv).injective.ne hne, .inr x, .inr y,
            (by rw [heq_inr]; rfl : Quotient.mk (S B) (.inr x) = diagEqv (eqv _)).trans
              (congrArg (eqv.trans diagEqv) hp),
            (by rw [heq_inr]; rfl : Quotient.mk (S B) (.inr y) = diagEqv (eqv _)).trans
              (congrArg (eqv.trans diagEqv) hq), .inr ⟨x, y, rfl, rfl, hxy⟩⟩
      · let GB := mkSumQuotient B P₂ (S B) (inL B) (outL B)
        refine (isMinor_of_equiv_adj_le eqv hinL houtL ?_).trans
          (Relation.ReflTransGen.single (.contractEdge (F := GB.deleteLoops) u₀ v₀ heq
            ⟨heq, .inl u, .inl v, rfl, rfl, .inl ⟨u, v, rfl, rfl, hadj⟩⟩))
        rintro a b ⟨hne_ab, _, _, hp, hq, hbr⟩
        have hne_p : eqv a ≠ eqv b := eqv.injective.ne hne_ab
        have mkAdj (p q : B.Vertex ⊕ P₂.Vertex)
            (ha : contractProj s(u₀, v₀) (Quotient.mk (S B) p) = eqv a)
            (hb : contractProj s(u₀, v₀) (Quotient.mk (S B) q) = eqv b)
            (hpq : SumBr B P₂ p q) :
            (GB.deleteLoops.contractEdge u₀ v₀).graph.adj (eqv a) (eqv b) :=
          ⟨_, _, ha, hb, ⟨fun h ↦ hne_p (ha.symm.trans (congrArg _ h |>.trans hb)), p, q,
            rfl, rfl, hpq⟩, fun h ↦ hne_p (ha.symm.trans
            ((contractProj_eq_iff.mpr (.inr h)).trans hb))⟩
        rcases hbr with ⟨_, _, rfl, rfl, u', v', hx, hy, huv, _⟩ | ⟨u', v', rfl, rfl, huv⟩
        · exact mkAdj (.inl u') (.inl v') (by rw [← hp, ← hx, heq_inl])
            (by rw [← hq, ← hy, heq_inl]) (.inl ⟨u', v', rfl, rfl, huv⟩)
        · exact mkAdj (.inr u') (.inr v') (by rw [← hp, heq_inr])
            (by rw [← hq, heq_inr]) (.inr ⟨u', v', rfl, rfl, huv⟩)

private lemma isMinor_deleteLoops_parallel_left {k l : ℕ}
    {M₁ P₁ P₂ : BilabelledGraph k l} (h₁ : M₁.IsMinor P₁) :
    (M₁.parallel P₂).deleteLoops.IsMinor (P₁.parallel P₂).deleteLoops :=
  isMinor_deleteLoops_sumQuotient_left P₂ (fun B ↦ parallelSetoid B P₂)
    (fun B i ↦ Quotient.mk _ (.inl (B.inLabel i)))
    (fun B j ↦ Quotient.mk _ (.inl (B.outLabel j))) (fun e ↦ parallel_iso_left e P₂)
    (fun B v _ hv ↦ ⟨_, ⟨parallelDelUnlabLeftIso B P₂ v hv⟩⟩)
    (fun _ _ _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩)
    (fun B u v ↦ ⟨sumQuotientContractEquiv B P₂ u v _ _
      (parallel_lift_eq (F₁ := B.contractEdge u v) (F₂ := P₂) _
        (fun i ↦ congrArg (contractProj _) (pSoundIn _ _ i))
        (fun j ↦ congrArg (contractProj _) (pSoundOut _ _ j)))
      (parallel_lift_eq (F₁ := B) (F₂ := P₂) _
        (fun i ↦ pSoundIn _ _ i) (fun j ↦ pSoundOut _ _ j)),
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩) h₁

/-- Lemma `lem:mppl` (1) (repaired with `(M₁.parallel M₂).IsSimple`; see Source Discrepancies #1):
parallel composition preserves bilabelled minors whenever `M₁ ⊙ M₂` is simple. -/
theorem isMinor_parallel_of_isMinor {k l : ℕ}
    {M₁ M₂ P₁ P₂ : BilabelledGraph k l} (h₁ : M₁.IsMinor P₁) (h₂ : M₂.IsMinor P₂)
    (hsimp : (M₁.parallel M₂).IsSimple) : (M₁.parallel M₂).IsMinor (P₁.parallel P₂) :=
  (BilabelledGraph.IsMinor.of_iso (iso_deleteLoops_of_isSimple hsimp)).trans
    (((isMinor_deleteLoops_parallel_left h₁).trans
      ((BilabelledGraph.IsMinor.of_iso (deleteLoopsIsoOfIso (parallel_comm_iso P₁ M₂))).trans
        ((isMinor_deleteLoops_parallel_left h₂).trans (BilabelledGraph.IsMinor.of_iso
          (deleteLoopsIsoOfIso (parallel_comm_iso P₂ P₁)))))).trans
      (BilabelledGraph.IsMinor.deleteLoops _))

/-- Isomorphism factoring an edge deletion on a sum-quotient graph onto its two factors. -/
@[expose] def sumQuotientDeleteEdgeIso {k₁ l₁ k₂ l₂ k₃ l₃ : ℕ}
    (P₁ : BilabelledGraph k₁ l₁) (P₂ : BilabelledGraph k₂ l₂)
    (s : Setoid (P₁.Vertex ⊕ P₂.Vertex)) (inL : Fin k₃ → Quotient s) (outL : Fin l₃ → Quotient s)
    (u₀ v₀ : Quotient s) :
    let P₁' : Sym2 P₁.Vertex → Prop := fun p ↦
      ∀ a b, s(a, b) = p → s(Quotient.mk s (.inl a), Quotient.mk s (.inl b)) ≠ s(u₀, v₀)
    let P₂' : Sym2 P₂.Vertex → Prop := fun p ↦
      ∀ a b, s(a, b) = p → s(Quotient.mk s (.inr a), Quotient.mk s (.inr b)) ≠ s(u₀, v₀)
    ((mkSumQuotient P₁ P₂ s inL outL).deleteEdge u₀ v₀).Iso
      (mkSumQuotient (P₁.deleteEdges P₁') (P₂.deleteEdges P₂') s inL outL) := by
  intro P₁' P₂'
  have hP₁ (a b) : P₁' s(a, b) ↔ s(Quotient.mk s (.inl a), Quotient.mk s (.inl b)) ≠ s(u₀, v₀) :=
    sym2_forall_iff _ (fun h e ↦ h (Sym2.eq_swap.trans e)) a b
  have hP₂ (a b) : P₂' s(a, b) ↔ s(Quotient.mk s (.inr a), Quotient.mk s (.inr b)) ≠ s(u₀, v₀) :=
    sym2_forall_iff _ (fun h e ↦ h (Sym2.eq_swap.trans e)) a b
  refine ⟨Equiv.refl _, @fun a b ↦ ⟨fun ⟨p, q, hp, hq, hbr⟩ ↦ ⟨⟨p, q, hp, hq, hbr.imp
      (fun ⟨u, v, ha, hb, h1, _⟩ ↦ ⟨u, v, ha, hb, h1⟩)
      (fun ⟨u, v, ha, hb, h2, _⟩ ↦ ⟨u, v, ha, hb, h2⟩)⟩, ?_⟩,
    fun ⟨⟨p, q, hp, hq, hbr⟩, hne⟩ ↦ ⟨p, q, hp, hq, hbr.imp
      (fun ⟨u, v, ha, hb, h1⟩ ↦ ⟨u, v, ha, hb, h1, (hP₁ u v).mpr fun hp' ↦ hne <| by
        change s(a, b) = s(u₀, v₀); rw [← hp, ← hq, ha, hb]; exact hp'⟩)
      (fun ⟨u, v, ha, hb, h2⟩ ↦ ⟨u, v, ha, hb, h2, (hP₂ u v).mpr fun hp' ↦ hne <| by
        change s(a, b) = s(u₀, v₀); rw [← hp, ← hq, ha, hb]; exact hp'⟩)⟩⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  rcases hbr with ⟨u, v, ha, hb, _, hk⟩ | ⟨u, v, ha, hb, _, hk⟩
  · have ha' : Quotient.mk s (.inl u) = a := (congrArg (Quotient.mk s) ha.symm).trans hp
    have hb' : Quotient.mk s (.inl v) = b := (congrArg (Quotient.mk s) hb.symm).trans hq
    exact ha' ▸ hb' ▸ (hP₁ u v).mp hk
  · have ha' : Quotient.mk s (.inr u) = a := (congrArg (Quotient.mk s) ha.symm).trans hp
    have hb' : Quotient.mk s (.inr v) = b := (congrArg (Quotient.mk s) hb.symm).trans hq
    exact ha' ▸ hb' ▸ (hP₂ u v).mp hk

lemma sumQuotient_contract_left {k₁ l₁ k₂ l₂ k₃ l₃ : ℕ}
    (P₁ : BilabelledGraph k₁ l₁) (P₂ : BilabelledGraph k₂ l₂)
    (s : Setoid (P₁.Vertex ⊕ P₂.Vertex)) (inL : Fin k₃ → Quotient s) (outL : Fin l₃ → Quotient s)
    (u v : P₁.Vertex) (huv : P₁.graph.adj u v)
    (hne : Quotient.mk s (.inl u) ≠ Quotient.mk s (.inl v))
    (P₁k : Sym2 P₁.Vertex → Prop) (P₂k : Sym2 P₂.Vertex → Prop)
    (hP₁k : P₁k = fun p ↦ p = s(u, v) ∨ ∀ a b, s(a, b) = p →
      s(Quotient.mk s (.inl a), Quotient.mk s (.inl b)) ≠
        s(Quotient.mk s (.inl u), Quotient.mk s (.inl v)))
    (hP₂k : P₂k = fun p ↦ ∀ a b, s(a, b) = p →
      s(Quotient.mk s (.inr a), Quotient.mk s (.inr b)) ≠
        s(Quotient.mk s (.inl u), Quotient.mk s (.inl v)))
    (s' : Setoid (((P₁.deleteEdges P₁k).contractEdge u v).Vertex ⊕ (P₂.deleteEdges P₂k).Vertex))
    (inL' : Fin k₃ → Quotient s') (outL' : Fin l₃ → Quotient s')
    (eqv_con : Quotient s' ≃ Quotient (edgeSetoid
      s(Quotient.mk s (.inl u), Quotient.mk s (.inl v))))
    (he_inl : ∀ x : (P₁.deleteEdges P₁k).Vertex,
      eqv_con (Quotient.mk s' (.inl (contractProj s(u, v) x))) =
        contractProj _ (Quotient.mk s (.inl x)))
    (he_inr : ∀ y : (P₂.deleteEdges P₂k).Vertex,
      eqv_con (Quotient.mk s' (.inr y)) = contractProj _ (Quotient.mk s (.inr y)))
    (hin_con : ∀ i, eqv_con (inL' i) = contractProj _ (inL i))
    (hout_con : ∀ j, eqv_con (outL' j) = contractProj _ (outL j)) :
    let u₀ := Quotient.mk s (.inl u); let v₀ := Quotient.mk s (.inl v)
    ∃ e : ((mkSumQuotient P₁ P₂ s inL outL).contractEdge u₀ v₀).Iso
        (mkSumQuotient ((P₁.deleteEdges P₁k).contractEdge u v) (P₂.deleteEdges P₂k)
          s' inL' outL'),
      (∀ x, e.toEquiv (contractProj s(u₀, v₀) (Quotient.mk s (.inl x))) =
        Quotient.mk s' (.inl (contractProj s(u, v) x))) ∧
      ((P₁.deleteEdges P₁k).contractEdge u v).IsMinor P₁ ∧ (P₂.deleteEdges P₂k).IsMinor P₂ := by
  let Q₁ := P₁.deleteEdges P₁k; let Q₂ := P₂.deleteEdges P₂k
  let u₀ := Quotient.mk s (.inl u); let v₀ := Quotient.mk s (.inl v)
  let heqv_del : ((mkSumQuotient P₁ P₂ s inL outL).contractEdge u₀ v₀).Iso
      ((mkSumQuotient Q₁ Q₂ s inL outL).contractEdge u₀ v₀) :=
    ⟨Equiv.refl _, @fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
      ⟨fun ⟨x, y, hx, hy, ⟨p, q, hp, hq, hbr⟩, hs⟩ ↦ ⟨x, y, hx, hy, ⟨p, q, hp, hq, hbr.imp
        (fun ⟨c, d, ha, hb, h1, _⟩ ↦ ⟨c, d, ha, hb, h1⟩)
        (fun ⟨c, d, ha, hb, h2, _⟩ ↦ ⟨c, d, ha, hb, h2⟩)⟩, hs⟩,
      fun ⟨x, y, hx, hy, ⟨p, q, hp, hq, hbr⟩, hs⟩ ↦ ⟨x, y, hx, hy, ⟨p, q, hp, hq, hbr.imp
        (fun ⟨c, d, ha, hb, h1⟩ ↦ ⟨c, d, ha, hb, h1, hP₁k.symm ▸ .inr fun _ _ hab hq₀ ↦ hs <| by
          rw [← hp, ← hq, ha, hb]; exact (Sym2.eq_iff.mp hab).elim
            (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hq₀) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Sym2.eq_swap.trans hq₀)⟩)
        (fun ⟨c, d, ha, hb, h2⟩ ↦ ⟨c, d, ha, hb, h2, hP₂k.symm ▸ fun _ _ hab hq₀ ↦ hs <| by
          rw [← hp, ← hq, ha, hb]; exact (Sym2.eq_iff.mp hab).elim
            (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hq₀) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Sym2.eq_swap.trans hq₀)⟩)⟩,
        hs⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let he_con : (mkSumQuotient (Q₁.contractEdge u v) Q₂ s' inL' outL').Iso
      ((mkSumQuotient Q₁ Q₂ s inL outL).contractEdge u₀ v₀) := by
    refine ⟨eqv_con, @fun a b ↦ ⟨fun ⟨x, y, hx, hy, ⟨_, _, hp, hq, hbr⟩, hne_s⟩ ↦ ?_,
      fun ⟨_, _, hp, hq, hbr⟩ ↦ ?_⟩, hin_con, hout_con⟩
    · rcases hbr with ⟨u', v', rfl, rfl, huv⟩ | ⟨u', v', rfl, rfl, huv⟩
      · exact ⟨.inl _, .inl _, eqv_con.injective ((he_inl u').trans (hp.symm ▸ hx)),
          eqv_con.injective ((he_inl v').trans (hq.symm ▸ hy)),
          .inl ⟨_, _, rfl, rfl, u', v', rfl, rfl, huv, fun hpair ↦ hne_s <| by
            rw [← hp, ← hq]; exact (Sym2.eq_iff.mp hpair).elim
              (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Sym2.eq_swap)⟩⟩
      · exact ⟨.inr u', .inr v', eqv_con.injective ((he_inr u').trans (hp.symm ▸ hx)),
          eqv_con.injective ((he_inr v').trans (hq.symm ▸ hy)), .inr ⟨u', v', rfl, rfl, huv⟩⟩
    · rcases hbr with ⟨_, _, rfl, rfl, u', v', hx, hy, huv, hne'⟩ | ⟨u', v', rfl, rfl, huv⟩
      · exact ⟨Quotient.mk s (.inl u'), Quotient.mk s (.inl v'),
          (he_inl u').symm.trans (congrArg (fun z ↦ eqv_con (Quotient.mk s' (.inl z))) hx |>.trans
            (congrArg eqv_con hp)),
          (he_inl v').symm.trans (congrArg (fun z ↦ eqv_con (Quotient.mk s' (.inl z))) hy |>.trans
            (congrArg eqv_con hq)),
          ⟨.inl u', .inl v', rfl, rfl, .inl ⟨u', v', rfl, rfl, huv⟩⟩,
          fun hp' ↦ hne' ((hP₁k ▸ huv.2).resolve_right fun hn ↦ hn u' v' rfl hp')⟩
      · exact ⟨Quotient.mk s (.inr u'), Quotient.mk s (.inr v'),
          (he_inr u').symm.trans (congrArg eqv_con hp),
          (he_inr v').symm.trans (congrArg eqv_con hq),
          ⟨.inr u', .inr v', rfl, rfl, .inr ⟨u', v', rfl, rfl, huv⟩⟩, (hP₂k ▸ huv.2) u' v' rfl⟩
  exact ⟨heqv_del.trans he_con.symm, fun x ↦ (Equiv.symm_apply_eq eqv_con).mpr (he_inl x).symm,
    (Relation.ReflTransGen.single (.contractEdge (F := Q₁) u v
      (fun h ↦ hne (congrArg (fun z ↦ Quotient.mk s (.inl z)) h))
      ⟨huv, hP₁k.symm ▸ .inl rfl⟩)).trans (BilabelledGraph.IsMinor.deleteEdges P₁ P₁k),
    BilabelledGraph.IsMinor.deleteEdges P₂ P₂k⟩

private lemma parallel_contract_left {k l : ℕ} {P₁ P₂ : BilabelledGraph k l}
    (u v : P₁.Vertex) (huv : P₁.graph.adj u v)
    (hne : Quotient.mk (parallelSetoid P₁ P₂) (.inl u) ≠
      Quotient.mk (parallelSetoid P₁ P₂) (.inl v)) :
    ∃ M₁ M₂ : BilabelledGraph k l,
      Nonempty (((P₁.parallel P₂).contractEdge
        (Quotient.mk (parallelSetoid P₁ P₂) (.inl u))
        (Quotient.mk (parallelSetoid P₁ P₂) (.inl v))).Iso (M₁.parallel M₂)) ∧
      M₁.IsMinor P₁ ∧ M₂.IsMinor P₂ := by
  let s := parallelSetoid P₁ P₂; let q₀ := s(Quotient.mk s (.inl u), Quotient.mk s (.inl v))
  let P₁k : Sym2 P₁.Vertex → Prop := fun p ↦ p = s(u, v) ∨
    ∀ a b, s(a, b) = p → s(Quotient.mk s (.inl a), Quotient.mk s (.inl b)) ≠ q₀
  let P₂k : Sym2 P₂.Vertex → Prop := fun p ↦
    ∀ a b, s(a, b) = p → s(Quotient.mk s (.inr a), Quotient.mk s (.inr b)) ≠ q₀
  let Q₁ := P₁.deleteEdges P₁k; let Q₂ := P₂.deleteEdges P₂k
  let eqv_con := sumQuotientContractEquiv Q₁ Q₂ u v s _
    (parallel_lift_eq (F₁ := Q₁.contractEdge u v) (F₂ := Q₂) _
      (fun i ↦ congrArg (contractProj _) (pSoundIn _ _ i))
      (fun j ↦ congrArg (contractProj _) (pSoundOut _ _ j)))
    (parallel_lift_eq (F₁ := P₁) (F₂ := P₂) _ (fun i ↦ pSoundIn _ _ i) (fun j ↦ pSoundOut _ _ j))
  obtain ⟨e, _, h1, h2⟩ := sumQuotient_contract_left P₁ P₂ s
    (fun i ↦ Quotient.mk s (.inl (P₁.inLabel i)))
    (fun j ↦ Quotient.mk s (.inl (P₁.outLabel j))) u v huv hne P₁k P₂k
    rfl rfl (parallelSetoid (Q₁.contractEdge u v) Q₂)
    (fun i ↦ Quotient.mk _ (.inl ((Q₁.contractEdge u v).inLabel i)))
    (fun j ↦ Quotient.mk _ (.inl ((Q₁.contractEdge u v).outLabel j)))
    eqv_con (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact ⟨Q₁.contractEdge u v, Q₂, ⟨e⟩, h1, h2⟩

/-- Lemma `lem:mppl` (2): every bilabelled minor of `P₁ ⊙ P₂` decomposes up to isomorphism as
`M₁ ⊙ M₂` for bilabelled minors `M₁ ≤ P₁` and `M₂ ≤ P₂`. -/
theorem exists_parallel_iso_of_isMinor_parallel {k l : ℕ}
    {K P₁ P₂ : BilabelledGraph k l} (hKP : K.IsMinor (P₁.parallel P₂)) :
    ∃ M₁ M₂ : BilabelledGraph k l,
      Nonempty (K.Iso (M₁.parallel M₂)) ∧ M₁.IsMinor P₁ ∧ M₂.IsMinor P₂ := by
  induction hKP using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨P₁, P₂, ⟨BilabelledGraph.Iso.refl _⟩, .refl P₁, .refl P₂⟩
  | @head A B hstep _ ih =>
    obtain ⟨M₁, M₂, ⟨eB⟩, hM₁, hM₂⟩ := ih
    obtain ⟨G', ⟨eA⟩, hcase⟩ := exists_step_across_iso hstep eB
    rcases hcase with ⟨⟨eG⟩⟩ | ⟨u₀, v₀, hne, hadj, rfl⟩ | ⟨u₀, v₀, _, rfl⟩ | ⟨v₀, hv₀, rfl⟩
    · exact ⟨M₁, M₂, ⟨eA.trans eG⟩, hM₁, hM₂⟩
    · rcases hadj with ⟨a, b, ha, hb, ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩⟩
      · obtain ⟨N₁, N₂, ⟨eN⟩, hN₁, hN₂⟩ := parallel_contract_left u v huv (ha ▸ hb ▸ hne)
        exact ⟨N₁, N₂, ⟨eA.trans ((contractEdgeIsoOfEq _ (by rw [ha, hb])).symm.trans eN)⟩,
          hN₁.trans hM₁, hN₂.trans hM₂⟩
      · let ec := parallel_comm_iso M₁ M₂
        obtain ⟨N₂, N₁, ⟨eN⟩, hN₂, hN₁⟩ :=
          parallel_contract_left u v huv (show Quotient.mk (parallelSetoid M₂ M₁)
            (.inl u) ≠ Quotient.mk _ (.inl v) from ec.toEquiv.injective.ne (ha ▸ hb ▸ hne))
        exact ⟨N₁, N₂, ⟨eA.trans ((contractEdgeIsoOfSym2Map ec
          (by simp [← ha, ← hb, ec]; rfl)).trans (eN.trans (parallel_comm_iso N₂ N₁)))⟩,
          hN₁.trans hM₁, hN₂.trans hM₂⟩
    · exact ⟨_, _, ⟨eA.trans (sumQuotientDeleteEdgeIso M₁ M₂ _ _ _ u₀ v₀)⟩,
        (BilabelledGraph.IsMinor.deleteEdges M₁ _).trans hM₁,
        (BilabelledGraph.IsMinor.deleteEdges M₂ _).trans hM₂⟩
    · classical
      obtain ⟨v | v, rfl⟩ := Quotient.exists_rep v₀
      · have hv : v ∉ Set.range M₁.inLabel ∧ v ∉ Set.range M₁.outLabel :=
          ⟨fun ⟨i, hi⟩ ↦ hv₀.1 ⟨i, congrArg (fun z : M₁.Vertex ↦
              Quotient.mk (parallelSetoid M₁ M₂) (.inl z)) hi⟩,
           fun ⟨j, hj⟩ ↦ hv₀.2 ⟨j, congrArg (fun z : M₁.Vertex ↦
              Quotient.mk (parallelSetoid M₁ M₂) (.inl z)) hj⟩⟩
        exact ⟨M₁.deleteUnlabelled v hv, M₂, ⟨eA.trans (parallelDelUnlabLeftIso M₁ M₂ v hv).symm⟩,
          (Relation.ReflTransGen.single (.deleteUnlabelled v hv)).trans hM₁, hM₂⟩
      · have hv : v ∉ Set.range M₂.inLabel ∧ v ∉ Set.range M₂.outLabel :=
          ⟨fun ⟨i, hi⟩ ↦ hv₀.1 ⟨i, (pSoundIn M₁ M₂ i).trans
              (congrArg (fun z : M₂.Vertex ↦ Quotient.mk (parallelSetoid M₁ M₂) (.inr z)) hi)⟩,
           fun ⟨j, hj⟩ ↦ hv₀.2 ⟨j, (pSoundOut M₁ M₂ j).trans
              (congrArg (fun z : M₂.Vertex ↦ Quotient.mk (parallelSetoid M₁ M₂) (.inr z)) hj)⟩⟩
        have hedel := delUnlabIsoOfIso (parallel_comm_iso M₁ M₂) hv₀
          (parallel_delUnlab_hv₀ M₂ M₁ v hv) rfl
        exact ⟨M₁, M₂.deleteUnlabelled v hv, ⟨eA.trans (hedel.trans
            ((parallelDelUnlabLeftIso M₂ M₁ v hv).symm.trans
              (parallel_comm_iso (M₂.deleteUnlabelled v hv) M₁)))⟩,
          hM₁, (Relation.ReflTransGen.single (.deleteUnlabelled v hv)).trans hM₂⟩

end CompositionLemmas

end Papers.arxiv_2302_10538
