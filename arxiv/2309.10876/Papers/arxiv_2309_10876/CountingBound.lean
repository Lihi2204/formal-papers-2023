

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross J. Kang, Matthieu Rosenfeld, "On
   Vizing's problem for triangle-free graphs", arXiv:2309.10876,
   https://arxiv.org/abs/2309.10876. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GallaiTree
public import PaperLib.Combinatorics.SimpleGraph.ImproperColoring
public import Papers.arxiv_2309_10876.Convexity

import Mathlib.Analysis.MeanInequalities

/-!
# List-Coloring Preliminaries and the Hurley--Pirot--Rosenfeld Counting Bound

Formalization (under standard Lean axioms) of the list-coloring and local-coloring preliminaries and
the inductive
proper-list-coloring counting bound (following Hurley and Pirot's adaptation of Rosenfeld's
counting method) from Ross J. Kang and Matthieu Rosenfeld, *On Vizing's problem for triangle-free
graphs* (`arXiv:2309.10876`, `vizingq.tex`).

Because deleting vertices $G - v$ and $G - v - u$ during induction on $|V(G)|$ can lower vertex
degrees below a global minimum-degree threshold $\Delta_0$ while preserving the original list-size
lower bounds $|L(w)| \ge k(d(w))$ and nominal degree upper bounds $\deg_{G - v}(w) \le \deg_G(w)
\le d(w)$, we formalize the inductive counting engine for arbitrary nominal vertex-degree bounds
$d : V \to \mathbb{N}$ on finite triangle-free graphs and then specialize to local
$(k \circ \deg)$-list-assignments.

## Main declarations

- **Vertex and local list assignments**: `SimpleGraph.IsVertexListAssignment`
  (`isVertexListAssignment_def`, `isVertexListAssignment_iff`, `IsVertexListAssignment.mono`,
  `IsVertexListAssignment.anti_left`, `IsVertexListAssignment.mono_right`) and
  `SimpleGraph.IsLocalListAssignment` (`isLocalListAssignment_def`, `isLocalListAssignment_iff`,
  `isLocalListAssignment_iff_isVertexListAssignment`, `IsLocalListAssignment.mono`).
- **Available colors**: `SimpleGraph.availColors` (`availColors_def`, `mem_availColors_iff`,
  `availColors_subset`, `availColors_congr`, `availColors_eq_sdiff_image`) and
  `SimpleGraph.partialAvailColors` (`partialAvailColors_def`, `mem_partialAvailColors_iff`,
  `partialAvailColors_subset`, `partialAvailColors_congr`, `partialAvailColors_eq_availColors`).
- **Proper list colorings and counts**: `SimpleGraph.ProperListColoring` and
  `SimpleGraph.listColoringCount`, with `listColoringCount_def`,
  `listColoringCount_eq_improperListColoringCount_zero`,
  `listColoringCount_pos_iff_hasListColoring`, `listColoringCount_of_isEmpty`,
  `properListColoringEquivInduceComplSigma`,
  `listColoringCount_eq_sum_card_partialAvailColors`, and
  `listColoringCount_eq_sum_card_availColors`.
- **Hurley--Pirot--Rosenfeld nominal-degree counting engine**:
  `SimpleGraph.listColoringCount_induce_compl_mul_le_of_nominalDegree`,
  `SimpleGraph.pow_le_listColoringCount_of_nominalDegree`,
  `SimpleGraph.listColoringCount_pos_of_nominalDegree`,
  `SimpleGraph.hasListColoring_of_nominalDegree`,
  `SimpleGraph.le_div_listColoringCount_induce_compl_of_nominalDegree`, local
  `(k ∘ deg)` specializations (`listColoringCount_induce_compl_mul_le_of_isLocalListAssignment`,
  `le_div_listColoringCount_induce_compl_of_isLocalListAssignment`,
  `hasListColoring_of_isLocalListAssignment`), and the joint intended-domain non-vacuity witness
  `SimpleGraph.pow_le_listColoringCount_completeBipartiteGraph_540` on $K_{540, 540}$.

## Source correspondence

Corresponds to `vizingq.tex`:
- Section 1.1 notation and preliminaries (`\label{sec:intro}`, lines 92–109):
  `IsVertexListAssignment`, `IsLocalListAssignment`, `availColors`, `partialAvailColors`,
  `ProperListColoring`, `listColoringCount`,
  `listColoringCount_eq_improperListColoringCount_zero`,
  `listColoringCount_pos_iff_hasListColoring`, `listColoringCount_of_isEmpty`, and
  `listColoringCount_eq_sum_card_partialAvailColors`.
- Section 2 inductive counting lemma (`\label{sec:main}`, `\label{expectedsizeofB}`,
  lines 153–220): `listColoringCount_induce_compl_mul_le_of_nominalDegree`,
  `pow_le_listColoringCount_of_nominalDegree`, `listColoringCount_pos_of_nominalDegree`,
  `hasListColoring_of_nominalDegree`,
  `le_div_listColoringCount_induce_compl_of_nominalDegree`,
  `listColoringCount_induce_compl_mul_le_of_isLocalListAssignment`,
  `le_div_listColoringCount_induce_compl_of_isLocalListAssignment`, and
  `hasListColoring_of_isLocalListAssignment`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2309_10876

open SimpleGraph

/-! ### 1. Vertex and Local List Assignments -/

section ListAssignments

variable {V α : Type*}

/-- A mapping `L : V → Finset α` is a `k`-list-assignment (`IsVertexListAssignment k L`) for a
vertex-indexed size function `k : V → ℕ` if `k v ≤ #(L v)` for every vertex `v : V`. -/
def IsVertexListAssignment (k : V → ℕ) (L : V → Finset α) : Prop :=
  ∀ v : V, k v ≤ #(L v)

/-- Definitional expansion of `SimpleGraph.IsVertexListAssignment`. -/
theorem isVertexListAssignment_def (k : V → ℕ) (L : V → Finset α) :
    IsVertexListAssignment k L = ∀ v : V, k v ≤ #(L v) := rfl

/-- Logical characterization of `SimpleGraph.IsVertexListAssignment`. -/
@[simp, grind =]
theorem isVertexListAssignment_iff {k : V → ℕ} {L : V → Finset α} :
    IsVertexListAssignment k L ↔ ∀ v : V, k v ≤ #(L v) := Iff.rfl

/-- `IsVertexListAssignment` is antitone in the demand `k` and monotone in the lists `L`. -/
theorem IsVertexListAssignment.mono {k₁ k₂ : V → ℕ} {L₁ L₂ : V → Finset α}
    (h : IsVertexListAssignment k₂ L₁) (hk : ∀ v : V, k₁ v ≤ k₂ v)
    (hL : ∀ v : V, L₁ v ⊆ L₂ v) : IsVertexListAssignment k₁ L₂ :=
  fun v ↦ (hk v).trans ((h v).trans (Finset.card_le_card (hL v)))

/-- Lowering the vertex list-size demand preserves `IsVertexListAssignment`. -/
theorem IsVertexListAssignment.anti_left {k₁ k₂ : V → ℕ} {L : V → Finset α}
    (h : IsVertexListAssignment k₂ L) (hk : ∀ v : V, k₁ v ≤ k₂ v) :
    IsVertexListAssignment k₁ L :=
  fun v ↦ (hk v).trans (h v)

/-- Enlarging each vertex's color list preserves `IsVertexListAssignment`. -/
theorem IsVertexListAssignment.mono_right {k : V → ℕ} {L₁ L₂ : V → Finset α}
    (h : IsVertexListAssignment k L₁) (hL : ∀ v : V, L₁ v ⊆ L₂ v) :
    IsVertexListAssignment k L₂ :=
  fun v ↦ (h v).trans (Finset.card_le_card (hL v))

/-- A mapping `L : V → Finset α` is a local `(k ∘ deg)`-list-assignment on a finite graph `G`
(`G.IsLocalListAssignment k L`) if `k (G.degree v) ≤ #(L v)` for every vertex `v : V`. -/
def IsLocalListAssignment [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ → ℕ) (L : V → Finset α) : Prop :=
  ∀ v : V, k (G.degree v) ≤ #(L v)

/-- Definitional expansion of `SimpleGraph.IsLocalListAssignment`. -/
theorem isLocalListAssignment_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ → ℕ) (L : V → Finset α) :
    IsLocalListAssignment G k L = ∀ v : V, k (G.degree v) ≤ #(L v) := rfl

/-- Logical characterization of `SimpleGraph.IsLocalListAssignment`. -/
@[simp, grind =]
theorem isLocalListAssignment_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ → ℕ} {L : V → Finset α} :
    IsLocalListAssignment G k L ↔ ∀ v : V, k (G.degree v) ≤ #(L v) := Iff.rfl

/-- `IsLocalListAssignment G k L` is equivalent to
`IsVertexListAssignment (k ∘ fun v ↦ G.degree v) L`. -/
theorem isLocalListAssignment_iff_isVertexListAssignment [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ → ℕ} {L : V → Finset α} :
    IsLocalListAssignment G k L ↔ IsVertexListAssignment (k ∘ fun v ↦ G.degree v) L := Iff.rfl

/-- `IsLocalListAssignment` is antitone in `k` and monotone in `L`. -/
theorem IsLocalListAssignment.mono [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k₁ k₂ : ℕ → ℕ} {L₁ L₂ : V → Finset α} (h : IsLocalListAssignment G k₂ L₁)
    (hk : ∀ d : ℕ, k₁ d ≤ k₂ d) (hL : ∀ v : V, L₁ v ⊆ L₂ v) :
    IsLocalListAssignment G k₁ L₂ :=
  fun v ↦ (hk (G.degree v)).trans ((h v).trans (Finset.card_le_card (hL v)))

end ListAssignments

/-! ### 2. Available Colors for Total and Partial Colorings -/

section AvailColors

variable {V α : Type*}

/-- The finset `G.availColors L c v` of colors in `L v` not assigned by `c : V → α` to any
neighbor of `v` in `G` ($L_c(v) = L(v) \setminus \{c(u) : u \in N_G(v)\}$). -/
noncomputable def availColors (G : SimpleGraph V) (L : V → Finset α) (c : V → α)
    (v : V) : Finset α :=
  @Finset.filter α (fun x ↦ ∀ u : V, G.Adj v u → c u ≠ x) (Classical.decPred _) (L v)

/-- Definitional expansion of `SimpleGraph.availColors`. -/
theorem availColors_def (G : SimpleGraph V) (L : V → Finset α) (c : V → α) (v : V) :
    availColors G L c v =
      @Finset.filter α (fun x ↦ ∀ u : V, G.Adj v u → c u ≠ x) (Classical.decPred _) (L v) := rfl

/-- Membership characterization of `SimpleGraph.availColors`. -/
@[simp, grind =]
theorem mem_availColors_iff {G : SimpleGraph V} {L : V → Finset α} {c : V → α} {v : V} {x : α} :
    x ∈ availColors G L c v ↔ x ∈ L v ∧ ∀ u : V, G.Adj v u → c u ≠ x := by
  rw [availColors_def, @Finset.mem_filter α _ (Classical.decPred _) (L v) x]

/-- Every available color at `v` belongs to `L v`. -/
theorem availColors_subset (G : SimpleGraph V) (L : V → Finset α) (c : V → α) (v : V) :
    availColors G L c v ⊆ L v :=
  fun _ hx ↦ (mem_availColors_iff.mp hx).1

/-- `availColors G L c v` depends on `c` only along `G.neighborSet v`. -/
theorem availColors_congr (G : SimpleGraph V) (L : V → Finset α) {c₁ c₂ : V → α} {v : V}
    (hc : ∀ u : V, G.Adj v u → c₁ u = c₂ u) :
    availColors G L c₁ v = availColors G L c₂ v := by
  ext x; simp only [mem_availColors_iff]
  exact and_congr_right' (forall₂_congr fun u huv ↦ by rw [hc u huv])

/-- On finite `V` with decidable adjacency and color equality, `availColors G L c v` equals
`L v \ (G.neighborFinset v).image c`. -/
theorem availColors_eq_sdiff_image [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq α] (L : V → Finset α) (c : V → α) (v : V) :
    availColors G L c v = L v \ (G.neighborFinset v).image c := by
  ext x
  simp only [mem_availColors_iff, Finset.mem_sdiff, Finset.mem_image, mem_neighborFinset,
    not_exists, not_and]

/-- The finset `partialAvailColors G L c v` of colors in `L v` avoiding all colors assigned by a
partial coloring `c : S → α` (`S : Set V`) to neighbors of `v` lying in `S`. -/
noncomputable def partialAvailColors (G : SimpleGraph V) (L : V → Finset α) {S : Set V}
    (c : S → α) (v : V) : Finset α :=
  @Finset.filter α (fun x ↦ ∀ u : S, G.Adj v u.1 → c u ≠ x) (Classical.decPred _) (L v)

/-- Definitional expansion of `SimpleGraph.partialAvailColors`. -/
theorem partialAvailColors_def (G : SimpleGraph V) (L : V → Finset α) {S : Set V}
    (c : S → α) (v : V) :
    partialAvailColors G L c v =
      @Finset.filter α (fun x ↦ ∀ u : S, G.Adj v u.1 → c u ≠ x) (Classical.decPred _) (L v) := rfl

/-- Membership characterization of `SimpleGraph.partialAvailColors`. -/
@[simp, grind =]
theorem mem_partialAvailColors_iff {G : SimpleGraph V} {L : V → Finset α} {S : Set V}
    {c : S → α} {v : V} {x : α} :
    x ∈ partialAvailColors G L c v ↔ x ∈ L v ∧ ∀ u : S, G.Adj v u.1 → c u ≠ x := by
  rw [partialAvailColors_def, @Finset.mem_filter α _ (Classical.decPred _) (L v) x]

/-- Every partially available color at `v` belongs to `L v`. -/
theorem partialAvailColors_subset (G : SimpleGraph V) (L : V → Finset α) {S : Set V}
    (c : S → α) (v : V) : partialAvailColors G L c v ⊆ L v :=
  fun _ hx ↦ (mem_partialAvailColors_iff.mp hx).1

/-- `partialAvailColors G L c v` depends on `c` only at neighbors of `v` in `S`. -/
theorem partialAvailColors_congr (G : SimpleGraph V) (L : V → Finset α) {S : Set V}
    {c₁ c₂ : S → α} {v : V} (hc : ∀ u : S, G.Adj v u.1 → c₁ u = c₂ u) :
    partialAvailColors G L c₁ v = partialAvailColors G L c₂ v := by
  ext x; simp only [mem_partialAvailColors_iff]
  exact and_congr_right' (forall₂_congr fun u huv ↦ by rw [hc u huv])

/-- When every `G`-neighbor of `v` belongs to `S` and `c' : V → α` agrees with `c : S → α` on
those neighbors, `partialAvailColors G L c v = availColors G L c' v`. -/
theorem partialAvailColors_eq_availColors (G : SimpleGraph V) (L : V → Finset α) {S : Set V}
    (c : S → α) (c' : V → α) (v : V) (hS : ∀ u : V, G.Adj v u → u ∈ S)
    (hc : ∀ u : S, G.Adj v u.1 → c u = c' u.1) :
    partialAvailColors G L c v = availColors G L c' v := by
  ext x
  simp only [mem_partialAvailColors_iff, mem_availColors_iff]
  refine and_congr_right' ⟨fun h u huv ↦ ?_, fun h u huv ↦ ?_⟩
  · rw [← hc ⟨u, hS u huv⟩ huv]; exact h ⟨u, hS u huv⟩ huv
  · rw [hc u huv]; exact h u.1 huv

end AvailColors

/-! ### 3. Proper List Colorings, Counts, and Extension Equivalences -/

section ProperListColorings

variable {V α : Type*}

/-- The type `G.ProperListColoring L` ($C_L(G)$) of proper colorings `c : G.Coloring α` satisfying
`c v ∈ L v` for every vertex `v : V`. -/
def ProperListColoring (G : SimpleGraph V) (L : V → Finset α) : Type _ :=
  {c : G.Coloring α // ∀ v : V, c v ∈ L v}

/-- Definitional expansion of `SimpleGraph.ProperListColoring`. -/
theorem properListColoring_def (G : SimpleGraph V) (L : V → Finset α) :
    ProperListColoring G L = {c : G.Coloring α // ∀ v : V, c v ∈ L v} := rfl

/-- Two proper list colorings are equal if they assign the same color to every vertex. -/
@[ext]
theorem ProperListColoring.ext {G : SimpleGraph V} {L : V → Finset α}
    {c₁ c₂ : ProperListColoring G L} (h : ∀ v : V, c₁.1 v = c₂.1 v) : c₁ = c₂ :=
  Subtype.ext (RelHom.ext h)

/-- Every proper `L`-coloring assigns a color in `L v` to `v`. -/
theorem ProperListColoring.mem_list {G : SimpleGraph V} {L : V → Finset α}
    (c : ProperListColoring G L) (v : V) : c.1 v ∈ L v := c.2 v

/-- Every proper `L`-coloring assigns distinct colors to adjacent vertices. -/
theorem ProperListColoring.valid {G : SimpleGraph V} {L : V → Finset α}
    (c : ProperListColoring G L) {u v : V} (hadj : G.Adj u v) : c.1 u ≠ c.1 v :=
  c.1.valid hadj

/-- Restricting `c : ProperListColoring G L` to an induced subgraph `G.induce S`. -/
def ProperListColoring.induce {G : SimpleGraph V} {L : V → Finset α}
    (c : ProperListColoring G L) (S : Set V) :
    ProperListColoring (G.induce S) (fun u : S ↦ L u.1) :=
  ⟨Coloring.mk (fun u : S ↦ c.1 u.1) fun {_ _} hadj ↦ c.1.valid hadj, fun u ↦ c.2 u.1⟩

/-- Vertex evaluation of `ProperListColoring.induce`. -/
@[simp, grind =]
theorem ProperListColoring.induce_apply {G : SimpleGraph V} {L : V → Finset α}
    (c : ProperListColoring G L) (S : Set V) (u : S) :
    (c.induce S).1 u = c.1 u.1 := rfl

/-- On a finite vertex type `V`, `ProperListColoring G L` is finite for any palette `α`. -/
instance instFiniteProperListColoring [Finite V] (G : SimpleGraph V) (L : V → Finset α) :
    Finite (ProperListColoring G L) :=
  Finite.of_injective (fun (c : ProperListColoring G L) (v : V) ↦ (⟨c.1 v, c.2 v⟩ : ↥(L v)))
    fun _ _ h ↦ ProperListColoring.ext fun v ↦ congrArg Subtype.val (congrFun h v)

/-- Noncomputable `Fintype` instance on `ProperListColoring G L` over any finite vertex type `V`. -/
noncomputable instance instFintypeProperListColoring [Finite V] (G : SimpleGraph V)
    (L : V → Finset α) : Fintype (ProperListColoring G L) :=
  Fintype.ofFinite (ProperListColoring G L)

/-- Canonical equivalence between `ProperListColoring G L` and `0`-improper `L`-list colorings. -/
def properListColoringEquivImproperZero (G : SimpleGraph V) (L : V → Finset α) :
    ProperListColoring G L ≃ {c : V → α // G.IsImproperListColoring 0 L c} where
  toFun c :=
    ⟨((G.improperColoringZeroEquivColoring α).symm c.1).1,
      isImproperListColoring_iff.mpr ⟨fun v ↦ by
        rw [improperColoringZeroEquivColoring_symm_apply]; exact c.2 v,
        ((G.improperColoringZeroEquivColoring α).symm c.1).2⟩⟩
  invFun c :=
    ⟨G.improperColoringZeroEquivColoring α ⟨c.1, (isImproperListColoring_iff.mp c.2).2⟩,
      fun v ↦ by
        rw [improperColoringZeroEquivColoring_apply]; exact (isImproperListColoring_iff.mp c.2).1 v⟩
  left_inv _ := ProperListColoring.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

/-- The number `listColoringCount G L` ($|C_L(G)|$) of proper `L`-list colorings of `G`. -/
noncomputable def listColoringCount (G : SimpleGraph V) (L : V → Finset α) : ℕ :=
  Nat.card (ProperListColoring G L)

/-- Definitional expansion of `SimpleGraph.listColoringCount`. -/
theorem listColoringCount_def (G : SimpleGraph V) (L : V → Finset α) :
    listColoringCount G L = Nat.card (ProperListColoring G L) := rfl

/-- On finite `V`, `listColoringCount G L` equals `Fintype.card (ProperListColoring G L)`. -/
theorem listColoringCount_eq_fintype_card [Finite V] (G : SimpleGraph V) (L : V → Finset α) :
    listColoringCount G L = Fintype.card (ProperListColoring G L) := by
  rw [listColoringCount_def, Nat.card_eq_fintype_card]

/-- `listColoringCount G L` agrees with `G.improperListColoringCount 0 L` at defect `0`. -/
theorem listColoringCount_eq_improperListColoringCount_zero (G : SimpleGraph V)
    (L : V → Finset α) : listColoringCount G L = G.improperListColoringCount 0 L := by
  rw [listColoringCount_def, improperListColoringCount_def]
  exact Nat.card_congr (properListColoringEquivImproperZero G L)

/-- On finite `V`, `0 < listColoringCount G L` holds if and only if `G.HasListColoring L`. -/
theorem listColoringCount_pos_iff_hasListColoring [Finite V] (G : SimpleGraph V)
    (L : V → Finset α) : 0 < listColoringCount G L ↔ G.HasListColoring L := by
  rw [listColoringCount_def, Nat.card_pos_iff, hasListColoring_iff]
  exact ⟨fun ⟨⟨c, hc⟩, _⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨⟨c, hc⟩, inferInstance⟩⟩

/-- On an empty vertex type, every graph has `listColoringCount` equal to `1`. -/
@[simp]
theorem listColoringCount_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (L : V → Finset α) :
    listColoringCount G L = 1 := by
  rw [listColoringCount_def]
  have : Unique (ProperListColoring G L) :=
    { default := ⟨Coloring.mk isEmptyElim fun {u _} ↦ isEmptyElim u, isEmptyElim⟩
      uniq := fun _ ↦ ProperListColoring.ext isEmptyElim }
  exact Nat.card_unique

private noncomputable def indepSetExtColoring {G : SimpleGraph V} {L : V → Finset α}
    {I : Set V} (hI : G.IsIndepSet I)
    (c₀ : ProperListColoring (G.induce (Iᶜ : Set V)) (fun w : (Iᶜ : Set V) ↦ L w.1))
    (g : ∀ u : I, ↥(partialAvailColors G L (fun w : (Iᶜ : Set V) ↦ c₀.1 w) u.1)) :
    ProperListColoring G L := by
  refine ⟨Coloring.mk (fun v ↦ @dite α (v ∈ I) (Classical.dec (v ∈ I))
      (fun hv ↦ (g ⟨v, hv⟩).1) (fun hv ↦ c₀.1 ⟨v, hv⟩)) ?_, fun v ↦ ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · exact absurd hxy (hI hx hy hxy.ne)
    · simpa [hx, hy] using ((mem_partialAvailColors_iff.mp (g ⟨x, hx⟩).2).2 ⟨y, hy⟩ hxy).symm
    · simpa [hx, hy] using (mem_partialAvailColors_iff.mp (g ⟨y, hy⟩).2).2 ⟨x, hx⟩ hxy.symm
    · simpa [hx, hy] using c₀.1.valid (show (G.induce (Iᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  · change @dite α (v ∈ I) (Classical.dec (v ∈ I)) _ _ ∈ L v
    by_cases hv : v ∈ I
    · simpa [hv] using (mem_partialAvailColors_iff.mp (g ⟨v, hv⟩).2).1
    · simpa [hv] using c₀.2 ⟨v, hv⟩

private lemma indepSetExtColoring_apply_mem {G : SimpleGraph V} {L : V → Finset α}
    {I : Set V} (hI : G.IsIndepSet I)
    (c₀ : ProperListColoring (G.induce (Iᶜ : Set V)) (fun w : (Iᶜ : Set V) ↦ L w.1))
    (g : ∀ u : I, ↥(partialAvailColors G L (fun w : (Iᶜ : Set V) ↦ c₀.1 w) u.1)) (u : I) :
    (indepSetExtColoring hI c₀ g).1 u.1 = (g u).1 := by
  change @dite α (u.1 ∈ I) (Classical.dec (u.1 ∈ I)) _ _ = (g u).1; simp [u.2]

private lemma indepSetExtColoring_apply_notMem {G : SimpleGraph V} {L : V → Finset α}
    {I : Set V} (hI : G.IsIndepSet I)
    (c₀ : ProperListColoring (G.induce (Iᶜ : Set V)) (fun w : (Iᶜ : Set V) ↦ L w.1))
    (g : ∀ u : I, ↥(partialAvailColors G L (fun w : (Iᶜ : Set V) ↦ c₀.1 w) u.1))
    (w : (Iᶜ : Set V)) : (indepSetExtColoring hI c₀ g).1 w.1 = c₀.1 w := by
  change @dite α (w.1 ∈ I) (Classical.dec (w.1 ∈ I)) _ _ = c₀.1 w
  have hw : w.1 ∉ I := w.2; simp [hw]

private noncomputable def properListColoringEquivIndepSetExt {G : SimpleGraph V}
    (L : V → Finset α) {I : Set V} (hI : G.IsIndepSet I) :
    ProperListColoring G L ≃
      Σ c₀ : ProperListColoring (G.induce (Iᶜ : Set V)) (fun w : (Iᶜ : Set V) ↦ L w.1),
        ∀ u : I, ↥(partialAvailColors G L (fun w : (Iᶜ : Set V) ↦ c₀.1 w) u.1) := by
  let e₁ : ProperListColoring G L ≃
      {p : ProperListColoring (G.induce (Iᶜ : Set V)) (fun w : (Iᶜ : Set V) ↦ L w.1) × (I → α) //
        ∀ u : I, p.2 u ∈ partialAvailColors G L (fun w : (Iᶜ : Set V) ↦ p.1.1 w) u.1} :=
    { toFun := fun c ↦ ⟨(c.induce Iᶜ, fun u ↦ c.1 u.1), fun u ↦
        mem_partialAvailColors_iff.mpr ⟨c.2 u.1, fun _ hadj ↦ c.1.valid hadj.symm⟩⟩
      invFun := fun p ↦ indepSetExtColoring hI p.1.1 fun u ↦ ⟨p.1.2 u, p.2 u⟩
      left_inv := fun c ↦ ProperListColoring.ext fun v ↦ by
        by_cases hv : v ∈ I
        · exact indepSetExtColoring_apply_mem hI (c.induce Iᶜ) _ ⟨v, hv⟩
        · exact indepSetExtColoring_apply_notMem hI (c.induce Iᶜ) _ ⟨v, hv⟩
      right_inv := fun p ↦ Subtype.ext (Prod.ext
        (ProperListColoring.ext fun w ↦ by
          dsimp only [ProperListColoring.induce_apply]
          exact indepSetExtColoring_apply_notMem hI p.1.1 _ w)
        (funext fun u ↦ indepSetExtColoring_apply_mem hI p.1.1 _ u)) }
  exact e₁.trans
    { toFun := fun p ↦ ⟨p.1.1, fun u ↦ ⟨p.1.2 u, p.2 u⟩⟩
      invFun := fun q ↦ ⟨(q.1, fun u ↦ (q.2 u).1), fun u ↦ (q.2 u).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical vertex-deletion extension equivalence between `ProperListColoring G L` and pairs
consisting of a proper `L`-coloring `c` of `G - v` and a color in
`partialAvailColors G L (fun u ↦ c.1 u) v`. -/
noncomputable def properListColoringEquivInduceComplSigma (G : SimpleGraph V)
    (L : V → Finset α) (v : V) :
    ProperListColoring G L ≃
      Σ c : ProperListColoring (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1),
        ↥(partialAvailColors G L (fun u ↦ c.1 u) v) :=
  Equiv.trans
    { toFun := fun c : ProperListColoring G L ↦
        (⟨(c.induce ({v}ᶜ : Set V), c.1 v),
          mem_partialAvailColors_iff.mpr ⟨c.2 v, fun _ hadj ↦ c.1.valid hadj.symm⟩⟩ :
          {p : ProperListColoring (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) × α //
            p.2 ∈ partialAvailColors G L (fun u ↦ p.1.1 u) v})
      invFun := fun p ↦
        ⟨Coloring.mk (fun w ↦ @dite α (w = v) (Classical.dec (w = v))
            (fun _ ↦ p.1.2) (fun hw ↦ p.1.1.1 ⟨w, hw⟩)) (by
            intro x y hxy
            by_cases hx : x = v <;> by_cases hy : y = v
            · exact absurd (hx.trans hy.symm) hxy.ne
            · simpa [hx, hy] using ((mem_partialAvailColors_iff.mp p.2).2 ⟨y, hy⟩ (hx ▸ hxy)).symm
            · simpa [hx, hy] using (mem_partialAvailColors_iff.mp p.2).2 ⟨x, hx⟩ (hy ▸ hxy.symm)
            · simpa [hx, hy] using p.1.1.1.valid
                (show (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)), fun w ↦ by
            change @dite α (w = v) (Classical.dec (w = v)) _ _ ∈ L w
            by_cases hw : w = v
            · subst hw; simpa using (mem_partialAvailColors_iff.mp p.2).1
            · simpa [hw] using p.1.1.2 ⟨w, hw⟩⟩
      left_inv := fun c ↦ ProperListColoring.ext fun w ↦ by
        change @dite α (w = v) (Classical.dec (w = v)) _ _ = c.1 w
        by_cases hw : w = v
        · subst hw; simp
        · simp [hw]
      right_inv := fun p ↦ Subtype.ext (Prod.ext
        (ProperListColoring.ext fun u ↦ by
          dsimp only [ProperListColoring.induce_apply]
          change @dite α (u.1 = v) (Classical.dec (u.1 = v)) _ _ = p.1.1.1 u
          have hu : u.1 ≠ v := u.2; simp [hu])
        (by change @dite α (v = v) (Classical.dec (v = v)) _ _ = p.1.2; simp)) }
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- First projection of `properListColoringEquivInduceComplSigma` restricts to `{v}ᶜ`. -/
@[simp, grind =]
theorem properListColoringEquivInduceComplSigma_fst (G : SimpleGraph V)
    (L : V → Finset α) (v : V) (c : ProperListColoring G L) :
    (properListColoringEquivInduceComplSigma G L v c).1 = c.induce ({v}ᶜ : Set V) := rfl

/-- Exact vertex-deletion extension sum identity: on a finite vertex type `V`,
`listColoringCount G L` equals the sum over `c ∈ C_L(G - v)` of
`#(partialAvailColors G L (fun u ↦ c.1 u) v)`. -/
theorem listColoringCount_eq_sum_card_partialAvailColors [Finite V] (G : SimpleGraph V)
    (L : V → Finset α) (v : V) :
    listColoringCount G L =
      ∑ c : ProperListColoring (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1),
        #(partialAvailColors G L (fun u ↦ c.1 u) v) := by
  classical
  rw [listColoringCount_eq_fintype_card,
    Fintype.card_congr (properListColoringEquivInduceComplSigma G L v), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_coe _

/-- On a finite vertex type `V` over an `Inhabited` palette `α`, extending each `c ∈ C_L(G - v)` by
`default` at `v` expresses `listColoringCount G L` directly in terms of `availColors G`. -/
theorem listColoringCount_eq_sum_card_availColors [Finite V] [Inhabited α] (G : SimpleGraph V)
    (L : V → Finset α) (v : V) :
    listColoringCount G L =
      ∑ c : ProperListColoring (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1),
        #(availColors G L (Function.extend Subtype.val (fun u ↦ c.1 u) (fun _ ↦ default)) v) := by
  rw [listColoringCount_eq_sum_card_partialAvailColors G L v]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg Finset.card ?_
  exact partialAvailColors_eq_availColors G L (fun u ↦ c.1 u) _ v
    (fun _ huv ↦ huv.ne')
    (fun u _ ↦ (Subtype.val_injective.extend_apply (fun w ↦ c.1 w) (fun _ ↦ default) u).symm)

end ProperListColorings

/-! ### 4. AM--GM Monotonicity and Product-Box Lower Bound -/

section ProductBoxBound

private lemma one_sub_one_div_pow_le_succ {n : ℕ} (hn : 1 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ n ≤ (1 - 1 / ((n : ℝ) + 1)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp₁ : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le)
  have hw : (n : ℝ) / ((n : ℝ) + 1) + (1 : ℝ) / ((n : ℝ) + 1) = 1 := by
    rw [← add_div, div_self hn1_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
    hp₁ zero_le_one hw
  rw [Real.one_rpow, mul_one, mul_one] at hamgm
  have hrhs : (n : ℝ) / ((n : ℝ) + 1) * (1 - 1 / (n : ℝ)) + 1 / ((n : ℝ) + 1) =
      1 - 1 / ((n : ℝ) + 1) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
    field_simp; ring
  rw [hrhs] at hamgm
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hp₁ _) hamgm hn1_pos.le
  rw [← Real.rpow_mul hp₁, div_mul_cancel₀ (n : ℝ) hn1_pos.ne', Real.rpow_natCast] at hpow
  have hexp_rhs : (1 - 1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1) =
      (1 - 1 / ((n : ℝ) + 1)) ^ (n + 1) := by rw [← Real.rpow_natCast, Nat.cast_add_one]
  rwa [hexp_rhs] at hpow

private lemma one_sub_one_div_rpow_le_pow {t m : ℕ} (htm : t < m) :
    (1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1) ≤ (1 - 1 / (m : ℝ)) ^ m := by
  have hcast : (1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1) =
      (1 - 1 / ((t + 1 : ℕ) : ℝ)) ^ (t + 1) := by rw [← Real.rpow_natCast, Nat.cast_add_one]
  rw [hcast]
  refine Nat.le_induction le_rfl (fun n hn ih ↦ ih.trans ?_) m (Nat.succ_le_of_lt htm)
  rw [Nat.cast_add_one]
  exact one_sub_one_div_pow_le_succ ((Nat.le_add_left 1 t).trans hn)

private lemma prod_big_avail_ge_pow {ι α : Type*} [DecidableEq α] (A : ι → Finset α)
    (S_big : Finset ι) (S_L : Finset α) {t : ℕ} (ht : 0 < t)
    (hbig : ∀ u ∈ S_big, t < #(A u)) :
    (((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1)) ^ #S_big) ≤
      ∏ j ∈ S_L, ∏ u ∈ S_big with j ∈ A u, (1 - 1 / (#(A u) : ℝ)) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hb1 : (1 : ℝ) < (t : ℝ) + 1 := by linarith
  have hc_pos : 0 < (1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1) :=
    Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hb1)).mpr hb1)) _
  have hswap : (∏ j ∈ S_L, ∏ u ∈ S_big with j ∈ A u, (1 - 1 / (#(A u) : ℝ))) =
      ∏ u ∈ S_big, (1 - 1 / (#(A u) : ℝ)) ^ #(S_L.filter (· ∈ A u)) := by
    simp_rw [Finset.prod_filter]; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [hswap, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le) fun u hu ↦ ?_
  have htu : t < #(A u) := hbig u hu
  have hAu_pos : (0 : ℝ) < #(A u) := Nat.cast_pos.mpr (ht.trans htu)
  have hbase_nonneg : 0 ≤ 1 - 1 / (#(A u) : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (Nat.one_le_of_lt htu)) hAu_pos.le)
  have hbase_le_one : 1 - 1 / (#(A u) : ℝ) ≤ 1 := by linarith [one_div_pos.mpr hAu_pos]
  exact (one_sub_one_div_rpow_le_pow htu).trans (pow_le_pow_of_le_one hbase_nonneg hbase_le_one
    (Finset.card_le_card fun _ hx ↦ (Finset.mem_filter.mp hx).2))

private lemma hurleyPirotConvexFn_le_mul_rpow_of_pos {t k_v d_v s_big card_B : ℕ}
    (ht : 0 < t) (hB_lt : card_B < k_v) (hsum_le : s_big + card_B ≤ d_v) :
    hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
        ((d_v : ℝ) - k_v) ((t : ℝ) + 1) ((k_v : ℝ) - card_B) ≤
      ((k_v : ℝ) - card_B) *
        (((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1)) ^ (s_big : ℝ)) ^
          (1 / ((k_v : ℝ) - card_B)) := by
  set b : ℝ := (t : ℝ) + 1
  set c : ℝ := (1 - 1 / b) ^ b
  set a : ℝ := (d_v : ℝ) - k_v
  set z : ℝ := (k_v : ℝ) - card_B
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hb1 : 1 < b := by dsimp [b]; linarith
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hbase_pos : 0 < 1 - 1 / b := sub_pos.mpr ((div_lt_one hb0).mpr hb1)
  have hbase_le : 1 - 1 / b ≤ 1 := by linarith [one_div_pos.mpr hb0]
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hbase_pos b
  have hz_pos : 0 < z := by
    have hlt : (card_B : ℝ) < k_v := Nat.cast_lt.mpr hB_lt
    dsimp [z]; linarith
  rw [hurleyPirotConvexFn_of_pos hc_pos.le hb1 hz_pos,
    ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul hbase_pos.le]
  have hs_le : (s_big : ℝ) ≤ a + z := by
    have hcast : (s_big : ℝ) + card_B ≤ d_v := by exact_mod_cast hsum_le
    dsimp [a, z]; linarith
  have hexp_le : b * ((s_big : ℝ) * (1 / z)) ≤ b + a * b / z := by
    have hdiv : b * (s_big : ℝ) / z ≤ b * (a + z) / z :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le hb0.le) hz_pos.le
    have hz_ne : z ≠ 0 := hz_pos.ne'
    calc
      b * ((s_big : ℝ) * (1 / z)) = b * (s_big : ℝ) / z := by ring
      _ ≤ b * (a + z) / z := hdiv
      _ = b + a * b / z := by field_simp; ring
  have hrpow := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hexp_le
  rw [Real.rpow_add hbase_pos] at hrpow
  calc
    c * z * (1 - 1 / b) ^ (a * b / z)
      = z * (c * (1 - 1 / b) ^ (a * b / z)) := by ring
    _ ≤ z * (1 - 1 / b) ^ (b * ((s_big : ℝ) * (1 / z))) :=
        mul_le_mul_of_nonneg_left hrpow hz_pos.le

private lemma sum_card_filter_big_eq_mul_sum_prod {K α : Type*} [Fintype K] [DecidableEq K]
    [DecidableEq α] (B_set : K → Finset α) (S_L : Finset α) {t : ℕ} (ht : 0 < t)
    (hbig : ∀ u : K, t < #(B_set u)) :
    (∑ g : (∀ u : K, ↥(B_set u)),
      (#(S_L.filter fun j ↦ ∀ u : K, (g u).1 ≠ j) : ℝ)) =
      (Fintype.card (∀ u : K, ↥(B_set u)) : ℝ) *
        ∑ j ∈ S_L, ∏ u : K, if j ∈ B_set u then 1 - 1 / (#(B_set u) : ℝ) else 1 := by
  have hnat : (∑ g : (∀ u : K, ↥(B_set u)), #(S_L.filter fun j ↦ ∀ u : K, (g u).1 ≠ j)) =
      ∑ j ∈ S_L, ∏ u : K, #((B_set u).erase j) := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.card_filter, ← Fintype.card_subtype]
    let e_erase : {g : ∀ u : K, ↥(B_set u) // ∀ u, (g u).1 ≠ j} ≃ ∀ u : K, ↥((B_set u).erase j) :=
      { toFun := fun g u ↦ ⟨(g.1 u).1, Finset.mem_erase.mpr ⟨g.2 u, (g.1 u).2⟩⟩
        invFun := fun g ↦ ⟨fun u ↦ ⟨(g u).1, Finset.erase_subset j (B_set u) (g u).2⟩,
          fun u ↦ (Finset.mem_erase.mp (g u).2).1⟩
        left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
        right_inv := fun _ ↦ funext fun _ ↦ rfl }
    rw [Fintype.card_congr e_erase, Fintype.card_pi]
    exact Finset.prod_congr rfl fun _ _ ↦ Fintype.card_coe _
  rw [← Nat.cast_sum, hnat, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_pi]
  push_cast
  have hcard_coe : (∏ u : K, (Fintype.card ↥(B_set u) : ℝ)) = ∏ u : K, (#(B_set u) : ℝ) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [Fintype.card_coe]
  rw [hcard_coe, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  have hBu_pos : (0 : ℝ) < #(B_set u) := Nat.cast_pos.mpr (ht.trans (hbig u))
  split_ifs with hju
  · rw [Finset.card_erase_of_mem hju, Nat.cast_sub (Nat.one_le_of_lt (ht.trans (hbig u))),
      Nat.cast_one]
    have hBu_ne : (#(B_set u) : ℝ) ≠ 0 := hBu_pos.ne'
    field_simp
  · rw [Finset.erase_eq_of_notMem hju, mul_one]

private lemma sum_big_card_sdiff_ge {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (A : ι → Finset α) (Lv : Finset α) {t k_v d_v : ℕ} (ht : 0 < t) (hk_lt : k_v < d_v)
    (hcard_ι : Fintype.card ι ≤ d_v) (hLv : k_v ≤ #Lv)
    (g_s : ∀ u : {u : ι // #(A u) ≤ t}, ↥(A u.1)) :
    (Fintype.card (∀ u : {u : ι // ¬ #(A u) ≤ t}, ↥(A u.1)) : ℝ) *
        hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
          ((d_v : ℝ) - k_v) ((t : ℝ) + 1)
          ((k_v : ℝ) - #(Finset.univ.filter fun u : ι ↦ #(A u) ≤ t)) ≤
      ∑ g_b : (∀ u : {u : ι // ¬ #(A u) ≤ t}, ↥(A u.1)),
        (#(Lv \ Finset.univ.image fun u : ι ↦
          ((Equiv.piEquivPiSubtypeProd (fun u : ι ↦ #(A u) ≤ t)
            (fun u ↦ ↥(A u))).symm (g_s, g_b) u).1) : ℝ) := by
  set S_small : Finset ι := Finset.univ.filter fun u : ι ↦ #(A u) ≤ t
  set S_big : Finset ι := Finset.univ.filter fun u : ι ↦ ¬ #(A u) ≤ t
  set Ω_big := ∀ u : {u : ι // ¬ #(A u) ≤ t}, ↥(A u.1)
  set b : ℝ := (t : ℝ) + 1
  set c : ℝ := (1 - 1 / b) ^ b
  set a : ℝ := (d_v : ℝ) - k_v
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hb1 : 1 < b := by dsimp [b]; linarith
  have hc_nonneg : 0 ≤ c :=
    Real.rpow_nonneg (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hb1)).mpr hb1)).le b
  have ha_nonneg : 0 ≤ a := by
    have hlt : (k_v : ℝ) ≤ d_v := Nat.cast_le.mpr hk_lt.le
    dsimp [a]; linarith
  obtain ⟨Lv', hLv'_sub, hLv'_card⟩ := Finset.exists_subset_card_eq hLv
  set B : Finset α := Lv' ∩ Finset.univ.image fun u : {u : ι // #(A u) ≤ t} ↦ (g_s u).1
  have hB_le_small : #B ≤ #S_small := by
    have hcard_sub : Fintype.card {u : ι // #(A u) ≤ t} = #S_small :=
      Fintype.card_subtype fun u : ι ↦ #(A u) ≤ t
    exact (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.card_image_le.trans (by rw [Finset.card_univ, hcard_sub]))
  by_cases hB_lt : #B < k_v
  · have hsum_part : #S_small + #S_big = Fintype.card ι := by
      dsimp [S_small, S_big]; rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have hs_big_B : #S_big + #B ≤ d_v := by omega
    have hptwise : ∀ g_b : Ω_big,
        #((Lv' \ B).filter fun j ↦ ∀ u : {u : ι // ¬ #(A u) ≤ t}, (g_b u).1 ≠ j) ≤
          #(Lv \ Finset.univ.image fun u : ι ↦
            ((Equiv.piEquivPiSubtypeProd (fun u : ι ↦ #(A u) ≤ t)
              (fun u ↦ ↥(A u))).symm (g_s, g_b) u).1) := fun g_b ↦ by
      refine Finset.card_le_card fun j hj ↦ ?_
      rcases Finset.mem_filter.mp hj with ⟨hj_sdiff, hj_big⟩
      rcases Finset.mem_sdiff.mp hj_sdiff with ⟨hj_Lv', hj_notB⟩
      refine Finset.mem_sdiff.mpr ⟨hLv'_sub hj_Lv', ?_⟩
      rw [Finset.mem_image]
      rintro ⟨u, -, hju⟩
      by_cases hu : #(A u) ≤ t
      · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hu, ↓reduceDIte] at hju
        exact hj_notB (Finset.mem_inter.mpr ⟨hj_Lv', Finset.mem_image.mpr ⟨⟨u, hu⟩,
          Finset.mem_univ _, hju⟩⟩)
      · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hu, ↓reduceDIte] at hju
        exact hj_big ⟨u, hu⟩ hju
    set m : ℕ := #(Lv' \ B)
    have hm_eq : m = k_v - #B := by
      dsimp [m]
      rw [Finset.card_sdiff_of_subset (show B ⊆ Lv' from Finset.inter_subset_left), hLv'_card]
    have hm_pos : 0 < m := by omega
    have hm_real : (m : ℝ) = (k_v : ℝ) - #B := by rw [hm_eq, Nat.cast_sub hB_lt.le]
    have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    let P : α → ℝ := fun j ↦ ∏ u ∈ S_big with j ∈ A u, (1 - 1 / (#(A u) : ℝ))
    have hP_eq : ∀ j : α, P j =
        ∏ u : {u : ι // ¬ #(A u) ≤ t}, if j ∈ A u.1 then 1 - 1 / (#(A u.1) : ℝ) else 1 := fun j ↦ by
      dsimp [P]; rw [Finset.prod_filter]
      exact Finset.prod_subtype S_big
        (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
        (fun u ↦ if j ∈ A u then 1 - 1 / (#(A u) : ℝ) else 1)
    have hP_nonneg : ∀ j ∈ Lv' \ B, 0 ≤ P j := fun _ _ ↦
      Finset.prod_nonneg fun u hu ↦ by
        have htu : t < #(A u) :=
          Nat.lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hAu_pos : (0 : ℝ) < #(A u) := Nat.cast_pos.mpr (ht.trans htu)
        exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (Nat.one_le_of_lt htu))
          hAu_pos.le)
    have hw_sum : ∑ _ ∈ Lv' \ B, (1 : ℝ) / (m : ℝ) = 1 := by
      rw [Finset.sum_const, show #(Lv' \ B) = m from rfl, nsmul_eq_mul,
        mul_one_div_cancel hm_rpos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Lv' \ B) (fun _ ↦ 1 / (m : ℝ)) P
      (fun _ _ ↦ by positivity) hw_sum hP_nonneg
    rw [Real.finsetProd_rpow _ _ hP_nonneg, ← Finset.mul_sum] at hamgm
    have hsum_P_ge : (m : ℝ) * (∏ j ∈ Lv' \ B, P j) ^ (1 / (m : ℝ)) ≤ ∑ j ∈ Lv' \ B, P j := by
      have hmul := mul_le_mul_of_nonneg_left hamgm hm_rpos.le
      rwa [← mul_assoc, mul_one_div_cancel hm_rpos.ne', one_mul] at hmul
    have hprod_ge : c ^ #S_big ≤ ∏ j ∈ Lv' \ B, P j :=
      prod_big_avail_ge_pow A S_big (Lv' \ B) ht fun u hu ↦
        Nat.lt_of_not_ge (Finset.mem_filter.mp hu).2
    have hrpow_ge : (c ^ (#S_big : ℝ)) ^ (1 / (m : ℝ)) ≤
        (∏ j ∈ Lv' \ B, P j) ^ (1 / (m : ℝ)) := by
      rw [Real.rpow_natCast]
      exact Real.rpow_le_rpow (pow_nonneg hc_nonneg _) hprod_ge (by positivity)
    have hhp_le : hurleyPirotConvexFn c a b ((k_v : ℝ) - #S_small) ≤ ∑ j ∈ Lv' \ B, P j := by
      have hmono := monotone_hurleyPirotConvexFn hc_nonneg ha_nonneg hb1
        (sub_le_sub_left (Nat.cast_le.mpr hB_le_small) (k_v : ℝ))
      have hstep := hurleyPirotConvexFn_le_mul_rpow_of_pos ht hB_lt hs_big_B
      rw [← hm_real] at hmono hstep
      exact (hmono.trans hstep).trans
        ((mul_le_mul_of_nonneg_left hrpow_ge hm_rpos.le).trans hsum_P_ge)
    calc
      (Fintype.card Ω_big : ℝ) * hurleyPirotConvexFn c a b ((k_v : ℝ) - #S_small)
        ≤ (Fintype.card Ω_big : ℝ) * ∑ j ∈ Lv' \ B, P j :=
          mul_le_mul_of_nonneg_left hhp_le (Nat.cast_nonneg _)
      _ = ∑ g_b : Ω_big,
            (#((Lv' \ B).filter fun j ↦ ∀ u : {u : ι // ¬ #(A u) ≤ t}, (g_b u).1 ≠ j) : ℝ) := by
          simp_rw [hP_eq]
          exact (sum_card_filter_big_eq_mul_sum_prod (fun u : {u : ι // ¬ #(A u) ≤ t} ↦ A u.1)
            (Lv' \ B) ht fun u ↦ Nat.lt_of_not_ge u.2).symm
      _ ≤ _ := Finset.sum_le_sum fun g_b _ ↦ Nat.cast_le.mpr (hptwise g_b)
  · have hz_nonpos : (k_v : ℝ) - #S_small ≤ 0 :=
      sub_nonpos.mpr (Nat.cast_le.mpr ((not_lt.mp hB_lt).trans hB_le_small))
    rw [hurleyPirotConvexFn_of_nonpos hc_nonneg hb1 hz_nonpos, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private lemma sum_card_sdiff_image_ge_mul_hurleyPirotConvexFn {ι α : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq α] (A : ι → Finset α) (Lv : Finset α) {t k_v d_v : ℕ}
    (ht : 0 < t) (hk_lt : k_v < d_v) (hcard_ι : Fintype.card ι ≤ d_v) (hLv : k_v ≤ #Lv) :
    (Fintype.card (∀ u : ι, ↥(A u)) : ℝ) *
        hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
          ((d_v : ℝ) - k_v) ((t : ℝ) + 1)
          ((k_v : ℝ) - #(Finset.univ.filter fun u : ι ↦ #(A u) ≤ t)) ≤
      ∑ g : (∀ u : ι, ↥(A u)),
        (#(Lv \ Finset.univ.image fun u : ι ↦ (g u).1) : ℝ) := by
  let e_split := (Equiv.piEquivPiSubtypeProd (fun u : ι ↦ #(A u) ≤ t) (fun u ↦ ↥(A u))).symm
  rw [Fintype.card_congr e_split.symm, Fintype.card_prod, Nat.cast_mul, mul_assoc,
    ← Equiv.sum_comp e_split, Fintype.sum_prod_type]
  have hconst :
      (Fintype.card (∀ u : {u : ι // #(A u) ≤ t}, ↥(A u.1)) : ℝ) *
        ((Fintype.card (∀ u : {u : ι // ¬ #(A u) ≤ t}, ↥(A u.1)) : ℝ) *
          hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
            ((d_v : ℝ) - k_v) ((t : ℝ) + 1)
            ((k_v : ℝ) - #(Finset.univ.filter fun u : ι ↦ #(A u) ≤ t))) =
      ∑ _g_s : (∀ u : {u : ι // #(A u) ≤ t}, ↥(A u.1)),
        (Fintype.card (∀ u : {u : ι // ¬ #(A u) ≤ t}, ↥(A u.1)) : ℝ) *
          hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
            ((d_v : ℝ) - k_v) ((t : ℝ) + 1)
            ((k_v : ℝ) - #(Finset.univ.filter fun u : ι ↦ #(A u) ≤ t)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hconst]
  exact Finset.sum_le_sum fun g_s _ ↦ sum_big_card_sdiff_ge A Lv ht hk_lt hcard_ι hLv g_s

end ProductBoxBound

/-! ### 5. Hurley--Pirot--Rosenfeld Nominal-Degree Inductive Counting Engine -/

section InductiveCountingEngine

universe u v

private lemma card_compl_singleton {W : Type*} [Fintype W] [DecidableEq W] (w : W) :
    Fintype.card ({w}ᶜ : Set W) = Fintype.card W - 1 := by
  rw [Fintype.card_compl_set, Fintype.card_unique (α := ({w} : Set W))]

private lemma degree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (u : S) :
    (G.induce S).degree u ≤ G.degree u.1 := by
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← (G.induce S).card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree u.1,
    ← Finset.card_map emb]
  refine Finset.card_le_card fun w hw ↦ ?_
  rcases Finset.mem_map.mp hw with ⟨z, hz, rfl⟩
  exact (G.mem_neighborFinset u.1 z.1).mpr ((G.induce S).mem_neighborFinset u z |>.mp hz)

private lemma card_filter_availColors_le_mul {W α : Type*} [Finite W] (H : SimpleGraph W)
    (L : W → Finset α) (u : W) (t : ℕ) :
    #(Finset.univ.filter fun c : ProperListColoring H L ↦ #(availColors H L c.1 u) ≤ t) ≤
      t * listColoringCount (H.induce ({u}ᶜ : Set W)) (fun w ↦ L w.1) := by
  classical
  let H'' := H.induce ({u}ᶜ : Set W)
  let L'' : ({u}ᶜ : Set W) → Finset α := fun w ↦ L w.1
  let φ := properListColoringEquivInduceComplSigma H L u
  have havail_symm : ∀ p : (Σ c'' : ProperListColoring H'' L'',
      ↥(partialAvailColors H L (fun w ↦ c''.1 w) u)),
      availColors H L (φ.symm p).1 u = partialAvailColors H L (fun w ↦ p.1.1 w) u := fun p ↦ by
    have heq := (partialAvailColors_eq_availColors H L
      (fun w : ({u}ᶜ : Set W) ↦ ((φ.symm p).induce ({u}ᶜ : Set W)).1 w) (φ.symm p).1 u
      (fun _ hadj ↦ hadj.ne') fun _ _ ↦ rfl).symm
    rwa [← properListColoringEquivInduceComplSigma_fst, φ.apply_symm_apply] at heq
  rw [Finset.card_filter, ← Equiv.sum_comp φ.symm, Fintype.sum_sigma,
    listColoringCount_eq_fintype_card H'' L'', mul_comm, ← Finset.card_univ, ← smul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun c'' _ ↦ ?_
  simp_rw [havail_symm ⟨c'', _⟩]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  split_ifs with hle
  · rw [mul_one]; exact hle
  · rw [mul_zero]; exact Nat.zero_le t

private lemma mul_sum_smallAvail_le {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (v : V) {t ℓ d_v : ℕ}
    (hdeg_v : G.degree v ≤ d_v)
    (hrec : ∀ u : ({v}ᶜ : Set V),
      ℓ * listColoringCount ((G.induce ({v}ᶜ : Set V)).induce ({u}ᶜ : Set ({v}ᶜ : Set V)))
        (fun w ↦ L w.1.1) ≤
        listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1)) :
    let G' := G.induce ({v}ᶜ : Set V)
    let L' : ({v}ᶜ : Set V) → Finset α := fun u ↦ L u.1
    let N_v : Finset ({v}ᶜ : Set V) := Finset.univ.filter fun u : ({v}ᶜ : Set V) ↦ G.Adj v u.1
    ℓ * ∑ c : ProperListColoring G' L',
        #(N_v.filter fun u ↦ #(availColors G' L' c.1 u) ≤ t) ≤
      t * d_v * listColoringCount G' L' := by
  classical
  intro G' L' N_v
  have hN_card : #N_v = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree v]
    let emb : ({v}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.card_map emb]
    congr 1; ext w
    simp only [N_v, Finset.mem_map, emb, Function.Embedding.coeFn_mk, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_neighborFinset, Subtype.exists, Set.mem_compl_singleton_iff]
    exact ⟨fun ⟨_, _, hadj, rfl⟩ ↦ hadj, fun hadj ↦ ⟨w, hadj.ne', hadj, rfl⟩⟩
  have hswap : (∑ c : ProperListColoring G' L',
      #(N_v.filter fun u ↦ #(availColors G' L' c.1 u) ≤ t)) =
      ∑ u ∈ N_v, #(Finset.univ.filter fun c : ProperListColoring G' L' ↦
        #(availColors G' L' c.1 u) ≤ t) := by simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ ↦ t * listColoringCount G' L') fun u _ ↦ ?_).trans ?_
  · calc
      ℓ * #(Finset.univ.filter fun c : ProperListColoring G' L' ↦
          #(availColors G' L' c.1 u) ≤ t)
        ≤ ℓ * (t * listColoringCount (G'.induce ({u}ᶜ : Set ({v}ᶜ : Set V))) (fun w ↦ L' w.1)) :=
          Nat.mul_le_mul_left ℓ (card_filter_availColors_le_mul G' L' u t)
      _ = t * (ℓ * listColoringCount (G'.induce ({u}ᶜ : Set ({v}ᶜ : Set V))) (fun w ↦ L w.1.1)) :=
          by ring
      _ ≤ t * listColoringCount G' L' := Nat.mul_le_mul_left t (hrec u)
  · rw [Finset.sum_const, smul_eq_mul, hN_card]
    calc
      G.degree v * (t * listColoringCount G' L')
        = t * G.degree v * listColoringCount G' L' := by ring
      _ ≤ t * d_v * listColoringCount G' L' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t hdeg_v)

private lemma sum_hurleyPirotConvexFn_le_listColoringCount {V α : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (L : V → Finset α) (v : V) {t k_v d_v : ℕ} (ht : 0 < t) (hk_lt : k_v < d_v)
    (hdeg_v : G.degree v ≤ d_v) (hLv : k_v ≤ #(L v)) :
    let G' := G.induce ({v}ᶜ : Set V)
    let L' : ({v}ᶜ : Set V) → Finset α := fun u ↦ L u.1
    let N_v : Finset ({v}ᶜ : Set V) := Finset.univ.filter fun u : ({v}ᶜ : Set V) ↦ G.Adj v u.1
    (∑ c : ProperListColoring G' L',
      hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
        ((d_v : ℝ) - k_v) ((t : ℝ) + 1)
        ((k_v : ℝ) - #(N_v.filter fun u ↦ #(availColors G' L' c.1 u) ≤ t))) ≤
      (listColoringCount G L : ℝ) := by
  classical
  intro G' L' N_v
  let I : Set ({v}ᶜ : Set V) := {u : ({v}ᶜ : Set V) | G.Adj v u.1}
  have hI_indep : G'.IsIndepSet I := fun _ hu₁ _ hu₂ hne hadj ↦
    G.isIndepSet_neighborSet_of_triangleFree hcf v hu₁ hu₂ (Subtype.coe_ne_coe.mpr hne) hadj
  let e_ext := properListColoringEquivIndepSetExt (G := G') L' hI_indep
  let G₀ := G'.induce (Iᶜ : Set ({v}ᶜ : Set V))
  let L₀ : (Iᶜ : Set ({v}ᶜ : Set V)) → Finset α := fun w ↦ L' w.1
  let A_of (c₀ : ProperListColoring G₀ L₀) (u : I) : Finset α :=
    partialAvailColors G' L' (fun w : (Iᶜ : Set ({v}ᶜ : Set V)) ↦ c₀.1 w) u.1
  have hcard_I : Fintype.card I ≤ d_v := by
    have heq_I : Fintype.card I = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree v]
      let eI : I ≃ ↥(G.neighborFinset v) :=
        { toFun := fun u ↦ ⟨u.1.1, (G.mem_neighborFinset v u.1.1).mpr u.2⟩
          invFun := fun w ↦ ⟨⟨w.1, ((G.mem_neighborFinset v w.1).mp w.2).ne'⟩,
            (G.mem_neighborFinset v w.1).mp w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eI, Fintype.card_coe]
    exact heq_I ▸ hdeg_v
  have havail_indep : ∀ (c₀ : ProperListColoring G₀ L₀) (g : ∀ u : I, ↥(A_of c₀ u)) (u : I),
      availColors G' L' (e_ext.symm ⟨c₀, g⟩).1 u.1 = A_of c₀ u := fun c₀ g u ↦
    (partialAvailColors_eq_availColors G' L' (fun w : (Iᶜ : Set ({v}ᶜ : Set V)) ↦ c₀.1 w)
      (e_ext.symm ⟨c₀, g⟩).1 u.1 (fun _ hadj hwI ↦ hI_indep u.2 hwI hadj.ne hadj)
      fun w _ ↦ (indepSetExtColoring_apply_notMem hI_indep c₀ g w).symm).symm
  have hsmall_eq : ∀ (c₀ : ProperListColoring G₀ L₀) (g : ∀ u : I, ↥(A_of c₀ u)),
      #(N_v.filter fun u ↦ #(availColors G' L' (e_ext.symm ⟨c₀, g⟩).1 u) ≤ t) =
        #(Finset.univ.filter fun u : I ↦ #(A_of c₀ u) ≤ t) := fun c₀ g ↦ by
    rw [Finset.card_filter, Finset.card_filter,
      Finset.sum_subtype N_v (fun u ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u)))]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [havail_indep c₀ g u]
  have hpavail_eq : ∀ (c₀ : ProperListColoring G₀ L₀) (g : ∀ u : I, ↥(A_of c₀ u)),
      partialAvailColors G L (fun u : ({v}ᶜ : Set V) ↦ (e_ext.symm ⟨c₀, g⟩).1 u) v =
        L v \ Finset.univ.image (fun u : I ↦ (g u).1) := fun c₀ g ↦ by
    ext x
    simp only [mem_partialAvailColors_iff, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
      true_and, not_exists]
    refine and_congr_right' ⟨fun h u ↦ ?_, fun h u huv ↦ ?_⟩
    · rw [← indepSetExtColoring_apply_mem hI_indep c₀ g u]; exact h u.1 u.2
    · rw [show (e_ext.symm ⟨c₀, g⟩).1 u = (g ⟨u, huv⟩).1 from
        indepSetExtColoring_apply_mem hI_indep c₀ g ⟨u, huv⟩]
      exact h ⟨u, huv⟩
  rw [listColoringCount_eq_sum_card_partialAvailColors G L v, Nat.cast_sum,
    ← Equiv.sum_comp e_ext.symm, ← Equiv.sum_comp e_ext.symm, Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun c₀ _ ↦ ?_
  simp_rw [hsmall_eq c₀, hpavail_eq c₀]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact sum_card_sdiff_image_ge_mul_hurleyPirotConvexFn (A_of c₀) (L v) ht hk_lt hcard_I hLv

private lemma nominalDegree_induction_core {α : Type v} {k : ℕ → ℕ} {t ℓ : ℕ}
    (ht : 0 < t) (htl : t < ℓ) :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {d : V → ℕ} {L : V → Finset α},
      Fintype.card V = n → G.CliqueFree 3 → (∀ w : V, G.degree w ≤ d w) →
      (∀ w : V, k (d w) ≤ #(L w)) → (∀ w : V, ℓ < k (d w)) → (∀ w : V, k (d w) < d w) →
      (∀ w : V, (ℓ : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
        ((d w : ℝ) - k (d w)) ((t : ℝ) + 1) ((k (d w) : ℝ) - (t : ℝ) * d w / ℓ)) →
      0 < listColoringCount G L ∧
        ∀ v : V, ℓ * listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) ≤
          listColoringCount G L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ d L hcard hcf hdeg hL hk_gt hk_lt hP
    classical
    by_cases hemp : IsEmpty V
    · exact ⟨by rw [listColoringCount_of_isEmpty G L]; exact Nat.zero_lt_one,
        fun v ↦ isEmptyElim v⟩
    · rw [not_isEmpty_iff] at hemp
      have hstep : ∀ v : V,
          ℓ * listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) ≤
            listColoringCount G L := by
        intro v
        let G' := G.induce ({v}ᶜ : Set V)
        let d' : ({v}ᶜ : Set V) → ℕ := fun u ↦ d u.1
        let L' : ({v}ᶜ : Set V) → Finset α := fun u ↦ L u.1
        have hcard' : Fintype.card ({v}ᶜ : Set V) < n := by
          have hc := card_compl_singleton v
          have hv_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
          omega
        have hcf' : G'.CliqueFree 3 :=
          (G.cliqueFree_induce_iff ({v}ᶜ : Set V) 3).mpr hcf.cliqueFreeOn
        have hdeg' : ∀ u : ({v}ᶜ : Set V), G'.degree u ≤ d' u :=
          fun u ↦ (degree_induce_le G ({v}ᶜ : Set V) u).trans (hdeg u.1)
        obtain ⟨hpos', hrec'⟩ := ih (Fintype.card ({v}ᶜ : Set V)) hcard' rfl hcf' hdeg'
          (fun u ↦ hL u.1) (fun u ↦ hk_gt u.1) (fun u ↦ hk_lt u.1) (fun u ↦ hP u.1)
        by_cases hdeg0 : G.degree v = 0
        · rw [listColoringCount_eq_sum_card_partialAvailColors G L v]
          have havail_all : ∀ c : ProperListColoring G' L',
              partialAvailColors G L (fun u ↦ c.1 u) v = L v := fun c ↦ by
            ext x; simp only [mem_partialAvailColors_iff, and_iff_left_iff_imp]
            intro _ u huv
            have hmem : u.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v u.1).mpr huv
            have hcard0 : #(G.neighborFinset v) = 0 := by rwa [G.card_neighborFinset_eq_degree v]
            exact absurd hmem (Finset.card_eq_zero.mp hcard0 ▸ Finset.notMem_empty u.1)
          simp_rw [havail_all]
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← listColoringCount_eq_fintype_card G' L', mul_comm _ #(L v)]
          exact Nat.mul_le_mul_right _ ((hk_gt v).le.trans (hL v))
        · set b : ℝ := (t : ℝ) + 1
          set c_p : ℝ := (1 - 1 / b) ^ b
          set a_v : ℝ := (d v : ℝ) - k (d v)
          let N_v : Finset ({v}ᶜ : Set V) :=
            Finset.univ.filter fun u : ({v}ᶜ : Set V) ↦ G.Adj v u.1
          have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
          have hb1 : 1 < b := by dsimp [b]; linarith
          have hc_nonneg : 0 ≤ c_p :=
            Real.rpow_nonneg (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hb1)).mpr hb1)).le b
          have ha_nonneg : 0 ≤ a_v := by
            have hlt : (k (d v) : ℝ) ≤ d v := Nat.cast_le.mpr (hk_lt v).le
            dsimp [a_v]; linarith
          have hΩ_card : #(Finset.univ : Finset (ProperListColoring G' L')) =
              listColoringCount G' L' := by
            rw [Finset.card_univ, listColoringCount_eq_fintype_card G' L']
          have hΩ_ne : (Finset.univ : Finset (ProperListColoring G' L')).Nonempty :=
            Finset.card_pos.mp (hΩ_card.symm ▸ hpos')
          have hΩ_rpos : (0 : ℝ) < listColoringCount G' L' := Nat.cast_pos.mpr hpos'
          have hl_rpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (ht.trans htl)
          have hsum_t_nat := mul_sum_smallAvail_le (t := t) G L v (hdeg v) hrec'
          have havg_t : (∑ c : ProperListColoring G' L',
              (#(N_v.filter fun u ↦ #(availColors G' L' c.1 u) ≤ t) : ℝ)) /
              (listColoringCount G' L' : ℝ) ≤ (t : ℝ) * d v / ℓ := by
            rw [div_le_div_iff₀ hΩ_rpos hl_rpos]
            have hcast : (ℓ : ℝ) * ∑ c : ProperListColoring G' L',
                (#(N_v.filter fun u ↦ #(availColors G' L' c.1 u) ≤ t) : ℝ) ≤
                (t : ℝ) * d v * listColoringCount G' L' := by exact_mod_cast hsum_t_nat
            linarith
          let g_fn : ProperListColoring G' L' → ℝ := fun c ↦
            (k (d v) : ℝ) - #(N_v.filter fun u ↦ #(availColors G' L' c.1 u) ≤ t)
          have havg_g : (k (d v) : ℝ) - (t : ℝ) * d v / ℓ ≤
              (∑ c : ProperListColoring G' L', g_fn c) /
                #(Finset.univ : Finset (ProperListColoring G' L')) := by
            rw [hΩ_card]; dsimp only [g_fn]
            rw [Finset.sum_sub_distrib, Finset.sum_const, hΩ_card, nsmul_eq_mul, sub_div,
              mul_div_cancel_left₀ _ hΩ_rpos.ne']
            exact sub_le_sub_left havg_t (k (d v) : ℝ)
          have hjensen := hurleyPirotConvexFn_sum_div_card_le hΩ_ne g_fn
            hc_nonneg ha_nonneg hb1
          have hmono := monotone_hurleyPirotConvexFn hc_nonneg ha_nonneg hb1 havg_g
          rw [hΩ_card] at hjensen hmono
          have hsum_hp := sum_hurleyPirotConvexFn_le_listColoringCount hcf L v ht
            (hk_lt v) (hdeg v) (hL v)
          have hdiv_ge : (ℓ : ℝ) ≤ (listColoringCount G L : ℝ) / (listColoringCount G' L' : ℝ) :=
            ((hP v).trans (hmono.trans hjensen)).trans
              (div_le_div_of_nonneg_right hsum_hp hΩ_rpos.le)
          exact_mod_cast (le_div_iff₀ hΩ_rpos).mp hdiv_ge
      obtain ⟨v₀⟩ := hemp
      have hcard₀ : Fintype.card ({v₀}ᶜ : Set V) < n := by
        have hc := card_compl_singleton v₀
        have hv_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
        omega
      have hpos_v₀ := (ih (Fintype.card ({v₀}ᶜ : Set V)) hcard₀ rfl
        ((G.cliqueFree_induce_iff ({v₀}ᶜ : Set V) 3).mpr hcf.cliqueFreeOn)
        (fun u ↦ (degree_induce_le G ({v₀}ᶜ : Set V) u).trans (hdeg u.1))
        (fun u ↦ hL u.1) (fun u ↦ hk_gt u.1) (fun u ↦ hk_lt u.1) (fun u ↦ hP u.1)).1
      exact ⟨(Nat.mul_pos (ht.trans htl) hpos_v₀).trans_le (hstep v₀), hstep⟩

/-- **Hurley--Pirot--Rosenfeld nominal-degree inductive counting bound (multiplicative form).**
For any finite triangle-free graph `G`, nominal degree upper bound `d : V → ℕ`, and list
assignment `L : V → Finset α` with `k (d w) ≤ #(L w)` satisfying the Hurley--Pirot convexity
threshold at every vertex, deleting any vertex `v : V` shrinks the proper-list-coloring count by
at least a factor of `ℓ`:
`ℓ * listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) ≤ listColoringCount G L`. -/
theorem listColoringCount_induce_compl_mul_le_of_nominalDegree {V : Type u} {α : Type v}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ} {k : ℕ → ℕ}
    {L : V → Finset α} {t ℓ : ℕ} (hcf : G.CliqueFree 3) (hdeg : ∀ w : V, G.degree w ≤ d w)
    (hL : ∀ w : V, k (d w) ≤ #(L w)) (ht : 0 < t) (htl : t < ℓ)
    (hk_gt : ∀ w : V, ℓ < k (d w)) (hk_lt : ∀ w : V, k (d w) < d w)
    (hP : ∀ w : V, (ℓ : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
      ((d w : ℝ) - k (d w)) ((t : ℝ) + 1) ((k (d w) : ℝ) - (t : ℝ) * d w / ℓ))
    (v : V) :
    ℓ * listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) ≤
      listColoringCount G L :=
  (nominalDegree_induction_core ht htl (Fintype.card V) rfl hcf hdeg hL hk_gt hk_lt hP).2 v

/-- Exponential lower bound `ℓ ^ Fintype.card V ≤ listColoringCount G L` under the nominal-degree
Hurley--Pirot--Rosenfeld hypotheses. -/
theorem pow_le_listColoringCount_of_nominalDegree {V : Type u} {α : Type v} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ} {k : ℕ → ℕ} {L : V → Finset α}
    {t ℓ : ℕ} (hcf : G.CliqueFree 3) (hdeg : ∀ w : V, G.degree w ≤ d w)
    (hL : ∀ w : V, k (d w) ≤ #(L w)) (ht : 0 < t) (htl : t < ℓ)
    (hk_gt : ∀ w : V, ℓ < k (d w)) (hk_lt : ∀ w : V, k (d w) < d w)
    (hP : ∀ w : V, (ℓ : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
      ((d w : ℝ) - k (d w)) ((t : ℝ) + 1) ((k (d w) : ℝ) - (t : ℝ) * d w / ℓ)) :
    ℓ ^ Fintype.card V ≤ listColoringCount G L := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
      {dW : W → ℕ} {LW : W → Finset α},
      Fintype.card W = n → H.CliqueFree 3 → (∀ w : W, H.degree w ≤ dW w) →
      (∀ w : W, k (dW w) ≤ #(LW w)) → (∀ w : W, ℓ < k (dW w)) → (∀ w : W, k (dW w) < dW w) →
      (∀ w : W, (ℓ : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
        ((dW w : ℝ) - k (dW w)) ((t : ℝ) + 1) ((k (dW w) : ℝ) - (t : ℝ) * dW w / ℓ)) →
      ℓ ^ n ≤ listColoringCount H LW from
    h (Fintype.card V) rfl hcf hdeg hL hk_gt hk_lt hP
  intro n
  induction n with
  | zero =>
    intro W _ H _ _ LW hcard _ _ _ _ _ _
    have hemp : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    rw [pow_zero, @listColoringCount_of_isEmpty W α hemp H LW]
  | succ m ih =>
    intro W _ H _ dW LW hcard hcfW hdegW hLW hk_gtW hk_ltW hPW
    classical
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    have hcard' : Fintype.card ({v}ᶜ : Set W) = m := by
      have hc := card_compl_singleton v; omega
    have hsub := ih hcard' ((H.cliqueFree_induce_iff ({v}ᶜ : Set W) 3).mpr hcfW.cliqueFreeOn)
      (fun u ↦ (degree_induce_le H ({v}ᶜ : Set W) u).trans (hdegW u.1))
      (fun u ↦ hLW u.1) (fun u ↦ hk_gtW u.1) (fun u ↦ hk_ltW u.1) (fun u ↦ hPW u.1)
    have hstep := listColoringCount_induce_compl_mul_le_of_nominalDegree hcfW hdegW hLW
      ht htl hk_gtW hk_ltW hPW v
    rw [pow_succ']
    exact (Nat.mul_le_mul_left ℓ hsub).trans hstep

/-- Positivity `0 < listColoringCount G L` under the nominal-degree Hurley--Pirot--Rosenfeld
hypotheses. -/
theorem listColoringCount_pos_of_nominalDegree {V : Type u} {α : Type v} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ} {k : ℕ → ℕ} {L : V → Finset α}
    {t ℓ : ℕ} (hcf : G.CliqueFree 3) (hdeg : ∀ w : V, G.degree w ≤ d w)
    (hL : ∀ w : V, k (d w) ≤ #(L w)) (ht : 0 < t) (htl : t < ℓ)
    (hk_gt : ∀ w : V, ℓ < k (d w)) (hk_lt : ∀ w : V, k (d w) < d w)
    (hP : ∀ w : V, (ℓ : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
      ((d w : ℝ) - k (d w)) ((t : ℝ) + 1) ((k (d w) : ℝ) - (t : ℝ) * d w / ℓ)) :
    0 < listColoringCount G L :=
  (Nat.pow_pos (ht.trans htl)).trans_le
    (pow_le_listColoringCount_of_nominalDegree hcf hdeg hL ht htl hk_gt hk_lt hP)

/-- Existence of a proper `L`-list coloring (`G.HasListColoring L`) under the nominal-degree
Hurley--Pirot--Rosenfeld hypotheses. -/
theorem hasListColoring_of_nominalDegree {V : Type u} {α : Type v} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ} {k : ℕ → ℕ} {L : V → Finset α}
    {t ℓ : ℕ} (hcf : G.CliqueFree 3) (hdeg : ∀ w : V, G.degree w ≤ d w)
    (hL : ∀ w : V, k (d w) ≤ #(L w)) (ht : 0 < t) (htl : t < ℓ)
    (hk_gt : ∀ w : V, ℓ < k (d w)) (hk_lt : ∀ w : V, k (d w) < d w)
    (hP : ∀ w : V, (ℓ : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
      ((d w : ℝ) - k (d w)) ((t : ℝ) + 1) ((k (d w) : ℝ) - (t : ℝ) * d w / ℓ)) :
    G.HasListColoring L :=
  (listColoringCount_pos_iff_hasListColoring G L).mp
    (listColoringCount_pos_of_nominalDegree hcf hdeg hL ht htl hk_gt hk_lt hP)

/-- **Hurley--Pirot--Rosenfeld nominal-degree inductive counting bound (ratio form).**
For any finite triangle-free graph `G`, nominal degree upper bound `d : V → ℕ`, and list
assignment `L : V → Finset α` satisfying the Hurley--Pirot convexity threshold at every vertex,
`(ℓ : ℝ) ≤ |C_L(G)| / |C_L(G - v)|` holds for every `v : V` (with strictly positive denominator). -/
theorem le_div_listColoringCount_induce_compl_of_nominalDegree {V : Type u} {α : Type v}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : V → ℕ} {k : ℕ → ℕ}
    {L : V → Finset α} {t ℓ : ℕ} (hcf : G.CliqueFree 3) (hdeg : ∀ w : V, G.degree w ≤ d w)
    (hL : ∀ w : V, k (d w) ≤ #(L w)) (ht : 0 < t) (htl : t < ℓ)
    (hk_gt : ∀ w : V, ℓ < k (d w)) (hk_lt : ∀ w : V, k (d w) < d w)
    (hP : ∀ w : V, (ℓ : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
      ((d w : ℝ) - k (d w)) ((t : ℝ) + 1) ((k (d w) : ℝ) - (t : ℝ) * d w / ℓ))
    (v : V) :
    (ℓ : ℝ) ≤ (listColoringCount G L : ℝ) /
      (listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) : ℝ) := by
  classical
  have hden_pos : 0 < (listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) : ℝ) :=
    Nat.cast_pos.mpr (listColoringCount_pos_of_nominalDegree
      ((G.cliqueFree_induce_iff ({v}ᶜ : Set V) 3).mpr hcf.cliqueFreeOn)
      (fun u ↦ (degree_induce_le G ({v}ᶜ : Set V) u).trans (hdeg u.1))
      (fun u ↦ hL u.1) ht htl (fun u ↦ hk_gt u.1) (fun u ↦ hk_lt u.1) (fun u ↦ hP u.1))
  rw [le_div_iff₀ hden_pos]
  exact_mod_cast listColoringCount_induce_compl_mul_le_of_nominalDegree hcf hdeg hL
    ht htl hk_gt hk_lt hP v

/-- Specialization of `listColoringCount_induce_compl_mul_le_of_nominalDegree` to local
`(k ∘ deg)`-list-assignments (`IsLocalListAssignment G k L`) on finite triangle-free graphs whose
vertex degrees are all at least `Δ₀`. -/
theorem listColoringCount_induce_compl_mul_le_of_isLocalListAssignment {V : Type u} {α : Type v}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ → ℕ} {L : V → Finset α}
    {Δ₀ t ℓ : ℕ} (hcf : G.CliqueFree 3) (hmin : ∀ w : V, Δ₀ ≤ G.degree w)
    (hL : IsLocalListAssignment G k L) (ht : 0 < t) (htl : t < ℓ)
    (hk_gt : ∀ δ : ℕ, Δ₀ ≤ δ → ℓ < k δ) (hk_lt : ∀ δ : ℕ, Δ₀ ≤ δ → k δ < δ)
    (hP : ∀ δ : ℕ, Δ₀ ≤ δ →
      (ℓ : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
        ((δ : ℝ) - k δ) ((t : ℝ) + 1) ((k δ : ℝ) - (t : ℝ) * δ / ℓ))
    (v : V) :
    ℓ * listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) ≤
      listColoringCount G L :=
  listColoringCount_induce_compl_mul_le_of_nominalDegree hcf (fun _ ↦ le_rfl)
    (isLocalListAssignment_iff.mp hL) ht htl (fun w ↦ hk_gt (G.degree w) (hmin w))
    (fun w ↦ hk_lt (G.degree w) (hmin w)) (fun w ↦ hP (G.degree w) (hmin w)) v

/-- Specialization of `le_div_listColoringCount_induce_compl_of_nominalDegree` to local
`(k ∘ deg)`-list-assignments on finite triangle-free graphs of minimum degree at least `Δ₀`. -/
theorem le_div_listColoringCount_induce_compl_of_isLocalListAssignment {V : Type u} {α : Type v}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ → ℕ} {L : V → Finset α}
    {Δ₀ t ℓ : ℕ} (hcf : G.CliqueFree 3) (hmin : ∀ w : V, Δ₀ ≤ G.degree w)
    (hL : IsLocalListAssignment G k L) (ht : 0 < t) (htl : t < ℓ)
    (hk_gt : ∀ δ : ℕ, Δ₀ ≤ δ → ℓ < k δ) (hk_lt : ∀ δ : ℕ, Δ₀ ≤ δ → k δ < δ)
    (hP : ∀ δ : ℕ, Δ₀ ≤ δ →
      (ℓ : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
        ((δ : ℝ) - k δ) ((t : ℝ) + 1) ((k δ : ℝ) - (t : ℝ) * δ / ℓ))
    (v : V) :
    (ℓ : ℝ) ≤ (listColoringCount G L : ℝ) /
      (listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) : ℝ) :=
  le_div_listColoringCount_induce_compl_of_nominalDegree hcf (fun _ ↦ le_rfl)
    (isLocalListAssignment_iff.mp hL) ht htl (fun w ↦ hk_gt (G.degree w) (hmin w))
    (fun w ↦ hk_lt (G.degree w) (hmin w)) (fun w ↦ hP (G.degree w) (hmin w)) v

/-- Local `(k ∘ deg)`-list-colorability (`G.HasListColoring L`) for finite triangle-free graphs of
minimum degree at least `Δ₀` satisfying the Hurley--Pirot convexity threshold. -/
theorem hasListColoring_of_isLocalListAssignment {V : Type u} {α : Type v} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ → ℕ} {L : V → Finset α} {Δ₀ t ℓ : ℕ}
    (hcf : G.CliqueFree 3) (hmin : ∀ w : V, Δ₀ ≤ G.degree w)
    (hL : IsLocalListAssignment G k L) (ht : 0 < t) (htl : t < ℓ)
    (hk_gt : ∀ δ : ℕ, Δ₀ ≤ δ → ℓ < k δ) (hk_lt : ∀ δ : ℕ, Δ₀ ≤ δ → k δ < δ)
    (hP : ∀ δ : ℕ, Δ₀ ≤ δ →
      (ℓ : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / ((t : ℝ) + 1)) ^ ((t : ℝ) + 1))
        ((δ : ℝ) - k δ) ((t : ℝ) + 1) ((k δ : ℝ) - (t : ℝ) * δ / ℓ)) :
    G.HasListColoring L :=
  hasListColoring_of_nominalDegree hcf (fun _ ↦ le_rfl)
    (isLocalListAssignment_iff.mp hL) ht htl (fun w ↦ hk_gt (G.degree w) (hmin w))
    (fun w ↦ hk_lt (G.degree w) (hmin w)) (fun w ↦ hP (G.degree w) (hmin w))

end InductiveCountingEngine

/-! ### 6. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

private lemma hurleyPirotConvexFn_ge_eight_at_540 :
    ((8 : ℕ) : ℝ) ≤ hurleyPirotConvexFn ((1 - 1 / (((1 : ℕ) : ℝ) + 1)) ^ (((1 : ℕ) : ℝ) + 1))
      (((540 : ℕ) : ℝ) - ((540 + 2) / 2 + 1 : ℕ)) (((1 : ℕ) : ℝ) + 1)
      ((((540 + 2) / 2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) * (540 : ℕ) / (8 : ℕ)) := by
  have hc : 0 ≤ ((1 - 1 / (((1 : ℕ) : ℝ) + 1)) ^ (((1 : ℕ) : ℝ) + 1)) := by positivity
  have hb : (1 : ℝ) < ((1 : ℕ) : ℝ) + 1 := by norm_num
  have hz : (0 : ℝ) < (((540 + 2) / 2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) * (540 : ℕ) / (8 : ℕ) := by
    norm_num
  rw [hurleyPirotConvexFn_of_pos hc hb hz]
  have hval : ((1 - 1 / (((1 : ℕ) : ℝ) + 1)) ^ (((1 : ℕ) : ℝ) + 1)) *
      ((((540 + 2) / 2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) * (540 : ℕ) / (8 : ℕ)) *
      (1 - 1 / (((1 : ℕ) : ℝ) + 1)) ^
        ((((540 : ℕ) : ℝ) - ((540 + 2) / 2 + 1 : ℕ)) * (((1 : ℕ) : ℝ) + 1) /
          ((((540 + 2) / 2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) * (540 : ℕ) / (8 : ℕ))) =
      (409 / 8 : ℝ) * ((1 / 2 : ℝ) ^ (1072 / 409 : ℝ)) := by
    have hbase : (1 - 1 / (((1 : ℕ) : ℝ) + 1)) = (1 / 2 : ℝ) := by norm_num
    have hb2 : (((1 : ℕ) : ℝ) + 1) = (2 : ℝ) := by norm_num
    have hexp1 : (1 / 2 : ℝ) ^ (2 : ℝ) = (1 / 4 : ℝ) := by norm_num
    rw [hbase, hb2, hexp1]; norm_num
  rw [hval]
  have hpow_ge : (1 / 2 : ℝ) ^ (8 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ (1072 / 409 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have h8 : (((8 : ℕ) : ℝ)) ≤ (409 / 8 : ℝ) * (1 / 2 : ℝ) ^ (8 / 3 : ℝ) := by
    have hcube : (((8 : ℕ) : ℝ)) ^ 3 ≤ ((409 / 8 : ℝ) * (1 / 2 : ℝ) ^ (8 / 3 : ℝ)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (8 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hcube
  exact h8.trans (mul_le_mul_of_nonneg_left hpow_ge (by positivity))

/-- Concrete intended-domain non-vacuity witness: on the $1080$-vertex, $540$-regular triangle-free
graph $K_{540, 540}$ (`completeBipartiteGraph (Fin 540) (Fin 540)`) with uniform lists of size
`272 = ⌈(540 + 1) / 2⌉ + 1`, all hypotheses of the nominal-degree and local counting theorems hold
simultaneously at `(Δ₀, ℓ, t) = (540, 8, 1)`, yielding `8 ^ 1080 ≤ listColoringCount`. -/
theorem pow_le_listColoringCount_completeBipartiteGraph_540 :
    8 ^ 1080 ≤ listColoringCount (completeBipartiteGraph (Fin 540) (Fin 540))
      (fun _ ↦ Finset.range 272) := by
  classical
  let G := completeBipartiteGraph (Fin 540) (Fin 540)
  have hcf : G.CliqueFree 3 := by
    have hbip : G.IsBipartite := ⟨fun v ↦ Sum.casesOn v (fun _ ↦ 0) (fun _ ↦ 1), by
      rintro (a | a) (b | b) hadj <;> simp [G, completeBipartiteGraph_adj] at hadj ⊢⟩
    exact hbip.cliqueFree (by decide : 2 < 3)
  have hdeg : ∀ w : Fin 540 ⊕ Fin 540, G.degree w ≤ 540 := by
    rintro (a | b)
    · rw [← G.card_neighborFinset_eq_degree]
      refine (Finset.card_le_card (s := G.neighborFinset (Sum.inl a))
        (t := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) fun x hx ↦ ?_).trans (by simp)
      rcases x with c | c
      · simp [G, mem_neighborFinset, completeBipartiteGraph_adj] at hx
      · simp
    · rw [← G.card_neighborFinset_eq_degree]
      refine (Finset.card_le_card (s := G.neighborFinset (Sum.inr b))
        (t := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) fun x hx ↦ ?_).trans (by simp)
      rcases x with c | c
      · simp
      · simp [G, mem_neighborFinset, completeBipartiteGraph_adj] at hx
  have hcard : Fintype.card (Fin 540 ⊕ Fin 540) = 1080 := by simp
  rw [← hcard]
  exact pow_le_listColoringCount_of_nominalDegree (d := fun _ ↦ 540)
    (k := fun d ↦ (d + 2) / 2 + 1) (t := 1) (ℓ := 8)
    hcf hdeg (fun _ ↦ by simp)
    Nat.one_pos (by decide : 1 < 8) (fun _ ↦ by decide) (fun _ ↦ by decide)
    (fun _ ↦ hurleyPirotConvexFn_ge_eight_at_540)

end NonVacuity

end Papers.arxiv_2309_10876
