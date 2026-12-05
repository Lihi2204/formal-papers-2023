module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moshe Y. Vardi, Zhiwei Zhang, "Solving
   Quantum-Inspired Perfect Matching Problems via Tutte's Theorem-Based Hybrid Boolean
   Constraints", arXiv:2301.09833 (v2), https://arxiv.org/abs/2301.09833v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2
public import TauCeti.Combinatorics.Graph.Matching.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Bicolored Multigraphs, Legal Vertex Colorings, `FORALL-PMVC`, and `Enum-Blossom`

Formalizes the core definitions and Section 3 results of Vardi and Zhang (2023),
`arXiv:2301.09833v2`, on canonical `Mathlib.Combinatorics.Graph` and
`TauCeti.Combinatorics.Graph.Matching` carriers under standard Lean axioms:

- Bicolored loopless multigraphs (`BicoloredGraph`), monochromatic vs. bicolored edges, vertex
  colorings, `colorCount`, perfect matchings with inherited vertex colorings (`inheritedColor`),
  and the induced color-compatible subgraph (`inducedColorGraph`).
- The `FORALL-PMVC` decision predicate (`SatisfiesForallPMVC`) and the quantum-inspired legal
  coloring sets `ghzColorings`, `wColorings`, and `dickeColorings` with exact cardinalities.
- Equivalence between perfect matchings with inherited coloring `c` and perfect matchings in
  `inducedColorGraph` (`hasPerfectMatchingWithColoring_iff_inducedColorGraph`), and correctness
  of the `Enum-Blossom` algorithm (`enumBlossom_eq_true_iff`).
- Non-vacuity and figure witnesses: complete bicolored graphs (`completeBicoloredGraph`), the
  4-vertex multigraph from Figure 1 (`fig1Graph`), and the 6-cycle `GHZ(6, 2)` graph from
  Figure 2 (`ghzC6Graph`).

## Source correspondence

- `mainPaper.tex`:
  - Section 2 (`mainPaper.tex:152-169`): `BicoloredGraph`, `IsMonochromatic`, `IsBicolored`,
    `colorCount`, `inheritedColor`, `HasPerfectMatchingWithColoring`.
  - Section 3 (`\label{prob:mainProblem}`, `mainPaper.tex:175-228`): `SatisfiesForallPMVC`,
    `ghzColorings`, `wColorings`, `dickeColorings`, `inducedColorGraph`,
    `hasPerfectMatchingWithColoring_iff_inducedColorGraph`,
    `enumBlossom`, `enumBlossom_eq_true_iff`.
  - Figures 1 and 2: `fig1Graph`, `ghzC6Graph`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2301_09833

open Set
open scoped Graph

/-! ### 1. Bicolored Graphs, Colorings, and Inherited Colorings -/

/-- A bicolored loopless undirected multigraph on vertex type `V` with edge identities in `β` and
`d` endpoint colors `Fin d`. Self-loops are prohibited; parallel edges between the same pair of
vertices are permitted. -/
@[ext]
structure BicoloredGraph (V : Type*) (β : Type*) (d : ℕ) where
  /-- Underlying undirected multigraph on vertex type `V`. -/
  toGraph : Graph V β
  /-- Every element of `V` is a vertex of `toGraph`. -/
  vertexSet_eq_univ : V(toGraph) = Set.univ
  /-- Self-loops are prohibited. -/
  loopless : toGraph.Loopless
  /-- Color assigned to each endpoint of an edge (`endpointColor e u` is the color at `u`). -/
  endpointColor : β → V → Fin d

/-- Definitional characterization of vertex membership in a `BicoloredGraph`. -/
@[simp]
theorem BicoloredGraph.mem_vertexSet {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (v : V) : v ∈ V(G.toGraph) := by
  rw [G.vertexSet_eq_univ]; exact Set.mem_univ v

/-- Canonical endpoint color extraction from an unordered pair `s((u, a), (v, b))` of colored
vertices. Whenever `u ≠ v`, `sym2EndpointColor s((u, a), (v, b)) u = a` and
`sym2EndpointColor s((u, a), (v, b)) v = b`. -/
noncomputable def sym2EndpointColor {V : Type*} {d : ℕ}
    (e : Sym2 (V × Fin d)) (w : V) : Fin d :=
  let _ := Classical.propDecidable
  if w = e.out.1.1 then e.out.1.2 else e.out.2.2

theorem sym2EndpointColor_def {V : Type*} {d : ℕ} (e : Sym2 (V × Fin d)) (w : V) :
    sym2EndpointColor e w =
      let _ := Classical.propDecidable
      if w = e.out.1.1 then e.out.1.2 else e.out.2.2 := by
  rfl

@[simp, grind =]
theorem sym2EndpointColor_mk_left {V : Type*} {d : ℕ} {u v : V} (huv : u ≠ v) (a b : Fin d) :
    sym2EndpointColor s((u, a), (v, b)) u = a := by
  rw [sym2EndpointColor_def]
  have hout := Quotient.out_eq (s := Sym2.Rel.setoid (V × Fin d)) s((u, a), (v, b))
  change s(s((u, a), (v, b)).out.1, s((u, a), (v, b)).out.2) = s((u, a), (v, b)) at hout
  rw [Sym2.eq_iff] at hout
  rcases hout with ⟨h1, _⟩ | ⟨h1, h2⟩
  · simp [h1]
  · simp [h1, h2, huv]

@[simp, grind =]
theorem sym2EndpointColor_mk_right {V : Type*} {d : ℕ} {u v : V} (huv : u ≠ v) (a b : Fin d) :
    sym2EndpointColor s((u, a), (v, b)) v = b := by
  rw [Sym2.eq_swap]
  exact sym2EndpointColor_mk_left huv.symm b a

/-- Construct a `BicoloredGraph` directly from a set `E` of loopless unordered colored endpoint
pairs `s((u, a), (v, b)) : Sym2 (V × Fin d)`. -/
noncomputable def BicoloredGraph.ofSym2Edges (V : Type*) (d : ℕ)
    (E : Set (Sym2 (V × Fin d)))
    (hloopless : ∀ p q : V × Fin d, s(p, q) ∈ E → p.1 ≠ q.1) :
    BicoloredGraph V (Sym2 (V × Fin d)) d where
  toGraph :=
    { vertexSet := Set.univ
      edgeSet := E
      IsLink := fun e u v ↦ e ∈ E ∧ ∃ a b : Fin d, e = s((u, a), (v, b))
      isLink_symm := fun _ _ ↦
        { symm := fun _ _ ⟨he, a, b, hab⟩ ↦ ⟨he, b, a, hab.trans Sym2.eq_swap⟩ }
      eq_or_eq_of_isLink_of_isLink := fun e u v x y ⟨_, a, b, he1⟩ ⟨_, a', b', he2⟩ ↦ by
        have heq := he1.symm.trans he2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (congrArg Prod.fst h1)
        · exact Or.inr (congrArg Prod.fst h1)
      edge_mem_iff_exists_isLink := fun e ↦ by
        refine ⟨fun he ↦ ?_, fun ⟨_, _, he, _⟩ ↦ he⟩
        induction e using Sym2.ind with
        | _ p q => exact ⟨p.1, q.1, he, p.2, q.2, rfl⟩ }
  vertexSet_eq_univ := rfl
  loopless :=
    { not_isLoopAt := fun e x ⟨he, a, b, hx⟩ ↦
        hloopless (x, a) (x, b) (hx ▸ he) rfl }
  endpointColor := sym2EndpointColor

@[simp, grind =]
theorem BicoloredGraph.ofSym2Edges_edgeSet {V : Type*} {d : ℕ}
    (E : Set (Sym2 (V × Fin d)))
    (hloopless : ∀ p q : V × Fin d, s(p, q) ∈ E → p.1 ≠ q.1) :
    E((BicoloredGraph.ofSym2Edges V d E hloopless).toGraph) = E := by
  rfl

@[simp, grind =]
theorem BicoloredGraph.ofSym2Edges_isLink {V : Type*} {d : ℕ}
    (E : Set (Sym2 (V × Fin d)))
    (hloopless : ∀ p q : V × Fin d, s(p, q) ∈ E → p.1 ≠ q.1)
    {e : Sym2 (V × Fin d)} {u v : V} :
    (BicoloredGraph.ofSym2Edges V d E hloopless).toGraph.IsLink e u v ↔
      e ∈ E ∧ ∃ a b : Fin d, e = s((u, a), (v, b)) := by
  rfl

@[simp, grind =]
theorem BicoloredGraph.ofSym2Edges_endpointColor {V : Type*} {d : ℕ}
    (E : Set (Sym2 (V × Fin d)))
    (hloopless : ∀ p q : V × Fin d, s(p, q) ∈ E → p.1 ≠ q.1)
    (e : Sym2 (V × Fin d)) (w : V) :
    (BicoloredGraph.ofSym2Edges V d E hloopless).endpointColor e w =
      sym2EndpointColor e w := by
  rfl

/-- An edge `e` of a bicolored graph `G` is monochromatic if its two endpoint colors agree. -/
def BicoloredGraph.IsMonochromatic {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (e : β) : Prop :=
  ∀ u v : V, G.toGraph.IsLink e u v → G.endpointColor e u = G.endpointColor e v

theorem BicoloredGraph.isMonochromatic_def {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (e : β) :
    G.IsMonochromatic e =
      (∀ u v : V, G.toGraph.IsLink e u v → G.endpointColor e u = G.endpointColor e v) := by
  rfl

@[simp, grind =]
theorem BicoloredGraph.isMonochromatic_iff {V β : Type*} {d : ℕ}
    {G : BicoloredGraph V β d} {e : β} :
    G.IsMonochromatic e ↔
      ∀ u v : V, G.toGraph.IsLink e u v → G.endpointColor e u = G.endpointColor e v := by
  rfl

/-- An edge `e` of a bicolored graph `G` is genuinely bicolored (heterochromatic) if it links
two vertices with distinct endpoint colors. -/
def BicoloredGraph.IsBicolored {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (e : β) : Prop :=
  ∃ u v : V, G.toGraph.IsLink e u v ∧ G.endpointColor e u ≠ G.endpointColor e v

theorem BicoloredGraph.isBicolored_def {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (e : β) :
    G.IsBicolored e =
      (∃ u v : V, G.toGraph.IsLink e u v ∧ G.endpointColor e u ≠ G.endpointColor e v) := by
  rfl

@[simp, grind =]
theorem BicoloredGraph.isBicolored_iff_not_isMonochromatic {V β : Type*} {d : ℕ}
    {G : BicoloredGraph V β d} {e : β} :
    G.IsBicolored e ↔ ¬ G.IsMonochromatic e := by
  rw [BicoloredGraph.isBicolored_def, BicoloredGraph.isMonochromatic_def]
  constructor
  · rintro ⟨u, v, huv, hne⟩ hmono
    exact hne (hmono u v huv)
  · intro hnot
    by_contra hnone
    apply hnot
    intro u v huv
    by_contra hne
    exact hnone ⟨u, v, huv, hne⟩

/-- Number of occurrences of color `i : Fin d` in a vertex coloring `c : V → Fin d`. -/
noncomputable def colorCount {V : Type*} [Fintype V] {d : ℕ} (c : V → Fin d) (i : Fin d) : ℕ :=
  let _ := Classical.decEq (Fin d)
  (Finset.univ.filter fun v ↦ c v = i).card

theorem colorCount_def {V : Type*} [Fintype V] {d : ℕ} (c : V → Fin d) (i : Fin d) :
    colorCount c i =
      let _ := Classical.decEq (Fin d)
      (Finset.univ.filter fun v ↦ c v = i).card := by
  rfl

@[simp, grind =]
theorem colorCount_eq_card {V : Type*} [Fintype V] {d : ℕ} (c : V → Fin d) (i : Fin d) :
    colorCount c i =
      let _ := Classical.decEq (Fin d)
      (Finset.univ.filter fun v ↦ c v = i).card := by
  rfl

/-- Sum of `colorCount c i` over all colors `i : Fin d` equals `Fintype.card V`. -/
theorem sum_colorCount {V : Type*} [Fintype V] {d : ℕ} (c : V → Fin d) :
    ∑ i : Fin d, colorCount c i = Fintype.card V := by
  classical
  have hfib := (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
    (t := Finset.univ) fun v _ ↦ Finset.mem_univ (c v)).symm
  rw [Finset.card_univ] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [colorCount_eq_card]
  exact congrArg Finset.card (by ext v; simp)

/-- The vertex coloring inherited from a perfect matching `M` of `G.toGraph`: each vertex `v`
receives `G.endpointColor e v` where `e ∈ M` is the unique edge of `M` incident to `v`. -/
noncomputable def BicoloredGraph.inheritedColor {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) {M : Set E(G.toGraph)}
    (hM : G.toGraph.IsPerfectMatching M) (v : V) : Fin d :=
  G.endpointColor (hM.existsUnique_inc ⟨v, G.mem_vertexSet v⟩).choose.1 v

theorem BicoloredGraph.inheritedColor_def {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) {M : Set E(G.toGraph)}
    (hM : G.toGraph.IsPerfectMatching M) (v : V) :
    G.inheritedColor hM v =
      G.endpointColor (hM.existsUnique_inc ⟨v, G.mem_vertexSet v⟩).choose.1 v := by
  rfl

/-- If `e ∈ M` is incident to `v` in a perfect matching `M`, then `G.inheritedColor hM v` equals
`G.endpointColor e v`. -/
theorem BicoloredGraph.inheritedColor_eq_of_mem_inc {V β : Type*} {d : ℕ}
    {G : BicoloredGraph V β d} {M : Set E(G.toGraph)}
    (hM : G.toGraph.IsPerfectMatching M) {e : E(G.toGraph)} {v : V}
    (heM : e ∈ M) (hev : G.toGraph.Inc e.1 v) :
    G.inheritedColor hM v = G.endpointColor e.1 v := by
  have hu := hM.existsUnique_inc ⟨v, G.mem_vertexSet v⟩
  have hEq : hu.choose = e := (hu.choose_spec.2 e ⟨heM, hev⟩).symm
  rw [BicoloredGraph.inheritedColor_def, hEq]

/-- `G` admits a perfect matching whose inherited vertex coloring equals `c`. -/
def BicoloredGraph.HasPerfectMatchingWithColoring {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (c : V → Fin d) : Prop :=
  ∃ (M : Set E(G.toGraph)) (hM : G.toGraph.IsPerfectMatching M), G.inheritedColor hM = c

theorem BicoloredGraph.hasPerfectMatchingWithColoring_def {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (c : V → Fin d) :
    G.HasPerfectMatchingWithColoring c =
      (∃ (M : Set E(G.toGraph)) (hM : G.toGraph.IsPerfectMatching M),
        G.inheritedColor hM = c) := by
  rfl

@[simp, grind =]
theorem BicoloredGraph.hasPerfectMatchingWithColoring_iff {V β : Type*} {d : ℕ}
    {G : BicoloredGraph V β d} {c : V → Fin d} :
    G.HasPerfectMatchingWithColoring c ↔
      ∃ (M : Set E(G.toGraph)) (hM : G.toGraph.IsPerfectMatching M), G.inheritedColor hM = c := by
  rfl

/-! ### 2. Induced Subgraph `G_c`, `FORALL-PMVC`, and Quantum Legal Coloring Sets -/

/-- The induced subgraph `G_c` of `G` with respect to vertex coloring `c : V → Fin d`, keeping
all vertices of `G` and precisely those edges whose endpoint colors agree with `c`. -/
def BicoloredGraph.inducedColorGraph {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (c : V → Fin d) : BicoloredGraph V β d where
  toGraph := G.toGraph.restrict {e : β | ∀ x : V, G.toGraph.Inc e x → G.endpointColor e x = c x}
  vertexSet_eq_univ := by simp [G.vertexSet_eq_univ]
  loopless := G.loopless.anti Graph.restrict_le
  endpointColor := G.endpointColor

theorem BicoloredGraph.inducedColorGraph_def {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (c : V → Fin d) :
    (G.inducedColorGraph c).toGraph =
      G.toGraph.restrict {e : β | ∀ x : V, G.toGraph.Inc e x → G.endpointColor e x = c x} := by
  rfl

@[simp, grind =]
theorem BicoloredGraph.inducedColorGraph_endpointColor {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (c : V → Fin d) (e : β) (v : V) :
    (G.inducedColorGraph c).endpointColor e v = G.endpointColor e v := by
  rfl

@[simp, grind =]
theorem BicoloredGraph.inducedColorGraph_edgeSet {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (c : V → Fin d) :
    E((G.inducedColorGraph c).toGraph) =
      E(G.toGraph) ∩ {e : β | ∀ x : V, G.toGraph.Inc e x → G.endpointColor e x = c x} := by
  rfl

@[simp, grind =]
theorem BicoloredGraph.inducedColorGraph_isLink_iff {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (c : V → Fin d) {e : β} {u v : V} :
    (G.inducedColorGraph c).toGraph.IsLink e u v ↔
      G.toGraph.IsLink e u v ∧ G.endpointColor e u = c u ∧ G.endpointColor e v = c v := by
  simp only [BicoloredGraph.inducedColorGraph_def, Graph.restrict_isLink, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hc, hlink⟩ ↦ ⟨hlink, hc u hlink.inc_left, hc v hlink.inc_right⟩,
    fun ⟨hlink, hcu, hcv⟩ ↦ ⟨fun x hx ↦ ?_, hlink⟩⟩
  rcases hx.eq_or_eq_of_isLink hlink with rfl | rfl
  · exact hcu
  · exact hcv

/-- **Proposition 1 (`prop:reducedGraph`)**: a bicolored graph `G` has a perfect matching with
inherited vertex coloring `c` if and only if the induced graph `G_c` has a perfect matching. -/
theorem BicoloredGraph.hasPerfectMatchingWithColoring_iff_inducedColorGraph {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (c : V → Fin d) :
    G.HasPerfectMatchingWithColoring c ↔
      ∃ M : Set E((G.inducedColorGraph c).toGraph),
        (G.inducedColorGraph c).toGraph.IsPerfectMatching M := by
  let Gc := (G.inducedColorGraph c).toGraph
  have hle : Gc ≤ G.toGraph := Graph.restrict_le
  have hspan : Gc ≤s G.toGraph :=
    ⟨hle, by rw [G.vertexSet_eq_univ, (G.inducedColorGraph c).vertexSet_eq_univ]⟩
  constructor
  · rintro ⟨M, hM, rfl⟩
    have hsub : ∀ e ∈ M, e.1 ∈ E(Gc) := fun e heM ↦ by
      refine ⟨e.2, fun x hx ↦ ?_⟩
      exact (G.inheritedColor_eq_of_mem_inc hM heM hx).symm
    let M' : Set E(Gc) := {e | ∃ f ∈ M, e.1 = f.1}
    refine ⟨M', ?_⟩
    rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    refine ⟨⟨fun e _ x hloop ↦ (G.inducedColorGraph _).loopless.not_isLoopAt e.1 x hloop,
        fun e₁ he₁ e₂ he₂ hne x ⟨hx₁, hx₂⟩ ↦ ?_⟩, fun v ↦ ?_⟩
    · obtain ⟨f₁, hf₁M, hfe₁⟩ := he₁
      obtain ⟨f₂, hf₂M, hfe₂⟩ := he₂
      have hfEq := (Graph.isPerfectMatching_def.mp hM).1.eq_of_inc hf₁M hf₂M
        (hfe₁ ▸ hx₁.mono hle) (hfe₂ ▸ hx₂.mono hle)
      exact hne (Subtype.ext (hfe₁.trans ((congrArg Subtype.val hfEq).trans hfe₂.symm)))
    · obtain ⟨f, hfM, hfv⟩ := (Graph.isPerfectMatching_def.mp hM).2 ⟨v.1, G.mem_vertexSet v.1⟩
      refine ⟨⟨f.1, hsub f hfM⟩, ⟨f, hfM, rfl⟩, ?_⟩
      exact (hle.inc_congr (hsub f hfM)).mpr hfv
  · rintro ⟨M, hM⟩
    let M' : Set E(G.toGraph) := Set.inclusion hle.edgeSet_mono '' M
    have hM' : G.toGraph.IsPerfectMatching M' := hM.image_inclusion hspan
    refine ⟨M', hM', funext fun v ↦ ?_⟩
    obtain ⟨e, heM, hev⟩ := (Graph.isPerfectMatching_def.mp hM').2 ⟨v, G.mem_vertexSet v⟩
    rw [G.inheritedColor_eq_of_mem_inc hM' heM hev]
    rcases heM with ⟨f, _, rfl⟩
    exact f.2.2 v (by simpa using hev)

/-- `FORALL-PMVC` (`prob:mainProblem`): for every legal vertex coloring `c ∈ C`, `G` admits a
perfect matching with inherited vertex coloring `c`. -/
def BicoloredGraph.SatisfiesForallPMVC {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (C : Set (V → Fin d)) : Prop :=
  ∀ c ∈ C, G.HasPerfectMatchingWithColoring c

theorem BicoloredGraph.satisfiesForallPMVC_def {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (C : Set (V → Fin d)) :
    G.SatisfiesForallPMVC C = (∀ c ∈ C, G.HasPerfectMatchingWithColoring c) := by
  rfl

@[simp, grind =]
theorem BicoloredGraph.satisfiesForallPMVC_iff {V β : Type*} {d : ℕ}
    {G : BicoloredGraph V β d} {C : Set (V → Fin d)} :
    G.SatisfiesForallPMVC C ↔ ∀ c ∈ C, G.HasPerfectMatchingWithColoring c := by
  rfl

/-- Equivalent `G_c` characterization of `FORALL-PMVC`. -/
theorem BicoloredGraph.satisfiesForallPMVC_iff_inducedColorGraph {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (C : Set (V → Fin d)) :
    G.SatisfiesForallPMVC C ↔
      ∀ c ∈ C, ∃ M : Set E((G.inducedColorGraph c).toGraph),
        (G.inducedColorGraph c).toGraph.IsPerfectMatching M :=
  forall₂_congr fun c _ ↦ G.hasPerfectMatchingWithColoring_iff_inducedColorGraph c

/-- Monochromatic legal colorings `GHZ(|V|, d)`. -/
def ghzColorings (V : Type*) (d : ℕ) : Set (V → Fin d) :=
  {c : V → Fin d | ∃ i : Fin d, c = fun _ ↦ i}

theorem ghzColorings_def (V : Type*) (d : ℕ) :
    ghzColorings V d = {c : V → Fin d | ∃ i : Fin d, c = fun _ ↦ i} := by
  rfl

@[simp, grind =]
theorem mem_ghzColorings_iff {V : Type*} {d : ℕ} {c : V → Fin d} :
    c ∈ ghzColorings V d ↔ ∃ i : Fin d, c = fun _ ↦ i := by
  rfl

/-- Number of legal colorings in `GHZ(|V|, d)` equals `d` whenever `V` is nonempty. -/
theorem ncard_ghzColorings (V : Type*) [Nonempty V] (d : ℕ) :
    (ghzColorings V d).ncard = d := by
  have heq : ghzColorings V d = Set.range (fun i : Fin d ↦ fun _ : V ↦ i) := by
    ext c; simp [ghzColorings, eq_comm]
  rw [heq, Set.ncard_range_of_injective]
  · simp
  · intro i j hij
    obtain ⟨v⟩ := ‹Nonempty V›
    exact congrFun hij v

/-- Legal colorings `Dicke(|V|, k)` on 2 colors (`0` = red, `1` = blue): colorings with
exactly `k` vertices of color `0`. -/
noncomputable def dickeColorings (V : Type*) [Fintype V] (k : ℕ) : Set (V → Fin 2) :=
  {c : V → Fin 2 | colorCount c 0 = k}

theorem dickeColorings_def (V : Type*) [Fintype V] (k : ℕ) :
    dickeColorings V k = {c : V → Fin 2 | colorCount c 0 = k} := by
  rfl

@[simp, grind =]
theorem mem_dickeColorings_iff {V : Type*} [Fintype V] {k : ℕ} {c : V → Fin 2} :
    c ∈ dickeColorings V k ↔ colorCount c 0 = k := by
  rfl

/-- Legal colorings `W(|V|)` (`Dicke(|V|, 1)`): colorings with exactly `1` red vertex. -/
noncomputable def wColorings (V : Type*) [Fintype V] : Set (V → Fin 2) :=
  dickeColorings V 1

theorem wColorings_def (V : Type*) [Fintype V] :
    wColorings V = dickeColorings V 1 := by
  rfl

@[simp, grind =]
theorem mem_wColorings_iff {V : Type*} [Fintype V] {c : V → Fin 2} :
    c ∈ wColorings V ↔ colorCount c 0 = 1 := by
  rfl

/-- Number of legal colorings in `Dicke(|V|, k)` equals `Nat.choose (Fintype.card V) k`. -/
theorem ncard_dickeColorings (V : Type*) [Fintype V] (k : ℕ) :
    (dickeColorings V k).ncard = (Fintype.card V).choose k := by
  classical
  let f : (V → Fin 2) → Finset V := fun c ↦ Finset.univ.filter fun v ↦ c v = 0
  let g : Finset V → (V → Fin 2) := fun s v ↦ if v ∈ s then 0 else 1
  have hbij : Set.BijOn f (dickeColorings V k) {s : Finset V | s.card = k} := by
    refine ⟨fun c hc ↦ ?_, fun c₁ _ c₂ _ heq ↦ funext fun v ↦ ?_, fun s hs ↦ ⟨g s, ?_, ?_⟩⟩
    · change c ∈ dickeColorings V k at hc
      rw [mem_dickeColorings_iff, colorCount_eq_card] at hc
      change (f c).card = k
      convert hc
    · have hv : c₁ v = 0 ↔ c₂ v = 0 := by
        simpa [f, Finset.ext_iff] using congrArg (v ∈ ·) heq
      rcases Fin.exists_fin_two.mp ⟨c₁ v, rfl⟩ with h1 | h1 <;>
        rcases Fin.exists_fin_two.mp ⟨c₂ v, rfl⟩ with h2 | h2 <;>
        simp_all
    · rw [mem_dickeColorings_iff, colorCount_eq_card]
      have hcard : (Finset.univ.filter fun v ↦ g s v = 0).card = s.card := by
        congr 1; ext v; simp [g]
      change s.card = k at hs
      convert hcard.trans hs
    · ext v; simp [f, g]
  rw [Set.ncard_congr (fun c _ ↦ f c) (fun c hc ↦ hbij.mapsTo hc)
    (fun _ _ ha hb h ↦ hbij.injOn ha hb h)
    (fun s hs ↦ by obtain ⟨c, hc, rfl⟩ := hbij.surjOn hs; exact ⟨c, hc, rfl⟩)]
  have hfin : ({s : Finset V | s.card = k} : Set (Finset V)) =
      (Finset.powersetCard k (Finset.univ : Finset V) : Finset (Finset V)) := by
    ext s; simp
  rw [hfin, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ]

/-- Number of legal colorings in `W(|V|)` equals `Fintype.card V`. -/
theorem ncard_wColorings (V : Type*) [Fintype V] :
    (wColorings V).ncard = Fintype.card V := by
  rw [wColorings_def, ncard_dickeColorings, Nat.choose_one_right]

/-! ### 3. Algorithm 1: `Enum-Blossom` -/

/-- Algorithm 1: given a finite list `C` of legal colorings and
an uncolored perfect-matching decider `blossom`, checks whether `(G.inducedColorGraph c).toGraph`
has a perfect matching for every `c ∈ C`. -/
def enumBlossom {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    (C : List (V → Fin d)) (blossom : Graph V β → Bool) : Bool :=
  C.all fun c ↦ blossom (G.inducedColorGraph c).toGraph

theorem enumBlossom_def {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    (C : List (V → Fin d)) (blossom : Graph V β → Bool) :
    enumBlossom G C blossom = C.all (fun c ↦ blossom (G.inducedColorGraph c).toGraph) := by
  rfl

/-- Soundness and completeness of `enumBlossom` relative to any correct perfect-matching decider
`blossom` on loopless graphs. -/
theorem enumBlossom_eq_true_iff {V β : Type*} {d : ℕ} (G : BicoloredGraph V β d)
    (C : List (V → Fin d)) (blossom : Graph V β → Bool)
    (hblossom : ∀ H : Graph V β, H.Loopless →
      (blossom H = true ↔ ∃ M : Set E(H), H.IsPerfectMatching M)) :
    enumBlossom G C blossom = true ↔ G.SatisfiesForallPMVC {c | c ∈ C} := by
  rw [enumBlossom_def, List.all_eq_true, G.satisfiesForallPMVC_iff_inducedColorGraph]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · exact (hblossom _ (G.inducedColorGraph c).loopless).mp (h c hc)
  · exact (hblossom _ (G.inducedColorGraph c).loopless).mpr (h c hc)

/-- Noncomputable reference instantiation of `enumBlossom` using classical decidability. -/
noncomputable def enumBlossomDecidable {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (C : List (V → Fin d)) : Bool :=
  let _ := Classical.propDecidable
  enumBlossom G C fun H ↦ decide (∃ M : Set E(H), H.IsPerfectMatching M)

theorem enumBlossomDecidable_eq_true_iff {V β : Type*} {d : ℕ}
    (G : BicoloredGraph V β d) (C : List (V → Fin d)) :
    enumBlossomDecidable G C = true ↔ G.SatisfiesForallPMVC {c | c ∈ C} := by
  unfold enumBlossomDecidable
  exact enumBlossom_eq_true_iff G C _ fun H _ ↦ by
    simp only [decide_eq_true_eq]

/-! ### 4. Complete Bicolored Graphs and Paper Examples (Figures 1 and 2) -/

/-- Complete bicolored graph on vertex type `V` with `d` colors: every loopless unordered pair
`s((u, a), (v, b))` (`u ≠ v`) is an edge. -/
noncomputable def completeBicoloredGraph (V : Type*) (d : ℕ) :
    BicoloredGraph V (Sym2 (V × Fin d)) d :=
  BicoloredGraph.ofSym2Edges V d {e | ∃ u v : V, ∃ a b : Fin d, u ≠ v ∧ e = s((u, a), (v, b))}
    fun p q ⟨u, v, a, b, huv, heq⟩ hpq ↦ by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact huv ((congrArg Prod.fst h1).symm.trans (hpq ▸ congrArg Prod.fst h2))
      · exact huv ((congrArg Prod.fst h2).symm.trans (hpq.symm ▸ congrArg Prod.fst h1))

private lemma exists_pair_partition_of_even {V : Type*} :
    ∀ (s : Finset V), Even s.card →
      ∃ M : Finset (Sym2 V),
        (∀ e ∈ M, ¬ e.IsDiag) ∧
        (∀ x ∈ s, ∃! e ∈ M, x ∈ e) ∧
        (∀ e ∈ M, ∀ x ∈ e, x ∈ s) := by
  intro s hs
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    rcases m with _ | m
    · rw [Finset.card_eq_zero.mp hn]
      exact ⟨∅, by simp, by simp, by simp⟩
    · have hs' : Even (m + 1) := hn ▸ hs
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [hn]; omega)
      obtain ⟨x, hx⟩ := hne
      have hne2 : (s.erase x).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hcard := Finset.card_erase_of_mem hx
        have hodd : m + 1 ≠ 1 := by
          intro h1; rw [h1] at hs'; exact absurd hs' (by decide)
        omega
      obtain ⟨y, hy⟩ := hne2
      have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
      have hys : y ∈ s := (Finset.mem_erase.mp hy).2
      let s' := (s.erase x).erase y
      have hs'card : s'.card + 2 = s.card := by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
        have hge : 2 ≤ s.card := by
          rw [hn]
          by_contra hlt
          have h1 : m = 0 := by omega
          rw [h1] at hs'; exact absurd hs' (by decide)
        omega
      have hs'even : Even s'.card := by
        obtain ⟨k, hk⟩ := hs
        have hlt : 2 ≤ s.card := by omega
        refine ⟨k - 1, ?_⟩
        omega
      obtain ⟨M', hMdiag, hMuniq, hMsub⟩ := ih s'.card (by omega) s' hs'even rfl
      have hxyM' : s(x, y) ∉ M' := fun hmem ↦
        (Finset.mem_erase.mp (hMsub _ hmem x (Sym2.mem_mk_left _ _))).2 |>
          fun h ↦ (Finset.mem_erase.mp h).1 rfl
      refine ⟨insert s(x, y) M', fun e he ↦ ?_, fun z hz ↦ ?_, fun e he z hz ↦ ?_⟩
      · rcases Finset.mem_insert.mp he with rfl | heM'
        · simpa [Sym2.mk_isDiag_iff] using hxy.symm
        · exact hMdiag e heM'
      · by_cases hzx : z = x
        · subst hzx
          refine ⟨s(z, y), ⟨Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩, fun e he ↦ ?_⟩
          rcases Finset.mem_insert.mp he.1 with rfl | heM'
          · rfl
          · exact False.elim ((Finset.mem_erase.mp
              (Finset.mem_erase.mp (hMsub e heM' z he.2)).2).1 rfl)
        · by_cases hzy : z = y
          · subst hzy
            refine ⟨s(x, z), ⟨Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩,
              fun e he ↦ ?_⟩
            rcases Finset.mem_insert.mp he.1 with rfl | heM'
            · rfl
            · exact False.elim ((Finset.mem_erase.mp (hMsub e heM' z he.2)).1 rfl)
          · have hzs' : z ∈ s' := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
            obtain ⟨e, ⟨heM', hze⟩, huniq⟩ := hMuniq z hzs'
            refine ⟨e, ⟨Finset.mem_insert_of_mem heM', hze⟩, fun f ⟨hfM, hzf⟩ ↦ ?_⟩
            rcases Finset.mem_insert.mp hfM with rfl | hfM'
            · rcases Sym2.mem_iff.mp hzf with rfl | rfl <;> contradiction
            · exact huniq f ⟨hfM', hzf⟩
      · rcases Finset.mem_insert.mp he with rfl | heM'
        · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ (hMsub e heM' z hz))

/-- A finite complete bicolored graph on an even number of vertices trivially satisfies
`FORALL-PMVC` for any legal coloring set `C` (when `1 ≤ d`). -/
theorem completeBicoloredGraph_satisfiesForallPMVC {V : Type*} [Fintype V] {d : ℕ}
    (heven : Even (Fintype.card V)) (C : Set (V → Fin d)) :
    (completeBicoloredGraph V d).SatisfiesForallPMVC C := by
  intro c _
  rw [BicoloredGraph.hasPerfectMatchingWithColoring_iff_inducedColorGraph]
  obtain ⟨M₀, hMdiag, hMuniq, _⟩ := exists_pair_partition_of_even (Finset.univ : Finset V) heven
  let Gc := (completeBicoloredGraph V d).inducedColorGraph c
  let toEdge : Sym2 V → Sym2 (V × Fin d) :=
    Sym2.map fun x ↦ (x, c x)
  have hmem : ∀ p ∈ M₀, toEdge p ∈ E(Gc.toGraph) := fun p hp ↦ by
    induction p using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hMdiag _ hp
      refine ⟨⟨u, v, c u, c v, huv, rfl⟩, fun x hx ↦ ?_⟩
      rcases hx with ⟨y, _, a, b, heq⟩
      have hsym : s((u, c u), (v, c v)) = s((x, a), (y, b)) := heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hxu : x = u := (congrArg Prod.fst h1).symm
        rw [hxu]
        dsimp only [toEdge, Sym2.map_mk]
        simp [completeBicoloredGraph, huv]
      · have hxv : x = v := (congrArg Prod.fst h2).symm
        rw [hxv]
        dsimp only [toEdge, Sym2.map_mk]
        simp [completeBicoloredGraph, huv]
  let M : Set E(Gc.toGraph) := {e | ∃ p ∈ M₀, e.1 = toEdge p}
  refine ⟨M, ?_⟩
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨fun e _ x hloop ↦ Gc.loopless.not_isLoopAt e.1 x hloop,
      fun e₁ he₁ e₂ he₂ hne x ⟨hx₁, hx₂⟩ ↦ ?_⟩, fun v ↦ ?_⟩
  · obtain ⟨p₁, hp₁, hpe₁⟩ := he₁
    obtain ⟨p₂, hp₂, hpe₂⟩ := he₂
    have hxp₁ : x ∈ p₁ := by
      induction p₁ using Sym2.ind with
      | _ u v =>
        obtain ⟨y, hy⟩ := hx₁
        rw [BicoloredGraph.inducedColorGraph_isLink_iff] at hy
        have heq := hy.1.2
        rw [hpe₁] at heq
        obtain ⟨a, b, hab⟩ := heq
        change s((u, c u), (v, c v)) = s((x, a), (y, b)) at hab
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hux : u = x := congrArg Prod.fst h1
          exact hux ▸ Sym2.mem_mk_left u v
        · have hvx : v = x := congrArg Prod.fst h2
          exact hvx ▸ Sym2.mem_mk_right u v
    have hxp₂ : x ∈ p₂ := by
      induction p₂ using Sym2.ind with
      | _ u v =>
        obtain ⟨y, hy⟩ := hx₂
        rw [BicoloredGraph.inducedColorGraph_isLink_iff] at hy
        have heq := hy.1.2
        rw [hpe₂] at heq
        obtain ⟨a, b, hab⟩ := heq
        change s((u, c u), (v, c v)) = s((x, a), (y, b)) at hab
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hux : u = x := congrArg Prod.fst h1
          exact hux ▸ Sym2.mem_mk_left u v
        · have hvx : v = x := congrArg Prod.fst h2
          exact hvx ▸ Sym2.mem_mk_right u v
    obtain ⟨p₀, _, huniq⟩ := hMuniq x (Finset.mem_univ x)
    have hp12 : p₁ = p₂ := (huniq p₁ ⟨hp₁, hxp₁⟩).trans (huniq p₂ ⟨hp₂, hxp₂⟩).symm
    exact hne (Subtype.ext (hpe₁.trans (congrArg toEdge hp12 |>.trans hpe₂.symm)))
  · obtain ⟨p, ⟨hpM, hvp⟩, _⟩ := hMuniq v.1 (Finset.mem_univ v.1)
    refine ⟨⟨toEdge p, hmem p hpM⟩, ⟨p, hpM, rfl⟩, ?_⟩
    induction p using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hMdiag _ hpM
      rcases Sym2.mem_iff.mp hvp with hvx | hvy
      · refine ⟨y, ?_⟩
        rw [BicoloredGraph.inducedColorGraph_isLink_iff]
        have hvx' : v.1 = x := hvx
        rw [hvx']
        refine ⟨⟨⟨x, y, c x, c y, hxy, rfl⟩, c x, c y, rfl⟩, ?_, ?_⟩ <;>
          (dsimp only [toEdge, Sym2.map_mk]; simp [completeBicoloredGraph, hxy])
      · refine ⟨x, ?_⟩
        rw [BicoloredGraph.inducedColorGraph_isLink_iff]
        have hvy' : v.1 = y := hvy
        rw [hvy']
        refine ⟨⟨⟨x, y, c x, c y, hxy, rfl⟩, c y, c x, Sym2.eq_swap⟩, ?_, ?_⟩ <;>
          (dsimp only [toEdge, Sym2.map_mk]; simp [completeBicoloredGraph, hxy])

/-- Figure 1: the 4-vertex bicolored multigraph with 3 colors (`0` = green,
`1` = red, `2` = blue) and two parallel edges between `v₃` and `v₄` (index `2` and `3`). -/
noncomputable def fig1Graph : BicoloredGraph (Fin 4) (Sym2 (Fin 4 × Fin 3)) 3 :=
  let E : Set (Sym2 (Fin 4 × Fin 3)) :=
    { s((0, 0), (1, 0)),
      s((0, 2), (2, 1)),
      s((0, 2), (3, 0)),
      s((1, 1), (2, 1)),
      s((1, 1), (3, 0)),
      s((2, 1), (3, 1)),
      s((2, 1), (3, 2)) }
  BicoloredGraph.ofSym2Edges (Fin 4) 3 E fun p q hpq hp ↦ by
    simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hpq
    rcases hpq with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
      (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
      (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      have := congrArg Prod.fst h1 <;> have := congrArg Prod.fst h2 <;> simp_all

private lemma fig1_mk_pm_of_pair (u₁ v₁ u₂ v₂ : Fin 4) (a₁ b₁ a₂ b₂ : Fin 3)
    (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hE₁ : s((u₁, a₁), (v₁, b₁)) ∈ E(fig1Graph.toGraph))
    (hE₂ : s((u₂, a₂), (v₂, b₂)) ∈ E(fig1Graph.toGraph))
    (c : Fin 4 → Fin 3)
    (hc₁ : c u₁ = a₁ ∧ c v₁ = b₁) (hc₂ : c u₂ = a₂ ∧ c v₂ = b₂)
    (hdisj : u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂)
    (hcov : ∀ v : Fin 4, v = u₁ ∨ v = v₁ ∨ v = u₂ ∨ v = v₂) :
    fig1Graph.HasPerfectMatchingWithColoring c := by
  let e₁ : Sym2 (Fin 4 × Fin 3) := s((u₁, a₁), (v₁, b₁))
  let e₂ : Sym2 (Fin 4 × Fin 3) := s((u₂, a₂), (v₂, b₂))
  have mk_mem (u v : Fin 4) (a b : Fin 3) (huv : u ≠ v)
      (hE : s((u, a), (v, b)) ∈ E(fig1Graph.toGraph)) (hu : c u = a) (hv : c v = b) :
      s((u, a), (v, b)) ∈ E((fig1Graph.inducedColorGraph c).toGraph) := by
    refine ⟨hE, fun x hx ↦ ?_⟩
    obtain ⟨y, _, a', b', heq⟩ := hx
    change s((u, a), (v, b)) = s((x, a'), (y, b')) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hxu : x = u := (congrArg Prod.fst h1).symm
      rw [hxu]
      simp [fig1Graph, sym2EndpointColor_mk_left huv, hu]
    · have hxv : x = v := (congrArg Prod.fst h2).symm
      rw [hxv]
      simp [fig1Graph, sym2EndpointColor_mk_right huv, hv]
  have he₁ : e₁ ∈ E((fig1Graph.inducedColorGraph c).toGraph) :=
    mk_mem u₁ v₁ a₁ b₁ huv₁ hE₁ hc₁.1 hc₁.2
  have he₂ : e₂ ∈ E((fig1Graph.inducedColorGraph c).toGraph) :=
    mk_mem u₂ v₂ a₂ b₂ huv₂ hE₂ hc₂.1 hc₂.2
  have mk_link (u v : Fin 4) (a b : Fin 3) (huv : u ≠ v)
      (hE : s((u, a), (v, b)) ∈ E(fig1Graph.toGraph)) (hu : c u = a) (hv : c v = b) :
      (fig1Graph.inducedColorGraph c).toGraph.IsLink s((u, a), (v, b)) u v := by
    rw [BicoloredGraph.inducedColorGraph_isLink_iff]
    refine ⟨⟨hE, a, b, rfl⟩, ?_, ?_⟩ <;>
      simp [fig1Graph, sym2EndpointColor_mk_left huv, sym2EndpointColor_mk_right huv, hu, hv]
  have hninc (u v x : Fin 4) (a b : Fin 3) (hxu : x ≠ u) (hxv : x ≠ v) :
      ¬ (fig1Graph.inducedColorGraph c).toGraph.Inc s((u, a), (v, b)) x := by
    rintro ⟨y, hy⟩
    rw [BicoloredGraph.inducedColorGraph_isLink_iff] at hy
    rcases hy.1.2 with ⟨a', b', heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hxu (congrArg Prod.fst h1).symm
    · exact hxv (congrArg Prod.fst h2).symm
  rw [BicoloredGraph.hasPerfectMatchingWithColoring_iff_inducedColorGraph]
  let M : Set E((fig1Graph.inducedColorGraph c).toGraph) := {⟨e₁, he₁⟩, ⟨e₂, he₂⟩}
  refine ⟨M, ?_⟩
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨fun e _ x hl ↦ (fig1Graph.inducedColorGraph c).loopless.not_isLoopAt e.1 x hl,
      fun f₁ hf₁ f₂ hf₂ hne x ⟨hx₁, hx₂⟩ ↦ ?_⟩, fun v ↦ ?_⟩
  · rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact hninc u₁ v₁ x a₁ b₁
        (fun h ↦ absurd (h ▸ hx₂) (hninc u₂ v₂ u₁ a₂ b₂ hdisj.1 hdisj.2.1))
        (fun h ↦ absurd (h ▸ hx₂) (hninc u₂ v₂ v₁ a₂ b₂ hdisj.2.2.1 hdisj.2.2.2)) hx₁
    · exact hninc u₂ v₂ x a₂ b₂
        (fun h ↦ absurd (h ▸ hx₂) (hninc u₁ v₁ u₂ a₁ b₁ hdisj.1.symm hdisj.2.2.1.symm))
        (fun h ↦ absurd (h ▸ hx₂) (hninc u₁ v₁ v₂ a₁ b₁ hdisj.2.1.symm hdisj.2.2.2.symm)) hx₁
    · exact (hne rfl).elim
  · rcases hcov v.1 with hv | hv | hv | hv
    · exact ⟨⟨e₁, he₁⟩, Set.mem_insert _ _,
        hv ▸ ⟨v₁, mk_link u₁ v₁ a₁ b₁ huv₁ hE₁ hc₁.1 hc₁.2⟩⟩
    · exact ⟨⟨e₁, he₁⟩, Set.mem_insert _ _,
        hv ▸ ⟨u₁, (mk_link u₁ v₁ a₁ b₁ huv₁ hE₁ hc₁.1 hc₁.2).symm⟩⟩
    · exact ⟨⟨e₂, he₂⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _),
        hv ▸ ⟨v₂, mk_link u₂ v₂ a₂ b₂ huv₂ hE₂ hc₂.1 hc₂.2⟩⟩
    · exact ⟨⟨e₂, he₂⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _),
        hv ▸ ⟨u₂, (mk_link u₂ v₂ a₂ b₂ huv₂ hE₂ hc₂.1 hc₂.2).symm⟩⟩

/-- Figure 1 witness: `fig1Graph` realizes the three distinct inherited vertex colorings
`[0, 0, 1, 1]`, `[2, 1, 1, 0]`, and `[0, 0, 1, 2]` shown on the right of Figure 1. -/
theorem fig1Graph_realizes_figure_colorings :
    fig1Graph.HasPerfectMatchingWithColoring (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1) ∧
    fig1Graph.HasPerfectMatchingWithColoring (fun | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 0) ∧
    fig1Graph.HasPerfectMatchingWithColoring (fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2) := by
  refine ⟨fig1_mk_pm_of_pair 0 1 2 3 0 0 1 1
      (by decide) (by decide) (by simp [fig1Graph]) (by simp [fig1Graph])
      _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (fun v ↦ by fin_cases v <;> decide),
    fig1_mk_pm_of_pair 0 3 1 2 2 0 1 1
      (by decide) (by decide) (by simp [fig1Graph]) (by simp [fig1Graph])
      _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (fun v ↦ by fin_cases v <;> decide),
    fig1_mk_pm_of_pair 0 1 2 3 0 0 1 2
      (by decide) (by decide) (by simp [fig1Graph]) (by simp [fig1Graph])
      _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (fun v ↦ by fin_cases v <;> decide)⟩

/-- Figure 1 also exhibits a second distinct perfect matching `{v₁v₃, v₂v₄}` realizing the same
inherited vertex coloring `[2, 1, 1, 0]`. -/
theorem fig1Graph_second_matching_2110 :
    fig1Graph.HasPerfectMatchingWithColoring (fun | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 0) :=
  fig1_mk_pm_of_pair 0 2 1 3 2 1 1 0
    (by decide) (by decide) (by simp [fig1Graph]) (by simp [fig1Graph])
    _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (fun v ↦ by fin_cases v <;> decide)

/-- Figure 2 (left): the 6-cycle `GHZ(6, 2)` graph with alternating
monochromatic red (`0`) and blue (`1`) edges. -/
noncomputable def ghzC6Graph : BicoloredGraph (Fin 6) (Sym2 (Fin 6 × Fin 2)) 2 :=
  let E : Set (Sym2 (Fin 6 × Fin 2)) :=
    { s((0, 0), (1, 0)), s((1, 1), (2, 1)), s((2, 0), (3, 0)),
      s((3, 1), (4, 1)), s((4, 0), (5, 0)), s((5, 1), (0, 1)) }
  BicoloredGraph.ofSym2Edges (Fin 6) 2 E fun p q hpq hp ↦ by
    simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hpq
    rcases hpq with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
      (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
      (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      have := congrArg Prod.fst h1 <;> have := congrArg Prod.fst h2 <;> simp_all

/-- Figure 2 (left) witness: `ghzC6Graph` satisfies `FORALL-PMVC` for `GHZ(6, 2)`. -/
theorem ghzC6Graph_satisfies_ghz :
    ghzC6Graph.SatisfiesForallPMVC (ghzColorings (Fin 6) 2) := by
  rintro c ⟨i, rfl⟩
  rw [BicoloredGraph.hasPerfectMatchingWithColoring_iff_inducedColorGraph]
  let Gc := (ghzC6Graph.inducedColorGraph (fun _ ↦ i)).toGraph
  have mk_mem (u v : Fin 6) (huv : u ≠ v) (a : Fin 2)
      (hE : s((u, a), (v, a)) ∈ E(ghzC6Graph.toGraph)) (ha : a = i) :
      s((u, a), (v, a)) ∈ E(Gc) := by
    refine ⟨hE, fun x hx ↦ ?_⟩
    obtain ⟨y, _, a', b', heq⟩ := hx
    change s((u, a), (v, a)) = s((x, a'), (y, b')) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hxu : x = u := (congrArg Prod.fst h1).symm
      rw [hxu]
      simp [ghzC6Graph, sym2EndpointColor_mk_left, huv, ha]
    · have hxv : x = v := (congrArg Prod.fst h2).symm
      rw [hxv]
      simp [ghzC6Graph, sym2EndpointColor_mk_right, huv, ha]
  have mk_incL (u v : Fin 6) (huv : u ≠ v) (a : Fin 2)
      (hE : s((u, a), (v, a)) ∈ E(ghzC6Graph.toGraph)) (ha : a = i) :
      Gc.Inc s((u, a), (v, a)) u :=
    ⟨v, (ghzC6Graph.inducedColorGraph_isLink_iff (fun _ ↦ i)).mpr
      ⟨⟨hE, a, a, rfl⟩,
        by simp [ghzC6Graph, sym2EndpointColor_mk_left, huv, ha],
        by simp [ghzC6Graph, sym2EndpointColor_mk_right, huv, ha]⟩⟩
  have mk_incR (u v : Fin 6) (huv : u ≠ v) (a : Fin 2)
      (hE : s((u, a), (v, a)) ∈ E(ghzC6Graph.toGraph)) (ha : a = i) :
      Gc.Inc s((u, a), (v, a)) v :=
    (mk_incL v u huv.symm a (by simpa [Sym2.eq_swap] using hE) ha) |> fun h ↦ by
      simpa [Sym2.eq_swap] using h
  have mk_ninc (u v x : Fin 6) (a : Fin 2) (hxu : x ≠ u) (hxv : x ≠ v) :
      ¬ Gc.Inc s((u, a), (v, a)) x := by
    rintro ⟨y, hy⟩
    rcases ((ghzC6Graph.inducedColorGraph_isLink_iff _).mp hy).1.2 with ⟨_, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hxu (congrArg Prod.fst h1).symm
    · exact hxv (congrArg Prod.fst h2).symm
  have mk_match (e₁ e₂ e₃ : Sym2 (Fin 6 × Fin 2))
      (he₁ : e₁ ∈ E(Gc)) (he₂ : e₂ ∈ E(Gc)) (he₃ : e₃ ∈ E(Gc))
      (hinc : ∀ v : Fin 6,
        (Gc.Inc e₁ v ∧ ¬ Gc.Inc e₂ v ∧ ¬ Gc.Inc e₃ v) ∨
        (Gc.Inc e₂ v ∧ ¬ Gc.Inc e₁ v ∧ ¬ Gc.Inc e₃ v) ∨
        (Gc.Inc e₃ v ∧ ¬ Gc.Inc e₁ v ∧ ¬ Gc.Inc e₂ v)) :
      ∃ M : Set E(Gc), Gc.IsPerfectMatching M := by
    let M : Set E(Gc) := {⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩}
    refine ⟨M, ?_⟩
    rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    refine ⟨⟨fun e _ x hl ↦ (ghzC6Graph.inducedColorGraph _).loopless.not_isLoopAt e.1 x hl,
        fun f₁ hf₁ f₂ hf₂ hne x ⟨hx₁, hx₂⟩ ↦ ?_⟩, fun v ↦ ?_⟩
    · rcases hf₁ with rfl | rfl | rfl <;> rcases hf₂ with rfl | rfl | rfl
      all_goals
        first
        | exact (hne rfl).elim
        | (rcases hinc x with ⟨_, hnot1, hnot2⟩ | ⟨_, hnot1, hnot2⟩ | ⟨_, hnot1, hnot2⟩ <;>
            first | exact absurd hx₁ hnot1 | exact absurd hx₁ hnot2 |
              exact absurd hx₂ hnot1 | exact absurd hx₂ hnot2)
    · rcases hinc v.1 with ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩
      · exact ⟨⟨e₁, he₁⟩, Set.mem_insert _ _, hv⟩
      · exact ⟨⟨e₂, he₂⟩, Set.mem_insert_of_mem _ (Set.mem_insert _ _), hv⟩
      · exact ⟨⟨e₃, he₃⟩, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
          hv⟩
  fin_cases i
  · refine mk_match s((0, 0), (1, 0)) s((2, 0), (3, 0)) s((4, 0), (5, 0))
      (mk_mem 0 1 (by decide) 0 (by simp [ghzC6Graph]) rfl)
      (mk_mem 2 3 (by decide) 0 (by simp [ghzC6Graph]) rfl)
      (mk_mem 4 5 (by decide) 0 (by simp [ghzC6Graph]) rfl) fun v ↦ ?_
    fin_cases v
    · exact .inl ⟨mk_incL 0 1 (by decide) 0 (by simp [ghzC6Graph]) rfl,
        mk_ninc 2 3 0 0 (by decide) (by decide), mk_ninc 4 5 0 0 (by decide) (by decide)⟩
    · exact .inl ⟨mk_incR 0 1 (by decide) 0 (by simp [ghzC6Graph]) rfl,
        mk_ninc 2 3 1 0 (by decide) (by decide), mk_ninc 4 5 1 0 (by decide) (by decide)⟩
    · exact .inr <| .inl ⟨mk_incL 2 3 (by decide) 0 (by simp [ghzC6Graph]) rfl,
        mk_ninc 0 1 2 0 (by decide) (by decide), mk_ninc 4 5 2 0 (by decide) (by decide)⟩
    · exact .inr <| .inl ⟨mk_incR 2 3 (by decide) 0 (by simp [ghzC6Graph]) rfl,
        mk_ninc 0 1 3 0 (by decide) (by decide), mk_ninc 4 5 3 0 (by decide) (by decide)⟩
    · exact .inr <| .inr ⟨mk_incL 4 5 (by decide) 0 (by simp [ghzC6Graph]) rfl,
        mk_ninc 0 1 4 0 (by decide) (by decide), mk_ninc 2 3 4 0 (by decide) (by decide)⟩
    · exact .inr <| .inr ⟨mk_incR 4 5 (by decide) 0 (by simp [ghzC6Graph]) rfl,
        mk_ninc 0 1 5 0 (by decide) (by decide), mk_ninc 2 3 5 0 (by decide) (by decide)⟩
  · refine mk_match s((1, 1), (2, 1)) s((3, 1), (4, 1)) s((5, 1), (0, 1))
      (mk_mem 1 2 (by decide) 1 (by simp [ghzC6Graph]) rfl)
      (mk_mem 3 4 (by decide) 1 (by simp [ghzC6Graph]) rfl)
      (mk_mem 5 0 (by decide) 1 (by simp [ghzC6Graph]) rfl) fun v ↦ ?_
    fin_cases v
    · exact .inr <| .inr ⟨mk_incR 5 0 (by decide) 1 (by simp [ghzC6Graph]) rfl,
        mk_ninc 1 2 0 1 (by decide) (by decide), mk_ninc 3 4 0 1 (by decide) (by decide)⟩
    · exact .inl ⟨mk_incL 1 2 (by decide) 1 (by simp [ghzC6Graph]) rfl,
        mk_ninc 3 4 1 1 (by decide) (by decide), mk_ninc 5 0 1 1 (by decide) (by decide)⟩
    · exact .inl ⟨mk_incR 1 2 (by decide) 1 (by simp [ghzC6Graph]) rfl,
        mk_ninc 3 4 2 1 (by decide) (by decide), mk_ninc 5 0 2 1 (by decide) (by decide)⟩
    · exact .inr <| .inl ⟨mk_incL 3 4 (by decide) 1 (by simp [ghzC6Graph]) rfl,
        mk_ninc 1 2 3 1 (by decide) (by decide), mk_ninc 5 0 3 1 (by decide) (by decide)⟩
    · exact .inr <| .inl ⟨mk_incR 3 4 (by decide) 1 (by simp [ghzC6Graph]) rfl,
        mk_ninc 1 2 4 1 (by decide) (by decide), mk_ninc 5 0 4 1 (by decide) (by decide)⟩
    · exact .inr <| .inr ⟨mk_incL 5 0 (by decide) 1 (by simp [ghzC6Graph]) rfl,
        mk_ninc 1 2 5 1 (by decide) (by decide), mk_ninc 3 4 5 1 (by decide) (by decide)⟩

end Papers.arxiv_2301_09833
