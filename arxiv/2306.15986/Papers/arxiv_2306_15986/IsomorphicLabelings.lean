module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, "Some new results concerning the valences
of (super) edge-magic graphs", arXiv:2306.15986 (v1), https://arxiv.org/abs/2306.15986v1. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Intervals
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Isomorphic Edge-Magic Labelings and Bordered Adjacency Matrices

Formalization under standard Lean axioms of isomorphic edge-magic and super edge-magic labelings
via sorted vertex-label sequences and bordered `{0, 1}` adjacency matrices $A(G_f)$, together with
their graph-automorphism characterizations, valence invariance, and the concrete $C_4 \sqcup K_1$
example of Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, *Some new results concerning the
valences of (super) edge-magic graphs* (`arXiv:2306.15986v1`).

All definitions and theorems are formulated universe-polymorphically on canonical Mathlib
`SimpleGraph V` and `Matrix` carriers with `[Fintype V]` and no extra decidability typeclasses on
public signatures.

## Main declarations

- **Sorted vertex-label sequences and bordered adjacency matrices**:
  `Papers.arxiv_2306_15986.vertexLabelFinset`,
  `Papers.arxiv_2306_15986.sortedVertexLabels`,
  `Papers.arxiv_2306_15986.sortedVertexLabels_apply_of_isSuperEdgeMagicLabeling`,
  `Papers.arxiv_2306_15986.sortedAdjacencyMatrix`, and
  `Papers.arxiv_2306_15986.borderedAdjacencyMatrix`.
- **Isomorphic labelings, automorphism characterizations, and valence invariance**:
  `Papers.arxiv_2306_15986.AreIsomorphicLabelings`,
  `Papers.arxiv_2306_15986.areIsomorphicLabelings_equiv`,
  `Papers.arxiv_2306_15986.isomorphicLabelingsSetoid`,
  `Papers.arxiv_2306_15986.areIsomorphicLabelings_iff_of_isSuperEdgeMagicLabeling`,
  `Papers.arxiv_2306_15986.valence_eq_of_areIsomorphicLabelings`,
  `Papers.arxiv_2306_15986.areIsomorphicLabelings_iff_exists_iso`, and
  `Papers.arxiv_2306_15986.areIsomorphicLabelings_iff_exists_vertex_iso_of_isSuperEdgeMagic`.
- **Concrete $C_4 \sqcup K_1$ bordered-matrix example**:
  `Papers.arxiv_2306_15986.cycleFourUnionOne` and
  `Papers.arxiv_2306_15986.cycleFourUnionOne_isomorphic_example`.

## Source correspondence

Corresponds to Section 3 (lines 424–470, Figures 4–5) of
`valence_6_28_2023-arxiv.tex` (`arXiv:2306.15986v1`):
- Definition of $G_f$, bordered adjacency matrix $A(G_f)$, and isomorphic labelings $f \cong g$
  (lines 428–432).
- Explicit $C_4 \cup K_1$ example exhibiting distinct isomorphic edge-magic labelings $f \cong g$
  of valence $12$ and their non-isomorphic complement $\overline{f}$ of valence $18$ with explicit
  $5 \times 5$ bordered adjacency matrices (lines 433–470, Figures 4–5).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15986

open SimpleGraph

/-! ### 1. Sorted Vertex-Label Sequences and Bordered Adjacency Matrices -/

section Definitions

variable {V : Type*} {G : SimpleGraph V}

/-- The finite set $f(V) \subset \mathbb{N}$ of vertex labels assigned by a total labeling
`f : V ⊕ G.edgeSet → ℕ`. -/
@[nolint defsWithUnderscore]
def vertexLabelFinset (G : SimpleGraph V) [Fintype V] (f : V ⊕ G.edgeSet → ℕ) : Finset ℕ :=
  Finset.univ.image (f ∘ .inl)

lemma vertexLabelFinset_def (G : SimpleGraph V) [Fintype V] (f : V ⊕ G.edgeSet → ℕ) :
    vertexLabelFinset G f = Finset.univ.image (f ∘ .inl) := by rfl

@[simp, grind =]
lemma mem_vertexLabelFinset_iff [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {a : ℕ} :
    a ∈ vertexLabelFinset G f ↔ ∃ u : V, f (.inl u) = a := by
  rw [vertexLabelFinset_def, Finset.mem_image]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_univ u, hu⟩⟩

lemma card_vertexLabelFinset_of_injective [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    (hinj : Function.Injective (f ∘ .inl)) :
    (vertexLabelFinset G f).card = Fintype.card V := by
  rw [vertexLabelFinset_def, Finset.card_image_of_injective _ hinj, Finset.card_univ]

lemma card_vertexLabelFinset_of_isEdgeMagicLabeling [Fintype V] {f : V ⊕ G.edgeSet → ℕ} {k : ℕ}
    (hf : G.IsEdgeMagicLabeling f k) :
    (vertexLabelFinset G f).card = Fintype.card V :=
  card_vertexLabelFinset_of_injective (hf.injective.comp Sum.inl_injective)

lemma vertexLabelFinset_eq_Icc_of_isSuperEdgeMagicLabeling [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsSuperEdgeMagicLabeling f k) :
    vertexLabelFinset G f = Finset.Icc 1 (Fintype.card V) := by
  ext a
  simp only [mem_vertexLabelFinset_iff, Finset.mem_Icc]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨hf.one_le_vertex u, hf.vertex_le_card u⟩, fun ha ↦ ?_⟩
  obtain ⟨u, _, hu⟩ := hf.bijOn_vertex.2.2 ha
  exact ⟨u, hu⟩

/-- The **sorted vertex-label sequence** $\ell_f : \mathrm{Fin}\,|V| \to \mathbb{N}$ of a total
labeling `f : V ⊕ G.edgeSet → ℕ`, enumerating `vertexLabelFinset G f` in strictly increasing order
whenever `f ∘ .inl` is injective (and `0` otherwise). -/
@[nolint defsWithUnderscore]
noncomputable def sortedVertexLabels (G : SimpleGraph V) [Fintype V]
    (f : V ⊕ G.edgeSet → ℕ) : Fin (Fintype.card V) → ℕ :=
  fun i ↦
    if h : (vertexLabelFinset G f).card = Fintype.card V then
      (vertexLabelFinset G f).orderEmbOfFin h i
    else 0

lemma sortedVertexLabels_def (G : SimpleGraph V) [Fintype V] (f : V ⊕ G.edgeSet → ℕ) :
    sortedVertexLabels G f = fun i ↦
      if h : (vertexLabelFinset G f).card = Fintype.card V then
        (vertexLabelFinset G f).orderEmbOfFin h i
      else 0 := by rfl

@[simp, grind =]
lemma sortedVertexLabels_apply [Fintype V] (f : V ⊕ G.edgeSet → ℕ)
    (i : Fin (Fintype.card V)) :
    sortedVertexLabels G f i =
      if h : (vertexLabelFinset G f).card = Fintype.card V then
        (vertexLabelFinset G f).orderEmbOfFin h i
      else 0 := by rfl

lemma sortedVertexLabels_of_card_eq [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    (h : (vertexLabelFinset G f).card = Fintype.card V) (i : Fin (Fintype.card V)) :
    sortedVertexLabels G f i = (vertexLabelFinset G f).orderEmbOfFin h i := by
  simp only [sortedVertexLabels_apply, h, ↓reduceDIte]

lemma sortedVertexLabels_strictMono_of_injective [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    (hinj : Function.Injective (f ∘ .inl)) :
    StrictMono (sortedVertexLabels G f) := by
  have h := card_vertexLabelFinset_of_injective (G := G) hinj
  rw [show sortedVertexLabels G f = (vertexLabelFinset G f).orderEmbOfFin h from
    funext (sortedVertexLabels_of_card_eq h)]
  exact ((vertexLabelFinset G f).orderEmbOfFin h).strictMono

lemma sortedVertexLabels_mem_of_injective [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    (hinj : Function.Injective (f ∘ .inl)) (i : Fin (Fintype.card V)) :
    sortedVertexLabels G f i ∈ vertexLabelFinset G f := by
  rw [sortedVertexLabels_of_card_eq (card_vertexLabelFinset_of_injective hinj)]
  exact Finset.orderEmbOfFin_mem _ _ i

lemma range_sortedVertexLabels_of_injective [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    (hinj : Function.Injective (f ∘ .inl)) :
    Set.range (sortedVertexLabels G f) = (vertexLabelFinset G f : Set ℕ) := by
  have h := card_vertexLabelFinset_of_injective (G := G) hinj
  rw [show sortedVertexLabels G f = (vertexLabelFinset G f).orderEmbOfFin h from
    funext (sortedVertexLabels_of_card_eq h), Finset.range_orderEmbOfFin]

lemma sortedVertexLabels_eq_iff_vertexLabelFinset_eq [Fintype V]
    {f g : V ⊕ G.edgeSet → ℕ}
    (hf : Function.Injective (f ∘ .inl)) (hg : Function.Injective (g ∘ .inl)) :
    sortedVertexLabels G f = sortedVertexLabels G g ↔
      vertexLabelFinset G f = vertexLabelFinset G g := by
  refine ⟨fun heq ↦ Finset.coe_injective ?_, fun hset ↦ ?_⟩
  · rw [← range_sortedVertexLabels_of_injective (G := G) hf,
      ← range_sortedVertexLabels_of_injective (G := G) hg, heq]
  · ext i
    rw [sortedVertexLabels_of_card_eq (card_vertexLabelFinset_of_injective hf),
      sortedVertexLabels_of_card_eq (card_vertexLabelFinset_of_injective hg)]
    simp only [hset]

/-- For any super edge-magic labeling `f` of `G`, the sorted vertex-label sequence satisfies
`sortedVertexLabels G f i = i + 1` for every `i : Fin |V|`. -/
theorem sortedVertexLabels_apply_of_isSuperEdgeMagicLabeling [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsSuperEdgeMagicLabeling f k)
    (i : Fin (Fintype.card V)) :
    sortedVertexLabels G f i = i.val + 1 := by
  have hcard := card_vertexLabelFinset_of_isEdgeMagicLabeling hf.toIsEdgeMagicLabeling
  rw [sortedVertexLabels_of_card_eq hcard]
  have huniq : (fun j : Fin (Fintype.card V) ↦ j.val + 1) =
      (vertexLabelFinset G f).orderEmbOfFin hcard := by
    refine Finset.orderEmbOfFin_unique hcard (fun j ↦ ?_) (fun a b hab ↦ ?_)
    · rw [vertexLabelFinset_eq_Icc_of_isSuperEdgeMagicLabeling hf, Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    · change a.val + 1 < b.val + 1
      have : a.val < b.val := hab
      omega
  exact (congrFun huniq i).symm

/-- The `{0, 1}` **sorted adjacency matrix** $M(G_f) \in \{0, 1\}^{|V| \times |V|}$ whose `(i, j)`
entry is `1` if vertices receiving the sorted labels $\ell_f(i)$ and $\ell_f(j)$ are adjacent in
`G`, and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def sortedAdjacencyMatrix (G : SimpleGraph V) [Fintype V]
    (f : V ⊕ G.edgeSet → ℕ) : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℕ :=
  Matrix.of fun i j ↦
    @ite _ (∃ u v : V, f (.inl u) = sortedVertexLabels G f i ∧
      f (.inl v) = sortedVertexLabels G f j ∧ G.Adj u v) (Classical.propDecidable _) 1 0

lemma sortedAdjacencyMatrix_def (G : SimpleGraph V) [Fintype V] (f : V ⊕ G.edgeSet → ℕ) :
    sortedAdjacencyMatrix G f =
      Matrix.of fun i j ↦
        @ite _ (∃ u v : V, f (.inl u) = sortedVertexLabels G f i ∧
          f (.inl v) = sortedVertexLabels G f j ∧ G.Adj u v)
          (Classical.propDecidable _) 1 0 := by rfl

@[simp, grind =]
lemma sortedAdjacencyMatrix_apply [Fintype V] (f : V ⊕ G.edgeSet → ℕ)
    (i j : Fin (Fintype.card V)) :
    sortedAdjacencyMatrix G f i j =
      @ite _ (∃ u v : V, f (.inl u) = sortedVertexLabels G f i ∧
        f (.inl v) = sortedVertexLabels G f j ∧ G.Adj u v)
        (Classical.propDecidable _) 1 0 := by rfl

lemma sortedAdjacencyMatrix_eq_one_iff [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    {i j : Fin (Fintype.card V)} :
    sortedAdjacencyMatrix G f i j = 1 ↔
      ∃ u v : V, f (.inl u) = sortedVertexLabels G f i ∧
        f (.inl v) = sortedVertexLabels G f j ∧ G.Adj u v := by
  rw [sortedAdjacencyMatrix_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun h' ↦ (h h').elim⟩

lemma sortedAdjacencyMatrix_eq_zero_iff [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    {i j : Fin (Fintype.card V)} :
    sortedAdjacencyMatrix G f i j = 0 ↔
      ¬ ∃ u v : V, f (.inl u) = sortedVertexLabels G f i ∧
        f (.inl v) = sortedVertexLabels G f j ∧ G.Adj u v := by
  rw [sortedAdjacencyMatrix_apply]
  split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hn ↦ (hn h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- The **bordered adjacency matrix** $A(G_f) := (\ell_f, M(G_f))$ pairing the sorted vertex-label
sequence with the `{0, 1}` adjacency matrix in that vertex-label order. -/
@[nolint defsWithUnderscore]
noncomputable def borderedAdjacencyMatrix (G : SimpleGraph V) [Fintype V]
    (f : V ⊕ G.edgeSet → ℕ) :
    (Fin (Fintype.card V) → ℕ) × Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℕ :=
  (sortedVertexLabels G f, sortedAdjacencyMatrix G f)

lemma borderedAdjacencyMatrix_def (G : SimpleGraph V) [Fintype V] (f : V ⊕ G.edgeSet → ℕ) :
    borderedAdjacencyMatrix G f = (sortedVertexLabels G f, sortedAdjacencyMatrix G f) := by rfl

@[simp, grind =]
lemma borderedAdjacencyMatrix_fst [Fintype V] (f : V ⊕ G.edgeSet → ℕ) :
    (borderedAdjacencyMatrix G f).1 = sortedVertexLabels G f := by rfl

@[simp, grind =]
lemma borderedAdjacencyMatrix_snd [Fintype V] (f : V ⊕ G.edgeSet → ℕ) :
    (borderedAdjacencyMatrix G f).2 = sortedAdjacencyMatrix G f := by rfl

/-- Two total labelings `f, g : V ⊕ G.edgeSet → ℕ` of `G` are **isomorphic labelings**
($f \cong g$) if their bordered adjacency matrices coincide: $A(G_f) = A(G_g)$. -/
@[nolint defsWithUnderscore]
def AreIsomorphicLabelings (G : SimpleGraph V) [Fintype V]
    (f g : V ⊕ G.edgeSet → ℕ) : Prop :=
  borderedAdjacencyMatrix G f = borderedAdjacencyMatrix G g

lemma areIsomorphicLabelings_def (G : SimpleGraph V) [Fintype V] (f g : V ⊕ G.edgeSet → ℕ) :
    AreIsomorphicLabelings G f g =
      (borderedAdjacencyMatrix G f = borderedAdjacencyMatrix G g) := by rfl

@[simp, grind =]
lemma areIsomorphicLabelings_iff [Fintype V] {f g : V ⊕ G.edgeSet → ℕ} :
    AreIsomorphicLabelings G f g ↔
      borderedAdjacencyMatrix G f = borderedAdjacencyMatrix G g := by rfl

lemma areIsomorphicLabelings_iff_sorted [Fintype V] {f g : V ⊕ G.edgeSet → ℕ} :
    AreIsomorphicLabelings G f g ↔
      sortedVertexLabels G f = sortedVertexLabels G g ∧
        sortedAdjacencyMatrix G f = sortedAdjacencyMatrix G g := by
  rw [areIsomorphicLabelings_iff, borderedAdjacencyMatrix_def, borderedAdjacencyMatrix_def,
    Prod.mk.injEq]

@[refl]
lemma AreIsomorphicLabelings.refl [Fintype V] (f : V ⊕ G.edgeSet → ℕ) :
    AreIsomorphicLabelings G f f := by rfl

@[symm]
lemma AreIsomorphicLabelings.symm [Fintype V] {f g : V ⊕ G.edgeSet → ℕ}
    (h : AreIsomorphicLabelings G f g) : AreIsomorphicLabelings G g f :=
  Eq.symm h

@[trans]
lemma AreIsomorphicLabelings.trans [Fintype V] {f g h : V ⊕ G.edgeSet → ℕ}
    (hfg : AreIsomorphicLabelings G f g) (hgh : AreIsomorphicLabelings G g h) :
    AreIsomorphicLabelings G f h :=
  Eq.trans hfg hgh

/-- `AreIsomorphicLabelings G` is an equivalence relation on total labelings of `G`. -/
theorem areIsomorphicLabelings_equiv (G : SimpleGraph V) [Fintype V] :
    Equivalence (AreIsomorphicLabelings G) :=
  ⟨AreIsomorphicLabelings.refl, AreIsomorphicLabelings.symm, AreIsomorphicLabelings.trans⟩

/-- The `Setoid` of total labelings `V ⊕ G.edgeSet → ℕ` up to `AreIsomorphicLabelings G`. -/
@[nolint defsWithUnderscore]
def isomorphicLabelingsSetoid (G : SimpleGraph V) [Fintype V] :
    Setoid (V ⊕ G.edgeSet → ℕ) where
  r := AreIsomorphicLabelings G
  iseqv := areIsomorphicLabelings_equiv G

lemma isomorphicLabelingsSetoid_def (G : SimpleGraph V) [Fintype V] :
    isomorphicLabelingsSetoid G = ⟨AreIsomorphicLabelings G, areIsomorphicLabelings_equiv G⟩ := by
  rfl

@[simp, grind =]
lemma isomorphicLabelingsSetoid_rel [Fintype V] (f g : V ⊕ G.edgeSet → ℕ) :
    (isomorphicLabelingsSetoid G).r f g ↔ AreIsomorphicLabelings G f g := by rfl

/-- For super edge-magic labelings `f` and `g` of `G`, `f ≅ g` holds if and only if their sorted
`{0, 1}` adjacency matrices `sortedAdjacencyMatrix G f` and `sortedAdjacencyMatrix G g` are
equal. -/
theorem areIsomorphicLabelings_iff_of_isSuperEdgeMagicLabeling [Fintype V]
    {f g : V ⊕ G.edgeSet → ℕ} {k₁ k₂ : ℕ}
    (hf : G.IsSuperEdgeMagicLabeling f k₁) (hg : G.IsSuperEdgeMagicLabeling g k₂) :
    AreIsomorphicLabelings G f g ↔ sortedAdjacencyMatrix G f = sortedAdjacencyMatrix G g := by
  rw [areIsomorphicLabelings_iff_sorted]
  have hlbl : sortedVertexLabels G f = sortedVertexLabels G g :=
    funext fun i ↦ (sortedVertexLabels_apply_of_isSuperEdgeMagicLabeling hf i).trans
      (sortedVertexLabels_apply_of_isSuperEdgeMagicLabeling hg i).symm
  exact ⟨And.right, fun hM ↦ ⟨hlbl, hM⟩⟩

end Definitions

/-! ### 2. Automorphism Characterizations and Valence Invariance -/

section Automorphisms

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def vertexIndexOf [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    (hinj : Function.Injective (f ∘ .inl)) (u : V) : Fin (Fintype.card V) :=
  ((vertexLabelFinset G f).orderIsoOfFin (card_vertexLabelFinset_of_injective hinj)).symm
    ⟨f (.inl u), (mem_vertexLabelFinset_iff (G := G)).mpr ⟨u, rfl⟩⟩

private lemma sortedVertexLabels_vertexIndexOf [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    (hinj : Function.Injective (f ∘ .inl)) (u : V) :
    sortedVertexLabels G f (vertexIndexOf (G := G) hinj u) = f (.inl u) := by
  have hcard := card_vertexLabelFinset_of_injective (G := G) hinj
  rw [sortedVertexLabels_of_card_eq hcard, ← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val
    (((vertexLabelFinset G f).orderIsoOfFin hcard).apply_symm_apply
      ⟨f (.inl u), (mem_vertexLabelFinset_iff (G := G)).mpr ⟨u, rfl⟩⟩)

private lemma sortedAdjacencyMatrix_vertexIndexOf_eq_one_iff [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    (hinj : Function.Injective (f ∘ .inl)) (u v : V) :
    sortedAdjacencyMatrix G f (vertexIndexOf hinj u) (vertexIndexOf hinj v) = 1 ↔
      G.Adj u v := by
  rw [sortedAdjacencyMatrix_eq_one_iff, sortedVertexLabels_vertexIndexOf,
    sortedVertexLabels_vertexIndexOf]
  refine ⟨fun ⟨u', v', hu', hv', hadj⟩ ↦ ?_, fun hadj ↦ ⟨u, v, rfl, rfl, hadj⟩⟩
  have : u' = u := hinj hu'
  have : v' = v := hinj hv'
  subst_vars; exact hadj

/-- Pulling back a vertex-injective labeling along an automorphism `φ : G ≃g G` produces an
isomorphic labeling. -/
theorem areIsomorphicLabelings_comp_iso [Fintype V] {f : V ⊕ G.edgeSet → ℕ}
    (hinj : Function.Injective (f ∘ .inl)) (φ : G ≃g G) :
    AreIsomorphicLabelings G f (f ∘ Sum.map φ φ.mapEdgeSet) := by
  let g := f ∘ Sum.map φ φ.mapEdgeSet
  have hinjg : Function.Injective (g ∘ .inl) := hinj.comp φ.injective
  have hvset : vertexLabelFinset G f = vertexLabelFinset G g := by
    ext a
    simp only [mem_vertexLabelFinset_iff, g, Function.comp_apply, Sum.map_inl]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨φ.symm u, by simpa using hu⟩, fun ⟨u, hu⟩ ↦ ⟨φ u, hu⟩⟩
  have hlbl : sortedVertexLabels G f = sortedVertexLabels G g :=
    (sortedVertexLabels_eq_iff_vertexLabelFinset_eq hinj hinjg).mpr hvset
  refine areIsomorphicLabelings_iff_sorted.mpr ⟨hlbl, ?_⟩
  ext i j
  classical
  rw [sortedAdjacencyMatrix_apply, sortedAdjacencyMatrix_apply, ← hlbl]
  congr 1; apply propext
  refine ⟨fun ⟨u, v, hu, hv, hadj⟩ ↦ ⟨φ.symm u, φ.symm v, by simpa [g] using hu,
    by simpa [g] using hv, φ.symm.map_rel_iff.mpr hadj⟩,
    fun ⟨u, v, hu, hv, hadj⟩ ↦ ⟨φ u, φ v, hu, hv, φ.map_rel_iff.mpr hadj⟩⟩

/-- If two vertex-injective labelings `f` and `g` satisfy `f ≅ g`, there exists a graph
automorphism `φ : G ≃g G` such that `g (.inl u) = f (.inl (φ u))` for every vertex `u : V`. -/
lemma exists_iso_vertex_of_areIsomorphicLabelings [Fintype V] {f g : V ⊕ G.edgeSet → ℕ}
    (hf : Function.Injective (f ∘ .inl)) (hg : Function.Injective (g ∘ .inl))
    (hiso : AreIsomorphicLabelings G f g) :
    ∃ φ : G ≃g G, ∀ u : V, g (.inl u) = f (.inl (φ u)) := by
  classical
  obtain ⟨hlbl, hM⟩ := areIsomorphicLabelings_iff_sorted.mp hiso
  have hvset : vertexLabelFinset G f = vertexLabelFinset G g :=
    (sortedVertexLabels_eq_iff_vertexLabelFinset_eq hf hg).mp hlbl
  have hex_f : ∀ u : V, ∃ w : V, f (.inl w) = g (.inl u) := fun u ↦
    (mem_vertexLabelFinset_iff (G := G)).mp
      (hvset ▸ (mem_vertexLabelFinset_iff (G := G)).mpr ⟨u, rfl⟩)
  have hex_g : ∀ w : V, ∃ u : V, g (.inl u) = f (.inl w) := fun w ↦
    (mem_vertexLabelFinset_iff (G := G)).mp
      (hvset ▸ (mem_vertexLabelFinset_iff (G := G)).mpr ⟨w, rfl⟩)
  let e : V ≃ V :=
    { toFun := fun u ↦ (hex_f u).choose
      invFun := fun w ↦ (hex_g w).choose
      left_inv := fun u ↦ hg (((hex_g (hex_f u).choose).choose_spec).trans (hex_f u).choose_spec)
      right_inv := fun w ↦
        hf (((hex_f (hex_g w).choose).choose_spec).trans (hex_g w).choose_spec) }
  have hidx : ∀ u : V, vertexIndexOf (G := G) hf (e u) = vertexIndexOf (G := G) hg u := fun u ↦ by
    apply (sortedVertexLabels_strictMono_of_injective (G := G) hf).injective
    rw [sortedVertexLabels_vertexIndexOf, hlbl, sortedVertexLabels_vertexIndexOf]
    exact (hex_f u).choose_spec
  refine ⟨⟨e, fun {u v} ↦ ?_⟩, fun u ↦ (hex_f u).choose_spec.symm⟩
  rw [← sortedAdjacencyMatrix_vertexIndexOf_eq_one_iff (G := G) hf (e u) (e v),
    ← sortedAdjacencyMatrix_vertexIndexOf_eq_one_iff (G := G) hg u v, hidx u, hidx v, hM]

/-- **Valence invariance of isomorphic edge-magic labelings**: when `G` has at least one edge,
isomorphic edge-magic labelings of `G` have the same valence. -/
theorem valence_eq_of_areIsomorphicLabelings [Fintype V]
    (hne : G.edgeSet.Nonempty) {f g : V ⊕ G.edgeSet → ℕ} {k₁ k₂ : ℕ}
    (hf : G.IsEdgeMagicLabeling f k₁) (hg : G.IsEdgeMagicLabeling g k₂)
    (hiso : AreIsomorphicLabelings G f g) : k₁ = k₂ := by
  classical
  obtain ⟨φ, hφ⟩ := exists_iso_vertex_of_areIsomorphicLabelings
    (hf.injective.comp Sum.inl_injective) (hg.injective.comp Sum.inl_injective) hiso
  have hdeg : ∀ u : V, (G.neighborSet (φ u)).ncard = (G.neighborSet u).ncard := fun u ↦ by
    have heq : G.neighborSet (φ u) = φ '' G.neighborSet u := by
      ext w; simp only [mem_neighborSet, Set.mem_image]
      refine ⟨fun hw ↦ ⟨φ.symm w, φ.map_rel_iff.mp (by rwa [φ.apply_symm_apply]),
        φ.apply_symm_apply w⟩, fun ⟨z, hz, hw⟩ ↦ hw ▸ φ.map_rel_iff.mpr hz⟩
    rw [heq, Set.ncard_image_of_injective _ φ.injective]
  have hvsum : ∑ u : V, (G.neighborSet u).ncard * g (.inl u) =
      ∑ u : V, (G.neighborSet u).ncard * f (.inl u) :=
    (Finset.sum_congr rfl fun u _ ↦ by rw [← hdeg u, hφ u]; rfl).trans
      (Fintype.sum_equiv φ.toEquiv _ _ fun _ ↦ rfl)
  have hvsum_plain : ∑ u : V, g (.inl u) = ∑ u : V, f (.inl u) :=
    (Finset.sum_congr rfl fun u _ ↦ hφ u).trans (Fintype.sum_equiv φ.toEquiv _ _ fun _ ↦ rfl)
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have hall : ∀ (h : V ⊕ G.edgeSet → ℕ) {k : ℕ}, G.IsEdgeMagicLabeling h k →
      ∑ u : V, h (.inl u) + G.edgeLabelSum h =
        ∑ i ∈ Finset.Icc 1 (Fintype.card V + G.edgeSet.ncard), i := fun h _ hh ↦ by
    have hbij : ∑ x : V ⊕ G.edgeSet, h x =
        ∑ i ∈ Finset.Icc 1 (Fintype.card V + G.edgeSet.ncard), i := by
      refine Finset.sum_bij (fun x _ ↦ h x)
        (fun _ _ ↦ Finset.mem_Icc.mpr (hh.bijOn.mapsTo trivial))
        (fun _ _ _ _ hx ↦ hh.injective hx) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨x, _, hx⟩ := hh.surjOn (Finset.mem_Icc.mp hy); exact ⟨x, Finset.mem_univ x, hx⟩
    rw [← hbij, G.edgeLabelSum_eq_sum, ← Fintype.sum_sum_type]
  have hesum : G.edgeLabelSum g = G.edgeLabelSum f := by
    have := hall f hf; have := hall g hg; omega
  have h1 := hf.ncard_edgeSet_mul_valence_eq; have h2 := hg.ncard_edgeSet_mul_valence_eq
  exact Nat.eq_of_mul_eq_mul_left (hne.ncard_pos (Set.toFinite _)) (by omega)

/-- **Automorphism characterization of isomorphic edge-magic labelings**: two edge-magic labelings
`f` and `g` of `G` satisfy `f ≅ g` if and only if `g` is obtained by pulling `f` back along a
graph automorphism `φ : G ≃g G` on both vertices and edges. -/
theorem areIsomorphicLabelings_iff_exists_iso [Fintype V] {f g : V ⊕ G.edgeSet → ℕ} {k₁ k₂ : ℕ}
    (hf : G.IsEdgeMagicLabeling f k₁) (hg : G.IsEdgeMagicLabeling g k₂) :
    AreIsomorphicLabelings G f g ↔ ∃ φ : G ≃g G, g = f ∘ Sum.map φ φ.mapEdgeSet := by
  refine ⟨fun hiso ↦ ?_, fun ⟨φ, hfg⟩ ↦ hfg ▸
    areIsomorphicLabelings_comp_iso (hf.injective.comp Sum.inl_injective) φ⟩
  obtain ⟨φ, hφ⟩ := exists_iso_vertex_of_areIsomorphicLabelings
    (hf.injective.comp Sum.inl_injective) (hg.injective.comp Sum.inl_injective) hiso
  refine ⟨φ, funext fun x ↦ ?_⟩
  cases x with
  | inl u => exact hφ u
  | inr e =>
    rcases e with ⟨e, he⟩
    have hk : k₁ = k₂ := valence_eq_of_areIsomorphicLabelings ⟨e, he⟩ hf hg hiso; subst hk
    induction e using Sym2.ind with | _ u v =>
      have huv' : G.Adj (φ u) (φ v) := φ.map_rel_iff.mpr he
      have hmap : φ.mapEdgeSet ⟨s(u, v), he⟩ = ⟨s(φ u, φ v), huv'⟩ := by
        ext; simp [Iso.mapEdgeSet]
      have hg_sum := hg.edge_sum (u := u) (v := v) he
      have hf_sum := hf.edge_sum (u := φ u) (v := φ v) huv'
      rw [hφ u, hφ v] at hg_sum
      change g (.inr ⟨s(u, v), he⟩) = f (.inr (φ.mapEdgeSet ⟨s(u, v), he⟩))
      rw [hmap]; omega

/-- **Automorphism characterization of isomorphic super edge-magic labelings**: two super
edge-magic labelings `f` and `g` of `G` satisfy `f ≅ g` if and only if they differ on vertices by
a graph automorphism `φ : G ≃g G`. -/
theorem areIsomorphicLabelings_iff_exists_vertex_iso_of_isSuperEdgeMagic [Fintype V]
    {f g : V ⊕ G.edgeSet → ℕ} {k₁ k₂ : ℕ}
    (hf : G.IsSuperEdgeMagicLabeling f k₁) (hg : G.IsSuperEdgeMagicLabeling g k₂) :
    AreIsomorphicLabelings G f g ↔
      ∃ φ : G ≃g G, ∀ u : V, g (.inl u) = f (.inl (φ u)) := by
  refine ⟨exists_iso_vertex_of_areIsomorphicLabelings
    (hf.toIsEdgeMagicLabeling.injective.comp Sum.inl_injective)
    (hg.toIsEdgeMagicLabeling.injective.comp Sum.inl_injective), fun ⟨φ, hφ⟩ ↦ ?_⟩
  have hcomp_sem : G.IsSuperEdgeMagicLabeling (f ∘ Sum.map φ φ.mapEdgeSet) k₁ :=
    φ.isSuperEdgeMagicLabeling_comp hf
  have hiso : AreIsomorphicLabelings G f (f ∘ Sum.map φ φ.mapEdgeSet) :=
    areIsomorphicLabelings_comp_iso (hf.toIsEdgeMagicLabeling.injective.comp Sum.inl_injective) φ
  have hM_eq : sortedAdjacencyMatrix G g =
      sortedAdjacencyMatrix G (f ∘ Sum.map φ φ.mapEdgeSet) := by
    ext i j; classical
    rw [sortedAdjacencyMatrix_apply, sortedAdjacencyMatrix_apply]
    congr 1; apply propext
    refine exists_congr fun u ↦ exists_congr fun v ↦ ?_
    rw [sortedVertexLabels_apply_of_isSuperEdgeMagicLabeling hg,
      sortedVertexLabels_apply_of_isSuperEdgeMagicLabeling hg,
      sortedVertexLabels_apply_of_isSuperEdgeMagicLabeling hcomp_sem,
      sortedVertexLabels_apply_of_isSuperEdgeMagicLabeling hcomp_sem]
    change (g (.inl u) = _ ∧ g (.inl v) = _ ∧ _) ↔
      (f (.inl (φ u)) = _ ∧ f (.inl (φ v)) = _ ∧ _)
    rw [hφ u, hφ v]
  exact hiso.trans
    ((areIsomorphicLabelings_iff_of_isSuperEdgeMagicLabeling hcomp_sem hg).mpr hM_eq.symm)

end Automorphisms

/-! ### 3. Concrete $C_4 \sqcup K_1$ Bordered Adjacency Matrix Example -/

section CycleFourUnionOneExample

/-- Canonical simple graph carrier for $C_4 \sqcup K_1$:
`cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))`. -/
@[nolint defsWithUnderscore]
abbrev cycleFourUnionOne : SimpleGraph (Fin 4 ⊕ Fin 1) :=
  cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))

private lemma c4u1_adj_iff {a b : Fin 4 ⊕ Fin 1} :
    cycleFourUnionOne.Adj a b ↔
      ∃ i j : Fin 4, a = .inl i ∧ b = .inl j ∧ (cycleGraph 4).Adj i j := by
  rcases a with i | i <;> rcases b with j | j <;> simp [cycleFourUnionOne]

private lemma c4u1_edgeSet_ncard : cycleFourUnionOne.edgeSet.ncard = 4 := by
  classical
  have heq : cycleFourUnionOne.edgeSet =
      {s(.inl 0, .inl 1), s(.inl 1, .inl 2), s(.inl 2, .inl 3), s(.inl 3, .inl 0)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, c4u1_adj_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff]
      rcases a with i | i <;> rcases b with j | j
      · simp only [Sum.inl.injEq]; fin_cases i <;> fin_cases j <;> decide
      all_goals simp
  have hfin : ({s(Sum.inl 0, Sum.inl 1), s(Sum.inl 1, Sum.inl 2), s(Sum.inl 2, Sum.inl 3),
      s(Sum.inl 3, Sum.inl 0)} : Set (Sym2 (Fin 4 ⊕ Fin 1))) =
      (({s(Sum.inl 0, Sum.inl 1), s(Sum.inl 1, Sum.inl 2), s(Sum.inl 2, Sum.inl 3),
        s(Sum.inl 3, Sum.inl 0)} : Finset (Sym2 (Fin 4 ⊕ Fin 1))) :
          Set (Sym2 (Fin 4 ⊕ Fin 1))) := by simp
  rw [heq, hfin, Set.ncard_coe_finset]; decide

private def c4u1VertexF : Fin 4 ⊕ Fin 1 → ℕ := Sum.elim ![1, 2, 3, 5] ![8]

private def c4u1EdgeF : cycleFourUnionOne.edgeSet → ℕ := fun e ↦
  12 - Sym2.lift ⟨fun a b ↦ c4u1VertexF a + c4u1VertexF b, fun _ _ ↦ Nat.add_comm _ _⟩ e.1

private def c4u1LabelF : (Fin 4 ⊕ Fin 1) ⊕ cycleFourUnionOne.edgeSet → ℕ :=
  Sum.elim c4u1VertexF c4u1EdgeF

private lemma c4u1EdgeF_vals (e : cycleFourUnionOne.edgeSet) :
    (e.1 = s(.inl 0, .inl 1) ∧ c4u1EdgeF e = 9) ∨ (e.1 = s(.inl 1, .inl 2) ∧ c4u1EdgeF e = 7) ∨
    (e.1 = s(.inl 0, .inl 3) ∧ c4u1EdgeF e = 6) ∨ (e.1 = s(.inl 2, .inl 3) ∧ c4u1EdgeF e = 4) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
    obtain ⟨i, j, rfl, rfl, hij⟩ := c4u1_adj_iff.mp he
    dsimp [c4u1EdgeF, c4u1VertexF]; fin_cases i <;> fin_cases j <;> revert hij <;> decide

private lemma c4u1LabelF_isEdgeMagic : cycleFourUnionOne.IsEdgeMagicLabeling c4u1LabelF 12 := by
  have h01 : cycleFourUnionOne.Adj (.inl 0) (.inl 1) :=
    c4u1_adj_iff.mpr ⟨0, 1, rfl, rfl, by decide⟩
  have h12 : cycleFourUnionOne.Adj (.inl 1) (.inl 2) :=
    c4u1_adj_iff.mpr ⟨1, 2, rfl, rfl, by decide⟩
  have h23 : cycleFourUnionOne.Adj (.inl 2) (.inl 3) :=
    c4u1_adj_iff.mpr ⟨2, 3, rfl, rfl, by decide⟩
  have h03 : cycleFourUnionOne.Adj (.inl 0) (.inl 3) :=
    c4u1_adj_iff.mpr ⟨0, 3, rfl, rfl, by decide⟩
  have hq : cycleFourUnionOne.edgeSet.ncard = 4 := c4u1_edgeSet_ncard
  have hcard : Fintype.card (Fin 4 ⊕ Fin 1) = 5 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [isEdgeMagicLabeling_iff]
  refine ⟨⟨?_, ?_, ?_⟩, fun a b hab ↦ ?_⟩
  · rintro (u | e) _
    · rw [hcard, hq]; rcases u with i | i <;> fin_cases i <;> decide
    · rw [hcard, hq]
      rcases c4u1EdgeF_vals e with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
        (change c4u1EdgeF e ∈ Set.Icc 1 9; rw [h]; decide)
  · rintro (u₁ | e₁) _ (u₂ | e₂) _ hxy
    · apply congrArg Sum.inl
      rcases u₁ with i | i <;> rcases u₂ with j | j <;>
        fin_cases i <;> fin_cases j <;> dsimp [c4u1LabelF, c4u1VertexF] at hxy <;>
          first | rfl | omega
    · exfalso; change c4u1VertexF u₁ = c4u1EdgeF e₂ at hxy
      rcases c4u1EdgeF_vals e₂ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hxy <;>
        (rcases u₁ with i | i <;> fin_cases i <;> dsimp [c4u1VertexF] at hxy <;> omega)
    · exfalso; change c4u1EdgeF e₁ = c4u1VertexF u₂ at hxy
      rcases c4u1EdgeF_vals e₁ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hxy <;>
        (rcases u₂ with j | j <;> fin_cases j <;> dsimp [c4u1VertexF] at hxy <;> omega)
    · apply congrArg Sum.inr; apply Subtype.ext; change c4u1EdgeF e₁ = c4u1EdgeF e₂ at hxy
      rcases c4u1EdgeF_vals e₁ with ⟨he1, h1⟩ | ⟨he1, h1⟩ | ⟨he1, h1⟩ | ⟨he1, h1⟩ <;>
        rcases c4u1EdgeF_vals e₂ with ⟨he2, h2⟩ | ⟨he2, h2⟩ | ⟨he2, h2⟩ | ⟨he2, h2⟩ <;>
        rw [h1, h2] at hxy <;> first | exact he1.trans he2.symm | omega
  · intro y ⟨hy1, hy2⟩; rw [hcard, hq] at hy2; interval_cases y
    exacts [⟨.inl (.inl 0), trivial, rfl⟩, ⟨.inl (.inl 1), trivial, rfl⟩,
            ⟨.inl (.inl 2), trivial, rfl⟩, ⟨.inr ⟨s(.inl 2, .inl 3), h23⟩, trivial, rfl⟩,
            ⟨.inl (.inl 3), trivial, rfl⟩, ⟨.inr ⟨s(.inl 0, .inl 3), h03⟩, trivial, rfl⟩,
            ⟨.inr ⟨s(.inl 1, .inl 2), h12⟩, trivial, rfl⟩, ⟨.inl (.inr 0), trivial, rfl⟩,
            ⟨.inr ⟨s(.inl 0, .inl 1), h01⟩, trivial, rfl⟩]
  · obtain ⟨i, j, rfl, rfl, hij⟩ := c4u1_adj_iff.mp hab
    change c4u1VertexF (.inl i) + c4u1VertexF (.inl j) +
      (12 - (c4u1VertexF (.inl i) + c4u1VertexF (.inl j))) = 12
    fin_cases i <;> fin_cases j <;> revert hij <;> decide

private def c4u1ReflIso : cycleFourUnionOne ≃g cycleFourUnionOne :=
  let swap13 : Fin 4 ≃ Fin 4 :=
    { toFun := ![0, 3, 2, 1], invFun := ![0, 3, 2, 1],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  { toEquiv := swap13.sumCongr (Equiv.refl (Fin 1))
    map_rel_iff' := by
      rintro (i | i) (j | j)
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, c4u1_adj_iff, Sum.inl.injEq]
        fin_cases i <;> fin_cases j <;> decide
      all_goals simp }

private lemma c4u1_sorted_eq_of_vset {h : (Fin 4 ⊕ Fin 1) ⊕ cycleFourUnionOne.edgeSet → ℕ}
    {k : ℕ} (hem : cycleFourUnionOne.IsEdgeMagicLabeling h k)
    (hcard : Fintype.card (Fin 4 ⊕ Fin 1) = 5) (vec : Fin 5 → ℕ) (S : Finset ℕ)
    (hvset : vertexLabelFinset cycleFourUnionOne h = S)
    (hmem : ∀ j : Fin 5, vec j ∈ S) (hmono : StrictMono vec) :
    sortedVertexLabels cycleFourUnionOne h = vec ∘ Fin.cast hcard := by
  have hc := card_vertexLabelFinset_of_isEdgeMagicLabeling hem
  funext i; rw [sortedVertexLabels_of_card_eq hc]
  exact (congrFun (Finset.orderEmbOfFin_unique hc (fun j ↦ hvset ▸ hmem (Fin.cast hcard j))
    (fun _ _ hab ↦ hmono hab)) i).symm

private lemma c4u1_sorted_f (hcard : Fintype.card (Fin 4 ⊕ Fin 1) = 5) :
    sortedVertexLabels cycleFourUnionOne c4u1LabelF = ![1, 2, 3, 5, 8] ∘ Fin.cast hcard := by
  refine c4u1_sorted_eq_of_vset c4u1LabelF_isEdgeMagic hcard ![1, 2, 3, 5, 8] {1, 2, 3, 5, 8} ?_
    (fun k ↦ by fin_cases k <;> decide)
    (fun k₁ k₂ hlt ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp_all)
  ext a; simp only [mem_vertexLabelFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨i | i, rfl⟩ <;> fin_cases i <;> decide,
    by rintro (rfl | rfl | rfl | rfl | rfl); exacts [⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩,
      ⟨.inl 2, rfl⟩, ⟨.inl 3, rfl⟩, ⟨.inr 0, rfl⟩]⟩

private lemma c4u1_sorted_compl (hcard : Fintype.card (Fin 4 ⊕ Fin 1) = 5)
    (hfc_em : cycleFourUnionOne.IsEdgeMagicLabeling
      (cycleFourUnionOne.complEdgeMagicLabeling c4u1LabelF) 18) :
    sortedVertexLabels cycleFourUnionOne (cycleFourUnionOne.complEdgeMagicLabeling c4u1LabelF) =
      ![2, 5, 7, 8, 9] ∘ Fin.cast hcard := by
  have hq : cycleFourUnionOne.edgeSet.ncard = 4 := c4u1_edgeSet_ncard
  refine c4u1_sorted_eq_of_vset hfc_em hcard ![2, 5, 7, 8, 9] {2, 5, 7, 8, 9} ?_
    (fun k ↦ by fin_cases k <;> decide)
    (fun k₁ k₂ hlt ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp_all)
  ext a; simp only [mem_vertexLabelFinset_iff, complEdgeMagicLabeling_apply, hcard, hq,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨i | i, rfl⟩ <;> fin_cases i <;> decide,
    by rintro (rfl | rfl | rfl | rfl | rfl); exacts [⟨.inr 0, rfl⟩, ⟨.inl 3, rfl⟩,
      ⟨.inl 2, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inl 0, rfl⟩]⟩

private lemma c4u1_matrix_eq_of_sorted {h : (Fin 4 ⊕ Fin 1) ⊕ cycleFourUnionOne.edgeSet → ℕ}
    (hcard : Fintype.card (Fin 4 ⊕ Fin 1) = 5) (vec : Fin 5 → ℕ) (vh : Fin 4 → ℕ)
    (M : Fin 5 → Fin 5 → ℕ)
    (hsort : sortedVertexLabels cycleFourUnionOne h = vec ∘ Fin.cast hcard)
    (hvh : ∀ a : Fin 4, h (.inl (.inl a)) = vh a)
    (hdec : ∀ r c : Fin 5,
      (if ∃ a b : Fin 4, vh a = vec r ∧ vh b = vec c ∧ (cycleGraph 4).Adj a b then 1 else 0) =
        M r c) :
    sortedAdjacencyMatrix cycleFourUnionOne h =
      Matrix.of fun i j ↦ M (Fin.cast hcard i) (Fin.cast hcard j) := by
  ext i j; rw [sortedAdjacencyMatrix_apply, Matrix.of_apply, hsort, ← hdec]
  have hiff : (∃ u v : Fin 4 ⊕ Fin 1,
      h (.inl u) = vec (Fin.cast hcard i) ∧ h (.inl v) = vec (Fin.cast hcard j) ∧
        cycleFourUnionOne.Adj u v) ↔
      ∃ a b : Fin 4, vh a = vec (Fin.cast hcard i) ∧ vh b = vec (Fin.cast hcard j) ∧
        (cycleGraph 4).Adj a b := by
    refine ⟨fun ⟨u, v, hu, hv, hadj⟩ ↦ ?_, fun ⟨a, b, ha, hb, hab⟩ ↦
      ⟨.inl a, .inl b, (hvh a).trans ha, (hvh b).trans hb,
        c4u1_adj_iff.mpr ⟨a, b, rfl, rfl, hab⟩⟩⟩
    obtain ⟨a, b, rfl, rfl, hab⟩ := c4u1_adj_iff.mp hadj
    exact ⟨a, b, (hvh a).symm.trans hu, (hvh b).symm.trans hv, hab⟩
  simp only [Function.comp_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

/-- Explicit $C_4 \sqcup K_1$ bordered adjacency-matrix example: there exist two distinct
edge-magic labelings `f ≠ g` of `cycleFourUnionOne` with valence `12`, sorted vertex labels
`![1, 2, 3, 5, 8]`, identical $5 \times 5$ `{0, 1}` adjacency matrices, and `f ≅ g`, whose
complementary edge-magic labeling `f̄` has valence `18`, sorted vertex labels `![2, 5, 7, 8, 9]`,
the complementary $5 \times 5$ `{0, 1}` adjacency matrix, and satisfies `¬ (f̄ ≅ f)` and
`¬ (f̄ ≅ g)`. -/
theorem cycleFourUnionOne_isomorphic_example :
    ∃ f g : (Fin 4 ⊕ Fin 1) ⊕ cycleFourUnionOne.edgeSet → ℕ,
      f ≠ g ∧ cycleFourUnionOne.IsEdgeMagicLabeling f 12 ∧
      cycleFourUnionOne.IsEdgeMagicLabeling g 12 ∧
      cycleFourUnionOne.IsEdgeMagicLabeling (cycleFourUnionOne.complEdgeMagicLabeling f) 18 ∧
      (∃ h5 : Fintype.card (Fin 4 ⊕ Fin 1) = 5,
        sortedVertexLabels cycleFourUnionOne f = ![1, 2, 3, 5, 8] ∘ Fin.cast h5 ∧
        sortedAdjacencyMatrix cycleFourUnionOne f = Matrix.of (fun i j ↦
          ![![0, 1, 0, 1, 0], ![1, 0, 1, 0, 0], ![0, 1, 0, 1, 0], ![1, 0, 1, 0, 0],
            ![0, 0, 0, 0, 0]] (Fin.cast h5 i) (Fin.cast h5 j)) ∧
        sortedVertexLabels cycleFourUnionOne (cycleFourUnionOne.complEdgeMagicLabeling f) =
          ![2, 5, 7, 8, 9] ∘ Fin.cast h5 ∧
        sortedAdjacencyMatrix cycleFourUnionOne (cycleFourUnionOne.complEdgeMagicLabeling f) =
          Matrix.of (fun i j ↦
            ![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 1], ![0, 1, 0, 1, 0], ![0, 0, 1, 0, 1],
              ![0, 1, 0, 1, 0]] (Fin.cast h5 i) (Fin.cast h5 j))) ∧
      AreIsomorphicLabelings cycleFourUnionOne f g ∧
      ¬ AreIsomorphicLabelings cycleFourUnionOne
          (cycleFourUnionOne.complEdgeMagicLabeling f) f ∧
      ¬ AreIsomorphicLabelings cycleFourUnionOne
          (cycleFourUnionOne.complEdgeMagicLabeling f) g := by
  have h01 : cycleFourUnionOne.Adj (.inl 0) (.inl 1) :=
    c4u1_adj_iff.mpr ⟨0, 1, rfl, rfl, by decide⟩
  have hq : cycleFourUnionOne.edgeSet.ncard = 4 := c4u1_edgeSet_ncard
  have hcard : Fintype.card (Fin 4 ⊕ Fin 1) = 5 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have h10 : Fintype.card (Fin 4 ⊕ Fin 1) + cycleFourUnionOne.edgeSet.ncard + 1 = 10 := by
    rw [hcard, hq]
  let g := c4u1LabelF ∘ Sum.map c4u1ReflIso c4u1ReflIso.mapEdgeSet
  have hf_em := c4u1LabelF_isEdgeMagic
  have hg_em : cycleFourUnionOne.IsEdgeMagicLabeling g 12 :=
    c4u1ReflIso.isEdgeMagicLabeling_comp hf_em
  have hfg_ne : c4u1LabelF ≠ g := fun h ↦ by
    have h1 := congrFun h (.inl (.inl 1)); change (2 : ℕ) = 5 at h1; omega
  have hiso_fg : AreIsomorphicLabelings cycleFourUnionOne c4u1LabelF g :=
    areIsomorphicLabelings_comp_iso (hf_em.injective.comp Sum.inl_injective) c4u1ReflIso
  have hfc_em : cycleFourUnionOne.IsEdgeMagicLabeling
      (cycleFourUnionOne.complEdgeMagicLabeling c4u1LabelF) 18 := by
    have h := hf_em.compl (show cycleFourUnionOne.edgeSet.Nonempty from ⟨s(.inl 0, .inl 1), h01⟩)
    rwa [hcard, hq] at h
  have hsort_f := c4u1_sorted_f hcard
  have hsort_fc := c4u1_sorted_compl hcard hfc_em
  have hmat_f := c4u1_matrix_eq_of_sorted hcard ![1, 2, 3, 5, 8] ![1, 2, 3, 5]
    ![![0, 1, 0, 1, 0], ![1, 0, 1, 0, 0], ![0, 1, 0, 1, 0], ![1, 0, 1, 0, 0], ![0, 0, 0, 0, 0]]
    hsort_f (fun _ ↦ rfl) (fun r c ↦ by fin_cases r <;> fin_cases c <;> decide)
  have hmat_fc := c4u1_matrix_eq_of_sorted hcard ![2, 5, 7, 8, 9] (fun a ↦ 10 - ![1, 2, 3, 5] a)
    ![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 1], ![0, 1, 0, 1, 0], ![0, 0, 1, 0, 1], ![0, 1, 0, 1, 0]]
    hsort_fc (fun a ↦ by rw [complEdgeMagicLabeling_apply, h10]; rfl)
    (fun r c ↦ by fin_cases r <;> fin_cases c <;> decide)
  have hnot_fc_f : ¬ AreIsomorphicLabelings cycleFourUnionOne
      (cycleFourUnionOne.complEdgeMagicLabeling c4u1LabelF) c4u1LabelF := fun h ↦ by
    have h0 := congrFun (areIsomorphicLabelings_iff_sorted.mp h).1 ⟨0, by rw [hcard]; omega⟩
    rw [hsort_fc, hsort_f] at h0; change (2 : ℕ) = 1 at h0; omega
  exact ⟨c4u1LabelF, g, hfg_ne, hf_em, hg_em, hfc_em,
    ⟨hcard, hsort_f, hmat_f, hsort_fc, hmat_fc⟩, hiso_fg, hnot_fc_f,
    fun h ↦ hnot_fc_f (h.trans hiso_fg.symm)⟩

end CycleFourUnionOneExample

end Papers.arxiv_2306_15986
