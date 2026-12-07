module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Sun, "Some Ramsey-type results",
   arXiv:2305.01909 (v2), https://arxiv.org/abs/2305.01909. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.ConnectedDomination
public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.Ramsey.ConnectedRamsey
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.SimpleGraph.Adhesion
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card

/-!
# Forbidden Graph Families, Vertex Parameters, Component Bridges, and Introductory Ramsey Results

Foundational definitions, induced-subgraph family preorder, vertex-parameter chain and $h$-index,
connected-component restriction bridges, and introductory Ramsey results for Jin Sun,
*"Some Ramsey-type results"* (`arXiv:2305.01909v2`).

## Main declarations

- **Finite graph families and the induced-subgraph preorder**:
  `FinGraphFamily`, `packFinGraph`, `packFinGraphIso`, `uliftGraph`, `uliftGraphIso`,
  `IsFamilyFree`, `FamilyLe`, `familyLe_singleton_packFinGraph_iff`, `FamilyLe.isFamilyFree`,
  `familyLe_of_not_isFamilyFree`, `exists_mem_isIndContained_of_not_isFamilyFree`.
- **Vertex parameter chain and $h$-index**:
  `vertex_parameter_chain`, `indepNum_induce_neighborSet_congr`, `ncard_setOf_le_congr`,
  `vertexHIndex`, `bounded_vertexHIndex_iff_exists_two_bounds`,
  `exists_two_bounds_iff_exists_equal_bound`.
- **Connected-component preservation and disjoint copies**:
  `connected_induce_connectedComponent_supp`, `degree_induce_connectedComponent_supp`,
  `indepNum_neighborSet_induce_connectedComponent_supp`,
  `neighborComponentCount_induce_connectedComponent_supp`,
  `vertexAdhesion_induce_connectedComponent_supp`,
  `isIndContained_disjointCopies_of_components`,
  `isIndContained_disjointCopies_pathGraph_three`.
- **Introductory Ramsey results and extraction interfaces**:
  `ramsey_multicolor_clique`, `diestel_connected_ramsey`,
  `exists_clique_or_indep_of_cliqueRamsey`,
  `exists_orderEmb_monochromatic_of_multicolorCliqueRamsey`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.01909v2`):
- `main.tex:53-58`: induced subgraph relation, $\mathcal{H}$-freeness (`IsFamilyFree`), and
  family preorder $\mathcal{H}_1 \le \mathcal{H}_2$ (`FamilyLe`,
  `familyLe_singleton_packFinGraph_iff`, `FamilyLe.isFamilyFree`).
- `main.tex:61-63`: multicolor Ramsey's theorem (`ramsey_multicolor_clique`).
- `main.tex:67-70`: Diestel's connected Ramsey proposition
  (`diestel_connected_ramsey`).
- `main.tex:74`: vertex parameter inequality chain
  $\deg(v) \ge \alpha(N(v)) \ge c(N(v)) \ge \mathrm{adh}(v)$ (`vertex_parameter_chain`).
- `main.tex:233, 531`: vertex-parameter $h$-index (`vertexHIndex`) and equivalence between
  two-constant and single-constant bounds (`bounded_vertexHIndex_iff_exists_two_bounds`,
  `exists_two_bounds_iff_exists_equal_bound`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for
`\label{finite, local stable number}`.
-/

public section

namespace Papers.arxiv_2305_01909

open SimpleGraph

/-! ### 1. Finite Graph Families and the Induced-Subgraph Preorder -/

/-- A family $\mathcal{H}$ of finite simple graphs, represented canonically as a set of finite
graphs indexed by vertex cardinality `Σ k : ℕ, SimpleGraph (Fin k)`. -/
abbrev FinGraphFamily : Type :=
  Set (Σ k : ℕ, SimpleGraph (Fin k))

/-- Packages any finite simple graph `H` on a `Fintype` vertex type `W` into
`Σ k : ℕ, SimpleGraph (Fin k)` via `SimpleGraph.overFin`. -/
noncomputable def packFinGraph {W : Type*} [Fintype W] (H : SimpleGraph W) :
    Σ k : ℕ, SimpleGraph (Fin k) :=
  ⟨Fintype.card W, H.overFin rfl⟩

lemma packFinGraph_def {W : Type*} [Fintype W] (H : SimpleGraph W) :
    packFinGraph H = ⟨Fintype.card W, H.overFin rfl⟩ := by rfl

@[simp]
lemma packFinGraph_fst {W : Type*} [Fintype W] (H : SimpleGraph W) :
    (packFinGraph H).1 = Fintype.card W := by rfl

/-- Canonical graph isomorphism between a finite simple graph `H` and `(packFinGraph H).2`. -/
noncomputable def packFinGraphIso {W : Type*} [Fintype W] (H : SimpleGraph W) :
    H ≃g (packFinGraph H).2 :=
  H.overFinIso rfl

/-- Universe-lifted copy of `H : SimpleGraph W` on `ULift.{u} W`. -/
def uliftGraph.{u, w} {W : Type w} (H : SimpleGraph W) : SimpleGraph (ULift.{u} W) :=
  H.comap ULift.down

/-- Canonical graph isomorphism `uliftGraph.{u} H ≃g H`. -/
def uliftGraphIso.{u, w} {W : Type w} (H : SimpleGraph W) : uliftGraph.{u} H ≃g H where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- Decidable adjacency on `uliftGraph.{u} H` inherited from `H`. -/
instance instDecidableRelUliftGraph.{u, w} {W : Type w} (H : SimpleGraph W)
    [DecidableRel H.Adj] : DecidableRel (uliftGraph.{u} H).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (H.Adj x.down y.down))

@[simp]
theorem isIndContained_packFinGraph_left {W V : Type*} [Fintype W]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    (packFinGraph H).2 ⊴ G ↔ H ⊴ G :=
  ⟨fun ⟨f⟩ ↦ ⟨f.comp (packFinGraphIso H).toEmbedding⟩,
   fun ⟨f⟩ ↦ ⟨f.comp (packFinGraphIso H).symm.toEmbedding⟩⟩

@[simp]
theorem isIndContained_packFinGraph_right {V W : Type*} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G ⊴ (packFinGraph H).2 ↔ G ⊴ H :=
  ⟨fun ⟨f⟩ ↦ ⟨(packFinGraphIso H).symm.toEmbedding.comp f⟩,
   fun ⟨f⟩ ↦ ⟨(packFinGraphIso H).toEmbedding.comp f⟩⟩

@[simp]
theorem isInducedSubgraphFree_packFinGraph {V W : Type*} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsInducedSubgraphFree (packFinGraph H).2 ↔ G.IsInducedSubgraphFree H :=
  (packFinGraphIso H).symm.isInducedSubgraphFree_iff_right G

/-- A simple graph `G` is $\mathcal{H}$-free if no member `H ∈ ℋ` embeds into `G` as an induced
subgraph. -/
def IsFamilyFree (ℋ : FinGraphFamily) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ H ∈ ℋ, G.IsInducedSubgraphFree H.2

lemma isFamilyFree_def (ℋ : FinGraphFamily) {V : Type*} (G : SimpleGraph V) :
    IsFamilyFree ℋ G = ∀ H ∈ ℋ, G.IsInducedSubgraphFree H.2 := by rfl

lemma isFamilyFree_iff {ℋ : FinGraphFamily} {V : Type*} {G : SimpleGraph V} :
    IsFamilyFree ℋ G ↔ ∀ H ∈ ℋ, G.IsInducedSubgraphFree H.2 := by rfl

@[simp]
lemma isFamilyFree_empty {V : Type*} (G : SimpleGraph V) :
    IsFamilyFree ∅ G := by
  simp [IsFamilyFree]

@[simp]
lemma isFamilyFree_singleton {H : Σ k : ℕ, SimpleGraph (Fin k)} {V : Type*} (G : SimpleGraph V) :
    IsFamilyFree {H} G ↔ G.IsInducedSubgraphFree H.2 := by
  simp [IsFamilyFree]

@[simp]
lemma isFamilyFree_insert {H : Σ k : ℕ, SimpleGraph (Fin k)} {ℋ : FinGraphFamily}
    {V : Type*} (G : SimpleGraph V) :
    IsFamilyFree (insert H ℋ) G ↔ G.IsInducedSubgraphFree H.2 ∧ IsFamilyFree ℋ G := by
  simp [IsFamilyFree]

/-- Induced embeddings preserve $\mathcal{H}$-freeness. -/
theorem IsFamilyFree.of_embedding {ℋ : FinGraphFamily} {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hG₂ : IsFamilyFree ℋ G₂) (f : G₁ ↪g G₂) :
    IsFamilyFree ℋ G₁ :=
  fun H hH ↦ (hG₂ H hH).of_embedding f

/-- Induced subgraphs of an $\mathcal{H}$-free graph are $\mathcal{H}$-free. -/
theorem IsFamilyFree.induce {ℋ : FinGraphFamily} {V : Type*} {G : SimpleGraph V}
    (hG : IsFamilyFree ℋ G) (s : Set V) :
    IsFamilyFree ℋ (G.induce s) :=
  fun H hH ↦ (hG H hH).induce s

/-- Graph isomorphisms preserve $\mathcal{H}$-freeness. -/
theorem isFamilyFree_congr {ℋ : FinGraphFamily} {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsFamilyFree ℋ G₁ ↔ IsFamilyFree ℋ G₂ :=
  ⟨fun h H hH ↦ (e.isInducedSubgraphFree_iff_left H.2).mp (h H hH),
   fun h H hH ↦ (e.isInducedSubgraphFree_iff_left H.2).mpr (h H hH)⟩

/-- If `packFinGraph F ∈ ℋ` and `G` is $\mathcal{H}$-free, then `G` is `F`-free. -/
theorem IsFamilyFree.free_of_mem_pack {ℋ : FinGraphFamily} {V W : Type*} [Fintype W]
    {G : SimpleGraph V} {F : SimpleGraph W} (hmem : packFinGraph F ∈ ℋ) (hG : IsFamilyFree ℋ G) :
    G.IsInducedSubgraphFree F :=
  (isInducedSubgraphFree_packFinGraph G F).mp (hG (packFinGraph F) hmem)

/-- Preorder $\mathcal{H}_1 \le \mathcal{H}_2$ on graph families: every graph in $\mathcal{H}_2$
contains some graph in $\mathcal{H}_1$ as an induced subgraph. -/
def FamilyLe (ℋ₁ ℋ₂ : FinGraphFamily) : Prop :=
  ∀ H₂ ∈ ℋ₂, ∃ H₁ ∈ ℋ₁, H₁.2 ⊴ H₂.2

lemma familyLe_def (ℋ₁ ℋ₂ : FinGraphFamily) :
    FamilyLe ℋ₁ ℋ₂ = ∀ H₂ ∈ ℋ₂, ∃ H₁ ∈ ℋ₁, H₁.2 ⊴ H₂.2 := by rfl

lemma familyLe_iff {ℋ₁ ℋ₂ : FinGraphFamily} :
    FamilyLe ℋ₁ ℋ₂ ↔ ∀ H₂ ∈ ℋ₂, ∃ H₁ ∈ ℋ₁, H₁.2 ⊴ H₂.2 := by rfl

/-- Reflexivity of `FamilyLe`. -/
theorem FamilyLe.refl (ℋ : FinGraphFamily) : FamilyLe ℋ ℋ :=
  fun H hH ↦ ⟨H, hH, IsIndContained.refl H.2⟩

/-- Transitivity of `FamilyLe`. -/
theorem FamilyLe.trans {ℋ₁ ℋ₂ ℋ₃ : FinGraphFamily}
    (h₁₂ : FamilyLe ℋ₁ ℋ₂) (h₂₃ : FamilyLe ℋ₂ ℋ₃) : FamilyLe ℋ₁ ℋ₃ := by
  intro H₃ hH₃
  obtain ⟨H₂, hH₂, hle₂₃⟩ := h₂₃ H₃ hH₃
  obtain ⟨H₁, hH₁, hle₁₂⟩ := h₁₂ H₂ hH₂
  exact ⟨H₁, hH₁, hle₁₂.trans hle₂₃⟩

@[simp]
lemma familyLe_empty_right (ℋ : FinGraphFamily) : FamilyLe ℋ ∅ := by
  simp [FamilyLe]

@[simp]
lemma familyLe_singleton_right {ℋ : FinGraphFamily} {H₂ : Σ k : ℕ, SimpleGraph (Fin k)} :
    FamilyLe ℋ {H₂} ↔ ∃ H₁ ∈ ℋ, H₁.2 ⊴ H₂.2 := by
  simp [FamilyLe]

@[simp]
lemma familyLe_insert_right {ℋ₁ ℋ₂ : FinGraphFamily} {H₂ : Σ k : ℕ, SimpleGraph (Fin k)} :
    FamilyLe ℋ₁ (insert H₂ ℋ₂) ↔ (∃ H₁ ∈ ℋ₁, H₁.2 ⊴ H₂.2) ∧ FamilyLe ℋ₁ ℋ₂ := by
  simp [FamilyLe]

/-- Singleton families satisfy `{H₁} ≤ {H₂}` if and only if `H₁ ⊴ H₂`. -/
theorem familyLe_singleton_packFinGraph_iff {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    FamilyLe {packFinGraph H₁} {packFinGraph H₂} ↔ H₁ ⊴ H₂ := by
  simp

/-- If `FamilyLe ℋ₁ ℋ₂`, then every $\mathcal{H}_1$-free graph is $\mathcal{H}_2$-free. -/
theorem FamilyLe.isFamilyFree {ℋ₁ ℋ₂ : FinGraphFamily} {V : Type*} {G : SimpleGraph V}
    (hle : FamilyLe ℋ₁ ℋ₂) (hG : IsFamilyFree ℋ₁ G) : IsFamilyFree ℋ₂ G := by
  intro H₂ hH₂
  obtain ⟨H₁, hH₁, hsub⟩ := hle H₂ hH₂
  exact (hG H₁ hH₁).mono_right hsub

/-- If no member of `𝒮` is $\mathcal{H}$-free, then `FamilyLe ℋ 𝒮`. -/
theorem familyLe_of_not_isFamilyFree {ℋ 𝒮 : FinGraphFamily}
    (h : ∀ H₂ ∈ 𝒮, ¬ IsFamilyFree ℋ H₂.2) : FamilyLe ℋ 𝒮 := by
  intro H₂ hH₂
  have hnot := h H₂ hH₂
  rw [isFamilyFree_iff] at hnot
  push Not at hnot
  obtain ⟨H₁, hH₁, hnc⟩ := hnot
  rw [isInducedSubgraphFree_def] at hnc
  push Not at hnc
  exact ⟨H₁, hH₁, hnc⟩

/-- If a finite graph `F` is not $\mathcal{H}$-free, some member of `ℋ` embeds into `F`. -/
theorem exists_mem_isIndContained_of_not_isFamilyFree {ℋ : FinGraphFamily}
    {W : Type*} [Fintype W] {F : SimpleGraph W} (h : ¬ IsFamilyFree ℋ F) :
    ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph F).2 := by
  rw [isFamilyFree_iff] at h
  push Not at h
  obtain ⟨H, hH, hnc⟩ := h
  rw [isInducedSubgraphFree_def] at hnc
  push Not at hnc
  exact ⟨H, hH, (isIndContained_packFinGraph_right H.2 F).mpr hnc⟩

/-! ### 2. Vertex Parameter Chain, Isomorphism Invariance, and $h$-Index -/

/-- Fundamental chain of vertex parameters on a finite simple graph:
$\mathrm{adh}(v) \le c(N(v)) \le \alpha(N(v)) \le \deg(v)$. -/
theorem vertex_parameter_chain {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.vertexAdhesion v ≤ G.neighborComponentCount v ∧
      G.neighborComponentCount v ≤ (G.induce (G.neighborSet v)).indepNum ∧
      (G.induce (G.neighborSet v)).indepNum ≤ G.degree v :=
  ⟨G.vertexAdhesion_le_neighborComponentCount v,
   G.neighborComponentCount_le_indepNum_induce_neighborSet v,
   G.indepNum_induce_neighborSet_le_degree v⟩

/-- Graph isomorphisms preserve `(G.induce (G.neighborSet v)).indepNum`. -/
theorem indepNum_induce_neighborSet_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    (H.induce (H.neighborSet (e v))).indepNum = (G.induce (G.neighborSet v)).indepNum := by
  let isoN : G.induce (G.neighborSet v) ≃g H.induce (H.neighborSet (e v)) :=
    { toEquiv := e.mapNeighborSet v
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  exact (indepNum_congr isoN).symm

/-- Bijections preserve `{v | k ≤ p v}.ncard` when `p` commutes with `e`. -/
theorem ncard_setOf_le_congr {V W : Type*} {p : V → ℕ} {q : W → ℕ} (e : V ≃ W)
    (hpq : ∀ v, q (e v) = p v) (k : ℕ) :
    {w : W | k ≤ q w}.ncard = {v : V | k ≤ p v}.ncard := by
  have himg : e '' {v : V | k ≤ p v} = {w : W | k ≤ q w} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ by subst hvw; rwa [hpq],
           fun hw ↦ ⟨e.symm w, by rwa [← hpq, e.apply_symm_apply], e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- The $h$-index of a vertex-parameterized graph `(V, p)`: the largest integer `k` such that at
least `k` vertices `v : V` satisfy `k ≤ p v` (on finite `V`). -/
noncomputable def vertexHIndex {V : Type*} (p : V → ℕ) : ℕ :=
  sSup {k : ℕ | k ≤ {v : V | k ≤ p v}.ncard}

lemma vertexHIndex_def {V : Type*} (p : V → ℕ) :
    vertexHIndex p = sSup {k : ℕ | k ≤ {v : V | k ≤ p v}.ncard} := by rfl

private lemma bddAbove_vertexHIndex_set {V : Type*} [Finite V] (p : V → ℕ) :
    BddAbove {k : ℕ | k ≤ {v : V | k ≤ p v}.ncard} :=
  ⟨Nat.card V, fun _ hk ↦ hk.trans
    ((Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (Set.ncard_univ V))⟩

/-- Lower-bound characterization of `vertexHIndex`: `k ≤ vertexHIndex p` iff at least `k`
vertices have parameter at least `k`. -/
@[simp]
theorem le_vertexHIndex_iff {V : Type*} [Finite V] {p : V → ℕ} {k : ℕ} :
    k ≤ vertexHIndex p ↔ k ≤ {v : V | k ≤ p v}.ncard := by
  constructor
  · intro hk
    have hmem : vertexHIndex p ≤ {v : V | vertexHIndex p ≤ p v}.ncard :=
      Nat.sSup_mem ⟨0, Nat.zero_le _⟩ (bddAbove_vertexHIndex_set p)
    have hsub : {v : V | vertexHIndex p ≤ p v} ⊆ {v : V | k ≤ p v} :=
      fun _ hv ↦ le_trans hk hv
    exact hk.trans (hmem.trans (Set.ncard_le_ncard hsub))
  · exact fun hk ↦ le_csSup (bddAbove_vertexHIndex_set p) hk

/-- Upper-bound characterization of `vertexHIndex`: `vertexHIndex p ≤ c` iff fewer than `c + 1`
vertices have parameter at least `c + 1`. -/
theorem vertexHIndex_le_iff {V : Type*} [Finite V] {p : V → ℕ} {c : ℕ} :
    vertexHIndex p ≤ c ↔ {v : V | c + 1 ≤ p v}.ncard < c + 1 := by
  rw [← not_iff_not]
  push Not
  exact le_vertexHIndex_iff

/-- Two-constant threshold boundedness is equivalent to single-constant threshold boundedness. -/
theorem exists_two_bounds_iff_exists_equal_bound {α : Type*} (p : α → ℕ → ℕ)
    (hanti : ∀ a {k₁ k₂ : ℕ}, k₁ ≤ k₂ → p a k₂ ≤ p a k₁) :
    (∃ c₁ c₂ : ℕ, ∀ a, p a c₁ < c₂) ↔ ∃ c : ℕ, ∀ a, p a c < c := by
  constructor
  · rintro ⟨c₁, c₂, hc⟩
    refine ⟨c₁ + c₂ + 1, fun a ↦ ?_⟩
    have hle : p a (c₁ + c₂ + 1) ≤ p a c₁ := hanti a (by omega)
    have hlt := hc a
    omega
  · rintro ⟨c, hc⟩
    exact ⟨c, c, hc⟩

/-- Uniform boundedness of `vertexHIndex` over an arbitrary indexing family is equivalent to the
two-constant bound `∃ c₁ c₂, ∀ a, #{v : c₁ ≤ p a v} < c₂`. -/
theorem bounded_vertexHIndex_iff_exists_two_bounds {α : Type*} {V : α → Type*}
    [∀ a, Finite (V a)] (p : ∀ a, V a → ℕ) :
    (∃ c : ℕ, ∀ a, vertexHIndex (p a) ≤ c) ↔
      ∃ c₁ c₂ : ℕ, ∀ a, {v : V a | c₁ ≤ p a v}.ncard < c₂ := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c + 1, c + 1, fun a ↦ (vertexHIndex_le_iff).mp (hc a)⟩
  · rintro ⟨c₁, c₂, hc⟩
    refine ⟨c₁ + c₂, fun a ↦ (vertexHIndex_le_iff).mpr ?_⟩
    have hsub : {v : V a | c₁ + c₂ + 1 ≤ p a v} ⊆ {v : V a | c₁ ≤ p a v} :=
      fun _ (hv : c₁ + c₂ + 1 ≤ _) ↦ show c₁ ≤ _ by omega
    exact lt_of_le_of_lt (Set.ncard_le_ncard hsub) ((hc a).trans_le (by omega))

/-! ### 3. Connected-Component Parameter Preservation and Disjoint-Copy Embeddings -/

/-- Every connected component of `G` induces a connected graph. -/
theorem connected_induce_connectedComponent_supp {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) : (G.induce C.supp).Connected := by
  classical
  obtain ⟨v, rfl⟩ := C.exists_rep
  refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
           nonempty := ⟨⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩ }
  have hxy : G.Reachable x y := ConnectedComponent.eq.mp
    (((ConnectedComponent.mem_supp_iff _ _).mp hx).trans
      ((ConnectedComponent.mem_supp_iff _ _).mp hy).symm)
  obtain ⟨p⟩ := hxy
  have hsupp : ∀ z ∈ p.support, z ∈ (G.connectedComponentMk v).supp := fun z hz ↦
    (ConnectedComponent.mem_supp_iff _ _).mpr
      ((ConnectedComponent.eq.mpr (p.takeUntil z hz).reachable.symm).trans
        ((ConnectedComponent.mem_supp_iff _ _).mp hx))
  exact ⟨p.induce (G.connectedComponentMk v).supp hsupp⟩

/-- Canonical isomorphism between `(G.induce C.supp).induce ((G.induce C.supp).neighborSet v)` and
`G.induce (G.neighborSet v.1)` for a vertex `v` in connected component `C`. -/
def induceNeighborSetComponentIso {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (v : C.supp) :
    (G.induce C.supp).induce ((G.induce C.supp).neighborSet v) ≃g G.induce (G.neighborSet v.1) where
  toEquiv :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      invFun := fun w ↦ ⟨⟨w.1, by
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.eq.mpr w.2.reachable.symm).trans
          ((ConnectedComponent.mem_supp_iff _ _).mp v.2)⟩, w.2⟩
      left_inv := fun u ↦ by ext; rfl
      right_inv := fun w ↦ by ext; rfl }
  map_rel_iff' := Iff.rfl

/-- Degree in `G.induce C.supp` agrees with degree in `G`. -/
theorem degree_induce_connectedComponent_supp {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [DecidablePred (· ∈ C.supp)] (v : C.supp) :
    (G.induce C.supp).degree v = G.degree v.1 := by
  refine G.degree_induce_of_neighborSet_subset fun w hw ↦ ?_
  rw [ConnectedComponent.mem_supp_iff]
  exact (ConnectedComponent.eq.mpr hw.reachable.symm).trans
    ((ConnectedComponent.mem_supp_iff _ _).mp v.2)

/-- Local independence number $\alpha(N(v))$ in `G.induce C.supp` agrees with `G`. -/
theorem indepNum_neighborSet_induce_connectedComponent_supp {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (v : C.supp) :
    ((G.induce C.supp).induce ((G.induce C.supp).neighborSet v)).indepNum =
      (G.induce (G.neighborSet v.1)).indepNum :=
  indepNum_congr (induceNeighborSetComponentIso G C v)

/-- Local component count $c(N(v))$ in `G.induce C.supp` agrees with `G`. -/
theorem neighborComponentCount_induce_connectedComponent_supp {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (v : C.supp) :
    (G.induce C.supp).neighborComponentCount v = G.neighborComponentCount v.1 := by
  rw [neighborComponentCount_def, neighborComponentCount_def]
  exact Nat.card_congr (induceNeighborSetComponentIso G C v).connectedComponentEquiv

private lemma liftReachable_induce_compl {V : Type*} {G : SimpleGraph V}
    {C : G.ConnectedComponent} {v : C.supp} {a b : ({v.1}ᶜ : Set V)}
    (q : (G.induce ({v.1}ᶜ : Set V)).Walk a b) (ha : a.1 ∈ C.supp) (hb : b.1 ∈ C.supp) :
    ((G.induce C.supp).induce ({v}ᶜ : Set C.supp)).Reachable
      ⟨⟨a.1, ha⟩, fun h ↦ a.2 (congrArg Subtype.val h)⟩
      ⟨⟨b.1, hb⟩, fun h ↦ b.2 (congrArg Subtype.val h)⟩ := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons u w z huw r ih =>
    have hw : w.1 ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      have hadjG : G.Adj u.1 w.1 := huw
      exact (ConnectedComponent.eq.mpr hadjG.reachable.symm).trans
        ((ConnectedComponent.mem_supp_iff C u.1).mp ha)
    have hadj1 : ((G.induce C.supp).induce ({v}ᶜ : Set C.supp)).Adj
        ⟨⟨u.1, ha⟩, fun h ↦ u.2 (congrArg Subtype.val h)⟩
        ⟨⟨w.1, hw⟩, fun h ↦ w.2 (congrArg Subtype.val h)⟩ := huw
    exact hadj1.reachable.trans (ih hw hb)

/-- Vertex adhesion $\mathrm{adh}(v)$ in `G.induce C.supp` agrees with `G`. -/
theorem vertexAdhesion_induce_connectedComponent_supp {V : Type*} [Finite V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) (v : C.supp) :
    (G.induce C.supp).vertexAdhesion v = G.vertexAdhesion v.1 := by
  classical
  rw [(connected_induce_connectedComponent_supp C).vertexAdhesion_eq,
    G.vertexAdhesion_eq_natCard_fiber]
  have hCv : G.connectedComponentMk v.1 = C := (ConnectedComponent.mem_supp_iff C v.1).mp v.2
  rw [hCv]
  let f : ((G.induce C.supp).induce ({v}ᶜ : Set C.supp)) →g (G.induce ({v.1}ᶜ : Set V)) :=
    { toFun := fun x ↦ ⟨x.1.1, fun hx ↦ x.2 (Subtype.ext hx)⟩
      map_rel' := fun hab ↦ hab }
  have hmap : ∀ D : ((G.induce C.supp).induce ({v}ᶜ : Set C.supp)).ConnectedComponent,
      (D.map f).map (Embedding.induce ({v.1}ᶜ : Set V)).toHom = C := by
    refine ConnectedComponent.ind fun x ↦ ?_
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk]
    exact (ConnectedComponent.mem_supp_iff C x.1.1).mp x.1.2
  have hinj : Function.Injective
      (fun D : ((G.induce C.supp).induce ({v}ᶜ : Set C.supp)).ConnectedComponent ↦ D.map f) := by
    refine ConnectedComponent.ind₂ fun x y hxy ↦ ?_
    dsimp only at hxy
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk, ConnectedComponent.eq] at hxy
    rw [ConnectedComponent.eq]
    obtain ⟨p⟩ := hxy
    exact liftReachable_induce_compl p x.1.2 y.1.2
  have hsurj : Function.Surjective
      (fun D : ((G.induce C.supp).induce ({v}ᶜ : Set C.supp)).ConnectedComponent ↦
        (⟨D.map f, hmap D⟩ :
          {E : (G.induce ({v.1}ᶜ : Set V)).ConnectedComponent //
            E.map (Embedding.induce ({v.1}ᶜ : Set V)).toHom = C})) := by
    rintro ⟨E, hE⟩
    revert hE
    refine ConnectedComponent.ind (fun y hE ↦ ?_) E
    rw [ConnectedComponent.map_mk] at hE
    have hy : y.1 ∈ C.supp := (ConnectedComponent.mem_supp_iff C y.1).mpr hE
    refine ⟨((G.induce C.supp).induce ({v}ᶜ : Set C.supp)).connectedComponentMk
      ⟨⟨y.1, hy⟩, fun h ↦ y.2 (congrArg Subtype.val h)⟩, ?_⟩
    ext
    rfl
  exact Nat.card_congr (Equiv.ofBijective (fun D ↦ ⟨D.map f, hmap D⟩)
    ⟨fun D₁ D₂ h ↦ hinj (congrArg Subtype.val h), hsurj⟩)

/-- If `n` pairwise distinct connected components of `G` each contain `H` as an induced subgraph,
then `n` disjoint copies `(⊥ : SimpleGraph (Fin n)) □ H` embed into `G` as an induced subgraph. -/
theorem isIndContained_disjointCopies_of_components {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n : ℕ} {C : Fin n → G.ConnectedComponent} (hC : Function.Injective C)
    (hH : ∀ i : Fin n, H ⊴ G.induce (C i).supp) :
    ((⊥ : SimpleGraph (Fin n)) □ H) ⊴ G := by
  have hex : ∀ i : Fin n, ∃ emb : H ↪g G.induce (C i).supp, True :=
    fun i ↦ let ⟨emb⟩ := hH i; ⟨emb, trivial⟩
  choose emb _ using hex
  refine ⟨{
    toFun := fun p ↦ (emb p.1 p.2).1
    inj' := fun ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ h ↦ by
      dsimp only at h
      have hcomp : C i₁ = C i₂ := by
        have h₁ := (ConnectedComponent.mem_supp_iff (C i₁) _).mp (emb i₁ w₁).2
        have h₂ := (ConnectedComponent.mem_supp_iff (C i₂) _).mp (emb i₂ w₂).2
        rw [h] at h₁
        exact h₁.symm.trans h₂
      have hi : i₁ = i₂ := hC hcomp
      subst hi
      have hw : w₁ = w₂ := (emb i₁).injective (Subtype.ext h)
      rw [hw]
    map_rel_iff' := fun {p₁ p₂} ↦ by
      rcases p₁ with ⟨i₁, w₁⟩
      rcases p₂ with ⟨i₂, w₂⟩
      rw [boxProd_adj]
      simp only [bot_adj, false_and, false_or]
      constructor
      · intro hadj
        have hcomp : C i₁ = C i₂ := by
          have h₁ := (ConnectedComponent.mem_supp_iff (C i₁) _).mp (emb i₁ w₁).2
          have h₂ := (ConnectedComponent.mem_supp_iff (C i₂) _).mp (emb i₂ w₂).2
          exact h₁.symm.trans ((ConnectedComponent.eq.mpr hadj.reachable).trans h₂)
        have hi : i₁ = i₂ := hC hcomp
        subst hi
        exact ⟨(emb i₁).map_rel_iff.mp hadj, rfl⟩
      · rintro ⟨hw, rfl⟩
        exact (emb i₁).map_rel_iff.mpr hw }⟩

/-- `n` disjoint copies of $P_3$ embed as an induced subgraph into $P_{4n}$. -/
theorem isIndContained_disjointCopies_pathGraph_three (n : ℕ) :
    ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3) ⊴ pathGraph (4 * n) := by
  let fn : Fin n × Fin 3 → Fin (4 * n) := fun p ↦ ⟨4 * p.1.val + p.2.val, by omega⟩
  refine ⟨{
    toFun := fn
    inj' := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
      have hval : 4 * i₁.val + j₁.val = 4 * i₂.val + j₂.val := congrArg Fin.val h
      have hj1 := j₁.isLt; have hj2 := j₂.isLt
      have hi : i₁.val = i₂.val := by omega
      have hj : j₁.val = j₂.val := by omega
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)
    map_rel_iff' := fun {p₁ p₂} ↦ by
      rcases p₁ with ⟨i₁, j₁⟩
      rcases p₂ with ⟨i₂, j₂⟩
      change (pathGraph (4 * n)).Adj (fn (i₁, j₁)) (fn (i₂, j₂)) ↔ _
      rw [boxProd_adj, pathGraph_adj]
      simp only [bot_adj, false_and, false_or, pathGraph_adj, fn]
      have hj1 := j₁.isLt; have hj2 := j₂.isLt
      constructor
      · intro h
        have hi : i₁.val = i₂.val := by omega
        exact ⟨by omega, Fin.ext hi⟩
      · rintro ⟨hj, rfl⟩
        omega }⟩

/-! ### 4. Introductory Ramsey Results and Extraction Interfaces -/

/-- Canonical isomorphism between `starGraph (0 : Fin (n + 1))` and
`completeBipartiteGraph (Fin 1) (Fin n)`. -/
def starGraphIsoCompleteBipartite (n : ℕ) :
    starGraph (0 : Fin (n + 1)) ≃g completeBipartiteGraph (Fin 1) (Fin n) where
  toEquiv :=
    { toFun := Fin.cases (Sum.inl 0) (fun i ↦ Sum.inr i)
      invFun := Sum.elim (fun _ ↦ 0) Fin.succ
      left_inv := fun x ↦ by refine Fin.cases ?_ ?_ x <;> simp
      right_inv := fun y ↦ by
        rcases y with a | b
        · simp [Subsingleton.elim a 0]
        · simp }
  map_rel_iff' := fun {x y} ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) x <;> refine Fin.cases ?_ (fun j ↦ ?_) y
    · simp
    · simp [starGraph_adj, (Fin.succ_ne_zero _).symm]
    · simp [starGraph_adj, Fin.succ_ne_zero]
    · simp [starGraph_adj, Fin.succ_ne_zero]

/-- Two-color clique/independent-set extraction from `cliqueRamsey s t`: for any injective map
`u : Fin (cliqueRamsey s t) ↪ V`, there exists either an `s`-element clique or a `t`-element
independent set among the images of `u`. -/
theorem exists_clique_or_indep_of_cliqueRamsey {V : Type*} (G : SimpleGraph V) (s t : ℕ)
    (u : Fin (cliqueRamsey s t) ↪ V) :
    (∃ f : Fin s ↪ Fin (cliqueRamsey s t), ∀ i j : Fin s, i ≠ j → G.Adj (u (f i)) (u (f j))) ∨
      (∃ g : Fin t ↪ Fin (cliqueRamsey s t),
        ∀ i j : Fin t, i ≠ j → ¬ G.Adj (u (g i)) (u (g j))) := by
  classical
  let C : TopEdgeLabeling (Fin (cliqueRamsey s t)) (Fin 2) :=
    EdgeLabeling.mk (fun i j _ ↦ if G.Adj (u i) (u j) then 0 else 1)
      (fun i j _ ↦ by simp [adj_comm])
  rcases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_cliqueRamsey s t) C with h0 | h1
  · obtain ⟨f⟩ := h0
    refine Or.inl ⟨f.toEmbedding, fun i j hij ↦ ?_⟩
    obtain ⟨_, hC⟩ := (TopEdgeLabeling.labelGraph_adj (f i) (f j)).mp (f.toHom.map_rel hij)
    rw [EdgeLabeling.get_mk] at hC
    simp only [ite_eq_left_iff, one_ne_zero, imp_false, Classical.not_not] at hC
    exact hC
  · obtain ⟨g⟩ := h1
    refine Or.inr ⟨g.toEmbedding, fun i j hij hadj ↦ ?_⟩
    obtain ⟨_, hC⟩ := (TopEdgeLabeling.labelGraph_adj (g i) (g j)).mp (g.toHom.map_rel hij)
    rw [EdgeLabeling.get_mk] at hC
    simp only [ite_eq_right_iff, zero_ne_one, imp_false] at hC
    exact hC hadj

/-- Order-preserving multicolor Ramsey extraction: for any finite color type `κ`, target size
`k : ℕ`, and upper-triangular coloring `col : ∀ i j : Fin N, i < j → κ` on
`N = multicolorCliqueRamsey (fun _ : κ ↦ k)`, there exists a color `c : κ` and a strictly monotone
embedding `e : Fin k ↪o Fin N` on which every pair `a < b` has color `c`. -/
theorem exists_orderEmb_monochromatic_of_multicolorCliqueRamsey {κ : Type*} [Finite κ] (k : ℕ)
    (col : ∀ i j : Fin (multicolorCliqueRamsey (fun _ : κ ↦ k)), i < j → κ) :
    ∃ (c : κ) (e : Fin k ↪o Fin (multicolorCliqueRamsey (fun _ : κ ↦ k))),
      ∀ ⦃a b : Fin k⦄ (hab : a < b), col (e a) (e b) (e.strictMono hab) = c := by
  let N := multicolorCliqueRamsey (fun _ : κ ↦ k)
  let C : TopEdgeLabeling (Fin N) κ :=
    EdgeLabeling.mk
      (fun i j hij ↦ if hlt : i < j then col i j hlt
        else col j i (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm))
      (fun i j hij ↦ by
        by_cases hlt : i < j
        · have hgt : ¬ j < i := asymm hlt
          simp [hlt, hgt]
        · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
          simp [hlt, hgt])
  obtain ⟨c, ⟨f⟩⟩ := (isEdgeRamsey_iff).mp
    (isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : κ ↦ k)) C
  let S : Finset (Fin N) := Finset.univ.map f.toEmbedding
  have hScard : S.card = k := by simp [S]
  let e : Fin k ↪o Fin N := S.orderEmbOfFin hScard
  refine ⟨c, e, fun a b hab ↦ ?_⟩
  have hea : e a ∈ S := S.orderEmbOfFin_mem hScard a
  have heb : e b ∈ S := S.orderEmbOfFin_mem hScard b
  obtain ⟨ia, _, hia⟩ := Finset.mem_map.mp hea
  obtain ⟨ib, _, hib⟩ := Finset.mem_map.mp heb
  have hne_ab : e a ≠ e b := ne_of_lt (e.strictMono hab)
  have hne_i : ia ≠ ib := fun h ↦ hne_ab (by rw [← hia, ← hib, h])
  have hadj : (C.labelGraph c).Adj (e a) (e b) := by
    rw [← hia, ← hib]
    exact f.toHom.map_rel hne_i
  obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (e a) (e b)).mp hadj
  have hlt_ab : e a < e b := e.strictMono hab
  rw [EdgeLabeling.get_mk] at hget
  split_ifs at hget
  exact hget

/-- Multicolor Ramsey's theorem: for any positive integers `m, n ≥ 1`, there exists a least
positive integer `R` (`multicolorCliqueRamsey (fun _ : Fin m ↦ n)`) such that every `m`-coloring
of the edges of $K_R$ admits a monochromatic clique of order `n`. -/
theorem ramsey_multicolor_clique {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ R : ℕ, IsLeast
      {R' : ℕ | 1 ≤ R' ∧ ∀ C : TopEdgeLabeling (Fin R') (Fin m),
        ∃ (c : Fin m) (S : Finset (Fin R')), S.card = n ∧
          ∀ ⦃u v : Fin R'⦄, u ∈ S → v ∈ S → (h : u ≠ v) → C.get u v h = c} R := by
  let R := multicolorCliqueRamsey (fun _ : Fin m ↦ n)
  have hiff : ∀ R' : ℕ,
      (∀ C : TopEdgeLabeling (Fin R') (Fin m),
        ∃ (c : Fin m) (S : Finset (Fin R')), S.card = n ∧
          ∀ ⦃u v : Fin R'⦄, u ∈ S → v ∈ S → (h : u ≠ v) → C.get u v h = c) ↔
        (⊤ : SimpleGraph (Fin R')).IsEdgeRamsey (fun _ : Fin m ↦ (⊤ : SimpleGraph (Fin n))) := by
    intro R'
    rw [isEdgeRamsey_iff]
    constructor
    · intro h C
      obtain ⟨c, S, hcard, hmono⟩ := h C
      have heqv : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
      refine ⟨c, ⟨⟨{ toFun := fun i ↦ (heqv i).1, map_rel' := ?_ },
        fun i j hij ↦ heqv.injective (Subtype.ext hij)⟩⟩⟩
      intro i j hij
      have hne : (heqv i).1 ≠ (heqv j).1 := fun h ↦ hij (heqv.injective (Subtype.ext h))
      exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hne, hmono (heqv i).2 (heqv j).2 hne⟩
    · intro h C
      obtain ⟨c, ⟨f⟩⟩ := h C
      refine ⟨c, Finset.univ.map f.toEmbedding, by simp, fun u v hu hv huv ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
      have hij : i ≠ j := fun h ↦ huv (congrArg f h)
      have hadj : (C.labelGraph c).Adj (f i) (f j) := f.toHom.map_rel hij
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp hadj
      exact hget
  have hR_pos : 1 ≤ R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    have hram := (isEdgeRamsey_iff).mp
      (isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin m ↦ n))
    rw [show multicolorCliqueRamsey (fun _ : Fin m ↦ n) = 0 from hR0] at hram
    obtain ⟨_, ⟨f⟩⟩ := hram (EdgeLabeling.mk (fun a _ ↦ a.elim0) (fun a _ _ ↦ a.elim0))
    exact (f ⟨0, hn⟩).elim0
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨R, ⟨hR_pos, (hiff R).mpr (isEdgeRamsey_top_multicolorCliqueRamsey _)⟩, ?_⟩
  rintro R' ⟨_, hR'⟩
  exact (multicolorCliqueRamsey_le_iff).mpr ((hiff R').mp hR')

/-- Connected Ramsey proposition: for every positive integer `n`, there exists a positive integer
`N₀` such that every finite connected graph on at least `N₀` vertices contains $P_n$, $K_n$, or
$K_{1,n}$ as an induced subgraph. -/
theorem diestel_connected_ramsey.{u} {n : ℕ} (hn : 1 ≤ n) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → N₀ ≤ Fintype.card V →
      pathGraph n ⊴ G ∨ (⊤ : SimpleGraph (Fin n)) ⊴ G ∨
        completeBipartiteGraph (Fin 1) (Fin n) ⊴ G := by
  obtain ⟨N₀, hN₀, hbound⟩ := exists_connectedRamsey_bound.{u} n hn
  refine ⟨N₀, hN₀, fun {V} _ G hConn hcard ↦ ?_⟩
  rcases hbound G hConn (by simpa using hcard) with hP | hK | hS
  · exact Or.inl hP
  · exact Or.inr (Or.inl hK)
  · obtain ⟨f⟩ := hS
    exact Or.inr (Or.inr ⟨f.comp (starGraphIsoCompleteBipartite n).symm.toEmbedding⟩)

end Papers.arxiv_2305_01909
