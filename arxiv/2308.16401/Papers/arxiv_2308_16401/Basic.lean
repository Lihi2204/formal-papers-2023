module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoko Chisaki, Ryoh Fuji-Hara, Nobuko
   Miyamoto, "Optimality and Constructions of Spanning Bipartite Block Designs",
   arXiv:2308.16401 (v1), https://arxiv.org/abs/2308.16401v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Spanning Bipartite Block Designs, Design Matrices, and Information Matrices

This module formalizes under standard Lean axioms the foundational definitions, matrix-block
equivalences, Kronecker information matrix structure, statistical linear model, concrete benchmark
examples, and multi-layer neural network connection-mask properties for spanning bipartite block
designs (SBBDs) on complete bipartite graphs `completeBipartiteGraph V₁ V₂`.

## Main declarations

- **Bipartite and spanning bipartite blocks**:
  `Papers.arxiv_2308_16401.IsBipartiteBlock`,
  `Papers.arxiv_2308_16401.bipartiteBlockSpanningSubgraphEquiv`,
  `Papers.arxiv_2308_16401.IsSpanningBipartiteBlock`,
  `Papers.arxiv_2308_16401.isSpanningBipartiteBlock_iff_incident_all`,
  `Papers.arxiv_2308_16401.isSpanningBipartiteBlock_iff_degree_pos`.
- **SBBD parameters and block-level predicates**:
  `Papers.arxiv_2308_16401.SBBDParams`, `Papers.arxiv_2308_16401.IsSBBDStar`,
  `Papers.arxiv_2308_16401.IsSBBD`, `Papers.arxiv_2308_16401.IsSBBDStarWithParams`,
  `Papers.arxiv_2308_16401.IsSBBDWithParams`, `Papers.arxiv_2308_16401.IsSBBDStar.mu_le_card`,
  `Papers.arxiv_2308_16401.IsSBBDStar.lam12_le_mu`,
  `Papers.arxiv_2308_16401.IsSBBDStar.lam21_le_mu`,
  `Papers.arxiv_2308_16401.IsSBBDStar.lam22_le_mu`.
- **Design matrices, partitioned submatrices, and double completely symmetric Gram matrices**:
  `Papers.arxiv_2308_16401.designMatrix`, `Papers.arxiv_2308_16401.lexDesignMatrix`,
  `Papers.arxiv_2308_16401.IsZeroOneMatrix`, `Papers.arxiv_2308_16401.blocksOfMatrix`,
  `Papers.arxiv_2308_16401.designSubmatrix`,
  `Papers.arxiv_2308_16401.HasMatrixSpanningCondition`,
  `Papers.arxiv_2308_16401.HasMatrixGramConditions`,
  `Papers.arxiv_2308_16401.IsMatrixSBBDStar`, `Papers.arxiv_2308_16401.IsMatrixSBBD`,
  `Papers.arxiv_2308_16401.allOnesMatrix`, `Papers.arxiv_2308_16401.completelySymmetricMatrix`,
  `Papers.arxiv_2308_16401.doubleCompletelySymmetricMatrix`,
  `Papers.arxiv_2308_16401.isMatrixSBBDStar_iff_gram_eq`,
  `Papers.arxiv_2308_16401.IsSBBDStar.gram_designMatrix_eq`.
- **Statistical model, concrete examples, non-spanning separation, and DropConnect masks**:
  `Papers.arxiv_2308_16401.IsInteractionEffectVec`,
  `Papers.arxiv_2308_16401.linearModelResponse`, `Papers.arxiv_2308_16401.example11Matrix`,
  `Papers.arxiv_2308_16401.example21Matrix`,
  `Papers.arxiv_2308_16401.isMatrixSBBD_example21Matrix`,
  `Papers.arxiv_2308_16401.nonSpanningSBBDStarExample`,
  `Papers.arxiv_2308_16401.networkEmpiricalLoss`,
  `Papers.arxiv_2308_16401.IsMultiLayerBipartiteMask`,
  `Papers.arxiv_2308_16401.IsMultiLayerSpanningMask`,
  `Papers.arxiv_2308_16401.dropConnectIsolatedTargetExample`.

## Source correspondence

Corresponds to `arXiv:2308.16401v1` (`SBBD.tex`), Section 1 (,
, and the $v_1 = 2, v_2 = 3$ introductory example), Section 2 (,
, conditions (i)--(v) and (I)--(V), double completely symmetric information
matrix, , and the non-spanning $\mathrm{SBBD}^*$ remark), and Section 5 (empirical
squared-error objective and SBBD layerwise connection sparsification versus DropConnect).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2308_16401

/-! ### 1. Canonical Bipartite and Spanning Bipartite Subgraph Carriers -/

section BipartiteBlocks

/-- A simple graph `B` on `V₁ ⊕ V₂` is a *bipartite block* if `B ≤ completeBipartiteGraph V₁ V₂`. -/
def IsBipartiteBlock (V₁ V₂ : Type*) (B : SimpleGraph (V₁ ⊕ V₂)) : Prop :=
  B ≤ completeBipartiteGraph V₁ V₂

theorem isBipartiteBlock_def (V₁ V₂ : Type*) (B : SimpleGraph (V₁ ⊕ V₂)) :
    IsBipartiteBlock V₁ V₂ B = (B ≤ completeBipartiteGraph V₁ V₂) := rfl

@[simp, grind =] theorem isBipartiteBlock_iff {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)} :
    IsBipartiteBlock V₁ V₂ B ↔ B ≤ completeBipartiteGraph V₁ V₂ := Iff.rfl

/-- A bipartite block on `V₁ ⊕ V₂` has no edges within the left vertex part `V₁`. -/
theorem IsBipartiteBlock.not_adj_inl_inl {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)}
    (hB : IsBipartiteBlock V₁ V₂ B) (i i' : V₁) : ¬ B.Adj (Sum.inl i) (Sum.inl i') := by
  intro hadj; have hcb := hB hadj; simp at hcb

/-- A bipartite block on `V₁ ⊕ V₂` has no edges within the right vertex part `V₂`. -/
theorem IsBipartiteBlock.not_adj_inr_inr {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)}
    (hB : IsBipartiteBlock V₁ V₂ B) (j j' : V₂) : ¬ B.Adj (Sum.inr j) (Sum.inr j') := by
  intro hadj; have hcb := hB hadj; simp at hcb

/-- `B ≤ completeBipartiteGraph V₁ V₂` holds iff `B` has no edges within `V₁` or within `V₂`. -/
theorem le_completeBipartiteGraph_iff {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)} :
    B ≤ completeBipartiteGraph V₁ V₂ ↔
      (∀ i i' : V₁, ¬ B.Adj (Sum.inl i) (Sum.inl i')) ∧
        ∀ j j' : V₂, ¬ B.Adj (Sum.inr j) (Sum.inr j') := by
  refine ⟨fun hB ↦ ⟨IsBipartiteBlock.not_adj_inl_inl hB, IsBipartiteBlock.not_adj_inr_inr hB⟩, ?_⟩
  rintro ⟨hL, hR⟩ (i | j) (i' | j') hadj
  · exact False.elim (hL i i' hadj)
  · simp
  · simp
  · exact False.elim (hR j j' hadj)

/-- Characterization of `IsBipartiteBlock` via absence of intra-part adjacencies. -/
theorem isBipartiteBlock_iff_no_same_part_adj {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)} :
    IsBipartiteBlock V₁ V₂ B ↔
      (∀ i i' : V₁, ¬ B.Adj (Sum.inl i) (Sum.inl i')) ∧
        ∀ j j' : V₂, ¬ B.Adj (Sum.inr j) (Sum.inr j') := le_completeBipartiteGraph_iff

/-- `B ≤ completeBipartiteGraph V₁ V₂` iff every edge in `B.edgeSet` joins `Sum.inl i` and
`Sum.inr j` for some `i : V₁` and `j : V₂`. -/
theorem le_completeBipartiteGraph_iff_edgeSet {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)} :
    B ≤ completeBipartiteGraph V₁ V₂ ↔
      ∀ e ∈ B.edgeSet, ∃ (i : V₁) (j : V₂), e = s(Sum.inl i, Sum.inr j) := by
  rw [le_completeBipartiteGraph_iff]
  constructor
  · rintro ⟨hL, hR⟩ e he
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases u with i | j <;> rcases w with i' | j'
      · exact False.elim (hL i i' he)
      · exact ⟨i, j', rfl⟩
      · exact ⟨i', j, Sym2.eq_swap⟩
      · exact False.elim (hR j j' he)
  · intro hedge
    refine ⟨fun i i' hadj ↦ ?_, fun j j' hadj ↦ ?_⟩
    · obtain ⟨_, _, hsym⟩ := hedge s(Sum.inl i, Sum.inl i') hadj
      rcases Sym2.eq_iff.mp hsym with ⟨_, hc⟩ | ⟨hc, _⟩ <;> exact Sum.inl_ne_inr hc
    · obtain ⟨_, _, hsym⟩ := hedge s(Sum.inr j, Sum.inr j') hadj
      rcases Sym2.eq_iff.mp hsym with ⟨hc, _⟩ | ⟨_, hc⟩ <;> exact Sum.inr_ne_inl hc

/-- Canonical equivalence between bipartite blocks `B ≤ completeBipartiteGraph V₁ V₂` and
vertex-spanning subgraphs `{H : (completeBipartiteGraph V₁ V₂).Subgraph // H.IsSpanning}`. -/
def bipartiteBlockSpanningSubgraphEquiv (V₁ V₂ : Type*) :
    {B : SimpleGraph (V₁ ⊕ V₂) // IsBipartiteBlock V₁ V₂ B} ≃
      {H : (completeBipartiteGraph V₁ V₂).Subgraph // H.IsSpanning} where
  toFun B := ⟨{ verts := Set.univ, Adj := B.1.Adj, symm := B.1.symm,
                adj_sub := fun hadj ↦ B.2 hadj, edge_vert := fun _ ↦ Set.mem_univ _ },
              fun _ ↦ Set.mem_univ _⟩
  invFun H := ⟨H.1.spanningCoe, H.1.spanningCoe_le⟩
  left_inv B := by ext u w; rfl
  right_inv H := by
    apply Subtype.ext; ext v w
    · exact ⟨fun _ ↦ H.2 v, fun _ ↦ Set.mem_univ v⟩
    · rfl

theorem bipartiteBlockSpanningSubgraphEquiv_def (V₁ V₂ : Type*)
    (B : {B : SimpleGraph (V₁ ⊕ V₂) // IsBipartiteBlock V₁ V₂ B}) :
    (bipartiteBlockSpanningSubgraphEquiv V₁ V₂ B).1 =
      { verts := Set.univ, Adj := B.1.Adj, symm := B.1.symm,
        adj_sub := fun hadj ↦ B.2 hadj, edge_vert := fun _ ↦ Set.mem_univ _ } := rfl

@[simp, grind =] theorem bipartiteBlockSpanningSubgraphEquiv_apply_adj {V₁ V₂ : Type*}
    (B : {B : SimpleGraph (V₁ ⊕ V₂) // IsBipartiteBlock V₁ V₂ B}) (u w : V₁ ⊕ V₂) :
    ((bipartiteBlockSpanningSubgraphEquiv V₁ V₂ B).1).Adj u w ↔ B.1.Adj u w := Iff.rfl

@[simp, grind =] theorem bipartiteBlockSpanningSubgraphEquiv_symm_apply {V₁ V₂ : Type*}
    (H : {H : (completeBipartiteGraph V₁ V₂).Subgraph // H.IsSpanning}) :
    ((bipartiteBlockSpanningSubgraphEquiv V₁ V₂).symm H).1 = H.1.spanningCoe := rfl

/-- A simple graph `B` on `V₁ ⊕ V₂` is a *spanning bipartite block* (SB-block) if
`B ≤ completeBipartiteGraph V₁ V₂` and every vertex in `V₁` and `V₂` has an incident edge in `B`. -/
def IsSpanningBipartiteBlock (V₁ V₂ : Type*) (B : SimpleGraph (V₁ ⊕ V₂)) : Prop :=
  B ≤ completeBipartiteGraph V₁ V₂ ∧ (∀ i : V₁, ∃ j : V₂, B.Adj (Sum.inl i) (Sum.inr j)) ∧
    ∀ j : V₂, ∃ i : V₁, B.Adj (Sum.inl i) (Sum.inr j)

theorem isSpanningBipartiteBlock_def (V₁ V₂ : Type*) (B : SimpleGraph (V₁ ⊕ V₂)) :
    IsSpanningBipartiteBlock V₁ V₂ B =
      (B ≤ completeBipartiteGraph V₁ V₂ ∧ (∀ i : V₁, ∃ j : V₂, B.Adj (Sum.inl i) (Sum.inr j)) ∧
        ∀ j : V₂, ∃ i : V₁, B.Adj (Sum.inl i) (Sum.inr j)) := rfl

@[simp, grind =] theorem isSpanningBipartiteBlock_iff {V₁ V₂ : Type*}
    {B : SimpleGraph (V₁ ⊕ V₂)} :
    IsSpanningBipartiteBlock V₁ V₂ B ↔
      B ≤ completeBipartiteGraph V₁ V₂ ∧ (∀ i : V₁, ∃ j : V₂, B.Adj (Sum.inl i) (Sum.inr j)) ∧
        ∀ j : V₂, ∃ i : V₁, B.Adj (Sum.inl i) (Sum.inr j) := Iff.rfl

/-- Every spanning bipartite block is a bipartite block. -/
theorem IsSpanningBipartiteBlock.isBipartiteBlock {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)}
    (hB : IsSpanningBipartiteBlock V₁ V₂ B) : IsBipartiteBlock V₁ V₂ B := hB.1

/-- Every spanning bipartite block is a subgraph of `completeBipartiteGraph V₁ V₂`. -/
theorem IsSpanningBipartiteBlock.le_completeBipartiteGraph {V₁ V₂ : Type*}
    {B : SimpleGraph (V₁ ⊕ V₂)} (hB : IsSpanningBipartiteBlock V₁ V₂ B) :
    B ≤ completeBipartiteGraph V₁ V₂ := hB.1

/-- In a spanning bipartite block, every left vertex `i : V₁` is adjacent to some right vertex. -/
theorem IsSpanningBipartiteBlock.exists_adj_inr {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)}
    (hB : IsSpanningBipartiteBlock V₁ V₂ B) (i : V₁) :
    ∃ j : V₂, B.Adj (Sum.inl i) (Sum.inr j) := hB.2.1 i

/-- In a spanning bipartite block, every right vertex `j : V₂` is adjacent to some left vertex. -/
theorem IsSpanningBipartiteBlock.exists_adj_inl {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)}
    (hB : IsSpanningBipartiteBlock V₁ V₂ B) (j : V₂) :
    ∃ i : V₁, B.Adj (Sum.inl i) (Sum.inr j) := hB.2.2 j

/-- `B` is a spanning bipartite block iff `B ≤ completeBipartiteGraph V₁ V₂` and every vertex
`v : V₁ ⊕ V₂` is incident with at least one edge in `B.edgeSet`. -/
theorem isSpanningBipartiteBlock_iff_incident_all {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)} :
    IsSpanningBipartiteBlock V₁ V₂ B ↔
      B ≤ completeBipartiteGraph V₁ V₂ ∧ ∀ v : V₁ ⊕ V₂, ∃ e ∈ B.edgeSet, v ∈ e := by
  constructor
  · rintro ⟨hB, hL, hR⟩
    refine ⟨hB, fun v ↦ ?_⟩
    rcases v with i | j
    · obtain ⟨j, hj⟩ := hL i; exact ⟨s(Sum.inl i, Sum.inr j), hj, Sym2.mem_mk_left _ _⟩
    · obtain ⟨i, hi⟩ := hR j; exact ⟨s(Sum.inl i, Sum.inr j), hi, Sym2.mem_mk_right _ _⟩
  · rintro ⟨hB, hall⟩
    have hB' : IsBipartiteBlock V₁ V₂ B := hB
    refine ⟨hB, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨e, he, hmem⟩ := hall (Sum.inl i)
      induction e using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeSet] at he
        have hadj : ∃ z, B.Adj (Sum.inl i) z := by
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact ⟨w, he⟩
          · exact ⟨u, he.symm⟩
        rcases hadj with ⟨i' | j, hz⟩
        · exact False.elim (hB'.not_adj_inl_inl i i' hz)
        · exact ⟨j, hz⟩
    · obtain ⟨e, he, hmem⟩ := hall (Sum.inr j)
      induction e using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeSet] at he
        have hadj : ∃ z, B.Adj z (Sum.inr j) := by
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact ⟨w, he.symm⟩
          · exact ⟨u, he⟩
        rcases hadj with ⟨i | j', hz⟩
        · exact ⟨i, hz⟩
        · exact False.elim (hB'.not_adj_inr_inr j' j hz)

/-- On finite vertex parts, `B` is a spanning bipartite block iff `B ≤ completeBipartiteGraph V₁ V₂`
and every vertex in `V₁ ⊕ V₂` has strictly positive degree. -/
theorem isSpanningBipartiteBlock_iff_degree_pos {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {B : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel B.Adj] :
    IsSpanningBipartiteBlock V₁ V₂ B ↔
      B ≤ completeBipartiteGraph V₁ V₂ ∧ ∀ v : V₁ ⊕ V₂, 0 < B.degree v := by
  rw [isSpanningBipartiteBlock_iff_incident_all]
  refine and_congr_right' (forall_congr' fun v ↦ ?_)
  rw [B.degree_pos_iff_exists_adj v]
  refine ⟨?_, fun ⟨w, hadj⟩ ↦ ⟨s(v, w), hadj, Sym2.mem_mk_left _ _⟩⟩
  rintro ⟨e, he, hmem⟩
  induction e using Sym2.ind with
  | _ u w =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact ⟨w, he⟩
    · exact ⟨u, he.symm⟩

end BipartiteBlocks

/-! ### 2. SBBD Parameters and Block-Level Design Predicates -/

section SBBDBlocks

/-- Co-occurrence parameter quadruple $\Lambda = (\mu, \lambda_{12}, \lambda_{21}, \lambda_{22})$
for a spanning bipartite block design. -/
@[ext]
structure SBBDParams where
  /-- Number of blocks $\mu$ containing a given bipartite edge $e_{ij}$. -/
  mu : ℕ
  /-- Number of blocks $\lambda_{12}$ containing two edges $e_{ij}, e_{ij'}$ ($j \ne j'$). -/
  lam12 : ℕ
  /-- Number of blocks $\lambda_{21}$ containing two edges $e_{ij}, e_{i'j}$ ($i \ne i'$). -/
  lam21 : ℕ
  /-- Number of blocks $\lambda_{22}$ containing disjoint edges $e_{ij}, e_{i'j'}$. -/
  lam22 : ℕ
  deriving DecidableEq, Repr

theorem sbbdParams_def (Λ : SBBDParams) : Λ = ⟨Λ.mu, Λ.lam12, Λ.lam21, Λ.lam22⟩ := rfl

@[simp, grind =] theorem SBBDParams.eta (Λ : SBBDParams) :
    (⟨Λ.mu, Λ.lam12, Λ.lam21, Λ.lam22⟩ : SBBDParams) = Λ := rfl

/-- A finite collection `blocks : ι → SimpleGraph (V₁ ⊕ V₂)` forms an $\mathrm{SBBD}^*$ with
parameter quadruple `Λ` if every block is a subgraph of `completeBipartiteGraph V₁ V₂` and edge and
edge-pair counts match `(mu, lam12, lam21, lam22)`. -/
def IsSBBDStar {V₁ V₂ ι : Type*} [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (Λ : SBBDParams) : Prop :=
  have := Classical.propDecidable
  (∀ k : ι, blocks k ≤ completeBipartiteGraph V₁ V₂) ∧
    (∀ (i : V₁) (j : V₂),
      (Finset.univ.filter fun k ↦ (blocks k).Adj (Sum.inl i) (Sum.inr j)).card = Λ.mu) ∧
    (∀ (i : V₁) (j j' : V₂), j ≠ j' → (Finset.univ.filter fun k ↦
      (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
        (blocks k).Adj (Sum.inl i) (Sum.inr j')).card = Λ.lam12) ∧
    (∀ (i i' : V₁), i ≠ i' → ∀ (j : V₂), (Finset.univ.filter fun k ↦
      (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
        (blocks k).Adj (Sum.inl i') (Sum.inr j)).card = Λ.lam21) ∧
    ∀ (i i' : V₁), i ≠ i' → ∀ (j j' : V₂), j ≠ j' → (Finset.univ.filter fun k ↦
      (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
        (blocks k).Adj (Sum.inl i') (Sum.inr j')).card = Λ.lam22

theorem isSBBDStar_def {V₁ V₂ ι : Type*} [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (Λ : SBBDParams) :
    IsSBBDStar blocks Λ = (have := Classical.propDecidable
      (∀ k : ι, blocks k ≤ completeBipartiteGraph V₁ V₂) ∧
        (∀ (i : V₁) (j : V₂),
          (Finset.univ.filter fun k ↦ (blocks k).Adj (Sum.inl i) (Sum.inr j)).card = Λ.mu) ∧
        (∀ (i : V₁) (j j' : V₂), j ≠ j' → (Finset.univ.filter fun k ↦
          (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
            (blocks k).Adj (Sum.inl i) (Sum.inr j')).card = Λ.lam12) ∧
        (∀ (i i' : V₁), i ≠ i' → ∀ (j : V₂), (Finset.univ.filter fun k ↦
          (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
            (blocks k).Adj (Sum.inl i') (Sum.inr j)).card = Λ.lam21) ∧
        ∀ (i i' : V₁), i ≠ i' → ∀ (j j' : V₂), j ≠ j' → (Finset.univ.filter fun k ↦
          (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
            (blocks k).Adj (Sum.inl i') (Sum.inr j')).card = Λ.lam22) := rfl

@[simp, grind =] theorem isSBBDStar_iff {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} [∀ k, DecidableRel (blocks k).Adj] {Λ : SBBDParams} :
    IsSBBDStar blocks Λ ↔ (∀ k : ι, blocks k ≤ completeBipartiteGraph V₁ V₂) ∧
      (∀ (i : V₁) (j : V₂),
        (Finset.univ.filter fun k ↦ (blocks k).Adj (Sum.inl i) (Sum.inr j)).card = Λ.mu) ∧
      (∀ (i : V₁) (j j' : V₂), j ≠ j' → (Finset.univ.filter fun k ↦
        (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
          (blocks k).Adj (Sum.inl i) (Sum.inr j')).card = Λ.lam12) ∧
      (∀ (i i' : V₁), i ≠ i' → ∀ (j : V₂), (Finset.univ.filter fun k ↦
        (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
          (blocks k).Adj (Sum.inl i') (Sum.inr j)).card = Λ.lam21) ∧
      ∀ (i i' : V₁), i ≠ i' → ∀ (j j' : V₂), j ≠ j' → (Finset.univ.filter fun k ↦
        (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
          (blocks k).Adj (Sum.inl i') (Sum.inr j')).card = Λ.lam22 := by
  rw [isSBBDStar_def]; dsimp only
  refine and_congr_right' (and_congr (forall₂_congr fun _ _ ↦ by rw [Finset.filter_congr_decidable])
    (and_congr (forall_congr' fun _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by
      rw [Finset.filter_congr_decidable]) (and_congr
      (forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ forall_congr' fun _ ↦ by
        rw [Finset.filter_congr_decidable])
      (forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
        forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by rw [Finset.filter_congr_decidable]))))

/-- Equivalence of `IsSBBDStar` with edge-membership counts in `(blocks k).edgeSet`. -/
theorem isSBBDStar_iff_edgeSet {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} :
    IsSBBDStar blocks Λ ↔ have := Classical.propDecidable
      (∀ k : ι, blocks k ≤ completeBipartiteGraph V₁ V₂) ∧
        (∀ (i : V₁) (j : V₂),
          (Finset.univ.filter fun k ↦ s(Sum.inl i, Sum.inr j) ∈ (blocks k).edgeSet).card = Λ.mu) ∧
        (∀ (i : V₁) (j j' : V₂), j ≠ j' → (Finset.univ.filter fun k ↦
          s(Sum.inl i, Sum.inr j) ∈ (blocks k).edgeSet ∧
            s(Sum.inl i, Sum.inr j') ∈ (blocks k).edgeSet).card = Λ.lam12) ∧
        (∀ (i i' : V₁), i ≠ i' → ∀ (j : V₂), (Finset.univ.filter fun k ↦
          s(Sum.inl i, Sum.inr j) ∈ (blocks k).edgeSet ∧
            s(Sum.inl i', Sum.inr j) ∈ (blocks k).edgeSet).card = Λ.lam21) ∧
        ∀ (i i' : V₁), i ≠ i' → ∀ (j j' : V₂), j ≠ j' → (Finset.univ.filter fun k ↦
          s(Sum.inl i, Sum.inr j) ∈ (blocks k).edgeSet ∧
            s(Sum.inl i', Sum.inr j') ∈ (blocks k).edgeSet).card = Λ.lam22 := Iff.rfl

/-- Every block in an `IsSBBDStar` family is a subgraph of `completeBipartiteGraph V₁ V₂`. -/
theorem IsSBBDStar.le_completeBipartiteGraph {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} (h : IsSBBDStar blocks Λ) (k : ι) :
    blocks k ≤ completeBipartiteGraph V₁ V₂ := h.1 k

/-- In an `IsSBBDStar` family with decidable adjacency, each edge $e_{ij}$ lies in `Λ.mu` blocks. -/
theorem IsSBBDStar.card_adj_eq_mu {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} [∀ k, DecidableRel (blocks k).Adj] {Λ : SBBDParams}
    (h : IsSBBDStar blocks Λ) (i : V₁) (j : V₂) :
    (Finset.univ.filter fun k ↦ (blocks k).Adj (Sum.inl i) (Sum.inr j)).card = Λ.mu :=
  (isSBBDStar_iff.mp h).2.1 i j

/-- Distinct edges sharing a left vertex lie together in `Λ.lam12` blocks. -/
theorem IsSBBDStar.card_adj_same_left_eq_lam12 {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} [∀ k, DecidableRel (blocks k).Adj] {Λ : SBBDParams}
    (h : IsSBBDStar blocks Λ) (i : V₁) {j j' : V₂} (hjj' : j ≠ j') :
    (Finset.univ.filter fun k ↦ (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
      (blocks k).Adj (Sum.inl i) (Sum.inr j')).card = Λ.lam12 :=
  (isSBBDStar_iff.mp h).2.2.1 i j j' hjj'

/-- Distinct edges sharing a right vertex lie together in `Λ.lam21` blocks. -/
theorem IsSBBDStar.card_adj_same_right_eq_lam21 {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} [∀ k, DecidableRel (blocks k).Adj] {Λ : SBBDParams}
    (h : IsSBBDStar blocks Λ) {i i' : V₁} (hii' : i ≠ i') (j : V₂) :
    (Finset.univ.filter fun k ↦ (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
      (blocks k).Adj (Sum.inl i') (Sum.inr j)).card = Λ.lam21 :=
  (isSBBDStar_iff.mp h).2.2.2.1 i i' hii' j

/-- Vertex-disjoint edges lie together in `Λ.lam22` blocks. -/
theorem IsSBBDStar.card_adj_disjoint_eq_lam22 {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} [∀ k, DecidableRel (blocks k).Adj] {Λ : SBBDParams}
    (h : IsSBBDStar blocks Λ) {i i' : V₁} (hii' : i ≠ i') {j j' : V₂} (hjj' : j ≠ j') :
    (Finset.univ.filter fun k ↦ (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
      (blocks k).Adj (Sum.inl i') (Sum.inr j')).card = Λ.lam22 :=
  (isSBBDStar_iff.mp h).2.2.2.2 i i' hii' j j' hjj'

/-- A finite collection `blocks : ι → SimpleGraph (V₁ ⊕ V₂)` is a *spanning bipartite block design*
(SBBD) with parameter quadruple `Λ` if every block is a spanning bipartite block and `blocks`
satisfies `IsSBBDStar blocks Λ`. -/
def IsSBBD {V₁ V₂ ι : Type*} [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (Λ : SBBDParams) : Prop :=
  (∀ k : ι, IsSpanningBipartiteBlock V₁ V₂ (blocks k)) ∧ IsSBBDStar blocks Λ

theorem isSBBD_def {V₁ V₂ ι : Type*} [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (Λ : SBBDParams) :
    IsSBBD blocks Λ =
      ((∀ k : ι, IsSpanningBipartiteBlock V₁ V₂ (blocks k)) ∧ IsSBBDStar blocks Λ) := rfl

@[simp, grind =] theorem isSBBD_iff {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} :
    IsSBBD blocks Λ ↔
      (∀ k : ι, IsSpanningBipartiteBlock V₁ V₂ (blocks k)) ∧ IsSBBDStar blocks Λ := Iff.rfl

/-- Every block of an SBBD is a spanning bipartite block. -/
theorem IsSBBD.isSpanningBipartiteBlock {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} (h : IsSBBD blocks Λ) (k : ι) :
    IsSpanningBipartiteBlock V₁ V₂ (blocks k) := h.1 k

/-- Every SBBD is an $\mathrm{SBBD}^*$. -/
theorem IsSBBD.isSBBDStar {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} (h : IsSBBD blocks Λ) :
    IsSBBDStar blocks Λ := h.2

/-- Parameterized $\mathrm{SBBD}^*(v_1, v_2, N ; \Lambda)$ predicate recording explicit vertex-part
and block cardinalities alongside `IsSBBDStar`. -/
def IsSBBDStarWithParams {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (v₁ v₂ N : ℕ) (Λ : SBBDParams) : Prop :=
  Fintype.card V₁ = v₁ ∧ Fintype.card V₂ = v₂ ∧ Fintype.card ι = N ∧ IsSBBDStar blocks Λ

theorem isSBBDStarWithParams_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (v₁ v₂ N : ℕ) (Λ : SBBDParams) :
    IsSBBDStarWithParams blocks v₁ v₂ N Λ =
      (Fintype.card V₁ = v₁ ∧ Fintype.card V₂ = v₂ ∧ Fintype.card ι = N ∧ IsSBBDStar blocks Λ) :=
  rfl

@[simp, grind =] theorem isSBBDStarWithParams_iff {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {v₁ v₂ N : ℕ} {Λ : SBBDParams} :
    IsSBBDStarWithParams blocks v₁ v₂ N Λ ↔
      Fintype.card V₁ = v₁ ∧ Fintype.card V₂ = v₂ ∧ Fintype.card ι = N ∧ IsSBBDStar blocks Λ :=
  Iff.rfl

theorem isSBBDStarWithParams_fin_iff {v₁ v₂ N : ℕ}
    {blocks : Fin N → SimpleGraph (Fin v₁ ⊕ Fin v₂)} {Λ : SBBDParams} :
    IsSBBDStarWithParams blocks v₁ v₂ N Λ ↔ IsSBBDStar blocks Λ := by simp

/-- Parameterized $\mathrm{SBBD}(v_1, v_2, N ; \Lambda)$ predicate recording explicit vertex-part
and block cardinalities alongside `IsSBBD`. -/
def IsSBBDWithParams {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (v₁ v₂ N : ℕ) (Λ : SBBDParams) : Prop :=
  Fintype.card V₁ = v₁ ∧ Fintype.card V₂ = v₂ ∧ Fintype.card ι = N ∧ IsSBBD blocks Λ

theorem isSBBDWithParams_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (v₁ v₂ N : ℕ) (Λ : SBBDParams) :
    IsSBBDWithParams blocks v₁ v₂ N Λ =
      (Fintype.card V₁ = v₁ ∧ Fintype.card V₂ = v₂ ∧ Fintype.card ι = N ∧ IsSBBD blocks Λ) := rfl

@[simp, grind =] theorem isSBBDWithParams_iff {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {v₁ v₂ N : ℕ} {Λ : SBBDParams} :
    IsSBBDWithParams blocks v₁ v₂ N Λ ↔
      Fintype.card V₁ = v₁ ∧ Fintype.card V₂ = v₂ ∧ Fintype.card ι = N ∧ IsSBBD blocks Λ :=
  Iff.rfl

theorem isSBBDWithParams_fin_iff {v₁ v₂ N : ℕ}
    {blocks : Fin N → SimpleGraph (Fin v₁ ⊕ Fin v₂)} {Λ : SBBDParams} :
    IsSBBDWithParams blocks v₁ v₂ N Λ ↔ IsSBBD blocks Λ := by simp

/-- On nonempty vertex parts `V₁` and `V₂`, `Λ.mu ≤ Fintype.card ι`. -/
theorem IsSBBDStar.mu_le_card {V₁ V₂ ι : Type*} [Fintype ι] [Nonempty V₁] [Nonempty V₂]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} (h : IsSBBDStar blocks Λ) :
    Λ.mu ≤ Fintype.card ι := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V₁›; obtain ⟨j⟩ := ‹Nonempty V₂›
  rw [← h.card_adj_eq_mu i j]
  exact Finset.card_filter_le Finset.univ _

/-- When `V₁` is nonempty and `V₂` has at least two vertices, `Λ.lam12 ≤ Λ.mu`. -/
theorem IsSBBDStar.lam12_le_mu {V₁ V₂ ι : Type*} [Fintype ι] [Nonempty V₁] [Nontrivial V₂]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} (h : IsSBBDStar blocks Λ) :
    Λ.lam12 ≤ Λ.mu := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V₁›; obtain ⟨j, j', hjj'⟩ := exists_pair_ne V₂
  rw [← h.card_adj_same_left_eq_lam12 i hjj', ← h.card_adj_eq_mu i j]
  exact Finset.card_le_card fun _ hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩

/-- When `V₁` has at least two vertices and `V₂` is nonempty, `Λ.lam21 ≤ Λ.mu`. -/
theorem IsSBBDStar.lam21_le_mu {V₁ V₂ ι : Type*} [Fintype ι] [Nontrivial V₁] [Nonempty V₂]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} (h : IsSBBDStar blocks Λ) :
    Λ.lam21 ≤ Λ.mu := by
  classical
  obtain ⟨i, i', hii'⟩ := exists_pair_ne V₁; obtain ⟨j⟩ := ‹Nonempty V₂›
  rw [← h.card_adj_same_right_eq_lam21 hii' j, ← h.card_adj_eq_mu i j]
  exact Finset.card_le_card fun _ hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩

/-- When both `V₁` and `V₂` have at least two vertices, `Λ.lam22 ≤ Λ.mu`. -/
theorem IsSBBDStar.lam22_le_mu {V₁ V₂ ι : Type*} [Fintype ι] [Nontrivial V₁] [Nontrivial V₂]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} (h : IsSBBDStar blocks Λ) :
    Λ.lam22 ≤ Λ.mu := by
  classical
  obtain ⟨i, i', hii'⟩ := exists_pair_ne V₁; obtain ⟨j, j', hjj'⟩ := exists_pair_ne V₂
  rw [← h.card_adj_disjoint_eq_lam22 hii' hjj', ← h.card_adj_eq_mu i j]
  exact Finset.card_le_card fun _ hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩

/-- In any nonempty SBBD on a nonempty left vertex part `V₁`, `0 < Λ.mu`. -/
theorem IsSBBD.mu_pos {V₁ V₂ ι : Type*} [Fintype ι] [Nonempty ι] [Nonempty V₁]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} (h : IsSBBD blocks Λ) :
    0 < Λ.mu := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty ι›; obtain ⟨i₀⟩ := ‹Nonempty V₁›
  obtain ⟨j₀, hadj⟩ := (h.isSpanningBipartiteBlock k₀).exists_adj_inr i₀
  rw [← h.isSBBDStar.card_adj_eq_mu i₀ j₀, Finset.card_pos]
  exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hadj⟩⟩

end SBBDBlocks

/-! ### 3. Design Matrix, Partitioned Submatrices, and Double Completely Symmetric Gram Matrix -/

section DesignMatrices

/-- The $(0, 1)$-design matrix $X \in R^{\iota \times (V_1 \times V_2)}$ of `blocks`, with entry
`1` at `(k, (i, j))` when `blocks k` contains edge $e_{ij}$ and `0` otherwise. -/
noncomputable def designMatrix (R : Type*) [Zero R] [One R] {V₁ V₂ ι : Type*}
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) : Matrix ι (V₁ × V₂) R :=
  have := Classical.propDecidable
  Matrix.of fun k p ↦ if (blocks k).Adj (Sum.inl p.1) (Sum.inr p.2) then 1 else 0

theorem designMatrix_def (R : Type*) [Zero R] [One R] {V₁ V₂ ι : Type*}
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) :
    designMatrix R blocks =
      (have := Classical.propDecidable
      Matrix.of fun k p ↦ if (blocks k).Adj (Sum.inl p.1) (Sum.inr p.2) then 1 else 0) := rfl

theorem designMatrix_apply (R : Type*) [Zero R] [One R] {V₁ V₂ ι : Type*}
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) [∀ k, DecidableRel (blocks k).Adj]
    (k : ι) (p : V₁ × V₂) :
    designMatrix R blocks k p =
      if (blocks k).Adj (Sum.inl p.1) (Sum.inr p.2) then 1 else 0 := by
  rw [designMatrix_def, Matrix.of_apply]; congr

@[simp, grind =] theorem designMatrix_apply_of_adj (R : Type*) [Zero R] [One R] {V₁ V₂ ι : Type*}
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) {k : ι} {p : V₁ × V₂}
    (h : (blocks k).Adj (Sum.inl p.1) (Sum.inr p.2)) :
    designMatrix R blocks k p = 1 := by classical simp [designMatrix_apply, h]

@[simp, grind =] theorem designMatrix_apply_of_not_adj (R : Type*) [Zero R] [One R]
    {V₁ V₂ ι : Type*} (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) {k : ι} {p : V₁ × V₂}
    (h : ¬ (blocks k).Adj (Sum.inl p.1) (Sum.inr p.2)) :
    designMatrix R blocks k p = 0 := by classical simp [designMatrix_apply, h]

@[simp, grind =] theorem designMatrix_apply_sq {R : Type*} [Semiring R] {V₁ V₂ ι : Type*}
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (k : ι) (p : V₁ × V₂) :
    (designMatrix R blocks k p) ^ 2 = designMatrix R blocks k p := by
  classical rw [designMatrix_apply]; split_ifs <;> simp

/-- Design matrix with columns indexed in row-major lexicographical order `Fin (v₁ * v₂)` via
`finProdFinEquiv : Fin v₁ × Fin v₂ ≃ Fin (v₁ * v₂)`. -/
noncomputable def lexDesignMatrix (R : Type*) [Zero R] [One R] {v₁ v₂ N : ℕ}
    (blocks : Fin N → SimpleGraph (Fin v₁ ⊕ Fin v₂)) : Matrix (Fin N) (Fin (v₁ * v₂)) R :=
  Matrix.reindex (Equiv.refl (Fin N)) finProdFinEquiv (designMatrix R blocks)

theorem lexDesignMatrix_def (R : Type*) [Zero R] [One R] {v₁ v₂ N : ℕ}
    (blocks : Fin N → SimpleGraph (Fin v₁ ⊕ Fin v₂)) :
    lexDesignMatrix R blocks =
      Matrix.reindex (Equiv.refl (Fin N)) finProdFinEquiv (designMatrix R blocks) := rfl

@[simp, grind =] theorem lexDesignMatrix_apply (R : Type*) [Zero R] [One R] {v₁ v₂ N : ℕ}
    (blocks : Fin N → SimpleGraph (Fin v₁ ⊕ Fin v₂)) (k : Fin N) (c : Fin (v₁ * v₂)) :
    lexDesignMatrix R blocks k c = designMatrix R blocks k (finProdFinEquiv.symm c) := rfl

/-- Evaluating `lexDesignMatrix` at `finProdFinEquiv p` recovers `designMatrix R blocks k p`. -/
@[grind =] theorem lexDesignMatrix_finProdFinEquiv (R : Type*) [Zero R] [One R] {v₁ v₂ N : ℕ}
    (blocks : Fin N → SimpleGraph (Fin v₁ ⊕ Fin v₂)) (k : Fin N) (p : Fin v₁ × Fin v₂) :
    lexDesignMatrix R blocks k (finProdFinEquiv p) = designMatrix R blocks k p := by simp

/-- The information matrix $X^T X$ of `lexDesignMatrix` is obtained from
`(designMatrix R blocks)ᵀ * designMatrix R blocks` by reindexing along `finProdFinEquiv`. -/
theorem transpose_mul_lexDesignMatrix {R : Type*} [Semiring R] {v₁ v₂ N : ℕ}
    (blocks : Fin N → SimpleGraph (Fin v₁ ⊕ Fin v₂)) :
    (lexDesignMatrix R blocks)ᵀ * lexDesignMatrix R blocks =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((designMatrix R blocks)ᵀ * designMatrix R blocks) := by
  ext c₁ c₂; simp [Matrix.mul_apply]

/-- A matrix `X` is a *$(0, 1)$-matrix* if every entry of `X` is equal to `0` or `1`. -/
def IsZeroOneMatrix {m n R : Type*} [Zero R] [One R] (X : Matrix m n R) : Prop :=
  ∀ i j, X i j = 0 ∨ X i j = 1

theorem isZeroOneMatrix_def {m n R : Type*} [Zero R] [One R] (X : Matrix m n R) :
    IsZeroOneMatrix X = ∀ i j, X i j = 0 ∨ X i j = 1 := rfl

@[simp, grind =] theorem isZeroOneMatrix_iff {m n R : Type*} [Zero R] [One R] {X : Matrix m n R} :
    IsZeroOneMatrix X ↔ ∀ i j, X i j = 0 ∨ X i j = 1 := Iff.rfl

/-- Every `designMatrix` is a $(0, 1)$-matrix. -/
theorem isZeroOneMatrix_designMatrix (R : Type*) [Zero R] [One R] {V₁ V₂ ι : Type*}
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) : IsZeroOneMatrix (designMatrix R blocks) := by
  classical
  intro k p; rw [designMatrix_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every entry of a $(0, 1)$-matrix over a semiring satisfies `(X i j) ^ 2 = X i j`. -/
theorem IsZeroOneMatrix.apply_sq {m n R : Type*} [Semiring R] {X : Matrix m n R}
    (hX : IsZeroOneMatrix X) (i : m) (j : n) : (X i j) ^ 2 = X i j := by
  rcases hX i j with h | h <;> simp [h]

/-- Every entry of a real $(0, 1)$-matrix is nonnegative. -/
theorem IsZeroOneMatrix.apply_nonneg {m n : Type*} {X : Matrix m n ℝ}
    (hX : IsZeroOneMatrix X) (i : m) (j : n) : 0 ≤ X i j := by
  rcases hX i j with h | h <;> simp [h]

/-- In a $(0, 1)$-matrix over a nontrivial `Zero`/`One` carrier, `X i j = 1 ↔ X i j ≠ 0`. -/
theorem IsZeroOneMatrix.eq_one_iff_ne_zero {m n R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {X : Matrix m n R} (hX : IsZeroOneMatrix X) (i : m) (j : n) :
    X i j = 1 ↔ X i j ≠ 0 := by
  rcases hX i j with h | h
  · simp [h, zero_ne_one]
  · simp [h, one_ne_zero]

/-- Reconstructs bipartite blocks `ι → SimpleGraph (V₁ ⊕ V₂)` from `X : Matrix ι (V₁ × V₂) ℝ`,
with an edge between `Sum.inl i` and `Sum.inr j` in block `k` iff `X k (i, j) = 1`. -/
def blocksOfMatrix {V₁ V₂ ι : Type*} (X : Matrix ι (V₁ × V₂) ℝ) (k : ι) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj u v := Sum.casesOn u
    (fun i ↦ Sum.casesOn v (fun _ ↦ False) (fun j ↦ X k (i, j) = 1))
    (fun j ↦ Sum.casesOn v (fun i ↦ X k (i, j) = 1) (fun _ ↦ False))
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

theorem blocksOfMatrix_def {V₁ V₂ ι : Type*} (X : Matrix ι (V₁ × V₂) ℝ) (k : ι) :
    blocksOfMatrix X k =
      { Adj := fun u v ↦ Sum.casesOn u
          (fun i ↦ Sum.casesOn v (fun _ ↦ False) (fun j ↦ X k (i, j) = 1))
          (fun j ↦ Sum.casesOn v (fun i ↦ X k (i, j) = 1) (fun _ ↦ False))
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := rfl

@[simp, grind =] theorem blocksOfMatrix_adj_inl_inr {V₁ V₂ ι : Type*} (X : Matrix ι (V₁ × V₂) ℝ)
    (k : ι) (i : V₁) (j : V₂) :
    (blocksOfMatrix X k).Adj (Sum.inl i) (Sum.inr j) ↔ X k (i, j) = 1 := Iff.rfl

@[simp, grind =] theorem blocksOfMatrix_adj_inr_inl {V₁ V₂ ι : Type*} (X : Matrix ι (V₁ × V₂) ℝ)
    (k : ι) (j : V₂) (i : V₁) :
    (blocksOfMatrix X k).Adj (Sum.inr j) (Sum.inl i) ↔ X k (i, j) = 1 := Iff.rfl

@[simp] theorem blocksOfMatrix_adj_inl_inl {V₁ V₂ ι : Type*} (X : Matrix ι (V₁ × V₂) ℝ)
    (k : ι) (i i' : V₁) : ¬ (blocksOfMatrix X k).Adj (Sum.inl i) (Sum.inl i') := id

@[simp] theorem blocksOfMatrix_adj_inr_inr {V₁ V₂ ι : Type*} (X : Matrix ι (V₁ × V₂) ℝ)
    (k : ι) (j j' : V₂) : ¬ (blocksOfMatrix X k).Adj (Sum.inr j) (Sum.inr j') := id

/-- Every graph reconstructed by `blocksOfMatrix` is a subgraph of
`completeBipartiteGraph V₁ V₂`. -/
theorem blocksOfMatrix_le_completeBipartiteGraph {V₁ V₂ ι : Type*} (X : Matrix ι (V₁ × V₂) ℝ)
    (k : ι) : blocksOfMatrix X k ≤ completeBipartiteGraph V₁ V₂ := by
  rw [le_completeBipartiteGraph_iff]; exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Round-trip identity: `blocksOfMatrix (designMatrix ℝ blocks) = blocks` when every block is a
subgraph of `completeBipartiteGraph V₁ V₂`. -/
theorem blocksOfMatrix_designMatrix {V₁ V₂ ι : Type*} {blocks : ι → SimpleGraph (V₁ ⊕ V₂)}
    (hB : ∀ k : ι, blocks k ≤ completeBipartiteGraph V₁ V₂) :
    blocksOfMatrix (designMatrix ℝ blocks) = blocks := by
  classical
  ext k (i | j) (i' | j')
  · simp [IsBipartiteBlock.not_adj_inl_inl (hB k) i i']
  · simp [designMatrix_apply]
  · simp [designMatrix_apply, SimpleGraph.adj_comm]
  · simp [IsBipartiteBlock.not_adj_inr_inr (hB k) j j']

/-- Round-trip identity: `designMatrix ℝ (blocksOfMatrix X) = X` for any real $(0, 1)$-matrix. -/
theorem designMatrix_blocksOfMatrix {V₁ V₂ ι : Type*} {X : Matrix ι (V₁ × V₂) ℝ}
    (hX : IsZeroOneMatrix X) : designMatrix ℝ (blocksOfMatrix X) = X := by
  classical ext k ⟨i, j⟩; rw [designMatrix_apply]; rcases hX k (i, j) with h | h <;> simp [h]

/-- The $i$-th partitioned submatrix $X_i \in R^{\iota \times V_2}$ of a design matrix
$X = (X_1 \mid X_2 \mid \cdots \mid X_{v_1})$. -/
def designSubmatrix {V₁ V₂ ι R : Type*} (X : Matrix ι (V₁ × V₂) R) (i : V₁) : Matrix ι V₂ R :=
  Matrix.of fun k j ↦ X k (i, j)

theorem designSubmatrix_def {V₁ V₂ ι R : Type*} (X : Matrix ι (V₁ × V₂) R) (i : V₁) :
    designSubmatrix X i = Matrix.of fun k j ↦ X k (i, j) := rfl

@[simp, grind =] theorem designSubmatrix_apply {V₁ V₂ ι R : Type*} (X : Matrix ι (V₁ × V₂) R)
    (i : V₁) (k : ι) (j : V₂) : designSubmatrix X i k j = X k (i, j) := rfl

/-- Block-partitioned Gram identity: `(Xᵀ * X) (i₁, j₁) (i₂, j₂)` equals
`((designSubmatrix X i₁)ᵀ * designSubmatrix X i₂) j₁ j₂`. -/
theorem transpose_mul_apply_eq_designSubmatrix {V₁ V₂ ι R : Type*} [Fintype ι] [Semiring R]
    (X : Matrix ι (V₁ × V₂) R) (i₁ i₂ : V₁) (j₁ j₂ : V₂) :
    (Xᵀ * X) (i₁, j₁) (i₂, j₂) = ((designSubmatrix X i₁)ᵀ * designSubmatrix X i₂) j₁ j₂ := by
  simp [Matrix.mul_apply]

/-- Matrix spanning condition (I): no row of any submatrix $X_i$ is the zero vector, and no entry
of $\sum_{i \in V_1} X_i$ is zero. -/
def HasMatrixSpanningCondition {V₁ V₂ ι : Type*} [Fintype V₁]
    (X : Matrix ι (V₁ × V₂) ℝ) : Prop :=
  (∀ (i : V₁) (k : ι), designSubmatrix X i k ≠ 0) ∧
    ∀ (k : ι) (j : V₂), (∑ i : V₁, designSubmatrix X i) k j ≠ 0

theorem hasMatrixSpanningCondition_def {V₁ V₂ ι : Type*} [Fintype V₁]
    (X : Matrix ι (V₁ × V₂) ℝ) :
    HasMatrixSpanningCondition X = ((∀ (i : V₁) (k : ι), designSubmatrix X i k ≠ 0) ∧
      ∀ (k : ι) (j : V₂), (∑ i : V₁, designSubmatrix X i) k j ≠ 0) := rfl

@[simp, grind =] theorem hasMatrixSpanningCondition_iff {V₁ V₂ ι : Type*} [Fintype V₁]
    {X : Matrix ι (V₁ × V₂) ℝ} :
    HasMatrixSpanningCondition X ↔ (∀ (i : V₁) (k : ι), designSubmatrix X i k ≠ 0) ∧
      ∀ (k : ι) (j : V₂), (∑ i : V₁, designSubmatrix X i) k j ≠ 0 := Iff.rfl

/-- For any real $(0, 1)$-matrix `X`, `HasMatrixSpanningCondition X` holds iff every reconstructed
block `blocksOfMatrix X k` is a spanning bipartite block. -/
theorem hasMatrixSpanningCondition_iff_blocksOfMatrix {V₁ V₂ ι : Type*} [Fintype V₁]
    {X : Matrix ι (V₁ × V₂) ℝ} (hX : IsZeroOneMatrix X) :
    HasMatrixSpanningCondition X ↔
      ∀ k : ι, IsSpanningBipartiteBlock V₁ V₂ (blocksOfMatrix X k) := by
  rw [hasMatrixSpanningCondition_def]
  constructor
  · rintro ⟨hrow, hcol⟩ k
    refine ⟨blocksOfMatrix_le_completeBipartiteGraph X k, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp (hrow i k)
      exact ⟨j, (hX.eq_one_iff_ne_zero k (i, j)).mpr hj⟩
    · have hsum_ne : ∑ i : V₁, X k (i, j) ≠ 0 := by simpa [Matrix.sum_apply] using hcol k j
      have hex : ∃ i : V₁, X k (i, j) ≠ 0 := by
        by_contra! hall0; exact hsum_ne (Finset.sum_eq_zero fun i _ ↦ hall0 i)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, (hX.eq_one_iff_ne_zero k (i, j)).mpr hi⟩
  · intro hspan
    refine ⟨fun i k hzero ↦ ?_, fun k j hsum0 ↦ ?_⟩
    · obtain ⟨j, hj1⟩ := (hspan k).exists_adj_inr i
      have hj0 : X k (i, j) = 0 := congr_fun hzero j
      rw [blocksOfMatrix_adj_inl_inr] at hj1; linarith
    · obtain ⟨i, hi1⟩ := (hspan k).exists_adj_inl j
      rw [blocksOfMatrix_adj_inl_inr] at hi1
      have hsum_eq : ∑ i' : V₁, X k (i', j) = 0 := by simpa [Matrix.sum_apply] using hsum0
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hX.apply_nonneg k (i', j)).mp
        hsum_eq
      have hi0 := hall0 i (Finset.mem_univ i); linarith

/-- For bipartite blocks `blocks`, `designMatrix ℝ blocks` satisfies matrix condition (I) iff
every block `blocks k` satisfies spanning condition (i). -/
theorem hasMatrixSpanningCondition_designMatrix_iff {V₁ V₂ ι : Type*} [Fintype V₁]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)}
    (hB : ∀ k : ι, blocks k ≤ completeBipartiteGraph V₁ V₂) :
    HasMatrixSpanningCondition (designMatrix ℝ blocks) ↔
      ∀ k : ι, IsSpanningBipartiteBlock V₁ V₂ (blocks k) := by
  rw [hasMatrixSpanningCondition_iff_blocksOfMatrix (isZeroOneMatrix_designMatrix ℝ blocks),
    blocksOfMatrix_designMatrix hB]

private lemma designSubmatrix_gram_eq_card_designMatrix {V₁ V₂ ι : Type*} [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (i₁ i₂ : V₁) (j₁ j₂ : V₂) :
    ((designSubmatrix (designMatrix ℝ blocks) i₁)ᵀ *
        designSubmatrix (designMatrix ℝ blocks) i₂) j₁ j₂ =
      (@Finset.card ι (@Finset.filter ι
        (fun k ↦ (blocks k).Adj (Sum.inl i₁) (Sum.inr j₁) ∧
          (blocks k).Adj (Sum.inl i₂) (Sum.inr j₂))
        (fun _ ↦ Classical.propDecidable _) Finset.univ) : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, designSubmatrix_apply, Finset.card_filter,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [designMatrix_def, Matrix.of_apply]; split_ifs <;> simp_all

/-- Equivalence between matrix condition (II) on $X_i^T X_i$ and block condition (ii) ($\mu$). -/
theorem designSubmatrix_diag_eq_mu_iff {V₁ V₂ ι : Type*} [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (μ : ℕ) :
    (∀ (i : V₁) (j : V₂), ((designSubmatrix (designMatrix ℝ blocks) i)ᵀ *
        designSubmatrix (designMatrix ℝ blocks) i) j j = (μ : ℝ)) ↔
      have := Classical.propDecidable
      ∀ (i : V₁) (j : V₂),
        (Finset.univ.filter fun k ↦ (blocks k).Adj (Sum.inl i) (Sum.inr j)).card = μ := by
  refine forall₂_congr fun i j ↦ ?_
  rw [designSubmatrix_gram_eq_card_designMatrix]
  classical
  have hfilt : (@Finset.filter ι
      (fun k ↦ (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧ (blocks k).Adj (Sum.inl i) (Sum.inr j))
      (fun _ ↦ Classical.propDecidable _) Finset.univ) =
      Finset.univ.filter fun k ↦ (blocks k).Adj (Sum.inl i) (Sum.inr j) := by ext k; simp
  rw [Nat.cast_inj, hfilt, Finset.filter_congr_decidable]

/-- Equivalence between matrix condition (III) on $X_i^T X_i$ and block condition (iii)
($\lambda_{12}$). -/
theorem designSubmatrix_offDiag_same_eq_lam12_iff {V₁ V₂ ι : Type*} [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (lam12 : ℕ) :
    (∀ (i : V₁) (j j' : V₂), j ≠ j' → ((designSubmatrix (designMatrix ℝ blocks) i)ᵀ *
        designSubmatrix (designMatrix ℝ blocks) i) j j' = (lam12 : ℝ)) ↔
      have := Classical.propDecidable
      ∀ (i : V₁) (j j' : V₂), j ≠ j' → (Finset.univ.filter fun k ↦
        (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
          (blocks k).Adj (Sum.inl i) (Sum.inr j')).card = lam12 :=
  forall_congr' fun _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by
    classical rw [designSubmatrix_gram_eq_card_designMatrix, Nat.cast_inj,
      Finset.filter_congr_decidable]

/-- Equivalence between matrix condition (IV) on $X_i^T X_{i'}$ ($i \ne i'$) and block condition
(iv) ($\lambda_{21}$). -/
theorem designSubmatrix_diag_ne_eq_lam21_iff {V₁ V₂ ι : Type*} [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (lam21 : ℕ) :
    (∀ (i i' : V₁), i ≠ i' → ∀ (j : V₂), ((designSubmatrix (designMatrix ℝ blocks) i)ᵀ *
        designSubmatrix (designMatrix ℝ blocks) i') j j = (lam21 : ℝ)) ↔
      have := Classical.propDecidable
      ∀ (i i' : V₁), i ≠ i' → ∀ (j : V₂), (Finset.univ.filter fun k ↦
        (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
          (blocks k).Adj (Sum.inl i') (Sum.inr j)).card = lam21 :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ forall_congr' fun _ ↦ by
    classical rw [designSubmatrix_gram_eq_card_designMatrix, Nat.cast_inj,
      Finset.filter_congr_decidable]

/-- Equivalence between matrix condition (V) on $X_i^T X_{i'}$ ($i \ne i'$) and block condition (v)
($\lambda_{22}$). -/
theorem designSubmatrix_offDiag_ne_eq_lam22_iff {V₁ V₂ ι : Type*} [Fintype ι]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (lam22 : ℕ) :
    (∀ (i i' : V₁), i ≠ i' → ∀ (j j' : V₂), j ≠ j' → ((designSubmatrix (designMatrix ℝ blocks) i)ᵀ *
        designSubmatrix (designMatrix ℝ blocks) i') j j' = (lam22 : ℝ)) ↔
      have := Classical.propDecidable
      ∀ (i i' : V₁), i ≠ i' → ∀ (j j' : V₂), j ≠ j' → (Finset.univ.filter fun k ↦
        (blocks k).Adj (Sum.inl i) (Sum.inr j) ∧
          (blocks k).Adj (Sum.inl i') (Sum.inr j')).card = lam22 :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by
      classical rw [designSubmatrix_gram_eq_card_designMatrix, Nat.cast_inj,
        Finset.filter_congr_decidable]

/-- Matrix Gram conditions (II)--(V) on the partitioned submatrices $X_i$ of `X` for `Λ`. -/
def HasMatrixGramConditions {V₁ V₂ ι : Type*} [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ) (Λ : SBBDParams) : Prop :=
  (∀ (i : V₁) (j : V₂), ((designSubmatrix X i)ᵀ * designSubmatrix X i) j j = (Λ.mu : ℝ)) ∧
  (∀ (i : V₁) (j j' : V₂), j ≠ j' →
    ((designSubmatrix X i)ᵀ * designSubmatrix X i) j j' = (Λ.lam12 : ℝ)) ∧
  (∀ (i i' : V₁), i ≠ i' → ∀ (j : V₂),
    ((designSubmatrix X i)ᵀ * designSubmatrix X i') j j = (Λ.lam21 : ℝ)) ∧
  ∀ (i i' : V₁), i ≠ i' → ∀ (j j' : V₂), j ≠ j' →
    ((designSubmatrix X i)ᵀ * designSubmatrix X i') j j' = (Λ.lam22 : ℝ)

theorem hasMatrixGramConditions_def {V₁ V₂ ι : Type*} [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ) (Λ : SBBDParams) :
    HasMatrixGramConditions X Λ =
      ((∀ (i : V₁) (j : V₂), ((designSubmatrix X i)ᵀ * designSubmatrix X i) j j = (Λ.mu : ℝ)) ∧
      (∀ (i : V₁) (j j' : V₂), j ≠ j' →
        ((designSubmatrix X i)ᵀ * designSubmatrix X i) j j' = (Λ.lam12 : ℝ)) ∧
      (∀ (i i' : V₁), i ≠ i' → ∀ (j : V₂),
        ((designSubmatrix X i)ᵀ * designSubmatrix X i') j j = (Λ.lam21 : ℝ)) ∧
      ∀ (i i' : V₁), i ≠ i' → ∀ (j j' : V₂), j ≠ j' →
        ((designSubmatrix X i)ᵀ * designSubmatrix X i') j j' = (Λ.lam22 : ℝ)) := rfl

@[simp, grind =] theorem hasMatrixGramConditions_iff {V₁ V₂ ι : Type*} [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} :
    HasMatrixGramConditions X Λ ↔
      (∀ (i : V₁) (j : V₂), ((designSubmatrix X i)ᵀ * designSubmatrix X i) j j = (Λ.mu : ℝ)) ∧
      (∀ (i : V₁) (j j' : V₂), j ≠ j' →
        ((designSubmatrix X i)ᵀ * designSubmatrix X i) j j' = (Λ.lam12 : ℝ)) ∧
      (∀ (i i' : V₁), i ≠ i' → ∀ (j : V₂),
        ((designSubmatrix X i)ᵀ * designSubmatrix X i') j j = (Λ.lam21 : ℝ)) ∧
      ∀ (i i' : V₁), i ≠ i' → ∀ (j j' : V₂), j ≠ j' →
        ((designSubmatrix X i)ᵀ * designSubmatrix X i') j j' = (Λ.lam22 : ℝ) := Iff.rfl

/-- For bipartite blocks `blocks`, `HasMatrixGramConditions (designMatrix ℝ blocks) Λ` is
equivalent to `IsSBBDStar blocks Λ`. -/
theorem hasMatrixGramConditions_designMatrix_iff {V₁ V₂ ι : Type*} [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)}
    (hB : ∀ k : ι, blocks k ≤ completeBipartiteGraph V₁ V₂) {Λ : SBBDParams} :
    HasMatrixGramConditions (designMatrix ℝ blocks) Λ ↔ IsSBBDStar blocks Λ := by
  rw [hasMatrixGramConditions_def, isSBBDStar_def, designSubmatrix_diag_eq_mu_iff,
    designSubmatrix_offDiag_same_eq_lam12_iff, designSubmatrix_diag_ne_eq_lam21_iff,
    designSubmatrix_offDiag_ne_eq_lam22_iff]
  exact ⟨fun h ↦ ⟨hB, h⟩, fun h ↦ h.2⟩

/-- A real matrix `X` is the design matrix of an $\mathrm{SBBD}^*$ with parameter quadruple `Λ` if
`X` is a $(0, 1)$-matrix and `blocksOfMatrix X` satisfies `IsSBBDStar`. -/
def IsMatrixSBBDStar {V₁ V₂ ι : Type*} [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ) (Λ : SBBDParams) : Prop :=
  IsZeroOneMatrix X ∧ IsSBBDStar (blocksOfMatrix X) Λ

theorem isMatrixSBBDStar_def {V₁ V₂ ι : Type*} [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ) (Λ : SBBDParams) :
    IsMatrixSBBDStar X Λ = (IsZeroOneMatrix X ∧ IsSBBDStar (blocksOfMatrix X) Λ) := rfl

@[simp, grind =] theorem isMatrixSBBDStar_iff {V₁ V₂ ι : Type*} [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} :
    IsMatrixSBBDStar X Λ ↔ IsZeroOneMatrix X ∧ IsSBBDStar (blocksOfMatrix X) Λ := Iff.rfl

/-- A real matrix `X` is the design matrix of an SBBD with parameter quadruple `Λ` if `X` is a
$(0, 1)$-matrix and `blocksOfMatrix X` satisfies `IsSBBD`. -/
def IsMatrixSBBD {V₁ V₂ ι : Type*} [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ) (Λ : SBBDParams) : Prop :=
  IsZeroOneMatrix X ∧ IsSBBD (blocksOfMatrix X) Λ

theorem isMatrixSBBD_def {V₁ V₂ ι : Type*} [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ) (Λ : SBBDParams) :
    IsMatrixSBBD X Λ = (IsZeroOneMatrix X ∧ IsSBBD (blocksOfMatrix X) Λ) := rfl

@[simp, grind =] theorem isMatrixSBBD_iff {V₁ V₂ ι : Type*} [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} :
    IsMatrixSBBD X Λ ↔ IsZeroOneMatrix X ∧ IsSBBD (blocksOfMatrix X) Λ := Iff.rfl

/-- Every `IsMatrixSBBD` matrix is an `IsMatrixSBBDStar` matrix. -/
theorem IsMatrixSBBD.isMatrixSBBDStar {V₁ V₂ ι : Type*} [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} (h : IsMatrixSBBD X Λ) :
    IsMatrixSBBDStar X Λ := ⟨h.1, h.2.isSBBDStar⟩

/-- Every `IsMatrixSBBD` matrix on a finite left vertex part satisfies matrix condition (I). -/
theorem IsMatrixSBBD.hasMatrixSpanningCondition {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} (h : IsMatrixSBBD X Λ) :
    HasMatrixSpanningCondition X :=
  (hasMatrixSpanningCondition_iff_blocksOfMatrix h.1).mpr h.2.1

/-- Characterization of `IsMatrixSBBDStar` via $(0, 1)$-entries and `HasMatrixGramConditions`. -/
theorem isMatrixSBBDStar_iff_matrixConditions {V₁ V₂ ι : Type*} [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} :
    IsMatrixSBBDStar X Λ ↔ IsZeroOneMatrix X ∧ HasMatrixGramConditions X Λ :=
  and_congr_right fun hX ↦ by
    rw [← hasMatrixGramConditions_designMatrix_iff (blocksOfMatrix_le_completeBipartiteGraph X),
      designMatrix_blocksOfMatrix hX]

/-- Characterization of `IsMatrixSBBD` via `HasMatrixSpanningCondition` and `IsMatrixSBBDStar`. -/
theorem isMatrixSBBD_iff_spanning_and_star {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} :
    IsMatrixSBBD X Λ ↔ HasMatrixSpanningCondition X ∧ IsMatrixSBBDStar X Λ :=
  ⟨fun ⟨hX, hspan, hstar⟩ ↦
    ⟨(hasMatrixSpanningCondition_iff_blocksOfMatrix hX).mpr hspan, hX, hstar⟩,
    fun ⟨hspan, hX, hstar⟩ ↦
      ⟨hX, (hasMatrixSpanningCondition_iff_blocksOfMatrix hX).mp hspan, hstar⟩⟩

/-- Full characterization of `IsMatrixSBBD` via $(0, 1)$-entries and matrix conditions (I)--(V). -/
theorem isMatrixSBBD_iff_matrixConditions {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} :
    IsMatrixSBBD X Λ ↔
      IsZeroOneMatrix X ∧ HasMatrixSpanningCondition X ∧ HasMatrixGramConditions X Λ := by
  rw [isMatrixSBBD_iff_spanning_and_star, isMatrixSBBDStar_iff_matrixConditions]; tauto

/-- The all-ones matrix $J_n \in R^{n \times n}$ with every entry equal to `1`. -/
def allOnesMatrix (n : Type*) (R : Type*) [One R] : Matrix n n R := Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (n : Type*) (R : Type*) [One R] :
    allOnesMatrix n R = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =] theorem allOnesMatrix_apply (n : Type*) (R : Type*) [One R] (i j : n) :
    allOnesMatrix n R i j = 1 := rfl

@[simp, grind =] theorem transpose_allOnesMatrix (n : Type*) (R : Type*) [One R] :
    (allOnesMatrix n R)ᵀ = allOnesMatrix n R := by ext; rfl

/-- The completely symmetric matrix $a I_n + b (J_n - I_n) \in R^{n \times n}$ with diagonal
entries `a` and off-diagonal entries `b`. -/
def completelySymmetricMatrix (n : Type*) [DecidableEq n] {R : Type*} [Ring R] (a b : R) :
    Matrix n n R := a • (1 : Matrix n n R) + b • (allOnesMatrix n R - 1)

theorem completelySymmetricMatrix_def (n : Type*) [DecidableEq n] {R : Type*} [Ring R] (a b : R) :
    completelySymmetricMatrix n a b = a • (1 : Matrix n n R) + b • (allOnesMatrix n R - 1) := rfl

theorem completelySymmetricMatrix_apply (n : Type*) [DecidableEq n] {R : Type*} [Ring R]
    (a b : R) (i j : n) : completelySymmetricMatrix n a b i j = if i = j then a else b := by
  rw [completelySymmetricMatrix_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, hij]

@[simp, grind =] theorem completelySymmetricMatrix_apply_diag (n : Type*) [DecidableEq n]
    {R : Type*} [Ring R] (a b : R) (i : n) : completelySymmetricMatrix n a b i i = a := by
  simp [completelySymmetricMatrix_apply]

@[simp, grind =] theorem completelySymmetricMatrix_apply_offDiag (n : Type*) [DecidableEq n]
    {R : Type*} [Ring R] (a b : R) {i j : n} (hij : i ≠ j) :
    completelySymmetricMatrix n a b i j = b := by simp [completelySymmetricMatrix_apply, hij]

@[simp, grind =] theorem transpose_completelySymmetricMatrix (n : Type*) [DecidableEq n]
    {R : Type*} [Ring R] (a b : R) :
    (completelySymmetricMatrix n a b)ᵀ = completelySymmetricMatrix n a b := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The double completely symmetric matrix
$I_{V_1} \otimes (a_1 I_{V_2} + b_1 (J_{V_2} - I_{V_2})) +
(J_{V_1} - I_{V_1}) \otimes (a_2 I_{V_2} + b_2 (J_{V_2} - I_{V_2}))$. -/
def doubleCompletelySymmetricMatrix (V₁ V₂ : Type*) [DecidableEq V₁] [DecidableEq V₂]
    {R : Type*} [Ring R] (a₁ b₁ a₂ b₂ : R) : Matrix (V₁ × V₂) (V₁ × V₂) R :=
  (1 : Matrix V₁ V₁ R) ⊗ₖ completelySymmetricMatrix V₂ a₁ b₁ +
    (allOnesMatrix V₁ R - 1) ⊗ₖ completelySymmetricMatrix V₂ a₂ b₂

theorem doubleCompletelySymmetricMatrix_def (V₁ V₂ : Type*) [DecidableEq V₁] [DecidableEq V₂]
    {R : Type*} [Ring R] (a₁ b₁ a₂ b₂ : R) :
    doubleCompletelySymmetricMatrix V₁ V₂ a₁ b₁ a₂ b₂ =
      (1 : Matrix V₁ V₁ R) ⊗ₖ completelySymmetricMatrix V₂ a₁ b₁ +
        (allOnesMatrix V₁ R - 1) ⊗ₖ completelySymmetricMatrix V₂ a₂ b₂ := rfl

@[simp, grind =] theorem doubleCompletelySymmetricMatrix_apply_same_same (V₁ V₂ : Type*)
    [DecidableEq V₁] [DecidableEq V₂] {R : Type*} [Ring R] (a₁ b₁ a₂ b₂ : R) (i : V₁) (j : V₂) :
    doubleCompletelySymmetricMatrix V₁ V₂ a₁ b₁ a₂ b₂ (i, j) (i, j) = a₁ := by
  simp [doubleCompletelySymmetricMatrix_def]

@[simp, grind =] theorem doubleCompletelySymmetricMatrix_apply_same_ne (V₁ V₂ : Type*)
    [DecidableEq V₁] [DecidableEq V₂] {R : Type*} [Ring R] (a₁ b₁ a₂ b₂ : R) (i : V₁)
    {j j' : V₂} (hjj' : j ≠ j') :
    doubleCompletelySymmetricMatrix V₁ V₂ a₁ b₁ a₂ b₂ (i, j) (i, j') = b₁ := by
  simp [doubleCompletelySymmetricMatrix_def, hjj']

@[simp, grind =] theorem doubleCompletelySymmetricMatrix_apply_ne_same (V₁ V₂ : Type*)
    [DecidableEq V₁] [DecidableEq V₂] {R : Type*} [Ring R] (a₁ b₁ a₂ b₂ : R) {i i' : V₁}
    (hii' : i ≠ i') (j : V₂) :
    doubleCompletelySymmetricMatrix V₁ V₂ a₁ b₁ a₂ b₂ (i, j) (i', j) = a₂ := by
  simp [doubleCompletelySymmetricMatrix_def, Matrix.one_apply_ne hii']

@[simp, grind =] theorem doubleCompletelySymmetricMatrix_apply_ne_ne (V₁ V₂ : Type*)
    [DecidableEq V₁] [DecidableEq V₂] {R : Type*} [Ring R] (a₁ b₁ a₂ b₂ : R) {i i' : V₁}
    (hii' : i ≠ i') {j j' : V₂} (hjj' : j ≠ j') :
    doubleCompletelySymmetricMatrix V₁ V₂ a₁ b₁ a₂ b₂ (i, j) (i', j') = b₂ := by
  simp [doubleCompletelySymmetricMatrix_def, Matrix.one_apply_ne hii', hjj']

/-- `HasMatrixGramConditions X Λ` holds iff `Xᵀ * X` equals the double completely symmetric matrix
with parameters `(Λ.mu, Λ.lam12, Λ.lam21, Λ.lam22)`. -/
theorem hasMatrixGramConditions_iff_gram_eq {V₁ V₂ ι : Type*} [Fintype ι]
    [DecidableEq V₁] [DecidableEq V₂] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} :
    HasMatrixGramConditions X Λ ↔ Xᵀ * X = doubleCompletelySymmetricMatrix V₁ V₂
      (Λ.mu : ℝ) (Λ.lam12 : ℝ) (Λ.lam21 : ℝ) (Λ.lam22 : ℝ) := by
  rw [hasMatrixGramConditions_def]
  constructor
  · rintro ⟨hII, hIII, hIV, hV⟩
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [transpose_mul_apply_eq_designSubmatrix]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
    · subst hi hj; simpa using hII i₁ j₁
    · subst hi; simpa [hj] using hIII i₁ j₁ j₂ hj
    · subst hj; simpa [hi] using hIV i₁ i₂ hi j₁
    · simpa [hi, hj] using hV i₁ i₂ hi j₁ j₂ hj
  · intro hgram
    have hentry : ∀ (i₁ i₂ : V₁) (j₁ j₂ : V₂),
        ((designSubmatrix X i₁)ᵀ * designSubmatrix X i₂) j₁ j₂ =
          doubleCompletelySymmetricMatrix V₁ V₂
            (Λ.mu : ℝ) (Λ.lam12 : ℝ) (Λ.lam21 : ℝ) (Λ.lam22 : ℝ) (i₁, j₁) (i₂, j₂) := fun _ _ _ _ ↦
      by rw [← transpose_mul_apply_eq_designSubmatrix, hgram]
    exact ⟨fun i j ↦ by simpa using hentry i i j j,
      fun i j j' hjj' ↦ by simpa [hjj'] using hentry i i j j',
      fun i i' hii' j ↦ by simpa [hii'] using hentry i i' j j,
      fun i i' hii' j j' hjj' ↦ by simpa [hii', hjj'] using hentry i i' j j'⟩

/-- `IsMatrixSBBDStar X Λ` holds iff `X` is a $(0, 1)$-matrix and $X^T X$ equals
`doubleCompletelySymmetricMatrix V₁ V₂ Λ.mu Λ.lam12 Λ.lam21 Λ.lam22`. -/
theorem isMatrixSBBDStar_iff_gram_eq {V₁ V₂ ι : Type*} [Fintype ι]
    [DecidableEq V₁] [DecidableEq V₂] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} :
    IsMatrixSBBDStar X Λ ↔ IsZeroOneMatrix X ∧ Xᵀ * X = doubleCompletelySymmetricMatrix V₁ V₂
      (Λ.mu : ℝ) (Λ.lam12 : ℝ) (Λ.lam21 : ℝ) (Λ.lam22 : ℝ) := by
  rw [isMatrixSBBDStar_iff_matrixConditions, hasMatrixGramConditions_iff_gram_eq]

/-- For any `IsSBBDStar` block family `blocks`, `(designMatrix ℝ blocks)ᵀ * designMatrix ℝ blocks`
equals `doubleCompletelySymmetricMatrix V₁ V₂ Λ.mu Λ.lam12 Λ.lam21 Λ.lam22`. -/
theorem IsSBBDStar.gram_designMatrix_eq {V₁ V₂ ι : Type*} [Fintype ι]
    [DecidableEq V₁] [DecidableEq V₂] {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams}
    (h : IsSBBDStar blocks Λ) : (designMatrix ℝ blocks)ᵀ * designMatrix ℝ blocks =
      doubleCompletelySymmetricMatrix V₁ V₂
        (Λ.mu : ℝ) (Λ.lam12 : ℝ) (Λ.lam21 : ℝ) (Λ.lam22 : ℝ) :=
  hasMatrixGramConditions_iff_gram_eq.mp
    ((hasMatrixGramConditions_designMatrix_iff h.le_completeBipartiteGraph).mpr h)

/-- Under `IsMatrixSBBDStar X Λ`, each diagonal block $X_i^T X_i$ equals
$\mu I_{V_2} + \lambda_{12}(J_{V_2} - I_{V_2})$. -/
theorem IsMatrixSBBDStar.designSubmatrix_gram_self {V₁ V₂ ι : Type*} [Fintype ι]
    [DecidableEq V₂] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (h : IsMatrixSBBDStar X Λ) (i : V₁) :
    (designSubmatrix X i)ᵀ * designSubmatrix X i =
      completelySymmetricMatrix V₂ (Λ.mu : ℝ) (Λ.lam12 : ℝ) := by
  have hgram := (isMatrixSBBDStar_iff_matrixConditions.mp h).2
  ext j j'; by_cases hjj' : j = j'
  · subst hjj'; simpa using hgram.1 i j
  · simpa [hjj'] using hgram.2.1 i j j' hjj'

/-- Under `IsMatrixSBBDStar X Λ`, each off-diagonal block $X_i^T X_{i'}$ ($i \ne i'$) equals
$\lambda_{21} I_{V_2} + \lambda_{22}(J_{V_2} - I_{V_2})$. -/
theorem IsMatrixSBBDStar.designSubmatrix_gram_ne {V₁ V₂ ι : Type*} [Fintype ι]
    [DecidableEq V₂] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (h : IsMatrixSBBDStar X Λ) {i i' : V₁} (hii' : i ≠ i') :
    (designSubmatrix X i)ᵀ * designSubmatrix X i' =
      completelySymmetricMatrix V₂ (Λ.lam21 : ℝ) (Λ.lam22 : ℝ) := by
  have hgram := (isMatrixSBBDStar_iff_matrixConditions.mp h).2
  ext j j'; by_cases hjj' : j = j'
  · subst hjj'; simpa using hgram.2.2.1 i i' hii' j
  · simpa [hjj'] using hgram.2.2.2 i i' hii' j j' hjj'

/-- Kronecker decomposition $X^T X = I_{V_1} \otimes (X_i^T X_i) + (J_{V_1} - I_{V_1}) \otimes
(X_i^T X_{i'})$ for any distinct left vertices `i ≠ i'` under `IsMatrixSBBDStar X Λ`. -/
theorem IsMatrixSBBDStar.gram_eq_kronecker_submatrix {V₁ V₂ ι : Type*} [Fintype ι]
    [DecidableEq V₁] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (h : IsMatrixSBBDStar X Λ) {i i' : V₁} (hii' : i ≠ i') :
    Xᵀ * X = (1 : Matrix V₁ V₁ ℝ) ⊗ₖ ((designSubmatrix X i)ᵀ * designSubmatrix X i) +
      (allOnesMatrix V₁ ℝ - 1) ⊗ₖ ((designSubmatrix X i)ᵀ * designSubmatrix X i') := by
  classical
  rw [(isMatrixSBBDStar_iff_gram_eq.mp h).2, h.designSubmatrix_gram_self i,
    h.designSubmatrix_gram_ne hii', doubleCompletelySymmetricMatrix_def]

end DesignMatrices

/-! ### 4. Statistical Model, Concrete Examples, Non-Spanning Separation, and DropConnect Masks -/

section StatisticalModelAndExamples

/-- Zero-row-sum and zero-column-sum identifiability constraints on an edge-interaction effect
vector $\tau : V_1 \times V_2 \to \mathbb{R}$. -/
def IsInteractionEffectVec {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (τ : V₁ × V₂ → ℝ) : Prop :=
  (∀ i : V₁, ∑ j : V₂, τ (i, j) = 0) ∧ ∀ j : V₂, ∑ i : V₁, τ (i, j) = 0

theorem isInteractionEffectVec_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (τ : V₁ × V₂ → ℝ) :
    IsInteractionEffectVec τ =
      ((∀ i : V₁, ∑ j : V₂, τ (i, j) = 0) ∧ ∀ j : V₂, ∑ i : V₁, τ (i, j) = 0) := rfl

@[simp, grind =] theorem isInteractionEffectVec_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {τ : V₁ × V₂ → ℝ} :
    IsInteractionEffectVec τ ↔
      (∀ i : V₁, ∑ j : V₂, τ (i, j) = 0) ∧ ∀ j : V₂, ∑ i : V₁, τ (i, j) = 0 := Iff.rfl

/-- Every interaction-effect vector has zero grand sum across `V₁ × V₂`. -/
theorem IsInteractionEffectVec.sum_eq_zero {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {τ : V₁ × V₂ → ℝ} (hτ : IsInteractionEffectVec τ) : ∑ p : V₁ × V₂, τ p = 0 := by
  rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun i _ ↦ hτ.1 i

/-- Observation response vector $\mathbf{y} = \mathbf{X}\boldsymbol{\tau} + \boldsymbol{\epsilon}$
of the bipartite edge-effect linear statistical model. -/
def linearModelResponse {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    (X : Matrix ι (V₁ × V₂) ℝ) (τ : V₁ × V₂ → ℝ) (ε : ι → ℝ) : ι → ℝ := X *ᵥ τ + ε

theorem linearModelResponse_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    (X : Matrix ι (V₁ × V₂) ℝ) (τ : V₁ × V₂ → ℝ) (ε : ι → ℝ) :
    linearModelResponse X τ ε = X *ᵥ τ + ε := rfl

@[simp, grind =] theorem linearModelResponse_apply {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    (X : Matrix ι (V₁ × V₂) ℝ) (τ : V₁ × V₂ → ℝ) (ε : ι → ℝ) (k : ι) :
    linearModelResponse X τ ε k = (X *ᵥ τ) k + ε k := rfl

/-- For `X = designMatrix ℝ blocks`, the `k`-th response observation equals the sum of edge effects
`τ (i, j)` over edges active in `blocks k`, plus the error term `ε k`. -/
theorem linearModelResponse_designMatrix_apply {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) [∀ k, DecidableRel (blocks k).Adj]
    (τ : V₁ × V₂ → ℝ) (ε : ι → ℝ) (k : ι) :
    linearModelResponse (designMatrix ℝ blocks) τ ε k =
      (∑ p ∈ (Finset.univ : Finset (V₁ × V₂)).filter
        (fun p ↦ (blocks k).Adj (Sum.inl p.1) (Sum.inr p.2)), τ p) + ε k := by
  rw [linearModelResponse_apply, Matrix.mulVec, dotProduct, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [designMatrix_apply]; split_ifs <;> simp

/-- Binary `(0, 1)`-entries for the introductory three-row selection matrix on $K_{2, 3}$. -/
def example11Entry : Fin 3 → Fin 2 × Fin 3 → ℕ
  | 0, (0, 1) | 0, (1, 0) | 1, (0, 0) | 1, (1, 2) | 2, (0, 0) | 2, (0, 1) => 0
  | _, _ => 1

theorem example11Entry_def (k : Fin 3) (p : Fin 2 × Fin 3) :
    example11Entry k p = if (k = 0 ∧ (p = (0, 1) ∨ p = (1, 0))) ∨
      (k = 1 ∧ (p = (0, 0) ∨ p = (1, 2))) ∨ (k = 2 ∧ (p = (0, 0) ∨ p = (0, 1))) then 0 else 1 := by
  revert k p; decide

@[simp, grind =] theorem example11Entry_mul_self (k : Fin 3) (p : Fin 2 × Fin 3) :
    example11Entry k p * example11Entry k p = example11Entry k p := by revert k p; decide

/-- Concrete $3 \times 6$ selection matrix on `Fin 2 × Fin 3` with rows `[1, 0, 1, 0, 1, 1]`,
`[0, 1, 1, 1, 1, 0]`, and `[0, 0, 1, 1, 1, 1]`. -/
def example11Matrix : Matrix (Fin 3) (Fin 2 × Fin 3) ℝ :=
  Matrix.of fun k p ↦ (example11Entry k p : ℝ)

theorem example11Matrix_def :
    example11Matrix = Matrix.of fun k p ↦ (example11Entry k p : ℝ) := rfl

@[simp, grind =] theorem example11Matrix_apply (k : Fin 3) (p : Fin 2 × Fin 3) :
    example11Matrix k p = (example11Entry k p : ℝ) := rfl

/-- `example11Matrix` is a $(0, 1)$-matrix satisfying the spanning condition on $K_{2, 3}$. -/
theorem hasMatrixSpanningCondition_example11Matrix :
    IsZeroOneMatrix example11Matrix ∧ HasMatrixSpanningCondition example11Matrix := by
  have h01 : IsZeroOneMatrix example11Matrix := by
    have hnat : ∀ (k : Fin 3) (p : Fin 2 × Fin 3),
        example11Entry k p = 0 ∨ example11Entry k p = 1 := by decide
    intro k p; rcases hnat k p with h | h <;> simp [h]
  refine ⟨h01, ?_⟩; rw [hasMatrixSpanningCondition_def]
  have hrow : ∀ (i : Fin 2) (k : Fin 3), ∃ j : Fin 3, example11Entry k (i, j) = 1 := by decide
  have hcol : ∀ (k : Fin 3) (j : Fin 3), ∑ i : Fin 2, example11Entry k (i, j) ≠ 0 := by decide
  refine ⟨fun i k hzero ↦ ?_, fun k j ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hrow i k; have hj0 : example11Matrix k (i, j) = 0 := congr_fun hzero j
    simp [hj] at hj0
  · rw [Matrix.sum_apply]
    simp only [designSubmatrix_apply, example11Matrix_apply, ← Nat.cast_sum, Nat.cast_ne_zero]
    exact hcol k j

/-- Explicit selected-effect sums for the three rows of `example11Matrix` on $K_{2, 3}$. -/
theorem linearModelResponse_example11Matrix (τ : Fin 2 × Fin 3 → ℝ) (ε : Fin 3 → ℝ) :
    linearModelResponse example11Matrix τ ε 0 =
        τ (0, 0) + τ (0, 2) + τ (1, 1) + τ (1, 2) + ε 0 ∧
      linearModelResponse example11Matrix τ ε 1 =
        τ (0, 1) + τ (0, 2) + τ (1, 0) + τ (1, 1) + ε 1 ∧
      linearModelResponse example11Matrix τ ε 2 =
        τ (0, 2) + τ (1, 0) + τ (1, 1) + τ (1, 2) + ε 2 := by
  simp only [linearModelResponse_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three, example11Matrix_apply, example11Entry_def]
  norm_num; refine ⟨by ring, by ring, by ring⟩

/-- Binary `(0, 1)`-entries of the $9 \times 9$ partitioned design matrix $[X_1 \mid X_2 \mid X_3]$
of $\mathrm{SBBD}(3, 3, 9 ; (6, 3, 4, 4))$ on $K_{3, 3}$. -/
def example21Entry : Fin 9 → Fin 3 × Fin 3 → ℕ
  | 0, (0, 0) | 0, (1, 2) | 0, (2, 2) | 1, (0, 1) | 1, (1, 0) | 1, (2, 0)
  | 2, (0, 2) | 2, (1, 1) | 2, (2, 1) | 3, (0, 0) | 3, (1, 0) | 3, (2, 1)
  | 4, (0, 1) | 4, (1, 1) | 4, (2, 2) | 5, (0, 2) | 5, (1, 2) | 5, (2, 0)
  | 6, (0, 0) | 6, (1, 1) | 6, (2, 0) | 7, (0, 1) | 7, (1, 2) | 7, (2, 1)
  | 8, (0, 2) | 8, (1, 0) | 8, (2, 2) => 0
  | _, _ => 1

theorem example21Entry_def (k : Fin 9) (p : Fin 3 × Fin 3) :
    example21Entry k p = match k, p with
      | 0, (0, 0) | 0, (1, 2) | 0, (2, 2) | 1, (0, 1) | 1, (1, 0) | 1, (2, 0)
      | 2, (0, 2) | 2, (1, 1) | 2, (2, 1) | 3, (0, 0) | 3, (1, 0) | 3, (2, 1)
      | 4, (0, 1) | 4, (1, 1) | 4, (2, 2) | 5, (0, 2) | 5, (1, 2) | 5, (2, 0)
      | 6, (0, 0) | 6, (1, 1) | 6, (2, 0) | 7, (0, 1) | 7, (1, 2) | 7, (2, 1)
      | 8, (0, 2) | 8, (1, 0) | 8, (2, 2) => 0
      | _, _ => 1 := rfl

@[simp, grind =] theorem example21Entry_mul_self (k : Fin 9) (p : Fin 3 × Fin 3) :
    example21Entry k p * example21Entry k p = example21Entry k p := by revert k p; decide

/-- The $9 \times 9$ real design matrix $X = [X_1 \mid X_2 \mid X_3]$ realizing an
$\mathrm{SBBD}(3, 3, 9 ; (6, 3, 4, 4))$ on $K_{3, 3}$. -/
def example21Matrix : Matrix (Fin 9) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun k p ↦ (example21Entry k p : ℝ)

theorem example21Matrix_def :
    example21Matrix = Matrix.of fun k p ↦ (example21Entry k p : ℝ) := rfl

@[simp, grind =] theorem example21Matrix_apply (k : Fin 9) (p : Fin 3 × Fin 3) :
    example21Matrix k p = (example21Entry k p : ℝ) := rfl

/-- `example21Matrix` is a $(0, 1)$-matrix. -/
theorem isZeroOneMatrix_example21Matrix : IsZeroOneMatrix example21Matrix := by
  have hnat : ∀ (k : Fin 9) (p : Fin 3 × Fin 3),
      example21Entry k p = 0 ∨ example21Entry k p = 1 := by decide
  intro k p; rcases hnat k p with h | h <;> simp [h]

/-- Exact double completely symmetric information matrix identity for `example21Matrix`:
$X^T X = I_3 \otimes (6 I_3 + 3(J_3 - I_3)) + (J_3 - I_3) \otimes 4 J_3$. -/
theorem gram_example21Matrix : example21Matrixᵀ * example21Matrix =
    doubleCompletelySymmetricMatrix (Fin 3) (Fin 3) 6 3 4 4 := by
  have hgram_nat : ∀ p q : Fin 3 × Fin 3,
      (∑ k : Fin 9, example21Entry k p * example21Entry k q) =
        if p.1 = q.1 then (if p.2 = q.2 then 6 else 3) else 4 := by decide
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hcast : (example21Matrixᵀ * example21Matrix) (i₁, j₁) (i₂, j₂) =
      ((∑ k : Fin 9, example21Entry k (i₁, j₁) * example21Entry k (i₂, j₂) : ℕ) : ℝ) := by
    simp [Matrix.mul_apply]
  rw [hcast, hgram_nat (i₁, j₁) (i₂, j₂)]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hi hj; simp
  · subst hi; simp [hj]
  · subst hj; simp [hi]
  · simp [hi, hj]

/-- `example21Matrix` satisfies `HasMatrixSpanningCondition`. -/
theorem hasMatrixSpanningCondition_example21Matrix :
    HasMatrixSpanningCondition example21Matrix := by
  rw [hasMatrixSpanningCondition_def]
  have hrow : ∀ (i : Fin 3) (k : Fin 9), ∃ j : Fin 3, example21Entry k (i, j) = 1 := by decide
  have hcol : ∀ (k : Fin 9) (j : Fin 3), ∑ i : Fin 3, example21Entry k (i, j) ≠ 0 := by decide
  refine ⟨fun i k hzero ↦ ?_, fun k j ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hrow i k; have hj0 : example21Matrix k (i, j) = 0 := congr_fun hzero j
    simp [hj] at hj0
  · rw [Matrix.sum_apply]
    simp only [designSubmatrix_apply, example21Matrix_apply, ← Nat.cast_sum, Nat.cast_ne_zero]
    exact hcol k j

/-- `example21Matrix` is the design matrix of an SBBD with $\Lambda = (6, 3, 4, 4)$. -/
theorem isMatrixSBBD_example21Matrix : IsMatrixSBBD example21Matrix ⟨6, 3, 4, 4⟩ :=
  isMatrixSBBD_iff_spanning_and_star.mpr ⟨hasMatrixSpanningCondition_example21Matrix,
    isMatrixSBBDStar_iff_gram_eq.mpr ⟨isZeroOneMatrix_example21Matrix, gram_example21Matrix⟩⟩

/-- Reconstructed blocks of `example21Matrix` form an $\mathrm{SBBD}(3, 3, 9 ; (6, 3, 4, 4))$. -/
theorem isSBBDWithParams_example21Matrix :
    IsSBBDWithParams (blocksOfMatrix example21Matrix) 3 3 9 ⟨6, 3, 4, 4⟩ :=
  isSBBDWithParams_fin_iff.mpr isMatrixSBBD_example21Matrix.2

/-- Non-degenerate $3 \times 6$ $(0, 1)$-matrix on `Fin 2 × Fin 3` ($v_1 = 2 < v_2 = 3, N = 3$)
omitting right vertex `j = k` in block `k`, satisfying `IsMatrixSBBDStar` with positive parameters
$\Lambda = (2, 1, 2, 1)$ while failing the spanning condition on $V_2$. -/
def nonSpanningSBBDStarExample : Matrix (Fin 3) (Fin 2 × Fin 3) ℝ :=
  Matrix.of fun k p ↦ if p.2 = k then 0 else 1

theorem nonSpanningSBBDStarExample_def :
    nonSpanningSBBDStarExample = Matrix.of fun k p ↦ if p.2 = k then 0 else 1 := rfl

@[simp, grind =] theorem nonSpanningSBBDStarExample_apply (k : Fin 3) (p : Fin 2 × Fin 3) :
    nonSpanningSBBDStarExample k p = if p.2 = k then 0 else 1 := rfl

/-- `nonSpanningSBBDStarExample` satisfies `IsMatrixSBBDStar` with $\Lambda = (2, 1, 2, 1)$. -/
theorem isMatrixSBBDStar_nonSpanningSBBDStarExample :
    IsMatrixSBBDStar nonSpanningSBBDStarExample ⟨2, 1, 2, 1⟩ := by
  rw [isMatrixSBBDStar_iff_gram_eq]
  refine ⟨fun k p ↦ ?_, ?_⟩
  · rw [nonSpanningSBBDStarExample_apply]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have hnat : ∀ p q : Fin 2 × Fin 3,
        (∑ k : Fin 3, (if p.2 = k then 0 else 1) * (if q.2 = k then 0 else 1) : ℕ) =
          if p.2 = q.2 then 2 else 1 := by decide
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have hcast : (nonSpanningSBBDStarExampleᵀ * nonSpanningSBBDStarExample) (i₁, j₁) (i₂, j₂) =
        ((∑ k : Fin 3, (if j₁ = k then 0 else 1) * (if j₂ = k then 0 else 1) : ℕ) : ℝ) := by
      rw [Matrix.mul_apply, Nat.cast_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.transpose_apply, nonSpanningSBBDStarExample_apply]; split_ifs <;> simp
    rw [hcast, hnat (i₁, j₁) (i₂, j₂)]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
    · subst hi hj; simp
    · subst hi; simp [hj]
    · subst hj; simp [hi]
    · simp [hi, hj]

/-- `nonSpanningSBBDStarExample` fails `HasMatrixSpanningCondition`. -/
theorem not_hasMatrixSpanningCondition_nonSpanningSBBDStarExample :
    ¬ HasMatrixSpanningCondition nonSpanningSBBDStarExample := by
  rw [hasMatrixSpanningCondition_def]; rintro ⟨_, hcol⟩; refine hcol 0 0 ?_; simp [Matrix.sum_apply]

/-- `nonSpanningSBBDStarExample` is not an `IsMatrixSBBD` for any parameter quadruple `Λ`. -/
theorem not_isMatrixSBBD_nonSpanningSBBDStarExample (Λ : SBBDParams) :
    ¬ IsMatrixSBBD nonSpanningSBBDStarExample Λ :=
  fun h ↦ not_hasMatrixSpanningCondition_nonSpanningSBBDStarExample h.hasMatrixSpanningCondition

/-- Strict separation at block level: there exist finite vertex parts and block families satisfying
`IsSBBDStar` with all parameters positive that fail `IsSBBD`. -/
theorem exists_isSBBDStar_and_not_isSBBD :
    ∃ (blocks : Fin 3 → SimpleGraph (Fin 2 ⊕ Fin 3)) (Λ : SBBDParams),
      IsSBBDStar blocks Λ ∧ ¬ IsSBBD blocks Λ :=
  ⟨blocksOfMatrix nonSpanningSBBDStarExample, ⟨2, 1, 2, 1⟩,
    isMatrixSBBDStar_nonSpanningSBBDStarExample.2,
    fun h ↦ not_isMatrixSBBD_nonSpanningSBBDStarExample ⟨2, 1, 2, 1⟩
      ⟨isMatrixSBBDStar_nonSpanningSBBDStarExample.1, h⟩⟩

end StatisticalModelAndExamples

/-! ### 5. Multi-Layer Empirical Loss and SBBD Connection-Layer Sparsification -/

section DeepLearningSparsification

/-- Multi-sample squared-error empirical objective
$E(\boldsymbol{W}) = \frac{1}{2} \sum_{i \in \iota} \|d_i - y_i\|^2$ comparing target outputs `d`
against network outputs `y`. -/
noncomputable def networkEmpiricalLoss {ι Y : Type*} [Fintype ι] [SeminormedAddCommGroup Y]
    (d y : ι → Y) : ℝ := (1 / 2 : ℝ) * ∑ i : ι, ‖d i - y i‖ ^ 2

theorem networkEmpiricalLoss_def {ι Y : Type*} [Fintype ι] [SeminormedAddCommGroup Y]
    (d y : ι → Y) : networkEmpiricalLoss d y = (1 / 2 : ℝ) * ∑ i : ι, ‖d i - y i‖ ^ 2 := rfl

@[simp, grind =] theorem networkEmpiricalLoss_self {ι Y : Type*} [Fintype ι]
    [SeminormedAddCommGroup Y] (d : ι → Y) : networkEmpiricalLoss d d = 0 := by
  simp [networkEmpiricalLoss_def]

/-- The squared-error empirical objective `networkEmpiricalLoss d y` is always nonnegative. -/
theorem networkEmpiricalLoss_nonneg {ι Y : Type*} [Fintype ι] [SeminormedAddCommGroup Y]
    (d y : ι → Y) : 0 ≤ networkEmpiricalLoss d y := by
  rw [networkEmpiricalLoss_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Over a normed additive commutative group `Y`, `networkEmpiricalLoss d y = 0 ↔ d = y`. -/
theorem networkEmpiricalLoss_eq_zero_iff {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y]
    {d y : ι → Y} : networkEmpiricalLoss d y = 0 ↔ d = y := by
  rw [networkEmpiricalLoss_def, mul_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · rintro (hnum | hsum)
    · norm_num at hnum
    · ext i; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i))))
  · rintro rfl; exact Or.inr fun _ _ ↦ by simp

/-- A multi-layer edge-sparsification mask across `L` connection layers is a *bipartite connection
mask* if each layer mask is a subgraph of
`completeBipartiteGraph (Nodes ℓ.castSucc) (Nodes ℓ.succ)`. -/
def IsMultiLayerBipartiteMask {L : ℕ} {Nodes : Fin (L + 1) → Type*}
    (masks : ∀ ℓ : Fin L, SimpleGraph (Nodes ℓ.castSucc ⊕ Nodes ℓ.succ)) : Prop :=
  ∀ ℓ : Fin L, IsBipartiteBlock (Nodes ℓ.castSucc) (Nodes ℓ.succ) (masks ℓ)

theorem isMultiLayerBipartiteMask_def {L : ℕ} {Nodes : Fin (L + 1) → Type*}
    (masks : ∀ ℓ : Fin L, SimpleGraph (Nodes ℓ.castSucc ⊕ Nodes ℓ.succ)) :
    IsMultiLayerBipartiteMask masks =
      ∀ ℓ : Fin L, IsBipartiteBlock (Nodes ℓ.castSucc) (Nodes ℓ.succ) (masks ℓ) := rfl

@[simp, grind =] theorem isMultiLayerBipartiteMask_iff {L : ℕ} {Nodes : Fin (L + 1) → Type*}
    {masks : ∀ ℓ : Fin L, SimpleGraph (Nodes ℓ.castSucc ⊕ Nodes ℓ.succ)} :
    IsMultiLayerBipartiteMask masks ↔
      ∀ ℓ : Fin L, IsBipartiteBlock (Nodes ℓ.castSucc) (Nodes ℓ.succ) (masks ℓ) := Iff.rfl

/-- A multi-layer connection mask `masks` is a *spanning connection mask* if every connection layer
`masks ℓ` is a spanning bipartite block between `Nodes ℓ.castSucc` and `Nodes ℓ.succ`. -/
def IsMultiLayerSpanningMask {L : ℕ} {Nodes : Fin (L + 1) → Type*}
    (masks : ∀ ℓ : Fin L, SimpleGraph (Nodes ℓ.castSucc ⊕ Nodes ℓ.succ)) : Prop :=
  ∀ ℓ : Fin L, IsSpanningBipartiteBlock (Nodes ℓ.castSucc) (Nodes ℓ.succ) (masks ℓ)

theorem isMultiLayerSpanningMask_def {L : ℕ} {Nodes : Fin (L + 1) → Type*}
    (masks : ∀ ℓ : Fin L, SimpleGraph (Nodes ℓ.castSucc ⊕ Nodes ℓ.succ)) :
    IsMultiLayerSpanningMask masks =
      ∀ ℓ : Fin L, IsSpanningBipartiteBlock (Nodes ℓ.castSucc) (Nodes ℓ.succ) (masks ℓ) := rfl

@[simp, grind =] theorem isMultiLayerSpanningMask_iff {L : ℕ} {Nodes : Fin (L + 1) → Type*}
    {masks : ∀ ℓ : Fin L, SimpleGraph (Nodes ℓ.castSucc ⊕ Nodes ℓ.succ)} :
    IsMultiLayerSpanningMask masks ↔
      ∀ ℓ : Fin L, IsSpanningBipartiteBlock (Nodes ℓ.castSucc) (Nodes ℓ.succ) (masks ℓ) := Iff.rfl

/-- Every multi-layer spanning connection mask is a multi-layer bipartite connection mask. -/
theorem IsMultiLayerSpanningMask.isMultiLayerBipartiteMask {L : ℕ} {Nodes : Fin (L + 1) → Type*}
    {masks : ∀ ℓ : Fin L, SimpleGraph (Nodes ℓ.castSucc ⊕ Nodes ℓ.succ)}
    (h : IsMultiLayerSpanningMask masks) : IsMultiLayerBipartiteMask masks :=
  fun ℓ ↦ (h ℓ).isBipartiteBlock

/-- Under `IsMultiLayerSpanningMask`, every source node in layer `ℓ.castSucc` has at least one
outgoing active connection to layer `ℓ.succ`. -/
theorem IsMultiLayerSpanningMask.exists_outgoing_connection {L : ℕ} {Nodes : Fin (L + 1) → Type*}
    {masks : ∀ ℓ : Fin L, SimpleGraph (Nodes ℓ.castSucc ⊕ Nodes ℓ.succ)}
    (h : IsMultiLayerSpanningMask masks) (ℓ : Fin L) (u : Nodes ℓ.castSucc) :
    ∃ v : Nodes ℓ.succ, (masks ℓ).Adj (Sum.inl u) (Sum.inr v) := (h ℓ).exists_adj_inr u

/-- Under `IsMultiLayerSpanningMask`, every target node in layer `ℓ.succ` has at least one
incoming active connection from layer `ℓ.castSucc`. -/
theorem IsMultiLayerSpanningMask.exists_incoming_connection {L : ℕ} {Nodes : Fin (L + 1) → Type*}
    {masks : ∀ ℓ : Fin L, SimpleGraph (Nodes ℓ.castSucc ⊕ Nodes ℓ.succ)}
    (h : IsMultiLayerSpanningMask masks) (ℓ : Fin L) (v : Nodes ℓ.succ) :
    ∃ u : Nodes ℓ.castSucc, (masks ℓ).Adj (Sum.inl u) (Sum.inr v) := (h ℓ).exists_adj_inl v

/-- Selecting any block `choice ℓ` independently from an SBBD `designs ℓ` at each connection layer
`ℓ : Fin L` yields an `IsMultiLayerSpanningMask`, guaranteeing outgoing and incoming active
connections for all nodes at every connection layer. -/
theorem sbbd_layerwise_sparsification_no_isolated_nodes {L : ℕ} {Nodes : Fin (L + 1) → Type*}
    {ι : Fin L → Type*} [∀ ℓ, Fintype (ι ℓ)]
    {designs : ∀ ℓ : Fin L, ι ℓ → SimpleGraph (Nodes ℓ.castSucc ⊕ Nodes ℓ.succ)}
    {Λ : Fin L → SBBDParams} (hSBBD : ∀ ℓ : Fin L, IsSBBD (designs ℓ) (Λ ℓ))
    (choice : ∀ ℓ : Fin L, ι ℓ) :
    IsMultiLayerSpanningMask (fun ℓ ↦ designs ℓ (choice ℓ)) ∧
      (∀ (ℓ : Fin L) (u : Nodes ℓ.castSucc),
        ∃ v : Nodes ℓ.succ, (designs ℓ (choice ℓ)).Adj (Sum.inl u) (Sum.inr v)) ∧
      ∀ (ℓ : Fin L) (v : Nodes ℓ.succ),
        ∃ u : Nodes ℓ.castSucc, (designs ℓ (choice ℓ)).Adj (Sum.inl u) (Sum.inr v) := by
  have hmask : IsMultiLayerSpanningMask (fun ℓ ↦ designs ℓ (choice ℓ)) :=
    fun ℓ ↦ (hSBBD ℓ).isSpanningBipartiteBlock (choice ℓ)
  exact ⟨hmask, hmask.exists_outgoing_connection, hmask.exists_incoming_connection⟩

/-- Concrete two-connection-layer DropConnect edge-subset mask on three-node layers (`Fin 3`)
retaining active bipartite edges to `v ≠ 2` while leaving target node `2 : Fin 3` with zero
incoming connections. -/
def dropConnectIsolatedTargetExample :
    ∀ ℓ : Fin 2, SimpleGraph ((fun _ : Fin 3 ↦ Fin 3) ℓ.castSucc ⊕ (fun _ : Fin 3 ↦ Fin 3) ℓ.succ)
  | _ =>
    { Adj := fun u w ↦ Sum.casesOn u
        (fun _ ↦ Sum.casesOn w (fun _ ↦ False) (fun v ↦ v ≠ 2))
        (fun v ↦ Sum.casesOn w (fun _ ↦ v ≠ 2) (fun _ ↦ False))
      symm := ⟨fun u w h ↦ by cases u <;> cases w <;> exact h⟩
      loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ }

theorem dropConnectIsolatedTargetExample_def (ℓ : Fin 2) :
    dropConnectIsolatedTargetExample ℓ =
      { Adj := fun u w ↦ Sum.casesOn u
          (fun _ ↦ Sum.casesOn w (fun _ ↦ False) (fun v ↦ v ≠ 2))
          (fun v ↦ Sum.casesOn w (fun _ ↦ v ≠ 2) (fun _ ↦ False))
        symm := ⟨fun u w h ↦ by cases u <;> cases w <;> exact h⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := rfl

@[simp, grind =] theorem dropConnectIsolatedTargetExample_adj_inl_inr (ℓ : Fin 2) (u v : Fin 3) :
    (dropConnectIsolatedTargetExample ℓ).Adj (Sum.inl u) (Sum.inr v) ↔ v ≠ 2 := Iff.rfl

/-- `dropConnectIsolatedTargetExample` is a valid multi-layer bipartite edge-subset mask in which
every source node has outgoing active connections, yet target node `2 : Fin 3` has zero incoming
active connections (and therefore `¬ IsMultiLayerSpanningMask`). -/
theorem dropConnectIsolatedTargetExample_has_zero_incoming_target :
    IsMultiLayerBipartiteMask (Nodes := fun _ ↦ Fin 3) dropConnectIsolatedTargetExample ∧
      (∀ (ℓ : Fin 2) (u : Fin 3),
        ∃ v : Fin 3, (dropConnectIsolatedTargetExample ℓ).Adj (Sum.inl u) (Sum.inr v)) ∧
      (∃ (ℓ : Fin 2) (v : Fin 3),
        ∀ u : Fin 3, ¬ (dropConnectIsolatedTargetExample ℓ).Adj (Sum.inl u) (Sum.inr v)) ∧
      ¬ IsMultiLayerSpanningMask (Nodes := fun _ ↦ Fin 3) dropConnectIsolatedTargetExample := by
  refine ⟨fun ℓ ↦ ?_, fun _ _ ↦ ⟨0, by simp⟩, ⟨0, 2, fun _ ↦ by simp⟩, fun hspan ↦ ?_⟩
  · rw [isBipartiteBlock_iff, le_completeBipartiteGraph_iff]
    exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  · obtain ⟨_, hu⟩ := hspan.exists_incoming_connection 0 2
    exact hu rfl

end DeepLearningSparsification

end Papers.arxiv_2308_16401
