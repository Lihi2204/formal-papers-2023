module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Crombez, Guilherme D. da Fonseca,
   Florian Fontan, Yan Gerard, Aldo Gonzalez-Lorenzo, Pascal Lafourcade, Luc Libralesso,
   Benjamin Momège, Jack Spalding-Jamieson, Brandon Zhang, Da Wei Zheng, "Conflict Optimization
   for Binary CSP Applied to Minimum Partition into Plane Subgraphs and Graph Coloring",
   arXiv:2303.09632, https://arxiv.org/abs/2303.09632. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Geometry.Euclidean.SegmentGraph

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum Partition into Plane Subgraphs and Crossing Graph Coloring

Formalizes the geometric reduction from *minimum partition into plane subgraphs* to vertex
coloring of the segment crossing graph, the clique optimality certificate, clique color-fixing
invariance, and the parallel-segments independent-set property from `arXiv:2303.09632`
(Section 1, lines 54–57 and 128–130; Section 3.1, line 261; Section 5, line 351; Section 6,
line 402).

## Main definitions

* `Papers.arxiv_2303_09632.edgesCross`: two distinct edges of a `EuclideanGeometry.SegmentGraph`
  cross if their closed segments share a point that is not a common endpoint.
* `Papers.arxiv_2303_09632.crossingGraph`: the intersection/crossing conflict graph $G'$ whose
  vertices are the segments of $G$ and whose edges join pairs of crossing segments.
* `Papers.arxiv_2303_09632.IsPlaneSubgraph`: a subset of edges containing no crossing pair.
* `Papers.arxiv_2303_09632.PlanePartition`: a partition of the edge set of a segment graph into
  plane subgraphs.
* `Papers.arxiv_2303_09632.minPlaneSubgraphs`: the minimum number of plane subgraphs needed to
  partition the edges of a segment graph.

## Main results

* `Papers.arxiv_2303_09632.planePartitionEquivColoring`: exact bijection between partitions of
  the edges of $G$ into $\alpha$-indexed plane subgraphs and $\alpha$-vertex colorings of
  `crossingGraph G`.
* `Papers.arxiv_2303_09632.minPlaneSubgraphs_eq_chromaticNumber`: the minimum number of plane
  subgraphs equals `(crossingGraph G).chromaticNumber`.
* `Papers.arxiv_2303_09632.chromaticNumber_eq_of_isNClique_of_coloring`: a clique of size $k$
  certifies optimality of a $k$-coloring.
* `Papers.arxiv_2303_09632.exists_coloring_extending_clique_iff`: fixing distinct colors on any
  clique $K$ preserves $k$-colorability (justifying clique freezing in Section 5).
* `Papers.arxiv_2303_09632.isPlaneSubgraph_parallel_family`: segments lying on pairwise distinct
  parallel lines form a plane subgraph (independent set in the crossing graph).
-/

public section

namespace Papers.arxiv_2303_09632

open EuclideanGeometry

section CrossingGraph

variable {V EId E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two edges `e₁` and `e₂` of a segment graph `G` *cross* (`main.tex:55-56`) if they are distinct
and their closed segments share a point that is not a common endpoint of both segments. -/
def edgesCross (G : SegmentGraph V EId E) (e₁ e₂ : EId) : Prop :=
  e₁ ≠ e₂ ∧ ∃ p : E, p ∈ G.edgeSegment e₁ ∧ p ∈ G.edgeSegment e₂ ∧
    ¬ (p ∈ ({G.startPt e₁, G.endPt e₁} : Set E) ∧ p ∈ ({G.startPt e₂, G.endPt e₂} : Set E))

/-- Characterization of `edgesCross`. -/
theorem edgesCross_iff (G : SegmentGraph V EId E) (e₁ e₂ : EId) :
    edgesCross G e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ p : E, p ∈ G.edgeSegment e₁ ∧ p ∈ G.edgeSegment e₂ ∧
        ¬ (p ∈ ({G.startPt e₁, G.endPt e₁} : Set E) ∧
          p ∈ ({G.startPt e₂, G.endPt e₂} : Set E)) :=
  Iff.rfl

/-- No edge crosses itself. -/
theorem edgesCross_irrefl (G : SegmentGraph V EId E) (e : EId) : ¬ edgesCross G e e :=
  fun h ↦ h.1 rfl

/-- The crossing relation on edges is symmetric. -/
theorem edgesCross_symm {G : SegmentGraph V EId E} {e₁ e₂ : EId} (h : edgesCross G e₁ e₂) :
    edgesCross G e₂ e₁ := by
  rcases h with ⟨hne, p, hp₁, hp₂, hnot⟩
  exact ⟨hne.symm, p, hp₂, hp₁, fun ⟨h₂, h₁⟩ ↦ hnot ⟨h₁, h₂⟩⟩

/-- Disjoint edge segments do not cross. -/
theorem not_edgesCross_of_disjoint {G : SegmentGraph V EId E} {e₁ e₂ : EId}
    (hdisj : Disjoint (G.edgeSegment e₁) (G.edgeSegment e₂)) : ¬ edgesCross G e₁ e₂ := by
  rintro ⟨_, p, hp₁, hp₂, _⟩
  exact Set.disjoint_left.mp hdisj hp₁ hp₂

/-- Two segments that intersect only at common endpoints do not cross (`main.tex:56`). -/
theorem not_edgesCross_of_inter_subset_common_endpoints {G : SegmentGraph V EId E} {e₁ e₂ : EId}
    (hsub : G.edgeSegment e₁ ∩ G.edgeSegment e₂ ⊆
      ({G.startPt e₁, G.endPt e₁} : Set E) ∩ {G.startPt e₂, G.endPt e₂}) :
    ¬ edgesCross G e₁ e₂ := by
  rintro ⟨_, p, hp₁, hp₂, hnot⟩
  exact hnot (hsub ⟨hp₁, hp₂⟩)

/-- If two distinct edges share a point in the open interior of a non-degenerate edge `e₁`,
then they cross. -/
theorem edgesCross_of_mem_openSegment {G : SegmentGraph V EId E} {e₁ e₂ : EId}
    (hne : e₁ ≠ e₂) (hnondeg : G.startPt e₁ ≠ G.endPt e₁) {p : E}
    (hp₁ : p ∈ openSegment ℝ (G.startPt e₁) (G.endPt e₁))
    (hp₂ : p ∈ G.edgeSegment e₂) :
    edgesCross G e₁ e₂ := by
  refine ⟨hne, p, ?_, hp₂, ?_⟩
  · rw [SegmentGraph.edgeSegment_def]
    exact openSegment_subset_segment ℝ (G.startPt e₁) (G.endPt e₁) hp₁
  · rintro ⟨hend₁, _⟩
    rcases Set.mem_insert_iff.mp hend₁ with rfl | hmem
    · exact hnondeg ((left_mem_openSegment_iff (𝕜 := ℝ)).mp hp₁)
    · rw [Set.mem_singleton_iff] at hmem
      subst hmem
      exact hnondeg ((right_mem_openSegment_iff (𝕜 := ℝ)).mp hp₁)

/-- The crossing intersection conflict graph $G'$ of a segment graph $G$ (`main.tex:56`):
vertices are the edges (segments) of $G$, and two vertices are adjacent iff their segments
cross. -/
def crossingGraph (G : SegmentGraph V EId E) : SimpleGraph EId where
  Adj := edgesCross G
  symm := ⟨fun _ _ h ↦ edgesCross_symm h⟩
  loopless := ⟨edgesCross_irrefl G⟩

/-- Adjacency in `crossingGraph G` is precisely `edgesCross G`. -/
@[simp]
theorem crossingGraph_adj (G : SegmentGraph V EId E) (e₁ e₂ : EId) :
    (crossingGraph G).Adj e₁ e₂ ↔ edgesCross G e₁ e₂ :=
  Iff.rfl

/-- A set of edges of a segment graph `G` forms a *plane subgraph* (`main.tex:55`) when no two
edges in the set cross. -/
def IsPlaneSubgraph (G : SegmentGraph V EId E) (F : Set EId) : Prop :=
  ∀ ⦃e₁⦄, e₁ ∈ F → ∀ ⦃e₂⦄, e₂ ∈ F → ¬ edgesCross G e₁ e₂

/-- A subset of edges is a plane subgraph iff it is an independent set in `crossingGraph G`. -/
theorem isPlaneSubgraph_iff_isIndepSet (G : SegmentGraph V EId E) (F : Set EId) :
    IsPlaneSubgraph G F ↔ (crossingGraph G).IsIndepSet F := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h e₁ he₁ e₂ he₂ _
    exact h he₁ he₂
  · intro h e₁ he₁ e₂ he₂ hcross
    exact h he₁ he₂ hcross.1 hcross

/-- A partition of the edge set of a segment graph `G` into plane subgraphs indexed by colors
`α` (`main.tex:55-56`). -/
@[ext]
structure PlanePartition (G : SegmentGraph V EId E) (α : Type*) where
  /-- Assignment of each edge segment to a plane subgraph index. -/
  part : EId → α
  /-- Every color class is crossing-free (a plane subgraph). -/
  isPlane : ∀ c : α, IsPlaneSubgraph G {e | part e = c}

/-- The plane subgraph consisting of all edges assigned index `c`. -/
def PlanePartition.partClass {G : SegmentGraph V EId E} {α : Type*}
    (P : PlanePartition G α) (c : α) : Set EId :=
  {e | P.part e = c}

/-- Membership in `PlanePartition.partClass`. -/
@[simp]
theorem PlanePartition.mem_partClass {G : SegmentGraph V EId E} {α : Type*}
    (P : PlanePartition G α) (c : α) (e : EId) :
    e ∈ P.partClass c ↔ P.part e = c :=
  Iff.rfl

/-- Every part class of a `PlanePartition` is a plane subgraph. -/
theorem PlanePartition.isPlaneSubgraph_partClass {G : SegmentGraph V EId E} {α : Type*}
    (P : PlanePartition G α) (c : α) :
    IsPlaneSubgraph G (P.partClass c) :=
  P.isPlane c

/-- **Plane-partition / crossing-graph coloring equivalence** (`main.tex:55-56`): partitions of
the edges of `G` into `α`-indexed plane subgraphs correspond bijectively to valid `α`-vertex
colorings of `crossingGraph G`. -/
def planePartitionEquivColoring (G : SegmentGraph V EId E) (α : Type*) :
    PlanePartition G α ≃ (crossingGraph G).Coloring α where
  toFun P := SimpleGraph.Coloring.mk P.part fun {e₁ e₂} hcross heq ↦
    P.isPlane (P.part e₁) rfl heq.symm hcross
  invFun C :=
    { part := C
      isPlane := fun _ _ h₁ _ h₂ hcross ↦ C.valid hcross (h₁.trans h₂.symm) }
  left_inv P := by
    ext e
    rfl
  right_inv C := by
    ext e
    rfl

/-- The forward map of `planePartitionEquivColoring` preserves the color assignment. -/
@[simp]
theorem planePartitionEquivColoring_apply (G : SegmentGraph V EId E) {α : Type*}
    (P : PlanePartition G α) (e : EId) :
    planePartitionEquivColoring G α P e = P.part e := by
  dsimp [planePartitionEquivColoring]
  rfl

/-- The inverse map of `planePartitionEquivColoring` preserves the color assignment. -/
@[simp]
theorem planePartitionEquivColoring_symm_part (G : SegmentGraph V EId E) {α : Type*}
    (C : (crossingGraph G).Coloring α) (e : EId) :
    ((planePartitionEquivColoring G α).symm C).part e = C e := by
  dsimp [planePartitionEquivColoring]

/-- A segment graph `G` admits a partition into `k` plane subgraphs iff `crossingGraph G` is
`k`-colorable (`main.tex:55-56`). -/
theorem nonempty_planePartition_iff_colorable (G : SegmentGraph V EId E) (k : ℕ) :
    Nonempty (PlanePartition G (Fin k)) ↔ (crossingGraph G).Colorable k :=
  (planePartitionEquivColoring G (Fin k)).nonempty_congr

/-- The minimum number of plane subgraphs needed to partition the edges of `G` (`main.tex:55`),
taking values in `ℕ∞`. -/
noncomputable def minPlaneSubgraphs (G : SegmentGraph V EId E) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (fun k : ℕ ↦ Nonempty (PlanePartition G (Fin k))), (n : ℕ∞)

/-- **Minimum plane partition equals chromatic number of the crossing graph** (`main.tex:55-56`). -/
theorem minPlaneSubgraphs_eq_chromaticNumber (G : SegmentGraph V EId E) :
    minPlaneSubgraphs G = (crossingGraph G).chromaticNumber := by
  rw [minPlaneSubgraphs, SimpleGraph.chromaticNumber_eq_biInf]
  have hset : Set.ofPred (fun k : ℕ ↦ Nonempty (PlanePartition G (Fin k))) =
      Set.ofPred (crossingGraph G).Colorable := by
    ext k
    exact nonempty_planePartition_iff_colorable G k
  rw [hset]

end CrossingGraph

section ParallelSegments

variable {V EId : Type*}

/-- Every point on a segment whose two endpoints lie on the same affine hyperplane
`{x | inner ℝ n x = c}` also lies on that hyperplane. -/
private lemma inner_eq_of_mem_edgeSegment {G : SegmentGraph V EId (EuclideanSpace ℝ (Fin 2))}
    {e : EId} {n : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hstart : inner ℝ n (G.startPt e) = c) (hend : inner ℝ n (G.endPt e) = c)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ G.edgeSegment e) :
    inner ℝ n p = c := by
  rw [SegmentGraph.mem_edgeSegment_iff] at hp
  rcases hp with ⟨t, _, rfl⟩
  rw [SegmentGraph.edgePoint_apply, inner_add_right, inner_smul_right, inner_smul_right,
    hstart, hend]
  ring

/-- Two segments lying on distinct parallel lines (characterized by distinct offsets along a
common normal vector `n`) are disjoint and therefore do not cross (`main.tex:261`). -/
theorem not_edgesCross_of_parallel_lines {G : SegmentGraph V EId (EuclideanSpace ℝ (Fin 2))}
    {e₁ e₂ : EId} {n : EuclideanSpace ℝ (Fin 2)} {c₁ c₂ : ℝ}
    (hs₁ : inner ℝ n (G.startPt e₁) = c₁) (he₁ : inner ℝ n (G.endPt e₁) = c₁)
    (hs₂ : inner ℝ n (G.startPt e₂) = c₂) (he₂ : inner ℝ n (G.endPt e₂) = c₂)
    (hne : c₁ ≠ c₂) :
    ¬ edgesCross G e₁ e₂ := by
  refine not_edgesCross_of_disjoint (Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_)
  have h1 := inner_eq_of_mem_edgeSegment hs₁ he₁ hp₁
  have h2 := inner_eq_of_mem_edgeSegment hs₂ he₂ hp₂
  exact hne (h1.symm.trans h2)

/-- A family of segments lying on pairwise distinct parallel lines forms a plane subgraph,
i.e., an independent set in `crossingGraph G` (`main.tex:261`). -/
theorem isPlaneSubgraph_parallel_family {G : SegmentGraph V EId (EuclideanSpace ℝ (Fin 2))}
    {F : Set EId} (n : EuclideanSpace ℝ (Fin 2)) (offset : EId → ℝ)
    (hstart : ∀ e ∈ F, inner ℝ n (G.startPt e) = offset e)
    (hend : ∀ e ∈ F, inner ℝ n (G.endPt e) = offset e)
    (hinj : F.InjOn offset) :
    IsPlaneSubgraph G F := by
  intro e₁ he₁ e₂ he₂ hcross
  have hoff : offset e₁ ≠ offset e₂ := fun heq ↦ hcross.1 (hinj he₁ he₂ heq)
  exact not_edgesCross_of_parallel_lines
    (hstart e₁ he₁) (hend e₁ he₁) (hstart e₂ he₂) (hend e₂ he₂) hoff hcross

end ParallelSegments

section CliqueOptimalityAndFreezing

variable {V : Type*}

/-- **Clique optimality certificate** (`main.tex:129,402`): if a graph `G'` contains a clique of
size `k` and admits a valid `k`-coloring, then `G'.chromaticNumber = k`, so the `k`-coloring
is optimal. -/
theorem chromaticNumber_eq_of_isNClique_of_coloring {G' : SimpleGraph V} {k : ℕ} {K : Finset V}
    (hK : G'.IsNClique k K) (C : G'.Coloring (Fin k)) :
    G'.chromaticNumber = k := by
  have hle : G'.chromaticNumber ≤ k := by
    simpa using C.colorable.chromaticNumber_le
  have hge : (k : ℕ∞) ≤ G'.chromaticNumber := by
    rw [← hK.card_eq]
    exact hK.isClique.card_le_chromaticNumber
  exact le_antisymm hle hge

/-- A graph containing a clique of size `k + 1` admits no `k`-coloring. -/
theorem not_colorable_of_isNClique_succ {G' : SimpleGraph V} {k : ℕ} {K : Finset V}
    (hK : G'.IsNClique (k + 1) K) :
    ¬ G'.Colorable k := by
  intro hcol
  have hle : K.card ≤ k := hK.isClique.card_le_of_colorable hcol
  rw [hK.card_eq] at hle
  omega

/-- **Clique optimality for plane subgraph partitions** (`main.tex:129,402`): if `crossingGraph G`
has a clique of size `k` and `G` admits a partition into `k` plane subgraphs, then `k` is the
minimum possible number of plane subgraphs. -/
theorem minPlaneSubgraphs_eq_of_clique_of_planePartition {EId E : Type*}
    [AddCommGroup E] [Module ℝ E] {G : SegmentGraph V EId E} {k : ℕ} {K : Finset EId}
    (hK : (crossingGraph G).IsNClique k K) (P : PlanePartition G (Fin k)) :
    minPlaneSubgraphs G = k := by
  rw [minPlaneSubgraphs_eq_chromaticNumber]
  exact chromaticNumber_eq_of_isNClique_of_coloring hK (planePartitionEquivColoring G (Fin k) P)

/-- Given two embeddings `g, f : α ↪ β` into a finite type `β`, there exists a permutation `σ`
of `β` satisfying `σ (g a) = f a` for all `a : α`. -/
private lemma exists_perm_comp_embedding {α β : Type*} [Finite α] [Finite β]
    (g f : α ↪ β) :
    ∃ σ : Equiv.Perm β, ∀ a : α, σ (g a) = f a := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  classical
  let s : Finset β := Finset.univ.image g
  let t : Finset β := Finset.univ.image f
  have hscard : s.card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ]
  have htcard : t.card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
  have hcompl_card : Fintype.card {b : β // b ∉ s} = Fintype.card {b : β // b ∉ t} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_coe, hscard, htcard]
  let e_s : {b : β // b ∈ s} ≃ α :=
    { toFun := fun b ↦ Classical.choose (Finset.mem_image.mp b.2)
      invFun := fun a ↦ ⟨g a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
      left_inv := fun b ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp b.2)).2
      right_inv := fun a ↦ g.injective
        (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr
          ⟨a, Finset.mem_univ a, rfl⟩))).2 }
  let e_t : α ≃ {b : β // b ∈ t} :=
    { toFun := fun a ↦ ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
      invFun := fun b ↦ Classical.choose (Finset.mem_image.mp b.2)
      left_inv := fun a ↦ f.injective
        (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr
          ⟨a, Finset.mem_univ a, rfl⟩))).2
      right_inv := fun b ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp b.2)).2 }
  let e_in : {b : β // b ∈ s} ≃ {b : β // b ∈ t} := e_s.trans e_t
  let e_out : {b : β // b ∉ s} ≃ {b : β // b ∉ t} := Fintype.equivOfCardEq hcompl_card
  let σ : Equiv.Perm β :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr e_in e_out).trans
      (Equiv.sumCompl (· ∈ t)))
  refine ⟨σ, fun a ↦ ?_⟩
  have hmem : g a ∈ s := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hsymm : (Equiv.sumCompl (· ∈ s)).symm (g a) = Sum.inl ⟨g a, hmem⟩ := by
    apply (Equiv.sumCompl (· ∈ s)).injective
    simp
  change (Equiv.sumCompl (· ∈ t)) ((Equiv.sumCongr e_in e_out)
    ((Equiv.sumCompl (· ∈ s)).symm (g a))) = f a
  rw [hsymm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  change (e_t (e_s ⟨g a, hmem⟩)).1 = f a
  have hes : e_s ⟨g a, hmem⟩ = a := by
    dsimp [e_s]
    exact g.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2
  rw [hes]
  rfl

/-- **Clique color-fixing invariance** (`main.tex:351`): given any clique `K` of `G'` and any
injective assignment `f : K ↪ Fin k` of distinct colors to the clique vertices, `G'` admits a
`k`-coloring if and only if it admits a `k`-coloring agreeing with `f` on `K`. -/
theorem exists_coloring_extending_clique_iff {G' : SimpleGraph V} {k : ℕ} {K : Finset V}
    (hK : G'.IsClique (K : Set V)) (f : K ↪ Fin k) :
    Nonempty (G'.Coloring (Fin k)) ↔ ∃ C : G'.Coloring (Fin k), ∀ u : K, C u.1 = f u := by
  constructor
  · rintro ⟨C⟩
    have hg_inj : Function.Injective (fun u : K ↦ C u.1) := by
      intro u v heq
      by_contra hne
      have hne_val : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
      exact C.valid (hK u.2 v.2 hne_val) heq
    let g : K ↪ Fin k := ⟨fun u ↦ C u.1, hg_inj⟩
    obtain ⟨σ, hσ⟩ := exists_perm_comp_embedding g f
    refine ⟨G'.recolorOfEquiv σ C, fun u ↦ ?_⟩
    simpa [g] using hσ u
  · rintro ⟨C, _⟩
    exact ⟨C⟩

end CliqueOptimalityAndFreezing

section GeometricWitnesses

private lemma unitSquare_edgePoint_0 (t : ℝ) :
    unitSquareCycleGraph.edgePoint 0 t 0 = t ∧ unitSquareCycleGraph.edgePoint 0 t 1 = 0 := by
  rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def,
    unitSquareCycleGraph_src, unitSquareCycleGraph_dst, unitSquareCycleGraph_pos,
    unitSquareCycleGraph_pos]
  constructor <;> simp

private lemma unitSquare_edgePoint_1 (t : ℝ) :
    unitSquareCycleGraph.edgePoint 1 t 0 = 1 ∧ unitSquareCycleGraph.edgePoint 1 t 1 = t := by
  rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def,
    unitSquareCycleGraph_src, unitSquareCycleGraph_dst, unitSquareCycleGraph_pos,
    unitSquareCycleGraph_pos]
  constructor <;> simp

private lemma unitSquare_edgePoint_2 (t : ℝ) :
    unitSquareCycleGraph.edgePoint 2 t 0 = 1 - t ∧ unitSquareCycleGraph.edgePoint 2 t 1 = 1 := by
  rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def,
    unitSquareCycleGraph_src, unitSquareCycleGraph_dst, unitSquareCycleGraph_pos,
    unitSquareCycleGraph_pos]
  constructor <;> simp

private lemma unitSquare_edgePoint_3 (t : ℝ) :
    unitSquareCycleGraph.edgePoint 3 t 0 = 0 ∧ unitSquareCycleGraph.edgePoint 3 t 1 = 1 - t := by
  rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def,
    unitSquareCycleGraph_src, unitSquareCycleGraph_dst, unitSquareCycleGraph_pos,
    unitSquareCycleGraph_pos]
  constructor <;> simp

private lemma unitSquare_not_cross_of_unique_endpoint {e₁ e₂ : Fin 4} {t₁₀ t₂₀ : ℝ}
    (ht₁₀ : t₁₀ = 0 ∨ t₁₀ = 1) (ht₂₀ : t₂₀ = 0 ∨ t₂₀ = 1)
    (h : ∀ t₁ t₂ : ℝ,
      unitSquareCycleGraph.edgePoint e₂ t₂ = unitSquareCycleGraph.edgePoint e₁ t₁ →
      t₁ = t₁₀ ∧ t₂ = t₂₀) :
    ¬ edgesCross unitSquareCycleGraph e₁ e₂ := by
  rintro ⟨_, p, hp₁, hp₂, hnot⟩
  rw [SegmentGraph.mem_edgeSegment_iff] at hp₁ hp₂
  rcases hp₁ with ⟨t₁, _, rfl⟩
  rcases hp₂ with ⟨t₂, _, hp₂eq⟩
  obtain ⟨ht₁, ht₂⟩ := h t₁ t₂ hp₂eq
  subst ht₁; subst ht₂
  apply hnot
  refine ⟨?_, ?_⟩
  · rcases ht₁₀ with rfl | rfl <;>
      simp [SegmentGraph.edgePoint_zero, SegmentGraph.edgePoint_one]
  · rw [← hp₂eq]
    rcases ht₂₀ with rfl | rfl <;>
      simp [SegmentGraph.edgePoint_zero, SegmentGraph.edgePoint_one]

private lemma unitSquare_not_cross_01 : ¬ edgesCross unitSquareCycleGraph 0 1 :=
  unitSquare_not_cross_of_unique_endpoint (Or.inr rfl) (Or.inl rfl) fun t₁ t₂ h ↦ by
    have hx := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
    have hy := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h
    rw [(unitSquare_edgePoint_0 t₁).1, (unitSquare_edgePoint_1 t₂).1] at hx
    rw [(unitSquare_edgePoint_0 t₁).2, (unitSquare_edgePoint_1 t₂).2] at hy
    exact ⟨by linarith, by linarith⟩

private lemma unitSquare_not_cross_02 : ¬ edgesCross unitSquareCycleGraph 0 2 := by
  rintro ⟨_, p, hp₁, hp₂, _⟩
  rw [SegmentGraph.mem_edgeSegment_iff] at hp₁ hp₂
  rcases hp₁ with ⟨t₁, _, rfl⟩
  rcases hp₂ with ⟨t₂, _, hp₂eq⟩
  have hy := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hp₂eq
  rw [(unitSquare_edgePoint_0 t₁).2, (unitSquare_edgePoint_2 t₂).2] at hy
  linarith

private lemma unitSquare_not_cross_03 : ¬ edgesCross unitSquareCycleGraph 0 3 :=
  unitSquare_not_cross_of_unique_endpoint (Or.inl rfl) (Or.inr rfl) fun t₁ t₂ h ↦ by
    have hx := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
    have hy := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h
    rw [(unitSquare_edgePoint_0 t₁).1, (unitSquare_edgePoint_3 t₂).1] at hx
    rw [(unitSquare_edgePoint_0 t₁).2, (unitSquare_edgePoint_3 t₂).2] at hy
    exact ⟨by linarith, by linarith⟩

private lemma unitSquare_not_cross_12 : ¬ edgesCross unitSquareCycleGraph 1 2 :=
  unitSquare_not_cross_of_unique_endpoint (Or.inr rfl) (Or.inl rfl) fun t₁ t₂ h ↦ by
    have hx := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
    have hy := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h
    rw [(unitSquare_edgePoint_1 t₁).1, (unitSquare_edgePoint_2 t₂).1] at hx
    rw [(unitSquare_edgePoint_1 t₁).2, (unitSquare_edgePoint_2 t₂).2] at hy
    exact ⟨by linarith, by linarith⟩

private lemma unitSquare_not_cross_13 : ¬ edgesCross unitSquareCycleGraph 1 3 := by
  rintro ⟨_, p, hp₁, hp₂, _⟩
  rw [SegmentGraph.mem_edgeSegment_iff] at hp₁ hp₂
  rcases hp₁ with ⟨t₁, _, rfl⟩
  rcases hp₂ with ⟨t₂, _, hp₂eq⟩
  have hx := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hp₂eq
  rw [(unitSquare_edgePoint_1 t₁).1, (unitSquare_edgePoint_3 t₂).1] at hx
  linarith

private lemma unitSquare_not_cross_23 : ¬ edgesCross unitSquareCycleGraph 2 3 :=
  unitSquare_not_cross_of_unique_endpoint (Or.inr rfl) (Or.inl rfl) fun t₁ t₂ h ↦ by
    have hx := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
    have hy := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h
    rw [(unitSquare_edgePoint_2 t₁).1, (unitSquare_edgePoint_3 t₂).1] at hx
    rw [(unitSquare_edgePoint_2 t₁).2, (unitSquare_edgePoint_3 t₂).2] at hy
    exact ⟨by linarith, by linarith⟩

private lemma unitSquare_not_cross_of_lt {e₁ e₂ : Fin 4} (hlt : e₁ < e₂) :
    ¬ edgesCross unitSquareCycleGraph e₁ e₂ := by
  fin_cases e₁ <;> fin_cases e₂
  · exact absurd hlt (by decide)
  · exact unitSquare_not_cross_01
  · exact unitSquare_not_cross_02
  · exact unitSquare_not_cross_03
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact unitSquare_not_cross_12
  · exact unitSquare_not_cross_13
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact unitSquare_not_cross_23
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)

/-- **Planar witness**: the four boundary edges of `unitSquareCycleGraph` intersect only at
common endpoints, so its crossing graph is edgeless (`⊥`). -/
theorem crossingGraph_unitSquareCycleGraph_eq_bot :
    crossingGraph unitSquareCycleGraph = ⊥ := by
  ext e₁ e₂
  simp only [crossingGraph_adj, SimpleGraph.bot_adj, iff_false]
  rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
  · exact unitSquare_not_cross_of_lt hlt
  · exact edgesCross_irrefl _ _
  · exact fun h ↦ unitSquare_not_cross_of_lt hgt (edgesCross_symm h)

/-- The unit-square cycle graph partitions into `1` plane subgraph. -/
theorem minPlaneSubgraphs_unitSquareCycleGraph :
    minPlaneSubgraphs unitSquareCycleGraph = 1 := by
  rw [minPlaneSubgraphs_eq_chromaticNumber, crossingGraph_unitSquareCycleGraph_eq_bot]
  have h1 : (⊥ : SimpleGraph (Fin 4)).Colorable 1 := SimpleGraph.colorable_one_iff.mpr rfl
  have h0 : ¬ (⊥ : SimpleGraph (Fin 4)).Colorable 0 := by
    rw [SimpleGraph.colorable_zero_iff]
    exact not_isEmpty_of_nonempty (Fin 4)
  have hle : (⊥ : SimpleGraph (Fin 4)).chromaticNumber ≤ 1 := h1.chromaticNumber_le
  have hge : ((1 : ℕ) : ℕ∞) ≤ (⊥ : SimpleGraph (Fin 4)).chromaticNumber := by
    rw [SimpleGraph.le_chromaticNumber_iff_colorable]
    intro m hm
    by_contra hlt
    have hm0 : m = 0 := by omega
    subst hm0
    exact h0 hm
  exact le_antisymm hle (by simpa using hge)

/-- **Crossing witness**: the two diagonals of `crossingSegmentGraph` cross at `(1, 1)`, so
they are adjacent in `crossingGraph crossingSegmentGraph`. -/
theorem crossingGraph_crossingSegmentGraph_adj :
    (crossingGraph crossingSegmentGraph).Adj 0 1 := by
  refine ⟨by decide, !₂[1, 1], ?_, ?_, ?_⟩
  · rw [← crossingSegmentGraph_midpoint_zero]
    exact crossingSegmentGraph.edgePoint_mem_edgeSegment 0 ⟨by norm_num, by norm_num⟩
  · rw [← crossingSegmentGraph_midpoint_one]
    exact crossingSegmentGraph.edgePoint_mem_edgeSegment 1 ⟨by norm_num, by norm_num⟩
  · rintro ⟨h0, _⟩
    simp only [SegmentGraph.startPt_def, SegmentGraph.endPt_def, crossingSegmentGraph_src,
      crossingSegmentGraph_dst, crossingSegmentGraph_pos, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;>
      · have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
        norm_num at hc

/-- `crossingSegmentGraph` requires and attains exactly `2` plane subgraphs (certified by its
`2`-clique). -/
theorem minPlaneSubgraphs_crossingSegmentGraph :
    minPlaneSubgraphs crossingSegmentGraph = 2 := by
  have hclique : (crossingGraph crossingSegmentGraph).IsNClique 2 Finset.univ := by
    refine ⟨?_, by simp⟩
    intro a _ b _ hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact crossingGraph_crossingSegmentGraph_adj
    · exact crossingGraph_crossingSegmentGraph_adj.symm
    · exact (hab rfl).elim
  have hpart : PlanePartition crossingSegmentGraph (Fin 2) :=
    { part := id
      isPlane := fun c e₁ h₁ e₂ h₂ hcross ↦ by
        simp only [Set.mem_ofPred_eq, id_eq] at h₁ h₂
        exact hcross.1 (h₁.trans h₂.symm) }
  exact minPlaneSubgraphs_eq_of_clique_of_planePartition hclique hpart

/-- Three pairwise crossing straight-line segments in `ℝ²`:
- edge `0`: `[(-2, 0), (2, 0)]` (horizontal)
- edge `1`: `[(-1, -1), (1, 1)]` (slope `1`, crosses edge `0` at `(0, 0)`)
- edge `2`: `[(0, 1), (2, -1)]` (slope `-1`, crosses edge `0` at `(1, 0)` and edge `1` at
  `(1/2, 1/2)`). -/
noncomputable def threeCrossingSegments :
    SegmentGraph (Fin 6) (Fin 3) (EuclideanSpace ℝ (Fin 2)) where
  pos := ![!₂[-2, 0], !₂[2, 0], !₂[-1, -1], !₂[1, 1], !₂[0, 1], !₂[2, -1]]
  src := ![0, 2, 4]
  dst := ![1, 3, 5]

/-- Edges `0` and `1` of `threeCrossingSegments` cross at `(0, 0)`. -/
private lemma threeCrossing_adj_01 : (crossingGraph threeCrossingSegments).Adj 0 1 := by
  refine ⟨by decide, !₂[0, 0], ?_, ?_, ?_⟩
  · rw [SegmentGraph.mem_edgeSegment_iff]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
    ext i; fin_cases i <;> simp [threeCrossingSegments]
    norm_num
  · rw [SegmentGraph.mem_edgeSegment_iff]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
    ext i; fin_cases i <;> (simp [threeCrossingSegments]; norm_num)
  · rintro ⟨h0, _⟩
    simp only [SegmentGraph.startPt_def, SegmentGraph.endPt_def, threeCrossingSegments,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;>
      · have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
        norm_num at hc

/-- Edges `0` and `2` of `threeCrossingSegments` cross at `(1, 0)`. -/
private lemma threeCrossing_adj_02 : (crossingGraph threeCrossingSegments).Adj 0 2 := by
  refine ⟨by decide, !₂[1, 0], ?_, ?_, ?_⟩
  · rw [SegmentGraph.mem_edgeSegment_iff]
    refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
    ext i; fin_cases i <;> simp [threeCrossingSegments]
    norm_num
  · rw [SegmentGraph.mem_edgeSegment_iff]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
    ext i; fin_cases i <;> simp [threeCrossingSegments]
    norm_num
  · rintro ⟨h0, _⟩
    simp only [SegmentGraph.startPt_def, SegmentGraph.endPt_def, threeCrossingSegments,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;>
      · have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
        norm_num at hc

/-- Edges `1` and `2` of `threeCrossingSegments` cross at `(1/2, 1/2)`. -/
private lemma threeCrossing_adj_12 : (crossingGraph threeCrossingSegments).Adj 1 2 := by
  refine ⟨by decide, !₂[1 / 2, 1 / 2], ?_, ?_, ?_⟩
  · rw [SegmentGraph.mem_edgeSegment_iff]
    refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
    ext i; fin_cases i <;> (simp [threeCrossingSegments]; norm_num)
  · rw [SegmentGraph.mem_edgeSegment_iff]
    refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [SegmentGraph.edgePoint_apply, SegmentGraph.startPt_def, SegmentGraph.endPt_def]
    ext i; fin_cases i <;> (simp [threeCrossingSegments]; norm_num)
  · rintro ⟨h1, _⟩
    simp only [SegmentGraph.startPt_def, SegmentGraph.endPt_def, threeCrossingSegments,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with h | h <;>
      · have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
        norm_num at hc

/-- **Three-clique geometric optimality witness**: `threeCrossingSegments` forms a `3`-clique in
its crossing graph and requires exactly `3` plane subgraphs. -/
theorem minPlaneSubgraphs_threeCrossingSegments :
    minPlaneSubgraphs threeCrossingSegments = 3 := by
  have hclique : (crossingGraph threeCrossingSegments).IsNClique 3 Finset.univ := by
    refine ⟨?_, by simp⟩
    intro a _ b _ hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact threeCrossing_adj_01
    · exact threeCrossing_adj_02
    · exact threeCrossing_adj_01.symm
    · exact (hab rfl).elim
    · exact threeCrossing_adj_12
    · exact threeCrossing_adj_02.symm
    · exact threeCrossing_adj_12.symm
    · exact (hab rfl).elim
  have hpart : PlanePartition threeCrossingSegments (Fin 3) :=
    { part := id
      isPlane := fun c e₁ h₁ e₂ h₂ hcross ↦ by
        simp only [Set.mem_ofPred_eq, id_eq] at h₁ h₂
        exact hcross.1 (h₁.trans h₂.symm) }
  exact minPlaneSubgraphs_eq_of_clique_of_planePartition hclique hpart

end GeometricWitnesses

end Papers.arxiv_2303_09632
