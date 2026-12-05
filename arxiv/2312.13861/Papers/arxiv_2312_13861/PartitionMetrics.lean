module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Oleg Kruglov, Anna Mastikhina, Oleg Senkevich, Dmitry Sirotkin, and Stanislav Moiseev,
"Graph partition method based on finite projective planes", arXiv:2312.13861v1,
https://arxiv.org/abs/2312.13861v1. Original paper copyright (c) 2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic

/-!
# Graph Partition Metrics and Constrained Partitioning Methods

Formalization of vertex-cut (edge-partition) quality metrics—balance, replication factor, and
minimum load balance—together with the general constrained partitioning schema and the two
baseline constrained partitioners (`EdgePartition2D` and `Torus`) from Oleg Kruglov, Anna
Mastikhina, Oleg Senkevich, Dmitry Sirotkin, and Stanislav Moiseev, *Graph partition method based
on finite projective planes* (`arXiv:2312.13861v1`).

## Main declarations

- **Edge-set vertices and edge partitions**:
  - `Papers.arxiv_2312_13861.edgeVerts`, `Papers.arxiv_2312_13861.edgeVerts_def`,
    `Papers.arxiv_2312_13861.mem_edgeVerts`, `Papers.arxiv_2312_13861.edgeVerts_empty`,
    `Papers.arxiv_2312_13861.edgeVerts_mono`, `Papers.arxiv_2312_13861.card_edgeVerts_le`.
  - `Papers.arxiv_2312_13861.IsEdgePartition`, `Papers.arxiv_2312_13861.isEdgePartition_def`,
    `Papers.arxiv_2312_13861.isEdgePartition_iff`,
    `Papers.arxiv_2312_13861.isEdgePartition_iff_biUnion`,
    `Papers.arxiv_2312_13861.IsEdgePartition.subset_edgeFinset`,
    `Papers.arxiv_2312_13861.IsEdgePartition.sum_card_eq`.
  - `Papers.arxiv_2312_13861.edgePartitionOfFun`, `Papers.arxiv_2312_13861.edgePartitionOfFun_def`,
    `Papers.arxiv_2312_13861.mem_edgePartitionOfFun`,
    `Papers.arxiv_2312_13861.isEdgePartition_edgePartitionOfFun`.
- **Partition metrics**:
  - `Papers.arxiv_2312_13861.balance`, `Papers.arxiv_2312_13861.balance_def`,
    `Papers.arxiv_2312_13861.one_le_balance`.
  - `Papers.arxiv_2312_13861.replicationFactor`, `Papers.arxiv_2312_13861.replicationFactor_def`,
    `Papers.arxiv_2312_13861.vertexParts`, `Papers.arxiv_2312_13861.vertexParts_def`,
    `Papers.arxiv_2312_13861.mem_vertexParts`,
    `Papers.arxiv_2312_13861.sum_card_edgeVerts_eq_sum_card_vertexParts`,
    `Papers.arxiv_2312_13861.replicationFactor_eq_avg_vertexParts`,
    `Papers.arxiv_2312_13861.replicationFactor_le_of_forall_card_vertexParts_le`.
  - `Papers.arxiv_2312_13861.minLoadBalance`, `Papers.arxiv_2312_13861.minLoadBalance_def`,
    `Papers.arxiv_2312_13861.nonneg_minLoadBalance`,
    `Papers.arxiv_2312_13861.minLoadBalance_le_card_mul`,
    `Papers.arxiv_2312_13861.minLoadBalance_le_one`.
- **Constrained partitioning schema**:
  - `Papers.arxiv_2312_13861.IsIntersectingFamily`,
    `Papers.arxiv_2312_13861.isIntersectingFamily_def`,
    `Papers.arxiv_2312_13861.isIntersectingFamily_iff`,
    `Papers.arxiv_2312_13861.isIntersectingFamily_iff_inter_nonempty`.
  - `Papers.arxiv_2312_13861.IsConstrainedAssignment`,
    `Papers.arxiv_2312_13861.isConstrainedAssignment_def`,
    `Papers.arxiv_2312_13861.isConstrainedAssignment_iff`.
  - `Papers.arxiv_2312_13861.exists_constrainedAssignment`,
    `Papers.arxiv_2312_13861.vertexParts_subset_of_isConstrainedAssignment`,
    `Papers.arxiv_2312_13861.replicationFactor_le_of_isConstrainedAssignment`.
- **`EdgePartition2D` baseline**:
  - `Papers.arxiv_2312_13861.gridCross`, `Papers.arxiv_2312_13861.gridCross_def`,
    `Papers.arxiv_2312_13861.mem_gridCross`, `Papers.arxiv_2312_13861.inter_gridCross_nonempty`,
    `Papers.arxiv_2312_13861.isIntersectingFamily_gridCross`,
    `Papers.arxiv_2312_13861.card_gridCross`.
  - `Papers.arxiv_2312_13861.edgePartition2DAssign`,
    `Papers.arxiv_2312_13861.edgePartition2DAssign_def`,
    `Papers.arxiv_2312_13861.edgePartition2DAssign_mk`,
    `Papers.arxiv_2312_13861.isConstrainedAssignment_edgePartition2DAssign`,
    `Papers.arxiv_2312_13861.edgePartition2D_replicationFactor_le`,
    `Papers.arxiv_2312_13861.edgePartition2DAssign_replicationFactor_le`.
- **`Torus` baseline**:
  - `Papers.arxiv_2312_13861.torusSubset`, `Papers.arxiv_2312_13861.torusSubset_def`,
    `Papers.arxiv_2312_13861.mem_torusSubset`,
    `Papers.arxiv_2312_13861.isIntersectingFamily_torusSubset`,
    `Papers.arxiv_2312_13861.card_torusSubset_le`,
    `Papers.arxiv_2312_13861.torus_replicationFactor_le`.

## Source correspondence

`FPP_graph_partition_article.tex` (`arXiv:2312.13861v1`):
- Introduction, Equation (1) (balance, lines 107–110): `Papers.arxiv_2312_13861.balance`,
  `Papers.arxiv_2312_13861.one_le_balance`.
- Introduction, Equation (2) (replication factor, lines 111–115, and line 461):
  `Papers.arxiv_2312_13861.edgeVerts`, `Papers.arxiv_2312_13861.replicationFactor`,
  `Papers.arxiv_2312_13861.vertexParts`,
  `Papers.arxiv_2312_13861.sum_card_edgeVerts_eq_sum_card_vertexParts`,
  `Papers.arxiv_2312_13861.replicationFactor_eq_avg_vertexParts`,
  `Papers.arxiv_2312_13861.replicationFactor_le_of_forall_card_vertexParts_le`.
- Section 1.3 (load balance parameter $\alpha$, line 273): `Papers.arxiv_2312_13861.minLoadBalance`,
  `Papers.arxiv_2312_13861.nonneg_minLoadBalance`,
  `Papers.arxiv_2312_13861.minLoadBalance_le_card_mul`,
  `Papers.arxiv_2312_13861.minLoadBalance_le_one`.
- Section 1.2 (Constrained approach, lines 168–179):
  `Papers.arxiv_2312_13861.IsIntersectingFamily`, `Papers.arxiv_2312_13861.IsConstrainedAssignment`,
  `Papers.arxiv_2312_13861.exists_constrainedAssignment`,
  `Papers.arxiv_2312_13861.vertexParts_subset_of_isConstrainedAssignment`,
  `Papers.arxiv_2312_13861.replicationFactor_le_of_isConstrainedAssignment`.
- Section 1.2.1 (`EdgePartition2D`, lines 186–216, Theorem 1.1 at lines 204–210):
  `Papers.arxiv_2312_13861.gridCross`, `Papers.arxiv_2312_13861.edgePartition2DAssign`,
  `Papers.arxiv_2312_13861.edgePartition2D_replicationFactor_le`,
  `Papers.arxiv_2312_13861.edgePartition2DAssign_replicationFactor_le`.
- Section 1.2.2 (`Torus`, lines 218–236):
  `Papers.arxiv_2312_13861.torusSubset`, `Papers.arxiv_2312_13861.isIntersectingFamily_torusSubset`,
  `Papers.arxiv_2312_13861.card_torusSubset_le`,
  `Papers.arxiv_2312_13861.torus_replicationFactor_le`.
-/

@[expose] public section

namespace Papers.arxiv_2312_13861

/-! ### 1. Edge-Set Vertices and Edge Partitions -/

/-- The finite set of incident vertices of a finite set `S` of unordered vertex pairs. -/
def edgeVerts {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) : Finset V :=
  S.biUnion Sym2.toFinset

/-- Definitional expansion of `Papers.arxiv_2312_13861.edgeVerts`. -/
theorem edgeVerts_def {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) :
    edgeVerts S = S.biUnion Sym2.toFinset := rfl

/-- Membership characterization for `Papers.arxiv_2312_13861.edgeVerts`. -/
@[simp, grind =]
theorem mem_edgeVerts {V : Type*} [DecidableEq V] {S : Finset (Sym2 V)} {v : V} :
    v ∈ edgeVerts S ↔ ∃ e ∈ S, v ∈ e := by
  simp [edgeVerts]

/-- The vertex set of an empty edge collection is empty. -/
@[simp]
theorem edgeVerts_empty {V : Type*} [DecidableEq V] :
    edgeVerts (∅ : Finset (Sym2 V)) = ∅ := by
  simp [edgeVerts]

/-- Taking incident vertices is monotone under inclusion of edge sets. -/
@[gcongr]
theorem edgeVerts_mono {V : Type*} [DecidableEq V] {S T : Finset (Sym2 V)} (hST : S ⊆ T) :
    edgeVerts S ⊆ edgeVerts T :=
  Finset.biUnion_subset_biUnion_of_subset_left Sym2.toFinset hST

/-- Each pair in `S` contributes at most two vertices, so `(edgeVerts S).card ≤ 2 * S.card`. -/
theorem card_edgeVerts_le {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) :
    (edgeVerts S).card ≤ 2 * S.card := by
  have h1 : (edgeVerts S).card ≤ ∑ e ∈ S, e.toFinset.card := Finset.card_biUnion_le
  have h2 : ∑ e ∈ S, e.toFinset.card ≤ ∑ _e ∈ S, 2 := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [Sym2.card_toFinset]
    split_ifs <;> omega
  simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1.trans h2

/-- A family `E : ι → Finset (Sym2 V)` is an edge partition of `G` if its parts are pairwise
disjoint and cover `G.edgeFinset`. -/
def IsEdgePartition {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} (E : ι → Finset (Sym2 V)) : Prop :=
  Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧
    ∀ e : Sym2 V, (∃ i : ι, e ∈ E i) ↔ e ∈ G.edgeFinset

/-- Definitional expansion of `Papers.arxiv_2312_13861.IsEdgePartition`. -/
theorem isEdgePartition_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} (E : ι → Finset (Sym2 V)) :
    IsEdgePartition G E =
      (Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧
        ∀ e : Sym2 V, (∃ i : ι, e ∈ E i) ↔ e ∈ G.edgeFinset) := rfl

/-- Logical characterization of `Papers.arxiv_2312_13861.IsEdgePartition`. -/
@[simp, grind =]
theorem isEdgePartition_iff {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} (E : ι → Finset (Sym2 V)) :
    IsEdgePartition G E ↔
      Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧
        ∀ e : Sym2 V, (∃ i : ι, e ∈ E i) ↔ e ∈ G.edgeFinset := Iff.rfl

/-- Characterization of `Papers.arxiv_2312_13861.IsEdgePartition` in terms of `Finset.biUnion`. -/
theorem isEdgePartition_iff_biUnion {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {ι : Type*} [Fintype ι] (E : ι → Finset (Sym2 V)) :
    IsEdgePartition G E ↔
      Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧ Finset.univ.biUnion E = G.edgeFinset := by
  simp [isEdgePartition_iff, Finset.ext_iff]

/-- Every part of an edge partition of `G` is contained in `G.edgeFinset`. -/
theorem IsEdgePartition.subset_edgeFinset {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {ι : Type*} {E : ι → Finset (Sym2 V)} (hE : IsEdgePartition G E) (i : ι) :
    E i ⊆ G.edgeFinset :=
  fun e he ↦ (hE.2 e).mp ⟨i, he⟩

/-- The part sizes of an edge partition sum to the number of edges of `G`. -/
theorem IsEdgePartition.sum_card_eq {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] {E : ι → Finset (Sym2 V)} (hE : IsEdgePartition G E) :
    ∑ i : ι, (E i).card = G.edgeFinset.card := by
  classical
  have hunion : Finset.univ.biUnion E = G.edgeFinset :=
    (isEdgePartition_iff_biUnion G E).mp hE |>.2
  rw [← hunion]
  exact (Finset.card_biUnion fun i _ j _ hij ↦ hE.1 hij).symm

/-- The edge partition of `G` induced by an assignment `part : G.edgeSet → ι`. -/
def edgePartitionOfFun {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [DecidableEq ι] (part : G.edgeSet → ι) (i : ι) : Finset (Sym2 V) :=
  (Finset.univ.filter (fun e : G.edgeSet ↦ part e = i)).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional expansion of `Papers.arxiv_2312_13861.edgePartitionOfFun`. -/
theorem edgePartitionOfFun_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [DecidableEq ι] (part : G.edgeSet → ι) (i : ι) :
    edgePartitionOfFun G part i =
      (Finset.univ.filter (fun e : G.edgeSet ↦ part e = i)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := rfl

/-- Membership characterization for `Papers.arxiv_2312_13861.edgePartitionOfFun`. -/
@[simp, grind =]
theorem mem_edgePartitionOfFun {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {ι : Type*} [DecidableEq ι] {part : G.edgeSet → ι} {i : ι} {e : Sym2 V} :
    e ∈ edgePartitionOfFun G part i ↔ ∃ he : e ∈ G.edgeSet, part ⟨e, he⟩ = i := by
  simp only [edgePartitionOfFun, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨x, hx⟩, hpart, rfl⟩
    exact ⟨hx, hpart⟩
  · rintro ⟨he, hpart⟩
    exact ⟨⟨e, he⟩, hpart, rfl⟩

/-- Any assignment `part : G.edgeSet → ι` induces an edge partition of `G`. -/
theorem isEdgePartition_edgePartitionOfFun {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [DecidableEq ι] (part : G.edgeSet → ι) :
    IsEdgePartition G (edgePartitionOfFun G part) := by
  refine ⟨fun i j hij ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_, fun e ↦ ?_⟩
  · rcases mem_edgePartitionOfFun.mp h1 with ⟨he1, hp1⟩
    rcases mem_edgePartitionOfFun.mp h2 with ⟨he2, hp2⟩
    exact hij (hp1.symm.trans hp2)
  · constructor
    · rintro ⟨i, hi⟩
      rcases mem_edgePartitionOfFun.mp hi with ⟨he, -⟩
      exact SimpleGraph.mem_edgeFinset.mpr he
    · intro he
      have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      exact ⟨part ⟨e, he'⟩, mem_edgePartitionOfFun.mpr ⟨he', rfl⟩⟩

/-! ### 2. Partition Metrics -/

/-- The balance of a partition `E` of `G` into nonempty index type `ι`, defined as the ratio
of the maximum part size to the average part size `|E| / |ι|`. -/
noncomputable def balance {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → Finset (Sym2 V)) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (E i).card) : ℝ) /
    ((G.edgeFinset.card : ℝ) / (Fintype.card ι : ℝ))

/-- Definitional expansion of `Papers.arxiv_2312_13861.balance`. -/
theorem balance_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → Finset (Sym2 V)) :
    balance G E =
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (E i).card) : ℝ) /
        ((G.edgeFinset.card : ℝ) / (Fintype.card ι : ℝ)) := rfl

/-- For any edge partition of a nonempty edge set, the balance is at least `1`. -/
theorem one_le_balance {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Finset (Sym2 V)}
    (hE : IsEdgePartition G E) (hG : G.edgeFinset.Nonempty) :
    1 ≤ balance G E := by
  rw [balance_def]
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hG.card_pos
  have hιpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdenom : 0 < (G.edgeFinset.card : ℝ) / (Fintype.card ι : ℝ) := div_pos hEpos hιpos
  rw [one_le_div hdenom, div_le_iff₀ hιpos]
  have hsum : (G.edgeFinset.card : ℝ) ≤
      (Fintype.card ι : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ((E i).card : ℝ)) := by
    have hcard : (∑ i : ι, ((E i).card : ℝ)) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast hE.sum_card_eq
    rw [← hcard]
    calc
      ∑ i : ι, ((E i).card : ℝ) ≤
          ∑ _i : ι, Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ((E j).card : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦
          Finset.le_sup' (fun j ↦ ((E j).card : ℝ)) (Finset.mem_univ i)
      _ = (Fintype.card ι : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ((E j).card : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  exact hsum.trans_eq (mul_comm _ _)

/-- The replication factor of a partition `E` over finite vertex type `V`: the sum of part
vertex-set sizes divided by `|V|`. -/
noncomputable def replicationFactor (V : Type*) [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (E : ι → Finset (Sym2 V)) : ℝ :=
  (∑ i : ι, ((edgeVerts (E i)).card : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional expansion of `Papers.arxiv_2312_13861.replicationFactor`. -/
theorem replicationFactor_def (V : Type*) [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (E : ι → Finset (Sym2 V)) :
    replicationFactor V E = (∑ i : ι, ((edgeVerts (E i)).card : ℝ)) / (Fintype.card V : ℝ) := rfl

/-- The finite set of parts in `E` that contain a replica of vertex `v`. -/
def vertexParts {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι]
    (E : ι → Finset (Sym2 V)) (v : V) : Finset ι :=
  Finset.univ.filter (fun i ↦ v ∈ edgeVerts (E i))

/-- Definitional expansion of `Papers.arxiv_2312_13861.vertexParts`. -/
theorem vertexParts_def {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι]
    (E : ι → Finset (Sym2 V)) (v : V) :
    vertexParts E v = Finset.univ.filter (fun i ↦ v ∈ edgeVerts (E i)) := rfl

/-- Membership characterization for `Papers.arxiv_2312_13861.vertexParts`. -/
@[simp, grind =]
theorem mem_vertexParts {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι]
    {E : ι → Finset (Sym2 V)} {v : V} {i : ι} :
    i ∈ vertexParts E v ↔ v ∈ edgeVerts (E i) := by
  simp [vertexParts]

/-- Double-counting identity between the sum of part vertex counts and the sum of per-vertex
replica counts. -/
theorem sum_card_edgeVerts_eq_sum_card_vertexParts (V : Type*) [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (E : ι → Finset (Sym2 V)) :
    ∑ i : ι, (edgeVerts (E i)).card = ∑ v : V, (vertexParts E v).card := by
  classical
  calc
    ∑ i : ι, (edgeVerts (E i)).card =
        ∑ i : ι, ∑ v : V, if v ∈ edgeVerts (E i) then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.card_filter, Finset.filter_univ_mem]
    _ = ∑ v : V, ∑ i : ι, if v ∈ edgeVerts (E i) then 1 else 0 := Finset.sum_comm
    _ = ∑ v : V, (vertexParts E v).card := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [vertexParts_def, Finset.card_filter]

/-- The replication factor equals the average number of parts containing each vertex. -/
theorem replicationFactor_eq_avg_vertexParts (V : Type*) [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (E : ι → Finset (Sym2 V)) :
    replicationFactor V E = (∑ v : V, ((vertexParts E v).card : ℝ)) / (Fintype.card V : ℝ) := by
  rw [replicationFactor_def]
  have hsum : (∑ i : ι, ((edgeVerts (E i)).card : ℝ)) =
      ∑ v : V, ((vertexParts E v).card : ℝ) := by
    exact_mod_cast sum_card_edgeVerts_eq_sum_card_vertexParts V E
  rw [hsum]

/-- If every vertex belongs to at most `r` parts, then the replication factor is at most `r`. -/
theorem replicationFactor_le_of_forall_card_vertexParts_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {ι : Type*} [Fintype ι] {E : ι → Finset (Sym2 V)} {r : ℝ}
    (hr : ∀ v : V, ((vertexParts E v).card : ℝ) ≤ r) :
    replicationFactor V E ≤ r := by
  rw [replicationFactor_eq_avg_vertexParts]
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hVpos]
  calc
    ∑ v : V, ((vertexParts E v).card : ℝ) ≤ ∑ _v : V, r := Finset.sum_le_sum fun v _ ↦ hr v
    _ = r * (Fintype.card V : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The minimum normalized load balance `α = min_i (|E_i| · |ι| / |E|)` of a partition `E`
across a nonempty index type `ι`. -/
noncomputable def minLoadBalance {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → Finset (Sym2 V)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i : ι ↦ ((E i).card : ℝ) * (Fintype.card ι : ℝ) / (G.edgeFinset.card : ℝ))

/-- Definitional expansion of `Papers.arxiv_2312_13861.minLoadBalance`. -/
theorem minLoadBalance_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → Finset (Sym2 V)) :
    minLoadBalance G E =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : ι ↦ ((E i).card : ℝ) * (Fintype.card ι : ℝ) / (G.edgeFinset.card : ℝ)) := rfl

/-- The minimum load balance is always nonnegative. -/
theorem nonneg_minLoadBalance {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → Finset (Sym2 V)) :
    0 ≤ minLoadBalance G E := by
  rw [minLoadBalance_def, Finset.le_inf'_iff]
  intro i _
  positivity

/-- The minimum load balance bounds each part's normalized load from below. -/
theorem minLoadBalance_le_card_mul {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → Finset (Sym2 V)) (i : ι) :
    minLoadBalance G E ≤ ((E i).card : ℝ) * (Fintype.card ι : ℝ) / (G.edgeFinset.card : ℝ) := by
  rw [minLoadBalance_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- For any edge partition of a nonempty edge set, the minimum load balance is at most `1`. -/
theorem minLoadBalance_le_one {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Finset (Sym2 V)}
    (hE : IsEdgePartition G E) (hG : G.edgeFinset.Nonempty) :
    minLoadBalance G E ≤ 1 := by
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hG.card_pos
  have hιpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : ∀ i : ι, minLoadBalance G E * (G.edgeFinset.card : ℝ) ≤
      ((E i).card : ℝ) * (Fintype.card ι : ℝ) := fun i ↦
    (le_div_iff₀ hEpos).mp (minLoadBalance_le_card_mul G E i)
  have hsum : (Fintype.card ι : ℝ) * (minLoadBalance G E * (G.edgeFinset.card : ℝ)) ≤
      (∑ i : ι, ((E i).card : ℝ)) * (Fintype.card ι : ℝ) := by
    calc
      (Fintype.card ι : ℝ) * (minLoadBalance G E * (G.edgeFinset.card : ℝ)) =
          ∑ _i : ι, minLoadBalance G E * (G.edgeFinset.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : ι, ((E i).card : ℝ) * (Fintype.card ι : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hle i
      _ = (∑ i : ι, ((E i).card : ℝ)) * (Fintype.card ι : ℝ) := by
        rw [Finset.sum_mul]
  have hcard : (∑ i : ι, ((E i).card : ℝ)) = (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hE.sum_card_eq
  rw [hcard] at hsum
  have hmul : minLoadBalance G E * (G.edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    nlinarith
  exact (mul_le_iff_le_one_left hEpos).mp hmul

/-! ### 3. Constrained Partitioning Schema -/

/-- A family of finite subsets `S : I → Finset P` is intersecting if any two subsets share at
least one partition index. -/
def IsIntersectingFamily {P I : Type*} (S : I → Finset P) : Prop :=
  ∀ i j : I, ∃ p : P, p ∈ S i ∧ p ∈ S j

/-- Definitional expansion of `Papers.arxiv_2312_13861.IsIntersectingFamily`. -/
theorem isIntersectingFamily_def {P I : Type*} (S : I → Finset P) :
    IsIntersectingFamily S = ∀ i j : I, ∃ p : P, p ∈ S i ∧ p ∈ S j := rfl

/-- Logical characterization of `Papers.arxiv_2312_13861.IsIntersectingFamily`. -/
@[simp, grind =]
theorem isIntersectingFamily_iff {P I : Type*} (S : I → Finset P) :
    IsIntersectingFamily S ↔ ∀ i j : I, ∃ p : P, p ∈ S i ∧ p ∈ S j := Iff.rfl

/-- Characterization of `Papers.arxiv_2312_13861.IsIntersectingFamily` via Finset intersection
nonemptiness. -/
theorem isIntersectingFamily_iff_inter_nonempty {P I : Type*} [DecidableEq P] (S : I → Finset P) :
    IsIntersectingFamily S ↔ ∀ i j : I, (S i ∩ S j).Nonempty := by
  simp [isIntersectingFamily_iff, Finset.Nonempty]

/-- An edge assignment `part : G.edgeSet → P` is constrained by `S : I → Finset P` and
`ψ : V → I` if every edge is assigned to a partition belonging to `S (ψ v)` for both endpoints `v`
of the edge. -/
def IsConstrainedAssignment {V P I : Type*} {G : SimpleGraph V}
    (S : I → Finset P) (ψ : V → I) (part : G.edgeSet → P) : Prop :=
  ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → part e ∈ S (ψ v)

/-- Definitional expansion of `Papers.arxiv_2312_13861.IsConstrainedAssignment`. -/
theorem isConstrainedAssignment_def {V P I : Type*} {G : SimpleGraph V}
    (S : I → Finset P) (ψ : V → I) (part : G.edgeSet → P) :
    IsConstrainedAssignment S ψ part =
      ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → part e ∈ S (ψ v) := rfl

/-- Logical characterization of `Papers.arxiv_2312_13861.IsConstrainedAssignment`. -/
@[simp, grind =]
theorem isConstrainedAssignment_iff {V P I : Type*} {G : SimpleGraph V}
    (S : I → Finset P) (ψ : V → I) (part : G.edgeSet → P) :
    IsConstrainedAssignment S ψ part ↔
      ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → part e ∈ S (ψ v) := Iff.rfl

/-- Every intersecting family `S` and vertex labeling `ψ` admits a constrained edge assignment. -/
theorem exists_constrainedAssignment {V P I : Type*} {G : SimpleGraph V}
    {S : I → Finset P} (hS : IsIntersectingFamily S) (ψ : V → I) :
    ∃ part : G.edgeSet → P, IsConstrainedAssignment S ψ part := by
  have hex : ∀ e : G.edgeSet,
      ∃ p : P, p ∈ S (ψ (e : Sym2 V).out.1) ∧ p ∈ S (ψ (e : Sym2 V).out.2) :=
    fun e ↦ hS (ψ (e : Sym2 V).out.1) (ψ (e : Sym2 V).out.2)
  refine ⟨fun e ↦ Classical.choose (hex e), fun e v hv ↦ ?_⟩
  have hp := Classical.choose_spec (hex e)
  have hmem : v ∈ s((e : Sym2 V).out.1, (e : Sym2 V).out.2) := by
    simpa [Sym2.mk_fst_out_snd_out] using hv
  rcases Sym2.mem_iff.mp hmem with rfl | rfl
  · exact hp.1
  · exact hp.2

/-- Under a constrained assignment, the parts containing a vertex `v` lie inside `S (ψ v)`. -/
theorem vertexParts_subset_of_isConstrainedAssignment {V P I : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : I → Finset P} {ψ : V → I}
    {part : G.edgeSet → P} [Fintype P] [DecidableEq P]
    (hpart : IsConstrainedAssignment S ψ part) (v : V) :
    vertexParts (edgePartitionOfFun G part) v ⊆ S (ψ v) := by
  intro p hp
  rcases mem_edgeVerts.mp (mem_vertexParts.mp hp) with ⟨e, hepart, hve⟩
  rcases mem_edgePartitionOfFun.mp hepart with ⟨he, rfl⟩
  exact hpart ⟨e, he⟩ v hve

/-- Under a constrained assignment with uniform subset-size bound `r`, the replication factor is
at most `r`. -/
theorem replicationFactor_le_of_isConstrainedAssignment {V P I : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [Fintype G.edgeSet] {S : I → Finset P} {ψ : V → I}
    {part : G.edgeSet → P} [Fintype P] [DecidableEq P] {r : ℝ}
    (hpart : IsConstrainedAssignment S ψ part) (hr : ∀ i : I, ((S i).card : ℝ) ≤ r) :
    replicationFactor V (edgePartitionOfFun G part) ≤ r := by
  refine replicationFactor_le_of_forall_card_vertexParts_le fun v ↦ ?_
  have hsub : (vertexParts (edgePartitionOfFun G part) v).card ≤ (S (ψ v)).card :=
    Finset.card_le_card (vertexParts_subset_of_isConstrainedAssignment hpart v)
  exact le_trans (Nat.cast_le.mpr hsub) (hr (ψ v))

/-! ### 4. EdgePartition2D Baseline -/

/-- The cross subset `gridCross m i` in an `m × m` grid, consisting of row `i` and column `i`. -/
def gridCross (m : ℕ) (i : Fin m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p ↦ p.1 = i ∨ p.2 = i)

/-- Definitional expansion of `Papers.arxiv_2312_13861.gridCross`. -/
theorem gridCross_def (m : ℕ) (i : Fin m) :
    gridCross m i = Finset.univ.filter (fun p ↦ p.1 = i ∨ p.2 = i) := rfl

/-- Membership characterization for `Papers.arxiv_2312_13861.gridCross`. -/
@[simp, grind =]
theorem mem_gridCross {m : ℕ} {i : Fin m} {p : Fin m × Fin m} :
    p ∈ gridCross m i ↔ p.1 = i ∨ p.2 = i := by
  simp [gridCross]

/-- Any two cross subsets `gridCross m i` and `gridCross m j` intersect (for instance at
`(i, j)`). -/
theorem inter_gridCross_nonempty {m : ℕ} (i j : Fin m) :
    (gridCross m i ∩ gridCross m j).Nonempty :=
  ⟨(i, j), by simp⟩

/-- The family of cross subsets `gridCross m` on an `m × m` grid is intersecting. -/
theorem isIntersectingFamily_gridCross (m : ℕ) : IsIntersectingFamily (gridCross m) :=
  fun i j ↦ ⟨(i, j), by simp⟩

/-- Each cross subset in an `m × m` grid (with `1 ≤ m`) has cardinality `2 * m - 1`. -/
theorem card_gridCross {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    (gridCross m i).card = 2 * m - 1 := by
  let row : Finset (Fin m × Fin m) := Finset.univ.filter (fun p ↦ p.1 = i)
  let col : Finset (Fin m × Fin m) := Finset.univ.filter (fun p ↦ p.2 = i)
  have hunion : gridCross m i = row ∪ col := by
    ext p
    simp [gridCross, row, col]
  have hinter : row ∩ col = {(i, i)} := by
    ext ⟨a, b⟩
    simp [row, col]
  have hrow_eq : row = Finset.univ.map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩
    simp only [row, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨b, h.symm, rfl⟩, fun ⟨_, ha, _⟩ ↦ ha.symm⟩
  have hcol_eq : col = Finset.univ.map ⟨fun j ↦ (j, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨a, b⟩
    simp only [col, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨a, rfl, h.symm⟩, fun ⟨_, _, hb⟩ ↦ hb.symm⟩
  have hrow : row.card = m := by simp [hrow_eq]
  have hcol : col.card = m := by simp [hcol_eq]
  have hcard : (gridCross m i).card + 1 = 2 * m := by
    have huc := Finset.card_union_add_card_inter row col
    rw [← hunion, hinter, Finset.card_singleton, hrow, hcol] at huc
    linarith
  have h2m : 1 ≤ 2 * m := Nat.le_trans hm (Nat.le_mul_of_pos_left m Nat.zero_lt_two)
  rw [← Nat.sub_add_cancel h2m] at hcard
  exact Nat.add_right_cancel hcard

/-- The canonical symmetric `EdgePartition2D` assignment mapping an edge `s(u, v)` to
`(min (ψ u) (ψ v), max (ψ u) (ψ v))`. -/
def edgePartition2DAssign {V : Type*} (G : SimpleGraph V) (m : ℕ) (ψ : V → Fin m)
    (e : G.edgeSet) : Fin m × Fin m :=
  Sym2.lift ⟨fun u v ↦ (min (ψ u) (ψ v), max (ψ u) (ψ v)), fun u v ↦ by
    simp [min_comm, max_comm]⟩ (e : Sym2 V)

/-- Definitional expansion of `Papers.arxiv_2312_13861.edgePartition2DAssign`. -/
theorem edgePartition2DAssign_def {V : Type*} (G : SimpleGraph V) (m : ℕ) (ψ : V → Fin m)
    (e : G.edgeSet) :
    edgePartition2DAssign G m ψ e =
      Sym2.lift ⟨fun u v ↦ (min (ψ u) (ψ v), max (ψ u) (ψ v)), fun u v ↦ by
        simp [min_comm, max_comm]⟩ (e : Sym2 V) := rfl

/-- Evaluation of `Papers.arxiv_2312_13861.edgePartition2DAssign` on an explicit edge `s(u, v)`. -/
@[simp, grind =]
theorem edgePartition2DAssign_mk {V : Type*} {G : SimpleGraph V} {m : ℕ} (ψ : V → Fin m)
    {u v : V} (h : s(u, v) ∈ G.edgeSet) :
    edgePartition2DAssign G m ψ ⟨s(u, v), h⟩ = (min (ψ u) (ψ v), max (ψ u) (ψ v)) := rfl

/-- The canonical `EdgePartition2D` assignment is constrained by `gridCross m`. -/
theorem isConstrainedAssignment_edgePartition2DAssign {V : Type*} (G : SimpleGraph V)
    (m : ℕ) (ψ : V → Fin m) :
    IsConstrainedAssignment (gridCross m) ψ (edgePartition2DAssign G m ψ) := by
  intro e v hv
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    rw [edgePartition2DAssign_mk]
    rw [mem_gridCross]
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rcases le_total (ψ v) (ψ b) with h | h
      · left; exact min_eq_left h
      · right; exact max_eq_left h
    · rcases le_total (ψ a) (ψ v) with h | h
      · right; exact max_eq_right h
      · left; exact min_eq_right h

/-- Any `gridCross`-constrained assignment into an `m × m` grid (`n = m ^ 2`, `1 ≤ m`) has
replication factor at most `2 * Real.sqrt n - 1`. -/
theorem edgePartition2D_replicationFactor_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {m n : ℕ} (hm : 1 ≤ m) (hn : n = m ^ 2)
    (ψ : V → Fin m) (part : G.edgeSet → Fin m × Fin m)
    (hpart : IsConstrainedAssignment (gridCross m) ψ part) :
    replicationFactor V (edgePartitionOfFun G part) ≤ 2 * Real.sqrt (n : ℝ) - 1 := by
  refine replicationFactor_le_of_isConstrainedAssignment hpart fun i ↦ ?_
  rw [card_gridCross hm i]
  have h2m : 1 ≤ 2 * m := Nat.le_trans hm (Nat.le_mul_of_pos_left m Nat.zero_lt_two)
  rw [Nat.cast_sub h2m, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hn, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)]

/-- The canonical `EdgePartition2D` assignment into an `m × m` grid (`n = m ^ 2`, `1 ≤ m`) has
replication factor at most `2 * Real.sqrt n - 1`. -/
theorem edgePartition2DAssign_replicationFactor_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [Fintype G.edgeSet] {m n : ℕ} (hm : 1 ≤ m)
    (hn : n = m ^ 2) (ψ : V → Fin m) :
    replicationFactor V (edgePartitionOfFun G (edgePartition2DAssign G m ψ)) ≤
      2 * Real.sqrt (n : ℝ) - 1 :=
  edgePartition2D_replicationFactor_le G hm hn ψ (edgePartition2DAssign G m ψ)
    (isConstrainedAssignment_edgePartition2DAssign G m ψ)

/-! ### 5. Torus Constrained Partitioning Baseline -/

/-- The torus constrained subset `torusSubset m i` on `ZMod m × ZMod m`, consisting of column
`i` together with half of row `i` wrapping cyclically from `(i, i)` to `(i, i + m / 2)`. -/
def torusSubset (m : ℕ) [NeZero m] (i : ZMod m) : Finset (ZMod m × ZMod m) :=
  Finset.univ.image (fun r : ZMod m ↦ (r, i)) ∪
    (Finset.range (m / 2 + 1)).image (fun t : ℕ ↦ (i, i + (t : ZMod m)))

/-- Definitional expansion of `Papers.arxiv_2312_13861.torusSubset`. -/
theorem torusSubset_def (m : ℕ) [NeZero m] (i : ZMod m) :
    torusSubset m i =
      Finset.univ.image (fun r : ZMod m ↦ (r, i)) ∪
        (Finset.range (m / 2 + 1)).image (fun t : ℕ ↦ (i, i + (t : ZMod m))) := rfl

/-- Membership characterization for `Papers.arxiv_2312_13861.torusSubset`. -/
@[simp, grind =]
theorem mem_torusSubset {m : ℕ} [NeZero m] {i : ZMod m} {p : ZMod m × ZMod m} :
    p ∈ torusSubset m i ↔
      p.2 = i ∨ ∃ t < m / 2 + 1, p = (i, i + (t : ZMod m)) := by
  simp only [torusSubset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_range]
  constructor
  · rintro (⟨r, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨p.1, Prod.ext rfl h.symm⟩
    · exact Or.inr ⟨t, ht, rfl⟩

/-- The family of torus subsets `torusSubset m` on `ZMod m × ZMod m` is intersecting. -/
theorem isIntersectingFamily_torusSubset (m : ℕ) [NeZero m] :
    IsIntersectingFamily (torusSubset m) := by
  intro i j
  have hsum : (j - i).val ≤ m / 2 ∨ (i - j).val ≤ m / 2 := by
    by_cases hij : j - i = 0
    · left
      simp [hij]
    · have hneg : (i - j).val = m - (j - i).val := by
        have h : i - j = -(j - i) := (neg_sub j i).symm
        rw [h, ZMod.neg_val, ite_eq_right hij]
      have hlt : (j - i).val < m := ZMod.val_lt (j - i)
      omega
  rcases hsum with h1 | h2
  · refine ⟨(i, j), mem_torusSubset.mpr (Or.inr ⟨(j - i).val, Nat.lt_succ_of_le h1, ?_⟩),
      mem_torusSubset.mpr (Or.inl rfl)⟩
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · refine ⟨(j, i), mem_torusSubset.mpr (Or.inl rfl),
      mem_torusSubset.mpr (Or.inr ⟨(i - j).val, Nat.lt_succ_of_le h2, ?_⟩)⟩
    rw [ZMod.natCast_zmod_val, add_sub_cancel]

/-- Each torus subset `torusSubset m i` has cardinality at most `(3 / 2 : ℝ) * m + 1`. -/
theorem card_torusSubset_le {m : ℕ} [NeZero m] (i : ZMod m) :
    ((torusSubset m i).card : ℝ) ≤ (3 / 2 : ℝ) * m + 1 := by
  have hcard : (torusSubset m i).card ≤ m + (m / 2 + 1) := by
    calc
      (torusSubset m i).card ≤
          (Finset.univ.image (fun r : ZMod m ↦ (r, i))).card +
            ((Finset.range (m / 2 + 1)).image (fun t : ℕ ↦ (i, i + (t : ZMod m)))).card :=
        Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (ZMod m)).card + (Finset.range (m / 2 + 1)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = m + (m / 2 + 1) := by
        rw [Finset.card_univ, ZMod.card m, Finset.card_range]
  have hdiv : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.mul_div_le m 2
  have hcardR : ((torusSubset m i).card : ℝ) ≤ (m : ℝ) + ((m / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcard
  linarith

/-- Any `torusSubset`-constrained assignment into `ZMod m × ZMod m` (`n = m ^ 2`, `[NeZero m]`) has
replication factor at most `1.5 * Real.sqrt n + 1`. -/
theorem torus_replicationFactor_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {m n : ℕ} [NeZero m] (hn : n = m ^ 2)
    (ψ : V → ZMod m) (part : G.edgeSet → ZMod m × ZMod m)
    (hpart : IsConstrainedAssignment (torusSubset m) ψ part) :
    replicationFactor V (edgePartitionOfFun G part) ≤ 1.5 * Real.sqrt (n : ℝ) + 1 := by
  refine replicationFactor_le_of_isConstrainedAssignment hpart fun i ↦ ?_
  have hle : ((torusSubset m i).card : ℝ) ≤ (3 / 2 : ℝ) * m + 1 := card_torusSubset_le i
  rw [hn, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)]
  linarith

end Papers.arxiv_2312_13861

end
