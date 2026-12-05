module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peisheng Yu, "On a specific problem of
   partition of graph", arXiv:2308.07349 (v1, 2023-08-14), https://arxiv.org/abs/2308.07349.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.LatticeHomology.GraphZeta
public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Core Definitions for Graph 2-Partitions into c-Small Subgraphs (`arXiv:2308.07349`)

This module introduces the definitions corresponding to Section 1 and the graph-theoretic setup of
Section 2 of Peisheng Yu, *On a specific problem of partition of graph* (`arXiv:2308.07349` `v1`,
`main.tex`), stated on canonical shared carriers (`SimpleGraph`,
`SimpleGraph.edgeCutCount`, `TauCeti.inducedEdgeCount`, `AssociationScheme.allOnes`,
  `Configuration.IsPairwiseBalanced`, and `IsSteinerTriple`).

## Main declarations

- `Papers.arxiv_2308_07349.IsCSmall`: positive-semidefiniteness of
  `c • AssociationScheme.allOnes V ℝ - G.adjMatrix ℝ`, with quadratic-form characterizations
  `isCSmall_iff_dotProduct_mulVec` and `isCSmall_iff_forall`.
- `Papers.arxiv_2308_07349.IsTwoPartition`: a `2`-partition `𝒜 : Finset (Finset V)` where every
  block has size at least `2` and every distinct pair of vertices lies in a unique block of `𝒜`,
  bridged to `Configuration.IsPairwiseBalanced` (`isTwoPartition_iff_isPairwiseBalanced`) and
  `IsSteinerTriple` (`isTwoPartition_of_isSteinerTriple`).
- `Papers.arxiv_2308_07349.IsTwoPartition.pairBlock`, `Papers.arxiv_2308_07349.blockDegree`,
  `Papers.arxiv_2308_07349.IsTwoPartition.NoIsolatedSubgraphs`, and
  `Papers.arxiv_2308_07349.blockDegree_le_degree_of_noIsolated`: the block-membership count
  `r(v)` and its bound `r(v) ≤ G.degree v` when no induced block `G[A]` has isolated vertices.
- `Papers.arxiv_2308_07349.sum_degree_eq_two_mul_inducedEdgeCount_add_edgeCutCount`: the
  cut/internal degree-sum identity
  `∑ v ∈ S, G.degree v = 2 * TauCeti.inducedEdgeCount G S + G.edgeCutCount S`.
- `Papers.arxiv_2308_07349.lambdaFactor`: the bound coefficient `λ(c) = 2 * (1 - c) / (1 + c)`.

## Source correspondence

- `main.tex` Section 1 (lines 30–40): `IsCSmall`,
  `IsTwoPartition`, `SimpleGraph.edgeCutCount`, `TauCeti.inducedEdgeCount`, `lambdaFactor`.
- Section 2 (lines 62–65, Eq. (8)–(9) lines 83–84): adjacency decomposition on a 2-partition
  and degree-sum formulas.

## Formalization notes

Two missing hypotheses in Section 1/2 (`r(v) ≤ G.degree v` and `c < 1`) are made explicit as
hypotheses in downstream theorems and documented with counterexamples in
`Papers/arxiv_2308_07349/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_07349

open Finset Matrix SimpleGraph

/-! ### c-Small Graphs -/

section IsCSmall

variable {V : Type*}

/-- A simple graph `G` is `c`-small (for `c > 0`) if `c • J - A` is positive semidefinite,
where `J = AssociationScheme.allOnes V ℝ` is the all-ones matrix and `A = G.adjMatrix ℝ` is the
adjacency matrix. -/
def IsCSmall (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) : Prop :=
  0 < c ∧ (c • AssociationScheme.allOnes V ℝ - G.adjMatrix ℝ).PosSemidef

/-- Definitional unfolding of `IsCSmall`. -/
lemma isCSmall_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    IsCSmall G c ↔
      0 < c ∧ (c • AssociationScheme.allOnes V ℝ - G.adjMatrix ℝ).PosSemidef :=
  Iff.rfl

/-- Quadratic-form characterization of `IsCSmall` on finite vertex sets. -/
@[simp, grind =]
lemma isCSmall_iff_dotProduct_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V]
    {c : ℝ} :
    IsCSmall G c ↔
      0 < c ∧ ∀ x : V → ℝ, x ⬝ᵥ G.adjMatrix ℝ *ᵥ x ≤ c * (∑ v : V, x v) ^ 2 := by
  rw [isCSmall_def, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (c • AssociationScheme.allOnes V ℝ - G.adjMatrix ℝ).IsHermitian := by
    ext i j
    simp [adj_comm]
  simp only [hHerm, true_and, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  have hJ : x ⬝ᵥ (AssociationScheme.allOnes V ℝ *ᵥ x) = (∑ v : V, x v) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, AssociationScheme.allOnes_apply]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.mul_sum]
  rw [hJ]

/-- Coordinate-sum quadratic-form characterization of `IsCSmall`. -/
lemma isCSmall_iff_forall (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] {c : ℝ} :
    IsCSmall G c ↔
      0 < c ∧ ∀ x : V → ℝ,
        (∑ i : V, ∑ j : V, if G.Adj i j then x i * x j else 0) ≤ c * (∑ v : V, x v) ^ 2 := by
  rw [isCSmall_iff_dotProduct_mulVec]
  simp_rw [dotProduct_mulVec_adjMatrix]

/-- Strict positivity of the constant `c` from `IsCSmall G c`. -/
lemma IsCSmall.pos {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (h : IsCSmall G c) :
    0 < c := h.1

/-- Positive-semidefiniteness of `c • J - A` from `IsCSmall G c`. -/
lemma IsCSmall.posSemidef {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (h : IsCSmall G c) :
    (c • AssociationScheme.allOnes V ℝ - G.adjMatrix ℝ).PosSemidef :=
  h.2

/-- Quadratic-form bound extracted from `IsCSmall G c`. -/
lemma IsCSmall.dotProduct_mulVec_le {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype V]
    {c : ℝ} (h : IsCSmall G c) (x : V → ℝ) :
    x ⬝ᵥ G.adjMatrix ℝ *ᵥ x ≤ c * (∑ v : V, x v) ^ 2 :=
  (isCSmall_iff_dotProduct_mulVec G).mp h |>.2 x

/-- Monotonicity of `IsCSmall` in `c`: a `c₁`-small graph is `c₂`-small for any `c₂ ≥ c₁`. -/
lemma IsCSmall.mono {G : SimpleGraph V} [DecidableRel G.Adj] {c₁ c₂ : ℝ}
    (h : IsCSmall G c₁) (hle : c₁ ≤ c₂) : IsCSmall G c₂ := by
  refine ⟨lt_of_lt_of_le h.pos hle, ?_⟩
  have hdiff : (c₂ - c₁) • AssociationScheme.allOnes V ℝ =
      Matrix.of (fun _ _ : V => c₂ - c₁) := by
    ext; simp
  have hnonneg : Matrix.PosSemidef (Matrix.of (fun _ _ : V => c₂ - c₁)) :=
    TauCeti.posSemidef_const_of_nonneg (sub_nonneg.mpr hle)
  have hsum :
      c₂ • AssociationScheme.allOnes V ℝ - G.adjMatrix ℝ =
        (c₂ - c₁) • AssociationScheme.allOnes V ℝ +
          (c₁ • AssociationScheme.allOnes V ℝ - G.adjMatrix ℝ) := by
    ext i j; simp
  rw [hsum, hdiff]
  exact hnonneg.add h.posSemidef

/-- Transfer of `IsCSmall` along a graph isomorphism. -/
lemma isCSmall_congr {W : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H) (c : ℝ) :
    IsCSmall G c ↔ IsCSmall H c := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    have hsub := h.submatrix e.symm
    have heq :
        ((c • AssociationScheme.allOnes V ℝ - G.adjMatrix ℝ).submatrix e.symm e.symm) =
          c • AssociationScheme.allOnes W ℝ - H.adjMatrix ℝ := by
      ext i j
      simp [Matrix.submatrix_apply, e.symm.map_rel_iff]
    rwa [heq] at hsub
  · intro h
    have hsub := h.submatrix e
    have heq :
        ((c • AssociationScheme.allOnes W ℝ - H.adjMatrix ℝ).submatrix e e) =
          c • AssociationScheme.allOnes V ℝ - G.adjMatrix ℝ := by
      ext i j
      simp [Matrix.submatrix_apply, e.map_rel_iff]
    rwa [heq] at hsub

end IsCSmall

/-! ### Graph 2-Partitions and Induced Block Decompositions -/

section TwoPartition

variable {V : Type*}

/-- A `2`-partition `𝒜 : Finset (Finset V)` of `V`: every block has cardinality at least `2`, and
every pair `{u, v}` of distinct vertices is contained in a unique block of `𝒜`. -/
structure IsTwoPartition (𝒜 : Finset (Finset V)) : Prop where
  /-- Every block has at least two vertices. -/
  two_le_card : ∀ A ∈ 𝒜, 2 ≤ #A
  /-- Every distinct pair of vertices lies in a unique block of `𝒜`. -/
  existsUnique_mem : ∀ ⦃u v : V⦄, u ≠ v → ∃! A : Finset V, A ∈ 𝒜 ∧ u ∈ A ∧ v ∈ A

/-- Definitional unfolding of `IsTwoPartition`. -/
lemma isTwoPartition_def (𝒜 : Finset (Finset V)) :
    IsTwoPartition 𝒜 ↔
      (∀ A ∈ 𝒜, 2 ≤ #A) ∧
      (∀ ⦃u v : V⦄, u ≠ v → ∃! A : Finset V, A ∈ 𝒜 ∧ u ∈ A ∧ v ∈ A) :=
  ⟨fun h => ⟨h.two_le_card, h.existsUnique_mem⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩⟩

/-- Equivalence characterization of `IsTwoPartition`. -/
@[simp, grind =]
lemma isTwoPartition_iff (𝒜 : Finset (Finset V)) :
    IsTwoPartition 𝒜 ↔
      (∀ A ∈ 𝒜, 2 ≤ #A) ∧
      (∀ ⦃u v : V⦄, u ≠ v → ∃! A : Finset V, A ∈ 𝒜 ∧ u ∈ A ∧ v ∈ A) :=
  isTwoPartition_def 𝒜

/-- Bridge between `IsTwoPartition` and `Configuration.IsPairwiseBalanced` (with `m = 1`) under the
canonical point-block incidence `Finset.instMembershipBlockSubtype`. -/
theorem isTwoPartition_iff_isPairwiseBalanced (𝒜 : Finset (Finset V)) :
    IsTwoPartition 𝒜 ↔
      (∀ A ∈ 𝒜, 2 ≤ #A) ∧ Configuration.IsPairwiseBalanced V 𝒜 1 := by
  classical
  rw [isTwoPartition_def, Configuration.isPairwiseBalanced_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨fun {u v} _ => inferInstance, fun {u v} huv => ?_⟩
    rw [Finset.pairLineCount_blockSubtype_eq_card_filter]
    obtain ⟨A, hA, huniq⟩ := h huv
    have hfil : 𝒜.filter ({u, v} ⊆ ·) = {A} := by
      ext B
      simp only [Finset.mem_filter, insert_subset_iff, singleton_subset_iff, mem_singleton]
      exact ⟨fun hB => huniq B hB, fun hB => hB ▸ hA⟩
    rw [hfil, card_singleton]
  · rintro ⟨_, hpair⟩ u v huv
    simp_rw [Finset.pairLineCount_blockSubtype_eq_card_filter] at hpair
    obtain ⟨A, hA⟩ := Finset.card_eq_one.mp (hpair huv)
    have hsing := Finset.eq_singleton_iff_unique_mem.mp hA
    have hmem : A ∈ 𝒜 ∧ u ∈ A ∧ v ∈ A := by
      have hm := Finset.mem_filter.mp hsing.1
      simpa [insert_subset_iff, singleton_subset_iff] using hm
    refine ⟨A, hmem, fun B hB => hsing.2 B ?_⟩
    exact Finset.mem_filter.mpr ⟨hB.1, by simp [insert_subset_iff, hB.2.1, hB.2.2]⟩

/-- Every Steiner triple system (`IsSteinerTriple`) is a `2`-partition. -/
theorem isTwoPartition_of_isSteinerTriple {blocks : Finset (Finset V)}
    [hS : IsSteinerTriple blocks] :
    IsTwoPartition blocks where
  two_le_card B hB := by rw [hS.card_eq_three B hB]; omega
  existsUnique_mem _ _ huv := hS.existsUnique_block huv

/-- For a `2`-partition `𝒜` and distinct vertices `u ≠ v`, `IsTwoPartition.pairBlock` is the unique
block of `𝒜` containing both `u` and `v`. -/
@[expose] noncomputable def IsTwoPartition.pairBlock {𝒜 : Finset (Finset V)}
    (h𝒜 : IsTwoPartition 𝒜) {u v : V} (huv : u ≠ v) : Finset V :=
  (h𝒜.existsUnique_mem huv).choose

/-- Membership specification of `IsTwoPartition.pairBlock`. -/
lemma IsTwoPartition.pairBlock_spec {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    {u v : V} (huv : u ≠ v) :
    h𝒜.pairBlock huv ∈ 𝒜 ∧ u ∈ h𝒜.pairBlock huv ∧ v ∈ h𝒜.pairBlock huv :=
  (h𝒜.existsUnique_mem huv).choose_spec.1

/-- Uniqueness of the block containing `u ≠ v`. -/
lemma IsTwoPartition.eq_pairBlock {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    {u v : V} (huv : u ≠ v) {A : Finset V} (hA : A ∈ 𝒜) (hu : u ∈ A) (hv : v ∈ A) :
    A = h𝒜.pairBlock huv :=
  (h𝒜.existsUnique_mem huv).choose_spec.2 A ⟨hA, hu, hv⟩

/-- The number `r(v)` of blocks in `𝒜` containing vertex `v`. -/
@[expose] noncomputable def blockDegree (𝒜 : Finset (Finset V)) (v : V) : ℕ :=
  by classical exact #{A ∈ 𝒜 | v ∈ A}

/-- Definitional unfolding of `blockDegree`. -/
lemma blockDegree_def (𝒜 : Finset (Finset V)) (v : V) :
    blockDegree 𝒜 v = by classical exact #{A ∈ 𝒜 | v ∈ A} :=
  rfl

/-- Characterization of `blockDegree` using an explicit `[DecidableEq V]` instance. -/
@[simp, grind =]
lemma blockDegree_eq_card_filter [DecidableEq V] (𝒜 : Finset (Finset V)) (v : V) :
    blockDegree 𝒜 v = #{A ∈ 𝒜 | v ∈ A} := by
  rw [blockDegree_def]; congr!

/-- In a `2`-partition `𝒜` of `V`, every off-diagonal pair `(u, v)` with `u ≠ v` appears in
exactly one block `A ∈ 𝒜`, while each diagonal pair `(v, v)` appears `blockDegree 𝒜 v` times. -/
lemma sum_blocks_sq_eq [Fintype V] {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜) (x : V → ℝ) :
    ∑ A ∈ 𝒜, (∑ v ∈ A, x v) ^ 2 =
      ∑ v : V, (blockDegree 𝒜 v : ℝ) * x v ^ 2 +
        by classical exact ∑ u : V, ∑ v : V, if u ≠ v then x u * x v else 0 := by
  classical
  have hsplit :
      ∑ A ∈ 𝒜, (∑ v ∈ A, x v) ^ 2 =
        ∑ A ∈ 𝒜, (∑ v ∈ A, x v ^ 2 + ∑ u ∈ A, ∑ v ∈ A, if u ≠ v then x u * x v else 0) := by
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsep :
        ∑ u ∈ A, ∑ v ∈ A, x u * x v =
          (∑ u ∈ A, ∑ v ∈ A, if u = v then x u * x v else 0) +
            ∑ u ∈ A, ∑ v ∈ A, if u ≠ v then x u * x v else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u = v <;> simp [huv]
    rw [hsep]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_ite_eq A u (fun v => x u * x v)]
    simp [hu, sq]
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · calc
      ∑ A ∈ 𝒜, ∑ v ∈ A, x v ^ 2
          = ∑ A ∈ 𝒜, ∑ v : V, (if v ∈ A then x v ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ v : V, ∑ A ∈ 𝒜, (if v ∈ A then x v ^ 2 else 0) := Finset.sum_comm
      _ = ∑ v : V, (blockDegree 𝒜 v : ℝ) * x v ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter (p := fun A => v ∈ A), Finset.sum_const, nsmul_eq_mul]
            simp [blockDegree_eq_card_filter]
  · calc
      ∑ A ∈ 𝒜, ∑ u ∈ A, ∑ v ∈ A, (if u ≠ v then x u * x v else 0)
          = ∑ A ∈ 𝒜, ∑ u : V, ∑ v : V,
              (if u ∈ A ∧ v ∈ A ∧ u ≠ v then x u * x v else 0) := by
              refine Finset.sum_congr rfl fun A _ => ?_
              have hstep :
                  ∑ u ∈ A, ∑ v ∈ A, (if u ≠ v then x u * x v else 0) =
                    ∑ u : V, if u ∈ A then ∑ v ∈ A, (if u ≠ v then x u * x v else 0) else 0 := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
              rw [hstep]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : u ∈ A
              · simp only [hu, true_and, ↓reduceIte]
                have hstep2 :
                    ∑ v ∈ A, (if u ≠ v then x u * x v else 0) =
                      ∑ v : V, if v ∈ A then (if u ≠ v then x u * x v else 0) else 0 := by
                  rw [Finset.sum_ite_mem, Finset.univ_inter]
                rw [hstep2]
                refine Finset.sum_congr rfl fun v _ => ?_
                by_cases hv : v ∈ A <;> simp [hv]
              · simp [hu]
      _ = ∑ u : V, ∑ v : V, ∑ A ∈ 𝒜,
            (if u ∈ A ∧ v ∈ A ∧ u ≠ v then x u * x v else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, if u ≠ v then x u * x v else 0 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            by_cases huv : u = v
            · simp [huv]
            · simp only [huv, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
              obtain ⟨A₀, ⟨hA₀, huA₀, hvA₀⟩, huniq⟩ := h𝒜.existsUnique_mem huv
              rw [Finset.sum_eq_single A₀]
              · simp [huA₀, hvA₀]
              · intro A hA hAne
                rw [ite_eq_right_iff]
                rintro ⟨huA, hvA⟩
                exact False.elim (hAne (huniq A ⟨hA, huA, hvA⟩))
              · intro hnot
                exact False.elim (hnot hA₀)

/-- A `2`-partition has no isolated vertices in any induced subgraph `G[A]` (`A ∈ 𝒜`) when every
vertex in every block `A ∈ 𝒜` has at least one neighbor in `A`. -/
def IsTwoPartition.NoIsolatedSubgraphs (G : SimpleGraph V) (𝒜 : Finset (Finset V)) : Prop :=
  ∀ A ∈ 𝒜, ∀ v ∈ A, ∃ w ∈ A, G.Adj v w

/-- Definitional unfolding of `IsTwoPartition.NoIsolatedSubgraphs`. -/
lemma isTwoPartition_noIsolatedSubgraphs_def (G : SimpleGraph V) (𝒜 : Finset (Finset V)) :
    IsTwoPartition.NoIsolatedSubgraphs G 𝒜 ↔ ∀ A ∈ 𝒜, ∀ v ∈ A, ∃ w ∈ A, G.Adj v w :=
  Iff.rfl

/-- Every edge of `G` belongs to a unique block `A ∈ 𝒜` when `𝒜` is a `2`-partition of `V`.
Hence `G.degree v` is the sum over `A ∈ {A ∈ 𝒜 | v ∈ A}` of the degree of `v` in `G[A]`. -/
lemma degree_eq_sum_block_neighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜) (v : V) :
    G.degree v =
      by classical exact ∑ A ∈ {A ∈ 𝒜 | v ∈ A}, #{w ∈ A | G.Adj v w} := by
  classical
  have hdisj :
      (({A ∈ 𝒜 | v ∈ A} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
        (fun A => {w ∈ A | G.Adj v w}) := by
    intro A₁ hA₁ A₂ hA₂ hne
    simp only [mem_coe, mem_filter] at hA₁ hA₂
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [mem_filter] at hw₁ hw₂
    have hvw : v ≠ w := hw₁.2.ne
    have h1 := h𝒜.eq_pairBlock hvw hA₁.1 hA₁.2 hw₁.1
    have h2 := h𝒜.eq_pairBlock hvw hA₂.1 hA₂.2 hw₂.1
    exact hne (h1.trans h2.symm)
  have hunion :
      G.neighborFinset v = ({A ∈ 𝒜 | v ∈ A}).biUnion (fun A => {w ∈ A | G.Adj v w}) := by
    ext w
    simp only [mem_neighborFinset, mem_biUnion, mem_filter]
    constructor
    · intro hadj
      obtain ⟨A, ⟨hA, hvA, hwA⟩, _⟩ := h𝒜.existsUnique_mem hadj.ne
      exact ⟨A, ⟨hA, hvA⟩, hwA, hadj⟩
    · rintro ⟨_, ⟨_, _⟩, _, hadj⟩
      exact hadj
  rw [← G.card_neighborFinset_eq_degree, hunion, Finset.card_biUnion hdisj]

/-- If no induced subgraph `G[A]` (`A ∈ 𝒜`) has isolated vertices, then every vertex `v` satisfies
`blockDegree 𝒜 v ≤ G.degree v`. -/
lemma blockDegree_le_degree_of_noIsolated [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    (hnoiso : IsTwoPartition.NoIsolatedSubgraphs G 𝒜) (v : V) :
    blockDegree 𝒜 v ≤ G.degree v := by
  classical
  rw [blockDegree_eq_card_filter, degree_eq_sum_block_neighbors G h𝒜 v]
  calc
    #{A ∈ 𝒜 | v ∈ A} = ∑ _A ∈ {A ∈ 𝒜 | v ∈ A}, 1 := by simp
    _ ≤ ∑ A ∈ {A ∈ 𝒜 | v ∈ A}, #{w ∈ A | G.Adj v w} := by
          refine Finset.sum_le_sum fun A hA => ?_
          rw [mem_filter] at hA
          obtain ⟨w, hwA, hadj⟩ := hnoiso A hA.1 v hA.2
          exact Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨hwA, hadj⟩⟩

/-- Every block in a `2`-partition is `c`-small if each induced subgraph `G[A]` satisfies
`IsCSmall (G.induce (A : Set V)) c`; this yields the quadratic-form bound on `A`. -/
lemma induced_isCSmall_quadForm (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} {c : ℝ} (hc : IsCSmall (G.induce (A : Set V)) c) (x : V → ℝ) :
    (∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then x u * x v else 0) ≤ c * (∑ v ∈ A, x v) ^ 2 := by
  have hform := ((isCSmall_iff_forall (G.induce (A : Set V))).mp hc).2 (fun u => x u.1)
  have hL :
      (∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then x u * x v else 0) =
        ∑ u : A, ∑ v : A, if (G.induce (A : Set V)).Adj u v then x u.1 * x v.1 else 0 := by
    rw [← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_coe_sort A]
    rfl
  have hR : (∑ v ∈ A, x v) = ∑ v : A, x v.1 := (Finset.sum_coe_sort A x).symm
  rw [hL, hR]
  exact hform

end TwoPartition

/-! ### Edge Cuts, Degree-Sum Identities, and Bound Coefficient -/

section Cuts

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Expression for `SimpleGraph.edgeCutCount` as a sum of outgoing neighbor counts from `S` into
`Sᶜ`. -/
lemma edgeCutCount_eq_sum_boole [Fintype V] [DecidableEq V] (S : Finset V) :
    G.edgeCutCount S = ∑ v ∈ S, #{u ∈ Sᶜ | G.Adj v u} := by
  rw [edgeCutCount_def, interedges, Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => Finset.card_map _
  · intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_map, mem_filter, Function.Embedding.coeFn_mk] at hp₁ hp₂
    obtain ⟨y₁, _, rfl⟩ := hp₁
    obtain ⟨y₂, _, h⟩ := hp₂
    exact huv (Prod.ext_iff.mp h).1.symm

/-- Eq. (8): `∑ v ∈ S, G.degree v = 2 * TauCeti.inducedEdgeCount G S + G.edgeCutCount S`. -/
lemma sum_degree_eq_two_mul_inducedEdgeCount_add_edgeCutCount [Fintype V] [DecidableEq V]
    (S : Finset V) :
    ∑ v ∈ S, G.degree v = 2 * TauCeti.inducedEdgeCount G S + G.edgeCutCount S := by
  classical
  have hdeg : ∀ v ∈ S,
      G.degree v = #{u ∈ S | G.Adj v u} + #{u ∈ Sᶜ | G.Adj v u} := by
    intro v _
    rw [← G.card_neighborFinset_eq_degree]
    have hsplit : G.neighborFinset v = {u ∈ S | G.Adj v u} ∪ {u ∈ Sᶜ | G.Adj v u} := by
      ext u
      simp only [mem_neighborFinset, mem_union, mem_filter, mem_compl]
      tauto
    rw [hsplit, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [mem_filter, mem_compl] at hu₁ hu₂
    exact hu₂.1 hu₁.1
  calc
    ∑ v ∈ S, G.degree v
        = ∑ v ∈ S, (#{u ∈ S | G.Adj v u} + #{u ∈ Sᶜ | G.Adj v u}) :=
            Finset.sum_congr rfl hdeg
    _ = (∑ v ∈ S, #{u ∈ S | G.Adj v u}) + ∑ v ∈ S, #{u ∈ Sᶜ | G.Adj v u} :=
            Finset.sum_add_distrib
    _ = 2 * TauCeti.inducedEdgeCount G S + G.edgeCutCount S := by
            congr 1
            · exact (TauCeti.two_mul_inducedEdgeCount G S).symm
            · exact (edgeCutCount_eq_sum_boole G S).symm

/-- Eq. (9): `∑ u ∈ Sᶜ, G.degree u = 2 * TauCeti.inducedEdgeCount G Sᶜ + G.edgeCutCount S`. -/
lemma sum_degree_compl_eq_two_mul_inducedEdgeCount_add_edgeCutCount [Fintype V] [DecidableEq V]
    (S : Finset V) :
    ∑ u ∈ Sᶜ, G.degree u = 2 * TauCeti.inducedEdgeCount G Sᶜ + G.edgeCutCount S := by
  rw [← G.edgeCutCount_compl S]
  exact sum_degree_eq_two_mul_inducedEdgeCount_add_edgeCutCount G Sᶜ

/-- The coefficient `λ(c) = 2 * (1 - c) / (1 + c)` appearing in the main cut lower bound. -/
@[expose] noncomputable def lambdaFactor (c : ℝ) : ℝ :=
  2 * (1 - c) / (1 + c)

/-- Definitional unfolding of `lambdaFactor`. -/
lemma lambdaFactor_def (c : ℝ) : lambdaFactor c = 2 * (1 - c) / (1 + c) := rfl

/-- Positivity of `lambdaFactor c` for `0 < c < 1`. -/
lemma lambdaFactor_pos {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) : 0 < lambdaFactor c := by
  rw [lambdaFactor_def]
  have h1 : 0 < 1 - c := sub_pos.mpr hc₁
  have h2 : 0 < 1 + c := by linarith
  positivity

end Cuts

end Papers.arxiv_2308_07349
