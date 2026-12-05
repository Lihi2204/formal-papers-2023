module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei,
   "Persistent hyperdigraph homology and persistent hyperdigraph Laplacians", arXiv:2304.00345,
   https://arxiv.org/abs/2304.00345v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Vertex.GradingRestricted
public import PaperLib.AlgebraicTopology.PersistentLaplacian.InfimumComplex
public import Mathlib.Data.Fin.Embedding
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell

import Mathlib.Data.Fin.SuccPred
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Hyperdigraphs, Sequence Chain Complexes, and Embedded Homology

This module formalizes directed hyperedges, hyperdigraphs, shuffle-hyperdigraphs, undirected
hyperdigraphs, the ambient sequence chain complex $S_*(V; R)$, infimum complexes
$\Omega_*(\vec{\mathcal{H}}; R)$, embedded hyperdigraph homology $H_*(\vec{\mathcal{H}}; R)$, and
Betti numbers under standard Lean axioms.

## Main declarations

- `DirectedHyperedge`, `permCellEquivEmbedding`, `cellPermEquivOrderings`, `NonemptyNodupSeq`,
  `directedHyperedgeEquivSeq`: directed hyperedges, vertex embeddings, and sequence bijections.
- `Hyperdigraph`, `Hyperdigraph.edgesInDegree`, `IsPQShuffle`, `Hyperdigraph.IsShuffleHyperdigraph`,
  `Hyperdigraph.IsUndirected`: hyperdigraphs, sub-hyperdigraph order, shuffles, and undirectedness.
- `SeqChain`, `seqFace`, `seqBoundary`, `seqBoundary_comp_seqBoundary`: ambient sequence chain
  complex.
- `hyperdigraphChainSubmodule`, `hyperdigraphInfSubmodule`, `hyperdigraphInfChainComplex`,
  `HyperdigraphEmbeddedHomology`, `hyperdigraphHomologyEquiv`, `hyperdigraphBetti`: embedded
  hyperdigraph homology and Betti numbers.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00345

open CategoryTheory Finsupp

/-! ### 1. Directed hyperedges and ordered sequences -/

section DirectedHyperedges

/-- A directed `n`-hyperedge on a vertex type `V` is a pair `(σ, c)` consisting of a permutation
`σ : Equiv.Perm (Fin (n + 1))` and an `n`-cell `c` of the complete abstract simplicial complex on
`V`. -/
abbrev DirectedHyperedge (V : Type*) (n : ℕ) :=
  Equiv.Perm (Fin (n + 1)) ×
    AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n

/-- Canonical bijection between directed `n`-hyperedges `(σ, c)` and vertex embeddings
`Fin (n + 1) ↪ V`, sending `(σ, c)` to `c.vertexEmbedding ∘ σ`. -/
def permCellEquivEmbedding (V : Type*) [LinearOrder V] (n : ℕ) :
    DirectedHyperedge V n ≃ (Fin (n + 1) ↪ V) where
  toFun e := ⟨e.2.vertexEmbedding ∘ e.1, e.2.vertexEmbedding.injective.comp e.1.injective⟩
  invFun g :=
    let c : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n :=
      ⟨⟨Finset.univ.image g,
          TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.univ_nonempty.image g)⟩,
        by rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin]⟩
    ((Tuple.sort g).symm, c)
  left_inv e := by
    rcases e with ⟨σ, c⟩
    let g : Fin (n + 1) ↪ V :=
      ⟨c.vertexEmbedding ∘ σ, c.vertexEmbedding.injective.comp σ.injective⟩
    let c' : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n :=
      ⟨⟨Finset.univ.image g,
          TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.univ_nonempty.image g)⟩,
        by rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin]⟩
    have hc : c' = c := by
      apply AbstractSimplicialComplex.RealizationCell.ext
      change Finset.univ.image (c.vertexEmbedding ∘ σ) = c.1.1
      rw [← AbstractSimplicialComplex.RealizationCell.image_vertexEmbedding c]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
    have hrange : Set.range (⇑c'.vertexEmbedding) = Set.range (⇑g ∘ Tuple.sort g) := by
      rw [Tuple.range_comp_sort]
      have himg :=
        congrArg (fun s : Finset V ↦ (s : Set V))
          (AbstractSimplicialComplex.RealizationCell.image_vertexEmbedding c')
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at himg
      exact himg.trans (by simp [c'])
    have hve : ⇑c'.vertexEmbedding = ⇑g ∘ Tuple.sort g :=
      (c'.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT
        (Tuple.strictMono_comp_sort g.injective)).mp hrange
    refine Prod.ext (Equiv.ext fun i ↦ c.vertexEmbedding.injective ?_) hc
    have hstep := congrFun hve ((Tuple.sort g).symm i)
    rw [hc] at hstep
    simpa [g] using hstep
  right_inv g := by
    let c : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n :=
      ⟨⟨Finset.univ.image g,
          TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.univ_nonempty.image g)⟩,
        by rw [Finset.card_image_of_injective _ g.injective, Finset.card_fin]⟩
    have hrange : Set.range (⇑c.vertexEmbedding) = Set.range (⇑g ∘ Tuple.sort g) := by
      rw [Tuple.range_comp_sort]
      have himg :=
        congrArg (fun s : Finset V ↦ (s : Set V))
          (AbstractSimplicialComplex.RealizationCell.image_vertexEmbedding c)
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at himg
      exact himg.trans (by simp [c])
    have hve : ⇑c.vertexEmbedding = ⇑g ∘ Tuple.sort g :=
      (c.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT
        (Tuple.strictMono_comp_sort g.injective)).mp hrange
    ext i
    exact (congrFun hve ((Tuple.sort g).symm i)).trans (by simp)

/-- Evaluation of `permCellEquivEmbedding V n e` at `i : Fin (n + 1)`. -/
@[simp]
theorem permCellEquivEmbedding_apply {V : Type*} [LinearOrder V] {n : ℕ}
    (e : DirectedHyperedge V n) (i : Fin (n + 1)) :
    permCellEquivEmbedding V n e i = e.2.vertexEmbedding (e.1 i) := by
  simp [permCellEquivEmbedding]

/-- Two `0`-dimensional directed hyperedges are equal iff their embeddings agree at `0`. -/
theorem directedHyperedge_zero_ext {V : Type*} [LinearOrder V] {d₁ d₂ : DirectedHyperedge V 0}
    (h : permCellEquivEmbedding V 0 d₁ 0 = permCellEquivEmbedding V 0 d₂ 0) : d₁ = d₂ := by
  apply (permCellEquivEmbedding V 0).injective
  ext i
  fin_cases i
  exact h

/-- For a fixed `(n + 1)`-element cell `c`, permutations in `Equiv.Perm (Fin (n + 1))` are in
canonical bijection with orderings `Fin (n + 1) ≃ c.1.1` of the elements of `c`. -/
def cellPermEquivOrderings {V : Type*} [LinearOrder V] {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n) :
    Equiv.Perm (Fin (n + 1)) ≃ (Fin (n + 1) ≃ c.1.1) :=
  let vEquiv : Fin (n + 1) ≃ c.1.1 :=
    Equiv.ofBijective (fun i ↦ ⟨c.vertexEmbedding i, c.vertexEmbedding_mem i⟩)
      ⟨fun _ _ h ↦ c.vertexEmbedding.injective (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ by
        rw [← AbstractSimplicialComplex.RealizationCell.image_vertexEmbedding c, Finset.mem_image]
          at hx
        rcases hx with ⟨i, -, rfl⟩
        exact ⟨i, rfl⟩⟩
  Equiv.equivCongr (Equiv.refl (Fin (n + 1))) vEquiv

/-- Coordinate evaluation of `cellPermEquivOrderings c σ` at `i : Fin (n + 1)`. -/
@[simp]
theorem cellPermEquivOrderings_apply {V : Type*} [LinearOrder V] {n : ℕ}
    (c : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ((cellPermEquivOrderings c σ i : c.1.1) : V) = c.vertexEmbedding (σ i) :=
  rfl

/-- Nonempty lists on `V` without duplicate elements. -/
abbrev NonemptyNodupSeq (V : Type*) := {l : List V // l ≠ [] ∧ l.Nodup}

private theorem directedHyperedge_sigma_ext {V : Type*} [LinearOrder V] {m n : ℕ} (h : m = n)
    {x : DirectedHyperedge V m} {y : DirectedHyperedge V n}
    (hxy : ∀ i : Fin (n + 1),
      permCellEquivEmbedding V m x (i.cast (by rw [h])) = permCellEquivEmbedding V n y i) :
    (⟨m, x⟩ : Σ k, DirectedHyperedge V k) = ⟨n, y⟩ := by
  subst h
  congr 1
  apply (permCellEquivEmbedding V m).injective
  ext i
  exact hxy i

/-- Canonical bijection between all directed hyperedges `Σ n, DirectedHyperedge V n` and nonempty
lists without duplicate vertices. -/
def directedHyperedgeEquivSeq (V : Type*) [LinearOrder V] :
    (Σ n : ℕ, DirectedHyperedge V n) ≃ NonemptyNodupSeq V where
  toFun p :=
    ⟨List.ofFn (permCellEquivEmbedding V p.1 p.2),
      List.ne_nil_of_length_pos (by simp),
      List.nodup_ofFn.mpr (permCellEquivEmbedding V p.1 p.2).injective⟩
  invFun s :=
    let n : ℕ := s.1.length - 1
    have hlen : n + 1 = s.1.length := Nat.sub_add_cancel (List.length_pos_of_ne_nil s.2.1)
    let g : Fin (n + 1) ↪ V :=
      ⟨fun i ↦ s.1[i.val]'(by omega), fun i j hij ↦ Fin.ext <|
        (s.2.2.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hij⟩
    ⟨n, (permCellEquivEmbedding V n).symm g⟩
  left_inv p := by
    rcases p with ⟨n, e⟩
    refine directedHyperedge_sigma_ext (by simp) fun i ↦ ?_
    dsimp only
    rw [Equiv.apply_symm_apply]
    simp only [Function.Embedding.coeFn_mk, Fin.val_cast, List.getElem_ofFn]
  right_inv s := by
    rcases s with ⟨l, hne, hnodup⟩
    apply Subtype.ext
    have hlen : (l.length - 1) + 1 = l.length :=
      Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)
    dsimp only
    rw [Equiv.apply_symm_apply]
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn]; rfl

/-- Underlying list of `directedHyperedgeEquivSeq V ⟨n, e⟩`. -/
@[simp]
theorem directedHyperedgeEquivSeq_apply_val {V : Type*} [LinearOrder V] {n : ℕ}
    (e : DirectedHyperedge V n) :
    ((directedHyperedgeEquivSeq V ⟨n, e⟩ : NonemptyNodupSeq V) : List V) =
      List.ofFn (permCellEquivEmbedding V n e) :=
  rfl

end DirectedHyperedges

/-! ### 2. Hyperdigraphs, sub-hyperdigraph order, shuffles, and undirectedness -/

section Hyperdigraphs

/-- A hyperdigraph on a vertex type `V` is specified by its set of directed hyperedges
`Σ n : ℕ, DirectedHyperedge V n`. -/
@[ext]
structure Hyperdigraph (V : Type*) where
  /-- The set of directed hyperedges of the hyperdigraph, graded by dimension `n`. -/
  edgeSet : Set (Σ n : ℕ, DirectedHyperedge V n)

namespace Hyperdigraph

variable {V : Type*}

/-- The set of directed `p`-hyperedges of `H`. -/
def edgesInDegree (H : Hyperdigraph V) (p : ℕ) : Set (DirectedHyperedge V p) :=
  {e | ⟨p, e⟩ ∈ H.edgeSet}

/-- Definitional unfolding of `Hyperdigraph.edgesInDegree`. -/
theorem edgesInDegree_def (H : Hyperdigraph V) (p : ℕ) :
    H.edgesInDegree p = {e | ⟨p, e⟩ ∈ H.edgeSet} :=
  rfl

/-- Membership characterization for `Hyperdigraph.edgesInDegree`. -/
@[simp, grind =]
theorem mem_edgesInDegree_iff (H : Hyperdigraph V) (p : ℕ) (e : DirectedHyperedge V p) :
    e ∈ H.edgesInDegree p ↔ ⟨p, e⟩ ∈ H.edgeSet :=
  Iff.rfl

instance instPartialOrderHyperdigraph : PartialOrder (Hyperdigraph V) where
  le H₁ H₂ := H₁.edgeSet ⊆ H₂.edgeSet
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁₂ h₂₁ := Hyperdigraph.ext (Set.Subset.antisymm h₁₂ h₂₁)

instance instBoundedOrderHyperdigraph : BoundedOrder (Hyperdigraph V) where
  bot := ⟨∅⟩
  top := ⟨Set.univ⟩
  bot_le _ _ h := False.elim h
  le_top _ _ _ := Set.mem_univ _

/-- Characterization of sub-hyperdigraph inclusion `H₁ ≤ H₂`. -/
@[simp]
theorem le_def (H₁ H₂ : Hyperdigraph V) : H₁ ≤ H₂ ↔ H₁.edgeSet ⊆ H₂.edgeSet :=
  Iff.rfl

/-- Monotonicity of `edgesInDegree` under sub-hyperdigraph inclusion. -/
theorem edgesInDegree_mono {H₁ H₂ : Hyperdigraph V} (h : H₁ ≤ H₂) (p : ℕ) :
    H₁.edgesInDegree p ⊆ H₂.edgesInDegree p :=
  fun _ he ↦ h he

end Hyperdigraph

/-- A `(p, q)`-shuffle permutation is a permutation of `Fin (p + q)` that is strictly increasing
on the first `p` indices and strictly increasing on the remaining `q` indices. -/
def IsPQShuffle (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : Prop :=
  Equiv.Perm.IsShuffle (p + q) p σ

/-- Explicit index-wise characterization of a `(p, q)`-shuffle permutation. -/
theorem isPQShuffle_iff {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    IsPQShuffle p q σ ↔
      (∀ i j : Fin (p + q), i < j → (j : ℕ) < p → σ i < σ j) ∧
      (∀ i j : Fin (p + q), p ≤ (i : ℕ) → i < j → σ i < σ j) :=
  Equiv.Perm.isShuffle_iff

/-- The identity permutation is a `(p, q)`-shuffle for all `p, q : ℕ`. -/
@[simp]
theorem isPQShuffle_one (p q : ℕ) : IsPQShuffle p q 1 :=
  Equiv.Perm.isShuffle_one (p + q) p

namespace Hyperdigraph

variable {V : Type*}

/-- A hyperdigraph `H` is a shuffle-hyperdigraph if every directed `n`-hyperedge `(σ, c)` of `H`
has `σ` equal to an `(n + 1, p)`-shuffle for some `p ≤ n + 1`. -/
def IsShuffleHyperdigraph (H : Hyperdigraph V) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃e : DirectedHyperedge V n⦄,
    e ∈ H.edgesInDegree n → ∃ p ≤ n + 1, Equiv.Perm.IsShuffle (n + 1) p e.1

/-- A hyperdigraph `H` is undirected if every directed hyperedge of `H` carries the identity
permutation `1`. -/
def IsUndirected (H : Hyperdigraph V) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃e : DirectedHyperedge V n⦄, e ∈ H.edgesInDegree n → e.1 = 1

/-- Every undirected hyperdigraph is a shuffle-hyperdigraph. -/
theorem IsUndirected.isShuffleHyperdigraph {H : Hyperdigraph V} (h : H.IsUndirected) :
    H.IsShuffleHyperdigraph := by
  intro n e he
  refine ⟨0, Nat.zero_le _, ?_⟩
  rw [h he]
  exact Equiv.Perm.isShuffle_one (n + 1) 0

end Hyperdigraph

end Hyperdigraphs

/-! ### 3. Ambient sequence chain complex and embedded hyperdigraph homology -/

section SequenceHomology

/-- Ambient `p`-chain module $S_p(V; R)$ freely generated by directed `p`-hyperedges. -/
abbrev SeqChain (V : Type*) (R : Type*) [Semiring R] (p : ℕ) :=
  DirectedHyperedge V p →₀ R

/-- The `i`-th face of a directed `(p + 1)`-hyperedge, obtained by deleting the `i`-th vertex in
its sequence representation. -/
def seqFace {V : Type*} [LinearOrder V] (p : ℕ) (i : Fin (p + 2))
    (e : DirectedHyperedge V (p + 1)) : DirectedHyperedge V p :=
  (permCellEquivEmbedding V p).symm
    ((Fin.succAboveEmb i).trans (permCellEquivEmbedding V (p + 1) e))

/-- Sequence embedding of `seqFace p i e`. -/
@[simp, grind =]
theorem permCellEquivEmbedding_seqFace {V : Type*} [LinearOrder V] (p : ℕ) (i : Fin (p + 2))
    (e : DirectedHyperedge V (p + 1)) :
    permCellEquivEmbedding V p (seqFace p i e) =
      (Fin.succAboveEmb i).trans (permCellEquivEmbedding V (p + 1) e) :=
  (permCellEquivEmbedding V p).apply_symm_apply _

/-- Semisimplicial face identity for `seqFace`. -/
theorem seqFace_seqFace {V : Type*} [LinearOrder V] {p : ℕ}
    (e : DirectedHyperedge V (p + 2)) (i : Fin (p + 3)) (j : Fin (p + 2)) :
    seqFace p j (seqFace (p + 1) i e) =
      seqFace p (j.predAbove i) (seqFace (p + 1) (i.succAbove j) e) := by
  apply (permCellEquivEmbedding V p).injective
  ext k
  simp [Fin.succAbove_succAbove_succAbove_predAbove]

/-- The ambient boundary operator $d_p : S_{p+1}(V; R) \to S_p(V; R)$ on directed hyperedges. -/
def seqBoundary (V : Type*) [LinearOrder V] (R : Type*) [Ring R] (p : ℕ) :
    SeqChain V R (p + 1) →ₗ[R] SeqChain V R p :=
  Finsupp.linearCombination R fun e ↦
    ∑ i : Fin (p + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (seqFace p i e) 1

/-- Boundary of a single directed `(p + 1)`-hyperedge with coefficient `a`. -/
@[simp]
theorem seqBoundary_single {V : Type*} [LinearOrder V] (R : Type*) [Ring R] (p : ℕ)
    (e : DirectedHyperedge V (p + 1)) (a : R) :
    seqBoundary V R p (Finsupp.single e a) =
      ∑ i : Fin (p + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (seqFace p i e) a := by
  have hc : ∀ j : ℕ, a * (-1 : R) ^ j = (-1) ^ j * a := fun j ↦
    ((Commute.neg_one_right a).pow_right j).eq
  simp only [seqBoundary, Finsupp.linearCombination_single, Finset.smul_sum, Finsupp.smul_single,
    smul_eq_mul, mul_one, hc]

/-- Nilpotency $d_p \circ d_{p+1} = 0$ of the ambient boundary operator on $S_*(V; R)$. -/
theorem seqBoundary_comp_seqBoundary (V : Type*) [LinearOrder V] (R : Type*) [Ring R] (p : ℕ) :
    (seqBoundary V R p).comp (seqBoundary V R (p + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearMap.zero_apply, seqBoundary_single, map_sum, map_smul, Finset.smul_sum]
  have h := TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ Finsupp.single (seqFace p j (seqFace (p + 1) i e)) (1 : R)) fun i j hij ↦
    congrArg (fun d ↦ Finsupp.single d (1 : R)) <| by
      simpa [Fin.succAbove_castSucc_of_le i j hij, Fin.predAbove_castSucc_of_le j i hij] using
        (seqFace_seqFace e i.castSucc j).symm
  simp_rw [← Int.cast_smul_eq_zsmul R] at h
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.smul_sum] using h

/-- Degree-`p` hyperdigraph chain submodule $F_p(\vec{\mathcal{H}}; R) \le S_p(V; R)$ spanned by
the directed `p`-hyperedges of `H`. -/
def hyperdigraphChainSubmodule {V : Type*} (H : Hyperdigraph V) (R : Type*) [Ring R] (p : ℕ) :
    Submodule R (SeqChain V R p) :=
  AlgebraicTopology.subsetSpan R H.edgesInDegree p

/-- Definitional unfolding of `hyperdigraphChainSubmodule`. -/
theorem hyperdigraphChainSubmodule_def {V : Type*} (H : Hyperdigraph V) (R : Type*) [Ring R]
    (p : ℕ) :
    hyperdigraphChainSubmodule H R p = AlgebraicTopology.subsetSpan R H.edgesInDegree p :=
  rfl

/-- Support characterization for `hyperdigraphChainSubmodule`. -/
@[simp, grind =]
theorem mem_hyperdigraphChainSubmodule_iff {V : Type*} (H : Hyperdigraph V)
    (R : Type*) [Ring R] (p : ℕ) {x : SeqChain V R p} :
    x ∈ hyperdigraphChainSubmodule H R p ↔ ∀ e ∈ x.support, e ∈ H.edgesInDegree p :=
  AlgebraicTopology.mem_subsetSpan_iff R H.edgesInDegree p

/-- Monotonicity of `hyperdigraphChainSubmodule` in `H`. -/
theorem hyperdigraphChainSubmodule_mono {V : Type*} {H₁ H₂ : Hyperdigraph V}
    (h : H₁ ≤ H₂) (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphChainSubmodule H₁ R p ≤ hyperdigraphChainSubmodule H₂ R p :=
  AlgebraicTopology.subsetSpan_mono R (Hyperdigraph.edgesInDegree_mono h p)

/-- Degree-`p` infimum submodule $\Omega_p(\vec{\mathcal{H}}; R)$ of `H`. -/
def hyperdigraphInfSubmodule {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] (p : ℕ) : Submodule R (SeqChain V R p) :=
  AlgebraicTopology.infSubmodule (hyperdigraphChainSubmodule H R) (seqBoundary V R) p

/-- Definitional unfolding of `hyperdigraphInfSubmodule`. -/
theorem hyperdigraphInfSubmodule_def {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphInfSubmodule H R p =
      AlgebraicTopology.infSubmodule (hyperdigraphChainSubmodule H R) (seqBoundary V R) p :=
  rfl

/-- Membership characterization for `hyperdigraphInfSubmodule` in degree `0`. -/
@[simp]
theorem mem_hyperdigraphInfSubmodule_zero {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] {x : SeqChain V R 0} :
    x ∈ hyperdigraphInfSubmodule H R 0 ↔ x ∈ hyperdigraphChainSubmodule H R 0 :=
  Iff.rfl

/-- Membership characterization for `hyperdigraphInfSubmodule` in degree `p + 1`. -/
@[simp]
theorem mem_hyperdigraphInfSubmodule_succ {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] {p : ℕ} {x : SeqChain V R (p + 1)} :
    x ∈ hyperdigraphInfSubmodule H R (p + 1) ↔
      x ∈ hyperdigraphChainSubmodule H R (p + 1) ∧
        seqBoundary V R p x ∈ hyperdigraphChainSubmodule H R p :=
  Iff.rfl

/-- Containment `hyperdigraphInfSubmodule H R p ≤ hyperdigraphChainSubmodule H R p`. -/
theorem hyperdigraphInfSubmodule_le {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphInfSubmodule H R p ≤ hyperdigraphChainSubmodule H R p :=
  AlgebraicTopology.infSubmodule_le _ _ p

/-- Maximality of the hyperdigraph infimum complex: every graded subcomplex contained in
`hyperdigraphChainSubmodule H R` is contained in `hyperdigraphInfSubmodule H R`. -/
theorem le_hyperdigraphInfSubmodule_of_subcomplex {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] (S : ∀ n, Submodule R (SeqChain V R n))
    (hSH : ∀ n, S n ≤ hyperdigraphChainSubmodule H R n)
    (hSd : ∀ n {x}, x ∈ S (n + 1) → seqBoundary V R n x ∈ S n) (p : ℕ) :
    S p ≤ hyperdigraphInfSubmodule H R p :=
  AlgebraicTopology.le_infSubmodule_of_subcomplex _ _ S hSH hSd p

/-- Monotonicity of `hyperdigraphInfSubmodule` in `H`. -/
theorem hyperdigraphInfSubmodule_mono {V : Type*} [LinearOrder V] {H₁ H₂ : Hyperdigraph V}
    (h : H₁ ≤ H₂) (R : Type*) [Ring R] (p : ℕ) :
    hyperdigraphInfSubmodule H₁ R p ≤ hyperdigraphInfSubmodule H₂ R p :=
  AlgebraicTopology.infSubmodule_mono _ (hyperdigraphChainSubmodule_mono h R) p

/-- Categorical infimum chain complex $\Omega_*(\vec{\mathcal{H}}; R)$ of a hyperdigraph `H`. -/
def hyperdigraphInfChainComplex {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] : ChainComplex (ModuleCat R) ℕ :=
  AlgebraicTopology.infChainComplex (hyperdigraphChainSubmodule H R) (seqBoundary V R)
    (seqBoundary_comp_seqBoundary V R)

/-- Concrete degree-`p` embedded hyperdigraph homology module $H_p(\vec{\mathcal{H}}; R)$. -/
abbrev HyperdigraphEmbeddedHomology {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] (p : ℕ) :=
  AlgebraicTopology.InfHomology (hyperdigraphChainSubmodule H R) (seqBoundary V R)
    (seqBoundary_comp_seqBoundary V R) p

/-- Canonical `R`-linear isomorphism between categorical homology of `hyperdigraphInfChainComplex`
and `HyperdigraphEmbeddedHomology`. -/
def hyperdigraphHomologyEquiv {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (R : Type*) [Ring R] (p : ℕ) :
    ((hyperdigraphInfChainComplex H R).homology p : Type _) ≃ₗ[R]
      HyperdigraphEmbeddedHomology H R p :=
  AlgebraicTopology.infChainComplexHomologyEquiv (hyperdigraphChainSubmodule H R) (seqBoundary V R)
    (seqBoundary_comp_seqBoundary V R) p

/-- The `p`-th Betti number $\beta_p(\vec{\mathcal{H}}) = \dim_K H_p(\vec{\mathcal{H}}; K)$. -/
def hyperdigraphBetti {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (K : Type*) [DivisionRing K] (p : ℕ) : ℕ :=
  Module.finrank K (HyperdigraphEmbeddedHomology H K p)

/-- Definitional unfolding of `hyperdigraphBetti`. -/
theorem hyperdigraphBetti_def {V : Type*} [LinearOrder V] (H : Hyperdigraph V)
    (K : Type*) [DivisionRing K] (p : ℕ) :
    hyperdigraphBetti H K p = Module.finrank K (HyperdigraphEmbeddedHomology H K p) :=
  rfl

end SequenceHomology

end Papers.arxiv_2304_00345
