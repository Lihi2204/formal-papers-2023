module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Defrain, Jean-Florent Raymond,
   "Sparse graphs without long induced paths", arXiv:2304.09679,
   https://arxiv.org/abs/2304.09679, DOI: https://doi.org/10.1016/j.jctb.2023.12.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09679.Intervals
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Binary Tree Blow-up and Ribbed Graphs $G_\ell$

This module formalizes the tree blow-up $F_p$, the ribbed graph $G_\ell$, the tree projection
$\pi : V(G_\ell) \to V(B_\ell)$, bag sizes, sources $B_\ell(s)$, and induced subgraphs
$G_\ell(s)$ from Sections 3–5 of Defrain–Raymond (`arXiv:2304.09679`).

## Main declarations

- `Papers.arxiv_2304_09679.BagSlot`, `Papers.arxiv_2304_09679.BlowUpVertex`:
  vertices of the blow-up of `BinNode p` partitioned into 3-vertex root bag and 7-vertex
  non-root bags.
- `Papers.arxiv_2304_09679.blowUpGraph`: blow-up graph $F_p$ of the complete binary tree of
  depth $p$.
- `Papers.arxiv_2304_09679.isRibDirected`, `Papers.arxiv_2304_09679.isRibEdge`,
  `Papers.arxiv_2304_09679.graph`: the ribbed graph $G_\ell$ on `BlowUpVertex (intervalHeight l)`.
- `Papers.arxiv_2304_09679.card_bag_root`, `Papers.arxiv_2304_09679.card_bag_nonroot`,
  `Papers.arxiv_2304_09679.card_blowUpVertex`: bag and vertex-count identities.
- `Papers.arxiv_2304_09679.IsSource`, `Papers.arxiv_2304_09679.IsSourceOfRank`,
  `Papers.arxiv_2304_09679.sourceRank`, `Papers.arxiv_2304_09679.subtreeNodes`,
  `Papers.arxiv_2304_09679.IsInternalInSubtree`, `Papers.arxiv_2304_09679.IsLeafOfSubtree`,
  `Papers.arxiv_2304_09679.subgraphVerts`, `Papers.arxiv_2304_09679.subGraph`,
  `Papers.arxiv_2304_09679.sepSet`: sources, subtrees $B_\ell(s)$, subgraphs $G_\ell(s)$,
  and separator sets $X_s$.

## Source correspondence

- Section 3: `Papers.arxiv_2304_09679.blowUpGraph`,
  `Papers.arxiv_2304_09679.isRibEdge`, `Papers.arxiv_2304_09679.graph`.
- `\label{rem:preimage-partition}`: `Papers.arxiv_2304_09679.card_bag_root`,
  `Papers.arxiv_2304_09679.card_bag_nonroot`, `Papers.arxiv_2304_09679.card_blowUpVertex`.
- Section 5: `Papers.arxiv_2304_09679.IsSource`,
  `Papers.arxiv_2304_09679.sourceRank`, `Papers.arxiv_2304_09679.subtreeNodes`,
  `Papers.arxiv_2304_09679.subGraph`, `Papers.arxiv_2304_09679.sepSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09679

/-! ### 1. Bag Slots and Blow-up Vertices -/

/-- Role of a vertex inside a node's bag in the blow-up of a complete binary tree:
three clique vertices (`clique 0..2`, with top edge `{0, 1}`), two top-predecessors (`tpred`),
and two bottom-predecessors (`bpred`). -/
inductive BagSlot : Type
  | clique : Fin 3 → BagSlot
  | tpred : Bool → BagSlot
  | bpred : Bool → BagSlot
  deriving DecidableEq

/-- Predicate picking out clique slots (`clique i`). -/
def BagSlot.isClique : BagSlot → Bool
  | .clique _ => true
  | _ => false

/-- Predicate picking out the two endpoints of the top edge `{clique 0, clique 1}`. -/
def BagSlot.isTopEdge : BagSlot → Bool
  | .clique 0 => true
  | .clique 1 => true
  | _ => false

/-- Predicate picking out top-predecessor slots (`tpred b`). -/
def BagSlot.isTPred : BagSlot → Bool
  | .tpred _ => true
  | _ => false

/-- Predicate picking out bottom-predecessor slots (`bpred b`). -/
def BagSlot.isBPred : BagSlot → Bool
  | .bpred _ => true
  | _ => false

/-- Predicate picking out predecessor slots (`tpred b` or `bpred b`). -/
def BagSlot.isPred : BagSlot → Bool
  | .tpred _ => true
  | .bpred _ => true
  | _ => false

/-- Evaluation of `BagSlot.isClique` on `clique`. -/
@[simp]
theorem BagSlot.isClique_clique (i : Fin 3) : (BagSlot.clique i).isClique = true := by
  dsimp [BagSlot.isClique]

/-- Evaluation of `BagSlot.isClique` on `tpred`. -/
@[simp]
theorem BagSlot.isClique_tpred (b : Bool) : (BagSlot.tpred b).isClique = false := by
  dsimp [BagSlot.isClique]

/-- Evaluation of `BagSlot.isClique` on `bpred`. -/
@[simp]
theorem BagSlot.isClique_bpred (b : Bool) : (BagSlot.bpred b).isClique = false := by
  dsimp [BagSlot.isClique]

/-- Evaluation of `BagSlot.isTopEdge` on `clique 0`. -/
@[simp]
theorem BagSlot.isTopEdge_clique_zero : (BagSlot.clique 0).isTopEdge = true := by
  decide

/-- Evaluation of `BagSlot.isTopEdge` on `clique 1`. -/
@[simp]
theorem BagSlot.isTopEdge_clique_one : (BagSlot.clique 1).isTopEdge = true := by
  decide

/-- Evaluation of `BagSlot.isTopEdge` on `clique 2`. -/
@[simp]
theorem BagSlot.isTopEdge_clique_two : (BagSlot.clique 2).isTopEdge = false := by
  decide

/-- Evaluation of `BagSlot.isTopEdge` on `tpred`. -/
@[simp]
theorem BagSlot.isTopEdge_tpred (b : Bool) : (BagSlot.tpred b).isTopEdge = false := by
  dsimp [BagSlot.isTopEdge]

/-- Evaluation of `BagSlot.isTopEdge` on `bpred`. -/
@[simp]
theorem BagSlot.isTopEdge_bpred (b : Bool) : (BagSlot.bpred b).isTopEdge = false := by
  dsimp [BagSlot.isTopEdge]

/-- Evaluation of `BagSlot.isTPred` on `clique`. -/
@[simp]
theorem BagSlot.isTPred_clique (i : Fin 3) : (BagSlot.clique i).isTPred = false := by
  dsimp [BagSlot.isTPred]

/-- Evaluation of `BagSlot.isTPred` on `tpred`. -/
@[simp]
theorem BagSlot.isTPred_tpred (b : Bool) : (BagSlot.tpred b).isTPred = true := by
  dsimp [BagSlot.isTPred]

/-- Evaluation of `BagSlot.isTPred` on `bpred`. -/
@[simp]
theorem BagSlot.isTPred_bpred (b : Bool) : (BagSlot.bpred b).isTPred = false := by
  dsimp [BagSlot.isTPred]

/-- Evaluation of `BagSlot.isBPred` on `clique`. -/
@[simp]
theorem BagSlot.isBPred_clique (i : Fin 3) : (BagSlot.clique i).isBPred = false := by
  dsimp [BagSlot.isBPred]

/-- Evaluation of `BagSlot.isBPred` on `tpred`. -/
@[simp]
theorem BagSlot.isBPred_tpred (b : Bool) : (BagSlot.tpred b).isBPred = false := by
  dsimp [BagSlot.isBPred]

/-- Evaluation of `BagSlot.isBPred` on `bpred`. -/
@[simp]
theorem BagSlot.isBPred_bpred (b : Bool) : (BagSlot.bpred b).isBPred = true := by
  dsimp [BagSlot.isBPred]

/-- Evaluation of `BagSlot.isPred` on `clique`. -/
@[simp]
theorem BagSlot.isPred_clique (i : Fin 3) : (BagSlot.clique i).isPred = false := by
  dsimp [BagSlot.isPred]

/-- Evaluation of `BagSlot.isPred` on `tpred`. -/
@[simp]
theorem BagSlot.isPred_tpred (b : Bool) : (BagSlot.tpred b).isPred = true := by
  dsimp [BagSlot.isPred]

/-- Evaluation of `BagSlot.isPred` on `bpred`. -/
@[simp]
theorem BagSlot.isPred_bpred (b : Bool) : (BagSlot.bpred b).isPred = true := by
  dsimp [BagSlot.isPred]

/-- Characterization of `BagSlot.isClique = true`. -/
theorem BagSlot.isClique_eq_true_iff (s : BagSlot) :
    s.isClique = true ↔ ∃ i : Fin 3, s = .clique i := by
  cases s with
  | clique i => exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ rfl⟩
  | tpred _ => simp
  | bpred _ => simp

/-- Characterization of `BagSlot.isTopEdge = true`. -/
theorem BagSlot.isTopEdge_eq_true_iff (s : BagSlot) :
    s.isTopEdge = true ↔ s = .clique 0 ∨ s = .clique 1 := by
  cases s with
  | clique i => fin_cases i <;> decide
  | tpred _ => simp
  | bpred _ => simp

/-- Characterization of `BagSlot.isTPred = true`. -/
theorem BagSlot.isTPred_eq_true_iff (s : BagSlot) :
    s.isTPred = true ↔ ∃ b : Bool, s = .tpred b := by
  cases s with
  | clique _ => simp
  | tpred b => exact ⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ rfl⟩
  | bpred _ => simp

/-- Characterization of `BagSlot.isBPred = true`. -/
theorem BagSlot.isBPred_eq_true_iff (s : BagSlot) :
    s.isBPred = true ↔ ∃ b : Bool, s = .bpred b := by
  cases s with
  | clique _ => simp
  | tpred _ => simp
  | bpred b => exact ⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ rfl⟩

/-- Characterization of `BagSlot.isPred = true`. -/
theorem BagSlot.isPred_eq_true_iff (s : BagSlot) :
    s.isPred = true ↔ s.isTPred = true ∨ s.isBPred = true := by
  cases s <;> simp

/-- Every top-edge slot is a clique slot. -/
theorem BagSlot.isTopEdge_imp_isClique {s : BagSlot} (h : s.isTopEdge = true) :
    s.isClique = true := by
  cases s with
  | clique _ => rfl
  | tpred _ => simp at h
  | bpred _ => simp at h

/-- Every slot is either a clique slot or a predecessor slot. -/
theorem BagSlot.isClique_or_isPred (s : BagSlot) :
    s.isClique = true ∨ s.isPred = true := by
  cases s <;> simp

/-- Equivalence between `BagSlot` and `Fin 3 ⊕ Bool ⊕ Bool`. -/
def bagSlotEquiv : BagSlot ≃ Fin 3 ⊕ Bool ⊕ Bool where
  toFun
    | .clique i => .inl i
    | .tpred b => .inr (.inl b)
    | .bpred b => .inr (.inr b)
  invFun
    | .inl i => .clique i
    | .inr (.inl b) => .tpred b
    | .inr (.inr b) => .bpred b
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with i | b | b <;> rfl

/-- `Fintype` instance on `BagSlot`. -/
instance instFintypeBagSlot : Fintype BagSlot :=
  Fintype.ofEquiv _ bagSlotEquiv.symm

/-- A full bag has cardinality `7`. -/
theorem card_bagSlot : Fintype.card BagSlot = 7 := by
  rw [Fintype.card_congr bagSlotEquiv]
  simp

/-- Vertex of the blow-up graph of `BinNode p`: a pair `(node, slot)` where the root node
only carries clique slots (no predecessor vertices). -/
@[ext]
structure BlowUpVertex (p : ℕ) : Type where
  /-- Tree node $\pi(v)$ in `BinNode p`. -/
  node : BinNode p
  /-- Slot of `v` within the bag of `node`. -/
  slot : BagSlot
  /-- Root bags have no `pred` vertices. -/
  root_clique : node.isRoot = true → slot.isClique = true
  deriving DecidableEq

/-- Depth of a vertex `v : BlowUpVertex p`, equal to `v.node.depth`. -/
def BlowUpVertex.depth {p : ℕ} (v : BlowUpVertex p) : ℕ :=
  v.node.depth

/-- Definitional expansion of `BlowUpVertex.depth`. -/
theorem BlowUpVertex.depth_def {p : ℕ} (v : BlowUpVertex p) :
    v.depth = v.node.depth := by
  dsimp [BlowUpVertex.depth]

/-- Bounds `1 ≤ v.depth ≤ p` for every `v : BlowUpVertex p`. -/
theorem BlowUpVertex.depth_bounds {p : ℕ} (v : BlowUpVertex p) :
    1 ≤ v.depth ∧ v.depth ≤ p :=
  v.node.depth_bounds

/-- Nonemptiness of `BlowUpVertex p` when `1 ≤ p`. -/
theorem blowUpVertex_nonempty {p : ℕ} (hp : 1 ≤ p) : Nonempty (BlowUpVertex p) :=
  ⟨⟨BinNode.root hp, .clique 0, fun _ ↦ rfl⟩⟩

/-- Sigma-type equivalence for `BlowUpVertex p` decomposing by `node : BinNode p`. -/
def blowUpSigmaEquiv (p : ℕ) :
    BlowUpVertex p ≃ Σ s : BinNode p, { b : BagSlot // s.isRoot = true → b.isClique = true } where
  toFun v := ⟨v.node, ⟨v.slot, v.root_clique⟩⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `BlowUpVertex p`. -/
instance instFintypeBlowUpVertex (p : ℕ) : Fintype (BlowUpVertex p) :=
  Fintype.ofEquiv _ (blowUpSigmaEquiv p).symm

/-- Equivalence between a root bag `{v : BlowUpVertex p // v.node = s}` and `Fin 3`. -/
def rootBagEquiv {p : ℕ} (s : BinNode p) (hs : s.isRoot = true) :
    { v : BlowUpVertex p // v.node = s } ≃ Fin 3 where
  toFun v :=
    match h : v.1.slot with
    | .clique i => i
    | .tpred _ => False.elim (by
        have hc := v.1.root_clique (by rw [v.2]; exact hs)
        rw [h, BagSlot.isClique_tpred] at hc
        cases hc)
    | .bpred _ => False.elim (by
        have hc := v.1.root_clique (by rw [v.2]; exact hs)
        rw [h, BagSlot.isClique_bpred] at hc
        cases hc)
  invFun i := ⟨⟨s, .clique i, fun _ ↦ rfl⟩, rfl⟩
  left_inv v := by
    rcases v with ⟨⟨node, slot, hrc⟩, hns⟩
    subst hns
    cases slot with
    | clique i => rfl
    | tpred _ =>
      have hc := hrc hs
      simp at hc
    | bpred _ =>
      have hc := hrc hs
      simp at hc
  right_inv _ := rfl

/-- Equivalence between a non-root bag `{v : BlowUpVertex p // v.node = s}` and `BagSlot`. -/
def nonrootBagEquiv {p : ℕ} (s : BinNode p) (hs : s.isRoot = false) :
    { v : BlowUpVertex p // v.node = s } ≃ BagSlot where
  toFun v := v.1.slot
  invFun b := ⟨⟨s, b, fun h ↦ by simp [hs] at h⟩, rfl⟩
  left_inv v := by
    apply Subtype.ext
    exact BlowUpVertex.ext v.2.symm rfl
  right_inv _ := rfl

/-- The bag of the root node has cardinality `3` (`rem:preimage-partition`). -/
theorem card_bag_root {p : ℕ} {s : BinNode p} (hs : s.isRoot = true) :
    (Finset.univ.filter (fun v : BlowUpVertex p ↦ v.node = s)).card = 3 := by
  have hcard : (Finset.univ.filter (fun v : BlowUpVertex p ↦ v.node = s)).card =
      Fintype.card { v : BlowUpVertex p // v.node = s } := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr (rootBagEquiv s hs), Fintype.card_fin]

/-- The bag of any non-root node has cardinality `7` (`rem:preimage-partition`). -/
theorem card_bag_nonroot {p : ℕ} {s : BinNode p} (hs : s.isRoot = false) :
    (Finset.univ.filter (fun v : BlowUpVertex p ↦ v.node = s)).card = 7 := by
  have hcard : (Finset.univ.filter (fun v : BlowUpVertex p ↦ v.node = s)).card =
      Fintype.card { v : BlowUpVertex p // v.node = s } := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr (nonrootBagEquiv s hs), card_bagSlot]

/-- Every node's bag has cardinality at most `7` (`rem:preimage-partition`). -/
theorem card_bag_le {p : ℕ} (s : BinNode p) :
    (Finset.univ.filter (fun v : BlowUpVertex p ↦ v.node = s)).card ≤ 7 := by
  cases hs : s.isRoot
  · exact (card_bag_nonroot hs).le
  · exact (card_bag_root hs).le.trans (by omega)

/-- Total vertex count of `BlowUpVertex p` for `p ≥ 1`:
`|V(F_p)| = 7 * |B_p| - 4 = 7 * 2^p - 11` (`rem:preimage-partition`). -/
theorem card_blowUpVertex {p : ℕ} (hp : 1 ≤ p) :
    Fintype.card (BlowUpVertex p) = 7 * Fintype.card (BinNode p) - 4 := by
  have hsig : Fintype.card (BlowUpVertex p) =
      ∑ s : BinNode p, Fintype.card { b : BagSlot // s.isRoot = true → b.isClique = true } := by
    rw [Fintype.card_congr (blowUpSigmaEquiv p), Fintype.card_sigma]
  let f : BinNode p → ℕ := fun s ↦
    Fintype.card { b : BagSlot // s.isRoot = true → b.isClique = true }
  have hroot_bits : (BinNode.root hp).bits = [] :=
    (BinNode.depth_eq_one_iff (BinNode.root hp)).mp (BinNode.depth_root hp)
  have hfiber : ∀ s : BinNode p,
      f s + (if s = BinNode.root hp then 4 else 0) = 7 := by
    intro s
    by_cases hs : s = BinNode.root hp
    · subst hs
      have hroot : (BinNode.root hp).isRoot = true :=
        (BinNode.isRoot_eq_true _).mpr hroot_bits
      have hsub : { b : BagSlot // (BinNode.root hp).isRoot = true → b.isClique = true } ≃
          Fin 3 :=
        { toFun := fun ⟨b, hb⟩ ↦
            match b with
            | .clique i => i
            | .tpred _ => False.elim (by simpa using hb hroot)
            | .bpred _ => False.elim (by simpa using hb hroot)
          invFun := fun i ↦ ⟨.clique i, fun _ ↦ rfl⟩
          left_inv := fun ⟨b, hb⟩ ↦ by
            cases b with
            | clique i => rfl
            | tpred _ => exact False.elim (by simpa using hb hroot)
            | bpred _ => exact False.elim (by simpa using hb hroot)
          right_inv := fun _ ↦ rfl }
      have hf3 : f (BinNode.root hp) = 3 := by
        dsimp [f]
        rw [Fintype.card_congr hsub, Fintype.card_fin]
      simp [hf3]
    · have hfalse : s.isRoot = false := by
        cases h : s.isRoot
        · rfl
        · exact False.elim (hs (BinNode.ext (((BinNode.isRoot_eq_true s).mp h).trans
            hroot_bits.symm)))
      have hsub : { b : BagSlot // s.isRoot = true → b.isClique = true } ≃ BagSlot :=
        { toFun := Subtype.val
          invFun := fun b ↦ ⟨b, fun h ↦ by simp [hfalse] at h⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hf7 : f s = 7 := by
        dsimp [f]
        rw [Fintype.card_congr hsub, card_bagSlot]
      simp [hs, hf7]
  have hsum : (∑ s : BinNode p, f s) + (∑ s : BinNode p, if s = BinNode.root hp then 4 else 0) =
      ∑ _s : BinNode p, 7 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ hfiber s
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm] at hsum
  change Fintype.card (BlowUpVertex p) = ∑ s : BinNode p, f s at hsig
  omega

/-! ### 2. Blow-up Graph $F_p$ and Ribbed Graph $G_\ell$ -/

/-- Adjacency inside a single node's bag: the 3-vertex clique `K^s`, `tpred b - bpred b`,
and `bpred false - clique 0`, `bpred true - clique 1`. -/
def BagSlot.sameBagAdj : BagSlot → BagSlot → Bool
  | .clique i, .clique j => i != j
  | .tpred b₁, .bpred b₂ => b₁ == b₂
  | .bpred b₁, .tpred b₂ => b₁ == b₂
  | .bpred false, .clique 0 => true
  | .clique 0, .bpred false => true
  | .bpred true, .clique 1 => true
  | .clique 1, .bpred true => true
  | _, _ => false

/-- Symmetry of `BagSlot.sameBagAdj`. -/
theorem BagSlot.sameBagAdj_symm (s₁ s₂ : BagSlot) :
    s₁.sameBagAdj s₂ = s₂.sameBagAdj s₁ := by
  cases s₁ with
  | clique i =>
    cases s₂ with
    | clique j => fin_cases i <;> fin_cases j <;> decide
    | tpred b => rfl
    | bpred b => fin_cases i <;> cases b <;> rfl
  | tpred b₁ =>
    cases s₂ with
    | clique i => fin_cases i <;> rfl
    | tpred b₂ => rfl
    | bpred b₂ => cases b₁ <;> cases b₂ <;> rfl
  | bpred b₁ =>
    cases s₂ with
    | clique i => fin_cases i <;> cases b₁ <;> rfl
    | tpred b₂ => cases b₁ <;> cases b₂ <;> rfl
    | bpred b₂ => rfl

/-- Irreflexivity of `BagSlot.sameBagAdj`. -/
@[simp]
theorem BagSlot.sameBagAdj_self (s : BagSlot) : s.sameBagAdj s = false := by
  cases s with
  | clique i => fin_cases i <;> decide
  | tpred _ => rfl
  | bpred _ => rfl

/-- Evaluation of `BagSlot.sameBagAdj` on two `clique` slots. -/
@[simp]
theorem BagSlot.sameBagAdj_clique (i j : Fin 3) :
    (BagSlot.clique i).sameBagAdj (.clique j) = (i != j) := by
  dsimp [BagSlot.sameBagAdj]

/-- Evaluation of `BagSlot.sameBagAdj` on two `tpred` slots. -/
@[simp]
theorem BagSlot.sameBagAdj_tpred_tpred (b₁ b₂ : Bool) :
    (BagSlot.tpred b₁).sameBagAdj (.tpred b₂) = false := by
  dsimp [BagSlot.sameBagAdj]

/-- Evaluation of `BagSlot.sameBagAdj` on two `bpred` slots. -/
@[simp]
theorem BagSlot.sameBagAdj_bpred_bpred (b₁ b₂ : Bool) :
    (BagSlot.bpred b₁).sameBagAdj (.bpred b₂) = false := by
  dsimp [BagSlot.sameBagAdj]

/-- Evaluation of `BagSlot.sameBagAdj` on `tpred` and `bpred`. -/
@[simp]
theorem BagSlot.sameBagAdj_tpred_bpred (b₁ b₂ : Bool) :
    (BagSlot.tpred b₁).sameBagAdj (.bpred b₂) = (b₁ == b₂) := by
  dsimp [BagSlot.sameBagAdj]

/-- Evaluation of `BagSlot.sameBagAdj` on `bpred` and `tpred`. -/
@[simp]
theorem BagSlot.sameBagAdj_bpred_tpred (b₁ b₂ : Bool) :
    (BagSlot.bpred b₁).sameBagAdj (.tpred b₂) = (b₁ == b₂) := by
  dsimp [BagSlot.sameBagAdj]

/-- Evaluation of `BagSlot.sameBagAdj` on `tpred` and `clique`. -/
@[simp]
theorem BagSlot.sameBagAdj_tpred_clique (b : Bool) (i : Fin 3) :
    (BagSlot.tpred b).sameBagAdj (.clique i) = false := by
  fin_cases i <;> rfl

/-- Evaluation of `BagSlot.sameBagAdj` on `clique` and `tpred`. -/
@[simp]
theorem BagSlot.sameBagAdj_clique_tpred (i : Fin 3) (b : Bool) :
    (BagSlot.clique i).sameBagAdj (.tpred b) = false := by
  fin_cases i <;> rfl

/-- Evaluation of `BagSlot.sameBagAdj` on `bpred` and `clique`. -/
@[simp]
theorem BagSlot.sameBagAdj_bpred_clique (b : Bool) (i : Fin 3) :
    (BagSlot.bpred b).sameBagAdj (.clique i) =
      ((!b && decide (i = 0)) || (b && decide (i = 1))) := by
  cases b <;> fin_cases i <;> decide

/-- Evaluation of `BagSlot.sameBagAdj` on `clique` and `bpred`. -/
@[simp]
theorem BagSlot.sameBagAdj_clique_bpred (i : Fin 3) (b : Bool) :
    (BagSlot.clique i).sameBagAdj (.bpred b) =
      ((!b && decide (i = 0)) || (b && decide (i = 1))) := by
  cases b <;> fin_cases i <;> decide

/-- Characterization of `BagSlot.sameBagAdj s₁ s₂ = true`. -/
theorem BagSlot.sameBagAdj_eq_true_iff (s₁ s₂ : BagSlot) :
    s₁.sameBagAdj s₂ = true ↔
      (∃ i j : Fin 3, s₁ = .clique i ∧ s₂ = .clique j ∧ i ≠ j) ∨
      (∃ b : Bool, (s₁ = .tpred b ∧ s₂ = .bpred b) ∨ (s₁ = .bpred b ∧ s₂ = .tpred b)) ∨
      (s₁ = .bpred false ∧ s₂ = .clique 0) ∨ (s₁ = .clique 0 ∧ s₂ = .bpred false) ∨
      (s₁ = .bpred true ∧ s₂ = .clique 1) ∨ (s₁ = .clique 1 ∧ s₂ = .bpred true) := by
  cases s₁ with
  | clique i =>
    fin_cases i <;> cases s₂ with
    | clique j => fin_cases j <;> simp [BagSlot.sameBagAdj]
    | tpred b => simp
    | bpred b => cases b <;> simp
  | tpred b =>
    cases s₂ with
    | clique i => simp
    | tpred b' => simp
    | bpred b' =>
      cases b <;> cases b' <;> simp
  | bpred b =>
    cases s₂ with
    | clique i => cases b <;> fin_cases i <;> simp
    | tpred b' =>
      cases b <;> cases b' <;> simp
    | bpred b' => simp

/-- Adjacency between a parent node's clique vertex and a child `c`'s `tpred` vertex:
for `c = false` (`{0, 2}`): `clique 0 - tpred false`, `clique 2 - tpred true`;
for `c = true` (`{2, 1}`): `clique 2 - tpred false`, `clique 1 - tpred true`. -/
def BagSlot.treeDownAdj (c : Bool) : BagSlot → BagSlot → Bool
  | .clique 0, .tpred false => !c
  | .clique 2, .tpred true => !c
  | .clique 2, .tpred false => c
  | .clique 1, .tpred true => c
  | _, _ => false

/-- `BagSlot.treeDownAdj` vanishes when the first argument is `tpred`. -/
@[simp]
theorem BagSlot.treeDownAdj_tpred_left (c b : Bool) (s₂ : BagSlot) :
    (BagSlot.tpred b).treeDownAdj c s₂ = false := by
  cases c <;> cases b <;> cases s₂ <;> rfl

/-- `BagSlot.treeDownAdj` vanishes when the first argument is `bpred`. -/
@[simp]
theorem BagSlot.treeDownAdj_bpred_left (c b : Bool) (s₂ : BagSlot) :
    (BagSlot.bpred b).treeDownAdj c s₂ = false := by
  cases c <;> cases b <;> cases s₂ <;> rfl

/-- `BagSlot.treeDownAdj` vanishes when the second argument is `clique`. -/
@[simp]
theorem BagSlot.treeDownAdj_clique_right (c : Bool) (s₁ : BagSlot) (j : Fin 3) :
    s₁.treeDownAdj c (.clique j) = false := by
  cases c <;> cases s₁ with
  | clique i => fin_cases i <;> fin_cases j <;> rfl
  | tpred _ => fin_cases j <;> rfl
  | bpred _ => fin_cases j <;> rfl

/-- `BagSlot.treeDownAdj` vanishes when the second argument is `bpred`. -/
@[simp]
theorem BagSlot.treeDownAdj_bpred_right (c : Bool) (s₁ : BagSlot) (b : Bool) :
    s₁.treeDownAdj c (.bpred b) = false := by
  cases c <;> cases s₁ with
  | clique i => fin_cases i <;> cases b <;> rfl
  | tpred _ => cases b <;> rfl
  | bpred _ => cases b <;> rfl

/-- Evaluation of `BagSlot.treeDownAdj` on `clique i` and `tpred b`. -/
@[simp]
theorem BagSlot.treeDownAdj_clique_tpred (c : Bool) (i : Fin 3) (b : Bool) :
    (BagSlot.clique i).treeDownAdj c (.tpred b) =
      ((!c && ((decide (i = 0) && !b) || (decide (i = 2) && b))) ||
        (c && ((decide (i = 2) && !b) || (decide (i = 1) && b)))) := by
  cases c <;> fin_cases i <;> cases b <;> decide

/-- Characterization of `BagSlot.treeDownAdj c s₁ s₂ = true`. -/
theorem BagSlot.treeDownAdj_eq_true_iff (c : Bool) (s₁ s₂ : BagSlot) :
    s₁.treeDownAdj c s₂ = true ↔
      (c = false ∧ ((s₁ = .clique 0 ∧ s₂ = .tpred false) ∨
        (s₁ = .clique 2 ∧ s₂ = .tpred true))) ∨
      (c = true ∧ ((s₁ = .clique 2 ∧ s₂ = .tpred false) ∨
        (s₁ = .clique 1 ∧ s₂ = .tpred true))) := by
  cases c <;> cases s₁ with
  | clique i =>
    fin_cases i <;> cases s₂ with
    | clique j => simp
    | tpred b => cases b <;> simp
    | bpred b => simp
  | tpred b => simp
  | bpred b => simp

/-- Adjacency relation of the blow-up `F_p`. -/
def blowUpAdj {p : ℕ} (u v : BlowUpVertex p) : Prop :=
  (u.node = v.node ∧ u.slot.sameBagAdj v.slot = true) ∨
  (∃ c : Bool, v.node.bits = c :: u.node.bits ∧ u.slot.treeDownAdj c v.slot = true) ∨
  (∃ c : Bool, u.node.bits = c :: v.node.bits ∧ v.slot.treeDownAdj c u.slot = true)

/-- Blow-up graph $F_p$ of the complete binary tree of depth $p$. -/
def blowUpGraph (p : ℕ) : SimpleGraph (BlowUpVertex p) where
  Adj := blowUpAdj
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hnode, hsame⟩ | ⟨c, hbits, hdown⟩ | ⟨c, hbits, hdown⟩
    · exact .inl ⟨hnode.symm, by rw [BagSlot.sameBagAdj_symm]; exact hsame⟩
    · exact .inr (.inr ⟨c, hbits, hdown⟩)
    · exact .inr (.inl ⟨c, hbits, hdown⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hsame⟩ | ⟨c, hbits, _⟩ | ⟨c, hbits, _⟩
    · simp at hsame
    · exact absurd (congrArg List.length hbits) (by simp)
    · exact absurd (congrArg List.length hbits) (by simp)⟩

/-- Definitional characterization of `(blowUpGraph p).Adj`. -/
theorem blowUpGraph_adj {p : ℕ} (u v : BlowUpVertex p) :
    (blowUpGraph p).Adj u v ↔
      (u.node = v.node ∧ u.slot.sameBagAdj v.slot = true) ∨
      (∃ c : Bool, v.node.bits = c :: u.node.bits ∧ u.slot.treeDownAdj c v.slot = true) ∨
      (∃ c : Bool, u.node.bits = c :: v.node.bits ∧ v.slot.treeDownAdj c u.slot = true) :=
  Iff.rfl

/-- Decidability of `(blowUpGraph p).Adj`. -/
instance instDecidableRelBlowUpGraphAdj (p : ℕ) : DecidableRel (blowUpGraph p).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u.node = v.node ∧ u.slot.sameBagAdj v.slot = true) ∨
    (∃ c : Bool, v.node.bits = c :: u.node.bits ∧ u.slot.treeDownAdj c v.slot = true) ∨
    (∃ c : Bool, u.node.bits = c :: v.node.bits ∧ v.slot.treeDownAdj c u.slot = true)))

/-- Directed rib predicate: `u` lies on the top edge `{0, 1}` of `K^{u.node}`,
`v` lies in `pred(v.node)`, `u.node ≺ v.node`, and `(u.depth, v.depth) ∈ 𝒩_l`. -/
def isRibDirected (l : ℕ) (u v : BlowUpVertex (intervalHeight l)) : Prop :=
  u.node.Anc v.node ∧ u.node ≠ v.node ∧ (u.depth, v.depth) ∈ nestedIntervals l ∧
    ((u.slot = .clique 0 ∧ v.slot.isTPred = true) ∨
      (u.slot = .clique 1 ∧ v.slot.isBPred = true))

/-- Definitional expansion of `isRibDirected`. -/
theorem isRibDirected_def (l : ℕ) (u v : BlowUpVertex (intervalHeight l)) :
    isRibDirected l u v =
      (u.node.Anc v.node ∧ u.node ≠ v.node ∧ (u.depth, v.depth) ∈ nestedIntervals l ∧
        ((u.slot = .clique 0 ∧ v.slot.isTPred = true) ∨
          (u.slot = .clique 1 ∧ v.slot.isBPred = true))) := by
  dsimp [isRibDirected]

/-- Decidability of `isRibDirected`. -/
instance instDecidableRelIsRibDirected (l : ℕ) : DecidableRel (isRibDirected l) :=
  fun u v ↦ inferInstanceAs (Decidable (
    u.node.Anc v.node ∧ u.node ≠ v.node ∧ (u.depth, v.depth) ∈ nestedIntervals l ∧
      ((u.slot = .clique 0 ∧ v.slot.isTPred = true) ∨
        (u.slot = .clique 1 ∧ v.slot.isBPred = true))))

/-- Undirected rib predicate in $G_\ell$. -/
def isRibEdge (l : ℕ) (u v : BlowUpVertex (intervalHeight l)) : Prop :=
  isRibDirected l u v ∨ isRibDirected l v u

/-- Definitional expansion of `isRibEdge`. -/
theorem isRibEdge_def (l : ℕ) (u v : BlowUpVertex (intervalHeight l)) :
    isRibEdge l u v = (isRibDirected l u v ∨ isRibDirected l v u) := by
  dsimp [isRibEdge]

/-- Symmetry of `isRibEdge`. -/
theorem isRibEdge_symm {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibEdge l u v) : isRibEdge l v u :=
  h.symm

/-- Decidability of `isRibEdge`. -/
instance instDecidableRelIsRibEdge (l : ℕ) : DecidableRel (isRibEdge l) :=
  fun u v ↦ inferInstanceAs (Decidable (isRibDirected l u v ∨ isRibDirected l v u))

/-- A directed rib jumps strictly downward by at least `2` levels of depth. -/
theorem isRibDirected_depth_le {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (h : isRibDirected l u v) : u.depth + 2 ≤ v.depth :=
  (nestedIntervals_bounds h.2.2.1).2.1

/-- The ribbed graph $G_\ell$ obtained from $H_\ell = F_{h(\ell)}$ by adding all ribs. -/
def graph (l : ℕ) : SimpleGraph (BlowUpVertex (intervalHeight l)) where
  Adj u v := (blowUpGraph (intervalHeight l)).Adj u v ∨ isRibEdge l u v
  symm := ⟨fun _ _ h ↦ h.imp (fun h' ↦ h'.symm) (fun h' ↦ h'.symm)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with hb | (hr | hr)
    · exact (blowUpGraph (intervalHeight l)).loopless.irrefl u hb
    · exact hr.2.1 rfl
    · exact hr.2.1 rfl⟩

/-- Adjacency characterization of `graph l`. -/
@[simp]
theorem graph_adj {l : ℕ} (u v : BlowUpVertex (intervalHeight l)) :
    (graph l).Adj u v ↔ (blowUpGraph (intervalHeight l)).Adj u v ∨ isRibEdge l u v :=
  Iff.rfl

/-- Decidability of `(graph l).Adj`. -/
instance instDecidableRelGraphAdj (l : ℕ) : DecidableRel (graph l).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((blowUpGraph (intervalHeight l)).Adj u v ∨ isRibEdge l u v))

/-- The blow-up $H_\ell = F_{h(\ell)}$ is a spanning subgraph of $G_\ell$. -/
theorem blowUpGraph_le_graph (l : ℕ) :
    blowUpGraph (intervalHeight l) ≤ graph l :=
  fun _ _ h ↦ Or.inl h

/-- Clique-edge predicate inside a bag. -/
def isCliqueEdge {p : ℕ} (u v : BlowUpVertex p) : Prop :=
  u.node = v.node ∧ u.slot.isClique = true ∧ v.slot.isClique = true ∧ u ≠ v

/-- Definitional expansion of `isCliqueEdge`. -/
theorem isCliqueEdge_def {p : ℕ} (u v : BlowUpVertex p) :
    isCliqueEdge u v = (u.node = v.node ∧ u.slot.isClique = true ∧
      v.slot.isClique = true ∧ u ≠ v) := by
  dsimp [isCliqueEdge]

/-- Tree-edge predicate: edge of $F_p$ that is not a clique edge. -/
def isTreeEdge {p : ℕ} (u v : BlowUpVertex p) : Prop :=
  (blowUpGraph p).Adj u v ∧ ¬ isCliqueEdge u v

/-- Definitional expansion of `isTreeEdge`. -/
theorem isTreeEdge_def {p : ℕ} (u v : BlowUpVertex p) :
    isTreeEdge u v = ((blowUpGraph p).Adj u v ∧ ¬ isCliqueEdge u v) := by
  dsimp [isTreeEdge]

/-- No rib edge can also be a blow-up edge (`main.tex:304` footnote). -/
theorem not_blowUpGraph_adj_of_isRibEdge {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hr : isRibEdge l u v) : ¬ (blowUpGraph (intervalHeight l)).Adj u v := by
  intro hb
  have hdiff : u.depth + 2 ≤ v.depth ∨ v.depth + 2 ≤ u.depth :=
    hr.elim (fun h ↦ Or.inl (isRibDirected_depth_le h))
      (fun h ↦ Or.inr (isRibDirected_depth_le h))
  rw [blowUpGraph_adj] at hb
  rcases hb with ⟨hnode, _⟩ | ⟨c, hbits, _⟩ | ⟨c, hbits, _⟩
  · have hdeq : u.depth = v.depth := by simp [BlowUpVertex.depth_def, hnode]
    omega
  · have hlen := congrArg List.length hbits
    rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, BinNode.depth_def, BinNode.depth_def]
      at hdiff
    simp at hlen
    omega
  · have hlen := congrArg List.length hbits
    rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, BinNode.depth_def, BinNode.depth_def]
      at hdiff
    simp at hlen
    omega

/-- Any two adjacent vertices in `blowUpGraph p` map to `Anc`-comparable nodes. -/
theorem anc_comparable_of_blowUpGraph_adj {p : ℕ} {u v : BlowUpVertex p}
    (hadj : (blowUpGraph p).Adj u v) :
    u.node.Anc v.node ∨ v.node.Anc u.node := by
  rw [blowUpGraph_adj] at hadj
  rcases hadj with ⟨hnode, _⟩ | ⟨c, hbits, _⟩ | ⟨c, hbits, _⟩
  · exact Or.inl (hnode ▸ BinNode.anc_refl _)
  · exact Or.inl (by rw [BinNode.anc_def]; exact ⟨[c], by simp [hbits]⟩)
  · exact Or.inr (by rw [BinNode.anc_def]; exact ⟨[c], by simp [hbits]⟩)

/-- Any two adjacent vertices in `graph l` map to `Anc`-comparable nodes. -/
theorem anc_comparable_of_graph_adj {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hadj : (graph l).Adj u v) :
    u.node.Anc v.node ∨ v.node.Anc u.node := by
  rw [graph_adj] at hadj
  rcases hadj with hb | (hr | hr)
  · exact anc_comparable_of_blowUpGraph_adj hb
  · exact Or.inl hr.1
  · exact Or.inr hr.1

/-- Adjacent vertices in `graph l` at the same depth lie in the same bag. -/
theorem node_eq_of_graph_adj_of_depth_eq {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hadj : (graph l).Adj u v) (hdep : u.depth = v.depth) : u.node = v.node := by
  rcases anc_comparable_of_graph_adj hadj with h | h
  · by_contra hne
    have hlt := BinNode.depth_lt_of_anc_ne h hne
    rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def] at hdep
    omega
  · by_contra hne
    have hlt := BinNode.depth_lt_of_anc_ne h (Ne.symm hne)
    rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def] at hdep
    omega

/-- Characterization of an edge `(blowUpGraph p).Adj u v` with `u.depth < v.depth`:
`v.node` is a child of `u.node`, `v.depth = u.depth + 1`, `u.slot.isClique = true`,
and `v.slot.isTPred = true`. -/
theorem blowUpGraph_adj_of_depth_lt {p : ℕ} {u v : BlowUpVertex p}
    (hadj : (blowUpGraph p).Adj u v) (hlt : u.depth < v.depth) :
    (∃ c : Bool, v.node.bits = c :: u.node.bits ∧ u.slot.treeDownAdj c v.slot = true) ∧
      v.depth = u.depth + 1 ∧ u.slot.isClique = true ∧ v.slot.isTPred = true := by
  rw [blowUpGraph_adj] at hadj
  rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def] at hlt ⊢
  rcases hadj with ⟨hnode, _⟩ | ⟨c, hbits, hdown⟩ | ⟨c, hbits, _⟩
  · simp [hnode] at hlt
  · refine ⟨⟨c, hbits, hdown⟩, ?_, ?_, ?_⟩
    · rw [BinNode.depth_def, BinNode.depth_def, hbits, List.length_cons]
    · cases hu : u.slot with
      | clique _ => rfl
      | tpred _ =>
        cases hv : v.slot <;> rw [hu, hv] at hdown <;> simp [BagSlot.treeDownAdj] at hdown
      | bpred _ =>
        cases hv : v.slot <;> rw [hu, hv] at hdown <;> simp [BagSlot.treeDownAdj] at hdown
    · cases hv : v.slot with
      | tpred _ => rfl
      | clique _ =>
        cases hu : u.slot <;> rw [hu, hv] at hdown <;> simp [BagSlot.treeDownAdj] at hdown
      | bpred _ =>
        cases hu : u.slot <;> rw [hu, hv] at hdown <;> simp [BagSlot.treeDownAdj] at hdown
  · have hlen := congrArg List.length hbits
    rw [BinNode.depth_def, BinNode.depth_def] at hlt
    simp at hlen
    omega

/-- Characterization of an edge `(graph l).Adj u v` with `u.depth < v.depth`
(`rem:depth-decreasing`): either it is a downward tree edge from a clique vertex to a child's
`tpred`, or it is a directed rib `isRibDirected l u v`. -/
theorem graph_adj_of_depth_lt {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hadj : (graph l).Adj u v) (hlt : u.depth < v.depth) :
    ((blowUpGraph (intervalHeight l)).Adj u v ∧
        (∃ c : Bool, v.node.bits = c :: u.node.bits ∧ u.slot.treeDownAdj c v.slot = true) ∧
        v.depth = u.depth + 1 ∧ u.slot.isClique = true ∧ v.slot.isTPred = true) ∨
      isRibDirected l u v := by
  rw [graph_adj] at hadj
  rcases hadj with hb | (hr | hr)
  · exact Or.inl ⟨hb, blowUpGraph_adj_of_depth_lt hb hlt⟩
  · exact Or.inr hr
  · have hle := isRibDirected_depth_le hr
    omega

/-! ### 3. Sources, Subtrees $B_\ell(s)$, Subgraphs $G_\ell(s)$, and Separators $X_s$ -/

/-- A node `s` of $B_\ell$ is a *source* if `s.depth` is the left endpoint of some interval in
$\mathcal{N}_\ell$. -/
def IsSource (l : ℕ) (s : BinNode (intervalHeight l)) : Prop :=
  ∃ j : ℕ, (s.depth, j) ∈ nestedIntervals l

/-- `s` is a source of rank `a` in $B_\ell$. -/
def IsSourceOfRank (l : ℕ) (s : BinNode (intervalHeight l)) (a : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ l ∧ (s.depth, s.depth + intervalHeight a - 1) ∈ nestedIntervals l

/-- Definitional expansion of `IsSource`. -/
theorem isSource_def (l : ℕ) (s : BinNode (intervalHeight l)) :
    IsSource l s = ∃ j : ℕ, (s.depth, j) ∈ nestedIntervals l := by
  dsimp [IsSource]

/-- Definitional expansion of `IsSourceOfRank`. -/
theorem isSourceOfRank_def (l : ℕ) (s : BinNode (intervalHeight l)) (a : ℕ) :
    IsSourceOfRank l s a =
      (1 ≤ a ∧ a ≤ l ∧ (s.depth, s.depth + intervalHeight a - 1) ∈ nestedIntervals l) := by
  dsimp [IsSourceOfRank]

/-- Decidability of `IsSource`. -/
instance instDecidablePredIsSource (l : ℕ) : DecidablePred (IsSource l) :=
  fun s ↦ decidable_of_iff (∃ p ∈ nestedIntervals l, p.1 = s.depth) (by
    rw [isSource_def]
    exact ⟨fun ⟨p, hp, h1⟩ ↦ ⟨p.2, by rw [← h1]; exact hp⟩,
      fun ⟨j, hj⟩ ↦ ⟨(s.depth, j), hj, rfl⟩⟩)

/-- Every source has a rank `a ∈ {1, ..., l}`. -/
theorem isSource_iff_exists_isSourceOfRank {l : ℕ} {s : BinNode (intervalHeight l)} :
    IsSource l s ↔ ∃ a, IsSourceOfRank l s a := by
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨a, _, _, hj⟩ ↦ ⟨_, hj⟩⟩
  obtain ⟨a, ha1, hal, hja⟩ := nestedIntervals_rank_form hj
  exact ⟨a, ha1, hal, hja ▸ hj⟩

/-- Rank of a source is uniquely determined. -/
theorem IsSourceOfRank.unique {l : ℕ} {s : BinNode (intervalHeight l)} {a b : ℕ}
    (ha : IsSourceOfRank l s a) (hb : IsSourceOfRank l s b) : a = b := by
  have heq := (nestedIntervals_distinct_endpoints ha.2.2 hb.2.2).2.1 rfl
  exact rank_unique_of_mem_nestedIntervals ha.1 hb.1 rfl heq

/-- Any interval starting at `s.depth` in `𝒩_l` has right endpoint `s.depth + h(a) - 1`. -/
theorem IsSourceOfRank.target_eq {l : ℕ} {s : BinNode (intervalHeight l)} {a j : ℕ}
    (ha : IsSourceOfRank l s a) (hj : (s.depth, j) ∈ nestedIntervals l) :
    j = s.depth + intervalHeight a - 1 :=
  ((nestedIntervals_distinct_endpoints ha.2.2 hj).2.1 rfl).symm

/-- Rank of a node `s` when `s` is a source in $B_\ell$ (returning `0` otherwise). -/
def sourceRank (l : ℕ) (s : BinNode (intervalHeight l)) : ℕ :=
  ((Finset.Icc 1 l).filter fun a ↦
    (s.depth, s.depth + intervalHeight a - 1) ∈ nestedIntervals l).sup id

/-- If `IsSourceOfRank l s a`, then `sourceRank l s = a`. -/
theorem sourceRank_eq_of_isSourceOfRank {l : ℕ} {s : BinNode (intervalHeight l)} {a : ℕ}
    (ha : IsSourceOfRank l s a) : sourceRank l s = a := by
  have hset : (Finset.Icc 1 l).filter (fun x ↦
      (s.depth, s.depth + intervalHeight x - 1) ∈ nestedIntervals l) = {a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hx1, hxl⟩, hmem⟩ ↦ IsSourceOfRank.unique ⟨hx1, hxl, hmem⟩ ha, ?_⟩
    rintro rfl
    exact ⟨⟨ha.1, ha.2.1⟩, ha.2.2⟩
  dsimp [sourceRank]
  rw [hset, Finset.sup_singleton, id_eq]

/-- Every source `s` satisfies `IsSourceOfRank l s (sourceRank l s)`. -/
theorem isSourceOfRank_sourceRank {l : ℕ} {s : BinNode (intervalHeight l)} (hs : IsSource l s) :
    IsSourceOfRank l s (sourceRank l s) := by
  obtain ⟨a, ha⟩ := isSource_iff_exists_isSourceOfRank.mp hs
  rwa [sourceRank_eq_of_isSourceOfRank ha]

/-- The root of $B_\ell$ ($\ell \ge 1$) is a source of rank $\ell$. -/
theorem isSourceOfRank_root {l : ℕ} (hl : 1 ≤ l) :
    IsSourceOfRank l (BinNode.root (by have := three_le_intervalHeight hl; omega)) l := by
  refine ⟨hl, le_rfl, ?_⟩
  rw [BinNode.depth_root]
  simpa using top_mem_nestedIntervals hl

/-- `sourceRank l (BinNode.root ...) = l` for `1 ≤ l`. -/
theorem sourceRank_root {l : ℕ} (hl : 1 ≤ l) :
    sourceRank l (BinNode.root (by have := three_le_intervalHeight hl; omega)) = l :=
  sourceRank_eq_of_isSourceOfRank (isSourceOfRank_root hl)

/-- The upper endpoint of any rib is a source node. -/
theorem isSource_of_isRibDirected {l : ℕ} {u v : BlowUpVertex (intervalHeight l)}
    (hr : isRibDirected l u v) : IsSource l u.node :=
  ⟨v.depth, hr.2.2.1⟩

/-- No target node of a rib can itself be a source. -/
theorem not_isSource_of_mem_nestedIntervals_snd {l i j : ℕ} (hij : (i, j) ∈ nestedIntervals l)
    {s : BinNode (intervalHeight l)} (hs : s.depth = j) : ¬ IsSource l s := by
  rintro ⟨j', hj'⟩
  rw [hs] at hj'
  exact (nestedIntervals_distinct_endpoints hj' hij).1 rfl

/-- Target node of a rib uniquely determines its source node (`Anc` + right endpoint). -/
theorem rib_source_node_unique {l : ℕ} {u₁ u₂ v : BlowUpVertex (intervalHeight l)}
    (h₁ : isRibDirected l u₁ v) (h₂ : isRibDirected l u₂ v) : u₁.node = u₂.node := by
  have hd : u₁.node.depth = u₂.node.depth :=
    (nestedIntervals_distinct_endpoints h₁.2.2.1 h₂.2.2.1).2.2 rfl
  exact BinNode.eq_of_anc_of_depth_eq h₁.1 h₂.1 hd

/-- Subtree $B_\ell(s)$ of $B_\ell$ rooted at source $s$ of depth $h(\mathrm{rank}(s))$. -/
def subtreeNodes (l : ℕ) (s : BinNode (intervalHeight l)) : Set (BinNode (intervalHeight l)) :=
  {t | s.Anc t ∧ t.depth ≤ s.depth + intervalHeight (sourceRank l s) - 1}

/-- Membership characterization for `subtreeNodes`. -/
@[simp]
theorem mem_subtreeNodes_iff {l : ℕ} {s t : BinNode (intervalHeight l)} :
    t ∈ subtreeNodes l s ↔
      s.Anc t ∧ t.depth ≤ s.depth + intervalHeight (sourceRank l s) - 1 :=
  Iff.rfl

/-- Internal nodes of $B_\ell(s)$: descendants `t` strictly between `s` and the leaves of
$B_\ell(s)$. -/
def IsInternalInSubtree (l : ℕ) (s t : BinNode (intervalHeight l)) : Prop :=
  s.Anc t ∧ s ≠ t ∧ t.depth < s.depth + intervalHeight (sourceRank l s) - 1

/-- Characterization of `IsInternalInSubtree`. -/
@[simp]
theorem isInternalInSubtree_iff {l : ℕ} {s t : BinNode (intervalHeight l)} :
    IsInternalInSubtree l s t ↔
      s.Anc t ∧ s ≠ t ∧ t.depth < s.depth + intervalHeight (sourceRank l s) - 1 :=
  Iff.rfl

/-- Leaves of $B_\ell(s)$: descendants `t` at depth `s.depth + h(rank s) - 1`. -/
def IsLeafOfSubtree (l : ℕ) (s t : BinNode (intervalHeight l)) : Prop :=
  s.Anc t ∧ t.depth = s.depth + intervalHeight (sourceRank l s) - 1

/-- Characterization of `IsLeafOfSubtree`. -/
@[simp]
theorem isLeafOfSubtree_iff {l : ℕ} {s t : BinNode (intervalHeight l)} :
    IsLeafOfSubtree l s t ↔ s.Anc t ∧ t.depth = s.depth + intervalHeight (sourceRank l s) - 1 :=
  Iff.rfl

/-- Internal nodes of $B_\ell(\mathrm{root})$ are nodes `t` with `1 < t.depth < h(l)`. -/
theorem isInternalInSubtree_root_iff {l : ℕ} (hl : 1 ≤ l) (t : BinNode (intervalHeight l)) :
    IsInternalInSubtree l (BinNode.root (by have := three_le_intervalHeight hl; omega)) t ↔
      1 < t.depth ∧ t.depth < intervalHeight l := by
  have hp : 1 ≤ intervalHeight l := by have := three_le_intervalHeight hl; omega
  rw [isInternalInSubtree_iff, sourceRank_root hl, BinNode.depth_root]
  refine ⟨fun ⟨_, hne, hlt⟩ ↦ ⟨?_, by omega⟩, fun ⟨ht1, htl⟩ ↦
    ⟨BinNode.root_anc hp t, fun h ↦ ?_, by omega⟩⟩
  · by_contra hle
    have h1 : t.depth = 1 := by have := t.depth_bounds.1; omega
    have hroot : (BinNode.root hp).bits = [] :=
      (BinNode.depth_eq_one_iff (BinNode.root hp)).mp (BinNode.depth_root hp)
    exact hne (BinNode.ext (hroot.trans ((BinNode.depth_eq_one_iff t).mp h1).symm))
  · subst h
    rw [BinNode.depth_root] at ht1
    omega

/-- Partition of `subtreeNodes l s` into `{s}`, internal nodes, and leaves (for a source `s`). -/
theorem mem_subtreeNodes_partition {l : ℕ} {s t : BinNode (intervalHeight l)} (hs : IsSource l s) :
    t ∈ subtreeNodes l s ↔ t = s ∨ IsInternalInSubtree l s t ∨ IsLeafOfSubtree l s t := by
  obtain ⟨ha1, _, _⟩ := isSourceOfRank_sourceRank hs
  have h3 := three_le_intervalHeight ha1
  rw [mem_subtreeNodes_iff, isInternalInSubtree_iff, isLeafOfSubtree_iff]
  refine ⟨fun ⟨hst, hle⟩ ↦ ?_, ?_⟩
  · by_cases hts : t = s
    · exact Or.inl hts
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inr (Or.inr ⟨hst, heq⟩)
      · exact Or.inr (Or.inl ⟨hst, Ne.symm hts, hlt⟩)
  · rintro (rfl | ⟨hst, _, hlt⟩ | ⟨hst, heq⟩)
    · exact ⟨BinNode.anc_refl _, by omega⟩
    · exact ⟨hst, hlt.le⟩
    · exact ⟨hst, heq.le⟩

/-- Vertex set $V(G_\ell(s))$ of the subtree-induced subgraph. -/
def subgraphVerts (l : ℕ) (s : BinNode (intervalHeight l)) :
    Set (BlowUpVertex (intervalHeight l)) :=
  {v | v.node ∈ subtreeNodes l s}

/-- Membership characterization for `subgraphVerts`. -/
@[simp]
theorem mem_subgraphVerts_iff {l : ℕ} {s : BinNode (intervalHeight l)}
    {v : BlowUpVertex (intervalHeight l)} :
    v ∈ subgraphVerts l s ↔ v.node ∈ subtreeNodes l s :=
  Iff.rfl

/-- Induced subgraph $G_\ell(s)$ of $G_\ell$ on `subgraphVerts l s`. -/
def subGraph (l : ℕ) (s : BinNode (intervalHeight l)) : SimpleGraph (subgraphVerts l s) :=
  (graph l).induce (subgraphVerts l s)

/-- Separator $X_s = V(K^s) \cup \bigcup_{t \in L} \pi^{-1}(t)$ from `lem:separation`. -/
def sepSet (l : ℕ) (s : BinNode (intervalHeight l)) : Set (BlowUpVertex (intervalHeight l)) :=
  {v | (v.node = s ∧ v.slot.isClique = true) ∨ IsLeafOfSubtree l s v.node}

/-- Membership characterization for `sepSet`. -/
@[simp]
theorem mem_sepSet_iff {l : ℕ} {s : BinNode (intervalHeight l)}
    {v : BlowUpVertex (intervalHeight l)} :
    v ∈ sepSet l s ↔ (v.node = s ∧ v.slot.isClique = true) ∨ IsLeafOfSubtree l s v.node :=
  Iff.rfl

/-- `V(G_l(s)) \ pred(s)` partitions into `sepSet l s` and vertices over internal nodes of
`B_l(s)`. -/
theorem mem_subgraphVerts_sdiff_pred_iff {l : ℕ} {s : BinNode (intervalHeight l)}
    (hs : IsSource l s) {v : BlowUpVertex (intervalHeight l)} :
    (v ∈ subgraphVerts l s ∧ ¬ (v.node = s ∧ v.slot.isPred = true)) ↔
      v ∈ sepSet l s ∨ IsInternalInSubtree l s v.node := by
  obtain ⟨ha1, _, _⟩ := isSourceOfRank_sourceRank hs
  have h3 := three_le_intervalHeight ha1
  rw [mem_subgraphVerts_iff, mem_subtreeNodes_partition hs, mem_sepSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨(hnode | hint | hleaf), hnpred⟩
    · refine Or.inl (Or.inl ⟨hnode, ?_⟩)
      rcases v.slot.isClique_or_isPred with hcl | hpr
      · exact hcl
      · exact False.elim (hnpred ⟨hnode, hpr⟩)
    · exact Or.inr hint
    · exact Or.inl (Or.inr hleaf)
  · rintro ((⟨hnode, hcl⟩ | hleaf) | hint)
    · refine ⟨Or.inl hnode, fun ⟨_, hpr⟩ ↦ ?_⟩
      cases h : v.slot <;> simp_all
    · refine ⟨Or.inr (Or.inr hleaf), fun ⟨hnode, _⟩ ↦ ?_⟩
      have heq := hleaf.2
      rw [hnode] at heq
      omega
    · refine ⟨Or.inr (Or.inl hint), fun ⟨hnode, _⟩ ↦ hint.2.1 hnode.symm⟩

/-! ### 4. Structural Neighbor Bounds -/

/-- Any neighbor `w` of a non-top-edge clique vertex `v` (`v.slot = .clique 2`) in `graph l`
either lies on the top edge of `K^{v.node}` or lies at strictly greater depth (`w.depth =
v.depth + 1`) in a child of `v.node`. -/
theorem graph_adj_of_slot_clique_two {l : ℕ} {v w : BlowUpVertex (intervalHeight l)}
    (hv : v.slot = .clique 2) (hadj : (graph l).Adj v w) :
    (w.node = v.node ∧ w.slot.isTopEdge = true) ∨
      (v.depth < w.depth ∧ (blowUpGraph (intervalHeight l)).Adj v w) := by
  rw [graph_adj] at hadj
  rcases hadj with hb | (hr | hr)
  · rw [blowUpGraph_adj] at hb
    rcases hb with ⟨hnode, hsame⟩ | ⟨c, hbits, hdown⟩ | ⟨c, hbits, hdown⟩
    · left
      refine ⟨hnode.symm, ?_⟩
      rw [hv] at hsame
      cases hw : w.slot with
      | clique i =>
        rw [hw] at hsame
        fin_cases i
        · rfl
        · rfl
        · simp at hsame
      | tpred _ => rw [hw] at hsame; simp [BagSlot.sameBagAdj] at hsame
      | bpred _ => rw [hw] at hsame; simp [BagSlot.sameBagAdj] at hsame
    · right
      refine ⟨?_, ?_⟩
      · rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, BinNode.depth_def, BinNode.depth_def,
          hbits, List.length_cons]
        omega
      · rw [blowUpGraph_adj]
        exact Or.inr (Or.inl ⟨c, hbits, hdown⟩)
    · exfalso
      cases hw : w.slot <;> rw [hw, hv] at hdown <;> simp [BagSlot.treeDownAdj] at hdown
  · exfalso
    rcases hr.2.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩
    · rw [hv] at h0; cases h0
    · rw [hv] at h1; cases h1
  · exfalso
    rcases hr.2.2.2 with ⟨_, htp⟩ | ⟨_, hbp⟩
    · rw [hv, BagSlot.isTPred_clique] at htp; cases htp
    · rw [hv, BagSlot.isBPred_clique] at hbp; cases hbp

/-- Any neighbor `w` of a top-edge vertex `v` (`v.slot = .clique 0` or `.clique 1`) in `graph l`
either lies in `K^{v.node}`, equals `⟨v.node, .bpred ...⟩`, or satisfies `v.depth < w.depth`. -/
theorem graph_adj_of_slot_isTopEdge {l : ℕ} {v w : BlowUpVertex (intervalHeight l)}
    (hv : v.slot.isTopEdge = true) (hadj : (graph l).Adj v w) :
    (w.node = v.node ∧ w.slot.isClique = true ∧ w ≠ v) ∨
      (w.node = v.node ∧ w.slot.isBPred = true) ∨
      v.depth < w.depth := by
  rw [graph_adj] at hadj
  rcases hadj with hb | (hr | hr)
  · rw [blowUpGraph_adj] at hb
    rcases hb with ⟨hnode, hsame⟩ | ⟨c, hbits, _⟩ | ⟨c, _, hdown⟩
    · have hne : w ≠ v := fun h ↦ by
        subst h; simp at hsame
      cases hw : w.slot with
      | clique _ => exact Or.inl ⟨hnode.symm, rfl, hne⟩
      | bpred _ => exact Or.inr (Or.inl ⟨hnode.symm, rfl⟩)
      | tpred b =>
        exfalso
        rw [BagSlot.isTopEdge_eq_true_iff] at hv
        rcases hv with hv' | hv' <;> rw [hv', hw] at hsame <;> simp [BagSlot.sameBagAdj] at hsame
    · right; right
      rw [BlowUpVertex.depth_def, BlowUpVertex.depth_def, BinNode.depth_def, BinNode.depth_def,
        hbits, List.length_cons]
      omega
    · exfalso
      rw [BagSlot.isTopEdge_eq_true_iff] at hv
      rcases hv with hv' | hv' <;> cases hw : w.slot <;> rw [hv', hw] at hdown <;>
        simp [BagSlot.treeDownAdj] at hdown
  · right; right
    have := isRibDirected_depth_le hr
    omega
  · exfalso
    rw [BagSlot.isTopEdge_eq_true_iff] at hv
    rcases hr.2.2.2 with ⟨_, htp⟩ | ⟨_, hbp⟩ <;> rcases hv with hv0 | hv1 <;>
      first | rw [hv0] at htp; simp at htp | rw [hv0] at hbp; simp at hbp |
        rw [hv1] at htp; simp at htp | rw [hv1] at hbp; simp at hbp

/-- Any neighbor `w` of `v` with `v.slot = .bpred b` in `graph l` is one of:
`⟨v.node, .tpred b⟩`, `⟨v.node, .clique (if b then 1 else 0)⟩`, or the unique rib source
`isRibDirected l w v`. -/
theorem graph_adj_of_slot_bpred {l : ℕ} {v w : BlowUpVertex (intervalHeight l)} {b : Bool}
    (hv : v.slot = .bpred b) (hadj : (graph l).Adj v w) :
    (w.node = v.node ∧ w.slot = .tpred b) ∨
      (w.node = v.node ∧ w.slot.isTopEdge = true) ∨
      isRibDirected l w v := by
  rw [graph_adj] at hadj
  rcases hadj with hb | (hr | hr)
  · rw [blowUpGraph_adj] at hb
    rcases hb with ⟨hnode, hsame⟩ | ⟨_, _, hdown⟩ | ⟨_, _, hdown⟩
    · rw [hv] at hsame
      cases hw : w.slot with
      | tpred b' =>
        rw [hw] at hsame
        have hbeq : b = b' := by cases b <;> cases b' <;> simp_all [BagSlot.sameBagAdj]
        exact Or.inl ⟨hnode.symm, by subst hbeq; rfl⟩
      | clique i =>
        rw [hw] at hsame
        right; left
        refine ⟨hnode.symm, ?_⟩
        cases b <;> fin_cases i <;> simp_all [BagSlot.sameBagAdj]
      | bpred _ => rw [hw] at hsame; simp [BagSlot.sameBagAdj] at hsame
    · exfalso
      cases hw : w.slot <;> rw [hv, hw] at hdown <;> simp [BagSlot.treeDownAdj] at hdown
    · exfalso
      cases hw : w.slot <;> rw [hv, hw] at hdown <;> simp [BagSlot.treeDownAdj] at hdown
  · exfalso
    rcases hr.2.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩ <;> rw [hv] at * <;> contradiction
  · exact Or.inr (Or.inr hr)

/-- Any neighbor `w` of `v` with `v.slot = .tpred b` in `graph l` is one of:
`⟨v.node, .bpred b⟩`, the unique parent-clique neighbor (`w.depth + 1 = v.depth`), or the unique
rib source `isRibDirected l w v`. -/
theorem graph_adj_of_slot_tpred {l : ℕ} {v w : BlowUpVertex (intervalHeight l)} {b : Bool}
    (hv : v.slot = .tpred b) (hadj : (graph l).Adj v w) :
    (w.node = v.node ∧ w.slot = .bpred b) ∨
      (∃ c : Bool, v.node.bits = c :: w.node.bits ∧ w.slot.treeDownAdj c (.tpred b) = true) ∨
      isRibDirected l w v := by
  rw [graph_adj] at hadj
  rcases hadj with hb | (hr | hr)
  · rw [blowUpGraph_adj] at hb
    rcases hb with ⟨hnode, hsame⟩ | ⟨_, _, hdown⟩ | ⟨c, hbits, hdown⟩
    · rw [hv] at hsame
      cases hw : w.slot with
      | bpred b' =>
        rw [hw] at hsame
        have hbeq : b = b' := by cases b <;> cases b' <;> simp_all [BagSlot.sameBagAdj]
        exact Or.inl ⟨hnode.symm, by subst hbeq; rfl⟩
      | clique i =>
        exfalso
        rw [hw] at hsame
        fin_cases i <;> simp [BagSlot.sameBagAdj] at hsame
      | tpred _ => rw [hw] at hsame; simp [BagSlot.sameBagAdj] at hsame
    · exfalso
      cases hw : w.slot <;> rw [hv, hw] at hdown <;> simp [BagSlot.treeDownAdj] at hdown
    · rw [hv] at hdown
      exact Or.inr (Or.inl ⟨c, hbits, hdown⟩)
  · exfalso
    rcases hr.2.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩ <;> rw [hv] at * <;> contradiction
  · exact Or.inr (Or.inr hr)

end Papers.arxiv_2304_09679
