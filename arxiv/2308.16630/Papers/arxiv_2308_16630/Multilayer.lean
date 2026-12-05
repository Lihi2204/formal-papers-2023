module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquin Diaz Boils, Orlando Galdames Bravo,
   "A lattice-ordered monoid on multilayer networks", arXiv:2308.16630,
   https://arxiv.org/abs/2308.16630. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.BooleanAlgebra.Basic

import Mathlib.Data.Fintype.Powerset

/-!
# Multilayer Networks and Concatenations

This module formalizes Section 1 of Díaz-Boils and Galdames-Bravo,
*A lattice-ordered monoid on multilayer networks* (`arXiv:2308.16630`).

## Main declarations

- `Papers.arxiv_2308_16630.ColoredLayer`: a finite-node, finite-edge multigraph equipped with an
  edge multiplicity function and a finite color-set assignment per edge, bridged to Mathlib's
  `Graph` via `ColoredLayer.toGraph`.
- `Papers.arxiv_2308_16630.ColoredLayer.merge`: the commutative, associative composition $\odot$
  merging vertices, edges, multiplicities, and colors of two layers.
- `Papers.arxiv_2308_16630.LayerOp`: the binary layer composition tag ($\otimes$ or $\odot$).
- `Papers.arxiv_2308_16630.MultilayerConcat`: the fixed-order multilayer concatenation space
  $\bigcirc G(k)$ for a $k$-tuple of layers $G(k) = (G_1, \dots, G_k)$, with evaluation into lists
  of merged layers (`MultilayerConcat.eval`) and injectivity under disjoint nonempty color sets.
- `Papers.arxiv_2308_16630.PermConcat`: the permutation-closed concatenation space
  $MG^{\otimes C}$ modeled as ordered partitions of `Fin k` into nonempty $\odot$-blocks, together
  with the canonical embedding `MultilayerConcat.toPermConcat` and Example 1 / Example 2 checks.

## Source correspondence

- Section 1 (`intro`), Definition of $\odot$: `ColoredLayer`, `ColoredLayer.toGraph`,
  `ColoredLayer.usedColors`, `ColoredLayer.IsSColored`, `ColoredLayer.merge`,
  `ColoredLayer.merge_comm`, `ColoredLayer.merge_assoc`, `ColoredLayer.merge_verts_card`,
  `ColoredLayer.merge_usedColors_card`.
- Section 1, Concatenations $MG^{\otimes C}$ and $\bigcirc G(k)$: `LayerOp`, `MultilayerConcat`,
  `MultilayerConcat.eval`, `MultilayerConcat.eval_injective_of_disjoint_colors`, `PermConcat`,
  `MultilayerConcat.toPermConcat`.
- Example `ex1` ($k = 3$ concatenations): `ex1_perm_concat_card`.
- Example (Section 1 TikZ $\odot$ example): `exOdotMerge`, `ex_odot_merge_verts_card`,
  `ex_odot_merge_used_colors_card`, `ex_odot_merge_mult_01`.

## Formalization Notes

None in Section 1; the vertex-count formula $n + m - p$ and the TikZ example confirm that
$V(G \odot H)$ denotes set union $V(G) \cup V(H)$ on the shared ambient node set $V$.
-/

@[expose] public section

namespace Papers.arxiv_2308_16630

open scoped Graph

/-! ### Colored multigraph layers -/

/-- A colored multigraph layer on ambient node type `V` and color type `C`.
Every edge `e ∈ edges` has positive multiplicity `mult e > 0`, both endpoints in `verts`, and
non-edges satisfy `mult e = 0` and `col e = ∅`. -/
structure ColoredLayer (V C : Type*) where
  /-- The set of nodes of the layer. -/
  verts : Finset V
  /-- The finite support of edges (unordered node pairs, allowing loops). -/
  edges : Finset (Sym2 V)
  /-- Edge multiplicity function (`0` outside `edges`, positive on `edges`). -/
  mult : Sym2 V → ℕ
  /-- Edge color-set assignment (`∅` outside `edges`). -/
  col : Sym2 V → Finset C
  /-- Membership in `edges` is equivalent to positive multiplicity. -/
  mem_edges_iff : ∀ e, e ∈ edges ↔ 0 < mult e
  /-- Every endpoint of an edge in `edges` belongs to `verts`. -/
  ends_mem_verts : ∀ ⦃e⦄, e ∈ edges → ∀ ⦃v⦄, v ∈ e → v ∈ verts
  /-- Non-edges carry the empty color set. -/
  col_eq_empty_of_not_mem : ∀ ⦃e⦄, e ∉ edges → col e = ∅

namespace ColoredLayer

section Core

variable {V C : Type*}

/-- Extensionality for `ColoredLayer`: equality is determined by `verts`, `mult`, and `col`. -/
@[ext]
theorem ext {G H : ColoredLayer V C} (hv : G.verts = H.verts) (hm : G.mult = H.mult)
    (hc : G.col = H.col) : G = H := by
  have he : G.edges = H.edges := by
    ext e
    rw [G.mem_edges_iff, H.mem_edges_iff, hm]
  cases G
  cases H
  simp only at hv he hm hc
  subst hv he hm hc
  rfl

/-- Bridge from a `ColoredLayer V C` to Mathlib's multigraph `Graph V (Sym2 V × ℕ)`.
An edge `(p, i)` links `x` and `y` when `s(x, y) = p` and `i < G.mult p`. -/
def toGraph (G : ColoredLayer V C) : Graph V (Sym2 V × ℕ) where
  vertexSet := (G.verts : Set V)
  IsLink e x y := s(x, y) = e.1 ∧ e.2 < G.mult e.1
  edgeSet := {e | e.2 < G.mult e.1}
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨by rw [Sym2.eq_swap, h.1], h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have hs : s(_, _) = s(_, _) := h₁.1.trans h₂.1.symm
    exact Sym2.eq_iff.mp hs |>.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  edge_mem_iff_exists_isLink e := by
    constructor
    · intro he
      rcases e with ⟨p, i⟩
      induction p using Sym2.ind with
      | _ x y => exact ⟨x, y, rfl, he⟩
    · rintro ⟨x, y, _, hi⟩
      exact hi
  left_mem_of_isLink e x y h := by
    have he : e.1 ∈ G.edges := (G.mem_edges_iff e.1).mpr (Nat.zero_lt_of_lt h.2)
    exact G.ends_mem_verts he (by rw [← h.1]; simp)

/-- The vertex set of `G.toGraph` is `(G.verts : Set V)`. -/
@[simp, grind =]
theorem toGraph_vertexSet (G : ColoredLayer V C) : V(G.toGraph) = (G.verts : Set V) := rfl

/-- The edge set of `G.toGraph` consists of indexed multiedges `(p, i)` with `i < G.mult p`. -/
@[simp, grind =]
theorem toGraph_edgeSet (G : ColoredLayer V C) :
    E(G.toGraph) = {e : Sym2 V × ℕ | e.2 < G.mult e.1} := rfl

/-- Incidence characterization in `G.toGraph`. -/
@[simp, grind =]
theorem toGraph_isLink_iff (G : ColoredLayer V C) (e : Sym2 V × ℕ) (x y : V) :
    G.toGraph.IsLink e x y ↔ s(x, y) = e.1 ∧ e.2 < G.mult e.1 := Iff.rfl

/-- Construct a `ColoredLayer V C` from vertices, multiplicities, and colors, clamping colors
to `∅` where `mult e = 0`. -/
def ofMult [DecidableEq V] (verts : Finset V) (edges : Finset (Sym2 V))
    (mult : Sym2 V → ℕ) (col : Sym2 V → Finset C)
    (hmem : ∀ e, e ∈ edges ↔ 0 < mult e)
    (hends : ∀ ⦃e⦄, e ∈ edges → ∀ ⦃v⦄, v ∈ e → v ∈ verts) : ColoredLayer V C where
  verts := verts
  edges := edges
  mult := mult
  col e := if e ∈ edges then col e else ∅
  mem_edges_iff := hmem
  ends_mem_verts := hends
  col_eq_empty_of_not_mem _ he := by simp [he]

end Core

section Operations

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- The finite set of colors appearing on edges of `G`. -/
def usedColors (G : ColoredLayer V C) : Finset C :=
  G.edges.biUnion G.col

omit [DecidableEq V] in
/-- Membership characterization for `usedColors`. -/
@[simp, grind =]
theorem mem_usedColors_iff (G : ColoredLayer V C) (c : C) :
    c ∈ G.usedColors ↔ ∃ e ∈ G.edges, c ∈ G.col e :=
  Finset.mem_biUnion

omit [DecidableEq V] in
/-- A layer `G` is `$s$-colored` when its realized edge color set has cardinality `s`. -/
def IsSColored (G : ColoredLayer V C) (s : ℕ) : Prop :=
  G.usedColors.card = s

omit [DecidableEq V] in
/-- Definitional characterization of `IsSColored`. -/
theorem isSColored_def (G : ColoredLayer V C) (s : ℕ) :
    G.IsSColored s ↔ G.usedColors.card = s := Iff.rfl

omit [DecidableEq V] in
/-- A layer `G` is `$1$-colored` with color `c` when its realized edge colors equal `{c}`. -/
def IsOneColored (G : ColoredLayer V C) (c : C) : Prop :=
  G.usedColors = {c}

omit [DecidableEq V] in
/-- Definitional characterization of `IsOneColored`. -/
theorem isOneColored_def (G : ColoredLayer V C) (c : C) :
    G.IsOneColored c ↔ G.usedColors = {c} := Iff.rfl

/-- The empty colored layer with no nodes, edges, or colors. -/
def empty : ColoredLayer V C where
  verts := ∅
  edges := ∅
  mult _ := 0
  col _ := ∅
  mem_edges_iff _ := by simp
  ends_mem_verts _ h := by simp at h
  col_eq_empty_of_not_mem _ _ := rfl

/-- The commutative composition `G ⊙ H` of two colored layers, taking union of vertices, edges,
and edge color sets, and summing edge multiplicities. -/
def merge (G H : ColoredLayer V C) : ColoredLayer V C where
  verts := G.verts ∪ H.verts
  edges := G.edges ∪ H.edges
  mult e := G.mult e + H.mult e
  col e := G.col e ∪ H.col e
  mem_edges_iff e := by
    simp only [Finset.mem_union, G.mem_edges_iff, H.mem_edges_iff]
    omega
  ends_mem_verts e he v hv := by
    rcases Finset.mem_union.mp he with hg | hh
    · exact Finset.mem_union_left _ (G.ends_mem_verts hg hv)
    · exact Finset.mem_union_right _ (H.ends_mem_verts hh hv)
  col_eq_empty_of_not_mem e he := by
    simp only [Finset.mem_union, not_or] at he
    rw [G.col_eq_empty_of_not_mem he.1, H.col_eq_empty_of_not_mem he.2, Finset.empty_union]

@[simp, grind =]
theorem merge_verts (G H : ColoredLayer V C) : (merge G H).verts = G.verts ∪ H.verts := rfl

@[simp, grind =]
theorem merge_edges (G H : ColoredLayer V C) : (merge G H).edges = G.edges ∪ H.edges := rfl

@[simp, grind =]
theorem merge_mult (G H : ColoredLayer V C) (e : Sym2 V) :
    (merge G H).mult e = G.mult e + H.mult e := rfl

@[simp, grind =]
theorem merge_col (G H : ColoredLayer V C) (e : Sym2 V) :
    (merge G H).col e = G.col e ∪ H.col e := rfl

/-- `merge` ($\odot$) is commutative. -/
theorem merge_comm (G H : ColoredLayer V C) : merge G H = merge H G := by
  ext x
  · simp [Finset.union_comm]
  · simp [Nat.add_comm]
  · simp [Finset.union_comm]

/-- `merge` ($\odot$) is associative. -/
theorem merge_assoc (G H K : ColoredLayer V C) : merge (merge G H) K = merge G (merge H K) := by
  ext x
  · simp [Finset.union_assoc]
  · simp [Nat.add_assoc]
  · simp [Finset.union_assoc]

instance instMergeComm : Std.Commutative (merge (V := V) (C := C)) :=
  ⟨merge_comm⟩

instance instMergeAssoc : Std.Associative (merge (V := V) (C := C)) :=
  ⟨merge_assoc⟩

/-- The set of used colors of `G ⊙ H` is the union of the used colors of `G` and `H`. -/
@[simp, grind =]
theorem merge_usedColors (G H : ColoredLayer V C) :
    (merge G H).usedColors = G.usedColors ∪ H.usedColors := by
  ext c
  simp only [mem_usedColors_iff, merge_edges, merge_col, Finset.mem_union]
  constructor
  · rintro ⟨e, he | he, hc | hc⟩
    · exact Or.inl ⟨e, he, hc⟩
    · by_cases heH : e ∈ H.edges
      · exact Or.inr ⟨e, heH, hc⟩
      · rw [H.col_eq_empty_of_not_mem heH] at hc
        simp at hc
    · by_cases heG : e ∈ G.edges
      · exact Or.inl ⟨e, heG, hc⟩
      · rw [G.col_eq_empty_of_not_mem heG] at hc
        simp at hc
    · exact Or.inr ⟨e, he, hc⟩
  · rintro (⟨e, he, hc⟩ | ⟨e, he, hc⟩)
    · exact ⟨e, Or.inl he, Or.inl hc⟩
    · exact ⟨e, Or.inr he, Or.inr hc⟩

/-- Node count formula for `G ⊙ H`: `|V(G ⊙ H)| + |V(G) ∩ V(H)| = |V(G)| + |V(H)|`
(so `|V(G ⊙ H)| = n + m - p`). -/
theorem merge_verts_card (G H : ColoredLayer V C) :
    (merge G H).verts.card + (G.verts ∩ H.verts).card = G.verts.card + H.verts.card := by
  rw [merge_verts]
  exact Finset.card_union_add_card_inter G.verts H.verts

/-- Color count formula for `G ⊙ H`: `|col(E(G ⊙ H))| + |C₁ ∩ C₂| = s + q`
(so `G ⊙ H` is `(s + q - r)`-colored). -/
theorem merge_usedColors_card (G H : ColoredLayer V C) :
    (merge G H).usedColors.card + (G.usedColors ∩ H.usedColors).card =
      G.usedColors.card + H.usedColors.card := by
  rw [merge_usedColors]
  exact Finset.card_union_add_card_inter G.usedColors H.usedColors

/-- Vertex set of `(merge G H).toGraph` equals the union of vertex sets of `G.toGraph` and
`H.toGraph`. -/
theorem toGraph_merge_vertexSet (G H : ColoredLayer V C) :
    V((merge G H).toGraph) = V(G.toGraph) ∪ V(H.toGraph) := by
  simp [Finset.coe_union]

end Operations

end ColoredLayer

/-! ### Layer composition operators and fixed-order concatenations $\bigcirc G(k)$ -/

/-- Binary operator separating adjacent layers in a multilayer concatenation:
`tensor` ($\otimes$, non-commutative juxtaposition) or `odot` ($\odot$, commutative merge). -/
inductive LayerOp : Type
  /-- Non-commutative tensor separation $\otimes$. -/
  | tensor : LayerOp
  /-- Commutative merge composition $\odot$. -/
  | odot : LayerOp
  deriving DecidableEq, Repr

namespace LayerOp

/-- Convert a `LayerOp` to `Bool` (`tensor ↦ false`, `odot ↦ true`). -/
def toBool : LayerOp → Bool
  | .tensor => false
  | .odot => true

/-- Convert a `Bool` back to `LayerOp` (`false ↦ tensor`, `true ↦ odot`). -/
def ofBool : Bool → LayerOp
  | false => .tensor
  | true => .odot

/-- Left inverse of `toBool` via `ofBool`. -/
theorem ofBool_toBool (a : LayerOp) : ofBool (toBool a) = a := by
  cases a <;> rfl

/-- Right inverse of `toBool` via `ofBool`. -/
theorem toBool_ofBool (b : Bool) : toBool (ofBool b) = b := by
  cases b <;> rfl

/-- Boolean-algebra equivalence `LayerOp ≃ Bool` sending `.tensor` to `false` and `.odot` to
`true`. -/
def boolEquiv : LayerOp ≃ Bool where
  toFun := toBool
  invFun := ofBool
  left_inv := ofBool_toBool
  right_inv := toBool_ofBool

instance : Fintype LayerOp :=
  Fintype.ofEquiv Bool boolEquiv.symm

instance : LinearOrder LayerOp where
  le a b := match a, b with | .odot, .tensor => False | _, _ => True
  lt a b := match a, b with | .tensor, .odot => True | _, _ => False
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> simp
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all
  le_total a b := by cases a <;> cases b <;> simp
  toDecidableLE a b := match a, b with
    | .odot, .tensor => isFalse id
    | .tensor, .tensor => isTrue trivial
    | .tensor, .odot => isTrue trivial
    | .odot, .odot => isTrue trivial
  toDecidableEq := inferInstance
  toDecidableLT a b := match a, b with
    | .tensor, .odot => isTrue trivial
    | .tensor, .tensor => isFalse id
    | .odot, .tensor => isFalse id
    | .odot, .odot => isFalse id

instance : BooleanAlgebra LayerOp where
  sup a b := match a, b with | .odot, _ => .odot | _, .odot => .odot | _, _ => .tensor
  inf a b := match a, b with | .tensor, _ => .tensor | _, .tensor => .tensor | _, _ => .odot
  top := .odot
  bot := .tensor
  compl a := match a with | .tensor => .odot | .odot => .tensor
  sdiff a b := match a, b with | .odot, .tensor => .odot | _, _ => .tensor
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c ha hb := by cases a <;> cases b <;> cases c <;> revert ha hb <;> decide
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c ha hb := by cases a <;> cases b <;> cases c <;> revert ha hb <;> decide
  le_sup_inf a b c := by cases a <;> cases b <;> cases c <;> decide
  le_top a := by cases a <;> decide
  bot_le a := by cases a <;> decide
  inf_compl_le_bot a := by cases a <;> decide
  top_le_sup_compl a := by cases a <;> decide
  sdiff_eq a b := by cases a <;> cases b <;> rfl

@[simp]
theorem tensor_le (a : LayerOp) : LayerOp.tensor ≤ a := bot_le

@[simp]
theorem le_odot (a : LayerOp) : a ≤ LayerOp.odot := le_top

@[simp]
theorem not_odot_le_tensor : ¬ (LayerOp.odot ≤ LayerOp.tensor) := by decide

@[simp]
theorem tensor_lt_odot : LayerOp.tensor < LayerOp.odot := by decide

@[simp, grind =]
theorem bot_eq_tensor : (⊥ : LayerOp) = LayerOp.tensor := rfl

@[simp, grind =]
theorem top_eq_odot : (⊤ : LayerOp) = LayerOp.odot := rfl

@[simp, grind =]
theorem compl_tensor : LayerOp.tensorᶜ = LayerOp.odot := rfl

@[simp, grind =]
theorem compl_odot : LayerOp.odotᶜ = LayerOp.tensor := rfl

theorem sup_odot_left (a : LayerOp) : LayerOp.odot ⊔ a = LayerOp.odot := top_sup_eq _

theorem sup_odot_right (a : LayerOp) : a ⊔ LayerOp.odot = LayerOp.odot := sup_top_eq _

theorem inf_tensor_left (a : LayerOp) : LayerOp.tensor ⊓ a = LayerOp.tensor := bot_inf_eq _

theorem inf_tensor_right (a : LayerOp) : a ⊓ LayerOp.tensor = LayerOp.tensor := inf_bot_eq _

end LayerOp

/-- The fixed-order multilayer concatenation space $\bigcirc G(k)$ associated to a tuple of
$k$ colored layers `G : Fin k → ColoredLayer V C`. Each element chooses an operator
$\oslash^i \in \{\otimes, \odot\}$ for $i \in \mathrm{Fin}\,(k - 1)$. -/
@[ext]
structure MultilayerConcat {V C : Type*} {k : ℕ} (G : Fin k → ColoredLayer V C) where
  /-- The operator tuple $(\oslash^1, \dots, \oslash^{k-1})$ between consecutive layers. -/
  ops : Fin (k - 1) → LayerOp

namespace MultilayerConcat

section Basic

variable {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}

instance : DecidableEq (MultilayerConcat G) := fun a b ↦
  decidable_of_iff (a.ops = b.ops) ⟨fun h ↦ MultilayerConcat.ext h, fun h ↦ congrArg ops h⟩

/-- Explicit equivalence between `MultilayerConcat G` and `Fin (k - 1) → LayerOp`. -/
def opsEquiv (G : Fin k → ColoredLayer V C) :
    MultilayerConcat G ≃ (Fin (k - 1) → LayerOp) where
  toFun := MultilayerConcat.ops
  invFun := MultilayerConcat.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem opsEquiv_apply (x : MultilayerConcat G) : opsEquiv G x = x.ops := rfl

@[simp, grind =]
theorem opsEquiv_symm_apply (f : Fin (k - 1) → LayerOp) : (opsEquiv G).symm f = ⟨f⟩ := rfl

instance : Fintype (MultilayerConcat G) :=
  Fintype.ofEquiv (Fin (k - 1) → LayerOp) (opsEquiv G).symm

/-- Cardinality of $\bigcirc G(k)$ is $2^{k - 1}$. -/
theorem card_eq (G : Fin k → ColoredLayer V C) :
    Fintype.card (MultilayerConcat G) = 2 ^ (k - 1) := by
  rw [Fintype.card_congr (opsEquiv G), Fintype.card_fun, Fintype.card_fin]
  have h2 : Fintype.card LayerOp = 2 := by
    rw [Fintype.card_congr LayerOp.boolEquiv, Fintype.card_bool]
  rw [h2]

end Basic

/-! #### Evaluation of $\bigcirc G(k)$ into lists of merged layers -/

section Eval

/-- Ordered list of $\odot$-blocks partitioning `Fin (n + 1)` determined by `n` binary
operators `Fin n → LayerOp`. -/
def indexBlocksSucc : (n : ℕ) → (Fin n → LayerOp) → List (Finset (Fin (n + 1)))
  | 0, _ => [{0}]
  | m + 1, ops =>
    let rest :=
      (indexBlocksSucc m (fun i ↦ ops i.succ)).map (Finset.map (Fin.succEmb (m + 1)))
    match ops 0, rest with
    | .odot, b :: bs => (insert 0 b) :: bs
    | _, bs => {0} :: bs

@[simp]
theorem indexBlocksSucc_zero (ops : Fin 0 → LayerOp) : indexBlocksSucc 0 ops = [{0}] := rfl

theorem indexBlocksSucc_succ (m : ℕ) (ops : Fin (m + 1) → LayerOp) :
    indexBlocksSucc (m + 1) ops =
      match ops 0, (indexBlocksSucc m (fun i ↦ ops i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) with
      | .odot, b :: bs => (insert 0 b) :: bs
      | _, bs => {0} :: bs := rfl

/-- Ordered list of $\odot$-blocks partitioning `Fin k` determined by `ops : Fin (k - 1) →
LayerOp`. -/
def indexBlocksAux : (k : ℕ) → (Fin (k - 1) → LayerOp) → List (Finset (Fin k))
  | 0, _ => []
  | n + 1, ops => indexBlocksSucc n ops

/-- Every block produced by `indexBlocksSucc` is nonempty. -/
theorem indexBlocksSucc_nonempty_of_mem :
    ∀ (n : ℕ) (ops : Fin n → LayerOp) {B : Finset (Fin (n + 1))},
      B ∈ indexBlocksSucc n ops → B.Nonempty
  | 0, _, B, h => by
    simp only [indexBlocksSucc, List.mem_singleton] at h
    subst h
    exact Finset.singleton_nonempty 0
  | m + 1, ops, B, h => by
    have ih : ∀ B' ∈ (indexBlocksSucc m (fun i ↦ ops i.succ)).map
        (Finset.map (Fin.succEmb (m + 1))), B'.Nonempty := by
      intro B' hB'
      rcases List.mem_map.mp hB' with ⟨B₀, hB₀, rfl⟩
      exact (indexBlocksSucc_nonempty_of_mem m _ hB₀).map (f := Fin.succEmb (m + 1))
    dsimp [indexBlocksSucc] at h
    cases hop : ops 0 with
    | tensor =>
      rw [hop] at h
      rcases List.mem_cons.mp h with rfl | hB'
      · exact Finset.singleton_nonempty 0
      · exact ih B hB'
    | odot =>
      rw [hop] at h
      cases hrest : (indexBlocksSucc m (fun i ↦ ops i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) with
      | nil =>
        rw [hrest] at h
        simp only [List.mem_singleton] at h
        subst h
        exact Finset.singleton_nonempty 0
      | cons b bs =>
        rw [hrest] at h
        rcases List.mem_cons.mp h with rfl | hB'
        · exact Finset.insert_nonempty 0 b
        · exact ih B (hrest ▸ List.mem_cons_of_mem b hB')

/-- Every block produced by `indexBlocksAux` is nonempty. -/
theorem indexBlocksAux_nonempty_of_mem :
    ∀ (k : ℕ) (ops : Fin (k - 1) → LayerOp) {B : Finset (Fin k)},
      B ∈ indexBlocksAux k ops → B.Nonempty
  | 0, _, _, h => by simp [indexBlocksAux] at h
  | n + 1, ops, B, h => indexBlocksSucc_nonempty_of_mem n ops h

/-- Blocks produced by `indexBlocksSucc` are pairwise disjoint. -/
theorem indexBlocksSucc_pairwise_disjoint :
    ∀ (n : ℕ) (ops : Fin n → LayerOp),
      (indexBlocksSucc n ops).Pairwise Disjoint
  | 0, _ => List.pairwise_singleton _ _
  | m + 1, ops => by
    have ih : ((indexBlocksSucc m (fun i ↦ ops i.succ)).map
        (Finset.map (Fin.succEmb (m + 1)))).Pairwise Disjoint := by
      rw [List.pairwise_map]
      exact (indexBlocksSucc_pairwise_disjoint m _).imp fun h ↦
        (Finset.disjoint_map (Fin.succEmb (m + 1))).mpr h
    have hzero : ∀ B ∈ (indexBlocksSucc m (fun i ↦ ops i.succ)).map
        (Finset.map (Fin.succEmb (m + 1))), (0 : Fin (m + 2)) ∉ B := by
      intro B hB h0
      rcases List.mem_map.mp hB with ⟨B₀, _, rfl⟩
      simp only [Finset.mem_map, Fin.coe_succEmb] at h0
      rcases h0 with ⟨_, _, hcontra⟩
      exact Fin.succ_ne_zero _ hcontra
    dsimp [indexBlocksSucc]
    cases hop : ops 0 with
    | tensor =>
      refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, ih⟩
      exact Finset.disjoint_singleton_left.mpr (hzero B hB)
    | odot =>
      cases hrest : (indexBlocksSucc m (fun i ↦ ops i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) with
      | nil => exact List.pairwise_singleton _ _
      | cons b bs =>
        rw [hrest] at ih hzero
        rcases List.pairwise_cons.mp ih with ⟨hb, hbs⟩
        refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, hbs⟩
        exact Finset.disjoint_insert_left.mpr
          ⟨hzero B (List.mem_cons_of_mem b hB), hb B hB⟩

/-- Blocks produced by `indexBlocksAux` are pairwise disjoint. -/
theorem indexBlocksAux_pairwise_disjoint :
    ∀ (k : ℕ) (ops : Fin (k - 1) → LayerOp),
      (indexBlocksAux k ops).Pairwise Disjoint
  | 0, _ => List.Pairwise.nil
  | n + 1, ops => indexBlocksSucc_pairwise_disjoint n ops

/-- The blocks produced by `indexBlocksSucc` cover `Fin (n + 1)`. -/
theorem indexBlocksSucc_biUnion :
    ∀ (n : ℕ) (ops : Fin n → LayerOp),
      (indexBlocksSucc n ops).toFinset.biUnion id = Finset.univ
  | 0, _ => by
    ext x
    simp [indexBlocksSucc, Fin.eq_zero x]
  | m + 1, ops => by
    have ih : ((indexBlocksSucc m (fun i ↦ ops i.succ)).map
        (Finset.map (Fin.succEmb (m + 1)))).toFinset.biUnion id =
        (Finset.univ : Finset (Fin (m + 1))).map (Fin.succEmb (m + 1)) := by
      ext x
      simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq]
      cases x using Fin.cases with
      | zero =>
        constructor
        · rintro ⟨_, ⟨_, _, rfl⟩, hx0⟩
          simp only [Finset.mem_map, Fin.coe_succEmb] at hx0
          rcases hx0 with ⟨y, _, hy⟩
          exact absurd hy (Fin.succ_ne_zero y)
        · intro hx0
          simp only [Finset.mem_map, Fin.coe_succEmb] at hx0
          rcases hx0 with ⟨y, _, hy⟩
          exact absurd hy (Fin.succ_ne_zero y)
      | succ j =>
        constructor
        · rintro ⟨_, ⟨_, _, rfl⟩, hxj⟩
          simp only [Finset.mem_map, Fin.coe_succEmb] at hxj ⊢
          rcases hxj with ⟨y, _, hyj⟩
          exact ⟨y, Finset.mem_univ y, hyj⟩
        · intro hxj
          simp only [Finset.mem_map, Fin.coe_succEmb] at hxj
          rcases hxj with ⟨y, _, hy⟩
          have hj : y ∈ (indexBlocksSucc m (fun i ↦ ops i.succ)).toFinset.biUnion id := by
            rw [indexBlocksSucc_biUnion m]
            exact Finset.mem_univ y
          rcases Finset.mem_biUnion.mp hj with ⟨B₀, hB₀, hyB₀⟩
          refine ⟨B₀.map (Fin.succEmb (m + 1)), ⟨B₀, List.mem_toFinset.mp hB₀, rfl⟩, ?_⟩
          simp only [Finset.mem_map, Fin.coe_succEmb]
          exact ⟨y, hyB₀, hy⟩
    have huniv : insert (0 : Fin (m + 2))
        ((Finset.univ : Finset (Fin (m + 1))).map (Fin.succEmb (m + 1))) = Finset.univ := by
      ext x
      cases x using Fin.cases with
      | zero => simp
      | succ j => simp
    have ih_nonempty : (indexBlocksSucc m (fun i ↦ ops i.succ)).map
        (Finset.map (Fin.succEmb (m + 1))) ≠ [] := by
      intro hnil
      have h0 : ((Finset.univ : Finset (Fin (m + 1))).map (Fin.succEmb (m + 1))).Nonempty :=
        ⟨1, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
      rw [← ih, hnil] at h0
      simp at h0
    dsimp [indexBlocksSucc]
    cases hop : ops 0 with
    | tensor =>
      ext x
      simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq, Finset.mem_union,
        Finset.mem_singleton]
      rw [ih]
      cases x using Fin.cases with
      | zero => simp
      | succ j => simp
    | odot =>
      cases hrest : (indexBlocksSucc m (fun i ↦ ops i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) with
      | nil => exact absurd hrest ih_nonempty
      | cons b bs =>
        ext x
        have hstep : (insert (0 : Fin (m + 2)) b ∪ bs.toFinset.biUnion id) =
            insert 0 (b ∪ bs.toFinset.biUnion id) := by
          ext y; simp
        have hrest_eq : (b :: bs).toFinset.biUnion id = b ∪ bs.toFinset.biUnion id := by
          simp [List.toFinset_cons, Finset.biUnion_insert]
        simp only [List.toFinset_cons, Finset.biUnion_insert, id_eq]
        rw [hstep, ← hrest_eq, ← hrest, ih, huniv]

/-- The blocks produced by `indexBlocksAux` cover `Fin k`. -/
theorem indexBlocksAux_biUnion :
    ∀ (k : ℕ) (ops : Fin (k - 1) → LayerOp),
      (indexBlocksAux k ops).toFinset.biUnion id = Finset.univ
  | 0, _ => by
    ext x
    exact x.elim0
  | n + 1, ops => indexBlocksSucc_biUnion n ops

/-- `indexBlocksSucc` uniquely determines the operator tuple `ops`. -/
theorem indexBlocksSucc_injective :
    ∀ (n : ℕ) {ops₁ ops₂ : Fin n → LayerOp},
      indexBlocksSucc n ops₁ = indexBlocksSucc n ops₂ → ops₁ = ops₂
  | 0, _, _, _ => funext fun i ↦ i.elim0
  | m + 1, ops₁, ops₂, h => by
    have hrest_ne : ∀ ops : Fin (m + 1) → LayerOp,
        (indexBlocksSucc m (fun i ↦ ops i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) ≠ [] := by
      intro ops hnil
      have hbi := indexBlocksSucc_biUnion m (fun i ↦ ops i.succ)
      have hj : (0 : Fin (m + 1)) ∈
          (indexBlocksSucc m (fun i ↦ ops i.succ)).toFinset.biUnion id := by
        rw [hbi]; exact Finset.mem_univ 0
      rcases Finset.mem_biUnion.mp hj with ⟨B, hB, _⟩
      have hB' : B.map (Fin.succEmb (m + 1)) ∈ (indexBlocksSucc m (fun i ↦ ops i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) :=
        List.mem_map_of_mem (List.mem_toFinset.mp hB)
      rw [hnil] at hB'
      simp at hB'
    have hzero_not_mem : ∀ (ops : Fin (m + 1) → LayerOp) B,
        B ∈ (indexBlocksSucc m (fun i ↦ ops i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) → (0 : Fin (m + 2)) ∉ B := by
      intro ops B hB h0
      rcases List.mem_map.mp hB with ⟨B₀, _, rfl⟩
      simp only [Finset.mem_map, Fin.coe_succEmb] at h0
      rcases h0 with ⟨_, _, hc⟩
      exact Fin.succ_ne_zero _ hc
    cases h1 : ops₁ 0 <;> cases h2 : ops₂ 0
    · dsimp [indexBlocksSucc] at h
      rw [h1, h2] at h
      have htail : (indexBlocksSucc m (fun i ↦ ops₁ i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) =
          (indexBlocksSucc m (fun i ↦ ops₂ i.succ)).map
            (Finset.map (Fin.succEmb (m + 1))) :=
        (List.cons.inj h).2
      have htail' : indexBlocksSucc m (fun i ↦ ops₁ i.succ) =
          indexBlocksSucc m (fun i ↦ ops₂ i.succ) :=
        List.map_injective_iff.mpr (Finset.map_injective (Fin.succEmb (m + 1))) htail
      have hsucc := indexBlocksSucc_injective m htail'
      funext i
      cases i using Fin.cases with
      | zero => rw [h1, h2]
      | succ j => exact congrFun hsucc j
    · dsimp [indexBlocksSucc] at h
      rw [h1, h2] at h
      cases hr2 : (indexBlocksSucc m (fun i ↦ ops₂ i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) with
      | nil => exact absurd hr2 (hrest_ne ops₂)
      | cons b bs =>
        rw [hr2] at h
        have hhead : ({0} : Finset (Fin (m + 2))) = insert 0 b := (List.cons.inj h).1
        have hb_ne : b.Nonempty := by
          have hb_mem : b ∈ (indexBlocksSucc m (fun i ↦ ops₂ i.succ)).map
              (Finset.map (Fin.succEmb (m + 1))) := hr2 ▸ List.mem_cons_self
          rcases List.mem_map.mp hb_mem with ⟨B₀, hB₀, rfl⟩
          exact (indexBlocksSucc_nonempty_of_mem m _ hB₀).map (f := Fin.succEmb (m + 1))
        rcases hb_ne with ⟨x, hx⟩
        have hx0 : x ∈ ({0} : Finset (Fin (m + 2))) := hhead ▸ Finset.mem_insert_of_mem hx
        rw [Finset.mem_singleton] at hx0
        subst hx0
        exact absurd hx (hzero_not_mem ops₂ b (hr2 ▸ List.mem_cons_self))
    · dsimp [indexBlocksSucc] at h
      rw [h1, h2] at h
      cases hr1 : (indexBlocksSucc m (fun i ↦ ops₁ i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) with
      | nil => exact absurd hr1 (hrest_ne ops₁)
      | cons b bs =>
        rw [hr1] at h
        have hhead : insert (0 : Fin (m + 2)) b = {0} := (List.cons.inj h).1
        have hb_ne : b.Nonempty := by
          have hb_mem : b ∈ (indexBlocksSucc m (fun i ↦ ops₁ i.succ)).map
              (Finset.map (Fin.succEmb (m + 1))) := hr1 ▸ List.mem_cons_self
          rcases List.mem_map.mp hb_mem with ⟨B₀, hB₀, rfl⟩
          exact (indexBlocksSucc_nonempty_of_mem m _ hB₀).map (f := Fin.succEmb (m + 1))
        rcases hb_ne with ⟨x, hx⟩
        have hx0 : x ∈ ({0} : Finset (Fin (m + 2))) := hhead ▸ Finset.mem_insert_of_mem hx
        rw [Finset.mem_singleton] at hx0
        subst hx0
        exact absurd hx (hzero_not_mem ops₁ b (hr1 ▸ List.mem_cons_self))
    · dsimp [indexBlocksSucc] at h
      rw [h1, h2] at h
      cases hr1 : (indexBlocksSucc m (fun i ↦ ops₁ i.succ)).map
          (Finset.map (Fin.succEmb (m + 1))) with
      | nil => exact absurd hr1 (hrest_ne ops₁)
      | cons b₁ bs₁ =>
        cases hr2 : (indexBlocksSucc m (fun i ↦ ops₂ i.succ)).map
            (Finset.map (Fin.succEmb (m + 1))) with
        | nil => exact absurd hr2 (hrest_ne ops₂)
        | cons b₂ bs₂ =>
          rw [hr1, hr2] at h
          have hcons := List.cons.inj h
          have hbs : bs₁ = bs₂ := hcons.2
          have hb12 : b₁ = b₂ := by
            have h01 : (0 : Fin (m + 2)) ∉ b₁ :=
              hzero_not_mem ops₁ b₁ (hr1 ▸ List.mem_cons_self)
            have h02 : (0 : Fin (m + 2)) ∉ b₂ :=
              hzero_not_mem ops₂ b₂ (hr2 ▸ List.mem_cons_self)
            ext y
            have hy := Finset.ext_iff.mp hcons.1 y
            simp only [Finset.mem_insert] at hy
            by_cases hy0 : y = 0
            · subst hy0; exact ⟨fun ha ↦ absurd ha h01, fun ha ↦ absurd ha h02⟩
            · simpa [hy0] using hy
          have htail : (indexBlocksSucc m (fun i ↦ ops₁ i.succ)).map
              (Finset.map (Fin.succEmb (m + 1))) =
              (indexBlocksSucc m (fun i ↦ ops₂ i.succ)).map
                (Finset.map (Fin.succEmb (m + 1))) := by
            rw [hr1, hr2, hb12, hbs]
          have htail' : indexBlocksSucc m (fun i ↦ ops₁ i.succ) =
              indexBlocksSucc m (fun i ↦ ops₂ i.succ) :=
            List.map_injective_iff.mpr (Finset.map_injective (Fin.succEmb (m + 1))) htail
          have hsucc := indexBlocksSucc_injective m htail'
          funext i
          cases i using Fin.cases with
          | zero => rw [h1, h2]
          | succ j => exact congrFun hsucc j

/-- `indexBlocksAux` uniquely determines the operator tuple `ops`. -/
theorem indexBlocksAux_injective :
    ∀ (k : ℕ) {ops₁ ops₂ : Fin (k - 1) → LayerOp},
      indexBlocksAux k ops₁ = indexBlocksAux k ops₂ → ops₁ = ops₂
  | 0, _, _, _ => funext fun i ↦ i.elim0
  | n + 1, _, _, h => indexBlocksSucc_injective n h

/-- Merge a finite set of layer indices using `ColoredLayer.merge`. -/
def mergeBlock {V C : Type*} [DecidableEq V] [DecidableEq C] {k : ℕ}
    (G : Fin k → ColoredLayer V C) (B : Finset (Fin k)) : ColoredLayer V C :=
  B.fold ColoredLayer.merge ColoredLayer.empty G

private theorem mergeBlock_usedColors {V C : Type*} [DecidableEq V] [DecidableEq C] {k : ℕ}
    (G : Fin k → ColoredLayer V C) (B : Finset (Fin k)) :
    (mergeBlock G B).usedColors = B.biUnion (fun i ↦ (G i).usedColors) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [mergeBlock, ColoredLayer.usedColors, ColoredLayer.empty]
  | @insert a s has ih =>
    change (Finset.fold ColoredLayer.merge ColoredLayer.empty G (insert a s)).usedColors = _
    rw [Finset.fold_insert has, ColoredLayer.merge_usedColors]
    change (G a).usedColors ∪ (mergeBlock G s).usedColors = _
    rw [ih, Finset.biUnion_insert]

/-- The ordered list of $\odot$-blocks of indices in `Fin k` associated to a concatenation `x`. -/
def evalBlocks {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}
    (x : MultilayerConcat G) : List (Finset (Fin k)) :=
  indexBlocksAux k x.ops

/-- Evaluate a multilayer concatenation $G_1 \oslash^1 \cdots \oslash^{k-1} G_k$ into the list of
merged `ColoredLayer`s separated by $\otimes$ (giving priority to $\odot$ over $\otimes$). -/
def eval {V C : Type*} [DecidableEq V] [DecidableEq C] {k : ℕ}
    {G : Fin k → ColoredLayer V C} (x : MultilayerConcat G) : List (ColoredLayer V C) :=
  x.evalBlocks.map (mergeBlock G)

private theorem eval_allTensor_succ {V C : Type*} [DecidableEq V] [DecidableEq C] :
    ∀ (n : ℕ) (G : Fin (n + 1) → ColoredLayer V C),
      (indexBlocksSucc n (fun _ ↦ LayerOp.tensor)).map (mergeBlock G) = List.ofFn G
  | 0, G => by
    have h0 : mergeBlock G ({0} : Finset (Fin 1)) = G 0 := by
      simp only [mergeBlock, Finset.fold_singleton]
      ext e <;> simp [ColoredLayer.empty]
    simp [indexBlocksSucc, h0]
  | m + 1, G => by
    have h0 : mergeBlock G ({0} : Finset (Fin (m + 2))) = G 0 := by
      simp only [mergeBlock, Finset.fold_singleton]
      ext e <;> simp [ColoredLayer.empty]
    have hmap : (indexBlocksSucc m (fun _ ↦ LayerOp.tensor)).map
        (fun B ↦ mergeBlock G (B.map (Fin.succEmb (m + 1)))) =
        (indexBlocksSucc m (fun _ ↦ LayerOp.tensor)).map
          (mergeBlock (fun i : Fin (m + 1) ↦ G i.succ)) := by
      refine List.map_congr_left fun B _ ↦ ?_
      simp only [mergeBlock]
      rw [Finset.fold_map]
      rfl
    change (({0} :: (indexBlocksSucc m (fun _ ↦ LayerOp.tensor)).map
        (Finset.map (Fin.succEmb (m + 1)))).map (mergeBlock G)) = List.ofFn G
    rw [List.map_cons, List.map_map, h0]
    change G 0 :: (indexBlocksSucc m (fun _ ↦ LayerOp.tensor)).map
        (fun B ↦ mergeBlock G (B.map (Fin.succEmb (m + 1)))) = List.ofFn G
    rw [hmap, eval_allTensor_succ m (fun i ↦ G i.succ)]
    exact List.ofFn_succ.symm

/-- Evaluating all-$\otimes$ concatenation yields `[G 0, ..., G (k - 1)]`. -/
theorem eval_allTensor {V C : Type*} [DecidableEq V] [DecidableEq C] :
    ∀ {k : ℕ} (G : Fin k → ColoredLayer V C),
      eval (⟨fun _ ↦ LayerOp.tensor⟩ : MultilayerConcat G) = List.ofFn G
  | 0, _ => rfl
  | n + 1, G => eval_allTensor_succ n G

/-- When all component layers have nonempty, pairwise disjoint color sets (e.g. distinct
1-colored layers), evaluation into `List (ColoredLayer V C)` is injective on $\bigcirc G(k)$. -/
theorem eval_injective_of_disjoint_colors {V C : Type*} [DecidableEq V] [DecidableEq C]
    {k : ℕ} {G : Fin k → ColoredLayer V C}
    (hne : ∀ i : Fin k, (G i).usedColors.Nonempty)
    (hdisj : Pairwise (fun i j ↦ Disjoint (G i).usedColors (G j).usedColors)) :
    Function.Injective (eval : MultilayerConcat G → List (ColoredLayer V C)) := by
  intro x y hxy
  have hcol : x.evalBlocks.map (fun B ↦ B.biUnion (fun i ↦ (G i).usedColors)) =
      y.evalBlocks.map (fun B ↦ B.biUnion (fun i ↦ (G i).usedColors)) := by
    have h1 := congrArg (List.map ColoredLayer.usedColors) hxy
    simp only [eval, List.map_map] at h1
    simpa only [Function.comp_def, mergeBlock_usedColors] using h1
  have hinj : Function.Injective (fun B : Finset (Fin k) ↦
      B.biUnion (fun i ↦ (G i).usedColors)) := by
    intro B₁ B₂ hB
    ext i
    constructor
    · intro hi
      rcases hne i with ⟨c, hc⟩
      have hc' : c ∈ B₂.biUnion (fun j ↦ (G j).usedColors) := by
        change c ∈ (fun B : Finset (Fin k) ↦ B.biUnion (fun j ↦ (G j).usedColors)) B₂
        rw [← hB]
        exact Finset.mem_biUnion.mpr ⟨i, hi, hc⟩
      rcases Finset.mem_biUnion.mp hc' with ⟨j, hj, hcj⟩
      by_cases hij : i = j
      · exact hij ▸ hj
      · exact absurd hcj (Finset.disjoint_left.mp (hdisj hij) hc)
    · intro hi
      rcases hne i with ⟨c, hc⟩
      have hc' : c ∈ B₁.biUnion (fun j ↦ (G j).usedColors) := by
        change c ∈ (fun B : Finset (Fin k) ↦ B.biUnion (fun j ↦ (G j).usedColors)) B₁
        rw [hB]
        exact Finset.mem_biUnion.mpr ⟨i, hi, hc⟩
      rcases Finset.mem_biUnion.mp hc' with ⟨j, hj, hcj⟩
      by_cases hij : i = j
      · exact hij ▸ hj
      · exact absurd hcj (Finset.disjoint_left.mp (hdisj hij) hc)
  have hblocks : x.evalBlocks = y.evalBlocks := List.map_injective_iff.mpr hinj hcol
  ext i
  exact congrFun (indexBlocksAux_injective k hblocks) i

end Eval

end MultilayerConcat

/-! ### Permutation-closed concatenation space $MG^{\otimes C}$ -/

/-- The permutation-closed multilayer concatenation space $MG^{\otimes C}$ for a $k$-tuple
of layers `G : Fin k → ColoredLayer V C`. Elements are ordered lists of nonempty, pairwise disjoint
$\odot$-blocks partitioning `Fin k`. -/
@[ext]
structure PermConcat {V C : Type*} {k : ℕ} (G : Fin k → ColoredLayer V C) where
  /-- Ordered list of $\odot$-blocks separated by $\otimes$. -/
  blocks : List (Finset (Fin k))
  /-- Every $\odot$-block is nonempty. -/
  nonempty_of_mem : ∀ B ∈ blocks, B.Nonempty
  /-- Distinct $\odot$-blocks are disjoint. -/
  pairwise_disjoint : blocks.Pairwise Disjoint
  /-- The blocks cover all layers `Fin k`. -/
  biUnion_eq_univ : blocks.toFinset.biUnion id = Finset.univ

namespace PermConcat

section Core

variable {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}

/-- Decidable equality on `PermConcat G` induced by `blocks`. -/
instance : DecidableEq (PermConcat G) := fun a b ↦
  decidable_of_iff (a.blocks = b.blocks) ⟨fun h ↦ PermConcat.ext h, fun h ↦ congrArg blocks h⟩

/-- Evaluate a `PermConcat G` element into a list of merged `ColoredLayer`s. -/
def eval [DecidableEq V] [DecidableEq C] (x : PermConcat G) : List (ColoredLayer V C) :=
  x.blocks.map (MultilayerConcat.mergeBlock G)

/-- The canonical embedding $\bigcirc G(k) \hookrightarrow MG^{\otimes C}$ sending a fixed-order
concatenation to its ordered list of $\odot$-blocks. -/
def ofMultilayerConcat (x : MultilayerConcat G) : PermConcat G where
  blocks := x.evalBlocks
  nonempty_of_mem _ h := MultilayerConcat.indexBlocksAux_nonempty_of_mem k x.ops h
  pairwise_disjoint := MultilayerConcat.indexBlocksAux_pairwise_disjoint k x.ops
  biUnion_eq_univ := MultilayerConcat.indexBlocksAux_biUnion k x.ops

/-- `ofMultilayerConcat` preserves layer evaluation. -/
@[simp, grind =]
theorem eval_ofMultilayerConcat [DecidableEq V] [DecidableEq C] (x : MultilayerConcat G) :
    (ofMultilayerConcat x).eval = x.eval := rfl

end Core

end PermConcat

/-- The canonical injection $\bigcirc G(k) \hookrightarrow MG^{\otimes C}$. -/
def MultilayerConcat.toPermConcat {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C} :
    MultilayerConcat G ↪ PermConcat G where
  toFun := PermConcat.ofMultilayerConcat
  inj' x y h := by
    have hblocks : x.evalBlocks = y.evalBlocks := congrArg PermConcat.blocks h
    ext i
    exact congrFun (MultilayerConcat.indexBlocksAux_injective k hblocks) i

/-! ### Section 1 Examples: Example 1 ($k = 3$) and TikZ $\odot$ Example -/

section Examples

/-- Exhaustive list of the $13$ ordered $\odot$-partitions of `Fin 3` in $MG^{\otimes C}$. -/
def perm3Blocks : List (List (Finset (Fin 3))) :=
  [ [{0}, {1}, {2}], [{0}, {2}, {1}], [{1}, {0}, {2}],
    [{1}, {2}, {0}], [{2}, {0}, {1}], [{2}, {1}, {0}],
    [{0, 1}, {2}], [{0, 2}, {1}], [{1, 2}, {0}],
    [{0}, {1, 2}], [{1}, {0, 2}], [{2}, {0, 1}],
    [{0, 1, 2}] ]

private theorem perm3_pair_mem (B₁ B₂ : Finset (Fin 3)) (h1 : B₁.Nonempty) (h2 : B₂.Nonempty)
    (hdj : Disjoint B₁ B₂) (hcov : B₁ ∪ B₂ = Finset.univ) : [B₁, B₂] ∈ perm3Blocks := by
  have hcard : B₁.card + B₂.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdj, hcov, Finset.card_univ, Fintype.card_fin]
  have hc1 : 1 ≤ B₁.card := h1.card_pos
  have hc2 : 1 ≤ B₂.card := h2.card_pos
  have hcases : (B₁.card = 1 ∧ B₂.card = 2) ∨ (B₁.card = 2 ∧ B₂.card = 1) := by omega
  rcases hcases with ⟨h11, _⟩ | ⟨_, h21⟩
  · rcases Finset.card_eq_one.mp h11 with ⟨a, rfl⟩
    have hB₂ : B₂ = Finset.univ \ {a} := by
      ext x
      have hx : x ∈ ({a} : Finset (Fin 3)) ∪ B₂ := hcov ▸ Finset.mem_univ x
      have hna : x ∈ ({a} : Finset (Fin 3)) → x ∉ B₂ :=
        fun hxa ↦ Finset.disjoint_left.mp hdj hxa
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hx hna ⊢
      exact ⟨fun hxb ↦ fun hxa ↦ hna hxa hxb, fun hxa ↦ hx.resolve_left hxa⟩
    subst hB₂
    clear h1 h2 hdj hcov hcard hc1 hc2 h11
    revert a
    decide
  · rcases Finset.card_eq_one.mp h21 with ⟨a, rfl⟩
    have hB₁ : B₁ = Finset.univ \ {a} := by
      ext x
      have hx : x ∈ B₁ ∪ ({a} : Finset (Fin 3)) := hcov ▸ Finset.mem_univ x
      have hna : x ∈ ({a} : Finset (Fin 3)) → x ∉ B₁ :=
        fun hxa ↦ Finset.disjoint_right.mp hdj hxa
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hx hna ⊢
      exact ⟨fun hxb ↦ fun hxa ↦ hna hxa hxb, fun hxa ↦ hx.resolve_right hxa⟩
    subst hB₁
    clear h1 h2 hdj hcov hcard hc1 hc2 h21
    revert a
    decide

private theorem perm3_triple_mem (B₁ B₂ B₃ : Finset (Fin 3)) (h1 : B₁.Nonempty)
    (h2 : B₂.Nonempty) (h3 : B₃.Nonempty) (h12 : Disjoint B₁ B₂) (h13 : Disjoint B₁ B₃)
    (h23 : Disjoint B₂ B₃) (hcov : B₁ ∪ (B₂ ∪ B₃) = Finset.univ) :
    [B₁, B₂, B₃] ∈ perm3Blocks := by
  have h1_23 : Disjoint B₁ (B₂ ∪ B₃) := Finset.disjoint_union_right.mpr ⟨h12, h13⟩
  have hcard : B₁.card + (B₂.card + B₃.card) = 3 := by
    rw [← Finset.card_union_of_disjoint h23, ← Finset.card_union_of_disjoint h1_23, hcov,
      Finset.card_univ, Fintype.card_fin]
  have hc1 : 1 ≤ B₁.card := h1.card_pos
  have hc2 : 1 ≤ B₂.card := h2.card_pos
  have hc3 : 1 ≤ B₃.card := h3.card_pos
  have h11 : B₁.card = 1 := by omega
  have h21 : B₂.card = 1 := by omega
  have h31 : B₃.card = 1 := by omega
  rcases Finset.card_eq_one.mp h11 with ⟨a, rfl⟩
  rcases Finset.card_eq_one.mp h21 with ⟨b, rfl⟩
  rcases Finset.card_eq_one.mp h31 with ⟨c, rfl⟩
  have hab : a ≠ b := by simpa using h12
  have hac : a ≠ c := by simpa using h13
  have hbc : b ≠ c := by simpa using h23
  clear h1 h2 h3 h12 h13 h23 hcov h1_23 hcard hc1 hc2 hc3 h11 h21 h31
  revert a b c hab hac hbc
  decide

private theorem perm3_four_false (B₁ B₂ B₃ B₄ : Finset (Fin 3)) (h1 : B₁.Nonempty)
    (h2 : B₂.Nonempty) (h3 : B₃.Nonempty) (h4 : B₄.Nonempty) (h12 : Disjoint B₁ B₂)
    (h13 : Disjoint B₁ B₃) (h14 : Disjoint B₁ B₄) (h23 : Disjoint B₂ B₃)
    (h24 : Disjoint B₂ B₄) (h34 : Disjoint B₃ B₄) : False := by
  have h3_4 : Disjoint B₃ B₄ := h34
  have h2_34 : Disjoint B₂ (B₃ ∪ B₄) := Finset.disjoint_union_right.mpr ⟨h23, h24⟩
  have h1_234 : Disjoint B₁ (B₂ ∪ (B₃ ∪ B₄)) :=
    Finset.disjoint_union_right.mpr ⟨h12, Finset.disjoint_union_right.mpr ⟨h13, h14⟩⟩
  have hcard : (B₁ ∪ (B₂ ∪ (B₃ ∪ B₄))).card =
      B₁.card + B₂.card + B₃.card + B₄.card := by
    rw [Finset.card_union_of_disjoint h1_234, Finset.card_union_of_disjoint h2_34,
      Finset.card_union_of_disjoint h3_4]
    omega
  have hle : (B₁ ∪ (B₂ ∪ (B₃ ∪ B₄))).card ≤ 3 := by
    simpa using Finset.card_le_univ (B₁ ∪ (B₂ ∪ (B₃ ∪ B₄)))
  have hc1 : 1 ≤ B₁.card := h1.card_pos
  have hc2 : 1 ≤ B₂.card := h2.card_pos
  have hc3 : 1 ≤ B₃.card := h3.card_pos
  have hc4 : 1 ≤ B₄.card := h4.card_pos
  omega

/-- Every `PermConcat G` ($k = 3$) has underlying block list in `perm3Blocks`. -/
theorem mem_perm3Blocks_of_blocks {V C : Type*} {G : Fin 3 → ColoredLayer V C}
    (x : PermConcat G) : x.blocks ∈ perm3Blocks := by
  rcases x with ⟨bs, hne, hdisj, hcov⟩
  dsimp only
  match bs with
  | [] =>
    have h0 : (0 : Fin 3) ∈ ([] : List (Finset (Fin 3))).toFinset.biUnion id := by
      rw [hcov]; exact Finset.mem_univ 0
    simp at h0
  | [B₁] =>
    have h1 : B₁ = Finset.univ := by
      simpa [List.toFinset_cons] using hcov
    subst h1
    decide
  | [B₁, B₂] =>
    have hcov' : B₁ ∪ B₂ = Finset.univ := by
      simpa [List.toFinset_cons, Finset.biUnion_insert, Finset.union_empty] using hcov
    exact perm3_pair_mem B₁ B₂
      (hne B₁ List.mem_cons_self)
      (hne B₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      ((List.pairwise_cons.mp hdisj).1 B₂ List.mem_cons_self)
      hcov'
  | [B₁, B₂, B₃] =>
    have hcov' : B₁ ∪ (B₂ ∪ B₃) = Finset.univ := by
      simpa [List.toFinset_cons, Finset.biUnion_insert, Finset.union_empty, Finset.union_assoc]
        using hcov
    exact perm3_triple_mem B₁ B₂ B₃
      (hne B₁ (by simp))
      (hne B₂ (by simp))
      (hne B₃ (by simp))
      ((List.pairwise_cons.mp hdisj).1 B₂ (by simp))
      ((List.pairwise_cons.mp hdisj).1 B₃ (by simp))
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).1 B₃ (by simp))
      hcov'
  | B₁ :: B₂ :: B₃ :: B₄ :: _ =>
    rcases List.pairwise_cons.mp hdisj with ⟨h1, hdj2⟩
    rcases List.pairwise_cons.mp hdj2 with ⟨h2, hdj3⟩
    rcases List.pairwise_cons.mp hdj3 with ⟨h3, _⟩
    exact False.elim (perm3_four_false B₁ B₂ B₃ B₄
      (hne B₁ (by simp))
      (hne B₂ (by simp))
      (hne B₃ (by simp))
      (hne B₄ (by simp))
      (h1 B₂ (by simp))
      (h1 B₃ (by simp))
      (h1 B₄ (by simp))
      (h2 B₃ (by simp))
      (h2 B₄ (by simp))
      (h3 B₄ (by simp)))

/-- Finite set of all $13$ ordered $\odot$-partitions of `Fin 3`. -/
def perm3Finset : Finset (List (Finset (Fin 3))) := perm3Blocks.toFinset

/-- Explicit equivalence between $MG^{\otimes C}$ ($k = 3$) and `perm3Finset`. -/
def perm3Equiv {V C : Type*} (G : Fin 3 → ColoredLayer V C) :
    PermConcat G ≃ {l : List (Finset (Fin 3)) // l ∈ perm3Finset} where
  toFun x := ⟨x.blocks, List.mem_toFinset.mpr (mem_perm3Blocks_of_blocks x)⟩
  invFun l :=
    { blocks := l.1
      nonempty_of_mem := by
        have hm : l.1 ∈ perm3Blocks := List.mem_toFinset.mp l.2
        revert l hm
        decide
      pairwise_disjoint := by
        have hm : l.1 ∈ perm3Blocks := List.mem_toFinset.mp l.2
        revert l hm
        decide
      biUnion_eq_univ := by
        have hm : l.1 ∈ perm3Blocks := List.mem_toFinset.mp l.2
        revert l hm
        decide }
  left_inv _ := by ext; rfl
  right_inv _ := rfl

/-- `Fintype` instance for `PermConcat G` at `k = 3`. -/
instance instFintypePermConcatThree {V C : Type*} (G : Fin 3 → ColoredLayer V C) :
    Fintype (PermConcat G) :=
  Fintype.ofEquiv {l : List (Finset (Fin 3)) // l ∈ perm3Finset} (perm3Equiv G).symm

/-- Example 1 (`ex1`): for $k = 3$ layers, $MG^{\otimes C}$ contains exactly $13$
concatenations (6 all-$\otimes$, 6 single-$\odot$, and 1 all-$\odot$). -/
theorem ex1_perm_concat_card {V C : Type*} (G : Fin 3 → ColoredLayer V C) :
    Fintype.card (PermConcat G) = 13 := by
  have h13 : perm3Finset.card = 13 := by decide
  rw [Fintype.card_congr (perm3Equiv G), Fintype.card_coe, h13]

/-- First layer $G$ in the Section 1 TikZ $\odot$ example: nodes `{0, 1, 2}` (1-indexed 1, 2, 3),
blue (`0`) edges at `{0, 1}` (mult 2) and `{1, 2}` (mult 1), red (`1`) edge at `{0, 1}` (mult 1).
Colors are `0 = blue`, `1 = red`, `2 = green`, `3 = yellow`. -/
def exTikzLayerG : ColoredLayer (Fin 4) (Fin 4) where
  verts := {0, 1, 2}
  edges := {s(0, 1), s(1, 2)}
  mult e := if e = s(0, 1) then 3 else if e = s(1, 2) then 1 else 0
  col e := if e = s(0, 1) then {0, 1} else if e = s(1, 2) then {0} else ∅
  mem_edges_iff e := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all
  ends_mem_verts e he v hv := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> revert v hv <;> decide
  col_eq_empty_of_not_mem e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    simp [he.1, he.2]

/-- Second layer $H$ in the Section 1 TikZ $\odot$ example: nodes `{0, 1, 2, 3}` (1-indexed
1, 2, 3, 4), green (`2`) at `{0, 1}` and `{2, 3}`, yellow (`3`) at `{0, 2}` and `{2, 3}`. -/
def exTikzLayerH : ColoredLayer (Fin 4) (Fin 4) where
  verts := {0, 1, 2, 3}
  edges := {s(0, 1), s(0, 2), s(2, 3)}
  mult e := if e = s(0, 1) then 1 else if e = s(0, 2) then 1 else if e = s(2, 3) then 2 else 0
  col e := if e = s(0, 1) then {2} else if e = s(0, 2) then {3} else if e = s(2, 3) then {2, 3}
    else ∅
  mem_edges_iff e := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all
  ends_mem_verts e he v hv := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> revert v hv <;> decide
  col_eq_empty_of_not_mem e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    simp [he.1, he.2.1, he.2.2]

/-- The merged layer $G \odot H$ in the Section 1 TikZ example. -/
def exOdotMerge : ColoredLayer (Fin 4) (Fin 4) :=
  ColoredLayer.merge exTikzLayerG exTikzLayerH

/-- Verification of the TikZ example's node count $n + m - p = 3 + 4 - 3 = 4$. -/
theorem ex_odot_merge_verts_card : exOdotMerge.verts.card = 4 := by
  decide

/-- Verification of the TikZ example's color count $s + q - r = 2 + 2 - 0 = 4$. -/
theorem ex_odot_merge_used_colors_card : exOdotMerge.usedColors.card = 4 := by
  decide

/-- Verification that edge `{1, 2}` (`s(0, 1)`) has total multiplicity $4$ (2 blue, 1 red,
1 green) in $G \odot H$. -/
theorem ex_odot_merge_mult_01 : exOdotMerge.mult s(0, 1) = 4 := by
  decide

end Examples

end Papers.arxiv_2308_16630
