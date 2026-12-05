/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josua Illian, Li Li, "Gr\"obner bases for
   bipartite determinantal ideals", arXiv:2305.01724 (v3), https://arxiv.org/abs/2305.01724v3, DOI:
   https://doi.org/10.1080/00927872.2024.2372686. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Ring

/-!
# Bipartite quivers, determinantal ideals, and diagonal leading terms

This file formalizes the core objects and diagonal leading-term infrastructure for bipartite
determinantal ideals:

1. **Bipartite quivers and variable matrices:** A finite bipartite quiver `Q` with vertex set
   `Fin Q.numVertices` partitioned into sources (`Q.isSink v = false`) and sinks
   (`Q.isSink v = true`), arrows `h_k : Q.src k → Q.tgt k`, and a dimension vector
   `m : Fin Q.numVertices → ℕ`. Indeterminates are indexed by the finite lattice
   `LatticePoint Q m` of triples `(k, i, j)` with `k : Fin Q.numArrows`, `i : Fin (m (Q.tgt k))`,
   and `j : Fin (m (Q.src k))`. For each vertex `γ`, the concatenated variable matrix
   `vertexMatrix Q m K γ` (horizontally concatenating incoming blocks at a sink, vertically
   concatenating outgoing blocks at a source) is realized via the injective embedding
   `phi Q m γ : RowIdx Q m γ × ColIdx Q m γ → LatticePoint Q m`.

2. **Pseudominors and bipartite determinantal ideals:** Pseudosubmatrices `pseudoSubmatrix` and
   pseudominors `pseudoMinor` for arbitrary (possibly repeated) row and column lists, triviality
   (`IsTrivialPseudoMinor`) forcing vanishing, strict minors `minorSet`, natural generators
   `naturalGenerators`, and `bipartiteDeterminantalIdeal`.

3. **Consistent lexicographic orders and diagonal leading terms:** A linear variable order `ord`
   on `LatticePoint Q m` induces a lexicographic `MonomialOrder` `lexOrder ord` in which smaller
   indices represent larger variables. Consistency (`IsConsistentWith`, `IsConsistentOrder`)
   requires variables to decrease left-to-right and top-to-bottom in every `vertexMatrix`. The
   canonical reading-by-page order `canonicalOrder Q m` is consistent. Every strict minor of `A_γ`
   has its main diagonal product as leading term (with leading coefficient `1`) under any
   lexicographic order consistent with `A_γ`. Moreover, strict `u`-minors of `A_γ` are in
   bijection with `u`-element subsets of `Set.range (phi Q m γ)` whose preimages are pairwise in
   NW-SE position (`IsNWSE`).

4. **Concrete examples:** The 4-vertex, 8-arrow bipartite quiver with `m = (4, 4, 3, 3)` and
   `u = (1, 1, 1, 1)`, and the single-arrow `3 × 3` S-polynomial identity.

## Main declarations

* `Papers.arxiv_2305_01724.BipartiteQuiver`: finite bipartite quiver with source/sink partition.
* `Papers.arxiv_2305_01724.LatticePoint`: lattice of variable indices `(page, row, col)`.
* `Papers.arxiv_2305_01724.RowIdx`, `Papers.arxiv_2305_01724.ColIdx`,
  `Papers.arxiv_2305_01724.card_rowIdx_sink`, `Papers.arxiv_2305_01724.card_colIdx_sink`,
  `Papers.arxiv_2305_01724.card_rowIdx_source`, `Papers.arxiv_2305_01724.card_colIdx_source`,
  `Papers.arxiv_2305_01724.phi`, `Papers.arxiv_2305_01724.vertexMatrix`: `A_γ` (`a_γ × b_γ`).
* `Papers.arxiv_2305_01724.pseudoSubmatrix`, `Papers.arxiv_2305_01724.pseudoMinor`,
  `Papers.arxiv_2305_01724.IsTrivialPseudoMinor`, `Papers.arxiv_2305_01724.minorSet`,
  `Papers.arxiv_2305_01724.naturalGenerators`,
  `Papers.arxiv_2305_01724.bipartiteDeterminantalIdeal`.
* `Papers.arxiv_2305_01724.IsConsistentWith`, `Papers.arxiv_2305_01724.IsConsistentOrder`,
  `Papers.arxiv_2305_01724.canonicalOrder`, `Papers.arxiv_2305_01724.lexOrder`.
* `Papers.arxiv_2305_01724.degree_pseudoMinor`,
  `Papers.arxiv_2305_01724.leadingCoeff_pseudoMinor`,
  `Papers.arxiv_2305_01724.leadingTerm_pseudoMinor`,
  `Papers.arxiv_2305_01724.pseudoMinor_ne_zero`,
  `Papers.arxiv_2305_01724.pseudoMinor_eq_of_degree_eq`,
  `Papers.arxiv_2305_01724.existsUnique_minor_of_nwse`.
* `Papers.arxiv_2305_01724.fourVertexQuiver`, `Papers.arxiv_2305_01724.singleArrowQuiver`:
  concrete intended-domain examples.

## Source correspondence

Corresponds to `arXiv:2305.01724v3` (`main.tex`), Section 1 and
Sections 2.1–2.3:
* Definition  → `BipartiteQuiver`, `vertexMatrix`,
  `card_rowIdx_sink`, `card_colIdx_sink`, `card_rowIdx_source`, `card_colIdx_source` (explicit
  `a_γ × b_γ` matrix sizes), `minorSet`, `naturalGenerators`, `bipartiteDeterminantalIdeal`.
* Section 1 4-vertex example → `fourVertexQuiver`, `fourVertexDim`,
  `fourVertexRank` (using the 4-vertex rank vector `(1, 1, 1, 1)` giving all `2 × 2` minors of
  `A_1, ..., A_4`, matching the matrix display; the source prints `u_1 = ... = u_8 = 1`).
* Definition  and diagonal-order remark → `IsConsistentWith`, `IsConsistentOrder`,
  `IsNWSE`, `canonicalOrder`, `isConsistentOrder_canonicalOrder`, `degree_pseudoMinor`,
  `leadingCoeff_pseudoMinor`, `leadingTerm_pseudoMinor`.
* Definition  (lattice and embeddings) → `LatticePoint`, `phi`, `phi_injective`.
* Example  → `singleArrowQuiver`, `example1_sPoly_identity`.
* Definition  → `pseudoSubmatrix`, `pseudoMinor`, `IsTrivialPseudoMinor`,
  `pseudoMinor_eq_zero_of_isTrivial`.

## Formalization notes

At `main.tex:149`, source prints `(m_α, m_{t(h)})` for source vertex `β`; `card_rowIdx_source`
and `card_colIdx_source` formalize the intended `(∑_{s(h)=β} m_{t(h)}, m_β)` matrix sizes.
-/

@[expose] public section

namespace Papers.arxiv_2305_01724

open MvPolynomial Finset
open scoped MonomialOrder

/-! ### Bipartite quivers and lattice points -/

/-- A finite bipartite quiver with vertex set `Fin numVertices` partitioned into sources
(`isSink v = false`) and sinks (`isSink v = true`), and `numArrows` arrows from sources to sinks. -/
structure BipartiteQuiver where
  /-- Number of vertices `d`. -/
  numVertices : ℕ
  /-- Number of arrows `r`. -/
  numArrows : ℕ
  /-- Partition of vertices: `true` for sinks, `false` for sources. -/
  isSink : Fin numVertices → Bool
  /-- Source vertex of each arrow. -/
  src : Fin numArrows → Fin numVertices
  /-- Target vertex of each arrow. -/
  tgt : Fin numArrows → Fin numVertices
  /-- Every arrow originates at a source vertex. -/
  src_not_sink : ∀ k, isSink (src k) = false
  /-- Every arrow terminates at a sink vertex. -/
  tgt_is_sink : ∀ k, isSink (tgt k) = true

namespace BipartiteQuiver

/-- No arrow in a bipartite quiver is a self-loop. -/
theorem src_ne_tgt (Q : BipartiteQuiver) (k : Fin Q.numArrows) : Q.src k ≠ Q.tgt k := by
  intro h
  have h1 := Q.src_not_sink k
  rw [h, Q.tgt_is_sink k] at h1
  exact Bool.noConfusion h1

end BipartiteQuiver

/-- A lattice point `(page, row, col)` indexing a variable `x^{(k)}_{ij}` in the book of variable
matrices `X^{(1)}, ..., X^{(r)}` attached to a bipartite quiver `Q` and dimension vector `m`. -/
structure LatticePoint (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) where
  /-- Arrow / page index `k`. -/
  page : Fin Q.numArrows
  /-- Row index `i` in `X^{(k)}`, ranging over `Fin (m (Q.tgt page))`. -/
  row : Fin (m (Q.tgt page))
  /-- Column index `j` in `X^{(k)}`, ranging over `Fin (m (Q.src page))`. -/
  col : Fin (m (Q.src page))
deriving DecidableEq

namespace LatticePoint

variable {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}

/-- Extensionality for lattice points via page and natural-number coordinates. -/
theorem ext_val {p q : LatticePoint Q m} (hp : p.page = q.page)
    (hr : p.row.val = q.row.val) (hc : p.col.val = q.col.val) : p = q := by
  cases p; cases q; dsimp at hp hr hc; subst hp
  have hr' := Fin.ext hr; have hc' := Fin.ext hc; subst hr'; subst hc'; rfl

/-- Equivalence between `LatticePoint Q m` and the dependent sigma type of page, row, and column
indices. -/
def sigmaEquiv (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) :
    LatticePoint Q m ≃ (k : Fin Q.numArrows) × (Fin (m (Q.tgt k)) × Fin (m (Q.src k))) where
  toFun p := ⟨p.page, p.row, p.col⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv p := by cases p; rfl
  right_inv s := by rcases s with ⟨k, r, c⟩; rfl

/-- Finite type instance on `LatticePoint Q m`. -/
instance instFintype (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) :
    Fintype (LatticePoint Q m) :=
  Fintype.ofEquiv _ (sigmaEquiv Q m).symm

/-- Embedding of lattice points into the lexicographically ordered triple `(page, row, col)`. -/
def toTriple (p : LatticePoint Q m) : Fin Q.numArrows ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (p.page, toLex (p.row.val, p.col.val))

theorem toTriple_injective : Function.Injective (toTriple (Q := Q) (m := m)) := by
  intro p q h
  have h1 := Prod.ext_iff.mp (toLex.injective h)
  have h2 := Prod.ext_iff.mp (toLex.injective h1.2)
  exact ext_val h1.1 h2.1 h2.2

end LatticePoint

/-- The canonical consistent linear order on `LatticePoint Q m`, comparing page first, then row,
then column. In the induced lexicographic monomial order, smaller lattice points correspond to
larger variables, so `x^{(s)}_{ij} > x^{(t)}_{kl}` whenever `s < t`, and reading order applies
within each page. -/
@[instance_reducible]
def canonicalOrder (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) :
    LinearOrder (LatticePoint Q m) :=
  LinearOrder.lift' LatticePoint.toTriple LatticePoint.toTriple_injective

/-- Default `LinearOrder` instance on `LatticePoint Q m` given by `canonicalOrder`. -/
instance instLinearOrderLatticePoint (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) :
    LinearOrder (LatticePoint Q m) :=
  canonicalOrder Q m

theorem canonicalOrder_lt_iff {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    {p q : LatticePoint Q m} :
    (canonicalOrder Q m).lt p q ↔
      p.page < q.page ∨
        (p.page = q.page ∧ (p.row.val < q.row.val ∨
          (p.row.val = q.row.val ∧ p.col.val < q.col.val))) := by
  change LatticePoint.toTriple p < LatticePoint.toTriple q ↔ _
  simp [LatticePoint.toTriple, Prod.Lex.lt_iff]

/-! ### Incoming/outgoing arrows, vertex matrix indices, and the embedding `φ_γ` -/

/-- The finset of arrows terminating at vertex `γ`. -/
def inArrowFinset (Q : BipartiteQuiver) (γ : Fin Q.numVertices) : Finset (Fin Q.numArrows) :=
  Finset.univ.filter fun k ↦ Q.tgt k = γ

/-- Number of arrows terminating at vertex `γ`. -/
abbrev inArrowsCard (Q : BipartiteQuiver) (γ : Fin Q.numVertices) : ℕ :=
  (inArrowFinset Q γ).card

/-- Strictly increasing enumeration of the arrows terminating at vertex `γ`. -/
def inArrows (Q : BipartiteQuiver) (γ : Fin Q.numVertices) :
    Fin (inArrowsCard Q γ) ↪o Fin Q.numArrows :=
  (inArrowFinset Q γ).orderEmbOfFin rfl

theorem tgt_inArrows (Q : BipartiteQuiver) (γ : Fin Q.numVertices)
    (i : Fin (inArrowsCard Q γ)) : Q.tgt (inArrows Q γ i) = γ := by
  have hmem : inArrows Q γ i ∈ inArrowFinset Q γ :=
    Finset.orderEmbOfFin_mem (inArrowFinset Q γ) rfl i
  simpa [inArrowFinset] using hmem

theorem inArrows_strictMono (Q : BipartiteQuiver) (γ : Fin Q.numVertices) :
    StrictMono (inArrows Q γ) :=
  (inArrows Q γ).strictMono

theorem exists_inArrows_eq {Q : BipartiteQuiver} {γ : Fin Q.numVertices}
    {k : Fin Q.numArrows} (hk : Q.tgt k = γ) : ∃ i, inArrows Q γ i = k := by
  have hmem : k ∈ (inArrowFinset Q γ : Set (Fin Q.numArrows)) := by simp [inArrowFinset, hk]
  rw [← Finset.range_orderEmbOfFin (inArrowFinset Q γ) rfl] at hmem
  exact hmem

/-- The finset of arrows originating at vertex `γ`. -/
def outArrowFinset (Q : BipartiteQuiver) (γ : Fin Q.numVertices) : Finset (Fin Q.numArrows) :=
  Finset.univ.filter fun k ↦ Q.src k = γ

/-- Number of arrows originating at vertex `γ`. -/
abbrev outArrowsCard (Q : BipartiteQuiver) (γ : Fin Q.numVertices) : ℕ :=
  (outArrowFinset Q γ).card

/-- Strictly increasing enumeration of the arrows originating at vertex `γ`. -/
def outArrows (Q : BipartiteQuiver) (γ : Fin Q.numVertices) :
    Fin (outArrowsCard Q γ) ↪o Fin Q.numArrows :=
  (outArrowFinset Q γ).orderEmbOfFin rfl

theorem src_outArrows (Q : BipartiteQuiver) (γ : Fin Q.numVertices)
    (i : Fin (outArrowsCard Q γ)) : Q.src (outArrows Q γ i) = γ := by
  have hmem : outArrows Q γ i ∈ outArrowFinset Q γ :=
    Finset.orderEmbOfFin_mem (outArrowFinset Q γ) rfl i
  simpa [outArrowFinset] using hmem

theorem outArrows_strictMono (Q : BipartiteQuiver) (γ : Fin Q.numVertices) :
    StrictMono (outArrows Q γ) :=
  (outArrows Q γ).strictMono

theorem exists_outArrows_eq {Q : BipartiteQuiver} {γ : Fin Q.numVertices}
    {k : Fin Q.numArrows} (hk : Q.src k = γ) : ∃ i, outArrows Q γ i = k := by
  have hmem : k ∈ (outArrowFinset Q γ : Set (Fin Q.numArrows)) := by simp [outArrowFinset, hk]
  rw [← Finset.range_orderEmbOfFin (outArrowFinset Q γ) rfl] at hmem
  exact hmem

/-- Column index of `A_γ` for a sink vertex `γ`: an incoming arrow position `arrowIdx` together
with a column index in the corresponding variable block `X^{(k)}`. -/
structure SinkColIdx (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) where
  /-- Position of the incoming arrow among the sorted arrows targeting `γ`. -/
  arrowIdx : Fin (inArrowsCard Q γ)
  /-- Column index within the block `X^{(inArrows Q γ arrowIdx)}`. -/
  col : Fin (m (Q.src (inArrows Q γ arrowIdx)))
deriving DecidableEq

namespace SinkColIdx

variable {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {γ : Fin Q.numVertices}

/-- Extensionality for `SinkColIdx` via arrow position and natural-number column index. -/
theorem ext_val {a b : SinkColIdx Q m γ} (ha : a.arrowIdx = b.arrowIdx)
    (hc : a.col.val = b.col.val) : a = b := by
  cases a; cases b; dsimp at ha hc; subst ha
  have hc' := Fin.ext hc; subst hc'; rfl

/-- Equivalence between `SinkColIdx Q m γ` and the sigma type of incoming arrow positions and
column indices. -/
def sigmaEquiv (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices) :
    SinkColIdx Q m γ ≃ (i : Fin (inArrowsCard Q γ)) × Fin (m (Q.src (inArrows Q γ i))) where
  toFun c := ⟨c.arrowIdx, c.col⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv c := by cases c; rfl
  right_inv s := by rcases s with ⟨i, c⟩; rfl

/-- Finite type instance on `SinkColIdx Q m γ`. -/
instance instFintype (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : Fintype (SinkColIdx Q m γ) :=
  Fintype.ofEquiv _ (sigmaEquiv Q m γ).symm

/-- Embedding of `SinkColIdx` into the lexicographically ordered pair `(arrowIdx, col)`. -/
def toPair (c : SinkColIdx Q m γ) : Fin (inArrowsCard Q γ) ×ₗ ℕ :=
  toLex (c.arrowIdx, c.col.val)

theorem toPair_injective : Function.Injective (toPair (Q := Q) (m := m) (γ := γ)) := by
  intro a b h
  have h1 := Prod.ext_iff.mp (toLex.injective h)
  exact ext_val h1.1 h1.2

/-- Left-to-right linear order on `SinkColIdx Q m γ` across blocks and within each block. -/
instance instLinearOrder (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : LinearOrder (SinkColIdx Q m γ) :=
  LinearOrder.lift' toPair toPair_injective

theorem lt_iff {a b : SinkColIdx Q m γ} :
    a < b ↔ a.arrowIdx < b.arrowIdx ∨ (a.arrowIdx = b.arrowIdx ∧ a.col.val < b.col.val) := by
  change toPair a < toPair b ↔ _
  simp [toPair, Prod.Lex.lt_iff]

end SinkColIdx

/-- Row index of `A_γ` for a source vertex `γ`: an outgoing arrow position `arrowIdx` together
with a row index in the corresponding variable block `X^{(k)}`. -/
structure SourceRowIdx (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) where
  /-- Position of the outgoing arrow among the sorted arrows originating at `γ`. -/
  arrowIdx : Fin (outArrowsCard Q γ)
  /-- Row index within the block `X^{(outArrows Q γ arrowIdx)}`. -/
  row : Fin (m (Q.tgt (outArrows Q γ arrowIdx)))
deriving DecidableEq

namespace SourceRowIdx

variable {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {γ : Fin Q.numVertices}

/-- Extensionality for `SourceRowIdx` via arrow position and natural-number row index. -/
theorem ext_val {a b : SourceRowIdx Q m γ} (ha : a.arrowIdx = b.arrowIdx)
    (hr : a.row.val = b.row.val) : a = b := by
  cases a; cases b; dsimp at ha hr; subst ha
  have hr' := Fin.ext hr; subst hr'; rfl

/-- Equivalence between `SourceRowIdx Q m γ` and the sigma type of outgoing arrow positions and
row indices. -/
def sigmaEquiv (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices) :
    SourceRowIdx Q m γ ≃ (i : Fin (outArrowsCard Q γ)) × Fin (m (Q.tgt (outArrows Q γ i))) where
  toFun r := ⟨r.arrowIdx, r.row⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv r := by cases r; rfl
  right_inv s := by rcases s with ⟨i, r⟩; rfl

/-- Finite type instance on `SourceRowIdx Q m γ`. -/
instance instFintype (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : Fintype (SourceRowIdx Q m γ) :=
  Fintype.ofEquiv _ (sigmaEquiv Q m γ).symm

/-- Embedding of `SourceRowIdx` into the lexicographically ordered pair `(arrowIdx, row)`. -/
def toPair (r : SourceRowIdx Q m γ) : Fin (outArrowsCard Q γ) ×ₗ ℕ :=
  toLex (r.arrowIdx, r.row.val)

theorem toPair_injective : Function.Injective (toPair (Q := Q) (m := m) (γ := γ)) := by
  intro a b h
  have h1 := Prod.ext_iff.mp (toLex.injective h)
  exact ext_val h1.1 h1.2

/-- Top-to-bottom linear order on `SourceRowIdx Q m γ` across blocks and within each block. -/
instance instLinearOrder (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : LinearOrder (SourceRowIdx Q m γ) :=
  LinearOrder.lift' toPair toPair_injective

theorem lt_iff {a b : SourceRowIdx Q m γ} :
    a < b ↔ a.arrowIdx < b.arrowIdx ∨ (a.arrowIdx = b.arrowIdx ∧ a.row.val < b.row.val) := by
  change toPair a < toPair b ↔ _
  simp [toPair, Prod.Lex.lt_iff]

end SourceRowIdx

/-- Row index type of the concatenated matrix `A_γ`: `Fin (m γ)` when `γ` is a sink, and
`SourceRowIdx Q m γ` when `γ` is a source. -/
abbrev RowIdx (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices) : Type :=
  Bool.rec (SourceRowIdx Q m γ) (Fin (m γ)) (Q.isSink γ)

/-- Column index type of the concatenated matrix `A_γ`: `SinkColIdx Q m γ` when `γ` is a sink,
and `Fin (m γ)` when `γ` is a source. -/
abbrev ColIdx (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices) : Type :=
  Bool.rec (Fin (m γ)) (SinkColIdx Q m γ) (Q.isSink γ)

/-- `Fintype` instance on `Bool.rec S R b`. -/
@[instance_reducible]
def fintypeBoolRec (S R : Type) [Fintype S] [Fintype R] : ∀ b : Bool, Fintype (Bool.rec S R b)
  | false => inferInstance
  | true => inferInstance

/-- `LinearOrder` instance on `Bool.rec S R b`. -/
@[instance_reducible]
def linearOrderBoolRec (S R : Type) [LinearOrder S] [LinearOrder R] :
    ∀ b : Bool, LinearOrder (Bool.rec S R b)
  | false => inferInstance
  | true => inferInstance

/-- Finite type instance on `RowIdx Q m γ`. -/
instance instFintypeRowIdx (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : Fintype (RowIdx Q m γ) :=
  fintypeBoolRec (SourceRowIdx Q m γ) (Fin (m γ)) (Q.isSink γ)

/-- Finite type instance on `ColIdx Q m γ`. -/
instance instFintypeColIdx (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : Fintype (ColIdx Q m γ) :=
  fintypeBoolRec (Fin (m γ)) (SinkColIdx Q m γ) (Q.isSink γ)

/-- Top-to-bottom linear order on `RowIdx Q m γ`. -/
instance instLinearOrderRowIdx (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : LinearOrder (RowIdx Q m γ) :=
  linearOrderBoolRec (SourceRowIdx Q m γ) (Fin (m γ)) (Q.isSink γ)

/-- Left-to-right linear order on `ColIdx Q m γ`. -/
instance instLinearOrderColIdx (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : LinearOrder (ColIdx Q m γ) :=
  linearOrderBoolRec (Fin (m γ)) (SinkColIdx Q m γ) (Q.isSink γ)

/-- Helper identifying `Bool.rec S R b` with `R` as a linear order when `b = true`. -/
def boolRecTrueOrderIso (S R : Type) [LinearOrder S] [LinearOrder R] :
    ∀ b : Bool, b = true →
      @OrderIso (Bool.rec S R b) R (linearOrderBoolRec S R b).toLE inferInstance
  | true, _ => OrderIso.refl R
  | false, h => False.elim (Bool.noConfusion h)

/-- Helper identifying `Bool.rec S R b` with `S` as a linear order when `b = false`. -/
def boolRecFalseOrderIso (S R : Type) [LinearOrder S] [LinearOrder R] :
    ∀ b : Bool, b = false →
      @OrderIso (Bool.rec S R b) S (linearOrderBoolRec S R b).toLE inferInstance
  | false, _ => OrderIso.refl S
  | true, h => False.elim (Bool.noConfusion h)

/-- Order isomorphism identifying `RowIdx Q m γ` with `Fin (m γ)` when `γ` is a sink. -/
def rowIdxSinkIso (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) {γ : Fin Q.numVertices}
    (hγ : Q.isSink γ = true) : RowIdx Q m γ ≃o Fin (m γ) :=
  boolRecTrueOrderIso (SourceRowIdx Q m γ) (Fin (m γ)) (Q.isSink γ) hγ

/-- Order isomorphism identifying `RowIdx Q m γ` with `SourceRowIdx Q m γ` when `γ` is a source. -/
def rowIdxSourceIso (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) {γ : Fin Q.numVertices}
    (hγ : Q.isSink γ = false) : RowIdx Q m γ ≃o SourceRowIdx Q m γ :=
  boolRecFalseOrderIso (SourceRowIdx Q m γ) (Fin (m γ)) (Q.isSink γ) hγ

/-- Order isomorphism identifying `ColIdx Q m γ` with `SinkColIdx Q m γ` when `γ` is a sink. -/
def colIdxSinkIso (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) {γ : Fin Q.numVertices}
    (hγ : Q.isSink γ = true) : ColIdx Q m γ ≃o SinkColIdx Q m γ :=
  boolRecTrueOrderIso (Fin (m γ)) (SinkColIdx Q m γ) (Q.isSink γ) hγ

/-- Order isomorphism identifying `ColIdx Q m γ` with `Fin (m γ)` when `γ` is a source. -/
def colIdxSourceIso (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) {γ : Fin Q.numVertices}
    (hγ : Q.isSink γ = false) : ColIdx Q m γ ≃o Fin (m γ) :=
  boolRecFalseOrderIso (Fin (m γ)) (SinkColIdx Q m γ) (Q.isSink γ) hγ

/-- For a sink `γ`, the row index type of `A_γ` has cardinality `m γ`. -/
theorem card_rowIdx_sink (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) {γ : Fin Q.numVertices}
    (hγ : Q.isSink γ = true) : Fintype.card (RowIdx Q m γ) = m γ := by
  rw [Fintype.card_congr (rowIdxSinkIso Q m hγ).toEquiv, Fintype.card_fin]

/-- For a sink `γ`, the column index type of `A_γ` has cardinality `∑_{t(h)=γ} m_{s(h)}`. -/
theorem card_colIdx_sink (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) {γ : Fin Q.numVertices}
    (hγ : Q.isSink γ = true) : Fintype.card (ColIdx Q m γ) =
      ∑ h ∈ Finset.univ.filter (fun h ↦ Q.tgt h = γ), m (Q.src h) := by
  rw [Fintype.card_congr ((colIdxSinkIso Q m hγ).toEquiv.trans (SinkColIdx.sigmaEquiv Q m γ)),
    Fintype.card_sigma]
  have h : Finset.map (inArrows Q γ).toEmbedding univ = univ.filter fun h ↦ Q.tgt h = γ :=
    Finset.map_orderEmbOfFin_univ (inArrowFinset Q γ) rfl
  simp only [Fintype.card_fin, ← h, Finset.sum_map, RelEmbedding.coe_toEmbedding]

/-- For a source `γ`, the row index type of `A_γ` has cardinality `∑_{s(h)=γ} m_{t(h)}`. -/
theorem card_rowIdx_source (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    {γ : Fin Q.numVertices} (hγ : Q.isSink γ = false) : Fintype.card (RowIdx Q m γ) =
      ∑ h ∈ Finset.univ.filter (fun h ↦ Q.src h = γ), m (Q.tgt h) := by
  rw [Fintype.card_congr ((rowIdxSourceIso Q m hγ).toEquiv.trans (SourceRowIdx.sigmaEquiv Q m γ)),
    Fintype.card_sigma]
  have h : Finset.map (outArrows Q γ).toEmbedding univ = univ.filter fun h ↦ Q.src h = γ :=
    Finset.map_orderEmbOfFin_univ (outArrowFinset Q γ) rfl
  simp only [Fintype.card_fin, ← h, Finset.sum_map, RelEmbedding.coe_toEmbedding]

/-- For a source `γ`, the column index type of `A_γ` has cardinality `m γ`. -/
theorem card_colIdx_source (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    {γ : Fin Q.numVertices} (hγ : Q.isSink γ = false) : Fintype.card (ColIdx Q m γ) = m γ := by
  rw [Fintype.card_congr (colIdxSourceIso Q m hγ).toEquiv, Fintype.card_fin]

/-- Embedding of `(Fin (m γ) × SinkColIdx Q m γ)` into `LatticePoint Q m` at a sink vertex `γ`. -/
def phiSink (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices)
    (r : Fin (m γ)) (c : SinkColIdx Q m γ) : LatticePoint Q m where
  page := inArrows Q γ c.arrowIdx
  row := r.cast (by rw [tgt_inArrows])
  col := c.col

/-- Embedding of `(SourceRowIdx Q m γ × Fin (m γ))` into `LatticePoint Q m` at a source
vertex `γ`. -/
def phiSource (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices)
    (r : SourceRowIdx Q m γ) (c : Fin (m γ)) : LatticePoint Q m where
  page := outArrows Q γ r.arrowIdx
  row := r.row
  col := c.cast (by rw [src_outArrows])

/-- The injective map `φ_γ : RowIdx Q m γ × ColIdx Q m γ → LatticePoint Q m` mapping matrix
coordinates `(p, q)` in `A_γ` to the corresponding lattice point `(k, i, j)`. -/
def phi (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices)
    (pq : RowIdx Q m γ × ColIdx Q m γ) : LatticePoint Q m :=
  if hγ : Q.isSink γ = true then
    phiSink Q m γ (rowIdxSinkIso Q m hγ pq.1) (colIdxSinkIso Q m hγ pq.2)
  else
    have hγ' : Q.isSink γ = false := Bool.eq_false_iff.mpr hγ
    phiSource Q m γ (rowIdxSourceIso Q m hγ' pq.1) (colIdxSourceIso Q m hγ' pq.2)

@[simp]
theorem phi_sink (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) {γ : Fin Q.numVertices}
    (hγ : Q.isSink γ = true) (r : RowIdx Q m γ) (c : ColIdx Q m γ) :
    phi Q m γ (r, c) = phiSink Q m γ (rowIdxSinkIso Q m hγ r) (colIdxSinkIso Q m hγ c) := by
  simp [phi, hγ]

@[simp]
theorem phi_source (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) {γ : Fin Q.numVertices}
    (hγ : Q.isSink γ = false) (r : RowIdx Q m γ) (c : ColIdx Q m γ) :
    phi Q m γ (r, c) = phiSource Q m γ (rowIdxSourceIso Q m hγ r) (colIdxSourceIso Q m hγ c) := by
  simp [phi, hγ]

theorem phiSink_injective (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) {r₁ r₂ : Fin (m γ)} {c₁ c₂ : SinkColIdx Q m γ}
    (h : phiSink Q m γ r₁ c₁ = phiSink Q m γ r₂ c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hi : c₁.arrowIdx = c₂.arrowIdx :=
    (inArrows Q γ).injective (congrArg LatticePoint.page h)
  have hr : r₁.val = r₂.val := by
    have := congrArg (fun x : LatticePoint Q m ↦ x.row.val) h
    simpa [phiSink] using this
  have hc : c₁.col.val = c₂.col.val := by
    have := congrArg (fun x : LatticePoint Q m ↦ x.col.val) h
    simpa [phiSink] using this
  exact ⟨Fin.ext hr, SinkColIdx.ext_val hi hc⟩

theorem phiSource_injective (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) {r₁ r₂ : SourceRowIdx Q m γ} {c₁ c₂ : Fin (m γ)}
    (h : phiSource Q m γ r₁ c₁ = phiSource Q m γ r₂ c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hi : r₁.arrowIdx = r₂.arrowIdx :=
    (outArrows Q γ).injective (congrArg LatticePoint.page h)
  have hr : r₁.row.val = r₂.row.val := by
    have := congrArg (fun x : LatticePoint Q m ↦ x.row.val) h
    simpa [phiSource] using this
  have hc : c₁.val = c₂.val := by
    have := congrArg (fun x : LatticePoint Q m ↦ x.col.val) h
    simpa [phiSource] using this
  exact ⟨SourceRowIdx.ext_val hi hr, Fin.ext hc⟩

/-- The coordinate embedding `φ_γ` into the lattice of variables is injective for every vertex
`γ`. -/
theorem phi_injective (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : Function.Injective (phi Q m γ) := by
  cases hγ : Q.isSink γ
  · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    rw [phi_source Q m hγ, phi_source Q m hγ] at h
    obtain ⟨hr, hc⟩ := phiSource_injective Q m γ h
    exact Prod.ext ((rowIdxSourceIso Q m hγ).injective hr) ((colIdxSourceIso Q m hγ).injective hc)
  · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    rw [phi_sink Q m hγ, phi_sink Q m hγ] at h
    obtain ⟨hr, hc⟩ := phiSink_injective Q m γ h
    exact Prod.ext ((rowIdxSinkIso Q m hγ).injective hr) ((colIdxSinkIso Q m hγ).injective hc)

/-- Characterization of the image of `φ_γ`: a lattice point lies in `Set.range (phi Q m γ)` iff
its arrow terminates at `γ` (for a sink) or originates at `γ` (for a source). -/
theorem mem_range_phi_iff (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) (p : LatticePoint Q m) :
    p ∈ Set.range (phi Q m γ) ↔
      if Q.isSink γ then Q.tgt p.page = γ else Q.src p.page = γ := by
  cases hγ : Q.isSink γ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨⟨r, c⟩, rfl⟩
      rw [phi_source Q m hγ]
      exact src_outArrows Q γ _
    · intro hp
      obtain ⟨i, hi⟩ := exists_outArrows_eq hp
      let r : SourceRowIdx Q m γ := ⟨i, p.row.cast (by rw [hi])⟩
      let c : Fin (m γ) := p.col.cast (by rw [hp])
      refine ⟨((rowIdxSourceIso Q m hγ).symm r, (colIdxSourceIso Q m hγ).symm c), ?_⟩
      rw [phi_source Q m hγ]
      simp only [OrderIso.apply_symm_apply]
      exact LatticePoint.ext_val hi (by simp [phiSource, r]) (by simp [phiSource, c])
  · simp only [↓reduceIte]
    constructor
    · rintro ⟨⟨r, c⟩, rfl⟩
      rw [phi_sink Q m hγ]
      exact tgt_inArrows Q γ _
    · intro hp
      obtain ⟨i, hi⟩ := exists_inArrows_eq hp
      let r : Fin (m γ) := p.row.cast (by rw [hp])
      let c : SinkColIdx Q m γ := ⟨i, p.col.cast (by rw [hi])⟩
      refine ⟨((rowIdxSinkIso Q m hγ).symm r, (colIdxSinkIso Q m hγ).symm c), ?_⟩
      rw [phi_sink Q m hγ]
      simp only [OrderIso.apply_symm_apply]
      exact LatticePoint.ext_val hi (by simp [phiSink, r]) (by simp [phiSink, c])

/-! ### Variable matrices, pseudominors, and bipartite determinantal ideals -/

section IdealSetup

variable (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*)

/-- The concatenated variable matrix `A_γ` associated with vertex `γ`, with entries in
`MvPolynomial (LatticePoint Q m) K`. -/
noncomputable def vertexMatrix [CommSemiring K] (γ : Fin Q.numVertices) :
    Matrix (RowIdx Q m γ) (ColIdx Q m γ) (MvPolynomial (LatticePoint Q m) K) :=
  Matrix.of fun p q ↦ MvPolynomial.X (phi Q m γ (p, q))

@[simp]
theorem vertexMatrix_apply [CommSemiring K] (γ : Fin Q.numVertices)
    (p : RowIdx Q m γ) (q : ColIdx Q m γ) :
    vertexMatrix Q m K γ p q = MvPolynomial.X (phi Q m γ (p, q)) :=
  rfl

/-- The pseudosubmatrix `A_γ(rows; cols)` obtained by selecting rows and columns with possible
repetition. -/
noncomputable def pseudoSubmatrix [CommSemiring K] (γ : Fin Q.numVertices) {u v : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin v → ColIdx Q m γ) :
    Matrix (Fin u) (Fin v) (MvPolynomial (LatticePoint Q m) K) :=
  (vertexMatrix Q m K γ).submatrix rows cols

@[simp]
theorem pseudoSubmatrix_apply [CommSemiring K] (γ : Fin Q.numVertices) {u v : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin v → ColIdx Q m γ) (i : Fin u) (j : Fin v) :
    pseudoSubmatrix Q m K γ rows cols i j = MvPolynomial.X (phi Q m γ (rows i, cols j)) :=
  rfl

/-- The pseudominor `det(A_γ(rows; cols))` for arbitrary row and column index lists. -/
noncomputable def pseudoMinor [CommRing K] (γ : Fin Q.numVertices) {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ) :
    MvPolynomial (LatticePoint Q m) K :=
  (pseudoSubmatrix Q m K γ rows cols).det

/-- A pseudosubmatrix (or pseudominor) is trivial if either its row list or its column list has
repeated entries. -/
def IsTrivialPseudoMinor {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    {γ : Fin Q.numVertices} {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ) : Prop :=
  ¬ Function.Injective rows ∨ ¬ Function.Injective cols

/-- Every trivial pseudominor vanishes. -/
theorem pseudoMinor_eq_zero_of_isTrivial [CommRing K] {γ : Fin Q.numVertices} {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (htriv : IsTrivialPseudoMinor rows cols) :
    pseudoMinor Q m K γ rows cols = 0 := by
  rcases htriv with hrows | hcols
  · rw [Function.Injective] at hrows; push Not at hrows
    obtain ⟨i, j, hij, hne⟩ := hrows
    exact Matrix.det_zero_of_row_eq hne (funext fun k ↦ by simp [pseudoSubmatrix, hij])
  · rw [Function.Injective] at hcols; push Not at hcols
    obtain ⟨i, j, hij, hne⟩ := hcols
    exact Matrix.det_zero_of_column_eq hne (fun k ↦ by simp [pseudoSubmatrix, hij])

/-- Permuting the row list of a pseudominor multiplies it by the sign of the permutation. -/
theorem pseudoMinor_comp_perm_left [CommRing K] (γ : Fin Q.numVertices) {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ) (σ : Equiv.Perm (Fin u)) :
    pseudoMinor Q m K γ (rows ∘ σ) cols =
      (Equiv.Perm.sign σ : ℤ) • pseudoMinor Q m K γ rows cols := by
  have hsub : pseudoSubmatrix Q m K γ (rows ∘ σ) cols =
      (pseudoSubmatrix Q m K γ rows cols).submatrix σ id := rfl
  rw [pseudoMinor, hsub, Matrix.det_permute, pseudoMinor, zsmul_eq_mul]

/-- Permuting the column list of a pseudominor multiplies it by the sign of the permutation. -/
theorem pseudoMinor_comp_perm_right [CommRing K] (γ : Fin Q.numVertices) {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ) (τ : Equiv.Perm (Fin u)) :
    pseudoMinor Q m K γ rows (cols ∘ τ) =
      (Equiv.Perm.sign τ : ℤ) • pseudoMinor Q m K γ rows cols := by
  have hsub : pseudoSubmatrix Q m K γ rows (cols ∘ τ) =
      (pseudoSubmatrix Q m K γ rows cols).submatrix id τ := rfl
  rw [pseudoMinor, hsub, Matrix.det_permute', pseudoMinor, zsmul_eq_mul]

/-- Every non-trivial pseudominor agrees up to a sign `±1` with a strict minor (having strictly
increasing row and column index lists). -/
theorem exists_strictMono_pseudoMinor_eq [CommRing K] {γ : Fin Q.numVertices} {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : Function.Injective rows) (hcols : Function.Injective cols) :
    ∃ (rows' : Fin u → RowIdx Q m γ) (cols' : Fin u → ColIdx Q m γ) (ε : ℤˣ),
      StrictMono rows' ∧ StrictMono cols' ∧
        pseudoMinor Q m K γ rows cols = (ε : ℤ) • pseudoMinor Q m K γ rows' cols' := by
  let σ : Equiv.Perm (Fin u) := Tuple.sort rows
  let τ : Equiv.Perm (Fin u) := Tuple.sort cols
  have hrows' : StrictMono (rows ∘ σ) :=
    (Tuple.monotone_sort rows).strictMono_of_injective (hrows.comp σ.injective)
  have hcols' : StrictMono (cols ∘ τ) :=
    (Tuple.monotone_sort cols).strictMono_of_injective (hcols.comp τ.injective)
  refine ⟨rows ∘ σ, cols ∘ τ, Equiv.Perm.sign σ * Equiv.Perm.sign τ, hrows', hcols', ?_⟩
  rw [pseudoMinor_comp_perm_right, pseudoMinor_comp_perm_left, Units.val_mul,
    ← mul_smul, ← mul_smul]
  have hunit : ∀ e : ℤˣ, ((e : ℤ) * (e : ℤ)) = 1 := fun e ↦ by
    rcases Int.units_eq_one_or e with rfl | rfl <;> rfl
  have hmul : (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) *
      (Equiv.Perm.sign τ : ℤ)) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    calc (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) *
          (Equiv.Perm.sign τ : ℤ)) * (Equiv.Perm.sign σ : ℤ)
        = ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) *
          ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) := by ring
      _ = 1 * 1 := by rw [hunit, hunit]
      _ = 1 := mul_one 1
  rw [hmul, one_smul]

/-- The set `D_u(A_γ)` of canonical `u × u` minors of `A_γ` (indexed by strictly increasing row
and column sequences). -/
def minorSet [CommRing K] (γ : Fin Q.numVertices) (u : ℕ) :
    Set (MvPolynomial (LatticePoint Q m) K) :=
  { f | ∃ (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ),
      StrictMono rows ∧ StrictMono cols ∧ f = pseudoMinor Q m K γ rows cols }

/-- The ideal generated by `D_u(A_γ)` coincides with the ideal generated by all `u × u`
pseudominors of `A_γ`. -/
theorem span_minorSet_eq_span_pseudoMinors [CommRing K] (γ : Fin Q.numVertices) (u : ℕ) :
    Ideal.span (minorSet Q m K γ u) =
      Ideal.span { f | ∃ (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ),
        f = pseudoMinor Q m K γ rows cols } := by
  apply le_antisymm
  · refine Ideal.span_mono ?_
    rintro f ⟨rows, cols, _, _, rfl⟩; exact ⟨rows, cols, rfl⟩
  · rw [Ideal.span_le]
    rintro f ⟨rows, cols, rfl⟩
    by_cases htriv : IsTrivialPseudoMinor rows cols
    · rw [pseudoMinor_eq_zero_of_isTrivial Q m K htriv]; exact Submodule.zero_mem _
    · rw [IsTrivialPseudoMinor, not_or, not_not, not_not] at htriv
      obtain ⟨rows', cols', ε, hrows', hcols', heq⟩ :=
        exists_strictMono_pseudoMinor_eq Q m K htriv.1 htriv.2
      rw [heq]
      exact Submodule.smul_of_tower_mem _ (ε : ℤ)
        (Ideal.subset_span ⟨rows', cols', hrows', hcols', rfl⟩)

/-- The set of natural generators `⋃_γ D_{u_γ + 1}(A_γ)` of the bipartite determinantal ideal
`I_{Q, m, u}`. -/
def naturalGenerators [CommRing K] (u : Fin Q.numVertices → ℕ) :
    Set (MvPolynomial (LatticePoint Q m) K) :=
  ⋃ γ : Fin Q.numVertices, minorSet Q m K γ (u γ + 1)

/-- Each minor set `D_u(A_γ)` is finite. -/
theorem minorSet_finite [CommRing K] (γ : Fin Q.numVertices) (u : ℕ) :
    (minorSet Q m K γ u).Finite := by
  have hsub : minorSet Q m K γ u ⊆
      Set.range (fun p : (Fin u → RowIdx Q m γ) × (Fin u → ColIdx Q m γ) ↦
        pseudoMinor Q m K γ p.1 p.2) := by
    rintro f ⟨rows, cols, _, _, rfl⟩; exact ⟨(rows, cols), rfl⟩
  exact (Set.finite_range _).subset hsub

/-- The set of natural generators of a bipartite determinantal ideal is finite. -/
theorem naturalGenerators_finite [CommRing K] (u : Fin Q.numVertices → ℕ) :
    (naturalGenerators Q m K u).Finite :=
  Set.finite_iUnion fun γ ↦ minorSet_finite Q m K γ (u γ + 1)

/-- The bipartite determinantal ideal `I_{Q, m, u}` generated by `⋃_γ D_{u_γ + 1}(A_γ)`. -/
noncomputable def bipartiteDeterminantalIdeal [CommRing K] (u : Fin Q.numVertices → ℕ) :
    Ideal (MvPolynomial (LatticePoint Q m) K) :=
  Ideal.span (naturalGenerators Q m K u)

end IdealSetup

/-! ### Consistent variable orders and lexicographic monomial orders -/

/-- Type synonym wrapping `σ` equipped with a specified linear order `ord`, used to build the
lexicographic `MonomialOrder` induced by `ord` without creating typeclass diamonds. -/
structure WithVarOrder {σ : Type*} (ord : LinearOrder σ) where
  /-- The underlying element of `σ`. -/
  val : σ

namespace WithVarOrder

/-- Equivalence between `WithVarOrder ord` and `σ`. -/
def equiv {σ : Type*} (ord : LinearOrder σ) : WithVarOrder ord ≃ σ where
  toFun := WithVarOrder.val
  invFun := WithVarOrder.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- The linear order on `WithVarOrder ord` pulled back from `ord`. -/
instance instLinearOrder {σ : Type*} (ord : LinearOrder σ) : LinearOrder (WithVarOrder ord) :=
  let _ := ord
  LinearOrder.lift' WithVarOrder.val (equiv ord).injective

/-- Finite type instance on `WithVarOrder ord` when `σ` is finite. -/
instance instFintype {σ : Type*} [Fintype σ] (ord : LinearOrder σ) :
    Fintype (WithVarOrder ord) :=
  Fintype.ofEquiv σ (equiv ord).symm

/-- Decidable equality on `WithVarOrder ord`. -/
instance instDecidableEq {σ : Type*} (ord : LinearOrder σ) : DecidableEq (WithVarOrder ord) :=
  let _ := ord
  inferInstance

theorem lt_iff {σ : Type*} (ord : LinearOrder σ) {a b : WithVarOrder ord} :
    a < b ↔ ord.lt a.val b.val := Iff.rfl

theorem le_iff {σ : Type*} (ord : LinearOrder σ) {a b : WithVarOrder ord} :
    a ≤ b ↔ ord.le a.val b.val := Iff.rfl

end WithVarOrder

/-- The lexicographic `MonomialOrder` on `LatticePoint Q m` induced by an arbitrary linear order
`ord` on `LatticePoint Q m`. Smaller lattice points under `ord` correspond to larger variables
under `lexOrder ord`. -/
noncomputable def lexOrder {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    (ord : LinearOrder (LatticePoint Q m)) : MonomialOrder (LatticePoint Q m) where
  syn := Lex (WithVarOrder ord →₀ ℕ)
  toSyn :=
    (Finsupp.domCongr (WithVarOrder.equiv ord).symm).trans
      { toEquiv := toLex
        map_add' := toLex_add }
  toSyn_monotone := fun a b hab ↦ by
    change toLex (Finsupp.domCongr (WithVarOrder.equiv ord).symm a) ≤
      toLex (Finsupp.domCongr (WithVarOrder.equiv ord).symm b)
    exact Finsupp.toLex_monotone (fun x ↦ hab x.val)

/-- Direct characterization of strict lexicographic comparison under `lexOrder ord`. -/
theorem lexOrder_lt_iff {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    (ord : LinearOrder (LatticePoint Q m)) {c d : LatticePoint Q m →₀ ℕ} :
    c ≺[lexOrder ord] d ↔
      ∃ x, (∀ y, ord.lt y x → c y = d y) ∧ c x < d x := by
  change toLex (Finsupp.domCongr (WithVarOrder.equiv ord).symm c) <
    toLex (Finsupp.domCongr (WithVarOrder.equiv ord).symm d) ↔ _
  rw [Finsupp.Lex.lt_iff]
  constructor
  · rintro ⟨⟨x⟩, h1, h2⟩
    refine ⟨x, fun y hy ↦ ?_, by simpa [WithVarOrder.equiv] using h2⟩
    simpa [WithVarOrder.equiv] using h1 ⟨y⟩ hy
  · rintro ⟨x, h1, h2⟩
    refine ⟨⟨x⟩, fun ⟨y⟩ hy ↦ ?_, by simpa [WithVarOrder.equiv] using h2⟩
    simpa [WithVarOrder.equiv] using h1 y hy

/-- Single-variable comparison under `lexOrder ord`: smaller indices under `ord` yield larger
variables. -/
theorem lexOrder_single_lt_single {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    (ord : LinearOrder (LatticePoint Q m)) {a b : LatticePoint Q m} :
    Finsupp.single a 1 ≺[lexOrder ord] Finsupp.single b 1 ↔ ord.lt b a := by
  let _ := ord
  rw [lexOrder_lt_iff]
  constructor
  · rintro ⟨x, h1, h2⟩
    have hxb : x = b := by
      by_contra hne
      have h0 : (Finsupp.single b 1) x = 0 := Finsupp.single_eq_of_ne hne
      rw [h0] at h2
      exact Nat.not_lt_zero _ h2
    subst hxb
    have hne : x ≠ a := by
      rintro rfl
      exact lt_irrefl _ h2
    rcases lt_or_gt_of_ne hne with hxa | hax
    · exact hxa
    · exfalso
      have h := h1 a hax
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm] at h
      exact Nat.one_ne_zero h
  · intro hba
    refine ⟨b, fun y hy ↦ ?_, ?_⟩
    · have hyb : y ≠ b := ne_of_lt hy
      have hya : y ≠ a := ne_of_lt (lt_trans hy hba)
      rw [Finsupp.single_eq_of_ne hya, Finsupp.single_eq_of_ne hyb]
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (ne_of_lt hba)]
      exact Nat.zero_lt_one

/-- A linear variable order `ord` on `LatticePoint Q m` is consistent with the vertex matrix `A_γ`
if moving left-to-right or top-to-bottom strictly increases the `ord`-index (equivalently, strictly
decreases the variable in `lexOrder ord`). -/
def IsConsistentWith (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (ord : LinearOrder (LatticePoint Q m)) (γ : Fin Q.numVertices) : Prop :=
  (∀ (p : RowIdx Q m γ) (q q' : ColIdx Q m γ),
      q < q' → ord.lt (phi Q m γ (p, q)) (phi Q m γ (p, q'))) ∧
    (∀ (p p' : RowIdx Q m γ) (q : ColIdx Q m γ),
      p < p' → ord.lt (phi Q m γ (p, q)) (phi Q m γ (p', q)))

/-- A linear variable order `ord` on `LatticePoint Q m` is consistent if it is consistent with
every vertex matrix `A_γ`. -/
def IsConsistentOrder (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (ord : LinearOrder (LatticePoint Q m)) : Prop :=
  ∀ γ : Fin Q.numVertices, IsConsistentWith Q m ord γ

/-- Monotonicity of a consistent order along non-strict northeast-to-southeast steps. -/
theorem IsConsistentWith.lt_of_le_le_ne {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {p p' : RowIdx Q m γ} {q q' : ColIdx Q m γ}
    (hp : p ≤ p') (hq : q ≤ q') (hne : (p, q) ≠ (p', q')) :
    ord.lt (phi Q m γ (p, q)) (phi Q m γ (p', q')) := by
  let _ := ord
  rcases hp.eq_or_lt with rfl | hp'
  · rcases hq.eq_or_lt with rfl | hq'
    · exact (hne rfl).elim
    · exact hord.1 p q q' hq'
  · rcases hq.eq_or_lt with rfl | hq'
    · exact hord.2 p p' q hp'
    · exact lt_trans (hord.1 p q q' hq') (hord.2 p p' q' hp')

/-- Weak monotonicity of a consistent order in both row and column coordinates. -/
theorem IsConsistentWith.le_of_le_le {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {p p' : RowIdx Q m γ} {q q' : ColIdx Q m γ}
    (hp : p ≤ p') (hq : q ≤ q') :
    ord.le (phi Q m γ (p, q)) (phi Q m γ (p', q')) := by
  let _ := ord
  by_cases hne : (p, q) = (p', q')
  · rw [hne]
  · exact le_of_lt (hord.lt_of_le_le_ne hp hq hne)

/-- The canonical order (page first, then row, then column) is consistent with every vertex
matrix `A_γ`. -/
theorem isConsistentOrder_canonicalOrder (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) :
    IsConsistentOrder Q m (canonicalOrder Q m) := by
  intro γ
  cases hγ : Q.isSink γ
  · constructor
    · intro p q q' hq
      rw [phi_source Q m hγ, phi_source Q m hγ, canonicalOrder_lt_iff]
      have hq' : (colIdxSourceIso Q m hγ q).val < (colIdxSourceIso Q m hγ q').val :=
        (colIdxSourceIso Q m hγ).strictMono hq
      right; refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩; simpa [phiSource] using hq'
    · intro p p' q hp
      rw [phi_source Q m hγ, phi_source Q m hγ, canonicalOrder_lt_iff]
      have hp' := (rowIdxSourceIso Q m hγ).strictMono hp
      rw [SourceRowIdx.lt_iff] at hp'
      rcases hp' with ha | ⟨ha, hr⟩
      · exact Or.inl (outArrows_strictMono Q γ ha)
      · right; refine ⟨by simp [phiSource, ha], Or.inl ?_⟩; simpa [phiSource] using hr
  · constructor
    · intro p q q' hq
      rw [phi_sink Q m hγ, phi_sink Q m hγ, canonicalOrder_lt_iff]
      have hq' := (colIdxSinkIso Q m hγ).strictMono hq
      rw [SinkColIdx.lt_iff] at hq'
      rcases hq' with ha | ⟨ha, hc⟩
      · exact Or.inl (inArrows_strictMono Q γ ha)
      · right; refine ⟨by simp [phiSink, ha], Or.inr ⟨by simp [phiSink], ?_⟩⟩
        simpa [phiSink] using hc
    · intro p p' q hp
      rw [phi_sink Q m hγ, phi_sink Q m hγ, canonicalOrder_lt_iff]
      have hp' : (rowIdxSinkIso Q m hγ p).val < (rowIdxSinkIso Q m hγ p').val :=
        (rowIdxSinkIso Q m hγ).strictMono hp
      right; refine ⟨rfl, Or.inl ?_⟩; simpa [phiSink] using hp'

/-! ### Diagonal leading-term theorem for minors of `A_γ` -/

/-- Two matrix positions in `A_γ` are in NW-SE position when one lies strictly northwest of the
other. -/
def IsNWSE {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {γ : Fin Q.numVertices}
    (a b : RowIdx Q m γ × ColIdx Q m γ) : Prop :=
  (a.1 < b.1 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ b.2 < a.2)

theorem isNWSE_symm {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {γ : Fin Q.numVertices}
    {a b : RowIdx Q m γ × ColIdx Q m γ} : IsNWSE a b ↔ IsNWSE b a := by
  simp [IsNWSE, or_comm]

theorem isNWSE_irrefl {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {γ : Fin Q.numVertices}
    (a : RowIdx Q m γ × ColIdx Q m γ) : ¬ IsNWSE a a := by
  simp [IsNWSE]

/-- The main-diagonal exponent vector `∑ i, single (φ_γ (rows i, cols i)) 1` of a `u × u`
submatrix of `A_γ`. -/
noncomputable def diagExp (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ) :
    LatticePoint Q m →₀ ℕ :=
  ∑ i : Fin u, Finsupp.single (phi Q m γ (rows i, cols i)) 1

section DiagonalLeadingTerm

variable {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {γ : Fin Q.numVertices}

private theorem pseudoMinor_eq_sum_monomial (K : Type*) [CommRing K] {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ) :
    pseudoMinor Q m K γ rows cols =
      ∑ σ : Equiv.Perm (Fin u), (Equiv.Perm.sign σ : ℤ) •
        monomial (∑ i : Fin u, Finsupp.single (phi Q m γ (rows i, cols (σ i))) 1) (1 : K) := by
  rw [pseudoMinor, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, monomial_sum_one]
  simp [pseudoSubmatrix, MvPolynomial.X]

private theorem perm_exp_lt_diagExp {ord : LinearOrder (LatticePoint Q m)}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols)
    {σ : Equiv.Perm (Fin u)} (hσ : σ ≠ 1) :
    (∑ i : Fin u, Finsupp.single (phi Q m γ (rows i, cols (σ i))) 1) ≺[lexOrder ord]
      diagExp Q m γ rows cols := by
  let _ := ord
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
    by_contra h; push Not at h; exact hσ (Equiv.ext h)
  set D : Finset (Fin u) := Finset.univ.filter fun i ↦ σ i ≠ i
  have hD : D.Nonempty := ⟨j, by simp [D, hj]⟩
  let i₀ : Fin u := D.min' hD
  have hi₀_mem : i₀ ∈ D := D.min'_mem hD
  have hi₀_ne : σ i₀ ≠ i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hmin : ∀ i ∈ D, i₀ ≤ i := fun i hi ↦ D.min'_le i hi
  have hσ_mem : ∀ i ∈ D, σ i ∈ D := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦
      (Finset.mem_filter.mp hi).2 (σ.injective heq)⟩
  have hlt_perm : ∀ i ∈ D,
      ord.lt (phi Q m γ (rows i₀, cols i₀)) (phi Q m γ (rows i, cols (σ i))) := by
    intro i hi
    have hne : (rows i₀, cols i₀) ≠ (rows i, cols (σ i)) := by
      intro heq
      have hr : i₀ = i := hrows.injective (Prod.ext_iff.mp heq).1
      have hc : i₀ = σ i := hcols.injective (Prod.ext_iff.mp heq).2
      exact hi₀_ne (hr ▸ hc.symm)
    exact hord.lt_of_le_le_ne (hrows.monotone (hmin i hi))
      (hcols.monotone (hmin (σ i) (hσ_mem i hi))) hne
  have hle_diag : ∀ i ∈ D,
      ord.le (phi Q m γ (rows i₀, cols i₀)) (phi Q m γ (rows i, cols i)) := fun i hi ↦
    hord.le_of_le_le (hrows.monotone (hmin i hi)) (hcols.monotone (hmin i hi))
  rw [lexOrder_lt_iff]
  refine ⟨phi Q m γ (rows i₀, cols i₀), fun y hy ↦ ?_, ?_⟩
  · simp only [diagExp, Finset.sum_apply']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ D
    · have h1 : y ≠ phi Q m γ (rows i, cols (σ i)) :=
        ne_of_lt (lt_trans hy (hlt_perm i hi))
      have h2 : y ≠ phi Q m γ (rows i, cols i) :=
        ne_of_lt (lt_of_lt_of_le hy (hle_diag i hi))
      rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
    · have hfix : σ i = i := by simpa [D] using hi
      rw [hfix]
  · simp only [diagExp, Finset.sum_apply']
    have hzero :
        ∑ i : Fin u, Finsupp.single (phi Q m γ (rows i, cols (σ i))) 1
          (phi Q m γ (rows i₀, cols i₀)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne ?_
      by_cases hi : i ∈ D
      · exact ne_of_lt (hlt_perm i hi)
      · intro heq
        have hpair := phi_injective Q m γ heq.symm
        have hrow : i = i₀ := hrows.injective (Prod.ext_iff.mp hpair).1
        exact hi (hrow ▸ hi₀_mem)
    rw [hzero]
    have hpos : 0 < Finsupp.single (phi Q m γ (rows i₀, cols i₀)) 1
        (phi Q m γ (rows i₀, cols i₀)) := by simp
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (f := fun i : Fin u ↦ Finsupp.single (phi Q m γ (rows i, cols i)) 1
        (phi Q m γ (rows i₀, cols i₀)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))

private theorem coeff_diagExp_pseudoMinor (K : Type*) [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (pseudoMinor Q m K γ rows cols).coeff (diagExp Q m γ rows cols) = 1 := by
  rw [pseudoMinor_eq_sum_monomial, coeff_sum, Finset.sum_eq_single 1]
  · simp [diagExp]
  · intro σ _ hσ
    have hne : ∑ i : Fin u, Finsupp.single (phi Q m γ (rows i, cols (σ i))) 1 ≠
        diagExp Q m γ rows cols := fun heq ↦ by
      have hlt := perm_exp_lt_diagExp hord hrows hcols hσ
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    rw [coeff_smul, coeff_monomial, ite_eq_right hne, smul_zero]
  · intro h; exact (h (Finset.mem_univ 1)).elim

private theorem le_diagExp_of_mem_support (K : Type*) [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols)
    {a : LatticePoint Q m →₀ ℕ} (ha : a ∈ (pseudoMinor Q m K γ rows cols).support) :
    a ≼[lexOrder ord] diagExp Q m γ rows cols := by
  rw [mem_support_iff, pseudoMinor_eq_sum_monomial, coeff_sum] at ha
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [coeff_smul, coeff_monomial] at hσ
  have heq : ∑ i : Fin u, Finsupp.single (phi Q m γ (rows i, cols (σ i))) 1 = a := by
    by_contra hne
    rw [ite_eq_right hne, smul_zero] at hσ
    exact hσ rfl
  rw [← heq]
  rcases eq_or_ne σ 1 with rfl | hσ1
  · exact le_rfl
  · exact le_of_lt (perm_exp_lt_diagExp hord hrows hcols hσ1)

/-- Under any lexicographic order consistent with `A_γ`, the leading exponent (degree) of a strict
`u × u` minor of `A_γ` over a nontrivial commutative ring is its main-diagonal exponent. -/
theorem degree_pseudoMinor (K : Type*) [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (lexOrder ord).degree (pseudoMinor Q m K γ rows cols) = diagExp Q m γ rows cols := by
  apply (lexOrder ord).toSyn.injective
  apply le_antisymm
  · exact (lexOrder ord).degree_le_iff.mpr fun _ ↦ le_diagExp_of_mem_support K hord hrows hcols
  · apply (lexOrder ord).le_degree
    rw [mem_support_iff, coeff_diagExp_pseudoMinor K hord hrows hcols]
    exact one_ne_zero

/-- Under any lexicographic order consistent with `A_γ`, every strict minor of `A_γ` has leading
coefficient `1`. -/
theorem leadingCoeff_pseudoMinor (K : Type*) [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (lexOrder ord).leadingCoeff (pseudoMinor Q m K γ rows cols) = 1 := by
  nontriviality K
  rw [MonomialOrder.leadingCoeff, degree_pseudoMinor K hord hrows hcols,
    coeff_diagExp_pseudoMinor K hord hrows hcols]

/-- Under any lexicographic order consistent with `A_γ`, every strict minor of `A_γ` is monic. -/
theorem monic_pseudoMinor (K : Type*) [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (lexOrder ord).Monic (pseudoMinor Q m K γ rows cols) :=
  leadingCoeff_pseudoMinor K hord hrows hcols

/-- Under any lexicographic order consistent with `A_γ`, the leading term of a strict minor of
`A_γ` is the product of its main-diagonal variables. -/
theorem leadingTerm_pseudoMinor (K : Type*) [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (lexOrder ord).leadingTerm (pseudoMinor Q m K γ rows cols) =
      ∏ i : Fin u, MvPolynomial.X (phi Q m γ (rows i, cols i)) := by
  nontriviality K
  rw [MonomialOrder.leadingTerm, degree_pseudoMinor K hord hrows hcols,
    leadingCoeff_pseudoMinor K hord hrows hcols, diagExp, monomial_sum_one]
  refine Finset.prod_congr rfl fun i _ ↦ by simp [MvPolynomial.X]

/-- Every strict minor of `A_γ` over a nontrivial commutative ring is nonzero. -/
theorem pseudoMinor_ne_zero (K : Type*) [CommRing K] [Nontrivial K] {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    pseudoMinor Q m K γ rows cols ≠ 0 :=
  (monic_pseudoMinor K (isConsistentOrder_canonicalOrder Q m γ) hrows hcols).ne_zero

/-! ### Squarefreeness, uniqueness, and NW-SE bijection for diagonal supports -/

/-- Every entry of the diagonal exponent of a strict minor is at most `1` (squarefree). -/
theorem diagExp_apply_le_one {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (x : LatticePoint Q m) :
    diagExp Q m γ rows cols x ≤ 1 := by
  simp only [diagExp, Finset.sum_apply']
  by_cases hx : ∃ i : Fin u, phi Q m γ (rows i, cols i) = x
  · obtain ⟨i₀, hi₀⟩ := hx
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hne
      refine Finsupp.single_eq_of_ne fun heq ↦ hne ?_
      exact hrows.injective (Prod.ext_iff.mp (phi_injective Q m γ (heq.symm.trans hi₀.symm))).1
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le 1
    · intro i _; exact Finsupp.single_eq_of_ne fun heq ↦ hx ⟨i, heq.symm⟩

/-- The support of the diagonal exponent of a strict minor is the image of its diagonal entries. -/
theorem support_diagExp {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ} :
    (diagExp Q m γ rows cols).support =
      Finset.univ.image fun i : Fin u ↦ phi Q m γ (rows i, cols i) := by
  ext x
  simp only [Finsupp.mem_support_iff, diagExp, Finset.sum_apply',
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    by_contra h; push Not at h
    exact hi (Finsupp.single_eq_of_ne (Ne.symm (h i)))
  · rintro ⟨i, hi⟩
    have hpos : 0 < Finsupp.single (phi Q m γ (rows i, cols i)) 1 x := by simp [hi]
    have hle : Finsupp.single (phi Q m γ (rows i, cols i)) 1 x ≤
        ∑ j : Fin u, Finsupp.single (phi Q m γ (rows j, cols j)) 1 x :=
      Finset.single_le_sum
        (f := fun j : Fin u ↦ Finsupp.single (phi Q m γ (rows j, cols j)) 1 x)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact (lt_of_lt_of_le hpos hle).ne'

theorem card_support_diagExp {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) :
    (diagExp Q m γ rows cols).support.card = u := by
  rw [support_diagExp, Finset.card_image_of_injective]
  · simp
  · intro i j heq
    exact hrows.injective (Prod.ext_iff.mp (phi_injective Q m γ heq)).1

/-- Any two distinct diagonal entries of a strict minor are in NW-SE position. -/
theorem isNWSE_diag {u : ℕ} {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) {i j : Fin u} (hne : i ≠ j) :
    IsNWSE (rows i, cols i) (rows j, cols j) := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact Or.inl ⟨hrows hij, hcols hij⟩
  · exact Or.inr ⟨hrows hji, hcols hji⟩

private theorem strictMono_eq_of_range_eq {α : Type*} [LinearOrder α] {u : ℕ}
    {f g : Fin u → α} (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) : f = g := by
  let s : Finset α := Finset.univ.image f
  have hs : s.card = u := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have hf_eq : f = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique hs
      (fun k ↦ Finset.mem_image_of_mem f (Finset.mem_univ k)) hf
  have hg_mem : ∀ k : Fin u, g k ∈ s := fun k ↦ by
    have hk : g k ∈ Set.range f := hrange ▸ Set.mem_range_self k
    obtain ⟨j, hj⟩ := hk
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hg_eq : g = s.orderEmbOfFin hs := Finset.orderEmbOfFin_unique hs hg_mem hg
  exact hf_eq.trans hg_eq.symm

/-- Two strict `u × u` minors of `A_γ` with the same diagonal exponent have identical row and
column index lists. -/
theorem diagExp_inj {u : ℕ}
    {rows₁ rows₂ : Fin u → RowIdx Q m γ} {cols₁ cols₂ : Fin u → ColIdx Q m γ}
    (hr₁ : StrictMono rows₁) (hc₁ : StrictMono cols₁)
    (hr₂ : StrictMono rows₂) (hc₂ : StrictMono cols₂)
    (heq : diagExp Q m γ rows₁ cols₁ = diagExp Q m γ rows₂ cols₂) :
    rows₁ = rows₂ ∧ cols₁ = cols₂ := by
  have hsup : Finset.univ.image (fun i : Fin u ↦ phi Q m γ (rows₁ i, cols₁ i)) =
      Finset.univ.image (fun i : Fin u ↦ phi Q m γ (rows₂ i, cols₂ i)) := by
    rw [← support_diagExp, ← support_diagExp, heq]
  have hpair_range : Set.range (fun i : Fin u ↦ (rows₁ i, cols₁ i)) =
      Set.range (fun i : Fin u ↦ (rows₂ i, cols₂ i)) := by
    ext a
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : phi Q m γ (rows₁ i, cols₁ i) ∈
          Finset.univ.image (fun j : Fin u ↦ phi Q m γ (rows₂ j, cols₂ j)) := by
        rw [← hsup]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, phi_injective Q m γ hj⟩
    · rintro ⟨i, rfl⟩
      have hmem : phi Q m γ (rows₂ i, cols₂ i) ∈
          Finset.univ.image (fun j : Fin u ↦ phi Q m γ (rows₁ j, cols₁ j)) := by
        rw [hsup]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, phi_injective Q m γ hj⟩
  have hrows_r : Set.range rows₁ = Set.range rows₂ := by
    ext r; constructor
    · rintro ⟨i, rfl⟩
      have h : (rows₁ i, cols₁ i) ∈ Set.range (fun j ↦ (rows₂ j, cols₂ j)) :=
        hpair_range ▸ Set.mem_range_self i
      obtain ⟨j, hj⟩ := h; exact ⟨j, (Prod.ext_iff.mp hj).1⟩
    · rintro ⟨i, rfl⟩
      have h : (rows₂ i, cols₂ i) ∈ Set.range (fun j ↦ (rows₁ j, cols₁ j)) :=
        hpair_range.symm ▸ Set.mem_range_self i
      obtain ⟨j, hj⟩ := h; exact ⟨j, (Prod.ext_iff.mp hj).1⟩
  have hcols_r : Set.range cols₁ = Set.range cols₂ := by
    ext c; constructor
    · rintro ⟨i, rfl⟩
      have h : (rows₁ i, cols₁ i) ∈ Set.range (fun j ↦ (rows₂ j, cols₂ j)) :=
        hpair_range ▸ Set.mem_range_self i
      obtain ⟨j, hj⟩ := h; exact ⟨j, (Prod.ext_iff.mp hj).2⟩
    · rintro ⟨i, rfl⟩
      have h : (rows₂ i, cols₂ i) ∈ Set.range (fun j ↦ (rows₁ j, cols₁ j)) :=
        hpair_range.symm ▸ Set.mem_range_self i
      obtain ⟨j, hj⟩ := h; exact ⟨j, (Prod.ext_iff.mp hj).2⟩
  exact ⟨strictMono_eq_of_range_eq hr₁ hr₂ hrows_r, strictMono_eq_of_range_eq hc₁ hc₂ hcols_r⟩

/-- If two strict `u × u` minors of `A_γ` have the same leading exponent under a consistent
lexicographic order, then their row and column index lists agree (and the minors are equal). -/
theorem pseudoMinor_eq_of_degree_eq (K : Type*) [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {rows₁ rows₂ : Fin u → RowIdx Q m γ} {cols₁ cols₂ : Fin u → ColIdx Q m γ}
    (hr₁ : StrictMono rows₁) (hc₁ : StrictMono cols₁)
    (hr₂ : StrictMono rows₂) (hc₂ : StrictMono cols₂)
    (hdeg : (lexOrder ord).degree (pseudoMinor Q m K γ rows₁ cols₁) =
      (lexOrder ord).degree (pseudoMinor Q m K γ rows₂ cols₂)) :
    rows₁ = rows₂ ∧ cols₁ = cols₂ ∧
      pseudoMinor Q m K γ rows₁ cols₁ = pseudoMinor Q m K γ rows₂ cols₂ := by
  rw [degree_pseudoMinor K hord hr₁ hc₁, degree_pseudoMinor K hord hr₂ hc₂] at hdeg
  obtain ⟨hr, hc⟩ := diagExp_inj hr₁ hc₁ hr₂ hc₂ hdeg
  exact ⟨hr, hc, by rw [hr, hc]⟩

/-- Any `u`-element set of positions in `A_γ` that are pairwise in NW-SE position is the diagonal
of a unique strict `u × u` submatrix of `A_γ`. -/
theorem existsUnique_strictMono_of_nwse_pairs {u : ℕ}
    {T : Finset (RowIdx Q m γ × ColIdx Q m γ)} (hcard : T.card = u)
    (hNWSE : (T : Set (RowIdx Q m γ × ColIdx Q m γ)).Pairwise IsNWSE) :
    ∃! rc : (Fin u → RowIdx Q m γ) × (Fin u → ColIdx Q m γ),
      StrictMono rc.1 ∧ StrictMono rc.2 ∧
        Finset.univ.image (fun i : Fin u ↦ (rc.1 i, rc.2 i)) = T := by
  have hfst_inj : Set.InjOn Prod.fst (T : Set (RowIdx Q m γ × ColIdx Q m γ)) := by
    intro a ha b hb hab; by_contra hne
    rcases hNWSE ha hb hne with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (ne_of_lt h) (by simp [hab])
  have hsnd_inj : Set.InjOn Prod.snd (T : Set (RowIdx Q m γ × ColIdx Q m γ)) := by
    intro a ha b hb hab; by_contra hne
    rcases hNWSE ha hb hne with ⟨_, h⟩ | ⟨_, h⟩ <;> exact (ne_of_lt h) (by simp [hab])
  let R : Finset (RowIdx Q m γ) := T.image Prod.fst
  let C : Finset (ColIdx Q m γ) := T.image Prod.snd
  have hR : R.card = u := by rw [Finset.card_image_of_injOn hfst_inj, hcard]
  have hC : C.card = u := by rw [Finset.card_image_of_injOn hsnd_inj, hcard]
  let rows : Fin u → RowIdx Q m γ := R.orderEmbOfFin hR
  let cols : Fin u → ColIdx Q m γ := C.orderEmbOfFin hC
  have hrows : StrictMono rows := (R.orderEmbOfFin hR).strictMono
  have hcols : StrictMono cols := (C.orderEmbOfFin hC).strictMono
  have hex : ∀ i : Fin u, ∃ c : ColIdx Q m γ, (rows i, c) ∈ T := fun i ↦ by
    obtain ⟨⟨r, c⟩, hrc, hr⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem R hR i)
    exact ⟨c, by change r = rows i at hr; rw [← hr]; exact hrc⟩
  let f : Fin u → ColIdx Q m γ := fun i ↦ (hex i).choose
  have hf_mem : ∀ i : Fin u, (rows i, f i) ∈ T := fun i ↦ (hex i).choose_spec
  have hf_strict : StrictMono f := fun i j hij ↦ by
    have hne : (rows i, f i) ≠ (rows j, f j) := fun heq ↦
      (ne_of_lt (hrows hij)) (Prod.ext_iff.mp heq).1
    rcases hNWSE (hf_mem i) (hf_mem j) hne with ⟨_, hlt⟩ | ⟨hgt, _⟩
    · exact hlt
    · exact (not_lt_of_gt (hrows hij) hgt).elim
  have hf_range : Set.range f = Set.range cols := by
    ext c; rw [Finset.range_orderEmbOfFin C hC]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨(rows i, f i), hf_mem i, rfl⟩
    · intro hc
      obtain ⟨⟨r, c'⟩, hrc, hc'⟩ := Finset.mem_image.mp hc
      dsimp at hc'; subst hc'
      have hrR : r ∈ (R : Set (RowIdx Q m γ)) := Finset.mem_image.mpr ⟨(r, c'), hrc, rfl⟩
      rw [← Finset.range_orderEmbOfFin R hR] at hrR
      obtain ⟨i, hi⟩ := hrR
      refine ⟨i, (Prod.ext_iff.mp (hfst_inj (hf_mem i) hrc (by simpa [rows] using hi))).2⟩
  have hf_eq : f = cols := strictMono_eq_of_range_eq hf_strict hcols hf_range
  have him : Finset.univ.image (fun i : Fin u ↦ (rows i, cols i)) = T := by
    ext ⟨r, c⟩
    constructor
    · intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      rw [← hi, ← hf_eq]; exact hf_mem i
    · intro hrc
      have hrR : r ∈ (R : Set (RowIdx Q m γ)) := Finset.mem_image.mpr ⟨(r, c), hrc, rfl⟩
      rw [← Finset.range_orderEmbOfFin R hR] at hrR
      obtain ⟨i, hi⟩ := hrR
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      rw [← hf_eq]
      exact hfst_inj (hf_mem i) hrc (by simpa [rows] using hi)
  refine ⟨(rows, cols), ⟨hrows, hcols, him⟩, ?_⟩
  rintro ⟨rows', cols'⟩ ⟨hr', hc', him'⟩
  have heq_im := him'.trans him.symm
  have hr_r : Set.range rows' = Set.range rows := by
    ext r; constructor
    · rintro ⟨i, rfl⟩
      have hm : (rows' i, cols' i) ∈ Finset.univ.image (fun j : Fin u ↦ (rows j, cols j)) := by
        rw [← heq_im]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
      exact ⟨j, (Prod.ext_iff.mp hj).1⟩
    · rintro ⟨i, rfl⟩
      have hm : (rows i, cols i) ∈ Finset.univ.image (fun j : Fin u ↦ (rows' j, cols' j)) := by
        rw [heq_im]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
      exact ⟨j, (Prod.ext_iff.mp hj).1⟩
  have hc_r : Set.range cols' = Set.range cols := by
    ext c; constructor
    · rintro ⟨i, rfl⟩
      have hm : (rows' i, cols' i) ∈ Finset.univ.image (fun j : Fin u ↦ (rows j, cols j)) := by
        rw [← heq_im]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
      exact ⟨j, (Prod.ext_iff.mp hj).2⟩
    · rintro ⟨i, rfl⟩
      have hm : (rows i, cols i) ∈ Finset.univ.image (fun j : Fin u ↦ (rows' j, cols' j)) := by
        rw [heq_im]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
      exact ⟨j, (Prod.ext_iff.mp hj).2⟩
  exact Prod.ext (strictMono_eq_of_range_eq hr' hrows hr_r)
    (strictMono_eq_of_range_eq hc' hcols hc_r)

/-- Any `u`-element subset `S` of `Set.range (phi Q m γ)` whose preimages in `A_γ` are pairwise
in NW-SE position is the diagonal support of a unique strict `u × u` minor of `A_γ`. -/
theorem existsUnique_minor_of_nwse {u : ℕ} {S : Finset (LatticePoint Q m)} (hcard : S.card = u)
    (hRange : ∀ p ∈ S, p ∈ Set.range (phi Q m γ))
    (hNWSE : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ∀ a b, phi Q m γ a = p → phi Q m γ b = q → IsNWSE a b) :
    ∃! rc : (Fin u → RowIdx Q m γ) × (Fin u → ColIdx Q m γ),
      StrictMono rc.1 ∧ StrictMono rc.2 ∧
        diagExp Q m γ rc.1 rc.2 = ∑ p ∈ S, Finsupp.single p 1 := by
  let T : Finset (RowIdx Q m γ × ColIdx Q m γ) :=
    Finset.univ.filter fun a ↦ phi Q m γ a ∈ S
  have hT_im : T.image (phi Q m γ) = S := by
    ext p
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hp; obtain ⟨a, ha⟩ := hRange p hp; exact ⟨a, ha.symm ▸ hp, ha⟩
  have hT_card : T.card = u := by
    rw [← hcard, ← hT_im, Finset.card_image_of_injective _ (phi_injective Q m γ)]
  have hT_nwse : (T : Set (RowIdx Q m γ × ColIdx Q m γ)).Pairwise IsNWSE := by
    intro a ha b hb hab
    exact hNWSE _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
      (fun h ↦ hab (phi_injective Q m γ h)) a b rfl rfl
  obtain ⟨rc, ⟨hr, hc, him⟩, _⟩ := existsUnique_strictMono_of_nwse_pairs hT_card hT_nwse
  have hdiag : diagExp Q m γ rc.1 rc.2 = ∑ p ∈ S, Finsupp.single p 1 := by
    rw [← hT_im, ← him, Finset.image_image, Finset.sum_image]
    · rfl
    · intro i _ j _ heq
      exact hr.injective (Prod.ext_iff.mp (phi_injective Q m γ heq)).1
  refine ⟨rc, ⟨hr, hc, hdiag⟩, ?_⟩
  rintro ⟨rows', cols'⟩ ⟨hr', hc', hdiag'⟩
  obtain ⟨h1, h2⟩ := diagExp_inj hr' hc' hr hc (hdiag'.trans hdiag.symm)
  exact Prod.ext h1 h2

end DiagonalLeadingTerm

/-! ### Concrete examples -/

/-- The 4-vertex, 8-arrow bipartite quiver from Section 1 (`sources = {0, 1}`, `sinks = {2, 3}`,
arrows `0, 1, 2 : 0 → 2`, `3, 4 : 0 → 3`, `5 : 1 → 2`, `6, 7 : 1 → 3`). -/
def fourVertexQuiver : BipartiteQuiver where
  numVertices := 4
  numArrows := 8
  isSink := fun
    | ⟨0, _⟩ | ⟨1, _⟩ => false
    | ⟨2, _⟩ | ⟨3, _⟩ => true
  src := fun
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => ⟨0, by decide⟩
    | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => ⟨1, by decide⟩
  tgt := fun
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨5, _⟩ => ⟨2, by decide⟩
    | ⟨3, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => ⟨3, by decide⟩
  src_not_sink := by decide
  tgt_is_sink := by decide

/-- Dimension vector `(4, 4, 3, 3)` for `fourVertexQuiver`, giving eight `3 × 4` blocks. -/
def fourVertexDim : Fin fourVertexQuiver.numVertices → ℕ
  | ⟨0, _⟩ | ⟨1, _⟩ => 4
  | ⟨2, _⟩ | ⟨3, _⟩ => 3

/-- Rank vector `(1, 1, 1, 1)` for `fourVertexQuiver`, selecting all `2 × 2` minors of
`A_1, ..., A_4`. -/
def fourVertexRank : Fin fourVertexQuiver.numVertices → ℕ := fun _ ↦ 1

theorem fourVertex_arrowCounts :
    outArrowsCard fourVertexQuiver ⟨0, by decide⟩ = 5 ∧
      outArrowsCard fourVertexQuiver ⟨1, by decide⟩ = 3 ∧
      inArrowsCard fourVertexQuiver ⟨2, by decide⟩ = 4 ∧
      inArrowsCard fourVertexQuiver ⟨3, by decide⟩ = 4 := by
  decide

/-- The canonical order witnesses that `IsConsistentOrder` is inhabited on the non-trivial
4-vertex, 8-arrow bipartite quiver `fourVertexQuiver`. -/
theorem fourVertex_consistentOrder_exists :
    ∃ ord : LinearOrder (LatticePoint fourVertexQuiver fourVertexDim),
      IsConsistentOrder fourVertexQuiver fourVertexDim ord :=
  ⟨canonicalOrder fourVertexQuiver fourVertexDim,
    isConsistentOrder_canonicalOrder fourVertexQuiver fourVertexDim⟩

/-- The single-arrow quiver `0 ← 1` (`1 ← 2` in 1-indexed notation) with one sink (`0`), one
source (`1`), and one arrow (`0 : 1 → 0`), used for the key `3 × 3` S-polynomial example. -/
def singleArrowQuiver : BipartiteQuiver where
  numVertices := 2
  numArrows := 1
  isSink := fun
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => false
  src := fun _ ↦ ⟨1, by decide⟩
  tgt := fun _ ↦ ⟨0, by decide⟩
  src_not_sink := by decide
  tgt_is_sink := by decide

/-- Dimension vector `(3, 3)` for `singleArrowQuiver`. -/
def singleArrowDim : Fin singleArrowQuiver.numVertices → ℕ := fun _ ↦ 3

/-- Helper constructing a lattice point `(0, i, j)` in the `3 × 3` single-arrow book. -/
def ex1Pt (i j : Fin 3) : LatticePoint singleArrowQuiver singleArrowDim :=
  ⟨⟨0, by decide⟩, i, j⟩

/-- The `2 × 2` S-polynomial cancellation identity from the key `3 × 3` example (0-indexed):
`x_{01} M - x_{10} N = -x_{20} P₁ + x_{02} P₂`. -/
theorem example1_sPoly_identity (K : Type*) [CommRing K] :
    let x := fun i j ↦ (MvPolynomial.X (ex1Pt i j) :
      MvPolynomial (LatticePoint singleArrowQuiver singleArrowDim) K)
    let M : MvPolynomial (LatticePoint singleArrowQuiver singleArrowDim) K :=
      (Matrix.of fun (r c : Fin 2) ↦
        x (if r = 0 then 1 else 2) (if c = 0 then 0 else 2)).det
    let N : MvPolynomial (LatticePoint singleArrowQuiver singleArrowDim) K :=
      (Matrix.of fun (r c : Fin 2) ↦
        x (if r = 0 then 0 else 2) (if c = 0 then 1 else 2)).det
    let P₁ : MvPolynomial (LatticePoint singleArrowQuiver singleArrowDim) K :=
      (Matrix.of fun (r c : Fin 2) ↦
        x (if r = 0 then 0 else 1) (if c = 0 then 1 else 2)).det
    let P₂ : MvPolynomial (LatticePoint singleArrowQuiver singleArrowDim) K :=
      (Matrix.of fun (r c : Fin 2) ↦
        x (if r = 0 then 1 else 2) (if c = 0 then 0 else 1)).det
    x 0 1 * M - x 1 0 * N = -(x 2 0) * P₁ + x 0 2 * P₂ := by
  intro x M N P₁ P₂
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [M, N, P₁, P₂, Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, h10]
  ring

end Papers.arxiv_2305_01724
