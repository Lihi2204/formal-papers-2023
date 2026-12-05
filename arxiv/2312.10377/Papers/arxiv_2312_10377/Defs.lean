module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumin Huang, Sergey Kitaev, Artem Pyatkin,
   "An embedding technique in the study of word-representabiliy of graphs", arXiv:2312.10377 (v1),
   https://arxiv.org/abs/2312.10377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SimplifiedDeBruijn
public import PaperLib.Combinatorics.WordRepresentable.Pullback
public import PaperLib.Combinatorics.WordRepresentable.Uniformization
public import PaperLib.Combinatorics.WordRepresentable.Orientation
public import PaperLib.Combinatorics.WordRepresentable.Characterization
public import PaperLib.Combinatorics.Words.DeBruijn
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Definitions, Conjectures, and Embedding Lemmas for Simplified de Bruijn and Permutation Graphs

This module introduces the core graph families, gap-word predicates, and embedding lemmas from
Sumin Huang, Sergey Kitaev, and Artem Pyatkin, "An embedding technique in the study of
word-representabiliy of graphs" (`arXiv:2312.10377v1`), formalized under standard Lean axioms on
top of the canonical `SimpleGraph.simplifiedDeBruijnGraph` carrier and
`SimpleGraph.PetyukConjecture` from `PaperLib.Combinatorics.SimpleGraph.SimplifiedDeBruijn`:

1. **Gap words and simplified de Bruijn subgraphs**:
   `IsGapWord m w`, `gapWordSet m n k` ($A^n_m(k)$), `GapWordVertex m n k`, and the gap-word
   induced subgraph `subSimplifiedDeBruijnGraph m n k` ($S_m(n,k)$) of
   `SimpleGraph.simplifiedDeBruijnGraph (Fin k) n` ($S(n,k)$), together with the $m = 0$
   isomorphism `subSimplifiedDeBruijnGraphZeroIso`.
2. **Monotone gap-word subgraphs and reversal symmetry**:
   `IsIncGapWord`, `IsDecGapWord`, `incGapWordSet` ($A^n_m(k,<)$), `decGapWordSet` ($A^n_m(k,>)$),
   `incSimplifiedDeBruijnGraph` ($S^<_m(n,k)$), `decSimplifiedDeBruijnGraph` ($S^>_m(n,k)$), word
   reversal `reverseVertex`, and the canonical isomorphism `incDecIso` showing that bipartiteness
   of $S^>_m(n,k)$ reduces to bipartiteness of $S^<_m(n,k)$.
3. **Simplified graphs of overlapping permutations**:
   `OverlappingPermAdj`, `overlappingPermDigraph n` ($P(n)$), and `overlappingPermGraph n`
   ($SP(n)$).
4. **Petyuk's Conjecture (imported from `PaperLib`)**:
   `SimpleGraph.PetyukConjecture` asserting that `SimpleGraph.simplifiedDeBruijnGraph (Fin k) n` is
   not word-representable for all `4 ≤ n` and `3 ≤ k`.
5. **Embedding lemmas**:
   alphabet-increment and scaling graph embeddings (`subSimplifiedDeBruijnGraphEmbSucc`,
   `subSimplifiedDeBruijnGraphEmbLe`, `subSimplifiedDeBruijnGraphEmbMul`,
   `incSimplifiedDeBruijnGraphEmbLe`), subgraph containments, and downward transfer of
   non-word-representability.
6. **Small-graph sanity witnesses**:
   explicit structural checks matching Figure 1 ($S(3,2)$ and $S_1(3,2)$) and Figure 2 ($SP(1)$,
   $SP(2)$, and $SP(3)$).

## Main declarations

- `IsGapWord`, `gapWordSet`, `GapWordVertex`, `subSimplifiedDeBruijnGraph`,
  `subSimplifiedDeBruijnGraphZeroIso`, `isWordRepresentable_subSimplifiedDeBruijnGraph_zero_iff`
  (built on `SimpleGraph.simplifiedDeBruijnGraph` and `SimpleGraph.PetyukConjecture` from
  `PaperLib.Combinatorics.SimpleGraph.SimplifiedDeBruijn`)
- `IsIncGapWord`, `IsDecGapWord`, `incGapWordSet`, `decGapWordSet`,
  `incSimplifiedDeBruijnGraph`, `decSimplifiedDeBruijnGraph`, `reverseVertex`, `incDecIso`,
  `isBipartite_decSimplifiedDeBruijnGraph_iff_inc`
- `OverlappingPermAdj`, `overlappingPermAdj_iff_lt_iff`, `overlappingPermDigraph`,
  `overlappingPermGraph`
- `subSimplifiedDeBruijnGraphEmbSucc`, `subSimplifiedDeBruijnGraph_isContained_succ`,
  `subSimplifiedDeBruijnGraphEmbLe`, `subSimplifiedDeBruijnGraphEmbMul`,
  `subSimplifiedDeBruijnGraph_isContained_mul`,
  `not_isWordRepresentable_subSimplifiedDeBruijnGraph_of_le`,
  `not_isWordRepresentable_subSimplifiedDeBruijnGraph_mul`,
  `incSimplifiedDeBruijnGraphEmbLe`
- Sanity witnesses: `card_gapWordVertex_one_three_two`,
  `adj_subSimplifiedDeBruijnGraph_one_three_two`, `adj_simplifiedDeBruijnGraph_101_010`,
  `adj_simplifiedDeBruijnGraph_101_011`, `not_adj_simplifiedDeBruijnGraph_111_000`,
  `card_perm_one`, `overlappingPermGraph_one_eq_bot`, `card_perm_two`,
  `overlappingPermGraph_two_eq_top`, `adj_overlappingPermGraph_three_123_132`,
  `adj_overlappingPermGraph_three_123_213`, `not_adj_overlappingPermGraph_three_123_321`

## Source correspondence

Corresponds to `simpl-deBruijn-final.tex`:
- Section 1.1 & Figure 1 (`\label{graph-ex-1}`): `SimpleGraph.simplifiedDeBruijnGraph` (from
  `PaperLib.Combinatorics.SimpleGraph.SimplifiedDeBruijn`), `IsGapWord`, `gapWordSet`,
  `GapWordVertex`, `subSimplifiedDeBruijnGraph`, and `S(3,2)` / `S_1(3,2)` witnesses.
- Section 1.2 & Figure 2 (`\label{graph-ex-2}`): `OverlappingPermAdj`, `overlappingPermDigraph`,
  `overlappingPermGraph`, and `SP(1)` / `SP(2)` / `SP(3)` witnesses.
- Section 1.4 (`\label{conj}`): `SimpleGraph.PetyukConjecture` (from
  `PaperLib.Combinatorics.SimpleGraph.SimplifiedDeBruijn`).
- Section 2 (`\label{obs}`): `subSimplifiedDeBruijnGraphEmbSucc`,
  `subSimplifiedDeBruijnGraph_isContained_succ`, `subSimplifiedDeBruijnGraphEmbLe`,
  `subSimplifiedDeBruijnGraphEmbMul`, `subSimplifiedDeBruijnGraph_isContained_mul`,
  `not_isWordRepresentable_subSimplifiedDeBruijnGraph_of_le`,
  `not_isWordRepresentable_subSimplifiedDeBruijnGraph_mul`.
- Section 4.2: `IsIncGapWord`, `IsDecGapWord`, `incGapWordSet`, `decGapWordSet`,
  `incSimplifiedDeBruijnGraph`, `decSimplifiedDeBruijnGraph`, `reverseVertex`, `incDecIso`,
  `isBipartite_decSimplifiedDeBruijnGraph_iff_inc`, `incSimplifiedDeBruijnGraphEmbLe`.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2312_10377

open SimpleGraph

/-! ### 1. Gap Words and Simplified de Bruijn Graphs -/

section GapWords

/-- A word `w` over `Fin k` is an `m`-gap word if every pair of consecutive letters differs by at
least `m`. -/
def IsGapWord (m : ℕ) {k : ℕ} (w : List (Fin k)) : Prop :=
  ∀ i, (hi : i + 1 < w.length) → w[i].val + m ≤ w[i + 1].val ∨ w[i + 1].val + m ≤ w[i].val

/-- Definitional unfolding of `IsGapWord`. -/
lemma isGapWord_def (m : ℕ) {k : ℕ} (w : List (Fin k)) :
    IsGapWord m w =
      (∀ i, (hi : i + 1 < w.length) →
        w[i].val + m ≤ w[i + 1].val ∨ w[i + 1].val + m ≤ w[i].val) := rfl

/-- Characterization of `IsGapWord m w` via consecutive letter inequalities. -/
@[simp, grind =]
lemma isGapWord_iff {m k : ℕ} {w : List (Fin k)} :
    IsGapWord m w ↔
      ∀ i, (hi : i + 1 < w.length) →
        w[i].val + m ≤ w[i + 1].val ∨ w[i + 1].val + m ≤ w[i].val := Iff.rfl

/-- Equivalent absolute-difference characterization of `IsGapWord m w`. -/
lemma isGapWord_iff_natAbs {m k : ℕ} {w : List (Fin k)} :
    IsGapWord m w ↔
      ∀ i, (hi : i + 1 < w.length) →
        m ≤ Int.natAbs ((w[i].val : ℤ) - (w[i + 1].val : ℤ)) :=
  ⟨fun h i hi ↦ by have := h i hi; omega, fun h i hi ↦ by have := h i hi; omega⟩

/-- Every word over `Fin k` is a `0`-gap word. -/
lemma isGapWord_zero {k : ℕ} (w : List (Fin k)) : IsGapWord 0 w := by
  rw [isGapWord_iff]
  intro i hi
  omega

/-- Any `m₂`-gap word is also an `m₁`-gap word whenever `m₁ ≤ m₂`. -/
lemma isGapWord_mono {m₁ m₂ k : ℕ} (hm : m₁ ≤ m₂) {w : List (Fin k)} (hw : IsGapWord m₂ w) :
    IsGapWord m₁ w := by
  rw [isGapWord_iff] at hw ⊢
  intro i hi
  rcases hw i hi with h | h <;> [exact .inl (by omega); exact .inr (by omega)]

/-- Decidability of `IsGapWord m` on finite words over `Fin k`. -/
instance instDecidablePredIsGapWord (m k : ℕ) : DecidablePred (IsGapWord m (k := k)) :=
  fun w ↦ decidable_of_iff
    (∀ i : Fin (w.length - 1),
      w[i.1].val + m ≤ w[i.1 + 1].val ∨ w[i.1 + 1].val + m ≤ w[i.1].val)
    ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.1 (by omega)⟩

/-- The set $A^n_m(k)$ of length-`n` `m`-gap words over `Fin k`. -/
def gapWordSet (m n k : ℕ) : Set (DeBruijnVertex (Fin k) n) :=
  {u | IsGapWord m u.val}

/-- Definitional unfolding of `gapWordSet`. -/
lemma gapWordSet_def (m n k : ℕ) :
    gapWordSet m n k = {u | IsGapWord m u.val} := rfl

/-- Membership characterization for `gapWordSet`. -/
@[simp, grind =]
lemma mem_gapWordSet {m n k : ℕ} {u : DeBruijnVertex (Fin k) n} :
    u ∈ gapWordSet m n k ↔ IsGapWord m u.val := Iff.rfl

/-- At `m = 0`, `gapWordSet 0 n k` contains all length-`n` words over `Fin k`. -/
lemma gapWordSet_zero (n k : ℕ) : gapWordSet 0 n k = Set.univ := by
  ext u
  simpa only [Set.mem_univ, iff_true, mem_gapWordSet] using isGapWord_zero u.val

/-- Decidable membership in `gapWordSet m n k`. -/
instance instDecidableMemGapWordSet (m n k : ℕ) :
    DecidablePred (· ∈ gapWordSet m n k) :=
  fun u ↦ inferInstanceAs (Decidable (IsGapWord m u.val))

/-- Vertex subtype $A^n_m(k)$ of `m`-gap words of length `n` over `Fin k`. -/
abbrev GapWordVertex (m n k : ℕ) := ↥(gapWordSet m n k)

/-- The subgraph $S_m(n, k)$ of `simplifiedDeBruijnGraph (Fin k) n` induced by `gapWordSet m n k`.
-/
def subSimplifiedDeBruijnGraph (m n k : ℕ) : SimpleGraph (GapWordVertex m n k) :=
  (simplifiedDeBruijnGraph (Fin k) n).induce (gapWordSet m n k)

/-- Definitional unfolding of `subSimplifiedDeBruijnGraph`. -/
lemma subSimplifiedDeBruijnGraph_def (m n k : ℕ) :
    subSimplifiedDeBruijnGraph m n k =
      (simplifiedDeBruijnGraph (Fin k) n).induce (gapWordSet m n k) := rfl

/-- Adjacency characterization of `subSimplifiedDeBruijnGraph m n k`. -/
@[simp, grind =]
lemma subSimplifiedDeBruijnGraph_adj {m n k : ℕ} {u v : GapWordVertex m n k} :
    (subSimplifiedDeBruijnGraph m n k).Adj u v ↔
      (simplifiedDeBruijnGraph (Fin k) n).Adj u.1 v.1 := Iff.rfl

/-- Decidability of adjacency in `subSimplifiedDeBruijnGraph m n k`. -/
instance instDecidableRelSubSimplifiedDeBruijnGraphAdj (m n k : ℕ) :
    DecidableRel (subSimplifiedDeBruijnGraph m n k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((simplifiedDeBruijnGraph (Fin k) n).Adj u.1 v.1))

/-- Canonical graph isomorphism between `subSimplifiedDeBruijnGraph 0 n k` ($S_0(n, k)$) and
`simplifiedDeBruijnGraph (Fin k) n` ($S(n, k)$). -/
def subSimplifiedDeBruijnGraphZeroIso (n k : ℕ) :
    subSimplifiedDeBruijnGraph 0 n k ≃g simplifiedDeBruijnGraph (Fin k) n where
  toFun u := u.1
  invFun u := ⟨u, mem_gapWordSet.mpr (isGapWord_zero u.val)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward application of `subSimplifiedDeBruijnGraphZeroIso`. -/
@[simp, grind =]
lemma subSimplifiedDeBruijnGraphZeroIso_apply (n k : ℕ) (u : GapWordVertex 0 n k) :
    subSimplifiedDeBruijnGraphZeroIso n k u = u.1 := rfl

/-- Inverse application of `subSimplifiedDeBruijnGraphZeroIso`. -/
@[simp, grind =]
lemma subSimplifiedDeBruijnGraphZeroIso_symm_apply (n k : ℕ)
    (u : DeBruijnVertex (Fin k) n) :
    ((subSimplifiedDeBruijnGraphZeroIso n k).symm u).1 = u := rfl

/-- $S_0(n, k)$ is word-representable if and only if $S(n, k)$ is word-representable. -/
theorem isWordRepresentable_subSimplifiedDeBruijnGraph_zero_iff (n k : ℕ) :
    (subSimplifiedDeBruijnGraph 0 n k).IsWordRepresentable ↔
      (simplifiedDeBruijnGraph (Fin k) n).IsWordRepresentable :=
  (subSimplifiedDeBruijnGraphZeroIso n k).isWordRepresentable_iff

end GapWords

/-! ### 2. Increasing and Decreasing Gap-Word Subgraphs -/

section MonotoneGapWords

/-- A word `w` over `Fin k` is an increasing `m`-gap word if `w[i] + m ≤ w[i + 1]` at every
consecutive pair. -/
def IsIncGapWord (m : ℕ) {k : ℕ} (w : List (Fin k)) : Prop :=
  ∀ i, (hi : i + 1 < w.length) → w[i].val + m ≤ w[i + 1].val

/-- A word `w` over `Fin k` is a decreasing `m`-gap word if `w[i + 1] + m ≤ w[i]` at every
consecutive pair. -/
def IsDecGapWord (m : ℕ) {k : ℕ} (w : List (Fin k)) : Prop :=
  ∀ i, (hi : i + 1 < w.length) → w[i + 1].val + m ≤ w[i].val

/-- Definitional unfolding of `IsIncGapWord`. -/
lemma isIncGapWord_def (m : ℕ) {k : ℕ} (w : List (Fin k)) :
    IsIncGapWord m w =
      (∀ i, (hi : i + 1 < w.length) → w[i].val + m ≤ w[i + 1].val) := rfl

/-- Definitional unfolding of `IsDecGapWord`. -/
lemma isDecGapWord_def (m : ℕ) {k : ℕ} (w : List (Fin k)) :
    IsDecGapWord m w =
      (∀ i, (hi : i + 1 < w.length) → w[i + 1].val + m ≤ w[i].val) := rfl

/-- Characterization of `IsIncGapWord m w`. -/
@[simp, grind =]
lemma isIncGapWord_iff {m k : ℕ} {w : List (Fin k)} :
    IsIncGapWord m w ↔
      ∀ i, (hi : i + 1 < w.length) → w[i].val + m ≤ w[i + 1].val := Iff.rfl

/-- Characterization of `IsDecGapWord m w`. -/
@[simp, grind =]
lemma isDecGapWord_iff {m k : ℕ} {w : List (Fin k)} :
    IsDecGapWord m w ↔
      ∀ i, (hi : i + 1 < w.length) → w[i + 1].val + m ≤ w[i].val := Iff.rfl

/-- Decidability of `IsIncGapWord m`. -/
instance instDecidablePredIsIncGapWord (m k : ℕ) : DecidablePred (IsIncGapWord m (k := k)) :=
  fun w ↦ decidable_of_iff
    (∀ i : Fin (w.length - 1), w[i.1].val + m ≤ w[i.1 + 1].val)
    ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.1 (by omega)⟩

/-- Decidability of `IsDecGapWord m`. -/
instance instDecidablePredIsDecGapWord (m k : ℕ) : DecidablePred (IsDecGapWord m (k := k)) :=
  fun w ↦ decidable_of_iff
    (∀ i : Fin (w.length - 1), w[i.1 + 1].val + m ≤ w[i.1].val)
    ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.1 (by omega)⟩

/-- Every increasing `m`-gap word is an `m`-gap word. -/
lemma isGapWord_of_isIncGapWord {m k : ℕ} {w : List (Fin k)} (hw : IsIncGapWord m w) :
    IsGapWord m w :=
  fun i hi ↦ .inl (hw i hi)

/-- Every decreasing `m`-gap word is an `m`-gap word. -/
lemma isGapWord_of_isDecGapWord {m k : ℕ} {w : List (Fin k)} (hw : IsDecGapWord m w) :
    IsGapWord m w :=
  fun i hi ↦ .inr (hw i hi)

/-- Any increasing `m₂`-gap word is an increasing `m₁`-gap word when `m₁ ≤ m₂`. -/
lemma isIncGapWord_mono {m₁ m₂ k : ℕ} (hm : m₁ ≤ m₂) {w : List (Fin k)}
    (hw : IsIncGapWord m₂ w) : IsIncGapWord m₁ w :=
  fun i hi ↦ (Nat.add_le_add_left hm _).trans (hw i hi)

/-- Any decreasing `m₂`-gap word is a decreasing `m₁`-gap word when `m₁ ≤ m₂`. -/
lemma isDecGapWord_mono {m₁ m₂ k : ℕ} (hm : m₁ ≤ m₂) {w : List (Fin k)}
    (hw : IsDecGapWord m₂ w) : IsDecGapWord m₁ w :=
  fun i hi ↦ (Nat.add_le_add_left hm _).trans (hw i hi)

/-- Cumulative growth bound along an increasing `m`-gap word: `w[i] + (j - i) * m ≤ w[j]` for
`i ≤ j < w.length`. -/
lemma IsIncGapWord.getElem_add_mul_le {m k : ℕ} {w : List (Fin k)} (hw : IsIncGapWord m w)
    {i j : ℕ} (hij : i ≤ j) (hj : j < w.length) :
    w[i].val + (j - i) * m ≤ w[j].val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hstep := hw (i + d) (by omega)
    simp only [Nat.add_assoc] at hstep
    simp only [Nat.add_sub_cancel_left] at hprev ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Cumulative descent bound along a decreasing `m`-gap word: `w[j] + (j - i) * m ≤ w[i]` for
`i ≤ j < w.length`. -/
lemma IsDecGapWord.getElem_add_mul_le {m k : ℕ} {w : List (Fin k)} (hw : IsDecGapWord m w)
    {i j : ℕ} (hij : i ≤ j) (hj : j < w.length) :
    w[j].val + (j - i) * m ≤ w[i].val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hstep := hw (i + d) (by omega)
    simp only [Nat.add_assoc] at hstep
    simp only [Nat.add_sub_cancel_left] at hprev ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The set $A^n_m(k, <)$ of increasing `m`-gap words in $A^n_m(k)$. -/
def incGapWordSet (m n k : ℕ) : Set (GapWordVertex m n k) :=
  {u | IsIncGapWord m u.1.val}

/-- The set $A^n_m(k, >)$ of decreasing `m`-gap words in $A^n_m(k)$. -/
def decGapWordSet (m n k : ℕ) : Set (GapWordVertex m n k) :=
  {u | IsDecGapWord m u.1.val}

/-- Definitional unfolding of `incGapWordSet`. -/
lemma incGapWordSet_def (m n k : ℕ) :
    incGapWordSet m n k = {u | IsIncGapWord m u.1.val} := rfl

/-- Definitional unfolding of `decGapWordSet`. -/
lemma decGapWordSet_def (m n k : ℕ) :
    decGapWordSet m n k = {u | IsDecGapWord m u.1.val} := rfl

/-- Membership characterization for `incGapWordSet`. -/
@[simp, grind =]
lemma mem_incGapWordSet {m n k : ℕ} {u : GapWordVertex m n k} :
    u ∈ incGapWordSet m n k ↔ IsIncGapWord m u.1.val := Iff.rfl

/-- Membership characterization for `decGapWordSet`. -/
@[simp, grind =]
lemma mem_decGapWordSet {m n k : ℕ} {u : GapWordVertex m n k} :
    u ∈ decGapWordSet m n k ↔ IsDecGapWord m u.1.val := Iff.rfl

/-- Decidable membership in `incGapWordSet m n k`. -/
instance instDecidableMemIncGapWordSet (m n k : ℕ) :
    DecidablePred (· ∈ incGapWordSet m n k) :=
  fun u ↦ inferInstanceAs (Decidable (IsIncGapWord m u.1.val))

/-- Decidable membership in `decGapWordSet m n k`. -/
instance instDecidableMemDecGapWordSet (m n k : ℕ) :
    DecidablePred (· ∈ decGapWordSet m n k) :=
  fun u ↦ inferInstanceAs (Decidable (IsDecGapWord m u.1.val))

/-- The subgraph $S^<_m(n, k)$ of $S_m(n, k)$ induced by increasing `m`-gap words. -/
def incSimplifiedDeBruijnGraph (m n k : ℕ) : SimpleGraph (incGapWordSet m n k) :=
  (subSimplifiedDeBruijnGraph m n k).induce (incGapWordSet m n k)

/-- The subgraph $S^>_m(n, k)$ of $S_m(n, k)$ induced by decreasing `m`-gap words. -/
def decSimplifiedDeBruijnGraph (m n k : ℕ) : SimpleGraph (decGapWordSet m n k) :=
  (subSimplifiedDeBruijnGraph m n k).induce (decGapWordSet m n k)

/-- Definitional unfolding of `incSimplifiedDeBruijnGraph`. -/
lemma incSimplifiedDeBruijnGraph_def (m n k : ℕ) :
    incSimplifiedDeBruijnGraph m n k =
      (subSimplifiedDeBruijnGraph m n k).induce (incGapWordSet m n k) := rfl

/-- Definitional unfolding of `decSimplifiedDeBruijnGraph`. -/
lemma decSimplifiedDeBruijnGraph_def (m n k : ℕ) :
    decSimplifiedDeBruijnGraph m n k =
      (subSimplifiedDeBruijnGraph m n k).induce (decGapWordSet m n k) := rfl

/-- Adjacency characterization of `incSimplifiedDeBruijnGraph m n k`. -/
@[simp, grind =]
lemma incSimplifiedDeBruijnGraph_adj {m n k : ℕ} {u v : incGapWordSet m n k} :
    (incSimplifiedDeBruijnGraph m n k).Adj u v ↔
      (simplifiedDeBruijnGraph (Fin k) n).Adj u.1.1 v.1.1 := Iff.rfl

/-- Adjacency characterization of `decSimplifiedDeBruijnGraph m n k`. -/
@[simp, grind =]
lemma decSimplifiedDeBruijnGraph_adj {m n k : ℕ} {u v : decGapWordSet m n k} :
    (decSimplifiedDeBruijnGraph m n k).Adj u v ↔
      (simplifiedDeBruijnGraph (Fin k) n).Adj u.1.1 v.1.1 := Iff.rfl

/-- Decidability of adjacency in `incSimplifiedDeBruijnGraph m n k`. -/
instance instDecidableRelIncSimplifiedDeBruijnGraphAdj (m n k : ℕ) :
    DecidableRel (incSimplifiedDeBruijnGraph m n k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((simplifiedDeBruijnGraph (Fin k) n).Adj u.1.1 v.1.1))

/-- Decidability of adjacency in `decSimplifiedDeBruijnGraph m n k`. -/
instance instDecidableRelDecSimplifiedDeBruijnGraphAdj (m n k : ℕ) :
    DecidableRel (decSimplifiedDeBruijnGraph m n k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((simplifiedDeBruijnGraph (Fin k) n).Adj u.1.1 v.1.1))

/-- Letter-order reversal on `DeBruijnVertex (Fin k) n`. -/
def reverseVertex {n k : ℕ} (u : DeBruijnVertex (Fin k) n) : DeBruijnVertex (Fin k) n :=
  DeBruijnVertex.mk u.val.reverse (by simp)

/-- Underlying word of `reverseVertex u`. -/
@[simp, grind =]
lemma reverseVertex_val {n k : ℕ} (u : DeBruijnVertex (Fin k) n) :
    (reverseVertex u).val = u.val.reverse := rfl

/-- Reversing a de Bruijn vertex twice returns the original vertex. -/
@[simp, grind =]
lemma reverseVertex_reverseVertex {n k : ℕ} (u : DeBruijnVertex (Fin k) n) :
    reverseVertex (reverseVertex u) = u :=
  DeBruijnVertex.ext (List.reverse_reverse u.val)

private lemma reverseVertex_injective {n k : ℕ} :
    Function.Injective (reverseVertex (n := n) (k := k)) :=
  fun _ _ h ↦ by simpa using congrArg reverseVertex h

/-- Reversal reverses the direction of de Bruijn shift arcs. -/
lemma deBruijnAdj_reverseVertex_iff {n k : ℕ} {u v : DeBruijnVertex (Fin k) n} :
    DeBruijnAdj (reverseVertex u) (reverseVertex v) ↔ DeBruijnAdj v u := by
  constructor
  · rintro ⟨x, a, b, hu, hv⟩
    refine ⟨x.reverse, b, a, ?_, ?_⟩
    · have hv' := congrArg List.reverse hv
      simpa using hv'
    · have hu' := congrArg List.reverse hu
      simpa using hu'
  · rintro ⟨x, a, b, hv, hu⟩
    refine ⟨x.reverse, b, a, ?_, ?_⟩
    · simp [hu]
    · simp [hv]

/-- Word reversal is an automorphism of `simplifiedDeBruijnGraph (Fin k) n`. -/
lemma simplifiedDeBruijnGraph_adj_reverseVertex_iff {n k : ℕ}
    {u v : DeBruijnVertex (Fin k) n} :
    (simplifiedDeBruijnGraph (Fin k) n).Adj (reverseVertex u) (reverseVertex v) ↔
      (simplifiedDeBruijnGraph (Fin k) n).Adj u v := by
  simp only [simplifiedDeBruijnGraph_adj, reverseVertex_injective.ne_iff,
    deBruijnAdj_reverseVertex_iff, or_comm]

private lemma isGapWord_reverse_of_isGapWord {m k : ℕ} {w : List (Fin k)}
    (hw : IsGapWord m w) : IsGapWord m w.reverse := by
  rw [isGapWord_iff] at hw ⊢
  intro i hi
  rw [List.length_reverse] at hi
  have hj : w.length - 2 - i + 1 < w.length := by omega
  have h1 : w.length - 1 - i = w.length - 2 - i + 1 := by omega
  have h2 : w.length - 1 - (i + 1) = w.length - 2 - i := by omega
  rcases hw (w.length - 2 - i) hj with h | h
  · right
    simpa only [List.getElem_reverse, h1, h2] using h
  · left
    simpa only [List.getElem_reverse, h1, h2] using h

/-- Reversing a word preserves the `m`-gap word property. -/
lemma isGapWord_reverse_iff {m k : ℕ} {w : List (Fin k)} :
    IsGapWord m w.reverse ↔ IsGapWord m w :=
  ⟨fun h ↦ by simpa using isGapWord_reverse_of_isGapWord h, isGapWord_reverse_of_isGapWord⟩

/-- A reversed word is an increasing `m`-gap word if and only if the original word is a decreasing
`m`-gap word. -/
lemma isIncGapWord_reverse_iff {m k : ℕ} {w : List (Fin k)} :
    IsIncGapWord m w.reverse ↔ IsDecGapWord m w := by
  simp only [isIncGapWord_iff, isDecGapWord_iff, List.length_reverse]
  constructor
  · intro h j hj
    have hi : w.length - 2 - j + 1 < w.length := by omega
    have hrev := h (w.length - 2 - j) hi
    have h1 : w.length - 1 - (w.length - 2 - j) = j + 1 := by omega
    have h2 : w.length - 1 - (w.length - 2 - j + 1) = j := by omega
    simpa only [List.getElem_reverse, h1, h2] using hrev
  · intro h i hi
    have hj : w.length - 2 - i + 1 < w.length := by omega
    have hdec := h (w.length - 2 - i) hj
    have h1 : w.length - 1 - i = w.length - 2 - i + 1 := by omega
    have h2 : w.length - 1 - (i + 1) = w.length - 2 - i := by omega
    simpa only [List.getElem_reverse, h1, h2] using hdec

/-- A reversed word is a decreasing `m`-gap word if and only if the original word is an increasing
`m`-gap word. -/
lemma isDecGapWord_reverse_iff {m k : ℕ} {w : List (Fin k)} :
    IsDecGapWord m w.reverse ↔ IsIncGapWord m w := by
  have h := isIncGapWord_reverse_iff (m := m) (w := w.reverse)
  simpa only [List.reverse_reverse] using h.symm

/-- Canonical graph isomorphism between $S^<_m(n, k)$ and $S^>_m(n, k)$ given by word
reversal. -/
def incDecIso (m n k : ℕ) :
    incSimplifiedDeBruijnGraph m n k ≃g decSimplifiedDeBruijnGraph m n k where
  toFun u := ⟨⟨reverseVertex u.1.1,
    mem_gapWordSet.mpr (isGapWord_reverse_iff.mpr u.1.2)⟩,
    mem_decGapWordSet.mpr (isDecGapWord_reverse_iff.mpr u.2)⟩
  invFun u := ⟨⟨reverseVertex u.1.1,
    mem_gapWordSet.mpr (isGapWord_reverse_iff.mpr u.1.2)⟩,
    mem_incGapWordSet.mpr (isIncGapWord_reverse_iff.mpr u.2)⟩
  left_inv u := by
    ext1; ext1
    exact reverseVertex_reverseVertex u.1.1
  right_inv u := by
    ext1; ext1
    exact reverseVertex_reverseVertex u.1.1
  map_rel_iff' := simplifiedDeBruijnGraph_adj_reverseVertex_iff

/-- Underlying vertex of `incDecIso m n k u`. -/
@[simp, grind =]
lemma incDecIso_apply (m n k : ℕ) (u : incGapWordSet m n k) :
    (incDecIso m n k u).1.1 = reverseVertex u.1.1 := rfl

/-- Underlying vertex of `(incDecIso m n k).symm u`. -/
@[simp, grind =]
lemma incDecIso_symm_apply (m n k : ℕ) (u : decGapWordSet m n k) :
    ((incDecIso m n k).symm u).1.1 = reverseVertex u.1.1 := rfl

/-- $S^>_m(n, k)$ is bipartite if and only if $S^<_m(n, k)$ is bipartite. -/
theorem isBipartite_decSimplifiedDeBruijnGraph_iff_inc (m n k : ℕ) :
    (decSimplifiedDeBruijnGraph m n k).IsBipartite ↔
      (incSimplifiedDeBruijnGraph m n k).IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp (incDecIso m n k).toHom⟩,
    fun ⟨c⟩ ↦ ⟨c.comp (incDecIso m n k).symm.toHom⟩⟩

end MonotoneGapWords

/-! ### 3. Simplified Graph of Overlapping Permutations -/

section OverlappingPerms

/-- Directed overlap condition from permutation `σ` to permutation `π` of `Fin n`: the relative
order of the last `n - 1` entries of `σ` matches the relative order of the first `n - 1` entries
of `π`. -/
def OverlappingPermAdj {n : ℕ} (σ π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin (n - 1), i < j →
    (σ ⟨i.1 + 1, by omega⟩ < σ ⟨j.1 + 1, by omega⟩ ∧
      π ⟨i.1, by omega⟩ < π ⟨j.1, by omega⟩) ∨
    (σ ⟨j.1 + 1, by omega⟩ < σ ⟨i.1 + 1, by omega⟩ ∧
      π ⟨j.1, by omega⟩ < π ⟨i.1, by omega⟩)

/-- Definitional unfolding of `OverlappingPermAdj`. -/
lemma overlappingPermAdj_def {n : ℕ} (σ π : Equiv.Perm (Fin n)) :
    OverlappingPermAdj σ π =
      (∀ i j : Fin (n - 1), i < j →
        (σ ⟨i.1 + 1, by omega⟩ < σ ⟨j.1 + 1, by omega⟩ ∧
          π ⟨i.1, by omega⟩ < π ⟨j.1, by omega⟩) ∨
        (σ ⟨j.1 + 1, by omega⟩ < σ ⟨i.1 + 1, by omega⟩ ∧
          π ⟨j.1, by omega⟩ < π ⟨i.1, by omega⟩)) := rfl

/-- Decidability of `OverlappingPermAdj`. -/
instance instDecidableRelOverlappingPermAdj (n : ℕ) :
    DecidableRel (OverlappingPermAdj (n := n)) :=
  fun σ π ↦ decidable_of_iff
    (∀ i j : Fin (n - 1), i < j →
      (σ ⟨i.1 + 1, by omega⟩ < σ ⟨j.1 + 1, by omega⟩ ∧
        π ⟨i.1, by omega⟩ < π ⟨j.1, by omega⟩) ∨
      (σ ⟨j.1 + 1, by omega⟩ < σ ⟨i.1 + 1, by omega⟩ ∧
        π ⟨j.1, by omega⟩ < π ⟨i.1, by omega⟩))
    Iff.rfl

/-- Characterization of `OverlappingPermAdj σ π` as order-equivalence between all pairs of the
suffix of `σ` and the prefix of `π`. -/
theorem overlappingPermAdj_iff_lt_iff {n : ℕ} {σ π : Equiv.Perm (Fin n)} :
    OverlappingPermAdj σ π ↔
      ∀ i j : Fin (n - 1),
        σ ⟨i.1 + 1, by omega⟩ < σ ⟨j.1 + 1, by omega⟩ ↔
          π ⟨i.1, by omega⟩ < π ⟨j.1, by omega⟩ := by
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases h i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · exact ⟨fun hlt ↦ absurd (lt_trans hlt h1) (lt_irrefl _),
          fun hlt ↦ absurd (lt_trans hlt h2) (lt_irrefl _)⟩
    · simp
    · rcases h j i hji with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun hlt ↦ absurd (lt_trans h1 hlt) (lt_irrefl _),
          fun hlt ↦ absurd (lt_trans h2 hlt) (lt_irrefl _)⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  · intro h i j hij
    have hiff := h i j
    have hσ_ne : σ ⟨i.1 + 1, by omega⟩ ≠ σ ⟨j.1 + 1, by omega⟩ :=
      σ.injective.ne (fun heq ↦ by have hv := congrArg Fin.val heq; simp at hv; omega)
    have hπ_ne : π ⟨i.1, by omega⟩ ≠ π ⟨j.1, by omega⟩ :=
      π.injective.ne (fun heq ↦ by have hv := congrArg Fin.val heq; simp at hv; omega)
    rcases lt_or_gt_of_ne hσ_ne with h1 | h1
    · exact .inl ⟨h1, hiff.mp h1⟩
    · refine .inr ⟨h1, ?_⟩
      rcases lt_or_gt_of_ne hπ_ne with h2 | h2
      · exact absurd (lt_trans (hiff.mpr h2) h1) (lt_irrefl _)
      · exact h2

/-- The digraph $P(n)$ of overlapping permutations on `Equiv.Perm (Fin n)`. -/
def overlappingPermDigraph (n : ℕ) : Digraph (Equiv.Perm (Fin n)) where
  Adj := OverlappingPermAdj

/-- Definitional unfolding of `overlappingPermDigraph`. -/
lemma overlappingPermDigraph_def (n : ℕ) :
    overlappingPermDigraph n = ⟨OverlappingPermAdj⟩ := rfl

/-- Adjacency characterization of `overlappingPermDigraph n`. -/
@[simp, grind =]
lemma overlappingPermDigraph_adj {n : ℕ} {σ π : Equiv.Perm (Fin n)} :
    (overlappingPermDigraph n).Adj σ π ↔ OverlappingPermAdj σ π := Iff.rfl

/-- The simplified graph of overlapping permutations $SP(n)$ obtained from $P(n)$ by forgetting arc
orientations and removing loops and parallel edges. -/
def overlappingPermGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  (overlappingPermDigraph n).toSimpleGraphInclusive

/-- Definitional unfolding of `overlappingPermGraph`. -/
lemma overlappingPermGraph_def (n : ℕ) :
    overlappingPermGraph n = (overlappingPermDigraph n).toSimpleGraphInclusive := rfl

/-- Adjacency characterization of `overlappingPermGraph n`. -/
@[simp, grind =]
lemma overlappingPermGraph_adj {n : ℕ} {σ π : Equiv.Perm (Fin n)} :
    (overlappingPermGraph n).Adj σ π ↔
      σ ≠ π ∧ (OverlappingPermAdj σ π ∨ OverlappingPermAdj π σ) :=
  SimpleGraph.fromRel_adj _ σ π

/-- Decidability of adjacency in `overlappingPermGraph n`. -/
instance instDecidableRelOverlappingPermGraphAdj (n : ℕ) :
    DecidableRel (overlappingPermGraph n).Adj :=
  fun σ π ↦ decidable_of_iff
    (σ ≠ π ∧ (OverlappingPermAdj σ π ∨ OverlappingPermAdj π σ))
    overlappingPermGraph_adj.symm

end OverlappingPerms

/-! ### 4. Embedding Lemmas for Gap-Word Subgraphs -/

section EmbeddingLemmas

private lemma deBruijnAdj_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {n : ℕ} {u v : DeBruijnVertex α n} :
    DeBruijnAdj (DeBruijnVertex.mk (k := n) (u.val.map f) (by simp))
      (DeBruijnVertex.mk (k := n) (v.val.map f) (by simp)) ↔ DeBruijnAdj u v := by
  constructor
  · rintro ⟨x', a', b', hu', hv'⟩
    simp only [DeBruijnVertex.val_mk] at hu' hv'
    rcases hu_eq : u.val with _ | ⟨a, x⟩
    · simp [hu_eq] at hu'
    · rw [hu_eq, List.map_cons, List.cons.injEq] at hu'
      rcases hv_eq : v.val.reverse with _ | ⟨b, yr⟩
      · have hlen := congrArg List.length hv'
        simp [List.reverse_eq_nil_iff.mp hv_eq] at hlen
      · have hv_snoc : v.val = yr.reverse ++ [b] := by
          have := congrArg List.reverse hv_eq
          simpa using this
        rw [hv_snoc, List.map_append, List.map_singleton, ← hu'.2] at hv'
        have hlen_xy : (yr.reverse.map f).length = (x.map f).length := by
          have hlen_eq := congrArg List.length hv'
          simp only [List.length_append, List.length_singleton] at hlen_eq
          omega
        have hmap_eq : yr.reverse.map f = x.map f :=
          (List.append_inj hv' hlen_xy).1
        have hyr : yr.reverse = x := List.map_injective_iff.mpr hf hmap_eq
        exact ⟨x, a, b, hu_eq, by rw [hv_snoc, hyr]⟩
  · rintro ⟨x, a, b, hu, hv⟩
    exact ⟨x.map f, f a, f b, by simp [hu], by simp [hv]⟩

private lemma isGapWord_map_castSucc {m k : ℕ} {w : List (Fin k)} (hw : IsGapWord m w) :
    IsGapWord m (w.map Fin.castSucc) := by
  rw [isGapWord_iff] at hw ⊢
  intro i hi
  rw [List.length_map] at hi
  simpa only [List.getElem_map, Fin.val_castSucc] using hw i hi

private lemma isGapWord_map_castLE {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {w : List (Fin k₁)}
    (hw : IsGapWord m w) : IsGapWord m (w.map (Fin.castLE hk)) := by
  rw [isGapWord_iff] at hw ⊢
  intro i hi
  rw [List.length_map] at hi
  simpa only [List.getElem_map, Fin.val_castLE] using hw i hi

private lemma isIncGapWord_map_castLE {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {w : List (Fin k₁)}
    (hw : IsIncGapWord m w) : IsIncGapWord m (w.map (Fin.castLE hk)) := by
  rw [isIncGapWord_iff] at hw ⊢
  intro i hi
  rw [List.length_map] at hi
  simpa only [List.getElem_map, Fin.val_castLE] using hw i hi

private lemma mul_lt_succ_pred_mul {m k : ℕ} (hk : 1 ≤ k) (x : Fin k) :
    m * x.val < (k - 1) * m + 1 := by
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hx : x.val ≤ k - 1 := by have := x.isLt; omega
  have hmul : m * x.val ≤ m * (k - 1) := Nat.mul_le_mul_left m hx
  rw [Nat.mul_comm m (k - 1)] at hmul
  omega

private lemma scale_injective (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Function.Injective
      (fun x : Fin k ↦ (⟨m * x.val, by exact mul_lt_succ_pred_mul hk x⟩ :
        Fin ((k - 1) * m + 1))) := by
  intro x y hxy
  apply Fin.ext
  have hval := congrArg Fin.val hxy
  exact Nat.eq_of_mul_eq_mul_left hm hval

private lemma isGapWord_map_scale {m k : ℕ} (hk : 1 ≤ k) {w : List (Fin k)}
    (hw : IsGapWord 1 w) :
    IsGapWord m
      (w.map fun x : Fin k ↦ (⟨m * x.val, by exact mul_lt_succ_pred_mul hk x⟩ :
        Fin ((k - 1) * m + 1))) := by
  rw [isGapWord_iff] at hw ⊢
  intro i hi
  rw [List.length_map] at hi
  simp only [List.getElem_map]
  rcases hw i hi with h | h
  · left
    have hmul : m * (w[i].val + 1) ≤ m * w[i + 1].val := Nat.mul_le_mul_left m h
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact hmul
  · right
    have hmul : m * (w[i + 1].val + 1) ≤ m * w[i].val := Nat.mul_le_mul_left m h
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact hmul

private lemma simplifiedDeBruijnGraph_adj_map_iff {k₁ k₂ n : ℕ} {f : Fin k₁ → Fin k₂}
    (hf : Function.Injective f) {u v : DeBruijnVertex (Fin k₁) n} :
    (simplifiedDeBruijnGraph (Fin k₂) n).Adj
      (DeBruijnVertex.mk (k := n) (u.val.map f) (by simp))
      (DeBruijnVertex.mk (k := n) (v.val.map f) (by simp)) ↔
      (simplifiedDeBruijnGraph (Fin k₁) n).Adj u v := by
  simp only [simplifiedDeBruijnGraph_adj]
  have hinj :
      DeBruijnVertex.mk (k := n) (u.val.map f) (by simp) ≠
      DeBruijnVertex.mk (k := n) (v.val.map f) (by simp) ↔ u ≠ v := by
    rw [ne_eq, ne_eq, not_iff_not]
    constructor
    · intro h
      ext1
      exact List.map_injective_iff.mpr hf (congrArg DeBruijnVertex.val h)
    · intro h
      ext1
      simp [h]
  rw [hinj, deBruijnAdj_map_iff hf, deBruijnAdj_map_iff hf]

/-- Induced graph embedding of $S_m(n, k)$ into $S_m(n, k + 1)$ via alphabet inclusion
`Fin.castSucc`. -/
def subSimplifiedDeBruijnGraphEmbSucc (m n k : ℕ) :
    subSimplifiedDeBruijnGraph m n k ↪g subSimplifiedDeBruijnGraph m n (k + 1) where
  toFun u := ⟨DeBruijnVertex.mk (u.1.val.map Fin.castSucc) (by simp),
    by exact mem_gapWordSet.mpr (isGapWord_map_castSucc u.2)⟩
  inj' u v huv := by
    ext1; ext1
    have hval := congrArg (fun z : GapWordVertex m n (k + 1) ↦ z.1.val) huv
    exact List.map_injective_iff.mpr (Fin.castSucc_injective k) hval
  map_rel_iff' {u v} := by
    change (simplifiedDeBruijnGraph (Fin (k + 1)) n).Adj
      (DeBruijnVertex.mk (k := n) (u.1.val.map Fin.castSucc) (by simp))
      (DeBruijnVertex.mk (k := n) (v.1.val.map Fin.castSucc) (by simp)) ↔
      (simplifiedDeBruijnGraph (Fin k) n).Adj u.1 v.1
    exact simplifiedDeBruijnGraph_adj_map_iff (Fin.castSucc_injective k)

/-- Underlying word of `subSimplifiedDeBruijnGraphEmbSucc m n k u`. -/
@[simp, grind =]
lemma subSimplifiedDeBruijnGraphEmbSucc_apply (m n k : ℕ) (u : GapWordVertex m n k) :
    (subSimplifiedDeBruijnGraphEmbSucc m n k u).1.val = u.1.val.map Fin.castSucc := rfl

/-- Subgraph containment $S_m(n, k) \sqsubseteq S_m(n, k + 1)$. -/
theorem subSimplifiedDeBruijnGraph_isContained_succ (m n k : ℕ) :
    subSimplifiedDeBruijnGraph m n k ⊑ subSimplifiedDeBruijnGraph m n (k + 1) :=
  ⟨(subSimplifiedDeBruijnGraphEmbSucc m n k).toCopy⟩

/-- Induced graph embedding of $S_m(n, k_1)$ into $S_m(n, k_2)$ for `k₁ ≤ k₂` via `Fin.castLE`.
-/
def subSimplifiedDeBruijnGraphEmbLe (m n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    subSimplifiedDeBruijnGraph m n k₁ ↪g subSimplifiedDeBruijnGraph m n k₂ where
  toFun u := ⟨DeBruijnVertex.mk (u.1.val.map (Fin.castLE hk)) (by simp),
    by exact mem_gapWordSet.mpr (isGapWord_map_castLE hk u.2)⟩
  inj' u v huv := by
    ext1; ext1
    have hval := congrArg (fun z : GapWordVertex m n k₂ ↦ z.1.val) huv
    exact List.map_injective_iff.mpr (Fin.castLE_injective hk) hval
  map_rel_iff' {u v} := by
    change (simplifiedDeBruijnGraph (Fin k₂) n).Adj
      (DeBruijnVertex.mk (k := n) (u.1.val.map (Fin.castLE hk)) (by simp))
      (DeBruijnVertex.mk (k := n) (v.1.val.map (Fin.castLE hk)) (by simp)) ↔
      (simplifiedDeBruijnGraph (Fin k₁) n).Adj u.1 v.1
    exact simplifiedDeBruijnGraph_adj_map_iff (Fin.castLE_injective hk)

/-- Underlying word of `subSimplifiedDeBruijnGraphEmbLe m n hk u`. -/
@[simp, grind =]
lemma subSimplifiedDeBruijnGraphEmbLe_apply (m n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (u : GapWordVertex m n k₁) :
    (subSimplifiedDeBruijnGraphEmbLe m n hk u).1.val = u.1.val.map (Fin.castLE hk) := rfl

/-- Subgraph containment $S_m(n, k_1) \sqsubseteq S_m(n, k_2)$ for `k₁ ≤ k₂`. -/
theorem subSimplifiedDeBruijnGraph_isContained_le (m n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    subSimplifiedDeBruijnGraph m n k₁ ⊑ subSimplifiedDeBruijnGraph m n k₂ :=
  ⟨(subSimplifiedDeBruijnGraphEmbLe m n hk).toCopy⟩

/-- Induced graph embedding of $S_1(n, k)$ into $S_m(n, (k - 1) m + 1)$ given by letterwise
multiplication by `m` for `1 ≤ m` and `1 ≤ k`. -/
def subSimplifiedDeBruijnGraphEmbMul (m n k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    subSimplifiedDeBruijnGraph 1 n k ↪g subSimplifiedDeBruijnGraph m n ((k - 1) * m + 1) where
  toFun u :=
    ⟨DeBruijnVertex.mk
      (u.1.val.map fun x : Fin k ↦ (⟨m * x.val, by exact mul_lt_succ_pred_mul hk x⟩ :
        Fin ((k - 1) * m + 1))) (by simp),
      by exact mem_gapWordSet.mpr (isGapWord_map_scale hk u.2)⟩
  inj' u v huv := by
    ext1; ext1
    have hval := congrArg (fun z : GapWordVertex m n ((k - 1) * m + 1) ↦ z.1.val) huv
    exact List.map_injective_iff.mpr (scale_injective m k hm hk) hval
  map_rel_iff' {u v} := by
    let f : Fin k → Fin ((k - 1) * m + 1) :=
      fun x ↦ ⟨m * x.val, by exact mul_lt_succ_pred_mul hk x⟩
    change (simplifiedDeBruijnGraph (Fin ((k - 1) * m + 1)) n).Adj
      (DeBruijnVertex.mk (k := n) (u.1.val.map f) (by simp))
      (DeBruijnVertex.mk (k := n) (v.1.val.map f) (by simp)) ↔
      (simplifiedDeBruijnGraph (Fin k) n).Adj u.1 v.1
    exact simplifiedDeBruijnGraph_adj_map_iff (scale_injective m k hm hk)

/-- Entrywise scaling characterization of `subSimplifiedDeBruijnGraphEmbMul`. -/
@[simp, grind =]
lemma subSimplifiedDeBruijnGraphEmbMul_apply_getElem (m n k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (u : GapWordVertex 1 n k) (i : ℕ) (hi : i < n) :
    ((subSimplifiedDeBruijnGraphEmbMul m n k hm hk u).1.val[i]'(by
      rw [DeBruijnVertex.length_val]; exact hi)).val =
      m * (u.1.val[i]'(by rw [DeBruijnVertex.length_val]; exact hi)).val := by
  change ((u.1.val.map fun x : Fin k ↦
    (⟨m * x.val, by exact mul_lt_succ_pred_mul hk x⟩ : Fin ((k - 1) * m + 1)))[i]'(by
      simp [hi])).val = _
  simp

/-- Subgraph containment $S_1(n, k) \sqsubseteq S_m(n, (k - 1) m + 1)$ for `1 ≤ m` and `2 ≤ k`.
-/
theorem subSimplifiedDeBruijnGraph_isContained_mul (m n k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    subSimplifiedDeBruijnGraph 1 n k ⊑ subSimplifiedDeBruijnGraph m n ((k - 1) * m + 1) :=
  ⟨(subSimplifiedDeBruijnGraphEmbMul m n k hm (by omega)).toCopy⟩

/-- Non-word-representability of $S_m(n, k_1)$ transfers upward to $S_m(n, k_2)$ for `k₁ ≤ k₂`.
-/
theorem not_isWordRepresentable_subSimplifiedDeBruijnGraph_of_le {m n k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hnot : ¬ (subSimplifiedDeBruijnGraph m n k₁).IsWordRepresentable) :
    ¬ (subSimplifiedDeBruijnGraph m n k₂).IsWordRepresentable :=
  fun h ↦ hnot (h.of_embedding (subSimplifiedDeBruijnGraphEmbLe m n hk))

/-- Non-word-representability of $S_1(n, k)$ transfers to $S_m(n, (k - 1) m + 1)$ for `1 ≤ m` and
`1 ≤ k`. -/
theorem not_isWordRepresentable_subSimplifiedDeBruijnGraph_mul {m n k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hnot : ¬ (subSimplifiedDeBruijnGraph 1 n k).IsWordRepresentable) :
    ¬ (subSimplifiedDeBruijnGraph m n ((k - 1) * m + 1)).IsWordRepresentable :=
  fun h ↦ hnot (h.of_embedding (subSimplifiedDeBruijnGraphEmbMul m n k hm hk))

/-- Induced graph embedding of $S^<_m(n, k_1)$ into $S^<_m(n, k_2)$ for `k₁ ≤ k₂`. -/
def incSimplifiedDeBruijnGraphEmbLe (m n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    incSimplifiedDeBruijnGraph m n k₁ ↪g incSimplifiedDeBruijnGraph m n k₂ where
  toFun u :=
    ⟨⟨DeBruijnVertex.mk (u.1.1.val.map (Fin.castLE hk)) (by simp),
      by exact mem_gapWordSet.mpr (isGapWord_map_castLE hk u.1.2)⟩,
      by exact mem_incGapWordSet.mpr (isIncGapWord_map_castLE hk u.2)⟩
  inj' u v huv := by
    ext1; ext1; ext1
    have hval := congrArg (fun z : incGapWordSet m n k₂ ↦ z.1.1.val) huv
    exact List.map_injective_iff.mpr (Fin.castLE_injective hk) hval
  map_rel_iff' {u v} := by
    change (simplifiedDeBruijnGraph (Fin k₂) n).Adj
      (DeBruijnVertex.mk (k := n) (u.1.1.val.map (Fin.castLE hk)) (by simp))
      (DeBruijnVertex.mk (k := n) (v.1.1.val.map (Fin.castLE hk)) (by simp)) ↔
      (simplifiedDeBruijnGraph (Fin k₁) n).Adj u.1.1 v.1.1
    exact simplifiedDeBruijnGraph_adj_map_iff (Fin.castLE_injective hk)

/-- Underlying word of `incSimplifiedDeBruijnGraphEmbLe m n hk u`. -/
@[simp, grind =]
lemma incSimplifiedDeBruijnGraphEmbLe_apply (m n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (u : incGapWordSet m n k₁) :
    (incSimplifiedDeBruijnGraphEmbLe m n hk u).1.1.val = u.1.1.val.map (Fin.castLE hk) := rfl

end EmbeddingLemmas

/-! ### 5. Sanity Witnesses for Small Simplified de Bruijn and Overlapping-Permutation Graphs -/

section SanityWitnesses

private lemma gapWordVertex_one_three_two_cases (u : GapWordVertex 1 3 2) :
    u.1.val = [0, 1, 0] ∨ u.1.val = [1, 0, 1] := by
  have hlen : u.1.val.length = 3 := u.1.length_val
  rcases h : u.1.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | rest⟩⟩⟩
  · simp [h] at hlen
  · simp [h] at hlen
  · simp [h] at hlen
  · have hu : IsGapWord 1 [a, b, c] := h ▸ u.2
    have h0 := hu 0 (by simp)
    have h1 := hu 1 (by simp)
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · simp [h] at hlen

/-- The vertex set $A^3_1(2)$ of $S_1(3, 2)$ has cardinality `2` (consisting solely of `010` and
`101`). -/
theorem card_gapWordVertex_one_three_two : Fintype.card (GapWordVertex 1 3 2) = 2 := by
  let v0 : GapWordVertex 1 3 2 := ⟨DeBruijnVertex.mk [0, 1, 0] rfl, by decide⟩
  let v1 : GapWordVertex 1 3 2 := ⟨DeBruijnVertex.mk [1, 0, 1] rfl, by decide⟩
  let e : GapWordVertex 1 3 2 ≃ Fin 2 :=
    { toFun := fun u ↦ if u.1.val = [0, 1, 0] then 0 else 1
      invFun := fun i ↦ if i = 0 then v0 else v1
      left_inv := fun u ↦ by
        rcases gapWordVertex_one_three_two_cases u with h | h
        · simp only [h, ↓reduceIte]; ext1; ext1; exact h.symm
        · have hne : u.1.val ≠ [0, 1, 0] := by rw [h]; decide
          simp only [hne, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]; ext1; ext1; exact h.symm
      right_inv := fun i ↦ by fin_cases i <;> decide }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- In $S_1(3, 2)$, the two vertices `010` and `101` are adjacent. -/
theorem adj_subSimplifiedDeBruijnGraph_one_three_two :
    (subSimplifiedDeBruijnGraph 1 3 2).Adj
      ⟨DeBruijnVertex.mk [0, 1, 0] rfl, by decide⟩
      ⟨DeBruijnVertex.mk [1, 0, 1] rfl, by decide⟩ := by
  decide

/-- In $S(3, 2)$, vertex `101` is adjacent to `010`. -/
theorem adj_simplifiedDeBruijnGraph_101_010 :
    (simplifiedDeBruijnGraph (Fin 2) 3).Adj
      (DeBruijnVertex.mk [1, 0, 1] rfl)
      (DeBruijnVertex.mk [0, 1, 0] rfl) := by
  decide

/-- In $S(3, 2)$, vertex `101` is adjacent to `011`. -/
theorem adj_simplifiedDeBruijnGraph_101_011 :
    (simplifiedDeBruijnGraph (Fin 2) 3).Adj
      (DeBruijnVertex.mk [1, 0, 1] rfl)
      (DeBruijnVertex.mk [0, 1, 1] rfl) := by
  decide

/-- In $S(3, 2)$, vertex `111` is not adjacent to `000`. -/
theorem not_adj_simplifiedDeBruijnGraph_111_000 :
    ¬ (simplifiedDeBruijnGraph (Fin 2) 3).Adj
      (DeBruijnVertex.mk [1, 1, 1] rfl)
      (DeBruijnVertex.mk [0, 0, 0] rfl) := by
  decide

/-- `Equiv.Perm (Fin 1)` has cardinality `1`. -/
theorem card_perm_one : Fintype.card (Equiv.Perm (Fin 1)) = 1 := by
  rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_one]

/-- $SP(1)$ is the edgeless graph on one vertex. -/
theorem overlappingPermGraph_one_eq_bot : overlappingPermGraph 1 = ⊥ := by
  ext σ π
  simp only [SimpleGraph.bot_adj, iff_false]
  intro h
  exact h.ne (Equiv.ext fun x ↦ Subsingleton.elim _ _)

/-- `Equiv.Perm (Fin 2)` has cardinality `2`. -/
theorem card_perm_two : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
  rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_two]

/-- $SP(2)$ is the complete graph $K_2$ on two vertices. -/
theorem overlappingPermGraph_two_eq_top : overlappingPermGraph 2 = ⊤ := by
  ext σ π
  simp only [overlappingPermGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, .inl ?_⟩⟩
  intro i j hij
  have hij_val : i.1 < j.1 := hij
  omega

/-- In $SP(3)$, permutation `123` (`1`) is adjacent to `132` (`Equiv.swap 1 2`). -/
theorem adj_overlappingPermGraph_three_123_132 :
    (overlappingPermGraph 3).Adj 1 (Equiv.swap (1 : Fin 3) 2) := by
  decide

/-- In $SP(3)$, permutation `123` (`1`) is adjacent to `213` (`Equiv.swap 0 1`). -/
theorem adj_overlappingPermGraph_three_123_213 :
    (overlappingPermGraph 3).Adj 1 (Equiv.swap (0 : Fin 3) 1) := by
  decide

/-- In $SP(3)$, permutation `123` (`1`) is not adjacent to `321` (`Equiv.swap 0 2`). -/
theorem not_adj_overlappingPermGraph_three_123_321 :
    ¬ (overlappingPermGraph 3).Adj 1 (Equiv.swap (0 : Fin 3) 2) := by
  decide

end SanityWitnesses

end Papers.arxiv_2312_10377
