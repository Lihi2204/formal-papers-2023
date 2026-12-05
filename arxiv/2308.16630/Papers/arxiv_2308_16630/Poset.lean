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

public import Papers.arxiv_2308_16630.Multilayer
public import Papers.arxiv_2308_16630.InteriorMaps

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Poset Structure, Merging Operators, Levels, and Modalities

This module formalizes Section 2 of Díaz-Boils and Galdames-Bravo,
*A lattice-ordered monoid on multilayer networks* (`arXiv:2308.16630`).

## Main declarations

- `Papers.arxiv_2308_16630.MultilayerConcat.instPartialOrder`: coordinatewise partial order on
  $\bigcirc G(k)$ with $\otimes < \odot$, top element `topConcat` ($1_\odot$), and bottom element
  `botConcat` ($m_{\mathrm{id}}$).
- `Papers.arxiv_2308_16630.PermConcat.instPartialOrder`: partial order on $MG^{\otimes C}$ via
  order-preserving coarsenings of ordered $\odot$-blocks, with `MultilayerConcat.toPermConcat_mono`
  and Example `ex2` transitions.
- `Papers.arxiv_2308_16630.MultilayerConcat.mergeAt`: the merging operator $f_j$ setting
  position $j$ to $\odot$, proved monotone, inflationary ($x \le f_j(x)$), and an idempotent poset
  monad (`isIdempotentPosetMonad_mergeAt`, `isClosureMap_mergeAt`), with `foldl_mergeAt_eq_top`
  reaching $1_\odot$ across any spanning list of positions.
- `Papers.arxiv_2308_16630.MultilayerConcat.mergeAt_eq_tupleReplace`: Example `ex3` expressing
  $f_j$ as a tuple-replacement mapping $f_{\vec{a}_j, \vec{b}_j}$.
- `Papers.arxiv_2308_16630.MultilayerConcat.level`,
  `Papers.arxiv_2308_16630.MultilayerConcat.levelSet`: level decomposition of $\bigcirc G(k)$
  by $\odot$-count and simultaneous merging `multiMergeAt` / modality `diamond`.

## Source correspondence

- Section 2 (`pomonoid`), Partial order on concatenations and Lemma `lem1`:
  `MultilayerConcat.instPartialOrder`, `MultilayerConcat.topConcat`,
  `MultilayerConcat.le_topConcat`, `PermConcat.instPartialOrder`.
- Section 2, Mappings $f_j$, comparability, and closure property: `MultilayerConcat.mergeAt`,
  `MultilayerConcat.ComparableThrough`, `MultilayerConcat.mergeAt_monotone`,
  `MultilayerConcat.le_mergeAt`, `MultilayerConcat.foldl_mergeAt_eq_top`,
  `MultilayerConcat.isIdempotentPosetMonad_mergeAt`, `MultilayerConcat.isClosureMap_mergeAt`.
- Example `ex2` and antisymmetry example: `ex2_perm_concat_transitions`,
  `ex_antisym_fixed_and_incomparable`.
- Example `ex3`: `MultilayerConcat.mergeAt_eq_tupleReplace`.
- Section 2.1 (Levels): `MultilayerConcat.level`, `MultilayerConcat.levelSet`,
  `MultilayerConcat.levelSet_disjoint`, `MultilayerConcat.iUnion_levelSet`,
  `MultilayerConcat.level_mergeAt_of_tensor`, `MultilayerConcat.multiMergeAt`.
- Section 2.2 (Monads as modalities): `MultilayerConcat.diamond`,
  `MultilayerConcat.isIdempotentPosetMonad_diamond`.

## Formalization Notes

In Section 2 of `arXiv:2308.16630`: (i) lines 318–319 invert $\otimes$ and $\odot$ in the verbal
condition for $\le$; we formalize the intended order $\otimes \le \odot$ used throughout the
paper; (ii) the proposition reaching $1_\odot$ indexes $i_1 < \cdots < i_k$ up to $k$ rather than
the $k - 1$ operator positions $\mathrm{Fin}\,(k - 1)$; (iii) modality Axiom (1)
($\diamondsuit_\alpha (x \wedge y) = x \wedge \diamondsuit_\alpha y$) fails for $k \ge 2$;
counterexamples for (i) and (iii) are formalized in `Errata.lean` and documented in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16630

/-! ### Partial order on $\bigcirc G(k)$ -/

namespace MultilayerConcat

section Order

variable {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}

instance : PartialOrder (MultilayerConcat G) where
  le x y := ∀ i, x.ops i ≤ y.ops i
  le_refl _ _ := le_rfl
  le_trans _ _ _ hxy hyz i := (hxy i).trans (hyz i)
  le_antisymm _ _ hxy hyx := MultilayerConcat.ext (funext fun i ↦ le_antisymm (hxy i) (hyx i))

instance : DecidableRel (α := MultilayerConcat G) (· ≤ ·) :=
  fun _ _ ↦ Fintype.decidableForallFintype

/-- Extensional characterization of `x ≤ y` in $\bigcirc G(k)$. -/
@[simp, grind =]
theorem le_iff_ops (x y : MultilayerConcat G) : x ≤ y ↔ ∀ i, x.ops i ≤ y.ops i := Iff.rfl

/-- Strict order characterization in $\bigcirc G(k)$. -/
theorem lt_iff_ops (x y : MultilayerConcat G) :
    x < y ↔ (∀ i, x.ops i ≤ y.ops i) ∧ ∃ i, x.ops i < y.ops i := by
  rw [lt_iff_le_not_ge, le_iff_ops, le_iff_ops, not_forall]
  constructor
  · rintro ⟨hle, i, hni⟩
    refine ⟨hle, i, lt_of_le_of_ne (hle i) fun heq ↦ hni (heq ▸ le_rfl)⟩
  · rintro ⟨hle, i, hlt⟩
    exact ⟨hle, i, not_le_of_gt hlt⟩

/-- The all-$\odot$ top concatenation $1_\odot = G_1 \odot \cdots \odot G_k$. -/
def topConcat (G : Fin k → ColoredLayer V C) : MultilayerConcat G :=
  ⟨fun _ ↦ LayerOp.odot⟩

/-- The all-$\otimes$ canonical bottom concatenation $m_{\mathrm{id}} = G_1 \otimes \cdots \otimes
G_k$. -/
def botConcat (G : Fin k → ColoredLayer V C) : MultilayerConcat G :=
  ⟨fun _ ↦ LayerOp.tensor⟩

@[simp, grind =]
theorem topConcat_ops (i : Fin (k - 1)) : (topConcat G).ops i = LayerOp.odot := rfl

@[simp, grind =]
theorem botConcat_ops (i : Fin (k - 1)) : (botConcat G).ops i = LayerOp.tensor := rfl

/-- Lemma `lem1`: `topConcat` ($1_\odot$) is the top element of $\bigcirc G(k)$. -/
theorem le_topConcat (x : MultilayerConcat G) : x ≤ topConcat G :=
  fun _ ↦ LayerOp.le_odot _

/-- `botConcat` ($m_{\mathrm{id}}$) is the bottom element of $\bigcirc G(k)$. -/
theorem botConcat_le (x : MultilayerConcat G) : botConcat G ≤ x :=
  fun _ ↦ LayerOp.tensor_le _

instance : OrderTop (MultilayerConcat G) where
  top := topConcat G
  le_top := le_topConcat

instance : OrderBot (MultilayerConcat G) where
  bot := botConcat G
  bot_le := botConcat_le

@[simp, grind =]
theorem top_eq_topConcat : (⊤ : MultilayerConcat G) = topConcat G := rfl

@[simp, grind =]
theorem bot_eq_botConcat : (⊥ : MultilayerConcat G) = botConcat G := rfl

/-! ### Merging operators $f_j$, comparability, and closure properties -/

/-- The identity operator $f_0 = \mathrm{id}$ on $\bigcirc G(k)$. -/
def mergeId (x : MultilayerConcat G) : MultilayerConcat G := x

/-- The merging operator $f_j : \bigcirc G(k) \to \bigcirc G(k)$ replacing $\oslash^j$
by $\odot$ (acting as the identity if position $j$ is already $\odot$). -/
def mergeAt (j : Fin (k - 1)) (x : MultilayerConcat G) : MultilayerConcat G :=
  ⟨fun i ↦ if i = j then LayerOp.odot else x.ops i⟩

@[simp, grind =]
theorem mergeAt_ops (j : Fin (k - 1)) (x : MultilayerConcat G) (i : Fin (k - 1)) :
    (mergeAt j x).ops i = if i = j then LayerOp.odot else x.ops i := rfl

/-- Two concatenations $x, y \in \bigcirc G(k)$ are *comparable through $f_j$* when $f_j(x) = y$. -/
def ComparableThrough (j : Fin (k - 1)) (x y : MultilayerConcat G) : Prop :=
  mergeAt j x = y

/-- Definitional characterization of `ComparableThrough`. -/
theorem comparableThrough_def (j : Fin (k - 1)) (x y : MultilayerConcat G) :
    ComparableThrough j x y ↔ mergeAt j x = y := Iff.rfl

/-- $f_0 = \mathrm{id}$ is monotone. -/
theorem mergeId_monotone : Monotone (mergeId (G := G)) := monotone_id

/-- Each merging operator $f_j$ is order-preserving on $\bigcirc G(k)$. -/
theorem mergeAt_monotone (j : Fin (k - 1)) : Monotone (mergeAt j (G := G)) := by
  intro x y hxy i
  simp only [mergeAt_ops]
  split_ifs
  · exact le_rfl
  · exact hxy i

/-- Section 2 proposition: $f_j(x) \ge x$ for every $x \in \bigcirc G(k)$. -/
theorem le_mergeAt (j : Fin (k - 1)) (x : MultilayerConcat G) : x ≤ mergeAt j x := by
  intro i
  simp only [mergeAt_ops]
  split_ifs
  · exact LayerOp.le_odot _
  · exact le_rfl

/-- `mergeAt j` is idempotent: $f_j(f_j(x)) = f_j(x)$. -/
@[simp, grind =]
theorem mergeAt_idem (j : Fin (k - 1)) (x : MultilayerConcat G) :
    mergeAt j (mergeAt j x) = mergeAt j x := by
  ext i
  simp only [mergeAt_ops]
  split_ifs <;> rfl

/-- Different merging operators commute: $f_i \circ f_j = f_j \circ f_i$. -/
theorem mergeAt_comm (i j : Fin (k - 1)) (x : MultilayerConcat G) :
    mergeAt i (mergeAt j x) = mergeAt j (mergeAt i x) := by
  ext m
  simp only [mergeAt_ops]
  split_ifs <;> rfl

/-- Section 2 proposition (repaired index bound): composing $f_{i_1} \cdots f_{i_r}$ over any
list covering all $k - 1$ operator positions yields the top concatenation $1_\odot$. -/
theorem foldl_mergeAt_eq_top (l : List (Fin (k - 1))) (hl : ∀ j : Fin (k - 1), j ∈ l)
    (x : MultilayerConcat G) :
    l.foldl (fun acc j ↦ mergeAt j acc) x = topConcat G := by
  ext i
  suffices h : ∀ (acc : MultilayerConcat G) (m : List (Fin (k - 1))),
      (i ∈ m → (m.foldl (fun a j ↦ mergeAt j a) acc).ops i = LayerOp.odot) ∧
        (i ∉ m → (m.foldl (fun a j ↦ mergeAt j a) acc).ops i = acc.ops i) by
    exact (h x l).1 (hl i)
  intro acc m
  induction m generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons, not_or]
    have ih' := ih (mergeAt a acc)
    constructor
    · rintro (rfl | hi)
      · by_cases him : i ∈ rest
        · exact ih'.1 him
        · simp [ih'.2 him]
      · exact ih'.1 hi
    · rintro ⟨hne, him⟩
      rw [ih'.2 him]
      simp [hne]

/-- Section 2 proposition: each $f_j$ is an idempotent poset monad (closure mapping) on
$\bigcirc G(k)$. -/
theorem isIdempotentPosetMonad_mergeAt (j : Fin (k - 1)) :
    Order.IsIdempotentPosetMonad (mergeAt j (G := G)) :=
  (Order.isIdempotentPosetMonad_iff _).mpr
    ⟨mergeAt_monotone j, le_mergeAt j, mergeAt_idem j⟩

/-- Each $f_j$ satisfies `IsClosureMap` in the sense of Section 3. -/
theorem isClosureMap_mergeAt (j : Fin (k - 1)) :
    IsClosureMap (mergeAt j (G := G)) :=
  (isClosureMap_iff_isIdempotentPosetMonad _).mpr (isIdempotentPosetMonad_mergeAt j)

/-- Bundled Mathlib `ClosureOperator` induced by $f_j$ on $\bigcirc G(k)$. -/
def mergeAtClosureOperator (j : Fin (k - 1)) : ClosureOperator (MultilayerConcat G) :=
  (isIdempotentPosetMonad_mergeAt j).toClosureOperator

/-! ### Example `ex3`: $f_j$ as a tuple replacement $f_{\vec{a}_j, \vec{b}_j}$ -/

section TupleRepresentation

private def tensorSlice (j : Fin (k - 1)) :
    {x : MultilayerConcat G // x.ops j = LayerOp.tensor} → MultilayerConcat G :=
  Subtype.val

/-- Enumeration of all elements of $\bigcirc G(k)$ having $\otimes$ at position $j$. -/
noncomputable def vecA (G : Fin k → ColoredLayer V C) (j : Fin (k - 1)) :
    Fin (Fintype.card {x : MultilayerConcat G // x.ops j = LayerOp.tensor}) →
      MultilayerConcat G :=
  fun idx ↦ (Fintype.equivFin {x : MultilayerConcat G // x.ops j = LayerOp.tensor}).symm idx |>.1

/-- The matching target tuple $\vec{b}_j$ obtained by replacing $\otimes$ at position $j$
with $\odot$. -/
noncomputable def vecB (G : Fin k → ColoredLayer V C) (j : Fin (k - 1)) :
    Fin (Fintype.card {x : MultilayerConcat G // x.ops j = LayerOp.tensor}) →
      MultilayerConcat G :=
  fun idx ↦ mergeAt j (vecA G j idx)

/-- Example `ex3`: for every position $j$, $f_j$ coincides with the tuple-replacement mapping
$f_{\vec{a}_j, \vec{b}_j}$. -/
theorem mergeAt_eq_tupleReplace (j : Fin (k - 1)) (x : MultilayerConcat G) :
    mergeAt j x = tupleReplace (vecA G j) (vecB G j) x := by
  cases hop : x.ops j with
  | tensor =>
    let e := Fintype.equivFin {y : MultilayerConcat G // y.ops j = LayerOp.tensor}
    let idx := e ⟨x, hop⟩
    have hA_inj : Function.Injective (vecA G j) :=
      Subtype.val_injective.comp e.symm.injective
    have hxA : vecA G j idx = x := by
      simp [vecA, idx, e]
    have hrep := tupleReplace_apply_of_injective (vecB G j) hA_inj idx
    rw [hxA] at hrep
    rw [hrep]
    simp [vecB, hxA]
  | odot =>
    have hnot : x ∉ Set.range (vecA G j) := by
      rintro ⟨idx, hidx⟩
      have hsub := ((Fintype.equivFin {y : MultilayerConcat G // y.ops j = LayerOp.tensor}).symm
        idx).2
      change (vecA G j idx).ops j = LayerOp.tensor at hsub
      rw [hidx, hop] at hsub
      cases hsub
    rw [tupleReplace_eq_self_of_notMem _ _ hnot]
    ext i
    simp only [mergeAt_ops]
    split_ifs with hij
    · rw [hij, hop]
    · rfl

end TupleRepresentation

/-! ### Subsection 2.1: Levels in $\bigcirc G(k)$ -/

/-- The level of $x \in \bigcirc G(k)$, i.e., the number of $\odot$ operators occurring in $x$. -/
def level (x : MultilayerConcat G) : ℕ :=
  (Finset.univ.filter (fun i ↦ x.ops i = LayerOp.odot)).card

/-- Every element's level is bounded by $k - 1$. -/
theorem level_le (x : MultilayerConcat G) : x.level ≤ k - 1 := by
  calc
    x.level ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_filter_le _ _
    _ = k - 1 := Finset.card_fin (k - 1)

/-- The $l$-th level $\bigcirc G(k)_l$ of concatenations containing exactly $l$ operators
$\odot$. -/
def levelSet (G : Fin k → ColoredLayer V C) (l : ℕ) : Set (MultilayerConcat G) :=
  {x | x.level = l}

/-- Distinct levels are disjoint. -/
theorem levelSet_disjoint {l₁ l₂ : ℕ} (h : l₁ ≠ l₂) :
    Disjoint (levelSet G l₁) (levelSet G l₂) := by
  rw [Set.disjoint_iff]
  rintro x ⟨h1, h2⟩
  exact h (h1.symm.trans h2)

/-- $\bigcirc G(k)$ decomposes as $\bigsqcup_{0 \le l \le k-1} \bigcirc G(k)_l$. -/
theorem iUnion_levelSet :
    (⋃ l ∈ Set.Iic (k - 1), levelSet G l) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Iic, levelSet, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  exact ⟨x.level, x.level_le, rfl⟩

/-- Applying $f_j$ when position $j$ holds $\otimes$ raises the level by $1$:
$f_j : \bigcirc G(k)_l \to \bigcirc G(k)_{l+1}$. -/
theorem level_mergeAt_of_tensor {j : Fin (k - 1)} {x : MultilayerConcat G}
    (hx : x.ops j = LayerOp.tensor) : (mergeAt j x).level = x.level + 1 := by
  have hsub : Finset.univ.filter (fun i ↦ (mergeAt j x).ops i = LayerOp.odot) =
      insert j (Finset.univ.filter (fun i ↦ x.ops i = LayerOp.odot)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mergeAt_ops]
    by_cases hij : i = j <;> simp [hij]
  have hjnot : j ∉ Finset.univ.filter (fun i ↦ x.ops i = LayerOp.odot) := by
    simp [hx]
  simp only [level, hsub, Finset.card_insert_of_notMem hjnot]

/-- Applying $f_j$ when position $j$ already holds $\odot$ preserves the level. -/
theorem level_mergeAt_of_odot {j : Fin (k - 1)} {x : MultilayerConcat G}
    (hx : x.ops j = LayerOp.odot) : (mergeAt j x).level = x.level := by
  have hfix : mergeAt j x = x := by
    ext i
    simp only [mergeAt_ops]
    split_ifs with hij
    · exact hij ▸ hx.symm
    · rfl
  rw [hfix]

/-- Simultaneous merging operator $f_S$ (written $f_{i_1 \cdots i_l}$ in Section 2.1) setting
all positions in $S \subseteq \mathrm{Fin}\,(k - 1)$ to $\odot$. -/
def multiMergeAt (S : Finset (Fin (k - 1))) (x : MultilayerConcat G) : MultilayerConcat G :=
  ⟨fun i ↦ if i ∈ S then LayerOp.odot else x.ops i⟩

@[simp, grind =]
theorem multiMergeAt_ops (S : Finset (Fin (k - 1))) (x : MultilayerConcat G)
    (i : Fin (k - 1)) :
    (multiMergeAt S x).ops i = if i ∈ S then LayerOp.odot else x.ops i := rfl

@[simp, grind =]
theorem multiMergeAt_empty (x : MultilayerConcat G) : multiMergeAt ∅ x = x := by
  ext i
  simp

@[simp, grind =]
theorem multiMergeAt_singleton (j : Fin (k - 1)) (x : MultilayerConcat G) :
    multiMergeAt {j} x = mergeAt j x := by
  ext i
  simp

/-- Composing $f_j$ with $f_S$ yields $f_{\{j\} \cup S}$. -/
theorem mergeAt_comp_multiMergeAt (j : Fin (k - 1)) (S : Finset (Fin (k - 1)))
    (x : MultilayerConcat G) :
    mergeAt j (multiMergeAt S x) = multiMergeAt (insert j S) x := by
  ext i
  simp only [mergeAt_ops, multiMergeAt_ops, Finset.mem_insert]
  split_ifs <;> simp_all

/-- Composing $f_S \circ f_T = f_{S \cup T}$. -/
theorem multiMergeAt_comp (S T : Finset (Fin (k - 1))) (x : MultilayerConcat G) :
    multiMergeAt S (multiMergeAt T x) = multiMergeAt (S ∪ T) x := by
  ext i
  simp only [multiMergeAt_ops, Finset.mem_union]
  split_ifs <;> simp_all

/-- When $S$ consists purely of $\otimes$-positions of $x$, $f_S$ jumps $|S|$ levels:
`x ∈ levelSet G l → multiMergeAt S x ∈ levelSet G (l + S.card)`. -/
theorem level_multiMergeAt_of_tensor {S : Finset (Fin (k - 1))} {x : MultilayerConcat G}
    (hx : ∀ j ∈ S, x.ops j = LayerOp.tensor) :
    (multiMergeAt S x).level = x.level + S.card := by
  have hfilter : Finset.univ.filter (fun i ↦ (multiMergeAt S x).ops i = LayerOp.odot) =
      Finset.univ.filter (fun i ↦ x.ops i = LayerOp.odot) ∪ S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, multiMergeAt_ops]
    by_cases hi : i ∈ S <;> simp [hi]
  have hdisj : Disjoint (Finset.univ.filter (fun i ↦ x.ops i = LayerOp.odot)) S := by
    rw [Finset.disjoint_left]
    intro j hj hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hcontra := hj.symm.trans (hx j hS)
    cases hcontra
  rw [level, hfilter, Finset.card_union_of_disjoint hdisj]
  rfl

/-! ### Subsection 2.2: Monads as modalities $\diamondsuit_\alpha$ -/

/-- The multimodal possibility operator $\diamondsuit_\alpha = \diamondsuit_{i_1} \cdots
\diamondsuit_{i_l}$ for a finite set of distinct indices $\alpha \subseteq \mathrm{Fin}\,(k-1)$. -/
abbrev diamond (α : Finset (Fin (k - 1))) (x : MultilayerConcat G) : MultilayerConcat G :=
  multiMergeAt α x

/-- Each modality $\diamondsuit_\alpha$ is an idempotent poset monad on $\bigcirc G(k)$. -/
theorem isIdempotentPosetMonad_diamond (α : Finset (Fin (k - 1))) :
    Order.IsIdempotentPosetMonad (diamond α (G := G)) := by
  rw [Order.isIdempotentPosetMonad_iff]
  refine ⟨fun x y hxy i ↦ ?_, fun x i ↦ ?_, fun x ↦ ?_⟩
  · simp only [multiMergeAt_ops]
    split_ifs
    · exact le_rfl
    · exact hxy i
  · simp only [multiMergeAt_ops]
    split_ifs
    · exact LayerOp.le_odot _
    · exact le_rfl
  · dsimp [diamond]
    rw [multiMergeAt_comp, Finset.union_idempotent]

end Order

end MultilayerConcat

/-! ### Partial order on $MG^{\otimes C}$ and Example `ex2` -/

namespace PermConcat

section Order

variable {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}

/-- Order-preserving coarsening relation on ordered $\odot$-partitions in $MG^{\otimes C}$. -/
def blockRel (x y : PermConcat G) : Prop :=
  ∃ (f : Fin x.blocks.length → Fin y.blocks.length),
    Monotone f ∧ Function.Surjective f ∧
      ∀ q : Fin y.blocks.length,
        y.blocks[q] =
          (Finset.univ.filter (fun p ↦ f p = q)).biUnion (fun p ↦ x.blocks[p])

/-- Reflexivity of the coarsening relation `blockRel`. -/
theorem blockRel_refl (x : PermConcat G) : blockRel x x := by
  refine ⟨id, monotone_id, Function.surjective_id, fun q ↦ ?_⟩
  have hfilt : Finset.univ.filter (fun p : Fin x.blocks.length ↦ p = q) = {q} := by
    ext p; simp [eq_comm]
  simp [hfilt]

/-- Transitivity of the coarsening relation `blockRel`. -/
theorem blockRel_trans {x y z : PermConcat G} (hxy : blockRel x y)
    (hyz : blockRel y z) : blockRel x z := by
  rcases hxy with ⟨f, hfmono, hfsurj, hfblk⟩
  rcases hyz with ⟨g, hgmono, hgsurj, hgblk⟩
  refine ⟨g ∘ f, hgmono.comp hfmono, hgsurj.comp hfsurj, fun r ↦ ?_⟩
  rw [hgblk r]
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.comp_apply]
  constructor
  · rintro ⟨q, hgq, haq⟩
    rw [hfblk q] at haq
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at haq
    rcases haq with ⟨p, hfp, hap⟩
    exact ⟨p, hfp ▸ hgq, hap⟩
  · rintro ⟨p, hgfp, hap⟩
    refine ⟨f p, hgfp, ?_⟩
    rw [hfblk (f p)]
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, rfl, hap⟩

private theorem monotone_surjective_eq_id :
    ∀ {n : ℕ} (f : Fin n → Fin n), Monotone f → Function.Surjective f → f = id
  | 0, f, _, _ => funext fun i ↦ i.elim0
  | m + 1, f, hm, hs => by
    have hinj : Function.Injective f := (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hs, rfl⟩ |>.1
    have hsm : StrictMono f := hm.strictMono_of_injective hinj
    funext i
    have hge : ∀ a : Fin (m + 1), a ≤ f a := fun a ↦ by
      induction a using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ r ih =>
        have hlt : f r.castSucc < f r.succ := hsm r.castSucc_lt_succ
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
    have hle : ∀ a : Fin (m + 1), f a ≤ a := fun a ↦ by
      by_contra hlt
      have hgt : a.val + 1 ≤ (f a).val := Nat.succ_le_of_lt (lt_of_not_ge hlt)
      have hlt_all : ∀ b : Fin (m + 1), a ≤ b → b.val < (f b).val := by
        intro b hab
        induction b using Fin.induction with
        | zero =>
          have ha0 : a = 0 := Fin.le_zero_iff.mp hab
          subst ha0
          exact hgt
        | succ r ih =>
          rcases eq_or_lt_of_le hab with rfl | har
          · exact hgt
          · have hle_r : a ≤ r.castSucc := Fin.le_castSucc_iff.mpr har
            have hr_lt := ih hle_r
            have hstep : (f r.castSucc).val < (f r.succ).val := hsm r.castSucc_lt_succ
            have hr_val : r.val + 1 = r.succ.val := rfl
            have hcs_val : r.castSucc.val = r.val := rfl
            omega
      have hlast : (Fin.last m).val < (f (Fin.last m)).val :=
        hlt_all (Fin.last m) (Fin.le_last a)
      have hlt_n := (f (Fin.last m)).isLt
      simp only [Fin.val_last] at hlast
      omega
    exact le_antisymm (hle i) (hge i)

/-- Antisymmetry of the coarsening relation `blockRel`. -/
theorem blockRel_antisymm {x y : PermConcat G} (hxy : blockRel x y)
    (hyx : blockRel y x) : x = y := by
  rcases hxy with ⟨f, hfmono, hfsurj, hfblk⟩
  rcases hyx with ⟨g, _, hgsurj, _⟩
  have hle₁ : y.blocks.length ≤ x.blocks.length := by
    simpa using Fintype.card_le_of_surjective f hfsurj
  have hle₂ : x.blocks.length ≤ y.blocks.length := by
    simpa using Fintype.card_le_of_surjective g hgsurj
  have hlen : x.blocks.length = y.blocks.length := le_antisymm hle₂ hle₁
  have fid : ∀ p : Fin x.blocks.length, (f p).val = p.val := by
    let f' : Fin x.blocks.length → Fin x.blocks.length :=
      fun p ↦ Fin.cast hlen.symm (f p)
    have hf'm : Monotone f' := fun a b hab ↦ hfmono hab
    have hf's : Function.Surjective f' := by
      intro p
      rcases hfsurj (Fin.cast hlen p) with ⟨a, ha⟩
      exact ⟨a, Fin.ext (by simp [f', ha])⟩
    have hfid := monotone_surjective_eq_id f' hf'm hf's
    intro p
    simpa [f'] using congrArg Fin.val (congrFun hfid p)
  ext1
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hblk := hfblk ⟨i, hi₂⟩
  have hfilt : Finset.univ.filter (fun p : Fin x.blocks.length ↦ f p = ⟨i, hi₂⟩) =
      {⟨i, hi₁⟩} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      fid p]
  simpa [hfilt] using hblk.symm

/-- Partial order on $MG^{\otimes C}$ by monotone surjective block coarsenings. -/
instance instPartialOrder : PartialOrder (PermConcat G) where
  le := blockRel
  le_refl := blockRel_refl
  le_trans _ _ _ := blockRel_trans
  le_antisymm _ _ := blockRel_antisymm

end Order

end PermConcat

section OrderBridge

variable {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}

private def listBlockRel {n : ℕ} (L₁ L₂ : List (Finset (Fin n))) : Prop :=
  ∃ (f : Fin L₁.length → Fin L₂.length),
    Monotone f ∧ Function.Surjective f ∧
      ∀ q : Fin L₂.length,
        L₂[q] = (Finset.univ.filter (fun p ↦ f p = q)).biUnion (fun p ↦ L₁[p])

private theorem listBlockRel_refl {n : ℕ} (L : List (Finset (Fin n))) : listBlockRel L L := by
  refine ⟨id, monotone_id, Function.surjective_id, fun q ↦ ?_⟩
  have hfilt : Finset.univ.filter (fun p : Fin L.length ↦ p = q) = {q} := by
    ext p; simp [eq_comm]
  simp [hfilt]

private theorem listBlockRel_map_succ {n : ℕ} {L₁ L₂ : List (Finset (Fin n))}
    (h : listBlockRel L₁ L₂) :
    listBlockRel (L₁.map (Finset.map (Fin.succEmb n)))
      (L₂.map (Finset.map (Fin.succEmb n))) := by
  rcases h with ⟨f, hfm, hfs, hfb⟩
  refine ⟨fun p ↦ Fin.cast (List.length_map _).symm (f (Fin.cast (List.length_map _) p)),
    fun a b hab ↦ hfm hab, fun q ↦ ?_, fun q ↦ ?_⟩
  · rcases hfs (Fin.cast (List.length_map _) q) with ⟨p, hp⟩
    refine ⟨Fin.cast (List.length_map _).symm p, Fin.ext ?_⟩
    simpa using congrArg Fin.val hp
  · have hq := hfb (Fin.cast (List.length_map _) q)
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.getElem_fin, List.getElem_map]
    cases a using Fin.cases with
    | zero =>
      simp only [Finset.mem_map, Fin.coe_succEmb]
      constructor
      · rintro ⟨y, _, hy⟩; exact False.elim (Fin.succ_ne_zero y hy)
      · rintro ⟨_, _, y, _, hy⟩; exact False.elim (Fin.succ_ne_zero y hy)
    | succ j =>
      simp only [Finset.mem_map, Fin.coe_succEmb]
      constructor
      · rintro ⟨y, hy, heq⟩
        have hyj : y = j := Fin.succ_injective _ heq
        subst hyj
        change y ∈ L₂[Fin.cast (List.length_map _) q] at hy
        rw [hq] at hy
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨p, hp, hjp⟩
        exact ⟨Fin.cast (List.length_map _).symm p, Fin.ext (by simpa using congrArg Fin.val hp),
          y, hjp, rfl⟩
      · rintro ⟨p, hp, y, hy, heq⟩
        have hyj : y = j := Fin.succ_injective _ heq
        subst hyj
        refine ⟨y, ?_, rfl⟩
        change y ∈ L₂[Fin.cast (List.length_map _) q]
        rw [hq]
        exact Finset.mem_biUnion.mpr ⟨Fin.cast (List.length_map _) p,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simpa using congrArg Fin.val hp)⟩,
          hy⟩

private theorem listBlockRel_cons_singleton {n : ℕ} (a : Fin n)
    {M₁ M₂ : List (Finset (Fin n))} (h : listBlockRel M₁ M₂) :
    listBlockRel ({a} :: M₁) ({a} :: M₂) := by
  rcases h with ⟨f, hfm, hfs, hfb⟩
  refine ⟨fun p ↦ Fin.cases 0 (fun p' ↦ (f p').succ) p, ?_, ?_, ?_⟩
  · intro p q hpq
    cases p using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ p' =>
      cases q using Fin.cases with
      | zero => exact absurd hpq (Fin.not_le.mpr (Fin.succ_pos p'))
      | succ q' => exact Fin.succ_le_succ_iff.mpr (hfm (Fin.succ_le_succ_iff.mp hpq))
  · intro q
    cases q using Fin.cases with
    | zero => exact ⟨0, rfl⟩
    | succ q' => rcases hfs q' with ⟨p', hp'⟩; exact ⟨p'.succ, by simp [hp']⟩
  · intro q
    cases q using Fin.cases with
    | zero =>
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      change x ∈ ({a} :: M₂)[0] ↔ _
      simp only [List.getElem_cons_zero]
      constructor
      · intro hx; exact ⟨0, rfl, hx⟩
      · rintro ⟨p, hp, hxp⟩
        cases p using Fin.cases with
        | zero => exact hxp
        | succ p' => simp at hp
    | succ q' =>
      have hq := hfb q'
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      change x ∈ ({a} :: M₂)[q'.val + 1] ↔ _
      simp only [List.getElem_cons_succ]
      constructor
      · intro hx
        change x ∈ M₂[q'] at hx
        rw [hq] at hx
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨p', hp', hxp'⟩
        exact ⟨p'.succ, by simp [hp'], hxp'⟩
      · rintro ⟨p, hp, hxp⟩
        cases p using Fin.cases with
        | zero => exact absurd hp (Fin.succ_ne_zero q').symm
        | succ p' =>
          have hfp' : f p' = q' := Fin.succ_injective _ (by simpa using hp)
          change x ∈ M₂[q']
          rw [hq]
          exact Finset.mem_biUnion.mpr ⟨p', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfp'⟩, hxp⟩

private theorem listBlockRel_tensor_odot {n : ℕ} (a : Fin n)
    {M₁ : List (Finset (Fin n))} {b₂ : Finset (Fin n)} {bs₂ : List (Finset (Fin n))}
    (h : listBlockRel M₁ (b₂ :: bs₂)) :
    listBlockRel ({a} :: M₁) (insert a b₂ :: bs₂) := by
  rcases h with ⟨f, hfm, hfs, hfb⟩
  refine ⟨fun p ↦ Fin.cases 0 f p, ?_, ?_, ?_⟩
  · intro p q hpq
    cases p using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ p' =>
      cases q using Fin.cases with
      | zero => exact absurd hpq (Fin.not_le.mpr (Fin.succ_pos p'))
      | succ q' => exact hfm (Fin.succ_le_succ_iff.mp hpq)
  · intro q
    rcases hfs q with ⟨p', hp'⟩
    exact ⟨p'.succ, by simp [hp']⟩
  · intro q
    cases q using Fin.cases with
    | zero =>
      have h0 := hfb 0
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      change x ∈ (insert a b₂ :: bs₂)[0] ↔ _
      simp only [List.getElem_cons_zero, Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact ⟨0, rfl, Finset.mem_singleton_self _⟩
        · change x ∈ (b₂ :: bs₂)[(0 : Fin (b₂ :: bs₂).length)] at hx
          rw [h0] at hx
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨p', hp', hxp'⟩
          exact ⟨p'.succ, by simpa using hp', hxp'⟩
      · rintro ⟨p, hp, hxp⟩
        cases p using Fin.cases with
        | zero => exact Or.inl (Finset.mem_singleton.mp hxp)
        | succ p' =>
          refine Or.inr ?_
          change x ∈ (b₂ :: bs₂)[(0 : Fin (b₂ :: bs₂).length)]
          rw [h0]
          exact Finset.mem_biUnion.mpr ⟨p', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using hp⟩, hxp⟩
    | succ q' =>
      have hq := hfb q'.succ
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      change x ∈ (insert a b₂ :: bs₂)[q'.val + 1] ↔ _
      simp only [List.getElem_cons_succ]
      constructor
      · intro hx
        change x ∈ (b₂ :: bs₂)[q'.succ] at hx
        rw [hq] at hx
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨p', hp', hxp'⟩
        exact ⟨p'.succ, by simpa using hp', hxp'⟩
      · rintro ⟨p, hp, hxp⟩
        cases p using Fin.cases with
        | zero => exact absurd hp (Fin.succ_ne_zero q').symm
        | succ p' =>
          change x ∈ (b₂ :: bs₂)[q'.succ]
          rw [hq]
          exact Finset.mem_biUnion.mpr ⟨p', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using hp⟩, hxp⟩

private theorem listBlockRel_odot_odot {n : ℕ} (a : Fin n)
    {b₁ b₂ : Finset (Fin n)} {bs₁ bs₂ : List (Finset (Fin n))}
    (h : listBlockRel (b₁ :: bs₁) (b₂ :: bs₂)) :
    listBlockRel (insert a b₁ :: bs₁) (insert a b₂ :: bs₂) := by
  rcases h with ⟨f, hfm, hfs, hfb⟩
  have hf0 : f 0 = 0 := by
    rcases hfs 0 with ⟨p₀, hp₀⟩
    exact le_antisymm (hp₀ ▸ hfm (Fin.zero_le p₀)) (Fin.zero_le _)
  refine ⟨f, hfm, hfs, ?_⟩
  intro q
  cases q using Fin.cases with
  | zero =>
    have h0 := hfb 0
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    change x ∈ (insert a b₂ :: bs₂)[0] ↔ _
    simp only [List.getElem_cons_zero, Finset.mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact ⟨0, hf0, Finset.mem_insert_self _ _⟩
      · change x ∈ (b₂ :: bs₂)[(0 : Fin (b₂ :: bs₂).length)] at hx
        rw [h0] at hx
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨p, hp, hxp⟩
        refine ⟨p, hp, ?_⟩
        cases p using Fin.cases with
        | zero => exact Finset.mem_insert_of_mem hxp
        | succ p' => exact hxp
    · rintro ⟨p, hp, hxp⟩
      cases p using Fin.cases with
      | zero =>
        change x ∈ insert a b₁ at hxp
        rcases Finset.mem_insert.mp hxp with rfl | hxb
        · exact Or.inl rfl
        · refine Or.inr ?_
          change x ∈ (b₂ :: bs₂)[(0 : Fin (b₂ :: bs₂).length)]
          rw [h0]
          exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, hxb⟩
      | succ p' =>
        refine Or.inr ?_
        change x ∈ (b₂ :: bs₂)[(0 : Fin (b₂ :: bs₂).length)]
        rw [h0]
        exact Finset.mem_biUnion.mpr ⟨p'.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, hxp⟩
  | succ q' =>
    have hq := hfb q'.succ
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    change x ∈ (insert a b₂ :: bs₂)[q'.val + 1] ↔ _
    simp only [List.getElem_cons_succ]
    constructor
    · intro hx
      change x ∈ (b₂ :: bs₂)[q'.succ] at hx
      rw [hq] at hx
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨p, hp, hxp⟩
      refine ⟨p, hp, ?_⟩
      cases p using Fin.cases with
      | zero => rw [hf0] at hp; exact absurd hp (Fin.succ_ne_zero q').symm
      | succ p' => exact hxp
    · rintro ⟨p, hp, hxp⟩
      cases p using Fin.cases with
      | zero => rw [hf0] at hp; exact absurd hp (Fin.succ_ne_zero q').symm
      | succ p' =>
        change x ∈ (b₂ :: bs₂)[q'.succ]
        rw [hq]
        exact Finset.mem_biUnion.mpr ⟨p'.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, hxp⟩

private theorem listBlockRel_indexBlocksSucc :
    ∀ (n : ℕ) {ops₁ ops₂ : Fin n → LayerOp},
      (∀ i, ops₁ i ≤ ops₂ i) →
      listBlockRel (MultilayerConcat.indexBlocksSucc n ops₁)
        (MultilayerConcat.indexBlocksSucc n ops₂)
  | 0, _, _, _ => listBlockRel_refl _
  | m + 1, ops₁, ops₂, h => by
    have ih := listBlockRel_map_succ
      (listBlockRel_indexBlocksSucc m (ops₁ := fun i ↦ ops₁ i.succ)
        (ops₂ := fun i ↦ ops₂ i.succ) (fun i ↦ h i.succ))
    let M₁ := (MultilayerConcat.indexBlocksSucc m (fun i ↦ ops₁ i.succ)).map
      (Finset.map (Fin.succEmb (m + 1)))
    let M₂ := (MultilayerConcat.indexBlocksSucc m (fun i ↦ ops₂ i.succ)).map
      (Finset.map (Fin.succEmb (m + 1)))
    have hM₁_ne : M₁ ≠ [] := by
      intro hnil
      have hnil' : MultilayerConcat.indexBlocksSucc m (fun i ↦ ops₁ i.succ) = [] :=
        List.map_eq_nil_iff.mp hnil
      have h0 : (0 : Fin (m + 1)) ∈
          (MultilayerConcat.indexBlocksSucc m (fun i ↦ ops₁ i.succ)).toFinset.biUnion id := by
        rw [MultilayerConcat.indexBlocksSucc_biUnion m]
        exact Finset.mem_univ 0
      rw [hnil'] at h0
      simp at h0
    have hM₂_ne : M₂ ≠ [] := by
      intro hnil
      have hnil' : MultilayerConcat.indexBlocksSucc m (fun i ↦ ops₂ i.succ) = [] :=
        List.map_eq_nil_iff.mp hnil
      have h0 : (0 : Fin (m + 1)) ∈
          (MultilayerConcat.indexBlocksSucc m (fun i ↦ ops₂ i.succ)).toFinset.biUnion id := by
        rw [MultilayerConcat.indexBlocksSucc_biUnion m]
        exact Finset.mem_univ 0
      rw [hnil'] at h0
      simp at h0
    cases h1 : ops₁ 0 <;> cases h2 : ops₂ 0
    · rw [MultilayerConcat.indexBlocksSucc_succ, MultilayerConcat.indexBlocksSucc_succ]
      simp only [h1, h2]
      exact listBlockRel_cons_singleton 0 ih
    · rw [MultilayerConcat.indexBlocksSucc_succ, MultilayerConcat.indexBlocksSucc_succ]
      simp only [h1, h2]
      rcases List.exists_cons_of_ne_nil hM₂_ne with ⟨b₂, bs₂, hb₂⟩
      have ih' : listBlockRel M₁ (b₂ :: bs₂) := hb₂ ▸ ih
      have hM₂_eq : (MultilayerConcat.indexBlocksSucc m fun i ↦ ops₂ i.succ).map
          (Finset.map (Fin.succEmb (m + 1))) = b₂ :: bs₂ := hb₂
      rw [hM₂_eq]
      exact listBlockRel_tensor_odot 0 ih'
    · exact absurd (h 0) (by rw [h1, h2]; exact LayerOp.not_odot_le_tensor)
    · rw [MultilayerConcat.indexBlocksSucc_succ, MultilayerConcat.indexBlocksSucc_succ]
      simp only [h1, h2]
      rcases List.exists_cons_of_ne_nil hM₁_ne with ⟨b₁, bs₁, hb₁⟩
      rcases List.exists_cons_of_ne_nil hM₂_ne with ⟨b₂, bs₂, hb₂⟩
      have ih' : listBlockRel (b₁ :: bs₁) (b₂ :: bs₂) := hb₁ ▸ hb₂ ▸ ih
      have hM₁_eq : (MultilayerConcat.indexBlocksSucc m fun i ↦ ops₁ i.succ).map
          (Finset.map (Fin.succEmb (m + 1))) = b₁ :: bs₁ := hb₁
      have hM₂_eq : (MultilayerConcat.indexBlocksSucc m fun i ↦ ops₂ i.succ).map
          (Finset.map (Fin.succEmb (m + 1))) = b₂ :: bs₂ := hb₂
      rw [hM₁_eq, hM₂_eq]
      exact listBlockRel_odot_odot 0 ih'

/-- The canonical injection `MultilayerConcat.toPermConcat` is monotone. -/
theorem MultilayerConcat.toPermConcat_mono {x y : MultilayerConcat G} (hxy : x ≤ y) :
    x.toPermConcat ≤ y.toPermConcat := by
  cases k with
  | zero =>
    have heq : x.toPermConcat = y.toPermConcat := by ext; rfl
    rw [heq]
  | succ n =>
    rcases listBlockRel_indexBlocksSucc n hxy with ⟨f, hfm, hfs, hfb⟩
    exact ⟨f, hfm, hfs, hfb⟩

end OrderBridge

/-! ### Section 2 Examples: `ex2` and Antisymmetry Example -/

section Examples

private instance {n : ℕ} (L₁ L₂ : List (Finset (Fin n))) :
    Decidable (listBlockRel L₁ L₂) :=
  inferInstanceAs <| Decidable
    (∃ (f : Fin L₁.length → Fin L₂.length),
      Monotone f ∧ Function.Surjective f ∧
        ∀ q : Fin L₂.length,
          L₂[q] = (Finset.univ.filter (fun p ↦ f p = q)).biUnion (fun p ↦ L₁[p]))

private theorem perm3_ex2_bot_to_mid :
    listBlockRel [({0} : Finset (Fin 3)), {1}, {2}] [{0, 1}, {2}] ∧
      listBlockRel [({0} : Finset (Fin 3)), {1}, {2}] [{0}, {1, 2}] ∧
      listBlockRel [({0} : Finset (Fin 3)), {2}, {1}] [{0, 2}, {1}] ∧
      listBlockRel [({0} : Finset (Fin 3)), {2}, {1}] [{0}, {1, 2}] ∧
      listBlockRel [({1} : Finset (Fin 3)), {0}, {2}] [{0, 1}, {2}] ∧
      listBlockRel [({1} : Finset (Fin 3)), {0}, {2}] [{1}, {0, 2}] ∧
      listBlockRel [({1} : Finset (Fin 3)), {2}, {0}] [{1, 2}, {0}] ∧
      listBlockRel [({1} : Finset (Fin 3)), {2}, {0}] [{1}, {0, 2}] ∧
      listBlockRel [({2} : Finset (Fin 3)), {0}, {1}] [{0, 2}, {1}] ∧
      listBlockRel [({2} : Finset (Fin 3)), {0}, {1}] [{2}, {0, 1}] ∧
      listBlockRel [({2} : Finset (Fin 3)), {1}, {0}] [{1, 2}, {0}] ∧
      listBlockRel [({2} : Finset (Fin 3)), {1}, {0}] [{2}, {0, 1}] := by
  decide

private theorem perm3_ex2_mid_to_top :
    listBlockRel [({0, 1} : Finset (Fin 3)), {2}] [{0, 1, 2}] ∧
      listBlockRel [({0, 2} : Finset (Fin 3)), {1}] [{0, 1, 2}] ∧
      listBlockRel [({1, 2} : Finset (Fin 3)), {0}] [{0, 1, 2}] ∧
      listBlockRel [({0} : Finset (Fin 3)), {1, 2}] [{0, 1, 2}] ∧
      listBlockRel [({1} : Finset (Fin 3)), {0, 2}] [{0, 1, 2}] ∧
      listBlockRel [({2} : Finset (Fin 3)), {0, 1}] [{0, 1, 2}] := by
  decide

/-- Example `ex2`: all 18 directed transitions in the 13-element $MG^{\otimes C}$ ($k = 3$)
diagram (`G ⊗ H ⊗ K` through `G ⊙ H ⊙ K`). Note that each edge from the bottom row
$X \otimes Y \otimes Z$ contracts position 1 (`f₁` to `X ⊙ Y ⊗ Z`) or position 2 (`f₂` to
`X ⊗ Y ⊙ Z`); in particular, `K ⊗ H ⊗ G` goes to `H ⊙ K ⊗ G` via `f₁` (not `f₂`) and
`K ⊗ G ⊙ H` via `f₂`. -/
theorem ex2_perm_concat_transitions {V C : Type*} (G : Fin 3 → ColoredLayer V C) :
    let ghk : PermConcat G := ⟨[{0}, {1}, {2}], by decide, by decide, by decide⟩
    let gkh : PermConcat G := ⟨[{0}, {2}, {1}], by decide, by decide, by decide⟩
    let hgk : PermConcat G := ⟨[{1}, {0}, {2}], by decide, by decide, by decide⟩
    let hkg : PermConcat G := ⟨[{1}, {2}, {0}], by decide, by decide, by decide⟩
    let kgh : PermConcat G := ⟨[{2}, {0}, {1}], by decide, by decide, by decide⟩
    let khg : PermConcat G := ⟨[{2}, {1}, {0}], by decide, by decide, by decide⟩
    let gh_k : PermConcat G := ⟨[{0, 1}, {2}], by decide, by decide, by decide⟩
    let gk_h : PermConcat G := ⟨[{0, 2}, {1}], by decide, by decide, by decide⟩
    let hk_g : PermConcat G := ⟨[{1, 2}, {0}], by decide, by decide, by decide⟩
    let g_hk : PermConcat G := ⟨[{0}, {1, 2}], by decide, by decide, by decide⟩
    let h_gk : PermConcat G := ⟨[{1}, {0, 2}], by decide, by decide, by decide⟩
    let k_gh : PermConcat G := ⟨[{2}, {0, 1}], by decide, by decide, by decide⟩
    let top3 : PermConcat G := ⟨[{0, 1, 2}], by decide, by decide, by decide⟩
    (ghk ≤ gh_k ∧ ghk ≤ g_hk ∧ gkh ≤ gk_h ∧ gkh ≤ g_hk ∧
     hgk ≤ gh_k ∧ hgk ≤ h_gk ∧ hkg ≤ hk_g ∧ hkg ≤ h_gk ∧
     kgh ≤ gk_h ∧ kgh ≤ k_gh ∧ khg ≤ hk_g ∧ khg ≤ k_gh) ∧
    (gh_k ≤ top3 ∧ gk_h ≤ top3 ∧ hk_g ≤ top3 ∧
     g_hk ≤ top3 ∧ h_gk ≤ top3 ∧ k_gh ≤ top3) := by
  exact ⟨perm3_ex2_bot_to_mid, perm3_ex2_mid_to_top⟩

/-- Section 2 antisymmetry example: `G ⊙ H ⊗ K` is fixed by $f_1$, whereas
`G ⊗ H ⊙ K` and `G ⊙ H ⊗ K` are incomparable. -/
theorem ex_antisym_fixed_and_incomparable {V C : Type*} (G : Fin 3 → ColoredLayer V C) :
    let x : MultilayerConcat G := ⟨fun i ↦ match i with | 0 => .odot | 1 => .tensor⟩
    let y : MultilayerConcat G := ⟨fun i ↦ match i with | 0 => .tensor | 1 => .odot⟩
    MultilayerConcat.mergeAt 0 x = x ∧ ¬ (x ≤ y) ∧ ¬ (y ≤ x) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> rfl
  · intro h
    exact LayerOp.not_odot_le_tensor (h 0)
  · intro h
    exact LayerOp.not_odot_le_tensor (h 1)

end Examples

end Papers.arxiv_2308_16630
