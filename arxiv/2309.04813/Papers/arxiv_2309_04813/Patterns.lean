module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Dmitrii Zakharov, "A Sharp Ramsey Theorem for Ordered Hypergraph Matchings",
arXiv:2309.04813, https://arxiv.org/abs/2309.04813 (Advances in Combinatorics 2025:6,
DOI: 10.19086/aic.2025.6). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2309_04813.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered Partitions, Refinement Chains, and Collectable $r$-Patterns

Combinatorial theory of ordered partitions (`Composition r`), their refinement poset and maximal
chains, and collectable $r$-patterns for Lisa Sauermann and Dmitrii Zakharov,
*A Sharp Ramsey Theorem for Ordered Hypergraph Matchings* (`arXiv:2309.04813`,
`journal_version.tex`):

1. **Refinement and covering refinements (`CompRefines`, `CompCovers`, `insertBoundary`)**:
   $\lambda \succ \lambda'$ via `c₁.boundaries ⊂ c₂.boundaries`, one-step covering refinements
   `CompCovers c₁ c₂`, characterization via inserting a unique interior boundary, and exact count
   `card_compCovers = r - c.length`.
2. **Tail chains and maximal chains (`CompTailChain`, `CompMaximalChain`, `compTailChainEquiv`)**:
   strictly refining sequences $\lambda^{(s)} \succ \dots \succ \lambda^{(r)}$, recursive
   decomposition `compTailChainEquiv`, `instNonemptyCompTailChain`, exact enumeration
   `card_compTailChain = (r - s)!` and `card_compMaximalChain = (r - 1)!`, and block-splitting
   equivalence `splitBlock` / `compCoversSigmaEquiv`.
3. **Collectable $r$-patterns (`patternOfCompSign`, `patternClass`, `IsCollectable`)**:
   construction of $P(\lambda, \tau)$ for an ordered partition $\lambda$ and normalized sign vector
   $\tau$, joint injectivity `patternOfCompSign_injective` (uniqueness of the block decomposition),
   disjointness of $\mathcal{P}(\lambda)$ across distinct $\lambda$, exact class size
   `card_patternClass = 2 ^ (λ.length - 1)`, product reindexing `prod_patternClass`, and total
   union size `card_chainPatternUnion_maximal = 2 ^ r - 1`.

## Main declarations

- `CompRefines`, `CompCovers`, `insertBoundary`, `compCovers_iff_exists_insertBoundary`,
  `card_compCovers`, `splitBlock`, `compCovers_splitBlock`, `compCoversSigmaEquiv`.
- `CompTailChain`, `CompMaximalChain`, `compTailChainEquiv`, `instNonemptyCompTailChain`,
  `card_compTailChain`, `card_compMaximalChain`.
- `patternOfCompSign`, `patternOfCompSign_firstHalf`, `patternOfCompSign_secondHalf`,
  `patternOfCompSign_injective`, `patternClass`, `IsCollectable`, `disjoint_patternClass`,
  `card_patternClass`, `prod_patternClass`, `chainPatternUnion`, `prod_chainPatternUnion_eq`,
  `card_chainPatternUnion_maximal`.

## Source correspondence

All references are to `journal_version.tex`:
- Section 1 (Introduction, lines 185–207): `CompRefines`, `patternClass`, `IsCollectable`,
  `card_patternClass`, `card_compMaximalChain`, `card_chainPatternUnion_maximal`.
- Section 2 (Preliminaries, line 276): `patternOfCompSign`, `patternOfCompSign_injective`.
- Section 3 (Proposition 3.3 proof, lines 407–415): `splitBlock`, `compCoversSigmaEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04813

open Finset

/-! ### Ordered partitions (`Composition r`), refinement, and maximal chains -/

section OrderedPartitions

/-- Strict refinement $\lambda \succ \lambda'$ of ordered partitions of $r$: the interval partition
corresponding to $\lambda'$ is a proper refinement of $\lambda$, equivalently
`c₁.boundaries ⊂ c₂.boundaries`. -/
def CompRefines {r : ℕ} (c₁ c₂ : Composition r) : Prop :=
  c₁.boundaries ⊂ c₂.boundaries

/-- Definitional characterization of `CompRefines`. -/
theorem compRefines_def {r : ℕ} (c₁ c₂ : Composition r) :
    CompRefines c₁ c₂ ↔ c₁.boundaries ⊂ c₂.boundaries := Iff.rfl

@[simp, grind =] lemma compRefines_iff {r : ℕ} (c₁ c₂ : Composition r) :
    CompRefines c₁ c₂ ↔ c₁.boundaries ⊂ c₂.boundaries := Iff.rfl

instance instDecidableCompRefines {r : ℕ} (c₁ c₂ : Composition r) :
    Decidable (CompRefines c₁ c₂) :=
  inferInstanceAs (Decidable (c₁.boundaries ⊂ c₂.boundaries))

/-- Strict refinement implies strictly fewer parts. -/
theorem CompRefines.length_lt {r : ℕ} {c₁ c₂ : Composition r} (h : CompRefines c₁ c₂) :
    c₁.length < c₂.length := by
  have hlt := Finset.card_lt_card h
  rw [Composition.card_boundaries_eq_succ_length, Composition.card_boundaries_eq_succ_length] at hlt
  omega

/-- Strict refinement is transitive. -/
theorem CompRefines.trans {r : ℕ} {c₁ c₂ c₃ : Composition r}
    (h12 : CompRefines c₁ c₂) (h23 : CompRefines c₂ c₃) : CompRefines c₁ c₃ :=
  lt_trans h12 h23

/-- One-step covering refinement: `c₂` is obtained from `c₁` by splitting one part into two
positive parts, equivalently `c₁ ≻ c₂` and `c₂.length = c₁.length + 1`. -/
def CompCovers {r : ℕ} (c₁ c₂ : Composition r) : Prop :=
  CompRefines c₁ c₂ ∧ c₂.length = c₁.length + 1

/-- Definitional characterization of `CompCovers`. -/
theorem compCovers_def {r : ℕ} (c₁ c₂ : Composition r) :
    CompCovers c₁ c₂ ↔ CompRefines c₁ c₂ ∧ c₂.length = c₁.length + 1 := Iff.rfl

@[simp, grind =] lemma compCovers_iff {r : ℕ} (c₁ c₂ : Composition r) :
    CompCovers c₁ c₂ ↔ CompRefines c₁ c₂ ∧ c₂.length = c₁.length + 1 := Iff.rfl

instance instDecidableCompCovers {r : ℕ} (c₁ c₂ : Composition r) :
    Decidable (CompCovers c₁ c₂) :=
  inferInstanceAs (Decidable (CompRefines c₁ c₂ ∧ c₂.length = c₁.length + 1))

/-- Two compositions of `r` with the same boundaries are equal. -/
theorem composition_eq_of_boundaries_eq {r : ℕ} {c₁ c₂ : Composition r}
    (h : c₁.boundaries = c₂.boundaries) : c₁ = c₂ := by
  have hset : c₁.toCompositionAsSet = c₂.toCompositionAsSet := by
    ext x
    change x ∈ c₁.boundaries ↔ x ∈ c₂.boundaries
    rw [h]
  exact (compositionEquiv r).injective hset

/-- Construct the composition obtained from `c` by inserting a single new interior boundary
`b ∈ Fin (r + 1)` with `b ∉ c.boundaries`. -/
def insertBoundary {r : ℕ} (c : Composition r) (b : Fin (r + 1)) : Composition r :=
  (CompositionAsSet.mk (insert b c.boundaries)
    (Finset.mem_insert_of_mem c.toCompositionAsSet.zero_mem)
    (Finset.mem_insert_of_mem c.toCompositionAsSet.getLast_mem)).toComposition

@[simp, grind =] lemma insertBoundary_boundaries {r : ℕ} (c : Composition r) (b : Fin (r + 1)) :
    (insertBoundary c b).boundaries = insert b c.boundaries :=
  CompositionAsSet.toComposition_boundaries _

/-- Inserting a boundary not already in `c.boundaries` produces a covering refinement of `c`. -/
theorem compCovers_insertBoundary {r : ℕ} (c : Composition r) {b : Fin (r + 1)}
    (hb : b ∉ c.boundaries) : CompCovers c (insertBoundary c b) := by
  refine ⟨?_, ?_⟩
  · rw [compRefines_iff, insertBoundary_boundaries]
    exact Finset.ssubset_insert hb
  · have hcard : (insertBoundary c b).boundaries.card = c.boundaries.card + 1 := by
      rw [insertBoundary_boundaries, Finset.card_insert_of_notMem hb]
    rw [Composition.card_boundaries_eq_succ_length,
      Composition.card_boundaries_eq_succ_length] at hcard
    omega

/-- Conversely, every covering refinement `CompCovers c₁ c₂` inserts a unique new boundary
`b ∉ c₁.boundaries`. -/
theorem compCovers_iff_exists_insertBoundary {r : ℕ} (c₁ c₂ : Composition r) :
    CompCovers c₁ c₂ ↔ ∃ b : Fin (r + 1), b ∉ c₁.boundaries ∧ c₂ = insertBoundary c₁ b := by
  constructor
  · rintro ⟨href, hlen⟩
    have hcard_sdiff : (c₂.boundaries \ c₁.boundaries).card = 1 := by
      rw [Finset.card_sdiff_of_subset href.subset,
        Composition.card_boundaries_eq_succ_length,
        Composition.card_boundaries_eq_succ_length]
      omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hb_mem : b ∈ c₂.boundaries \ c₁.boundaries := hb ▸ Finset.mem_singleton_self b
    have hb2 : b ∈ c₂.boundaries := (Finset.mem_sdiff.mp hb_mem).1
    have hb1 : b ∉ c₁.boundaries := (Finset.mem_sdiff.mp hb_mem).2
    refine ⟨b, hb1, composition_eq_of_boundaries_eq ?_⟩
    rw [insertBoundary_boundaries]
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hx
      by_cases hx1 : x ∈ c₁.boundaries
      · exact Or.inr hx1
      · left
        have hx_sdiff : x ∈ c₂.boundaries \ c₁.boundaries := Finset.mem_sdiff.mpr ⟨hx, hx1⟩
        rw [hb, Finset.mem_singleton] at hx_sdiff
        exact hx_sdiff
    · rintro (rfl | hx1)
      · exact hb2
      · exact href.subset hx1
  · rintro ⟨b, hb, rfl⟩
    exact compCovers_insertBoundary c₁ hb

/-- A **tail chain** of ordered partitions of `r` starting at `c` of length `c.length`:
a strictly refining sequence $\lambda^{(s)} \succ \lambda^{(s+1)} \succ \dots \succ \lambda^{(r)}$
with $\lambda^{(s)} = c$. -/
@[ext]
structure CompTailChain {r : ℕ} (c : Composition r) where
  /-- The sequence of `r - c.length + 1` ordered partitions of `r`. -/
  seq : Fin (r - c.length + 1) → Composition r
  /-- The chain starts at `c`. -/
  head_eq : seq ⟨0, Nat.succ_pos _⟩ = c
  /-- Consecutive terms strictly refine one another. -/
  step_refines : ∀ i : Fin (r - c.length), CompRefines (seq i.castSucc) (seq i.succ)
  deriving DecidableEq

/-- In any `CompTailChain c`, the `k`-th composition has length `c.length + k`. -/
theorem CompTailChain.length_eq {r : ℕ} {c : Composition r} (ch : CompTailChain c)
    (k : Fin (r - c.length + 1)) :
    (ch.seq k).length = c.length + (k : ℕ) := by
  have hge : ∀ j : Fin (r - c.length + 1), c.length + (j : ℕ) ≤ (ch.seq j).length := by
    intro j
    induction hj : (j : ℕ) generalizing j with
    | zero =>
      have hj0 : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj
      rw [hj0, ch.head_eq]; omega
    | succ m ih =>
      have hm : m < r - c.length := by omega
      have hprev := ih ⟨m, by omega⟩ rfl
      have hstep := (ch.step_refines ⟨m, hm⟩).length_lt
      have hsucc : (⟨m, hm⟩ : Fin (r - c.length)).succ = j := Fin.ext (by simp [hj])
      have hcast : (⟨m, hm⟩ : Fin (r - c.length)).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      rw [hsucc, hcast] at hstep
      omega
  have hle : ∀ j : Fin (r - c.length + 1),
      (ch.seq j).length + (r - c.length - (j : ℕ)) ≤ r := by
    intro j
    induction hd : r - c.length - (j : ℕ) generalizing j with
    | zero =>
      have := (ch.seq j).length_le; omega
    | succ d ih =>
      have hj : (j : ℕ) < r - c.length := by omega
      have hnext := ih ⟨(j : ℕ) + 1, by omega⟩ (by simp; omega)
      have hstep := (ch.step_refines ⟨j, hj⟩).length_lt
      have hcast : (⟨j, hj⟩ : Fin (r - c.length)).castSucc = j := Fin.ext rfl
      have hsucc : (⟨j, hj⟩ : Fin (r - c.length)).succ = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext rfl
      rw [hcast, hsucc] at hstep
      omega
  have h1 := hge k
  have h2 := hle k
  have hcl := c.length_le
  omega

/-- Every consecutive step in a `CompTailChain c` is a one-step covering refinement. -/
theorem CompTailChain.step_covers {r : ℕ} {c : Composition r} (ch : CompTailChain c)
    (i : Fin (r - c.length)) :
    CompCovers (ch.seq i.castSucc) (ch.seq i.succ) := by
  refine ⟨ch.step_refines i, ?_⟩
  rw [ch.length_eq i.succ, ch.length_eq i.castSucc]
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

/-- The last composition of any `CompTailChain c` is `Composition.ones r`. -/
theorem CompTailChain.last_eq_ones {r : ℕ} {c : Composition r} (ch : CompTailChain c) :
    ch.seq (Fin.last (r - c.length)) = Composition.ones r := by
  rw [Composition.eq_ones_iff_length, ch.length_eq]
  have := c.length_le
  simp only [Fin.val_last]
  omega

noncomputable instance instFintypeCompTailChain {r : ℕ} (c : Composition r) :
    Fintype (CompTailChain c) := by
  classical
  let emb : CompTailChain c ↪ (Fin (r - c.length + 1) → Composition r) :=
    ⟨CompTailChain.seq, fun _ _ h ↦ CompTailChain.ext h⟩
  exact Fintype.ofInjective emb emb.injective

/-- Head covering refinement of a tail chain when `c.length < r`. -/
def CompTailChain.second {r : ℕ} {c : Composition r} (hlt : c.length < r)
    (ch : CompTailChain c) : {c' : Composition r // CompCovers c c'} :=
  let h0 : 0 < r - c.length := Nat.sub_pos_of_lt hlt
  let i0 : Fin (r - c.length) := ⟨0, h0⟩
  ⟨ch.seq i0.succ, by
    have hcov := ch.step_covers i0
    have h0' : i0.castSucc = ⟨0, Nat.succ_pos _⟩ := Fin.ext rfl
    rwa [h0', ch.head_eq] at hcov⟩

/-- Drop the first element of a tail chain when `c.length < r`. -/
def CompTailChain.tail {r : ℕ} {c : Composition r} (hlt : c.length < r)
    (ch : CompTailChain c) : CompTailChain (ch.second hlt).1 where
  seq k := ch.seq ⟨k.1 + 1, by
    have hk := k.isLt
    have hcov := (ch.second hlt).2.2
    omega⟩
  head_eq := rfl
  step_refines i := by
    have hi := i.isLt
    have hcov := (ch.second hlt).2.2
    exact ch.step_refines ⟨i.1 + 1, by omega⟩

/-- Prepend `c` to a tail chain starting at a covering refinement `c'` of `c`. -/
def CompTailChain.cons {r : ℕ} {c c' : Composition r} (hcov : CompCovers c c')
    (ch' : CompTailChain c') : CompTailChain c where
  seq k := if hk : (k : ℕ) = 0 then c else ch'.seq ⟨(k : ℕ) - 1, by
    have hklt := k.isLt
    have hlen := hcov.2
    omega⟩
  head_eq := by dsimp only; rw [dite_eq_left rfl]
  step_refines i := by
    have hlen := hcov.2
    have hi_lt := i.isLt
    by_cases hi : (i : ℕ) = 0
    · have h1 : (i.castSucc : ℕ) = 0 := hi
      have h2 : (i.succ : ℕ) ≠ 0 := by simp
      rw [dite_eq_left h1, dite_eq_right h2]
      have hidx : (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin (r - c'.length + 1)) =
          ⟨0, Nat.succ_pos _⟩ := Fin.ext (by simp [hi])
      rw [hidx, ch'.head_eq]
      exact hcov.1
    · have h1 : (i.castSucc : ℕ) ≠ 0 := hi
      have h2 : (i.succ : ℕ) ≠ 0 := by simp
      rw [dite_eq_right h1, dite_eq_right h2]
      have hstep := ch'.step_refines ⟨(i : ℕ) - 1, by omega⟩
      have hcast : (⟨(i : ℕ) - 1, by omega⟩ : Fin (r - c'.length)).castSucc =
          ⟨(i.castSucc : ℕ) - 1, by omega⟩ := Fin.ext rfl
      have hsucc : (⟨(i : ℕ) - 1, by omega⟩ : Fin (r - c'.length)).succ =
          ⟨(i.succ : ℕ) - 1, by omega⟩ := Fin.ext (by simp; omega)
      rwa [hcast, hsucc] at hstep

/-- For `c.length < r`, tail chains starting at `c` correspond bijectively to pairs `(c', ch')`
where `CompCovers c c'` and `ch' : CompTailChain c'`. -/
def compTailChainEquiv {r : ℕ} {c : Composition r} (hlt : c.length < r) :
    CompTailChain c ≃ Σ c' : {c' : Composition r // CompCovers c c'}, CompTailChain c'.1 where
  toFun ch := ⟨ch.second hlt, ch.tail hlt⟩
  invFun p := CompTailChain.cons p.1.2 p.2
  left_inv ch := by
    apply CompTailChain.ext
    funext k
    dsimp only [CompTailChain.cons, CompTailChain.tail]
    by_cases hk : (k : ℕ) = 0
    · rw [dite_eq_left hk]
      have hk0 : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext hk
      rw [hk0, ch.head_eq]
    · rw [dite_eq_right hk]
      have hidx : (⟨(k : ℕ) - 1 + 1, by
          have := k.isLt; omega⟩ : Fin (r - c.length + 1)) = k :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk))
      exact congr_arg ch.seq hidx
  right_inv := by
    rintro ⟨⟨c', hcov⟩, ch'⟩
    have hsec : (CompTailChain.cons hcov ch').second hlt = ⟨c', hcov⟩ := by
      apply Subtype.ext
      change (if hk : (1 : ℕ) = 0 then c else ch'.seq ⟨1 - 1, _⟩) = c'
      rw [dite_eq_right (by omega)]
      exact ch'.head_eq
    refine Sigma.ext hsec ?_
    have hcomp : ∀ (p₁ p₂ : {c'' : Composition r // CompCovers c c''}) (hp : p₁ = p₂)
        (t₁ : CompTailChain p₁.1) (t₂ : CompTailChain p₂.1),
        (∀ (k : ℕ) (hk1 : k < r - p₁.1.length + 1) (hk2 : k < r - p₂.1.length + 1),
          t₁.seq ⟨k, hk1⟩ = t₂.seq ⟨k, hk2⟩) →
        HEq t₁ t₂ := by
      rintro p₁ _ rfl t₁ t₂ hpt
      exact heq_of_eq (CompTailChain.ext (funext fun k ↦ hpt k.1 k.isLt k.isLt))
    refine hcomp _ _ hsec _ _ fun k hk1 hk2 ↦ ?_
    change (if hk : k + 1 = 0 then c else ch'.seq ⟨k + 1 - 1, _⟩) = ch'.seq ⟨k, hk2⟩
    rw [dite_eq_right (Nat.succ_ne_zero k)]
    congr 1

/-- The number of covering refinements of a composition `c` of `r` is `r - c.length`. -/
theorem card_compCovers {r : ℕ} (c : Composition r) :
    Fintype.card {c' : Composition r // CompCovers c c'} = r - c.length := by
  classical
  let e : {c' : Composition r // CompCovers c c'} ≃ {b : Fin (r + 1) // b ∉ c.boundaries} :=
    { toFun := fun ⟨c', hcov⟩ ↦
        ⟨((compCovers_iff_exists_insertBoundary c c').mp hcov).choose,
         ((compCovers_iff_exists_insertBoundary c c').mp hcov).choose_spec.1⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨insertBoundary c b, compCovers_insertBoundary c hb⟩
      left_inv := fun ⟨c', hcov⟩ ↦ Subtype.ext
        ((compCovers_iff_exists_insertBoundary c c').mp hcov).choose_spec.2.symm
      right_inv := fun ⟨b, hb⟩ ↦ by
        apply Subtype.ext
        have hspec :=
          ((compCovers_iff_exists_insertBoundary c (insertBoundary c b)).mp
            (compCovers_insertBoundary c hb)).choose_spec
        set b' := ((compCovers_iff_exists_insertBoundary c (insertBoundary c b)).mp
          (compCovers_insertBoundary c hb)).choose
        have hbd : insert b c.boundaries = insert b' c.boundaries := by
          have := congr_arg Composition.boundaries hspec.2
          simpa only [insertBoundary_boundaries] using this
        have hb'_mem : b' ∈ insert b c.boundaries := by
          rw [hbd]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hb'_mem with h | h
        · exact h
        · exact (hspec.1 h).elim }
  rw [Fintype.card_congr e]
  have hcompl : Fintype.card {b : Fin (r + 1) // b ∉ c.boundaries} =
      (Finset.univ \ c.boundaries).card := by
    rw [Fintype.card_subtype]
    congr 1; ext x; simp
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Composition.card_boundaries_eq_succ_length]
  omega

/-- The number of tail chains starting at `c : Composition r` is `(r - c.length)!`. -/
theorem card_compTailChain {r : ℕ} (c : Composition r) :
    Fintype.card (CompTailChain c) = (r - c.length).factorial := by
  classical
  induction hd : r - c.length generalizing c with
  | zero =>
    have huniq : Unique (CompTailChain c) :=
      { default := ⟨fun _ ↦ c, rfl, fun i ↦ (Fin.elim0 (hd ▸ i))⟩
        uniq := fun ch ↦ by
          ext k
          have hk0 : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by omega)
          rw [hk0, ch.head_eq] }
    rw [Fintype.card_unique, Nat.factorial_zero]
  | succ d ih =>
    have hlt : c.length < r := by omega
    rw [Fintype.card_congr (compTailChainEquiv hlt), Fintype.card_sigma]
    have hterm : ∀ c' : {c' : Composition r // CompCovers c c'},
        Fintype.card (CompTailChain c'.1) = d.factorial := fun c' ↦ by
      apply ih c'.1
      have := c'.2.2
      omega
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [card_compCovers c, hd, Nat.factorial_succ]

/-- A **maximal chain** of ordered partitions of `r` (`0 < r`):
$\lambda^{(1)} \succ \lambda^{(2)} \succ \dots \succ \lambda^{(r)}$, starting from the single-part
composition `(r)`. -/
abbrev CompMaximalChain (r : ℕ) (hr : 0 < r) := CompTailChain (Composition.single r hr)

/-- There are exactly `(r - 1)!` maximal chains $\lambda^{(1)} \succ \dots \succ \lambda^{(r)}$
of ordered partitions of `r` (`0 < r`). -/
theorem card_compMaximalChain {r : ℕ} (hr : 0 < r) :
    Fintype.card (CompMaximalChain r hr) = (r - 1).factorial := by
  rw [card_compTailChain, Composition.single_length]

/-- Every `CompTailChain c` type is nonempty. -/
instance instNonemptyCompTailChain {r : ℕ} (c : Composition r) : Nonempty (CompTailChain c) := by
  rw [← Fintype.card_pos_iff, card_compTailChain]
  exact Nat.factorial_pos _

private lemma list_take_add {α : Type*} (l : List α) (a b : ℕ) :
    l.take (a + b) = l.take a ++ (l.drop a).take b := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil => simp
    | cons x xs => simp [Nat.succ_add, ih]

/-- Split block `i` of `c : Composition r` into two positive blocks `j` and `c.blocksFun i - j`. -/
def splitBlock {r : ℕ} (c : Composition r) (i : Fin c.length) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i) : Composition r where
  blocks := c.blocks.take i.1 ++ [j, c.blocksFun i - j] ++ c.blocks.drop (i.1 + 1)
  blocks_pos := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | rfl | rfl) | hx
    · exact c.blocks_pos (List.mem_of_mem_take hx)
    · exact hj1
    · omega
    · exact c.blocks_pos (List.mem_of_mem_drop hx)
  blocks_sum := by
    have htake1 : (c.blocks.take (i.1 + 1)).sum = (c.blocks.take i.1).sum + c.blocksFun i := by
      have hs := c.sizeUpTo_succ' i
      simpa only [Composition.sizeUpTo] using hs
    have hfull : (c.blocks.take (i.1 + 1)).sum + (c.blocks.drop (i.1 + 1)).sum = r := by
      rw [← List.sum_append, List.take_append_drop, c.blocks_sum]
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [htake1] at hfull
    omega

@[simp, grind =] lemma splitBlock_length {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i) :
    (splitBlock c i j hj1 hj2).length = c.length + 1 := by
  change (c.blocks.take i.1 ++ [j, c.blocksFun i - j] ++ c.blocks.drop (i.1 + 1)).length =
    c.blocks.length + 1
  simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
    List.length_drop]
  have hi : i.1 < c.blocks.length := i.isLt
  omega

/-- Partial sums (`sizeUpTo`) of `splitBlock` on `k ≤ i.1`. -/
theorem splitBlock_sizeUpTo_le {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i) {k : ℕ} (hk : k ≤ i.1) :
    (splitBlock c i j hj1 hj2).sizeUpTo k = c.sizeUpTo k := by
  simp only [Composition.sizeUpTo, splitBlock]
  have hlen : k ≤ (c.blocks.take i.1).length := by
    rw [List.length_take, c.blocks_length]; omega
  rw [List.append_assoc, List.take_append_of_le_length hlen, List.take_take, Nat.min_eq_left hk]

/-- Partial sum (`sizeUpTo`) of `splitBlock` at `i.1 + 1`. -/
theorem splitBlock_sizeUpTo_succ {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i) :
    (splitBlock c i j hj1 hj2).sizeUpTo (i.1 + 1) = c.sizeUpTo i.1 + j := by
  simp only [Composition.sizeUpTo, splitBlock]
  have hlen : (c.blocks.take i.1).length = i.1 := by
    rw [List.length_take, c.blocks_length]; exact Nat.min_eq_left i.isLt.le
  rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), hlen,
    show i.1 + 1 - i.1 = 1 from by omega, List.sum_append,
    List.cons_append, show (1 : ℕ) = 0 + 1 from rfl, List.take_succ_cons, List.take_zero,
    List.sum_cons, List.sum_nil, add_zero]

/-- Partial sums (`sizeUpTo`) of `splitBlock` on `i.1 + 1 < k`. -/
theorem splitBlock_sizeUpTo_gt {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i) {k : ℕ} (hk : i.1 + 1 < k) :
    (splitBlock c i j hj1 hj2).sizeUpTo k = c.sizeUpTo (k - 1) := by
  have hk1_eq : k - 1 = (i.1 + 1) + (k - (i.1 + 2)) := by omega
  have hlen12 : (c.blocks.take i.1 ++ [j, c.blocksFun i - j]).length = i.1 + 2 := by
    rw [List.length_append, List.length_take, c.blocks_length]
    have := i.isLt
    simp only [List.length_cons, List.length_nil]
    omega
  have h1 : (splitBlock c i j hj1 hj2).sizeUpTo k =
      (c.blocks.take i.1 ++ [j, c.blocksFun i - j]).sum +
        ((c.blocks.drop (i.1 + 1)).take (k - (i.1 + 2))).sum := by
    simp only [Composition.sizeUpTo, splitBlock]
    rw [List.take_append, hlen12, List.take_of_length_le (by omega),
      show k - (i.1 + 2) = k - (i.1 + 2) from rfl, List.sum_append]
  have h2 : c.sizeUpTo (k - 1) =
      (c.blocks.take (i.1 + 1)).sum + ((c.blocks.drop (i.1 + 1)).take (k - (i.1 + 2))).sum := by
    simp only [Composition.sizeUpTo]
    nth_rw 1 [hk1_eq]
    rw [list_take_add, List.sum_append]
  have htake1 : (c.blocks.take (i.1 + 1)).sum = (c.blocks.take i.1).sum + c.blocksFun i := by
    have hs := c.sizeUpTo_succ' i
    simpa only [Composition.sizeUpTo] using hs
  rw [h1, h2, htake1, List.sum_append]
  simp only [List.sum_cons, List.sum_nil, add_zero]
  omega

private lemma splitBlock_getElem {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i)
    (k : Fin (splitBlock c i j hj1 hj2).length) :
    (splitBlock c i j hj1 hj2).blocksFun k =
      (c.blocks.take i.1 ++ ([j, c.blocksFun i - j] ++ c.blocks.drop (i.1 + 1)))[k.1]'(by
        rw [← List.append_assoc]; exact k.isLt) := by
  change (splitBlock c i j hj1 hj2).blocks[k.1]'k.isLt = _
  simp only [splitBlock, List.append_assoc]

/-- Block sizes of `splitBlock` before `i`. -/
theorem splitBlock_blocksFun_lt {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i)
    {k : Fin (splitBlock c i j hj1 hj2).length} (hk : k.1 < i.1) :
    (splitBlock c i j hj1 hj2).blocksFun k = c.blocksFun ⟨k.1, hk.trans i.isLt⟩ := by
  have hk_lt : k.1 < (c.blocks.take i.1).length := by
    rw [List.length_take, c.blocks_length]; omega
  rw [splitBlock_getElem, List.getElem_append_left hk_lt, List.getElem_take]
  rfl

/-- Block size of `splitBlock` at `i`. -/
theorem splitBlock_blocksFun_eq {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i)
    {k : Fin (splitBlock c i j hj1 hj2).length} (hk : k.1 = i.1) :
    (splitBlock c i j hj1 hj2).blocksFun k = j := by
  have hlen : (c.blocks.take i.1).length = i.1 := by
    rw [List.length_take, c.blocks_length]; exact Nat.min_eq_left i.isLt.le
  rw [splitBlock_getElem, List.getElem_append_right (by omega)]
  simp [hlen, hk]

/-- Block size of `splitBlock` at `i + 1`. -/
theorem splitBlock_blocksFun_succ {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i)
    {k : Fin (splitBlock c i j hj1 hj2).length} (hk : k.1 = i.1 + 1) :
    (splitBlock c i j hj1 hj2).blocksFun k = c.blocksFun i - j := by
  have hlen : (c.blocks.take i.1).length = i.1 := by
    rw [List.length_take, c.blocks_length]; exact Nat.min_eq_left i.isLt.le
  rw [splitBlock_getElem, List.getElem_append_right (by omega)]
  simp [hlen, hk]

/-- Block sizes of `splitBlock` after `i + 1`. -/
theorem splitBlock_blocksFun_gt {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i)
    {k : Fin (splitBlock c i j hj1 hj2).length} (hk : i.1 + 1 < k.1) :
    (splitBlock c i j hj1 hj2).blocksFun k =
      c.blocksFun ⟨k.1 - 1, by
        have hk_lt : k.1 < c.length + 1 := (splitBlock_length c i j hj1 hj2) ▸ k.isLt
        omega⟩ := by
  have hk_isLt : k.1 < c.length + 1 := (splitBlock_length c i j hj1 hj2) ▸ k.isLt
  have hlen12 : (c.blocks.take i.1 ++ [j, c.blocksFun i - j]).length = i.1 + 2 := by
    rw [List.length_append, List.length_take, c.blocks_length]
    have := i.isLt
    simp only [List.length_cons, List.length_nil]
    omega
  have hvalid :
      k.1 < ((c.blocks.take i.1 ++ [j, c.blocksFun i - j]) ++ c.blocks.drop (i.1 + 1)).length :=
    k.isLt
  have hL : (splitBlock c i j hj1 hj2).blocksFun k =
      ((c.blocks.take i.1 ++ [j, c.blocksFun i - j]) ++ c.blocks.drop (i.1 + 1))[k.1]'hvalid := rfl
  rw [hL, List.getElem_append_right (by omega)]
  simp only [hlen12, List.getElem_drop]
  have hi_eq : i.1 + 1 + (k.1 - (i.1 + 2)) = k.1 - 1 := by omega
  simp only [hi_eq]
  rfl

/-- Inserting `j ∈ [1, c.blocksFun i)` inside block `i` produces a point strictly outside
`c.boundaries`. -/
theorem add_sizeUpTo_notMem_boundaries {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i)
    (hbound : c.sizeUpTo i.1 + j < r + 1) :
    (⟨c.sizeUpTo i.1 + j, hbound⟩ : Fin (r + 1)) ∉ c.boundaries := by
  intro hmem
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding] at hmem
  rcases hmem with ⟨k, hk⟩
  have hval : c.sizeUpTo k.1 = c.sizeUpTo i.1 + j := Fin.ext_iff.mp hk
  rcases lt_trichotomy k.1 i.1 with hlt | heq | hgt
  · have h1 : c.sizeUpTo k.1 ≤ c.sizeUpTo i.1 := c.monotone_sizeUpTo hlt.le
    omega
  · rw [heq] at hval; omega
  · have h1 : c.sizeUpTo (i.1 + 1) ≤ c.sizeUpTo k.1 := c.monotone_sizeUpTo hgt
    rw [c.sizeUpTo_succ' i] at h1
    omega

/-- `splitBlock c i j` equals `insertBoundary c ⟨c.sizeUpTo i + j, _⟩`. -/
theorem splitBlock_eq_insertBoundary {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i)
    (hbound : c.sizeUpTo i.1 + j < r + 1) :
    splitBlock c i j hj1 hj2 = insertBoundary c ⟨c.sizeUpTo i.1 + j, hbound⟩ := by
  apply composition_eq_of_boundaries_eq
  rw [insertBoundary_boundaries]
  have hi_lt := i.isLt
  ext b
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Finset.mem_insert]
  constructor
  · rintro ⟨k, rfl⟩
    have hlt : k.1 < c.length + 2 :=
      (congrArg (· + 1) (splitBlock_length c i j hj1 hj2)) ▸ k.isLt
    rcases lt_trichotomy k.1 (i.1 + 1) with h1 | h1 | h1
    · right
      refine ⟨⟨k.1, by omega⟩, Fin.ext ?_⟩
      exact (splitBlock_sizeUpTo_le c i j hj1 hj2 (Nat.lt_succ_iff.mp h1)).symm
    · left
      exact Fin.ext (by
        change (splitBlock c i j hj1 hj2).sizeUpTo k.1 = c.sizeUpTo i.1 + j
        rw [h1, splitBlock_sizeUpTo_succ])
    · right
      refine ⟨⟨k.1 - 1, by omega⟩, Fin.ext ?_⟩
      exact (splitBlock_sizeUpTo_gt c i j hj1 hj2 h1).symm
  · rintro (rfl | ⟨k, rfl⟩)
    · refine ⟨⟨i.1 + 1, by rw [splitBlock_length]; omega⟩, Fin.ext ?_⟩
      exact splitBlock_sizeUpTo_succ c i j hj1 hj2
    · have hk_lt : k.1 < c.length + 1 := k.isLt
      by_cases hk : k.1 ≤ i.1
      · refine ⟨⟨k.1, (splitBlock_length c i j hj1 hj2).symm ▸ (by omega)⟩, Fin.ext ?_⟩
        exact splitBlock_sizeUpTo_le c i j hj1 hj2 hk
      · refine ⟨⟨k.1 + 1, (splitBlock_length c i j hj1 hj2).symm ▸ (by omega)⟩, Fin.ext ?_⟩
        have hkgt : i.1 + 1 < k.1 + 1 := by omega
        exact splitBlock_sizeUpTo_gt c i j hj1 hj2 hkgt

/-- Splitting block `i` produces a covering refinement `CompCovers c (splitBlock c i j hj1 hj2)`. -/
theorem compCovers_splitBlock {r : ℕ} (c : Composition r) (i : Fin c.length)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < c.blocksFun i) :
    CompCovers c (splitBlock c i j hj1 hj2) := by
  have hle : c.sizeUpTo i.1 + j < r + 1 := by
    have := c.sizeUpTo_succ' i
    have := c.sizeUpTo_le (i.1 + 1)
    omega
  rw [splitBlock_eq_insertBoundary c i j hj1 hj2 hle]
  exact compCovers_insertBoundary c (add_sizeUpTo_notMem_boundaries c i j hj1 hj2 hle)

/-- Covering refinements of `c : Composition r` are in canonical bijection with pairs `(i, j)`
where `i` is a block of size at least `2` and `1 ≤ j < c.blocksFun i`. -/
noncomputable def compCoversSigmaEquiv {r : ℕ} (c : Composition r) :
    {c' : Composition r // CompCovers c c'} ≃
      Σ i : {i : Fin c.length // 2 ≤ c.blocksFun i},
        {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i.1} := by
  classical
  let bOf (p : {c' : Composition r // CompCovers c c'}) : Fin (r + 1) :=
    ((compCovers_iff_exists_insertBoundary c p.1).mp p.2).choose
  have hbOf_not : ∀ p, bOf p ∉ c.boundaries :=
    fun p ↦ ((compCovers_iff_exists_insertBoundary c p.1).mp p.2).choose_spec.1
  have hbOf_eq : ∀ p, p.1 = insertBoundary c (bOf p) :=
    fun p ↦ ((compCovers_iff_exists_insertBoundary c p.1).mp p.2).choose_spec.2
  have hbOf_pos : ∀ p, 0 < (bOf p).1 := fun p ↦ by
    by_contra h0
    have hb0 : bOf p = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact hbOf_not p (hb0 ▸ c.toCompositionAsSet.zero_mem)
  have hbOf_lt : ∀ p, (bOf p).1 < r := fun p ↦ by
    have hlt1 := (bOf p).isLt
    by_contra hge
    have hbr : bOf p = Fin.last r := Fin.ext (by simp; omega)
    exact hbOf_not p (hbr ▸ c.toCompositionAsSet.getLast_mem)
  let toFun : {c' : Composition r // CompCovers c c'} →
      Σ i : {i : Fin c.length // 2 ≤ c.blocksFun i},
        {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i.1} := fun p ↦
    let bFin : Fin r := ⟨(bOf p).1, hbOf_lt p⟩
    let i := c.index bFin
    have hle : c.sizeUpTo i.1 ≤ (bOf p).1 := c.sizeUpTo_index_le bFin
    have hlt_succ : (bOf p).1 < c.sizeUpTo (i.1 + 1) := c.lt_sizeUpTo_index_succ bFin
    have hne_sz : (bOf p).1 ≠ c.sizeUpTo i.1 := by
      intro heq
      apply hbOf_not p
      simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      exact ⟨i.castSucc, Fin.ext heq.symm⟩
    have hj1 : 1 ≤ (bOf p).1 - c.sizeUpTo i.1 := by omega
    have hj2 : (bOf p).1 - c.sizeUpTo i.1 < c.blocksFun i := by
      have hsucc := c.sizeUpTo_succ' i
      omega
    ⟨⟨i, by omega⟩, ⟨(bOf p).1 - c.sizeUpTo i.1, hj1, hj2⟩⟩
  let invFun : (Σ i : {i : Fin c.length // 2 ≤ c.blocksFun i},
      {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i.1}) →
      {c' : Composition r // CompCovers c c'} := fun q ↦
    ⟨splitBlock c q.1.1 q.2.1 q.2.2.1 q.2.2.2,
      compCovers_splitBlock c q.1.1 q.2.1 q.2.2.1 q.2.2.2⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    dsimp only [toFun, invFun]
    set i := c.index ⟨(bOf p).1, hbOf_lt p⟩
    have hle : c.sizeUpTo i.1 ≤ (bOf p).1 := c.sizeUpTo_index_le ⟨(bOf p).1, hbOf_lt p⟩
    have hlt_r1 : c.sizeUpTo i.1 + ((bOf p).1 - c.sizeUpTo i.1) < r + 1 := by
      have := (bOf p).isLt; omega
    rw [splitBlock_eq_insertBoundary c i _ _ _ hlt_r1]
    have hb_eq : (⟨c.sizeUpTo i.1 + ((bOf p).1 - c.sizeUpTo i.1), hlt_r1⟩ : Fin (r + 1)) =
        bOf p :=
      Fin.ext (by dsimp only; omega)
    rw [hb_eq]
    exact (hbOf_eq p).symm
  · rintro ⟨⟨i, hi⟩, ⟨j, hj1, hj2⟩⟩
    dsimp only [toFun, invFun]
    have hj2' : j < c.blocksFun i := hj2
    have hsucc := c.sizeUpTo_succ' i
    have hle_r := c.sizeUpTo_le (i.1 + 1)
    have hle : c.sizeUpTo i.1 + j < r + 1 := by omega
    let p : {c' : Composition r // CompCovers c c'} :=
      ⟨splitBlock c i j hj1 hj2', compCovers_splitBlock c i j hj1 hj2'⟩
    have hbd_eq : insert (bOf p) c.boundaries =
        insert (⟨c.sizeUpTo i.1 + j, hle⟩ : Fin (r + 1)) c.boundaries := by
      have h1 := congr_arg Composition.boundaries (hbOf_eq p)
      have h2 := congr_arg Composition.boundaries
        (splitBlock_eq_insertBoundary c i j hj1 hj2' hle)
      rw [insertBoundary_boundaries] at h1 h2
      exact h1.symm.trans h2
    have hb_eq : bOf p = ⟨c.sizeUpTo i.1 + j, hle⟩ := by
      have hmem : bOf p ∈ insert (⟨c.sizeUpTo i.1 + j, hle⟩ : Fin (r + 1)) c.boundaries := by
        rw [← hbd_eq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with h | h
      · exact h
      · exact (hbOf_not p h).elim
    have hidx : c.index ⟨(bOf p).1, hbOf_lt p⟩ = i := by
      symm
      rw [← Composition.mem_range_embedding_iff', Composition.mem_range_embedding_iff]
      change c.sizeUpTo i.1 ≤ (bOf p).1 ∧ (bOf p).1 < c.sizeUpTo (i.1 + 1)
      have hval : (bOf p).1 = c.sizeUpTo i.1 + j := congr_arg Fin.val hb_eq
      rw [hval]
      omega
    have hsig_ext : ∀ {a₁ a₂ : {i : Fin c.length // 2 ≤ c.blocksFun i}}
        {b₁ : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun a₁.1}}
        {b₂ : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun a₂.1}},
        a₁ = a₂ → b₁.1 = b₂.1 → (⟨a₁, b₁⟩ : Σ i : {i : Fin c.length // 2 ≤ c.blocksFun i},
          {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i.1}) = ⟨a₂, b₂⟩ := by
      rintro a₁ _ b₁ b₂ rfl hb; congr 1; exact Subtype.ext hb
    refine hsig_ext (Subtype.ext hidx) ?_
    dsimp only
    have hidx_val : (c.index ⟨(bOf p).1, hbOf_lt p⟩ : ℕ) = i.1 := congr_arg Fin.val hidx
    have hval : (bOf p).1 = c.sizeUpTo i.1 + j := congr_arg Fin.val hb_eq
    rw [hidx_val, hval]
    omega

end OrderedPartitions

/-! ### Collectable patterns, block partitions, and `P(λ, τ)` -/

section CollectablePatterns

/-- The collectable $r$-pattern $P(\lambda, \tau)$ associated to an ordered partition
`c : Composition r` (`0 < r`) and a normalized sign vector
`τ : {τ : Fin c.length → Bool // τ ⟨0, _⟩ = true}`: the $i$-th block has length `2 * λ_i`,
consisting of `λ_i` copies of `A` followed by `λ_i` copies of `B` if `τ i = true`, and
`λ_i` copies of `B` followed by `λ_i` copies of `A` if `τ i = false`. -/
def patternOfCompSign {r : ℕ} (hr : 0 < r) (c : Composition r)
    (τ : {τ : Fin c.length → Bool // τ ⟨0, c.length_pos_iff.mpr hr⟩ = true}) :
    Pattern r := by
  let blockOf (k : Fin (2 * r)) : Fin c.length := c.index ⟨k.1 / 2, by omega⟩
  let firstHalf (k : Fin (2 * r)) : Bool :=
    decide (k.1 < 2 * c.sizeUpTo (blockOf k) + c.blocksFun (blockOf k))
  let letterFn (k : Fin (2 * r)) : Bool :=
    if firstHalf k then τ.1 (blockOf k) else !(τ.1 (blockOf k))
  refine ⟨letterFn, ?_, ?_⟩
  · intro hr2
    have hidx0 : blockOf ⟨0, hr2⟩ = ⟨0, c.length_pos_iff.mpr hr⟩ := by
      ext
      have hle := c.sizeUpTo_index_le ⟨0 / 2, by omega⟩
      have hpos : ∀ m, 0 < m → 0 < c.sizeUpTo m := by
        intro m hm
        have h1 : 1 ≤ c.sizeUpTo 1 := by
          have hs1 := c.sizeUpTo_succ (c.length_pos_iff.mpr hr)
          have h01 := c.one_le_blocks' (c.length_pos_iff.mpr hr)
          rw [Composition.sizeUpTo_zero, zero_add] at hs1
          omega
        exact lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one h1) (c.monotone_sizeUpTo hm)
      by_contra hne
      have hgt := hpos (c.index ⟨0 / 2, by omega⟩) (Nat.pos_of_ne_zero hne)
      have h0 : ((⟨0 / 2, by omega⟩ : Fin r) : ℕ) = 0 := rfl
      rw [h0] at hle
      omega
    have hfh0 : firstHalf ⟨0, hr2⟩ = true := by
      simp only [firstHalf, hidx0, Composition.sizeUpTo_zero, mul_zero, zero_add, decide_eq_true_eq]
      exact c.blocks_pos' 0 (c.length_pos_iff.mpr hr)
    simp only [letterFn, hfh0, ↓reduceIte, hidx0]
    exact τ.2
  · have hsum_blocks :
        (Finset.univ.filter (fun k : Fin (2 * r) ↦ letterFn k = true)).card =
        ∑ i : Fin c.length,
          ((Finset.univ.filter (fun k : Fin (2 * r) ↦ blockOf k = i)).filter
            (fun k ↦ letterFn k = true)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hk ↦ ⟨blockOf k, rfl, hk⟩, fun ⟨_, _, hk⟩ ↦ hk⟩
      · intro i₁ _ i₂ _ hne
        refine Finset.disjoint_left.mpr fun k h1 h2 ↦ ?_
        have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        exact hne (e1.symm.trans e2)
    rw [hsum_blocks]
    have hblock_card : ∀ i : Fin c.length,
        ((Finset.univ.filter (fun k : Fin (2 * r) ↦ blockOf k = i)).filter
          (fun k ↦ letterFn k = true)).card = c.blocksFun i := by
      intro i
      have hmem_block : ∀ k : Fin (2 * r), blockOf k = i ↔
          2 * c.sizeUpTo i ≤ k.1 ∧ k.1 < 2 * c.sizeUpTo i + 2 * c.blocksFun i := by
        intro k
        have hsucc : c.sizeUpTo (i.1 + 1) = c.sizeUpTo i + c.blocksFun i := c.sizeUpTo_succ' i
        constructor
        · intro hi
          have h1 := c.sizeUpTo_index_le ⟨k.1 / 2, by omega⟩
          have h2 := c.lt_sizeUpTo_index_succ ⟨k.1 / 2, by omega⟩
          change c.sizeUpTo (blockOf k) ≤ k.1 / 2 at h1
          change k.1 / 2 < c.sizeUpTo ((blockOf k).1 + 1) at h2
          rw [hi] at h1 h2
          rw [hsucc] at h2
          omega
        · rintro ⟨h1, h2⟩
          have hk1 : c.sizeUpTo i ≤ k.1 / 2 := by omega
          have hk2 : k.1 / 2 < c.sizeUpTo (i.1 + 1) := by rw [hsucc]; omega
          have hmem : (⟨k.1 / 2, by omega⟩ : Fin r) ∈ Set.range (c.embedding i) := by
            rw [Composition.mem_range_embedding_iff]
            exact ⟨hk1, hk2⟩
          exact ((c.mem_range_embedding_iff').mp hmem).symm
      have hsi_le : c.sizeUpTo i + c.blocksFun i ≤ r := by
        rw [← c.sizeUpTo_succ' i]; exact c.sizeUpTo_le _
      cases hτi : τ.1 i
      · let emb : Fin (c.blocksFun i) ↪ Fin (2 * r) :=
          ⟨fun t ↦ ⟨2 * c.sizeUpTo i + c.blocksFun i + t.1, by omega⟩,
            fun a b h ↦ Fin.ext (by
              have := congr_arg Fin.val h; dsimp only at this; omega)⟩
        have hemb_val : ∀ t, (emb t).1 = 2 * c.sizeUpTo i + c.blocksFun i + t.1 := fun _ ↦ rfl
        have himg : (Finset.univ.map emb) =
            (Finset.univ.filter (fun k : Fin (2 * r) ↦ blockOf k = i)).filter
              (fun k ↦ letterFn k = true) := by
          ext k
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨t, rfl⟩
            have hbk : blockOf (emb t) = i :=
              (hmem_block (emb t)).mpr ⟨by rw [hemb_val]; omega, by rw [hemb_val]; omega⟩
            refine ⟨hbk, ?_⟩
            have hnot : ¬ ((emb t).1 < 2 * c.sizeUpTo i + c.blocksFun i) := by
              rw [hemb_val]; omega
            change (if decide ((emb t).1 < 2 * c.sizeUpTo (blockOf (emb t)) +
                c.blocksFun (blockOf (emb t))) = true
              then τ.1 (blockOf (emb t)) else !(τ.1 (blockOf (emb t)))) = true
            rw [hbk, decide_eq_false hnot, hτi]
            rfl
          · rintro ⟨hbk, hlet⟩
            have hrange := (hmem_block k).mp hbk
            have hge : 2 * c.sizeUpTo i + c.blocksFun i ≤ k.1 := by
              by_contra hlt
              push Not at hlt
              change (if decide (k.1 < 2 * c.sizeUpTo (blockOf k) +
                  c.blocksFun (blockOf k)) = true
                then τ.1 (blockOf k) else !(τ.1 (blockOf k))) = true at hlet
              rw [hbk, decide_eq_true hlt, hτi] at hlet
              exact Bool.noConfusion hlet
            exact ⟨⟨k.1 - (2 * c.sizeUpTo i + c.blocksFun i), by omega⟩,
              Fin.ext (by rw [hemb_val]; dsimp only; omega)⟩
        rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      · let emb : Fin (c.blocksFun i) ↪ Fin (2 * r) :=
          ⟨fun t ↦ ⟨2 * c.sizeUpTo i + t.1, by omega⟩,
            fun a b h ↦ Fin.ext (by
              have := congr_arg Fin.val h; dsimp only at this; omega)⟩
        have hemb_val : ∀ t, (emb t).1 = 2 * c.sizeUpTo i + t.1 := fun _ ↦ rfl
        have himg : (Finset.univ.map emb) =
            (Finset.univ.filter (fun k : Fin (2 * r) ↦ blockOf k = i)).filter
              (fun k ↦ letterFn k = true) := by
          ext k
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨t, rfl⟩
            have hbk : blockOf (emb t) = i :=
              (hmem_block (emb t)).mpr ⟨by rw [hemb_val]; omega, by rw [hemb_val]; omega⟩
            refine ⟨hbk, ?_⟩
            have hlt : (emb t).1 < 2 * c.sizeUpTo i + c.blocksFun i := by
              rw [hemb_val]; omega
            change (if decide ((emb t).1 < 2 * c.sizeUpTo (blockOf (emb t)) +
                c.blocksFun (blockOf (emb t))) = true
              then τ.1 (blockOf (emb t)) else !(τ.1 (blockOf (emb t)))) = true
            rw [hbk, decide_eq_true hlt, hτi]
            rfl
          · rintro ⟨hbk, hlet⟩
            have hrange := (hmem_block k).mp hbk
            have hlt : k.1 < 2 * c.sizeUpTo i + c.blocksFun i := by
              by_contra hge
              change (if decide (k.1 < 2 * c.sizeUpTo (blockOf k) +
                  c.blocksFun (blockOf k)) = true
                then τ.1 (blockOf k) else !(τ.1 (blockOf k))) = true at hlet
              rw [hbk, decide_eq_false hge, hτi] at hlet
              exact Bool.noConfusion hlet
            exact ⟨⟨k.1 - 2 * c.sizeUpTo i, by omega⟩,
              Fin.ext (by rw [hemb_val]; dsimp only; omega)⟩
        rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp_rw [hblock_card]
    exact c.sum_blocksFun

/-- Evaluation of `patternOfCompSign` on the first half of block `i`: positions
`2 * c.sizeUpTo i + t` with `t < c.blocksFun i` carry `τ.1 i`. -/
theorem patternOfCompSign_firstHalf {r : ℕ} (hr : 0 < r) (c : Composition r)
    (τ : {τ : Fin c.length → Bool // τ ⟨0, c.length_pos_iff.mpr hr⟩ = true})
    (i : Fin c.length) (t : ℕ) (ht : t < c.blocksFun i)
    (hbound : 2 * c.sizeUpTo i + t < 2 * r) :
    (patternOfCompSign hr c τ).letter ⟨2 * c.sizeUpTo i + t, hbound⟩ = τ.1 i := by
  have hsucc : c.sizeUpTo (i.1 + 1) = c.sizeUpTo i + c.blocksFun i := c.sizeUpTo_succ' i
  have hmem : (⟨(2 * c.sizeUpTo i + t) / 2, by omega⟩ : Fin r) ∈ Set.range (c.embedding i) := by
    rw [Composition.mem_range_embedding_iff]
    change c.sizeUpTo i ≤ (2 * c.sizeUpTo i + t) / 2 ∧
      (2 * c.sizeUpTo i + t) / 2 < c.sizeUpTo (i.1 + 1)
    rw [hsucc]; omega
  have hidx : c.index ⟨(2 * c.sizeUpTo i + t) / 2, by omega⟩ = i :=
    ((c.mem_range_embedding_iff').mp hmem).symm
  have hlt : 2 * c.sizeUpTo i + t < 2 * c.sizeUpTo i + c.blocksFun i := by omega
  change (if decide (2 * c.sizeUpTo i + t <
      2 * c.sizeUpTo (c.index ⟨(2 * c.sizeUpTo i + t) / 2, by omega⟩) +
      c.blocksFun (c.index ⟨(2 * c.sizeUpTo i + t) / 2, by omega⟩)) = true
    then τ.1 (c.index ⟨(2 * c.sizeUpTo i + t) / 2, by omega⟩)
    else !(τ.1 (c.index ⟨(2 * c.sizeUpTo i + t) / 2, by omega⟩))) = τ.1 i
  rw [hidx, decide_eq_true hlt]
  rfl

/-- Evaluation of `patternOfCompSign` on the second half of block `i`: positions
`2 * c.sizeUpTo i + c.blocksFun i + t` with `t < c.blocksFun i` carry `!(τ.1 i)`. -/
theorem patternOfCompSign_secondHalf {r : ℕ} (hr : 0 < r) (c : Composition r)
    (τ : {τ : Fin c.length → Bool // τ ⟨0, c.length_pos_iff.mpr hr⟩ = true})
    (i : Fin c.length) (t : ℕ) (ht : t < c.blocksFun i)
    (hbound : 2 * c.sizeUpTo i + c.blocksFun i + t < 2 * r) :
    (patternOfCompSign hr c τ).letter ⟨2 * c.sizeUpTo i + c.blocksFun i + t, hbound⟩ =
      !(τ.1 i) := by
  have hsucc : c.sizeUpTo (i.1 + 1) = c.sizeUpTo i + c.blocksFun i := c.sizeUpTo_succ' i
  have hmem : (⟨(2 * c.sizeUpTo i + c.blocksFun i + t) / 2, by omega⟩ : Fin r) ∈
      Set.range (c.embedding i) := by
    rw [Composition.mem_range_embedding_iff]
    change c.sizeUpTo i ≤ (2 * c.sizeUpTo i + c.blocksFun i + t) / 2 ∧
      (2 * c.sizeUpTo i + c.blocksFun i + t) / 2 < c.sizeUpTo (i.1 + 1)
    rw [hsucc]; omega
  have hidx : c.index ⟨(2 * c.sizeUpTo i + c.blocksFun i + t) / 2, by omega⟩ = i :=
    ((c.mem_range_embedding_iff').mp hmem).symm
  have hnot : ¬ (2 * c.sizeUpTo i + c.blocksFun i + t < 2 * c.sizeUpTo i + c.blocksFun i) := by
    omega
  change (if decide (2 * c.sizeUpTo i + c.blocksFun i + t <
      2 * c.sizeUpTo (c.index ⟨(2 * c.sizeUpTo i + c.blocksFun i + t) / 2, by omega⟩) +
      c.blocksFun (c.index ⟨(2 * c.sizeUpTo i + c.blocksFun i + t) / 2, by omega⟩)) = true
    then τ.1 (c.index ⟨(2 * c.sizeUpTo i + c.blocksFun i + t) / 2, by omega⟩)
    else !(τ.1 (c.index ⟨(2 * c.sizeUpTo i + c.blocksFun i + t) / 2, by omega⟩))) = !(τ.1 i)
  rw [hidx, decide_eq_false hnot]
  rfl

/-- **Uniqueness of block decomposition**: `patternOfCompSign` is jointly injective in the
composition `c` and the normalized sign vector `τ`. -/
theorem patternOfCompSign_injective {r : ℕ} (hr : 0 < r)
    {c₁ c₂ : Composition r}
    {τ₁ : {τ : Fin c₁.length → Bool // τ ⟨0, c₁.length_pos_iff.mpr hr⟩ = true}}
    {τ₂ : {τ : Fin c₂.length → Bool // τ ⟨0, c₂.length_pos_iff.mpr hr⟩ = true}}
    (heq : patternOfCompSign hr c₁ τ₁ = patternOfCompSign hr c₂ τ₂) :
    c₁ = c₂ ∧ HEq τ₁ τ₂ := by
  have hstep : ∀ i : ℕ, (hi1 : i < c₁.length) → (hi2 : i < c₂.length) →
      c₁.sizeUpTo i = c₂.sizeUpTo i →
      c₁.blocksFun ⟨i, hi1⟩ = c₂.blocksFun ⟨i, hi2⟩ ∧
      τ₁.1 ⟨i, hi1⟩ = τ₂.1 ⟨i, hi2⟩ := by
    intro i hi1 hi2 hs
    set s := c₁.sizeUpTo i
    set a := c₁.blocksFun ⟨i, hi1⟩
    set b := c₂.blocksFun ⟨i, hi2⟩
    have ha_pos : 0 < a := c₁.one_le_blocksFun ⟨i, hi1⟩
    have hb_pos : 0 < b := c₂.one_le_blocksFun ⟨i, hi2⟩
    have ha_le : s + a ≤ r := by
      have := c₁.sizeUpTo_succ' ⟨i, hi1⟩; rw [← this]; exact c₁.sizeUpTo_le _
    have hb_le : s + b ≤ r := by
      have := c₂.sizeUpTo_succ' ⟨i, hi2⟩; rw [← hs] at this; rw [← this]; exact c₂.sizeUpTo_le _
    have hs1 : c₁.sizeUpTo (⟨i, hi1⟩ : Fin c₁.length) = s := rfl
    have hs2 : c₂.sizeUpTo (⟨i, hi2⟩ : Fin c₂.length) = s := hs.symm
    have hsign : τ₁.1 ⟨i, hi1⟩ = τ₂.1 ⟨i, hi2⟩ := by
      have h1 := patternOfCompSign_firstHalf hr c₁ τ₁ ⟨i, hi1⟩ 0 ha_pos (by rw [hs1]; omega)
      have h2 := patternOfCompSign_firstHalf hr c₂ τ₂ ⟨i, hi2⟩ 0 hb_pos (by rw [hs2]; omega)
      have hval := congr_arg (fun P : Pattern r ↦ P.letter ⟨2 * s, by omega⟩) heq
      have h1' : (patternOfCompSign hr c₁ τ₁).letter ⟨2 * s, by omega⟩ = τ₁.1 ⟨i, hi1⟩ := by
        simpa only [hs1, add_zero] using h1
      have h2' : (patternOfCompSign hr c₂ τ₂).letter ⟨2 * s, by omega⟩ = τ₂.1 ⟨i, hi2⟩ := by
        simpa only [hs2, add_zero] using h2
      rw [← h1', ← h2', hval]
    have hab : a = b := by
      rcases lt_trichotomy a b with hlt | heq_ab | hgt
      · exfalso
        have h1 := patternOfCompSign_secondHalf hr c₁ τ₁ ⟨i, hi1⟩ 0 ha_pos (by rw [hs1]; omega)
        have h2 := patternOfCompSign_firstHalf hr c₂ τ₂ ⟨i, hi2⟩ a hlt (by rw [hs2]; omega)
        have hval := congr_arg (fun P : Pattern r ↦ P.letter ⟨2 * s + a, by omega⟩) heq
        have h1' : (patternOfCompSign hr c₁ τ₁).letter ⟨2 * s + a, by omega⟩ =
            !(τ₁.1 ⟨i, hi1⟩) := by simpa only [hs1, add_zero] using h1
        have h2' : (patternOfCompSign hr c₂ τ₂).letter ⟨2 * s + a, by omega⟩ =
            τ₂.1 ⟨i, hi2⟩ := by simpa only [hs2] using h2
        rw [h1', h2', hsign] at hval
        cases h : τ₂.1 ⟨i, hi2⟩ <;> simp [h] at hval
      · exact heq_ab
      · exfalso
        have h1 := patternOfCompSign_firstHalf hr c₁ τ₁ ⟨i, hi1⟩ b hgt (by rw [hs1]; omega)
        have h2 := patternOfCompSign_secondHalf hr c₂ τ₂ ⟨i, hi2⟩ 0 hb_pos (by rw [hs2]; omega)
        have hval := congr_arg (fun P : Pattern r ↦ P.letter ⟨2 * s + b, by omega⟩) heq
        have h1' : (patternOfCompSign hr c₁ τ₁).letter ⟨2 * s + b, by omega⟩ =
            τ₁.1 ⟨i, hi1⟩ := by simpa only [hs1] using h1
        have h2' : (patternOfCompSign hr c₂ τ₂).letter ⟨2 * s + b, by omega⟩ =
            !(τ₂.1 ⟨i, hi2⟩) := by simpa only [hs2, add_zero] using h2
        rw [h1', h2', hsign] at hval
        cases h : τ₂.1 ⟨i, hi2⟩ <;> simp [h] at hval
    exact ⟨hab, hsign⟩
  have hprefix : ∀ k : ℕ, k ≤ min c₁.length c₂.length →
      c₁.sizeUpTo k = c₂.sizeUpTo k ∧
      ∀ (i : ℕ) (hi1 : i < c₁.length) (hi2 : i < c₂.length), i < k →
        c₁.blocksFun ⟨i, hi1⟩ = c₂.blocksFun ⟨i, hi2⟩ ∧ τ₁.1 ⟨i, hi1⟩ = τ₂.1 ⟨i, hi2⟩ := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨by simp, fun _ _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨hsz, hall⟩ := ih (by omega)
      have hk1 : k < c₁.length := by omega
      have hk2 : k < c₂.length := by omega
      obtain ⟨hblk, htau⟩ := hstep k hk1 hk2 hsz
      refine ⟨?_, ?_⟩
      · rw [c₁.sizeUpTo_succ' ⟨k, hk1⟩, c₂.sizeUpTo_succ' ⟨k, hk2⟩, hsz, hblk]
      · intro i hi1 hi2 hik
        rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
        · exact hall i hi1 hi2 hlt
        · exact ⟨hblk, htau⟩
  have hlen : c₁.length = c₂.length := by
    rcases lt_trichotomy c₁.length c₂.length with hlt | heq_len | hgt
    · exfalso
      have hsz := (hprefix c₁.length (by omega)).1
      rw [c₁.sizeUpTo_length] at hsz
      have hlt_r : c₂.sizeUpTo c₁.length < r := by
        calc c₂.sizeUpTo c₁.length
            < c₂.sizeUpTo (c₁.length + 1) := c₂.sizeUpTo_strict_mono hlt
          _ ≤ r := c₂.sizeUpTo_le _
      omega
    · exact heq_len
    · exfalso
      have hsz := (hprefix c₂.length (by omega)).1
      rw [c₂.sizeUpTo_length] at hsz
      have hlt_r : c₁.sizeUpTo c₂.length < r := by
        calc c₁.sizeUpTo c₂.length
            < c₁.sizeUpTo (c₂.length + 1) := c₁.sizeUpTo_strict_mono hgt
          _ ≤ r := c₁.sizeUpTo_le _
      omega
  have hall := (hprefix c₁.length (by omega)).2
  have hc : c₁ = c₂ := by
    apply Composition.ext
    refine List.ext_getElem (by rw [c₁.blocks_length, c₂.blocks_length, hlen]) ?_
    intro i hi1 hi2
    have h1 : i < c₁.length := by rwa [← c₁.blocks_length]
    have h2 : i < c₂.length := by rwa [← c₂.blocks_length]
    exact (hall i h1 h2 h1).1
  subst hc
  refine ⟨rfl, heq_of_eq ?_⟩
  apply Subtype.ext
  funext i
  exact (hall i.1 i.isLt i.isLt i.isLt).2

/-- The set $\mathcal{P}(\lambda)$ of collectable $r$-patterns whose block partition corresponds
to the ordered partition `c : Composition r` (`0 < r`). -/
def patternClass {r : ℕ} (hr : 0 < r) (c : Composition r) : Finset (Pattern r) :=
  Finset.univ.image (patternOfCompSign hr c)

/-- Definitional characterization of `patternClass`. -/
theorem patternClass_def {r : ℕ} (hr : 0 < r) (c : Composition r) :
    patternClass hr c = Finset.univ.image (patternOfCompSign hr c) := rfl

@[simp, grind =] lemma mem_patternClass {r : ℕ} (hr : 0 < r) (c : Composition r) (P : Pattern r) :
    P ∈ patternClass hr c ↔
      ∃ τ : {τ : Fin c.length → Bool // τ ⟨0, c.length_pos_iff.mpr hr⟩ = true},
        patternOfCompSign hr c τ = P := by
  simp [patternClass]

/-- An $r$-pattern `P` (`0 < r`) is **collectable** if it admits a block partition, i.e.,
`P ∈ patternClass hr c` for some ordered partition `c : Composition r`. -/
def IsCollectable {r : ℕ} (hr : 0 < r) (P : Pattern r) : Prop :=
  ∃ c : Composition r, P ∈ patternClass hr c

/-- Definitional characterization of `IsCollectable`. -/
theorem isCollectable_def {r : ℕ} (hr : 0 < r) (P : Pattern r) :
    IsCollectable hr P ↔ ∃ c : Composition r, P ∈ patternClass hr c := Iff.rfl

@[simp, grind =] lemma isCollectable_iff {r : ℕ} (hr : 0 < r) (P : Pattern r) :
    IsCollectable hr P ↔ ∃ c : Composition r, P ∈ patternClass hr c := Iff.rfl

/-- Distinct ordered partitions `c₁ ≠ c₂` have disjoint pattern classes
$\mathcal{P}(\lambda_1)$ and $\mathcal{P}(\lambda_2)$. -/
theorem disjoint_patternClass {r : ℕ} (hr : 0 < r) {c₁ c₂ : Composition r} (hne : c₁ ≠ c₂) :
    Disjoint (patternClass hr c₁) (patternClass hr c₂) := by
  refine Finset.disjoint_left.mpr fun P h1 h2 ↦ ?_
  rcases (mem_patternClass hr c₁ P).mp h1 with ⟨τ₁, h1eq⟩
  rcases (mem_patternClass hr c₂ P).mp h2 with ⟨τ₂, h2eq⟩
  obtain ⟨hc, _⟩ := patternOfCompSign_injective hr (h1eq.trans h2eq.symm)
  exact hne hc

/-- For any ordered partition `c : Composition r` (`0 < r`), `patternOfCompSign hr c` is
injective on normalized sign vectors. -/
theorem patternOfCompSign_injective_right {r : ℕ} (hr : 0 < r) (c : Composition r) :
    Function.Injective (patternOfCompSign hr c) := by
  intro τ₁ τ₂ h
  obtain ⟨_, hτ⟩ := patternOfCompSign_injective hr h
  exact eq_of_heq hτ

/-- For any ordered partition `c : Composition r` (`0 < r`),
$|\mathcal{P}(\lambda)| = 2^{\lambda.\mathrm{length} - 1}$. -/
theorem card_patternClass {r : ℕ} (hr : 0 < r) (c : Composition r) :
    (patternClass hr c).card = 2 ^ (c.length - 1) := by
  classical
  rw [patternClass, Finset.card_image_of_injective _ (patternOfCompSign_injective_right hr c),
    Finset.card_univ]
  have hs : 0 < c.length := c.length_pos_iff.mpr hr
  let e : {τ : Fin c.length → Bool // τ ⟨0, hs⟩ = true} ≃ (Fin (c.length - 1) → Bool) :=
    { toFun := fun τ i ↦ τ.1 ⟨i.1 + 1, by omega⟩
      invFun := fun f ↦ ⟨fun j ↦ if hj : j.1 = 0 then true else f ⟨j.1 - 1, by omega⟩, by simp⟩
      left_inv := fun ⟨τ, hτ⟩ ↦ by
        apply Subtype.ext
        funext j
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceDIte]
          have hj0 : j = ⟨0, hs⟩ := Fin.ext hj
          rw [hj0, hτ]
        · simp only [hj, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      right_inv := fun f ↦ by
        funext i; simp }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Reindex a product over `patternClass hr c` by normalized sign vectors `τ`. -/
theorem prod_patternClass {r : ℕ} (hr : 0 < r) (c : Composition r) (f : Pattern r → ℕ) :
    ∏ P ∈ patternClass hr c, f P =
      ∏ τ : {τ : Fin c.length → Bool // τ ⟨0, c.length_pos_iff.mpr hr⟩ = true},
        f (patternOfCompSign hr c τ) := by
  rw [patternClass, Finset.prod_image (fun a _ b _ h ↦ patternOfCompSign_injective_right hr c h)]

/-- The union of pattern classes along a tail chain:
$\mathcal{P}(\lambda^{(s)}) \cup \dots \cup \mathcal{P}(\lambda^{(r)})$. -/
def chainPatternUnion {r : ℕ} (hr : 0 < r) {c : Composition r} (ch : CompTailChain c) :
    Finset (Pattern r) :=
  Finset.univ.biUnion (fun i ↦ patternClass hr (ch.seq i))

/-- Definitional characterization of `chainPatternUnion`. -/
theorem chainPatternUnion_def {r : ℕ} (hr : 0 < r) {c : Composition r} (ch : CompTailChain c) :
    chainPatternUnion hr ch = Finset.univ.biUnion (fun i ↦ patternClass hr (ch.seq i)) := rfl

@[simp, grind =] lemma mem_chainPatternUnion {r : ℕ} (hr : 0 < r) {c : Composition r}
    (ch : CompTailChain c) (P : Pattern r) :
    P ∈ chainPatternUnion hr ch ↔ ∃ i, P ∈ patternClass hr (ch.seq i) := by
  simp [chainPatternUnion]

/-- Every pattern in `chainPatternUnion hr ch` is collectable. -/
theorem isCollectable_of_mem_chainPatternUnion {r : ℕ} (hr : 0 < r) {c : Composition r}
    {ch : CompTailChain c} {P : Pattern r} (hP : P ∈ chainPatternUnion hr ch) :
    IsCollectable hr P := by
  rcases (mem_chainPatternUnion hr ch P).mp hP with ⟨i, hi⟩
  exact ⟨ch.seq i, hi⟩

/-- The pattern classes along a tail chain are pairwise disjoint. -/
theorem pairwiseDisjoint_patternClass_chain {r : ℕ} (hr : 0 < r) {c : Composition r}
    (ch : CompTailChain c) :
    ((Finset.univ : Finset (Fin (r - c.length + 1))) :
      Set (Fin (r - c.length + 1))).PairwiseDisjoint
      (fun i ↦ patternClass hr (ch.seq i)) := by
  intro i _ j _ hne
  refine disjoint_patternClass hr fun heq ↦ hne ?_
  have h1 := ch.length_eq i
  have h2 := ch.length_eq j
  rw [heq] at h1
  exact Fin.ext (by omega)

/-- Product over `chainPatternUnion` splits as product over the head class and the tail chain. -/
theorem prod_chainPatternUnion_eq {r : ℕ} (hr : 0 < r) {c : Composition r}
    (hlt : c.length < r) (ch : CompTailChain c) (m : Pattern r → ℕ) :
    ∏ P ∈ chainPatternUnion hr ch, m P =
      (∏ P ∈ patternClass hr c, m P) *
      ∏ P ∈ chainPatternUnion hr (ch.tail hlt), m P := by
  have hcov_len : (ch.second hlt).1.length = c.length + 1 := (ch.second hlt).2.2
  have hdisj : Disjoint (patternClass hr c) (chainPatternUnion hr (ch.tail hlt)) := by
    refine Finset.disjoint_left.mpr fun P h1 h2 ↦ ?_
    rcases (mem_chainPatternUnion hr (ch.tail hlt) P).mp h2 with ⟨k, hk⟩
    have hne : c ≠ (ch.tail hlt).seq k := by
      intro heq
      have hlen_k := (ch.tail hlt).length_eq k
      rw [← heq] at hlen_k
      omega
    exact Finset.disjoint_left.mp (disjoint_patternClass hr hne) h1 hk
  have hunion : chainPatternUnion hr ch =
      patternClass hr c ∪ chainPatternUnion hr (ch.tail hlt) := by
    ext P
    simp only [mem_chainPatternUnion, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hi0 : i.1 = 0
      · left
        have : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi0
        rwa [this, ch.head_eq] at hi
      · right
        have hi_lt : i.1 - 1 < r - (ch.second hlt).1.length + 1 := by
          have := i.isLt; omega
        refine ⟨⟨i.1 - 1, hi_lt⟩, ?_⟩
        have hseq_eq : (ch.tail hlt).seq ⟨i.1 - 1, hi_lt⟩ = ch.seq i := by
          change ch.seq ⟨i.1 - 1 + 1, _⟩ = ch.seq i
          congr 1; ext; dsimp only; omega
        rwa [hseq_eq]
    · rintro (h | ⟨k, hk⟩)
      · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
        rwa [ch.head_eq]
      · have hk_lt : k.1 + 1 < r - c.length + 1 := by
          have := k.isLt; omega
        exact ⟨⟨k.1 + 1, hk_lt⟩, hk⟩
  rw [hunion, Finset.prod_union hdisj]

/-- Along any maximal chain $\lambda^{(1)} \succ \dots \succ \lambda^{(r)}$, the union
$\mathcal{P}(\lambda^{(1)}) \cup \dots \cup \mathcal{P}(\lambda^{(r)})$ has exact cardinality
$2^r - 1$. -/
theorem card_chainPatternUnion_maximal {r : ℕ} (hr : 0 < r) (ch : CompMaximalChain r hr) :
    (chainPatternUnion hr ch).card = 2 ^ r - 1 := by
  rw [chainPatternUnion, Finset.card_biUnion (pairwiseDisjoint_patternClass_chain hr ch)]
  have hterm : ∀ i : Fin (r - (Composition.single r hr).length + 1),
      (patternClass hr (ch.seq i)).card = 2 ^ (i : ℕ) := fun i ↦ by
    rw [card_patternClass hr, ch.length_eq]
    have h1 : (Composition.single r hr).length = 1 := Composition.single_length hr
    congr 1; omega
  simp_rw [hterm]
  have hlen : r - (Composition.single r hr).length + 1 = r := by
    rw [Composition.single_length]; omega
  have hsum_geom : ∀ n : ℕ, ∑ i : Fin n, 2 ^ (i : ℕ) = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega
  rw [hsum_geom, hlen]

end CollectablePatterns

end Papers.arxiv_2309_04813
