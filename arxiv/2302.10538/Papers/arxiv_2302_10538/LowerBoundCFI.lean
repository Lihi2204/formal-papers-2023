module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2302_10538.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Papers.arxiv_2302_10538.Bilabelled
import Papers.arxiv_2302_10538.HomIndist

/-!
# CFI Lower Bound Separating Sherali--Adams and Lasserre (`thm:lower-bound`)

Formalizes Theorem 4.8 (`thm:lower-bound`) of `final-theoretics.tex`
(`arXiv:2302.10538v3`) unconditionally under standard Lean axioms (`[propext, Classical.choice,
Quot.sound]`): for every `t ≥ 1`, there exist finite nonempty simple graphs `G` and `H` such that
$G \simeq_{3t-1}^{\textup{SA}} H$ yet $G \not\simeq_t^{\textup{L}} H$.

Instead of appealing to a general homomorphism distinguishing closure theorem, we give an
explicit, self-contained Cai--Fürer--Immerman (CFI) construction over the complete graph $K_{3t}$:
* `G` is the untwisted CFI graph over $K_{3t}$ (`f v = false`),
* `H` is the singly-twisted CFI graph over $K_{3t}$ (`f v = decide (v = 0)`).

We verify `SheraliAdamsEquiv (3 * t - 1) G H` via edge-flipping twist sets avoiding the vertex
support of partial maps of size at most `3 * t - 1`, and refute `LasserreEquiv t G H` by showing
`completeGraph (Fin (3 * t))` admits a homomorphism into `G` but none into `H` (by handshaking),
contradicting `clique3t_mem_underlyingLasserre` and
`lasserreEquiv_iff_homIndistSimple_inLasserre`.

## Main declarations

* `Papers.arxiv_2302_10538.CfiVertex`, `Papers.arxiv_2302_10538.cfiGraph`: CFI vertex type and
  graph over $K_n$ with parity charge function `f : Fin n → Bool`.
* `Papers.arxiv_2302_10538.cfiG_sheraliAdamsEquiv`: the untwisted and singly-twisted CFI graphs
  over $K_{3t}$ are $(3t - 1)$-Sherali--Adams equivalent.
* `Papers.arxiv_2302_10538.cfiH_not_lasserreEquiv`: the untwisted and singly-twisted CFI graphs
  over $K_{3t}$ are not $t$-Lasserre equivalent.
* `Papers.arxiv_2302_10538.exists_sheraliAdamsEquiv_not_lasserreEquiv`: Theorem 4.8
  (`thm:lower-bound`, `arXiv:2302.10538v3`).
* `Papers.arxiv_2302_10538.exists_nonempty_sheraliAdamsEquiv_not_lasserreEquiv`: non-vacuous
  version confirming both graphs are nonempty.

## Source correspondence

Corresponds to Section 4.1 (Theorem 4.8 / `thm:lower-bound`, `sec:lt-ltplus`) of
`final-theoretics.tex` (`arXiv:2302.10538v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

section CFIConstruction

/-- Vertex type of the Cai--Fürer--Immerman graph over $K_n$ with parity function
`f : Fin n → Bool`: pairs `(v, S)` with $v \in \mathrm{Fin}\,n$, $S \subseteq \mathrm{Fin}\,n$,
$v \notin S$, and $|S| \equiv f(v) \pmod 2$. -/
@[expose] def CfiVertex (n : ℕ) (f : Fin n → Bool) : Type :=
  Σ v : Fin n, {S : Finset (Fin n) // v ∉ S ∧ S.card % 2 = if f v then 1 else 0}

/-- Fintype instance for `CfiVertex n f`. -/
instance instFintypeCfiVertex (n : ℕ) (f : Fin n → Bool) : Fintype (CfiVertex n f) :=
  inferInstanceAs <| Fintype
    (Σ v : Fin n, {S : Finset (Fin n) // v ∉ S ∧ S.card % 2 = if f v then 1 else 0})

/-- Decidable equality instance for `CfiVertex n f`. -/
instance instDecidableEqCfiVertex (n : ℕ) (f : Fin n → Bool) : DecidableEq (CfiVertex n f) :=
  inferInstanceAs <| DecidableEq
    (Σ v : Fin n, {S : Finset (Fin n) // v ∉ S ∧ S.card % 2 = if f v then 1 else 0})

private lemma cfiVertex_ext {n : ℕ} {f : Fin n → Bool} {x y : CfiVertex n f}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨vx, ⟨Sx, hx⟩⟩
  rcases y with ⟨vy, ⟨Sy, hy⟩⟩
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

/-- The Cai--Fürer--Immerman graph over $K_n$ with parity charge function `f : Fin n → Bool`. -/
@[expose] def cfiGraph (n : ℕ) (f : Fin n → Bool) : SimpleGraph (CfiVertex n f) where
  Adj x y := x.1 ≠ y.1 ∧ (y.1 ∈ x.2.1 ↔ x.1 ∈ y.2.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `cfiGraph`. -/
@[simp]
lemma cfiGraph_adj (n : ℕ) (f : Fin n → Bool) (x y : CfiVertex n f) :
    (cfiGraph n f).Adj x y ↔ x.1 ≠ y.1 ∧ (y.1 ∈ x.2.1 ↔ x.1 ∈ y.2.1) :=
  Iff.rfl

/-- Every CFI graph on `n ≥ 2` base vertices is nonempty. -/
theorem nonempty_cfiVertex {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Bool) :
    Nonempty (CfiVertex n f) := by
  let v₀ : Fin n := ⟨0, by omega⟩
  cases hf : f v₀
  · refine ⟨⟨v₀, ∅, Finset.notMem_empty v₀, ?_⟩⟩
    simp [hf]
  · let v₁ : Fin n := ⟨1, by omega⟩
    have hne : v₀ ≠ v₁ := by
      intro h
      have := congrArg Fin.val h
      simp [v₀, v₁] at this
    refine ⟨⟨v₀, {v₁}, ?_, ?_⟩⟩
    · simp [hne]
    · simp [hf]

end CFIConstruction

section SheraliAdamsUpperBound

private abbrev baseZero (t : ℕ) (ht : 1 ≤ t) : Fin (3 * t) :=
  ⟨0, Nat.mul_pos (by decide) ht⟩

private abbrev parityG (t : ℕ) : Fin (3 * t) → Bool :=
  fun _ ↦ false

private abbrev parityH (t : ℕ) (ht : 1 ≤ t) : Fin (3 * t) → Bool :=
  fun v ↦ decide (v = baseZero t ht)

private def edgeFinsetK (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (completeGraph (Fin n)).edgeFinset

private lemma mem_edgeFinsetK {n : ℕ} (u v : Fin n) :
    s(u, v) ∈ edgeFinsetK n ↔ u ≠ v := by
  simp [edgeFinsetK]

private def nbrs {n : ℕ} (A : Finset (Sym2 (Fin n))) (u : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase u).filter fun v ↦ s(u, v) ∈ A

private lemma mem_nbrs {n : ℕ} {A : Finset (Sym2 (Fin n))} {u v : Fin n} :
    v ∈ nbrs A u ↔ v ≠ u ∧ s(u, v) ∈ A := by
  simp [nbrs]

private lemma notMem_nbrs_self {n : ℕ} (A : Finset (Sym2 (Fin n))) (u : Fin n) :
    u ∉ nbrs A u := by
  simp [nbrs]

private lemma nbrs_empty {n : ℕ} (u : Fin n) :
    nbrs (∅ : Finset (Sym2 (Fin n))) u = ∅ := by
  ext v
  simp [mem_nbrs]

private lemma nbrs_symmDiff {n : ℕ} (A B : Finset (Sym2 (Fin n))) (u : Fin n) :
    nbrs (symmDiff A B) u = symmDiff (nbrs A u) (nbrs B u) := by
  ext v
  simp only [mem_nbrs, Finset.mem_symmDiff]
  tauto

private lemma nbrs_singleton_left {n : ℕ} {w₁ w₂ : Fin n} (hne : w₁ ≠ w₂) :
    nbrs ({s(w₁, w₂)} : Finset (Sym2 (Fin n))) w₁ = {w₂} := by
  ext v
  simp only [mem_nbrs, Finset.mem_singleton, Sym2.eq_iff]
  constructor
  · rintro ⟨_, ⟨_, rfl⟩ | ⟨h1, _⟩⟩
    · rfl
    · exact (hne h1).elim
  · rintro rfl
    exact ⟨hne.symm, Or.inl ⟨trivial, rfl⟩⟩

private lemma nbrs_singleton_right {n : ℕ} {w₁ w₂ : Fin n} (hne : w₁ ≠ w₂) :
    nbrs ({s(w₁, w₂)} : Finset (Sym2 (Fin n))) w₂ = {w₁} := by
  rw [Sym2.eq_swap]
  exact nbrs_singleton_left hne.symm

private lemma nbrs_singleton_of_ne {n : ℕ} {w₁ w₂ u : Fin n}
    (hu1 : u ≠ w₁) (hu2 : u ≠ w₂) :
    nbrs ({s(w₁, w₂)} : Finset (Sym2 (Fin n))) u = ∅ := by
  ext v
  simp only [mem_nbrs, Finset.mem_singleton, Sym2.eq_iff, Finset.notMem_empty, iff_false]
  rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
  · exact hu1 rfl
  · exact hu2 rfl

private lemma card_symmDiff_mod_two {α : Type*} [DecidableEq α] (S T : Finset α) :
    (symmDiff S T).card % 2 = (S.card + T.card) % 2 := by
  have hdisj : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  have hcard : (symmDiff S T).card = (S \ T).card + (T \ S).card := by
    rw [Finset.symmDiff_def]
    exact Finset.card_union_of_disjoint hdisj
  have h1 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
  have h2 : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at h2
  omega

private lemma card_symmDiff_singleton_mod_two {α : Type*} [DecidableEq α]
    (S : Finset α) (x : α) :
    (symmDiff S {x}).card % 2 = (S.card + 1) % 2 := by
  simpa using card_symmDiff_mod_two S {x}

private def twistSet (t : ℕ) (ht : 1 ≤ t) (w : Fin (3 * t)) :
    Finset (Finset (Sym2 (Fin (3 * t)))) :=
  (edgeFinsetK (3 * t)).powerset.filter fun A ↦
    ∀ u : Fin (3 * t),
      (nbrs A u).card % 2 =
        if xor (decide (u = baseZero t ht)) (decide (u = w)) then 1 else 0

private lemma empty_mem_twistSet_baseZero (t : ℕ) (ht : 1 ≤ t) :
    (∅ : Finset (Sym2 (Fin (3 * t)))) ∈ twistSet t ht (baseZero t ht) := by
  simp [twistSet, nbrs_empty]

private lemma symmDiff_singleton_mem_twistSet {t : ℕ} {ht : 1 ≤ t}
    {w₁ w₂ : Fin (3 * t)} (hne : w₁ ≠ w₂) {A : Finset (Sym2 (Fin (3 * t)))}
    (hA : A ∈ twistSet t ht w₁) :
    symmDiff A {s(w₁, w₂)} ∈ twistSet t ht w₂ := by
  simp only [twistSet, Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  refine ⟨?_, ?_⟩
  · refine Finset.symmDiff_subset_union.trans (Finset.union_subset hA.1 ?_)
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact (mem_edgeFinsetK w₁ w₂).mpr hne
  · intro u
    rw [nbrs_symmDiff]
    have hu := hA.2 u
    by_cases hu1 : u = w₁
    · have hu' : (nbrs A w₁).card % 2 =
          if xor (decide (w₁ = baseZero t ht)) (decide (w₁ = w₁)) then 1 else 0 := hu1 ▸ hu
      rw [hu1, nbrs_singleton_left hne, card_symmDiff_singleton_mod_two, Nat.add_mod, hu']
      have h12 : decide (w₁ = w₂) = false := decide_eq_false hne
      cases decide (w₁ = baseZero t ht) <;> simp [h12]
    · by_cases hu2 : u = w₂
      · have hu' : (nbrs A w₂).card % 2 =
            if xor (decide (w₂ = baseZero t ht)) (decide (w₂ = w₁)) then 1 else 0 := hu2 ▸ hu
        rw [hu2, nbrs_singleton_right hne, card_symmDiff_singleton_mod_two, Nat.add_mod, hu']
        have h21 : decide (w₂ = w₁) = false := decide_eq_false hne.symm
        cases decide (w₂ = baseZero t ht) <;> simp [h21]
      · rw [nbrs_singleton_of_ne hu1 hu2]
        have hemp : symmDiff (nbrs A u) ∅ = nbrs A u := symmDiff_bot _
        rw [hemp, hu, decide_eq_false hu1, decide_eq_false hu2]

private lemma twistSet_nonempty (t : ℕ) (ht : 1 ≤ t) (w : Fin (3 * t)) :
    (twistSet t ht w).Nonempty := by
  by_cases hw : w = baseZero t ht
  · subst hw
    exact ⟨∅, empty_mem_twistSet_baseZero t ht⟩
  · exact ⟨symmDiff ∅ {s(baseZero t ht, w)},
      symmDiff_singleton_mem_twistSet (Ne.symm hw) (empty_mem_twistSet_baseZero t ht)⟩

private def flipEdge {n : ℕ} (w₁ w₂ : Fin n) (A : Finset (Sym2 (Fin n))) :
    Finset (Sym2 (Fin n)) :=
  if w₁ = w₂ then A else symmDiff A {s(w₁, w₂)}

private lemma flipEdge_involutive {n : ℕ} (w₁ w₂ : Fin n) (A : Finset (Sym2 (Fin n))) :
    flipEdge w₁ w₂ (flipEdge w₁ w₂ A) = A := by
  by_cases h : w₁ = w₂ <;> simp [flipEdge, h]

private lemma flipEdge_symm {n : ℕ} (w₁ w₂ : Fin n) (A : Finset (Sym2 (Fin n))) :
    flipEdge w₁ w₂ A = flipEdge w₂ w₁ A := by
  by_cases h : w₁ = w₂
  · subst h
    simp [flipEdge]
  · simp [flipEdge, h, Ne.symm h, Sym2.eq_swap]

private lemma flipEdge_mem_twistSet {t : ℕ} {ht : 1 ≤ t} {w₁ w₂ : Fin (3 * t)}
    {A : Finset (Sym2 (Fin (3 * t)))} (hA : A ∈ twistSet t ht w₁) :
    flipEdge w₁ w₂ A ∈ twistSet t ht w₂ := by
  by_cases h : w₁ = w₂
  · subst h
    simpa [flipEdge] using hA
  · simp only [flipEdge, h, ↓reduceIte]
    exact symmDiff_singleton_mem_twistSet h hA

private lemma nbrs_flipEdge_of_ne {n : ℕ} {w₁ w₂ u : Fin n} (hu1 : u ≠ w₁) (hu2 : u ≠ w₂)
    (A : Finset (Sym2 (Fin n))) :
    nbrs (flipEdge w₁ w₂ A) u = nbrs A u := by
  by_cases h : w₁ = w₂
  · simp [flipEdge, h]
  · simp [flipEdge, h, nbrs_symmDiff, nbrs_singleton_of_ne hu1 hu2]

private lemma exists_notMem_of_card_lt {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n) :
    ∃ w : Fin n, w ∉ S := by
  by_contra h
  push Not at h
  have huniv : Finset.univ ⊆ S := fun w _ ↦ h w
  have hle := Finset.card_le_card huniv
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma card_twistSet_eq (t : ℕ) (ht : 1 ≤ t) (w₁ w₂ : Fin (3 * t)) :
    (twistSet t ht w₁).card = (twistSet t ht w₂).card := by
  refine Finset.card_bij' (fun A _ ↦ flipEdge w₁ w₂ A) (fun A _ ↦ flipEdge w₂ w₁ A)
    (fun A hA ↦ flipEdge_mem_twistSet hA) (fun A hA ↦ flipEdge_mem_twistSet hA)
    (fun A _ ↦ ?_) (fun A _ ↦ ?_)
  · rw [← flipEdge_symm]
    exact flipEdge_involutive w₁ w₂ A
  · rw [flipEdge_symm w₁ w₂]
    exact flipEdge_involutive w₂ w₁ A

private lemma card_filter_twistSet_eq {t : ℕ} {ht : 1 ≤ t}
    (I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht)))
    {w₁ w₂ : Fin (3 * t)} (hw₁ : w₁ ∉ I.image (·.1.1)) (hw₂ : w₂ ∉ I.image (·.1.1)) :
    ((twistSet t ht w₁).filter fun A ↦
        ∀ p ∈ I, symmDiff p.1.2.1 (nbrs A p.1.1) = p.2.2.1).card =
      ((twistSet t ht w₂).filter fun A ↦
        ∀ p ∈ I, symmDiff p.1.2.1 (nbrs A p.1.1) = p.2.2.1).card := by
  refine Finset.card_bij' (fun A _ ↦ flipEdge w₁ w₂ A) (fun A _ ↦ flipEdge w₂ w₁ A)
    (fun A hA ↦ ?_) (fun A hA ↦ ?_) (fun A _ ↦ ?_) (fun A _ ↦ ?_)
  · simp only [Finset.mem_filter] at hA ⊢
    refine ⟨flipEdge_mem_twistSet hA.1, fun p hp ↦ ?_⟩
    have hp1 : p.1.1 ≠ w₁ := fun heq ↦ hw₁ (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    have hp2 : p.1.1 ≠ w₂ := fun heq ↦ hw₂ (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    rw [nbrs_flipEdge_of_ne hp1 hp2]
    exact hA.2 p hp
  · simp only [Finset.mem_filter] at hA ⊢
    refine ⟨flipEdge_mem_twistSet hA.1, fun p hp ↦ ?_⟩
    have hp1 : p.1.1 ≠ w₁ := fun heq ↦ hw₁ (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    have hp2 : p.1.1 ≠ w₂ := fun heq ↦ hw₂ (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    rw [nbrs_flipEdge_of_ne hp2 hp1]
    exact hA.2 p hp
  · rw [← flipEdge_symm]
    exact flipEdge_involutive w₁ w₂ A
  · rw [flipEdge_symm w₁ w₂]
    exact flipEdge_involutive w₂ w₁ A

private def matchSet (t : ℕ) (ht : 1 ≤ t) (w : Fin (3 * t))
    (I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht))) :
    Finset (Finset (Sym2 (Fin (3 * t)))) :=
  (twistSet t ht w).filter fun A ↦
    ∀ p ∈ I, symmDiff p.1.2.1 (nbrs A p.1.1) = p.2.2.1

private lemma mem_matchSet {t : ℕ} {ht : 1 ≤ t} {w : Fin (3 * t)}
    {I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht))}
    {A : Finset (Sym2 (Fin (3 * t)))} :
    A ∈ matchSet t ht w I ↔
      A ∈ twistSet t ht w ∧ ∀ p ∈ I, symmDiff p.1.2.1 (nbrs A p.1.1) = p.2.2.1 :=
  Finset.mem_filter

private lemma matchSet_insert (t : ℕ) (ht : 1 ≤ t) (w : Fin (3 * t))
    [DecidableEq (CfiVertex (3 * t) (parityG t))]
    [DecidableEq (CfiVertex (3 * t) (parityH t ht))]
    (I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht)))
    (g : CfiVertex (3 * t) (parityG t)) (h : CfiVertex (3 * t) (parityH t ht)) :
    matchSet t ht w (insert (g, h) I) =
      (matchSet t ht w I).filter fun A ↦ symmDiff g.2.1 (nbrs A g.1) = h.2.1 := by
  ext A
  simp only [mem_matchSet, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
  tauto

private lemma card_matchSet_eq {t : ℕ} {ht : 1 ≤ t}
    (I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht)))
    {w₁ w₂ : Fin (3 * t)} (hw₁ : w₁ ∉ I.image (·.1.1)) (hw₂ : w₂ ∉ I.image (·.1.1)) :
    (matchSet t ht w₁ I).card = (matchSet t ht w₂ I).card := by
  refine Finset.card_bij' (fun A _ ↦ flipEdge w₁ w₂ A) (fun A _ ↦ flipEdge w₂ w₁ A)
    (fun A hA ↦ ?_) (fun A hA ↦ ?_) (fun A _ ↦ ?_) (fun A _ ↦ ?_)
  · simp only [mem_matchSet] at hA ⊢
    refine ⟨flipEdge_mem_twistSet hA.1, fun p hp ↦ ?_⟩
    have hp1 : p.1.1 ≠ w₁ := fun heq ↦ hw₁ (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    have hp2 : p.1.1 ≠ w₂ := fun heq ↦ hw₂ (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    rw [nbrs_flipEdge_of_ne hp1 hp2]
    exact hA.2 p hp
  · simp only [mem_matchSet] at hA ⊢
    refine ⟨flipEdge_mem_twistSet hA.1, fun p hp ↦ ?_⟩
    have hp1 : p.1.1 ≠ w₁ := fun heq ↦ hw₁ (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    have hp2 : p.1.1 ≠ w₂ := fun heq ↦ hw₂ (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    rw [nbrs_flipEdge_of_ne hp2 hp1]
    exact hA.2 p hp
  · rw [← flipEdge_symm]
    exact flipEdge_involutive w₁ w₂ A
  · rw [flipEdge_symm w₁ w₂]
    exact flipEdge_involutive w₂ w₁ A

private lemma image_fst_card_lt {t : ℕ} {ht : 1 ≤ t}
    {I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht))}
    (hcard : I.card ≤ 3 * t - 1) :
    (I.image (·.1.1)).card < 3 * t := by
  have h1 : (I.image (·.1.1)).card ≤ I.card := Finset.card_image_le
  have h2 : 3 ≤ 3 * t := by omega
  omega

private lemma dite_pos_eq {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α}
    (hc : c) : (if h : c then t h else e h) = t hc := by
  split_ifs
  rfl

private noncomputable def cfiSAVal (t : ℕ) (ht : 1 ≤ t)
    (I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht))) : ℝ :=
  if h : I.card ≤ 3 * t - 1 ∧ ∀ p ∈ I, p.1.1 = p.2.1 then
    ((matchSet t ht
        (Classical.choose (exists_notMem_of_card_lt (image_fst_card_lt h.1))) I).card : ℝ) /
      ((twistSet t ht
        (Classical.choose (exists_notMem_of_card_lt (image_fst_card_lt h.1)))).card : ℝ)
  else 0

private lemma cfiSAVal_eq_zero_of_not_fiber {t : ℕ} {ht : 1 ≤ t}
    {I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht))}
    (hnot : ¬ ∀ p ∈ I, p.1.1 = p.2.1) :
    cfiSAVal t ht I = 0 := by
  dsimp only [cfiSAVal]
  split_ifs
  · exfalso
    rename_i h
    exact hnot h.2
  · rfl

private lemma cfiSAVal_eq_of_notMem {t : ℕ} {ht : 1 ≤ t}
    {I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht))}
    (hcard : I.card ≤ 3 * t - 1) (hfiber : ∀ p ∈ I, p.1.1 = p.2.1)
    {w : Fin (3 * t)} (hw : w ∉ I.image (·.1.1)) :
    cfiSAVal t ht I =
      ((matchSet t ht w I).card : ℝ) / ((twistSet t ht w).card : ℝ) := by
  have hcond : I.card ≤ 3 * t - 1 ∧ ∀ p ∈ I, p.1.1 = p.2.1 := ⟨hcard, hfiber⟩
  rw [cfiSAVal, dite_pos_eq hcond]
  have hw₀ : Classical.choose (exists_notMem_of_card_lt (image_fst_card_lt hcond.1)) ∉
      I.image (·.1.1) :=
    Classical.choose_spec (exists_notMem_of_card_lt (image_fst_card_lt hcond.1))
  congr 1
  · exact congrArg (Nat.cast : ℕ → ℝ) (card_matchSet_eq I hw₀ hw)
  · exact congrArg (Nat.cast : ℕ → ℝ) (card_twistSet_eq t ht _ w)

private lemma cfiSAVal_nonneg (t : ℕ) (ht : 1 ≤ t)
    (I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht))) :
    0 ≤ cfiSAVal t ht I := by
  dsimp only [cfiSAVal]
  split_ifs
  · positivity
  · exact le_rfl

private lemma cfiSAVal_empty (t : ℕ) (ht : 1 ≤ t) :
    cfiSAVal t ht ∅ = 1 := by
  let w := baseZero t ht
  have hw : w ∉ (∅ : Finset
      (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht))).image (·.1.1) := by
    simp
  rw [cfiSAVal_eq_of_notMem (Nat.zero_le _) (fun _ hp ↦ (Finset.notMem_empty _ hp).elim) hw]
  have hfilt : matchSet t ht w ∅ = twistSet t ht w := by
    ext A
    simp [mem_matchSet]
  rw [hfilt]
  have hne : ((twistSet t ht w).card : ℝ) ≠ 0 := by
    exact_mod_cast (twistSet_nonempty t ht w).card_pos.ne'
  exact div_self hne

private lemma cfiSAVal_partialIso (t : ℕ) (ht : 1 ≤ t)
    (I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht)))
    (hI : I.card ≤ 3 * t - 1)
    (hnot : ¬ IsPartialIso (cfiGraph (3 * t) (parityG t))
      (cfiGraph (3 * t) (parityH t ht)) I) :
    cfiSAVal t ht I = 0 := by
  by_cases hfiber : ∀ p ∈ I, p.1.1 = p.2.1
  · obtain ⟨w, hw⟩ := exists_notMem_of_card_lt (image_fst_card_lt hI)
    rw [cfiSAVal_eq_of_notMem hI hfiber hw]
    have hempty : matchSet t ht w I = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      have hmatch : ∀ p ∈ I, symmDiff p.1.2.1 (nbrs A p.1.1) = p.2.2.1 :=
        (mem_matchSet.mp hA).2
      apply hnot
      intro p hp q hq
      have hp1 : p.1.1 = p.2.1 := hfiber p hp
      have hq1 : q.1.1 = q.2.1 := hfiber q hq
      have hp2 : symmDiff p.1.2.1 (nbrs A p.1.1) = p.2.2.1 := hmatch p hp
      have hq2 : symmDiff q.1.2.1 (nbrs A q.1.1) = q.2.2.1 := hmatch q hq
      refine ⟨?_, ?_⟩
      · constructor
        · intro heq
          have h1 : p.2.1 = q.2.1 := by rw [← hp1, ← hq1, heq]
          have h2 : p.2.2.1 = q.2.2.1 := by rw [← hp2, ← hq2, heq]
          exact cfiVertex_ext h1 h2
        · intro heq
          have h1 : p.1.1 = q.1.1 := by rw [hp1, hq1, heq]
          have h2 : symmDiff p.1.2.1 (nbrs A p.1.1) = symmDiff q.1.2.1 (nbrs A p.1.1) := by
            rw [hp2, heq, ← hq2, h1]
          exact cfiVertex_ext h1 (symmDiff_left_inj.mp h2)
      · simp only [cfiGraph_adj]
        have hne_iff : p.1.1 ≠ q.1.1 ↔ p.2.1 ≠ q.2.1 := by rw [hp1, hq1]
        constructor <;> rintro ⟨hne, hadj⟩
        · have hne2 : p.2.1 ≠ q.2.1 := hne_iff.mp hne
          refine ⟨hne2, ?_⟩
          have hadj1 : q.1.1 ∈ p.1.2.1 ↔ p.1.1 ∈ q.1.2.1 := hadj
          by_cases hmem : s(p.1.1, q.1.1) ∈ A
          · have hmp : q.1.1 ∈ nbrs A p.1.1 := mem_nbrs.mpr ⟨hne.symm, hmem⟩
            have hmq : p.1.1 ∈ nbrs A q.1.1 :=
              mem_nbrs.mpr ⟨hne, by simpa [Sym2.eq_swap] using hmem⟩
            have hq2' : q.2.1 ∈ p.2.2.1 ↔ q.1.1 ∈ symmDiff p.1.2.1 (nbrs A p.1.1) := by
              rw [hq1, hp2]
            have hp2' : p.2.1 ∈ q.2.2.1 ↔ p.1.1 ∈ symmDiff q.1.2.1 (nbrs A q.1.1) := by
              rw [hp1, hq2]
            rw [hq2', hp2', Finset.mem_symmDiff, Finset.mem_symmDiff]
            simp [hmp, hmq, hadj1]
          · have hmp : q.1.1 ∉ nbrs A p.1.1 := fun h ↦ hmem (mem_nbrs.mp h).2
            have hmq : p.1.1 ∉ nbrs A q.1.1 :=
              fun h ↦ hmem (by simpa [Sym2.eq_swap] using (mem_nbrs.mp h).2)
            have hq2' : q.2.1 ∈ p.2.2.1 ↔ q.1.1 ∈ symmDiff p.1.2.1 (nbrs A p.1.1) := by
              rw [hq1, hp2]
            have hp2' : p.2.1 ∈ q.2.2.1 ↔ p.1.1 ∈ symmDiff q.1.2.1 (nbrs A q.1.1) := by
              rw [hp1, hq2]
            rw [hq2', hp2', Finset.mem_symmDiff, Finset.mem_symmDiff]
            simp [hmp, hmq, hadj1]
        · have hne1 : p.1.1 ≠ q.1.1 := hne_iff.mpr hne
          refine ⟨hne1, ?_⟩
          by_cases hmem : s(p.1.1, q.1.1) ∈ A
          · have hmp : q.1.1 ∈ nbrs A p.1.1 := mem_nbrs.mpr ⟨hne1.symm, hmem⟩
            have hmq : p.1.1 ∈ nbrs A q.1.1 :=
              mem_nbrs.mpr ⟨hne1, by simpa [Sym2.eq_swap] using hmem⟩
            have hq2' : q.2.1 ∈ p.2.2.1 ↔ q.1.1 ∈ symmDiff p.1.2.1 (nbrs A p.1.1) := by
              rw [hq1, hp2]
            have hp2' : p.2.1 ∈ q.2.2.1 ↔ p.1.1 ∈ symmDiff q.1.2.1 (nbrs A q.1.1) := by
              rw [hp1, hq2]
            rw [hq2', hp2', Finset.mem_symmDiff, Finset.mem_symmDiff] at hadj
            exact not_iff_not.mp (by simpa [hmp, hmq] using hadj)
          · have hmp : q.1.1 ∉ nbrs A p.1.1 := fun h ↦ hmem (mem_nbrs.mp h).2
            have hmq : p.1.1 ∉ nbrs A q.1.1 :=
              fun h ↦ hmem (by simpa [Sym2.eq_swap] using (mem_nbrs.mp h).2)
            have hq2' : q.2.1 ∈ p.2.2.1 ↔ q.1.1 ∈ symmDiff p.1.2.1 (nbrs A p.1.1) := by
              rw [hq1, hp2]
            have hp2' : p.2.1 ∈ q.2.2.1 ↔ p.1.1 ∈ symmDiff q.1.2.1 (nbrs A q.1.1) := by
              rw [hp1, hq2]
            rw [hq2', hp2', Finset.mem_symmDiff, Finset.mem_symmDiff] at hadj
            simpa [hmp, hmq] using hadj
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  · exact cfiSAVal_eq_zero_of_not_fiber hfiber

private lemma cfiSAVal_rowSum (t : ℕ) (ht : 1 ≤ t)
    [Fintype (CfiVertex (3 * t) (parityH t ht))]
    [DecidableEq (CfiVertex (3 * t) (parityG t))]
    [DecidableEq (CfiVertex (3 * t) (parityH t ht))]
    (I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht)))
    (hI : I.card ≤ 3 * t - 1 - 1) (g : CfiVertex (3 * t) (parityG t)) :
    ∑ h : CfiVertex (3 * t) (parityH t ht), cfiSAVal t ht (insert (g, h) I) =
      cfiSAVal t ht I := by
  by_cases hfiber : ∀ p ∈ I, p.1.1 = p.2.1
  · have hSlt : (insert g.1 (I.image (·.1.1))).card < 3 * t := by
      have h1 : (insert g.1 (I.image (·.1.1))).card ≤ (I.image (·.1.1)).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : (I.image (·.1.1)).card ≤ I.card := Finset.card_image_le
      omega
    obtain ⟨w, hw⟩ := exists_notMem_of_card_lt hSlt
    have hwI : w ∉ I.image (·.1.1) := fun h ↦ hw (Finset.mem_insert_of_mem h)
    have hwg : g.1 ≠ w := fun heq ↦ hw (heq ▸ Finset.mem_insert_self _ _)
    have hI' : I.card ≤ 3 * t - 1 := by omega
    rw [cfiSAVal_eq_of_notMem hI' hfiber hwI]
    have hterm : ∀ h : CfiVertex (3 * t) (parityH t ht),
        cfiSAVal t ht (insert (g, h) I) =
          (∑ A ∈ matchSet t ht w I,
            if h.1 = g.1 ∧ symmDiff g.2.1 (nbrs A g.1) = h.2.1 then (1 : ℝ) else 0) /
            ((twistSet t ht w).card : ℝ) := by
      intro h
      by_cases hh : h.1 = g.1
      · have hcardIns : (insert (g, h) I).card ≤ 3 * t - 1 := by
          have := Finset.card_insert_le (g, h) I
          omega
        have hfibIns : ∀ p ∈ insert (g, h) I, p.1.1 = p.2.1 := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpI
          · exact hh.symm
          · exact hfiber p hpI
        have hwIns : w ∉ (insert (g, h) I).image (·.1.1) := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨p, hp, hpeq⟩
          rcases Finset.mem_insert.mp hp with rfl | hpI
          · exact hwg hpeq
          · exact hwI (Finset.mem_image.mpr ⟨p, hpI, hpeq⟩)
        rw [cfiSAVal_eq_of_notMem hcardIns hfibIns hwIns, matchSet_insert, Finset.card_filter,
          Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        simp [hh]
      · have hnotfib : ¬ ∀ p ∈ insert (g, h) I, p.1.1 = p.2.1 :=
          fun hc ↦ hh (hc (g, h) (Finset.mem_insert_self _ _)).symm
        rw [cfiSAVal_eq_zero_of_not_fiber hnotfib]
        simp [hh]
    simp_rw [hterm, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ A ∈ matchSet t ht w I,
        (∑ h : CfiVertex (3 * t) (parityH t ht),
          if h.1 = g.1 ∧ symmDiff g.2.1 (nbrs A g.1) = h.2.1 then (1 : ℝ) else 0) = 1 := by
      intro A hAF
      have hA : A ∈ twistSet t ht w := (mem_matchSet.mp hAF).1
      have hnotMem : g.1 ∉ symmDiff g.2.1 (nbrs A g.1) := by
        rw [Finset.mem_symmDiff]
        simp [g.2.2.1, notMem_nbrs_self A g.1]
      have hpar : (symmDiff g.2.1 (nbrs A g.1)).card % 2 =
          if parityH t ht g.1 then 1 else 0 := by
        rw [card_symmDiff_mod_two, Nat.add_mod]
        have hgpar : g.2.1.card % 2 = 0 := by
          simpa [parityG] using g.2.2.2
        have hApar : (nbrs A g.1).card % 2 =
            if xor (decide (g.1 = baseZero t ht)) (decide (g.1 = w)) then 1 else 0 :=
          (Finset.mem_filter.mp hA).2 g.1
        have hgw : decide (g.1 = w) = false := decide_eq_false hwg
        rw [hgpar, hApar, hgw]
        by_cases h0 : g.1 = baseZero t ht <;> simp [parityH, h0]
      let h₀ : CfiVertex (3 * t) (parityH t ht) :=
        ⟨g.1, ⟨symmDiff g.2.1 (nbrs A g.1), hnotMem, hpar⟩⟩
      rw [Finset.sum_eq_single h₀ (fun h _ hne ↦ ?_) (fun hnot ↦ ?_)]
      · simp [h₀]
      · simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro h1 h2
        exact hne (cfiVertex_ext h1 h2.symm)
      · exact (hnot (Finset.mem_univ h₀)).elim
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [cfiSAVal_eq_zero_of_not_fiber hfiber]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    exact cfiSAVal_eq_zero_of_not_fiber fun hc ↦
      hfiber (fun p hp ↦ hc p (Finset.mem_insert_of_mem hp))

private lemma cfiSAVal_colSum (t : ℕ) (ht : 1 ≤ t)
    [Fintype (CfiVertex (3 * t) (parityG t))]
    [DecidableEq (CfiVertex (3 * t) (parityG t))]
    [DecidableEq (CfiVertex (3 * t) (parityH t ht))]
    (I : Finset (CfiVertex (3 * t) (parityG t) × CfiVertex (3 * t) (parityH t ht)))
    (hI : I.card ≤ 3 * t - 1 - 1) (h : CfiVertex (3 * t) (parityH t ht)) :
    ∑ g : CfiVertex (3 * t) (parityG t), cfiSAVal t ht (insert (g, h) I) =
      cfiSAVal t ht I := by
  by_cases hfiber : ∀ p ∈ I, p.1.1 = p.2.1
  · have hSlt : (insert h.1 (I.image (·.1.1))).card < 3 * t := by
      have h1 : (insert h.1 (I.image (·.1.1))).card ≤ (I.image (·.1.1)).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : (I.image (·.1.1)).card ≤ I.card := Finset.card_image_le
      omega
    obtain ⟨w, hw⟩ := exists_notMem_of_card_lt hSlt
    have hwI : w ∉ I.image (·.1.1) := fun hm ↦ hw (Finset.mem_insert_of_mem hm)
    have hwh : h.1 ≠ w := fun heq ↦ hw (heq ▸ Finset.mem_insert_self _ _)
    have hI' : I.card ≤ 3 * t - 1 := by omega
    rw [cfiSAVal_eq_of_notMem hI' hfiber hwI]
    have hterm : ∀ g : CfiVertex (3 * t) (parityG t),
        cfiSAVal t ht (insert (g, h) I) =
          (∑ A ∈ matchSet t ht w I,
            if g.1 = h.1 ∧ symmDiff g.2.1 (nbrs A g.1) = h.2.1 then (1 : ℝ) else 0) /
            ((twistSet t ht w).card : ℝ) := by
      intro g
      by_cases hg : g.1 = h.1
      · have hcardIns : (insert (g, h) I).card ≤ 3 * t - 1 := by
          have := Finset.card_insert_le (g, h) I
          omega
        have hfibIns : ∀ p ∈ insert (g, h) I, p.1.1 = p.2.1 := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpI
          · exact hg
          · exact hfiber p hpI
        have hwIns : w ∉ (insert (g, h) I).image (·.1.1) := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨p, hp, hpeq⟩
          rcases Finset.mem_insert.mp hp with rfl | hpI
          · exact hwh (hg ▸ hpeq)
          · exact hwI (Finset.mem_image.mpr ⟨p, hpI, hpeq⟩)
        rw [cfiSAVal_eq_of_notMem hcardIns hfibIns hwIns, matchSet_insert, Finset.card_filter,
          Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        simp [hg]
      · have hnotfib : ¬ ∀ p ∈ insert (g, h) I, p.1.1 = p.2.1 :=
          fun hc ↦ hg (hc (g, h) (Finset.mem_insert_self _ _))
        rw [cfiSAVal_eq_zero_of_not_fiber hnotfib]
        simp [hg]
    simp_rw [hterm, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ A ∈ matchSet t ht w I,
        (∑ g : CfiVertex (3 * t) (parityG t),
          if g.1 = h.1 ∧ symmDiff g.2.1 (nbrs A g.1) = h.2.1 then (1 : ℝ) else 0) = 1 := by
      intro A hAF
      have hA : A ∈ twistSet t ht w := (mem_matchSet.mp hAF).1
      have hnotMem : h.1 ∉ symmDiff h.2.1 (nbrs A h.1) := by
        rw [Finset.mem_symmDiff]
        simp [h.2.2.1, notMem_nbrs_self A h.1]
      have hpar : (symmDiff h.2.1 (nbrs A h.1)).card % 2 =
          if parityG t h.1 then 1 else 0 := by
        rw [card_symmDiff_mod_two, Nat.add_mod]
        have hhpar : h.2.1.card % 2 = if parityH t ht h.1 then 1 else 0 := h.2.2.2
        have hApar : (nbrs A h.1).card % 2 =
            if xor (decide (h.1 = baseZero t ht)) (decide (h.1 = w)) then 1 else 0 :=
          (Finset.mem_filter.mp hA).2 h.1
        have hhw : decide (h.1 = w) = false := decide_eq_false hwh
        rw [hhpar, hApar, hhw]
        by_cases h0 : h.1 = baseZero t ht <;> simp [parityH, parityG, h0]
      let g₀ : CfiVertex (3 * t) (parityG t) :=
        ⟨h.1, ⟨symmDiff h.2.1 (nbrs A h.1), hnotMem, hpar⟩⟩
      rw [Finset.sum_eq_single g₀ (fun g _ hne ↦ ?_) (fun hnot ↦ ?_)]
      · simp [g₀]
      · simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro h1 h2
        apply hne
        refine cfiVertex_ext h1 ?_
        have h2' : g.2.1 = symmDiff h.2.1 (nbrs A g.1) := by
          rw [← h2]
          simp
        rw [h2', h1]
      · exact (hnot (Finset.mem_univ g₀)).elim
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [cfiSAVal_eq_zero_of_not_fiber hfiber]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    exact cfiSAVal_eq_zero_of_not_fiber fun hc ↦
      hfiber (fun p hp ↦ hc p (Finset.mem_insert_of_mem hp))

/-- For `t ≥ 1`, the untwisted and singly-twisted CFI graphs over $K_{3t}$ are
`(3 * t - 1)`-Sherali--Adams equivalent. -/
theorem cfiG_sheraliAdamsEquiv (t : ℕ) (ht : 1 ≤ t) :
    SheraliAdamsEquiv (3 * t - 1) (cfiGraph (3 * t) (fun _ ↦ false))
      (cfiGraph (3 * t) (fun v ↦ decide (v = ⟨0, Nat.mul_pos (by decide) ht⟩))) := by
  rw [sheraliAdamsEquiv_def]
  let instFG : Fintype (CfiVertex (3 * t) (parityG t)) := Fintype.ofFinite _
  let instFH : Fintype (CfiVertex (3 * t) (parityH t ht)) := Fintype.ofFinite _
  let instDG : DecidableEq (CfiVertex (3 * t) (parityG t)) := Classical.decEq _
  let instDH : DecidableEq (CfiVertex (3 * t) (parityH t ht)) := Classical.decEq _
  exact ⟨{
    val := cfiSAVal t ht
    nonneg := fun I _ ↦ cfiSAVal_nonneg t ht I
    rowSum := @cfiSAVal_rowSum t ht instFH instDG instDH
    colSum := @cfiSAVal_colSum t ht instFG instDG instDH
    partialIso := cfiSAVal_partialIso t ht
    empty_eq_one := cfiSAVal_empty t ht
  }⟩

end SheraliAdamsUpperBound

section LasserreLowerBound

private lemma mem_of_eq_left {α : Type*} {a b : α} {S : Finset α} (h : a = b) (hb : b ∈ S) :
    a ∈ S :=
  h ▸ hb

private lemma sum_mod_two {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, f x % 2) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih]
    simp [Nat.add_mod]

private lemma nonempty_hom_completeGraph_cfiG (t : ℕ) :
    Nonempty (completeGraph (Fin (3 * t)) →g cfiGraph (3 * t) (parityG t)) := by
  refine ⟨⟨fun i ↦ ⟨i, ∅, Finset.notMem_empty i, by simp [parityG]⟩, ?_⟩⟩
  intro i j hij
  exact ⟨hij, by simp⟩

private lemma isEmpty_hom_completeGraph_cfiH (t : ℕ) (ht : 1 ≤ t) :
    IsEmpty (completeGraph (Fin (3 * t)) →g cfiGraph (3 * t) (parityH t ht)) := by
  refine ⟨fun φ ↦ ?_⟩
  have hinj : Function.Injective (fun i : Fin (3 * t) ↦ (φ i).1) := by
    intro i j hij
    by_contra hne
    have hadj : (cfiGraph (3 * t) (parityH t ht)).Adj (φ i) (φ j) := φ.map_rel hne
    exact hadj.1 hij
  have hbij : Function.Bijective (fun i : Fin (3 * t) ↦ (φ i).1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
  let e : Fin (3 * t) ≃ Fin (3 * t) := Equiv.ofBijective _ hbij
  have he_symm : ∀ u : Fin (3 * t), (φ (e.symm u)).1 = u := fun u ↦ e.apply_symm_apply u
  let K : SimpleGraph (Fin (3 * t)) :=
    { Adj := fun u v ↦ u ≠ v ∧ v ∈ (φ (e.symm u)).2.1
      symm := ⟨fun u v ⟨huv, hmem⟩ ↦ by
        refine ⟨huv.symm, ?_⟩
        have hne : e.symm u ≠ e.symm v := fun hc ↦ huv (e.symm.injective hc)
        have hadj : (cfiGraph (3 * t) (parityH t ht)).Adj (φ (e.symm u)) (φ (e.symm v)) :=
          φ.map_rel hne
        rw [cfiGraph_adj] at hadj
        exact mem_of_eq_left (he_symm u).symm (hadj.2.mp (mem_of_eq_left (he_symm v) hmem))⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hdeg : ∀ u : Fin (3 * t), K.degree u = (φ (e.symm u)).2.1.card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [SimpleGraph.mem_neighborFinset, K]
    refine ⟨fun h ↦ h.2, fun hv ↦ ⟨fun heq ↦ ?_, hv⟩⟩
    exact (φ (e.symm u)).2.2.1 (mem_of_eq_left (he_symm u) (heq ▸ hv))
  have hhandshake : (∑ u : Fin (3 * t), (φ (e.symm u)).2.1.card) % 2 = 0 := by
    have hsum : ∑ u : Fin (3 * t), (φ (e.symm u)).2.1.card = 2 * K.edgeFinset.card := by
      simp_rw [← hdeg]
      exact K.sum_degrees_eq_twice_card_edges
    rw [hsum]
    omega
  have hodd : (∑ u : Fin (3 * t), (φ (e.symm u)).2.1.card) % 2 = 1 := by
    rw [sum_mod_two]
    have hmod : ∀ u : Fin (3 * t),
        (φ (e.symm u)).2.1.card % 2 = if u = baseZero t ht then 1 else 0 := by
      intro u
      refine (φ (e.symm u)).2.2.2.trans ?_
      rw [he_symm u]
      simp [parityH]
    simp_rw [hmod]
    simp
  have hcontra : (0 : ℕ) = 1 := hhandshake.symm.trans hodd
  cases hcontra

/-- For `t ≥ 1`, the untwisted and singly-twisted CFI graphs over $K_{3t}$ are not
`t`-Lasserre equivalent. -/
theorem cfiH_not_lasserreEquiv (t : ℕ) (ht : 1 ≤ t) :
    ¬ LasserreEquiv t (cfiGraph (3 * t) (fun _ ↦ false))
      (cfiGraph (3 * t) (fun v ↦ decide (v = ⟨0, Nat.mul_pos (by decide) ht⟩))) := by
  intro hL
  have hHI : HomIndistSimple (UnderlyingSimple (InLasserre t))
      (cfiGraph (3 * t) (parityG t)) (cfiGraph (3 * t) (parityH t ht)) :=
    (lasserreEquiv_iff_homIndistSimple_inLasserre ht _ _).mp hL
  have hcard := hHI (completeGraph (Fin (3 * t))) (clique3t_mem_underlyingLasserre ht)
  have hfin : Finite (completeGraph (Fin (3 * t)) →g cfiGraph (3 * t) (parityG t)) :=
    Finite.of_injective (fun f : completeGraph (Fin (3 * t)) →g _ ↦ (f : _ → _))
      DFunLike.coe_injective
  have hne : Nonempty (completeGraph (Fin (3 * t)) →g cfiGraph (3 * t) (parityG t)) :=
    nonempty_hom_completeGraph_cfiG t
  have hpos : 0 < Nat.card (completeGraph (Fin (3 * t)) →g cfiGraph (3 * t) (parityG t)) :=
    Nat.card_pos
  have hemp : IsEmpty (completeGraph (Fin (3 * t)) →g cfiGraph (3 * t) (parityH t ht)) :=
    isEmpty_hom_completeGraph_cfiH t ht
  have hzero : Nat.card (completeGraph (Fin (3 * t)) →g cfiGraph (3 * t) (parityH t ht)) = 0 :=
    Nat.card_of_isEmpty
  omega

/-- Theorem `thm:lower-bound` (`arXiv:2302.10538`): for every `t ≥ 1`, there exist finite simple
graphs `G` and `H` such that `G ≃_{3t-1}^{SA} H` and `¬ G ≃_t^L H`. -/
theorem exists_sheraliAdamsEquiv_not_lasserreEquiv (t : ℕ) (ht : 1 ≤ t) :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      SheraliAdamsEquiv (3 * t - 1) G H ∧ ¬ LasserreEquiv t G H :=
  ⟨CfiVertex (3 * t) (fun _ ↦ false),
   CfiVertex (3 * t) (fun v ↦ decide (v = ⟨0, Nat.mul_pos (by decide) ht⟩)),
   inferInstance, inferInstance,
   cfiGraph (3 * t) (fun _ ↦ false),
   cfiGraph (3 * t) (fun v ↦ decide (v = ⟨0, Nat.mul_pos (by decide) ht⟩)),
   cfiG_sheraliAdamsEquiv t ht,
   cfiH_not_lasserreEquiv t ht⟩

/-- Non-vacuous strengthening of Theorem `thm:lower-bound`: both witnessing CFI graphs over
$K_{3t}$ are finite and nonempty. -/
theorem exists_nonempty_sheraliAdamsEquiv_not_lasserreEquiv (t : ℕ) (ht : 1 ≤ t) :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      Nonempty V ∧ Nonempty W ∧ SheraliAdamsEquiv (3 * t - 1) G H ∧ ¬ LasserreEquiv t G H :=
  ⟨CfiVertex (3 * t) (fun _ ↦ false),
   CfiVertex (3 * t) (fun v ↦ decide (v = ⟨0, Nat.mul_pos (by decide) ht⟩)),
   inferInstance, inferInstance,
   cfiGraph (3 * t) (fun _ ↦ false),
   cfiGraph (3 * t) (fun v ↦ decide (v = ⟨0, Nat.mul_pos (by decide) ht⟩)),
   nonempty_cfiVertex (by omega) _,
   nonempty_cfiVertex (by omega) _,
   cfiG_sheraliAdamsEquiv t ht,
   cfiH_not_lasserreEquiv t ht⟩

end LasserreLowerBound

end Papers.arxiv_2302_10538
