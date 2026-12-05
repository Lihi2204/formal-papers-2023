module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets

/-!
# Core definitions for CQA dichotomy of two-atom queries with self-join

This file formalizes the relational schema, facts, primary-key repairs, two-atom conjunctive
queries with self-join, certain answers, the greedy fixpoint algorithm `Cert_k`, two-way
deterministic queries, tripaths and nice tripaths, the solution graph `G(D, q)`, quasi-cliques,
and the bipartite matching algorithm from Padmanabha, Segoufin, and Sirangelo (`arXiv:2309.12059`),
together with canonical binary Turing-machine encodings via `CslibFrontier`.

## Main definitions

* `Schema`, `Atom`, `Fact`, `Database`, `Query`: relational schema `[k, l]`, terms, finite
  databases, and two-atom Boolean conjunctive queries `q = AB`.
* `KeyEq`, `Consistent`, `IsRepair`, `Certain`: primary-key blocks, repairs, and certain answers.
* `NonRedundant`, `TwoWayDet`, `ZigZag`: syntactic and semantic query classes.
* `DeltaK`, `CertK`: the greedy `k`-set fixpoint algorithm `C_q^k`.
* `Tripath`, `NiceTripath`, `AdmitsForkTripath`, `AdmitsTriangleTripath`: tripath structures.
* `SolGraph`, `IsQuasiClique`, `IsCliqueDatabase`, `IsCliqueQuery`, `Matching`: solution graph
  and bipartite matching over-approximation.
* `encFact`, `encDB`, `CertainLang`, `SjfCertainLang`: encodings and decision languages.
-/

public section

namespace Papers.arxiv_2309_12059

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Schema, terms, facts, and databases -/

/-- A single-relation schema with signature `[k, l]`, where `k ≥ 1` is the arity and the first
`l ≤ k` positions form the primary key. -/
@[ext]
structure Schema where
  /-- Total arity `k` of the relation symbol `R`. -/
  arity : ℕ
  /-- Number `l` of primary-key positions (the first `l` positions). -/
  keyArity : ℕ
  /-- The relation has arity at least 1. -/
  arity_pos : 0 < arity
  /-- The key positions are a prefix of all positions. -/
  keyArity_le : keyArity ≤ arity

/-- The key-tuple cardinality bound `κ = l^l` for a schema of key arity `l`. -/
@[expose] def Schema.kappa (S : Schema) : ℕ :=
  S.keyArity ^ S.keyArity

theorem Schema.kappa_eq_pow (S : Schema) : S.kappa = S.keyArity ^ S.keyArity := rfl

/-- The parameter `k = 2^(2κ + 1) + κ - 1` used in `Cert_k` for tripath-free databases. -/
@[expose] def Schema.certBound (S : Schema) : ℕ :=
  2 ^ (2 * S.kappa + 1) + S.kappa - 1

theorem Schema.certBound_eq_pow (S : Schema) :
    S.certBound = 2 ^ (2 * S.kappa + 1) + S.kappa - 1 := rfl

/-- An atom of arity `k` over the infinite variable supply `ℕ`. -/
abbrev Atom (k : ℕ) := Fin k → ℕ

/-- A fact of arity `k` over domain `α`. -/
abbrev Fact (α : Type*) (k : ℕ) := Fin k → α

/-- A finite database of facts of arity `k` over domain `α`. -/
abbrev Database (α : Type*) (k : ℕ) := Finset (Fact α k)

/-- The primary-key tuple `bkey(a)` consisting of the first `l` entries of a fact or atom. -/
@[expose] def bkey {α : Type*} (S : Schema) (t : Fin S.arity → α) : Fin S.keyArity → α :=
  fun i => t ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩

theorem bkey_apply {α : Type*} (S : Schema) (t : Fin S.arity → α) (i : Fin S.keyArity) :
    bkey S t i = t ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ := rfl

@[simp] theorem bkey_comp {α β : Type*} (S : Schema) (f : α → β) (t : Fin S.arity → α) :
    bkey S (f ∘ t) = f ∘ bkey S t := rfl

/-- The set `key(a)` of elements occurring in the primary-key positions of a fact or atom. -/
@[expose] def key {α : Type*} [DecidableEq α] (S : Schema) (t : Fin S.arity → α) : Finset α :=
  Finset.univ.image (bkey S t)

theorem mem_key_iff {α : Type*} [DecidableEq α] {S : Schema} {t : Fin S.arity → α} {x : α} :
    x ∈ key S t ↔ ∃ i : Fin S.keyArity, bkey S t i = x := by
  simp [key]

theorem key_eq_image_bkey {α : Type*} [DecidableEq α] (S : Schema) (t : Fin S.arity → α) :
    key S t = Finset.univ.image (bkey S t) := rfl

theorem key_map_comp {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Schema) (f : α → β)
    (t : Fin S.arity → α) : key S (f ∘ t) = (key S t).image f := by
  ext x
  simp only [mem_key_iff, Finset.mem_image, bkey_comp, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨bkey S t i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩

/-- The set `vars(A)` (or `adom(a)`) of all elements occurring in a term. -/
@[expose] def termSet {α : Type*} [DecidableEq α] {k : ℕ} (t : Fin k → α) : Finset α :=
  Finset.univ.image t

/-- Active domain of a single fact. -/
abbrev adom {α : Type*} [DecidableEq α] {k : ℕ} (a : Fact α k) : Finset α :=
  termSet a

/-- Variables occurring in an atom. -/
abbrev vars {k : ℕ} (A : Atom k) : Finset ℕ :=
  termSet A

/-- Two terms are key-equal (`a ~ b`) if they agree on all primary-key positions. -/
@[expose] def KeyEq {α : Type*} (S : Schema) (a b : Fin S.arity → α) : Prop :=
  bkey S a = bkey S b

instance {α : Type*} [DecidableEq α] (S : Schema) : DecidableRel (KeyEq (α := α) S) :=
  fun a b => inferInstanceAs (Decidable (bkey S a = bkey S b))

theorem KeyEq.refl {α : Type*} {S : Schema} (a : Fin S.arity → α) : KeyEq S a a := rfl

theorem KeyEq.symm {α : Type*} {S : Schema} {a b : Fin S.arity → α} (h : KeyEq S a b) :
    KeyEq S b a := Eq.symm h

theorem KeyEq.trans {α : Type*} {S : Schema} {a b c : Fin S.arity → α}
    (h₁ : KeyEq S a b) (h₂ : KeyEq S b c) : KeyEq S a c := Eq.trans h₁ h₂

theorem keyEq_iff_bkey_eq {α : Type*} {S : Schema} {a b : Fin S.arity → α} :
    KeyEq S a b ↔ bkey S a = bkey S b := Iff.rfl

theorem KeyEq.bkey_eq {α : Type*} {S : Schema} {a b : Fin S.arity → α} (h : KeyEq S a b) :
    bkey S a = bkey S b := h

theorem KeyEq.of_bkey_eq {α : Type*} {S : Schema} {a b : Fin S.arity → α}
    (h : bkey S a = bkey S b) : KeyEq S a b := h

theorem KeyEq.map {α β : Type*} {S : Schema} (f : α → β) {a b : Fin S.arity → α}
    (h : KeyEq S a b) : KeyEq S (f ∘ a) (f ∘ b) := congrArg (f ∘ ·) h

theorem KeyEq.key_eq {α : Type*} [DecidableEq α] {S : Schema} {a b : Fin S.arity → α}
    (h : KeyEq S a b) : key S a = key S b := by
  unfold key KeyEq at *
  rw [h]

theorem key_subset_termSet {α : Type*} [DecidableEq α] (S : Schema) (t : Fin S.arity → α) :
    key S t ⊆ termSet t := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
  exact Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩, Finset.mem_univ _, rfl⟩

/-- A database is consistent if it contains no two distinct key-equal facts. -/
@[expose] def Consistent {α : Type*} (S : Schema) (D : Database α S.arity) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, KeyEq S a b → a = b

theorem consistent_iff {α : Type*} {S : Schema} {D : Database α S.arity} :
    Consistent S D ↔ ∀ a ∈ D, ∀ b ∈ D, KeyEq S a b → a = b := Iff.rfl

instance {α : Type*} [DecidableEq α] (S : Schema) (D : Database α S.arity) :
    Decidable (Consistent S D) :=
  inferInstanceAs (Decidable (∀ a ∈ D, ∀ b ∈ D, KeyEq S a b → a = b))

/-- The block of `D` with key tuple `κ`. -/
@[expose] def blockByKey {α : Type*} [DecidableEq α] (S : Schema) (D : Database α S.arity)
    (κ : Fin S.keyArity → α) : Database α S.arity :=
  D.filter fun a => bkey S a = κ

theorem mem_blockByKey_iff {α : Type*} [DecidableEq α] {S : Schema} {D : Database α S.arity}
    {κ : Fin S.keyArity → α} {a : Fact α S.arity} :
    a ∈ blockByKey S D κ ↔ a ∈ D ∧ bkey S a = κ := by
  simp [blockByKey]

/-- The block of `D` containing all facts key-equal to `a`. -/
@[expose] def blockOf {α : Type*} [DecidableEq α] (S : Schema) (D : Database α S.arity)
    (a : Fact α S.arity) : Database α S.arity :=
  blockByKey S D (bkey S a)

/-- The set of key tuples appearing in a database `D`. -/
@[expose] def blockKeys {α : Type*} [DecidableEq α] (S : Schema) (D : Database α S.arity) :
    Finset (Fin S.keyArity → α) :=
  D.image (bkey S)

/-- A repair of `D` is a `⊆`-maximal consistent subset of `D`. -/
@[expose] def IsRepair {α : Type*} (S : Schema) (D r : Database α S.arity) : Prop :=
  r ⊆ D ∧ Consistent S r ∧ ∀ s, r ⊆ s → s ⊆ D → Consistent S s → s = r

theorem isRepair_iff {α : Type*} {S : Schema} {D r : Database α S.arity} :
    IsRepair S D r ↔
      r ⊆ D ∧ Consistent S r ∧ ∀ a ∈ D, ∃ b ∈ r, KeyEq S a b := by
  classical
  constructor
  · rintro ⟨hrD, hcon, hmax⟩
    refine ⟨hrD, hcon, fun a haD => ?_⟩
    by_contra hno
    push Not at hno
    have hcon' : Consistent S (insert a r) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxr <;>
        rcases Finset.mem_insert.mp hy with rfl | hyr
      · rfl
      · exact absurd hxy (hno y hyr)
      · exact absurd hxy.symm (hno x hxr)
      · exact hcon x hxr y hyr hxy
    have heq := hmax (insert a r) (Finset.subset_insert a r)
      (Finset.insert_subset haD hrD) hcon'
    have har : a ∈ r := heq ▸ Finset.mem_insert_self a r
    exact hno a har (KeyEq.refl a)
  · rintro ⟨hrD, hcon, hcov⟩
    refine ⟨hrD, hcon, fun s hrs hsD hscon => Finset.Subset.antisymm ?_ hrs⟩
    intro a has
    obtain ⟨b, hbr, hab⟩ := hcov a (hsD has)
    have : a = b := hscon a has b (hrs hbr) hab
    exact this ▸ hbr

instance {α : Type*} [DecidableEq α] (S : Schema) (D r : Database α S.arity) :
    Decidable (IsRepair S D r) :=
  decidable_of_iff' _ isRepair_iff

/-- Replacing a fact `a` in a repair `r` by a key-equal fact `a'`. -/
@[expose] def replaceFact {α : Type*} [DecidableEq α] {k : ℕ} (r : Database α k)
    (a a' : Fact α k) : Database α k :=
  insert a' (r.erase a)

theorem isRepair_replaceFact {α : Type*} [DecidableEq α] {S : Schema} {D r : Database α S.arity}
    (hr : IsRepair S D r) {a a' : Fact α S.arity} (ha : a ∈ r) (ha' : a' ∈ D)
    (heq : KeyEq S a a') : IsRepair S D (replaceFact r a a') := by
  rw [isRepair_iff] at hr ⊢
  rcases hr with ⟨hrD, hcon, hcov⟩
  refine ⟨Finset.insert_subset ha' ((Finset.erase_subset a r).trans hrD), ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxr <;>
      rcases Finset.mem_insert.mp hy with rfl | hyr
    · rfl
    · have hy' := Finset.mem_of_mem_erase hyr
      have hya : y = a := hcon y hy' a ha (hxy.symm.trans heq.symm)
      exact absurd hya (Finset.ne_of_mem_erase hyr)
    · have hx' := Finset.mem_of_mem_erase hxr
      have hxa : x = a := hcon x hx' a ha (hxy.trans heq.symm)
      exact absurd hxa (Finset.ne_of_mem_erase hxr)
    · exact hcon x (Finset.mem_of_mem_erase hxr) y (Finset.mem_of_mem_erase hyr) hxy
  · intro x hxD
    obtain ⟨b, hbr, hxb⟩ := hcov x hxD
    by_cases hba : b = a
    · exact ⟨a', Finset.mem_insert_self _ _, hxb.trans (hba ▸ heq)⟩
    · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hba, hbr⟩), hxb⟩

/-- Every consistent subset of a database extends to a repair. -/
theorem exists_repair_supset {α : Type*} {S : Schema}
    {D s : Database α S.arity} (hsD : s ⊆ D) (hcon : Consistent S s) :
    ∃ r, s ⊆ r ∧ IsRepair S D r := by
  classical
  have hne : (D.powerset.filter fun r => s ⊆ r ∧ Consistent S r).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsD, Finset.Subset.rfl, hcon⟩⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  rcases Finset.mem_filter.mp hr with ⟨hrD, hsr, hrcon⟩
  refine ⟨r, hsr, Finset.mem_powerset.mp hrD, hrcon, fun t hrt htD htcon => ?_⟩
  have htmem : t ∈ D.powerset.filter fun r => s ⊆ r ∧ Consistent S r :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr htD, hsr.trans hrt, htcon⟩
  exact (Finset.eq_of_subset_of_card_le hrt (hmax t htmem)).symm

/-! ### Queries, satisfaction, solutions, and certain answers -/

/-- A two-atom Boolean conjunctive query `q = A ∧ B` over schema `S`. -/
@[ext]
structure Query (S : Schema) where
  /-- First atom `A`. -/
  atomA : Atom S.arity
  /-- Second atom `B`. -/
  atomB : Atom S.arity

/-- Swapping the two atoms of a query `q = AB` to obtain `BA`. -/
@[expose] def Query.swap {S : Schema} (q : Query S) : Query S :=
  ⟨q.atomB, q.atomA⟩

/-- A single fact `a` matches an atom `A` if there is a valuation `μ` with `μ ∘ A = a`. -/
@[expose] def MatchesAtom {α : Type*} {S : Schema} (A : Atom S.arity) (a : Fact α S.arity) : Prop :=
  ∃ μ : ℕ → α, ∀ i : Fin S.arity, μ (A i) = a i

theorem matchesAtom_iff {α : Type*} {S : Schema} {A : Atom S.arity} {a : Fact α S.arity} :
    MatchesAtom A a ↔ ∀ i j : Fin S.arity, A i = A j → a i = a j := by
  constructor
  · rintro ⟨μ, hμ⟩ i j hij
    rw [← hμ i, ← hμ j, hij]
  · intro h
    classical
    refine ⟨fun v => if hv : ∃ i, A i = v then a hv.choose else a ⟨0, S.arity_pos⟩, fun i => ?_⟩
    have hex : ∃ j, A j = A i := ⟨i, rfl⟩
    simp only [dite_eq_left, hex]
    exact h hex.choose i hex.choose_spec

instance {α : Type*} [DecidableEq α] {S : Schema} (A : Atom S.arity) (a : Fact α S.arity) :
    Decidable (MatchesAtom A a) :=
  decidable_of_iff' _ matchesAtom_iff

/-- A pair of facts `(a, b)` forms an ordered solution `q(a, b)` to `q = AB`. -/
@[expose] def MatchesPair {α : Type*} {S : Schema} (q : Query S) (a b : Fact α S.arity) : Prop :=
  ∃ μ : ℕ → α, (∀ i, μ (q.atomA i) = a i) ∧ (∀ i, μ (q.atomB i) = b i)

theorem matchesPair_iff {α : Type*} {S : Schema} {q : Query S} {a b : Fact α S.arity} :
    MatchesPair q a b ↔
      (∀ i j, q.atomA i = q.atomA j → a i = a j) ∧
      (∀ i j, q.atomB i = q.atomB j → b i = b j) ∧
      (∀ i j, q.atomA i = q.atomB j → a i = b j) := by
  constructor
  · rintro ⟨μ, hA, hB⟩
    refine ⟨fun i j h => by rw [← hA i, ← hA j, h],
      fun i j h => by rw [← hB i, ← hB j, h],
      fun i j h => by rw [← hA i, ← hB j, h]⟩
  · rintro ⟨hAA, hBB, hAB⟩
    classical
    let d : α := a ⟨0, S.arity_pos⟩
    refine ⟨fun v =>
      if h1 : ∃ i, q.atomA i = v then a h1.choose
      else if h2 : ∃ j, q.atomB j = v then b h2.choose
      else d, fun i => ?_, fun j => ?_⟩
    · have hex : ∃ i', q.atomA i' = q.atomA i := ⟨i, rfl⟩
      simp only [dite_eq_left, hex]
      exact hAA hex.choose i hex.choose_spec
    · by_cases h1 : ∃ i, q.atomA i = q.atomB j
      · simp only [dite_eq_left, h1]
        exact hAB h1.choose j h1.choose_spec
      · have h2 : ∃ j', q.atomB j' = q.atomB j := ⟨j, rfl⟩
        simp only [h1, dite_false, h2, dite_true]
        exact hBB h2.choose j h2.choose_spec

instance {α : Type*} [DecidableEq α] {S : Schema} (q : Query S) (a b : Fact α S.arity) :
    Decidable (MatchesPair q a b) :=
  decidable_of_iff' _ matchesPair_iff

/-- Two facts form an unordered solution `q{a, b}`, i.e. `q(a, b)` or `q(b, a)`. -/
@[expose] def MatchesUnord {α : Type*} {S : Schema} (q : Query S) (a b : Fact α S.arity) : Prop :=
  MatchesPair q a b ∨ MatchesPair q b a

theorem matchesUnord_iff {α : Type*} {S : Schema} {q : Query S} {a b : Fact α S.arity} :
    MatchesUnord q a b ↔ MatchesPair q a b ∨ MatchesPair q b a := Iff.rfl

@[simp] theorem Query.swap_atomA {S : Schema} (q : Query S) : q.swap.atomA = q.atomB := rfl

@[simp] theorem Query.swap_atomB {S : Schema} (q : Query S) : q.swap.atomB = q.atomA := rfl

@[simp] theorem Query.swap_swap {S : Schema} (q : Query S) : q.swap.swap = q := by
  cases q; rfl

instance {α : Type*} [DecidableEq α] {S : Schema} (q : Query S) (a b : Fact α S.arity) :
    Decidable (MatchesUnord q a b) :=
  inferInstanceAs (Decidable (MatchesPair q a b ∨ MatchesPair q b a))

theorem MatchesUnord.symm {α : Type*} {S : Schema} {q : Query S} {a b : Fact α S.arity}
    (h : MatchesUnord q a b) : MatchesUnord q b a :=
  h.elim Or.inr Or.inl

theorem matchesPair_swap_iff {α : Type*} {S : Schema} {q : Query S} {a b : Fact α S.arity} :
    MatchesPair q.swap a b ↔ MatchesPair q b a := by
  simp [MatchesPair, Query.swap, and_comm]

theorem matchesPair_map {α β : Type*} {S : Schema} {q : Query S} (f : α → β)
    {a b : Fact α S.arity} (h : MatchesPair q a b) :
    MatchesPair q (f ∘ a) (f ∘ b) := by
  rcases h with ⟨μ, hA, hB⟩
  exact ⟨f ∘ μ, fun i => by simp [hA i], fun i => by simp [hB i]⟩

/-- A database `D` satisfies `q = AB` if there exist `a, b ∈ D` with `q(a, b)`. -/
@[expose] def Satisfies {α : Type*} {S : Schema} (q : Query S) (D : Database α S.arity) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, MatchesPair q a b

theorem satisfies_iff {α : Type*} {S : Schema} {q : Query S} {D : Database α S.arity} :
    Satisfies q D ↔ ∃ a ∈ D, ∃ b ∈ D, MatchesPair q a b := Iff.rfl

instance {α : Type*} [DecidableEq α] {S : Schema} (q : Query S) (D : Database α S.arity) :
    Decidable (Satisfies q D) :=
  inferInstanceAs (Decidable (∃ a ∈ D, ∃ b ∈ D, MatchesPair q a b))

/-- The finite set `q(D)` of ordered solution pairs `(a, b)` of `q` in `D`. -/
@[expose] def Solutions {α : Type*} [DecidableEq α] {S : Schema} (q : Query S)
    (D : Database α S.arity) : Finset (Fact α S.arity × Fact α S.arity) :=
  (D ×ˢ D).filter fun p => MatchesPair q p.1 p.2

theorem mem_solutions {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {D : Database α S.arity} {p : Fact α S.arity × Fact α S.arity} :
    p ∈ Solutions q D ↔ p.1 ∈ D ∧ p.2 ∈ D ∧ MatchesPair q p.1 p.2 := by
  simp [Solutions, and_assoc]

theorem satisfies_iff_solutions_nonempty {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {D : Database α S.arity} : Satisfies q D ↔ (Solutions q D).Nonempty := by
  simp [Satisfies, Finset.Nonempty, mem_solutions]

/-- A query `q` is certain for `D` if every repair of `D` satisfies `q`. -/
@[expose] def Certain {α : Type*} {S : Schema} (q : Query S) (D : Database α S.arity) : Prop :=
  ∀ r, IsRepair S D r → Satisfies q r

theorem certain_iff {α : Type*} {S : Schema} {q : Query S} {D : Database α S.arity} :
    Certain q D ↔ ∀ r, IsRepair S D r → Satisfies q r := Iff.rfl

theorem certain_swap_iff {α : Type*} {S : Schema} {q : Query S} {D : Database α S.arity} :
    Certain q.swap D ↔ Certain q D := by
  constructor <;> intro h r hr <;> rcases h r hr with ⟨a, ha, b, hb, hab⟩
  · exact ⟨b, hb, a, ha, matchesPair_swap_iff.mp hab⟩
  · exact ⟨b, hb, a, ha, matchesPair_swap_iff.mpr hab⟩

/-! ### Non-redundancy, two-way determinism, and zig-zag property -/

/-- A query `q = AB` is non-redundant (not equivalent over consistent databases to a single atom)
when `bkey(A) ≠ bkey(B)` and neither atom has a query-folding homomorphism from the other. -/
@[expose] def NonRedundant {S : Schema} (q : Query S) : Prop :=
  bkey S q.atomA ≠ bkey S q.atomB ∧
  (¬∃ h : ℕ → ℕ, (∀ i, h (q.atomA i) = q.atomA i) ∧ (∀ i, h (q.atomB i) = q.atomA i)) ∧
  (¬∃ h : ℕ → ℕ, (∀ i, h (q.atomA i) = q.atomB i) ∧ (∀ i, h (q.atomB i) = q.atomB i))

theorem nonRedundant_iff {S : Schema} {q : Query S} :
    NonRedundant q ↔
      bkey S q.atomA ≠ bkey S q.atomB ∧
      (¬∃ h : ℕ → ℕ, (∀ i, h (q.atomA i) = q.atomA i) ∧ (∀ i, h (q.atomB i) = q.atomA i)) ∧
      (¬∃ h : ℕ → ℕ, (∀ i, h (q.atomA i) = q.atomB i) ∧ (∀ i, h (q.atomB i) = q.atomB i)) :=
  Iff.rfl

/-- A query `q = AB` is two-way deterministic (`2way-det`) if neither key is contained in the
other, while each atom's key is contained in the other atom's variables. -/
@[expose] def TwoWayDet {S : Schema} (q : Query S) : Prop :=
  ¬(key S q.atomA ⊆ key S q.atomB) ∧
  ¬(key S q.atomB ⊆ key S q.atomA) ∧
  key S q.atomA ⊆ vars q.atomB ∧
  key S q.atomB ⊆ vars q.atomA

theorem TwoWayDet.swap {S : Schema} {q : Query S} (hq : TwoWayDet q) : TwoWayDet q.swap :=
  ⟨hq.2.1, hq.1, hq.2.2.2, hq.2.2.1⟩

/-- The zig-zag property (`main.tex:568-571`): if `a ≁ c`, `a ≠ b`, `b ~ b'`, `q(a, b)`, and
`q(c, b')`, then `q(a, b')`. -/
@[expose] def ZigZag {S : Schema} (q : Query S) : Prop :=
  ∀ {α : Type*} (a b b' c : Fact α S.arity),
    ¬KeyEq S a c → a ≠ b → KeyEq S b b' →
    MatchesPair q a b → MatchesPair q c b' → MatchesPair q a b'

/-! ### Self-join-free query `sjf(q)` -/

/-- A two-relation database `(D₁, D₂)` satisfies `sjf(q)` if there exist `a ∈ D₁, b ∈ D₂` with
`q(a, b)`. -/
@[expose] def SjfSatisfies {α : Type*} {S : Schema} (q : Query S)
    (D₁ D₂ : Database α S.arity) : Prop :=
  ∃ a ∈ D₁, ∃ b ∈ D₂, MatchesPair q a b

/-- `sjf(q)` is certain for `(D₁, D₂)` if every pair of repairs `(r₁, r₂)` satisfies `sjf(q)`. -/
@[expose] def SjfCertain {α : Type*} {S : Schema} (q : Query S)
    (D₁ D₂ : Database α S.arity) : Prop :=
  ∀ r₁ r₂, IsRepair S D₁ r₁ → IsRepair S D₂ r₂ → SjfSatisfies q r₁ r₂

theorem sjfCertain_iff {α : Type*} {S : Schema} {q : Query S} {D₁ D₂ : Database α S.arity} :
    SjfCertain q D₁ D₂ ↔ ∀ r₁ r₂, IsRepair S D₁ r₁ → IsRepair S D₂ r₂ → SjfSatisfies q r₁ r₂ :=
  Iff.rfl

/-! ### Greedy fixpoint algorithm `Cert_k` and `Δ_k(q, D)` -/

/-- A subset `K ⊆ D` is a `k`-set if `|K| ≤ k` and `K` is consistent (at most one fact per block).
-/
@[expose] def IsKSet {α : Type*} (S : Schema) (k : ℕ) (D K : Database α S.arity) : Prop :=
  K ⊆ D ∧ K.card ≤ k ∧ Consistent S K

/-- The inductive fixpoint set `Δ_k(q, D)` of `k`-sets (`main.tex:519-524`). -/
inductive DeltaK {α : Type*} [DecidableEq α] {S : Schema} (q : Query S) (k : ℕ)
    (D : Database α S.arity) : Database α S.arity → Prop where
  | base {K : Database α S.arity} :
      IsKSet S k D K → Satisfies q K → DeltaK q k D K
  | step {K : Database α S.arity} (κ : Fin S.keyArity → α)
      (f : Fact α S.arity → Database α S.arity) :
      IsKSet S k D K →
      κ ∈ blockKeys S D →
      (∀ u ∈ blockByKey S D κ, f u ⊆ insert u K) →
      (∀ u ∈ blockByKey S D κ, DeltaK q k D (f u)) →
      DeltaK q k D K

/-- The greedy fixpoint algorithm `C_q^k` accepts `D` iff `∅ ∈ Δ_k(q, D)`. -/
@[expose] def CertK {α : Type*} [DecidableEq α] {S : Schema} (q : Query S) (k : ℕ)
    (D : Database α S.arity) : Prop :=
  DeltaK q k D ∅

theorem certK_iff {α : Type*} [DecidableEq α] {S : Schema} {q : Query S} {k : ℕ}
    {D : Database α S.arity} : CertK q k D ↔ DeltaK q k D ∅ := Iff.rfl

/-- Convenience constructor for `DeltaK.step` from an existential witness per block element. -/
theorem DeltaK.step_of_exists {α : Type*} [DecidableEq α] {S : Schema} {q : Query S} {k : ℕ}
    {D K : Database α S.arity} (κ : Fin S.keyArity → α) (hK : IsKSet S k D K)
    (hκ : κ ∈ blockKeys S D)
    (hstep : ∀ u ∈ blockByKey S D κ, ∃ K', K' ⊆ insert u K ∧ DeltaK q k D K') :
    DeltaK q k D K := by
  classical
  refine DeltaK.step κ (fun u => if hu : u ∈ blockByKey S D κ then (hstep u hu).choose else ∅)
    hK hκ (fun u hu => ?_) (fun u hu => ?_)
  · simp only [dite_eq_left, hu]
    exact (hstep u hu).choose_spec.1
  · simp only [dite_eq_left, hu]
    exact (hstep u hu).choose_spec.2

/-- Soundness invariant of `Δ_k`: every repair containing `K ∈ Δ_k(q, D)` satisfies `q`. -/
theorem DeltaK.satisfies_of_subset_repair {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {k : ℕ} {D K : Database α S.arity} (hK : DeltaK q k D K) {r : Database α S.arity}
    (hr : IsRepair S D r) (hKr : K ⊆ r) : Satisfies q r := by
  induction hK with
  | base _ hsat =>
    rcases hsat with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, hKr ha, b, hKr hb, hab⟩
  | step κ f _ hκ hsub _ ih =>
    rcases Finset.mem_image.mp hκ with ⟨d, hdD, rfl⟩
    obtain ⟨u, hur, hdu⟩ := (isRepair_iff.mp hr).2.2 d hdD
    have huB : u ∈ blockByKey S D (bkey S d) :=
      Finset.mem_filter.mpr ⟨(isRepair_iff.mp hr).1 hur, hdu.symm⟩
    exact ih u huB ((hsub u huB).trans (Finset.insert_subset hur hKr))

/-- `Cert_k` is always an under-approximation of `Certain`. -/
theorem CertK.certain {α : Type*} [DecidableEq α] {S : Schema} {q : Query S} {k : ℕ}
    {D : Database α S.arity} (h : CertK q k D) : Certain q D :=
  fun _ hr => h.satisfies_of_subset_repair hr (Finset.empty_subset _)

theorem DeltaK.isKSet {α : Type*} [DecidableEq α] {S : Schema} {q : Query S} {k : ℕ}
    {D K : Database α S.arity} (h : DeltaK q k D K) : IsKSet S k D K := by
  cases h with
  | base hK _ => exact hK
  | step _ _ hK _ _ _ => exact hK

/-- Upward closure of `Δ_k` among `k`-sets (whenever `D` is nonempty, which holds if `Δ_k` is). -/
theorem DeltaK.mono_kSet {α : Type*} [DecidableEq α] {S : Schema} {q : Query S} {k : ℕ}
    {D K K' : Database α S.arity} (hK : DeltaK q k D K) (hsub : K ⊆ K')
    (hK' : IsKSet S k D K') : DeltaK q k D K' := by
  have hne : (blockKeys S D).Nonempty := by
    cases hK with
    | base hks hsat =>
      rcases hsat with ⟨a, ha, -⟩
      exact ⟨bkey S a, Finset.mem_image.mpr ⟨a, hks.1 ha, rfl⟩⟩
    | step κ _ _ hκ _ _ => exact ⟨κ, hκ⟩
  obtain ⟨κ, hκ⟩ := hne
  exact DeltaK.step κ (fun _ => K) hK' hκ
    (fun u _ => hsub.trans (Finset.subset_insert u K'))
    (fun _ _ => hK)

/-- Monotonicity of `Δ_k` in the parameter `k`. -/
theorem DeltaK.mono_k {α : Type*} [DecidableEq α] {S : Schema} {q : Query S} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) {D K : Database α S.arity} (h : DeltaK q k₁ D K) : DeltaK q k₂ D K := by
  induction h with
  | base hK hsat => exact DeltaK.base ⟨hK.1, hK.2.1.trans hle, hK.2.2⟩ hsat
  | step κ f hK hκ hsub _ ih =>
    exact DeltaK.step κ f ⟨hK.1, hK.2.1.trans hle, hK.2.2⟩ hκ hsub ih

/-- `rkey(a, r) = {c ∈ r | key(c) ⊆ key(a)}` (`main.tex:860`). -/
@[expose] def rkey {α : Type*} [DecidableEq α] (S : Schema) (a : Fact α S.arity)
    (r : Database α S.arity) : Database α S.arity :=
  r.filter fun c => key S c ⊆ key S a

/-- The cardinality of `rkey(a, r)` in any consistent repair is at most `κ = l^l`. -/
theorem card_rkey_le_kappa {α : Type*} [DecidableEq α] {S : Schema} {r : Database α S.arity}
    (hcon : Consistent S r) (a : Fact α S.arity) : (rkey S a r).card ≤ S.kappa := by
  classical
  have hinj : Set.InjOn (bkey S) (rkey S a r : Set (Fact α S.arity)) := by
    intro c hc d hd hcd
    exact hcon c (Finset.mem_filter.mp hc).1 d (Finset.mem_filter.mp hd).1 hcd
  have hcard1 : (rkey S a r).card = ((rkey S a r).image (bkey S)).card :=
    (Finset.card_image_of_injOn hinj).symm
  rw [hcard1]
  let target : Finset (Fin S.keyArity → α) :=
    Fintype.piFinset fun _ : Fin S.keyArity => key S a
  have hsub : (rkey S a r).image (bkey S) ⊆ target := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨c, hc, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact (Finset.mem_filter.mp hc).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  calc
    ((rkey S a r).image (bkey S)).card ≤ target.card := Finset.card_le_card hsub
    _ = (key S a).card ^ S.keyArity := by
      simp [target]
    _ ≤ S.keyArity ^ S.keyArity := by
      apply Nat.pow_le_pow_left
      calc
        (key S a).card ≤ (Finset.univ : Finset (Fin S.keyArity)).card := Finset.card_image_le
        _ = S.keyArity := by simp

/-! ### Branching facts, forks, triangles, `g(e)`, and tripaths -/

/-- A triple `(d, e, f)` is branching if `d, e, f` lie in three distinct blocks with `q(d, e)` and
`q(e, f)`. -/
@[expose] def IsBranching {α : Type*} {S : Schema} (q : Query S) (d e f : Fact α S.arity) : Prop :=
  MatchesPair q d e ∧ MatchesPair q e f ∧
  ¬KeyEq S d e ∧ ¬KeyEq S e f ∧ ¬KeyEq S d f

/-- A branching triple `(d, e, f)` forms a triangle if additionally `q(f, d)` holds. -/
@[expose] def IsTriangle {α : Type*} {S : Schema} (q : Query S) (d e f : Fact α S.arity) : Prop :=
  IsBranching q d e f ∧ MatchesPair q f d

/-- A branching triple `(d, e, f)` forms a fork if `¬q(f, d)`. -/
@[expose] def IsFork {α : Type*} {S : Schema} (q : Query S) (d e f : Fact α S.arity) : Prop :=
  IsBranching q d e f ∧ ¬MatchesPair q f d

/-- The key-set `g(e)` associated to a branching triple `(d, e, f)` (`main.tex:671-679`). -/
@[expose] def gSet {α : Type*} [DecidableEq α] (S : Schema) (d e f : Fact α S.arity) : Finset α :=
  if key S d ⊆ key S e ∧ ¬(key S f ⊆ key S e) then key S d
  else if ¬(key S d ⊆ key S e) ∧ key S f ⊆ key S e then key S f
  else if key S d ⊆ key S f ∧ key S f ⊆ key S e then key S d
  else if key S f ⊆ key S d ∧ key S d ⊆ key S e then key S f
  else key S e

theorem gSet_subset_key_e {α : Type*} [DecidableEq α] (S : Schema) (d e f : Fact α S.arity) :
    gSet S d e f ⊆ key S e := by
  unfold gSet
  split_ifs with h1 h2 h3 h4
  · exact h1.1
  · exact h2.2
  · exact h3.1.trans h3.2
  · exact h4.1.trans h4.2
  · exact Finset.Subset.rfl

theorem gSet_mem_triple {α : Type*} [DecidableEq α] (S : Schema) (d e f : Fact α S.arity) :
    gSet S d e f = key S d ∨ gSet S d e f = key S e ∨ gSet S d e f = key S f := by
  unfold gSet
  split_ifs <;> simp

theorem gSet_symm_df {α : Type*} [DecidableEq α] (S : Schema) (d e f : Fact α S.arity) :
    gSet S f e d = gSet S d e f := by
  unfold gSet
  by_cases hde : key S d ⊆ key S e <;>
  by_cases hfe : key S f ⊆ key S e <;>
  by_cases hdf : key S d ⊆ key S f <;>
  by_cases hfd : key S f ⊆ key S d <;>
  simp only [hde, hfe, hdf, hfd, and_self, and_true, and_false, not_true_eq_false,
    not_false_eq_true, ↓reduceIte]
  exact Finset.Subset.antisymm hfd hdf

theorem gSet_map_of_key_sub_iff {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Schema)
    (φ : α → β) {d e f : Fact α S.arity}
    (hde : key S (φ ∘ d) ⊆ key S (φ ∘ e) ↔ key S d ⊆ key S e)
    (hfe : key S (φ ∘ f) ⊆ key S (φ ∘ e) ↔ key S f ⊆ key S e)
    (hdf : key S (φ ∘ d) ⊆ key S (φ ∘ f) ↔ key S d ⊆ key S f)
    (hfd : key S (φ ∘ f) ⊆ key S (φ ∘ d) ↔ key S f ⊆ key S d) :
    gSet S (φ ∘ d) (φ ∘ e) (φ ∘ f) = (gSet S d e f).image φ := by
  unfold gSet
  simp only [hde, hfe, hdf, hfd]
  split_ifs <;> exact key_map_comp S φ _

theorem gSet_eq_key_d_of_sub_not_sub {α : Type*} [DecidableEq α] {S : Schema}
    {d e f : Fact α S.arity} (hde : key S d ⊆ key S e) (hfe : ¬(key S f ⊆ key S e)) :
    gSet S d e f = key S d := by
  unfold gSet; simp only [hde, hfe, and_self, not_false_eq_true, ↓reduceIte]

theorem gSet_eq_key_f_of_not_sub_sub {α : Type*} [DecidableEq α] {S : Schema}
    {d e f : Fact α S.arity} (hde : ¬(key S d ⊆ key S e)) (hfe : key S f ⊆ key S e) :
    gSet S d e f = key S f := by
  unfold gSet; simp only [hde, hfe, and_self, false_and, not_false_eq_true, ↓reduceIte]

theorem gSet_eq_key_d_of_sub_sub {α : Type*} [DecidableEq α] {S : Schema}
    {d e f : Fact α S.arity} (hdf : key S d ⊆ key S f) (hfe : key S f ⊆ key S e) :
    gSet S d e f = key S d := by
  have hde : key S d ⊆ key S e := hdf.trans hfe
  unfold gSet; simp only [hde, hfe, hdf, and_self, not_true_eq_false, and_false, false_and,
    ↓reduceIte]

theorem gSet_eq_key_f_of_sub_sub {α : Type*} [DecidableEq α] {S : Schema}
    {d e f : Fact α S.arity} (hfd : key S f ⊆ key S d) (hde : key S d ⊆ key S e) :
    gSet S d e f = key S f := by
  rw [← gSet_symm_df]
  exact gSet_eq_key_d_of_sub_sub hfd hde

theorem gSet_eq_key_e_of_not_sub {α : Type*} [DecidableEq α] {S : Schema}
    {d e f : Fact α S.arity} (hde : ¬(key S d ⊆ key S e)) (hfe : ¬(key S f ⊆ key S e)) :
    gSet S d e f = key S e := by
  unfold gSet; simp only [hde, hfe, and_false, false_and, ↓reduceIte]

theorem gSet_eq_key_e_of_incomparable {α : Type*} [DecidableEq α] {S : Schema}
    {d e f : Fact α S.arity} (hde : key S d ⊆ key S e) (hfe : key S f ⊆ key S e)
    (hdf : ¬(key S d ⊆ key S f)) (hfd : ¬(key S f ⊆ key S d)) :
    gSet S d e f = key S e := by
  unfold gSet; simp only [hde, hfe, hdf, hfd, not_true_eq_false, and_false, false_and, ↓reduceIte]

theorem gSet_eq_of_key_eq {α : Type*} [DecidableEq α] {S : Schema}
    {d e f d' e' f' : Fact α S.arity} (hd : key S d = key S d') (he : key S e = key S e')
    (hf : key S f = key S f') : gSet S d e f = gSet S d' e' f' := by
  unfold gSet; rw [hd, he, hf]

/-- A block-level tripath `Θ` for a query `q` (`main.tex:690-754`), represented directly by its
three vertex-disjoint simple branches (stem from root `u₀` to center `B_c`, left branch from `B_L`
to leaf `u₁`, and right branch from `B_R` to leaf `u₂`).

Each block on the tree is represented as a pair `(a(B), b(B))` of distinct key-equal facts, except
at the root block (which contains only `a(B₀) = u₀`) and the two leaf blocks (which contain only
`b(B₁) = u₁` and `b(B₂) = u₂`). In particular, `d = b(B_L)`, `e = a(B_c)`, `f = b(B_R)` form the
center with `q(d, e) ∧ q(e, f)`. -/
@[ext]
structure Tripath {α : Type*} [DecidableEq α] {S : Schema} (q : Query S) where
  /-- Stem blocks from root `B₀` (index `0`) down to center block `B_c` (last element). Each
  entry stores `(a(B), b(B))`; for the root block `B₀`, only `a(B₀)` is in the database `Θ` (its
  second slot is unused). -/
  stem : List (Fact α S.arity × Fact α S.arity)
  /-- Left branch blocks from `B_L` (index `0`) down to leaf `B₁` (last element). For the leaf
  block `B₁`, only `b(B₁)` is in `Θ`. -/
  leftBranch : List (Fact α S.arity × Fact α S.arity)
  /-- Right branch blocks from `B_R` (index `0`) down to leaf `B₂` (last element). For the leaf
  block `B₂`, only `b(B₂)` is in `Θ`. -/
  rightBranch : List (Fact α S.arity × Fact α S.arity)
  /-- The stem has at least two blocks (`B₀ ≠ B_c`, since `B_c` has two facts and `B₀` has one).
  -/
  stem_len : 2 ≤ stem.length
  /-- The left branch has at least one block (`B_L`, possibly equal to leaf `B₁`). -/
  left_len : 1 ≤ leftBranch.length
  /-- The right branch has at least one block (`B_R`, possibly equal to leaf `B₂`). -/
  right_len : 1 ≤ rightBranch.length
  /-- Every non-root stem block has two distinct key-equal facts `a(B) ~ b(B)`, `a(B) ≠ b(B)`. -/
  stem_blocks : ∀ (i : ℕ) (hi : i < stem.length), 0 < i →
    KeyEq S (stem[i]).1 (stem[i]).2 ∧ (stem[i]).1 ≠ (stem[i]).2
  /-- Every non-leaf left-branch block has two distinct key-equal facts. -/
  left_blocks : ∀ (i : ℕ) (hi : i < leftBranch.length), i + 1 < leftBranch.length →
    KeyEq S (leftBranch[i]).1 (leftBranch[i]).2 ∧ (leftBranch[i]).1 ≠ (leftBranch[i]).2
  /-- Every non-leaf right-branch block has two distinct key-equal facts. -/
  right_blocks : ∀ (i : ℕ) (hi : i < rightBranch.length), i + 1 < rightBranch.length →
    KeyEq S (rightBranch[i]).1 (rightBranch[i]).2 ∧ (rightBranch[i]).1 ≠ (rightBranch[i]).2
  /-- All blocks across the three branches have pairwise distinct primary keys. -/
  keys_nodup :
    ((stem.map fun p => bkey S p.1) ++
     (leftBranch.map fun p => bkey S p.2) ++
     (rightBranch.map fun p => bkey S p.2)).Nodup
  /-- Parent-child solutions along the stem: `q{a(stem[i]), b(stem[i+1])}`. -/
  stem_edges : ∀ (i : ℕ) (hi : i + 1 < stem.length),
    MatchesUnord q (stem[i]).1 (stem[i + 1]).2
  /-- Parent-child solutions along the left branch: `q{a(left[i]), b(left[i+1])}`. -/
  left_edges : ∀ (i : ℕ) (hi : i + 1 < leftBranch.length),
    MatchesUnord q (leftBranch[i]).1 (leftBranch[i + 1]).2
  /-- Parent-child solutions along the right branch: `q{a(right[i]), b(right[i+1])}`. -/
  right_edges : ∀ (i : ℕ) (hi : i + 1 < rightBranch.length),
    MatchesUnord q (rightBranch[i]).1 (rightBranch[i + 1]).2
  /-- Center edge `q(d, e)` where `d = b(B_L)` and `e = a(B_c)`. -/
  center_de : MatchesPair q (leftBranch[0]'(by omega)).2
    (stem[stem.length - 1]'(by omega)).1
  /-- Center edge `q(e, f)` where `e = a(B_c)` and `f = b(B_R)`. -/
  center_ef : MatchesPair q (stem[stem.length - 1]'(by omega)).1
    (rightBranch[0]'(by omega)).2
  /-- Root `u₀ = a(B₀)` escapes `g(e)`. -/
  escape_root :
    ¬(gSet S (leftBranch[0]'(by omega)).2 (stem[stem.length - 1]'(by omega)).1
        (rightBranch[0]'(by omega)).2 ⊆ key S (stem[0]'(by omega)).1)
  /-- Left leaf `u₁ = b(B₁)` escapes `g(e)`. -/
  escape_left :
    ¬(gSet S (leftBranch[0]'(by omega)).2 (stem[stem.length - 1]'(by omega)).1
        (rightBranch[0]'(by omega)).2 ⊆ key S (leftBranch[leftBranch.length - 1]'(by omega)).2)
  /-- Right leaf `u₂ = b(B₂)` escapes `g(e)`. -/
  escape_right :
    ¬(gSet S (leftBranch[0]'(by omega)).2 (stem[stem.length - 1]'(by omega)).1
        (rightBranch[0]'(by omega)).2 ⊆
        key S (rightBranch[rightBranch.length - 1]'(by omega)).2)

namespace Tripath

variable {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}

/-- Center fact `d = b(B_L)`. -/
@[expose] def d (T : Tripath (α := α) q) : Fact α S.arity :=
  (T.leftBranch[0]'(by have := T.left_len; omega)).2

theorem d_eq_leftBranch_zero (T : Tripath (α := α) q) :
    T.d = (T.leftBranch[0]'(by have := T.left_len; omega)).2 := rfl

/-- Center fact `e = a(B_c)`. -/
@[expose] def e (T : Tripath (α := α) q) : Fact α S.arity :=
  (T.stem[T.stem.length - 1]'(by have := T.stem_len; omega)).1

theorem e_eq_stem_last (T : Tripath (α := α) q) :
    T.e = (T.stem[T.stem.length - 1]'(by have := T.stem_len; omega)).1 := rfl

/-- Center fact `f = b(B_R)`. -/
@[expose] def f (T : Tripath (α := α) q) : Fact α S.arity :=
  (T.rightBranch[0]'(by have := T.right_len; omega)).2

theorem f_eq_rightBranch_zero (T : Tripath (α := α) q) :
    T.f = (T.rightBranch[0]'(by have := T.right_len; omega)).2 := rfl

/-- Root fact `u₀ = a(B₀)`. -/
@[expose] def u₀ (T : Tripath (α := α) q) : Fact α S.arity :=
  (T.stem[0]'(by have := T.stem_len; omega)).1

theorem u₀_eq_stem_zero (T : Tripath (α := α) q) :
    T.u₀ = (T.stem[0]'(by have := T.stem_len; omega)).1 := rfl

/-- Left leaf fact `u₁ = b(B₁)`. -/
@[expose] def u₁ (T : Tripath (α := α) q) : Fact α S.arity :=
  (T.leftBranch[T.leftBranch.length - 1]'(by have := T.left_len; omega)).2

theorem u₁_eq_leftBranch_last (T : Tripath (α := α) q) :
    T.u₁ = (T.leftBranch[T.leftBranch.length - 1]'(by have := T.left_len; omega)).2 := rfl

/-- Right leaf fact `u₂ = b(B₂)`. -/
@[expose] def u₂ (T : Tripath (α := α) q) : Fact α S.arity :=
  (T.rightBranch[T.rightBranch.length - 1]'(by have := T.right_len; omega)).2

theorem u₂_eq_rightBranch_last (T : Tripath (α := α) q) :
    T.u₂ = (T.rightBranch[T.rightBranch.length - 1]'(by have := T.right_len; omega)).2 := rfl

/-- All facts in the stem blocks of `T` (root contributes `a(B₀)`; other stem blocks contribute
both `a(B)` and `b(B)`). -/
@[expose] def stemFacts (T : Tripath (α := α) q) : List (Fact α S.arity) :=
  match T.stem with
  | [] => []
  | r :: rest => r.1 :: rest.flatMap fun p => [p.1, p.2]

theorem stemFacts_eq_of_cons (T : Tripath (α := α) q) {r : Fact α S.arity × Fact α S.arity}
    {rest : List (Fact α S.arity × Fact α S.arity)} (h : T.stem = r :: rest) :
    T.stemFacts = r.1 :: rest.flatMap fun p => [p.1, p.2] := by
  unfold stemFacts; rw [h]

theorem mem_stemFacts_iff (T : Tripath (α := α) q) {a : Fact α S.arity} :
    a ∈ T.stemFacts ↔
      a = T.u₀ ∨ ∃ (i : ℕ) (hi : i < T.stem.length), 0 < i ∧
        (a = (T.stem[i]).1 ∨ a = (T.stem[i]).2) := by
  cases hs : T.stem with
  | nil => have := T.stem_len; simp [hs] at this
  | cons r rest =>
    rw [stemFacts_eq_of_cons T hs]
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ⟨p, hp, rfl | rfl⟩)
      · left; rw [u₀_eq_stem_zero]; simp [hs]
      · rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
        right; refine ⟨j + 1, by simp; omega, by omega, Or.inl ?_⟩; simp
      · rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
        right; refine ⟨j + 1, by simp; omega, by omega, Or.inr ?_⟩; simp
    · rintro (rfl | ⟨i, hi, hpos, h⟩)
      · left; rw [u₀_eq_stem_zero]; simp [hs]
      · right
        have hj : i - 1 < rest.length := by simp at hi; omega
        refine ⟨rest[i - 1]'hj, List.getElem_mem hj, ?_⟩
        have heq : (r :: rest)[i]'hi = rest[i - 1]'hj := by
          cases i with
          | zero => omega
          | succ j => simp
        rwa [heq] at h

/-- All facts in a leaf-terminated branch (leaf contributes `b(B)`; non-leaf blocks contribute
both `a(B)` and `b(B)`). -/
@[expose] def branchFacts (l : List (Fact α S.arity × Fact α S.arity)) : List (Fact α S.arity) :=
  match l with
  | [] => []
  | [p] => [p.2]
  | p :: rest => p.1 :: p.2 :: branchFacts rest

omit [DecidableEq α] in
@[simp] theorem branchFacts_nil :
    branchFacts (α := α) (S := S) [] = [] := rfl

omit [DecidableEq α] in
@[simp] theorem branchFacts_singleton (p : Fact α S.arity × Fact α S.arity) :
    branchFacts [p] = [p.2] := rfl

omit [DecidableEq α] in
@[simp] theorem branchFacts_cons_cons (p q' : Fact α S.arity × Fact α S.arity)
    (rest : List (Fact α S.arity × Fact α S.arity)) :
    branchFacts (p :: q' :: rest) = p.1 :: p.2 :: branchFacts (q' :: rest) := rfl

omit [DecidableEq α] in
theorem branchFacts_map {β : Type*} (f : α → β)
    (l : List (Fact α S.arity × Fact α S.arity)) :
    branchFacts (l.map fun p => (f ∘ p.1, f ∘ p.2)) =
      (branchFacts l).map (fun a => f ∘ a) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q' rest' =>
      simp only [List.map_cons, branchFacts_cons_cons, List.cons.injEq, true_and]
      simpa only [List.map_cons] using ih

omit [DecidableEq α] in
theorem mem_branchFacts_iff {l : List (Fact α S.arity × Fact α S.arity)} {a : Fact α S.arity} :
    a ∈ branchFacts l ↔
      (∃ (i : ℕ) (hi : i + 1 < l.length), a = (l[i]'(by omega)).1 ∨ a = (l[i]'(by omega)).2) ∨
      (∃ hne : 0 < l.length, a = (l[l.length - 1]'(by omega)).2) := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [branchFacts_singleton, List.mem_singleton, List.length_singleton]
      constructor
      · intro h; right; exact ⟨by omega, h⟩
      · rintro (⟨i, hi, _⟩ | ⟨_, h⟩)
        · omega
        · simpa using h
    | cons q' rest' =>
      simp only [branchFacts_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | ⟨i, hi, h⟩ | ⟨hne, h⟩)
        · left; exact ⟨0, by simp, Or.inl rfl⟩
        · left; exact ⟨0, by simp, Or.inr rfl⟩
        · left; exact ⟨i + 1, by simp at hi ⊢; omega, by simpa using h⟩
        · right; refine ⟨by simp, ?_⟩
          simpa [Nat.add_sub_cancel] using h
      · rintro (⟨i, hi, h⟩ | ⟨_, h⟩)
        · cases i with
          | zero =>
            rcases h with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          | succ j =>
            exact Or.inr (Or.inr (Or.inl ⟨j, by simp at hi ⊢; omega, by simpa using h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by simp, by simpa [Nat.add_sub_cancel] using h⟩))

/-- The underlying finite database `Θ` of a tripath `T`. -/
@[expose] def toDatabase (T : Tripath (α := α) q) : Database α S.arity :=
  (T.stemFacts ++ branchFacts T.leftBranch ++ branchFacts T.rightBranch).toFinset

theorem toDatabase_eq_toFinset (T : Tripath (α := α) q) :
    T.toDatabase =
      (T.stemFacts ++ branchFacts T.leftBranch ++ branchFacts T.rightBranch).toFinset := rfl

theorem mem_toDatabase_iff (T : Tripath (α := α) q) {a : Fact α S.arity} :
    a ∈ T.toDatabase ↔
      a ∈ T.stemFacts ∨ a ∈ branchFacts T.leftBranch ∨ a ∈ branchFacts T.rightBranch := by
  simp [toDatabase]

/-- The enforced parent-child unordered pairs of facts in `T` (as ordered pairs in both
directions). -/
@[expose] def enforcedPairs (T : Tripath (α := α) q) :
    Finset (Fact α S.arity × Fact α S.arity) :=
  let stemE := (List.range (T.stem.length - 1)).flatMap fun i =>
    if hi : i + 1 < T.stem.length then
      [((T.stem[i]).1, (T.stem[i + 1]).2), ((T.stem[i + 1]).2, (T.stem[i]).1)]
    else []
  let leftE := (List.range (T.leftBranch.length - 1)).flatMap fun i =>
    if hi : i + 1 < T.leftBranch.length then
      [((T.leftBranch[i]).1, (T.leftBranch[i + 1]).2),
       ((T.leftBranch[i + 1]).2, (T.leftBranch[i]).1)]
    else []
  let rightE := (List.range (T.rightBranch.length - 1)).flatMap fun i =>
    if hi : i + 1 < T.rightBranch.length then
      [((T.rightBranch[i]).1, (T.rightBranch[i + 1]).2),
       ((T.rightBranch[i + 1]).2, (T.rightBranch[i]).1)]
    else []
  (stemE ++ leftE ++ rightE ++ [(T.d, T.e), (T.e, T.d), (T.e, T.f), (T.f, T.e)]).toFinset

theorem mem_enforcedPairs_iff (T : Tripath (α := α) q) {a b : Fact α S.arity} :
    (a, b) ∈ T.enforcedPairs ↔
      (∃ (i : ℕ) (hi : i + 1 < T.stem.length),
        (a = (T.stem[i]'(by omega)).1 ∧ b = (T.stem[i + 1]'hi).2) ∨
        (a = (T.stem[i + 1]'hi).2 ∧ b = (T.stem[i]'(by omega)).1)) ∨
      (∃ (i : ℕ) (hi : i + 1 < T.leftBranch.length),
        (a = (T.leftBranch[i]'(by omega)).1 ∧ b = (T.leftBranch[i + 1]'hi).2) ∨
        (a = (T.leftBranch[i + 1]'hi).2 ∧ b = (T.leftBranch[i]'(by omega)).1)) ∨
      (∃ (i : ℕ) (hi : i + 1 < T.rightBranch.length),
        (a = (T.rightBranch[i]'(by omega)).1 ∧ b = (T.rightBranch[i + 1]'hi).2) ∨
        (a = (T.rightBranch[i + 1]'hi).2 ∧ b = (T.rightBranch[i]'(by omega)).1)) ∨
      (a = T.d ∧ b = T.e) ∨ (a = T.e ∧ b = T.d) ∨ (a = T.e ∧ b = T.f) ∨ (a = T.f ∧ b = T.e) := by
  have hbranch : ∀ (l : List (Fact α S.arity × Fact α S.arity)),
      (a, b) ∈ ((List.range (l.length - 1)).flatMap fun i =>
        if hi : i + 1 < l.length then [((l[i]).1, (l[i + 1]).2), ((l[i + 1]).2, (l[i]).1)]
        else []) ↔
      ∃ (i : ℕ) (hi : i + 1 < l.length),
        (a = (l[i]'(by omega)).1 ∧ b = (l[i + 1]'hi).2) ∨
        (a = (l[i + 1]'hi).2 ∧ b = (l[i]'(by omega)).1) := by
    intro l
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨i, hi, hm⟩
      have hlt : i + 1 < l.length := by omega
      simp only [hlt, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      exact ⟨i, hlt, hm⟩
    · rintro ⟨i, hi, hm⟩
      refine ⟨i, by omega, ?_⟩
      simp only [hi, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      exact hm
  simp only [enforcedPairs, List.mem_toFinset, List.mem_append, hbranch, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, or_assoc]

/-- `T` is a triangle-tripath if `q(f, d)` holds. -/
@[expose] def IsTriangleTripath (T : Tripath (α := α) q) : Prop :=
  MatchesPair q T.f T.d

theorem isTriangleTripath_iff (T : Tripath (α := α) q) :
    T.IsTriangleTripath ↔ MatchesPair q T.f T.d := Iff.rfl

/-- `T` is a fork-tripath if `¬q(f, d)`. -/
@[expose] def IsForkTripath (T : Tripath (α := α) q) : Prop :=
  ¬MatchesPair q T.f T.d

theorem isForkTripath_iff (T : Tripath (α := α) q) :
    T.IsForkTripath ↔ ¬MatchesPair q T.f T.d := Iff.rfl

/-- `T` is variable-nice (`main.tex:777-780`): there exist `x ∈ key(d), y ∈ key(e), z ∈ key(f)`
absent from `key(u₀) ∪ key(u₁) ∪ key(u₂)`. -/
@[expose] def VariableNice (T : Tripath (α := α) q) : Prop :=
  ∃ x ∈ key S T.d, ∃ y ∈ key S T.e, ∃ z ∈ key S T.f,
    x ∉ key S T.u₀ ∧ x ∉ key S T.u₁ ∧ x ∉ key S T.u₂ ∧
    y ∉ key S T.u₀ ∧ y ∉ key S T.u₁ ∧ y ∉ key S T.u₂ ∧
    z ∉ key S T.u₀ ∧ z ∉ key S T.u₁ ∧ z ∉ key S T.u₂

/-- `T` is solution-nice (`main.tex:780-786`): every solution in `Θ` is an enforced parent-child
solution or (in the triangle case) `{f, d}`. -/
@[expose] def SolutionNice (T : Tripath (α := α) q) : Prop :=
  ∀ a ∈ T.toDatabase, ∀ b ∈ T.toDatabase, MatchesPair q a b →
    (a, b) ∈ T.enforcedPairs ∨ (a = T.f ∧ b = T.d) ∨ (a = T.d ∧ b = T.f)

/-- `T` is nice (`main.tex:788-798`): variable-nice, solution-nice, every non-terminal fact key
contains at least one of `{x, y, z}`, and each terminal key contains a unique element not in the
key of any other block of `Θ`. -/
@[expose] def Nice (T : Tripath (α := α) q) : Prop :=
  ∃ x ∈ key S T.d, ∃ y ∈ key S T.e, ∃ z ∈ key S T.f,
    x ∉ key S T.u₀ ∧ x ∉ key S T.u₁ ∧ x ∉ key S T.u₂ ∧
    y ∉ key S T.u₀ ∧ y ∉ key S T.u₁ ∧ y ∉ key S T.u₂ ∧
    z ∉ key S T.u₀ ∧ z ∉ key S T.u₁ ∧ z ∉ key S T.u₂ ∧
    T.SolutionNice ∧
    (∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ →
      x ∈ key S a ∨ y ∈ key S a ∨ z ∈ key S a) ∧
    (∃ c₀ ∈ key S T.u₀, ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a) ∧
    (∃ c₁ ∈ key S T.u₁, ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a) ∧
    (∃ c₂ ∈ key S T.u₂, ∀ a ∈ T.toDatabase, a ≠ T.u₂ → c₂ ∉ key S a)

end Tripath

/-- Database `D` contains a tripath of `q`. -/
@[expose] def ContainsTripath {α : Type*} [DecidableEq α] {S : Schema} (q : Query S)
    (D : Database α S.arity) : Prop :=
  ∃ T : Tripath (α := α) q, T.toDatabase ⊆ D

/-- Query `q` admits a tripath (over `ℕ`, equivalently any infinite domain). -/
@[expose] def AdmitsTripath {S : Schema} (q : Query S) : Prop :=
  Nonempty (Tripath (α := ℕ) q)

/-- Query `q` admits a fork-tripath. -/
@[expose] def AdmitsForkTripath {S : Schema} (q : Query S) : Prop :=
  ∃ T : Tripath (α := ℕ) q, T.IsForkTripath

/-- Query `q` admits a triangle-tripath. -/
@[expose] def AdmitsTriangleTripath {S : Schema} (q : Query S) : Prop :=
  ∃ T : Tripath (α := ℕ) q, T.IsTriangleTripath

/-! ### Solution graph `G(D, q)`, quasi-cliques, and bipartite matching -/

/-- The undirected solution graph `G(D, q)` on facts of `D` (`main.tex:1074-1076`), where distinct
facts `a, b ∈ D` are adjacent iff `q{a, b}`. -/
@[expose] def SolGraph {α : Type*} {S : Schema} (q : Query S) (D : Database α S.arity) :
    SimpleGraph {a : Fact α S.arity // a ∈ D} where
  Adj u v := u ≠ v ∧ MatchesUnord q u.1 v.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A connected component `C` of `G(D, q)` is a quasi-clique if every two non-key-equal facts in
`C` form a solution `q{a, b}` (`main.tex:1077-1078`). -/
@[expose] def IsQuasiClique {α : Type*} {S : Schema} (q : Query S) (D : Database α S.arity)
    (C : (SolGraph q D).ConnectedComponent) : Prop :=
  ∀ u v : {a : Fact α S.arity // a ∈ D},
    (SolGraph q D).connectedComponentMk u = C →
    (SolGraph q D).connectedComponentMk v = C →
    ¬KeyEq S u.1 v.1 → MatchesUnord q u.1 v.1

/-- A database `D` is a clique-database for `q` if every connected component of `G(D, q)` is a
quasi-clique (`main.tex:1107-1108`). -/
@[expose] def IsCliqueDatabase {α : Type*} {S : Schema} (q : Query S)
    (D : Database α S.arity) : Prop :=
  ∀ C : (SolGraph q D).ConnectedComponent, IsQuasiClique q D C

/-- A query `q` is a clique-query if every database `D` is a clique-database for `q`
(`main.tex:1117-1118`). -/
@[expose] def IsCliqueQuery {S : Schema} (q : Query S) : Prop :=
  ∀ D : Database ℕ S.arity, IsCliqueDatabase q D

/-- The `clique(a)` set of `main.tex:1080-1083`: the connected component of `a` in `G(D, q)` if it
is a quasi-clique, and `{a}` otherwise. -/
noncomputable def cliqueSet {α : Type*} [DecidableEq α] {S : Schema} (q : Query S)
    (D : Database α S.arity) (a : {x : Fact α S.arity // x ∈ D}) : Database α S.arity := by
  classical
  exact if IsQuasiClique q D ((SolGraph q D).connectedComponentMk a) then
    D.filter fun b => ∃ hb : b ∈ D,
      (SolGraph q D).connectedComponentMk ⟨b, hb⟩ = (SolGraph q D).connectedComponentMk a
  else
    {a.1}

theorem mem_cliqueSet_self {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {D : Database α S.arity} (a : {x : Fact α S.arity // x ∈ D}) :
    a.1 ∈ cliqueSet q D a := by
  classical
  unfold cliqueSet
  split_ifs
  · exact Finset.mem_filter.mpr ⟨a.2, a.2, rfl⟩
  · exact Finset.mem_singleton_self _

theorem mem_cliqueSet_iff_of_isQuasiClique {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {D : Database α S.arity} {a : {x : Fact α S.arity // x ∈ D}}
    (hqc : IsQuasiClique q D ((SolGraph q D).connectedComponentMk a)) {b : Fact α S.arity} :
    b ∈ cliqueSet q D a ↔
      ∃ hb : b ∈ D,
        (SolGraph q D).connectedComponentMk ⟨b, hb⟩ = (SolGraph q D).connectedComponentMk a := by
  classical
  unfold cliqueSet
  simp only [hqc, ↓reduceIte, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ => h, fun ⟨hb, hcc⟩ => ⟨hb, hb, hcc⟩⟩

theorem cliqueSet_eq_singleton_of_not_isQuasiClique {α : Type*} [DecidableEq α] {S : Schema}
    {q : Query S} {D : Database α S.arity} {a : {x : Fact α S.arity // x ∈ D}}
    (hqc : ¬IsQuasiClique q D ((SolGraph q D).connectedComponentMk a)) :
    cliqueSet q D a = {a.1} := by
  classical
  unfold cliqueSet
  simp only [hqc, ↓reduceIte]

theorem cliqueSet_eq_of_isQuasiClique_eq {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {D : Database α S.arity} {a b : {x : Fact α S.arity // x ∈ D}}
    (hqc : IsQuasiClique q D ((SolGraph q D).connectedComponentMk a))
    (hcc : (SolGraph q D).connectedComponentMk a = (SolGraph q D).connectedComponentMk b) :
    cliqueSet q D a = cliqueSet q D b := by
  ext x
  rw [mem_cliqueSet_iff_of_isQuasiClique hqc,
    mem_cliqueSet_iff_of_isQuasiClique (hcc ▸ hqc), hcc]

/-- The bipartite matching predicate `D ⊨ matching` (`main.tex:1085-1093`): there is an injective
assignment `f` from blocks `V₁ = blockKeys S D` to `V₂ = {clique(a) | a ∈ D}` such that each
block `κ` contains a fact `a ∈ f κ` with `¬q(a, a)`. -/
@[expose] def Matching {α : Type*} [DecidableEq α] {S : Schema} (q : Query S)
    (D : Database α S.arity) : Prop :=
  ∃ f : {κ // κ ∈ blockKeys S D} → Database α S.arity,
    Function.Injective f ∧
    ∀ κ, ∃ a : {x : Fact α S.arity // x ∈ D},
      bkey S a.1 = κ.1 ∧ f κ = cliqueSet q D a ∧ ¬MatchesPair q a.1 a.1

/-! ### Turing-machine encodings and complexity languages -/

/-- Canonical binary encoding of a single `ℕ`-valued fact of arity `k`. -/
noncomputable abbrev encFact (k : ℕ) : Fact ℕ k ↪ List Bool :=
  encPi encNat

/-- Canonical binary encoding of an input database `List (Fact ℕ k)`. -/
noncomputable abbrev encDB (k : ℕ) : List (Fact ℕ k) ↪ List Bool :=
  encList (encFact k)

/-- Canonical binary encoding of a two-relation self-join-free database input. -/
noncomputable abbrev encSjfDB (k : ℕ) :
    List (Fact ℕ k) × List (Fact ℕ k) ↪ List Bool :=
  encPair (encDB k) (encDB k)

/-- The decision problem `certain(q)` as a language of list-encoded databases. -/
@[expose] def CertainLang {S : Schema} (q : Query S) : Set (List (Fact ℕ S.arity)) :=
  {L | Certain q L.toFinset}

theorem mem_certainLang_iff {S : Schema} {q : Query S} {L : List (Fact ℕ S.arity)} :
    L ∈ CertainLang q ↔ Certain q L.toFinset := Iff.rfl

/-- The decision problem `certain(sjf(q))` as a language of paired list-encoded databases. -/
@[expose] def SjfCertainLang {S : Schema} (q : Query S) :
    Set (List (Fact ℕ S.arity) × List (Fact ℕ S.arity)) :=
  {p | SjfCertain q p.1.toFinset p.2.toFinset}

theorem mem_sjfCertainLang_iff {S : Schema} {q : Query S}
    {p : List (Fact ℕ S.arity) × List (Fact ℕ S.arity)} :
    p ∈ SjfCertainLang q ↔ SjfCertain q p.1.toFinset p.2.toFinset := Iff.rfl

/-- The greedy fixpoint algorithm `C_q^k` as a language of list-encoded databases. -/
@[expose] def CertKLang {S : Schema} (q : Query S) (k : ℕ) : Set (List (Fact ℕ S.arity)) :=
  {L | CertK q k L.toFinset}

theorem mem_certKLang_iff {S : Schema} {q : Query S} {k : ℕ} {L : List (Fact ℕ S.arity)} :
    L ∈ CertKLang q k ↔ CertK q k L.toFinset := Iff.rfl

/-- The bipartite matching algorithm `matching` as a language of list-encoded databases. -/
@[expose] def MatchingLang {S : Schema} (q : Query S) : Set (List (Fact ℕ S.arity)) :=
  {L | Matching q L.toFinset}

theorem mem_matchingLang_iff {S : Schema} {q : Query S} {L : List (Fact ℕ S.arity)} :
    L ∈ MatchingLang q ↔ Matching q L.toFinset := Iff.rfl

end Papers.arxiv_2309_12059
