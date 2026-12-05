module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nowak, Vlad Rusu, "While Loops in
   Coq", arXiv:2309.13802, https://arxiv.org/abs/2309.13802, DOI:
   https://doi.org/10.4204/EPTCS.389.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.CompletePartialOrder

import Mathlib.Data.ENat.Basic
import Mathlib.Order.ScottContinuity.Complete

/-!
# Elements of Order Theory and Continuous Lifting

This module formalizes Section 3.2 (*Elements of Order Theory*, `main.tex`, lines 320–535) of
David Nowak and Vlad Rusu, *While Loops in Coq* (`arXiv:2309.13802`).

We reuse Mathlib's canonical order-theoretic structures:
- Pointed partial orders (PPOs, Definition `def:ppo`) as `[PartialOrder S] [OrderBot S]`.
- Complete partial orders (CPOs, Definition `def:cpo`) as `CompletePartialOrder S`.
- Compact elements (Definition `def:compact`) as `IsCompactElement`.
- Continuous functions (Definition `def:cont`) as `ScottContinuous`.
- Extended natural numbers $\mathbb{N} \cup \{\infty\}$ (`conat`) as `ℕ∞` (`ENat`).

We introduce the flat PPO/CPO `Flat A` (wrapping `Option A` with `⊥ = none`), algebraic CPOs
(`IsAlgebraicCPO`, Definition `def:algebraic`), embeddings of a PPO into the compact elements
of an algebraic CPO (`CPOEmbedding`, repairing Definition `def:embedding` to require
order-reflection), their partial inverses (`CPOEmbedding.rev`, Definition `def:revinj`), and
prove the continuous lifting theorem (`continuous_lifting`, repaired Theorem `th:lifting`) and
its specialization to canonical inclusions (`continuous_lifting_inclusion`, Corollary
`cor:lifting`).

We also formalize compiling counterexamples to two literal statement discrepancies in
`main.tex`:
- `lifting_literal_eq_counterexample`: the global equality $f = \iota_2 \circ f^\circ \circ
  \iota_1^{-1}$ in Theorem `th:lifting` (`main.tex:522`) fails on non-compact elements (e.g.,
  at $\infty \in \mathbb{N}_\infty$), and must be restricted to compact elements $T_1^\circ$.
- `lifting_raw_embedding_counterexample`: omitting order-reflection from Definition
  `def:embedding` (`main.tex:470–482`) falsifies both Theorem `th:lifting` (even on compact
  elements) and Corollary `cor:lifting`.

## Main definitions

- `Papers.arxiv_2309_13802.IsDirectedSet`: nonempty directed subset (Definition `def:directed`).
- `Papers.arxiv_2309_13802.Flat`: flat PPO and algebraic CPO on `Option A`
  (Examples `ex:flatppo`, `ex:directedflat`, `ex:optioncompacts`, `ex:flatalgebraic`).
- `Papers.arxiv_2309_13802.IsAlgebraicCPO`: algebraic CPOs (Definition `def:algebraic`).
- `Papers.arxiv_2309_13802.CPOEmbedding`: order-reflecting embedding of a PPO onto the
  compact elements of an algebraic CPO (repaired Definition `def:embedding`).
- `Papers.arxiv_2309_13802.RawEmbedding`: literal Definition `def:embedding` (monotone
  injection without order-reflection), used to state `lifting_raw_embedding_counterexample`.
- `Papers.arxiv_2309_13802.CPOEmbedding.rev`: inverse on compacts, defaulting to `⊥` outside
  (Definition `def:revinj`).
- `Papers.arxiv_2309_13802.liftFun`: the unique continuous lift of a monotone map between
  embedded PPOs.

## Main results

- `Papers.arxiv_2309_13802.continuous_lifting`: repaired Theorem `th:lifting` (`main.tex:517`).
- `Papers.arxiv_2309_13802.continuous_lifting_inclusion`: Corollary `cor:lifting`
  (`main.tex:527`).
- `Papers.arxiv_2309_13802.lifting_literal_eq_counterexample`: counterexample to the literal
  global equation in `main.tex:522`.
- `Papers.arxiv_2309_13802.lifting_raw_embedding_counterexample`: counterexample showing
  order-reflection is required in Definition `def:embedding` (`main.tex:470–482`).
-/

public section

namespace Papers.arxiv_2309_13802

universe u v w z

section DirectedAndCPO

/-- A subset `s` of a preorder is a directed set (`def:directed`, `main.tex:349–353`) if it is
nonempty and every pair of elements in `s` has an upper bound in `s`. -/
def IsDirectedSet {S : Type u} [Preorder S] (s : Set S) : Prop :=
  s.Nonempty ∧ DirectedOn (· ≤ ·) s

/-- Characterization of `IsDirectedSet`. -/
theorem isDirectedSet_iff {S : Type u} [Preorder S] {s : Set S} :
    IsDirectedSet s ↔ s.Nonempty ∧ DirectedOn (· ≤ ·) s := by
  rw [IsDirectedSet]

/-- Every nonempty totally ordered subset (chain) in a preorder is directed
(`main.tex:364–366`). -/
theorem isDirectedSet_of_isChain {S : Type u} [Preorder S] {s : Set S}
    (hne : s.Nonempty) (hc : IsChain (· ≤ ·) s) : IsDirectedSet s :=
  ⟨hne, hc.directedOn⟩

/-- Every nonempty subset of a linear order is directed. -/
theorem isDirectedSet_of_linearOrder {S : Type u} [LinearOrder S] {s : Set S}
    (hne : s.Nonempty) : IsDirectedSet s :=
  ⟨hne, Std.Total.directedOn s⟩

/-- Example `ex:directednat` (`main.tex:356–361`): any nonempty set of natural numbers in the
PPO `(ℕ, ≤, 0)` is directed. -/
theorem isDirectedSet_nat_of_nonempty {s : Set ℕ} (hne : s.Nonempty) : IsDirectedSet s :=
  isDirectedSet_of_linearOrder hne

/-- Characterization of compactness (`def:compact`, `main.tex:413–417`) in a
`CompletePartialOrder`: an element `k` is compact iff whenever `k ≤ sSup d` for a directed
set `d`, there exists `t ∈ d` with `k ≤ t`. -/
theorem isCompactElement_iff_cpo {S : Type u} [CompletePartialOrder S] {k : S} :
    IsCompactElement k ↔ ∀ d : Set S, IsDirectedSet d → k ≤ sSup d → ∃ t ∈ d, k ≤ t := by
  constructor
  · intro hk d ⟨hne, hdir⟩ hle
    exact hk d (sSup d) hne hdir hdir.isLUB_sSup hle
  · intro h d u hne hdir hu hle
    rw [hu.unique hdir.isLUB_sSup] at hle
    exact h d ⟨hne, hdir⟩ hle

/-- Characterization of continuity (`def:cont`, `main.tex:510–515`) between
`CompletePartialOrder`s: `f` is Scott-continuous iff for every directed set `s`, its image
`f '' s` is directed and `f (sSup s) = sSup (f '' s)`. -/
theorem scottContinuous_iff_cpo {T : Type u} {T' : Type v}
    [CompletePartialOrder T] [CompletePartialOrder T'] {f : T → T'} :
    ScottContinuous f ↔
      ∀ s : Set T, IsDirectedSet s → IsDirectedSet (f '' s) ∧ f (sSup s) = sSup (f '' s) := by
  constructor
  · intro hf s ⟨hne, hdir⟩
    have hmono : Monotone f := hf.monotone
    have hdir' : DirectedOn (· ≤ ·) (f '' s) := hdir.mono_comp (fun _ _ h ↦ hmono h)
    have hlub : IsLUB (f '' s) (f (sSup s)) :=
      (CompletePartialOrder.scottContinuous.mp hf) hne hdir
    exact ⟨⟨hne.image f, hdir'⟩, hlub.unique hdir'.isLUB_sSup⟩
  · intro hf
    rw [CompletePartialOrder.scottContinuous]
    intro d hne hdir
    obtain ⟨⟨_, hdir'⟩, heq⟩ := hf d ⟨hne, hdir⟩
    rw [heq]
    exact hdir'.isLUB_sSup

end DirectedAndCPO

section FlatOrder

/-- The flat pointed partial order on `Option A` (`ex:flatppo`, `main.tex:338–346`), where
`⟨none⟩` is the bottom element `⊥` and elements `⟨some a⟩` are pairwise incomparable. -/
@[ext]
structure Flat (A : Type u) where
  /-- Underlying `Option A` value (`none` represents `⊥`). -/
  toOption : Option A

namespace Flat

variable {A : Type u}

/-- Equivalence between `Option A` and `Flat A`. -/
@[expose, simps]
def ofOption : Option A ≃ Flat A where
  toFun := Flat.mk
  invFun := Flat.toOption
  left_inv _ := rfl
  right_inv _ := rfl

/-- Embed an element `a : A` into the flat CPO `Flat A` as `⟨some a⟩`. -/
def of (a : A) : Flat A :=
  ⟨some a⟩

instance instBot : Bot (Flat A) :=
  ⟨⟨none⟩⟩

instance instInhabited : Inhabited (Flat A) :=
  ⟨⊥⟩

/-- Underlying option of `⊥ : Flat A` is `none`. -/
@[simp]
theorem toOption_bot : (⊥ : Flat A).toOption = none := by
  rfl

/-- Underlying option of `Flat.of a` is `some a`. -/
@[simp]
theorem toOption_of (a : A) : (Flat.of a).toOption = some a := by
  rw [Flat.of]

/-- `ofOption none` equals `⊥`. -/
@[simp]
theorem ofOption_none : ofOption (none : Option A) = ⊥ := by
  ext
  simp

/-- `ofOption (some a)` equals `Flat.of a`. -/
@[simp]
theorem ofOption_some (a : A) : ofOption (some a) = Flat.of a := by
  ext
  simp

/-- `Flat.of a` is never equal to `⊥`. -/
@[simp]
theorem of_ne_bot (a : A) : Flat.of a ≠ ⊥ := by
  intro h
  have hopt := congrArg Flat.toOption h
  simp at hopt

/-- `⊥` is never equal to `Flat.of a`. -/
@[simp]
theorem bot_ne_of (a : A) : (⊥ : Flat A) ≠ Flat.of a :=
  (of_ne_bot a).symm

/-- `Flat.of` is injective. -/
theorem of_injective : Function.Injective (Flat.of : A → Flat A) := by
  intro a b h
  have hopt := congrArg Flat.toOption h
  simpa using hopt

/-- `Flat.of a = Flat.of b ↔ a = b`. -/
@[simp]
theorem of_inj {a b : A} : Flat.of a = Flat.of b ↔ a = b :=
  of_injective.eq_iff

/-- Case elimination for `Flat A`: every element is either `⊥` or `Flat.of a`. -/
theorem eq_bot_or_exists_of (x : Flat A) : x = ⊥ ∨ ∃ a : A, x = Flat.of a := by
  rcases x with ⟨o⟩
  cases o with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a, by rw [Flat.of]⟩

/-- Partial order instance on `Flat A` (`ex:flatppo`, `main.tex:338–343`):
`x ≤ y ↔ x = ⊥ ∨ x = y`. -/
instance instPartialOrder : PartialOrder (Flat A) where
  le x y := x = ⊥ ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact hyz
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl
    · rcases hyx with rfl | h
      · rfl
      · exact h.symm
    · rfl

/-- Order characterization for `Flat A`. -/
theorem le_iff {x y : Flat A} : x ≤ y ↔ x = ⊥ ∨ x = y :=
  Iff.rfl

/-- `OrderBot` instance on `Flat A` (completing Example `ex:flatppo`, `main.tex:338–343`). -/
instance instOrderBot : OrderBot (Flat A) where
  bot_le _ := Or.inl rfl

/-- If `Flat.of a ≤ y`, then `y = Flat.of a`. -/
@[simp]
theorem of_le_iff {a : A} {y : Flat A} : Flat.of a ≤ y ↔ y = Flat.of a := by
  constructor
  · rintro (h | h)
    · exact absurd h (of_ne_bot a)
    · exact h.symm
  · rintro rfl
    exact le_rfl

/-- Example `ex:directedflat` (`main.tex:369–375`): in `Flat A`, the directed sets are exactly
the singletons `{x}` and the pairs `{Flat.of a, ⊥}`. -/
theorem isDirectedSet_iff {s : Set (Flat A)} :
    IsDirectedSet s ↔ (∃ x : Flat A, s = {x}) ∨ ∃ a : A, s = {Flat.of a, ⊥} := by
  constructor
  · rintro ⟨⟨x₀, hx₀⟩, hdir⟩
    by_cases hnonbot : ∃ a : A, Flat.of a ∈ s
    · rcases hnonbot with ⟨a, ha⟩
      have hsub : ∀ y ∈ s, y = Flat.of a ∨ y = ⊥ := by
        intro y hy
        obtain ⟨z, _, haz, hyz⟩ := hdir (Flat.of a) ha y hy
        have hza : z = Flat.of a := of_le_iff.mp haz
        subst hza
        rcases le_iff.mp hyz with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      by_cases hbot : (⊥ : Flat A) ∈ s
      · right
        refine ⟨a, Set.Subset.antisymm (fun y hy ↦ ?_) ?_⟩
        · rcases hsub y hy with rfl | rfl <;> simp
        · intro y hy
          rcases hy with rfl | rfl
          · exact ha
          · exact hbot
      · left
        refine ⟨Flat.of a, Set.Subset.antisymm (fun y hy ↦ ?_) ?_⟩
        · rcases hsub y hy with rfl | rfl
          · rfl
          · exact absurd hy hbot
        · intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          exact ha
    · left
      refine ⟨⊥, Set.Subset.antisymm (fun y hy ↦ ?_) ?_⟩
      · rcases eq_bot_or_exists_of y with rfl | ⟨a, rfl⟩
        · rfl
        · exact absurd ⟨a, hy⟩ hnonbot
      · intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        rcases eq_bot_or_exists_of x₀ with rfl | ⟨a, rfl⟩
        · exact hx₀
        · exact absurd ⟨a, hx₀⟩ hnonbot
  · rintro (⟨x, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨Set.singleton_nonempty x, Set.subsingleton_singleton.directedOn⟩
    · refine ⟨⟨Flat.of a, by simp⟩, ?_⟩
      intro x hx y hy
      refine ⟨Flat.of a, by simp, ?_, ?_⟩
      · rcases hx with rfl | rfl <;> simp
      · rcases hy with rfl | rfl <;> simp

noncomputable instance instSupSet : SupSet (Flat A) where
  sSup s :=
    @dite _ (∃ a : A, Flat.of a ∈ s) (Classical.dec _) (fun h ↦ Flat.of h.choose) (fun _ ↦ ⊥)

/-- Unlabeled example (`main.tex:403–409`): `Flat A` is a complete partial order. -/
noncomputable instance instCompletePartialOrder : CompletePartialOrder (Flat A) where
  lubOfDirected d hdir := by
    classical
    change IsLUB d (if h : ∃ a : A, Flat.of a ∈ d then Flat.of h.choose else ⊥)
    split_ifs with h
    · set a₀ := h.choose
      have ha₀ : Flat.of a₀ ∈ d := h.choose_spec
      refine ⟨fun x hx ↦ ?_, fun u hu ↦ hu ha₀⟩
      obtain ⟨z, _, haz, hxz⟩ := hdir (Flat.of a₀) ha₀ x hx
      have hza : z = Flat.of a₀ := of_le_iff.mp haz
      exact hza ▸ hxz
    · refine ⟨fun x hx ↦ ?_, fun u _ ↦ bot_le⟩
      rcases eq_bot_or_exists_of x with rfl | ⟨a, rfl⟩
      · exact le_rfl
      · exact absurd ⟨a, hx⟩ h

/-- Unlabeled example (`main.tex:405`): the least upper bound of a singleton `{x}` in `Flat A`
is `x`. -/
theorem sSup_singleton (x : Flat A) : sSup ({x} : Set (Flat A)) = x :=
  (Set.subsingleton_singleton.directedOn.isLUB_sSup).unique isLUB_singleton

/-- Unlabeled example (`main.tex:406`): the least upper bound of `{⊥, Flat.of a}` in `Flat A`
is `Flat.of a`. -/
@[simp]
theorem sSup_bot_of (a : A) : sSup ({⊥, Flat.of a} : Set (Flat A)) = Flat.of a := by
  have hdir : DirectedOn (· ≤ ·) ({⊥, Flat.of a} : Set (Flat A)) := by
    have h := (isDirectedSet_iff (s := {Flat.of a, ⊥})).mpr (Or.inr ⟨a, rfl⟩)
    simpa [Set.pair_comm] using h.2
  refine hdir.isLUB_sSup.unique ⟨?_, fun u hu ↦ hu (by simp)⟩
  intro x hx
  rcases hx with rfl | rfl <;> simp

/-- Example `ex:optioncompacts` (`main.tex:428–433`): every element of `Flat A` is compact. -/
theorem isCompactElement_all (x : Flat A) : IsCompactElement x := by
  rw [isCompactElement_iff_cpo]
  intro d hd hle
  rcases isDirectedSet_iff.mp hd with ⟨y, rfl⟩ | ⟨a, rfl⟩
  · rw [sSup_singleton] at hle
    exact ⟨y, by simp, hle⟩
  · rw [Set.pair_comm, sSup_bot_of] at hle
    exact ⟨Flat.of a, by simp, hle⟩

end Flat

end FlatOrder

section ENatExamples

/-- Example `def:conat` (`main.tex:386–397`): every nonempty subset of `ℕ∞` is directed. -/
theorem isDirectedSet_enat_of_nonempty {t : Set ℕ∞} (hne : t.Nonempty) : IsDirectedSet t :=
  isDirectedSet_of_linearOrder hne

/-- Example `def:conat` (`main.tex:393`): if `t ⊆ ℕ∞` has a greatest element `m`, then
`sSup t = m`. -/
theorem enat_sSup_eq_of_isGreatest {t : Set ℕ∞} {m : ℕ∞} (hm : IsGreatest t m) : sSup t = m :=
  hm.isLUB.sSup_eq

/-- Example `def:conat` (`main.tex:394`): if a nonempty subset `t ⊆ ℕ∞` has no greatest
element, then `sSup t = ⊤`. -/
theorem enat_sSup_eq_top_of_no_greatest {t : Set ℕ∞} (hne : t.Nonempty)
    (hno : ∀ m ∈ t, ¬ IsGreatest t m) : sSup t = ⊤ := by
  by_contra hneTop
  have hlt : sSup t < ⊤ := lt_top_iff_ne_top.mpr hneTop
  have : Nonempty t := hne.to_subtype
  have hmem : sSup t ∈ t := ENat.sSup_mem_of_nonempty_of_lt_top hlt
  exact hno (sSup t) hmem ⟨hmem, fun x hx ↦ le_sSup hx⟩

/-- Example `ex:conatcompacts` (`main.tex:420–425`): in `ℕ∞`, the compact elements are exactly
the finite natural numbers. -/
theorem enat_isCompactElement_iff {x : ℕ∞} :
    IsCompactElement x ↔ ∃ n : ℕ, x = (n : ℕ∞) := by
  constructor
  · intro hx
    cases x with
    | top =>
      rw [isCompactElement_iff_cpo] at hx
      have hdir : IsDirectedSet (Set.range (Nat.cast : ℕ → ℕ∞)) :=
        isDirectedSet_enat_of_nonempty ⟨0, 0, rfl⟩
      have hsup : sSup (Set.range (Nat.cast : ℕ → ℕ∞)) = ⊤ := by
        rw [sSup_range, ENat.iSup_natCast]
      obtain ⟨_, ⟨n, rfl⟩, htop⟩ := hx _ hdir (hsup ▸ le_rfl)
      exact absurd (top_le_iff.mp htop) (ENat.natCast_ne_top n)
    | coe n =>
      exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    rw [isCompactElement_iff_cpo]
    intro d ⟨hne, _⟩ hle
    by_cases htop : sSup d = ⊤
    · by_contra hnone
      push Not at hnone
      have hbdd : ∀ t ∈ d, t ≤ (n : ℕ∞) := fun t ht ↦ le_of_lt (hnone t ht)
      have hle' : sSup d ≤ (n : ℕ∞) := sSup_le hbdd
      rw [htop] at hle'
      exact absurd (top_le_iff.mp hle') (ENat.natCast_ne_top n)
    · have : Nonempty d := hne.to_subtype
      exact ⟨sSup d, ENat.sSup_mem_of_nonempty_of_lt_top (lt_top_iff_ne_top.mpr htop), hle⟩

end ENatExamples

section AlgebraicCPO

/-- An algebraic complete partial order (`def:algebraic`, `main.tex:437–441`): for every element
`s`, the set `{k | IsCompactElement k ∧ k ≤ s}` of compact elements below `s` is directed and
has least upper bound `s`. -/
class IsAlgebraicCPO (S : Type u) [CompletePartialOrder S] : Prop where
  /-- The set of compact elements below `s` is directed (nonempty and upward-directed). -/
  compacts_below_directed : ∀ s : S, IsDirectedSet {k : S | IsCompactElement k ∧ k ≤ s}
  /-- Every element `s` is the least upper bound of the compact elements below it. -/
  eq_sSup_compacts_below : ∀ s : S, s = sSup {k : S | IsCompactElement k ∧ k ≤ s}

/-- Example `ex:conatalgebraic` (`main.tex:443–453`): `ℕ∞` is an algebraic CPO. -/
instance instIsAlgebraicCPOENat : IsAlgebraicCPO ℕ∞ where
  compacts_below_directed s :=
    isDirectedSet_enat_of_nonempty ⟨0, IsCompactElement.bot, bot_le⟩
  eq_sSup_compacts_below s := by
    cases s with
    | top =>
      have hset : {k : ℕ∞ | IsCompactElement k ∧ k ≤ ⊤} = Set.range (Nat.cast : ℕ → ℕ∞) := by
        ext k
        simp only [Set.mem_ofPred_eq, le_top, and_true, enat_isCompactElement_iff, Set.mem_range,
          eq_comm]
      rw [hset, sSup_range, ENat.iSup_natCast]
    | coe n =>
      symm
      have hgr : IsGreatest {k : ℕ∞ | IsCompactElement k ∧ k ≤ (n : ℕ∞)} (n : ℕ∞) :=
        ⟨⟨enat_isCompactElement_iff.mpr ⟨n, rfl⟩, le_rfl⟩, fun _ hk ↦ hk.2⟩
      exact hgr.isLUB.sSup_eq

/-- Example `ex:flatalgebraic` (`main.tex:455–466`): `Flat A` is an algebraic CPO. -/
instance instIsAlgebraicCPOFlat (A : Type u) : IsAlgebraicCPO (Flat A) where
  compacts_below_directed s := by
    rcases Flat.eq_bot_or_exists_of s with rfl | ⟨a, rfl⟩
    · have hset : {k : Flat A | IsCompactElement k ∧ k ≤ ⊥} = {⊥} := by
        ext k
        simp [Flat.isCompactElement_all]
      rw [hset]
      exact Flat.isDirectedSet_iff.mpr (Or.inl ⟨⊥, rfl⟩)
    · have hset : {k : Flat A | IsCompactElement k ∧ k ≤ Flat.of a} = {Flat.of a, ⊥} := by
        ext k
        simp only [Set.mem_ofPred_eq, Flat.isCompactElement_all, true_and, Set.mem_insert_iff,
          Set.mem_singleton_iff, Flat.le_iff]
        tauto
      rw [hset]
      exact Flat.isDirectedSet_iff.mpr (Or.inr ⟨a, rfl⟩)
  eq_sSup_compacts_below s := by
    rcases Flat.eq_bot_or_exists_of s with rfl | ⟨a, rfl⟩
    · have hset : {k : Flat A | IsCompactElement k ∧ k ≤ ⊥} = {⊥} := by
        ext k
        simp [Flat.isCompactElement_all]
      rw [hset, Flat.sSup_singleton]
    · have hset : {k : Flat A | IsCompactElement k ∧ k ≤ Flat.of a} = {⊥, Flat.of a} := by
        ext k
        simp only [Set.mem_ofPred_eq, Flat.isCompactElement_all, true_and, Set.mem_insert_iff,
          Set.mem_singleton_iff, Flat.le_iff]
      rw [hset, Flat.sSup_bot_of]

end AlgebraicCPO

section EmbeddingsAndLifting

/-- Literal version of Definition `def:embedding` (`main.tex:470–482`): a monotone injection
preserving `⊥` whose range equals the compact elements of an algebraic CPO, without requiring
order-reflection. Used to state `lifting_raw_embedding_counterexample`. -/
structure RawEmbedding (S : Type u) (T : Type v)
    [PartialOrder S] [OrderBot S] [CompletePartialOrder T] [IsAlgebraicCPO T] where
  /-- Underlying map from the PPO `S` to the algebraic CPO `T`. -/
  toFun : S → T
  /-- Injectivity of `toFun`. -/
  injective' : Function.Injective toFun
  /-- Preservation of the bottom element. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Monotonicity of `toFun`. -/
  monotone' : Monotone toFun
  /-- The image of `S` equals the set of compact elements of `T`. -/
  range_eq_compacts' : Set.range toFun = {t : T | IsCompactElement t}

/-- Repaired Definition `def:embedding` (`main.tex:470–482`): an order-reflecting embedding of
a PPO `S` onto the compact elements of an algebraic CPO `T`. Requiring `toFun x ≤ toFun y ↔
x ≤ y` (order-reflection in addition to monotonicity) implies injectivity and is necessary for
Theorem `th:lifting` and Corollary `cor:lifting`. -/
@[ext]
structure CPOEmbedding (S : Type u) (T : Type v)
    [PartialOrder S] [OrderBot S] [CompletePartialOrder T] [IsAlgebraicCPO T] where
  /-- Underlying order-embedding map from `S` into `T`. -/
  toFun : S → T
  /-- Order-embedding property: `toFun x ≤ toFun y ↔ x ≤ y`. -/
  map_le_iff' : ∀ {x y : S}, toFun x ≤ toFun y ↔ x ≤ y
  /-- Preservation of the bottom element: `toFun ⊥ = ⊥`. -/
  map_bot' : toFun ⊥ = ⊥
  /-- The image of `S` equals the set of compact elements of `T`. -/
  range_eq_compacts' : Set.range toFun = {t : T | IsCompactElement t}

namespace CPOEmbedding

variable {S : Type u} {T : Type v}
  [PartialOrder S] [OrderBot S] [CompletePartialOrder T] [IsAlgebraicCPO T]

instance instFunLike : FunLike (CPOEmbedding S T) S T where
  coe := CPOEmbedding.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Order-embedding equivalence for `CPOEmbedding`. -/
@[simp]
theorem map_le_iff (ι : CPOEmbedding S T) {x y : S} : ι x ≤ ι y ↔ x ≤ y :=
  ι.map_le_iff'

/-- `CPOEmbedding` preserves `⊥`. -/
@[simp]
theorem map_bot (ι : CPOEmbedding S T) : ι ⊥ = ⊥ :=
  ι.map_bot'

/-- `CPOEmbedding` is monotone. -/
theorem monotone (ι : CPOEmbedding S T) : Monotone ι :=
  fun _ _ h ↦ ι.map_le_iff.mpr h

/-- `CPOEmbedding` is injective. -/
theorem injective (ι : CPOEmbedding S T) : Function.Injective ι :=
  fun _ _ h ↦ le_antisymm (ι.map_le_iff.mp h.le) (ι.map_le_iff.mp h.ge)

/-- Every element in the image of a `CPOEmbedding` is compact. -/
theorem isCompactElement_apply (ι : CPOEmbedding S T) (s : S) : IsCompactElement (ι s) := by
  have hmem : ι s ∈ Set.range ι.toFun := ⟨s, rfl⟩
  rw [ι.range_eq_compacts'] at hmem
  exact hmem

/-- Every compact element of `T` lies in the range of `ι`. -/
theorem exists_eq_of_isCompactElement (ι : CPOEmbedding S T) {t : T} (ht : IsCompactElement t) :
    ∃ s : S, ι s = t := by
  have hmem : t ∈ {x : T | IsCompactElement x} := ht
  rw [← ι.range_eq_compacts'] at hmem
  exact hmem

/-- Membership in `Set.range ι` is equivalent to compactness. -/
theorem mem_range_iff_isCompactElement (ι : CPOEmbedding S T) {t : T} :
    t ∈ Set.range ι ↔ IsCompactElement t := by
  change t ∈ Set.range ι.toFun ↔ IsCompactElement t
  rw [ι.range_eq_compacts']
  rfl

/-- Definition `def:revinj` (`main.tex:497–503`): the partial inverse `ι⁻¹ : T → S` satisfying
`ι.rev (ι s) = s` on `Set.range ι` and `ι.rev t = ⊥` outside `Set.range ι`. -/
noncomputable def rev (ι : CPOEmbedding S T) (t : T) : S :=
  @dite _ (∃ s : S, ι s = t) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ ⊥)

/-- On elements `ι s` in the image, `ι.rev (ι s) = s` (`main.tex:500`). -/
@[simp]
theorem rev_apply (ι : CPOEmbedding S T) (s : S) : ι.rev (ι s) = s := by
  classical
  change (if h : ∃ s' : S, ι s' = ι s then h.choose else ⊥) = s
  have hex : ∃ s' : S, ι s' = ι s := ⟨s, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact ι.injective hex.choose_spec

/-- Outside `Set.range ι`, `ι.rev t = ⊥` (`main.tex:502`). -/
theorem rev_of_not_mem_range (ι : CPOEmbedding S T) {t : T} (ht : t ∉ Set.range ι) :
    ι.rev t = ⊥ := by
  classical
  change (if h : ∃ s' : S, ι s' = t then h.choose else ⊥) = ⊥
  have hne : ¬ ∃ s' : S, ι s' = t := ht
  simp only [hne, ↓reduceDIte]

/-- For any compact element `t : T`, `ι (ι.rev t) = t`. -/
theorem apply_rev_of_isCompactElement (ι : CPOEmbedding S T) {t : T} (ht : IsCompactElement t) :
    ι (ι.rev t) = t := by
  obtain ⟨s, rfl⟩ := ι.exists_eq_of_isCompactElement ht
  rw [ι.rev_apply]

/-- Uniqueness of the partial inverse in Definition `def:revinj` (`main.tex:500–502`). -/
theorem rev_unique (ι : CPOEmbedding S T) {g : T → S}
    (hcomp : ∀ s : S, g (ι s) = s) (hnon : ∀ t : T, t ∉ Set.range ι → g t = ⊥) :
    g = ι.rev := by
  funext t
  by_cases ht : t ∈ Set.range ι
  · obtain ⟨s, rfl⟩ := ht
    rw [hcomp, ι.rev_apply]
  · rw [hnon t ht, ι.rev_of_not_mem_range ht]

end CPOEmbedding

/-- Example `ex:embeddings` (`main.tex:484–489`): canonical embedding `ℕ → ℕ∞`. -/
def enatEmbedding : CPOEmbedding ℕ ℕ∞ where
  toFun := Nat.cast
  map_le_iff' := ENat.natCast_le_natCast
  map_bot' := rfl
  range_eq_compacts' := by
    ext x
    simp [enat_isCompactElement_iff, eq_comm]

/-- Evaluation of `enatEmbedding`. -/
@[simp]
theorem enatEmbedding_apply (n : ℕ) : enatEmbedding n = (n : ℕ∞) := by
  change enatEmbedding.toFun n = (n : ℕ∞)
  rw [enatEmbedding]

/-- Example `ex:embeddings` (`main.tex:487–488`): canonical identity embedding `Flat A → Flat A`. -/
def flatEmbedding (A : Type u) : CPOEmbedding (Flat A) (Flat A) where
  toFun := id
  map_le_iff' := Iff.rfl
  map_bot' := rfl
  range_eq_compacts' := by
    ext x
    simp [Flat.isCompactElement_all]

/-- Evaluation of `flatEmbedding`. -/
@[simp]
theorem flatEmbedding_apply {A : Type u} (x : Flat A) : flatEmbedding A x = x := by
  change (flatEmbedding A).toFun x = x
  rw [flatEmbedding]
  rfl

/-- Bundled compact elements of a `CompletePartialOrder`, carrying the induced PPO structure
for canonical-inclusion lifting in Corollary `cor:lifting` (`main.tex:527–534`). -/
@[ext]
structure CompactElem (T : Type u) [CompletePartialOrder T] where
  /-- Underlying element of `T`. -/
  val : T
  /-- Witness that `val` is compact in `T`. -/
  isCompact : IsCompactElement val

namespace CompactElem

section Instances

variable {T : Type u} [CompletePartialOrder T]

instance instPartialOrder : PartialOrder (CompactElem T) :=
  PartialOrder.lift CompactElem.val (fun _ _ h ↦ CompactElem.ext h)

instance instOrderBot : OrderBot (CompactElem T) where
  bot := ⟨⊥, IsCompactElement.bot⟩
  bot_le _ := bot_le

end Instances

/-- Canonical inclusion of the PPO `CompactElem T` into an algebraic CPO `T`. -/
def embedding (T : Type u) [CompletePartialOrder T] [IsAlgebraicCPO T] :
    CPOEmbedding (CompactElem T) T where
  toFun := CompactElem.val
  map_le_iff' := Iff.rfl
  map_bot' := rfl
  range_eq_compacts' := by
    ext t
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.isCompact, fun ht ↦ ⟨⟨t, ht⟩, rfl⟩⟩

/-- Evaluation of the canonical compact-element inclusion `CompactElem.embedding`. -/
@[simp]
theorem embedding_apply {T : Type u} [CompletePartialOrder T] [IsAlgebraicCPO T]
    (x : CompactElem T) : CompactElem.embedding T x = x.val := by
  change (CompactElem.embedding T).toFun x = x.val
  rw [CompactElem.embedding]

end CompactElem

end EmbeddingsAndLifting

section LiftingTheorem

variable {S₁ : Type u} {T₁ : Type v} {S₂ : Type w} {T₂ : Type z}
  [PartialOrder S₁] [OrderBot S₁] [CompletePartialOrder T₁] [IsAlgebraicCPO T₁]
  [PartialOrder S₂] [OrderBot S₂] [CompletePartialOrder T₂] [IsAlgebraicCPO T₂]

/-- The continuous lift of a monotone map `f₀ : S₁ → S₂` along two CPO embeddings
`ι₁ : CPOEmbedding S₁ T₁` and `ι₂ : CPOEmbedding S₂ T₂`, defined by
`liftFun ι₁ ι₂ f₀ x = sSup ((ι₂ ∘ f₀ ∘ ι₁.rev) '' {k | IsCompactElement k ∧ k ≤ x})`. -/
noncomputable def liftFun (ι₁ : CPOEmbedding S₁ T₁) (ι₂ : CPOEmbedding S₂ T₂)
    (f₀ : S₁ → S₂) (x : T₁) : T₂ :=
  sSup ((fun k ↦ ι₂ (f₀ (ι₁.rev k))) '' {k : T₁ | IsCompactElement k ∧ k ≤ x})

private lemma liftFun_image_directed (ι₁ : CPOEmbedding S₁ T₁) (ι₂ : CPOEmbedding S₂ T₂)
    {f₀ : S₁ → S₂} (hf₀ : Monotone f₀) (x : T₁) :
    DirectedOn (· ≤ ·)
      ((fun k ↦ ι₂ (f₀ (ι₁.rev k))) '' {k : T₁ | IsCompactElement k ∧ k ≤ x}) := by
  have hdir := (IsAlgebraicCPO.compacts_below_directed x).2
  rintro _ ⟨k₁, ⟨hk₁, hle₁⟩, rfl⟩ _ ⟨k₂, ⟨hk₂, hle₂⟩, rfl⟩
  obtain ⟨k₃, ⟨hk₃, hle₃⟩, hk₁₃, hk₂₃⟩ := hdir k₁ ⟨hk₁, hle₁⟩ k₂ ⟨hk₂, hle₂⟩
  refine ⟨ι₂ (f₀ (ι₁.rev k₃)), ⟨k₃, ⟨hk₃, hle₃⟩, rfl⟩, ?_, ?_⟩
  · apply ι₂.monotone
    apply hf₀
    rw [← ι₁.map_le_iff, ι₁.apply_rev_of_isCompactElement hk₁, ι₁.apply_rev_of_isCompactElement hk₃]
    exact hk₁₃
  · apply ι₂.monotone
    apply hf₀
    rw [← ι₁.map_le_iff, ι₁.apply_rev_of_isCompactElement hk₂, ι₁.apply_rev_of_isCompactElement hk₃]
    exact hk₂₃

/-- Monotonicity of `liftFun`. -/
theorem liftFun_monotone (ι₁ : CPOEmbedding S₁ T₁) (ι₂ : CPOEmbedding S₂ T₂)
    {f₀ : S₁ → S₂} (hf₀ : Monotone f₀) :
    Monotone (liftFun ι₁ ι₂ f₀) := by
  intro x y hxy
  have hdx := liftFun_image_directed ι₁ ι₂ hf₀ x
  have hdy := liftFun_image_directed ι₁ ι₂ hf₀ y
  refine hdx.sSup_le ?_
  rintro _ ⟨k, ⟨hk, hkx⟩, rfl⟩
  exact hdy.le_sSup ⟨k, ⟨hk, hkx.trans hxy⟩, rfl⟩

/-- Agreement of `liftFun` with `ι₂ ∘ f₀ ∘ ι₁.rev` on all compact elements of `T₁`. -/
theorem liftFun_apply_compact (ι₁ : CPOEmbedding S₁ T₁) (ι₂ : CPOEmbedding S₂ T₂)
    {f₀ : S₁ → S₂} (hf₀ : Monotone f₀) {t : T₁} (ht : IsCompactElement t) :
    liftFun ι₁ ι₂ f₀ t = ι₂ (f₀ (ι₁.rev t)) := by
  have hdt := liftFun_image_directed ι₁ ι₂ hf₀ t
  refine le_antisymm ?_ ?_
  · refine hdt.sSup_le ?_
    rintro _ ⟨k, ⟨hk, hkt⟩, rfl⟩
    apply ι₂.monotone
    apply hf₀
    rw [← ι₁.map_le_iff, ι₁.apply_rev_of_isCompactElement hk, ι₁.apply_rev_of_isCompactElement ht]
    exact hkt
  · exact hdt.le_sSup ⟨t, ⟨ht, le_rfl⟩, rfl⟩

/-- Agreement of `liftFun` on embedded elements: `liftFun ι₁ ι₂ f₀ (ι₁ s) = ι₂ (f₀ s)`. -/
theorem liftFun_apply_embed (ι₁ : CPOEmbedding S₁ T₁) (ι₂ : CPOEmbedding S₂ T₂)
    {f₀ : S₁ → S₂} (hf₀ : Monotone f₀) (s : S₁) :
    liftFun ι₁ ι₂ f₀ (ι₁ s) = ι₂ (f₀ s) := by
  rw [liftFun_apply_compact ι₁ ι₂ hf₀ (ι₁.isCompactElement_apply s), ι₁.rev_apply]

/-- `liftFun` is Scott-continuous. -/
theorem liftFun_scottContinuous (ι₁ : CPOEmbedding S₁ T₁) (ι₂ : CPOEmbedding S₂ T₂)
    {f₀ : S₁ → S₂} (hf₀ : Monotone f₀) :
    ScottContinuous (liftFun ι₁ ι₂ f₀) := by
  rw [scottContinuous_iff_cpo]
  intro d ⟨hne, hdir⟩
  have hmono := liftFun_monotone ι₁ ι₂ hf₀
  have hdir_img : DirectedOn (· ≤ ·) (liftFun ι₁ ι₂ f₀ '' d) :=
    hdir.mono_comp (fun _ _ h ↦ hmono h)
  refine ⟨⟨hne.image _, hdir_img⟩, le_antisymm ?_ ?_⟩
  · have hds := liftFun_image_directed ι₁ ι₂ hf₀ (sSup d)
    refine hds.sSup_le ?_
    rintro _ ⟨k, ⟨hk, hkle⟩, rfl⟩
    obtain ⟨t, ht, hkt⟩ := (isCompactElement_iff_cpo.mp hk) d ⟨hne, hdir⟩ hkle
    have hle_t : ι₂ (f₀ (ι₁.rev k)) ≤ liftFun ι₁ ι₂ f₀ t :=
      (liftFun_image_directed ι₁ ι₂ hf₀ t).le_sSup ⟨k, ⟨hk, hkt⟩, rfl⟩
    exact hle_t.trans (hdir_img.le_sSup ⟨t, ht, rfl⟩)
  · refine hdir_img.sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hmono (hdir.le_sSup ht)

/-- Uniqueness of the continuous lift: any Scott-continuous function agreeing with
`ι₂ ∘ f₀ ∘ ι₁.rev` on compact elements equals `liftFun ι₁ ι₂ f₀`. -/
theorem liftFun_unique (ι₁ : CPOEmbedding S₁ T₁) (ι₂ : CPOEmbedding S₂ T₂)
    {f₀ : S₁ → S₂} {f : T₁ → T₂} (hf : ScottContinuous f)
    (hagree : ∀ t : T₁, IsCompactElement t → f t = ι₂ (f₀ (ι₁.rev t))) :
    f = liftFun ι₁ ι₂ f₀ := by
  funext x
  have hdir_k := IsAlgebraicCPO.compacts_below_directed x
  have hxeq := IsAlgebraicCPO.eq_sSup_compacts_below x
  have hcont := (scottContinuous_iff_cpo.mp hf) _ hdir_k
  conv_lhs => rw [hxeq]
  rw [hcont.2]
  unfold liftFun
  congr 1
  ext y
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (hagree k hk.1).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, hagree k hk.1⟩

/-- Theorem `th:lifting` (`main.tex:517–523`, repaired): given two order-reflecting embeddings
`ι₁ : CPOEmbedding S₁ T₁`, `ι₂ : CPOEmbedding S₂ T₂` and a monotone function `f₀ : S₁ → S₂`,
there exists a unique Scott-continuous function `f : T₁ → T₂` agreeing with
`ι₂ ∘ f₀ ∘ ι₁.rev` on all compact elements of `T₁` (equivalently `f (ι₁ s) = ι₂ (f₀ s)` for
all `s : S₁`). -/
theorem continuous_lifting (ι₁ : CPOEmbedding S₁ T₁) (ι₂ : CPOEmbedding S₂ T₂)
    {f₀ : S₁ → S₂} (hf₀ : Monotone f₀) :
    ∃! f : T₁ → T₂, ScottContinuous f ∧
      ∀ t : T₁, IsCompactElement t → f t = ι₂ (f₀ (ι₁.rev t)) := by
  refine ⟨liftFun ι₁ ι₂ f₀,
    ⟨liftFun_scottContinuous ι₁ ι₂ hf₀, fun _ ht ↦ liftFun_apply_compact ι₁ ι₂ hf₀ ht⟩, ?_⟩
  rintro f ⟨hf, hagree⟩
  exact liftFun_unique ι₁ ι₂ hf hagree

/-- Corollary `cor:lifting` (`main.tex:527–534`, point-on-`S₁` form): given two embeddings
`ι₁ : CPOEmbedding S₁ T₁`, `ι₂ : CPOEmbedding S₂ T₂` and a monotone `f₀ : S₁ → S₂`, there
exists a unique Scott-continuous `f : T₁ → T₂` satisfying `∀ s : S₁, f (ι₁ s) = ι₂ (f₀ s)`. -/
theorem continuous_lifting_embed (ι₁ : CPOEmbedding S₁ T₁) (ι₂ : CPOEmbedding S₂ T₂)
    {f₀ : S₁ → S₂} (hf₀ : Monotone f₀) :
    ∃! f : T₁ → T₂, ScottContinuous f ∧ ∀ s : S₁, f (ι₁ s) = ι₂ (f₀ s) := by
  refine ⟨liftFun ι₁ ι₂ f₀,
    ⟨liftFun_scottContinuous ι₁ ι₂ hf₀, liftFun_apply_embed ι₁ ι₂ hf₀⟩, ?_⟩
  rintro f ⟨hf, hagree⟩
  refine liftFun_unique ι₁ ι₂ hf fun t ht ↦ ?_
  obtain ⟨s, rfl⟩ := ι₁.exists_eq_of_isCompactElement ht
  rw [ι₁.rev_apply, hagree s]

/-- Corollary `cor:lifting` (`main.tex:527–534`, canonical-inclusion form): for two algebraic
CPOs `T₁`, `T₂` and any monotone function `f₀ : CompactElem T₁ → CompactElem T₂` between their
compact subsets under the induced orders, there exists a unique Scott-continuous `f : T₁ → T₂`
extending `f₀` on compact elements. -/
theorem continuous_lifting_inclusion
    {f₀ : CompactElem T₁ → CompactElem T₂} (hf₀ : Monotone f₀) :
    ∃! f : T₁ → T₂, ScottContinuous f ∧ ∀ s : CompactElem T₁, f s.val = (f₀ s).val := by
  simpa only [CompactElem.embedding_apply] using
    continuous_lifting_embed (CompactElem.embedding T₁) (CompactElem.embedding T₂) hf₀

end LiftingTheorem

section CounterexamplesAndWitnesses

/-- Disproof of the literal global equality `f = ι₂ ∘ f₀ ∘ ι₁.rev` in Theorem `th:lifting`
(`main.tex:522`): taking `ι₁ = ι₂ = enatEmbedding : ℕ → ℕ∞` and `f₀ = id : ℕ → ℕ`, no
Scott-continuous function `f : ℕ∞ → ℕ∞` satisfies `f = enatEmbedding ∘ id ∘ enatEmbedding.rev`
on all of `ℕ∞` (since `enatEmbedding.rev ⊤ = 0`, contradicting monotonicity at `1 ≤ ⊤`). -/
theorem lifting_literal_eq_counterexample :
    ¬ ∃ f : ℕ∞ → ℕ∞, ScottContinuous f ∧
      f = fun t ↦ enatEmbedding ((id : ℕ → ℕ) (enatEmbedding.rev t)) := by
  rintro ⟨f, hf, rfl⟩
  have hmono : Monotone (fun t : ℕ∞ ↦ enatEmbedding (enatEmbedding.rev t)) := hf.monotone
  have hle : enatEmbedding (enatEmbedding.rev (1 : ℕ∞)) ≤
      enatEmbedding (enatEmbedding.rev (⊤ : ℕ∞)) := hmono le_top
  have hrev1 : enatEmbedding.rev (1 : ℕ∞) = 1 := enatEmbedding.rev_apply 1
  have htop_not_mem : (⊤ : ℕ∞) ∉ Set.range enatEmbedding := by
    rw [enatEmbedding.mem_range_iff_isCompactElement, enat_isCompactElement_iff]
    rintro ⟨n, hn⟩
    exact ENat.natCast_ne_top n hn.symm
  have hrevTop : enatEmbedding.rev (⊤ : ℕ∞) = 0 :=
    enatEmbedding.rev_of_not_mem_range htop_not_mem
  rw [hrev1, hrevTop] at hle
  simp at hle

/-- A 3-element linear CPO used in `lifting_raw_embedding_counterexample` to show that omitting
order-reflection from Definition `def:embedding` (`main.tex:470–482`) falsifies Theorem
`th:lifting` and Corollary `cor:lifting`. -/
inductive ThreeChain : Type
  /-- Bottom element `0`. -/
  | bot
  /-- Middle element `1`. -/
  | mid
  /-- Top element `2`. -/
  | top
  deriving DecidableEq

namespace ThreeChain

/-- Rank map into `ℕ` defining the linear order `bot < mid < top`. -/
def rank : ThreeChain → ℕ
  | bot => 0
  | mid => 1
  | top => 2

instance instLinearOrder : LinearOrder ThreeChain :=
  LinearOrder.lift' rank (by intro a b; cases a <;> cases b <;> decide)

instance instOrderBot : OrderBot ThreeChain where
  bot := ThreeChain.bot
  bot_le x := by cases x <;> decide

noncomputable instance instCompleteLattice : CompleteLattice ThreeChain where
  sup x y := max x y
  le_sup_left := le_max_left
  le_sup_right := le_max_right
  sup_le _ _ _ := max_le
  inf x y := min x y
  inf_le_left := min_le_left
  inf_le_right := min_le_right
  le_inf _ _ _ := le_min
  top := ThreeChain.top
  le_top x := by cases x <;> decide
  bot := ThreeChain.bot
  bot_le x := by cases x <;> decide
  sSup s :=
    @ite _ (ThreeChain.top ∈ s) (Classical.dec _) ThreeChain.top
      (@ite _ (ThreeChain.mid ∈ s) (Classical.dec _) ThreeChain.mid ThreeChain.bot)
  isLUB_sSup s := by
    classical
    refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
    · cases x with
      | bot => exact bot_le
      | mid =>
        by_cases htop : ThreeChain.top ∈ s
        · simp only [htop, ↓reduceIte]
          decide
        · simp only [htop, ↓reduceIte, hx, le_rfl]
      | top =>
        simp only [hx, ↓reduceIte, le_rfl]
    · by_cases htop : ThreeChain.top ∈ s
      · simp only [htop, ↓reduceIte]
        exact hu htop
      · by_cases hmid : ThreeChain.mid ∈ s
        · simp only [htop, hmid, ↓reduceIte]
          exact hu hmid
        · simp only [htop, hmid, ↓reduceIte]
          exact bot_le
  sInf s :=
    @ite _ (ThreeChain.bot ∈ s) (Classical.dec _) ThreeChain.bot
      (@ite _ (ThreeChain.mid ∈ s) (Classical.dec _) ThreeChain.mid ThreeChain.top)
  isGLB_sInf s := by
    classical
    refine ⟨fun x hx ↦ ?_, fun l hl ↦ ?_⟩
    · cases x with
      | bot =>
        simp only [hx, ↓reduceIte, le_rfl]
      | mid =>
        by_cases hbot : ThreeChain.bot ∈ s
        · simp only [hbot, ↓reduceIte]
          exact bot_le
        · simp only [hbot, ↓reduceIte, hx, le_rfl]
      | top =>
        split_ifs <;> decide
    · by_cases hbot : ThreeChain.bot ∈ s
      · simp only [hbot, ↓reduceIte]
        exact hl hbot
      · by_cases hmid : ThreeChain.mid ∈ s
        · simp only [hbot, hmid, ↓reduceIte]
          exact hl hmid
        · simp only [hbot, hmid, ↓reduceIte]
          cases l <;> decide

private lemma isCompactElement_all (x : ThreeChain) : IsCompactElement x := by
  rw [isCompactElement_iff_cpo]
  intro d ⟨⟨y, hy⟩, _⟩ hle
  classical
  change x ≤ (if ThreeChain.top ∈ d then ThreeChain.top
    else if ThreeChain.mid ∈ d then ThreeChain.mid else ThreeChain.bot) at hle
  split_ifs at hle with h1 h2
  · exact ⟨ThreeChain.top, h1, hle⟩
  · exact ⟨ThreeChain.mid, h2, hle⟩
  · exact ⟨y, hy, hle.trans bot_le⟩

instance instIsAlgebraicCPO : IsAlgebraicCPO ThreeChain where
  compacts_below_directed s :=
    isDirectedSet_of_linearOrder ⟨⊥, isCompactElement_all ⊥, bot_le⟩
  eq_sSup_compacts_below s := by
    symm
    have hgr : IsGreatest {k : ThreeChain | IsCompactElement k ∧ k ≤ s} s :=
      ⟨⟨isCompactElement_all s, le_rfl⟩, fun _ hk ↦ hk.2⟩
    exact hgr.isLUB.sSup_eq

end ThreeChain

/-- Disproof of Theorem `th:lifting` (`main.tex:517–523`) under the literal Definition
`def:embedding` (`RawEmbedding`, `main.tex:470–482`, lacking order-reflection), even when the
agreement condition is restricted to compact elements: taking `S₁ = Flat Bool`, `T₁ = ThreeChain`
with the monotone bijection `⊥ ↦ bot`, `of false ↦ mid`, `of true ↦ top`, `S₂ = T₂ = Flat Bool`
with `ι₂ = id`, and `f₀ = id`, no Scott-continuous `f : ThreeChain → Flat Bool` satisfies
`∀ s, f (ι₁ s) = ι₂ (f₀ s)`. -/
theorem lifting_raw_embedding_counterexample :
    ∃ (ι₁ : RawEmbedding (Flat Bool) ThreeChain)
      (ι₂ : RawEmbedding (Flat Bool) (Flat Bool))
      (f₀ : Flat Bool → Flat Bool),
      Monotone f₀ ∧
      ¬ ∃ f : ThreeChain → Flat Bool, ScottContinuous f ∧
        ∀ s : Flat Bool, f (ι₁.toFun s) = ι₂.toFun (f₀ s) := by
  let g : Flat Bool → ThreeChain := fun x ↦
    match x.toOption with
    | none => ThreeChain.bot
    | some false => ThreeChain.mid
    | some true => ThreeChain.top
  have hg_inj : Function.Injective g := by
    rintro ⟨a⟩ ⟨b⟩ hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => cases b <;> cases hab
    | some a =>
      cases b with
      | none => cases a <;> cases hab
      | some b => cases a <;> cases b <;> first | rfl | cases hab
  have hg_mono : Monotone g := by
    rintro ⟨a⟩ ⟨b⟩ h
    rcases Flat.le_iff.mp h with hbot | heq
    · have ha : a = none := congrArg Flat.toOption hbot
      subst ha
      exact bot_le
    · rw [heq]
  have hg_range : Set.range g = {t : ThreeChain | IsCompactElement t} := by
    ext t
    simp only [Set.mem_range, Set.mem_ofPred_eq, ThreeChain.isCompactElement_all, iff_true]
    cases t with
    | bot => exact ⟨⊥, rfl⟩
    | mid => exact ⟨Flat.of false, rfl⟩
    | top => exact ⟨Flat.of true, rfl⟩
  let ι₁ : RawEmbedding (Flat Bool) ThreeChain :=
    { toFun := g
      injective' := hg_inj
      map_bot' := rfl
      monotone' := hg_mono
      range_eq_compacts' := hg_range }
  let ι₂ : RawEmbedding (Flat Bool) (Flat Bool) :=
    { toFun := id
      injective' := Function.injective_id
      map_bot' := rfl
      monotone' := monotone_id
      range_eq_compacts' := by ext x; simp [Flat.isCompactElement_all] }
  refine ⟨ι₁, ι₂, id, monotone_id, ?_⟩
  rintro ⟨f, hf, hagree⟩
  have hmid : f ThreeChain.mid = Flat.of false := hagree (Flat.of false)
  have htop : f ThreeChain.top = Flat.of true := hagree (Flat.of true)
  have hle : ThreeChain.mid ≤ ThreeChain.top := by decide
  have hfle := hf.monotone hle
  rw [hmid, htop, Flat.of_le_iff, Flat.of_inj] at hfle
  cases hfle

/-- Concrete non-degenerate witness for `continuous_lifting`: lifting the non-constant
monotone function `f₀ : ℕ → Flat ℕ` (`0 ↦ ⊥`, `n + 1 ↦ Flat.of 42`) along `enatEmbedding` and
`flatEmbedding ℕ` produces a Scott-continuous function sending `0 ↦ ⊥`, `1 ↦ Flat.of 42`, and
`⊤ ↦ Flat.of 42`. -/
theorem continuous_lifting_nonvacuity_witness :
    let f₀ : ℕ → Flat ℕ := fun n ↦ if n = 0 then ⊥ else Flat.of 42
    ∃ f : ℕ∞ → Flat ℕ, ScottContinuous f ∧
      (∀ n : ℕ, f (n : ℕ∞) = f₀ n) ∧ f 0 = ⊥ ∧ f 1 = Flat.of 42 ∧ f ⊤ = Flat.of 42 := by
  intro f₀
  have hf₀ : Monotone f₀ := by
    intro m n hmn
    by_cases hm : m = 0
    · simp [f₀, hm]
    · have hn : n ≠ 0 := by omega
      simp [f₀, hm, hn]
  obtain ⟨f, ⟨hf, hagree⟩, _⟩ := continuous_lifting_embed enatEmbedding (flatEmbedding ℕ) hf₀
  refine ⟨f, hf, hagree, ?_, ?_, ?_⟩
  · simpa [f₀] using hagree 0
  · simpa [f₀] using hagree 1
  · have hle : f 1 ≤ f ⊤ := hf.monotone le_top
    have h1 : f 1 = Flat.of 42 := by simpa [f₀] using hagree 1
    rw [h1, Flat.of_le_iff] at hle
    exact hle

end CounterexamplesAndWitnesses

end Papers.arxiv_2309_13802
