module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartnick, Merlin Incerti-Medici,
   "Automorphisms of self-similar trees", arXiv:2312.03334, https://arxiv.org/abs/2312.03334.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2312_03334.Covering
public import Papers.arxiv_2312_03334.MyhillNerode
public import Papers.arxiv_2312_03334.TruncatedSubtrees

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Geometric Moore's Algorithm and Computable Minimal Covering Quotient

Formalization under standard Lean axioms of the geometric Moore algorithm, computable minimal
covering quotient, and multigraph loop-bound counterexample from Section 4.4 of Tobias Hartnick
and Merlin Incerti-Medici, *Automorphisms of self-similar trees* (`arXiv:2312.03334`).

## Main declarations

* `IsFinsetPartition`, `refinePair`, `coarsestCommonRefinement`, `edgeCountInto`,
  `totalEdgeCount`, `countSplitPartition`, `mooreStepLiteral`, `moorePartitionLiteral`,
  `mooreStep`, `moorePartition`, `nerodePartition`, `sameBlock_mooreStep_iff`,
  `sameBlock_moorePartition_iff`, `moorePartition_eq_nerodePartition`:
  coarsest common refinement, literal and repaired geometric Moore algorithms, and correctness
  proposition (Definition `\label{def:Moore}`, Proposition line 835).
* `decidableRel_graphNerodeRel`, `mooreMinimalQuotient`,
  `mooreMinimalQuotient_iso_minimalQuotient`:
  computable decision procedure for `≡` and computable minimal covering quotient
  (Corollary `\label{MooreExist}`).
* `twoVertexMultigraphHom`, `twoVertexMultigraph`, `mooreLiteral_counterexample`:
  concrete two-vertex directed multigraph refuting the literal loop bound `n ≤ |Q|` in
  Definition `\label{def:Moore}` and confirming the repaired `n ≤ |E|` bound.

## Source correspondence

* Section 4.4, Corollary `\label{MooreExist}` (lines 804–807):
  `decidableRel_graphNerodeRel`, `mooreMinimalQuotient`,
  `mooreMinimalQuotient_iso_minimalQuotient`.
* Section 4.4, Notation & Definition `\label{def:Moore}` (lines 809–834):
  `refinePair`, `coarsestCommonRefinement`, `edgeCountInto`, `countSplitPartition`,
  `mooreStepLiteral`, `moorePartitionLiteral`, `mooreStep`, `moorePartition`.
* Section 4.4, Proposition (lines 835–843, repaired for multigraphs):
  `sameBlock_mooreStep_iff`, `sameBlock_moorePartition_iff`, `moorePartition_eq_nerodePartition`.

## Formalization Notes

* Section 4.4, Notation (line 815), Definition `\label{def:Moore}` (lines 824–831), and
  Proposition (line 835): the stated loop range `n ≤ |Q|` assumes at most `|Q|` outgoing edges
  from a vertex into a block `P`, which fails for directed multigraphs with parallel edges.
  Witnessed by `twoVertexMultigraph` (`mooreLiteral_counterexample`) and repaired by replacing
  `|Q|` with the total edge count `|E|` (`totalEdgeCount A`).
-/

public section

namespace Papers.arxiv_2312_03334

universe u v

/-! ### 4. Partitions, coarsest common refinement, and geometric Moore algorithm -/

/-- A finset of finsets `P` is a partition of `α` if its blocks are nonempty, pairwise disjoint,
and cover `α`. -/
def IsFinsetPartition {α : Type u} (P : Finset (Finset α)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (∀ a : α, ∃ B ∈ P, a ∈ B)

private theorem isFinsetPartition_ext {α : Type u}
    {P₁ P₂ : Finset (Finset α)} (h₁ : IsFinsetPartition P₁) (h₂ : IsFinsetPartition P₂)
    (hsame : ∀ a b : α, (∃ B ∈ P₁, a ∈ B ∧ b ∈ B) ↔ (∃ B ∈ P₂, a ∈ B ∧ b ∈ B)) :
    P₁ = P₂ := by
  have hsub {Q₁ Q₂ : Finset (Finset α)} (hQ₁ : IsFinsetPartition Q₁) (hQ₂ : IsFinsetPartition Q₂)
      (hs : ∀ a b : α, (∃ B ∈ Q₁, a ∈ B ∧ b ∈ B) ↔ (∃ B ∈ Q₂, a ∈ B ∧ b ∈ B)) :
      Q₁ ⊆ Q₂ := by
    intro B hB
    obtain ⟨a, ha⟩ := hQ₁.1 B hB
    obtain ⟨B', hB', ha'⟩ := hQ₂.2.2 a
    have hEq : B = B' := by
      ext x
      constructor
      · intro hx
        obtain ⟨C, hC, haC, hxC⟩ := (hs a x).mp ⟨B, hB, ha, hx⟩
        have hCB' : C = B' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hQ₂.2.1 C hC B' hB' hne) haC ha'
        exact hCB' ▸ hxC
      · intro hx
        obtain ⟨C, hC, haC, hxC⟩ := (hs a x).mpr ⟨B', hB', ha', hx⟩
        have hCB : C = B := by
          by_contra hne
          exact Finset.disjoint_left.mp (hQ₁.2.1 C hC B hB hne) haC ha
        exact hCB ▸ hxC
    exact hEq ▸ hB'
  exact Finset.Subset.antisymm (hsub h₁ h₂ hsame) (hsub h₂ h₁ fun a b ↦ (hsame a b).symm)

private theorem isFinsetPartition_trivial {α : Type u} [Fintype α] [Nonempty α] :
    IsFinsetPartition ({Finset.univ} : Finset (Finset α)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB; rw [Finset.mem_singleton.mp hB]; exact Finset.univ_nonempty
  · intro B₁ h₁ B₂ h₂ hne
    exact absurd ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm) hne
  · intro a; exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ a⟩

/-- Pairwise coarsest common refinement `P₁ ∧ P₂ = { B₁ ∩ B₂ | B₁ ∈ P₁, B₂ ∈ P₂ } \ {∅}`
(Notation, line 810). -/
def refinePair {α : Type u} [DecidableEq α] (P₁ P₂ : Finset (Finset α)) :
    Finset (Finset α) :=
  ((P₁ ×ˢ P₂).image fun p ↦ p.1 ∩ p.2).erase ∅

theorem mem_refinePair_iff {α : Type u} [DecidableEq α] (P₁ P₂ : Finset (Finset α))
    (B : Finset α) :
    B ∈ refinePair P₁ P₂ ↔ B ≠ ∅ ∧ ∃ B₁ ∈ P₁, ∃ B₂ ∈ P₂, B₁ ∩ B₂ = B := by
  simp only [refinePair, Finset.mem_erase, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨hne, B₁, B₂, ⟨h₁, h₂⟩, hEq⟩ ↦ ⟨hne, B₁, h₁, B₂, h₂, hEq⟩,
    fun ⟨hne, B₁, h₁, B₂, h₂, hEq⟩ ↦ ⟨hne, B₁, B₂, ⟨h₁, h₂⟩, hEq⟩⟩

theorem refinePair_comm {α : Type u} [DecidableEq α] (P₁ P₂ : Finset (Finset α)) :
    refinePair P₁ P₂ = refinePair P₂ P₁ := by
  ext B
  simp only [mem_refinePair_iff]
  constructor
  · rintro ⟨hne, B₁, h₁, B₂, h₂, hEq⟩
    exact ⟨hne, B₂, h₂, B₁, h₁, by rw [Finset.inter_comm, hEq]⟩
  · rintro ⟨hne, B₂, h₂, B₁, h₁, hEq⟩
    exact ⟨hne, B₁, h₁, B₂, h₂, by rw [Finset.inter_comm, hEq]⟩

theorem refinePair_assoc {α : Type u} [DecidableEq α]
    (P₁ P₂ P₃ : Finset (Finset α)) :
    refinePair (refinePair P₁ P₂) P₃ = refinePair P₁ (refinePair P₂ P₃) := by
  ext B
  simp only [mem_refinePair_iff]
  constructor
  · rintro ⟨hne, B₁₂, ⟨_, B₁, h₁, B₂, h₂, rfl⟩, B₃, h₃, hEq⟩
    have h23 : B₂ ∩ B₃ ≠ ∅ := fun h ↦ hne <| by
      rw [← hEq, Finset.inter_assoc, h, Finset.inter_empty]
    exact ⟨hne, B₁, h₁, B₂ ∩ B₃, ⟨h23, B₂, h₂, B₃, h₃, rfl⟩, by rw [← Finset.inter_assoc, hEq]⟩
  · rintro ⟨hne, B₁, h₁, B₂₃, ⟨_, B₂, h₂, B₃, h₃, rfl⟩, hEq⟩
    have h12 : B₁ ∩ B₂ ≠ ∅ := fun h ↦ hne <| by
      rw [← hEq, ← Finset.inter_assoc, h, Finset.empty_inter]
    exact ⟨hne, B₁ ∩ B₂, ⟨h12, B₁, h₁, B₂, h₂, rfl⟩, B₃, h₃, by rw [Finset.inter_assoc, hEq]⟩

theorem sameBlock_refinePair_iff {α : Type u} [DecidableEq α]
    (P₁ P₂ : Finset (Finset α)) (a b : α) :
    (∃ B ∈ refinePair P₁ P₂, a ∈ B ∧ b ∈ B) ↔
      (∃ B₁ ∈ P₁, a ∈ B₁ ∧ b ∈ B₁) ∧ (∃ B₂ ∈ P₂, a ∈ B₂ ∧ b ∈ B₂) := by
  constructor
  · rintro ⟨B, hB, ha, hb⟩
    obtain ⟨_, B₁, h₁, B₂, h₂, rfl⟩ := (mem_refinePair_iff P₁ P₂ B).mp hB
    rw [Finset.mem_inter] at ha hb
    exact ⟨⟨B₁, h₁, ha.1, hb.1⟩, ⟨B₂, h₂, ha.2, hb.2⟩⟩
  · rintro ⟨⟨B₁, h₁, ha₁, hb₁⟩, ⟨B₂, h₂, ha₂, hb₂⟩⟩
    have hne : B₁ ∩ B₂ ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a, Finset.mem_inter.mpr ⟨ha₁, ha₂⟩⟩
    exact ⟨B₁ ∩ B₂, (mem_refinePair_iff P₁ P₂ _).mpr ⟨hne, B₁, h₁, B₂, h₂, rfl⟩,
      Finset.mem_inter.mpr ⟨ha₁, ha₂⟩, Finset.mem_inter.mpr ⟨hb₁, hb₂⟩⟩

private theorem isFinsetPartition_refinePair {α : Type u} [DecidableEq α]
    {P₁ P₂ : Finset (Finset α)} (h₁ : IsFinsetPartition P₁) (h₂ : IsFinsetPartition P₂) :
    IsFinsetPartition (refinePair P₁ P₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    exact Finset.nonempty_iff_ne_empty.mpr ((mem_refinePair_iff P₁ P₂ B).mp hB).1
  · intro B hB B' hB' hne
    obtain ⟨_, A₁, hA₁, A₂, hA₂, rfl⟩ := (mem_refinePair_iff P₁ P₂ B).mp hB
    obtain ⟨_, C₁, hC₁, C₂, hC₂, rfl⟩ := (mem_refinePair_iff P₁ P₂ B').mp hB'
    refine Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
    rw [Finset.mem_inter] at hx hx'
    have h1 : A₁ = C₁ := by
      by_contra h
      exact Finset.disjoint_left.mp (h₁.2.1 A₁ hA₁ C₁ hC₁ h) hx.1 hx'.1
    have h2 : A₂ = C₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (h₂.2.1 A₂ hA₂ C₂ hC₂ h) hx.2 hx'.2
    exact hne (by rw [h1, h2])
  · intro a
    obtain ⟨B₁, hB₁, ha₁⟩ := h₁.2.2 a
    obtain ⟨B₂, hB₂, ha₂⟩ := h₂.2.2 a
    have hne : B₁ ∩ B₂ ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a, Finset.mem_inter.mpr ⟨ha₁, ha₂⟩⟩
    exact ⟨B₁ ∩ B₂, (mem_refinePair_iff P₁ P₂ _).mpr ⟨hne, B₁, hB₁, B₂, hB₂, rfl⟩,
      Finset.mem_inter.mpr ⟨ha₁, ha₂⟩⟩

/-- Coarsest common refinement `\bigwedge_{i=1}^n \mathcal{P}_i` of a list of partitions of `α`
(Notation, line 810). -/
def coarsestCommonRefinement {α : Type u} [Fintype α] [DecidableEq α]
    (Ps : List (Finset (Finset α))) : Finset (Finset α) :=
  Ps.foldl refinePair {Finset.univ}

private theorem sameBlock_foldl_refinePair_iff {α : Type u} [DecidableEq α]
    (acc : Finset (Finset α)) (Ps : List (Finset (Finset α))) (a b : α) :
    (∃ B ∈ Ps.foldl refinePair acc, a ∈ B ∧ b ∈ B) ↔
      (∃ B ∈ acc, a ∈ B ∧ b ∈ B) ∧ ∀ P ∈ Ps, ∃ B ∈ P, a ∈ B ∧ b ∈ B := by
  induction Ps generalizing acc with
  | nil => simp
  | cons P Ps ih =>
    simp only [List.foldl_cons, ih, sameBlock_refinePair_iff, List.mem_cons, forall_eq_or_imp,
      and_assoc]

private theorem isFinsetPartition_foldl_refinePair {α : Type u} [DecidableEq α]
    (acc : Finset (Finset α)) (Ps : List (Finset (Finset α)))
    (hacc : IsFinsetPartition acc) (hPs : ∀ P ∈ Ps, IsFinsetPartition P) :
    IsFinsetPartition (Ps.foldl refinePair acc) := by
  induction Ps generalizing acc with
  | nil => exact hacc
  | cons P Ps ih =>
    exact ih (refinePair acc P) (isFinsetPartition_refinePair hacc (hPs P (by simp)))
      fun Q hQ ↦ hPs Q (by simp [hQ])

theorem sameBlock_coarsestCommonRefinement_iff {α : Type u} [Fintype α] [DecidableEq α]
    (Ps : List (Finset (Finset α))) (a b : α) :
    (∃ B ∈ coarsestCommonRefinement Ps, a ∈ B ∧ b ∈ B) ↔
      ∀ P ∈ Ps, ∃ B ∈ P, a ∈ B ∧ b ∈ B := by
  unfold coarsestCommonRefinement
  rw [sameBlock_foldl_refinePair_iff]
  simp

theorem isFinsetPartition_coarsestCommonRefinement {α : Type u} [Fintype α] [DecidableEq α]
    [Nonempty α] (Ps : List (Finset (Finset α))) (hPs : ∀ P ∈ Ps, IsFinsetPartition P) :
    IsFinsetPartition (coarsestCommonRefinement Ps) :=
  isFinsetPartition_foldl_refinePair {Finset.univ} Ps isFinsetPartition_trivial hPs

/-- Number of outgoing edges from vertex `q` into a subset `P` of vertices:
`\sum_{p \in P} |q^+ \cap p^-|` (Notation, line 813). -/
def edgeCountInto (A : RootedGraph.{u, v}) [∀ x y : A, Fintype (x ⟶ y)]
    (q : A) (P : Finset A) : ℕ :=
  ∑ p ∈ P, Fintype.card (q ⟶ p)

theorem edgeCountInto_def (A : RootedGraph.{u, v}) [∀ x y : A, Fintype (x ⟶ y)]
    (q : A) (P : Finset A) :
    edgeCountInto A q P = ∑ p ∈ P, Fintype.card (q ⟶ p) := by
  rfl

/-- Total number of directed edges `|E|` of a finite rooted directed multigraph `A`. -/
def totalEdgeCount (A : RootedGraph.{u, v}) [Fintype A] [∀ x y : A, Fintype (x ⟶ y)] : ℕ :=
  ∑ x : A, ∑ y : A, Fintype.card (x ⟶ y)

theorem isFiniteGraph_of_finite (A : RootedGraph.{u, v}) [Finite A]
    [∀ x y : A, Finite (x ⟶ y)] : IsFiniteGraph A :=
  isFiniteGraph_of_finite_of_isLocallyFinite fun v ↦
    show Finite (Σ w : A, v ⟶ w) from inferInstance

theorem edgeCountInto_eq_natCard_star {A : RootedGraph.{u, v}} [∀ x y : A, Fintype (x ⟶ y)]
    (q : A) (P : Finset A) :
    edgeCountInto A q P = Nat.card { s : Quiver.Star q // s.1 ∈ P } := by
  let e : { s : Quiver.Star q // s.1 ∈ P } ≃ Σ p : P, (q ⟶ p.1) :=
    { toFun := fun s ↦ ⟨⟨s.1.1, s.2⟩, s.1.2⟩
      invFun := fun t ↦ ⟨⟨t.1.1, t.2⟩, t.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.univ_eq_attach]
  exact (Finset.sum_attach P fun p ↦ Fintype.card (q ⟶ p)).symm

theorem edgeCountInto_le_totalEdgeCount (A : RootedGraph.{u, v}) [Fintype A]
    [∀ x y : A, Fintype (x ⟶ y)] (q : A) (P : Finset A) :
    edgeCountInto A q P ≤ totalEdgeCount A := by
  calc
    edgeCountInto A q P ≤ ∑ p : A, Fintype.card (q ⟶ p) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ ≤ ∑ x : A, ∑ y : A, Fintype.card (x ⟶ y) :=
      Finset.single_le_sum (f := fun x : A ↦ ∑ y : A, Fintype.card (x ⟶ y))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)

theorem totalEdgeCount_eq_natCard_total (A : RootedGraph.{u, v}) [Fintype A]
    [∀ x y : A, Fintype (x ⟶ y)] :
    totalEdgeCount A = Nat.card (Quiver.Total A) := by
  let e : Quiver.Total A ≃ Σ x : A, Σ y : A, (x ⟶ y) :=
    { toFun := fun t ↦ ⟨t.left, t.right, t.hom⟩
      invFun := fun s ↦ ⟨s.1, s.2.1, s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun x _ ↦ (Fintype.card_sigma).symm

/-- Binary split partition `(P, n)` of `A` separating vertices with `edgeCountInto A q P = n`
from those with `edgeCountInto A q P ≠ n`, with empty parts omitted (Notation, line 813). -/
def countSplitPartition (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (P : Finset A) (n : ℕ) : Finset (Finset A) :=
  ({Finset.univ.filter fun q : A ↦ edgeCountInto A q P = n,
    Finset.univ.filter fun q : A ↦ edgeCountInto A q P ≠ n} : Finset (Finset A)).erase ∅

private theorem isFinsetPartition_countSplitPartition (A : RootedGraph.{u, v}) [Fintype A]
    [DecidableEq A] [∀ x y : A, Fintype (x ⟶ y)] (P : Finset A) (n : ℕ) :
    IsFinsetPartition (countSplitPartition A P n) := by
  let S₁ := Finset.univ.filter fun q : A ↦ edgeCountInto A q P = n
  let S₂ := Finset.univ.filter fun q : A ↦ edgeCountInto A q P ≠ n
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun q h₁ h₂ ↦
    (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hB).1
  · intro B₁ h₁ B₂ h₂ hne
    have hm₁ := Finset.mem_insert.mp (Finset.mem_erase.mp h₁).2
    have hm₂ := Finset.mem_insert.mp (Finset.mem_erase.mp h₂).2
    rcases hm₁ with rfl | h₁' <;> rcases hm₂ with rfl | h₂'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp h₂']; exact hdisj
    · rw [Finset.mem_singleton.mp h₁']; exact hdisj.symm
    · exact absurd ((Finset.mem_singleton.mp h₁').trans (Finset.mem_singleton.mp h₂').symm) hne
  · intro q
    by_cases hq : edgeCountInto A q P = n
    · have hmem : q ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
      exact ⟨S₁, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨q, hmem⟩,
        Finset.mem_insert_self _ _⟩, hmem⟩
    · have hmem : q ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
      exact ⟨S₂, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨q, hmem⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hmem⟩

private theorem sameBlock_countSplitPartition_iff (A : RootedGraph.{u, v}) [Fintype A]
    [DecidableEq A] [∀ x y : A, Fintype (x ⟶ y)] (P : Finset A) (n : ℕ) (q₁ q₂ : A) :
    (∃ B ∈ countSplitPartition A P n, q₁ ∈ B ∧ q₂ ∈ B) ↔
      (edgeCountInto A q₁ P = n ↔ edgeCountInto A q₂ P = n) := by
  let S₁ := Finset.univ.filter fun q : A ↦ edgeCountInto A q P = n
  let S₂ := Finset.univ.filter fun q : A ↦ edgeCountInto A q P ≠ n
  constructor
  · rintro ⟨B, hB, hq₁, hq₂⟩
    rcases Finset.mem_insert.mp (Finset.mem_erase.mp hB).2 with rfl | hB'
    · exact iff_of_true (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
    · rw [Finset.mem_singleton.mp hB'] at hq₁ hq₂
      exact iff_of_false (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
  · intro hiff
    by_cases h : edgeCountInto A q₁ P = n
    · have h1 : q₁ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, h⟩
      have h2 : q₂ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ q₂, hiff.mp h⟩
      exact ⟨S₁, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨q₁, h1⟩,
        Finset.mem_insert_self _ _⟩, h1, h2⟩
    · have h1 : q₁ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, h⟩
      have h2 : q₂ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ q₂, mt hiff.mpr h⟩
      exact ⟨S₂, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨q₁, h1⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, h1, h2⟩

local instance instCommRefinePair {α : Type u} [DecidableEq α] :
    Std.Commutative (refinePair (α := α)) :=
  ⟨refinePair_comm⟩

local instance instAssocRefinePair {α : Type u} [DecidableEq α] :
    Std.Associative (refinePair (α := α)) :=
  ⟨refinePair_assoc⟩

/-- Level refinement `\mathcal{P}_{n, d} = \bigwedge_{P \in \mathcal{P}_{d-1}} (P, n)`
(Definition `\label{def:Moore}`, step 3). -/
def mooreSplitLevel (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (prev : Finset (Finset A)) (n : ℕ) : Finset (Finset A) :=
  prev.fold refinePair {Finset.univ} fun P ↦ countSplitPartition A P n

private theorem isFinsetPartition_mooreSplitLevel (A : RootedGraph.{u, v}) [Fintype A]
    [DecidableEq A] [∀ x y : A, Fintype (x ⟶ y)] (prev : Finset (Finset A)) (n : ℕ) :
    IsFinsetPartition (mooreSplitLevel A prev n) := by
  have : Nonempty A := ⟨A.root⟩
  unfold mooreSplitLevel
  refine Finset.induction_on prev ?_ ?_
  · rw [Finset.fold_empty]; exact isFinsetPartition_trivial
  · intro P s hPs ih
    rw [Finset.fold_insert hPs]
    exact isFinsetPartition_refinePair (isFinsetPartition_countSplitPartition A P n) ih

private theorem sameBlock_mooreSplitLevel_iff (A : RootedGraph.{u, v}) [Fintype A]
    [DecidableEq A] [∀ x y : A, Fintype (x ⟶ y)] (prev : Finset (Finset A)) (n : ℕ)
    (q₁ q₂ : A) :
    (∃ B ∈ mooreSplitLevel A prev n, q₁ ∈ B ∧ q₂ ∈ B) ↔
      ∀ P ∈ prev, (edgeCountInto A q₁ P = n ↔ edgeCountInto A q₂ P = n) := by
  unfold mooreSplitLevel
  refine Finset.induction_on prev ?_ ?_
  · simp [Finset.fold_empty]
  · intro P s hPs ih
    simp only [Finset.fold_insert hPs, sameBlock_refinePair_iff,
      sameBlock_countSplitPartition_iff, ih, Finset.mem_insert, forall_eq_or_imp]

/-- Generic geometric Moore refinement iteration with loop upper bound `bound` on `n`. -/
def mooreStepWithBound (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (bound : ℕ) : ℕ → Finset (Finset A)
  | 0 => {Finset.univ}
  | d + 1 =>
    let prev := mooreStepWithBound A bound d
    refinePair prev (coarsestCommonRefinement
      ((List.range (bound + 1)).map fun n ↦ mooreSplitLevel A prev n))

/-- Literal step-`d` partition `\mathcal{P}_d` from Definition `\label{def:Moore}` using the
source bound `n ≤ |Q|` (line 824). -/
def mooreStepLiteral (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (d : ℕ) : Finset (Finset A) :=
  mooreStepWithBound A (Fintype.card A) d

/-- Output of the literal geometric Moore algorithm from Definition `\label{def:Moore}` using
`n ≤ |Q|`. -/
def moorePartitionLiteral (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] : Finset (Finset A) :=
  mooreStepLiteral A ((Fintype.card A + 1) ^ 2)

/-- Repaired step-`d` partition `\mathcal{P}_d` of the geometric Moore algorithm using the
edge-count bound `n ≤ |E|` (`totalEdgeCount A`). -/
def mooreStep (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (d : ℕ) : Finset (Finset A) :=
  mooreStepWithBound A (totalEdgeCount A) d

/-- Output of the repaired geometric Moore algorithm at step `(|Q| + 1)^2`. -/
def moorePartition (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] : Finset (Finset A) :=
  mooreStep A ((Fintype.card A + 1) ^ 2)

theorem isFinsetPartition_mooreStepWithBound (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (bound d : ℕ) :
    IsFinsetPartition (mooreStepWithBound A bound d) := by
  have : Nonempty A := ⟨A.root⟩
  induction d with
  | zero => exact isFinsetPartition_trivial
  | succ d ih =>
    refine isFinsetPartition_refinePair ih
      (isFinsetPartition_coarsestCommonRefinement _ fun P hP ↦ ?_)
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hP
    exact isFinsetPartition_mooreSplitLevel A _ n

theorem isFinsetPartition_mooreStep (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (d : ℕ) :
    IsFinsetPartition (mooreStep A d) :=
  isFinsetPartition_mooreStepWithBound A (totalEdgeCount A) d

theorem isFinsetPartition_moorePartition (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] :
    IsFinsetPartition (moorePartition A) :=
  isFinsetPartition_mooreStep A _

private theorem sameBlock_mooreStep_succ_iff (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (d : ℕ) (q₁ q₂ : A) :
    (∃ B ∈ mooreStep A (d + 1), q₁ ∈ B ∧ q₂ ∈ B) ↔
      (∃ B ∈ mooreStep A d, q₁ ∈ B ∧ q₂ ∈ B) ∧
        ∀ P ∈ mooreStep A d, edgeCountInto A q₁ P = edgeCountInto A q₂ P := by
  change (∃ B ∈ refinePair (mooreStep A d) (coarsestCommonRefinement _), q₁ ∈ B ∧ q₂ ∈ B) ↔ _
  rw [sameBlock_refinePair_iff, sameBlock_coarsestCommonRefinement_iff]
  refine and_congr_right fun _ ↦ ⟨fun h P hP ↦ ?_, fun h Q hQ ↦ ?_⟩
  · have hn : edgeCountInto A q₁ P < totalEdgeCount A + 1 :=
      Nat.lt_succ_of_le (edgeCountInto_le_totalEdgeCount A q₁ P)
    have hmem : mooreSplitLevel A (mooreStep A d) (edgeCountInto A q₁ P) ∈
        (List.range (totalEdgeCount A + 1)).map
          (fun n ↦ mooreSplitLevel A (mooreStep A d) n) :=
      List.mem_map.mpr ⟨_, List.mem_range.mpr hn, rfl⟩
    exact ((sameBlock_mooreSplitLevel_iff A _ _ q₁ q₂).mp (h _ hmem) P hP).mp rfl |>.symm
  · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hQ
    exact (sameBlock_mooreSplitLevel_iff A _ _ q₁ q₂).mpr fun P hP ↦ by rw [h P hP]

/-- Proposition (Section 4.4, line 835, induction invariant): after `d` iterations of the repaired
geometric Moore algorithm, two vertices lie in the same block of `\mathcal{P}_d` iff `q₁ ≡_d q₂`.
-/
theorem sameBlock_mooreStep_iff {A : RootedGraph.{u, v}} [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (hA : IsConnected A) (d : ℕ) (q₁ q₂ : A) :
    (∃ B ∈ mooreStep A d, q₁ ∈ B ∧ q₂ ∈ B) ↔ graphNerodeRelAt A d q₁ q₂ := by
  have hfin : IsFiniteGraph A := isFiniteGraph_of_finite A
  induction d generalizing q₁ q₂ with
  | zero =>
    refine ⟨fun _ ↦ graphNerodeRelAt_zero A q₁ q₂, fun _ ↦ ?_⟩
    exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ q₁, Finset.mem_univ q₂⟩
  | succ d ih =>
    simp only [sameBlock_mooreStep_succ_iff, ih q₁ q₂, graphNerodeRelAt_succ_iff hA hfin d q₁ q₂]
    have hpart := isFinsetPartition_mooreStep A d
    have hblock_iff (P : Finset A) (hP : P ∈ mooreStep A d) {c : A} (hc : c ∈ P) (x : A) :
        x ∈ P ↔ graphNerodeRelAt A d x c := by
      simp only [← ih x c]
      refine ⟨fun hx ↦ ⟨P, hP, hx, hc⟩, fun ⟨B, hB, hxB, hcB⟩ ↦ ?_⟩
      have hBP : B = P := by
        by_contra hne
        exact Finset.disjoint_left.mp (hpart.2.1 B hB P hP hne) hcB hc
      exact hBP ▸ hxB
    have hcard_block (q : A) (P : Finset A) (hP : P ∈ mooreStep A d) {c : A} (hc : c ∈ P) :
        edgeCountInto A q P = Nat.card { s : Quiver.Star q // graphNerodeRelAt A d s.1 c } := by
      rw [edgeCountInto_eq_natCard_star]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ hblock_iff P hP hc s.1)
    constructor
    · rintro ⟨_, hcounts⟩ c
      obtain ⟨P, hP, hc⟩ := hpart.2.2 c
      rw [← hcard_block q₁ P hP hc, ← hcard_block q₂ P hP hc]
      exact hcounts P hP
    · intro hcounts
      refine ⟨graphNerodeRelAt_of_succ ((graphNerodeRelAt_succ_iff hA hfin d q₁ q₂).mpr hcounts),
        fun P hP ↦ ?_⟩
      obtain ⟨c, hc⟩ := hpart.1 P hP
      rw [hcard_block q₁ P hP hc, hcard_block q₂ P hP hc]
      exact hcounts c

/-- Proposition (Section 4.4, line 835, repaired): two vertices lie in the same block of
`moorePartition A` iff they are geometric Nerode equivalent (`graphNerodeRel A`). -/
theorem sameBlock_moorePartition_iff {A : RootedGraph.{u, v}} [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (hA : IsConnected A) (q₁ q₂ : A) :
    (∃ B ∈ moorePartition A, q₁ ∈ B ∧ q₂ ∈ B) ↔ graphNerodeRel A q₁ q₂ := by
  have hfin : IsFiniteGraph A := isFiniteGraph_of_finite A
  rw [moorePartition, sameBlock_mooreStep_iff hA]
  have hge : Nat.card A ≤ (Fintype.card A + 1) ^ 2 := by
    rw [Nat.card_eq_fintype_card]
    calc
      Fintype.card A ≤ Fintype.card A + 1 := Nat.le_succ _
      _ ≤ (Fintype.card A + 1) * (Fintype.card A + 1) := Nat.le_mul_self _
      _ = (Fintype.card A + 1) ^ 2 := (sq _).symm
  exact graphNerodeRelAt_iff_graphNerodeRel_of_ge_card hA hfin hge q₁ q₂

/-- The partition of `A` into geometric Nerode equivalence classes. -/
noncomputable def nerodePartition (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A] :
    Finset (Finset A) := by
  classical
  exact Finset.univ.image fun q : A ↦ Finset.univ.filter fun p : A ↦ graphNerodeRel A q p

theorem isFinsetPartition_nerodePartition {A : RootedGraph.{u, v}} [Fintype A] [DecidableEq A]
    (hA : IsConnected A) :
    IsFinsetPartition (nerodePartition A) := by
  classical
  have heqv := graphNerodeRel_equivalence hA
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, heqv.refl q⟩⟩
  · intro B₁ h₁ B₂ h₂ hne
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp h₂
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have h12 : graphNerodeRel A q₁ q₂ :=
      heqv.trans (Finset.mem_filter.mp hx₁).2 (heqv.symm (Finset.mem_filter.mp hx₂).2)
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ heqv.trans (heqv.symm h12) h, fun h ↦ heqv.trans h12 h⟩
  · intro q
    exact ⟨_, Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, heqv.refl q⟩⟩

theorem sameBlock_nerodePartition_iff {A : RootedGraph.{u, v}} [Fintype A] [DecidableEq A]
    (hA : IsConnected A) (q₁ q₂ : A) :
    (∃ B ∈ nerodePartition A, q₁ ∈ B ∧ q₂ ∈ B) ↔ graphNerodeRel A q₁ q₂ := by
  classical
  have heqv := graphNerodeRel_equivalence hA
  constructor
  · rintro ⟨B, hB, h₁, h₂⟩
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hB
    exact heqv.trans (heqv.symm (Finset.mem_filter.mp h₁).2) (Finset.mem_filter.mp h₂).2
  · intro h
    exact ⟨_, Finset.mem_image.mpr ⟨q₁, Finset.mem_univ q₁, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, heqv.refl q₁⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ q₂, h⟩⟩

/-- Proposition (Section 4.4, line 835, repaired): the repaired geometric Moore algorithm computes
the exact geometric Nerode partition `nerodePartition A`. -/
theorem moorePartition_eq_nerodePartition {A : RootedGraph.{u, v}} [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (hA : IsConnected A) :
    moorePartition A = nerodePartition A :=
  isFinsetPartition_ext (isFinsetPartition_moorePartition A) (isFinsetPartition_nerodePartition hA)
    fun q₁ q₂ ↦ (sameBlock_moorePartition_iff hA q₁ q₂).trans
      (sameBlock_nerodePartition_iff hA q₁ q₂).symm

/-! ### 5. Corollary `\label{MooreExist}`: computable decision procedure and minimal quotient -/

/-- Computable decision procedure for `graphNerodeRel A` on a finite connected rooted directed
multigraph `A` via `moorePartition A` (Corollary `\label{MooreExist}`). -/
@[instance_reducible]
def decidableRel_graphNerodeRel (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (hA : IsConnected A) :
    DecidableRel (graphNerodeRel A) :=
  fun q₁ q₂ ↦ decidable_of_iff (∃ B ∈ moorePartition A, q₁ ∈ B ∧ q₂ ∈ B)
    (sameBlock_moorePartition_iff hA q₁ q₂)

/-- The unique block of `moorePartition A` containing `q`, computed directly without choice. -/
def mooreBlock (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (q : A) : Finset A :=
  Finset.univ.filter fun p : A ↦ ∃ B ∈ moorePartition A, q ∈ B ∧ p ∈ B

theorem mooreBlock_eq_of_mem {A : RootedGraph.{u, v}} [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] {B : Finset A} (hB : B ∈ moorePartition A) {q : A}
    (hq : q ∈ B) : mooreBlock A q = B := by
  have hpart := isFinsetPartition_moorePartition A
  ext p
  simp only [mooreBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨C, hC, hqC, hpC⟩ ↦ ?_, fun hp ↦ ⟨B, hB, hq, hp⟩⟩
  have hCB : C = B := by
    by_contra hne
    exact Finset.disjoint_left.mp (hpart.2.1 C hC B hB hne) hqC hq
  exact hCB ▸ hpC

theorem mooreBlock_mem (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (q : A) :
    mooreBlock A q ∈ moorePartition A := by
  obtain ⟨B, hB, hq⟩ := (isFinsetPartition_moorePartition A).2.2 q
  rw [mooreBlock_eq_of_mem hB hq]
  exact hB

theorem mem_mooreBlock_self (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] (q : A) :
    q ∈ mooreBlock A q := by
  obtain ⟨B, hB, hq⟩ := (isFinsetPartition_moorePartition A).2.2 q
  rw [mooreBlock_eq_of_mem hB hq]
  exact hq

/-- Common number of outgoing edges from vertices of block `B₁` into block `B₂`, computed as the
maximum over `B₁` (which is constant on every block of `moorePartition A`). -/
def mooreEdgeCount (A : RootedGraph.{u, v})
    [∀ x y : A, Fintype (x ⟶ y)] (B₁ B₂ : Finset A) : ℕ :=
  B₁.sup fun q₁ ↦ edgeCountInto A q₁ B₂

/-- Computable minimal covering quotient graph constructed from `moorePartition A`
(Remark lines 753–754 and Corollary `\label{MooreExist}`). -/
@[expose] def mooreMinimalQuotient (A : RootedGraph.{u, v}) [Fintype A] [DecidableEq A]
    [∀ x y : A, Fintype (x ⟶ y)] : RootedGraph.{u, 0} where
  V := { B : Finset A // B ∈ moorePartition A }
  quiver := ⟨fun B₁ B₂ ↦ Fin (mooreEdgeCount A B₁.1 B₂.1)⟩
  root := ⟨mooreBlock A A.root, mooreBlock_mem A A.root⟩

private theorem mooreEdgeCount_eq_edgeCountInto {A : RootedGraph.{u, v}} [Fintype A]
    [DecidableEq A] [∀ x y : A, Fintype (x ⟶ y)] (hA : IsConnected A)
    {B₁ B₂ : Finset A} (hB₁ : B₁ ∈ moorePartition A) (hB₂ : B₂ ∈ moorePartition A)
    {q₁ : A} (hq₁ : q₁ ∈ B₁) :
    mooreEdgeCount A B₁ B₂ = edgeCountInto A q₁ B₂ := by
  have hpart := isFinsetPartition_moorePartition A
  obtain ⟨q₂, hq₂⟩ := hpart.1 B₂ hB₂
  have hmem_B₂ (x : A) : x ∈ B₂ ↔ graphNerodeRel A x q₂ := by
    rw [← sameBlock_moorePartition_iff hA x q₂]
    refine ⟨fun hx ↦ ⟨B₂, hB₂, hx, hq₂⟩, fun ⟨C, hC, hxC, hq₂C⟩ ↦ ?_⟩
    have hCB₂ : C = B₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hpart.2.1 C hC B₂ hB₂ hne) hq₂C hq₂
    exact hCB₂ ▸ hxC
  have hconst (x : A) (hx : x ∈ B₁) : edgeCountInto A x B₂ = edgeCountInto A q₁ B₂ := by
    have hrel : graphNerodeRel A x q₁ :=
      (sameBlock_moorePartition_iff hA x q₁).mp ⟨B₁, hB₁, hx, hq₁⟩
    obtain ⟨v₁, hv₁⟩ := (isCovering_universalCoverProj A hA).1 x
    obtain ⟨v₂, hv₂⟩ := (isCovering_universalCoverProj A hA).1 q₁
    obtain ⟨φ⟩ := (graphNerodeRel_iff_of_proj hA hv₁ hv₂).mp hrel
    let e₁ : Quiver.Star v₁ ≃ Quiver.Star x :=
      (universalCoverStarEquiv A v₁).trans (Equiv.cast (congrArg Quiver.Star hv₁))
    let e₂ : Quiver.Star v₂ ≃ Quiver.Star q₁ :=
      (universalCoverStarEquiv A v₂).trans (Equiv.cast (congrArg Quiver.Star hv₂))
    let e : Quiver.Star x ≃ Quiver.Star q₁ :=
      e₁.symm.trans ((starEquivOfInducedSubgraphIso φ).trans e₂)
    have hcast : ∀ {a b : A} (h : a = b) (s : Quiver.Star a),
        ((Equiv.cast (congrArg Quiver.Star h) : Quiver.Star a ≃ Quiver.Star b) s).1 = s.1 := by
      rintro _ _ rfl _; rfl
    have he_rel (s : Quiver.Star x) : graphNerodeRel A s.1 (e s).1 := by
      have hs₁ : (universalCoverProj A).obj (e₁.symm s).1 = s.1 := by
        have h1 : (e₁ (e₁.symm s)).1 = (universalCoverProj A).obj (e₁.symm s).1 := by
          change ((Equiv.cast (congrArg Quiver.Star hv₁) (universalCoverStarEquiv A v₁ _))).1 = _
          rw [hcast hv₁]; rfl
        rw [← h1, e₁.apply_symm_apply]
      have hs₂ : (universalCoverProj A).obj
          (starEquivOfInducedSubgraphIso φ (e₁.symm s)).1 = (e s).1 := by
        change _ = ((Equiv.cast (congrArg Quiver.Star hv₂) (universalCoverStarEquiv A v₂ _))).1
        rw [hcast hv₂]; rfl
      refine (graphNerodeRel_iff_of_proj hA hs₁ hs₂).mpr ?_
      exact (nerodeRel_equivalence (universalCover A)).symm
        (coneType_eq_iff.mp (starEquivOfInducedSubgraphIso_coneType φ (e₁.symm s)))
    have heqv := graphNerodeRel_equivalence hA
    rw [edgeCountInto_eq_natCard_star, edgeCountInto_eq_natCard_star]
    exact Nat.card_congr
      { toFun := fun s ↦ ⟨e s.1, (hmem_B₂ _).mpr
          (heqv.trans (heqv.symm (he_rel s.1)) ((hmem_B₂ _).mp s.2))⟩
        invFun := fun t ↦ ⟨e.symm t.1, (hmem_B₂ _).mpr
          (heqv.trans (by simpa using he_rel (e.symm t.1)) ((hmem_B₂ _).mp t.2))⟩
        left_inv := fun s ↦ Subtype.ext (e.symm_apply_apply s.1)
        right_inv := fun t ↦ Subtype.ext (e.apply_symm_apply t.1) }
  exact le_antisymm (Finset.sup_le fun x hx ↦ (hconst x hx).le)
    (Finset.le_sup (f := fun x ↦ edgeCountInto A x B₂) hq₁)

/-- Corollary `\label{MooreExist}`: the computable minimal covering quotient
`mooreMinimalQuotient A` produced by the repaired geometric Moore algorithm is isomorphic to
`minimalQuotient (universalCover A)`. -/
theorem mooreMinimalQuotient_iso_minimalQuotient {A : RootedGraph.{u, v}} [Fintype A]
    [DecidableEq A] [∀ x y : A, Fintype (x ⟶ y)] (hA : IsConnected A) :
    Nonempty (mooreMinimalQuotient A ≃rq minimalQuotient (universalCover A)) := by
  have hpart := isFinsetPartition_moorePartition A
  let liftV (q : A) : universalCover A := ((isCovering_universalCoverProj A hA).1 q).choose
  have hliftV (q : A) : (universalCoverProj A).obj (liftV q) = q :=
    ((isCovering_universalCoverProj A hA).1 q).choose_spec
  let repB (B : { B : Finset A // B ∈ moorePartition A }) : A := (hpart.1 B.1 B.2).choose
  have hrepB (B : { B : Finset A // B ∈ moorePartition A }) : repB B ∈ B.1 :=
    (hpart.1 B.1 B.2).choose_spec
  let eV : mooreMinimalQuotient A ≃ minimalQuotient (universalCover A) :=
    { toFun := fun B ↦ (⟦liftV (repB B)⟧ : ConeType (universalCover A))
      invFun := Quotient.lift
        (fun v ↦ ⟨mooreBlock A ((universalCoverProj A).obj v), mooreBlock_mem A _⟩)
        fun v₁ v₂ hrel ↦ Subtype.ext <| by
          have hgr : graphNerodeRel A ((universalCoverProj A).obj v₁)
              ((universalCoverProj A).obj v₂) :=
            (graphNerodeRel_iff_of_proj hA rfl rfl).mpr hrel
          obtain ⟨B, hB, h₁, h₂⟩ := (sameBlock_moorePartition_iff hA _ _).mpr hgr
          exact (mooreBlock_eq_of_mem hB h₁).trans (mooreBlock_eq_of_mem hB h₂).symm
      left_inv := fun B ↦ Subtype.ext <| by
        change mooreBlock A ((universalCoverProj A).obj (liftV (repB B))) = B.1
        rw [hliftV, mooreBlock_eq_of_mem B.2 (hrepB B)]
      right_inv := Quotient.ind fun v ↦ coneType_eq_iff.mpr <| by
        let q := (universalCoverProj A).obj v
        let B : { B : Finset A // B ∈ moorePartition A } := ⟨mooreBlock A q, mooreBlock_mem A q⟩
        have hgr : graphNerodeRel A (repB B) q :=
          (sameBlock_moorePartition_iff hA _ _).mp ⟨B.1, B.2, hrepB B, mem_mooreBlock_self A q⟩
        exact (graphNerodeRel_iff_of_proj hA (hliftV (repB B)) rfl).mp hgr }
  have hroot : eV (mooreMinimalQuotient A).root = (minimalQuotient (universalCover A)).root := by
    apply coneType_eq_iff.mpr
    let B₀ : { B : Finset A // B ∈ moorePartition A } :=
      ⟨mooreBlock A A.root, mooreBlock_mem A A.root⟩
    have hgr : graphNerodeRel A (repB B₀) A.root :=
      (sameBlock_moorePartition_iff hA _ _).mp
        ⟨B₀.1, B₀.2, hrepB B₀, mem_mooreBlock_self A A.root⟩
    exact (graphNerodeRel_iff_of_proj hA (hliftV (repB B₀)) rfl).mp hgr
  refine ⟨rootedIsoOfEquiv eV hroot fun B₁ B₂ ↦ ?_⟩
  let q₁ := repB B₁
  let q₂ := repB B₂
  let v₁ := liftV q₁
  have hfin_hom : Finite (eV B₁ ⟶ eV B₂) := by
    have hloc := isLocallyFinite_universalCover (isFiniteGraph_of_finite A).isLocallyFinite
    have : Finite (Quiver.Star (Quotient.out (eV B₁ : ConeType (universalCover A)))) := hloc _
    exact Subtype.finite
  let _ : Fintype (B₁ ⟶ B₂) := inferInstanceAs (Fintype (Fin (mooreEdgeCount A B₁.1 B₂.1)))
  let _ := Fintype.ofFinite (eV B₁ ⟶ eV B₂)
  refine Fintype.equivOfCardEq ?_
  have hL : Fintype.card (B₁ ⟶ B₂) = Nat.card { s : Quiver.Star q₁ // s.1 ∈ B₂.1 } := by
    calc
      Fintype.card (B₁ ⟶ B₂) = mooreEdgeCount A B₁.1 B₂.1 := Fintype.card_fin _
      _ = edgeCountInto A q₁ B₂.1 := mooreEdgeCount_eq_edgeCountInto hA B₁.2 B₂.2 (hrepB B₁)
      _ = Nat.card { s : Quiver.Star q₁ // s.1 ∈ B₂.1 } := edgeCountInto_eq_natCard_star q₁ B₂.1
  have hR : Fintype.card (eV B₁ ⟶ eV B₂) =
      Nat.card { s : Quiver.Star v₁ // (⟦s.1⟧ : ConeType (universalCover A)) = eV B₂ } :=
    (Nat.card_eq_fintype_card (α := eV B₁ ⟶ eV B₂)).symm.trans
      (natCard_minimalQuotient_hom (universalCover A) (v₁ := v₁) rfl)
  rw [hL, hR]
  let eStar : Quiver.Star q₁ ≃ Quiver.Star v₁ :=
    ((universalCoverStarEquiv A v₁).trans (Equiv.cast (congrArg Quiver.Star (hliftV q₁)))).symm
  have hcast : ∀ {a b : A} (h : a = b) (s : Quiver.Star a),
      ((Equiv.cast (congrArg Quiver.Star h) : Quiver.Star a ≃ Quiver.Star b) s).1 = s.1 := by
    rintro _ _ rfl _; rfl
  have heStar_proj (s : Quiver.Star q₁) : (universalCoverProj A).obj (eStar s).1 = s.1 := by
    have h1 : (eStar.symm (eStar s)).1 = (universalCoverProj A).obj (eStar s).1 := by
      change ((Equiv.cast (congrArg Quiver.Star (hliftV q₁))
        (universalCoverStarEquiv A v₁ (eStar s)))).1 = _
      rw [hcast (hliftV q₁)]; rfl
    rw [← h1, eStar.symm_apply_apply]
  have hmem_B₂ (x : A) : x ∈ B₂.1 ↔ graphNerodeRel A x q₂ := by
    rw [← sameBlock_moorePartition_iff hA x q₂]
    refine ⟨fun hx ↦ ⟨B₂.1, B₂.2, hx, hrepB B₂⟩, fun ⟨C, hC, hxC, hq₂C⟩ ↦ ?_⟩
    have hCB₂ : C = B₂.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hpart.2.1 C hC B₂.1 B₂.2 hne) hq₂C (hrepB B₂)
    exact hCB₂ ▸ hxC
  exact Nat.card_congr
    { toFun := fun s ↦ ⟨eStar s.1, coneType_eq_iff.mpr <|
        (graphNerodeRel_iff_of_proj hA (heStar_proj s.1) (hliftV q₂)).mp ((hmem_B₂ _).mp s.2)⟩
      invFun := fun t ↦ ⟨eStar.symm t.1, (hmem_B₂ _).mpr <| by
        have hproj : (universalCoverProj A).obj t.1.1 = (eStar.symm t.1).1 := by
          change _ = ((Equiv.cast (congrArg Quiver.Star (hliftV q₁))
            (universalCoverStarEquiv A v₁ t.1))).1
          rw [hcast (hliftV q₁)]; rfl
        exact (graphNerodeRel_iff_of_proj hA hproj (hliftV q₂)).mpr (coneType_eq_iff.mp t.2)⟩
      left_inv := fun s ↦ Subtype.ext (eStar.symm_apply_apply s.1)
      right_inv := fun t ↦ Subtype.ext (eStar.apply_symm_apply t.1) }

/-! ### 6. Source erratum counterexample: literal `n ≤ |Q|` vs repaired `n ≤ |E|` -/

/-- Edge family of `twoVertexMultigraph`: 3 edges `false → true`, 4 loops `true → true`, and no
other edges. -/
@[expose] def twoVertexMultigraphHom : Bool → Bool → Type
  | false, true => Fin 3
  | true, true => Fin 4
  | false, false => Empty
  | true, false => Empty

/-- Two-vertex connected finite directed multigraph witnessing that the literal bound `n ≤ |Q|`
in Definition `\label{def:Moore}` (line 824) fails to separate non-equivalent vertices whose
out-degrees exceed `|Q| = 2`. -/
@[expose] def twoVertexMultigraph : RootedGraph.{0, 0} where
  V := Bool
  quiver := ⟨twoVertexMultigraphHom⟩
  root := false

/-- Computable `Fintype` instance on vertices of `twoVertexMultigraph`. -/
instance instFintypeTwoVertexMultigraph : Fintype twoVertexMultigraph :=
  inferInstanceAs (Fintype Bool)

/-- Computable `DecidableEq` instance on vertices of `twoVertexMultigraph`. -/
instance instDecidableEqTwoVertexMultigraph : DecidableEq twoVertexMultigraph :=
  inferInstanceAs (DecidableEq Bool)

/-- `Nonempty` instance on vertices of `twoVertexMultigraph`. -/
instance instNonemptyTwoVertexMultigraph : Nonempty twoVertexMultigraph :=
  ⟨false⟩

/-- Computable `Fintype` instance on edges of `twoVertexMultigraph`. -/
instance instFintypeTwoVertexMultigraphHom :
    ∀ x y : twoVertexMultigraph, Fintype (x ⟶ y)
  | false, true => inferInstanceAs (Fintype (Fin 3))
  | true, true => inferInstanceAs (Fintype (Fin 4))
  | false, false => inferInstanceAs (Fintype Empty)
  | true, false => inferInstanceAs (Fintype Empty)

theorem isConnected_twoVertexMultigraph : IsConnected twoVertexMultigraph
  | false => ⟨Quiver.Path.nil⟩
  | true => ⟨Quiver.Hom.toPath (V := twoVertexMultigraph) (0 : Fin 3)⟩

theorem isFiniteGraph_twoVertexMultigraph : IsFiniteGraph twoVertexMultigraph :=
  isFiniteGraph_of_finite twoVertexMultigraph

private theorem edgeCountInto_twoVertexMultigraph_univ :
    edgeCountInto twoVertexMultigraph false Finset.univ = 3 ∧
      edgeCountInto twoVertexMultigraph true Finset.univ = 4 := by
  constructor <;> rfl

theorem not_graphNerodeRelAt_one_twoVertexMultigraph :
    ¬ graphNerodeRelAt twoVertexMultigraph 1 false true := by
  intro h
  have hc := (graphNerodeRelAt_succ_iff isConnected_twoVertexMultigraph
    isFiniteGraph_twoVertexMultigraph 0 false true).mp h false
  have h0 (q : twoVertexMultigraph) :
      Nat.card { s : Quiver.Star q // graphNerodeRelAt twoVertexMultigraph 0 s.1 false } =
        edgeCountInto twoVertexMultigraph q Finset.univ := by
    rw [edgeCountInto_eq_natCard_star]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
      iff_of_true (graphNerodeRelAt_zero twoVertexMultigraph _ false) (Finset.mem_univ _))
  rw [h0 false, h0 true, edgeCountInto_twoVertexMultigraph_univ.1,
    edgeCountInto_twoVertexMultigraph_univ.2] at hc
  cases hc

theorem not_graphNerodeRel_twoVertexMultigraph :
    ¬ graphNerodeRel twoVertexMultigraph false true :=
  fun h ↦ not_graphNerodeRelAt_one_twoVertexMultigraph
    (graphNerodeRel_imp_graphNerodeRelAt h 1)

private theorem countSplitPartition_twoVertexMultigraph_univ (n : ℕ) (hn : n ≤ 2) :
    countSplitPartition twoVertexMultigraph Finset.univ n = {Finset.univ} := by
  have hf : edgeCountInto twoVertexMultigraph false Finset.univ ≠ n := by
    rw [edgeCountInto_twoVertexMultigraph_univ.1]; omega
  have ht : edgeCountInto twoVertexMultigraph true Finset.univ ≠ n := by
    rw [edgeCountInto_twoVertexMultigraph_univ.2]; omega
  have hS1 : (Finset.univ.filter fun q : twoVertexMultigraph ↦
      edgeCountInto twoVertexMultigraph q Finset.univ = n) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun q _ ↦ ?_
    match q with
    | false => exact hf
    | true => exact ht
  have hS2 : (Finset.univ.filter fun q : twoVertexMultigraph ↦
      edgeCountInto twoVertexMultigraph q Finset.univ ≠ n) = Finset.univ := by
    refine Finset.filter_eq_self.mpr fun q _ ↦ ?_
    match q with
    | false => exact hf
    | true => exact ht
  unfold countSplitPartition
  rw [hS1, hS2]
  ext B
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl⟩
    · exact absurd rfl hne
    · rfl
  · rintro rfl
    exact ⟨Finset.univ_nonempty.ne_empty, Or.inr rfl⟩

private theorem refinePair_univ_univ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α] :
    refinePair ({Finset.univ} : Finset (Finset α)) {Finset.univ} = {Finset.univ} := by
  ext B
  rw [mem_refinePair_iff]
  simp only [Finset.mem_singleton, exists_eq_left, Finset.inter_self]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ Finset.univ_nonempty.ne_empty, h.symm⟩⟩

private theorem mooreStepLiteral_twoVertexMultigraph (d : ℕ) :
    mooreStepLiteral twoVertexMultigraph d = {Finset.univ} := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change refinePair (mooreStepLiteral twoVertexMultigraph d)
      (coarsestCommonRefinement ((List.range (Fintype.card twoVertexMultigraph + 1)).map
        fun n ↦ mooreSplitLevel twoVertexMultigraph (mooreStepLiteral twoVertexMultigraph d) n)) = _
    rw [ih]
    have hsplit (n : ℕ) (hn : n ≤ Fintype.card twoVertexMultigraph) :
        mooreSplitLevel twoVertexMultigraph {Finset.univ} n = {Finset.univ} := by
      unfold mooreSplitLevel
      rw [Finset.fold_singleton, countSplitPartition_twoVertexMultigraph_univ n hn]
      exact refinePair_univ_univ
    have hfold : ∀ (l : List ℕ), (∀ n ∈ l, n ≤ Fintype.card twoVertexMultigraph) →
        coarsestCommonRefinement
          (l.map fun n ↦ mooreSplitLevel twoVertexMultigraph {Finset.univ} n) =
            {Finset.univ} := by
      intro l hl
      have hacc : ∀ (ms : List ℕ), (∀ n ∈ ms, n ≤ Fintype.card twoVertexMultigraph) →
          (ms.map fun n ↦ mooreSplitLevel twoVertexMultigraph {Finset.univ} n).foldl
            refinePair {Finset.univ} = {Finset.univ} := by
        intro ms hms
        induction ms with
        | nil => rfl
        | cons m ms ihms =>
          simp only [List.map_cons, List.foldl_cons,
            hsplit m (hms m (by simp)), refinePair_univ_univ]
          exact ihms fun n hn ↦ hms n (by simp [hn])
      exact hacc l hl
    rw [hfold (List.range (Fintype.card twoVertexMultigraph + 1))
      fun n hn ↦ Nat.lt_succ_iff.mp (List.mem_range.mp hn), refinePair_univ_univ]

theorem moorePartitionLiteral_twoVertexMultigraph :
    moorePartitionLiteral twoVertexMultigraph = {Finset.univ} :=
  mooreStepLiteral_twoVertexMultigraph _

theorem moorePartition_twoVertexMultigraph :
    moorePartition twoVertexMultigraph = {{false}, {true}} := by
  have hP : IsFinsetPartition ({{false}, {true}} : Finset (Finset twoVertexMultigraph)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact Finset.singleton_nonempty _
      · rw [Finset.mem_singleton.mp hB']; exact Finset.singleton_nonempty _
    · intro B₁ h₁ B₂ h₂ hne
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp h₂']; decide
      · rw [Finset.mem_singleton.mp h₁']; decide
      · exact absurd ((Finset.mem_singleton.mp h₁').trans (Finset.mem_singleton.mp h₂').symm) hne
    · intro b
      cases b
      · exact ⟨{false}, Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩
      · exact ⟨{true}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_singleton_self _⟩
  refine isFinsetPartition_ext (isFinsetPartition_moorePartition twoVertexMultigraph) hP
    fun q₁ q₂ ↦ ?_
  rw [sameBlock_moorePartition_iff isConnected_twoVertexMultigraph]
  have heqv := graphNerodeRel_equivalence isConnected_twoVertexMultigraph
  cases q₁ <;> cases q₂
  · exact iff_of_true (heqv.refl false)
      ⟨{false}, Finset.mem_insert_self _ _, Finset.mem_singleton_self _,
        Finset.mem_singleton_self _⟩
  · refine iff_of_false not_graphNerodeRel_twoVertexMultigraph ?_
    rintro ⟨B, hB, h1, h2⟩
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact absurd (Finset.mem_singleton.mp h2) Bool.false_ne_true.symm
    · rw [Finset.mem_singleton.mp hB'] at h1
      exact absurd (Finset.mem_singleton.mp h1) Bool.false_ne_true
  · refine iff_of_false (fun h ↦ not_graphNerodeRel_twoVertexMultigraph (heqv.symm h)) ?_
    rintro ⟨B, hB, h1, h2⟩
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact absurd (Finset.mem_singleton.mp h1) Bool.false_ne_true.symm
    · rw [Finset.mem_singleton.mp hB'] at h2
      exact absurd (Finset.mem_singleton.mp h2) Bool.false_ne_true
  · exact iff_of_true (heqv.refl true)
      ⟨{true}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩

/-- Compiling counterexample to the literal loop bound `n ≤ |Q|` in Definition `\label{def:Moore}`
(line 824) and confirmation of the repaired bound `n ≤ |E|`: on the finite connected two-vertex
multigraph `twoVertexMultigraph`, `false` and `true` are non-equivalent already at depth `1`, yet
`moorePartitionLiteral` leaves them in a single block `{Finset.univ}`, whereas `moorePartition`
separates them into `{{false}, {true}}`. -/
theorem mooreLiteral_counterexample :
    IsConnected twoVertexMultigraph ∧
      IsFiniteGraph twoVertexMultigraph ∧
      ¬ graphNerodeRelAt twoVertexMultigraph 1 false true ∧
      ¬ graphNerodeRel twoVertexMultigraph false true ∧
      moorePartitionLiteral twoVertexMultigraph = {Finset.univ} ∧
      moorePartition twoVertexMultigraph = {{false}, {true}} :=
  ⟨isConnected_twoVertexMultigraph,
    isFiniteGraph_twoVertexMultigraph,
    not_graphNerodeRelAt_one_twoVertexMultigraph,
    not_graphNerodeRel_twoVertexMultigraph,
    moorePartitionLiteral_twoVertexMultigraph,
    moorePartition_twoVertexMultigraph⟩

end Papers.arxiv_2312_03334
