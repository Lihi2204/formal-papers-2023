module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Rauzy, "Multi-representation
   associated to the numbering of a subbasis and formal inclusion relations", arXiv:2311.15861,
   https://arxiv.org/abs/2311.15861, DOI: https://doi.org/10.46298/lmcs-21(3:29)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.Halting.Completeness
public import Mathlib.Combinatorics.Colex
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2311_15861.MultiRepresentation

/-!
# Numberings, Numbered Subbases, Strong Inclusions, and Lacombe Open Sets

This module formalizes partial numberings, numbered subbases, strong inclusion relations, strong
neighborhood bases, induced finite-intersection bases, the associated multi-representations
`rhoMin`, `rhoMax`, `rhoStrong`, and `rhoSubStrong`, subspace restriction, empty-set totalization,
Weihrauch–Grubba computable topological spaces, Lacombe open-set representations, semi-decidable
relations, and the Cauchy numbering of computable real numbers from Sections 1, 2.3–2.5, 4, and 6
of Emmanuel Rauzy, *Multi-representation associated to the numbering of a subbasis and formal
inclusion relations* (`arXiv:2311.15861`, Logical Methods in Computer Science 21(3):29, 2025),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_15861.Numbering`: partial surjections `ℕ →. α`, computably enumerable
  numberings `IsCE`, constant-stream representation `toRepresentation`, and
  `computableRealNumbering` enumerating `Computability.computableRealSubring`.
- `Papers.arxiv_2311_15861.NumberedSubbasis`: families `sets : Set (Set X)` equipped with a
  numbering, induced finite-intersection basis `inducedBasis` via `Finset.equivBitIndices`,
  strong inclusions `IsStrongInclusion`, strong neighborhood bases `IsStrongNhdsBasis`,
  multi-representations `rhoMin`, `rhoMax`, `rhoStrong`, `rhoSubStrong`, subspace restriction
  `restrict`, empty-set totalization `totalize`, `ComputableTopologicalSpace`, and
  `lacombeOpenRep`.

## Source correspondence

- `NoteRPZ.tex` Section 1 (L258–375), Section 2.3 (L625–642), Section 2.4 (L643–666),
  Section 2.5 (`def:Usual Definition`, L689–756), Section 4 (L955–975), and Section 6 (L1238–1342).

## Formalization Notes

None in this module (`rhoMin` and `rhoMax` make explicit the tacit subbasis covering condition
`CoversUniv`, i.e., `⋃₀ S.sets = Set.univ`, whereas `rhoSubStrong` on `(B̂, β̂)` is surjective
unconditionally since `β̂(0) = Set.univ`; see `Admissibility.lean`).
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability

/-! ## Partial numberings, computably enumerable numberings, and associated representations -/

/-- A numbering of `α` is a partial surjection `ν : ℕ →. α`. -/
structure Numbering (α : Type*) where
  /-- Underlying partial map `ℕ →. α`. -/
  toPFun : ℕ →. α
  /-- Surjectivity: every element of `α` has at least one natural-number code. -/
  surjective : ∀ a : α, ∃ n : ℕ, a ∈ toPFun n

namespace Numbering

variable {α : Type*}

/-- Extensionality for partial numberings via pointwise membership in `toPFun`. -/
@[ext]
theorem ext {ν₁ ν₂ : Numbering α} (h : ∀ n a, a ∈ ν₁.toPFun n ↔ a ∈ ν₂.toPFun n) : ν₁ = ν₂ := by
  cases ν₁; cases ν₂; congr; exact PFun.ext h

/-- Domain `{n : ℕ | (ν.toPFun n).Dom}` of a numbering `ν`. -/
def dom (ν : Numbering α) : Set ℕ := ν.toPFun.Dom

theorem dom_def (ν : Numbering α) : ν.dom = ν.toPFun.Dom := by rfl

@[grind =]
theorem mem_dom_iff (ν : Numbering α) {n : ℕ} : n ∈ ν.dom ↔ (ν.toPFun n).Dom := Iff.rfl

/-- Evaluation of a numbering `ν` at an index `n ∈ ν.dom`. -/
def eval (ν : Numbering α) (n : ℕ) (hn : n ∈ ν.dom) : α := (ν.toPFun n).get hn

theorem eval_def (ν : Numbering α) (n : ℕ) (hn : n ∈ ν.dom) :
    ν.eval n hn = (ν.toPFun n).get (ν.mem_dom_iff.mp hn) := by rfl

/-- `ν.eval n hn` belongs to `ν.toPFun n`. -/
theorem eval_mem (ν : Numbering α) {n : ℕ} (hn : n ∈ ν.dom) : ν.eval n hn ∈ ν.toPFun n :=
  Part.get_mem hn

@[simp, grind =]
theorem mem_toPFun_iff (ν : Numbering α) {n : ℕ} {a : α} :
    a ∈ ν.toPFun n ↔ ∃ hn : n ∈ ν.dom, ν.eval n hn = a :=
  ⟨fun ha ↦ ⟨Part.dom_iff_mem.mpr ⟨a, ha⟩,
      Part.mem_unique (Part.get_mem (Part.dom_iff_mem.mpr ⟨a, ha⟩)) ha⟩,
    fun ⟨hn, ha⟩ ↦ ha ▸ Part.get_mem hn⟩

/-- Every `a : α` equals `ν.eval n hn` for some `n ∈ ν.dom`. -/
theorem exists_eval_eq (ν : Numbering α) (a : α) : ∃ n : ℕ, ∃ hn : n ∈ ν.dom, ν.eval n hn = a := by
  obtain ⟨n, hn⟩ := ν.surjective a
  exact ⟨n, (ν.mem_toPFun_iff).mp hn⟩

/-- A numbering is total if every `n : ℕ` lies in its domain. -/
def IsTotal (ν : Numbering α) : Prop := ∀ n : ℕ, n ∈ ν.dom

theorem isTotal_def (ν : Numbering α) : ν.IsTotal = ∀ n : ℕ, n ∈ ν.dom := by rfl

@[simp, grind =]
theorem isTotal_iff (ν : Numbering α) : ν.IsTotal ↔ ∀ n : ℕ, n ∈ ν.dom := Iff.rfl

/-- A numbering `ν` makes `α` `ν`-computably enumerable if some r.e. subset `W ⊆ ν.dom`
surjects onto `α` under `ν.eval`. -/
def IsCE (ν : Numbering α) : Prop :=
  ∃ W : Set ℕ, REPred (· ∈ W) ∧ ∃ hW : W ⊆ ν.dom, ∀ a : α, ∃ n : ℕ, ∃ hn : n ∈ W,
    ν.eval n (hW hn) = a

theorem isCE_def (ν : Numbering α) :
    ν.IsCE = ∃ W : Set ℕ, REPred (· ∈ W) ∧ ∃ hW : W ⊆ ν.dom,
      ∀ a : α, ∃ n : ℕ, ∃ hn : n ∈ W, ν.eval n (hW hn) = a := by rfl

@[grind =]
theorem isCE_iff (ν : Numbering α) :
    ν.IsCE ↔ ∃ W : Set ℕ, REPred (· ∈ W) ∧ ∃ hW : W ⊆ ν.dom,
      ∀ a : α, ∃ n : ℕ, ∃ hn : n ∈ W, ν.eval n (hW hn) = a := Iff.rfl

/-- Any numbering with an r.e. domain is `ν`-computably enumerable. -/
theorem isCE_of_rePred_dom {ν : Numbering α} (hdom : REPred (· ∈ ν.dom)) : ν.IsCE :=
  ⟨ν.dom, hdom, Set.Subset.rfl, ν.exists_eval_eq⟩

/-- Any total numbering is `ν`-computably enumerable. -/
theorem IsTotal.isCE {ν : Numbering α} (htot : ν.IsTotal) : ν.IsCE := by
  refine ⟨Set.univ, ?_, fun n _ ↦ htot n, fun a ↦ ?_⟩
  · have hc : ComputablePred (fun _ : ℕ ↦ True) :=
      ComputablePred.computable_iff.mpr
        ⟨fun _ ↦ true, Computable.const true, funext fun _ ↦ by simp⟩
    exact hc.to_re
  · obtain ⟨n, _, hna⟩ := ν.exists_eval_eq a
    exact ⟨n, trivial, hna⟩

/-- Representation of `α` associated to a numbering `ν`, with domain the constant streams
`p : ℕ → ℕ` such that `p 0 ∈ ν.dom`. -/
def toRepresentation (ν : Numbering α) : Representation α where
  toPFun p := ⟨(∀ k : ℕ, p k = p 0) ∧ p 0 ∈ ν.dom, fun hp ↦ ν.eval (p 0) hp.2⟩
  surjective a := by
    obtain ⟨n, hn, hna⟩ := ν.exists_eval_eq a
    exact ⟨fun _ ↦ n, ⟨fun _ ↦ rfl, hn⟩, hna⟩

theorem toRepresentation_apply_def (ν : Numbering α) (p : ℕ → ℕ) :
    ν.toRepresentation p =
      ⟨(∀ k : ℕ, p k = p 0) ∧ p 0 ∈ ν.dom, fun hp ↦ ν.eval (p 0) hp.2⟩ := by rfl

@[simp, grind =]
theorem dom_toRepresentation (ν : Numbering α) :
    ν.toRepresentation.dom = {p : ℕ → ℕ | (∀ k : ℕ, p k = p 0) ∧ p 0 ∈ ν.dom} := by rfl

@[simp, grind =]
theorem mem_toRepresentation_iff (ν : Numbering α) {p : ℕ → ℕ} {a : α} :
    a ∈ ν.toRepresentation p ↔
      (∀ k : ℕ, p k = p 0) ∧ ∃ hn : p 0 ∈ ν.dom, ν.eval (p 0) hn = a := by
  rw [toRepresentation_apply_def, Part.mem_mk_iff]
  exact ⟨fun ⟨⟨hc, hn⟩, ha⟩ ↦ ⟨hc, hn, ha⟩, fun ⟨hc, hn, ha⟩ ↦ ⟨⟨hc, hn⟩, ha⟩⟩

/-- Multi-representation of `α` associated to a numbering `ν`. -/
def toMultiRepresentation (ν : Numbering α) : MultiRepresentation α :=
  MultiRepresentation.ofRepresentation ν.toRepresentation

theorem toMultiRepresentation_def (ν : Numbering α) :
    ν.toMultiRepresentation = MultiRepresentation.ofRepresentation ν.toRepresentation := by rfl

@[simp, grind =]
theorem mem_toMultiRepresentation_iff (ν : Numbering α) {p : ℕ → ℕ} {a : α} :
    a ∈ ν.toMultiRepresentation p ↔
      (∀ k : ℕ, p k = p 0) ∧ ∃ hn : p 0 ∈ ν.dom, ν.eval (p 0) hn = a := by
  rw [toMultiRepresentation_def, MultiRepresentation.mem_ofRepresentation_iff]
  exact ν.mem_toRepresentation_iff

end Numbering

/-! ## Numbered subbases, strong inclusions, induced bases, and associated multi-representations -/

private theorem exists_range_eq_of_nonempty {A : Set ℕ} (hA : A.Nonempty) :
    ∃ f : ℕ → ℕ, Set.range f = A := by
  classical
  obtain ⟨n₀, hn₀⟩ := hA
  refine ⟨fun k ↦ if k ∈ A then k else n₀, Set.Subset.antisymm ?_ fun n hn ↦ ⟨n, by simp [hn]⟩⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  split_ifs with hk
  · exact hk
  · exact hn₀

/-- A numbered subbasis `(𝓑, β)` on `X` consists of a family `sets : Set (Set X)` together with a
partial surjective numbering `numbering : Numbering sets`. -/
structure NumberedSubbasis (X : Type*) where
  /-- Underlying family of subsets of `X`. -/
  sets : Set (Set X)
  /-- Partial surjective numbering of `sets`. -/
  numbering : Numbering sets

namespace NumberedSubbasis

variable {X : Type*}

/-- Domain `S.numbering.dom ⊆ ℕ` of a numbered subbasis `S`. -/
def dom (S : NumberedSubbasis X) : Set ℕ := S.numbering.dom

theorem dom_def (S : NumberedSubbasis X) : S.dom = S.numbering.dom := by rfl

/-- Subset `β(n) ⊆ X` indexed by `n ∈ S.dom`. -/
def setAt (S : NumberedSubbasis X) (n : ℕ) (hn : n ∈ S.dom) : Set X :=
  (S.numbering.eval n hn).1

theorem setAt_def (S : NumberedSubbasis X) (n : ℕ) (hn : n ∈ S.dom) :
    S.setAt n hn = (S.numbering.eval n (S.dom_def ▸ hn)).1 := by rfl

/-- Every indexed set `S.setAt n hn` belongs to `S.sets`. -/
theorem setAt_mem_sets (S : NumberedSubbasis X) {n : ℕ} (hn : n ∈ S.dom) :
    S.setAt n hn ∈ S.sets := (S.numbering.eval n hn).2

/-- A subset `U : Set X` belongs to `S.sets` iff `U = S.setAt n hn` for some `n ∈ S.dom`. -/
theorem mem_sets_iff_exists_dom (S : NumberedSubbasis X) {U : Set X} :
    U ∈ S.sets ↔ ∃ n : ℕ, ∃ hn : n ∈ S.dom, S.setAt n hn = U := by
  refine ⟨fun hU ↦ ?_, fun ⟨n, hn, hUn⟩ ↦ hUn ▸ S.setAt_mem_sets hn⟩
  obtain ⟨n, hn, hval⟩ := S.numbering.exists_eval_eq ⟨U, hU⟩
  exact ⟨n, hn, congrArg Subtype.val hval⟩

/-- Partial map `ℕ →. Set X` evaluating `n ∈ S.dom` to `S.setAt n hn`. -/
def eval (S : NumberedSubbasis X) : ℕ →. Set X :=
  fun n ↦ Part.map Subtype.val (S.numbering.toPFun n)

theorem eval_def (S : NumberedSubbasis X) :
    S.eval = fun n ↦ Part.map Subtype.val (S.numbering.toPFun n) := by rfl

@[simp, grind =]
theorem dom_eval (S : NumberedSubbasis X) : S.eval.Dom = S.dom := by rfl

@[simp, grind =]
theorem mem_eval_iff (S : NumberedSubbasis X) {n : ℕ} {U : Set X} :
    U ∈ S.eval n ↔ ∃ hn : n ∈ S.dom, S.setAt n hn = U := by
  dsimp [eval]
  rw [Part.mem_map_iff]
  refine ⟨fun ⟨u, hu, huU⟩ ↦ ?_,
    fun ⟨hn, hU⟩ ↦ ⟨S.numbering.eval n hn, S.numbering.eval_mem hn, hU⟩⟩
  obtain ⟨hn, hun⟩ := (S.numbering.mem_toPFun_iff).mp hu
  exact ⟨hn, huU ▸ congrArg Subtype.val hun⟩

/-- Two numbered subbases on `X` are equal iff their partial evaluation maps `eval` coincide. -/
theorem ext_eval {S₁ S₂ : NumberedSubbasis X} (h : S₁.eval = S₂.eval) : S₁ = S₂ := by
  have hsets : S₁.sets = S₂.sets := by
    ext U; simp only [mem_sets_iff_exists_dom, ← mem_eval_iff, h]
  cases S₁ with | mk sets₁ num₁ =>
  cases S₂ with | mk sets₂ num₂ =>
  dsimp at hsets
  subst hsets
  congr
  refine Numbering.ext fun n u ↦ ?_
  have hn := PFun.ext_iff.mp h n u.1
  dsimp [eval] at hn
  rw [Part.mem_map_iff, Part.mem_map_iff] at hn
  exact ⟨fun hu ↦ by
      obtain ⟨v, hv, hvu⟩ := hn.mp ⟨u, hu, rfl⟩
      exact Subtype.ext hvu ▸ hv,
    fun hu ↦ by
      obtain ⟨v, hv, hvu⟩ := hn.mpr ⟨u, hu, rfl⟩
      exact Subtype.ext hvu ▸ hv⟩

/-- Constructor building a `NumberedSubbasis X` from any partial map `β : ℕ →. Set X` onto its
range `{U | ∃ n, U ∈ β n}`. -/
def ofPFun (β : ℕ →. Set X) : NumberedSubbasis X where
  sets := {U : Set X | ∃ n : ℕ, U ∈ β n}
  numbering :=
    { toPFun := fun n ↦ ⟨(β n).Dom, fun hn ↦ ⟨(β n).get hn, n, Part.get_mem hn⟩⟩
      surjective := fun ⟨U, n, hU⟩ ↦
        let hn : (β n).Dom := Part.dom_iff_mem.mpr ⟨U, hU⟩
        ⟨n, Part.mem_mk_iff.mpr ⟨hn, Subtype.ext (Part.mem_unique (Part.get_mem hn) hU)⟩⟩ }

@[simp]
theorem sets_ofPFun (β : ℕ →. Set X) : (ofPFun β).sets = {U : Set X | ∃ n : ℕ, U ∈ β n} := by
  rfl

@[simp, grind =]
theorem dom_ofPFun (β : ℕ →. Set X) : (ofPFun β).dom = β.Dom := by rfl

@[simp]
theorem setAt_ofPFun (β : ℕ →. Set X) (n : ℕ) (hn : n ∈ (ofPFun β).dom) :
    (ofPFun β).setAt n hn = (β n).get ((Set.ext_iff.mp (dom_ofPFun β) n).mp hn) := by rfl

@[simp]
theorem eval_ofPFun (β : ℕ →. Set X) : (ofPFun β).eval = β :=
  PFun.ext fun n U ↦ by
    rw [mem_eval_iff]
    refine ⟨fun ⟨hn, hU⟩ ↦ ?_, fun hU ↦ ?_⟩
    · rw [setAt_ofPFun] at hU
      exact hU ▸ Part.get_mem ((Set.ext_iff.mp (dom_ofPFun β) n).mp hn)
    · have hn : (β n).Dom := Part.dom_iff_mem.mpr ⟨U, hU⟩
      exact ⟨(Set.ext_iff.mp (dom_ofPFun β) n).mpr hn, Part.mem_unique (Part.get_mem hn) hU⟩

/-- Constructor building a total `NumberedSubbasis X` from a total sequence `β : ℕ → Set X`. -/
def ofTotal (β : ℕ → Set X) : NumberedSubbasis X where
  sets := Set.range β
  numbering :=
    { toPFun := fun n ↦ Part.some ⟨β n, n, rfl⟩
      surjective := fun ⟨_, n, hU⟩ ↦ ⟨n, Part.mem_some_iff.mpr (Subtype.ext hU.symm)⟩ }

@[simp]
theorem sets_ofTotal (β : ℕ → Set X) : (ofTotal β).sets = Set.range β := by rfl

@[simp, grind =]
theorem dom_ofTotal (β : ℕ → Set X) : (ofTotal β).dom = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ trivial

/-- The numbering of `ofTotal β` is total. -/
theorem isTotal_numbering_ofTotal (β : ℕ → Set X) : (ofTotal β).numbering.IsTotal :=
  fun _ ↦ trivial

@[simp]
theorem setAt_ofTotal (β : ℕ → Set X) (n : ℕ) (hn : n ∈ (ofTotal β).dom) :
    (ofTotal β).setAt n hn = β n := by rfl

@[simp]
theorem eval_ofTotal (β : ℕ → Set X) : (ofTotal β).eval = (β : ℕ →. Set X) :=
  PFun.ext fun n U ↦ by simp [eq_comm]

/-- A numbered subbasis covers `X` if `⋃₀ S.sets = Set.univ`. -/
def CoversUniv (S : NumberedSubbasis X) : Prop := ⋃₀ S.sets = Set.univ

theorem coversUniv_def (S : NumberedSubbasis X) : S.CoversUniv = (⋃₀ S.sets = Set.univ) := by rfl

/-- `S.CoversUniv` holds iff every `x : X` belongs to `S.setAt n hn` for some `n ∈ S.dom`. -/
theorem coversUniv_iff (S : NumberedSubbasis X) :
    S.CoversUniv ↔ ∀ x : X, ∃ n : ℕ, ∃ hn : n ∈ S.dom, x ∈ S.setAt n hn := by
  rw [coversUniv_def, Set.eq_univ_iff_forall]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h x)
    obtain ⟨n, hn, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
    exact ⟨n, hn, hxU⟩
  · obtain ⟨n, hn, hxn⟩ := h x
    exact Set.mem_sUnion.mpr ⟨S.setAt n hn, S.setAt_mem_sets hn, hxn⟩

/-- Topology on `X` generated by `S.sets`. -/
@[instance_reducible]
def generatedTopology (S : NumberedSubbasis X) : TopologicalSpace X :=
  TopologicalSpace.generateFrom S.sets

theorem generatedTopology_def (S : NumberedSubbasis X) :
    S.generatedTopology = TopologicalSpace.generateFrom S.sets := by rfl

/-- Every set in `S.sets` is open in `S.generatedTopology`. -/
theorem isOpen_generatedTopology_of_mem (S : NumberedSubbasis X) {U : Set X} (hU : U ∈ S.sets) :
    @IsOpen X S.generatedTopology U :=
  TopologicalSpace.isOpen_generateFrom_of_mem hU

/-- Every indexed set `S.setAt n hn` is open in `S.generatedTopology`. -/
theorem isOpen_setAt_generatedTopology (S : NumberedSubbasis X) {n : ℕ} (hn : n ∈ S.dom) :
    @IsOpen X S.generatedTopology (S.setAt n hn) :=
  S.isOpen_generatedTopology_of_mem (S.setAt_mem_sets hn)

/-- Predicate stating that `S.sets` forms a topological basis for `S.generatedTopology`. -/
def IsBasis (S : NumberedSubbasis X) : Prop :=
  @TopologicalSpace.IsTopologicalBasis X S.generatedTopology S.sets

theorem isBasis_def (S : NumberedSubbasis X) :
    S.IsBasis = @TopologicalSpace.IsTopologicalBasis X S.generatedTopology S.sets := by rfl

@[grind =]
theorem isBasis_iff (S : NumberedSubbasis X) :
    S.IsBasis ↔ @TopologicalSpace.IsTopologicalBasis X S.generatedTopology S.sets := Iff.rfl

/-- Every topological basis covers `X`. -/
theorem IsBasis.coversUniv {S : NumberedSubbasis X} (hB : S.IsBasis) : S.CoversUniv := by
  let _ : TopologicalSpace X := S.generatedTopology
  exact hB.sUnion_eq

/-! ### Strong inclusion relations and strong neighborhood bases -/

/-- Binary relation `r` is a strong inclusion relation for `S` if `r` is transitive on `S.dom`
and implies set inclusion `S.setAt a ha ⊆ S.setAt b hb` on `S.dom`. -/
def IsStrongInclusion (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) : Prop :=
  (∀ ⦃a b c : ℕ⦄, a ∈ S.dom → b ∈ S.dom → c ∈ S.dom → r a b → r b c → r a c) ∧
    (∀ ⦃a b : ℕ⦄ (ha : a ∈ S.dom) (hb : b ∈ S.dom), r a b → S.setAt a ha ⊆ S.setAt b hb)

theorem isStrongInclusion_def (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) :
    S.IsStrongInclusion r =
      ((∀ ⦃a b c : ℕ⦄, a ∈ S.dom → b ∈ S.dom → c ∈ S.dom → r a b → r b c → r a c) ∧
        (∀ ⦃a b : ℕ⦄ (ha : a ∈ S.dom) (hb : b ∈ S.dom),
          r a b → S.setAt a ha ⊆ S.setAt b hb)) := by rfl

@[grind =]
theorem isStrongInclusion_iff (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop} :
    S.IsStrongInclusion r ↔
      (∀ ⦃a b c : ℕ⦄, a ∈ S.dom → b ∈ S.dom → c ∈ S.dom → r a b → r b c → r a c) ∧
        (∀ ⦃a b : ℕ⦄ (ha : a ∈ S.dom) (hb : b ∈ S.dom),
          r a b → S.setAt a ha ⊆ S.setAt b hb) := Iff.rfl

/-- Strong basis condition of Spreen: for any `a, b ∈ S.dom` and `x ∈ S.setAt a ha ∩ S.setAt b hb`,
there exists `c ∈ S.dom` with `x ∈ S.setAt c hc`, `r c a`, and `r c b`. -/
def IsStrongBasis (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃a b : ℕ⦄ (ha : a ∈ S.dom) (hb : b ∈ S.dom) ⦃x : X⦄,
    x ∈ S.setAt a ha ∩ S.setAt b hb →
      ∃ c : ℕ, ∃ hc : c ∈ S.dom, x ∈ S.setAt c hc ∧ r c a ∧ r c b

theorem isStrongBasis_def (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) :
    S.IsStrongBasis r =
      ∀ ⦃a b : ℕ⦄ (ha : a ∈ S.dom) (hb : b ∈ S.dom) ⦃x : X⦄,
        x ∈ S.setAt a ha ∩ S.setAt b hb →
          ∃ c : ℕ, ∃ hc : c ∈ S.dom, x ∈ S.setAt c hc ∧ r c a ∧ r c b := by rfl

@[grind =]
theorem isStrongBasis_iff (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop} :
    S.IsStrongBasis r ↔
      ∀ ⦃a b : ℕ⦄ (ha : a ∈ S.dom) (hb : b ∈ S.dom) ⦃x : X⦄,
        x ∈ S.setAt a ha ∩ S.setAt b hb →
          ∃ c : ℕ, ∃ hc : c ∈ S.dom, x ∈ S.setAt c hc ∧ r c a ∧ r c b := Iff.rfl

/-- Subset `A ⊆ S.dom` is a strong neighborhood basis of `x` with respect to `r` if `x` belongs
to every `S.setAt b _` with `b ∈ A` and every `b₁ ∈ S.dom` with `x ∈ S.setAt b₁ _` is refined
under `r` by some `b₂ ∈ A`. -/
def IsStrongNhdsBasis (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) (x : X) (A : Set ℕ) : Prop :=
  (∃ hA : A ⊆ S.dom, ∀ b : ℕ, ∀ hb : b ∈ A, x ∈ S.setAt b (hA hb)) ∧
    (∀ b₁ : ℕ, ∀ hb₁ : b₁ ∈ S.dom, x ∈ S.setAt b₁ hb₁ → ∃ b₂ ∈ A, r b₂ b₁)

theorem isStrongNhdsBasis_def (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) (x : X) (A : Set ℕ) :
    S.IsStrongNhdsBasis r x A =
      ((∃ hA : A ⊆ S.dom, ∀ b : ℕ, ∀ hb : b ∈ A, x ∈ S.setAt b (hA hb)) ∧
        (∀ b₁ : ℕ, ∀ hb₁ : b₁ ∈ S.dom, x ∈ S.setAt b₁ hb₁ → ∃ b₂ ∈ A, r b₂ b₁)) := by rfl

@[grind =]
theorem isStrongNhdsBasis_iff (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop} {x : X} {A : Set ℕ} :
    S.IsStrongNhdsBasis r x A ↔
      (∃ hA : A ⊆ S.dom, ∀ b : ℕ, ∀ hb : b ∈ A, x ∈ S.setAt b (hA hb)) ∧
        (∀ b₁ : ℕ, ∀ hb₁ : b₁ ∈ S.dom, x ∈ S.setAt b₁ hb₁ → ∃ b₂ ∈ A, r b₂ b₁) := Iff.rfl

/-- Every point of `X` admits a strong neighborhood basis in `S` with respect to `r`. -/
def HasStrongNhdsBases (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) : Prop :=
  ∀ x : X, ∃ A : Set ℕ, S.IsStrongNhdsBasis r x A

theorem hasStrongNhdsBases_def (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) :
    S.HasStrongNhdsBases r = ∀ x : X, ∃ A : Set ℕ, S.IsStrongNhdsBasis r x A := by rfl

@[grind =]
theorem hasStrongNhdsBases_iff (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop} :
    S.HasStrongNhdsBases r ↔ ∀ x : X, ∃ A : Set ℕ, S.IsStrongNhdsBasis r x A := Iff.rfl

end NumberedSubbasis

/-- Reflexivity of a binary relation `r : ℕ → ℕ → Prop` on a domain `D : Set ℕ`. -/
def IsReflexiveOn (D : Set ℕ) (r : ℕ → ℕ → Prop) : Prop := ∀ b ∈ D, r b b

theorem isReflexiveOn_def (D : Set ℕ) (r : ℕ → ℕ → Prop) :
    IsReflexiveOn D r = ∀ b ∈ D, r b b := by rfl

@[simp, grind =]
theorem isReflexiveOn_iff {D : Set ℕ} {r : ℕ → ℕ → Prop} :
    IsReflexiveOn D r ↔ ∀ b ∈ D, r b b := Iff.rfl

namespace NumberedSubbasis

variable {X : Type*}

/-- Every reflexive relation on `S.dom` equips every point with a strong neighborhood basis. -/
theorem hasStrongNhdsBases_of_isReflexiveOn {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hrefl : IsReflexiveOn S.dom r) : S.HasStrongNhdsBases r := fun x ↦
  ⟨{b : ℕ | ∃ hb : b ∈ S.dom, x ∈ S.setAt b hb},
    ⟨fun _ ⟨hb, _⟩ ↦ hb, fun _ ⟨_, hxb⟩ ↦ hxb⟩,
    fun b₁ hb₁ hxb₁ ↦ ⟨b₁, ⟨hb₁, hxb₁⟩, hrefl b₁ hb₁⟩⟩

/-- Every strong basis `S.IsStrongBasis r` equips every point with a strong neighborhood basis. -/
theorem hasStrongNhdsBases_of_isStrongBasis {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hstrong : S.IsStrongBasis r) : S.HasStrongNhdsBases r := fun x ↦
  ⟨{b : ℕ | ∃ hb : b ∈ S.dom, x ∈ S.setAt b hb},
    ⟨fun _ ⟨hb, _⟩ ↦ hb, fun _ ⟨_, hxb⟩ ↦ hxb⟩,
    fun b₁ hb₁ hxb₁ ↦ by
      obtain ⟨c, hc, hxc, hrc, _⟩ := hstrong hb₁ hb₁ ⟨hxb₁, hxb₁⟩
      exact ⟨c, ⟨hc, hxc⟩, hrc⟩⟩

/-! ### Induced numbered basis `(B̂, β̂)` and induced strong inclusion -/

/-- Induced numbered basis `(B̂, β̂)` of finite intersections of sets in `S`, indexed via the
canonical bijection `Finset.equivBitIndices : ℕ ≃ Finset ℕ`. -/
def inducedBasis (S : NumberedSubbasis X) : NumberedSubbasis X :=
  ofPFun fun n ↦
    ⟨∀ k ∈ Finset.equivBitIndices n, k ∈ S.dom,
      fun hn ↦ ⋂ k : {k // k ∈ Finset.equivBitIndices n}, S.setAt k.1 (hn k.1 k.2)⟩

theorem inducedBasis_def (S : NumberedSubbasis X) :
    S.inducedBasis =
      ofPFun fun n ↦
        ⟨∀ k ∈ Finset.equivBitIndices n, k ∈ S.dom,
          fun hn ↦ ⋂ k : {k // k ∈ Finset.equivBitIndices n}, S.setAt k.1 (hn k.1 k.2)⟩ := by
  rfl

@[simp, grind =]
theorem mem_dom_inducedBasis_iff (S : NumberedSubbasis X) {n : ℕ} :
    n ∈ S.inducedBasis.dom ↔ ∀ k ∈ Finset.equivBitIndices n, k ∈ S.dom := Iff.rfl

/-- `0` always belongs to `S.inducedBasis.dom` since `Finset.equivBitIndices 0 = ∅`. -/
theorem zero_mem_dom_inducedBasis (S : NumberedSubbasis X) : 0 ∈ S.inducedBasis.dom := by simp

/-- Evaluation formula for `S.inducedBasis.setAt n hn` as a finite intersection. -/
theorem setAt_inducedBasis_eq (S : NumberedSubbasis X) (n : ℕ) (hn : n ∈ S.inducedBasis.dom) :
    S.inducedBasis.setAt n hn =
      ⋂ k : {k // k ∈ Finset.equivBitIndices n},
        S.setAt k.1 (S.mem_dom_inducedBasis_iff.mp hn k.1 k.2) := by rfl

@[simp]
theorem setAt_inducedBasis_zero (S : NumberedSubbasis X) (h0 : 0 ∈ S.inducedBasis.dom) :
    S.inducedBasis.setAt 0 h0 = Set.univ := by
  rw [setAt_inducedBasis_eq]; simp

/-- `S.inducedBasis` unconditionally covers `X` since `β̂(0) = Set.univ`. -/
theorem coversUniv_inducedBasis (S : NumberedSubbasis X) : S.inducedBasis.CoversUniv :=
  S.inducedBasis.coversUniv_iff.mpr fun _ ↦ ⟨0, S.zero_mem_dom_inducedBasis, by simp⟩

/-- `S.inducedBasis` generates the exact same topology on `X` as `S`. -/
theorem generatedTopology_inducedBasis_eq (S : NumberedSubbasis X) :
    S.inducedBasis.generatedTopology = S.generatedTopology := by
  refine le_antisymm ?_ ?_
  · refine le_generateFrom fun U hU ↦ ?_
    obtain ⟨n, hn, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
    let m := Finset.equivBitIndices.symm {n}
    have hm : m ∈ S.inducedBasis.dom := by
      rw [mem_dom_inducedBasis_iff]
      intro k hk
      rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_singleton] at hk
      exact hk ▸ hn
    have hset : S.inducedBasis.setAt m hm = S.setAt n hn := by
      ext x
      rw [setAt_inducedBasis_eq, Set.mem_iInter]
      refine ⟨fun hx ↦ hx ⟨n, by simp [m]⟩, fun hx ⟨k, hk⟩ ↦ ?_⟩
      have hkn : k = n := by simpa [m] using hk
      subst hkn; exact hx
    exact hset ▸ S.inducedBasis.isOpen_setAt_generatedTopology hm
  · refine le_generateFrom fun U hU ↦ ?_
    obtain ⟨n, hn, rfl⟩ := S.inducedBasis.mem_sets_iff_exists_dom.mp hU
    rw [setAt_inducedBasis_eq]
    let _ : TopologicalSpace X := S.generatedTopology
    exact isOpen_iInter_of_finite fun k ↦
      S.isOpen_setAt_generatedTopology (S.mem_dom_inducedBasis_iff.mp hn k.1 k.2)

/-- `S.inducedBasis` is always a topological basis for `S.inducedBasis.generatedTopology`. -/
theorem isBasis_inducedBasis (S : NumberedSubbasis X) : S.inducedBasis.IsBasis := by
  let _ : TopologicalSpace X := S.inducedBasis.generatedTopology
  refine
    { exists_subset_inter := fun t₁ ht₁ t₂ ht₂ x hx ↦ ?_
      sUnion_eq := S.coversUniv_inducedBasis
      eq_generateFrom := rfl }
  obtain ⟨n₁, hn₁, rfl⟩ := S.inducedBasis.mem_sets_iff_exists_dom.mp ht₁
  obtain ⟨n₂, hn₂, rfl⟩ := S.inducedBasis.mem_sets_iff_exists_dom.mp ht₂
  let s := Finset.equivBitIndices n₁ ∪ Finset.equivBitIndices n₂
  let n := Finset.equivBitIndices.symm s
  have hns : Finset.equivBitIndices n = s := Finset.equivBitIndices.apply_symm_apply s
  have hn : n ∈ S.inducedBasis.dom := by
    rw [mem_dom_inducedBasis_iff, hns]
    intro k hk
    rcases Finset.mem_union.mp hk with hk₁ | hk₂
    · exact S.mem_dom_inducedBasis_iff.mp hn₁ k hk₁
    · exact S.mem_dom_inducedBasis_iff.mp hn₂ k hk₂
  refine ⟨S.inducedBasis.setAt n hn, S.inducedBasis.setAt_mem_sets hn, ?_, ?_⟩
  · rw [setAt_inducedBasis_eq, Set.mem_iInter]
    rintro ⟨k, hk⟩
    rw [hns] at hk
    rcases Finset.mem_union.mp hk with hk₁ | hk₂
    · exact (Set.mem_iInter.mp (S.setAt_inducedBasis_eq n₁ hn₁ ▸ hx.1)) ⟨k, hk₁⟩
    · exact (Set.mem_iInter.mp (S.setAt_inducedBasis_eq n₂ hn₂ ▸ hx.2)) ⟨k, hk₂⟩
  · intro y hy
    rw [setAt_inducedBasis_eq, Set.mem_iInter] at hy
    rw [setAt_inducedBasis_eq, setAt_inducedBasis_eq]
    refine ⟨Set.mem_iInter.mpr fun ⟨k, hk₁⟩ ↦ hy ⟨k, ?_⟩,
      Set.mem_iInter.mpr fun ⟨k, hk₂⟩ ↦ hy ⟨k, ?_⟩⟩
    · rw [hns]; exact Finset.mem_union_left _ hk₁
    · rw [hns]; exact Finset.mem_union_right _ hk₂

/-- Extension of a relation `r : ℕ → ℕ → Prop` on `S` to finite-intersection codes on
`S.inducedBasis`. -/
def inducedStrongInclusion (_ : NumberedSubbasis X) (r : ℕ → ℕ → Prop) : ℕ → ℕ → Prop :=
  fun n₁ n₂ ↦ ∀ k ∈ Finset.equivBitIndices n₂, ∃ p ∈ Finset.equivBitIndices n₁, r p k

theorem inducedStrongInclusion_def (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) :
    S.inducedStrongInclusion r =
      fun n₁ n₂ ↦ ∀ k ∈ Finset.equivBitIndices n₂, ∃ p ∈ Finset.equivBitIndices n₁, r p k := by
  rfl

@[simp, grind =]
theorem inducedStrongInclusion_iff (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop} {n₁ n₂ : ℕ} :
    S.inducedStrongInclusion r n₁ n₂ ↔
      ∀ k ∈ Finset.equivBitIndices n₂, ∃ p ∈ Finset.equivBitIndices n₁, r p k := Iff.rfl

/-- If `r` is a strong inclusion for `S`, then `S.inducedStrongInclusion r` is a strong inclusion
for `S.inducedBasis`. -/
theorem IsStrongInclusion.inducedStrongInclusion {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) :
    S.inducedBasis.IsStrongInclusion (S.inducedStrongInclusion r) := by
  refine ⟨fun n₁ n₂ n₃ hn₁ hn₂ hn₃ h₁₂ h₂₃ m hm ↦ ?_, fun n₁ n₂ hn₁ hn₂ h₁₂ x hx ↦ ?_⟩
  · obtain ⟨k, hk, hrkm⟩ := h₂₃ m hm
    obtain ⟨p, hp, hrpk⟩ := h₁₂ k hk
    exact ⟨p, hp, hr.1 (S.mem_dom_inducedBasis_iff.mp hn₁ p hp)
      (S.mem_dom_inducedBasis_iff.mp hn₂ k hk)
      (S.mem_dom_inducedBasis_iff.mp hn₃ m hm) hrpk hrkm⟩
  · rw [setAt_inducedBasis_eq, Set.mem_iInter] at hx ⊢
    rintro ⟨k, hk⟩
    obtain ⟨p, hp, hrpk⟩ := h₁₂ k hk
    exact hr.2 (S.mem_dom_inducedBasis_iff.mp hn₁ p hp)
      (S.mem_dom_inducedBasis_iff.mp hn₂ k hk) hrpk (hx ⟨p, hp⟩)

/-- If `r` is reflexive on `S.dom`, then `S.inducedStrongInclusion r` is reflexive on
`S.inducedBasis.dom`. -/
theorem isReflexiveOn_inducedStrongInclusion {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hrefl : IsReflexiveOn S.dom r) :
    IsReflexiveOn S.inducedBasis.dom (S.inducedStrongInclusion r) :=
  fun _ hn k hk ↦ ⟨k, hk, hrefl k (S.mem_dom_inducedBasis_iff.mp hn k hk)⟩

/-- Strong neighborhood bases lift from `(S, r)` to `(S.inducedBasis, S.inducedStrongInclusion r)`.
-/
theorem HasStrongNhdsBases.inducedStrongInclusion {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hstrong : S.HasStrongNhdsBases r) :
    S.inducedBasis.HasStrongNhdsBases (S.inducedStrongInclusion r) := by
  classical
  intro x
  obtain ⟨A, ⟨hA_dom, hA_mem⟩, hA_ref⟩ := hstrong x
  have hsub : {m : ℕ | ∀ p ∈ Finset.equivBitIndices m, p ∈ A} ⊆ S.inducedBasis.dom := by
    intro m hm
    rw [mem_dom_inducedBasis_iff]
    exact fun k hk ↦ hA_dom (hm k hk)
  refine ⟨{m : ℕ | ∀ p ∈ Finset.equivBitIndices m, p ∈ A}, ⟨hsub, ?_⟩, ?_⟩
  · intro m hm
    rw [setAt_inducedBasis_eq, Set.mem_iInter]
    exact fun ⟨k, hk⟩ ↦ hA_mem k (hm k hk)
  · intro m₁ hm₁ hxm₁
    rw [setAt_inducedBasis_eq, Set.mem_iInter] at hxm₁
    have hchoose : ∀ k : {k // k ∈ Finset.equivBitIndices m₁}, ∃ p ∈ A, r p k.1 := fun k ↦
      hA_ref k.1 (S.mem_dom_inducedBasis_iff.mp hm₁ k.1 k.2) (hxm₁ k)
    let s : Finset ℕ := (Finset.equivBitIndices m₁).attach.image fun k ↦ (hchoose k).choose
    refine ⟨Finset.equivBitIndices.symm s, ?_, ?_⟩
    · intro p hp
      rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_image] at hp
      obtain ⟨k, _, rfl⟩ := hp
      exact (hchoose k).choose_spec.1
    · intro k hk
      refine ⟨(hchoose ⟨k, hk⟩).choose, ?_, (hchoose ⟨k, hk⟩).choose_spec.2⟩
      rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_image]
      exact ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩

/-! ### Associated multi-representations `ρ^min`, `ρ^max`, `ρ^⊆̊` -/

/-- Underlying partial multi-function of `ρ_β^min`, naming `x` by streams listing sufficiently
many subbasic indices around `x`. -/
def rhoMinRaw (S : NumberedSubbasis X) : Multifunction (ℕ → ℕ) X where
  toFun f :=
    {x : X |
      (∀ k : ℕ, ∃ hk : f k ∈ S.dom, x ∈ S.setAt (f k) hk) ∧
        ∀ U ∈ S.sets, x ∈ U →
          ∃ L : List ℕ, ∃ hL : ∀ i ∈ L, f i ∈ S.dom,
            (⋂ i : {i // i ∈ L}, S.setAt (f i.1) (hL i.1 i.2)) ⊆ U}

@[simp, grind =]
theorem mem_rhoMinRaw_iff (S : NumberedSubbasis X) {f : ℕ → ℕ} {x : X} :
    x ∈ S.rhoMinRaw f ↔
      (∀ k : ℕ, ∃ hk : f k ∈ S.dom, x ∈ S.setAt (f k) hk) ∧
        ∀ U ∈ S.sets, x ∈ U →
          ∃ L : List ℕ, ∃ hL : ∀ i ∈ L, f i ∈ S.dom,
            (⋂ i : {i // i ∈ L}, S.setAt (f i.1) (hL i.1 i.2)) ⊆ U := Iff.rfl

/-- Multi-representation `ρ_β^min` associated to a covering numbered subbasis `S`. -/
def rhoMin (S : NumberedSubbasis X) (hcov : S.CoversUniv) : MultiRepresentation X where
  toMultifunction := S.rhoMinRaw
  surjective x := by
    obtain ⟨n₀, hn₀, hxn₀⟩ := S.coversUniv_iff.mp hcov x
    obtain ⟨f, hf⟩ := exists_range_eq_of_nonempty
      (A := {n : ℕ | ∃ hn : n ∈ S.dom, x ∈ S.setAt n hn}) ⟨n₀, hn₀, hxn₀⟩
    refine ⟨f, fun k ↦ (Set.ext_iff.mp hf (f k)).mp (Set.mem_range_self k), fun U hU hxU ↦ ?_⟩
    obtain ⟨n, hn, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
    have hn_mem : n ∈ Set.range f := (Set.ext_iff.mp hf n).mpr ⟨hn, hxU⟩
    obtain ⟨i₀, hi₀⟩ := hn_mem
    refine ⟨[i₀], fun i hi ↦ List.mem_singleton.mp hi ▸ hi₀ ▸ hn, fun y hy ↦ ?_⟩
    have hy' := Set.mem_iInter.mp hy ⟨i₀, List.mem_singleton_self i₀⟩
    simpa [hi₀] using hy'

theorem rhoMin_def (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    (S.rhoMin hcov).toMultifunction = S.rhoMinRaw := by rfl

@[simp, grind =]
theorem mem_rhoMin_iff (S : NumberedSubbasis X) (hcov : S.CoversUniv) {f : ℕ → ℕ} {x : X} :
    x ∈ S.rhoMin hcov f ↔
      (∀ k : ℕ, ∃ hk : f k ∈ S.dom, x ∈ S.setAt (f k) hk) ∧
        ∀ U ∈ S.sets, x ∈ U →
          ∃ L : List ℕ, ∃ hL : ∀ i ∈ L, f i ∈ S.dom,
            (⋂ i : {i // i ∈ L}, S.setAt (f i.1) (hL i.1 i.2)) ⊆ U := Iff.rfl

/-- Underlying partial multi-function of `ρ_β^max`, naming `x` by streams enumerating all
subbasic indices whose set contains `x`. -/
def rhoMaxRaw (S : NumberedSubbasis X) : Multifunction (ℕ → ℕ) X where
  toFun f := {x : X | Set.range f = {n : ℕ | ∃ hn : n ∈ S.dom, x ∈ S.setAt n hn}}

@[simp, grind =]
theorem mem_rhoMaxRaw_iff (S : NumberedSubbasis X) {f : ℕ → ℕ} {x : X} :
    x ∈ S.rhoMaxRaw f ↔ Set.range f = {n : ℕ | ∃ hn : n ∈ S.dom, x ∈ S.setAt n hn} := Iff.rfl

/-- Multi-representation `ρ_β^max` associated to a covering numbered subbasis `S`. -/
def rhoMax (S : NumberedSubbasis X) (hcov : S.CoversUniv) : MultiRepresentation X where
  toMultifunction := S.rhoMaxRaw
  surjective x := by
    obtain ⟨n₀, hn₀, hxn₀⟩ := S.coversUniv_iff.mp hcov x
    exact exists_range_eq_of_nonempty ⟨n₀, hn₀, hxn₀⟩

theorem rhoMax_def (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    (S.rhoMax hcov).toMultifunction = S.rhoMaxRaw := by rfl

@[simp, grind =]
theorem mem_rhoMax_iff (S : NumberedSubbasis X) (hcov : S.CoversUniv) {f : ℕ → ℕ} {x : X} :
    x ∈ S.rhoMax hcov f ↔ Set.range f = {n : ℕ | ∃ hn : n ∈ S.dom, x ∈ S.setAt n hn} := Iff.rfl

/-- Partial multi-function naming `x` by streams whose range is a strong neighborhood basis of `x`
directly in `S` with respect to `r`. -/
def rhoStrongRaw (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) : Multifunction (ℕ → ℕ) X where
  toFun f := {x : X | S.IsStrongNhdsBasis r x (Set.range f)}

@[simp, grind =]
theorem mem_rhoStrongRaw_iff (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) {f : ℕ → ℕ} {x : X} :
    x ∈ S.rhoStrongRaw r f ↔ S.IsStrongNhdsBasis r x (Set.range f) := Iff.rfl

/-- Multi-representation naming `x` by strong neighborhood bases directly in a covering `S`. -/
def rhoStrong (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) (hcov : S.CoversUniv)
    (hstrong : S.HasStrongNhdsBases r) : MultiRepresentation X where
  toMultifunction := S.rhoStrongRaw r
  surjective x := by
    obtain ⟨A, hA⟩ := hstrong x
    obtain ⟨b₁, hb₁, hxb₁⟩ := S.coversUniv_iff.mp hcov x
    obtain ⟨b₂, hb₂, _⟩ := hA.2 b₁ hb₁ hxb₁
    obtain ⟨f, hf⟩ := exists_range_eq_of_nonempty ⟨b₂, hb₂⟩
    exact ⟨f, by rw [mem_rhoStrongRaw_iff, hf]; exact hA⟩

theorem rhoStrong_def (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) (hcov : S.CoversUniv)
    (hstrong : S.HasStrongNhdsBases r) :
    (S.rhoStrong r hcov hstrong).toMultifunction = S.rhoStrongRaw r := by rfl

@[simp, grind =]
theorem mem_rhoStrong_iff (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) (hcov : S.CoversUniv)
    (hstrong : S.HasStrongNhdsBases r) {f : ℕ → ℕ} {x : X} :
    x ∈ S.rhoStrong r hcov hstrong f ↔ S.IsStrongNhdsBasis r x (Set.range f) := Iff.rfl

/-- Partial multi-function `ρ_β^⊆̊` associated to a numbered subbasis `S` and a relation `r` on
the induced basis `S.inducedBasis`. -/
def rhoSubStrongRaw (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) : Multifunction (ℕ → ℕ) X :=
  S.inducedBasis.rhoStrongRaw r

@[simp, grind =]
theorem mem_rhoSubStrongRaw_iff (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) {f : ℕ → ℕ} {x : X} :
    x ∈ S.rhoSubStrongRaw r f ↔ S.inducedBasis.IsStrongNhdsBasis r x (Set.range f) := Iff.rfl

/-- Multi-representation `ρ_β^⊆̊` associated to a numbered subbasis `S` and a strong-inclusion
relation `r` on `S.inducedBasis` admitting strong neighborhood bases at every point. -/
def rhoSubStrong (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop)
    (hstrong : S.inducedBasis.HasStrongNhdsBases r) : MultiRepresentation X :=
  S.inducedBasis.rhoStrong r S.coversUniv_inducedBasis hstrong

theorem rhoSubStrong_def (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop)
    (hstrong : S.inducedBasis.HasStrongNhdsBases r) :
    S.rhoSubStrong r hstrong =
      S.inducedBasis.rhoStrong r S.coversUniv_inducedBasis hstrong := by rfl

@[simp, grind =]
theorem mem_rhoSubStrong_iff (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop)
    (hstrong : S.inducedBasis.HasStrongNhdsBases r) {f : ℕ → ℕ} {x : X} :
    x ∈ S.rhoSubStrong r hstrong f ↔ S.inducedBasis.IsStrongNhdsBasis r x (Set.range f) := Iff.rfl

/-! ### Subspace restriction, empty-set totalization, and Lacombe open sets -/

/-- Restriction `(𝓐, α)` of a numbered subbasis `S` on `X` to a subset `A : Set X`. -/
def restrict (S : NumberedSubbasis X) (A : Set X) : NumberedSubbasis A :=
  ofPFun fun n ↦ Part.map (fun U ↦ (Subtype.val : A → X) ⁻¹' U) (S.eval n)

theorem restrict_def (S : NumberedSubbasis X) (A : Set X) :
    S.restrict A =
      ofPFun fun n ↦ Part.map (fun U ↦ (Subtype.val : A → X) ⁻¹' U) (S.eval n) := by rfl

@[simp, grind =]
theorem dom_restrict (S : NumberedSubbasis X) (A : Set X) : (S.restrict A).dom = S.dom := by rfl

@[simp]
theorem setAt_restrict (S : NumberedSubbasis X) (A : Set X) (n : ℕ)
    (hn : n ∈ (S.restrict A).dom) :
    (S.restrict A).setAt n hn = (Subtype.val : A → X) ⁻¹' S.setAt n (S.dom_restrict A ▸ hn) := by
  rfl

/-- Covering of `X` restricts to covering of `A`. -/
theorem CoversUniv.restrict {S : NumberedSubbasis X} (hcov : S.CoversUniv) (A : Set X) :
    (S.restrict A).CoversUniv :=
  (S.restrict A).coversUniv_iff.mpr fun a ↦ by
    obtain ⟨n, hn, han⟩ := S.coversUniv_iff.mp hcov a.1
    exact ⟨n, hn, han⟩

/-- Strong neighborhood bases restrict from `S` to `S.restrict A`. -/
theorem HasStrongNhdsBases.restrict {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hstrong : S.HasStrongNhdsBases r) (A : Set X) :
    (S.restrict A).HasStrongNhdsBases r := fun a ↦ by
  obtain ⟨B, ⟨hB_dom, hB_mem⟩, hB_ref⟩ := hstrong a.1
  exact ⟨B, ⟨hB_dom, fun b hb ↦ hB_mem b hb⟩, fun b₁ hb₁ hab₁ ↦ hB_ref b₁ hb₁ hab₁⟩

@[simp]
theorem inducedBasis_restrict (S : NumberedSubbasis X) (A : Set X) :
    (S.restrict A).inducedBasis = S.inducedBasis.restrict A := by
  refine ext_eval (PFun.ext fun n U ↦ ?_)
  rw [mem_eval_iff, mem_eval_iff]
  have hdom : (n ∈ (S.restrict A).inducedBasis.dom) ↔ n ∈ (S.inducedBasis.restrict A).dom := by
    simp
  refine ⟨fun ⟨hn, hU⟩ ↦ ⟨hdom.mp hn, ?_⟩, fun ⟨hn, hU⟩ ↦ ⟨hdom.mpr hn, ?_⟩⟩
  · subst hU
    rw [setAt_restrict, setAt_inducedBasis_eq, setAt_inducedBasis_eq, Set.preimage_iInter]
    exact Set.iInter_congr fun k ↦
      S.setAt_restrict A k.1 ((S.restrict A).mem_dom_inducedBasis_iff.mp hn k.1 k.2)
  · subst hU
    rw [setAt_restrict, setAt_inducedBasis_eq, setAt_inducedBasis_eq, Set.preimage_iInter]
    exact Set.iInter_congr fun k ↦
      (S.setAt_restrict A k.1
        ((S.restrict A).mem_dom_inducedBasis_iff.mp (hdom.mpr hn) k.1 k.2)).symm

/-- Strong inclusion relations are preserved under subspace restriction. -/
theorem IsStrongInclusion.restrict {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) (A : Set X) : (S.restrict A).IsStrongInclusion r := by
  refine ⟨fun a b c ha hb hc ↦ hr.1 (S.dom_restrict A ▸ ha) (S.dom_restrict A ▸ hb)
      (S.dom_restrict A ▸ hc),
    fun a b ha hb hab ↦ ?_⟩
  rw [setAt_restrict, setAt_restrict]
  exact Set.preimage_mono (hr.2 (S.dom_restrict A ▸ ha) (S.dom_restrict A ▸ hb) hab)

/-- Totalization `β̃` of a numbered subbasis `S`, extending `S` outside `S.dom` by `∅`. -/
noncomputable def totalize (S : NumberedSubbasis X) : NumberedSubbasis X :=
  ofTotal fun n ↦ by classical exact if hn : n ∈ S.dom then S.setAt n hn else ∅

theorem totalize_def (S : NumberedSubbasis X) :
    S.totalize =
      ofTotal fun n ↦ by classical exact if hn : n ∈ S.dom then S.setAt n hn else ∅ := by rfl

@[simp, grind =]
theorem dom_totalize (S : NumberedSubbasis X) : S.totalize.dom = Set.univ := dom_ofTotal _

/-- The numbering of `S.totalize` is total. -/
theorem isTotal_numbering_totalize (S : NumberedSubbasis X) : S.totalize.numbering.IsTotal :=
  isTotal_numbering_ofTotal _

@[simp]
theorem setAt_totalize_of_mem (S : NumberedSubbasis X) {n : ℕ} (hn : n ∈ S.dom)
    (ht : n ∈ S.totalize.dom) : S.totalize.setAt n ht = S.setAt n hn := by
  classical
  change (if h : n ∈ S.dom then S.setAt n h else ∅) = S.setAt n hn
  simp only [hn, ↓reduceDIte]

@[simp]
theorem setAt_totalize_of_notMem (S : NumberedSubbasis X) {n : ℕ} (hn : n ∉ S.dom)
    (ht : n ∈ S.totalize.dom) : S.totalize.setAt n ht = ∅ := by
  classical
  change (if h : n ∈ S.dom then S.setAt n h else ∅) = ∅
  simp only [hn, ↓reduceDIte]

/-- `S.totalize` generates the exact same topology on `X` as `S`. -/
theorem generatedTopology_totalize_eq (S : NumberedSubbasis X) :
    S.totalize.generatedTopology = S.generatedTopology := by
  refine le_antisymm ?_ ?_
  · refine le_generateFrom fun U hU ↦ ?_
    obtain ⟨n, hn, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
    rw [← S.setAt_totalize_of_mem hn trivial]
    exact S.totalize.isOpen_setAt_generatedTopology trivial
  · refine le_generateFrom fun U hU ↦ ?_
    obtain ⟨n, _, rfl⟩ := S.totalize.mem_sets_iff_exists_dom.mp hU
    by_cases hn : n ∈ S.dom
    · rw [S.setAt_totalize_of_mem hn trivial]
      exact S.isOpen_setAt_generatedTopology hn
    · rw [S.setAt_totalize_of_notMem hn trivial]
      exact @isOpen_empty X S.generatedTopology

/-- Canonical reflexive-diagonal extension of a relation `r` from `S.dom` to `ℕ`. -/
def totalizeStrongInclusion (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) : ℕ → ℕ → Prop :=
  fun n m ↦ (n ∈ S.dom ∧ m ∈ S.dom ∧ r n m) ∨ n = m

theorem totalizeStrongInclusion_def (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) :
    S.totalizeStrongInclusion r = fun n m ↦ (n ∈ S.dom ∧ m ∈ S.dom ∧ r n m) ∨ n = m := by rfl

@[simp, grind =]
theorem totalizeStrongInclusion_iff (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop} {n m : ℕ} :
    S.totalizeStrongInclusion r n m ↔ (n ∈ S.dom ∧ m ∈ S.dom ∧ r n m) ∨ n = m := Iff.rfl

/-- Lacombe representation `ρ_{(𝓑, β)}` of the open sets `@TopologicalSpace.Opens X
S.generatedTopology` associated to a numbered topological basis `S`. -/
def lacombeOpenRep (S : NumberedSubbasis X) (hbasis : S.IsBasis) :
    Representation (@TopologicalSpace.Opens X S.generatedTopology) where
  toPFun f :=
    ⟨∀ p : ℕ, f p ≠ 0 → f p - 1 ∈ S.dom,
      fun hf ↦
        @TopologicalSpace.Opens.mk X S.generatedTopology
          (⋃ p : {p : ℕ // f p ≠ 0}, S.setAt (f p.1 - 1) (hf p.1 p.2))
          (@isOpen_iUnion X _ S.generatedTopology _ fun p ↦
            S.isOpen_setAt_generatedTopology (hf p.1 p.2))⟩
  surjective O := by
    classical
    let _ : TopologicalSpace X := S.generatedTopology
    let I : Set ℕ := {n : ℕ | ∃ hn : n ∈ S.dom, S.setAt n hn ⊆ (O : Set X)}
    let f : ℕ → ℕ := fun n ↦ if n ∈ I then n + 1 else 0
    have hf : ∀ p : ℕ, f p ≠ 0 → f p - 1 ∈ S.dom := fun p hp ↦ by
      by_cases hpI : p ∈ I
      · have hfp : f p - 1 = p := by simp [f, hpI]
        rw [hfp]
        exact hpI.choose
      · exact absurd (by simp [f, hpI]) hp
    refine ⟨f, Part.mem_mk_iff.mpr ⟨hf, TopologicalSpace.Opens.ext ?_⟩⟩
    refine Set.Subset.antisymm ?_ fun x hxO ↦ ?_
    · refine Set.iUnion_subset fun ⟨p, hp⟩ ↦ ?_
      have hpI : p ∈ I := by
        by_contra hnot
        exact hp (by simp [f, hnot])
      have hfp : f p - 1 = p := by simp [f, hpI]
      obtain ⟨hn, hsub⟩ := hpI
      have hset : ∀ h' : f p - 1 ∈ S.dom, S.setAt (f p - 1) h' = S.setAt p hn := by
        rw [hfp]; intro _; rfl
      rw [hset]
      exact hsub
    · obtain ⟨U, hU, hxU, hUO⟩ := hbasis.exists_subset_of_mem_open hxO O.2
      obtain ⟨n, hn, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
      have hnI : n ∈ I := ⟨hn, hUO⟩
      have hfn0 : f n ≠ 0 := by simp [f, hnI]
      have hfn1 : f n - 1 = n := by simp [f, hnI]
      have hset : ∀ h' : f n - 1 ∈ S.dom, S.setAt (f n - 1) h' = S.setAt n hn := by
        rw [hfn1]; intro _; rfl
      refine Set.mem_iUnion.mpr ⟨⟨n, hfn0⟩, ?_⟩
      rw [hset]
      exact hxU

@[simp, grind =]
theorem dom_lacombeOpenRep (S : NumberedSubbasis X) (hbasis : S.IsBasis) :
    (S.lacombeOpenRep hbasis).dom = {f : ℕ → ℕ | ∀ p : ℕ, f p ≠ 0 → f p - 1 ∈ S.dom} := by rfl

@[simp, grind =]
theorem mem_lacombeOpenRep_iff (S : NumberedSubbasis X) (hbasis : S.IsBasis) {f : ℕ → ℕ}
    {O : @TopologicalSpace.Opens X S.generatedTopology} :
    O ∈ S.lacombeOpenRep hbasis f ↔
      ∃ hf : ∀ p : ℕ, f p ≠ 0 → f p - 1 ∈ S.dom,
        (O : Set X) = ⋃ p : {p : ℕ // f p ≠ 0}, S.setAt (f p.1 - 1) (hf p.1 p.2) := by
  let _ : TopologicalSpace X := S.generatedTopology
  change O ∈ (S.lacombeOpenRep hbasis).toPFun f ↔ _
  dsimp [lacombeOpenRep]
  rw [Part.mem_mk_iff]
  refine ⟨fun ⟨hf, hO⟩ ↦ ⟨hf, ?_⟩, fun ⟨hf, hO⟩ ↦ ⟨hf, TopologicalSpace.Opens.ext hO.symm⟩⟩
  rw [← hO]
  rfl

end NumberedSubbasis

/-! ## Semi-decidable relations, Weihrauch–Grubba computable topological spaces, and `c_ℝ` -/

/-- Binary relation `r : ℕ → ℕ → Prop` is semi-decidable on `D ⊆ ℕ` if it is the restriction to
`D × D` of an r.e. predicate `W : ℕ × ℕ → Prop`. -/
def IsSemiDecidableRelOn (D : Set ℕ) (r : ℕ → ℕ → Prop) : Prop :=
  ∃ W : ℕ × ℕ → Prop, REPred W ∧ ∀ a ∈ D, ∀ b ∈ D, r a b ↔ W (a, b)

theorem isSemiDecidableRelOn_def (D : Set ℕ) (r : ℕ → ℕ → Prop) :
    IsSemiDecidableRelOn D r =
      ∃ W : ℕ × ℕ → Prop, REPred W ∧ ∀ a ∈ D, ∀ b ∈ D, r a b ↔ W (a, b) := by rfl

@[grind =]
theorem isSemiDecidableRelOn_iff {D : Set ℕ} {r : ℕ → ℕ → Prop} :
    IsSemiDecidableRelOn D r ↔
      ∃ W : ℕ × ℕ → Prop, REPred W ∧ ∀ a ∈ D, ∀ b ∈ D, r a b ↔ W (a, b) := Iff.rfl

@[simp, grind =]
theorem isSemiDecidableRelOn_univ_iff {r : ℕ → ℕ → Prop} :
    IsSemiDecidableRelOn Set.univ r ↔ REPred (fun p : ℕ × ℕ ↦ r p.1 p.2) := by
  refine ⟨fun ⟨W, hW, heq⟩ ↦ ?_, fun hr ↦ ⟨fun p ↦ r p.1 p.2, hr, fun _ _ _ _ ↦ Iff.rfl⟩⟩
  have hfun : (fun p : ℕ × ℕ ↦ r p.1 p.2) = W :=
    funext fun ⟨a, b⟩ ↦ propext (heq a trivial b trivial)
  rwa [hfun]

/-- Weihrauch–Grubba computable topological space structure `(X, 𝓑, β)`: a `T₀` topological
space equipped with a totally numbered topological basis whose pairwise intersections admit
uniform r.e. decompositions into basic open sets. -/
structure ComputableTopologicalSpace (X : Type*) [TopologicalSpace X] where
  /-- The space `X` satisfies the `T₀` separation axiom. -/
  t0 : T0Space X
  /-- Underlying numbered basis `(𝓑, β)`. -/
  basis : NumberedSubbasis X
  /-- `basis` is a topological basis for `basis.generatedTopology`. -/
  isBasis : basis.IsBasis
  /-- The ambient topology on `X` coincides with `basis.generatedTopology`. -/
  generated_eq : ‹TopologicalSpace X› = basis.generatedTopology
  /-- The numbering of `basis` is total. -/
  isTotal : basis.numbering.IsTotal
  /-- Uniform r.e. decomposition of binary intersections `β(i) ∩ β(j) = ⋃_{k ∈ W_{f(i,j)}} β(k)`. -/
  inter_re :
    ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧
      ∀ (i j : ℕ) (hi : i ∈ basis.dom) (hj : j ∈ basis.dom),
        ∃ hdom : ∀ k ∈ (Denumerable.ofNat Nat.Partrec.Code (f i j)).domSet, k ∈ basis.dom,
          basis.setAt i hi ∩ basis.setAt j hj =
            ⋃ k : {k : ℕ // k ∈ (Denumerable.ofNat Nat.Partrec.Code (f i j)).domSet},
              basis.setAt k.1 (hdom k.1 k.2)

private theorem computable_of_code_total (c : Nat.Partrec.Code)
    (htot : ∀ k : ℕ, (c.eval k).Dom) : Computable (fun k ↦ (c.eval k).get (htot k)) := by
  have hpart : Partrec c.eval := Nat.Partrec.Code.eval_part.comp (.const c) Computable.id
  exact Partrec.of_eq hpart fun k ↦
    Part.ext fun m ↦ ⟨fun hm ↦ Part.mem_some_iff.mpr (Part.mem_unique hm (Part.get_mem (htot k))),
      fun hm ↦ Part.mem_some_iff.mp hm ▸ Part.get_mem (htot k)⟩

/-- Standard Cauchy numbering `c_ℝ` of the subring `Computability.computableRealSubring` of
computable real numbers, decoding `n : ℕ` via `c = Denumerable.ofNat Nat.Partrec.Code n` whenever
`c` computes a total rapid rational Cauchy stream in `Computability.cauchyRepReal.dom`. -/
noncomputable def computableRealNumbering : Numbering computableRealSubring where
  toPFun n :=
    ⟨∃ htot : ∀ k : ℕ, ((Denumerable.ofNat Nat.Partrec.Code n).eval k).Dom,
        (cauchyRepReal fun k ↦ ((Denumerable.ofNat Nat.Partrec.Code n).eval k).get (htot k)).Dom,
      fun h ↦
        let p : ℕ → ℕ := fun k ↦
          ((Denumerable.ofNat Nat.Partrec.Code n).eval k).get (h.choose k)
        ⟨cauchyRepReal.eval p h.choose_spec,
          mem_computableRealSubring_iff.mpr
            (Representation.isComputablePoint_iff.mpr
              ⟨p, computable_of_code_total _ h.choose, cauchyRepReal.isName_eval h.choose_spec⟩)⟩⟩
  surjective x := by
    obtain ⟨p, hp_comp, hxp⟩ :=
      Representation.isComputablePoint_iff.mp (mem_computableRealSubring_iff.mp x.2)
    have hp_nat : Nat.Partrec (p : ℕ →. ℕ) := Partrec.nat_iff.mp hp_comp
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hp_nat
    let n := Encodable.encode c
    have hcn : Denumerable.ofNat Nat.Partrec.Code n = c := Denumerable.ofNat_encode c
    have htot : ∀ k : ℕ, ((Denumerable.ofNat Nat.Partrec.Code n).eval k).Dom := fun k ↦ by
      rw [hcn, hc]; exact Part.some_dom (p k)
    have hp_dom : (cauchyRepReal fun k ↦
        ((Denumerable.ofNat Nat.Partrec.Code n).eval k).get (htot k)).Dom := by
      have hp_eq : (fun k ↦ ((Denumerable.ofNat Nat.Partrec.Code n).eval k).get (htot k)) = p :=
        funext fun k ↦ Part.mem_unique (Part.get_mem (htot k))
          (by rw [hcn, hc]; exact Part.mem_some (p k))
      rw [hp_eq]
      exact Part.dom_iff_mem.mpr ⟨x.1, hxp⟩
    have hex : ∃ htot' : ∀ k : ℕ, ((Denumerable.ofNat Nat.Partrec.Code n).eval k).Dom,
        (cauchyRepReal fun k ↦
          ((Denumerable.ofNat Nat.Partrec.Code n).eval k).get (htot' k)).Dom := ⟨htot, hp_dom⟩
    have hp_eq' : (fun k ↦
        ((Denumerable.ofNat Nat.Partrec.Code n).eval k).get (hex.choose k)) = p :=
      funext fun k ↦ Part.mem_unique (Part.get_mem (hex.choose k))
        (by rw [hcn, hc]; exact Part.mem_some (p k))
    refine ⟨n, Part.mem_mk_iff.mpr ⟨hex, Subtype.ext ?_⟩⟩
    have heval : cauchyRepReal.IsName
        (fun k ↦ ((Denumerable.ofNat Nat.Partrec.Code n).eval k).get (hex.choose k)) x.1 := by
      rwa [Representation.isName_iff_mem, hp_eq']
    exact heval.eval_eq hex.choose_spec

@[simp, grind =]
theorem mem_dom_computableRealNumbering_iff {n : ℕ} :
    n ∈ computableRealNumbering.dom ↔
      ∃ htot : ∀ k : ℕ, ((Denumerable.ofNat Nat.Partrec.Code n).eval k).Dom,
        (cauchyRepReal fun k ↦
          ((Denumerable.ofNat Nat.Partrec.Code n).eval k).get (htot k)).Dom := Iff.rfl

/-- Evaluating `computableRealNumbering` at `n` yields the real limit of the Cauchy stream
computed by `Denumerable.ofNat Nat.Partrec.Code n`. -/
theorem coe_eval_computableRealNumbering {n : ℕ} (hn : n ∈ computableRealNumbering.dom)
    (htot : ∀ k : ℕ, ((Denumerable.ofNat Nat.Partrec.Code n).eval k).Dom) :
    ((computableRealNumbering.eval n hn : computableRealSubring) : ℝ) ∈
      cauchyRepReal (fun k ↦
        ((Denumerable.ofNat Nat.Partrec.Code n).eval k).get (htot k)) := by
  have hmem := cauchyRepReal.isName_eval hn.choose_spec
  rw [Representation.isName_iff_mem] at hmem
  exact hmem

end Papers.arxiv_2311_15861
