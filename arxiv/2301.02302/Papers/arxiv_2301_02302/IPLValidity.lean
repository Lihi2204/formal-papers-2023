module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Proof-theoretic Semantics and Tactical Proof", arXiv:2301.02302,
   https://arxiv.org/abs/2301.02302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2301_02302.NaturalDeduction
public import Papers.arxiv_2301_02302.ArgumentSpace
import Mathlib.Data.Finset.Insert

/-!
# Atomic Bases and Proof-Theoretic Validity for IPL

Formalization of Section 3.2 (`sec:ptv-IPL:ptv`, `main.tex:481-525`) and Example `ex:naturalPtS`
(`main.tex:716-725`) of Alexander V. Gheorghiu and David J. Pym,
*"Proof-theoretic Semantics and Tactical Proof"* (`arXiv:2301.02302`).

## Main definitions

- `AtomicRule`, `AtomicBase`: finite sets of atomic inference rules (`def:base`,
  `main.tex:481-487`).
- `BaseDerivation`: atomic derivations in a base (`def:bvalid`, `main.tex:501-507`).
- `NJBaseDerivation`, `BaseDetourRed`: `NJ ∪ ℬ`-derivations and detour reduction on them.
- `ClosedCanonicalValid`, `ClosedValid`, `BaseValid`, `IPLValid`: Dummett–Prawitz–Schroeder-Heister
  proof-theoretic validity for IPL (`def:ptv:ipl`, `main.tex:511-520`), defined by structural
  recursion on the conclusion formula.
- `njArgumentSpace`, `njLAS`: the natural deduction argument space and logical argument space
  from Example `ex:naturalPtS` (`main.tex:716-725`).

## Main results

- `njBase_closed_canonical_cases`: every closed canonical `NJ ∪ ℬ`-derivation ends in a base rule
  or an introduction rule.
- `baseValid_of_closed_base`: every closed `ℬ`-derivation is `ℬ`-valid (Clause 1 of `def:ptv:ipl`).
- `baseValid_of_detourRed`: closed derivations reducing to a `ℬ`-valid canonical derivation are
  `ℬ`-valid (Clause 3 of `def:ptv:ipl`).
- `iplValid_imp_self`: the canonical `NJ`-proof of `φ → φ` is `IPLValid` for every formula `φ`.
- `njLAS_consequence_iff_g3ip`: `G3ip` / `LJ` coincides with the consequence relation induced by
  the natural deduction LAS `njLAS`.
-/

public section

namespace Papers.arxiv_2301_02302

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

universe u

/-! ### Atomic Bases and Base Derivations (`def:base`, `def:bvalid`) -/

/-- An atomic inference rule concluding `conclusion` from atomic premises `premises`
(`def:base`, `main.tex:481-487`). -/
@[ext]
public structure AtomicRule (Atom : Type u) where
  /-- The list of atomic premise propositions (empty for an atomic axiom). -/
  premises : List Atom
  /-- The atomic conclusion proposition. -/
  conclusion : Atom
deriving DecidableEq

/-- A base is a finite set of rules over atomic propositions (`def:base`, `main.tex:482`). -/
public abbrev AtomicBase (Atom : Type u) := Finset (AtomicRule Atom)

/-- Derivations in an atomic base `B` (`def:bvalid`, `main.tex:501-507`). -/
public inductive BaseDerivation {Atom : Type u} [DecidableEq Atom] (B : AtomicBase Atom) :
    Atom → Type u
  /-- Base case: one-element open assumption tree consisting of atom `p`. -/
  | atom (p : Atom) : BaseDerivation B p
  /-- Inductive step: applying an atomic rule `r ∈ B` to premise `B`-derivations. -/
  | rule {r : AtomicRule Atom} (hr : r ∈ B)
      (args : ∀ i : Fin r.premises.length, BaseDerivation B (r.premises.get i)) :
      BaseDerivation B r.conclusion

/-- A `B`-derivation is closed iff it contains no open `atom` assumption leaves. -/
public def BaseDerivation.IsClosed {Atom : Type u} [DecidableEq Atom] {B : AtomicBase Atom} :
    ∀ {p : Atom}, BaseDerivation B p → Prop
  | _, .atom _ => False
  | _, .rule _ args => ∀ i, (args i).IsClosed

/-! ### `NJ ∪ ℬ`-Derivations and Detour Reduction -/

/-- Natural deduction derivations in `NJ ∪ B`, combining Gentzen's `NJ` rules with atomic base
rules from `B` (`def:ptv:ipl`, `main.tex:514-518`). -/
public inductive NJBaseDerivation {Atom : Type u} [DecidableEq Atom] (B : AtomicBase Atom) :
    IPLCtx Atom → IPLFormula Atom → Type u
  /-- Undischarged assumption `A ∈ Γ`. -/
  | ass {Γ : IPLCtx Atom} {A : IPLFormula Atom} (h : A ∈ Γ) : NJBaseDerivation B Γ A
  /-- Application of an atomic rule `r ∈ B`. -/
  | baseRule {Γ : IPLCtx Atom} {r : AtomicRule Atom} (hr : r ∈ B)
      (args : ∀ i : Fin r.premises.length,
        NJBaseDerivation B Γ (.atom (r.premises.get i))) :
      NJBaseDerivation B Γ (.atom r.conclusion)
  /-- Ex falso quodlibet `⊥_E`. -/
  | efq {Γ : IPLCtx Atom} (A : IPLFormula Atom) :
      NJBaseDerivation B Γ .falsum → NJBaseDerivation B Γ A
  /-- Conjunction introduction `∧_I`. -/
  | andI {Γ A B'} : NJBaseDerivation B Γ A → NJBaseDerivation B Γ B' →
      NJBaseDerivation B Γ (.and A B')
  /-- Conjunction elimination left `∧_{E1}`. -/
  | andE₁ {Γ A B'} : NJBaseDerivation B Γ (.and A B') → NJBaseDerivation B Γ A
  /-- Conjunction elimination right `∧_{E2}`. -/
  | andE₂ {Γ A B'} : NJBaseDerivation B Γ (.and A B') → NJBaseDerivation B Γ B'
  /-- Disjunction introduction left `∨_{I1}`. -/
  | orI₁ {Γ A B'} : NJBaseDerivation B Γ A → NJBaseDerivation B Γ (.or A B')
  /-- Disjunction introduction right `∨_{I2}`. -/
  | orI₂ {Γ A B'} : NJBaseDerivation B Γ B' → NJBaseDerivation B Γ (.or A B')
  /-- Disjunction elimination `∨_E`. -/
  | orE {Γ A B' C} : NJBaseDerivation B Γ (.or A B') →
      NJBaseDerivation B (insert A Γ) C → NJBaseDerivation B (insert B' Γ) C →
      NJBaseDerivation B Γ C
  /-- Implication introduction `→_I`. -/
  | impI {A B'} (Γ : IPLCtx Atom) :
      NJBaseDerivation B (insert A Γ) B' → NJBaseDerivation B Γ (.imp A B')
  /-- Implication elimination `→_E`. -/
  | impE {Γ A B'} :
      NJBaseDerivation B Γ (.imp A B') → NJBaseDerivation B Γ A → NJBaseDerivation B Γ B'

/-- Embed a closed `BaseDerivation B p` as a closed `NJBaseDerivation B ∅ (.atom p)`. -/
public def BaseDerivation.toNJBase {Atom : Type u} [DecidableEq Atom] {B : AtomicBase Atom}
    {p : Atom} : (d : BaseDerivation B p) → d.IsClosed → NJBaseDerivation B ∅ (.atom p)
  | .atom _, h => False.elim h
  | .rule hr args, h => .baseRule hr (fun i ↦ (args i).toNJBase (h i))

/-- Predicate identifying pure closed `B`-derivations (built solely from `baseRule`) inside
`NJBaseDerivation`. -/
public def NJBaseDerivation.IsClosedBase {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} : ∀ {Γ : IPLCtx Atom} {φ : IPLFormula Atom},
      NJBaseDerivation B Γ φ → Prop
  | _, _, .baseRule _ args => ∀ i, (args i).IsClosedBase
  | _, _, _ => False

/-- Every embedded closed `BaseDerivation` satisfies `IsClosedBase`. -/
public theorem BaseDerivation.toNJBase_isClosedBase {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {p : Atom} (d : BaseDerivation B p) (h : d.IsClosed) :
    (d.toNJBase h).IsClosedBase := by
  induction d with
  | atom _ => exact False.elim h
  | rule hr args ih =>
    intro i
    exact ih i (h i)

/-- Context weakening for `NJBaseDerivation`. -/
public def NJBaseDerivation.weakenCtx {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {Γ Δ : IPLCtx Atom} {φ : IPLFormula Atom} (hsub : Γ ⊆ Δ) :
    NJBaseDerivation B Γ φ → NJBaseDerivation B Δ φ
  | .ass h => .ass (hsub h)
  | .baseRule hr args => .baseRule hr (fun i ↦ (args i).weakenCtx hsub)
  | .efq A d => .efq A (d.weakenCtx hsub)
  | .andI d₁ d₂ => .andI (d₁.weakenCtx hsub) (d₂.weakenCtx hsub)
  | .andE₁ d => .andE₁ (d.weakenCtx hsub)
  | .andE₂ d => .andE₂ (d.weakenCtx hsub)
  | .orI₁ d => .orI₁ (d.weakenCtx hsub)
  | .orI₂ d => .orI₂ (d.weakenCtx hsub)
  | .orE d₀ d₁ d₂ =>
      .orE (d₀.weakenCtx hsub)
        (d₁.weakenCtx (Finset.insert_subset_insert _ hsub))
        (d₂.weakenCtx (Finset.insert_subset_insert _ hsub))
  | .impI _ d => .impI Δ (d.weakenCtx (Finset.insert_subset_insert _ hsub))
  | .impE d₁ d₂ => .impE (d₁.weakenCtx hsub) (d₂.weakenCtx hsub)

/-- Base monotonicity weakening for `NJBaseDerivation` (`B ⊆ C`). -/
public def NJBaseDerivation.weakenBase {Atom : Type u} [DecidableEq Atom]
    {B C : AtomicBase Atom} {Γ : IPLCtx Atom} {φ : IPLFormula Atom} (hBC : B ⊆ C) :
    NJBaseDerivation B Γ φ → NJBaseDerivation C Γ φ
  | .ass h => .ass h
  | .baseRule hr args => .baseRule (hBC hr) (fun i ↦ (args i).weakenBase hBC)
  | .efq A d => .efq A (d.weakenBase hBC)
  | .andI d₁ d₂ => .andI (d₁.weakenBase hBC) (d₂.weakenBase hBC)
  | .andE₁ d => .andE₁ (d.weakenBase hBC)
  | .andE₂ d => .andE₂ (d.weakenBase hBC)
  | .orI₁ d => .orI₁ (d.weakenBase hBC)
  | .orI₂ d => .orI₂ (d.weakenBase hBC)
  | .orE d₀ d₁ d₂ => .orE (d₀.weakenBase hBC) (d₁.weakenBase hBC) (d₂.weakenBase hBC)
  | .impI Γ d => .impI Γ (d.weakenBase hBC)
  | .impE d₁ d₂ => .impE (d₁.weakenBase hBC) (d₂.weakenBase hBC)

/-- Helper lifting `Γ ⊆ insert A Δ` across inserting a bound assumption `C`. -/
private theorem insert_sub_base {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : IPLCtx Atom} {A C : IPLFormula Atom} (hΓ : Γ ⊆ insert A Δ) :
    insert C Γ ⊆ insert A (insert C Δ) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  · rcases Finset.mem_insert.mp (hΓ hx') with rfl | hx''
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx'')

/-- Single-assumption substitution in `NJBaseDerivation`. -/
public def NJBaseDerivation.substAt {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {Γ Δ : IPLCtx Atom} {A φ : IPLFormula Atom}
    (hΓ : Γ ⊆ insert A Δ) (dA : NJBaseDerivation B Δ A) :
    NJBaseDerivation B Γ φ → NJBaseDerivation B Δ φ
  | .ass (A := ψ) hmem =>
    if hEq : ψ = A then hEq ▸ dA
    else .ass ((Finset.mem_insert.mp (hΓ hmem)).resolve_left hEq)
  | .baseRule hr args => .baseRule hr (fun i ↦ NJBaseDerivation.substAt hΓ dA (args i))
  | .efq C d => .efq C (NJBaseDerivation.substAt hΓ dA d)
  | .andI d₁ d₂ => .andI (NJBaseDerivation.substAt hΓ dA d₁) (NJBaseDerivation.substAt hΓ dA d₂)
  | .andE₁ d => .andE₁ (NJBaseDerivation.substAt hΓ dA d)
  | .andE₂ d => .andE₂ (NJBaseDerivation.substAt hΓ dA d)
  | .orI₁ d => .orI₁ (NJBaseDerivation.substAt hΓ dA d)
  | .orI₂ d => .orI₂ (NJBaseDerivation.substAt hΓ dA d)
  | .orE (A := C) (B' := D) d₀ d₁ d₂ =>
    .orE (NJBaseDerivation.substAt hΓ dA d₀)
      (NJBaseDerivation.substAt (insert_sub_base hΓ)
        (dA.weakenCtx (Finset.subset_insert C Δ)) d₁)
      (NJBaseDerivation.substAt (insert_sub_base hΓ)
        (dA.weakenCtx (Finset.subset_insert D Δ)) d₂)
  | .impI (A := C) _ d =>
    .impI Δ (NJBaseDerivation.substAt (insert_sub_base hΓ)
      (dA.weakenCtx (Finset.subset_insert C Δ)) d)
  | .impE d₁ d₂ => .impE (NJBaseDerivation.substAt hΓ dA d₁) (NJBaseDerivation.substAt hΓ dA d₂)

/-- Substitute a derivation `dA` for `A` in `d : NJBaseDerivation B (insert A Γ) φ`. -/
public def NJBaseDerivation.substSingle {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {Γ : IPLCtx Atom} {A φ : IPLFormula Atom}
    (dA : NJBaseDerivation B Γ A) (d : NJBaseDerivation B (insert A Γ) φ) :
    NJBaseDerivation B Γ φ :=
  NJBaseDerivation.substAt Finset.Subset.rfl dA d

/-- Simultaneous substitution of derivations for a context `Γ` into `Δ`. -/
public def NJBaseDerivation.substEnv {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {Γ Δ : IPLCtx Atom} {φ : IPLFormula Atom}
    (σ : ∀ ψ ∈ Γ, NJBaseDerivation B Δ ψ) :
    NJBaseDerivation B Γ φ → NJBaseDerivation B Δ φ
  | .ass h => σ _ h
  | .baseRule hr args => .baseRule hr (fun i ↦ (args i).substEnv σ)
  | .efq C d => .efq C (d.substEnv σ)
  | .andI d₁ d₂ => .andI (d₁.substEnv σ) (d₂.substEnv σ)
  | .andE₁ d => .andE₁ (d.substEnv σ)
  | .andE₂ d => .andE₂ (d.substEnv σ)
  | .orI₁ d => .orI₁ (d.substEnv σ)
  | .orI₂ d => .orI₂ (d.substEnv σ)
  | .orE (A := C) (B' := D) d₀ d₁ d₂ =>
    .orE (d₀.substEnv σ)
      (d₁.substEnv fun ψ hψ ↦
        if hEq : ψ = C then hEq ▸ .ass (Finset.mem_insert_self ..)
        else (σ ψ ((Finset.mem_insert.mp hψ).resolve_left hEq)).weakenCtx
          (Finset.subset_insert C Δ))
      (d₂.substEnv fun ψ hψ ↦
        if hEq : ψ = D then hEq ▸ .ass (Finset.mem_insert_self ..)
        else (σ ψ ((Finset.mem_insert.mp hψ).resolve_left hEq)).weakenCtx
          (Finset.subset_insert D Δ))
  | .impI (A := C) _ d =>
    .impI Δ (d.substEnv fun ψ hψ ↦
      if hEq : ψ = C then hEq ▸ .ass (Finset.mem_insert_self ..)
      else (σ ψ ((Finset.mem_insert.mp hψ).resolve_left hEq)).weakenCtx
        (Finset.subset_insert C Δ))
  | .impE d₁ d₂ => .impE (d₁.substEnv σ) (d₂.substEnv σ)

/-- Root detour predicate on `NJBaseDerivation`. -/
public def NJBaseDerivation.HasRootDetour {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {Γ : IPLCtx Atom} {φ : IPLFormula Atom} :
    NJBaseDerivation B Γ φ → Prop
  | .andE₁ (.andI _ _) => True
  | .andE₂ (.andI _ _) => True
  | .orE (.orI₁ _) _ _ => True
  | .orE (.orI₂ _) _ _ => True
  | .impE (.impI _ _) _ => True
  | _ => False

/-- Detour predicate on `NJBaseDerivation`. -/
public def NJBaseDerivation.HasDetour {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {Γ : IPLCtx Atom} {φ : IPLFormula Atom} :
    NJBaseDerivation B Γ φ → Prop
  | .ass _ => False
  | .baseRule _ args => ∃ i, (args i).HasDetour
  | .efq _ d => d.HasDetour
  | .andI d₁ d₂ => d₁.HasDetour ∨ d₂.HasDetour
  | d@(.andE₁ d₁) => d.HasRootDetour ∨ d₁.HasDetour
  | d@(.andE₂ d₁) => d.HasRootDetour ∨ d₁.HasDetour
  | .orI₁ d => d.HasDetour
  | .orI₂ d => d.HasDetour
  | d@(.orE d₀ d₁ d₂) => d.HasRootDetour ∨ d₀.HasDetour ∨ d₁.HasDetour ∨ d₂.HasDetour
  | .impI _ d => d.HasDetour
  | d@(.impE d₁ d₂) => d.HasRootDetour ∨ d₁.HasDetour ∨ d₂.HasDetour

/-- Canonical (detour-free) `NJ ∪ B`-derivations (`def:ptv:ipl`). -/
public def NJBaseDerivation.IsCanonical {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {Γ : IPLCtx Atom} {φ : IPLFormula Atom}
    (d : NJBaseDerivation B Γ φ) : Prop :=
  ¬ d.HasDetour

/-- One-step Prawitz detour reduction `⇝` on `NJ ∪ B`-derivations. -/
public inductive BaseDetourRed {Atom : Type u} [DecidableEq Atom] {B : AtomicBase Atom} :
    ∀ {Γ : IPLCtx Atom} {φ : IPLFormula Atom},
      NJBaseDerivation B Γ φ → NJBaseDerivation B Γ φ → Prop
  /-- Conjunction left detour reduction. -/
  | andE₁_andI {Γ A B'} (d₁ : NJBaseDerivation B Γ A) (d₂ : NJBaseDerivation B Γ B') :
      BaseDetourRed (.andE₁ (.andI d₁ d₂)) d₁
  /-- Conjunction right detour reduction. -/
  | andE₂_andI {Γ A B'} (d₁ : NJBaseDerivation B Γ A) (d₂ : NJBaseDerivation B Γ B') :
      BaseDetourRed (.andE₂ (.andI d₁ d₂)) d₂
  /-- Disjunction left detour reduction. -/
  | orE_orI₁ {Γ A B' C} (d₁ : NJBaseDerivation B Γ A)
      (e₁ : NJBaseDerivation B (insert A Γ) C) (e₂ : NJBaseDerivation B (insert B' Γ) C) :
      BaseDetourRed (.orE (.orI₁ d₁) e₁ e₂) (NJBaseDerivation.substSingle d₁ e₁)
  /-- Disjunction right detour reduction. -/
  | orE_orI₂ {Γ A B' C} (d₂ : NJBaseDerivation B Γ B')
      (e₁ : NJBaseDerivation B (insert A Γ) C) (e₂ : NJBaseDerivation B (insert B' Γ) C) :
      BaseDetourRed (.orE (.orI₂ d₂) e₁ e₂) (NJBaseDerivation.substSingle d₂ e₂)
  /-- Implication detour reduction. -/
  | impE_impI {Γ A B'} (d₁ : NJBaseDerivation B Γ A)
      (d₂ : NJBaseDerivation B (insert A Γ) B') :
      BaseDetourRed (.impE (.impI Γ d₂) d₁) (NJBaseDerivation.substSingle d₁ d₂)
  /-- Congruence under `baseRule`. -/
  | cong_baseRule {Γ} {r : AtomicRule Atom} (hr : r ∈ B)
      (args args' : ∀ i : Fin r.premises.length, NJBaseDerivation B Γ (.atom (r.premises.get i)))
      (j : Fin r.premises.length) (hstep : BaseDetourRed (args j) (args' j))
      (heq : ∀ i, i ≠ j → args i = args' i) :
      BaseDetourRed (.baseRule hr args) (.baseRule hr args')
  /-- Congruence under `efq`. -/
  | cong_efq {Γ C} {d d' : NJBaseDerivation B Γ .falsum} :
      BaseDetourRed d d' → BaseDetourRed (.efq C d) (.efq C d')
  /-- Congruence under `andI` (left). -/
  | cong_andI_left {Γ A B'} {d₁ d₁' : NJBaseDerivation B Γ A} (d₂ : NJBaseDerivation B Γ B') :
      BaseDetourRed d₁ d₁' → BaseDetourRed (.andI d₁ d₂) (.andI d₁' d₂)
  /-- Congruence under `andI` (right). -/
  | cong_andI_right {Γ A B'} (d₁ : NJBaseDerivation B Γ A) {d₂ d₂' : NJBaseDerivation B Γ B'} :
      BaseDetourRed d₂ d₂' → BaseDetourRed (.andI d₁ d₂) (.andI d₁ d₂')
  /-- Congruence under `andE₁`. -/
  | cong_andE₁ {Γ A B'} {d d' : NJBaseDerivation B Γ (.and A B')} :
      BaseDetourRed d d' → BaseDetourRed (.andE₁ d) (.andE₁ d')
  /-- Congruence under `andE₂`. -/
  | cong_andE₂ {Γ A B'} {d d' : NJBaseDerivation B Γ (.and A B')} :
      BaseDetourRed d d' → BaseDetourRed (.andE₂ d) (.andE₂ d')
  /-- Congruence under `orI₁`. -/
  | cong_orI₁ {Γ A B'} {d d' : NJBaseDerivation B Γ A} :
      BaseDetourRed d d' → BaseDetourRed (.orI₁ (B' := B') d) (.orI₁ d')
  /-- Congruence under `orI₂`. -/
  | cong_orI₂ {Γ A B'} {d d' : NJBaseDerivation B Γ B'} :
      BaseDetourRed d d' → BaseDetourRed (.orI₂ (A := A) d) (.orI₂ d')
  /-- Congruence under `orE` (major premise). -/
  | cong_orE_major {Γ A B' C} {d₀ d₀' : NJBaseDerivation B Γ (.or A B')}
      (d₁ : NJBaseDerivation B (insert A Γ) C) (d₂ : NJBaseDerivation B (insert B' Γ) C) :
      BaseDetourRed d₀ d₀' → BaseDetourRed (.orE d₀ d₁ d₂) (.orE d₀' d₁ d₂)
  /-- Congruence under `orE` (first minor premise). -/
  | cong_orE_left {Γ A B' C} (d₀ : NJBaseDerivation B Γ (.or A B'))
      {d₁ d₁' : NJBaseDerivation B (insert A Γ) C} (d₂ : NJBaseDerivation B (insert B' Γ) C) :
      BaseDetourRed d₁ d₁' → BaseDetourRed (.orE d₀ d₁ d₂) (.orE d₀ d₁' d₂)
  /-- Congruence under `orE` (second minor premise). -/
  | cong_orE_right {Γ A B' C} (d₀ : NJBaseDerivation B Γ (.or A B'))
      (d₁ : NJBaseDerivation B (insert A Γ) C) {d₂ d₂' : NJBaseDerivation B (insert B' Γ) C} :
      BaseDetourRed d₂ d₂' → BaseDetourRed (.orE d₀ d₁ d₂) (.orE d₀ d₁ d₂')
  /-- Congruence under `impI`. -/
  | cong_impI {Γ A B'} {d d' : NJBaseDerivation B (insert A Γ) B'} :
      BaseDetourRed d d' → BaseDetourRed (.impI Γ d) (.impI Γ d')
  /-- Congruence under `impE` (major premise). -/
  | cong_impE_left {Γ A B'} {d₁ d₁' : NJBaseDerivation B Γ (.imp A B')}
      (d₂ : NJBaseDerivation B Γ A) :
      BaseDetourRed d₁ d₁' → BaseDetourRed (.impE d₁ d₂) (.impE d₁' d₂)
  /-- Congruence under `impE` (minor premise). -/
  | cong_impE_right {Γ A B'} (d₁ : NJBaseDerivation B Γ (.imp A B'))
      {d₂ d₂' : NJBaseDerivation B Γ A} :
      BaseDetourRed d₂ d₂' → BaseDetourRed (.impE d₁ d₂) (.impE d₁ d₂')

/-- Every pure `B`-derivation (`IsClosedBase`) is canonical (contains no detours). -/
public theorem NJBaseDerivation.isCanonical_of_isClosedBase {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {Γ : IPLCtx Atom} {φ : IPLFormula Atom}
    {d : NJBaseDerivation B Γ φ} (hbase : d.IsClosedBase) : d.IsCanonical := by
  induction d with
  | baseRule _ _ ih =>
    rintro ⟨i, hi⟩
    exact ih i (hbase i) hi
  | ass _ | efq _ _ | andI _ _ | andE₁ _ | andE₂ _ | orI₁ _ | orI₂ _ | orE _ _ _ | impI _ _
    | impE _ _ =>
    exact False.elim hbase

/-- Structural classification: every closed canonical `NJ ∪ B`-derivation ends in a base rule or
an introduction rule (`baseRule`, `andI`, `orI₁`, `orI₂`, or `impI`). -/
public def NJBaseDerivation.EndsWithBaseOrIntro {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {Γ : IPLCtx Atom} {φ : IPLFormula Atom} :
    NJBaseDerivation B Γ φ → Prop
  | .baseRule _ _ => True
  | .andI _ _ => True
  | .orI₁ _ => True
  | .orI₂ _ => True
  | .impI _ _ => True
  | _ => False

/-- Every closed canonical `NJ ∪ B`-derivation satisfies `EndsWithBaseOrIntro`. -/
public theorem njBase_closed_canonical_cases {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {φ : IPLFormula Atom} (d : NJBaseDerivation B ∅ φ)
    (hcan : d.IsCanonical) : d.EndsWithBaseOrIntro := by
  have haux : ∀ {Γ : IPLCtx Atom} {ψ : IPLFormula Atom} (e : NJBaseDerivation B Γ ψ),
      Γ = ∅ → e.IsCanonical → e.EndsWithBaseOrIntro := by
    intro Γ ψ e
    induction e with
    | ass hmem =>
      intro hΓ _
      subst hΓ
      exact False.elim (Finset.notMem_empty _ hmem)
    | baseRule _ _ | andI _ _ | orI₁ _ | orI₂ _ | impI _ _ =>
      intro _ _
      trivial
    | efq _ e' ih =>
      intro hΓ hcan'
      have hbi := ih hΓ hcan'
      cases e' with
      | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hbi
    | andE₁ e' ih =>
      intro hΓ hcan'
      have hbi := ih hΓ (fun hd ↦ hcan' (Or.inr hd))
      cases e' with
      | andI _ _ => exact False.elim (hcan' (Or.inl trivial))
      | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hbi
    | andE₂ e' ih =>
      intro hΓ hcan'
      have hbi := ih hΓ (fun hd ↦ hcan' (Or.inr hd))
      cases e' with
      | andI _ _ => exact False.elim (hcan' (Or.inl trivial))
      | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hbi
    | orE e₀ _ _ ih₀ _ _ =>
      intro hΓ hcan'
      have hbi := ih₀ hΓ (fun hd ↦ hcan' (Or.inr (Or.inl hd)))
      cases e₀ with
      | orI₁ _ | orI₂ _ => exact False.elim (hcan' (Or.inl trivial))
      | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hbi
    | impE e₁ _ ih₁ _ =>
      intro hΓ hcan'
      have hbi := ih₁ hΓ (fun hd ↦ hcan' (Or.inr (Or.inl hd)))
      cases e₁ with
      | impI _ _ => exact False.elim (hcan' (Or.inl trivial))
      | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hbi
  exact haux d rfl hcan

/-! ### Proof-Theoretic Validity for IPL (`def:ptv:ipl`, `main.tex:511-520`) -/

/-- Well-founded definition of `B`-validity for closed canonical `NJ ∪ B`-derivations
(`def:ptv:ipl`, Clauses 1–2, `main.tex:514-515`), mutually defined with `ClosedValid` (Clause 3,
`main.tex:516`) by structural recursion on the conclusion formula `φ`. -/
public def ClosedCanonicalValid {Atom : Type u} [DecidableEq Atom] :
    (φ : IPLFormula Atom) → (B : AtomicBase Atom) → NJBaseDerivation B ∅ φ → Prop
  | .atom _, _, d => d.IsClosedBase
  | .falsum, _, _ => False
  | .and A B', B, d =>
      ∃ (d₁ : NJBaseDerivation B ∅ A) (d₂ : NJBaseDerivation B ∅ B'),
        d = .andI d₁ d₂ ∧
        (∃ d₁', Relation.ReflTransGen BaseDetourRed d₁ d₁' ∧ d₁'.IsCanonical ∧
          ClosedCanonicalValid A B d₁') ∧
        (∃ d₂', Relation.ReflTransGen BaseDetourRed d₂ d₂' ∧ d₂'.IsCanonical ∧
          ClosedCanonicalValid B' B d₂')
  | .or A B', B, d =>
      (∃ d₁ : NJBaseDerivation B ∅ A, d = .orI₁ d₁ ∧
        ∃ d₁', Relation.ReflTransGen BaseDetourRed d₁ d₁' ∧ d₁'.IsCanonical ∧
          ClosedCanonicalValid A B d₁') ∨
      (∃ d₂ : NJBaseDerivation B ∅ B', d = .orI₂ d₂ ∧
        ∃ d₂', Relation.ReflTransGen BaseDetourRed d₂ d₂' ∧ d₂'.IsCanonical ∧
          ClosedCanonicalValid B' B d₂')
  | .imp A B', B, d =>
      ∃ d₁ : NJBaseDerivation B (insert A ∅) B',
        d = .impI ∅ d₁ ∧
        ∀ (C : AtomicBase Atom) (hBC : B ⊆ C) (e : NJBaseDerivation C ∅ A),
          (∃ e', Relation.ReflTransGen BaseDetourRed e e' ∧ e'.IsCanonical ∧
            ClosedCanonicalValid A C e') →
          ∃ r', Relation.ReflTransGen BaseDetourRed
              (NJBaseDerivation.substSingle e (d₁.weakenBase hBC)) r' ∧
            r'.IsCanonical ∧ ClosedCanonicalValid B' C r'

/-- `B`-validity for closed `NJ ∪ B`-derivations (`def:ptv:ipl`, Clauses 1–3, `main.tex:514-516`):
`d` reduces via `⇝*` to a canonical derivation satisfying `ClosedCanonicalValid`. -/
public def ClosedValid {Atom : Type u} [DecidableEq Atom]
    (B : AtomicBase Atom) (φ : IPLFormula Atom) (d : NJBaseDerivation B ∅ φ) : Prop :=
  ∃ d', Relation.ReflTransGen BaseDetourRed d d' ∧ d'.IsCanonical ∧ ClosedCanonicalValid φ B d'

/-- `B`-validity for arbitrary (closed or open) `NJ ∪ B`-derivations (`def:ptv:ipl`,
`main.tex:511-520`): closed derivations satisfy Clauses 1–3 (`ClosedValid`); open derivations
satisfy Clause 4 (every extension in every `C ⊇ B` by closed `C`-valid arguments for the open
assumptions is `C`-valid). -/
public def BaseValid {Atom : Type u} [DecidableEq Atom]
    (B : AtomicBase Atom) {Γ : IPLCtx Atom} {φ : IPLFormula Atom}
    (d : NJBaseDerivation B Γ φ) : Prop :=
  if hΓ : Γ = ∅ then
    ClosedValid B φ (hΓ ▸ d)
  else
    ∀ (C : AtomicBase Atom) (hBC : B ⊆ C) (σ : ∀ ψ ∈ Γ, NJBaseDerivation C ∅ ψ),
      (∀ ψ (hψ : ψ ∈ Γ), ClosedValid C ψ (σ ψ hψ)) →
      ClosedValid C φ ((d.weakenBase hBC).substEnv σ)

/-- Proof-theoretic validity of an `NJ`-derivation: `d` is valid iff it is `B`-valid for every
atomic base `B` (`def:ptv:ipl`, `main.tex:519`). -/
public def IPLValid {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} (d : NJBaseDerivation ∅ Γ φ) : Prop :=
  ∀ B : AtomicBase Atom, BaseValid B (d.weakenBase (Finset.empty_subset B))

/-- Clause 1 of `def:ptv:ipl`: every closed `B`-derivation is `B`-valid. -/
public theorem baseValid_of_closed_base {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {p : Atom} (d : BaseDerivation B p) (h : d.IsClosed) :
    BaseValid B (d.toNJBase h) := by
  simp only [BaseValid, ↓reduceDIte]
  exact ⟨d.toNJBase h, .refl,
    NJBaseDerivation.isCanonical_of_isClosedBase (d.toNJBase_isClosedBase h),
    d.toNJBase_isClosedBase h⟩

/-- Clause 3 of `def:ptv:ipl`: if a closed `NJ ∪ B`-derivation reduces via `⇝*` to a `B`-valid
closed derivation, then it is `B`-valid. -/
public theorem closedValid_of_detourRed {Atom : Type u} [DecidableEq Atom]
    {B : AtomicBase Atom} {φ : IPLFormula Atom} {d d' : NJBaseDerivation B ∅ φ}
    (hred : Relation.ReflTransGen BaseDetourRed d d') (hv : ClosedValid B φ d') :
    ClosedValid B φ d := by
  rcases hv with ⟨d'', hred', hcan, hccv⟩
  exact ⟨d'', hred.trans hred', hcan, hccv⟩

/-- Non-degenerate witness of `IPLValid`: for every formula `φ`, the canonical closed proof
`impI ∅ (ass φ)` of `φ → φ` is `IPLValid` across all atomic bases. -/
public theorem iplValid_imp_self {Atom : Type u} [DecidableEq Atom] (φ : IPLFormula Atom) :
    IPLValid (NJBaseDerivation.impI (B := (∅ : AtomicBase Atom)) (A := φ) ∅
      (.ass (Finset.mem_insert_self ..))) := by
  intro B
  simp only [BaseValid, ↓reduceDIte, ClosedValid]
  refine ⟨.impI ∅ (.ass (Finset.mem_insert_self ..)), .refl, fun h ↦ h,
    .ass (Finset.mem_insert_self ..), rfl, ?_⟩
  intro C _ e he
  simpa [NJBaseDerivation.weakenBase, NJBaseDerivation.substSingle,
    NJBaseDerivation.substAt] using he

/-- Formalization of the "Tammy is a vixen" atomic base example (`main.tex:489-499`):
given atomic axioms for `fox` and `female` together with the rule `fox, female ⊢ vixen`, the
resulting closed base derivation of `vixen` is `B`-valid. -/
public theorem baseValid_vixen_example :
    let rFox : AtomicRule String := ⟨[], "Tammy is a fox"⟩
    let rFemale : AtomicRule String := ⟨[], "Tammy is female"⟩
    let rVixen : AtomicRule String := ⟨["Tammy is a fox", "Tammy is female"], "Tammy is a vixen"⟩
    let B : AtomicBase String := {rFox, rFemale, rVixen}
    ∃ d : BaseDerivation B "Tammy is a vixen", ∃ h : d.IsClosed, BaseValid B (d.toNJBase h) := by
  dsimp only
  let rFox : AtomicRule String := ⟨[], "Tammy is a fox"⟩
  let rFemale : AtomicRule String := ⟨[], "Tammy is female"⟩
  let rVixen : AtomicRule String := ⟨["Tammy is a fox", "Tammy is female"], "Tammy is a vixen"⟩
  let B : AtomicBase String := {rFox, rFemale, rVixen}
  let dFox : BaseDerivation B "Tammy is a fox" :=
    .rule (r := rFox) (by simp [B]) (fun i ↦ Fin.elim0 i)
  let dFemale : BaseDerivation B "Tammy is female" :=
    .rule (r := rFemale) (by simp [B]) (fun i ↦ Fin.elim0 i)
  let dVixen : BaseDerivation B "Tammy is a vixen" :=
    .rule (r := rVixen) (by simp [B]) (fun i ↦ match i with
      | ⟨0, _⟩ => dFox
      | ⟨1, _⟩ => dFemale)
  have hClosed : dVixen.IsClosed := by
    intro ⟨i, hi⟩
    match i with
    | 0 => intro j; exact Fin.elim0 j
    | 1 => intro j; exact Fin.elim0 j
  exact ⟨dVixen, hClosed, baseValid_of_closed_base dVixen hClosed⟩

/-! ### Example `ex:naturalPtS` (`main.tex:716-725`): Natural Deduction LAS -/

/-- Bundled `NJ`-derivation carrier for the natural deduction argument space (`ex:naturalPtS`). -/
public abbrev NJArg (Atom : Type u) [DecidableEq Atom] :=
  Σ (Γ : IPLCtx Atom) (φ : IPLFormula Atom), NJDerivation Γ φ

/-- The natural deduction argument space `𝔑` from Example `ex:naturalPtS` (`main.tex:716-725`),
taking `NJ`-derivations as arguments, canonical (detour-free) `NJ`-derivations as canonical
proofs, and single-step Prawitz detour reductions as justification operators. -/
public def njArgumentSpace (Atom : Type u) [DecidableEq Atom] : ArgumentSpace (NJArg Atom) where
  canonicalProofs := { a | njIsCanonical a.2.2 }
  justifications :=
    { j | ∀ a a', a' ∈ j a →
      ∃ d' : NJDerivation a.1 a.2.1,
        (⟨a.1, a.2.1, d'⟩ : NJArg Atom) = a' ∧ DetourRed a.2.2 d' }
  closures := ∅

/-- The natural deduction logical argument space `⟨𝔑, e⟩` assigning each `NJ`-derivation its
sequent `Γ ▷ φ` (`main.tex:759`, `ex:naturalPtS`). -/
public def njLAS (Atom : Type u) [DecidableEq Atom] :
    LogicalArgumentSpace (NJArg Atom) (IPLSequent Atom) where
  space := njArgumentSpace Atom
  ergo a := (a.1, a.2.1)

/-- The consequence relation induced by `njLAS` coincides with IPL (`G3ipProvable`):
Gentzen's `NJ`/`LJ` characterizes the natural deduction LAS (`prop:normal`, `ex:naturalPtS`). -/
public theorem njLAS_consequence_iff_g3ip {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} :
    (njLAS Atom).consequence (Γ, φ) ↔ G3ipProvable Γ φ := by
  rw [lasConsequence_iff]
  constructor
  · rintro ⟨⟨Γ', φ', d⟩, _, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact nj_to_g3ip d
  · intro h
    rcases proposition_normal.mpr h with ⟨d, hcan⟩
    exact ⟨⟨Γ, φ, d⟩, .canonical hcan, rfl⟩

end Papers.arxiv_2301_02302
