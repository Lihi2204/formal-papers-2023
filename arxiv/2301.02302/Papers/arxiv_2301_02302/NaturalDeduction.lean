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

public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Cslib.Foundations.Relation.Defs
public import Papers.arxiv_2301_02302.IPLSequent
import Mathlib.Data.Finset.Insert

/-!
# Natural Deduction (`NJ`), Detours, and Prawitz Normalization

Formalization of Section 3.1 (`sec:ptv-IPL:IPL`, `main.tex:320-474`) of
Alexander V. Gheorghiu and David J. Pym, *"Proof-theoretic Semantics and Tactical Proof"*
(`arXiv:2301.02302`).

Directly reuses `Cslib.Logic.PL.NaturalDeduction.Derivation`, `Ctx`, `Sequent`, and `IPL`, as
well as `Relation.Normal` from `Cslib.Foundations.Relation.Defs`.

## Main definitions

- `IPLCtx`, `IPLSequent`, `NJDerivation`: direct aliases of `Cslib.Logic.PL.NaturalDeduction`
  carriers (`main.tex:336-395`).
- `NDArgument`: rooted trees of formulas with discharged/undischarged leaves (`main.tex:342-346`).
- `njEndsWithIntro`, `njHasRootDetour`, `njHasDetour`, `njIsCanonical`: detours and canonical
  derivations (`main.tex:406-425`).
- `njSubstAt`, `njSubstSingle`: single-assumption substitution preserving detour-freeness when
  substituting neutral derivations.
- `DetourRed`: Prawitz's one-step detour reduction relation `⇝` (`main.tex:427-445`).

## Main results

- `normal_detourRed_iff_njIsCanonical`: normal forms of `DetourRed` are precisely canonical
  `NJ`-derivations (`main.tex:445`).
- `proposition_nj` and `proposition_nj_lj`: Gentzen's equivalence between `NJ`-derivability and
  `LJ`-provability (`prop:nj`, `main.tex:399-402`).
- `proposition_normal` and `proposition_normal_lj`: Prawitz's normalization proposition stating
  that canonical `NJ`-derivations characterize IPL (`prop:normal`, `main.tex:447-449`).
- `corollary_intro_counterexample_atom` and `corollary_intro_counterexample_complex`:
  counterexamples showing that Corollary `cor:intro` (`main.tex:464-466`) fails as literally stated
  for open contexts `Γ` (both for atomic conclusions and for complex disjunctions).
- `nj_closed_canonical_endsWithIntro` and `corollary_intro_closed_repair`: sharp repair of
  Corollary `cor:intro` for closed derivations (`Γ = ∅`).
-/

public section

namespace Papers.arxiv_2301_02302

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

universe u

/-- Finite sets of IPL formulas as natural deduction contexts, reusing
`Cslib.Logic.PL.NaturalDeduction.Ctx`. -/
public abbrev IPLCtx (Atom : Type u) := Cslib.Logic.PL.NaturalDeduction.Ctx Atom

/-- IPL sequents `Γ ▷ φ`, reusing `Cslib.Logic.PL.NaturalDeduction.Sequent`
(`main.tex:336-338`). -/
public abbrev IPLSequent (Atom : Type u) :=
  Cslib.Logic.PL.NaturalDeduction.Sequent (Atom := Atom)

/-- Natural deduction derivations in Gentzen's `NJ`, reusing
`Cslib.Logic.PL.NaturalDeduction.Derivation (IPL Atom)` (`main.tex:358-395`). -/
public abbrev NJDerivation {Atom : Type u} [DecidableEq Atom]
    (Γ : IPLCtx Atom) (φ : IPLFormula Atom) :=
  Cslib.Logic.PL.NaturalDeduction.Derivation (IPL Atom) Γ φ

/-! ### Natural Deduction Arguments (`main.tex:342-346`) -/

/-- A natural deduction argument is a rooted tree of formulas in which some leaves are marked as
discharged (`main.tex:342-346`). -/
public inductive NDArgument (Atom : Type u) : Type u
  /-- An assumption leaf labeled by `formula`, marked `discharged = true` iff discharged. -/
  | leaf (formula : IPLFormula Atom) (discharged : Bool)
  /-- An inference step concluding `formula` from immediate sub-arguments `children`. -/
  | node (formula : IPLFormula Atom) (children : List (NDArgument Atom))

/-- The conclusion (root formula) of a natural deduction argument. -/
public def NDArgument.conclusion {Atom : Type u} : NDArgument Atom → IPLFormula Atom
  | .leaf φ _ => φ
  | .node φ _ => φ

/-- The finite set of undischarged assumptions of a natural deduction argument. -/
public def NDArgument.openAssumptions {Atom : Type u} [DecidableEq Atom] :
    NDArgument Atom → IPLCtx Atom
  | .leaf φ false => {φ}
  | .leaf _ true => ∅
  | .node _ cs => cs.foldr (fun c acc ↦ c.openAssumptions ∪ acc) ∅

/-- An argument is open iff it has at least one undischarged assumption (`main.tex:345`). -/
public def NDArgument.IsOpen {Atom : Type u} [DecidableEq Atom] (a : NDArgument Atom) : Prop :=
  a.openAssumptions.Nonempty

/-- An argument is closed iff it has no undischarged assumptions (`main.tex:345`). -/
public def NDArgument.IsClosed {Atom : Type u} [DecidableEq Atom] (a : NDArgument Atom) : Prop :=
  a.openAssumptions = ∅

/-- Mark every leaf with formula `ψ` as discharged in an argument. -/
public def NDArgument.discharge {Atom : Type u} [DecidableEq Atom] (ψ : IPLFormula Atom) :
    NDArgument Atom → NDArgument Atom
  | .leaf φ b => .leaf φ (b || decide (φ = ψ))
  | .node φ cs => .node φ (cs.map (discharge ψ))

/-- Translate an `NJDerivation` into a rooted `NDArgument` tree. -/
public def njToNDArgument {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} : NJDerivation Γ φ → NDArgument Atom
  | .ax h => False.elim h
  | .ass _ => .leaf φ false
  | .efq _ d => .node φ [njToNDArgument d]
  | .andI d₁ d₂ => .node φ [njToNDArgument d₁, njToNDArgument d₂]
  | .andE₁ d => .node φ [njToNDArgument d]
  | .andE₂ d => .node φ [njToNDArgument d]
  | .orI₁ d => .node φ [njToNDArgument d]
  | .orI₂ d => .node φ [njToNDArgument d]
  | .orE (A := A) (B := B) d₀ d₁ d₂ =>
      .node φ [njToNDArgument d₀, (njToNDArgument d₁).discharge A,
        (njToNDArgument d₂).discharge B]
  | .impI (A := A) _ d => .node φ [(njToNDArgument d).discharge A]
  | .impE d₁ d₂ => .node φ [njToNDArgument d₁, njToNDArgument d₂]

/-- The conclusion of `njToNDArgument d` is the derived formula `φ`. -/
@[simp]
public theorem njToNDArgument_conclusion {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} (d : NJDerivation Γ φ) :
    (njToNDArgument d).conclusion = φ := by
  cases d with
  | ax h => exact False.elim h
  | _ => rfl

/-! ### Introduction Rules, Detours, Substitution, and Prawitz Reduction -/

/-- Predicate asserting that an `NJ`-derivation concludes with an introduction rule
(`andI`, `orI₁`, `orI₂`, or `impI`) (`main.tex:406, 465`). -/
public def njEndsWithIntro {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} : NJDerivation Γ φ → Prop
  | .andI _ _ => True
  | .orI₁ _ => True
  | .orI₂ _ => True
  | .impI _ _ => True
  | _ => False

/-- Predicate asserting that an `NJ`-derivation has a detour at its root, i.e., an introduction
rule immediately followed as major premise by the matching elimination rule (`main.tex:408-410`). -/
public def njHasRootDetour {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} : NJDerivation Γ φ → Prop
  | .andE₁ (.andI _ _) => True
  | .andE₂ (.andI _ _) => True
  | .orE (.orI₁ _) _ _ => True
  | .orE (.orI₂ _) _ _ => True
  | .impE (.impI _ _) _ => True
  | _ => False

/-- Predicate asserting that an `NJ`-derivation contains a detour anywhere (`main.tex:408-410`). -/
public def njHasDetour {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} : NJDerivation Γ φ → Prop
  | .ax _ => False
  | .ass _ => False
  | .efq _ d => njHasDetour d
  | .andI d₁ d₂ => njHasDetour d₁ ∨ njHasDetour d₂
  | d@(.andE₁ d₁) => njHasRootDetour d ∨ njHasDetour d₁
  | d@(.andE₂ d₁) => njHasRootDetour d ∨ njHasDetour d₁
  | .orI₁ d => njHasDetour d
  | .orI₂ d => njHasDetour d
  | d@(.orE d₀ d₁ d₂) => njHasRootDetour d ∨ njHasDetour d₀ ∨ njHasDetour d₁ ∨ njHasDetour d₂
  | .impI _ d => njHasDetour d
  | d@(.impE d₁ d₂) => njHasRootDetour d ∨ njHasDetour d₁ ∨ njHasDetour d₂

/-- A derivation is canonical iff it contains no detours (`main.tex:423-425`). -/
public def njIsCanonical {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} (d : NJDerivation Γ φ) : Prop :=
  ¬ njHasDetour d

/-- Characterization of `njIsCanonical`. -/
public theorem njIsCanonical_iff {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} {d : NJDerivation Γ φ} :
    njIsCanonical d ↔ ¬ njHasDetour d := Iff.rfl

/-- Helper lifting `Γ ⊆ insert A Δ` across inserting a bound assumption `C`. -/
private theorem insert_subset_insert_insert {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : IPLCtx Atom} {A C : IPLFormula Atom} (hΓ : Γ ⊆ insert A Δ) :
    insert C Γ ⊆ insert A (insert C Δ) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  · rcases Finset.mem_insert.mp (hΓ hx') with rfl | hx''
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx'')

/-- Substitute a derivation `dA : NJDerivation Δ A` for assumption `A` inside `dB` whenever
`Γ ⊆ insert A Δ`. -/
public def njSubstAt {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : IPLCtx Atom} {A B : IPLFormula Atom}
    (hΓ : Γ ⊆ insert A Δ) (dA : NJDerivation Δ A) :
    NJDerivation Γ B → NJDerivation Δ B
  | .ax h => False.elim h
  | .ass (A := B') hmem =>
    if hEq : B' = A then hEq ▸ dA
    else .ass ((Finset.mem_insert.mp (hΓ hmem)).resolve_left hEq)
  | .efq C d => .efq C (njSubstAt hΓ dA d)
  | .andI d₁ d₂ => .andI (njSubstAt hΓ dA d₁) (njSubstAt hΓ dA d₂)
  | .andE₁ d => .andE₁ (njSubstAt hΓ dA d)
  | .andE₂ d => .andE₂ (njSubstAt hΓ dA d)
  | .orI₁ d => .orI₁ (njSubstAt hΓ dA d)
  | .orI₂ d => .orI₂ (njSubstAt hΓ dA d)
  | .orE (A := C) (B := D) d₀ d₁ d₂ =>
    .orE (njSubstAt hΓ dA d₀)
      (njSubstAt (insert_subset_insert_insert hΓ) (dA.weakenCtx (Finset.subset_insert C Δ)) d₁)
      (njSubstAt (insert_subset_insert_insert hΓ) (dA.weakenCtx (Finset.subset_insert D Δ)) d₂)
  | .impI (A := C) _ d =>
    .impI Δ (njSubstAt (insert_subset_insert_insert hΓ)
      (dA.weakenCtx (Finset.subset_insert C Δ)) d)
  | .impE d₁ d₂ => .impE (njSubstAt hΓ dA d₁) (njSubstAt hΓ dA d₂)

/-- Substitute `dA : NJDerivation Γ A` for `A` in `dB : NJDerivation (insert A Γ) B`. -/
public def njSubstSingle {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {A B : IPLFormula Atom}
    (dA : NJDerivation Γ A) (dB : NJDerivation (insert A Γ) B) : NJDerivation Γ B :=
  njSubstAt Finset.Subset.rfl dA dB

/-- Context weakening preserves `njEndsWithIntro`. -/
public theorem njWeakenCtx_endsWithIntro {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : IPLCtx Atom} {φ : IPLFormula Atom} (hsub : Γ ⊆ Δ) (d : NJDerivation Γ φ) :
    njEndsWithIntro (d.weakenCtx hsub) ↔ njEndsWithIntro d := by
  cases d <;> rfl

/-- Context weakening preserves `njHasRootDetour`. -/
private theorem njWeakenCtx_hasRootDetour {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : IPLCtx Atom} {φ : IPLFormula Atom} (hsub : Γ ⊆ Δ) (d : NJDerivation Γ φ) :
    njHasRootDetour (d.weakenCtx hsub) ↔ njHasRootDetour d := by
  cases d with
  | andE₁ d₁ => cases d₁ <;> rfl
  | andE₂ d₁ => cases d₁ <;> rfl
  | orE d₀ d₁ d₂ => cases d₀ <;> rfl
  | impE d₁ d₂ => cases d₁ <;> rfl
  | _ => rfl

/-- Context weakening preserves `njHasDetour`. -/
public theorem njWeakenCtx_hasDetour {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : IPLCtx Atom} {φ : IPLFormula Atom} (hsub : Γ ⊆ Δ) (d : NJDerivation Γ φ) :
    njHasDetour (d.weakenCtx hsub) ↔ njHasDetour d := by
  induction d generalizing Δ with
  | ax h => exact False.elim h
  | ass _ => rfl
  | efq _ d ih => exact ih hsub
  | andI d₁ d₂ ih₁ ih₂ => exact or_congr (ih₁ hsub) (ih₂ hsub)
  | andE₁ d₁ ih =>
    exact or_congr (njWeakenCtx_hasRootDetour hsub (.andE₁ d₁)) (ih hsub)
  | andE₂ d₁ ih =>
    exact or_congr (njWeakenCtx_hasRootDetour hsub (.andE₂ d₁)) (ih hsub)
  | orI₁ d ih => exact ih hsub
  | orI₂ d ih => exact ih hsub
  | orE d₀ d₁ d₂ ih₀ ih₁ ih₂ =>
    exact or_congr (njWeakenCtx_hasRootDetour hsub (.orE d₀ d₁ d₂))
      (or_congr (ih₀ hsub)
        (or_congr (ih₁ (Finset.insert_subset_insert _ hsub))
          (ih₂ (Finset.insert_subset_insert _ hsub))))
  | impI _ d ih => exact ih (Finset.insert_subset_insert _ hsub)
  | impE d₁ d₂ ih₁ ih₂ =>
    exact or_congr (njWeakenCtx_hasRootDetour hsub (.impE d₁ d₂))
      (or_congr (ih₁ hsub) (ih₂ hsub))

/-- Context weakening preserves canonical (detour-free) derivations. -/
public theorem njWeakenCtx_isCanonical {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : IPLCtx Atom} {φ : IPLFormula Atom} {hsub : Γ ⊆ Δ} {d : NJDerivation Γ φ}
    (hcan : njIsCanonical d) : njIsCanonical (d.weakenCtx hsub) :=
  fun h ↦ hcan ((njWeakenCtx_hasDetour hsub d).mp h)

/-- Helper: substituting a non-introduction (neutral) derivation never creates an introduction
rule at the root unless `d` itself already ended in an introduction rule. -/
private theorem njSubstAt_endsWithIntro {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : IPLCtx Atom} {A B : IPLFormula Atom}
    (hΓ : Γ ⊆ insert A Δ) {dA : NJDerivation Δ A} (hneut : ¬ njEndsWithIntro dA)
    (d : NJDerivation Γ B) :
    njEndsWithIntro (njSubstAt hΓ dA d) → njEndsWithIntro d := by
  cases d with
  | ax h => exact False.elim h
  | ass hmem =>
    dsimp only [njSubstAt]
    split_ifs with hEq
    · subst hEq
      exact fun h ↦ absurd h hneut
    · exact fun h ↦ h
  | andI _ _ | orI₁ _ | orI₂ _ | impI _ _ => exact fun _ ↦ trivial
  | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact fun h ↦ h

/-- Substituting a neutral canonical derivation preserves detour-freeness (`njIsCanonical`). -/
public theorem njSubstAt_isCanonical {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : IPLCtx Atom} {A B : IPLFormula Atom}
    (hΓ : Γ ⊆ insert A Δ) {dA : NJDerivation Δ A}
    (hcanA : njIsCanonical dA) (hneutA : ¬ njEndsWithIntro dA)
    {dB : NJDerivation Γ B} (hcanB : njIsCanonical dB) :
    njIsCanonical (njSubstAt hΓ dA dB) := by
  induction dB generalizing Δ with
  | ax h => exact False.elim h
  | ass hmem =>
    dsimp only [njSubstAt]
    split_ifs with hEq
    · subst hEq
      exact hcanA
    · exact fun h ↦ h
  | efq _ d ih =>
    exact ih hΓ hcanA hneutA hcanB
  | andI d₁ d₂ ih₁ ih₂ =>
    intro h
    rcases h with h₁ | h₂
    · exact ih₁ hΓ hcanA hneutA (fun hd ↦ hcanB (Or.inl hd)) h₁
    · exact ih₂ hΓ hcanA hneutA (fun hd ↦ hcanB (Or.inr hd)) h₂
  | andE₁ d ih =>
    intro h
    rcases h with hroot | hsub
    · cases hsubd : njSubstAt hΓ dA d with
      | andI _ _ =>
        have hintro : njEndsWithIntro d :=
          njSubstAt_endsWithIntro hΓ hneutA d (by rw [hsubd]; trivial)
        cases d with
        | andI _ _ => exact hcanB (Or.inl trivial)
        | _ => exact hintro
      | _ =>
        rw [hsubd] at hroot
        exact hroot
    · exact ih hΓ hcanA hneutA (fun hd ↦ hcanB (Or.inr hd)) hsub
  | andE₂ d ih =>
    intro h
    rcases h with hroot | hsub
    · cases hsubd : njSubstAt hΓ dA d with
      | andI _ _ =>
        have hintro : njEndsWithIntro d :=
          njSubstAt_endsWithIntro hΓ hneutA d (by rw [hsubd]; trivial)
        cases d with
        | andI _ _ => exact hcanB (Or.inl trivial)
        | _ => exact hintro
      | _ =>
        rw [hsubd] at hroot
        exact hroot
    · exact ih hΓ hcanA hneutA (fun hd ↦ hcanB (Or.inr hd)) hsub
  | orI₁ d ih =>
    exact ih hΓ hcanA hneutA hcanB
  | orI₂ d ih =>
    exact ih hΓ hcanA hneutA hcanB
  | @orE _ C D _ d₀ d₁ d₂ ih₀ ih₁ ih₂ =>
    intro h
    rcases h with hroot | h₀ | h₁ | h₂
    · cases hsubd : njSubstAt hΓ dA d₀ with
      | orI₁ _ =>
        have hintro : njEndsWithIntro d₀ :=
          njSubstAt_endsWithIntro hΓ hneutA d₀ (by rw [hsubd]; trivial)
        cases d₀ with
        | orI₁ _ | orI₂ _ => exact hcanB (Or.inl trivial)
        | _ => exact hintro
      | orI₂ _ =>
        have hintro : njEndsWithIntro d₀ :=
          njSubstAt_endsWithIntro hΓ hneutA d₀ (by rw [hsubd]; trivial)
        cases d₀ with
        | orI₁ _ | orI₂ _ => exact hcanB (Or.inl trivial)
        | _ => exact hintro
      | _ =>
        rw [hsubd] at hroot
        exact hroot
    · exact ih₀ hΓ hcanA hneutA (fun hd ↦ hcanB (Or.inr (Or.inl hd))) h₀
    · exact ih₁ (insert_subset_insert_insert hΓ)
        (njWeakenCtx_isCanonical hcanA)
        (fun hw ↦ hneutA ((njWeakenCtx_endsWithIntro _ dA).mp hw))
        (fun hd ↦ hcanB (Or.inr (Or.inr (Or.inl hd)))) h₁
    · exact ih₂ (insert_subset_insert_insert hΓ)
        (njWeakenCtx_isCanonical hcanA)
        (fun hw ↦ hneutA ((njWeakenCtx_endsWithIntro _ dA).mp hw))
        (fun hd ↦ hcanB (Or.inr (Or.inr (Or.inr hd)))) h₂
  | @impI C _ _ d ih =>
    exact ih (insert_subset_insert_insert hΓ)
      (njWeakenCtx_isCanonical hcanA)
      (fun hw ↦ hneutA ((njWeakenCtx_endsWithIntro _ dA).mp hw)) hcanB
  | impE d₁ d₂ ih₁ ih₂ =>
    intro h
    rcases h with hroot | h₁ | h₂
    · cases hsubd : njSubstAt hΓ dA d₁ with
      | impI _ _ =>
        have hintro : njEndsWithIntro d₁ :=
          njSubstAt_endsWithIntro hΓ hneutA d₁ (by rw [hsubd]; trivial)
        cases d₁ with
        | impI _ _ => exact hcanB (Or.inl trivial)
        | _ => exact hintro
      | _ =>
        rw [hsubd] at hroot
        exact hroot
    · exact ih₁ hΓ hcanA hneutA (fun hd ↦ hcanB (Or.inr (Or.inl hd))) h₁
    · exact ih₂ hΓ hcanA hneutA (fun hd ↦ hcanB (Or.inr (Or.inr hd))) h₂

/-- Prawitz's one-step detour reduction relation `⇝` on `NJ`-derivations (`main.tex:427-445`). -/
public inductive DetourRed {Atom : Type u} [DecidableEq Atom] :
    ∀ {Γ : IPLCtx Atom} {φ : IPLFormula Atom},
      NJDerivation Γ φ → NJDerivation Γ φ → Prop
  /-- Conjunction left detour reduction. -/
  | andE₁_andI {Γ A B} (d₁ : NJDerivation Γ A) (d₂ : NJDerivation Γ B) :
      DetourRed (.andE₁ (.andI d₁ d₂)) d₁
  /-- Conjunction right detour reduction. -/
  | andE₂_andI {Γ A B} (d₁ : NJDerivation Γ A) (d₂ : NJDerivation Γ B) :
      DetourRed (.andE₂ (.andI d₁ d₂)) d₂
  /-- Disjunction left detour reduction. -/
  | orE_orI₁ {Γ A B C} (d₁ : NJDerivation Γ A)
      (e₁ : NJDerivation (insert A Γ) C) (e₂ : NJDerivation (insert B Γ) C) :
      DetourRed (.orE (.orI₁ d₁) e₁ e₂) (njSubstSingle d₁ e₁)
  /-- Disjunction right detour reduction. -/
  | orE_orI₂ {Γ A B C} (d₂ : NJDerivation Γ B)
      (e₁ : NJDerivation (insert A Γ) C) (e₂ : NJDerivation (insert B Γ) C) :
      DetourRed (.orE (.orI₂ d₂) e₁ e₂) (njSubstSingle d₂ e₂)
  /-- Implication detour reduction (`main.tex:428-444`). -/
  | impE_impI {Γ A B} (d₁ : NJDerivation Γ A) (d₂ : NJDerivation (insert A Γ) B) :
      DetourRed (.impE (.impI Γ d₂) d₁) (njSubstSingle d₁ d₂)
  /-- Congruence under `efq`. -/
  | cong_efq {Γ C} {d d' : NJDerivation Γ .falsum} :
      DetourRed d d' → DetourRed (.efq C d) (.efq C d')
  /-- Congruence under `andI` (left). -/
  | cong_andI_left {Γ A B} {d₁ d₁' : NJDerivation Γ A} (d₂ : NJDerivation Γ B) :
      DetourRed d₁ d₁' → DetourRed (.andI d₁ d₂) (.andI d₁' d₂)
  /-- Congruence under `andI` (right). -/
  | cong_andI_right {Γ A B} (d₁ : NJDerivation Γ A) {d₂ d₂' : NJDerivation Γ B} :
      DetourRed d₂ d₂' → DetourRed (.andI d₁ d₂) (.andI d₁ d₂')
  /-- Congruence under `andE₁`. -/
  | cong_andE₁ {Γ A B} {d d' : NJDerivation Γ (.and A B)} :
      DetourRed d d' → DetourRed (.andE₁ d) (.andE₁ d')
  /-- Congruence under `andE₂`. -/
  | cong_andE₂ {Γ A B} {d d' : NJDerivation Γ (.and A B)} :
      DetourRed d d' → DetourRed (.andE₂ d) (.andE₂ d')
  /-- Congruence under `orI₁`. -/
  | cong_orI₁ {Γ A B} {d d' : NJDerivation Γ A} :
      DetourRed d d' → DetourRed (.orI₁ (B := B) d) (.orI₁ d')
  /-- Congruence under `orI₂`. -/
  | cong_orI₂ {Γ A B} {d d' : NJDerivation Γ B} :
      DetourRed d d' → DetourRed (.orI₂ (A := A) d) (.orI₂ d')
  /-- Congruence under `orE` (major premise). -/
  | cong_orE_major {Γ A B C} {d₀ d₀' : NJDerivation Γ (.or A B)}
      (d₁ : NJDerivation (insert A Γ) C) (d₂ : NJDerivation (insert B Γ) C) :
      DetourRed d₀ d₀' → DetourRed (.orE d₀ d₁ d₂) (.orE d₀' d₁ d₂)
  /-- Congruence under `orE` (first minor premise). -/
  | cong_orE_left {Γ A B C} (d₀ : NJDerivation Γ (.or A B))
      {d₁ d₁' : NJDerivation (insert A Γ) C} (d₂ : NJDerivation (insert B Γ) C) :
      DetourRed d₁ d₁' → DetourRed (.orE d₀ d₁ d₂) (.orE d₀ d₁' d₂)
  /-- Congruence under `orE` (second minor premise). -/
  | cong_orE_right {Γ A B C} (d₀ : NJDerivation Γ (.or A B))
      (d₁ : NJDerivation (insert A Γ) C) {d₂ d₂' : NJDerivation (insert B Γ) C} :
      DetourRed d₂ d₂' → DetourRed (.orE d₀ d₁ d₂) (.orE d₀ d₁ d₂')
  /-- Congruence under `impI`. -/
  | cong_impI {Γ A B} {d d' : NJDerivation (insert A Γ) B} :
      DetourRed d d' → DetourRed (.impI Γ d) (.impI Γ d')
  /-- Congruence under `impE` (major premise). -/
  | cong_impE_left {Γ A B} {d₁ d₁' : NJDerivation Γ (.imp A B)} (d₂ : NJDerivation Γ A) :
      DetourRed d₁ d₁' → DetourRed (.impE d₁ d₂) (.impE d₁' d₂)
  /-- Congruence under `impE` (minor premise). -/
  | cong_impE_right {Γ A B} (d₁ : NJDerivation Γ (.imp A B)) {d₂ d₂' : NJDerivation Γ A} :
      DetourRed d₂ d₂' → DetourRed (.impE d₁ d₂) (.impE d₁ d₂')

/-- The normal forms of `DetourRed` (in the sense of `Cslib`'s `Relation.Normal`) are precisely
the canonical `NJ`-derivations (`main.tex:445`). -/
public theorem normal_detourRed_iff_njIsCanonical {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} (d : NJDerivation Γ φ) :
    Relation.Normal (DetourRed (Atom := Atom) (Γ := Γ) (φ := φ)) d ↔ njIsCanonical d := by
  have hred : Relation.Reducible (DetourRed (Atom := Atom) (Γ := Γ) (φ := φ)) d ↔
      njHasDetour d := by
    constructor
    · rintro ⟨d', hstep⟩
      induction hstep with
      | andE₁_andI _ _ | andE₂_andI _ _ | orE_orI₁ _ _ _ | orE_orI₂ _ _ _ | impE_impI _ _ =>
        exact Or.inl trivial
      | cong_efq _ ih | cong_orI₁ _ ih | cong_orI₂ _ ih | cong_impI _ ih =>
        exact ih
      | cong_andI_left _ _ ih => exact Or.inl ih
      | cong_andI_right _ _ ih => exact Or.inr ih
      | cong_andE₁ _ ih | cong_andE₂ _ ih => exact Or.inr ih
      | cong_orE_major _ _ _ ih => exact Or.inr (Or.inl ih)
      | cong_orE_left _ _ _ ih => exact Or.inr (Or.inr (Or.inl ih))
      | cong_orE_right _ _ _ ih => exact Or.inr (Or.inr (Or.inr ih))
      | cong_impE_left _ _ ih => exact Or.inr (Or.inl ih)
      | cong_impE_right _ _ ih => exact Or.inr (Or.inr ih)
    · induction d with
      | ax h => exact False.elim h
      | ass _ => exact False.elim
      | efq _ d ih =>
        intro hd
        rcases ih hd with ⟨d', h'⟩
        exact ⟨.efq _ d', .cong_efq h'⟩
      | andI d₁ d₂ ih₁ ih₂ =>
        intro hd
        rcases hd with h₁ | h₂
        · rcases ih₁ h₁ with ⟨d₁', h'⟩; exact ⟨.andI d₁' d₂, .cong_andI_left d₂ h'⟩
        · rcases ih₂ h₂ with ⟨d₂', h'⟩; exact ⟨.andI d₁ d₂', .cong_andI_right d₁ h'⟩
      | andE₁ d ih =>
        intro hd
        rcases hd with hroot | hsub
        · cases d with
          | andI d₁ d₂ => exact ⟨d₁, .andE₁_andI d₁ d₂⟩
          | _ => exact False.elim hroot
        · rcases ih hsub with ⟨d', h'⟩; exact ⟨.andE₁ d', .cong_andE₁ h'⟩
      | andE₂ d ih =>
        intro hd
        rcases hd with hroot | hsub
        · cases d with
          | andI d₁ d₂ => exact ⟨d₂, .andE₂_andI d₁ d₂⟩
          | _ => exact False.elim hroot
        · rcases ih hsub with ⟨d', h'⟩; exact ⟨.andE₂ d', .cong_andE₂ h'⟩
      | orI₁ d ih =>
        intro hd
        rcases ih hd with ⟨d', h'⟩
        exact ⟨.orI₁ d', .cong_orI₁ h'⟩
      | orI₂ d ih =>
        intro hd
        rcases ih hd with ⟨d', h'⟩
        exact ⟨.orI₂ d', .cong_orI₂ h'⟩
      | orE d₀ d₁ d₂ ih₀ ih₁ ih₂ =>
        intro hd
        rcases hd with hroot | h₀ | h₁ | h₂
        · cases d₀ with
          | orI₁ a => exact ⟨_, .orE_orI₁ a d₁ d₂⟩
          | orI₂ b => exact ⟨_, .orE_orI₂ b d₁ d₂⟩
          | _ => exact False.elim hroot
        · rcases ih₀ h₀ with ⟨d₀', h'⟩; exact ⟨_, .cong_orE_major d₁ d₂ h'⟩
        · rcases ih₁ h₁ with ⟨d₁', h'⟩; exact ⟨_, .cong_orE_left d₀ d₂ h'⟩
        · rcases ih₂ h₂ with ⟨d₂', h'⟩; exact ⟨_, .cong_orE_right d₀ d₁ h'⟩
      | impI _ d ih =>
        intro hd
        rcases ih hd with ⟨d', h'⟩
        exact ⟨.impI _ d', .cong_impI h'⟩
      | impE d₁ d₂ ih₁ ih₂ =>
        intro hd
        rcases hd with hroot | h₁ | h₂
        · cases d₁ with
          | impI _ b => exact ⟨_, .impE_impI d₂ b⟩
          | _ => exact False.elim hroot
        · rcases ih₁ h₁ with ⟨d₁', h'⟩; exact ⟨_, .cong_impE_left d₂ h'⟩
        · rcases ih₂ h₂ with ⟨d₂', h'⟩; exact ⟨_, .cong_impE_right d₁ h'⟩
  exact not_congr hred

/-! ### Gentzen's Equivalence (`prop:nj`) and Prawitz Normalization (`prop:normal`) -/

/-- Translating any `NJ`-derivation into a cut-free `G3ip` proof (using `g3ip_cut`). -/
public theorem nj_to_g3ip {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} (d : NJDerivation Γ φ) : G3ipProvable Γ φ := by
  induction d with
  | ax h => exact False.elim h
  | ass hmem => exact g3ipProvable_iff.mpr ⟨0, .ax hmem⟩
  | efq _ _ ih => exact g3ip_cut ih (g3ipProvable_iff.mpr ⟨0, .botL (Finset.mem_insert_self ..)⟩)
  | andI _ _ ih₁ ih₂ =>
    rcases g3ipProvable_iff.mp ih₁ with ⟨n₁, hn₁⟩
    rcases g3ipProvable_iff.mp ih₂ with ⟨n₂, hn₂⟩
    exact g3ipProvable_iff.mpr ⟨max n₁ n₂ + 1, .andR
      (g3ip_mono_height (le_max_left _ _) hn₁)
      (g3ip_mono_height (le_max_right _ _) hn₂)⟩
  | @andE₁ _ A B _ ih =>
    exact g3ip_cut ih (g3ipProvable_iff.mpr ⟨1, .andL1 (φ := A) (ψ := B)
      (Finset.mem_insert_self ..) (.ax (Finset.mem_insert_self ..))⟩)
  | @andE₂ _ A B _ ih =>
    exact g3ip_cut ih (g3ipProvable_iff.mpr ⟨1, .andL2 (φ := A) (ψ := B)
      (Finset.mem_insert_self ..) (.ax (Finset.mem_insert_self ..))⟩)
  | orI₁ _ ih =>
    rcases g3ipProvable_iff.mp ih with ⟨n, hn⟩
    exact g3ipProvable_iff.mpr ⟨n + 1, .orR1 hn⟩
  | orI₂ _ ih =>
    rcases g3ipProvable_iff.mp ih with ⟨n, hn⟩
    exact g3ipProvable_iff.mpr ⟨n + 1, .orR2 hn⟩
  | @orE _ A B C _ _ _ ih₀ ih₁ ih₂ =>
    rcases g3ipProvable_iff.mp ih₁ with ⟨n₁, hn₁⟩
    rcases g3ipProvable_iff.mp ih₂ with ⟨n₂, hn₂⟩
    refine g3ip_cut ih₀ (g3ipProvable_iff.mpr
      ⟨max n₁ n₂ + 1, .orL (φ := A) (ψ := B) (Finset.mem_insert_self ..) ?_ ?_⟩)
    · exact g3ip_weaken (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
        (g3ip_mono_height (le_max_left _ _) hn₁)
    · exact g3ip_weaken (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
        (g3ip_mono_height (le_max_right _ _) hn₂)
  | impI _ _ ih =>
    rcases g3ipProvable_iff.mp ih with ⟨n, hn⟩
    exact g3ipProvable_iff.mpr ⟨n + 1, .impR hn⟩
  | @impE _ A B _ _ ih₁ ih₂ =>
    rcases g3ipProvable_iff.mp ih₂ with ⟨n₂, hn₂⟩
    refine g3ip_cut ih₁ (g3ipProvable_iff.mpr
      ⟨n₂ + 1, .impL (φ := A) (ψ := B) (Finset.mem_insert_self ..)
        (g3ip_weaken (Finset.subset_insert _ _) hn₂)
        (.ax (Finset.mem_insert_self ..))⟩)

/-- Translating any cut-free `G3ip` proof directly into a canonical (detour-free)
`NJ`-derivation via neutral substitution. -/
public theorem g3ip_to_canonical_nj {Atom : Type u} [DecidableEq Atom]
    {n : ℕ} {Γ : IPLCtx Atom} {φ : IPLFormula Atom} (h : G3ip n Γ φ) :
    ∃ d : NJDerivation Γ φ, njIsCanonical d := by
  induction h with
  | ax hmem =>
    exact ⟨.ass hmem, fun hd ↦ hd⟩
  | botL hmem =>
    exact ⟨.efq _ (.ass hmem), fun hd ↦ hd⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, h₁⟩
    rcases ih₂ with ⟨d₂, h₂⟩
    exact ⟨.andI d₁ d₂, fun hd ↦ hd.elim h₁ h₂⟩
  | @andL1 _ Γ₀ A B χ hmem _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨njSubstSingle (Derivation.andE₁ (A := A) (B := B) (.ass hmem)) d, ?_⟩
    exact njSubstAt_isCanonical Finset.Subset.rfl
      (dA := Derivation.andE₁ (A := A) (B := B) (.ass hmem))
      (fun hdet ↦ hdet.elim id id) (fun h ↦ h) hd
  | @andL2 _ Γ₀ A B χ hmem _ ih =>
    rcases ih with ⟨d, hd⟩
    refine ⟨njSubstSingle (Derivation.andE₂ (A := A) (B := B) (.ass hmem)) d, ?_⟩
    exact njSubstAt_isCanonical Finset.Subset.rfl
      (dA := Derivation.andE₂ (A := A) (B := B) (.ass hmem))
      (fun hdet ↦ hdet.elim id id) (fun h ↦ h) hd
  | orR1 _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨.orI₁ d, hd⟩
  | orR2 _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨.orI₂ d, hd⟩
  | orL hmem _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, h₁⟩
    rcases ih₂ with ⟨d₂, h₂⟩
    refine ⟨.orE (.ass hmem) d₁ d₂, ?_⟩
    intro hdet
    rcases hdet with hroot | h₀ | hd₁ | hd₂
    · exact hroot
    · exact h₀
    · exact h₁ hd₁
    · exact h₂ hd₂
  | impR _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨.impI _ d, hd⟩
  | @impL _ Γ₀ A B χ hmem _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, h₁⟩
    rcases ih₂ with ⟨d₂, h₂⟩
    refine ⟨njSubstSingle (Derivation.impE (A := A) (B := B) (.ass hmem) d₁) d₂, ?_⟩
    refine njSubstAt_isCanonical Finset.Subset.rfl
      (dA := Derivation.impE (A := A) (B := B) (.ass hmem) d₁) ?_ (fun h ↦ h) h₂
    intro hdet
    rcases hdet with hroot | ha | hb
    · exact hroot
    · exact ha
    · exact h₁ hb

/-- Proposition `prop:nj` (Gentzen, `main.tex:399-402`): there is an `NJ`-derivation of `Γ ▷ φ`
iff `Γ ⊢ φ` (in `G3ip` / IPL). -/
public theorem proposition_nj {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ φ) ↔ G3ipProvable Γ φ := by
  constructor
  · rintro ⟨d⟩
    exact nj_to_g3ip d
  · intro h
    rcases g3ipProvable_iff.mp h with ⟨n, hn⟩
    rcases g3ip_to_canonical_nj hn with ⟨d, _⟩
    exact ⟨d⟩

/-- Proposition `prop:nj` stated directly against Gentzen's list-context `LJ`: there is an
`NJ`-derivation of `L.toFinset ▷ φ` iff `LJProof L (some φ)` (`main.tex:399-402`). -/
public theorem proposition_nj_lj {Atom : Type u} [DecidableEq Atom]
    {L : List (IPLFormula Atom)} {φ : IPLFormula Atom} :
    DerivableIn (ND (IPL Atom)) (L.toFinset ⊢ φ) ↔ LJProof L (some φ) :=
  proposition_nj.trans ljProof_some_iff_g3ip.symm

/-- Proposition `prop:normal` (Prawitz, `main.tex:447-449`): there is a canonical (detour-free)
`NJ`-derivation of `Γ ▷ φ` iff `Γ ⊢ φ`. -/
public theorem proposition_normal {Atom : Type u} [DecidableEq Atom]
    {Γ : IPLCtx Atom} {φ : IPLFormula Atom} :
    (∃ d : NJDerivation Γ φ, njIsCanonical d) ↔ G3ipProvable Γ φ := by
  constructor
  · rintro ⟨d, _⟩
    exact nj_to_g3ip d
  · intro h
    rcases g3ipProvable_iff.mp h with ⟨n, hn⟩
    exact g3ip_to_canonical_nj hn

/-- Proposition `prop:normal` stated directly against `LJ`: there is a canonical `NJ`-derivation
of `L.toFinset ▷ φ` iff `LJProof L (some φ)` (`main.tex:447-449`). -/
public theorem proposition_normal_lj {Atom : Type u} [DecidableEq Atom]
    {L : List (IPLFormula Atom)} {φ : IPLFormula Atom} :
    (∃ d : NJDerivation L.toFinset φ, njIsCanonical d) ↔ LJProof L (some φ) :=
  proposition_normal.trans ljProof_some_iff_g3ip.symm

/-! ### Corollary `cor:intro` (`main.tex:464-466`): Counterexamples and Closed Repair -/

/-- Counterexample 1 to the literal statement of Corollary `cor:intro` (`main.tex:464-466`):
for any atom `p`, `{p} ⊢ p` holds in IPL, yet no `NJ`-derivation of `{p} ▷ p` concludes with an
introduction rule. -/
public theorem corollary_intro_counterexample_atom {Atom : Type u} [DecidableEq Atom] (p : Atom) :
    G3ipProvable ({.atom p} : IPLCtx Atom) (.atom p) ∧
      ¬ ∃ d : NJDerivation ({.atom p} : IPLCtx Atom) (.atom p),
          njIsCanonical d ∧ njEndsWithIntro d := by
  refine ⟨g3ipProvable_iff.mpr ⟨0, .ax (Finset.mem_singleton_self _)⟩, ?_⟩
  rintro ⟨d, _, hintro⟩
  cases d with
  | ax h => exact False.elim h
  | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hintro

/-- Counterexample 2 to the literal statement of Corollary `cor:intro` (`main.tex:464-466`), even
for a compound formula conclusion: `{p ∨ q} ⊢ q ∨ p` holds in IPL (with distinct atoms `0 ≠ 1`),
yet no `NJ`-derivation (canonical or otherwise) of `{p ∨ q} ▷ q ∨ p` concludes with an
introduction rule. -/
public theorem corollary_intro_counterexample_complex :
    let p : IPLFormula ℕ := .atom 0
    let q : IPLFormula ℕ := .atom 1
    G3ipProvable ({.or p q} : IPLCtx ℕ) (.or q p) ∧
      ¬ ∃ d : NJDerivation ({.or p q} : IPLCtx ℕ) (.or q p), njEndsWithIntro d := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine g3ipProvable_iff.mpr ⟨2, .orL (φ := .atom 0) (ψ := .atom 1)
      (Finset.mem_singleton_self _)
      (.orR2 (.ax (Finset.mem_insert_self ..)))
      (.orR1 (.ax (Finset.mem_insert_self ..)))⟩
  · rintro ⟨d, hintro⟩
    cases d with
    | ax h => exact False.elim h
    | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hintro
    | orI₁ d₁ =>
      have hsound := g3ip_sound_bool (nj_to_g3ip d₁) (fun n ↦ decide (n = 0))
        (by intro ψ hψ; simp only [Finset.mem_singleton] at hψ; subst hψ; simp)
      simp at hsound
    | orI₂ d₂ =>
      have hsound := g3ip_sound_bool (nj_to_g3ip d₂) (fun n ↦ decide (n = 1))
        (by intro ψ hψ; simp only [Finset.mem_singleton] at hψ; subst hψ; simp)
      simp at hsound

/-- Every closed canonical `NJ`-derivation (`Γ = ∅`) necessarily concludes with an introduction
rule. -/
public theorem nj_closed_canonical_endsWithIntro {Atom : Type u} [DecidableEq Atom]
    {φ : IPLFormula Atom} (d : NJDerivation ∅ φ) (hcan : njIsCanonical d) :
    njEndsWithIntro d := by
  have haux : ∀ {Γ : IPLCtx Atom} {ψ : IPLFormula Atom} (e : NJDerivation Γ ψ),
      Γ = ∅ → njIsCanonical e → njEndsWithIntro e := by
    intro Γ ψ e
    induction e with
    | ax h => exact False.elim h
    | ass hmem =>
      intro hΓ _
      subst hΓ
      exact False.elim (Finset.notMem_empty _ hmem)
    | efq _ e' ih =>
      intro hΓ hcan'
      have hintro := ih hΓ hcan'
      cases e' with
      | ax h => exact False.elim h
      | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hintro
    | andI _ _ | orI₁ _ | orI₂ _ | impI _ _ =>
      intro _ _
      trivial
    | andE₁ e' ih =>
      intro hΓ hcan'
      have hintro := ih hΓ (fun hd ↦ hcan' (Or.inr hd))
      cases e' with
      | andI _ _ => exact False.elim (hcan' (Or.inl trivial))
      | ax h => exact False.elim h
      | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hintro
    | andE₂ e' ih =>
      intro hΓ hcan'
      have hintro := ih hΓ (fun hd ↦ hcan' (Or.inr hd))
      cases e' with
      | andI _ _ => exact False.elim (hcan' (Or.inl trivial))
      | ax h => exact False.elim h
      | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hintro
    | orE e₀ _ _ ih₀ _ _ =>
      intro hΓ hcan'
      have hintro := ih₀ hΓ (fun hd ↦ hcan' (Or.inr (Or.inl hd)))
      cases e₀ with
      | orI₁ _ | orI₂ _ => exact False.elim (hcan' (Or.inl trivial))
      | ax h => exact False.elim h
      | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hintro
    | impE e₁ _ ih₁ _ =>
      intro hΓ hcan'
      have hintro := ih₁ hΓ (fun hd ↦ hcan' (Or.inr (Or.inl hd)))
      cases e₁ with
      | impI _ _ => exact False.elim (hcan' (Or.inl trivial))
      | ax h => exact False.elim h
      | ass _ | efq _ _ | andE₁ _ | andE₂ _ | orE _ _ _ | impE _ _ => exact hintro
  exact haux d rfl hcan

/-- Sharp repair of Corollary `cor:intro` (`main.tex:464-466`) for closed derivations (`Γ = ∅`):
there is a closed canonical `NJ`-derivation of `∅ ▷ φ` concluding with an introduction rule iff
`∅ ⊢ φ` in IPL. -/
public theorem corollary_intro_closed_repair {Atom : Type u} [DecidableEq Atom]
    {φ : IPLFormula Atom} :
    (∃ d : NJDerivation ∅ φ, njIsCanonical d ∧ njEndsWithIntro d) ↔ G3ipProvable ∅ φ := by
  constructor
  · rintro ⟨d, _, _⟩
    exact nj_to_g3ip d
  · intro h
    rcases proposition_normal.mpr h with ⟨d, hcan⟩
    exact ⟨d, hcan, nj_closed_canonical_endsWithIntro d hcan⟩

end Papers.arxiv_2301_02302
