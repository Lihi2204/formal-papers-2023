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

public import Cslib.Logics.Propositional.Defs
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2301_02302.SequentCalculus
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.Perm.Basic

/-!
# Intuitionistic Propositional Sequent Calculus (`LJ`) and Cut Admissibility

Formalization of Example `ex:ipl:sequents` (`main.tex:196-202`), Example `ex:ipl:lj`
(`main.tex:256-261`), and Figure 1 (`fig:LJ`, `main.tex:263-310`) of
Alexander V. Gheorghiu and David J. Pym, *"Proof-theoretic Semantics and Tactical Proof"*
(`arXiv:2301.02302`).

Reuses `Cslib.Logic.PL.Proposition` directly for intuitionistic propositional formulas.

## Main definitions

- `IPLFormula`: alias of `Cslib.Logic.PL.Proposition` (`ex:ipl:sequents`, `main.tex:324-329`).
- `IPLListSequent`, `LJSequent`: list-context IPL sequents and Gentzen `LJ` sequents with at
  most one succedent formula (`ex:ipl:sequents`, `fig:LJ`).
- `LJFig1Proof`: the literal 15-rule calculus displayed in Figure 1 (`fig:LJ`).
- `LJProof`, `ljCalculus`, `LJProvable`: Gentzen's `LJ` (Figure 1 together with the left falsum
  rule `botL`), packaged both inductively and as a `Calculus (LJSequent Atom)`.
- `G3ip`: height-indexed `Finset`-context cut-free intuitionistic sequent calculus used as an
  internal cut-elimination engine.

## Main results

- `ljFig1_not_provable_bot_atom`: shows that Figure 1 without `botL` cannot derive `[⊥] ▷ p`.
- `g3ip_cut`: Dragalin/Gentzen cut admissibility for `G3ip`.
- `ljProvable_some_iff_g3ip` / `ljProvable_none_iff_g3ip`: equivalence between `LJ` and `G3ip`.
- `lj_cut_admissible` and `lj_cut_isAdmissibleIn`: Gentzen's cut admissibility theorem for `LJ`
  (`ex:ipl:lj`, `main.tex:257-260`).
- `g3ip_sound_bool`: Boolean soundness for unprovability witnesses.
-/

public section

namespace Papers.arxiv_2301_02302

open Cslib.Logic.PL

universe u

/-- Intuitionistic propositional formulas over atomic propositions `Atom`, directly reusing
`Cslib.Logic.PL.Proposition` (`ex:ipl:sequents`, `main.tex:324-329`). -/
public abbrev IPLFormula (Atom : Type u) := Cslib.Logic.PL.Proposition Atom

/-- List-context intuitionistic sequents `Γ ▷ φ` (`ex:ipl:sequents`, `main.tex:201`). -/
public abbrev IPLListSequent (Atom : Type u) :=
  List (IPLFormula Atom) × IPLFormula Atom

/-- Gentzen `LJ` sequents `Γ ▷ Δ` with list antecedent `Γ` and at most one succedent formula `Δ`
(`fig:LJ`, `main.tex:263-310`). -/
public abbrev LJSequent (Atom : Type u) :=
  List (IPLFormula Atom) × Option (IPLFormula Atom)

/-- Syntactic size of an intuitionistic propositional formula. -/
public def formulaSize {Atom : Type u} : IPLFormula Atom → ℕ
  | .atom _ => 1
  | .falsum => 1
  | .and φ ψ => formulaSize φ + formulaSize ψ + 1
  | .or φ ψ => formulaSize φ + formulaSize ψ + 1
  | .imp φ ψ => formulaSize φ + formulaSize ψ + 1

/-- Boolean valuation of an IPL formula under an atomic truth assignment. -/
public def evalBool {Atom : Type u} (v : Atom → Bool) : IPLFormula Atom → Bool
  | .atom p => v p
  | .falsum => false
  | .and φ ψ => evalBool v φ && evalBool v ψ
  | .or φ ψ => evalBool v φ || evalBool v ψ
  | .imp φ ψ => !evalBool v φ || evalBool v ψ

/-- `evalBool` on an atomic proposition. -/
@[simp] public theorem evalBool_atom {Atom : Type u} (v : Atom → Bool) (p : Atom) :
    evalBool v (.atom p) = v p := by rfl

/-- `evalBool` on falsum. -/
@[simp] public theorem evalBool_falsum {Atom : Type u} (v : Atom → Bool) :
    evalBool v .falsum = false := by rfl

/-- `evalBool` on conjunction. -/
@[simp] public theorem evalBool_and {Atom : Type u} (v : Atom → Bool) (φ ψ : IPLFormula Atom) :
    evalBool v (.and φ ψ) = (evalBool v φ && evalBool v ψ) := by rfl

/-- `evalBool` on disjunction. -/
@[simp] public theorem evalBool_or {Atom : Type u} (v : Atom → Bool) (φ ψ : IPLFormula Atom) :
    evalBool v (.or φ ψ) = (evalBool v φ || evalBool v ψ) := by rfl

/-- `evalBool` on implication. -/
@[simp] public theorem evalBool_imp {Atom : Type u} (v : Atom → Bool) (φ ψ : IPLFormula Atom) :
    evalBool v (.imp φ ψ) = (!evalBool v φ || evalBool v ψ) := by rfl

/-! ### Literal Figure 1 Calculus (`fig:LJ`) -/

/-- The literal 15-rule calculus displayed in Figure 1 (`fig:LJ`, `main.tex:263-310`), using
`¬ φ := φ → ⊥` (`main.tex:333`) and omitting a dedicated `⊥_L` rule. -/
public inductive LJFig1Proof {Atom : Type u} :
    List (IPLFormula Atom) → Option (IPLFormula Atom) → Prop
  /-- Left weakening `w_L`. -/
  | wL {φ Γ Δ} : LJFig1Proof Γ Δ → LJFig1Proof (φ :: Γ) Δ
  /-- Right weakening `w_R`. -/
  | wR {Γ φ} : LJFig1Proof Γ none → LJFig1Proof Γ (some φ)
  /-- Left contraction `c_L`. -/
  | cL {φ Γ Δ} : LJFig1Proof (φ :: φ :: Γ) Δ → LJFig1Proof (φ :: Γ) Δ
  /-- Exchange `e`. -/
  | exch {Γ Γ' Δ} : Γ'.Perm Γ → LJFig1Proof Γ' Δ → LJFig1Proof Γ Δ
  /-- Right conjunction `∧_R`. -/
  | andR {Γ φ ψ} : LJFig1Proof Γ (some φ) → LJFig1Proof Γ (some ψ) →
      LJFig1Proof Γ (some (.and φ ψ))
  /-- Left conjunction `∧_{L1}`. -/
  | andL1 {φ ψ Γ Δ} : LJFig1Proof (φ :: Γ) Δ → LJFig1Proof (.and φ ψ :: Γ) Δ
  /-- Left conjunction `∧_{L2}`. -/
  | andL2 {φ ψ Γ Δ} : LJFig1Proof (ψ :: Γ) Δ → LJFig1Proof (.and φ ψ :: Γ) Δ
  /-- Right negation `¬_R`. -/
  | negR {φ Γ} : LJFig1Proof (φ :: Γ) none → LJFig1Proof Γ (some (.imp φ .falsum))
  /-- Left disjunction `∨_L`. -/
  | orL {φ ψ Γ Δ} : LJFig1Proof (φ :: Γ) Δ → LJFig1Proof (ψ :: Γ) Δ →
      LJFig1Proof (.or φ ψ :: Γ) Δ
  /-- Right disjunction `∨_{R1}`. -/
  | orR1 {Γ φ ψ} : LJFig1Proof Γ (some φ) → LJFig1Proof Γ (some (.or φ ψ))
  /-- Right disjunction `∨_{R2}`. -/
  | orR2 {Γ φ ψ} : LJFig1Proof Γ (some ψ) → LJFig1Proof Γ (some (.or φ ψ))
  /-- Left negation `¬_L`. -/
  | negL {φ Γ} : LJFig1Proof Γ (some φ) → LJFig1Proof (.imp φ .falsum :: Γ) none
  /-- Right implication `→_R`. -/
  | impR {φ ψ Γ} : LJFig1Proof (φ :: Γ) (some ψ) → LJFig1Proof Γ (some (.imp φ ψ))
  /-- Left implication `→_L`. -/
  | impL {φ ψ Γ₁ Γ₂ Δ} : LJFig1Proof Γ₁ (some φ) → LJFig1Proof (ψ :: Γ₂) Δ →
      LJFig1Proof (.imp φ ψ :: (Γ₁ ++ Γ₂)) Δ
  /-- Identity axiom `ax`. -/
  | ax (φ : IPLFormula Atom) : LJFig1Proof [φ] (some φ)

/-- The literal 15-rule Figure 1 calculus (`fig:LJ`, `main.tex:263-310`) omits a left falsum rule
and therefore cannot derive the intuitionistic validity `[⊥] ▷ p` for any atom `p`. -/
public theorem ljFig1_not_provable_bot_atom {Atom : Type u} (p : Atom) :
    ¬ LJFig1Proof [(.falsum : IPLFormula Atom)] (some (.atom p)) := by
  have hinv : ∀ {Γ Δ}, LJFig1Proof (Atom := Atom) Γ Δ →
      (∀ ψ ∈ Γ, ψ = .falsum) → Δ ≠ none ∧ ∀ q, Δ ≠ some (.atom q) := by
    intro Γ Δ h
    induction h with
    | wL _ ih =>
      intro hbot
      exact ih (fun ψ hψ ↦ hbot ψ (List.mem_cons_of_mem _ hψ))
    | wR _ ih =>
      intro hbot
      exact absurd rfl (ih hbot).1
    | cL _ ih =>
      intro hbot
      refine ih (fun ψ hψ ↦ ?_)
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact hbot _ (List.mem_cons_self ..)
      · exact hbot _ hψ'
    | exch hperm _ ih =>
      intro hbot
      exact ih (fun ψ hψ ↦ hbot ψ (hperm.subset hψ))
    | andR _ _ =>
      intro _
      exact ⟨by simp, fun _ ↦ by simp⟩
    | andL1 _ =>
      intro hbot
      exact absurd (hbot _ (List.mem_cons_self ..)) (by simp)
    | andL2 _ =>
      intro hbot
      exact absurd (hbot _ (List.mem_cons_self ..)) (by simp)
    | negR _ =>
      intro _
      exact ⟨by simp, fun _ ↦ by simp⟩
    | orL _ _ =>
      intro hbot
      exact absurd (hbot _ (List.mem_cons_self ..)) (by simp)
    | orR1 _ =>
      intro _
      exact ⟨by simp, fun _ ↦ by simp⟩
    | orR2 _ =>
      intro _
      exact ⟨by simp, fun _ ↦ by simp⟩
    | negL _ =>
      intro hbot
      exact absurd (hbot _ (List.mem_cons_self ..)) (by simp)
    | impR _ =>
      intro _
      exact ⟨by simp, fun _ ↦ by simp⟩
    | impL _ _ =>
      intro hbot
      exact absurd (hbot _ (List.mem_cons_self ..)) (by simp)
    | ax φ =>
      intro hbot
      have hφ : φ = .falsum := hbot φ (List.mem_cons_self ..)
      subst hφ
      exact ⟨by simp, fun _ ↦ by simp⟩
  intro h
  have hne := (hinv h (by simp)).2 p
  exact hne rfl

/-! ### Standard Gentzen `LJ` Calculus (Figure 1 + `⊥_L`) -/

/-- Standard Gentzen `LJ` derivability over `IPLFormula Atom`, obtained by adding the left falsum
rule `botL : [⊥] ▷ ∅` to Figure 1 (`fig:LJ`, `ex:ipl:lj`). -/
public inductive LJProof {Atom : Type u} :
    List (IPLFormula Atom) → Option (IPLFormula Atom) → Prop
  /-- Left weakening `w_L`. -/
  | wL {φ Γ Δ} : LJProof Γ Δ → LJProof (φ :: Γ) Δ
  /-- Right weakening `w_R`. -/
  | wR {Γ φ} : LJProof Γ none → LJProof Γ (some φ)
  /-- Left contraction `c_L`. -/
  | cL {φ Γ Δ} : LJProof (φ :: φ :: Γ) Δ → LJProof (φ :: Γ) Δ
  /-- Exchange `e`. -/
  | exch {Γ Γ' Δ} : Γ'.Perm Γ → LJProof Γ' Δ → LJProof Γ Δ
  /-- Right conjunction `∧_R`. -/
  | andR {Γ φ ψ} : LJProof Γ (some φ) → LJProof Γ (some ψ) →
      LJProof Γ (some (.and φ ψ))
  /-- Left conjunction `∧_{L1}`. -/
  | andL1 {φ ψ Γ Δ} : LJProof (φ :: Γ) Δ → LJProof (.and φ ψ :: Γ) Δ
  /-- Left conjunction `∧_{L2}`. -/
  | andL2 {φ ψ Γ Δ} : LJProof (ψ :: Γ) Δ → LJProof (.and φ ψ :: Γ) Δ
  /-- Right negation `¬_R`. -/
  | negR {φ Γ} : LJProof (φ :: Γ) none → LJProof Γ (some (.imp φ .falsum))
  /-- Left disjunction `∨_L`. -/
  | orL {φ ψ Γ Δ} : LJProof (φ :: Γ) Δ → LJProof (ψ :: Γ) Δ →
      LJProof (.or φ ψ :: Γ) Δ
  /-- Right disjunction `∨_{R1}`. -/
  | orR1 {Γ φ ψ} : LJProof Γ (some φ) → LJProof Γ (some (.or φ ψ))
  /-- Right disjunction `∨_{R2}`. -/
  | orR2 {Γ φ ψ} : LJProof Γ (some ψ) → LJProof Γ (some (.or φ ψ))
  /-- Left negation `¬_L`. -/
  | negL {φ Γ} : LJProof Γ (some φ) → LJProof (.imp φ .falsum :: Γ) none
  /-- Right implication `→_R`. -/
  | impR {φ ψ Γ} : LJProof (φ :: Γ) (some ψ) → LJProof Γ (some (.imp φ ψ))
  /-- Left implication `→_L`. -/
  | impL {φ ψ Γ₁ Γ₂ Δ} : LJProof Γ₁ (some φ) → LJProof (ψ :: Γ₂) Δ →
      LJProof (.imp φ ψ :: (Γ₁ ++ Γ₂)) Δ
  /-- Identity axiom `ax`. -/
  | ax (φ : IPLFormula Atom) : LJProof [φ] (some φ)
  /-- Left falsum axiom `⊥_L`. -/
  | botL : LJProof [.falsum] none

/-- The individual inference rules of `LJ` as `Rule (LJSequent Atom)` relations. -/
private def ljRuleWL {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ φ Γ Δ, ps = [(Γ, Δ)] ∧ s = (φ :: Γ, Δ)

private def ljRuleWR {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ Γ φ, ps = [(Γ, none)] ∧ s = (Γ, some φ)

private def ljRuleCL {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ φ Γ Δ, ps = [(φ :: φ :: Γ, Δ)] ∧ s = (φ :: Γ, Δ)

private def ljRuleExch {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ Γ Γ' Δ, Γ'.Perm Γ ∧ ps = [(Γ', Δ)] ∧ s = (Γ, Δ)

private def ljRuleAndR {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ Γ φ ψ, ps = [(Γ, some φ), (Γ, some ψ)] ∧ s = (Γ, some (.and φ ψ))

private def ljRuleAndL1 {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ φ ψ Γ Δ, ps = [(φ :: Γ, Δ)] ∧ s = (.and φ ψ :: Γ, Δ)

private def ljRuleAndL2 {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ φ ψ Γ Δ, ps = [(ψ :: Γ, Δ)] ∧ s = (.and φ ψ :: Γ, Δ)

private def ljRuleNegR {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ φ Γ, ps = [(φ :: Γ, none)] ∧ s = (Γ, some (.imp φ .falsum))

private def ljRuleOrL {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ φ ψ Γ Δ, ps = [(φ :: Γ, Δ), (ψ :: Γ, Δ)] ∧ s = (.or φ ψ :: Γ, Δ)

private def ljRuleOrR1 {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ Γ φ ψ, ps = [(Γ, some φ)] ∧ s = (Γ, some (.or φ ψ))

private def ljRuleOrR2 {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ Γ φ ψ, ps = [(Γ, some ψ)] ∧ s = (Γ, some (.or φ ψ))

private def ljRuleNegL {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ φ Γ, ps = [(Γ, some φ)] ∧ s = (.imp φ .falsum :: Γ, none)

private def ljRuleImpR {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ φ ψ Γ, ps = [(φ :: Γ, some ψ)] ∧ s = (Γ, some (.imp φ ψ))

private def ljRuleImpL {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ φ ψ Γ₁ Γ₂ Δ,
    ps = [(Γ₁, some φ), (ψ :: Γ₂, Δ)] ∧ s = (.imp φ ψ :: (Γ₁ ++ Γ₂), Δ)

private def ljRuleAx {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ps = [] ∧ ∃ φ, s = ([φ], some φ)

private def ljRuleBotL {Atom : Type u} : Rule (LJSequent Atom) :=
  fun ps s ↦ ps = [] ∧ s = ([.falsum], none)

/-- Gentzen's `LJ` packaged as a `Calculus (LJSequent Atom)` (`ex:ipl:lj`, `def:calculus`). -/
public def ljCalculus (Atom : Type u) : Calculus (LJSequent Atom) where
  rules :=
    { ljRuleWL, ljRuleWR, ljRuleCL, ljRuleExch,
      ljRuleAndR, ljRuleAndL1, ljRuleAndL2, ljRuleNegR,
      ljRuleOrL, ljRuleOrR1, ljRuleOrR2, ljRuleNegL,
      ljRuleImpR, ljRuleImpL, ljRuleAx, ljRuleBotL }
  hasAxiom := ⟨ljRuleAx, by simp, isAxiomRule_iff.mpr fun _ _ h ↦ h.1⟩

/-- The `cut` rule for `LJ` (`ex:ipl:lj`, `main.tex:259`). -/
public def ljCutRule (Atom : Type u) : Rule (LJSequent Atom) :=
  fun ps s ↦ ∃ Δ Γ φ χ, ps = [(Δ, some φ), (φ :: Γ, χ)] ∧ s = (Δ ++ Γ, χ)

/-- Provability in `ljCalculus` coincides with `LJProof`. -/
public theorem provable_ljCalculus_iff {Atom : Type u} {Γ : List (IPLFormula Atom)}
    {Δ : Option (IPLFormula Atom)} :
    Provable (ljCalculus Atom) (Γ, Δ) ↔ LJProof Γ Δ := by
  constructor
  · intro hprov
    have hsound : IsSound (ljCalculus Atom) (fun s ↦ LJProof s.1 s.2) := by
      apply isSound_of_rules_admissible
      intro r hr
      rw [isAdmissibleFor_iff]
      intro ps s hstep hprems
      simp only [ljCalculus, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hstep with ⟨φ, Γ₀, Δ₀, rfl, rfl⟩
        exact .wL (hprems (Γ₀, Δ₀) (by simp))
      · rcases hstep with ⟨Γ₀, φ, rfl, rfl⟩
        exact .wR (hprems (Γ₀, none) (by simp))
      · rcases hstep with ⟨φ, Γ₀, Δ₀, rfl, rfl⟩
        exact .cL (hprems (φ :: φ :: Γ₀, Δ₀) (by simp))
      · rcases hstep with ⟨Γ₀, Γ', Δ₀, hperm, rfl, rfl⟩
        exact .exch hperm (hprems (Γ', Δ₀) (by simp))
      · rcases hstep with ⟨Γ₀, φ, ψ, rfl, rfl⟩
        exact .andR (hprems (Γ₀, some φ) (by simp)) (hprems (Γ₀, some ψ) (by simp))
      · rcases hstep with ⟨φ, ψ, Γ₀, Δ₀, rfl, rfl⟩
        exact .andL1 (hprems (φ :: Γ₀, Δ₀) (by simp))
      · rcases hstep with ⟨φ, ψ, Γ₀, Δ₀, rfl, rfl⟩
        exact .andL2 (hprems (ψ :: Γ₀, Δ₀) (by simp))
      · rcases hstep with ⟨φ, Γ₀, rfl, rfl⟩
        exact .negR (hprems (φ :: Γ₀, none) (by simp))
      · rcases hstep with ⟨φ, ψ, Γ₀, Δ₀, rfl, rfl⟩
        exact .orL (hprems (φ :: Γ₀, Δ₀) (by simp)) (hprems (ψ :: Γ₀, Δ₀) (by simp))
      · rcases hstep with ⟨Γ₀, φ, ψ, rfl, rfl⟩
        exact .orR1 (hprems (Γ₀, some φ) (by simp))
      · rcases hstep with ⟨Γ₀, φ, ψ, rfl, rfl⟩
        exact .orR2 (hprems (Γ₀, some ψ) (by simp))
      · rcases hstep with ⟨φ, Γ₀, rfl, rfl⟩
        exact .negL (hprems (Γ₀, some φ) (by simp))
      · rcases hstep with ⟨φ, ψ, Γ₀, rfl, rfl⟩
        exact .impR (hprems (φ :: Γ₀, some ψ) (by simp))
      · rcases hstep with ⟨φ, ψ, Γ₁, Γ₂, Δ₀, rfl, rfl⟩
        exact .impL (hprems (Γ₁, some φ) (by simp)) (hprems (ψ :: Γ₂, Δ₀) (by simp))
      · rcases hstep with ⟨_, φ, rfl⟩
        exact .ax φ
      · rcases hstep with ⟨_, rfl⟩
        exact .botL
    exact (isSound_iff.mp hsound) (Γ, Δ) hprov
  · intro h
    induction h with
    | wL _ ih =>
      exact provable_of_rule (r := ljRuleWL) (by simp [ljCalculus])
        ⟨_, _, _, rfl, rfl⟩ (by simpa)
    | wR _ ih =>
      exact provable_of_rule (r := ljRuleWR) (by simp [ljCalculus])
        ⟨_, _, rfl, rfl⟩ (by simpa)
    | cL _ ih =>
      exact provable_of_rule (r := ljRuleCL) (by simp [ljCalculus])
        ⟨_, _, _, rfl, rfl⟩ (by simpa)
    | exch hperm _ ih =>
      exact provable_of_rule (r := ljRuleExch) (by simp [ljCalculus])
        ⟨_, _, _, hperm, rfl, rfl⟩ (by simpa)
    | andR _ _ ih₁ ih₂ =>
      exact provable_of_rule (r := ljRuleAndR) (by simp [ljCalculus])
        ⟨_, _, _, rfl, rfl⟩
        (by intro p hp; rcases List.mem_cons.mp hp with rfl | hp' <;> simp_all)
    | andL1 _ ih =>
      exact provable_of_rule (r := ljRuleAndL1) (by simp [ljCalculus])
        ⟨_, _, _, _, rfl, rfl⟩ (by simpa)
    | andL2 _ ih =>
      exact provable_of_rule (r := ljRuleAndL2) (by simp [ljCalculus])
        ⟨_, _, _, _, rfl, rfl⟩ (by simpa)
    | negR _ ih =>
      exact provable_of_rule (r := ljRuleNegR) (by simp [ljCalculus])
        ⟨_, _, rfl, rfl⟩ (by simpa)
    | orL _ _ ih₁ ih₂ =>
      exact provable_of_rule (r := ljRuleOrL) (by simp [ljCalculus])
        ⟨_, _, _, _, rfl, rfl⟩
        (by intro p hp; rcases List.mem_cons.mp hp with rfl | hp' <;> simp_all)
    | orR1 _ ih =>
      exact provable_of_rule (r := ljRuleOrR1) (by simp [ljCalculus])
        ⟨_, _, _, rfl, rfl⟩ (by simpa)
    | orR2 _ ih =>
      exact provable_of_rule (r := ljRuleOrR2) (by simp [ljCalculus])
        ⟨_, _, _, rfl, rfl⟩ (by simpa)
    | negL _ ih =>
      exact provable_of_rule (r := ljRuleNegL) (by simp [ljCalculus])
        ⟨_, _, rfl, rfl⟩ (by simpa)
    | impR _ ih =>
      exact provable_of_rule (r := ljRuleImpR) (by simp [ljCalculus])
        ⟨_, _, _, rfl, rfl⟩ (by simpa)
    | impL _ _ ih₁ ih₂ =>
      exact provable_of_rule (r := ljRuleImpL) (by simp [ljCalculus])
        ⟨_, _, _, _, _, rfl, rfl⟩
        (by intro p hp; rcases List.mem_cons.mp hp with rfl | hp' <;> simp_all)
    | ax φ =>
      exact provable_iff.mpr ⟨.node ([φ], some φ) [],
        .base (r := ljRuleAx) (by simp [ljCalculus])
          (isAxiomRule_iff.mpr fun _ _ h ↦ h.1) ⟨rfl, φ, rfl⟩, rfl⟩
    | botL =>
      exact provable_iff.mpr ⟨.node ([.falsum], none) [],
        .base (r := ljRuleBotL) (by simp [ljCalculus])
          (isAxiomRule_iff.mpr fun _ _ h ↦ h.1) ⟨rfl, rfl⟩, rfl⟩

/-! ### Height-Indexed `G3ip` and Cut Elimination -/

/-- Height-indexed `Finset`-context cut-free intuitionistic sequent calculus `G3ip`. -/
public inductive G3ip {Atom : Type u} [DecidableEq Atom] :
    ℕ → Finset (IPLFormula Atom) → IPLFormula Atom → Prop
  /-- Initial sequent `Γ, φ ▷ φ`. -/
  | ax {n Γ φ} (h : φ ∈ Γ) : G3ip n Γ φ
  /-- Left falsum `Γ, ⊥ ▷ φ`. -/
  | botL {n Γ φ} (h : .falsum ∈ Γ) : G3ip n Γ φ
  /-- Right conjunction. -/
  | andR {n Γ φ ψ} : G3ip n Γ φ → G3ip n Γ ψ → G3ip (n + 1) Γ (.and φ ψ)
  /-- Left conjunction (first projection). -/
  | andL1 {n Γ φ ψ χ} (h : .and φ ψ ∈ Γ) : G3ip n (insert φ Γ) χ → G3ip (n + 1) Γ χ
  /-- Left conjunction (second projection). -/
  | andL2 {n Γ φ ψ χ} (h : .and φ ψ ∈ Γ) : G3ip n (insert ψ Γ) χ → G3ip (n + 1) Γ χ
  /-- Right disjunction (left injection). -/
  | orR1 {n Γ φ ψ} : G3ip n Γ φ → G3ip (n + 1) Γ (.or φ ψ)
  /-- Right disjunction (right injection). -/
  | orR2 {n Γ φ ψ} : G3ip n Γ ψ → G3ip (n + 1) Γ (.or φ ψ)
  /-- Left disjunction. -/
  | orL {n Γ φ ψ χ} (h : .or φ ψ ∈ Γ) :
      G3ip n (insert φ Γ) χ → G3ip n (insert ψ Γ) χ → G3ip (n + 1) Γ χ
  /-- Right implication. -/
  | impR {n Γ φ ψ} : G3ip n (insert φ Γ) ψ → G3ip (n + 1) Γ (.imp φ ψ)
  /-- Left implication (retaining `φ → ψ` in the context for built-in contraction). -/
  | impL {n Γ φ ψ χ} (h : .imp φ ψ ∈ Γ) :
      G3ip n Γ φ → G3ip n (insert ψ Γ) χ → G3ip (n + 1) Γ χ

/-- Unindexed `G3ip` provability. -/
public def G3ipProvable {Atom : Type u} [DecidableEq Atom]
    (Γ : Finset (IPLFormula Atom)) (φ : IPLFormula Atom) : Prop :=
  ∃ n, G3ip n Γ φ

/-- Characterization of `G3ipProvable`. -/
public theorem g3ipProvable_iff {Atom : Type u} [DecidableEq Atom]
    {Γ : Finset (IPLFormula Atom)} {φ : IPLFormula Atom} :
    G3ipProvable Γ φ ↔ ∃ n, G3ip n Γ φ := Iff.rfl

/-- Height monotonicity for `G3ip`. -/
public theorem g3ip_mono_height {Atom : Type u} [DecidableEq Atom]
    {m n : ℕ} {Γ : Finset (IPLFormula Atom)} {φ : IPLFormula Atom}
    (hmn : m ≤ n) (h : G3ip m Γ φ) : G3ip n Γ φ := by
  induction h generalizing n with
  | ax hmem => exact .ax hmem
  | botL hmem => exact .botL hmem
  | andR _ _ ih₁ ih₂ =>
    cases n with
    | zero => omega
    | succ k => exact .andR (ih₁ (by omega)) (ih₂ (by omega))
  | andL1 hmem _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .andL1 hmem (ih (by omega))
  | andL2 hmem _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .andL2 hmem (ih (by omega))
  | orR1 _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .orR1 (ih (by omega))
  | orR2 _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .orR2 (ih (by omega))
  | orL hmem _ _ ih₁ ih₂ =>
    cases n with
    | zero => omega
    | succ k => exact .orL hmem (ih₁ (by omega)) (ih₂ (by omega))
  | impR _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .impR (ih (by omega))
  | impL hmem _ _ ih₁ ih₂ =>
    cases n with
    | zero => omega
    | succ k => exact .impL hmem (ih₁ (by omega)) (ih₂ (by omega))

/-- Height-preserving weakening for `G3ip`. -/
public theorem g3ip_weaken {Atom : Type u} [DecidableEq Atom]
    {n : ℕ} {Γ Δ : Finset (IPLFormula Atom)} {φ : IPLFormula Atom}
    (hsub : Γ ⊆ Δ) (h : G3ip n Γ φ) : G3ip n Δ φ := by
  induction h generalizing Δ with
  | ax hmem => exact .ax (hsub hmem)
  | botL hmem => exact .botL (hsub hmem)
  | andR _ _ ih₁ ih₂ => exact .andR (ih₁ hsub) (ih₂ hsub)
  | andL1 hmem _ ih => exact .andL1 (hsub hmem) (ih (Finset.insert_subset_insert _ hsub))
  | andL2 hmem _ ih => exact .andL2 (hsub hmem) (ih (Finset.insert_subset_insert _ hsub))
  | orR1 _ ih => exact .orR1 (ih hsub)
  | orR2 _ ih => exact .orR2 (ih hsub)
  | orL hmem _ _ ih₁ ih₂ =>
    exact .orL (hsub hmem)
      (ih₁ (Finset.insert_subset_insert _ hsub))
      (ih₂ (Finset.insert_subset_insert _ hsub))
  | impR _ ih => exact .impR (ih (Finset.insert_subset_insert _ hsub))
  | impL hmem _ _ ih₁ ih₂ =>
    exact .impL (hsub hmem) (ih₁ hsub) (ih₂ (Finset.insert_subset_insert _ hsub))

/-- Dragalin/Gentzen cut admissibility for `G3ip`, proved by nested strong induction on cut
formula size and sum of derivation heights. -/
private theorem g3ip_cut_aux {Atom : Type u} [DecidableEq Atom] :
    ∀ (sz : ℕ) (φ : IPLFormula Atom), formulaSize φ ≤ sz →
      ∀ (s : ℕ) (n₁ n₂ : ℕ), n₁ + n₂ ≤ s →
      ∀ (Γ : Finset (IPLFormula Atom)) (χ : IPLFormula Atom),
        G3ip n₁ Γ φ → G3ip n₂ (insert φ Γ) χ → G3ipProvable Γ χ := by
  intro sz
  induction sz with
  | zero =>
    intro φ hsz
    cases φ <;> simp [formulaSize] at hsz
  | succ sz ihSz =>
    intro φ hsz s
    induction s with
    | zero =>
      intro n₁ n₂ hs Γ χ h₁ h₂
      have hn₁ : n₁ = 0 := by omega
      have hn₂ : n₂ = 0 := by omega
      subst hn₁; subst hn₂
      cases h₁ with
      | ax hmem =>
        rw [Finset.insert_eq_of_mem hmem] at h₂
        exact ⟨0, h₂⟩
      | botL hmem =>
        exact ⟨0, .botL hmem⟩
    | succ s ihS =>
      intro n₁ n₂ hs Γ χ h₁ h₂
      -- Helper to cut on a strictly smaller formula size
      have cutSmall : ∀ {ψ : IPLFormula Atom} {Γ' : Finset (IPLFormula Atom)}
          {χ' : IPLFormula Atom}, formulaSize ψ ≤ sz →
          G3ipProvable Γ' ψ → G3ipProvable (insert ψ Γ') χ' → G3ipProvable Γ' χ' := by
        intro ψ Γ' χ' hψ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
        exact ihSz ψ hψ (m₁ + m₂) m₁ m₂ le_rfl Γ' χ' hm₁ hm₂
      -- Case analysis on left derivation `h₁`
      cases h₁ with
      | ax hmem =>
        rw [Finset.insert_eq_of_mem hmem] at h₂
        exact ⟨n₂, h₂⟩
      | botL hmem =>
        exact ⟨0, .botL hmem⟩
      | @andL1 m₁ _ A B _ hmem h₁' =>
        have h₂' : G3ip n₂ (insert φ (insert A Γ)) χ :=
          g3ip_weaken (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) h₂
        rcases ihS m₁ n₂ (by omega) (insert A Γ) χ h₁' h₂' with ⟨k, hk⟩
        exact ⟨k + 1, .andL1 hmem hk⟩
      | @andL2 m₁ _ A B _ hmem h₁' =>
        have h₂' : G3ip n₂ (insert φ (insert B Γ)) χ :=
          g3ip_weaken (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) h₂
        rcases ihS m₁ n₂ (by omega) (insert B Γ) χ h₁' h₂' with ⟨k, hk⟩
        exact ⟨k + 1, .andL2 hmem hk⟩
      | @orL m₁ _ A B _ hmem h₁a h₁b =>
        have h₂a : G3ip n₂ (insert φ (insert A Γ)) χ :=
          g3ip_weaken (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) h₂
        have h₂b : G3ip n₂ (insert φ (insert B Γ)) χ :=
          g3ip_weaken (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) h₂
        rcases ihS m₁ n₂ (by omega) (insert A Γ) χ h₁a h₂a with ⟨ka, hka⟩
        rcases ihS m₁ n₂ (by omega) (insert B Γ) χ h₁b h₂b with ⟨kb, hkb⟩
        exact ⟨max ka kb + 1, .orL hmem
          (g3ip_mono_height (le_max_left _ _) hka)
          (g3ip_mono_height (le_max_right _ _) hkb)⟩
      | @impL m₁ _ A B _ hmem h₁a h₁b =>
        have h₂b : G3ip n₂ (insert φ (insert B Γ)) χ :=
          g3ip_weaken (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) h₂
        rcases ihS m₁ n₂ (by omega) (insert B Γ) χ h₁b h₂b with ⟨kb, hkb⟩
        exact ⟨max m₁ kb + 1, .impL hmem
          (g3ip_mono_height (le_max_left _ _) h₁a)
          (g3ip_mono_height (le_max_right _ _) hkb)⟩
      -- Remaining cases: `h₁` ends in a right rule (`andR`, `orR1`, `orR2`, `impR`)
      | @andR m₁ _ A B h₁a h₁b =>
        have h₁full : G3ip (m₁ + 1) Γ (.and A B) := .andR h₁a h₁b
        cases h₂ with
        | ax hmem =>
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact ⟨m₁ + 1, h₁full⟩
          · exact ⟨0, .ax hmem'⟩
        | botL hmem =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · exact ⟨0, .botL hmem'⟩
        | @andR m₂ _ C D h₂a h₂b =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂a with ⟨ka, hka⟩
          rcases ihS (m₁ + 1) m₂ (by omega) Γ D h₁full h₂b with ⟨kb, hkb⟩
          exact ⟨max ka kb + 1, .andR
            (g3ip_mono_height (le_max_left _ _) hka)
            (g3ip_mono_height (le_max_right _ _) hkb)⟩
        | @andL1 m₂ _ C D _ hmem h₂' =>
          have h₁w : G3ip (m₁ + 1) (insert C Γ) (.and A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₂w : G3ip m₂ (insert (.and A B) (insert C Γ)) χ := by
            simpa [Finset.insert_comm] using h₂'
          rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) χ h₁w h₂w with ⟨k, hk⟩
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
            exact cutSmall (by simp [formulaSize] at hsz; omega) ⟨m₁, h₁a⟩ ⟨k, hk⟩
          · exact ⟨k + 1, .andL1 hmem' hk⟩
        | @andL2 m₂ _ C D _ hmem h₂' =>
          have h₁w : G3ip (m₁ + 1) (insert D Γ) (.and A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₂w : G3ip m₂ (insert (.and A B) (insert D Γ)) χ := by
            simpa [Finset.insert_comm] using h₂'
          rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁w h₂w with ⟨k, hk⟩
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
            exact cutSmall (by simp [formulaSize] at hsz; omega) ⟨m₁, h₁b⟩ ⟨k, hk⟩
          · exact ⟨k + 1, .andL2 hmem' hk⟩
        | @orR1 m₂ _ C D h₂' =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂' with ⟨k, hk⟩
          exact ⟨k + 1, .orR1 hk⟩
        | @orR2 m₂ _ C D h₂' =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ D h₁full h₂' with ⟨k, hk⟩
          exact ⟨k + 1, .orR2 hk⟩
        | @orL m₂ _ C D _ hmem h₂a h₂b =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁a' : G3ip (m₁ + 1) (insert C Γ) (.and A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₁b' : G3ip (m₁ + 1) (insert D Γ) (.and A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂a' : G3ip m₂ (insert (.and A B) (insert C Γ)) χ := by
              simpa [Finset.insert_comm] using h₂a
            have h₂b' : G3ip m₂ (insert (.and A B) (insert D Γ)) χ := by
              simpa [Finset.insert_comm] using h₂b
            rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) χ h₁a' h₂a' with ⟨ka, hka⟩
            rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁b' h₂b' with ⟨kb, hkb⟩
            exact ⟨max ka kb + 1, .orL hmem'
              (g3ip_mono_height (le_max_left _ _) hka)
              (g3ip_mono_height (le_max_right _ _) hkb)⟩
        | @impR m₂ _ C D h₂' =>
          have h₁w : G3ip (m₁ + 1) (insert C Γ) (.and A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₂w : G3ip m₂ (insert (.and A B) (insert C Γ)) D := by
            simpa [Finset.insert_comm] using h₂'
          rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) D h₁w h₂w with ⟨k, hk⟩
          exact ⟨k + 1, .impR hk⟩
        | @impL m₂ _ C D _ hmem h₂a h₂b =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁w : G3ip (m₁ + 1) (insert D Γ) (.and A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂b' : G3ip m₂ (insert (.and A B) (insert D Γ)) χ := by
              simpa [Finset.insert_comm] using h₂b
            rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂a with ⟨ka, hka⟩
            rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁w h₂b' with ⟨kb, hkb⟩
            exact ⟨max ka kb + 1, .impL hmem'
              (g3ip_mono_height (le_max_left _ _) hka)
              (g3ip_mono_height (le_max_right _ _) hkb)⟩
      | @orR1 m₁ _ A B h₁a =>
        have h₁full : G3ip (m₁ + 1) Γ (.or A B) := .orR1 h₁a
        cases h₂ with
        | ax hmem =>
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact ⟨m₁ + 1, h₁full⟩
          · exact ⟨0, .ax hmem'⟩
        | botL hmem =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · exact ⟨0, .botL hmem'⟩
        | @andR m₂ _ C D h₂a h₂b =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂a with ⟨ka, hka⟩
          rcases ihS (m₁ + 1) m₂ (by omega) Γ D h₁full h₂b with ⟨kb, hkb⟩
          exact ⟨max ka kb + 1, .andR
            (g3ip_mono_height (le_max_left _ _) hka)
            (g3ip_mono_height (le_max_right _ _) hkb)⟩
        | @andL1 m₂ _ C D _ hmem h₂' =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁w : G3ip (m₁ + 1) (insert C Γ) (.or A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂w : G3ip m₂ (insert (.or A B) (insert C Γ)) χ := by
              simpa [Finset.insert_comm] using h₂'
            rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) χ h₁w h₂w with ⟨k, hk⟩
            exact ⟨k + 1, .andL1 hmem' hk⟩
        | @andL2 m₂ _ C D _ hmem h₂' =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁w : G3ip (m₁ + 1) (insert D Γ) (.or A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂w : G3ip m₂ (insert (.or A B) (insert D Γ)) χ := by
              simpa [Finset.insert_comm] using h₂'
            rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁w h₂w with ⟨k, hk⟩
            exact ⟨k + 1, .andL2 hmem' hk⟩
        | @orR1 m₂ _ C D h₂' =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂' with ⟨k, hk⟩
          exact ⟨k + 1, .orR1 hk⟩
        | @orR2 m₂ _ C D h₂' =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ D h₁full h₂' with ⟨k, hk⟩
          exact ⟨k + 1, .orR2 hk⟩
        | @orL m₂ _ C D _ hmem h₂a h₂b =>
          have h₁a' : G3ip (m₁ + 1) (insert C Γ) (.or A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₁b' : G3ip (m₁ + 1) (insert D Γ) (.or A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₂a' : G3ip m₂ (insert (.or A B) (insert C Γ)) χ := by
            simpa [Finset.insert_comm] using h₂a
          have h₂b' : G3ip m₂ (insert (.or A B) (insert D Γ)) χ := by
            simpa [Finset.insert_comm] using h₂b
          rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) χ h₁a' h₂a' with ⟨ka, hka⟩
          rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁b' h₂b' with ⟨kb, hkb⟩
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
            exact cutSmall (by simp [formulaSize] at hsz; omega) ⟨m₁, h₁a⟩ ⟨ka, hka⟩
          · exact ⟨max ka kb + 1, .orL hmem'
              (g3ip_mono_height (le_max_left _ _) hka)
              (g3ip_mono_height (le_max_right _ _) hkb)⟩
        | @impR m₂ _ C D h₂' =>
          have h₁w : G3ip (m₁ + 1) (insert C Γ) (.or A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₂w : G3ip m₂ (insert (.or A B) (insert C Γ)) D := by
            simpa [Finset.insert_comm] using h₂'
          rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) D h₁w h₂w with ⟨k, hk⟩
          exact ⟨k + 1, .impR hk⟩
        | @impL m₂ _ C D _ hmem h₂a h₂b =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁w : G3ip (m₁ + 1) (insert D Γ) (.or A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂b' : G3ip m₂ (insert (.or A B) (insert D Γ)) χ := by
              simpa [Finset.insert_comm] using h₂b
            rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂a with ⟨ka, hka⟩
            rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁w h₂b' with ⟨kb, hkb⟩
            exact ⟨max ka kb + 1, .impL hmem'
              (g3ip_mono_height (le_max_left _ _) hka)
              (g3ip_mono_height (le_max_right _ _) hkb)⟩
      | @orR2 m₁ _ A B h₁b =>
        have h₁full : G3ip (m₁ + 1) Γ (.or A B) := .orR2 h₁b
        cases h₂ with
        | ax hmem =>
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact ⟨m₁ + 1, h₁full⟩
          · exact ⟨0, .ax hmem'⟩
        | botL hmem =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · exact ⟨0, .botL hmem'⟩
        | @andR m₂ _ C D h₂a h₂b =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂a with ⟨ka, hka⟩
          rcases ihS (m₁ + 1) m₂ (by omega) Γ D h₁full h₂b with ⟨kb, hkb⟩
          exact ⟨max ka kb + 1, .andR
            (g3ip_mono_height (le_max_left _ _) hka)
            (g3ip_mono_height (le_max_right _ _) hkb)⟩
        | @andL1 m₂ _ C D _ hmem h₂' =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁w : G3ip (m₁ + 1) (insert C Γ) (.or A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂w : G3ip m₂ (insert (.or A B) (insert C Γ)) χ := by
              simpa [Finset.insert_comm] using h₂'
            rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) χ h₁w h₂w with ⟨k, hk⟩
            exact ⟨k + 1, .andL1 hmem' hk⟩
        | @andL2 m₂ _ C D _ hmem h₂' =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁w : G3ip (m₁ + 1) (insert D Γ) (.or A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂w : G3ip m₂ (insert (.or A B) (insert D Γ)) χ := by
              simpa [Finset.insert_comm] using h₂'
            rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁w h₂w with ⟨k, hk⟩
            exact ⟨k + 1, .andL2 hmem' hk⟩
        | @orR1 m₂ _ C D h₂' =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂' with ⟨k, hk⟩
          exact ⟨k + 1, .orR1 hk⟩
        | @orR2 m₂ _ C D h₂' =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ D h₁full h₂' with ⟨k, hk⟩
          exact ⟨k + 1, .orR2 hk⟩
        | @orL m₂ _ C D _ hmem h₂a h₂b =>
          have h₁a' : G3ip (m₁ + 1) (insert C Γ) (.or A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₁b' : G3ip (m₁ + 1) (insert D Γ) (.or A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₂a' : G3ip m₂ (insert (.or A B) (insert C Γ)) χ := by
            simpa [Finset.insert_comm] using h₂a
          have h₂b' : G3ip m₂ (insert (.or A B) (insert D Γ)) χ := by
            simpa [Finset.insert_comm] using h₂b
          rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) χ h₁a' h₂a' with ⟨ka, hka⟩
          rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁b' h₂b' with ⟨kb, hkb⟩
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
            exact cutSmall (by simp [formulaSize] at hsz; omega) ⟨m₁, h₁b⟩ ⟨kb, hkb⟩
          · exact ⟨max ka kb + 1, .orL hmem'
              (g3ip_mono_height (le_max_left _ _) hka)
              (g3ip_mono_height (le_max_right _ _) hkb)⟩
        | @impR m₂ _ C D h₂' =>
          have h₁w : G3ip (m₁ + 1) (insert C Γ) (.or A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₂w : G3ip m₂ (insert (.or A B) (insert C Γ)) D := by
            simpa [Finset.insert_comm] using h₂'
          rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) D h₁w h₂w with ⟨k, hk⟩
          exact ⟨k + 1, .impR hk⟩
        | @impL m₂ _ C D _ hmem h₂a h₂b =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁w : G3ip (m₁ + 1) (insert D Γ) (.or A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂b' : G3ip m₂ (insert (.or A B) (insert D Γ)) χ := by
              simpa [Finset.insert_comm] using h₂b
            rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂a with ⟨ka, hka⟩
            rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁w h₂b' with ⟨kb, hkb⟩
            exact ⟨max ka kb + 1, .impL hmem'
              (g3ip_mono_height (le_max_left _ _) hka)
              (g3ip_mono_height (le_max_right _ _) hkb)⟩
      | @impR m₁ _ A B h₁' =>
        have h₁full : G3ip (m₁ + 1) Γ (.imp A B) := .impR h₁'
        cases h₂ with
        | ax hmem =>
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact ⟨m₁ + 1, h₁full⟩
          · exact ⟨0, .ax hmem'⟩
        | botL hmem =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · exact ⟨0, .botL hmem'⟩
        | @andR m₂ _ C D h₂a h₂b =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂a with ⟨ka, hka⟩
          rcases ihS (m₁ + 1) m₂ (by omega) Γ D h₁full h₂b with ⟨kb, hkb⟩
          exact ⟨max ka kb + 1, .andR
            (g3ip_mono_height (le_max_left _ _) hka)
            (g3ip_mono_height (le_max_right _ _) hkb)⟩
        | @andL1 m₂ _ C D _ hmem h₂' =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁w : G3ip (m₁ + 1) (insert C Γ) (.imp A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂w : G3ip m₂ (insert (.imp A B) (insert C Γ)) χ := by
              simpa [Finset.insert_comm] using h₂'
            rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) χ h₁w h₂w with ⟨k, hk⟩
            exact ⟨k + 1, .andL1 hmem' hk⟩
        | @andL2 m₂ _ C D _ hmem h₂' =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁w : G3ip (m₁ + 1) (insert D Γ) (.imp A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂w : G3ip m₂ (insert (.imp A B) (insert D Γ)) χ := by
              simpa [Finset.insert_comm] using h₂'
            rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁w h₂w with ⟨k, hk⟩
            exact ⟨k + 1, .andL2 hmem' hk⟩
        | @orR1 m₂ _ C D h₂' =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂' with ⟨k, hk⟩
          exact ⟨k + 1, .orR1 hk⟩
        | @orR2 m₂ _ C D h₂' =>
          rcases ihS (m₁ + 1) m₂ (by omega) Γ D h₁full h₂' with ⟨k, hk⟩
          exact ⟨k + 1, .orR2 hk⟩
        | @orL m₂ _ C D _ hmem h₂a h₂b =>
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
          · have h₁a' : G3ip (m₁ + 1) (insert C Γ) (.imp A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₁b' : G3ip (m₁ + 1) (insert D Γ) (.imp A B) :=
              g3ip_weaken (Finset.subset_insert _ _) h₁full
            have h₂a' : G3ip m₂ (insert (.imp A B) (insert C Γ)) χ := by
              simpa [Finset.insert_comm] using h₂a
            have h₂b' : G3ip m₂ (insert (.imp A B) (insert D Γ)) χ := by
              simpa [Finset.insert_comm] using h₂b
            rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) χ h₁a' h₂a' with ⟨ka, hka⟩
            rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁b' h₂b' with ⟨kb, hkb⟩
            exact ⟨max ka kb + 1, .orL hmem'
              (g3ip_mono_height (le_max_left _ _) hka)
              (g3ip_mono_height (le_max_right _ _) hkb)⟩
        | @impR m₂ _ C D h₂' =>
          have h₁w : G3ip (m₁ + 1) (insert C Γ) (.imp A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₂w : G3ip m₂ (insert (.imp A B) (insert C Γ)) D := by
            simpa [Finset.insert_comm] using h₂'
          rcases ihS (m₁ + 1) m₂ (by omega) (insert C Γ) D h₁w h₂w with ⟨k, hk⟩
          exact ⟨k + 1, .impR hk⟩
        | @impL m₂ _ C D _ hmem h₂a h₂b =>
          have h₁w : G3ip (m₁ + 1) (insert D Γ) (.imp A B) :=
            g3ip_weaken (Finset.subset_insert _ _) h₁full
          have h₂b' : G3ip m₂ (insert (.imp A B) (insert D Γ)) χ := by
            simpa [Finset.insert_comm] using h₂b
          rcases ihS (m₁ + 1) m₂ (by omega) Γ C h₁full h₂a with ⟨ka, hka⟩
          rcases ihS (m₁ + 1) m₂ (by omega) (insert D Γ) χ h₁w h₂b' with ⟨kb, hkb⟩
          rcases Finset.mem_insert.mp hmem with heq | hmem'
          · cases heq
            have hB : G3ipProvable Γ B :=
              cutSmall (by simp [formulaSize] at hsz; omega) ⟨ka, hka⟩ ⟨m₁, h₁'⟩
            exact cutSmall (by simp [formulaSize] at hsz; omega) hB ⟨kb, hkb⟩
          · exact ⟨max ka kb + 1, .impL hmem'
              (g3ip_mono_height (le_max_left _ _) hka)
              (g3ip_mono_height (le_max_right _ _) hkb)⟩

/-- Cut admissibility in `G3ip`. -/
public theorem g3ip_cut {Atom : Type u} [DecidableEq Atom]
    {Γ : Finset (IPLFormula Atom)} {φ χ : IPLFormula Atom}
    (h₁ : G3ipProvable Γ φ) (h₂ : G3ipProvable (insert φ Γ) χ) : G3ipProvable Γ χ := by
  rcases h₁ with ⟨n₁, hn₁⟩
  rcases h₂ with ⟨n₂, hn₂⟩
  exact g3ip_cut_aux (formulaSize φ) φ le_rfl (n₁ + n₂) n₁ n₂ le_rfl Γ χ hn₁ hn₂

/-- Weakening for unindexed `G3ipProvable`. -/
public theorem g3ipProvable_weaken {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : Finset (IPLFormula Atom)} {φ : IPLFormula Atom}
    (hsub : Γ ⊆ Δ) (h : G3ipProvable Γ φ) : G3ipProvable Δ φ :=
  let ⟨n, hn⟩ := h
  ⟨n, g3ip_weaken hsub hn⟩

/-! ### Equivalence of `LJ` and `G3ip`, and Gentzen's Cut Admissibility for `LJ` -/

/-- Structural subset weakening in `LJ`: if every formula in `Γ` occurs in `Δ`, then `LJProof Γ χ`
lifts to `LJProof Δ χ`. -/
public theorem ljProof_weaken_subset {Atom : Type u}
    {Γ Δ : List (IPLFormula Atom)} {χ : Option (IPLFormula Atom)}
    (hsub : ∀ φ ∈ Γ, φ ∈ Δ) (h : LJProof Γ χ) : LJProof Δ χ := by
  -- Helper: weaken `Γ` to `Δ ++ Γ`
  have weakenAppend : ∀ (L₁ L₂ : List (IPLFormula Atom)) {χ'},
      LJProof L₂ χ' → LJProof (L₁ ++ L₂) χ' := by
    intro L₁ L₂ χ' h₂
    induction L₁ with
    | nil => exact h₂
    | cons a as ih => exact .wL ih
  -- Helper: remove duplicates from `Γ` when every element of `Γ` is in `Δ`
  have contractAll : ∀ (L : List (IPLFormula Atom)) {χ'},
      (∀ φ ∈ L, φ ∈ Δ) → LJProof (L ++ Δ) χ' → LJProof Δ χ' := by
    intro L
    induction L with
    | nil => intro _ _ h'; exact h'
    | cons a as ih =>
      intro χ' hmem h'
      have ha : a ∈ Δ := hmem a (List.mem_cons_self ..)
      rcases List.append_of_mem ha with ⟨Δ₁, Δ₂, rfl⟩
      have hperm₁ : (a :: (as ++ (Δ₁ ++ a :: Δ₂))).Perm (a :: a :: (as ++ (Δ₁ ++ Δ₂))) := by
        refine List.Perm.cons a ?_
        have hp1 : (as ++ (Δ₁ ++ a :: Δ₂)).Perm (a :: (as ++ (Δ₁ ++ Δ₂))) := by
          have hp2 : (Δ₁ ++ a :: Δ₂).Perm (a :: (Δ₁ ++ Δ₂)) := List.perm_middle
          exact (List.Perm.append_left as hp2).trans List.perm_middle
        exact hp1
      have hperm₂ : (a :: (as ++ (Δ₁ ++ Δ₂))).Perm (as ++ (Δ₁ ++ a :: Δ₂)) := by
        have hp2 : (a :: (Δ₁ ++ Δ₂)).Perm (Δ₁ ++ a :: Δ₂) := List.perm_middle.symm
        exact List.perm_middle.symm.trans (List.Perm.append_left as hp2)
      have hstep : LJProof (as ++ (Δ₁ ++ a :: Δ₂)) χ' :=
        .exch hperm₂ (.cL (.exch hperm₁ h'))
      exact ih (fun φ hφ ↦ hmem φ (List.mem_cons_of_mem _ hφ)) hstep
  have h1 : LJProof (Δ ++ Γ) χ := weakenAppend Δ Γ h
  have h2 : LJProof (Γ ++ Δ) χ := .exch List.perm_append_comm h1
  exact contractAll Γ hsub h2

/-- Helper translating `LJProof` to `G3ipProvable`. -/
private theorem ljProof_to_g3ip {Atom : Type u} [DecidableEq Atom]
    {Γ : List (IPLFormula Atom)} {Δ : Option (IPLFormula Atom)}
    (h : LJProof Γ Δ) :
    match Δ with
    | some φ => G3ipProvable Γ.toFinset φ
    | none => G3ipProvable Γ.toFinset .falsum := by
  have hsubCons : ∀ (a b : IPLFormula Atom) (L : List (IPLFormula Atom)),
      (a :: L).toFinset ⊆ insert a (b :: L).toFinset := by
    intro a b L x hx
    simp only [List.toFinset_cons, Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hx')
  have hsubAppendLeft : ∀ (a : IPLFormula Atom) (L₁ L₂ : List (IPLFormula Atom)),
      L₁.toFinset ⊆ (a :: (L₁ ++ L₂)).toFinset := by
    intro a L₁ L₂ x hx
    simp only [List.toFinset_cons, List.toFinset_append, Finset.mem_insert,
      Finset.mem_union] at hx ⊢
    exact Or.inr (Or.inl hx)
  have hsubAppendRight : ∀ (a b : IPLFormula Atom) (L₁ L₂ : List (IPLFormula Atom)),
      (b :: L₂).toFinset ⊆ insert b (a :: (L₁ ++ L₂)).toFinset := by
    intro a b L₁ L₂ x hx
    simp only [List.toFinset_cons, List.toFinset_append, Finset.mem_insert,
      Finset.mem_union] at hx ⊢
    rcases hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr hx'))
  induction h with
  | @wL φ Γ₀ Δ₀ _ ih =>
    cases Δ₀ with
    | none => exact g3ipProvable_weaken (by simp) ih
    | some ψ => exact g3ipProvable_weaken (by simp) ih
  | @wR Γ₀ φ _ ih =>
    exact g3ip_cut ih ⟨0, .botL (Finset.mem_insert_self ..)⟩
  | @cL φ Γ₀ Δ₀ _ ih =>
    have heq : (φ :: φ :: Γ₀).toFinset = (φ :: Γ₀).toFinset := by simp
    cases Δ₀ <;> simpa [heq] using ih
  | @exch Γ₀ Γ' Δ₀ hperm _ ih =>
    have heq : Γ'.toFinset = Γ₀.toFinset := Finset.ext fun x ↦ by simp [hperm.mem_iff]
    cases Δ₀ <;> simpa [heq] using ih
  | @andR Γ₀ φ ψ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨n₁, hn₁⟩
    rcases ih₂ with ⟨n₂, hn₂⟩
    exact ⟨max n₁ n₂ + 1, .andR
      (g3ip_mono_height (le_max_left _ _) hn₁)
      (g3ip_mono_height (le_max_right _ _) hn₂)⟩
  | @andL1 φ ψ Γ₀ Δ₀ _ ih =>
    cases Δ₀ with
    | none =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .andL1 (φ := φ) (ψ := ψ) (by simp) (g3ip_weaken (hsubCons _ _ _) hn)⟩
    | some χ =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .andL1 (φ := φ) (ψ := ψ) (by simp) (g3ip_weaken (hsubCons _ _ _) hn)⟩
  | @andL2 φ ψ Γ₀ Δ₀ _ ih =>
    cases Δ₀ with
    | none =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .andL2 (φ := φ) (ψ := ψ) (by simp) (g3ip_weaken (hsubCons _ _ _) hn)⟩
    | some χ =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .andL2 (φ := φ) (ψ := ψ) (by simp) (g3ip_weaken (hsubCons _ _ _) hn)⟩
  | @negR φ Γ₀ _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .impR (by simpa using hn)⟩
  | @orL φ ψ Γ₀ Δ₀ _ _ ih₁ ih₂ =>
    cases Δ₀ with
    | none =>
      rcases ih₁ with ⟨n₁, hn₁⟩
      rcases ih₂ with ⟨n₂, hn₂⟩
      exact ⟨max n₁ n₂ + 1, .orL (φ := φ) (ψ := ψ) (by simp)
        (g3ip_weaken (hsubCons _ _ _) (g3ip_mono_height (le_max_left _ _) hn₁))
        (g3ip_weaken (hsubCons _ _ _) (g3ip_mono_height (le_max_right _ _) hn₂))⟩
    | some χ =>
      rcases ih₁ with ⟨n₁, hn₁⟩
      rcases ih₂ with ⟨n₂, hn₂⟩
      exact ⟨max n₁ n₂ + 1, .orL (φ := φ) (ψ := ψ) (by simp)
        (g3ip_weaken (hsubCons _ _ _) (g3ip_mono_height (le_max_left _ _) hn₁))
        (g3ip_weaken (hsubCons _ _ _) (g3ip_mono_height (le_max_right _ _) hn₂))⟩
  | @orR1 Γ₀ φ ψ _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .orR1 hn⟩
  | @orR2 Γ₀ φ ψ _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .orR2 hn⟩
  | @negL φ Γ₀ _ ih =>
    rcases ih with ⟨n, hn⟩
    refine ⟨n + 1, .impL (φ := φ) (ψ := .falsum) (by simp) ?_ (.ax (Finset.mem_insert_self ..))⟩
    exact g3ip_weaken (by intro x hx; simp [hx]) hn
  | @impR φ ψ Γ₀ _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .impR (by simpa using hn)⟩
  | @impL φ ψ Γ₁ Γ₂ Δ₀ _ _ ih₁ ih₂ =>
    cases Δ₀ with
    | none =>
      rcases ih₁ with ⟨n₁, hn₁⟩
      rcases ih₂ with ⟨n₂, hn₂⟩
      exact ⟨max n₁ n₂ + 1, .impL (φ := φ) (ψ := ψ) (by simp)
        (g3ip_weaken (hsubAppendLeft _ _ _) (g3ip_mono_height (le_max_left _ _) hn₁))
        (g3ip_weaken (hsubAppendRight _ _ _ _) (g3ip_mono_height (le_max_right _ _) hn₂))⟩
    | some χ =>
      rcases ih₁ with ⟨n₁, hn₁⟩
      rcases ih₂ with ⟨n₂, hn₂⟩
      exact ⟨max n₁ n₂ + 1, .impL (φ := φ) (ψ := ψ) (by simp)
        (g3ip_weaken (hsubAppendLeft _ _ _) (g3ip_mono_height (le_max_left _ _) hn₁))
        (g3ip_weaken (hsubAppendRight _ _ _ _) (g3ip_mono_height (le_max_right _ _) hn₂))⟩
  | ax φ =>
    exact ⟨0, .ax (by simp)⟩
  | botL =>
    exact ⟨0, .botL (by simp)⟩

/-- Helper lifting context membership across inserting one formula. -/
private theorem mem_cons_of_mem_insert {Atom : Type u} [DecidableEq Atom]
    {Γ : Finset (IPLFormula Atom)} {L : List (IPLFormula Atom)}
    (hL : ∀ ψ ∈ Γ, ψ ∈ L) (a : IPLFormula Atom) :
    ∀ x ∈ insert a Γ, x ∈ a :: L := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (hL x hx')

/-- Helper projecting membership of `a :: L` back into `L` when `a ∈ L`. -/
private theorem mem_of_mem_cons_of_mem {Atom : Type u}
    {L : List (IPLFormula Atom)} {a : IPLFormula Atom} (ha : a ∈ L) :
    ∀ x ∈ a :: L, x ∈ L := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ha
  · exact hx'

/-- Helper translating `G3ip` to `LJProof`. -/
private theorem g3ip_to_ljProof {Atom : Type u} [DecidableEq Atom]
    {n : ℕ} {Γ : Finset (IPLFormula Atom)} {φ : IPLFormula Atom}
    (h : G3ip n Γ φ) :
    ∀ {L : List (IPLFormula Atom)}, (∀ ψ ∈ Γ, ψ ∈ L) → LJProof L (some φ) := by
  induction h with
  | @ax _ Γ₀ φ₀ hmem =>
    intro L hL
    exact ljProof_weaken_subset
      (fun ψ hψ ↦ by simp only [List.mem_singleton] at hψ; subst hψ; exact hL _ hmem) (.ax φ₀)
  | @botL _ Γ₀ φ₀ hmem =>
    intro L hL
    exact .wR (ljProof_weaken_subset
      (fun ψ hψ ↦ by simp only [List.mem_singleton] at hψ; subst hψ; exact hL _ hmem) .botL)
  | @andR _ Γ₀ φ₀ ψ₀ _ _ ih₁ ih₂ =>
    intro L hL
    exact .andR (ih₁ hL) (ih₂ hL)
  | @andL1 _ Γ₀ φ₀ ψ₀ χ₀ hmem _ ih =>
    intro L hL
    exact ljProof_weaken_subset (mem_of_mem_cons_of_mem (hL _ hmem))
      (.andL1 (ih (mem_cons_of_mem_insert hL φ₀)))
  | @andL2 _ Γ₀ φ₀ ψ₀ χ₀ hmem _ ih =>
    intro L hL
    exact ljProof_weaken_subset (mem_of_mem_cons_of_mem (hL _ hmem))
      (.andL2 (ih (mem_cons_of_mem_insert hL ψ₀)))
  | @orR1 _ Γ₀ φ₀ ψ₀ _ ih =>
    intro L hL
    exact .orR1 (ih hL)
  | @orR2 _ Γ₀ φ₀ ψ₀ _ ih =>
    intro L hL
    exact .orR2 (ih hL)
  | @orL _ Γ₀ φ₀ ψ₀ χ₀ hmem _ _ ih₁ ih₂ =>
    intro L hL
    exact ljProof_weaken_subset (mem_of_mem_cons_of_mem (hL _ hmem))
      (.orL (ih₁ (mem_cons_of_mem_insert hL φ₀)) (ih₂ (mem_cons_of_mem_insert hL ψ₀)))
  | @impR _ Γ₀ φ₀ ψ₀ _ ih =>
    intro L hL
    exact .impR (ih (mem_cons_of_mem_insert hL φ₀))
  | @impL _ Γ₀ φ₀ ψ₀ χ₀ hmem _ _ ih₁ ih₂ =>
    intro L hL
    exact ljProof_weaken_subset
      (fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hL _ hmem
        · rcases List.mem_append.mp hx' with h' | h' <;> exact h')
      (.impL (ih₁ hL) (ih₂ (mem_cons_of_mem_insert hL ψ₀)))

/-- Helper translating `G3ip` of `⊥` to `LJProof Γ none`. -/
private theorem g3ip_falsum_to_ljProof_none {Atom : Type u} [DecidableEq Atom]
    {n : ℕ} {Γ : Finset (IPLFormula Atom)} (h : G3ip n Γ .falsum) :
    ∀ {L : List (IPLFormula Atom)}, (∀ ψ ∈ Γ, ψ ∈ L) → LJProof L none := by
  have hgen : ∀ {m Γ' φ}, G3ip m Γ' φ → φ = .falsum →
      ∀ {L : List (IPLFormula Atom)}, (∀ ψ ∈ Γ', ψ ∈ L) → LJProof L none := by
    intro m Γ' φ h'
    induction h' with
    | @ax _ Γ₀ φ₀ hmem =>
      rintro rfl L hL
      exact ljProof_weaken_subset
        (fun ψ hψ ↦ by simp only [List.mem_singleton] at hψ; subst hψ; exact hL _ hmem) .botL
    | @botL _ Γ₀ φ₀ hmem =>
      rintro rfl L hL
      exact ljProof_weaken_subset
        (fun ψ hψ ↦ by simp only [List.mem_singleton] at hψ; subst hψ; exact hL _ hmem) .botL
    | andR _ _ => intro heq; cases heq
    | @andL1 _ Γ₀ φ₀ ψ₀ χ₀ hmem _ ih =>
      intro heq L hL
      exact ljProof_weaken_subset (mem_of_mem_cons_of_mem (hL _ hmem))
        (.andL1 (ih heq (mem_cons_of_mem_insert hL φ₀)))
    | @andL2 _ Γ₀ φ₀ ψ₀ χ₀ hmem _ ih =>
      intro heq L hL
      exact ljProof_weaken_subset (mem_of_mem_cons_of_mem (hL _ hmem))
        (.andL2 (ih heq (mem_cons_of_mem_insert hL ψ₀)))
    | orR1 _ => intro heq; cases heq
    | orR2 _ => intro heq; cases heq
    | @orL _ Γ₀ φ₀ ψ₀ χ₀ hmem _ _ ih₁ ih₂ =>
      intro heq L hL
      exact ljProof_weaken_subset (mem_of_mem_cons_of_mem (hL _ hmem))
        (.orL (ih₁ heq (mem_cons_of_mem_insert hL φ₀)) (ih₂ heq (mem_cons_of_mem_insert hL ψ₀)))
    | impR _ => intro heq; cases heq
    | @impL _ Γ₀ φ₀ ψ₀ χ₀ hmem h₁ _ _ ih₂ =>
      intro heq L hL
      exact ljProof_weaken_subset
        (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hL _ hmem
          · rcases List.mem_append.mp hx' with h' | h' <;> exact h')
        (.impL (g3ip_to_ljProof h₁ hL) (ih₂ heq (mem_cons_of_mem_insert hL ψ₀)))
  intro L hL
  exact hgen h rfl hL

/-- `LJ` provability of `Γ ▷ some φ` coincides with `G3ip` provability of `Γ.toFinset ▷ φ`. -/
public theorem ljProof_some_iff_g3ip {Atom : Type u} [DecidableEq Atom]
    {Γ : List (IPLFormula Atom)} {φ : IPLFormula Atom} :
    LJProof Γ (some φ) ↔ G3ipProvable Γ.toFinset φ := by
  constructor
  · exact ljProof_to_g3ip
  · intro ⟨n, hn⟩
    exact g3ip_to_ljProof hn (by intro ψ hψ; exact List.mem_toFinset.mp hψ)

/-- `LJ` provability of `Γ ▷ ∅` coincides with `G3ip` provability of `Γ.toFinset ▷ ⊥`. -/
public theorem ljProof_none_iff_g3ip {Atom : Type u} [DecidableEq Atom]
    {Γ : List (IPLFormula Atom)} :
    LJProof Γ none ↔ G3ipProvable Γ.toFinset .falsum := by
  constructor
  · exact ljProof_to_g3ip
  · intro ⟨n, hn⟩
    exact g3ip_falsum_to_ljProof_none hn (by intro ψ hψ; exact List.mem_toFinset.mp hψ)

/-- Gentzen's Cut Admissibility Theorem for `LJ` (`ex:ipl:lj`, `main.tex:257-260`). -/
public theorem lj_cut_admissible {Atom : Type u}
    {Δ Γ : List (IPLFormula Atom)} {φ : IPLFormula Atom} {χ : Option (IPLFormula Atom)}
    (h₁ : LJProof Δ (some φ)) (h₂ : LJProof (φ :: Γ) χ) : LJProof (Δ ++ Γ) χ := by
  classical
  have hsub₁ : Δ.toFinset ⊆ (Δ ++ Γ).toFinset := by
    intro x hx
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hx ⊢
    exact Or.inl hx
  have hsub₂ : (φ :: Γ).toFinset ⊆ insert φ (Δ ++ Γ).toFinset := by
    intro x hx
    simp only [List.toFinset_cons, List.toFinset_append, Finset.mem_insert,
      Finset.mem_union, List.mem_toFinset] at hx ⊢
    rcases hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hx')
  have hg₁ : G3ipProvable (Δ ++ Γ).toFinset φ :=
    g3ipProvable_weaken hsub₁ (ljProof_some_iff_g3ip.mp h₁)
  cases χ with
  | some ψ =>
    have hg₂ : G3ipProvable (insert φ (Δ ++ Γ).toFinset) ψ :=
      g3ipProvable_weaken hsub₂ (ljProof_some_iff_g3ip.mp h₂)
    exact ljProof_some_iff_g3ip.mpr (g3ip_cut hg₁ hg₂)
  | none =>
    have hg₂ : G3ipProvable (insert φ (Δ ++ Γ).toFinset) .falsum :=
      g3ipProvable_weaken hsub₂ (ljProof_none_iff_g3ip.mp h₂)
    exact ljProof_none_iff_g3ip.mpr (g3ip_cut hg₁ hg₂)

/-- Gentzen's `cut` rule is admissible in `ljCalculus` in the sense of Section 2 (`main.tex:254`,
`ex:ipl:lj`). -/
public theorem lj_cut_isAdmissibleIn {Atom : Type u} :
    IsAdmissibleIn (ljCutRule Atom) (ljCalculus Atom) := by
  rw [isAdmissibleIn_iff_isAdmissibleFor_provable, isAdmissibleFor_iff]
  intro ps s hstep hprems
  rcases hstep with ⟨Δ, Γ, φ, χ, rfl, rfl⟩
  have h₁ : LJProof Δ (some φ) :=
    provable_ljCalculus_iff.mp (hprems (Δ, some φ) (by simp))
  have h₂ : LJProof (φ :: Γ) χ :=
    provable_ljCalculus_iff.mp (hprems (φ :: Γ, χ) (by simp))
  exact provable_ljCalculus_iff.mpr (lj_cut_admissible h₁ h₂)

/-- Classical Boolean soundness of `G3ip` (useful for unprovability witnesses). -/
public theorem g3ip_sound_bool {Atom : Type u} [DecidableEq Atom]
    {Γ : Finset (IPLFormula Atom)} {φ : IPLFormula Atom}
    (h : G3ipProvable Γ φ) (v : Atom → Bool)
    (hΓ : ∀ ψ ∈ Γ, evalBool v ψ = true) : evalBool v φ = true := by
  rcases h with ⟨n, hn⟩
  induction hn with
  | ax hmem => exact hΓ _ hmem
  | botL hmem =>
    have := hΓ _ hmem
    simp [evalBool] at this
  | andR _ _ ih₁ ih₂ =>
    simp [evalBool, ih₁ hΓ, ih₂ hΓ]
  | andL1 hmem _ ih =>
    have hAB := hΓ _ hmem
    simp only [evalBool, Bool.and_eq_true] at hAB
    refine ih (fun ψ hψ ↦ ?_)
    rcases Finset.mem_insert.mp hψ with rfl | hψ'
    · exact hAB.1
    · exact hΓ ψ hψ'
  | andL2 hmem _ ih =>
    have hAB := hΓ _ hmem
    simp only [evalBool, Bool.and_eq_true] at hAB
    refine ih (fun ψ hψ ↦ ?_)
    rcases Finset.mem_insert.mp hψ with rfl | hψ'
    · exact hAB.2
    · exact hΓ ψ hψ'
  | orR1 _ ih =>
    simp [evalBool, ih hΓ]
  | orR2 _ ih =>
    simp [evalBool, ih hΓ]
  | orL hmem _ _ ih₁ ih₂ =>
    have hAB := hΓ _ hmem
    simp only [evalBool, Bool.or_eq_true] at hAB
    rcases hAB with hA | hB
    · refine ih₁ (fun ψ hψ ↦ ?_)
      rcases Finset.mem_insert.mp hψ with rfl | hψ'
      · exact hA
      · exact hΓ ψ hψ'
    · refine ih₂ (fun ψ hψ ↦ ?_)
      rcases Finset.mem_insert.mp hψ with rfl | hψ'
      · exact hB
      · exact hΓ ψ hψ'
  | @impR _ _ φ₀ ψ₀ _ ih =>
    simp only [evalBool, Bool.or_eq_true, Bool.not_eq_true']
    cases hφ : evalBool v φ₀
    · exact Or.inl rfl
    · refine Or.inr (ih (fun ψ hψ ↦ ?_))
      rcases Finset.mem_insert.mp hψ with rfl | hψ'
      · exact hφ
      · exact hΓ ψ hψ'
  | @impL _ _ φ₀ ψ₀ _ hmem _ _ ih₁ ih₂ =>
    have hAB := hΓ _ hmem
    have hA := ih₁ hΓ
    simp only [evalBool, hA, Bool.not_true, Bool.false_or] at hAB
    refine ih₂ (fun ψ hψ ↦ ?_)
    rcases Finset.mem_insert.mp hψ with rfl | hψ'
    · exact hAB
    · exact hΓ ψ hψ'

end Papers.arxiv_2301_02302
