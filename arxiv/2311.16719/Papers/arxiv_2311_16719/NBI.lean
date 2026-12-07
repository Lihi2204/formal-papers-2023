module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, Alexander V. Gheorghiu, David J.
   Pym, "Proof-theoretic Semantics for the Logic of Bunched Implications", arXiv:2311.16719
   (v2), https://arxiv.org/abs/2311.16719v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16719.Bunch

/-!
# Sequent-Style Natural Deduction System NBI and Cut Admissibility

Formalization of the natural deduction system `NBI` in sequent form from Section 2.1 (`sec:bi`)
of *Proof-theoretic Semantics for the Logic of Bunched Implications* (`arXiv:2311.16719v2`):
sequents `Sequent`, the derivability predicate `NBIProves` encoding all 19 rules of `NBI`,
structural helper rules, multi-occurrence substitution `BunchSubst` / `CtxSubst` yielding cut
admissibility `NBIProves.cut`, bunch-to-formula translation `Bunch.toFormula`, context residual
`CtxBunch.residual`, and contextual bottom elimination `NBIProves.botE_ctx` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2311_16719.Sequent`: BI sequents `Γ ▷ φ` pairing a formula bunch `ctx` and
  a conclusion formula `goal`.
- `Papers.arxiv_2311_16719.NBIProves`: inductive derivability `Γ ▷ φ` for the natural deduction
  calculus `NBI`.
- `Papers.arxiv_2311_16719.BunchSubst` and `Papers.arxiv_2311_16719.CtxSubst`: multi-occurrence
  leaf substitution relations used to prove `NBIProves.cut`.
- `Papers.arxiv_2311_16719.NBIProves.cut`: admissibility of the contextual cut rule.
- `Papers.arxiv_2311_16719.Bunch.toFormula`, `Papers.arxiv_2311_16719.CtxBunch.residual`,
  `Papers.arxiv_2311_16719.NBIProves.botE_ctx`: formula translation, context residual, and
  contextual bottom elimination.

## Source correspondence

- `manuscript.tex` (`def:sequent`, line 403): `Sequent`,
  `Sequent.Proves`.
- `fig:NBI` (line 414): `NBIProves`.
- `lem:cut-admissibility` (line 466): `NBIProves.cut`, `NBIProves.cut_leaf`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_16719

universe u v

/-! ### Sequents and the Natural Deduction Calculus NBI -/

/-- A BI sequent `Γ ▷ φ` consisting of a premise bunch `ctx` and a conclusion formula `goal`. -/
structure Sequent (At : Type u) where
  /-- Antecedent bunch of formulas. -/
  ctx : Bunch (BIFormula At)
  /-- Consequent formula. -/
  goal : BIFormula At
  deriving DecidableEq

namespace Sequent

/-- Default inhabited sequent `∅_+ ▷ ⊤`. -/
instance instInhabited {At : Type u} : Inhabited (Sequent At) := ⟨⟨.aunit, .top⟩⟩

end Sequent

/-- Derivability `Γ ▷ φ` in the sequential natural deduction system `NBI` over an atom type
`At`. -/
inductive NBIProves {At : Type u} : Bunch (BIFormula At) → BIFormula At → Prop
  /-- Axiom / identity rule: `φ ▷ φ`. -/
  | id (φ : BIFormula At) : NBIProves (.leaf φ) φ
  /-- Coherent exchange rule: if `Γ' ▷ φ` and `Γ ≡ Γ'`, then `Γ ▷ φ`. -/
  | exch {Γ Γ' : Bunch (BIFormula At)} {φ : BIFormula At} :
      NBIProves Γ' φ → Γ ≡ Γ' → NBIProves Γ φ
  /-- Additive weakening in a contextual bunch: if `C(Δ) ▷ φ`, then `C(Δ ; Δ') ▷ φ`. -/
  | weak (C : CtxBunch (BIFormula At)) {Δ : Bunch (BIFormula At)} (Δ' : Bunch (BIFormula At))
      {φ : BIFormula At} :
      NBIProves (C.plug Δ) φ → NBIProves (C.plug (.acomma Δ Δ')) φ
  /-- Additive contraction in a contextual bunch: if `C(Δ ; Δ) ▷ φ`, then `C(Δ) ▷ φ`. -/
  | cont (C : CtxBunch (BIFormula At)) {Δ : Bunch (BIFormula At)} {φ : BIFormula At} :
      NBIProves (C.plug (.acomma Δ Δ)) φ → NBIProves (C.plug Δ) φ
  /-- Multiplicative unit introduction: `∅_× ▷ ⊤*`. -/
  | mtopI : NBIProves .munit .mtop
  /-- Multiplicative unit elimination: from `C(∅_×) ▷ χ` and `Δ ▷ ⊤*`, infer `C(Δ) ▷ χ`. -/
  | mtopE (C : CtxBunch (BIFormula At)) {Δ : Bunch (BIFormula At)} {χ : BIFormula At} :
      NBIProves (C.plug .munit) χ → NBIProves Δ .mtop → NBIProves (C.plug Δ) χ
  /-- Magic wand introduction: from `Γ , φ ▷ ψ`, infer `Γ ▷ φ -* ψ`. -/
  | wandI {Γ : Bunch (BIFormula At)} {φ ψ : BIFormula At} :
      NBIProves (.mcomma Γ (.leaf φ)) ψ → NBIProves Γ (.wand φ ψ)
  /-- Magic wand elimination: from `Γ ▷ φ -* ψ` and `Δ ▷ φ`, infer `Γ , Δ ▷ ψ`. -/
  | wandE {Γ Δ : Bunch (BIFormula At)} {φ ψ : BIFormula At} :
      NBIProves Γ (.wand φ ψ) → NBIProves Δ φ → NBIProves (.mcomma Γ Δ) ψ
  /-- Multiplicative conjunction introduction: from `Γ ▷ φ` and `Δ ▷ ψ`, infer `Γ , Δ ▷ φ * ψ`. -/
  | mandI {Γ Δ : Bunch (BIFormula At)} {φ ψ : BIFormula At} :
      NBIProves Γ φ → NBIProves Δ ψ → NBIProves (.mcomma Γ Δ) (.mand φ ψ)
  /-- Multiplicative conjunction elimination: from `C(φ , ψ) ▷ χ` and `Δ ▷ φ * ψ`, infer
  `C(Δ) ▷ χ`. -/
  | mandE (C : CtxBunch (BIFormula At)) {Δ : Bunch (BIFormula At)} {φ ψ χ : BIFormula At} :
      NBIProves (C.plug (.mcomma (.leaf φ) (.leaf ψ))) χ →
        NBIProves Δ (.mand φ ψ) → NBIProves (C.plug Δ) χ
  /-- Additive truth introduction: `∅_+ ▷ ⊤`. -/
  | topI : NBIProves .aunit .top
  /-- Additive truth elimination: from `C(∅_+) ▷ χ` and `Δ ▷ ⊤`, infer `C(Δ) ▷ χ`. -/
  | topE (C : CtxBunch (BIFormula At)) {Δ : Bunch (BIFormula At)} {χ : BIFormula At} :
      NBIProves (C.plug .aunit) χ → NBIProves Δ .top → NBIProves (C.plug Δ) χ
  /-- Intuitionistic implication introduction: from `Γ ; φ ▷ ψ`, infer `Γ ▷ φ → ψ`. -/
  | impI {Γ : Bunch (BIFormula At)} {φ ψ : BIFormula At} :
      NBIProves (.acomma Γ (.leaf φ)) ψ → NBIProves Γ (.imp φ ψ)
  /-- Intuitionistic implication elimination: from `Γ ▷ φ → ψ` and `Δ ▷ φ`, infer
  `Γ ; Δ ▷ ψ`. -/
  | impE {Γ Δ : Bunch (BIFormula At)} {φ ψ : BIFormula At} :
      NBIProves Γ (.imp φ ψ) → NBIProves Δ φ → NBIProves (.acomma Γ Δ) ψ
  /-- Additive conjunction introduction: from `Γ ▷ φ` and `Δ ▷ ψ`, infer `Γ ; Δ ▷ φ ∧ ψ`. -/
  | andI {Γ Δ : Bunch (BIFormula At)} {φ ψ : BIFormula At} :
      NBIProves Γ φ → NBIProves Δ ψ → NBIProves (.acomma Γ Δ) (.and φ ψ)
  /-- Additive conjunction elimination: from `C(φ ; ψ) ▷ χ` and `Δ ▷ φ ∧ ψ`, infer
  `C(Δ) ▷ χ`. -/
  | andE (C : CtxBunch (BIFormula At)) {Δ : Bunch (BIFormula At)} {φ ψ χ : BIFormula At} :
      NBIProves (C.plug (.acomma (.leaf φ) (.leaf ψ))) χ →
        NBIProves Δ (.and φ ψ) → NBIProves (C.plug Δ) χ
  /-- Left additive disjunction introduction: from `Γ ▷ φ₁`, infer `Γ ▷ φ₁ ∨ φ₂`. -/
  | orIL {Γ : Bunch (BIFormula At)} {φ₁ φ₂ : BIFormula At} :
      NBIProves Γ φ₁ → NBIProves Γ (.or φ₁ φ₂)
  /-- Right additive disjunction introduction: from `Γ ▷ φ₂`, infer `Γ ▷ φ₁ ∨ φ₂`. -/
  | orIR {Γ : Bunch (BIFormula At)} {φ₁ φ₂ : BIFormula At} :
      NBIProves Γ φ₂ → NBIProves Γ (.or φ₁ φ₂)
  /-- Additive disjunction elimination: from `C(φ) ▷ χ`, `C(ψ) ▷ χ`, and `Δ ▷ φ ∨ ψ`, infer
  `C(Δ) ▷ χ`. -/
  | orE (C : CtxBunch (BIFormula At)) {Δ : Bunch (BIFormula At)} {φ ψ χ : BIFormula At} :
      NBIProves (C.plug (.leaf φ)) χ → NBIProves (C.plug (.leaf ψ)) χ →
        NBIProves Δ (.or φ ψ) → NBIProves (C.plug Δ) χ
  /-- Bottom elimination (ex falso quodlibet): from `Γ ▷ ⊥`, infer `Γ ▷ φ`. -/
  | botE {Γ : Bunch (BIFormula At)} (φ : BIFormula At) :
      NBIProves Γ .bot → NBIProves Γ φ

/-- Derivability of a `Sequent` in `NBI`. -/
abbrev Sequent.Proves {At : Type u} (s : Sequent At) : Prop :=
  NBIProves s.ctx s.goal

/-- Scoped notation `Γ ▷ φ` for `NBIProves Γ φ`. -/
scoped infix:25 " ▷ " => NBIProves

namespace NBIProves

variable {At : Type u}

/-- Symmetric form of exchange: if `Γ ▷ φ` and `Γ ≡ Γ'`, then `Γ' ▷ φ`. -/
theorem exch_symm {Γ Γ' : Bunch (BIFormula At)} {φ : BIFormula At}
    (h : Γ ▷ φ) (he : Γ ≡ Γ') : Γ' ▷ φ :=
  exch h he.symm

/-- Exchange inside a contextual bunch: if `C(Δ') ▷ φ` and `Δ ≡ Δ'`, then `C(Δ) ▷ φ`. -/
theorem exch_plug (C : CtxBunch (BIFormula At)) {Δ Δ' : Bunch (BIFormula At)} {φ : BIFormula At}
    (h : C.plug Δ' ▷ φ) (he : Δ ≡ Δ') : C.plug Δ ▷ φ :=
  exch h (BunchEquiv.cong C he)

/-- Top-level additive weakening keeping the derived bunch on the left: from `Γ ▷ φ`, infer
`Γ ; Δ ▷ φ`. -/
theorem weak_left {Γ : Bunch (BIFormula At)} (Δ : Bunch (BIFormula At)) {φ : BIFormula At}
    (h : Γ ▷ φ) : .acomma Γ Δ ▷ φ :=
  weak .hole Δ h

/-- Top-level additive weakening placing the derived bunch on the right: from `Δ ▷ φ`, infer
`Γ ; Δ ▷ φ`. -/
theorem weak_right (Γ : Bunch (BIFormula At)) {Δ : Bunch (BIFormula At)} {φ : BIFormula At}
    (h : Δ ▷ φ) : .acomma Γ Δ ▷ φ :=
  exch (weak .hole Γ h) (BunchEquiv.acomma_comm Γ Δ)

/-- Weakening from the additive unit: from `∅_+ ▷ φ`, infer `Γ ▷ φ`. -/
theorem weak_aunit (Γ : Bunch (BIFormula At)) {φ : BIFormula At}
    (h : (.aunit : Bunch (BIFormula At)) ▷ φ) : Γ ▷ φ :=
  exch (weak .hole Γ h) (BunchEquiv.aunit_acomma Γ).symm

/-- Top-level additive contraction: from `Γ ; Γ ▷ φ`, infer `Γ ▷ φ`. -/
theorem cont_hole {Γ : Bunch (BIFormula At)} {φ : BIFormula At}
    (h : .acomma Γ Γ ▷ φ) : Γ ▷ φ :=
  cont .hole h

end NBIProves

/-! ### Multi-Occurrence Substitution and Cut Admissibility -/

/-- Multi-occurrence leaf substitution `BunchSubst Δ x Γ Γ'`: `Γ'` is obtained from `Γ` by
replacing some (possibly zero) leaf occurrences of `x` with `Δ`. -/
inductive BunchSubst {X : Type u} (Δ : Bunch X) (x : X) : Bunch X → Bunch X → Prop
  /-- Keep a leaf `y` unchanged. -/
  | leaf (y : X) : BunchSubst Δ x (.leaf y) (.leaf y)
  /-- Replace a leaf occurrence `x` by `Δ`. -/
  | replace : BunchSubst Δ x (.leaf x) Δ
  /-- Keep the additive unit unchanged. -/
  | aunit : BunchSubst Δ x .aunit .aunit
  /-- Keep the multiplicative unit unchanged. -/
  | munit : BunchSubst Δ x .munit .munit
  /-- Substitute independently in both sides of an additive combination. -/
  | acomma {Γ₁ Γ₁' Γ₂ Γ₂' : Bunch X} :
      BunchSubst Δ x Γ₁ Γ₁' → BunchSubst Δ x Γ₂ Γ₂' →
      BunchSubst Δ x (.acomma Γ₁ Γ₂) (.acomma Γ₁' Γ₂')
  /-- Substitute independently in both sides of a multiplicative combination. -/
  | mcomma {Γ₁ Γ₁' Γ₂ Γ₂' : Bunch X} :
      BunchSubst Δ x Γ₁ Γ₁' → BunchSubst Δ x Γ₂ Γ₂' →
      BunchSubst Δ x (.mcomma Γ₁ Γ₂) (.mcomma Γ₁' Γ₂')

namespace BunchSubst

variable {X : Type u}

/-- Every bunch relates to itself under `BunchSubst` by leaving all leaves unchanged. -/
theorem refl (Δ : Bunch X) (x : X) (Γ : Bunch X) : BunchSubst Δ x Γ Γ := by
  induction Γ with
  | leaf y => exact .leaf y
  | aunit => exact .aunit
  | munit => exact .munit
  | acomma _ _ ih₁ ih₂ => exact .acomma ih₁ ih₂
  | mcomma _ _ ih₁ ih₂ => exact .mcomma ih₁ ih₂

/-- Reflexivity of `BunchSubst` with implicit arguments for tactic support. -/
@[refl]
theorem rfl' {Δ : Bunch X} {x : X} {Γ : Bunch X} : BunchSubst Δ x Γ Γ :=
  refl Δ x Γ

end BunchSubst

/-- Multi-occurrence leaf substitution `CtxSubst Δ x C C'` on contextual bunches: `C'` is
obtained from `C` by replacing some leaf occurrences of `x` in the side bunches of `C` with
`Δ`. -/
inductive CtxSubst {X : Type u} (Δ : Bunch X) (x : X) : CtxBunch X → CtxBunch X → Prop
  /-- The empty hole context is unchanged. -/
  | hole : CtxSubst Δ x .hole .hole
  /-- Substitute in an `acommaLeft` context. -/
  | acommaLeft {C C' : CtxBunch X} {Θ Θ' : Bunch X} :
      CtxSubst Δ x C C' → BunchSubst Δ x Θ Θ' →
      CtxSubst Δ x (.acommaLeft C Θ) (.acommaLeft C' Θ')
  /-- Substitute in an `acommaRight` context. -/
  | acommaRight {Γ Γ' : Bunch X} {C C' : CtxBunch X} :
      BunchSubst Δ x Γ Γ' → CtxSubst Δ x C C' →
      CtxSubst Δ x (.acommaRight Γ C) (.acommaRight Γ' C')
  /-- Substitute in a `mcommaLeft` context. -/
  | mcommaLeft {C C' : CtxBunch X} {Θ Θ' : Bunch X} :
      CtxSubst Δ x C C' → BunchSubst Δ x Θ Θ' →
      CtxSubst Δ x (.mcommaLeft C Θ) (.mcommaLeft C' Θ')
  /-- Substitute in a `mcommaRight` context. -/
  | mcommaRight {Γ Γ' : Bunch X} {C C' : CtxBunch X} :
      BunchSubst Δ x Γ Γ' → CtxSubst Δ x C C' →
      CtxSubst Δ x (.mcommaRight Γ C) (.mcommaRight Γ' C')

namespace CtxSubst

variable {X : Type u}

/-- Every contextual bunch relates to itself under `CtxSubst`. -/
theorem refl (Δ : Bunch X) (x : X) (C : CtxBunch X) : CtxSubst Δ x C C := by
  induction C with
  | hole => exact .hole
  | acommaLeft _ Θ ih => exact .acommaLeft ih (BunchSubst.refl Δ x Θ)
  | acommaRight Γ _ ih => exact .acommaRight (BunchSubst.refl Δ x Γ) ih
  | mcommaLeft _ Θ ih => exact .mcommaLeft ih (BunchSubst.refl Δ x Θ)
  | mcommaRight Γ _ ih => exact .mcommaRight (BunchSubst.refl Δ x Γ) ih

/-- Reflexivity of `CtxSubst` with implicit arguments for tactic support. -/
@[refl]
theorem rfl' {Δ : Bunch X} {x : X} {C : CtxBunch X} : CtxSubst Δ x C C :=
  refl Δ x C

end CtxSubst

namespace BunchSubst

variable {X : Type u}

/-- Compatibility of `BunchSubst` with plugging into contextual bunches. -/
theorem plug {Δ : Bunch X} {x : X} {C C' : CtxBunch X} {D D' : Bunch X}
    (hC : CtxSubst Δ x C C') (hD : BunchSubst Δ x D D') :
    BunchSubst Δ x (C.plug D) (C'.plug D') := by
  induction hC with
  | hole => exact hD
  | acommaLeft _ hΘ ih => exact .acomma ih hΘ
  | acommaRight hΓ _ ih => exact .acomma hΓ ih
  | mcommaLeft _ hΘ ih => exact .mcomma ih hΘ
  | mcommaRight hΓ _ ih => exact .mcomma hΓ ih

/-- Decomposition of `BunchSubst` on a plugged contextual bunch `C(D)` into a substituted
context `C'` and a substituted sub-bunch `D'`. -/
theorem plug_inv {Δ : Bunch X} {x : X} :
    ∀ {C : CtxBunch X} {D Θ : Bunch X},
      BunchSubst Δ x (C.plug D) Θ →
      ∃ C' D', CtxSubst Δ x C C' ∧ BunchSubst Δ x D D' ∧ Θ = C'.plug D'
  | .hole, _, Θ, h => ⟨.hole, Θ, .hole, h, rfl⟩
  | .acommaLeft C Θ₀, D, Θ, h => by
    cases h with
    | acomma h₁ h₂ =>
      obtain ⟨C', D', hC, hD, rfl⟩ := plug_inv h₁
      exact ⟨.acommaLeft C' _, D', .acommaLeft hC h₂, hD, rfl⟩
  | .acommaRight Γ₀ C, D, Θ, h => by
    cases h with
    | acomma h₁ h₂ =>
      obtain ⟨C', D', hC, hD, rfl⟩ := plug_inv h₂
      exact ⟨.acommaRight _ C', D', .acommaRight h₁ hC, hD, rfl⟩
  | .mcommaLeft C Θ₀, D, Θ, h => by
    cases h with
    | mcomma h₁ h₂ =>
      obtain ⟨C', D', hC, hD, rfl⟩ := plug_inv h₁
      exact ⟨.mcommaLeft C' _, D', .mcommaLeft hC h₂, hD, rfl⟩
  | .mcommaRight Γ₀ C, D, Θ, h => by
    cases h with
    | mcomma h₁ h₂ =>
      obtain ⟨C', D', hC, hD, rfl⟩ := plug_inv h₂
      exact ⟨.mcommaRight _ C', D', .mcommaRight h₁ hC, hD, rfl⟩

end BunchSubst

namespace BunchEquiv

variable {X : Type u}

/-- Mutual forward and backward lifting of `BunchSubst` across coherent equivalence `≡`. -/
theorem subst_both {Δ : Bunch X} {x : X} {Γ₁ Γ₂ : Bunch X} (h : Γ₁ ≡ Γ₂) :
    (∀ {Γ₁'}, BunchSubst Δ x Γ₁ Γ₁' → ∃ Γ₂', BunchSubst Δ x Γ₂ Γ₂' ∧ Γ₁' ≡ Γ₂') ∧
    (∀ {Γ₂'}, BunchSubst Δ x Γ₂ Γ₂' → ∃ Γ₁', BunchSubst Δ x Γ₁ Γ₁' ∧ Γ₁' ≡ Γ₂') := by
  induction h with
  | refl _ =>
    exact ⟨fun hsub => ⟨_, hsub, .refl _⟩, fun hsub => ⟨_, hsub, .refl _⟩⟩
  | symm _ ih =>
    refine ⟨fun hsub => ?_, fun hsub => ?_⟩
    · obtain ⟨Γ₁', h₁, he⟩ := ih.2 hsub
      exact ⟨Γ₁', h₁, he.symm⟩
    · obtain ⟨Γ₂', h₂, he⟩ := ih.1 hsub
      exact ⟨Γ₂', h₂, he.symm⟩
  | trans _ _ ih₁ ih₂ =>
    refine ⟨fun hsub => ?_, fun hsub => ?_⟩
    · obtain ⟨Γ₂', h₂, he₁⟩ := ih₁.1 hsub
      obtain ⟨Γ₃', h₃, he₂⟩ := ih₂.1 h₂
      exact ⟨Γ₃', h₃, he₁.trans he₂⟩
    · obtain ⟨Γ₂', h₂, he₂⟩ := ih₂.2 hsub
      obtain ⟨Γ₁', h₁, he₁⟩ := ih₁.2 h₂
      exact ⟨Γ₁', h₁, he₁.trans he₂⟩
  | acomma_assoc _ _ _ =>
    refine ⟨fun hsub => ?_, fun hsub => ?_⟩
    · cases hsub with
      | acomma h₁₂ h₃ =>
        cases h₁₂ with
        | acomma h₁ h₂ =>
          exact ⟨_, .acomma h₁ (.acomma h₂ h₃), .acomma_assoc _ _ _⟩
    · cases hsub with
      | acomma h₁ h₂₃ =>
        cases h₂₃ with
        | acomma h₂ h₃ =>
          exact ⟨_, .acomma (.acomma h₁ h₂) h₃, .acomma_assoc _ _ _⟩
  | acomma_comm _ _ =>
    refine ⟨fun hsub => ?_, fun hsub => ?_⟩
    · cases hsub with
      | acomma h₁ h₂ => exact ⟨_, .acomma h₂ h₁, .acomma_comm _ _⟩
    · cases hsub with
      | acomma h₂ h₁ => exact ⟨_, .acomma h₁ h₂, .acomma_comm _ _⟩
  | acomma_aunit _ =>
    refine ⟨fun hsub => ?_, fun hsub => ?_⟩
    · cases hsub with
      | acomma h₁ h₂ =>
        cases h₂
        exact ⟨_, h₁, .acomma_aunit _⟩
    · exact ⟨_, .acomma hsub .aunit, .acomma_aunit _⟩
  | mcomma_assoc _ _ _ =>
    refine ⟨fun hsub => ?_, fun hsub => ?_⟩
    · cases hsub with
      | mcomma h₁₂ h₃ =>
        cases h₁₂ with
        | mcomma h₁ h₂ =>
          exact ⟨_, .mcomma h₁ (.mcomma h₂ h₃), .mcomma_assoc _ _ _⟩
    · cases hsub with
      | mcomma h₁ h₂₃ =>
        cases h₂₃ with
        | mcomma h₂ h₃ =>
          exact ⟨_, .mcomma (.mcomma h₁ h₂) h₃, .mcomma_assoc _ _ _⟩
  | mcomma_comm _ _ =>
    refine ⟨fun hsub => ?_, fun hsub => ?_⟩
    · cases hsub with
      | mcomma h₁ h₂ => exact ⟨_, .mcomma h₂ h₁, .mcomma_comm _ _⟩
    · cases hsub with
      | mcomma h₂ h₁ => exact ⟨_, .mcomma h₁ h₂, .mcomma_comm _ _⟩
  | mcomma_munit _ =>
    refine ⟨fun hsub => ?_, fun hsub => ?_⟩
    · cases hsub with
      | mcomma h₁ h₂ =>
        cases h₂
        exact ⟨_, h₁, .mcomma_munit _⟩
    · exact ⟨_, .mcomma hsub .munit, .mcomma_munit _⟩
  | cong _ _ ih =>
    refine ⟨fun hsub => ?_, fun hsub => ?_⟩
    · obtain ⟨C', D₁', hC, hD₁, rfl⟩ := BunchSubst.plug_inv hsub
      obtain ⟨D₂', hD₂, he⟩ := ih.1 hD₁
      exact ⟨C'.plug D₂', BunchSubst.plug hC hD₂, .cong C' he⟩
    · obtain ⟨C', D₂', hC, hD₂, rfl⟩ := BunchSubst.plug_inv hsub
      obtain ⟨D₁', hD₁, he⟩ := ih.2 hD₂
      exact ⟨C'.plug D₁', BunchSubst.plug hC hD₁, .cong C' he⟩

/-- Forward lifting of `BunchSubst` across coherent equivalence `≡`. -/
theorem subst_forward {Δ : Bunch X} {x : X} {Γ₁ Γ₂ Γ₁' : Bunch X}
    (h : Γ₁ ≡ Γ₂) (hsub : BunchSubst Δ x Γ₁ Γ₁') :
    ∃ Γ₂', BunchSubst Δ x Γ₂ Γ₂' ∧ Γ₁' ≡ Γ₂' :=
  (subst_both h).1 hsub

/-- Backward lifting of `BunchSubst` across coherent equivalence `≡`. -/
theorem subst_backward {Δ : Bunch X} {x : X} {Γ₁ Γ₂ Γ₂' : Bunch X}
    (h : Γ₁ ≡ Γ₂) (hsub : BunchSubst Δ x Γ₂ Γ₂') :
    ∃ Γ₁', BunchSubst Δ x Γ₁ Γ₁' ∧ Γ₁' ≡ Γ₂' :=
  (subst_both h).2 hsub

end BunchEquiv

namespace NBIProves

variable {At : Type u}

/-- Generalized cut lemma via multi-occurrence leaf substitution: if `Δ ▷ χ`, `Γ ▷ φ`, and
`Γ'` arises from `Γ` by replacing a subset of leaf occurrences of `χ` with `Δ`, then
`Γ' ▷ φ`. -/
theorem cut_subst {Δ : Bunch (BIFormula At)} {χ : BIFormula At}
    (hΔ : Δ ▷ χ) {Γ Γ' : Bunch (BIFormula At)} {φ : BIFormula At}
    (hΓ : Γ ▷ φ) (hsub : BunchSubst Δ χ Γ Γ') : Γ' ▷ φ := by
  induction hΓ generalizing Γ' with
  | id ψ =>
    cases hsub with
    | leaf => exact .id ψ
    | replace => exact hΔ
  | exch _ he ih =>
    obtain ⟨Γ₁', hsub', he'⟩ := he.subst_forward hsub
    exact .exch (ih hsub') he'
  | weak C _ _ ih =>
    obtain ⟨C', E, hC, hE, rfl⟩ := BunchSubst.plug_inv hsub
    cases hE with
    | acomma hD hΔ' =>
      exact .weak C' _ (ih (BunchSubst.plug hC hD))
  | cont C _ ih =>
    obtain ⟨C', D', hC, hD, rfl⟩ := BunchSubst.plug_inv hsub
    exact .cont C' (ih (BunchSubst.plug hC (.acomma hD hD)))
  | mtopI =>
    cases hsub
    exact .mtopI
  | mtopE C _ _ ih₁ ih₂ =>
    obtain ⟨C', D', hC, hD, rfl⟩ := BunchSubst.plug_inv hsub
    exact .mtopE C' (ih₁ (BunchSubst.plug hC .munit)) (ih₂ hD)
  | wandI _ ih =>
    exact .wandI (ih (.mcomma hsub (.leaf _)))
  | wandE _ _ ih₁ ih₂ =>
    cases hsub with
    | mcomma h₁ h₂ => exact .wandE (ih₁ h₁) (ih₂ h₂)
  | mandI _ _ ih₁ ih₂ =>
    cases hsub with
    | mcomma h₁ h₂ => exact .mandI (ih₁ h₁) (ih₂ h₂)
  | mandE C _ _ ih₁ ih₂ =>
    obtain ⟨C', D', hC, hD, rfl⟩ := BunchSubst.plug_inv hsub
    exact .mandE C' (ih₁ (BunchSubst.plug hC (.mcomma (.leaf _) (.leaf _)))) (ih₂ hD)
  | topI =>
    cases hsub
    exact .topI
  | topE C _ _ ih₁ ih₂ =>
    obtain ⟨C', D', hC, hD, rfl⟩ := BunchSubst.plug_inv hsub
    exact .topE C' (ih₁ (BunchSubst.plug hC .aunit)) (ih₂ hD)
  | impI _ ih =>
    exact .impI (ih (.acomma hsub (.leaf _)))
  | impE _ _ ih₁ ih₂ =>
    cases hsub with
    | acomma h₁ h₂ => exact .impE (ih₁ h₁) (ih₂ h₂)
  | andI _ _ ih₁ ih₂ =>
    cases hsub with
    | acomma h₁ h₂ => exact .andI (ih₁ h₁) (ih₂ h₂)
  | andE C _ _ ih₁ ih₂ =>
    obtain ⟨C', D', hC, hD, rfl⟩ := BunchSubst.plug_inv hsub
    exact .andE C' (ih₁ (BunchSubst.plug hC (.acomma (.leaf _) (.leaf _)))) (ih₂ hD)
  | orIL _ ih =>
    exact .orIL (ih hsub)
  | orIR _ ih =>
    exact .orIR (ih hsub)
  | orE C _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨C', D', hC, hD, rfl⟩ := BunchSubst.plug_inv hsub
    exact .orE C' (ih₁ (BunchSubst.plug hC (.leaf _)))
      (ih₂ (BunchSubst.plug hC (.leaf _))) (ih₃ hD)
  | botE ψ _ ih =>
    exact .botE ψ (ih hsub)

/-- Cut admissibility in `NBI`: if `C(χ) ▷ φ` and `Δ ▷ χ`, then `C(Δ) ▷ φ`. -/
theorem cut (C : CtxBunch (BIFormula At)) {Δ : Bunch (BIFormula At)} {χ φ : BIFormula At}
    (hC : C.plug (.leaf χ) ▷ φ) (hΔ : Δ ▷ χ) : C.plug Δ ▷ φ :=
  cut_subst hΔ hC (BunchSubst.plug (CtxSubst.refl Δ χ C) .replace)

/-- Top-level leaf cut admissibility in `NBI`: if `χ ▷ φ` and `Δ ▷ χ`, then `Δ ▷ φ`. -/
theorem cut_leaf {Δ : Bunch (BIFormula At)} {χ φ : BIFormula At}
    (h₁ : .leaf χ ▷ φ) (h₂ : Δ ▷ χ) : Δ ▷ φ :=
  cut .hole h₁ h₂

end NBIProves

/-! ### Bunch Formula Translation, Residuals, and Contextual Bottom Elimination -/

namespace Bunch

variable {At : Type u}

/-- Translates a bunch of BI formulas into a single equivalent BI formula, mapping `∅_+` to `⊤`,
`∅_×` to `⊤*`, `;` to `∧`, and `,` to `*`. -/
def toFormula : Bunch (BIFormula At) → BIFormula At
  | .leaf φ => φ
  | .aunit => .top
  | .munit => .mtop
  | .acomma Γ Δ => .and Γ.toFormula Δ.toFormula
  | .mcomma Γ Δ => .mand Γ.toFormula Δ.toFormula

@[simp]
theorem toFormula_leaf (φ : BIFormula At) : (leaf φ).toFormula = φ := rfl

@[simp]
theorem toFormula_aunit : (aunit : Bunch (BIFormula At)).toFormula = .top := rfl

@[simp]
theorem toFormula_munit : (munit : Bunch (BIFormula At)).toFormula = .mtop := rfl

@[simp]
theorem toFormula_acomma (Γ Δ : Bunch (BIFormula At)) :
    (acomma Γ Δ).toFormula = .and Γ.toFormula Δ.toFormula := rfl

@[simp]
theorem toFormula_mcomma (Γ Δ : Bunch (BIFormula At)) :
    (mcomma Γ Δ).toFormula = .mand Γ.toFormula Δ.toFormula := rfl

end Bunch

namespace CtxBunch

variable {At : Type u}

/-- Residual formula `C \ χ` representing the antecedent-to-succedent currying of `C(·) ▷ χ`
onto the hole of `C`. -/
def residual : CtxBunch (BIFormula At) → BIFormula At → BIFormula At
  | .hole, χ => χ
  | .acommaLeft C Θ, χ => C.residual (.imp Θ.toFormula χ)
  | .acommaRight Γ C, χ => C.residual (.imp Γ.toFormula χ)
  | .mcommaLeft C Θ, χ => C.residual (.wand Θ.toFormula χ)
  | .mcommaRight Γ C, χ => C.residual (.wand Γ.toFormula χ)

@[simp]
theorem residual_hole (χ : BIFormula At) :
    (hole : CtxBunch (BIFormula At)).residual χ = χ := rfl

@[simp]
theorem residual_acommaLeft (C : CtxBunch (BIFormula At)) (Θ : Bunch (BIFormula At))
    (χ : BIFormula At) :
    (acommaLeft C Θ).residual χ = C.residual (.imp Θ.toFormula χ) := rfl

@[simp]
theorem residual_acommaRight (Γ : Bunch (BIFormula At)) (C : CtxBunch (BIFormula At))
    (χ : BIFormula At) :
    (acommaRight Γ C).residual χ = C.residual (.imp Γ.toFormula χ) := rfl

@[simp]
theorem residual_mcommaLeft (C : CtxBunch (BIFormula At)) (Θ : Bunch (BIFormula At))
    (χ : BIFormula At) :
    (mcommaLeft C Θ).residual χ = C.residual (.wand Θ.toFormula χ) := rfl

@[simp]
theorem residual_mcommaRight (Γ : Bunch (BIFormula At)) (C : CtxBunch (BIFormula At))
    (χ : BIFormula At) :
    (mcommaRight Γ C).residual χ = C.residual (.wand Γ.toFormula χ) := rfl

end CtxBunch

namespace NBIProves

variable {At : Type u}

/-- Every bunch derives its formula translation in `NBI`. -/
theorem toFormula (Γ : Bunch (BIFormula At)) : Γ ▷ Γ.toFormula := by
  induction Γ with
  | leaf φ => exact .id φ
  | aunit => exact .topI
  | munit => exact .mtopI
  | acomma _ _ ih₁ ih₂ => exact .andI ih₁ ih₂
  | mcomma _ _ ih₁ ih₂ => exact .mandI ih₁ ih₂

/-- Replacing a sub-bunch `Γ` by its formula translation `Γ.toFormula` preserves `NBI`
derivability. -/
theorem of_toFormula (C : CtxBunch (BIFormula At)) {Γ : Bunch (BIFormula At)}
    {χ : BIFormula At} (h : C.plug Γ ▷ χ) : C.plug (.leaf Γ.toFormula) ▷ χ := by
  induction Γ generalizing C with
  | leaf _ => exact h
  | aunit => exact .topE C h (.id .top)
  | munit => exact .mtopE C h (.id .mtop)
  | acomma Γ₁ Γ₂ ih₁ ih₂ =>
    have h₁ : (C.comp (.acommaLeft .hole Γ₂)).plug Γ₁ ▷ χ := by
      simpa using h
    have h₂ : (C.comp (.acommaRight (.leaf Γ₁.toFormula) .hole)).plug Γ₂ ▷ χ := by
      simpa using ih₁ (C.comp (.acommaLeft .hole Γ₂)) h₁
    have h₃ : C.plug (.acomma (.leaf Γ₁.toFormula) (.leaf Γ₂.toFormula)) ▷ χ := by
      simpa using ih₂ (C.comp (.acommaRight (.leaf Γ₁.toFormula) .hole)) h₂
    exact .andE C h₃ (.id (.and Γ₁.toFormula Γ₂.toFormula))
  | mcomma Γ₁ Γ₂ ih₁ ih₂ =>
    have h₁ : (C.comp (.mcommaLeft .hole Γ₂)).plug Γ₁ ▷ χ := by
      simpa using h
    have h₂ : (C.comp (.mcommaRight (.leaf Γ₁.toFormula) .hole)).plug Γ₂ ▷ χ := by
      simpa using ih₁ (C.comp (.mcommaLeft .hole Γ₂)) h₁
    have h₃ : C.plug (.mcomma (.leaf Γ₁.toFormula) (.leaf Γ₂.toFormula)) ▷ χ := by
      simpa using ih₂ (C.comp (.mcommaRight (.leaf Γ₁.toFormula) .hole)) h₂
    exact .mandE C h₃ (.id (.mand Γ₁.toFormula Γ₂.toFormula))

/-- Uncurrying from a contextual residual: if `Δ ▷ C.residual χ`, then `C(Δ) ▷ χ`. -/
theorem of_residual {C : CtxBunch (BIFormula At)} {Δ : Bunch (BIFormula At)} {χ : BIFormula At}
    (h : Δ ▷ C.residual χ) : C.plug Δ ▷ χ := by
  induction C generalizing χ with
  | hole => exact h
  | acommaLeft C Θ ih =>
    exact .impE (ih h) (toFormula Θ)
  | acommaRight Γ C ih =>
    exact .exch (.impE (ih h) (toFormula Γ)) (BunchEquiv.acomma_comm Γ (C.plug Δ))
  | mcommaLeft C Θ ih =>
    exact .wandE (ih h) (toFormula Θ)
  | mcommaRight Γ C ih =>
    exact .exch (.wandE (ih h) (toFormula Γ)) (BunchEquiv.mcomma_comm Γ (C.plug Δ))

/-- Currying into a contextual residual: if `C(Δ) ▷ χ`, then `Δ ▷ C.residual χ`. -/
theorem to_residual {C : CtxBunch (BIFormula At)} {Δ : Bunch (BIFormula At)} {χ : BIFormula At}
    (h : C.plug Δ ▷ χ) : Δ ▷ C.residual χ := by
  induction C generalizing χ with
  | hole => exact h
  | acommaLeft C Θ ih =>
    apply ih
    exact .impI (of_toFormula (.acommaRight (C.plug Δ) .hole) h)
  | acommaRight Γ C ih =>
    apply ih
    have hcomm : .acomma (C.plug Δ) Γ ▷ χ :=
      .exch h (BunchEquiv.acomma_comm (C.plug Δ) Γ)
    exact .impI (of_toFormula (.acommaRight (C.plug Δ) .hole) hcomm)
  | mcommaLeft C Θ ih =>
    apply ih
    exact .wandI (of_toFormula (.mcommaRight (C.plug Δ) .hole) h)
  | mcommaRight Γ C ih =>
    apply ih
    have hcomm : .mcomma (C.plug Δ) Γ ▷ χ :=
      .exch h (BunchEquiv.mcomma_comm (C.plug Δ) Γ)
    exact .wandI (of_toFormula (.mcommaRight (C.plug Δ) .hole) hcomm)

/-- Contextual residual characterization of `NBI` derivability: `C(Δ) ▷ χ ↔ Δ ▷ C.residual χ`. -/
theorem iff_residual (C : CtxBunch (BIFormula At)) (Δ : Bunch (BIFormula At))
    (χ : BIFormula At) : C.plug Δ ▷ χ ↔ Δ ▷ C.residual χ :=
  ⟨to_residual, of_residual⟩

/-- Contextual bottom elimination: if `Γ ▷ ⊥`, then `C(Γ) ▷ χ` for any contextual bunch `C`
and any formula `χ`. -/
theorem botE_ctx (C : CtxBunch (BIFormula At)) {Γ : Bunch (BIFormula At)} (χ : BIFormula At)
    (h : Γ ▷ .bot) : C.plug Γ ▷ χ :=
  of_residual (.botE (C.residual χ) h)

end NBIProves

end Papers.arxiv_2311_16719
