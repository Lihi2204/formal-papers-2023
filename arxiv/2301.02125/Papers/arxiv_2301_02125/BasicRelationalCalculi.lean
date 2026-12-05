module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v1,
   https://arxiv.org/abs/2301.02125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.RelationalCalculusCompleteness

import Mathlib.Tactic.FinCases

/-!
# Modal Relational Calculus $\mathrm{RK}$ and Basic Relational Calculi

Formalizes the simplified modal relational calculus $\mathrm{RK}$, the Section 5.3 data-constructor
condition and Example 5.14 (both for modal logic $K$ with its generated relational calculus and for
$\mathrm{RK}$), and faithfulness/adequacy of propositional encodings for basic relational calculi
from Section 5 of Alexander V. Gheorghiu and David J. Pym, *Defining Logical Systems via Algebraic
Constraints on Proofs* (`arXiv:2301.02125v1`). Companion boundary counterexamples are proved in
`RelationalCalculusCounterexamples.lean`.

## Main declarations

- Simplified modal relational calculus $\mathrm{RK}$ and data-constructor invertibility: `modalDia`,
  `modalAccAtom`, `modalSatCtx`, `modalSatForm`, `RKProves`, `RKProves.sound_meta`,
  `RKProves.to_g3c_modalK`, `rkProves_modalK_and_comm`, `rkProves_modalK_box_and`,
  `NoCommaModalCtx`, `NoSemiModalCtx`, `rkProves_commaL_iff`, `rkProves_semiR_iff`,
  `rkProves_dataConstructor_comma`, `rkProves_dataConstructor_semi`,
  `rkProves_commaR_unprovable`, `rkProves_semiL_unprovable`.
- Data-constructor condition and Example 5.14: `IsConjunctiveDataCtor`,
  `IsMultisetConjunctiveDataCtor`, `IsDisjunctiveDataCtor`, `IsMultisetDisjunctiveDataCtor`,
  `SatisfiesDataConstructorCondition`, `SatisfiesMultisetDataConstructorCondition`,
  `modalKG3c_satisfiesDataConstructorCondition`,
  `modalKR_satisfiesMultisetDataConstructorCondition`.
- Basic validity sequents and propositional encoding: `BasicValiditySequent`,
  `BasicValiditySequent.toMetaSequent`, `BasicEncoding`, `foldLeftCtx`, `foldRightCtx`,
  `BasicValiditySequent.encode`, `BasicRule`, `BasicRelationalCalculus`, `BasicRule.encode`,
  `BasicRelationalCalculus.encode`, `BasicRelationalCalculus.toConstraintCalculus`, `basicErgo`,
  `emptyHolds`, `BasicRule.IsWorldInvariant`, `BasicRelationalCalculus.IsWorldInvariant`,
  `basicRelationalCalculus_faithful`, `basicRelationalCalculus_adequate`,
  `basicRelationalCalculus_sound_complete_of_encoding`, `modalBasicEncoding`,
  `sampleBasicModalCalculus`, `sampleBasicModalCalculus_faithful_adequate`.

## Source correspondence

- `main.tex` (Section 5.2, Example 5.13 , Figure 7
  , and Section 5.3, Example 5.14): `modalDia`, `modalAccAtom`, `modalSatCtx`,
  `modalSatForm`, `RKProves`, `RKProves.sound_meta`, `RKProves.to_g3c_modalK`,
  `rkProves_modalK_and_comm`, `rkProves_modalK_box_and`, `NoCommaModalCtx`, `NoSemiModalCtx`,
  `rkProves_commaL_iff`, `rkProves_semiR_iff`, `rkProves_dataConstructor_comma`,
  `rkProves_dataConstructor_semi`, `rkProves_commaR_unprovable`, `rkProves_semiL_unprovable`.
- `main.tex` (Section 5.3, ,
  lines 1284–1296, data-constructor condition and Example 5.14): `IsConjunctiveDataCtor`,
  `IsMultisetConjunctiveDataCtor`, `IsDisjunctiveDataCtor`, `IsMultisetDisjunctiveDataCtor`,
  `SatisfiesDataConstructorCondition`, `SatisfiesMultisetDataConstructorCondition`,
  `modalKG3c_satisfiesDataConstructorCondition`,
  `modalKR_satisfiesMultisetDataConstructorCondition`.
- `main.tex` (Section 5.3, ,
  Definitions 5.15–5.17, Theorem 5.18 ):
  `BasicValiditySequent`, `BasicEncoding`, `foldLeftCtx`, `foldRightCtx`,
  `BasicValiditySequent.encode`, `BasicRule`, `BasicRelationalCalculus`, `BasicRule.encode`,
  `BasicRelationalCalculus.encode`, `BasicRelationalCalculus.toConstraintCalculus`,
  `basicRelationalCalculus_faithful`, `basicRelationalCalculus_adequate`,
  `basicRelationalCalculus_sound_complete_of_encoding`.

## Formalization Notes

- **Premise of $\bot_{\mathrm{R}}$ in Figure 7 (`arXiv:2301.02125v1`, Section 5.2, Figure 7
  )**: Rule $\bot_{\mathrm{R}}$ prints premise
  $\bot, \Pi \triangleright \Sigma, \bot$ for conclusion $\Pi \triangleright \Sigma, (x : \bot)$,
  which together with $\bot_{\mathrm{L}}$ derives $\emptyset \triangleright (x : \bot)$
  (`rkLitBotR_unsound` in `RelationalCalculusCounterexamples.lean`).
- **Right-comma and left-semicolon rules in Figure 7 for Example 5.14 (`arXiv:2301.02125v1`,
  Section 5.2, Figure 7 , and Section 5.3, Example 5.14, lines 1294–1296)**:
  Figure 7 omits right-comma $,_{\mathrm{R}}$ and left-semicolon $;_{\mathrm{L}}$ rules while
  permitting arbitrary meta-formulas $\Phi$ in $\mathrm{ax}$, so in `RKProves` the sequents
  $(x : p), (x : q) \triangleright (x : p \mathbin{,} q)$ and
  $(x : p \mathbin{;} q) \triangleright (x : p), (x : q)$ are unprovable despite the reflexive
  identity instances holding (`rkProves_commaR_unprovable`, `rkProves_semiL_unprovable`);
  `rkProves_dataConstructor_comma` and `rkProves_dataConstructor_semi` hold under
  `NoCommaModalCtx Δ` and `NoSemiModalCtx Γ` respectively, whereas the generated relational
  calculus `RelationalCalculusProves (modalKTheoryFull A V)` and `G3cProves` satisfy the
  data-constructor condition unconditionally (`modalKR_satisfiesMultisetDataConstructorCondition`,
  `modalKG3c_satisfiesDataConstructorCondition`).
- **World-invariance in propositional encoding adequacy (`arXiv:2301.02125v1`, Section 5.3,
  Definitions 5.16–5.17 and Theorem 5.18 )**: Adequacy of
  `BasicRelationalCalculus.encode` requires `BasicRelationalCalculus.IsWorldInvariant`
  (`nonWorldInvBasicCalc_not_adequate` in `RelationalCalculusCounterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w u₁ u₂ u₃

open FirstOrder Language Structure

/-! ### Simplified Modal Relational Calculus $\mathrm{RK}$ -/

section ModalRelationalCalculusRK

/-- Modal possibility `◇ φ := ¬ □ ¬ φ` in `basicModalAlphabet A`. -/
def modalDia {A : Type u} (φ : PropExpr (basicModalAlphabet A)) :
    PropExpr (basicModalAlphabet A) :=
  modalNeg (modalBox (modalNeg φ))

/-- Accessibility meta-atom `x R y` in `modalFusionLang A`. -/
def modalAccAtom {A : Type u} {V : Type w} (x y : V) : MetaFormula (modalFusionLang A) V :=
  .atom (L := modalFusionLang A) (FusionRel.frameRel ModalFrameRel.acc)
    ![.var (Sum.inl x), .var (Sum.inl y)]

/-- World-satisfaction meta-atom `(x : Γ)` in `modalFusionLang A`. -/
def modalSatCtx {A : Type u} {V : Type w} (x : V) (Γ : PropContext (basicModalAlphabet A)) :
    MetaFormula (modalFusionLang A) V :=
  satAtom (F := modalFrameLang) (.var x) Γ.toFusionTerm

/-- World-satisfaction meta-atom `(x : φ)` for an object modal formula `φ`. -/
def modalSatForm {A : Type u} {V : Type w} (x : V) (φ : PropExpr (basicModalAlphabet A)) :
    MetaFormula (modalFusionLang A) V :=
  modalSatCtx x (.form φ)

/-- Simplified modal relational calculus $\mathrm{RK}$: Negri's labelled sequent calculus for
normal modal logic $K$ with negation, conjunction, disjunction, necessity `□`, possibility `◇`,
and context constructors `,` and `;`. -/
inductive RKProves {A : Type u} {V : Type w} :
    Multiset (MetaFormula (modalFusionLang A) V) →
      Multiset (MetaFormula (modalFusionLang A) V) → Prop where
  /-- Axiom rule `Φ, Γ ▷ Δ, Φ`. -/
  | ax (φ : MetaFormula (modalFusionLang A) V)
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves (φ ::ₘ Γ) (φ ::ₘ Δ)
  /-- Falsum-left rule `⊥, Γ ▷ Δ`. -/
  | botL (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves (.bot ::ₘ Γ) Δ
  /-- Conjunction-left rule `(x : φ ∧ ψ), Γ ▷ Δ`. -/
  | andL (x : V) (φ ψ : PropExpr (basicModalAlphabet A))
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves (modalSatForm x φ ::ₘ modalSatForm x ψ ::ₘ Γ) Δ →
      RKProves (modalSatForm x (modalAnd φ ψ) ::ₘ Γ) Δ
  /-- Conjunction-right rule `Γ ▷ Δ, (x : φ ∧ ψ)`. -/
  | andR (x : V) (φ ψ : PropExpr (basicModalAlphabet A))
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves Γ (modalSatForm x φ ::ₘ Δ) →
      RKProves Γ (modalSatForm x ψ ::ₘ Δ) →
      RKProves Γ (modalSatForm x (modalAnd φ ψ) ::ₘ Δ)
  /-- Disjunction-left rule `(x : φ ∨ ψ), Γ ▷ Δ`. -/
  | orL (x : V) (φ ψ : PropExpr (basicModalAlphabet A))
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves (modalSatForm x φ ::ₘ Γ) Δ →
      RKProves (modalSatForm x ψ ::ₘ Γ) Δ →
      RKProves (modalSatForm x (modalOr φ ψ) ::ₘ Γ) Δ
  /-- Disjunction-right rule `Γ ▷ Δ, (x : φ ∨ ψ)`. -/
  | orR (x : V) (φ ψ : PropExpr (basicModalAlphabet A))
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves Γ (modalSatForm x φ ::ₘ modalSatForm x ψ ::ₘ Δ) →
      RKProves Γ (modalSatForm x (modalOr φ ψ) ::ₘ Δ)
  /-- Negation-left rule `(x : ¬ φ), Γ ▷ Δ`. -/
  | negL (x : V) (φ : PropExpr (basicModalAlphabet A))
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves Γ (modalSatForm x φ ::ₘ Δ) →
      RKProves (modalSatForm x (modalNeg φ) ::ₘ Γ) Δ
  /-- Negation-right rule `Γ ▷ Δ, (x : ¬ φ)`. -/
  | negR (x : V) (φ : PropExpr (basicModalAlphabet A))
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves (modalSatForm x φ ::ₘ Γ) Δ →
      RKProves Γ (modalSatForm x (modalNeg φ) ::ₘ Δ)
  /-- Necessity-left rule `(x : □ φ), xRy, Γ ▷ Δ`. -/
  | boxL (x y : V) (φ : PropExpr (basicModalAlphabet A))
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves (modalSatForm y φ ::ₘ modalSatForm x (modalBox φ) ::ₘ modalAccAtom x y ::ₘ Γ) Δ →
      RKProves (modalSatForm x (modalBox φ) ::ₘ modalAccAtom x y ::ₘ Γ) Δ
  /-- Necessity-right rule `Γ ▷ Δ, (x : □ φ)` with eigenvariable `y` fresh in
  `(Γ, (x : □ φ) ::ₘ Δ)`. -/
  | boxR (x y : V) (φ : PropExpr (basicModalAlphabet A))
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      y ∉ sequentFreeVars Γ (modalSatForm x (modalBox φ) ::ₘ Δ) →
      RKProves (modalAccAtom x y ::ₘ Γ) (modalSatForm y φ ::ₘ Δ) →
      RKProves Γ (modalSatForm x (modalBox φ) ::ₘ Δ)
  /-- Possibility-left rule `(x : ◇ φ), Γ ▷ Δ` with eigenvariable `y` fresh in
  `((x : ◇ φ) ::ₘ Γ, Δ)`. -/
  | diaL (x y : V) (φ : PropExpr (basicModalAlphabet A))
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      y ∉ sequentFreeVars (modalSatForm x (modalDia φ) ::ₘ Γ) Δ →
      RKProves (modalAccAtom x y ::ₘ modalSatForm y φ ::ₘ Γ) Δ →
      RKProves (modalSatForm x (modalDia φ) ::ₘ Γ) Δ
  /-- Possibility-right rule `xRy, Γ ▷ Δ, (x : ◇ φ)`. -/
  | diaR (x y : V) (φ : PropExpr (basicModalAlphabet A))
      (Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves (modalAccAtom x y ::ₘ Γ) (modalSatForm x (modalDia φ) ::ₘ modalSatForm y φ ::ₘ Δ) →
      RKProves (modalAccAtom x y ::ₘ Γ) (modalSatForm x (modalDia φ) ::ₘ Δ)
  /-- Conjunctive-context-left rule `(x : Γ , Γ'), Π ▷ Σ`. -/
  | commaL (x : V) (Γ Γ' : PropContext (basicModalAlphabet A))
      (L R : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves (modalSatCtx x Γ ::ₘ modalSatCtx x Γ' ::ₘ L) R →
      RKProves (modalSatCtx x (modalComma Γ Γ') ::ₘ L) R
  /-- Disjunctive-context-right rule `Π ▷ Σ, (x : Δ ; Δ')`. -/
  | semiR (x : V) (Δ Δ' : PropContext (basicModalAlphabet A))
      (L R : Multiset (MetaFormula (modalFusionLang A) V)) :
      RKProves L (modalSatCtx x Δ ::ₘ modalSatCtx x Δ' ::ₘ R) →
      RKProves L (modalSatCtx x (modalSemi Δ Δ') ::ₘ R)

private theorem realize_modalAccAtom_iff {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] (v : V → M) (x y : V) :
    (modalAccAtom (A := A) x y).Realize v Fin.elim0 ↔
      Structure.RelMap (L := modalFusionLang A) (FusionRel.frameRel ModalFrameRel.acc)
        ![v x, v y] := by
  simp only [modalAccAtom, BoundedMetaFormula.realize_atom]
  refine iff_of_eq (congrArg _ ?_)
  ext i; fin_cases i <;> rfl

private theorem realize_modalSatForm_iff {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] (v : V → M) (x : V)
    (φ : PropExpr (basicModalAlphabet A)) :
    (modalSatForm x φ).Realize v Fin.elim0 ↔
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![v x, (φ.toFusionTerm (F := modalFrameLang)).realize v] :=
  realize_satAtom_iff v x (.form φ)

private theorem toFusionTerm_expr_realize_eq {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] (φ : PropExpr (basicModalAlphabet A)) (v₁ v₂ : V → M) :
    (φ.toFusionTerm (F := modalFrameLang)).realize v₁ =
      (φ.toFusionTerm (F := modalFrameLang)).realize v₂ := by
  induction φ with
  | atom p =>
      change Structure.funMap (L := modalFusionLang A) _ _ =
        Structure.funMap (L := modalFusionLang A) _ _
      congr 1; exact funext fun i ↦ Fin.elim0 i
  | op o args ih =>
      change Structure.funMap (L := modalFusionLang A) _
          (fun i ↦ (args i).toFusionTerm.realize v₁) =
        Structure.funMap (L := modalFusionLang A) _
          (fun i ↦ (args i).toFusionTerm.realize v₂)
      congr 1; exact funext ih

private theorem toFusionTerm_expr_termVars_empty {A : Type u} {V : Type w}
    (φ : PropExpr (basicModalAlphabet A)) :
    termVars (φ.toFusionTerm (F := modalFrameLang) (α := V)) = ∅ := by
  induction φ with
  | atom p =>
      ext x
      change x ∈ ⋃ i : Fin 0, termVars (Fin.elim0 i) ↔ False
      simp
  | op o args ih =>
      ext x
      change x ∈ ⋃ i, termVars ((args i).toFusionTerm (F := modalFrameLang) (α := V)) ↔ False
      simp [ih]

private theorem rk_clauses_realize {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] (v : V → M)
    (hΩ : ∀ φ ∈ modalKTheory A V, φ.Realize v Fin.elim0) :
    (∀ (w : M) (φ ψ : PropExpr (basicModalAlphabet A)),
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, ((modalAnd φ ψ).toFusionTerm (F := modalFrameLang)).realize v] ↔
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (φ.toFusionTerm (F := modalFrameLang)).realize v] ∧
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (ψ.toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ (w : M) (φ ψ : PropExpr (basicModalAlphabet A)),
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, ((modalOr φ ψ).toFusionTerm (F := modalFrameLang)).realize v] ↔
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (φ.toFusionTerm (F := modalFrameLang)).realize v] ∨
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (ψ.toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ (w : M) (φ : PropExpr (basicModalAlphabet A)),
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, ((modalNeg φ).toFusionTerm (F := modalFrameLang)).realize v] ↔
      ¬ Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (φ.toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ (w : M) (φ : PropExpr (basicModalAlphabet A)),
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, ((modalBox φ).toFusionTerm (F := modalFrameLang)).realize v] ↔
      ∀ u, Structure.RelMap (L := modalFusionLang A)
          (FusionRel.frameRel ModalFrameRel.acc) ![w, u] →
        Structure.RelMap (L := modalFusionLang A) FusionRel.sat
          ![u, (φ.toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ (w : M) (Γ Γ' : PropContext (basicModalAlphabet A)),
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, ((modalComma Γ Γ').toFusionTerm (F := modalFrameLang)).realize v] ↔
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (Γ.toFusionTerm (F := modalFrameLang)).realize v] ∧
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (Γ'.toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ (w : M) (Δ Δ' : PropContext (basicModalAlphabet A)),
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, ((modalSemi Δ Δ').toFusionTerm (F := modalFrameLang)).realize v] ↔
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (Δ.toFusionTerm (F := modalFrameLang)).realize v] ∨
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (Δ'.toFusionTerm (F := modalFrameLang)).realize v]) := by
  have hsB : ∀ {k : ℕ} (xs : Fin k → M) (t₁ t₂ : (modalFusionLang A).Term (V ⊕ Fin k)),
      (modalSatB t₁ t₂).Realize v xs ↔ Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := fun xs t₁ t₂ ↦ by
    change Structure.RelMap (L := modalFusionLang A) FusionRel.sat
      (fun i ↦ (![t₁, t₂] i).realize (Sum.elim v xs)) ↔ _
    refine iff_of_eq (congrArg _ ?_); ext i; fin_cases i <;> rfl
  have haB : ∀ {k : ℕ} (xs : Fin k → M) (t₁ t₂ : (modalFusionLang A).Term (V ⊕ Fin k)),
      (modalAccB t₁ t₂).Realize v xs ↔ Structure.RelMap (L := modalFusionLang A)
        (FusionRel.frameRel ModalFrameRel.acc)
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := fun xs t₁ t₂ ↦ by
    change Structure.RelMap (L := modalFusionLang A) (FusionRel.frameRel ModalFrameRel.acc)
      (fun i ↦ (![t₁, t₂] i).realize (Sum.elim v xs)) ↔ _
    refine iff_of_eq (congrArg _ ?_); ext i; fin_cases i <;> rfl
  have r3 : ∀ {b : BoundedMetaFormula (modalFusionLang A) V 3},
      (BoundedMetaFormula.all (.all (.all b))).Realize v Fin.elim0 → ∀ w t₁ t₂ : M,
        b.Realize v (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 w) t₁) t₂) := fun hb w t₁ t₂ ↦
    (BoundedMetaFormula.realize_all _ _ _).mp ((BoundedMetaFormula.realize_all _ _ _).mp
      ((BoundedMetaFormula.realize_all _ _ _).mp hb w) t₁) t₂
  have r2 : ∀ {b : BoundedMetaFormula (modalFusionLang A) V 2},
      (BoundedMetaFormula.all (.all b)).Realize v Fin.elim0 → ∀ w t₁ : M,
        b.Realize v (Fin.snoc (Fin.snoc Fin.elim0 w) t₁) := fun hb w t₁ ↦
    (BoundedMetaFormula.realize_all _ _ _).mp ((BoundedMetaFormula.realize_all _ _ _).mp hb w) t₁
  have hm := @mem_modalKTheory_iff A V
  let rf (χ : PropExpr (basicModalAlphabet A)) : M :=
    (χ.toFusionTerm (F := modalFrameLang)).realize v
  let rc (C : PropContext (basicModalAlphabet A)) : M :=
    (C.toFusionTerm (F := modalFrameLang)).realize v
  refine ⟨fun w φ ψ ↦ ?_, fun w φ ψ ↦ ?_, fun w φ ↦ ?_, fun w φ ↦ ?_, fun w Γ Γ' ↦ ?_,
    fun w Δ Δ' ↦ ?_⟩
  · have h1 := r3 (hΩ (modalKAndFwd A V) (hm.mpr (by simp))) w (rf φ) (rf ψ)
    have h2 := r3 (hΩ (modalKAndBwd A V) (hm.mpr (by simp))) w (rf φ) (rf ψ)
    have ht : ((modalAnd φ ψ).toFusionTerm (F := modalFrameLang)).realize v =
        (modalOpTerm (A := A) .and ![modalBVar 1, modalBVar 2]).realize
          (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 w) (rf φ)) (rf ψ))) := by
      change Structure.funMap _ _ = Structure.funMap _ _; congr 1; ext i; fin_cases i <;> rfl
    rw [ht]; exact ⟨fun h ↦ ⟨(hsB _ _ _).mp (h1 ((hsB _ _ _).mpr h)).1,
        (hsB _ _ _).mp (h1 ((hsB _ _ _).mpr h)).2⟩,
      fun ⟨hl, hr⟩ ↦ (hsB _ _ _).mp (h2 ⟨(hsB _ _ _).mpr hl, (hsB _ _ _).mpr hr⟩)⟩
  · have h1 := r3 (hΩ (modalKOrFwd A V) (hm.mpr (by simp))) w (rf φ) (rf ψ)
    have h2 := r3 (hΩ (modalKOrBwd A V) (hm.mpr (by simp))) w (rf φ) (rf ψ)
    have ht : ((modalOr φ ψ).toFusionTerm (F := modalFrameLang)).realize v =
        (modalOpTerm (A := A) .or ![modalBVar 1, modalBVar 2]).realize
          (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 w) (rf φ)) (rf ψ))) := by
      change Structure.funMap _ _ = Structure.funMap _ _; congr 1; ext i; fin_cases i <;> rfl
    rw [ht]; exact ⟨fun h ↦ (h1 ((hsB _ _ _).mpr h)).imp (hsB _ _ _).mp (hsB _ _ _).mp,
      fun h ↦ (hsB _ _ _).mp (h2 (h.imp (hsB _ _ _).mpr (hsB _ _ _).mpr))⟩
  · have h1 := r2 (hΩ (modalKNegFwd A V) (hm.mpr (by simp))) w (rf φ)
    have h2 := r2 (hΩ (modalKNegBwd A V) (hm.mpr (by simp))) w (rf φ)
    have ht : ((modalNeg φ).toFusionTerm (F := modalFrameLang)).realize v =
        (modalOpTerm (A := A) .neg ![modalBVar 1]).realize
          (Sum.elim v (Fin.snoc (Fin.snoc Fin.elim0 w) (rf φ))) := by
      change Structure.funMap _ _ = Structure.funMap _ _; congr 1; ext i; fin_cases i; rfl
    rw [ht]; exact ⟨fun h hn ↦ h1 ((hsB _ _ _).mpr h) ((hsB _ _ _).mpr hn),
      fun hn ↦ (hsB _ _ _).mp (h2 fun h ↦ hn ((hsB _ _ _).mp h))⟩
  · have h1 := r2 (hΩ (modalKBoxFwd A V) (hm.mpr (by simp))) w (rf φ)
    have h2 := r2 (hΩ (modalKBoxBwd A V) (hm.mpr (by simp))) w (rf φ)
    have ht : ((modalBox φ).toFusionTerm (F := modalFrameLang)).realize v =
        (modalOpTerm (A := A) .box ![modalBVar 1]).realize
          (Sum.elim v (Fin.snoc (Fin.snoc Fin.elim0 w) (rf φ))) := by
      change Structure.funMap _ _ = Structure.funMap _ _; congr 1; ext i; fin_cases i; rfl
    rw [ht]; exact ⟨fun h u hu ↦ (hsB _ _ _).mp (h1 ((hsB _ _ _).mpr h) u ((haB _ _ _).mpr hu)),
      fun hall ↦ (hsB _ _ _).mp (h2 fun u hu ↦ (hsB _ _ _).mpr (hall u ((haB _ _ _).mp hu)))⟩
  · have h1 := r3 (hΩ (modalKCommaFwd A V) (hm.mpr (by simp))) w (rc Γ) (rc Γ')
    have h2 := r3 (hΩ (modalKCommaBwd A V) (hm.mpr (by simp))) w (rc Γ) (rc Γ')
    have ht : ((modalComma Γ Γ').toFusionTerm (F := modalFrameLang)).realize v =
        (modalCtorTerm (A := A) .comma ![modalBVar 1, modalBVar 2]).realize
          (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 w) (rc Γ)) (rc Γ'))) := by
      change Structure.funMap _ _ = Structure.funMap _ _; congr 1; ext i; fin_cases i <;> rfl
    rw [ht]; exact ⟨fun h ↦ ⟨(hsB _ _ _).mp (h1 ((hsB _ _ _).mpr h)).1,
        (hsB _ _ _).mp (h1 ((hsB _ _ _).mpr h)).2⟩,
      fun ⟨hl, hr⟩ ↦ (hsB _ _ _).mp (h2 ⟨(hsB _ _ _).mpr hl, (hsB _ _ _).mpr hr⟩)⟩
  · have h1 := r3 (hΩ (modalKSemiFwd A V) (hm.mpr (by simp))) w (rc Δ) (rc Δ')
    have h2 := r3 (hΩ (modalKSemiBwd A V) (hm.mpr (by simp))) w (rc Δ) (rc Δ')
    have ht : ((modalSemi Δ Δ').toFusionTerm (F := modalFrameLang)).realize v =
        (modalCtorTerm (A := A) .semi ![modalBVar 1, modalBVar 2]).realize
          (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 w) (rc Δ)) (rc Δ'))) := by
      change Structure.funMap _ _ = Structure.funMap _ _; congr 1; ext i; fin_cases i <;> rfl
    rw [ht]; exact ⟨fun h ↦ (h1 ((hsB _ _ _).mpr h)).imp (hsB _ _ _).mp (hsB _ _ _).mp,
      fun h ↦ (hsB _ _ _).mp (h2 (h.imp (hsB _ _ _).mpr (hsB _ _ _).mpr))⟩

/-- Soundness of the simplified modal relational calculus $\mathrm{RK}$ with respect to
`modalKTheory A V`: every `RKProves Γ Δ` sequent is a meta-consequence of `modalKTheory A V + Γ`. -/
theorem RKProves.sound_meta {A : Type u} {V : Type w}
    {Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)} (h : RKProves Γ Δ) :
    MetaConsequence (modalKTheory A V + Γ) Δ := by
  rw [metaConsequence_def]; intro M _ _ v hv
  have hΩ_all : ∀ (v' : V → M) (χ : MetaFormula (modalFusionLang A) V),
      χ ∈ modalKTheory A V → χ.Realize v' Fin.elim0 := fun v' χ hχ ↦
    (BoundedMetaFormula.realize_congr_freeVars χ (fun z hz ↦ by
      have hsent := modalKTheoryFull_sentences χ (Multiset.mem_add.mpr (Or.inl hχ))
      rw [hsent] at hz; exact False.elim hz) Fin.elim0).mpr
      (hv χ (Multiset.mem_add.mpr (Or.inl hχ)))
  have hupd : ∀ [DecidableEq V] (v' : V → M) (y : V) (u : M)
      (χ : MetaFormula (modalFusionLang A) V), y ∉ χ.freeVars →
      (χ.Realize (Function.update v' y u) Fin.elim0 ↔ χ.Realize v' Fin.elim0) :=
    fun v' y u χ hχ ↦ BoundedMetaFormula.realize_congr_freeVars χ
      (fun z hz ↦ Function.update_of_ne (fun heq ↦ hχ (by rwa [← heq])) u v') Fin.elim0
  have hmain : ∀ {L R : Multiset (MetaFormula (modalFusionLang A) V)}, RKProves L R →
      ∀ (v' : V → M), (∀ χ ∈ L, χ.Realize v' Fin.elim0) → ∃ ψ ∈ R, ψ.Realize v' Fin.elim0 := by
    intro L R hp; induction hp with
    | ax φ _ _ =>
        intro v' hv'; exact ⟨φ, Multiset.mem_cons_self _ _, hv' φ (Multiset.mem_cons_self _ _)⟩
    | botL _ _ => intro v' hv'; exact False.elim (hv' .bot (Multiset.mem_cons_self _ _))
    | andL x φ ψ L' R' _ ih =>
        intro v' hv'
        have hsat := ((rk_clauses_realize v' (hΩ_all v')).1 (v' x) φ ψ).mp
          ((realize_modalSatForm_iff v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
          (· ▸ (realize_modalSatForm_iff v' x φ).mpr hsat.1) fun hχ ↦ (Multiset.mem_cons.mp hχ).elim
          (· ▸ (realize_modalSatForm_iff v' x ψ).mpr hsat.2)
          fun h ↦ hv' χ (Multiset.mem_cons_of_mem h)
    | andR x φ ψ L' R' _ _ ih₁ ih₂ =>
        intro v' hv'; have hc := rk_clauses_realize v' (hΩ_all v')
        rcases ih₁ v' hv' with ⟨χ, hχ, hχs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · rcases ih₂ v' hv' with ⟨η, hη, hηs⟩
          exact (Multiset.mem_cons.mp hη).elim (fun h ↦ ⟨_, Multiset.mem_cons_self _ _,
            (realize_modalSatForm_iff v' x _).mpr ((hc.1 (v' x) φ ψ).mpr
              ⟨(realize_modalSatForm_iff v' x φ).mp hχs,
               (realize_modalSatForm_iff v' x ψ).mp (h ▸ hηs)⟩)⟩)
            (⟨η, Multiset.mem_cons_of_mem ·, hηs⟩)
        · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hχs⟩
    | orL x φ ψ L' R' _ _ ih₁ ih₂ =>
        intro v' hv'
        rcases ((rk_clauses_realize v' (hΩ_all v')).2.1 (v' x) φ ψ).mp
            ((realize_modalSatForm_iff v' x _).mp (hv' _ (Multiset.mem_cons_self _ _))) with h1 | h2
        · exact ih₁ v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (· ▸ (realize_modalSatForm_iff v' x φ).mpr h1) (hv' χ ∘ Multiset.mem_cons_of_mem)
        · exact ih₂ v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (· ▸ (realize_modalSatForm_iff v' x ψ).mpr h2) (hv' χ ∘ Multiset.mem_cons_of_mem)
    | orR x φ ψ L' R' _ ih =>
        intro v' hv'; have hc := rk_clauses_realize v' (hΩ_all v')
        rcases ih v' hv' with ⟨χ, hχ, hχs⟩
        refine (Multiset.mem_cons.mp hχ).elim (fun h ↦ ⟨_, Multiset.mem_cons_self _ _,
          (realize_modalSatForm_iff v' x _).mpr ((hc.2.1 (v' x) φ ψ).mpr
            (Or.inl ((realize_modalSatForm_iff v' x φ).mp (h ▸ hχs))))⟩) fun hχ ↦
          (Multiset.mem_cons.mp hχ).elim (fun h ↦ ⟨_, Multiset.mem_cons_self _ _,
            (realize_modalSatForm_iff v' x _).mpr ((hc.2.1 (v' x) φ ψ).mpr
              (Or.inr ((realize_modalSatForm_iff v' x ψ).mp (h ▸ hχs))))⟩)
            (⟨χ, Multiset.mem_cons_of_mem ·, hχs⟩)
    | negL x φ L' R' _ ih =>
        intro v' hv'
        have hneg := ((rk_clauses_realize v' (hΩ_all v')).2.2.1 (v' x) φ).mp
          ((realize_modalSatForm_iff v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        rcases ih v' (fun χ hχ ↦ hv' χ (Multiset.mem_cons_of_mem hχ)) with ⟨χ, hχ, hχs⟩
        exact (Multiset.mem_cons.mp hχ).elim
          (fun h ↦ False.elim (hneg ((realize_modalSatForm_iff v' x φ).mp (h ▸ hχs)))) (⟨χ, ·, hχs⟩)
    | negR x φ L' R' _ ih =>
        intro v' hv'; have hc := rk_clauses_realize v' (hΩ_all v')
        by_cases hφ : (modalSatForm x φ).Realize v' Fin.elim0
        · rcases ih v' (fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim (· ▸ hφ) (hv' χ)) with
            ⟨χ, hχ, hχs⟩; exact ⟨χ, Multiset.mem_cons_of_mem hχ, hχs⟩
        · exact ⟨_, Multiset.mem_cons_self _ _, (realize_modalSatForm_iff v' x _).mpr
            ((hc.2.2.1 (v' x) φ).mpr fun h ↦ hφ ((realize_modalSatForm_iff v' x φ).mpr h))⟩
    | boxL x y φ L' R' _ ih =>
        intro v' hv'
        have hbox := ((rk_clauses_realize v' (hΩ_all v')).2.2.2.1 (v' x) φ).mp
          ((realize_modalSatForm_iff v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        have hacc := (realize_modalAccAtom_iff v' x y).mp
          (hv' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
        exact ih v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
          (· ▸ (realize_modalSatForm_iff v' y φ).mpr (hbox (v' y) hacc)) (hv' χ)
    | boxR x y φ L' R' hy _ ih =>
        intro v' hv'; have hc := rk_clauses_realize v' (hΩ_all v')
        by_cases hR : ∃ ψ ∈ R', ψ.Realize v' Fin.elim0
        · rcases hR with ⟨ψ, hψ, hψs⟩; exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hψs⟩
        · push Not at hR; classical
          refine ⟨_, Multiset.mem_cons_self _ _, (realize_modalSatForm_iff v' x _).mpr
            ((hc.2.2.2.1 (v' x) φ).mpr fun u hu ↦ ?_)⟩
          have hxy : x ≠ y := fun heq ↦ hy (heq ▸ Or.inr ⟨modalSatForm x (modalBox φ),
            Multiset.mem_cons_self _ _, Set.mem_iUnion.mpr ⟨0, by change x ∈ ({x} : Set V); rfl⟩⟩)
          have hv_upd : ∀ χ ∈ modalAccAtom x y ::ₘ L',
              χ.Realize (Function.update v' y u) Fin.elim0 := fun χ hχ ↦
            (Multiset.mem_cons.mp hχ).elim (fun h ↦ h ▸ by
              rwa [realize_modalAccAtom_iff, Function.update_of_ne hxy, Function.update_self])
              fun h ↦ (hupd v' y u χ fun hz ↦ hy (Or.inl ⟨χ, h, hz⟩)).mpr (hv' χ h)
          rcases ih (Function.update v' y u) hv_upd with ⟨ψ, hψ, hψs⟩
          exact (Multiset.mem_cons.mp hψ).elim (fun h ↦ by
            have h' := (realize_modalSatForm_iff _ y φ).mp (h ▸ hψs)
            rwa [Function.update_self, toFusionTerm_expr_realize_eq φ _ v'] at h') fun h ↦
            False.elim (hR ψ h ((hupd v' y u ψ fun hz ↦ hy
              (Or.inr ⟨ψ, Multiset.mem_cons_of_mem h, hz⟩)).mp hψs))
    | diaL x y φ L' R' hy _ ih =>
        intro v' hv'; have hc := rk_clauses_realize v' (hΩ_all v'); classical
        have hdia := (realize_modalSatForm_iff v' x _).mp (hv' _ (Multiset.mem_cons_self _ _))
        rw [modalDia, hc.2.2.1, hc.2.2.2.1] at hdia; push Not at hdia
        rcases hdia with ⟨u, hu, hnu⟩; rw [hc.2.2.1, not_not] at hnu
        have hxy : x ≠ y := fun heq ↦ hy (heq ▸ Or.inl ⟨modalSatForm x (modalDia φ),
          Multiset.mem_cons_self _ _, Set.mem_iUnion.mpr ⟨0, by change x ∈ ({x} : Set V); rfl⟩⟩)
        have hv_upd : ∀ χ ∈ modalAccAtom x y ::ₘ modalSatForm y φ ::ₘ L',
            χ.Realize (Function.update v' y u) Fin.elim0 := fun χ hχ ↦
          (Multiset.mem_cons.mp hχ).elim (fun h ↦ h ▸ by
            rwa [realize_modalAccAtom_iff, Function.update_of_ne hxy, Function.update_self])
            fun hχ ↦ (Multiset.mem_cons.mp hχ).elim (fun h ↦ h ▸ by
              rwa [realize_modalSatForm_iff, Function.update_self,
                toFusionTerm_expr_realize_eq φ _ v'])
              fun h ↦ (hupd v' y u χ fun hz ↦ hy (Or.inl ⟨χ, Multiset.mem_cons_of_mem h, hz⟩)).mpr
                (hv' χ (Multiset.mem_cons_of_mem h))
        rcases ih (Function.update v' y u) hv_upd with ⟨ψ, hψ, hψs⟩
        exact ⟨ψ, hψ, (hupd v' y u ψ fun hz ↦ hy (Or.inr ⟨ψ, hψ, hz⟩)).mp hψs⟩
    | diaR x y φ L' R' _ ih =>
        intro v' hv'; have hc := rk_clauses_realize v' (hΩ_all v')
        have hacc := (realize_modalAccAtom_iff v' x y).mp (hv' _ (Multiset.mem_cons_self _ _))
        rcases ih v' hv' with ⟨χ, hχ, hχs⟩
        refine (Multiset.mem_cons.mp hχ).elim (fun h ↦ ⟨_, Multiset.mem_cons_self _ _, h ▸ hχs⟩)
          fun hχ ↦ (Multiset.mem_cons.mp hχ).elim (fun h ↦ ⟨_, Multiset.mem_cons_self _ _,
            (realize_modalSatForm_iff v' x _).mpr (by
              rw [modalDia, hc.2.2.1, hc.2.2.2.1]; intro hall
              exact (hc.2.2.1 (v' y) φ).mp (hall (v' y) hacc)
                ((realize_modalSatForm_iff v' y φ).mp (h ▸ hχs)))⟩)
            (⟨χ, Multiset.mem_cons_of_mem ·, hχs⟩)
    | commaL x Γ₁ Γ₂ L' R' _ ih =>
        intro v' hv'
        have hsat := ((rk_clauses_realize v' (hΩ_all v')).2.2.2.2.1 (v' x) Γ₁ Γ₂).mp
          ((realize_satAtom_iff v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        exact ih v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
          (· ▸ (realize_satAtom_iff v' x Γ₁).mpr hsat.1) fun hχ ↦ (Multiset.mem_cons.mp hχ).elim
          (· ▸ (realize_satAtom_iff v' x Γ₂).mpr hsat.2) (hv' χ ∘ Multiset.mem_cons_of_mem)
    | semiR x Δ₁ Δ₂ L' R' _ ih =>
        intro v' hv'; have hc := rk_clauses_realize v' (hΩ_all v')
        rcases ih v' hv' with ⟨χ, hχ, hχs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact ⟨_, Multiset.mem_cons_self _ _, (realize_satAtom_iff v' x _).mpr
            ((hc.2.2.2.2.2 (v' x) Δ₁ Δ₂).mpr (Or.inl ((realize_satAtom_iff v' x Δ₁).mp hχs)))⟩
        · exact (Multiset.mem_cons.mp hχ).elim (fun h ↦ by
            subst h; exact ⟨_, Multiset.mem_cons_self _ _, (realize_satAtom_iff v' x _).mpr
              ((hc.2.2.2.2.2 (v' x) Δ₁ Δ₂).mpr (Or.inr ((realize_satAtom_iff v' x Δ₂).mp hχs)))⟩)
            (⟨χ, Multiset.mem_cons_of_mem ·, hχs⟩)
  exact hmain h v fun χ hχ ↦ hv χ (Multiset.mem_add.mpr (Or.inr hχ))

/-- Admissibility of `RKProves` into `G3cProves` over `modalKTheoryFull A V`. -/
theorem RKProves.to_g3c_modalK {A : Type u} {V : Type w}
    [Countable A] [Countable V] [Infinite V]
    {Γ Δ : Multiset (MetaFormula (modalFusionLang A) V)} (h : RKProves Γ Δ) :
    G3cProves (modalKTheoryFull A V + Γ) Δ := by
  have _ : Countable (Σ n, (modalFusionLang A).Functions n) :=
    instCountableFusionFunc modalFrameLang (basicModalAlphabet A)
  have _ : Countable (Σ n, (modalFusionLang A).Relations n) :=
    instCountableFusionRel modalFrameLang (basicModalAlphabet A)
  refine G3cProves.of_metaConsequence ?_
  have hs := h.sound_meta; rw [metaConsequence_def] at hs ⊢
  exact fun M _ _ v hv ↦ hs M v fun χ hχ ↦ (Multiset.mem_add.mp hχ).elim
    (fun hK ↦ hv χ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hK)))))
    (fun hΓ ↦ hv χ (Multiset.mem_add.mpr (Or.inr hΓ)))

/-- Concrete `RKProves` witness: `(x : φ ∧ ψ) ▷ (x : ψ ∧ φ)` is derivable in $\mathrm{RK}$. -/
theorem rkProves_modalK_and_comm {A : Type u} {V : Type w} (x : V)
    (φ ψ : PropExpr (basicModalAlphabet A)) :
    RKProves {modalSatForm x (modalAnd φ ψ)} {modalSatForm x (modalAnd ψ φ)} := by
  refine RKProves.andL x φ ψ 0 _ (RKProves.andR x ψ φ _ 0 ?_ ?_)
  · rw [Multiset.cons_swap]; exact RKProves.ax (modalSatForm x ψ) {modalSatForm x φ} 0
  · exact RKProves.ax (modalSatForm x φ) {modalSatForm x ψ} 0

/-- Concrete `RKProves` witness for modal distribution:
`(0 : □(φ ∧ ψ)) ▷ (0 : □φ ∧ □ψ)` is derivable in $\mathrm{RK}$ using `boxR` and `boxL`. -/
theorem rkProves_modalK_box_and {A : Type u} (φ ψ : PropExpr (basicModalAlphabet A)) :
    RKProves {modalSatForm (0 : ℕ) (modalBox (modalAnd φ ψ))}
      {modalSatForm (0 : ℕ) (modalAnd (modalBox φ) (modalBox ψ))} := by
  have hfv : ∀ (χ : PropExpr (basicModalAlphabet A)),
      (1 : ℕ) ∉ (modalSatForm (0 : ℕ) χ).freeVars := fun χ h1 ↦ by
    change (1 : ℕ) ∈ ⋃ i : Fin 2, termFreeVars
      (![(Term.var (0 : ℕ)).relabel Sum.inl, (χ.toFusionTerm (F := modalFrameLang)).relabel Sum.inl]
        i) at h1
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, termFreeVars_relabel_inl] at h1
    rcases h1 with h0 | hχ
    · change (1 : ℕ) ∈ ({0} : Set ℕ) at h0; exact absurd h0 (by decide)
    · rw [toFusionTerm_expr_termVars_empty] at hχ; exact hχ
  have hfresh : ∀ χ : PropExpr (basicModalAlphabet A),
      (1 : ℕ) ∉ sequentFreeVars {modalSatForm (0 : ℕ) (modalBox (modalAnd φ ψ))}
        (modalSatForm (0 : ℕ) (modalBox χ) ::ₘ 0) := fun χ hmem ↦ by
    rw [mem_sequentFreeVars_iff] at hmem
    rcases hmem with ⟨η, hη, h1⟩ | ⟨η, hη, h1⟩
    · rw [Multiset.mem_singleton] at hη; subst hη; exact hfv _ h1
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hη; subst hη; exact hfv _ h1
  refine RKProves.andR 0 (modalBox φ) (modalBox ψ) _ 0 ?_ ?_
  · refine RKProves.boxR 0 1 φ _ 0 (hfresh φ) ?_
    change RKProves (modalAccAtom 0 1 ::ₘ modalSatForm 0 (modalBox (modalAnd φ ψ)) ::ₘ 0) _
    rw [Multiset.cons_swap]; exact RKProves.boxL 0 1 (modalAnd φ ψ) 0 _
      (RKProves.andL 1 φ ψ _ _ (RKProves.ax (modalSatForm 1 φ) _ 0))
  · refine RKProves.boxR 0 1 ψ _ 0 (hfresh ψ) ?_
    change RKProves (modalAccAtom 0 1 ::ₘ modalSatForm 0 (modalBox (modalAnd φ ψ)) ::ₘ 0) _
    rw [Multiset.cons_swap]; refine RKProves.boxL 0 1 (modalAnd φ ψ) 0 _
      (RKProves.andL 1 φ ψ _ _ ?_)
    rw [Multiset.cons_swap]; exact RKProves.ax (modalSatForm 1 ψ) _ 0
/-- Predicate stating that a basic modal context contains no occurrences of `,`. -/
def NoCommaModalCtx {A : Type u} : PropContext (basicModalAlphabet A) → Prop
  | .form _ | .ctor .empty _ => True
  | .ctor .comma _ => False
  | .ctor .semi args =>
      NoCommaModalCtx (args ⟨0, Nat.zero_lt_two⟩) ∧ NoCommaModalCtx (args ⟨1, Nat.one_lt_two⟩)

/-- Predicate stating that a basic modal context contains no occurrences of `;`. -/
def NoSemiModalCtx {A : Type u} : PropContext (basicModalAlphabet A) → Prop
  | .form _ | .ctor .empty _ => True
  | .ctor .comma args =>
      NoSemiModalCtx (args ⟨0, Nat.zero_lt_two⟩) ∧ NoSemiModalCtx (args ⟨1, Nat.one_lt_two⟩)
  | .ctor .semi _ => False

private def funcHeadAtom? {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}} :
    ∀ {n : ℕ}, FusionFunc F P n → Option P.Atoms | _, .atom p => some p | _, _ => none
private def funcHeadOp? {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}} :
    ∀ {n : ℕ}, FusionFunc F P n → Option P.Ops | _, .op o => some o | _, _ => none
private def funcHeadCtor? {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}} :
    ∀ {n : ℕ}, FusionFunc F P n → Option P.Ctors | _, .ctor c => some c | _, _ => none
private def termHeadAtom? {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {α : Type*} : (fusionLang F P).Term α → Option P.Atoms
  | .func f _ => funcHeadAtom? f | .var _ => none
private def termHeadOp? {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {α : Type*} : (fusionLang F P).Term α → Option P.Ops
  | .func f _ => funcHeadOp? f | .var _ => none
private def termHeadCtor? {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {α : Type*} : (fusionLang F P).Term α → Option P.Ctors
  | .func f _ => funcHeadCtor? f | .var _ => none
private theorem termHeadAtom_atom {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {α : Type*} (p : P.Atoms) :
    termHeadAtom? ((PropExpr.atom p : PropExpr P).toFusionTerm (F := F) (α := α)) = some p := by
  rw [PropExpr.toFusionTerm_atom]; rfl
private theorem termHeadAtom_op {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {α : Type*} (o : P.Ops) (args : Fin (P.opArity o) → PropExpr P) :
    termHeadAtom? ((PropExpr.op o args).toFusionTerm (F := F) (α := α)) = none := by
  rw [PropExpr.toFusionTerm_op]; rfl
private theorem termHeadCtor_expr {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {α : Type*} (φ : PropExpr P) : termHeadCtor? (φ.toFusionTerm (F := F) (α := α)) = none := by
  cases φ with
  | atom _ => rw [PropExpr.toFusionTerm_atom]; rfl
  | op _ _ => rw [PropExpr.toFusionTerm_op]; rfl
private theorem propExpr_toFusionTerm_injective {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {α : Type*} :
    Function.Injective (PropExpr.toFusionTerm (F := F) (P := P) (α := α)) := by
  intro φ₁; induction φ₁ with
  | atom p₁ => intro φ₂ h; cases φ₂ with
    | atom _ =>
        have ha := congrArg termHeadAtom? h; rw [termHeadAtom_atom, termHeadAtom_atom] at ha
        exact congrArg PropExpr.atom (Option.some.inj ha)
    | op _ _ =>
        have ha := congrArg termHeadAtom? h
        rw [termHeadAtom_atom, termHeadAtom_op] at ha; cases ha
  | op o₁ args₁ ih => intro φ₂ h; cases φ₂ with
    | atom _ =>
        have ha := congrArg termHeadAtom? h
        rw [termHeadAtom_op, termHeadAtom_atom] at ha; cases ha
    | op o₂ args₂ =>
        have ho := congrArg termHeadOp? h
        rw [PropExpr.toFusionTerm_op, PropExpr.toFusionTerm_op] at ho
        obtain rfl : o₁ = o₂ := Option.some.inj ho
        rw [PropExpr.toFusionTerm_op, PropExpr.toFusionTerm_op] at h
        simp only [Term.func.injEq, heq_eq_eq, true_and] at h
        exact congrArg (PropExpr.op o₁) (funext fun i ↦ ih i (congrFun h i))
private theorem propContext_toFusionTerm_injective {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {α : Type*} :
    Function.Injective (PropContext.toFusionTerm (F := F) (P := P) (α := α)) := by
  intro Γ₁; induction Γ₁ with
  | form φ₁ => intro Γ₂ h; cases Γ₂ with
    | form _ => exact congrArg PropContext.form (propExpr_toFusionTerm_injective h)
    | ctor _ _ =>
        have hc := congrArg termHeadCtor? h
        rw [PropContext.toFusionTerm_form, PropContext.toFusionTerm_ctor,
          termHeadCtor_expr] at hc; cases hc
  | ctor c₁ args₁ ih => intro Γ₂ h; cases Γ₂ with
    | form _ =>
        have hc := congrArg termHeadCtor? h
        rw [PropContext.toFusionTerm_ctor, PropContext.toFusionTerm_form,
          termHeadCtor_expr] at hc; cases hc
    | ctor c₂ args₂ =>
        have hc := congrArg termHeadCtor? h
        rw [PropContext.toFusionTerm_ctor, PropContext.toFusionTerm_ctor] at hc
        obtain rfl : c₁ = c₂ := Option.some.inj hc
        rw [PropContext.toFusionTerm_ctor, PropContext.toFusionTerm_ctor] at h
        simp only [Term.func.injEq, heq_eq_eq, true_and] at h
        exact congrArg (PropContext.ctor c₁) (funext fun i ↦ ih i (congrFun h i))
private def metaSatWorld? {A : Type u} {V : Type w} : MetaFormula (modalFusionLang A) V → Option V
  | .atom FusionRel.sat ts => match ts ⟨0, Nat.zero_lt_two⟩ with
    | .var (Sum.inl x) => some x | _ => none
  | _ => none
private def metaSatTerm? {A : Type u} {V : Type w} :
    MetaFormula (modalFusionLang A) V → Option ((modalFusionLang A).Term (V ⊕ Fin 0))
  | .atom FusionRel.sat ts => some (ts ⟨1, Nat.one_lt_two⟩) | _ => none
private theorem modalSatCtx_inj {A : Type u} {V : Type w} {x₁ x₂ : V}
    {Γ₁ Γ₂ : PropContext (basicModalAlphabet A)} (h : modalSatCtx x₁ Γ₁ = modalSatCtx x₂ Γ₂) :
    x₁ = x₂ ∧ Γ₁ = Γ₂ := by
  refine ⟨Option.some.inj (congrArg metaSatWorld? h), ?_⟩
  have ht := congrArg metaSatTerm? h
  rw [show metaSatTerm? (modalSatCtx x₁ Γ₁) = some (Γ₁.toFusionTerm (F := modalFrameLang)) from
      by rw [← propContext_toFusionTerm_relabel (F := modalFrameLang) Sum.inl Γ₁]; rfl,
    show metaSatTerm? (modalSatCtx x₂ Γ₂) = some (Γ₂.toFusionTerm (F := modalFrameLang)) from
      by rw [← propContext_toFusionTerm_relabel (F := modalFrameLang) Sum.inl Γ₂]; rfl] at ht
  exact propContext_toFusionTerm_injective (Option.some.inj ht)
private theorem modalSatCtx_ne_accAtom {A : Type u} {V : Type w} (x : V)
    (Γ : PropContext (basicModalAlphabet A)) (u y : V) : modalSatCtx x Γ ≠ modalAccAtom u y :=
  fun h ↦ by cases (congrArg metaSatWorld? h : some x = none)
private theorem modalSatCtx_ne_bot {A : Type u} {V : Type w} (x : V)
    (Γ : PropContext (basicModalAlphabet A)) : modalSatCtx x Γ ≠ .bot :=
  fun h ↦ by cases (congrArg metaSatWorld? h : some x = none)
private def modalCtxForm? {A : Type u} :
    PropContext (basicModalAlphabet A) → Option (PropExpr (basicModalAlphabet A))
  | .form φ => some φ | _ => none
private def modalCtorArg {A : Type u} (c : BasicModalCtor) (i : Fin 2) :
    PropContext (basicModalAlphabet A) → Option (PropContext (basicModalAlphabet A))
  | .ctor .comma args => match c with | .comma => some (args i) | _ => none
  | .ctor .semi args => match c with | .semi => some (args i) | _ => none
  | _ => none
private def modalExprIsAtom {A : Type u} : PropExpr (basicModalAlphabet A) → Bool
  | .atom _ => true | .op _ _ => false
private theorem modalComma_inj {A : Type u} {Γ₁ Γ₂ Γ₃ Γ₄ : PropContext (basicModalAlphabet A)}
    (h : modalComma Γ₁ Γ₂ = modalComma Γ₃ Γ₄) : Γ₁ = Γ₃ ∧ Γ₂ = Γ₄ :=
  ⟨Option.some.inj (congrArg (modalCtorArg .comma 0) h : some Γ₁ = some Γ₃),
   Option.some.inj (congrArg (modalCtorArg .comma 1) h : some Γ₂ = some Γ₄)⟩
private theorem modalSemi_inj {A : Type u} {Δ₁ Δ₂ Δ₃ Δ₄ : PropContext (basicModalAlphabet A)}
    (h : modalSemi Δ₁ Δ₂ = modalSemi Δ₃ Δ₄) : Δ₁ = Δ₃ ∧ Δ₂ = Δ₄ :=
  ⟨Option.some.inj (congrArg (modalCtorArg .semi 0) h : some Δ₁ = some Δ₃),
   Option.some.inj (congrArg (modalCtorArg .semi 1) h : some Δ₂ = some Δ₄)⟩
private theorem modalSatCtx_comma_ne_form {A : Type u} {V : Type w} (x z : V)
    (Γ₁ Γ₂ : PropContext (basicModalAlphabet A)) (φ : PropExpr (basicModalAlphabet A)) :
    modalSatCtx x (modalComma Γ₁ Γ₂) ≠ modalSatForm z φ :=
  fun h ↦ by cases (congrArg modalCtxForm? (modalSatCtx_inj h).2 : none = some φ)
private theorem modalSatCtx_semi_ne_form {A : Type u} {V : Type w} (x z : V)
    (Δ₁ Δ₂ : PropContext (basicModalAlphabet A)) (φ : PropExpr (basicModalAlphabet A)) :
    modalSatCtx x (modalSemi Δ₁ Δ₂) ≠ modalSatForm z φ :=
  fun h ↦ by cases (congrArg modalCtxForm? (modalSatCtx_inj h).2 : none = some φ)
private theorem freeVars_modalSatCtx {A : Type u} {V : Type w} (x : V)
    (Γ : PropContext (basicModalAlphabet A)) : (modalSatCtx x Γ).freeVars = {x} := by
  rw [modalSatCtx, freeVars_satAtom, termVars_propContext_toFusionTerm, Set.union_empty]; rfl
private theorem cons₂_swap {α : Type*} (c₁ c₂ a : α) (s : Multiset α) :
    c₁ ::ₘ c₂ ::ₘ a ::ₘ s = a ::ₘ c₁ ::ₘ c₂ ::ₘ s := by
  rw [Multiset.cons_swap c₂ a s, Multiset.cons_swap c₁ a (c₂ ::ₘ s)]
private theorem cons₂_swap₂ {α : Type*} (c₁ c₂ a b : α) (s : Multiset α) :
    c₁ ::ₘ c₂ ::ₘ a ::ₘ b ::ₘ s = a ::ₘ b ::ₘ c₁ ::ₘ c₂ ::ₘ s := by
  rw [cons₂_swap c₁ c₂ a (b ::ₘ s), cons₂_swap c₁ c₂ b s]
private theorem cons_eq_of_ne {α : Type*} {c a : α} {L₀ Γ₀ : Multiset α}
    (hne : c ≠ a) (heq : c ::ₘ L₀ = a ::ₘ Γ₀) : ∃ u, L₀ = a ::ₘ u ∧ Γ₀ = c ::ₘ u :=
  ((Multiset.cons_eq_cons.mp heq).resolve_left fun h ↦ hne h.1).2
private theorem cons_eq_of_ne₂ {α : Type*} {c a b : α} {L₀ Γ₀ : Multiset α}
    (hna : c ≠ a) (hnb : c ≠ b) (heq : c ::ₘ L₀ = a ::ₘ b ::ₘ Γ₀) :
    ∃ u, L₀ = a ::ₘ b ::ₘ u ∧ Γ₀ = c ::ₘ u := by
  rcases cons_eq_of_ne hna heq with ⟨w, rfl, hw⟩
  rcases cons_eq_of_ne hnb hw.symm with ⟨u, rfl, rfl⟩; exact ⟨u, rfl, rfl⟩
private theorem noComma_preserve_form {A : Type u} {V : Type w} (z : V)
    (φ : PropExpr (basicModalAlphabet A)) {R : Multiset (MetaFormula (modalFusionLang A) V)}
    (hR : ∀ u D, modalSatCtx u D ∈ R → NoCommaModalCtx D) :
    ∀ u D, modalSatCtx u D ∈ modalSatForm z φ ::ₘ R → NoCommaModalCtx D := fun u D hm ↦
  (Multiset.mem_cons.mp hm).elim (fun h ↦ by rcases modalSatCtx_inj h with ⟨_, rfl⟩; trivial)
    (hR u D)
private theorem noSemi_preserve_form {A : Type u} {V : Type w} (z : V)
    (φ : PropExpr (basicModalAlphabet A)) {L : Multiset (MetaFormula (modalFusionLang A) V)}
    (hL : ∀ u C, modalSatCtx u C ∈ L → NoSemiModalCtx C) :
    ∀ u C, modalSatCtx u C ∈ modalSatForm z φ ::ₘ L → NoSemiModalCtx C := fun u C hm ↦
  (Multiset.mem_cons.mp hm).elim (fun h ↦ by rcases modalSatCtx_inj h with ⟨_, rfl⟩; trivial)
    (hL u C)
private theorem noSemi_preserve_acc {A : Type u} {V : Type w} (z y : V)
    {L : Multiset (MetaFormula (modalFusionLang A) V)}
    (hL : ∀ u C, modalSatCtx u C ∈ L → NoSemiModalCtx C) :
    ∀ u C, modalSatCtx u C ∈ modalAccAtom z y ::ₘ L → NoSemiModalCtx C := fun u C hm ↦
  (Multiset.mem_cons.mp hm).elim (fun h ↦ False.elim (modalSatCtx_ne_accAtom u C z y h)) (hL u C)

/-- Invertibility of the left-comma rule `,_{\mathrm{L}}` in $\mathrm{RK}$ whenever every
world-context atom `(u : D)` in the succedent `R` satisfies `NoCommaModalCtx D`. -/
theorem rkProves_commaL_iff {A : Type u} {V : Type w} (x : V)
    (Γ Γ' : PropContext (basicModalAlphabet A))
    (L R : Multiset (MetaFormula (modalFusionLang A) V))
    (hR₀ : ∀ u D, modalSatCtx u D ∈ R → NoCommaModalCtx D) :
    RKProves (modalSatCtx x (modalComma Γ Γ') ::ₘ L) R ↔
      RKProves (modalSatCtx x Γ ::ₘ modalSatCtx x Γ' ::ₘ L) R := by
  refine ⟨fun hp ↦ ?_, RKProves.commaL x Γ Γ' L R⟩
  have hfv : ∀ u R', sequentFreeVars (modalSatCtx x (modalComma Γ Γ') ::ₘ u) R' =
      sequentFreeVars (modalSatCtx x Γ ::ₘ modalSatCtx x Γ' ::ₘ u) R' := fun u R' ↦ by
    rw [sequentFreeVars_cons_left, sequentFreeVars_cons_left, sequentFreeVars_cons_left,
      freeVars_modalSatCtx, freeVars_modalSatCtx, freeVars_modalSatCtx, ← Set.union_assoc,
      Set.union_self]
  have haux : ∀ {L' R' : Multiset (MetaFormula (modalFusionLang A) V)},
      RKProves L' R' → ∀ L₀, L' = modalSatCtx x (modalComma Γ Γ') ::ₘ L₀ →
        (∀ u D, modalSatCtx u D ∈ R' → NoCommaModalCtx D) →
        RKProves (modalSatCtx x Γ ::ₘ modalSatCtx x Γ' ::ₘ L₀) R' := by
    intro L' R' hderiv; induction hderiv with
    | ax φ _ Δ₀ =>
        intro L₀ heq hR
        have hne : modalSatCtx x (modalComma Γ Γ') ≠ φ := fun hc ↦
          hR x (modalComma Γ Γ') (hc ▸ Multiset.mem_cons_self _ _)
        rcases cons_eq_of_ne hne heq.symm with ⟨u, rfl, _⟩
        rw [cons₂_swap]; exact RKProves.ax φ _ Δ₀
    | botL _ Δ₀ =>
        intro L₀ heq _; rcases cons_eq_of_ne (modalSatCtx_ne_bot x _) heq.symm with ⟨u, rfl, _⟩
        rw [cons₂_swap]; exact RKProves.botL _ Δ₀
    | andL z φ ψ _ Δ₀ _ ih =>
        intro L₀ heq hR
        rcases cons_eq_of_ne (modalSatCtx_comma_ne_form x z Γ Γ' _) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap]; refine RKProves.andL z φ ψ _ Δ₀ ?_; rw [← cons₂_swap₂]
        exact ih (modalSatForm z φ ::ₘ modalSatForm z ψ ::ₘ u)
          (by rw [Multiset.cons_swap (modalSatForm z ψ), Multiset.cons_swap (modalSatForm z φ)]) hR
    | andR z φ ψ _ Δ₀ _ _ ih₁ ih₂ =>
        intro L₀ heq hR; exact RKProves.andR z φ ψ _ Δ₀
          (ih₁ L₀ heq (noComma_preserve_form z φ fun u D hm ↦ hR u D (Multiset.mem_cons_of_mem hm)))
          (ih₂ L₀ heq (noComma_preserve_form z ψ fun u D hm ↦ hR u D (Multiset.mem_cons_of_mem hm)))
    | orL z φ ψ _ Δ₀ _ _ ih₁ ih₂ =>
        intro L₀ heq hR
        rcases cons_eq_of_ne (modalSatCtx_comma_ne_form x z Γ Γ' _) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap]; refine RKProves.orL z φ ψ _ Δ₀ ?_ ?_
        · rw [← cons₂_swap]; exact ih₁ (modalSatForm z φ ::ₘ u) (Multiset.cons_swap _ _ u) hR
        · rw [← cons₂_swap]; exact ih₂ (modalSatForm z ψ ::ₘ u) (Multiset.cons_swap _ _ u) hR
    | orR z φ ψ _ Δ₀ _ ih =>
        intro L₀ heq hR; exact RKProves.orR z φ ψ _ Δ₀ (ih L₀ heq (noComma_preserve_form z φ
          (noComma_preserve_form z ψ fun u D hm ↦ hR u D (Multiset.mem_cons_of_mem hm))))
    | negL z φ _ Δ₀ _ ih =>
        intro L₀ heq hR
        rcases cons_eq_of_ne (modalSatCtx_comma_ne_form x z Γ Γ' _) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap]; exact RKProves.negL z φ _ Δ₀ (ih u rfl (noComma_preserve_form z φ hR))
    | negR z φ _ Δ₀ _ ih =>
        intro L₀ heq hR; refine RKProves.negR z φ _ Δ₀ ?_; rw [← cons₂_swap]
        exact ih (modalSatForm z φ ::ₘ L₀) (heq ▸ Multiset.cons_swap _ _ L₀)
          (fun u D hm ↦ hR u D (Multiset.mem_cons_of_mem hm))
    | boxL z y φ _ Δ₀ _ ih =>
        intro L₀ heq hR; rcases cons_eq_of_ne₂ (modalSatCtx_comma_ne_form x z Γ Γ' _)
          (modalSatCtx_ne_accAtom x _ z y) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap₂]; refine RKProves.boxL z y φ _ Δ₀ ?_
        have hstep := ih (modalSatForm y φ ::ₘ modalSatForm z (modalBox φ) ::ₘ
            modalAccAtom z y ::ₘ u) (by
          rw [Multiset.cons_swap (modalAccAtom z y), Multiset.cons_swap (modalSatForm z _),
            Multiset.cons_swap (modalSatForm y φ)]) hR
        rwa [cons₂_swap _ _ (modalSatForm y φ), Multiset.cons_swap (modalSatCtx x Γ),
          cons₂_swap _ _ (modalSatForm z _), Multiset.cons_swap (modalSatCtx x Γ'),
          cons₂_swap _ _ (modalAccAtom z y)] at hstep
    | boxR z y φ _ Δ₀ hy _ ih =>
        intro L₀ heq hR; subst heq; refine RKProves.boxR z y φ _ Δ₀ (by rwa [← hfv]) ?_
        rw [← cons₂_swap]; exact ih (modalAccAtom z y ::ₘ L₀) (Multiset.cons_swap _ _ L₀)
          (noComma_preserve_form y φ fun u D hm ↦ hR u D (Multiset.mem_cons_of_mem hm))
    | diaL z y φ _ Δ₀ hy _ ih =>
        intro L₀ heq hR
        rcases cons_eq_of_ne (modalSatCtx_comma_ne_form x z Γ Γ' _) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap]; refine RKProves.diaL z y φ _ Δ₀
          (by rwa [sequentFreeVars_cons_left, ← hfv, ← sequentFreeVars_cons_left]) ?_
        rw [← cons₂_swap₂]; exact ih (modalAccAtom z y ::ₘ modalSatForm y φ ::ₘ u)
          (by rw [Multiset.cons_swap (modalSatForm y φ), Multiset.cons_swap (modalAccAtom z y)]) hR
    | diaR z y φ _ Δ₀ _ ih =>
        intro L₀ heq hR
        rcases cons_eq_of_ne (modalSatCtx_ne_accAtom x _ z y) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap]; refine RKProves.diaR z y φ _ Δ₀ ?_; rw [← cons₂_swap]
        exact ih (modalAccAtom z y ::ₘ u) (Multiset.cons_swap _ _ u)
          (noComma_preserve_form z (modalDia φ) (noComma_preserve_form y φ
            fun u' D hm ↦ hR u' D (Multiset.mem_cons_of_mem hm)))
    | commaL z Γ₁ Γ₂ _ R₁ hp' ih =>
        intro L₀ heq hR
        rcases Multiset.cons_eq_cons.mp heq with ⟨hhead, rfl⟩ | ⟨_, u, rfl, rfl⟩
        · rcases modalSatCtx_inj hhead.symm with ⟨rfl, hcom⟩
          rcases modalComma_inj hcom with ⟨rfl, rfl⟩; exact hp'
        · rw [cons₂_swap]; refine RKProves.commaL z Γ₁ Γ₂ _ R₁ ?_; rw [← cons₂_swap₂]
          exact ih (modalSatCtx z Γ₁ ::ₘ modalSatCtx z Γ₂ ::ₘ u) (by rw [Multiset.cons_swap
            (modalSatCtx z Γ₂), Multiset.cons_swap (modalSatCtx z Γ₁)]) hR
    | semiR z Δ₁ Δ₂ _ R₁ _ ih =>
        intro L₀ heq hR; have hsemi := hR z (modalSemi Δ₁ Δ₂) (Multiset.mem_cons_self _ _)
        refine RKProves.semiR z Δ₁ Δ₂ _ R₁ (ih L₀ heq fun u D hm ↦
          (Multiset.mem_cons.mp hm).elim (fun h1 ↦ (modalSatCtx_inj h1).2 ▸ hsemi.1) fun hm ↦
            (Multiset.mem_cons.mp hm).elim (fun h2 ↦ (modalSatCtx_inj h2).2 ▸ hsemi.2)
              fun hm ↦ hR u D (Multiset.mem_cons_of_mem hm))
  exact haux hp L rfl hR₀

/-- Invertibility of the right-semicolon rule `;_{\mathrm{R}}` in $\mathrm{RK}$ whenever every
world-context atom `(u : C)` in the antecedent `L` satisfies `NoSemiModalCtx C`. -/
theorem rkProves_semiR_iff {A : Type u} {V : Type w} (x : V)
    (Δ Δ' : PropContext (basicModalAlphabet A))
    (L R : Multiset (MetaFormula (modalFusionLang A) V))
    (hL₀ : ∀ u C, modalSatCtx u C ∈ L → NoSemiModalCtx C) :
    RKProves L (modalSatCtx x (modalSemi Δ Δ') ::ₘ R) ↔
      RKProves L (modalSatCtx x Δ ::ₘ modalSatCtx x Δ' ::ₘ R) := by
  refine ⟨fun hp ↦ ?_, RKProves.semiR x Δ Δ' L R⟩
  have hfv : ∀ L' u, sequentFreeVars L' (modalSatCtx x (modalSemi Δ Δ') ::ₘ u) =
      sequentFreeVars L' (modalSatCtx x Δ ::ₘ modalSatCtx x Δ' ::ₘ u) := fun L' u ↦ by
    rw [sequentFreeVars_cons_right, sequentFreeVars_cons_right, sequentFreeVars_cons_right,
      freeVars_modalSatCtx, freeVars_modalSatCtx, freeVars_modalSatCtx, ← Set.union_assoc,
      Set.union_self]
  have haux : ∀ {L' R' : Multiset (MetaFormula (modalFusionLang A) V)},
      RKProves L' R' → ∀ R₀, R' = modalSatCtx x (modalSemi Δ Δ') ::ₘ R₀ →
        (∀ u C, modalSatCtx u C ∈ L' → NoSemiModalCtx C) →
        RKProves L' (modalSatCtx x Δ ::ₘ modalSatCtx x Δ' ::ₘ R₀) := by
    intro L' R' hderiv; induction hderiv with
    | ax φ Γ₀ _ =>
        intro R₀ heq hL
        have hne : modalSatCtx x (modalSemi Δ Δ') ≠ φ := fun hc ↦
          hL x (modalSemi Δ Δ') (hc ▸ Multiset.mem_cons_self _ _)
        rcases cons_eq_of_ne hne heq.symm with ⟨u, rfl, _⟩
        rw [cons₂_swap]; exact RKProves.ax φ Γ₀ _
    | botL Γ₀ _ => intro R₀ _ _; exact RKProves.botL Γ₀ _
    | andL z φ ψ Γ₀ _ _ ih =>
        intro R₀ heq hL; exact RKProves.andL z φ ψ Γ₀ _ (ih R₀ heq (noSemi_preserve_form z φ
          (noSemi_preserve_form z ψ fun u C hm ↦ hL u C (Multiset.mem_cons_of_mem hm))))
    | andR z φ ψ Γ₀ _ _ _ ih₁ ih₂ =>
        intro R₀ heq hL
        rcases cons_eq_of_ne (modalSatCtx_semi_ne_form x z Δ Δ' _) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap]; refine RKProves.andR z φ ψ Γ₀ _ ?_ ?_
        · rw [← cons₂_swap]; exact ih₁ (modalSatForm z φ ::ₘ u) (Multiset.cons_swap _ _ u) hL
        · rw [← cons₂_swap]; exact ih₂ (modalSatForm z ψ ::ₘ u) (Multiset.cons_swap _ _ u) hL
    | orL z φ ψ Γ₀ _ _ _ ih₁ ih₂ =>
        intro R₀ heq hL; exact RKProves.orL z φ ψ Γ₀ _
          (ih₁ R₀ heq (noSemi_preserve_form z φ fun u C hm ↦ hL u C (Multiset.mem_cons_of_mem hm)))
          (ih₂ R₀ heq (noSemi_preserve_form z ψ fun u C hm ↦ hL u C (Multiset.mem_cons_of_mem hm)))
    | orR z φ ψ Γ₀ _ _ ih =>
        intro R₀ heq hL
        rcases cons_eq_of_ne (modalSatCtx_semi_ne_form x z Δ Δ' _) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap]; refine RKProves.orR z φ ψ Γ₀ _ ?_; rw [← cons₂_swap₂]
        exact ih (modalSatForm z φ ::ₘ modalSatForm z ψ ::ₘ u)
          (by rw [Multiset.cons_swap (modalSatForm z ψ), Multiset.cons_swap (modalSatForm z φ)]) hL
    | negL z φ Γ₀ _ _ ih =>
        intro R₀ heq hL; refine RKProves.negL z φ Γ₀ _ ?_; rw [← cons₂_swap]
        exact ih (modalSatForm z φ ::ₘ R₀) (heq ▸ Multiset.cons_swap _ _ R₀)
          (fun u C hm ↦ hL u C (Multiset.mem_cons_of_mem hm))
    | negR z φ Γ₀ _ _ ih =>
        intro R₀ heq hL
        rcases cons_eq_of_ne (modalSatCtx_semi_ne_form x z Δ Δ' _) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap]; exact RKProves.negR z φ Γ₀ _ (ih u rfl (noSemi_preserve_form z φ hL))
    | boxL z y φ Γ₀ _ _ ih =>
        intro R₀ heq hL; exact RKProves.boxL z y φ Γ₀ _ (ih R₀ heq (noSemi_preserve_form y φ hL))
    | boxR z y φ Γ₀ _ hy _ ih =>
        intro R₀ heq hL
        rcases cons_eq_of_ne (modalSatCtx_semi_ne_form x z Δ Δ' _) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap]; refine RKProves.boxR z y φ Γ₀ _
          (by rwa [sequentFreeVars_cons_right, ← hfv, ← sequentFreeVars_cons_right]) ?_
        rw [← cons₂_swap]
        exact ih (modalSatForm y φ ::ₘ u) (Multiset.cons_swap _ _ u) (noSemi_preserve_acc z y hL)
    | diaL z y φ Γ₀ _ hy _ ih =>
        intro R₀ heq hL; subst heq
        exact RKProves.diaL z y φ Γ₀ _ (by rwa [← hfv]) (ih R₀ rfl (noSemi_preserve_acc z y
          (noSemi_preserve_form y φ fun u C hm ↦ hL u C (Multiset.mem_cons_of_mem hm))))
    | diaR z y φ Γ₀ _ _ ih =>
        intro R₀ heq hL
        rcases cons_eq_of_ne (modalSatCtx_semi_ne_form x z Δ Δ' _) heq.symm with ⟨u, rfl, rfl⟩
        rw [cons₂_swap]; refine RKProves.diaR z y φ Γ₀ _ ?_; rw [← cons₂_swap₂]
        exact ih (modalSatForm z (modalDia φ) ::ₘ modalSatForm y φ ::ₘ u)
          (by rw [Multiset.cons_swap (modalSatForm y φ),
            Multiset.cons_swap (modalSatForm z (modalDia φ))]) hL
    | commaL z Γ₁ Γ₂ L₁ _ _ ih =>
        intro R₀ heq hL; have hcom := hL z (modalComma Γ₁ Γ₂) (Multiset.mem_cons_self _ _)
        refine RKProves.commaL z Γ₁ Γ₂ L₁ _ (ih R₀ heq fun u C hm ↦
          (Multiset.mem_cons.mp hm).elim (fun h1 ↦ (modalSatCtx_inj h1).2 ▸ hcom.1) fun hm ↦
            (Multiset.mem_cons.mp hm).elim (fun h2 ↦ (modalSatCtx_inj h2).2 ▸ hcom.2)
              fun hm ↦ hL u C (Multiset.mem_cons_of_mem hm))
    | semiR z Δ₁ Δ₂ L₁ _ hp' ih =>
        intro R₀ heq hL
        rcases Multiset.cons_eq_cons.mp heq with ⟨hhead, rfl⟩ | ⟨_, u, rfl, rfl⟩
        · rcases modalSatCtx_inj hhead.symm with ⟨rfl, hsem⟩
          rcases modalSemi_inj hsem with ⟨rfl, rfl⟩; exact hp'
        · rw [cons₂_swap]; refine RKProves.semiR z Δ₁ Δ₂ L₁ _ ?_; rw [← cons₂_swap₂]
          exact ih (modalSatCtx z Δ₁ ::ₘ modalSatCtx z Δ₂ ::ₘ u) (by rw [Multiset.cons_swap
            (modalSatCtx z Δ₂), Multiset.cons_swap (modalSatCtx z Δ₁)]) hL
  exact haux hp R rfl hL₀

/-- Conjunctive data-constructor property of `,` in $\mathrm{RK}$:
when `Δ` contains no occurrences of `,` (`NoCommaModalCtx Δ`), `(x : Γ , Γ') ▷ (x : Δ)` is
derivable in `RKProves` if and only if `(x : Γ), (x : Γ') ▷ (x : Δ)` is derivable in `RKProves`. -/
theorem rkProves_dataConstructor_comma {A : Type u} {V : Type w} (x : V)
    (Γ Γ' Δ : PropContext (basicModalAlphabet A)) (hΔ : NoCommaModalCtx Δ) :
    RKProves {modalSatCtx x (modalComma Γ Γ')} {modalSatCtx x Δ} ↔
      RKProves {modalSatCtx x Γ, modalSatCtx x Γ'} {modalSatCtx x Δ} := by
  refine rkProves_commaL_iff x Γ Γ' 0 {modalSatCtx x Δ} fun u D hm ↦ ?_
  rw [Multiset.mem_singleton] at hm; rcases modalSatCtx_inj hm with ⟨_, rfl⟩; exact hΔ

/-- Disjunctive data-constructor property of `;` in $\mathrm{RK}$:
when `Γ` contains no occurrences of `;` (`NoSemiModalCtx Γ`), `(x : Γ) ▷ (x : Δ ; Δ')` is
derivable in `RKProves` if and only if `(x : Γ) ▷ (x : Δ), (x : Δ')` is derivable in `RKProves`. -/
theorem rkProves_dataConstructor_semi {A : Type u} {V : Type w} (x : V)
    (Γ Δ Δ' : PropContext (basicModalAlphabet A)) (hΓ : NoSemiModalCtx Γ) :
    RKProves {modalSatCtx x Γ} {modalSatCtx x (modalSemi Δ Δ')} ↔
      RKProves {modalSatCtx x Γ} {modalSatCtx x Δ, modalSatCtx x Δ'} := by
  refine rkProves_semiR_iff x Δ Δ' {modalSatCtx x Γ} 0 fun u C hm ↦ ?_
  rw [Multiset.mem_singleton] at hm; rcases modalSatCtx_inj hm with ⟨_, rfl⟩; exact hΓ

private theorem rkProves_stuck {A : Type u} {V : Type w}
    {L R : Multiset (MetaFormula (modalFusionLang A) V)}
    (hax : ∀ φ ∈ L, φ ∉ R) (hbot : .bot ∉ L) (hacc : ∀ z y, modalAccAtom z y ∉ L)
    (hopL : ∀ z φ, modalExprIsAtom φ = false → modalSatForm z φ ∉ L)
    (hcomL : ∀ z Γ₁ Γ₂, modalSatCtx z (modalComma Γ₁ Γ₂) ∉ L)
    (hopR : ∀ z φ, modalExprIsAtom φ = false → modalSatForm z φ ∉ R)
    (hsemR : ∀ z Δ₁ Δ₂, modalSatCtx z (modalSemi Δ₁ Δ₂) ∉ R) : ¬ RKProves L R := fun hp ↦ by
  cases hp with
  | ax φ _ _ => exact hax φ (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
  | botL _ _ => exact hbot (Multiset.mem_cons_self _ _)
  | andL z φ ψ _ _ _ => exact hopL z (modalAnd φ ψ) rfl (Multiset.mem_cons_self _ _)
  | orL z φ ψ _ _ _ _ => exact hopL z (modalOr φ ψ) rfl (Multiset.mem_cons_self _ _)
  | negL z φ _ _ _ => exact hopL z (modalNeg φ) rfl (Multiset.mem_cons_self _ _)
  | diaL z _ φ _ _ _ _ => exact hopL z (modalDia φ) rfl (Multiset.mem_cons_self _ _)
  | boxL z y _ _ _ _ => exact hacc z y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  | diaR z y _ _ _ _ => exact hacc z y (Multiset.mem_cons_self _ _)
  | commaL z Γ₁ Γ₂ _ _ _ => exact hcomL z Γ₁ Γ₂ (Multiset.mem_cons_self _ _)
  | andR z φ ψ _ _ _ _ => exact hopR z (modalAnd φ ψ) rfl (Multiset.mem_cons_self _ _)
  | orR z φ ψ _ _ _ => exact hopR z (modalOr φ ψ) rfl (Multiset.mem_cons_self _ _)
  | negR z φ _ _ _ => exact hopR z (modalNeg φ) rfl (Multiset.mem_cons_self _ _)
  | boxR z _ φ _ _ _ _ => exact hopR z (modalBox φ) rfl (Multiset.mem_cons_self _ _)
  | semiR z Δ₁ Δ₂ _ _ _ => exact hsemR z Δ₁ Δ₂ (Multiset.mem_cons_self _ _)

/-- Boundary witness for `NoCommaModalCtx` on Figure 7's `RKProves`: `(x : p , q) ▷ (x : p , q)`
is provable in `RKProves` whereas `(x : p), (x : q) ▷ (x : p , q)` is not provable. -/
theorem rkProves_commaR_unprovable {A : Type u} {V : Type w} (x : V) (p q : A) :
    RKProves {modalSatCtx x (modalComma (.form (.atom p)) (.form (.atom q)))}
        {modalSatCtx x (modalComma (.form (.atom p)) (.form (.atom q)))} ∧
      ¬ RKProves {modalSatCtx x (.form (.atom p)), modalSatCtx x (.form (.atom q))}
        {modalSatCtx x (modalComma (.form (.atom p)) (.form (.atom q)))} := by
  have hL : ∀ χ ∈ ({modalSatCtx x (.form (.atom p)), modalSatCtx x (.form (.atom q))} :
      Multiset (MetaFormula (modalFusionLang A) V)),
      ∃ a : A, χ = modalSatCtx x (.form (.atom a)) := fun χ hχ ↦
    (Multiset.mem_cons.mp hχ).elim (⟨p, ·⟩) fun h ↦ ⟨q, Multiset.mem_singleton.mp h⟩
  refine ⟨RKProves.ax _ 0 0, rkProves_stuck (fun φ hφL hφR ↦ ?_) (fun hb ↦ ?_) (fun z y ha ↦ ?_)
    (fun z φ hop hm ↦ ?_) (fun z Γ₁ Γ₂ hm ↦ ?_) (fun z φ _ hm ↦ ?_) (fun z Δ₁ _ hm ↦ ?_)⟩
  · rcases hL φ hφL with ⟨a, ha⟩; exact modalSatCtx_comma_ne_form x x _ _ (.atom a)
      ((Multiset.mem_singleton.mp hφR).symm.trans ha)
  · rcases hL .bot hb with ⟨_, ha⟩; exact modalSatCtx_ne_bot x _ ha.symm
  · rcases hL _ ha with ⟨_, ha'⟩; exact modalSatCtx_ne_accAtom x _ z y ha'.symm
  · rcases hL _ hm with ⟨a, ha⟩; cases hop.symm.trans (congrArg modalExprIsAtom (Option.some.inj
      (congrArg modalCtxForm? (modalSatCtx_inj ha).2 : some φ = some (.atom a))))
  · rcases hL _ hm with ⟨a, ha⟩; exact modalSatCtx_comma_ne_form z x Γ₁ Γ₂ (.atom a) ha
  · exact modalSatCtx_comma_ne_form x z _ _ φ (Multiset.mem_singleton.mp hm).symm
  · have hc : (some Δ₁ : Option (PropContext (basicModalAlphabet A))) = none :=
      congrArg (modalCtorArg .semi 0) (modalSatCtx_inj (Multiset.mem_singleton.mp hm)).2; cases hc

/-- Boundary witness for `NoSemiModalCtx` on Figure 7's `RKProves`: `(x : p ; q) ▷ (x : p ; q)`
is provable in `RKProves` whereas `(x : p ; q) ▷ (x : p), (x : q)` is not provable. -/
theorem rkProves_semiL_unprovable {A : Type u} {V : Type w} (x : V) (p q : A) :
    RKProves {modalSatCtx x (modalSemi (.form (.atom p)) (.form (.atom q)))}
        {modalSatCtx x (modalSemi (.form (.atom p)) (.form (.atom q)))} ∧
      ¬ RKProves {modalSatCtx x (modalSemi (.form (.atom p)) (.form (.atom q)))}
        {modalSatCtx x (.form (.atom p)), modalSatCtx x (.form (.atom q))} := by
  have hR : ∀ ψ ∈ ({modalSatCtx x (.form (.atom p)), modalSatCtx x (.form (.atom q))} :
      Multiset (MetaFormula (modalFusionLang A) V)),
      ∃ a : A, ψ = modalSatCtx x (.form (.atom a)) := fun ψ hψ ↦
    (Multiset.mem_cons.mp hψ).elim (⟨p, ·⟩) fun h ↦ ⟨q, Multiset.mem_singleton.mp h⟩
  refine ⟨RKProves.ax _ 0 0, rkProves_stuck (fun φ hφL hφR ↦ ?_) (fun hb ↦ ?_) (fun z y ha ↦ ?_)
    (fun z φ _ hm ↦ ?_) (fun z Γ₁ _ hm ↦ ?_) (fun z φ hop hm ↦ ?_) (fun z Δ₁ Δ₂ hm ↦ ?_)⟩
  · rcases hR φ hφR with ⟨a, ha⟩
    exact modalSatCtx_semi_ne_form x x _ _ (.atom a) ((Multiset.mem_singleton.mp hφL).symm.trans ha)
  · exact modalSatCtx_ne_bot x _ (Multiset.mem_singleton.mp hb).symm
  · exact modalSatCtx_ne_accAtom x _ z y (Multiset.mem_singleton.mp ha).symm
  · exact modalSatCtx_semi_ne_form x z _ _ φ (Multiset.mem_singleton.mp hm).symm
  · have hc : (some Γ₁ : Option (PropContext (basicModalAlphabet A))) = none :=
      congrArg (modalCtorArg .comma 0) (modalSatCtx_inj (Multiset.mem_singleton.mp hm)).2; cases hc
  · rcases hR _ hm with ⟨a, ha⟩; cases hop.symm.trans (congrArg modalExprIsAtom (Option.some.inj
      (congrArg modalCtxForm? (modalSatCtx_inj ha).2 : some φ = some (.atom a))))
  · rcases hR _ hm with ⟨a, ha⟩; exact modalSatCtx_semi_ne_form z x Δ₁ Δ₂ (.atom a) ha

end ModalRelationalCalculusRK

/-! ### Data-Constructor Condition and Example 5.14 -/

section DataConstructorCondition

/-- Conjunctive data-constructor condition: `Γ ∘ Γ' ⊢ Δ` holds in `logic` iff
`{(w : Γ) ∧ (w : Γ')} ⊢_R {(w : Δ)}` holds in `relProves`. -/
def IsConjunctiveDataCtor {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {V : Type w} (logic : PropSequent P → Prop)
    (relProves : Multiset (MetaFormula (fusionLang F P) V) →
      Multiset (MetaFormula (fusionLang F P) V) → Prop)
    (opL : PropContext P → PropContext P → PropContext P) : Prop :=
  ∀ (w : V) (Γ Γ' Δ : PropContext P), logic (opL Γ Γ', Δ) ↔
    relProves {(BoundedMetaFormula.and (satAtom (F := F) (.var w) Γ.toFusionTerm)
      (satAtom (F := F) (.var w) Γ'.toFusionTerm))} {(satAtom (F := F) (.var w) Δ.toFusionTerm)}

/-- Multiset-antecedent conjunctive data-constructor condition on basic validity sequents:
`Γ ∘ Γ' ⊢ Δ` holds in `logic` iff `{(w : Γ), (w : Γ')} ⊢_R {(w : Δ)}` holds in `relProves`. -/
def IsMultisetConjunctiveDataCtor {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w} (logic : PropSequent P → Prop)
    (relProves : Multiset (MetaFormula (fusionLang F P) V) →
      Multiset (MetaFormula (fusionLang F P) V) → Prop)
    (opL : PropContext P → PropContext P → PropContext P) : Prop :=
  ∀ (w : V) (Γ Γ' Δ : PropContext P), logic (opL Γ Γ', Δ) ↔
    relProves {satAtom (F := F) (.var w) Γ.toFusionTerm,
      satAtom (F := F) (.var w) Γ'.toFusionTerm} {satAtom (F := F) (.var w) Δ.toFusionTerm}

/-- Disjunctive data-constructor condition: `Γ ⊢ Δ • Δ'` holds in `logic` iff
`{(w : Γ)} ⊢_R {(w : Δ) ∨ (w : Δ')}` holds in `relProves`. -/
def IsDisjunctiveDataCtor {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {V : Type w} (logic : PropSequent P → Prop)
    (relProves : Multiset (MetaFormula (fusionLang F P) V) →
      Multiset (MetaFormula (fusionLang F P) V) → Prop)
    (opR : PropContext P → PropContext P → PropContext P) : Prop :=
  ∀ (w : V) (Γ Δ Δ' : PropContext P), logic (Γ, opR Δ Δ') ↔
    relProves {satAtom (F := F) (.var w) Γ.toFusionTerm}
      {(BoundedMetaFormula.or (satAtom (F := F) (.var w) Δ.toFusionTerm)
        (satAtom (F := F) (.var w) Δ'.toFusionTerm))}

/-- Multiset-succedent disjunctive data-constructor condition on basic validity sequents:
`Γ ⊢ Δ • Δ'` holds in `logic` iff `{(w : Γ)} ⊢_R {(w : Δ), (w : Δ')}` holds in `relProves`. -/
def IsMultisetDisjunctiveDataCtor {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w} (logic : PropSequent P → Prop)
    (relProves : Multiset (MetaFormula (fusionLang F P) V) →
      Multiset (MetaFormula (fusionLang F P) V) → Prop)
    (opR : PropContext P → PropContext P → PropContext P) : Prop :=
  ∀ (w : V) (Γ Δ Δ' : PropContext P), logic (Γ, opR Δ Δ') ↔
    relProves {satAtom (F := F) (.var w) Γ.toFusionTerm}
      {satAtom (F := F) (.var w) Δ.toFusionTerm, satAtom (F := F) (.var w) Δ'.toFusionTerm}

/-- Combined Section 5.3 data-constructor condition: `opL` is conjunctive and `opR` is
disjunctive for `logic` and `relProves`. -/
def SatisfiesDataConstructorCondition {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w} (logic : PropSequent P → Prop)
    (relProves : Multiset (MetaFormula (fusionLang F P) V) →
      Multiset (MetaFormula (fusionLang F P) V) → Prop)
    (opL opR : PropContext P → PropContext P → PropContext P) : Prop :=
  IsConjunctiveDataCtor logic relProves opL ∧ IsDisjunctiveDataCtor logic relProves opR

/-- Combined multiset data-constructor condition on basic validity sequents. -/
def SatisfiesMultisetDataConstructorCondition {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w} (logic : PropSequent P → Prop)
    (relProves : Multiset (MetaFormula (fusionLang F P) V) →
      Multiset (MetaFormula (fusionLang F P) V) → Prop)
    (opL opR : PropContext P → PropContext P → PropContext P) : Prop :=
  IsMultisetConjunctiveDataCtor logic relProves opL ∧
    IsMultisetDisjunctiveDataCtor logic relProves opR

private theorem modalK_comma_meta_and_iff {A : Type u} {V : Type w} (w : V)
    (Γ Γ' Δ : PropContext (basicModalAlphabet A)) :
    (modalKSemantics.{u, max u w} A).Valid (modalComma Γ Γ') Δ ↔
      MetaConsequence (modalKTheoryFull A V +
          {BoundedMetaFormula.and (modalSatCtx w Γ) (modalSatCtx w Γ')}) {modalSatCtx w Δ} := by
  refine ((modalKTheoryFull_defines_modalKSemantics A V).2 w (modalComma Γ Γ') Δ).symm.trans ?_
  rw [metaConsequence_def, metaConsequence_def]; constructor <;> intro h M _ _ v hv
  · have hΩ : ∀ φ ∈ modalKTheory A V, φ.Realize v Fin.elim0 := fun φ hφ ↦
      hv φ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hφ))))
    have ha : ((BoundedMetaFormula.and (modalSatCtx w Γ) (modalSatCtx w Γ'))).Realize v Fin.elim0 :=
      hv _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
    have hc : (modalSatCtx w (modalComma Γ Γ')).Realize v Fin.elim0 :=
      (realize_satAtom_iff v w _).mpr (((rk_clauses_realize v hΩ).2.2.2.2.1 (v w) Γ Γ').mpr
        ⟨(realize_satAtom_iff v w Γ).mp ha.1, (realize_satAtom_iff v w Γ').mp ha.2⟩)
    exact h M v fun φ hφ ↦ (Multiset.mem_add.mp hφ).elim
      (fun hK ↦ hv φ (Multiset.mem_add.mpr (Or.inl hK))) (Multiset.mem_singleton.mp · ▸ hc)
  · have hΩ : ∀ φ ∈ modalKTheory A V, φ.Realize v Fin.elim0 := fun φ hφ ↦
      hv φ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hφ))))
    have hc := ((rk_clauses_realize v hΩ).2.2.2.2.1 (v w) Γ Γ').mp ((realize_satAtom_iff v w _).mp
      (hv _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))))
    exact h M v fun φ hφ ↦ (Multiset.mem_add.mp hφ).elim
      (fun hK ↦ hv φ (Multiset.mem_add.mpr (Or.inl hK))) (Multiset.mem_singleton.mp · ▸
        ⟨(realize_satAtom_iff v w Γ).mpr hc.1, (realize_satAtom_iff v w Γ').mpr hc.2⟩)

private theorem modalK_comma_meta_multiset_iff {A : Type u} {V : Type w} (w : V)
    (Γ Γ' Δ : PropContext (basicModalAlphabet A)) :
    (modalKSemantics.{u, max u w} A).Valid (modalComma Γ Γ') Δ ↔
      MetaConsequence (modalKTheoryFull A V + {modalSatCtx w Γ, modalSatCtx w Γ'})
        {modalSatCtx w Δ} := by
  refine (modalK_comma_meta_and_iff w Γ Γ' Δ).trans ?_
  rw [metaConsequence_def, metaConsequence_def]; constructor <;> intro h M _ _ v hv
  · exact h M v fun φ hφ ↦ (Multiset.mem_add.mp hφ).elim
      (fun hK ↦ hv φ (Multiset.mem_add.mpr (Or.inl hK))) (Multiset.mem_singleton.mp · ▸
        ⟨hv _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))),
         hv _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem
           (Multiset.mem_singleton_self _))))⟩)
  · have ha : ((BoundedMetaFormula.and (modalSatCtx w Γ) (modalSatCtx w Γ'))).Realize v Fin.elim0 :=
      hv _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
    exact h M v fun φ hφ ↦ (Multiset.mem_add.mp hφ).elim
      (fun hK ↦ hv φ (Multiset.mem_add.mpr (Or.inl hK))) fun h2 ↦
      (Multiset.mem_cons.mp h2).elim (· ▸ ha.1) fun h2' ↦ Multiset.mem_singleton.mp h2' ▸ ha.2

private theorem modalK_semi_meta_or_iff {A : Type u} {V : Type w} (w : V)
    (Γ Δ Δ' : PropContext (basicModalAlphabet A)) :
    (modalKSemantics.{u, max u w} A).Valid Γ (modalSemi Δ Δ') ↔
      MetaConsequence (modalKTheoryFull A V + {modalSatCtx w Γ})
        {.or (modalSatCtx w Δ) (modalSatCtx w Δ')} := by
  refine ((modalKTheoryFull_defines_modalKSemantics A V).2 w Γ (modalSemi Δ Δ')).symm.trans ?_
  rw [metaConsequence_def, metaConsequence_def]; constructor <;> intro h M _ _ v hv
  · have hΩ : ∀ φ ∈ modalKTheory A V, φ.Realize v Fin.elim0 := fun φ hφ ↦
      hv φ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hφ))))
    rcases h M v hv with ⟨ψ, hψ, hsat⟩; rw [Multiset.mem_singleton] at hψ; subst hψ
    exact ⟨_, Multiset.mem_singleton_self _, (((rk_clauses_realize v hΩ).2.2.2.2.2 (v w) Δ Δ').mp
      ((realize_satAtom_iff v w _).mp hsat)).imp
      (realize_satAtom_iff v w Δ).mpr (realize_satAtom_iff v w Δ').mpr⟩
  · have hΩ : ∀ φ ∈ modalKTheory A V, φ.Realize v Fin.elim0 := fun φ hφ ↦
      hv φ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hφ))))
    rcases h M v hv with ⟨ψ, hψ, hsat⟩; rw [Multiset.mem_singleton] at hψ; subst hψ
    exact ⟨_, Multiset.mem_singleton_self _, (realize_satAtom_iff v w _).mpr
      (((rk_clauses_realize v hΩ).2.2.2.2.2 (v w) Δ Δ').mpr ((hsat :
        (modalSatCtx w Δ).Realize v Fin.elim0 ∨ (modalSatCtx w Δ').Realize v Fin.elim0).imp
        (realize_satAtom_iff v w Δ).mp (realize_satAtom_iff v w Δ').mp))⟩

private theorem modalK_semi_meta_multiset_iff {A : Type u} {V : Type w} (w : V)
    (Γ Δ Δ' : PropContext (basicModalAlphabet A)) :
    (modalKSemantics.{u, max u w} A).Valid Γ (modalSemi Δ Δ') ↔
      MetaConsequence (modalKTheoryFull A V + {modalSatCtx w Γ})
        {modalSatCtx w Δ, modalSatCtx w Δ'} := by
  refine (modalK_semi_meta_or_iff w Γ Δ Δ').trans ?_
  rw [metaConsequence_def, metaConsequence_def]; constructor <;> intro h M _ _ v hv
  · rcases h M v hv with ⟨ψ, hψ, hsat⟩; rw [Multiset.mem_singleton] at hψ; subst hψ
    exact (hsat : (modalSatCtx w Δ).Realize v Fin.elim0 ∨
      (modalSatCtx w Δ').Realize v Fin.elim0).elim (⟨_, Multiset.mem_cons_self _ _, ·⟩)
      (⟨_, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _), ·⟩)
  · rcases h M v hv with ⟨ψ, hψ, hsat⟩
    exact ⟨_, Multiset.mem_singleton_self _, (Multiset.mem_cons.mp hψ).elim
      (fun heq ↦ Or.inl (heq ▸ hsat)) (fun h' ↦ Or.inr (Multiset.mem_singleton.mp h' ▸ hsat))⟩

/-- Example 5.14 in $\mathrm{G3c}$ over `modalKTheoryFull A V`: normal modal logic $K$ satisfies
`SatisfiesDataConstructorCondition` across all contexts with `modalComma` and `modalSemi`. -/
theorem modalKG3c_satisfiesDataConstructorCondition (A : Type u) (V : Type w)
    [Countable A] [Countable V] [Infinite V] :
    SatisfiesDataConstructorCondition (F := modalFrameLang)
      (modalKSemantics.{u, max u w} A).logic
      (fun L R ↦ G3cProves (modalKTheoryFull A V + L) R) modalComma modalSemi := by
  have _ : Countable (Σ n, (modalFusionLang A).Functions n) :=
    instCountableFusionFunc modalFrameLang (basicModalAlphabet A)
  have _ : Countable (Σ n, (modalFusionLang A).Relations n) :=
    instCountableFusionRel modalFrameLang (basicModalAlphabet A)
  exact ⟨fun w Γ Γ' Δ ↦ (modalK_comma_meta_and_iff w Γ Γ' Δ).trans
      (g3cProves_iff_metaConsequence _ _).symm,
    fun w Γ Δ Δ' ↦ (modalK_semi_meta_or_iff w Γ Δ Δ').trans
      (g3cProves_iff_metaConsequence _ _).symm⟩

/-- Example 5.14 in the generated relational calculus `RelationalCalculusProves` over
`modalKTheoryFull A V`: normal modal logic $K$ satisfies `SatisfiesMultisetDataConstructorCondition`
across all contexts with `modalComma` and `modalSemi`. -/
theorem modalKR_satisfiesMultisetDataConstructorCondition (A : Type u) (V : Type w)
    [Countable A] [Countable V] [Infinite V] :
    SatisfiesMultisetDataConstructorCondition (F := modalFrameLang)
      (modalKSemantics.{u, max u w} A).logic
      (RelationalCalculusProves (modalKTheoryFull A V)) modalComma modalSemi := by
  have _ : Countable (Σ n, (modalFusionLang A).Functions n) :=
    instCountableFusionFunc modalFrameLang (basicModalAlphabet A)
  have _ : Countable (Σ n, (modalFusionLang A).Relations n) :=
    instCountableFusionRel modalFrameLang (basicModalAlphabet A)
  have hΩ := modalKTheoryFull_isTractableTheory A V
  have ha₁ : ∀ (w : V) (C : PropContext (basicModalAlphabet A)),
      AllMetaAtoms ({modalSatCtx (A := A) w C} :
        Multiset (MetaFormula (modalFusionLang A) V)) := fun w C φ hφ ↦ by
    rw [Multiset.mem_singleton] at hφ; subst hφ; trivial
  have ha₂ : ∀ (w : V) (C₁ C₂ : PropContext (basicModalAlphabet A)),
      AllMetaAtoms ({modalSatCtx (A := A) w C₁, modalSatCtx (A := A) w C₂} :
        Multiset (MetaFormula (modalFusionLang A) V)) := fun w C₁ C₂ φ hφ ↦
    (Multiset.mem_cons.mp hφ).elim (fun h ↦ h ▸ trivial) fun h ↦
      Multiset.mem_singleton.mp h ▸ trivial
  exact ⟨fun w Γ Γ' Δ ↦ ((modalK_comma_meta_multiset_iff w Γ Γ' Δ).trans
      (g3cProves_iff_metaConsequence _ _).symm).trans
      ((g3cTheoryProves_iff_g3cProves hΩ (ha₂ w Γ Γ') (ha₁ w Δ)).trans
        (relationalCalculusProves_iff_g3cTheoryProves _ _ _).symm),
    fun w Γ Δ Δ' ↦ ((modalK_semi_meta_multiset_iff w Γ Δ Δ').trans
      (g3cProves_iff_metaConsequence _ _).symm).trans
      ((g3cTheoryProves_iff_g3cProves hΩ (ha₁ w Γ) (ha₂ w Δ Δ')).trans
        (relationalCalculusProves_iff_g3cTheoryProves _ _ _).symm)⟩

end DataConstructorCondition

/-! ### Basic Validity Sequents and Propositional Encoding -/

section BasicRelationalCalculi

/-- A basic validity sequent (BVS) over alphabet `P` and world-variable type `V`:
a single world variable `world : V` together with two lists of propositional contexts `left` and
`right`, representing `(w : Γ₁), ..., (w : Γ_m) ▷ (w : Δ₁), ..., (w : Δ_n)`. -/
structure BasicValiditySequent (P : PropAlphabet.{u₁, u₂, u₃}) (V : Type w) :
    Type (max u₁ u₂ u₃ w) where
  /-- The single world variable shared by every meta-atom in the sequent. -/
  world : V
  /-- Antecedent list of contexts `Γ₁, ..., Γ_m` labelled by `world`. -/
  left : List (PropContext P)
  /-- Succedent list of contexts `Δ₁, ..., Δ_n` labelled by `world`. -/
  right : List (PropContext P)

/-- Embeds a `BasicValiditySequent` into a first-order meta-sequent in `fusionLang F P`. -/
def BasicValiditySequent.toMetaSequent {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w} (s : BasicValiditySequent P V) :
    FirstOrderSequent (fusionLang F P) V :=
  (Multiset.ofList (s.left.map fun Γ ↦ satAtom (F := F) (.var s.world) Γ.toFusionTerm),
    Multiset.ofList (s.right.map fun Δ ↦ satAtom (F := F) (.var s.world) Δ.toFusionTerm))

/-- Data-constructor encoding configuration `(emptyL, opL, emptyR, opR)` providing the left
conjunctive constructor `∘` and right disjunctive constructor `•` (together with their empty-list
defaults) used to fold a BVS into a propositional sequent `PropSequent P`. -/
structure BasicEncoding (P : PropAlphabet.{u₁, u₂, u₃}) : Type (max u₁ u₂ u₃) where
  /-- Default context for an empty antecedent list. -/ emptyL : PropContext P
  /-- Binary conjunctive data-constructor `∘` for antecedents. -/
  opL : PropContext P → PropContext P → PropContext P
  /-- Default context for an empty succedent list. -/ emptyR : PropContext P
  /-- Binary disjunctive data-constructor `•` for succedents. -/
  opR : PropContext P → PropContext P → PropContext P

/-- Folds a list of antecedent contexts `Γ₁, ..., Γ_m` via `∘` (`⌊ Γ₁, ..., Γ_m ⌋_∘`). -/
def foldLeftCtx {P : PropAlphabet.{u₁, u₂, u₃}} (E : BasicEncoding P) :
    List (PropContext P) → PropContext P
  | [] => E.emptyL | [Γ] => Γ | Γ :: Γ' :: rest => E.opL Γ (foldLeftCtx E (Γ' :: rest))

/-- Folds a list of succedent contexts `Δ₁, ..., Δ_n` via `•` (`⌊ Δ₁, ..., Δ_n ⌋_•`). -/
def foldRightCtx {P : PropAlphabet.{u₁, u₂, u₃}} (E : BasicEncoding P) :
    List (PropContext P) → PropContext P
  | [] => E.emptyR | [Δ] => Δ | Δ :: Δ' :: rest => E.opR Δ (foldRightCtx E (Δ' :: rest))

/-- Propositional encoding `ν(Π̄^w ▷ Σ̄^w) := ⌊Π̄^w⌋_∘ ▷ ⌊Σ̄^w⌋_•` of a basic validity sequent. -/
def BasicValiditySequent.encode {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (E : BasicEncoding P) (s : BasicValiditySequent P V) : PropSequent P :=
  (foldLeftCtx E s.left, foldRightCtx E s.right)

/-- A basic rule is a sequent rule over `BasicValiditySequent P V`. -/
abbrev BasicRule (P : PropAlphabet.{u₁, u₂, u₃}) (V : Type w) : Type (max u₁ u₂ u₃ w) :=
  SeqRule (BasicValiditySequent P V)

/-- A basic relational calculus is a `SeqCalculus` whose sequents are `BasicValiditySequent P V`. -/
abbrev BasicRelationalCalculus (P : PropAlphabet.{u₁, u₂, u₃}) (V : Type w) :
    Type (max u₁ u₂ u₃ w) := SeqCalculus (BasicValiditySequent P V)

/-- Propositional encoding `ν(r)` of a basic rule `r`: relates `s₀` to `ps₀` whenever there is
an instance of `r` whose conclusion encodes to `s₀` and whose premises encode pointwise to `ps₀`. -/
def BasicRule.encode {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (E : BasicEncoding P) (r : BasicRule P V) : SeqRule (PropSequent P) :=
  fun s₀ ps₀ ↦ ∃ (s : BasicValiditySequent P V) (ps : List (BasicValiditySequent P V)),
    r s ps ∧ s.encode E = s₀ ∧ ps.map (BasicValiditySequent.encode E) = ps₀

/-- Propositional encoding `ν(R)` of a basic relational calculus `R`: `{ ν(r) | r ∈ R }`. -/
def BasicRelationalCalculus.encode {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (E : BasicEncoding P) (R : BasicRelationalCalculus P V) : SeqCalculus (PropSequent P) where
  rules := BasicRule.encode E '' R.rules
  hasAxiom := by
    rcases R.hasAxiom with ⟨r, hr, s, hs⟩
    exact ⟨BasicRule.encode E r, ⟨r, hr, rfl⟩, s.encode E, s, [], hs, rfl, rfl⟩

/-- Viewing a basic relational calculus `R` as a side-condition-free `ConstraintCalculus` with
constraint type `Empty`. -/
def BasicRelationalCalculus.toConstraintCalculus {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (R : BasicRelationalCalculus P V) : ConstraintCalculus (BasicValiditySequent P V) Empty :=
  (fun (r : BasicRule P V) (s : BasicValiditySequent P V)
      (ps : List (BasicValiditySequent P V ⊕ Empty)) ↦
    r s (ps.filterMap (Sum.elim some Empty.elim))) '' R.rules

/-- Valuation (ergo) `ν : Unit → BasicValiditySequent P V → PropSequent P` induced by
`BasicValiditySequent.encode E`. -/
def basicErgo {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w} (E : BasicEncoding P) :
    Ergo Unit (BasicValiditySequent P V) (PropSequent P) := fun _ s ↦ s.encode E

/-- Trivial constraint satisfaction on `Empty`. -/
def emptyHolds : Unit → Empty → Prop := fun _ e ↦ Empty.elim e

/-- A basic rule `r` is world-invariant (schematic in world variables) when every rule instance
depends only on the propositional encodings of its conclusion and premises. -/
def BasicRule.IsWorldInvariant {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (E : BasicEncoding P) (r : BasicRule P V) : Prop :=
  ∀ {s s' : BasicValiditySequent P V} {ps ps' : List (BasicValiditySequent P V)},
    r s ps → s.encode E = s'.encode E →
    ps.map (BasicValiditySequent.encode E) = ps'.map (BasicValiditySequent.encode E) →
    r s' ps'

/-- A basic relational calculus `R` is world-invariant when every rule `r ∈ R.rules` is
world-invariant. -/
def BasicRelationalCalculus.IsWorldInvariant {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (E : BasicEncoding P) (R : BasicRelationalCalculus P V) : Prop :=
  ∀ r ∈ R.rules, BasicRule.IsWorldInvariant E r

private theorem filterMap_erase_roots {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (E : BasicEncoding P) (i : Unit)
    (ps : List (ReductionTree (BasicValiditySequent P V) Empty ⊕ Empty)) :
    (ps.filterMap (Sum.elim (fun t' ↦ some (t'.eraseConstraints (basicErgo E i)))
        (fun _ ↦ none))).map SeqTree.root =
      (ps.filterMap (Sum.elim (fun t' ↦ some t'.root) Empty.elim)).map
        (BasicValiditySequent.encode E) := by
  induction ps with
  | nil => rfl
  | cons p ps' ihp => cases p with
    | inl t' => simp only [List.filterMap_cons, Sum.elim_inl, List.map_cons,
        ReductionTree.root_eraseConstraints, basicErgo, ihp]
    | inr e => exact Empty.elim e

private theorem filterMap_root_eq_map {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (ps : List (ReductionTree (BasicValiditySequent P V) Empty ⊕ Empty)) :
    ps.filterMap (Sum.elim (fun t' ↦ some t'.root) Empty.elim) =
      (ps.map (Sum.map ReductionTree.root id)).filterMap (Sum.elim some Empty.elim) := by
  induction ps with
  | nil => rfl
  | cons p ps' ihp => cases p with | inl _ => simp [ihp] | inr e => exact Empty.elim e

/-- Faithfulness of propositional encoding: every basic relational calculus `R` (viewed as a
constraint calculus with no side conditions) is faithful to its propositional encoding
`R.encode E`. -/
theorem basicRelationalCalculus_faithful {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (E : BasicEncoding P) (R : BasicRelationalCalculus P V) :
    R.toConstraintCalculus.IsFaithfulTo emptyHolds (basicErgo E) (R.encode E) := by
  intro t ht i _; induction ht with
  | @node s ps r hr happ _ ih =>
      rcases hr with ⟨r₀, hr₀, rfl⟩; simp only [ReductionTree.eraseConstraints_node]
      refine IsSeqProof.step (BasicRule.encode E r₀) ⟨r₀, hr₀, rfl⟩ ⟨s,
        (ps.map (Sum.map ReductionTree.root id)).filterMap (Sum.elim some Empty.elim), happ, rfl,
        (filterMap_root_eq_map ps) ▸ (filterMap_erase_roots E i ps).symm⟩ fun c hc ↦ ?_
      simp only [List.mem_filterMap] at hc; rcases hc with ⟨p, hp, hpc⟩
      cases p with
      | inl t' => simp only [Sum.elim_inl, Option.some.injEq] at hpc; subst hpc
                  exact ih t' hp (fun e _ ↦ Empty.elim e)
      | inr e => exact Empty.elim e

private theorem pmap_eq_self_of_eq {α : Type u} (l : List α)
    (P : α → Prop) (hP : ∀ a ∈ l, P a) (f : (a : α) → P a → α)
    (hf : ∀ a ha, f a (hP a ha) = a) : l.pmap f hP = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.pmap, hf x (List.mem_cons_self ..), List.cons.injEq, true_and]
      exact ih (fun a ha ↦ hP a (List.mem_cons_of_mem x ha))
        (fun a ha ↦ hf a (List.mem_cons_of_mem x ha))

/-- Adequacy of propositional encoding: every world-invariant basic relational calculus `R` is
adequate for its propositional encoding `R.encode E`. -/
theorem basicRelationalCalculus_adequate {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (E : BasicEncoding P) (R : BasicRelationalCalculus P V) (hinv : R.IsWorldInvariant E) :
    R.toConstraintCalculus.IsAdequateFor emptyHolds (basicErgo E) (R.encode E) := by
  intro d hd
  have hlift : ∀ d', IsSeqProof (R.encode E) d' →
      ∃ t : ReductionTree (BasicValiditySequent P V) Empty,
        IsConstraintReduction R.toConstraintCalculus t ∧
          t.eraseConstraints (basicErgo E ()) = d' := by
    intro d' hd'; induction hd' with
    | @step s₀ ts r hr happ _ ih =>
        rcases hr with ⟨r₀, hr₀, rfl⟩; rcases happ with ⟨s, ps, hrs, hs_eq, hps_eq⟩; classical
        let lifted : List (ReductionTree (BasicValiditySequent P V) Empty) :=
          ts.pmap (fun c hc ↦ Classical.choose (ih c hc)) (fun _ hc ↦ hc)
        have herase : lifted.map (ReductionTree.eraseConstraints (basicErgo E ())) = ts := by
          simp only [lifted, List.map_pmap]
          exact pmap_eq_self_of_eq ts (· ∈ ts) (fun _ h ↦ h)
            (fun c hc ↦ (Classical.choose (ih c hc)).eraseConstraints (basicErgo E ()))
            (fun c hc ↦ (Classical.choose_spec (ih c hc)).2)
        have hroots_enc : (lifted.map ReductionTree.root).map (BasicValiditySequent.encode E) =
            ts.map SeqTree.root := by
          rw [← herase, List.map_map, List.map_map]
          exact List.map_congr_left fun t' _ ↦ by simp [basicErgo]
        have hr_lifted := hinv r₀ hr₀ hrs rfl (hps_eq.trans hroots_enc.symm)
        refine ⟨.node s (lifted.map Sum.inl), IsConstraintReduction.node
          (fun s' qs ↦ r₀ s' (qs.filterMap (Sum.elim some Empty.elim))) ⟨r₀, hr₀, rfl⟩ ?_ ?_, ?_⟩
        · have hsimp : ((lifted.map Sum.inl : List (_ ⊕ Empty)).map
              (Sum.map ReductionTree.root id)).filterMap (Sum.elim some Empty.elim) =
              lifted.map ReductionTree.root := by
            simp only [List.map_map]
            induction lifted with | nil => rfl | cons _ _ ihl => simpa using ihl
          simpa only [hsimp] using hr_lifted
        · intro t' ht'; simp only [List.mem_map, Sum.inl.injEq] at ht'
          rcases ht' with ⟨t'', ht'', rfl⟩; simp only [lifted, List.mem_pmap] at ht''
          rcases ht'' with ⟨c, hc, rfl⟩; exact (Classical.choose_spec (ih c hc)).1
        · simp only [ReductionTree.eraseConstraints_node, basicErgo, hs_eq]; congr 1
          have hfm : (lifted.map (Sum.inl : _ → _ ⊕ Empty)).filterMap
              (Sum.elim (fun t' ↦ some (t'.eraseConstraints (basicErgo E ()))) (fun _ ↦ none)) =
              lifted.map (ReductionTree.eraseConstraints (basicErgo E ())) := by
            induction lifted with | nil => rfl | cons _ _ ihl => simp [ihl]
          rw [hfm, herase]
  rcases hlift d hd with ⟨t, ht, herase⟩; exact ⟨t, ht, (), fun c _ ↦ Empty.elim c, herase⟩

/-- Global soundness and completeness of a world-invariant basic relational calculus `R` from
soundness and completeness of its propositional encoding `R.encode E`. -/
theorem basicRelationalCalculus_sound_complete_of_encoding
    {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (E : BasicEncoding P) (R : BasicRelationalCalculus P V)
    (hinv : R.IsWorldInvariant E) (logic : PropSequent P → Prop)
    (hsound : (R.encode E).IsSoundFor logic) (hcomp : (R.encode E).IsCompleteFor logic) :
    R.toConstraintCalculus.IsSoundFor emptyHolds (basicErgo E) logic ∧
    R.toConstraintCalculus.IsCompleteFor emptyHolds (basicErgo E) logic :=
  ⟨(basicRelationalCalculus_faithful E R).isSoundFor hsound,
    (basicRelationalCalculus_adequate E R hinv).isCompleteFor hcomp⟩

/-- Canonical `BasicEncoding` for `basicModalAlphabet A` using `modalComma` (`∘`) on the left,
`modalSemi` (`•`) on the right, and `modalEmpty` for empty lists. -/
def modalBasicEncoding (A : Type u) : BasicEncoding (basicModalAlphabet A) where
  emptyL := modalEmpty; opL := modalComma; emptyR := modalEmpty; opR := modalSemi

/-- Non-vacuity witness: a concrete world-invariant basic modal relational calculus consisting of
identity and conjunction-right over `BasicValiditySequent (basicModalAlphabet A) ℕ`. -/
def sampleBasicModalCalculus (A : Type u) :
    BasicRelationalCalculus (basicModalAlphabet A) ℕ where
  rules :=
    { fun s ps ↦ ps = [] ∧
        (s.encode (modalBasicEncoding A)).1 = (s.encode (modalBasicEncoding A)).2,
      fun s ps ↦ ∃ (Γ Δ : PropContext (basicModalAlphabet A))
          (φ ψ : PropExpr (basicModalAlphabet A)),
        s.encode (modalBasicEncoding A) = (Γ, modalComma Δ (.form (modalAnd φ ψ))) ∧
        ps.map (BasicValiditySequent.encode (modalBasicEncoding A)) =
          [(Γ, modalComma Δ (.form φ)), (Γ, modalComma Δ (.form ψ))] }
  hasAxiom :=
    ⟨fun s ps ↦ ps = [] ∧
        (s.encode (modalBasicEncoding A)).1 = (s.encode (modalBasicEncoding A)).2,
      Or.inl rfl, ⟨0, [], []⟩, rfl, rfl⟩

/-- `sampleBasicModalCalculus A` is world-invariant, hence both faithful and adequate for its
propositional encoding. -/
theorem sampleBasicModalCalculus_faithful_adequate (A : Type u) :
    (sampleBasicModalCalculus A).toConstraintCalculus.IsFaithfulTo
      emptyHolds (basicErgo (modalBasicEncoding A))
      ((sampleBasicModalCalculus A).encode (modalBasicEncoding A)) ∧
    (sampleBasicModalCalculus A).toConstraintCalculus.IsAdequateFor
      emptyHolds (basicErgo (modalBasicEncoding A))
      ((sampleBasicModalCalculus A).encode (modalBasicEncoding A)) := by
  refine ⟨basicRelationalCalculus_faithful _ _, basicRelationalCalculus_adequate _ _ ?_⟩
  intro r hr s s' ps ps' hrs hs hps
  rcases hr with rfl | rfl
  · rcases hrs with ⟨rfl, heq⟩
    exact ⟨by cases ps' with | nil => rfl | cons _ _ => simp at hps, by rw [← hs]; exact heq⟩
  · rcases hrs with ⟨Γ, Δ, φ, ψ, heq1, heq2⟩
    exact ⟨Γ, Δ, φ, ψ, hs.symm.trans heq1, hps.symm.trans heq2⟩

end BasicRelationalCalculi

end Papers.arxiv_2301_02125
