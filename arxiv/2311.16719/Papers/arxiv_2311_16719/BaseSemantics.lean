module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, Alexander V. Gheorghiu, David J.
   Pym, "Proof-theoretic Semantics for the Logic of Bunched Implications", arXiv:2311.16719
   (v1), https://arxiv.org/abs/2311.16719v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16719.Bunch
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Base-extension Semantics for BI: Bases, Bunch Extension, and Support

Formalization of Sections 3.1–3.2 (`sec:der-in-a-base`, `sec:support`) of *Proof-theoretic
Semantics for the Logic of Bunched Implications* (`arXiv:2311.16719v1`): atomic sequents
`AtSequent`, atomic rules `AtRule`, bases `Base`, derivability in a base `BaseDerives`,
bunch-extension `BunchExt` (`⪰`), the support relations `SupportsFormula`, `SupportsBunch`, and
`SupportsCtx`, validity `Valid`, and the worked examples under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_16719.AtSequent`: sequent of atoms `P ▷ p`.
- `Papers.arxiv_2311_16719.AtRule`: atomic rule with a finite set of premise sequents and a
  conclusion sequent, together with `AtRule.ofList`.
- `Papers.arxiv_2311_16719.Base`, `Papers.arxiv_2311_16719.emptyBase`: bases as sets of
  atomic rules and the empty base `∅`.
- `Papers.arxiv_2311_16719.BaseDerives`: inductive derivability relation in a base.
- `Papers.arxiv_2311_16719.BunchExt`: bunch-extension relation `⪰` and its compositionality
  under contextual bunch substitution.
- `Papers.arxiv_2311_16719.SupportsFormula`, `Papers.arxiv_2311_16719.SupportsBunch`,
  `Papers.arxiv_2311_16719.SupportsCtx`: base-extension support judgment for BI formulas,
  bunches, and contextual sequents.
- `Papers.arxiv_2311_16719.Valid`: semantic validity across all bases.

## Source correspondence

- `manuscript.tex` (`def:atomic-sequent`, line 542): `AtSequent`.
- `def:atomic-rule` (line 546): `AtRule`, `AtRule.ofList`.
- `def:base` (line 564): `Base`, `emptyBase`.
- `ex:atomic-rule` (line 570), `ex:derivability-in-a-base` (line 617):
  `example_atomicRule_and_equiv_empty`.
- `def:derivability-in-a-base` (line 603): `BaseDerives`.
- `prop:der-monotone-on-bases` (line 627): `BaseDerives.mono_base`.
- `def:bunch-stronger-than` (line 640): `BunchExt`.
- `ex:bunchstrongerthan` (line 649): `example_bunchExt`.
- `prop:bunch-weaker-compositional` (line 653): `BunchExt.plug`.
- `def:support` (line 669), `fig:suppBI` (line 761): `SupportsFormula`, `SupportsBunch`,
  `SupportsCtx`, and the `supportsFormula_*_iff` / `supportsBunch_*_iff` / `supportsCtx_iff`
  characterizations.
- `def:validity` (line 855): `Valid`.
- Example (line 862): `example_support_emptyBase`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_16719

universe u v

/-! ### Atomic Sequents, Atomic Rules, and Bases -/

/-- A sequent of atoms `P ▷ p`, consisting of an antecedent bunch `ctx` and a goal atom `goal`. -/
@[ext]
structure AtSequent (At : Type u) : Type u where
  /-- Antecedent bunch of atoms. -/
  ctx : Bunch At
  /-- Consequent atom. -/
  goal : At
  deriving DecidableEq

/-- An atomic rule `(P₁ ▷ p₁, ..., Pₙ ▷ pₙ) ⇒ (P ▷ p)` consisting of a finite set of premise
atomic sequents and a conclusion atomic sequent. -/
@[ext]
structure AtRule (At : Type u) : Type u where
  /-- Finite set of premise atomic sequents. -/
  premises : Set (AtSequent At)
  /-- Witness that the set of premises is finite. -/
  finite : premises.Finite
  /-- Conclusion atomic sequent. -/
  conclusion : AtSequent At

namespace AtRule

/-- Construct an atomic rule from a finite list of premise sequents and a conclusion sequent,
without requiring decidable equality on `At`. -/
def ofList {At : Type u} (ps : List (AtSequent At)) (c : AtSequent At) : AtRule At where
  premises := {s | s ∈ ps}
  finite := ps.finite_toSet
  conclusion := c

/-- Membership in the premises of `AtRule.ofList ps c` coincides with list membership in `ps`. -/
@[simp]
theorem ofList_premises {At : Type u} (ps : List (AtSequent At)) (c : AtSequent At)
    (s : AtSequent At) : s ∈ (ofList ps c).premises ↔ s ∈ ps :=
  Iff.rfl

/-- The conclusion of `AtRule.ofList ps c` is `c`. -/
@[simp]
theorem ofList_conclusion {At : Type u} (ps : List (AtSequent At)) (c : AtSequent At) :
    (ofList ps c).conclusion = c :=
  rfl

/-- An atomic rule constructed from the empty list of premises is an atomic axiom. -/
@[simp]
theorem ofList_nil_premises {At : Type u} (c : AtSequent At) :
    (ofList ([] : List (AtSequent At)) c).premises = ∅ := by
  ext s
  simp

/-- An atomic rule constructed from a singleton list has singleton premises. -/
@[simp]
theorem ofList_singleton_premises {At : Type u} (s c : AtSequent At) :
    (ofList [s] c).premises = {s} := by
  ext t
  simp

end AtRule

/-- A base is a set of atomic rules. -/
abbrev Base (At : Type u) : Type u := Set (AtRule At)

/-- The empty base containing no atomic rules. -/
def emptyBase {At : Type u} : Base At := ∅

/-- No atomic rule belongs to the empty base. -/
@[simp]
theorem mem_emptyBase {At : Type u} (r : AtRule At) : r ∈ (emptyBase : Base At) ↔ False :=
  Iff.rfl

/-- Every base extends the empty base. -/
@[simp]
theorem emptyBase_subset {At : Type u} (B : Base At) : (emptyBase : Base At) ⊆ B :=
  Set.empty_subset B

/-- Equality characterization of `emptyBase`. -/
theorem emptyBase_eq_empty {At : Type u} : (emptyBase : Base At) = ∅ :=
  rfl

/-! ### Derivability in a Base -/

/-- Derivability in a base `B`, where `BaseDerives B P p` means `P ⊢_B p`. -/
inductive BaseDerives {At : Type u} (B : Base At) : Bunch At → At → Prop
  /-- Atomic tautology: `p ⊢_B p`. -/
  | taut (p : At) : BaseDerives B (.leaf p) p
  /-- Atomic axiom in `B`: if `⇒ (P ▷ p) ∈ B`, then `P ⊢_B p`. -/
  | initial {r : AtRule At} :
      r ∈ B → r.premises = ∅ → BaseDerives B r.conclusion.ctx r.conclusion.goal
  /-- Application of an atomic rule in `B`. -/
  | rule {r : AtRule At} :
      r ∈ B → (∀ s ∈ r.premises, BaseDerives B s.ctx s.goal) →
      BaseDerives B r.conclusion.ctx r.conclusion.goal
  /-- Additive weakening inside a contextual bunch. -/
  | weak (C : CtxBunch At) {Q : Bunch At} (Q' : Bunch At) {p : At} :
      BaseDerives B (C.plug Q) p → BaseDerives B (C.plug (.acomma Q Q')) p
  /-- Additive contraction inside a contextual bunch. -/
  | cont (C : CtxBunch At) {Q : Bunch At} {p : At} :
      BaseDerives B (C.plug (.acomma Q Q)) p → BaseDerives B (C.plug Q) p
  /-- Coherent equivalence congruence inside a contextual bunch. -/
  | exch (C : CtxBunch At) {Q Q' : Bunch At} {p : At} :
      BaseDerives B (C.plug Q) p → Q ≡ Q' → BaseDerives B (C.plug Q') p
  /-- Atomic cut inside a contextual bunch. -/
  | cut (C : CtxBunch At) {T : Bunch At} {q p : At} :
      BaseDerives B T q → BaseDerives B (C.plug (.leaf q)) p → BaseDerives B (C.plug T) p

namespace BaseDerives

/-- Derivability in a base is invariant under coherent equivalence of the antecedent bunch. -/
theorem of_bunchEquiv {At : Type u} {B : Base At} {Γ Γ' : Bunch At} {p : At}
    (hEquiv : Γ ≡ Γ') (hDer : BaseDerives B Γ p) : BaseDerives B Γ' p :=
  BaseDerives.exch .hole hDer hEquiv

/-- Symmetric exchange inside a contextual bunch. -/
theorem exch_symm {At : Type u} {B : Base At} (C : CtxBunch At) {Q Q' : Bunch At} {p : At}
    (hDer : BaseDerives B (C.plug Q) p) (hEquiv : Q' ≡ Q) : BaseDerives B (C.plug Q') p :=
  BaseDerives.exch C hDer hEquiv.symm

/-- Derivability in a base is monotone with respect to base extension. -/
theorem mono_base {At : Type u} {B C : Base At} {T : Bunch At} {p : At}
    (hBC : B ⊆ C) (h : BaseDerives B T p) : BaseDerives C T p := by
  induction h with
  | taut p => exact taut p
  | initial hr hp => exact initial (hBC hr) hp
  | rule hr _ ih => exact rule (hBC hr) ih
  | weak K Q' _ ih => exact weak K Q' ih
  | cont K _ ih => exact cont K ih
  | exch K _ hEq ih => exact exch K ih hEq
  | cut K _ _ ih₁ ih₂ => exact cut K ih₁ ih₂

/-- Left-hand additive weakening inside a contextual bunch. -/
theorem weak_left {At : Type u} {B : Base At} (C : CtxBunch At) (Q' : Bunch At)
    {Q : Bunch At} {p : At} (h : BaseDerives B (C.plug Q) p) :
    BaseDerives B (C.plug (.acomma Q' Q)) p :=
  exch C (weak C Q' h) (BunchEquiv.acomma_comm Q Q')

/-- Top-level right additive weakening. -/
theorem weak_acomma {At : Type u} {B : Base At} {Q : Bunch At} (Q' : Bunch At) {p : At}
    (h : BaseDerives B Q p) : BaseDerives B (.acomma Q Q') p :=
  weak .hole Q' h

/-- Top-level left additive weakening. -/
theorem weak_acomma_left {At : Type u} {B : Base At} (Q' : Bunch At) {Q : Bunch At} {p : At}
    (h : BaseDerives B Q p) : BaseDerives B (.acomma Q' Q) p :=
  weak_left .hole Q' h

/-- Top-level additive contraction. -/
theorem cont_top {At : Type u} {B : Base At} {Q : Bunch At} {p : At}
    (h : BaseDerives B (.acomma Q Q) p) : BaseDerives B Q p :=
  cont .hole h

/-- Top-level atomic cut. -/
theorem cut_top {At : Type u} {B : Base At} {T : Bunch At} {q p : At}
    (hT : BaseDerives B T q) (hq : BaseDerives B (.leaf q) p) : BaseDerives B T p :=
  cut .hole hT hq

/-- Applying an atomic axiom constructed via `AtRule.ofList [] ⟨P, p⟩` in `B`. -/
theorem of_axiom {At : Type u} {B : Base At} {P : Bunch At} {p : At}
    (hr : AtRule.ofList ([] : List (AtSequent At)) ⟨P, p⟩ ∈ B) : BaseDerives B P p :=
  initial hr (AtRule.ofList_nil_premises _)

/-- Applying an atomic rule constructed via `AtRule.ofList ps ⟨P, p⟩` in `B`. -/
theorem of_rule_list {At : Type u} {B : Base At} {ps : List (AtSequent At)}
    {P : Bunch At} {p : At} (hr : AtRule.ofList ps ⟨P, p⟩ ∈ B)
    (hps : ∀ s ∈ ps, BaseDerives B s.ctx s.goal) : BaseDerives B P p :=
  rule hr (fun s hs => hps s ((AtRule.ofList_premises ps ⟨P, p⟩ s).mp hs))

end BaseDerives

/-! ### Bunch-Extension Relation -/

/-- The bunch-extension relation `Γ₁ ⪰ Γ₂`: the least transitive relation closing coherent
equivalence and contextual additive weakening `C(Δ ; Δ') ⪰ C(Δ)`. -/
inductive BunchExt {X : Type u} : Bunch X → Bunch X → Prop
  /-- Single contextual weakening step modulo coherent equivalence. -/
  | step {Γ : Bunch X} (C : CtxBunch X) (Δ Δ' : Bunch X) :
      Γ ≡ C.plug (.acomma Δ Δ') → BunchExt Γ (C.plug Δ)
  /-- Transitivity of bunch extension. -/
  | trans {Γ₁ Γ₂ Γ₃ : Bunch X} : BunchExt Γ₁ Γ₂ → BunchExt Γ₂ Γ₃ → BunchExt Γ₁ Γ₃

/-- Scoped notation `Γ₁ ⪰ Γ₂` for bunch extension `BunchExt Γ₁ Γ₂`. -/
scoped infix:50 " ⪰ " => BunchExt

namespace BunchExt

/-- Coherent equivalence implies bunch extension, via `C = hole` and `Δ' = aunit`. -/
theorem of_equiv {X : Type u} {Γ Γ' : Bunch X} (h : Γ ≡ Γ') : Γ ⪰ Γ' :=
  step .hole Γ' .aunit (h.trans (BunchEquiv.acomma_aunit Γ').symm)

/-- Bunch extension is reflexive. -/
@[refl]
theorem refl {X : Type u} (Γ : Bunch X) : Γ ⪰ Γ :=
  of_equiv (BunchEquiv.refl Γ)

/-- Reflexivity of bunch extension with implicit argument. -/
theorem rfl {X : Type u} {Γ : Bunch X} : Γ ⪰ Γ :=
  refl Γ

/-- Pre-composing bunch extension on the left with coherent equivalence. -/
theorem of_equiv_left {X : Type u} {Γ₁ Γ₂ Γ₃ : Bunch X}
    (h₁ : Γ₁ ≡ Γ₂) (h₂ : Γ₂ ⪰ Γ₃) : Γ₁ ⪰ Γ₃ :=
  trans (of_equiv h₁) h₂

/-- Post-composing bunch extension on the right with coherent equivalence. -/
theorem of_equiv_right {X : Type u} {Γ₁ Γ₂ Γ₃ : Bunch X}
    (h₁ : Γ₁ ⪰ Γ₂) (h₂ : Γ₂ ≡ Γ₃) : Γ₁ ⪰ Γ₃ :=
  trans h₁ (of_equiv h₂)

/-- Compositionality of bunch extension under contextual bunch substitution: if `S ⪰ T`, then
`C.plug S ⪰ C.plug T`. -/
theorem plug {X : Type u} (C : CtxBunch X) {S T : Bunch X} (h : S ⪰ T) :
    C.plug S ⪰ C.plug T := by
  induction h with
  | step D Δ Δ' hEq =>
    rw [← CtxBunch.plug_comp C D Δ]
    refine step (C.comp D) Δ Δ' ?_
    rw [CtxBunch.plug_comp]
    exact BunchEquiv.cong C hEq
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Bunch extension on the left child of an additive comma. -/
theorem acomma_left {X : Type u} {S T : Bunch X} (Δ : Bunch X) (h : S ⪰ T) :
    .acomma S Δ ⪰ .acomma T Δ :=
  plug (.acommaLeft .hole Δ) h

/-- Bunch extension on the right child of an additive comma. -/
theorem acomma_right {X : Type u} (Γ : Bunch X) {S T : Bunch X} (h : S ⪰ T) :
    .acomma Γ S ⪰ .acomma Γ T :=
  plug (.acommaRight Γ .hole) h

/-- Congruence of bunch extension in both children of an additive comma. -/
theorem acomma_mono {X : Type u} {S₁ T₁ S₂ T₂ : Bunch X}
    (h₁ : S₁ ⪰ T₁) (h₂ : S₂ ⪰ T₂) : .acomma S₁ S₂ ⪰ .acomma T₁ T₂ :=
  trans (acomma_left S₂ h₁) (acomma_right T₁ h₂)

/-- Bunch extension on the left child of a multiplicative comma. -/
theorem mcomma_left {X : Type u} {S T : Bunch X} (Δ : Bunch X) (h : S ⪰ T) :
    .mcomma S Δ ⪰ .mcomma T Δ :=
  plug (.mcommaLeft .hole Δ) h

/-- Bunch extension on the right child of a multiplicative comma. -/
theorem mcomma_right {X : Type u} (Γ : Bunch X) {S T : Bunch X} (h : S ⪰ T) :
    .mcomma Γ S ⪰ .mcomma Γ T :=
  plug (.mcommaRight Γ .hole) h

/-- Congruence of bunch extension in both children of a multiplicative comma. -/
theorem mcomma_mono {X : Type u} {S₁ T₁ S₂ T₂ : Bunch X}
    (h₁ : S₁ ⪰ T₁) (h₂ : S₂ ⪰ T₂) : .mcomma S₁ S₂ ⪰ .mcomma T₁ T₂ :=
  trans (mcomma_left S₂ h₁) (mcomma_right T₁ h₂)

/-- Additive combination extends its left component. -/
theorem acomma_weak {X : Type u} (Γ Δ : Bunch X) : .acomma Γ Δ ⪰ Γ :=
  step .hole Γ Δ (BunchEquiv.refl _)

/-- Additive combination extends its right component. -/
theorem acomma_weak_left {X : Type u} (Γ Δ : Bunch X) : .acomma Γ Δ ⪰ Δ :=
  step .hole Δ Γ (BunchEquiv.acomma_comm Γ Δ)

/-- Functorial action of `f : X → Y` preserves bunch extension. -/
theorem map {X : Type u} {Y : Type v} (f : X → Y) {Γ Δ : Bunch X} (h : Γ ⪰ Δ) :
    Γ.map f ⪰ Δ.map f := by
  induction h with
  | step C Δ₁ Δ₂ hEq =>
    rw [← CtxBunch.plug_map f C Δ₁]
    refine step (C.map f) (Δ₁.map f) (Δ₂.map f) ?_
    rw [← Bunch.map_acomma, CtxBunch.plug_map]
    exact BunchEquiv.map f hEq
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂

end BunchExt

/-- Derivability in a base is monotone with respect to bunch extension `S ⪰ T`. -/
theorem BaseDerives.mono_bunchExt {At : Type u} {B : Base At} {S T : Bunch At} {p : At}
    (hExt : S ⪰ T) (hDer : BaseDerives B T p) : BaseDerives B S p := by
  induction hExt with
  | step C Δ Δ' hEq =>
    exact BaseDerives.of_bunchEquiv hEq.symm (BaseDerives.weak C Δ' hDer)
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hDer)

/-- Contextual monotonicity of base derivability along bunch extension `S ⪰ T`. -/
theorem BaseDerives.mono_bunchExt_ctx {At : Type u} {B : Base At} (C : CtxBunch At)
    {S T : Bunch At} {p : At} (hExt : S ⪰ T) (hDer : BaseDerives B (C.plug T) p) :
    BaseDerives B (C.plug S) p :=
  BaseDerives.mono_bunchExt (BunchExt.plug C hExt) hDer

/-! ### Support in a Base and Validity -/

/-- Support of a BI formula `φ` in a base `B` relative to an atomic bunch `S`, written
`S ⊩_B φ`. Defined by structural recursion on `φ`. -/
def SupportsFormula {At : Type u} : Base At → Bunch At → BIFormula At → Prop
  | B, S, .atom p => BaseDerives B S p
  | B, S, .and φ ψ =>
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : CtxBunch At) (p : At),
        (∀ ⦃Y : Base At⦄, X ⊆ Y → ∀ (T : Bunch At),
          (∃ Q₁ Q₂ : Bunch At, T ⪰ Q₁ ∧ T ⪰ Q₂ ∧
            SupportsFormula Y Q₁ φ ∧ SupportsFormula Y Q₂ ψ) →
          BaseDerives Y (U.plug T) p) →
        BaseDerives X (U.plug S) p
  | B, S, .mand φ ψ =>
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : CtxBunch At) (p : At),
        (∀ ⦃Y : Base At⦄, X ⊆ Y → ∀ (T : Bunch At),
          (∃ Q₁ Q₂ : Bunch At, T ⪰ .mcomma Q₁ Q₂ ∧
            SupportsFormula Y Q₁ φ ∧ SupportsFormula Y Q₂ ψ) →
          BaseDerives Y (U.plug T) p) →
        BaseDerives X (U.plug S) p
  | B, S, .or φ ψ =>
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : CtxBunch At) (p : At),
        (∀ ⦃Y : Base At⦄, X ⊆ Y → ∀ (T : Bunch At),
          SupportsFormula Y T φ → BaseDerives Y (U.plug T) p) →
        (∀ ⦃Y : Base At⦄, X ⊆ Y → ∀ (T : Bunch At),
          SupportsFormula Y T ψ → BaseDerives Y (U.plug T) p) →
        BaseDerives X (U.plug S) p
  | B, S, .imp φ ψ =>
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : Bunch At),
        SupportsFormula X U φ → SupportsFormula X (.acomma S U) ψ
  | B, S, .wand φ ψ =>
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : Bunch At),
        SupportsFormula X U φ → SupportsFormula X (.mcomma S U) ψ
  | B, S, .bot => ∀ (U : CtxBunch At) (p : At), BaseDerives B (U.plug S) p
  | B, S, .top =>
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : CtxBunch At) (p : At),
        BaseDerives X (U.plug .aunit) p → BaseDerives X (U.plug S) p
  | B, S, .mtop =>
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : CtxBunch At) (p : At),
        BaseDerives X (U.plug .munit) p → BaseDerives X (U.plug S) p

/-- Support of a bunch of BI formulas `Γ` in a base `B` relative to an atomic bunch `S`,
written `S ⊩_B Γ`. -/
def SupportsBunch {At : Type u} (B : Base At) : Bunch At → Bunch (BIFormula At) → Prop
  | S, .leaf φ => SupportsFormula B S φ
  | _, .aunit => True
  | S, .munit => S ⪰ .munit
  | S, .acomma Γ Δ =>
      ∃ Q₁ Q₂ : Bunch At, S ⪰ Q₁ ∧ S ⪰ Q₂ ∧ SupportsBunch B Q₁ Γ ∧ SupportsBunch B Q₂ Δ
  | S, .mcomma Γ Δ =>
      ∃ Q₁ Q₂ : Bunch At, S ⪰ .mcomma Q₁ Q₂ ∧ SupportsBunch B Q₁ Γ ∧ SupportsBunch B Q₂ Δ

/-- Contextual support judgment `Γ ⊩_B^{R(·)} ψ`: for every extension `X ⊇ B` and every
atomic bunch `U` supporting `Γ` in `X`, the plugged bunch `R(U)` supports `ψ` in `X`. -/
def SupportsCtx {At : Type u} (B : Base At) (R : CtxBunch At)
    (Γ : Bunch (BIFormula At)) (ψ : BIFormula At) : Prop :=
  ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : Bunch At),
    SupportsBunch X U Γ → SupportsFormula X (R.plug U) ψ

/-- Semantic validity of a BI sequent `Γ ▷ φ`: `Γ ⊩_B^{(·)} φ` holds in every base `B`. -/
def Valid {At : Type u} (Γ : Bunch (BIFormula At)) (φ : BIFormula At) : Prop :=
  ∀ (B : Base At), SupportsCtx B .hole Γ φ

/-! ### Clauses of the Support Relation -/

/-- Atomic clause `(At)`: `S ⊩_B p ↔ S ⊢_B p`. -/
@[simp]
theorem supportsFormula_atom_iff {At : Type u} (B : Base At) (S : Bunch At) (p : At) :
    SupportsFormula B S (.atom p) ↔ BaseDerives B S p :=
  Iff.rfl

/-- Additive conjunction clause `(∧)` of support. -/
theorem supportsFormula_and_iff {At : Type u} (B : Base At) (S : Bunch At)
    (φ ψ : BIFormula At) :
    SupportsFormula B S (.and φ ψ) ↔
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : CtxBunch At) (p : At),
        SupportsCtx X U (.acomma (.leaf φ) (.leaf ψ)) (.atom p) →
        SupportsFormula X (U.plug S) (.atom p) :=
  Iff.rfl

/-- Multiplicative conjunction clause `(*)` of support. -/
theorem supportsFormula_mand_iff {At : Type u} (B : Base At) (S : Bunch At)
    (φ ψ : BIFormula At) :
    SupportsFormula B S (.mand φ ψ) ↔
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : CtxBunch At) (p : At),
        SupportsCtx X U (.mcomma (.leaf φ) (.leaf ψ)) (.atom p) →
        SupportsFormula X (U.plug S) (.atom p) :=
  Iff.rfl

/-- Additive disjunction clause `(∨)` of support. -/
theorem supportsFormula_or_iff {At : Type u} (B : Base At) (S : Bunch At)
    (φ ψ : BIFormula At) :
    SupportsFormula B S (.or φ ψ) ↔
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : CtxBunch At) (p : At),
        SupportsCtx X U (.leaf φ) (.atom p) →
        SupportsCtx X U (.leaf ψ) (.atom p) →
        SupportsFormula X (U.plug S) (.atom p) :=
  Iff.rfl

/-- Intuitionistic implication clause `(→)` of support. -/
theorem supportsFormula_imp_iff {At : Type u} (B : Base At) (S : Bunch At)
    (φ ψ : BIFormula At) :
    SupportsFormula B S (.imp φ ψ) ↔
      SupportsCtx B (.acommaRight S .hole) (.leaf φ) ψ :=
  Iff.rfl

/-- Magic wand clause `(-*)` of support. -/
theorem supportsFormula_wand_iff {At : Type u} (B : Base At) (S : Bunch At)
    (φ ψ : BIFormula At) :
    SupportsFormula B S (.wand φ ψ) ↔
      SupportsCtx B (.mcommaRight S .hole) (.leaf φ) ψ :=
  Iff.rfl

/-- Additive falsity clause `(⊥)` of support. -/
theorem supportsFormula_bot_iff {At : Type u} (B : Base At) (S : Bunch At) :
    SupportsFormula B S .bot ↔
      ∀ (U : CtxBunch At) (p : At), SupportsFormula B (U.plug S) (.atom p) :=
  Iff.rfl

/-- Additive truth clause `(⊤)` of support. -/
theorem supportsFormula_top_iff {At : Type u} (B : Base At) (S : Bunch At) :
    SupportsFormula B S .top ↔
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : CtxBunch At) (p : At),
        SupportsFormula X (U.plug .aunit) (.atom p) →
        SupportsFormula X (U.plug S) (.atom p) :=
  Iff.rfl

/-- Multiplicative unit truth clause `(⊤*)` of support. -/
theorem supportsFormula_mtop_iff {At : Type u} (B : Base At) (S : Bunch At) :
    SupportsFormula B S .mtop ↔
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : CtxBunch At) (p : At),
        SupportsFormula X (U.plug .munit) (.atom p) →
        SupportsFormula X (U.plug S) (.atom p) :=
  Iff.rfl

/-- Leaf clause of bunch support. -/
@[simp]
theorem supportsBunch_leaf_iff {At : Type u} (B : Base At) (S : Bunch At) (φ : BIFormula At) :
    SupportsBunch B S (.leaf φ) ↔ SupportsFormula B S φ :=
  Iff.rfl

/-- Additive unit clause `(∅_+)` of bunch support. -/
@[simp]
theorem supportsBunch_aunit_iff {At : Type u} (B : Base At) (S : Bunch At) :
    SupportsBunch B S .aunit ↔ True :=
  Iff.rfl

/-- Multiplicative unit clause `(∅_×)` of bunch support. -/
@[simp]
theorem supportsBunch_munit_iff {At : Type u} (B : Base At) (S : Bunch At) :
    SupportsBunch B S .munit ↔ S ⪰ .munit :=
  Iff.rfl

/-- Additive comma clause `(;)` of bunch support. -/
@[simp]
theorem supportsBunch_acomma_iff {At : Type u} (B : Base At) (S : Bunch At)
    (Γ Δ : Bunch (BIFormula At)) :
    SupportsBunch B S (.acomma Γ Δ) ↔
      ∃ Q₁ Q₂ : Bunch At, S ⪰ Q₁ ∧ S ⪰ Q₂ ∧ SupportsBunch B Q₁ Γ ∧ SupportsBunch B Q₂ Δ :=
  Iff.rfl

/-- Multiplicative comma clause `(,)` of bunch support. -/
@[simp]
theorem supportsBunch_mcomma_iff {At : Type u} (B : Base At) (S : Bunch At)
    (Γ Δ : Bunch (BIFormula At)) :
    SupportsBunch B S (.mcomma Γ Δ) ↔
      ∃ Q₁ Q₂ : Bunch At, S ⪰ .mcomma Q₁ Q₂ ∧ SupportsBunch B Q₁ Γ ∧ SupportsBunch B Q₂ Δ :=
  Iff.rfl

/-- Inference clause `(Inf)` of contextual support. -/
theorem supportsCtx_iff {At : Type u} (B : Base At) (R : CtxBunch At)
    (Γ : Bunch (BIFormula At)) (ψ : BIFormula At) :
    SupportsCtx B R Γ ψ ↔
      ∀ ⦃X : Base At⦄, B ⊆ X → ∀ (U : Bunch At),
        SupportsBunch X U Γ → SupportsFormula X (R.plug U) ψ :=
  Iff.rfl

/-- Validity of a sequent `Γ ▷ φ` in terms of empty-context support across all bases. -/
theorem valid_iff {At : Type u} (Γ : Bunch (BIFormula At)) (φ : BIFormula At) :
    Valid Γ φ ↔ ∀ (B : Base At), SupportsCtx B .hole Γ φ :=
  Iff.rfl

/-! ### Examples from Sections 3.1 and 3.2 -/

/-- Atomic rule and derivability example: the singleton base `B` containing
`((p ▷ s), (s ; q ▷ r)) ⇒ (p ; q ▷ r)` is strictly contained in the schematic family `C` over all
`x, y, z, w`, and both bases have the exact same derivability relation as `emptyBase` via `cut`. -/
theorem example_atomicRule_and_equiv_empty {At : Type u} [Nontrivial At] (p q r s : At) :
    let mkRule (x y z w : At) : AtRule At :=
      AtRule.ofList
        [⟨.leaf x, w⟩, ⟨.acomma (.leaf w) (.leaf y), z⟩]
        ⟨.acomma (.leaf x) (.leaf y), z⟩
    let B : Base At := {mkRule p q r s}
    let C : Base At := {ρ | ∃ x y z w : At, ρ = mkRule x y z w}
    B ⊆ C ∧ B ≠ C ∧
      (∀ (P : Bunch At) (a : At), BaseDerives B P a ↔ BaseDerives emptyBase P a) ∧
      (∀ (P : Bunch At) (a : At), BaseDerives C P a ↔ BaseDerives emptyBase P a) := by
  intro mkRule B C
  have hBC : B ⊆ C := by
    intro ρ hρ
    rw [Set.mem_singleton_iff] at hρ
    subst hρ
    exact ⟨p, q, r, s, rfl⟩
  have hne : B ≠ C := by
    intro hEq
    obtain ⟨x, hx⟩ := exists_ne p
    have hxC : mkRule x q r s ∈ C := ⟨x, q, r, s, rfl⟩
    rw [← hEq] at hxC
    rw [Set.mem_singleton_iff] at hxC
    have hctx :
        (mkRule x q r s).conclusion.ctx = (mkRule p q r s).conclusion.ctx :=
      congrArg (fun ρ => ρ.conclusion.ctx) hxC
    dsimp only [mkRule, AtRule.ofList_conclusion] at hctx
    injection hctx with hleft _
    injection hleft with hxp
    exact hx hxp
  have hC_empty : ∀ (P : Bunch At) (a : At), BaseDerives C P a → BaseDerives emptyBase P a := by
    intro P a hDer
    induction hDer with
    | taut a' => exact BaseDerives.taut a'
    | initial hr hp =>
      rcases hr with ⟨x, y, z, w, rfl⟩
      have hmem : (⟨.leaf x, w⟩ : AtSequent At) ∈ (mkRule x y z w).premises := by
        simp [mkRule]
      rw [hp] at hmem
      exact absurd hmem (Set.notMem_empty _)
    | rule hr _ ih =>
      rcases hr with ⟨x, y, z, w, rfl⟩
      have h1 : BaseDerives emptyBase (.leaf x) w := ih ⟨.leaf x, w⟩ (by simp [mkRule])
      have h2 : BaseDerives emptyBase (.acomma (.leaf w) (.leaf y)) z :=
        ih ⟨.acomma (.leaf w) (.leaf y), z⟩ (by simp [mkRule])
      exact BaseDerives.cut (.acommaLeft .hole (.leaf y)) h1 h2
    | weak K Q' _ ih => exact BaseDerives.weak K Q' ih
    | cont K _ ih => exact BaseDerives.cont K ih
    | exch K _ hEq ih => exact BaseDerives.exch K ih hEq
    | cut K _ _ ih₁ ih₂ => exact BaseDerives.cut K ih₁ ih₂
  refine ⟨hBC, hne, ?_, ?_⟩
  · intro P a
    refine ⟨fun h => hC_empty P a (BaseDerives.mono_base hBC h), ?_⟩
    exact BaseDerives.mono_base (Set.empty_subset B)
  · intro P a
    refine ⟨hC_empty P a, BaseDerives.mono_base (Set.empty_subset C)⟩

/-- Bunch-extension example: `((p , q) ; u) , r ⪰ p , (q , r)`. -/
theorem example_bunchExt {At : Type u} (p q r u : At) :
    (((Bunch.leaf p).mcomma (.leaf q)).acomma (.leaf u)).mcomma (.leaf r) ⪰
      (Bunch.leaf p).mcomma ((Bunch.leaf q).mcomma (.leaf r)) := by
  have h₁ :
      (((Bunch.leaf p).mcomma (.leaf q)).acomma (.leaf u)).mcomma (.leaf r) ⪰
        ((Bunch.leaf p).mcomma (.leaf q)).mcomma (.leaf r) :=
    BunchExt.step (.mcommaLeft .hole (.leaf r))
      (.mcomma (.leaf p) (.leaf q)) (.leaf u) (BunchEquiv.refl _)
  have h₂ :
      ((Bunch.leaf p).mcomma (.leaf q)).mcomma (.leaf r) ⪰
        (Bunch.leaf p).mcomma ((Bunch.leaf q).mcomma (.leaf r)) :=
    BunchExt.of_equiv (BunchEquiv.mcomma_assoc (.leaf p) (.leaf q) (.leaf r))
  exact BunchExt.trans h₁ h₂

/-- Support judgment example in the empty base:
`((p , q) ; u) , r ⊩_∅ p , (q * r)`. -/
theorem example_support_emptyBase {At : Type u} (p q r u : At) :
    SupportsBunch emptyBase
      ((((Bunch.leaf p).mcomma (.leaf q)).acomma (.leaf u)).mcomma (.leaf r))
      (.mcomma (.leaf (.atom p)) (.leaf (.mand (.atom q) (.atom r)))) := by
  refine ⟨.leaf p, .mcomma (.leaf q) (.leaf r), example_bunchExt p q r u, ?_, ?_⟩
  · exact BaseDerives.taut p
  · rw [supportsBunch_leaf_iff, supportsFormula_mand_iff]
    intro X _ U s hCtx
    rw [supportsCtx_iff] at hCtx
    refine hCtx Set.Subset.rfl (.mcomma (.leaf q) (.leaf r)) ?_
    exact ⟨.leaf q, .leaf r, BunchExt.rfl, BaseDerives.taut q, BaseDerives.taut r⟩

end Papers.arxiv_2311_16719
