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

public import Papers.arxiv_2311_16719.BaseSemantics

/-!
# Literal Natural Base Construction and Counterexamples (`fig:baseN`)

Formalization of the literal natural base `paperNaturalBase` specified in Figure 5 (`fig:baseN`)
and line 1884 of *Proof-theoretic Semantics for the Logic of Bunched Implications*
(`arXiv:2311.16719v2`), together with machine-checked counterexamples under standard Lean axioms
showing why `bot-elim` requires an ambient contextual bunch `U(·)` and why the context schemas
`Δ, Λ, Λ', U` in `fig:baseN` must range over all `Bunches(At)` and `CtxBunch At` rather than
`Bunches(Ξ)` alone:

1. `bot-elim` without an ambient contextual bunch fails to establish the `⊥` clause of
   `prop:flat-connective` and fails to establish `lem:flatequivalence` for `⊥ ∈ Ξ`.
2. Restricting context schemas to `Bunches(Ξ)` fails to establish the `*` clause (`mand-elim`)
   and the right-to-left `-*` clause (`wand-intro`) of `prop:flat-connective` when extending the
   base with axioms mentioning atoms outside `flat '' Ξ`.

## Main declarations

- `Papers.arxiv_2311_16719.CtxBunch.AllLeaves`: leaf-wise predicate on contextual bunches.
- `Papers.arxiv_2311_16719.PaperNaturalRule` and
  `Papers.arxiv_2311_16719.paperNaturalBase`: literal schema of `fig:baseN` restricted to
  `Ξ`-formulas and `Ξ`-bunches with non-contextual `bot-elim`.
- `Papers.arxiv_2311_16719.erratum_botElim_counterexample` and
  `Papers.arxiv_2311_16719.erratum_botElim_flat_counterexample`: verified counterexamples for
  non-contextual `bot-elim`.
- `Papers.arxiv_2311_16719.erratum_mand_counterexample`: verified counterexample for
  `Bunches(Ξ)`-restricted `mand-elim`.
- `Papers.arxiv_2311_16719.erratum_wand_counterexample`: verified counterexample for
  `Bunches(Ξ)`-restricted `wand-intro`.
-/

@[expose] public section

namespace Papers.arxiv_2311_16719

universe u v

/-! ### Contextual Bunch Leaf Predicate and Literal Natural Base -/

namespace CtxBunch

/-- Predicate expressing that every leaf occurring in the side bunches of a contextual bunch `C`
satisfies `P`. -/
def AllLeaves {X : Type u} (P : X → Prop) : CtxBunch X → Prop
  | .hole => True
  | .acommaLeft C Δ => C.AllLeaves P ∧ Δ.AllLeaves P
  | .acommaRight Γ C => Γ.AllLeaves P ∧ C.AllLeaves P
  | .mcommaLeft C Δ => C.AllLeaves P ∧ Δ.AllLeaves P
  | .mcommaRight Γ C => Γ.AllLeaves P ∧ C.AllLeaves P

/-- Every leaf of `.hole` vacuously satisfies `P`. -/
@[simp] theorem allLeaves_hole {X : Type u} (P : X → Prop) :
    (hole : CtxBunch X).AllLeaves P ↔ True := Iff.rfl

/-- Leaf-predicate characterization for `acommaLeft`. -/
@[simp] theorem allLeaves_acommaLeft {X : Type u} (P : X → Prop) (C : CtxBunch X) (Δ : Bunch X) :
    (acommaLeft C Δ).AllLeaves P ↔ C.AllLeaves P ∧ Δ.AllLeaves P := Iff.rfl

/-- Leaf-predicate characterization for `acommaRight`. -/
@[simp] theorem allLeaves_acommaRight {X : Type u} (P : X → Prop) (Γ : Bunch X) (C : CtxBunch X) :
    (acommaRight Γ C).AllLeaves P ↔ Γ.AllLeaves P ∧ C.AllLeaves P := Iff.rfl

/-- Leaf-predicate characterization for `mcommaLeft`. -/
@[simp] theorem allLeaves_mcommaLeft {X : Type u} (P : X → Prop) (C : CtxBunch X) (Δ : Bunch X) :
    (mcommaLeft C Δ).AllLeaves P ↔ C.AllLeaves P ∧ Δ.AllLeaves P := Iff.rfl

/-- Leaf-predicate characterization for `mcommaRight`. -/
@[simp] theorem allLeaves_mcommaRight {X : Type u} (P : X → Prop) (Γ : Bunch X) (C : CtxBunch X) :
    (mcommaRight Γ C).AllLeaves P ↔ Γ.AllLeaves P ∧ C.AllLeaves P := Iff.rfl

/-- Plugging `Δ` into `C` has all leaves satisfying `P` iff both `C` and `Δ` do. -/
@[simp]
theorem allLeaves_plug {X : Type u} (P : X → Prop) (C : CtxBunch X) (Δ : Bunch X) :
    (C.plug Δ).AllLeaves P ↔ C.AllLeaves P ∧ Δ.AllLeaves P := by
  induction C with
  | hole => simp
  | acommaLeft C Θ ih =>
    simp only [CtxBunch.plug_acommaLeft, Bunch.allLeaves_acomma, ih, allLeaves_acommaLeft]; tauto
  | acommaRight Γ C ih =>
    simp only [CtxBunch.plug_acommaRight, Bunch.allLeaves_acomma, ih, allLeaves_acommaRight]; tauto
  | mcommaLeft C Θ ih =>
    simp only [CtxBunch.plug_mcommaLeft, Bunch.allLeaves_mcomma, ih, allLeaves_mcommaLeft]; tauto
  | mcommaRight Γ C ih =>
    simp only [CtxBunch.plug_mcommaRight, Bunch.allLeaves_mcomma, ih, allLeaves_mcommaRight]; tauto

end CtxBunch

/-- Literal atomic rule schemas of `fig:baseN` under the restriction that all formula parameters
and all leaves of context bunches `Δ, Λ, Λ', C` lie in `Ξ`, and `bot-elim` has no ambient
contextual bunch. -/
inductive PaperNaturalRule {At : Type u} (Ξ : Set (BIFormula At)) (flat : BIFormula At → At) :
    AtRule At → Prop
  /-- Structural identity rule `id`. -/
  | id {σ : BIFormula At} : σ ∈ Ξ →
      PaperNaturalRule Ξ flat (AtRule.ofList [] ⟨.leaf (flat σ), flat σ⟩)
  /-- Structural exchange rule `exch`. -/
  | exch {σ : BIFormula At} {Δ Δ' : Bunch (BIFormula At)} :
      σ ∈ Ξ → Δ.AllLeaves (· ∈ Ξ) → Δ'.AllLeaves (· ∈ Ξ) → Δ ≡ Δ' →
      PaperNaturalRule Ξ flat (AtRule.ofList [⟨Δ'.map flat, flat σ⟩] ⟨Δ.map flat, flat σ⟩)
  /-- Structural additive weakening rule `weak`. -/
  | weak {σ : BIFormula At} (C : CtxBunch (BIFormula At)) {Λ Λ' : Bunch (BIFormula At)} :
      σ ∈ Ξ → C.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) → Λ'.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨(C.plug Λ).map flat, flat σ⟩]
          ⟨(C.plug (.acomma Λ Λ')).map flat, flat σ⟩)
  /-- Structural additive contraction rule `cont`. -/
  | cont {σ : BIFormula At} (C : CtxBunch (BIFormula At)) {Λ : Bunch (BIFormula At)} :
      σ ∈ Ξ → C.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨(C.plug (.acomma Λ Λ)).map flat, flat σ⟩]
          ⟨(C.plug Λ).map flat, flat σ⟩)
  /-- Multiplicative unit introduction `mtop-intro`. -/
  | mtopIntro : (.mtop : BIFormula At) ∈ Ξ →
      PaperNaturalRule Ξ flat (AtRule.ofList [] ⟨.munit, flat .mtop⟩)
  /-- Multiplicative unit elimination `mtop-elim`. -/
  | mtopElim (C : CtxBunch (BIFormula At)) {Λ : Bunch (BIFormula At)} (p : At) :
      (.mtop : BIFormula At) ∈ Ξ → C.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨(C.plug .munit).map flat, p⟩, ⟨Λ.map flat, flat .mtop⟩]
          ⟨(C.plug Λ).map flat, p⟩)
  /-- Magic wand introduction `wand-intro`. -/
  | wandIntro {σ τ : BIFormula At} {Δ : Bunch (BIFormula At)} :
      σ ∈ Ξ → τ ∈ Ξ → (.wand σ τ) ∈ Ξ → Δ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨(Bunch.mcomma Δ (.leaf σ)).map flat, flat τ⟩]
          ⟨Δ.map flat, flat (.wand σ τ)⟩)
  /-- Magic wand elimination `wand-elim`. -/
  | wandElim {σ τ : BIFormula At} {Δ Λ : Bunch (BIFormula At)} :
      σ ∈ Ξ → τ ∈ Ξ → (.wand σ τ) ∈ Ξ → Δ.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨Δ.map flat, flat (.wand σ τ)⟩, ⟨Λ.map flat, flat σ⟩]
          ⟨(Bunch.mcomma Δ Λ).map flat, flat τ⟩)
  /-- Multiplicative conjunction introduction `mand-intro`. -/
  | mandIntro {σ τ : BIFormula At} {Δ Λ : Bunch (BIFormula At)} :
      σ ∈ Ξ → τ ∈ Ξ → (.mand σ τ) ∈ Ξ → Δ.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨Δ.map flat, flat σ⟩, ⟨Λ.map flat, flat τ⟩]
          ⟨(Bunch.mcomma Δ Λ).map flat, flat (.mand σ τ)⟩)
  /-- Multiplicative conjunction elimination `mand-elim`. -/
  | mandElim (C : CtxBunch (BIFormula At)) {σ τ : BIFormula At} {Λ : Bunch (BIFormula At)}
      (p : At) : σ ∈ Ξ → τ ∈ Ξ → (.mand σ τ) ∈ Ξ → C.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList
          [⟨(C.plug (.mcomma (.leaf σ) (.leaf τ))).map flat, p⟩, ⟨Λ.map flat, flat (.mand σ τ)⟩]
          ⟨(C.plug Λ).map flat, p⟩)
  /-- Additive truth introduction `atop-intro`. -/
  | topIntro : (.top : BIFormula At) ∈ Ξ →
      PaperNaturalRule Ξ flat (AtRule.ofList [] ⟨.aunit, flat .top⟩)
  /-- Additive truth elimination `atop-elim`. -/
  | topElim (C : CtxBunch (BIFormula At)) {Λ : Bunch (BIFormula At)} (p : At) :
      (.top : BIFormula At) ∈ Ξ → C.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨(C.plug .aunit).map flat, p⟩, ⟨Λ.map flat, flat .top⟩]
          ⟨(C.plug Λ).map flat, p⟩)
  /-- Intuitionistic implication introduction `to-intro`. -/
  | impIntro {σ τ : BIFormula At} {Δ : Bunch (BIFormula At)} :
      σ ∈ Ξ → τ ∈ Ξ → (.imp σ τ) ∈ Ξ → Δ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨(Bunch.acomma Δ (.leaf σ)).map flat, flat τ⟩]
          ⟨Δ.map flat, flat (.imp σ τ)⟩)
  /-- Intuitionistic implication elimination `to-elim`. -/
  | impElim {σ τ : BIFormula At} {Δ Λ : Bunch (BIFormula At)} :
      σ ∈ Ξ → τ ∈ Ξ → (.imp σ τ) ∈ Ξ → Δ.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨Δ.map flat, flat (.imp σ τ)⟩, ⟨Λ.map flat, flat σ⟩]
          ⟨(Bunch.acomma Δ Λ).map flat, flat τ⟩)
  /-- Additive conjunction introduction `land-intro`. -/
  | andIntro {σ τ : BIFormula At} {Δ Λ : Bunch (BIFormula At)} :
      σ ∈ Ξ → τ ∈ Ξ → (.and σ τ) ∈ Ξ → Δ.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨Δ.map flat, flat σ⟩, ⟨Λ.map flat, flat τ⟩]
          ⟨(Bunch.acomma Δ Λ).map flat, flat (.and σ τ)⟩)
  /-- Additive conjunction elimination `land-elim`. -/
  | andElim (C : CtxBunch (BIFormula At)) {σ τ : BIFormula At} {Λ : Bunch (BIFormula At)}
      (p : At) : σ ∈ Ξ → τ ∈ Ξ → (.and σ τ) ∈ Ξ → C.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList
          [⟨(C.plug (.acomma (.leaf σ) (.leaf τ))).map flat, p⟩, ⟨Λ.map flat, flat (.and σ τ)⟩]
          ⟨(C.plug Λ).map flat, p⟩)
  /-- Left additive disjunction introduction `lor-intro`. -/
  | orIntroL {σ₁ σ₂ : BIFormula At} {Δ : Bunch (BIFormula At)} :
      σ₁ ∈ Ξ → σ₂ ∈ Ξ → (.or σ₁ σ₂) ∈ Ξ → Δ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨Δ.map flat, flat σ₁⟩] ⟨Δ.map flat, flat (.or σ₁ σ₂)⟩)
  /-- Right additive disjunction introduction `lor-intro`. -/
  | orIntroR {σ₁ σ₂ : BIFormula At} {Δ : Bunch (BIFormula At)} :
      σ₁ ∈ Ξ → σ₂ ∈ Ξ → (.or σ₁ σ₂) ∈ Ξ → Δ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList [⟨Δ.map flat, flat σ₂⟩] ⟨Δ.map flat, flat (.or σ₁ σ₂)⟩)
  /-- Additive disjunction elimination `lor-elim`. -/
  | orElim (C : CtxBunch (BIFormula At)) {σ τ : BIFormula At} {Λ : Bunch (BIFormula At)}
      (p : At) : σ ∈ Ξ → τ ∈ Ξ → (.or σ τ) ∈ Ξ → C.AllLeaves (· ∈ Ξ) → Λ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat
        (AtRule.ofList
          [⟨(C.plug (.leaf σ)).map flat, p⟩, ⟨(C.plug (.leaf τ)).map flat, p⟩,
            ⟨Λ.map flat, flat (.or σ τ)⟩]
          ⟨(C.plug Λ).map flat, p⟩)
  /-- Non-contextual additive falsity elimination `bot-elim`. -/
  | botElim {Δ : Bunch (BIFormula At)} (p : At) :
      (.bot : BIFormula At) ∈ Ξ → Δ.AllLeaves (· ∈ Ξ) →
      PaperNaturalRule Ξ flat (AtRule.ofList [⟨Δ.map flat, flat .bot⟩] ⟨Δ.map flat, p⟩)

/-- The literal natural base of `fig:baseN` under the `Bunches(Ξ)` and non-contextual `bot-elim`
specification. -/
def paperNaturalBase {At : Type u} (Ξ : Set (BIFormula At)) (flat : BIFormula At → At) : Base At :=
  { r : AtRule At | PaperNaturalRule Ξ flat r }

/-- Membership in `paperNaturalBase Ξ flat` characterizes `PaperNaturalRule Ξ flat`. -/
@[simp]
theorem mem_paperNaturalBase_iff {At : Type u} (Ξ : Set (BIFormula At))
    (flat : BIFormula At → At) (r : AtRule At) :
    r ∈ paperNaturalBase Ξ flat ↔ PaperNaturalRule Ξ flat r := Iff.rfl

/-! ### Set-Valued Bunch Models for Counterexample Soundness -/

/-- Set-valued interpretation of atomic bunches in a commutative monoid `(α, z, add)` relative to
an atomic valuation `v : At → Set α`. -/
def bunchSet {At : Type u} {α : Type v} (z : α) (add : α → α → α)
    (v : At → Set α) : Bunch At → Set α
  | .leaf p => v p
  | .aunit => Set.univ
  | .munit => {z}
  | .acomma S T => bunchSet z add v S ∩ bunchSet z add v T
  | .mcomma S T => { w | ∃ x ∈ bunchSet z add v S, ∃ y ∈ bunchSet z add v T, w = add x y }

/-- Interpretation of a single-atom leaf in `bunchSet`. -/
@[simp] theorem bunchSet_leaf {At : Type u} {α : Type v} (z : α) (add : α → α → α)
    (v : At → Set α) (p : At) : bunchSet z add v (.leaf p) = v p := rfl

/-- Interpretation of the additive unit in `bunchSet`. -/
@[simp] theorem bunchSet_aunit {At : Type u} {α : Type v} (z : α) (add : α → α → α)
    (v : At → Set α) : bunchSet z add v .aunit = Set.univ := rfl

/-- Interpretation of the multiplicative unit in `bunchSet`. -/
@[simp] theorem bunchSet_munit {At : Type u} {α : Type v} (z : α) (add : α → α → α)
    (v : At → Set α) : bunchSet z add v .munit = {z} := rfl

/-- Interpretation of an additive comma in `bunchSet`. -/
@[simp] theorem bunchSet_acomma {At : Type u} {α : Type v} (z : α) (add : α → α → α)
    (v : At → Set α) (S T : Bunch At) :
    bunchSet z add v (.acomma S T) = bunchSet z add v S ∩ bunchSet z add v T := rfl

/-- Membership characterization for a multiplicative comma in `bunchSet`. -/
@[simp] theorem mem_bunchSet_mcomma {At : Type u} {α : Type v} (z : α) (add : α → α → α)
    (v : At → Set α) (S T : Bunch At) (w : α) :
    w ∈ bunchSet z add v (.mcomma S T) ↔
      ∃ x ∈ bunchSet z add v S, ∃ y ∈ bunchSet z add v T, w = add x y := Iff.rfl

private theorem bunchSet_plug_mono {At : Type u} {α : Type v} (z : α) (add : α → α → α)
    (v : At → Set α) (C : CtxBunch At) {A B : Bunch At}
    (hAB : bunchSet z add v A ⊆ bunchSet z add v B) :
    bunchSet z add v (C.plug A) ⊆ bunchSet z add v (C.plug B) := by
  induction C with
  | hole => exact hAB
  | acommaLeft _ _ ih => exact Set.inter_subset_inter_left _ ih
  | acommaRight _ _ ih => exact Set.inter_subset_inter_right _ ih
  | mcommaLeft _ _ ih => rintro w ⟨x, hx, y, hy, rfl⟩; exact ⟨x, ih hx, y, hy, rfl⟩
  | mcommaRight _ _ ih => rintro w ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, ih hy, rfl⟩

private theorem bunchSet_plug_congr {At : Type u} {α : Type v} (z : α) (add : α → α → α)
    (v : At → Set α) (C : CtxBunch At) {A B : Bunch At}
    (hAB : bunchSet z add v A = bunchSet z add v B) :
    bunchSet z add v (C.plug A) = bunchSet z add v (C.plug B) :=
  Set.Subset.antisymm (bunchSet_plug_mono z add v C hAB.subset)
    (bunchSet_plug_mono z add v C hAB.symm.subset)

private theorem bunchSet_equiv {At : Type u} {α : Type v} {z : α} {add : α → α → α}
    (hAssoc : ∀ a b c : α, add (add a b) c = add a (add b c))
    (hComm : ∀ a b : α, add a b = add b a) (hZero : ∀ a : α, add a z = a)
    (v : At → Set α) {S T : Bunch At} (h : S ≡ T) :
    bunchSet z add v S = bunchSet z add v T := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | acomma_assoc => ext w; simp [and_assoc]
  | acomma_comm => ext w; simp [and_comm]
  | acomma_aunit => ext w; simp
  | mcomma_assoc =>
    ext w; constructor
    · rintro ⟨u, ⟨x, hx, y, hy, rfl⟩, z', hz', rfl⟩
      exact ⟨x, hx, add y z', ⟨y, hy, z', hz', rfl⟩, hAssoc x y z'⟩
    · rintro ⟨x, hx, u, ⟨y, hy, z', hz', rfl⟩, rfl⟩
      exact ⟨add x y, ⟨x, hx, y, hy, rfl⟩, z', hz', (hAssoc x y z').symm⟩
  | mcomma_comm =>
    ext w; constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, hComm x y⟩
  | mcomma_munit =>
    ext w; constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rw [bunchSet_munit, Set.mem_singleton_iff] at hy; subst hy; simpa [hZero x] using hx
    · intro hw; exact ⟨w, hw, z, rfl, (hZero w).symm⟩
  | cong C _ ih => exact bunchSet_plug_congr z add v C ih

private theorem bunchSet_hom {At : Type u} {α : Type v} {z : α} {add : α → α → α}
    {v : At → Set α} (f : α → α) (hfz : f z = z)
    (hfAdd : ∀ a b : α, f (add a b) = add (f a) (f b))
    {S : Bunch At} (hfS : S.AllLeaves (fun q => ∀ x ∈ v q, f x ∈ v q)) :
    ∀ x ∈ bunchSet z add v S, f x ∈ bunchSet z add v S := by
  induction S with
  | leaf => exact hfS
  | aunit => intro x _; trivial
  | munit => intro x hx; rw [bunchSet_munit, Set.mem_singleton_iff] at hx ⊢; subst hx; exact hfz
  | acomma _ _ ih₁ ih₂ => intro x hx; exact ⟨ih₁ hfS.1 x hx.1, ih₂ hfS.2 x hx.2⟩
  | mcomma _ _ ih₁ ih₂ =>
    rintro w ⟨x, hx, y, hy, rfl⟩; exact ⟨f x, ih₁ hfS.1 x hx, f y, ih₂ hfS.2 y hy, hfAdd x y⟩

private theorem bunchSet_plug_hom {At : Type u} {α : Type v} {z : α} {add : α → α → α}
    {v : At → Set α} (f : α → α) (hfz : f z = z)
    (hfAdd : ∀ a b : α, f (add a b) = add (f a) (f b))
    {C : CtxBunch At} (hfC : C.AllLeaves (fun q => ∀ x ∈ v q, f x ∈ v q))
    {A B : Bunch At} (hfAB : ∀ y ∈ bunchSet z add v A, f y ∈ bunchSet z add v B) :
    ∀ x ∈ bunchSet z add v (C.plug A), f x ∈ bunchSet z add v (C.plug B) := by
  induction C with
  | hole => exact hfAB
  | acommaLeft _ _ ih => intro x hx; exact ⟨ih hfC.1 x hx.1, bunchSet_hom f hfz hfAdd hfC.2 x hx.2⟩
  | acommaRight _ _ ih => intro x hx; exact ⟨bunchSet_hom f hfz hfAdd hfC.1 x hx.1, ih hfC.2 x hx.2⟩
  | mcommaLeft _ _ ih =>
    rintro w ⟨x, hx, y, hy, rfl⟩
    exact ⟨f x, ih hfC.1 x hx, f y, bunchSet_hom f hfz hfAdd hfC.2 y hy, hfAdd x y⟩
  | mcommaRight _ _ ih =>
    rintro w ⟨x, hx, y, hy, rfl⟩
    exact ⟨f x, bunchSet_hom f hfz hfAdd hfC.1 x hx, f y, ih hfC.2 y hy, hfAdd x y⟩

private theorem allLeaves_map_of_allLeaves {X : Type u} {Y : Type v} {Ξ : Set X} {P : Y → Prop}
    (f : X → Y) (hf : ∀ x ∈ Ξ, P (f x)) :
    ∀ {Δ : Bunch X}, Δ.AllLeaves (· ∈ Ξ) → (Δ.map f).AllLeaves P
  | .leaf _, h => hf _ h
  | .aunit, _ => trivial
  | .munit, _ => trivial
  | .acomma _ _, ⟨h₁, h₂⟩ =>
    ⟨allLeaves_map_of_allLeaves f hf h₁, allLeaves_map_of_allLeaves f hf h₂⟩
  | .mcomma _ _, ⟨h₁, h₂⟩ =>
    ⟨allLeaves_map_of_allLeaves f hf h₁, allLeaves_map_of_allLeaves f hf h₂⟩

private theorem ctxAllLeaves_map_of_allLeaves {X : Type u} {Y : Type v} {Ξ : Set X} {P : Y → Prop}
    (f : X → Y) (hf : ∀ x ∈ Ξ, P (f x)) :
    ∀ {C : CtxBunch X}, C.AllLeaves (· ∈ Ξ) → (C.map f).AllLeaves P
  | .hole, _ => trivial
  | .acommaLeft _ _, ⟨h₁, h₂⟩ =>
    ⟨ctxAllLeaves_map_of_allLeaves f hf h₁, allLeaves_map_of_allLeaves f hf h₂⟩
  | .acommaRight _ _, ⟨h₁, h₂⟩ =>
    ⟨allLeaves_map_of_allLeaves f hf h₁, ctxAllLeaves_map_of_allLeaves f hf h₂⟩
  | .mcommaLeft _ _, ⟨h₁, h₂⟩ =>
    ⟨ctxAllLeaves_map_of_allLeaves f hf h₁, allLeaves_map_of_allLeaves f hf h₂⟩
  | .mcommaRight _ _, ⟨h₁, h₂⟩ =>
    ⟨allLeaves_map_of_allLeaves f hf h₁, ctxAllLeaves_map_of_allLeaves f hf h₂⟩

private theorem bunchSet_map_exch {At : Type u} {α : Type v} {z : α} {add : α → α → α}
    (hAssoc : ∀ a b c : α, add (add a b) c = add a (add b c))
    (hComm : ∀ a b : α, add a b = add b a) (hZero : ∀ a : α, add a z = a)
    (flat : BIFormula At → At) (v : At → Set α) {p : At}
    {Δ Δ' : Bunch (BIFormula At)} (hEq : Δ ≡ Δ')
    (h : bunchSet z add v (Δ'.map flat) ⊆ v p) :
    bunchSet z add v (Δ.map flat) ⊆ v p := by
  rwa [bunchSet_equiv hAssoc hComm hZero v (BunchEquiv.map flat hEq)]

private theorem bunchSet_map_weak {At : Type u} {α : Type v} (z : α) (add : α → α → α)
    (flat : BIFormula At → At) (v : At → Set α) {p : At}
    (C : CtxBunch (BIFormula At)) (Λ Λ' : Bunch (BIFormula At))
    (h : bunchSet z add v ((C.plug Λ).map flat) ⊆ v p) :
    bunchSet z add v ((C.plug (.acomma Λ Λ')).map flat) ⊆ v p := by
  rw [← CtxBunch.plug_map] at h ⊢; rw [Bunch.map_acomma]
  exact (bunchSet_plug_mono z add v (C.map flat) Set.inter_subset_left).trans h

private theorem bunchSet_map_cont {At : Type u} {α : Type v} (z : α) (add : α → α → α)
    (flat : BIFormula At → At) (v : At → Set α) {p : At}
    (C : CtxBunch (BIFormula At)) (Λ : Bunch (BIFormula At))
    (h : bunchSet z add v ((C.plug (.acomma Λ Λ)).map flat) ⊆ v p) :
    bunchSet z add v ((C.plug Λ).map flat) ⊆ v p := by
  rw [← CtxBunch.plug_map] at h ⊢; rw [Bunch.map_acomma] at h
  exact (bunchSet_plug_congr z add v (C.map flat) (Set.inter_self _)).symm.subset.trans h

private theorem bunchSet_sound_of_rules {At : Type u} {α : Type v} {z : α} {add : α → α → α}
    (hAssoc : ∀ a b c : α, add (add a b) c = add a (add b c))
    (hComm : ∀ a b : α, add a b = add b a) (hZero : ∀ a : α, add a z = a)
    (v : At → Set α) (B : Base At)
    (hRules : ∀ r ∈ B, (∀ s ∈ r.premises, bunchSet z add v s.ctx ⊆ v s.goal) →
      bunchSet z add v r.conclusion.ctx ⊆ v r.conclusion.goal)
    {S : Bunch At} {p : At} (hDer : BaseDerives B S p) :
    bunchSet z add v S ⊆ v p := by
  induction hDer with
  | taut => exact Set.Subset.rfl
  | initial hr hp =>
    exact hRules _ hr (fun s hs => by rw [hp] at hs; exact absurd hs (Set.notMem_empty s))
  | rule hr _ ih => exact hRules _ hr ih
  | weak C Q' _ ih => exact (bunchSet_plug_mono z add v C Set.inter_subset_left).trans ih
  | cont C _ ih =>
    exact (bunchSet_plug_congr z add v C (Set.inter_self _)).symm.subset.trans ih
  | exch C _ hEq ih =>
    rw [← bunchSet_plug_congr z add v C (bunchSet_equiv hAssoc hComm hZero v hEq)]; exact ih
  | cut C _ _ ih₁ ih₂ => exact (bunchSet_plug_mono z add v C ih₁).trans ih₂

/-! ### Counterexample for Non-Contextual Bottom Elimination -/

/-- Singleton formula set `{⊥}` over `ℕ` for the `bot-elim` counterexample. -/
def ce1Xi : Set (BIFormula ℕ) := {.bot}

/-- Constant flattening map sending every formula to atom `0`. -/
def ce1Flat : BIFormula ℕ → ℕ := fun _ => 0

/-- Literal natural base `paperNaturalBase ce1Xi ce1Flat`. -/
def ce1Base : Base ℕ := paperNaturalBase ce1Xi ce1Flat

/-- Atomic valuation sending every atom to `{1}` for the `bot-elim` counterexample. -/
def ce1Val : ℕ → Set ℕ := fun _ => {1}

/-- `ce1Flat` is injective on `ce1Xi` and fixes all atomic formulas in `ce1Xi`. -/
theorem ce1Flat_injOn_and_atom :
    Set.InjOn ce1Flat ce1Xi ∧
      (∀ p : ℕ, (.atom p : BIFormula ℕ) ∈ ce1Xi → ce1Flat (.atom p) = p) := by
  refine ⟨fun x hx y hy _ => ?_, fun p hp => by simp [ce1Xi] at hp⟩
  simp only [ce1Xi, Set.mem_singleton_iff] at hx hy; exact hx.trans hy.symm

private theorem ce1_sound {S : Bunch ℕ} {p : ℕ} (hDer : BaseDerives ce1Base S p) :
    bunchSet 0 (· + ·) ce1Val S ⊆ {1} := by
  refine bunchSet_sound_of_rules Nat.add_assoc Nat.add_comm Nat.add_zero ce1Val ce1Base ?_ hDer
  intro r hr hPrem
  rw [ce1Base, mem_paperNaturalBase_iff] at hr
  cases hr with
  | id => exact Set.Subset.rfl
  | @exch σ Δ Δ' _ _ _ hEq =>
    dsimp only [AtRule.ofList_conclusion]
    exact bunchSet_map_exch Nat.add_assoc Nat.add_comm Nat.add_zero ce1Flat ce1Val hEq
      (hPrem ⟨Δ'.map ce1Flat, ce1Flat σ⟩ (by simp))
  | @weak σ C Λ Λ' _ _ _ _ =>
    dsimp only [AtRule.ofList_conclusion]
    exact bunchSet_map_weak 0 (· + ·) ce1Flat ce1Val C Λ Λ'
      (hPrem ⟨(C.plug Λ).map ce1Flat, ce1Flat σ⟩ (by simp))
  | @cont σ C Λ _ _ _ =>
    dsimp only [AtRule.ofList_conclusion]
    exact bunchSet_map_cont 0 (· + ·) ce1Flat ce1Val C Λ
      (hPrem ⟨(C.plug (.acomma Λ Λ)).map ce1Flat, ce1Flat σ⟩ (by simp))
  | @botElim Δ q _ _ => exact hPrem ⟨Δ.map ce1Flat, ce1Flat .bot⟩ (by simp)
  | _ => simp_all [ce1Xi]

/-- Counterexample showing that non-contextual `bot-elim` in `paperNaturalBase` fails to satisfy
the contextual `⊥` elimination property required by `prop:flat-connective`. -/
theorem erratum_botElim_counterexample :
    Set.InjOn ce1Flat ce1Xi ∧
      (∀ p : ℕ, (.atom p : BIFormula ℕ) ∈ ce1Xi → ce1Flat (.atom p) = p) ∧
      BaseDerives ce1Base (.leaf (ce1Flat .bot)) (ce1Flat .bot) ∧
      ¬ BaseDerives ce1Base
        ((CtxBunch.mcommaLeft .hole (.leaf 0)).plug (.leaf (ce1Flat .bot))) 0 := by
  refine ⟨ce1Flat_injOn_and_atom.1, ce1Flat_injOn_and_atom.2, BaseDerives.taut 0, ?_⟩
  intro hDer
  have hTwo : (2 : ℕ) ∈ bunchSet 0 (· + ·) ce1Val (.mcomma (.leaf 0) (.leaf 0)) :=
    ⟨1, rfl, 1, rfl, rfl⟩
  have hMem : (2 : ℕ) ∈ ({1} : Set ℕ) := ce1_sound hDer hTwo
  simp at hMem

/-- Counterexample showing that non-contextual `bot-elim` in `paperNaturalBase` fails to satisfy
`lem:flatequivalence` for `⊥ ∈ ce1Xi`. -/
theorem erratum_botElim_flat_counterexample :
    (.bot : BIFormula ℕ) ∈ ce1Xi ∧
      SupportsFormula ce1Base (.leaf 0) (.atom (ce1Flat .bot)) ∧
      ¬ SupportsFormula ce1Base (.leaf 0) .bot ∧
      ¬ (SupportsFormula ce1Base (.leaf 0) (.atom (ce1Flat .bot)) ↔
        SupportsFormula ce1Base (.leaf 0) .bot) := by
  have hAtom : SupportsFormula ce1Base (.leaf 0) (.atom (ce1Flat .bot)) :=
    (supportsFormula_atom_iff ce1Base (.leaf 0) 0).mpr (BaseDerives.taut 0)
  have hNotBot : ¬ SupportsFormula ce1Base (.leaf 0) .bot := by
    intro hBot
    rw [supportsFormula_bot_iff] at hBot
    exact erratum_botElim_counterexample.2.2.2
      ((supportsFormula_atom_iff ce1Base _ 0).mp (hBot (.mcommaLeft .hole (.leaf 0)) 0))
  exact ⟨by simp [ce1Xi], hAtom, hNotBot, fun hIff => hNotBot (hIff.mp hAtom)⟩

/-! ### Counterexample for `Bunches(Ξ)`-Restricted Multiplicative Conjunction Elimination -/

private def nat4Zero : ℕ × ℕ × ℕ × ℕ := (0, 0, 0, 0)

private def nat4Add (x y : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

private theorem nat4Add_assoc (a b c : ℕ × ℕ × ℕ × ℕ) :
    nat4Add (nat4Add a b) c = nat4Add a (nat4Add b c) := by simp [nat4Add, Nat.add_assoc]

private theorem nat4Add_comm (a b : ℕ × ℕ × ℕ × ℕ) : nat4Add a b = nat4Add b a := by
  simp [nat4Add, Nat.add_comm]

private theorem nat4Add_zero (a : ℕ × ℕ × ℕ × ℕ) : nat4Add a nat4Zero = a := by
  simp [nat4Add, nat4Zero]

/-- Formula set `{p₀, p₁, p₀ * p₁}` over `ℕ` for the `mand-elim` counterexample. -/
def ce2Xi : Set (BIFormula ℕ) := {.atom 0, .atom 1, .mand (.atom 0) (.atom 1)}

/-- Flattening map sending `p₀ ↦ 0`, `p₁ ↦ 1`, and `p₀ * p₁ ↦ 2`. -/
def ce2Flat : BIFormula ℕ → ℕ
  | .atom 0 => 0
  | .atom 1 => 1
  | .mand (.atom 0) (.atom 1) => 2
  | _ => 0

/-- Literal natural base `paperNaturalBase ce2Xi ce2Flat`. -/
def ce2Base : Base ℕ := paperNaturalBase ce2Xi ce2Flat

/-- Extension of `ce2Base` by the external atomic axiom `(0 , 1) , 3 ▷ 4`. -/
def ce2ExtBase : Base ℕ :=
  insert (AtRule.ofList [] ⟨.mcomma (.mcomma (.leaf 0) (.leaf 1)) (.leaf 3), 4⟩) ce2Base

/-- Valuation in `Set (ℕ × ℕ × ℕ × ℕ)` separating `0 , 1` from `2` inside context `(·) , 3`. -/
def ce2Val : ℕ → Set (ℕ × ℕ × ℕ × ℕ)
  | 0 => {(1, 0, 0, 0)}
  | 1 => {(0, 1, 0, 0)}
  | 2 => {(1, 1, 0, 0), (0, 0, 0, 1)}
  | 3 => {(0, 0, 1, 0)}
  | 4 => {(1, 1, 1, 0)}
  | _ => ∅

/-- `ce2Flat` is injective on `ce2Xi` and fixes all atomic formulas in `ce2Xi`. -/
theorem ce2Flat_injOn_and_atom :
    Set.InjOn ce2Flat ce2Xi ∧
      (∀ p : ℕ, (.atom p : BIFormula ℕ) ∈ ce2Xi → ce2Flat (.atom p) = p) := by
  refine ⟨?_, fun p hp => ?_⟩
  · intro x hx y hy hxy
    simp only [ce2Xi, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [ce2Flat]
  · simp only [ce2Xi, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h0 | h1 | h2
    · cases h0; rfl
    · cases h1; rfl
    · cases h2

private def shiftCoord3 (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (x.1 + x.2.2.2, x.2.1 + x.2.2.2, x.2.2.1, 0)

private def zeroCoord2 (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (x.1, x.2.1, 0, x.2.2.2)

private theorem shiftCoord3_add (a b : ℕ × ℕ × ℕ × ℕ) :
    shiftCoord3 (nat4Add a b) = nat4Add (shiftCoord3 a) (shiftCoord3 b) :=
  Prod.ext (Nat.add_add_add_comm a.1 b.1 a.2.2.2 b.2.2.2)
    (Prod.ext (Nat.add_add_add_comm a.2.1 b.2.1 a.2.2.2 b.2.2.2) rfl)

private theorem zeroCoord2_add (a b : ℕ × ℕ × ℕ × ℕ) :
    zeroCoord2 (nat4Add a b) = nat4Add (zeroCoord2 a) (zeroCoord2 b) := rfl

private theorem shiftCoord3_leaf (φ : BIFormula ℕ) (hφ : φ ∈ ce2Xi) :
    ∀ x ∈ ce2Val (ce2Flat φ), shiftCoord3 x ∈ ce2Val (ce2Flat φ) := by
  simp only [ce2Xi, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl
  · intro x hx; simp only [ce2Flat, ce2Val, Set.mem_singleton_iff] at hx ⊢; subst hx; rfl
  · intro x hx; simp only [ce2Flat, ce2Val, Set.mem_singleton_iff] at hx ⊢; subst hx; rfl
  · intro x hx; simp only [ce2Flat, ce2Val, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> simp [shiftCoord3]

private theorem zeroCoord2_leaf (φ : BIFormula ℕ) (hφ : φ ∈ ce2Xi) :
    ∀ x ∈ ce2Val (ce2Flat φ), zeroCoord2 x ∈ ce2Val (ce2Flat φ) := by
  simp only [ce2Xi, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl
  · intro x hx; simp only [ce2Flat, ce2Val, Set.mem_singleton_iff] at hx ⊢; subst hx; rfl
  · intro x hx; simp only [ce2Flat, ce2Val, Set.mem_singleton_iff] at hx ⊢; subst hx; rfl
  · intro x hx; simp only [ce2Flat, ce2Val, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> simp [zeroCoord2]

private theorem ce2_mandElim_sound (C : CtxBunch (BIFormula ℕ)) (Λ : Bunch (BIFormula ℕ)) (p : ℕ)
    (hC : C.AllLeaves (· ∈ ce2Xi))
    (hPrem1 : bunchSet nat4Zero nat4Add ce2Val
      ((C.plug (.mcomma (.leaf (.atom 0)) (.leaf (.atom 1)))).map ce2Flat) ⊆ ce2Val p)
    (hPrem2 : bunchSet nat4Zero nat4Add ce2Val (Λ.map ce2Flat) ⊆ ce2Val 2) :
    bunchSet nat4Zero nat4Add ce2Val ((C.plug Λ).map ce2Flat) ⊆ ce2Val p := by
  have hCshift : (C.map ce2Flat).AllLeaves (fun q => ∀ x ∈ ce2Val q, shiftCoord3 x ∈ ce2Val q) :=
    ctxAllLeaves_map_of_allLeaves ce2Flat shiftCoord3_leaf hC
  have hHole : ∀ y ∈ bunchSet nat4Zero nat4Add ce2Val (Λ.map ce2Flat),
      shiftCoord3 y ∈ bunchSet nat4Zero nat4Add ce2Val
        ((.mcomma (.leaf (.atom 0)) (.leaf (.atom 1)) : Bunch (BIFormula ℕ)).map ce2Flat) := by
    intro y hy
    have hy2 := hPrem2 hy
    simp only [ce2Val, Set.mem_insert_iff, Set.mem_singleton_iff] at hy2
    have hShiftEq : shiftCoord3 y = (1, 1, 0, 0) := by rcases hy2 with rfl | rfl <;> rfl
    rw [hShiftEq]; exact ⟨(1, 0, 0, 0), rfl, (0, 1, 0, 0), rfl, rfl⟩
  intro x hx
  rw [← CtxBunch.plug_map] at hx
  have hShifted := bunchSet_plug_hom shiftCoord3 rfl shiftCoord3_add hCshift hHole x hx
  rw [CtxBunch.plug_map] at hShifted
  have hxMem := hPrem1 hShifted
  rcases x with ⟨a, b, c, d⟩
  match p with
  | 0 =>
    simp only [ce2Val, Set.mem_singleton_iff, shiftCoord3, Prod.mk.injEq] at hxMem
    rcases hxMem with ⟨ha, hb, hc, _⟩; have hd0 : d = 0 := by omega
    subst hd0 hc hb ha; rfl
  | 1 =>
    simp only [ce2Val, Set.mem_singleton_iff, shiftCoord3, Prod.mk.injEq] at hxMem
    rcases hxMem with ⟨ha, hb, hc, _⟩; have hd0 : d = 0 := by omega
    subst hd0 hc hb ha; rfl
  | 2 =>
    simp only [ce2Val, Set.mem_insert_iff, Set.mem_singleton_iff, shiftCoord3,
      Prod.mk.injEq] at hxMem
    rcases hxMem with ⟨ha, hb, hc, _⟩ | ⟨_, _, _, h01⟩
    · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        subst ha1 hb1 hc; exact Or.inl rfl
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0 hb0 hc; exact Or.inr rfl
    · omega
  | 3 =>
    simp only [ce2Val, Set.mem_singleton_iff, shiftCoord3, Prod.mk.injEq] at hxMem
    rcases hxMem with ⟨ha, hb, hc, _⟩; have hd0 : d = 0 := by omega
    subst hd0 hc hb ha; rfl
  | 4 =>
    have hLeaf :
        ((C.plug (.mcomma (.leaf (.atom 0)) (.leaf (.atom 1)))).map ce2Flat).AllLeaves
          (fun q => ∀ z ∈ ce2Val q, zeroCoord2 z ∈ ce2Val q) := by
      refine allLeaves_map_of_allLeaves ce2Flat zeroCoord2_leaf ?_
      simp only [CtxBunch.allLeaves_plug, Bunch.allLeaves_mcomma, Bunch.allLeaves_leaf]
      refine ⟨hC, ?_, ?_⟩ <;> simp [ce2Xi]
    have hZMem := hPrem1 (bunchSet_hom zeroCoord2 rfl zeroCoord2_add hLeaf _ hShifted)
    simp only [ce2Val, Set.mem_singleton_iff, zeroCoord2, Prod.mk.injEq] at hZMem
    exact absurd hZMem.2.2.1 (by decide)
  | n + 5 => simp [ce2Val] at hxMem

private theorem ce2_sound {S : Bunch ℕ} {p : ℕ} (hDer : BaseDerives ce2ExtBase S p) :
    bunchSet nat4Zero nat4Add ce2Val S ⊆ ce2Val p := by
  refine bunchSet_sound_of_rules nat4Add_assoc nat4Add_comm nat4Add_zero ce2Val ce2ExtBase ?_ hDer
  intro r hr hPrem
  rw [ce2ExtBase, Set.mem_insert_iff, ce2Base, mem_paperNaturalBase_iff] at hr
  rcases hr with rfl | hr
  · rintro w ⟨u, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    simp only [bunchSet_leaf, ce2Val, Set.mem_singleton_iff] at hx hy hz; subst hx hy hz; rfl
  · cases hr with
    | id => exact Set.Subset.rfl
    | @exch σ Δ Δ' _ _ _ hEq =>
      dsimp only [AtRule.ofList_conclusion]
      exact bunchSet_map_exch nat4Add_assoc nat4Add_comm nat4Add_zero ce2Flat ce2Val hEq
        (hPrem ⟨Δ'.map ce2Flat, ce2Flat σ⟩ (by simp))
    | @weak σ C Λ Λ' _ _ _ _ =>
      dsimp only [AtRule.ofList_conclusion]
      exact bunchSet_map_weak nat4Zero nat4Add ce2Flat ce2Val C Λ Λ'
        (hPrem ⟨(C.plug Λ).map ce2Flat, ce2Flat σ⟩ (by simp))
    | @cont σ C Λ _ _ _ =>
      dsimp only [AtRule.ofList_conclusion]
      exact bunchSet_map_cont nat4Zero nat4Add ce2Flat ce2Val C Λ
        (hPrem ⟨(C.plug (.acomma Λ Λ)).map ce2Flat, ce2Flat σ⟩ (by simp))
    | @mandIntro σ τ Δ Λ _ _ hMand _ _ =>
      have hEq : σ = .atom 0 ∧ τ = .atom 1 := by simpa [ce2Xi] using hMand
      rcases hEq with ⟨rfl, rfl⟩
      have ih1 := hPrem ⟨Δ.map ce2Flat, ce2Flat (.atom 0)⟩ (by simp)
      have ih2 := hPrem ⟨Λ.map ce2Flat, ce2Flat (.atom 1)⟩ (by simp)
      rintro w ⟨x, hx, y, hy, rfl⟩
      have hx0 := ih1 hx; have hy1 := ih2 hy
      simp only [ce2Flat, ce2Val, Set.mem_singleton_iff] at hx0 hy1
      subst hx0 hy1; exact Or.inl rfl
    | @mandElim C σ τ Λ q _ _ hMand hC _ =>
      have hEq : σ = .atom 0 ∧ τ = .atom 1 := by simpa [ce2Xi] using hMand
      rcases hEq with ⟨rfl, rfl⟩
      have hPrem1 := hPrem
        ⟨(C.plug (.mcomma (.leaf (.atom 0)) (.leaf (.atom 1)))).map ce2Flat, q⟩ (by simp)
      have hPrem2 := hPrem ⟨Λ.map ce2Flat, ce2Flat (.mand (.atom 0) (.atom 1))⟩ (by simp)
      exact ce2_mandElim_sound C Λ q hC hPrem1 hPrem2
    | _ => simp_all [ce2Xi]

/-- Counterexample showing that restricting `C` in `mand-elim` of `paperNaturalBase` to
`Bunches(Ξ)` fails to satisfy `prop:flat-connective` for `mand` when `ce2Base` is extended by
the external rule `(0 , 1) , 3 ▷ 4`. -/
theorem erratum_mand_counterexample :
    Set.InjOn ce2Flat ce2Xi ∧
      (∀ p : ℕ, (.atom p : BIFormula ℕ) ∈ ce2Xi → ce2Flat (.atom p) = p) ∧
      ce2Base ⊆ ce2ExtBase ∧
      BaseDerives ce2Base (.leaf (ce2Flat (.mand (.atom 0) (.atom 1))))
        (ce2Flat (.mand (.atom 0) (.atom 1))) ∧
      BaseDerives ce2ExtBase
        ((CtxBunch.mcommaLeft .hole (.leaf 3)).plug
          (.mcomma (.leaf (ce2Flat (.atom 0))) (.leaf (ce2Flat (.atom 1))))) 4 ∧
      ¬ BaseDerives ce2ExtBase
        ((CtxBunch.mcommaLeft .hole (.leaf 3)).plug
          (.leaf (ce2Flat (.mand (.atom 0) (.atom 1))))) 4 := by
  refine ⟨ce2Flat_injOn_and_atom.1, ce2Flat_injOn_and_atom.2, Set.subset_insert _ _,
    BaseDerives.taut 2, BaseDerives.of_axiom (Set.mem_insert _ _), ?_⟩
  intro hDer
  have hWit : nat4Add (0, 0, 0, 1) (0, 0, 1, 0) ∈
      bunchSet nat4Zero nat4Add ce2Val (.mcomma (.leaf 2) (.leaf 3)) :=
    ⟨(0, 0, 0, 1), Or.inr rfl, (0, 0, 1, 0), rfl, rfl⟩
  have hMem := ce2_sound hDer hWit
  simp only [ce2Val, nat4Add, Set.mem_singleton_iff, Prod.mk.injEq] at hMem
  omega

/-! ### Counterexample for `Bunches(Ξ)`-Restricted Magic Wand Introduction -/

private def nat3Zero : ℕ × ℕ × ℕ := (0, 0, 0)

private def nat3Add (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

private theorem nat3Add_assoc (a b c : ℕ × ℕ × ℕ) :
    nat3Add (nat3Add a b) c = nat3Add a (nat3Add b c) := by simp [nat3Add, Nat.add_assoc]

private theorem nat3Add_comm (a b : ℕ × ℕ × ℕ) : nat3Add a b = nat3Add b a := by
  simp [nat3Add, Nat.add_comm]

private theorem nat3Add_zero (a : ℕ × ℕ × ℕ) : nat3Add a nat3Zero = a := by
  simp [nat3Add, nat3Zero]

/-- Formula set `{p₀, p₁, p₀ -* p₁}` over `ℕ` for the `wand-intro` counterexample. -/
def ce3Xi : Set (BIFormula ℕ) := {.atom 0, .atom 1, .wand (.atom 0) (.atom 1)}

/-- Flattening map sending `p₀ ↦ 0`, `p₁ ↦ 1`, and `p₀ -* p₁ ↦ 2`. -/
def ce3Flat : BIFormula ℕ → ℕ
  | .atom 0 => 0
  | .atom 1 => 1
  | .wand (.atom 0) (.atom 1) => 2
  | _ => 0

/-- Literal natural base `paperNaturalBase ce3Xi ce3Flat`. -/
def ce3Base : Base ℕ := paperNaturalBase ce3Xi ce3Flat

/-- Extension of `ce3Base` by the external atomic axiom `3 , 0 ▷ 1`. -/
def ce3ExtBase : Base ℕ :=
  insert (AtRule.ofList [] ⟨.mcomma (.leaf 3) (.leaf 0), 1⟩) ce3Base

/-- Valuation in `Set (ℕ × ℕ × ℕ)` witnessing failure of the right-to-left `wand` clause on
`Bunches(Ξ)`-restricted `wand-intro`. -/
def ce3Val : ℕ → Set (ℕ × ℕ × ℕ)
  | 0 => {(1, 0, 0)}
  | 1 => {(1, 0, 1), (1, 1, 0)}
  | 2 => {(0, 1, 0)}
  | 3 => {(0, 0, 1)}
  | _ => ∅

/-- `ce3Flat` is injective on `ce3Xi` and fixes all atomic formulas in `ce3Xi`. -/
theorem ce3Flat_injOn_and_atom :
    Set.InjOn ce3Flat ce3Xi ∧
      (∀ p : ℕ, (.atom p : BIFormula ℕ) ∈ ce3Xi → ce3Flat (.atom p) = p) := by
  refine ⟨?_, fun p hp => ?_⟩
  · intro x hx y hy hxy
    simp only [ce3Xi, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [ce3Flat]
  · simp only [ce3Xi, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h0 | h1 | h2
    · cases h0; rfl
    · cases h1; rfl
    · cases h2

private theorem ce3_zero_of_unit :
    ∀ {Δ : Bunch (BIFormula ℕ)}, Δ.AllLeaves (· ∈ ce3Xi) →
      (0, 0, 1) ∈ bunchSet nat3Zero nat3Add ce3Val (Δ.map ce3Flat) →
      (0, 0, 0) ∈ bunchSet nat3Zero nat3Add ce3Val (Δ.map ce3Flat)
  | .leaf φ, hφ, hMem => by
    simp only [Bunch.allLeaves_leaf, ce3Xi, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    simp only [Bunch.map_leaf, bunchSet_leaf] at hMem
    rcases hφ with rfl | rfl | rfl <;> simp [ce3Flat, ce3Val] at hMem
  | .aunit, _, _ => trivial
  | .munit, _, hMem => by simp [nat3Zero] at hMem
  | .acomma _ _, hΔ, hMem => by
    simp only [Bunch.allLeaves_acomma, Bunch.map_acomma, bunchSet_acomma, Set.mem_inter_iff]
      at hΔ hMem ⊢
    exact ⟨ce3_zero_of_unit hΔ.1 hMem.1, ce3_zero_of_unit hΔ.2 hMem.2⟩
  | .mcomma _ _, hΔ, hMem => by
    simp only [Bunch.allLeaves_mcomma] at hΔ
    simp only [Bunch.map_mcomma, mem_bunchSet_mcomma] at hMem ⊢
    rcases hMem with ⟨⟨x1, x2, x3⟩, hx, ⟨y1, y2, y3⟩, hy, hEq⟩
    simp only [nat3Add, Prod.mk.injEq] at hEq
    rcases (by omega : (x1 = 0 ∧ x2 = 0 ∧ x3 = 1 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0) ∨
        (x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 1)) with
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨(0, 0, 0), ce3_zero_of_unit hΔ.1 hx, (0, 0, 0), hy, rfl⟩
    · exact ⟨(0, 0, 0), hx, (0, 0, 0), ce3_zero_of_unit hΔ.2 hy, rfl⟩

private theorem ce3_subset_or_witness {Δ : Bunch (BIFormula ℕ)} (hΔ : Δ.AllLeaves (· ∈ ce3Xi)) :
    bunchSet nat3Zero nat3Add ce3Val (Δ.map ce3Flat) ⊆ {(0, 1, 0)} ∨
      ∃ x ∈ bunchSet nat3Zero nat3Add ce3Val (Δ.map ce3Flat),
        x ≠ (0, 0, 1) ∧ x ≠ (0, 1, 0) := by
  classical
  by_cases h001 : (0, 0, 1) ∈ bunchSet nat3Zero nat3Add ce3Val (Δ.map ce3Flat)
  · exact Or.inr ⟨(0, 0, 0), ce3_zero_of_unit hΔ h001, by decide⟩
  · by_cases hex : ∃ x ∈ bunchSet nat3Zero nat3Add ce3Val (Δ.map ce3Flat),
        x ≠ (0, 0, 1) ∧ x ≠ (0, 1, 0)
    · exact Or.inr hex
    · exact Or.inl fun x hx => by_contra fun hx010 => hex ⟨x, hx, fun h => h001 (h ▸ hx), hx010⟩

private theorem ce3_sound {S : Bunch ℕ} {p : ℕ} (hDer : BaseDerives ce3ExtBase S p) :
    bunchSet nat3Zero nat3Add ce3Val S ⊆ ce3Val p := by
  refine bunchSet_sound_of_rules nat3Add_assoc nat3Add_comm nat3Add_zero ce3Val ce3ExtBase ?_ hDer
  intro r hr hPrem
  rw [ce3ExtBase, Set.mem_insert_iff, ce3Base, mem_paperNaturalBase_iff] at hr
  rcases hr with rfl | hr
  · rintro w ⟨x, hx, y, hy, rfl⟩
    simp only [bunchSet_leaf, ce3Val, Set.mem_singleton_iff] at hx hy; subst hx hy; exact Or.inl rfl
  · cases hr with
    | id => exact Set.Subset.rfl
    | @exch σ Δ Δ' _ _ _ hEq =>
      dsimp only [AtRule.ofList_conclusion]
      exact bunchSet_map_exch nat3Add_assoc nat3Add_comm nat3Add_zero ce3Flat ce3Val hEq
        (hPrem ⟨Δ'.map ce3Flat, ce3Flat σ⟩ (by simp))
    | @weak σ C Λ Λ' _ _ _ _ =>
      dsimp only [AtRule.ofList_conclusion]
      exact bunchSet_map_weak nat3Zero nat3Add ce3Flat ce3Val C Λ Λ'
        (hPrem ⟨(C.plug Λ).map ce3Flat, ce3Flat σ⟩ (by simp))
    | @cont σ C Λ _ _ _ =>
      dsimp only [AtRule.ofList_conclusion]
      exact bunchSet_map_cont nat3Zero nat3Add ce3Flat ce3Val C Λ
        (hPrem ⟨(C.plug (.acomma Λ Λ)).map ce3Flat, ce3Flat σ⟩ (by simp))
    | @wandIntro σ τ Δ _ _ hWand hΔ =>
      have hEq : σ = .atom 0 ∧ τ = .atom 1 := by simpa [ce3Xi] using hWand
      rcases hEq with ⟨rfl, rfl⟩
      have hSub := hPrem ⟨(Bunch.mcomma Δ (.leaf (.atom 0))).map ce3Flat, ce3Flat (.atom 1)⟩
        (by simp)
      rcases ce3_subset_or_witness hΔ with hSub010 | ⟨⟨x1, x2, x3⟩, hx, hne1, hne2⟩
      · exact hSub010
      · exfalso
        have hVal := hSub ⟨(x1, x2, x3), hx, (1, 0, 0), rfl, rfl⟩
        simp only [ce3Flat, ce3Val, nat3Add, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at hVal
        rcases hVal with ⟨_, _, _⟩ | ⟨_, _, _⟩
        · exact hne1 (by ext <;> dsimp only <;> omega)
        · exact hne2 (by ext <;> dsimp only <;> omega)
    | @wandElim σ τ Δ Λ _ _ hWand _ _ =>
      have hEq : σ = .atom 0 ∧ τ = .atom 1 := by simpa [ce3Xi] using hWand
      rcases hEq with ⟨rfl, rfl⟩
      have ih1 := hPrem ⟨Δ.map ce3Flat, ce3Flat (.wand (.atom 0) (.atom 1))⟩ (by simp)
      have ih2 := hPrem ⟨Λ.map ce3Flat, ce3Flat (.atom 0)⟩ (by simp)
      rintro w ⟨x, hx, y, hy, rfl⟩
      have hx2 := ih1 hx; have hy0 := ih2 hy
      simp only [ce3Flat, ce3Val, Set.mem_singleton_iff] at hx2 hy0
      subst hx2 hy0; exact Or.inr rfl
    | _ => simp_all [ce3Xi]

/-- Counterexample showing that restricting `Δ` in `wand-intro` of `paperNaturalBase` to
`Bunches(Ξ)` fails to satisfy the right-to-left `wand` clause of `prop:flat-connective` when
`ce3Base` is extended by the external rule `3 , 0 ▷ 1`. -/
theorem erratum_wand_counterexample :
    Set.InjOn ce3Flat ce3Xi ∧
      (∀ p : ℕ, (.atom p : BIFormula ℕ) ∈ ce3Xi → ce3Flat (.atom p) = p) ∧
      ce3Base ⊆ ce3ExtBase ∧
      BaseDerives ce3ExtBase (.mcomma (.leaf 3) (.leaf (ce3Flat (.atom 0))))
        (ce3Flat (.atom 1)) ∧
      ¬ BaseDerives ce3ExtBase (.leaf 3) (ce3Flat (.wand (.atom 0) (.atom 1))) := by
  refine ⟨ce3Flat_injOn_and_atom.1, ce3Flat_injOn_and_atom.2, Set.subset_insert _ _,
    BaseDerives.of_axiom (Set.mem_insert _ _), ?_⟩
  intro hDer
  have hMem : (0, 0, 1) ∈ ce3Val (ce3Flat (.wand (.atom 0) (.atom 1))) := ce3_sound hDer rfl
  simp [ce3Flat, ce3Val] at hMem

end Papers.arxiv_2311_16719
