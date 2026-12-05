module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Dominic P. Mulligan, "A
   modest proposal: explicit support for foundational pluralism", arXiv:2302.10137,
   https://arxiv.org/abs/2302.10137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
import Mathlib.Data.Fin.Basic

/-!
# Taint-Label Equational Theory and Foundational Lattices

This module formalizes the taint-label equational theory and derived ordering of Section 2.2
(Figure 1, `main.tex:460-551`) and the concrete foundational label systems `{I, C}` and
`{I, W, C, Ch}` of Section 2.3 (`main.tex:951-1046`) of Martin Berger and Dominic P. Mulligan,
*"A modest proposal: explicit support for foundational pluralism"* (`arXiv:2302.10137`).

## Formalization Note on Figure 1

Figure 1 (`fig.taint-label.equational.theory`, `main.tex:466-523`) lists seven rules:
`(Lrefl)`, `(Lsym)`, `(Ltrns)`, `(Lidm)`, `(Lassc)`, `(Lcng)`, and `(Lbase)`, omitting the
commutativity rule `(Lcomm) : ⊢ ℓ ⊔ ℓ' ≡ ℓ' ⊔ ℓ`. We formalize both:
* `LiteralTaintEquiv` / `LiteralTaintLe`: the exact unamended seven rules of Figure 1, proving
  `lemm.derived.ordering.subsumes.equivalence` and `lemm.derived.ordering.transitive` while
  disproving `lemm.derived.ordering.antisymmetric` (`main.tex:543-546`) and
  `lemm.derived.ordering.respects.taint.label.binary.operation` (`main.tex:548-551`) via concrete
  3-element non-commutative band models.
* `TaintEquiv` / `TaintLe`: Figure 1 completed with `(Lcomm)`, under which all four ordering
  lemmas and the chain `I ≤ W ≤ C ≤ Ch` hold unconditionally.

## Main definitions

* `Papers.arxiv_2302_10137.TaintAlgebra`: carrier set `L`, distinguished base label `I ∈ L`,
  and closed join operation `- ⊔ -`.
* `Papers.arxiv_2302_10137.LiteralTaintEquiv` and `LiteralTaintLe`: unamended Figure 1 theory.
* `Papers.arxiv_2302_10137.TaintEquiv` and `TaintLe`: join-semilattice theory (Figure 1 plus
  `(Lcomm)`).
* `Papers.arxiv_2302_10137.TaintExpr`, `ClassicalLabel`, `PluralLabel`: free syntactic label
  algebras for `{I, C}` and `{I, W, C, Ch}`.

## Main results

* `TaintLe.of_equiv`: `lemm.derived.ordering.subsumes.equivalence` (`main.tex:533-536`).
* `TaintLe.trans`: `lemm.derived.ordering.transitive` (`main.tex:538-541`).
* `TaintLe.antisymm`: `lemm.derived.ordering.antisymmetric` (`main.tex:543-546`).
* `TaintLe.join_mono`:
  `lemm.derived.ordering.respects.taint.label.binary.operation` (`main.tex:548-551`).
* `literalTaintLe_not_antisymm`, `literalTaintLe_not_respects_join`,
  `literalTaintLe_not_le_join_right`: counterexample disproofs for unamended Figure 1.
* `plural_chain_le` and `plural_not_ch_le_c`: `I ≤ W ≤ C ≤ Ch` and strict separation
  (`main.tex:1011`).
-/

public section

namespace Papers.arxiv_2302_10137

universe u

/-- A taint-label signature consisting of an ambient set `carrier` (`ℒ`), a distinguished base
label `base` (`I ∈ ℒ`), and a binary operation `join` (`- ⊔ -`) closed on `carrier`
(`main.tex:460-462`). -/
@[ext]
structure TaintAlgebra (α : Type u) : Type u where
  /-- The set `ℒ` of valid taint-labels. -/
  carrier : Set α
  /-- Distinguished base label `I` representing purely constructive reasoning. -/
  base : α
  /-- Binary join operation `- ⊔ -` on taint-labels. -/
  join : α → α → α
  /-- Closure witness `I ∈ ℒ`. -/
  base_mem : base ∈ carrier
  /-- Closure witness `ℓ ∈ ℒ → ℓ' ∈ ℒ → ℓ ⊔ ℓ' ∈ ℒ`. -/
  join_mem : ∀ {a b : α}, a ∈ carrier → b ∈ carrier → join a b ∈ carrier

/-- The unamended 7-rule equational theory of Figure 1 (`fig.taint-label.equational.theory`,
`main.tex:466-523`), parameterized by optional domain-specific equations `extra`. -/
inductive LiteralTaintEquiv {α : Type u} (A : TaintAlgebra α)
    (extra : α → α → Prop := fun _ _ => False) : α → α → Prop
  | refl {ℓ : α} : ℓ ∈ A.carrier → LiteralTaintEquiv A extra ℓ ℓ
  | sym {ℓ ℓ' : α} : LiteralTaintEquiv A extra ℓ ℓ' → LiteralTaintEquiv A extra ℓ' ℓ
  | trans {ℓ ℓ' ℓ'' : α} :
      LiteralTaintEquiv A extra ℓ ℓ' →
      LiteralTaintEquiv A extra ℓ' ℓ'' →
      LiteralTaintEquiv A extra ℓ ℓ''
  | idem {ℓ : α} : ℓ ∈ A.carrier → LiteralTaintEquiv A extra (A.join ℓ ℓ) ℓ
  | assoc {ℓ ℓ' ℓ'' : α} :
      ℓ ∈ A.carrier → ℓ' ∈ A.carrier → ℓ'' ∈ A.carrier →
      LiteralTaintEquiv A extra (A.join ℓ (A.join ℓ' ℓ'')) (A.join (A.join ℓ ℓ') ℓ'')
  | cong {ℓ₁ ℓ₂ ℓ₃ ℓ₄ : α} :
      LiteralTaintEquiv A extra ℓ₁ ℓ₂ →
      LiteralTaintEquiv A extra ℓ₃ ℓ₄ →
      LiteralTaintEquiv A extra (A.join ℓ₁ ℓ₃) (A.join ℓ₂ ℓ₄)
  | base {ℓ : α} : ℓ ∈ A.carrier → LiteralTaintEquiv A extra (A.join A.base ℓ) ℓ
  | ax {ℓ ℓ' : α} :
      extra ℓ ℓ' → ℓ ∈ A.carrier → ℓ' ∈ A.carrier → LiteralTaintEquiv A extra ℓ ℓ'

/-- Derived ordering `⊢ ℓ ≤ ℓ'` defined as `⊢ ℓ ⊔ ℓ' ≡ ℓ'` (`main.tex:526`) under the unamended
Figure 1 theory. -/
def LiteralTaintLe {α : Type u} (A : TaintAlgebra α)
    (extra : α → α → Prop := fun _ _ => False) (ℓ ℓ' : α) : Prop :=
  LiteralTaintEquiv A extra (A.join ℓ ℓ') ℓ'

namespace LiteralTaintEquiv

variable {α : Type u} {A : TaintAlgebra α} {extra : α → α → Prop}

/-- Every derivable equivalence in Figure 1 relates elements of `ℒ`. -/
theorem mem_both {ℓ ℓ' : α} (h : LiteralTaintEquiv A extra ℓ ℓ') :
    ℓ ∈ A.carrier ∧ ℓ' ∈ A.carrier := by
  induction h with
  | refl hℓ => exact ⟨hℓ, hℓ⟩
  | sym _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | idem hℓ => exact ⟨A.join_mem hℓ hℓ, hℓ⟩
  | assoc h₁ h₂ h₃ =>
    exact ⟨A.join_mem h₁ (A.join_mem h₂ h₃), A.join_mem (A.join_mem h₁ h₂) h₃⟩
  | cong _ _ ih₁ ih₂ =>
    exact ⟨A.join_mem ih₁.1 ih₂.1, A.join_mem ih₁.2 ih₂.2⟩
  | base hℓ => exact ⟨A.join_mem A.base_mem hℓ, hℓ⟩
  | ax _ h₁ h₂ => exact ⟨h₁, h₂⟩

/-- `lemm.derived.ordering.subsumes.equivalence` (`main.tex:533-536`) under unamended Figure 1:
if `⊢ ℓ ≡ ℓ'`, then `⊢ ℓ ≤ ℓ'`. -/
theorem to_le {ℓ ℓ' : α} (h : LiteralTaintEquiv A extra ℓ ℓ') : LiteralTaintLe A extra ℓ ℓ' :=
  .trans (.cong h (.refl h.mem_both.2)) (.idem h.mem_both.2)

/-- `lemm.derived.ordering.transitive` (`main.tex:538-541`) under unamended Figure 1:
if `⊢ ℓ ≤ ℓ'` and `⊢ ℓ' ≤ ℓ''`, then `⊢ ℓ ≤ ℓ''`. -/
theorem le_trans {ℓ ℓ' ℓ'' : α}
    (h₁ : LiteralTaintLe A extra ℓ ℓ') (h₂ : LiteralTaintLe A extra ℓ' ℓ'')
    (hℓ : ℓ ∈ A.carrier) : LiteralTaintLe A extra ℓ ℓ'' := by
  have hℓ' : ℓ' ∈ A.carrier := h₁.mem_both.2
  have hℓ'' : ℓ'' ∈ A.carrier := h₂.mem_both.2
  exact .trans (.cong (.refl hℓ) (.sym h₂))
    (.trans (.assoc hℓ hℓ' hℓ'') (.trans (.cong h₁ (.refl hℓ'')) h₂))

/-- `I` is a least element under unamended Figure 1 (`main.tex:529`). -/
theorem base_le {ℓ : α} (hℓ : ℓ ∈ A.carrier) : LiteralTaintLe A extra A.base ℓ :=
  .base hℓ

/-- `ℓ ≤ ℓ ⊔ ℓ'` holds under unamended Figure 1 (`main.tex:932`). -/
theorem le_join_left {ℓ ℓ' : α} (hℓ : ℓ ∈ A.carrier) (hℓ' : ℓ' ∈ A.carrier) :
    LiteralTaintLe A extra ℓ (A.join ℓ ℓ') :=
  .trans (.assoc hℓ hℓ hℓ') (.cong (.idem hℓ) (.refl hℓ'))

end LiteralTaintEquiv

/-! ### Disproofs of antisymmetry and join-monotonicity under unamended Figure 1 -/

/-- Three-element carrier `{I, a, b}` used for non-commutative band counterexamples. -/
inductive ThreeBand : Type
  | base : ThreeBand
  | a : ThreeBand
  | b : ThreeBand
  deriving DecidableEq, Repr

/-- Right-zero band with adjoined identity `I`: `x ⊔ y` is the rightmost non-`I` element. -/
def rightZeroBand : TaintAlgebra ThreeBand where
  carrier := Set.univ
  base := .base
  join := fun x y => match x, y with
    | .base, y => y
    | x, .base => x
    | _, y => y
  base_mem := trivial
  join_mem := fun _ _ => trivial

/-- Left-zero band with adjoined identity `I`: `x ⊔ y` is the leftmost non-`I` element. -/
def leftZeroBand : TaintAlgebra ThreeBand where
  carrier := Set.univ
  base := .base
  join := fun x y => match x, y with
    | .base, y => y
    | x, _ => x
  base_mem := trivial
  join_mem := fun _ _ => trivial

private theorem literalTaintEquiv_sound_rightZero {x y : ThreeBand}
    (h : LiteralTaintEquiv rightZeroBand (fun _ _ => False) x y) : x = y := by
  induction h with
  | refl _ => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @idem ℓ _ => cases ℓ <;> rfl
  | @assoc ℓ₁ ℓ₂ ℓ₃ _ _ _ => cases ℓ₁ <;> cases ℓ₂ <;> cases ℓ₃ <;> rfl
  | cong _ _ ih₁ ih₂ => rw [ih₁, ih₂]
  | @base ℓ _ => cases ℓ <;> rfl
  | ax hfalse _ _ => exact False.elim hfalse

private theorem literalTaintEquiv_sound_leftZero {x y : ThreeBand}
    (h : LiteralTaintEquiv leftZeroBand (fun _ _ => False) x y) : x = y := by
  induction h with
  | refl _ => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @idem ℓ _ => cases ℓ <;> rfl
  | @assoc ℓ₁ ℓ₂ ℓ₃ _ _ _ => cases ℓ₁ <;> cases ℓ₂ <;> cases ℓ₃ <;> rfl
  | cong _ _ ih₁ ih₂ => rw [ih₁, ih₂]
  | @base ℓ _ => cases ℓ <;> rfl
  | ax hfalse _ _ => exact False.elim hfalse

/-- Counterexample to `lemm.derived.ordering.antisymmetric` (`main.tex:543-546`) under unamended
Figure 1 (without commutativity `(Lcomm)`): in `rightZeroBand`, `a ≤ b` and `b ≤ a` both hold,
yet `a ≢ b`. -/
theorem literalTaintLe_not_antisymm :
    ¬ (∀ (A : TaintAlgebra ThreeBand) (ℓ ℓ' : ThreeBand),
        LiteralTaintLe A (fun _ _ => False) ℓ ℓ' →
        LiteralTaintLe A (fun _ _ => False) ℓ' ℓ →
        LiteralTaintEquiv A (fun _ _ => False) ℓ ℓ') := by
  intro h
  have hab : LiteralTaintLe rightZeroBand (fun _ _ => False) .a .b := .refl trivial
  have hba : LiteralTaintLe rightZeroBand (fun _ _ => False) .b .a := .refl trivial
  have heq := literalTaintEquiv_sound_rightZero (h rightZeroBand .a .b hab hba)
  cases heq

/-- Counterexample to `lemm.derived.ordering.respects.taint.label.binary.operation`
(`main.tex:548-551`) under unamended Figure 1 (without `(Lcomm)`): in `leftZeroBand`,
`I ≤ a` and `b ≤ b` hold, yet `I ⊔ b ≰ a ⊔ b`. -/
theorem literalTaintLe_not_respects_join :
    ¬ (∀ (A : TaintAlgebra ThreeBand) (ℓ₁ ℓ₂ ℓ₃ ℓ₄ : ThreeBand),
        LiteralTaintLe A (fun _ _ => False) ℓ₁ ℓ₂ →
        LiteralTaintLe A (fun _ _ => False) ℓ₃ ℓ₄ →
        LiteralTaintLe A (fun _ _ => False) (A.join ℓ₁ ℓ₃) (A.join ℓ₂ ℓ₄)) := by
  intro h
  have h1 : LiteralTaintLe leftZeroBand (fun _ _ => False) .base .a := .base trivial
  have h2 : LiteralTaintLe leftZeroBand (fun _ _ => False) .b .b := .idem trivial
  have hbad := literalTaintEquiv_sound_leftZero (h leftZeroBand .base .a .b .b h1 h2)
  cases hbad

/-- Under unamended Figure 1 (without `(Lcomm)`), `ℓ' ≤ ℓ ⊔ ℓ'` does not hold in general
(witnessed by `leftZeroBand` with `ℓ = a`, `ℓ' = b`). -/
theorem literalTaintLe_not_le_join_right :
    ¬ (∀ (A : TaintAlgebra ThreeBand) (ℓ ℓ' : ThreeBand),
        ℓ ∈ A.carrier → ℓ' ∈ A.carrier →
        LiteralTaintLe A (fun _ _ => False) ℓ' (A.join ℓ ℓ')) := by
  intro h
  have hbad := literalTaintEquiv_sound_leftZero (h leftZeroBand .a .b trivial trivial)
  cases hbad

/-! ### Repaired join-semilattice equational theory (Figure 1 + `(Lcomm)`) -/

/-- The repaired taint-label equational theory: Figure 1 (`fig.taint-label.equational.theory`,
`main.tex:466-523`) completed with the join-semilattice commutativity rule `(Lcomm)`, plus
optional domain-specific equations `extra`. -/
inductive TaintEquiv {α : Type u} (A : TaintAlgebra α)
    (extra : α → α → Prop := fun _ _ => False) : α → α → Prop
  | refl {ℓ : α} : ℓ ∈ A.carrier → TaintEquiv A extra ℓ ℓ
  | sym {ℓ ℓ' : α} : TaintEquiv A extra ℓ ℓ' → TaintEquiv A extra ℓ' ℓ
  | trans {ℓ ℓ' ℓ'' : α} :
      TaintEquiv A extra ℓ ℓ' → TaintEquiv A extra ℓ' ℓ'' → TaintEquiv A extra ℓ ℓ''
  | idem {ℓ : α} : ℓ ∈ A.carrier → TaintEquiv A extra (A.join ℓ ℓ) ℓ
  | comm {ℓ ℓ' : α} :
      ℓ ∈ A.carrier → ℓ' ∈ A.carrier → TaintEquiv A extra (A.join ℓ ℓ') (A.join ℓ' ℓ)
  | assoc {ℓ ℓ' ℓ'' : α} :
      ℓ ∈ A.carrier → ℓ' ∈ A.carrier → ℓ'' ∈ A.carrier →
      TaintEquiv A extra (A.join ℓ (A.join ℓ' ℓ'')) (A.join (A.join ℓ ℓ') ℓ'')
  | cong {ℓ₁ ℓ₂ ℓ₃ ℓ₄ : α} :
      TaintEquiv A extra ℓ₁ ℓ₂ →
      TaintEquiv A extra ℓ₃ ℓ₄ →
      TaintEquiv A extra (A.join ℓ₁ ℓ₃) (A.join ℓ₂ ℓ₄)
  | base {ℓ : α} : ℓ ∈ A.carrier → TaintEquiv A extra (A.join A.base ℓ) ℓ
  | ax {ℓ ℓ' : α} :
      extra ℓ ℓ' → ℓ ∈ A.carrier → ℓ' ∈ A.carrier → TaintEquiv A extra ℓ ℓ'

/-- Derived ordering `⊢ ℓ ≤ ℓ'` defined as `⊢ ℓ ⊔ ℓ' ≡ ℓ'` on taint-labels `ℓ ∈ ℒ`
(`main.tex:460`, `526`) under the repaired taint-label equational theory. -/
def TaintLe {α : Type u} (A : TaintAlgebra α)
    (extra : α → α → Prop := fun _ _ => False) (ℓ ℓ' : α) : Prop :=
  ℓ ∈ A.carrier ∧ TaintEquiv A extra (A.join ℓ ℓ') ℓ'

namespace TaintEquiv

variable {α : Type u} {A : TaintAlgebra α} {extra : α → α → Prop}

/-- Every derivable taint equivalence relates elements of `ℒ`. -/
theorem mem_both {ℓ ℓ' : α} (h : TaintEquiv A extra ℓ ℓ') :
    ℓ ∈ A.carrier ∧ ℓ' ∈ A.carrier := by
  induction h with
  | refl hℓ => exact ⟨hℓ, hℓ⟩
  | sym _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | idem hℓ => exact ⟨A.join_mem hℓ hℓ, hℓ⟩
  | comm h₁ h₂ => exact ⟨A.join_mem h₁ h₂, A.join_mem h₂ h₁⟩
  | assoc h₁ h₂ h₃ =>
    exact ⟨A.join_mem h₁ (A.join_mem h₂ h₃), A.join_mem (A.join_mem h₁ h₂) h₃⟩
  | cong _ _ ih₁ ih₂ =>
    exact ⟨A.join_mem ih₁.1 ih₂.1, A.join_mem ih₁.2 ih₂.2⟩
  | base hℓ => exact ⟨A.join_mem A.base_mem hℓ, hℓ⟩
  | ax _ h₁ h₂ => exact ⟨h₁, h₂⟩

/-- Left endpoint of a derivable taint equivalence lies in `ℒ`. -/
theorem mem_left {ℓ ℓ' : α} (h : TaintEquiv A extra ℓ ℓ') : ℓ ∈ A.carrier :=
  h.mem_both.1

/-- Right endpoint of a derivable taint equivalence lies in `ℒ`. -/
theorem mem_right {ℓ ℓ' : α} (h : TaintEquiv A extra ℓ ℓ') : ℓ' ∈ A.carrier :=
  h.mem_both.2

/-- Monotonicity of `TaintEquiv` with respect to additional equations. -/
theorem mono {extra₁ extra₂ : α → α → Prop} (hsub : ∀ x y, extra₁ x y → extra₂ x y)
    {ℓ ℓ' : α} (h : TaintEquiv A extra₁ ℓ ℓ') : TaintEquiv A extra₂ ℓ ℓ' := by
  induction h with
  | refl hℓ => exact .refl hℓ
  | sym _ ih => exact .sym ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | idem hℓ => exact .idem hℓ
  | comm h₁ h₂ => exact .comm h₁ h₂
  | assoc h₁ h₂ h₃ => exact .assoc h₁ h₂ h₃
  | cong _ _ ih₁ ih₂ => exact .cong ih₁ ih₂
  | base hℓ => exact .base hℓ
  | ax hax h₁ h₂ => exact .ax (hsub _ _ hax) h₁ h₂

end TaintEquiv

namespace TaintLe

variable {α : Type u} {A : TaintAlgebra α} {extra : α → α → Prop}

/-- Left endpoint of `⊢ ℓ ≤ ℓ'` lies in `ℒ`. -/
theorem mem_left {ℓ ℓ' : α} (h : TaintLe A extra ℓ ℓ') : ℓ ∈ A.carrier :=
  h.1

/-- Right endpoint of `⊢ ℓ ≤ ℓ'` lies in `ℒ`. -/
theorem mem_right {ℓ ℓ' : α} (h : TaintLe A extra ℓ ℓ') : ℓ' ∈ A.carrier :=
  TaintEquiv.mem_right h.2

/-- Underlying join-equivalence `⊢ ℓ ⊔ ℓ' ≡ ℓ'` of `⊢ ℓ ≤ ℓ'`. -/
theorem to_equiv {ℓ ℓ' : α} (h : TaintLe A extra ℓ ℓ') :
    TaintEquiv A extra (A.join ℓ ℓ') ℓ' :=
  h.2

/-- Characterization of `TaintLe` for `ℓ ∈ ℒ`. -/
theorem iff_equiv {ℓ ℓ' : α} (hℓ : ℓ ∈ A.carrier) :
    TaintLe A extra ℓ ℓ' ↔ TaintEquiv A extra (A.join ℓ ℓ') ℓ' :=
  ⟨fun h => h.2, fun h => ⟨hℓ, h⟩⟩

/-- `lemm.derived.ordering.subsumes.equivalence` (`main.tex:533-536`):
If `⊢ ℓ ≡ ℓ'`, then `⊢ ℓ ≤ ℓ'`. -/
theorem of_equiv {ℓ ℓ' : α} (h : TaintEquiv A extra ℓ ℓ') : TaintLe A extra ℓ ℓ' :=
  ⟨h.mem_left, TaintEquiv.trans (.cong h (.refl h.mem_right)) (.idem h.mem_right)⟩

/-- Reflexivity of the derived ordering for `ℓ ∈ ℒ`. -/
theorem refl {ℓ : α} (hℓ : ℓ ∈ A.carrier) : TaintLe A extra ℓ ℓ :=
  ⟨hℓ, .idem hℓ⟩

/-- `I` is the least element of the taint lattice (`main.tex:529`). -/
theorem base_le {ℓ : α} (hℓ : ℓ ∈ A.carrier) : TaintLe A extra A.base ℓ :=
  ⟨A.base_mem, .base hℓ⟩

/-- `lemm.derived.ordering.transitive` (`main.tex:538-541`):
If `⊢ ℓ ≤ ℓ'` and `⊢ ℓ' ≤ ℓ''`, then `⊢ ℓ ≤ ℓ''`. -/
theorem trans {ℓ ℓ' ℓ'' : α}
    (h₁ : TaintLe A extra ℓ ℓ') (h₂ : TaintLe A extra ℓ' ℓ'') :
    TaintLe A extra ℓ ℓ'' := by
  have hℓ : ℓ ∈ A.carrier := h₁.mem_left
  have hℓ' : ℓ' ∈ A.carrier := h₁.mem_right
  have hℓ'' : ℓ'' ∈ A.carrier := h₂.mem_right
  exact ⟨hℓ, TaintEquiv.trans (.cong (.refl hℓ) (.sym h₂.2))
    (TaintEquiv.trans (.assoc hℓ hℓ' hℓ'') (TaintEquiv.trans (.cong h₁.2 (.refl hℓ'')) h₂.2))⟩

/-- `lemm.derived.ordering.antisymmetric` (`main.tex:543-546`, repaired with `(Lcomm)`):
If `⊢ ℓ ≤ ℓ'` and `⊢ ℓ' ≤ ℓ`, then `⊢ ℓ ≡ ℓ'`. -/
theorem antisymm {ℓ ℓ' : α}
    (h₁ : TaintLe A extra ℓ ℓ') (h₂ : TaintLe A extra ℓ' ℓ) :
    TaintEquiv A extra ℓ ℓ' :=
  TaintEquiv.trans (.sym h₂.2) (TaintEquiv.trans (.comm h₁.mem_right h₂.mem_right) h₁.2)

/-- `lemm.derived.ordering.respects.taint.label.binary.operation` (`main.tex:548-551`, repaired
with `(Lcomm)`): if `⊢ ℓ ≤ ℓ'` and `⊢ ℓ'' ≤ ℓ'''`, then `⊢ ℓ ⊔ ℓ'' ≤ ℓ' ⊔ ℓ'''`. -/
theorem join_mono {ℓ₁ ℓ₂ ℓ₃ ℓ₄ : α}
    (h₁ : TaintLe A extra ℓ₁ ℓ₂) (h₂ : TaintLe A extra ℓ₃ ℓ₄) :
    TaintLe A extra (A.join ℓ₁ ℓ₃) (A.join ℓ₂ ℓ₄) := by
  have hℓ₁ : ℓ₁ ∈ A.carrier := h₁.mem_left
  have hℓ₂ : ℓ₂ ∈ A.carrier := h₁.mem_right
  have hℓ₃ : ℓ₃ ∈ A.carrier := h₂.mem_left
  have hℓ₄ : ℓ₄ ∈ A.carrier := h₂.mem_right
  have hmid : TaintEquiv A extra (A.join ℓ₃ (A.join ℓ₂ ℓ₄)) (A.join ℓ₂ (A.join ℓ₃ ℓ₄)) :=
    TaintEquiv.trans (.assoc hℓ₃ hℓ₂ hℓ₄)
      (TaintEquiv.trans (.cong (.comm hℓ₃ hℓ₂) (.refl hℓ₄)) (.sym (.assoc hℓ₂ hℓ₃ hℓ₄)))
  have hswap : TaintEquiv A extra
      (A.join (A.join ℓ₁ ℓ₃) (A.join ℓ₂ ℓ₄))
      (A.join (A.join ℓ₁ ℓ₂) (A.join ℓ₃ ℓ₄)) :=
    TaintEquiv.trans (.sym (.assoc hℓ₁ hℓ₃ (A.join_mem hℓ₂ hℓ₄)))
      (TaintEquiv.trans (.cong (.refl hℓ₁) hmid) (.assoc hℓ₁ hℓ₂ (A.join_mem hℓ₃ hℓ₄)))
  exact ⟨A.join_mem hℓ₁ hℓ₃, TaintEquiv.trans hswap (.cong h₁.2 h₂.2)⟩

/-- Left upper-bound law `⊢ ℓ ≤ ℓ ⊔ ℓ'` (`main.tex:932`). -/
theorem le_join_left {ℓ ℓ' : α} (hℓ : ℓ ∈ A.carrier) (hℓ' : ℓ' ∈ A.carrier) :
    TaintLe A extra ℓ (A.join ℓ ℓ') :=
  ⟨hℓ, TaintEquiv.trans (.assoc hℓ hℓ hℓ') (.cong (.idem hℓ) (.refl hℓ'))⟩

/-- Right upper-bound law `⊢ ℓ' ≤ ℓ ⊔ ℓ'`. -/
theorem le_join_right {ℓ ℓ' : α} (hℓ : ℓ ∈ A.carrier) (hℓ' : ℓ' ∈ A.carrier) :
    TaintLe A extra ℓ' (A.join ℓ ℓ') :=
  ⟨hℓ', TaintEquiv.trans (.cong (.refl hℓ') (.comm hℓ hℓ'))
    (TaintEquiv.trans (.assoc hℓ' hℓ' hℓ)
      (TaintEquiv.trans (.cong (.idem hℓ') (.refl hℓ)) (.comm hℓ' hℓ)))⟩

/-- Least upper bound property: if `⊢ ℓ ≤ ℓ''` and `⊢ ℓ' ≤ ℓ''`, then `⊢ ℓ ⊔ ℓ' ≤ ℓ''`. -/
theorem join_le {ℓ ℓ' ℓ'' : α}
    (h₁ : TaintLe A extra ℓ ℓ'') (h₂ : TaintLe A extra ℓ' ℓ'') :
    TaintLe A extra (A.join ℓ ℓ') ℓ'' := by
  have hℓ : ℓ ∈ A.carrier := h₁.mem_left
  have hℓ' : ℓ' ∈ A.carrier := h₂.mem_left
  have hℓ'' : ℓ'' ∈ A.carrier := h₁.mem_right
  exact ⟨A.join_mem hℓ hℓ',
    TaintEquiv.trans (.sym (.assoc hℓ hℓ' hℓ'')) (TaintEquiv.trans (.cong (.refl hℓ) h₂.2) h₁.2)⟩

/-- Monotonicity of `TaintLe` under additional taint equations. -/
theorem mono {extra₁ extra₂ : α → α → Prop} (hsub : ∀ x y, extra₁ x y → extra₂ x y)
    {ℓ ℓ' : α} (h : TaintLe A extra₁ ℓ ℓ') : TaintLe A extra₂ ℓ ℓ' :=
  ⟨h.1, TaintEquiv.mono hsub h.2⟩

end TaintLe

/-! ### Concrete syntactic taint lattices from Section 2.3 (`main.tex:951-1046`) -/

/-- Free syntactic taint-label expressions over a type of foundational axiom atoms `ι`,
generated by `base` (`I`), `atom a`, and binary join `join` (`- ⊔ -`). -/
inductive TaintExpr (ι : Type u) : Type u
  | base : TaintExpr ι
  | atom (a : ι) : TaintExpr ι
  | join (ℓ₁ ℓ₂ : TaintExpr ι) : TaintExpr ι
  deriving DecidableEq, Repr

/-- The free taint-label algebra on `TaintExpr ι`, with `carrier = Set.univ`. -/
@[expose] def TaintExpr.algebra (ι : Type u) : TaintAlgebra (TaintExpr ι) where
  carrier := Set.univ
  base := .base
  join := .join
  base_mem := trivial
  join_mem := fun _ _ => trivial

@[simp]
theorem TaintExpr.algebra_base (ι : Type u) : (TaintExpr.algebra ι).base = .base := by rfl

@[simp]
theorem TaintExpr.algebra_join (ι : Type u) (ℓ₁ ℓ₂ : TaintExpr ι) :
    (TaintExpr.algebra ι).join ℓ₁ ℓ₂ = .join ℓ₁ ℓ₂ := by rfl

/-- Label expressions for the `{I, C}` classical extension (`main.tex:955-971`). -/
abbrev ClassicalLabel : Type := TaintExpr Unit

/-- The classical taint-label `C` (`main.tex:955`). -/
@[expose] def ClassicalLabel.C : ClassicalLabel := .atom ()

/-- The intuitionistic taint-label `I` in `{I, C}`. -/
@[expose] def ClassicalLabel.I : ClassicalLabel := .base

/-- Extra taint equation `⊢ C ⊔ I ≡ C` of the `{I, C}` system (`main.tex:966-970`). -/
inductive ClassicalEq : ClassicalLabel → ClassicalLabel → Prop
  | c_join_i : ClassicalEq (.join ClassicalLabel.C ClassicalLabel.I) ClassicalLabel.C

/-- `⊢ I ≤ C` in the `{I, C}` taint lattice (`main.tex:973`). -/
theorem classical_i_le_c :
    TaintLe (TaintExpr.algebra Unit) ClassicalEq ClassicalLabel.I ClassicalLabel.C :=
  TaintLe.base_le trivial

private def evalClassical : ClassicalLabel → Bool
  | .base => false
  | .atom () => true
  | .join ℓ₁ ℓ₂ => evalClassical ℓ₁ || evalClassical ℓ₂

private theorem evalClassical_sound {ℓ ℓ' : ClassicalLabel}
    (h : TaintEquiv (TaintExpr.algebra Unit) ClassicalEq ℓ ℓ') :
    evalClassical ℓ = evalClassical ℓ' := by
  induction h with
  | refl _ => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @idem ℓ _ => simp [evalClassical]
  | @comm ℓ₁ ℓ₂ _ _ => simp [evalClassical, Bool.or_comm]
  | @assoc ℓ₁ ℓ₂ ℓ₃ _ _ _ => simp [evalClassical, Bool.or_assoc]
  | cong _ _ ih₁ ih₂ => simp [evalClassical, ih₁, ih₂]
  | @base ℓ _ => simp [evalClassical]
  | ax hax _ _ => cases hax; rfl

/-- Strict separation in `{I, C}`: `¬ (⊢ C ≤ I)`. -/
theorem classical_not_c_le_i :
    ¬ TaintLe (TaintExpr.algebra Unit) ClassicalEq ClassicalLabel.C ClassicalLabel.I := by
  intro h
  have hev := evalClassical_sound h.to_equiv
  cases hev

/-- Foundational axiom atoms `W` (Weak Excluded Middle), `C` (Classical / Excluded Middle), and
`Ch` (Axiom of Choice) (`main.tex:994-1030`). -/
inductive PluralAtom : Type
  | W : PluralAtom
  | C : PluralAtom
  | Ch : PluralAtom
  deriving DecidableEq, Repr

/-- Label expressions for the pluralistic `{I, W, C, Ch}` extension (`main.tex:994-1011`). -/
abbrev PluralLabel : Type := TaintExpr PluralAtom

/-- Purely constructive label `I`. -/
@[expose] def PluralLabel.I : PluralLabel := .base

/-- Weak Excluded Middle (Jankov logic) label `W` (`main.tex:994`, `1019`). -/
@[expose] def PluralLabel.W : PluralLabel := .atom .W

/-- Classical (Excluded Middle) label `C` (`main.tex:955`, `994`). -/
@[expose] def PluralLabel.C : PluralLabel := .atom .C

/-- Axiom of Choice label `Ch` (`main.tex:994`, `1028`). -/
@[expose] def PluralLabel.Ch : PluralLabel := .atom .Ch

/-- Extra syntactic equations `W ⊔ I ≡ W`, `C ⊔ W ≡ C`, and `Ch ⊔ ℓ ≡ Ch` (`main.tex:995-1010`). -/
inductive PluralEq : PluralLabel → PluralLabel → Prop
  | w_join_i : PluralEq (.join PluralLabel.W PluralLabel.I) PluralLabel.W
  | c_join_w : PluralEq (.join PluralLabel.C PluralLabel.W) PluralLabel.C
  | ch_join (ℓ : PluralLabel) : PluralEq (.join PluralLabel.Ch ℓ) PluralLabel.Ch

/-- `⊢ I ≤ W` in `{I, W, C, Ch}` (`main.tex:1011`). -/
theorem plural_i_le_w :
    TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.I PluralLabel.W :=
  TaintLe.base_le trivial

/-- `⊢ W ≤ C` in `{I, W, C, Ch}` (`main.tex:1011`). -/
theorem plural_w_le_c :
    TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.W PluralLabel.C :=
  ⟨trivial, TaintEquiv.trans (TaintEquiv.comm trivial trivial)
    (TaintEquiv.ax PluralEq.c_join_w trivial trivial)⟩

/-- `⊢ C ≤ Ch` in `{I, W, C, Ch}` (`main.tex:1011`). -/
theorem plural_c_le_ch :
    TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.C PluralLabel.Ch :=
  ⟨trivial, TaintEquiv.trans (TaintEquiv.comm trivial trivial)
    (TaintEquiv.ax (PluralEq.ch_join PluralLabel.C) trivial trivial)⟩

/-- The full ordering chain `⊢ I ≤ W ≤ C ≤ Ch` (`main.tex:1011`). -/
theorem plural_chain_le :
    TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.I PluralLabel.W ∧
    TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.W PluralLabel.C ∧
    TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.C PluralLabel.Ch :=
  ⟨plural_i_le_w, plural_w_le_c, plural_c_le_ch⟩

/-- Every label in `{I, W, C, Ch}` lies below `Ch` (`main.tex:1008`, `1033`). -/
theorem plural_le_ch (ℓ : PluralLabel) :
    TaintLe (TaintExpr.algebra PluralAtom) PluralEq ℓ PluralLabel.Ch :=
  ⟨trivial, TaintEquiv.trans (TaintEquiv.comm trivial trivial)
    (TaintEquiv.ax (PluralEq.ch_join ℓ) trivial trivial)⟩

/-- Semantic rank of a `PluralLabel` in `{0, 1, 2, 3}` (`I ↦ 0, W ↦ 1, C ↦ 2, Ch ↦ 3`). -/
def evalPlural : PluralLabel → ℕ
  | .base => 0
  | .atom .W => 1
  | .atom .C => 2
  | .atom .Ch => 3
  | .join ℓ₁ ℓ₂ => max (evalPlural ℓ₁) (evalPlural ℓ₂)

@[simp] theorem evalPlural_I : evalPlural PluralLabel.I = 0 := by rfl
@[simp] theorem evalPlural_W : evalPlural PluralLabel.W = 1 := by rfl
@[simp] theorem evalPlural_C : evalPlural PluralLabel.C = 2 := by rfl
@[simp] theorem evalPlural_Ch : evalPlural PluralLabel.Ch = 3 := by rfl

theorem evalPlural_le_three (ℓ : PluralLabel) : evalPlural ℓ ≤ 3 := by
  induction ℓ with
  | base => exact Nat.zero_le 3
  | atom a => cases a <;> decide
  | join _ _ ih₁ ih₂ => exact max_le ih₁ ih₂

/-- Soundness of `TaintEquiv` with respect to `evalPlural`. -/
theorem evalPlural_sound {ℓ ℓ' : PluralLabel}
    (h : TaintEquiv (TaintExpr.algebra PluralAtom) PluralEq ℓ ℓ') :
    evalPlural ℓ = evalPlural ℓ' := by
  induction h with
  | refl _ => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @idem ℓ _ => simp [evalPlural]
  | @comm ℓ₁ ℓ₂ _ _ => simp [evalPlural, max_comm]
  | @assoc ℓ₁ ℓ₂ ℓ₃ _ _ _ => simp [evalPlural, max_assoc]
  | cong _ _ ih₁ ih₂ => simp [evalPlural, ih₁, ih₂]
  | @base ℓ _ => simp [evalPlural]
  | ax hax _ _ =>
    cases hax with
    | w_join_i => rfl
    | c_join_w => rfl
    | ch_join ℓ =>
      change max 3 (evalPlural ℓ) = 3
      exact max_eq_left (evalPlural_le_three ℓ)

/-- Derived ordering implies inequality of semantic ranks. -/
theorem evalPlural_le_of_taintLe {ℓ ℓ' : PluralLabel}
    (h : TaintLe (TaintExpr.algebra PluralAtom) PluralEq ℓ ℓ') :
    evalPlural ℓ ≤ evalPlural ℓ' := by
  have hev : max (evalPlural ℓ) (evalPlural ℓ') = evalPlural ℓ' := evalPlural_sound h.to_equiv
  exact le_trans (le_max_left _ _) (le_of_eq hev)

/-- Strict separation in `{I, W, C, Ch}`: `¬ (⊢ W ≤ I)`, `¬ (⊢ C ≤ W)`, and `¬ (⊢ Ch ≤ C)`. -/
theorem plural_strict_separation :
    ¬ TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.W PluralLabel.I ∧
    ¬ TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.C PluralLabel.W ∧
    ¬ TaintLe (TaintExpr.algebra PluralAtom) PluralEq PluralLabel.Ch PluralLabel.C := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact absurd (evalPlural_le_of_taintLe h) (by decide)
  · intro h; exact absurd (evalPlural_le_of_taintLe h) (by decide)
  · intro h; exact absurd (evalPlural_le_of_taintLe h) (by decide)

end Papers.arxiv_2302_10137

end
