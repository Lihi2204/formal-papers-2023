module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaave Lajevardi, Saeed Salehi, "On a
   fallacy concerning I-am-unprovable sentences: what to take home from Goedel's introduction",
   arXiv:2311.06568, https://arxiv.org/abs/2311.06568v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kaave Lajevardi and Saeed Salehi,
"On a fallacy concerning I-am-unprovable sentences: what to take home from Gödel's
introduction", arXiv:2311.06568 (v1), https://arxiv.org/abs/2311.06568v1. Original paper
copyright (c) 2023 Kaave Lajevardi and Saeed Salehi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Arithmetic.OmegaConsistency

/-!
# Self-Referential, Gödelian, Self-Fulfilling, and Self-Falsifying Predicates

This module formalizes the foundational definitions of indirect self-attribution, direct syntactic
self-reference, Gödelian sentences, and self-fulfilling / self-falsifying predicates from Kaave
Lajevardi and Saeed Salehi, *On a fallacy concerning I-am-unprovable sentences: what to take home
from Gödel's introduction* (`arXiv:2311.06568v1`):

1. **Indirect Self-Attribution (`SaysAboutSelf`)**: in a `Language.arithmetic.Theory` `T`, a
   sentence `A` says about itself that it has property `F` (`F : BoundedFormula Empty 1`) when
   `T ⊨ᵇ (A ⇔ substNumeral F (encodeSentence A))`.
2. **Direct Self-Reference (`SaysAboutSelfDirectly`)**: relative to a syntactic naming map
   `name : L.Sentence → L.Term Empty` over a first-order language `L`, `A` is syntactically
   identical to `F.substBound ![Term.relabel Empty.elim (name A)]`, making the direct
   self-reference scheme unconditionally valid in every `L`-structure `M` and realized via an
   explicit injective Gödel coding `encodeSentenceWithConst` and an injective syntactic naming map
   `kripkeVisserName` over `Language.arithmetic[[Unit]]` in which every sentence's syntactic name
   evaluates in `ℕ` to its own Gödel code.
3. **Gödelian Sentences (`IsGodelianSentence`)**: `G` is a Gödelian sentence of an arithmetically
   presented theory `P : ArithTheoryPresentation` when
   `P.theory ⊨ᵇ (G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G)))`, together with
   equivalence to `P.provFormula` whenever `peanoTheory ⊆ P.theory`.
4. **Self-Fulfilling and Self-Falsifying Predicates (`IsSelfFulfilling`, `IsSelfFalsifying`)**:
   predicates `Δ` (respectively `Θ`) such that every sentence saying inside `T` that it is `Δ`
   (respectively `Θ`) indeed satisfies `ℕ ⊨ substNumeral Δ (encodeSentence ψ)` (respectively
   `¬ (ℕ ⊨ substNumeral Θ (encodeSentence ψ))`).

## Main declarations

- `Papers.arxiv_2311_06568.SaysAboutSelf`,
  `Papers.arxiv_2311_06568.saysAboutSelf_def`,
  `Papers.arxiv_2311_06568.saysAboutSelf_iff`,
  `Papers.arxiv_2311_06568.realize_of_saysAboutSelf_sound`,
  `Papers.arxiv_2311_06568.realize_substNumeral_of_saysAboutSelf_sound`: indirect self-attribution
  and soundness validity.
- `Papers.arxiv_2311_06568.SaysAboutSelfDirectly`,
  `Papers.arxiv_2311_06568.saysAboutSelfDirectly_def`,
  `Papers.arxiv_2311_06568.saysAboutSelfDirectly_iff`,
  `Papers.arxiv_2311_06568.realize_of_saysAboutSelfDirectly`,
  `Papers.arxiv_2311_06568.encodeTermWithConst`,
  `Papers.arxiv_2311_06568.encodeBoundedFormulaWithConst`,
  `Papers.arxiv_2311_06568.encodeSentenceWithConst`,
  `Papers.arxiv_2311_06568.encodeSentenceWithConst_injective`,
  `Papers.arxiv_2311_06568.kripkeVisserName`,
  `Papers.arxiv_2311_06568.kripkeVisserName_injective`,
  `Papers.arxiv_2311_06568.exists_saysAboutSelfDirectly_withConstants`: direct syntactic
  self-reference, explicit injective Gödel coding on `Language.arithmetic[[Unit]]`, and injective
  Kripke–Visser self-referential naming.
- `Papers.arxiv_2311_06568.IsGodelianSentence`,
  `Papers.arxiv_2311_06568.isGodelianSentence_def`,
  `Papers.arxiv_2311_06568.isGodelianSentence_iff_saysAboutSelf`,
  `Papers.arxiv_2311_06568.isGodelianSentence_iff_provFormula`: Gödelian sentences of
  arithmetically presented theories.
- `Papers.arxiv_2311_06568.IsSelfFulfilling`,
  `Papers.arxiv_2311_06568.isSelfFulfilling_def`,
  `Papers.arxiv_2311_06568.isSelfFulfilling_iff`,
  `Papers.arxiv_2311_06568.IsSelfFalsifying`,
  `Papers.arxiv_2311_06568.isSelfFalsifying_def`,
  `Papers.arxiv_2311_06568.isSelfFalsifying_iff`:
  self-fulfilling and self-falsifying predicates with respect to `T`.

## Source correspondence

- Specification file: `main.tex`
- Sections 1–2: scheme `(1)-(2)-(3)`, `(α)`, `(β)`, and `SaysAboutSelf`.
- Subsection 4.4: direct self-reference `(1'')`, `SaysAboutSelfDirectly`,
  `encodeSentenceWithConst`, `kripkeVisserName`, `exists_saysAboutSelfDirectly_withConstants`, and
  `realize_of_saysAboutSelfDirectly`.
- Subsection 5.2.1 (Definition 1): `IsGodelianSentence`.
- Appendix A: `IsSelfFulfilling` and `IsSelfFalsifying`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06568

open FirstOrder FirstOrder.Arithmetic
open FirstOrder.Language (Theory Sentence Term LHom Constants BoundedFormula)
open FirstOrder.Language.Structure FirstOrder.Language.BoundedFormula

/-! ### 1. Direct Self-Reference (`SaysAboutSelfDirectly`) -/

/-- Relative to a syntactic naming map `name : L.Sentence → L.Term Empty` in a first-order language
`L`, a sentence `A` *directly says about itself* that it has property `F` (`F : BoundedFormula
Empty 1`) when `A` is syntactically equal to `F.substBound ![Term.relabel Empty.elim (name A)]`. -/
@[nolint defsWithUnderscore]
def SaysAboutSelfDirectly {L : Language} (name : L.Sentence → L.Term Empty)
    (A : L.Sentence) (F : L.BoundedFormula Empty 1) : Prop :=
  A = F.substBound ![Term.relabel Empty.elim (name A)]

/-- Definitional equation unfolding `SaysAboutSelfDirectly`. -/
theorem saysAboutSelfDirectly_def {L : Language} (name : L.Sentence → L.Term Empty)
    (A : L.Sentence) (F : L.BoundedFormula Empty 1) :
    SaysAboutSelfDirectly name A F =
      (A = F.substBound ![Term.relabel Empty.elim (name A)]) := by rfl

/-- Unfolding equivalence for `SaysAboutSelfDirectly`. -/
@[simp, grind =]
theorem saysAboutSelfDirectly_iff {L : Language} {name : L.Sentence → L.Term Empty}
    {A : L.Sentence} {F : L.BoundedFormula Empty 1} :
    SaysAboutSelfDirectly name A F ↔
      A = F.substBound ![Term.relabel Empty.elim (name A)] := Iff.rfl

/-- **Unconditional Validity of Direct Self-Reference**: in any `L`-structure `M`, if `A` is
syntactically the sentence `F(name A)` (`SaysAboutSelfDirectly name A F`) and `M` satisfies
`F(name A)`, then `M ⊨ A`. -/
theorem realize_of_saysAboutSelfDirectly {L : Language} {M : Type*} [L.Structure M]
    {name : L.Sentence → L.Term Empty} {A : L.Sentence} {F : L.BoundedFormula Empty 1}
    (hdir : SaysAboutSelfDirectly name A F)
    (hprop : M ⊨ F.substBound ![Term.relabel Empty.elim (name A)]) : M ⊨ A := by
  rw [saysAboutSelfDirectly_iff] at hdir
  rwa [← hdir] at hprop

/-- Converse direction for direct self-reference: in any `L`-structure `M`, if
`SaysAboutSelfDirectly name A F` and `M ⊨ A`, then `M` satisfies `F(name A)`. -/
theorem realize_subst_of_saysAboutSelfDirectly {L : Language} {M : Type*} [L.Structure M]
    {name : L.Sentence → L.Term Empty} {A : L.Sentence} {F : L.BoundedFormula Empty 1}
    (hdir : SaysAboutSelfDirectly name A F) (htrue : M ⊨ A) :
    M ⊨ F.substBound ![Term.relabel Empty.elim (name A)] := by
  rw [saysAboutSelfDirectly_iff] at hdir
  rwa [hdir] at htrue

/-! ### 2. Indirect Self-Attribution (`SaysAboutSelf`) and Soundness Validity -/

/-- A sentence `A` in `Language.arithmetic` *says about itself* in theory `T` that it has property
`F` (`F : BoundedFormula Empty 1`) if `T` entails the biconditional
`A ⇔ substNumeral F (encodeSentence A)`. -/
@[nolint defsWithUnderscore]
def SaysAboutSelf (T : Language.arithmetic.Theory) (A : Language.arithmetic.Sentence)
    (F : Language.arithmetic.BoundedFormula Empty 1) : Prop :=
  T ⊨ᵇ (A ⇔ substNumeral F (encodeSentence A))

/-- Definitional equation unfolding `SaysAboutSelf`. -/
theorem saysAboutSelf_def (T : Language.arithmetic.Theory) (A : Language.arithmetic.Sentence)
    (F : Language.arithmetic.BoundedFormula Empty 1) :
    SaysAboutSelf T A F = (T ⊨ᵇ (A ⇔ substNumeral F (encodeSentence A))) := by rfl

/-- Unfolding equivalence for `SaysAboutSelf`. -/
@[simp, grind =]
theorem saysAboutSelf_iff {T : Language.arithmetic.Theory} {A : Language.arithmetic.Sentence}
    {F : Language.arithmetic.BoundedFormula Empty 1} :
    SaysAboutSelf T A F ↔ (T ⊨ᵇ (A ⇔ substNumeral F (encodeSentence A))) := Iff.rfl

/-- Monotonicity of `SaysAboutSelf` under theory inclusion `T₁ ⊆ T₂`. -/
theorem SaysAboutSelf.mono {T₁ T₂ : Language.arithmetic.Theory} (hsub : T₁ ⊆ T₂)
    {A : Language.arithmetic.Sentence} {F : Language.arithmetic.BoundedFormula Empty 1}
    (h : SaysAboutSelf T₁ A F) : SaysAboutSelf T₂ A F :=
  Theory.models_sentence_iff.mpr fun M ↦ by
    have _ : ↑M ⊨ T₁ := (M.is_model).mono hsub
    exact h.realize_sentence M

/-- **Soundness Validity of Indirect Self-Attribution (Property-to-Truth)**: if `ℕ ⊨ T`,
`SaysAboutSelf T A F`, and `ℕ ⊨ substNumeral F (encodeSentence A)`, then `ℕ ⊨ A`. -/
theorem realize_of_saysAboutSelf_sound {T : Language.arithmetic.Theory} [ℕ ⊨ T]
    {A : Language.arithmetic.Sentence} {F : Language.arithmetic.BoundedFormula Empty 1}
    (hsays : SaysAboutSelf T A F) (hprop : ℕ ⊨ substNumeral F (encodeSentence A)) :
    ℕ ⊨ A := by
  have hiff := hsays.realize_sentence ℕ
  rw [Sentence.realize_iff] at hiff
  exact hiff.mpr hprop

/-- **Soundness Validity of Indirect Self-Attribution (Truth-to-Property)**: if `ℕ ⊨ T`,
`SaysAboutSelf T A F`, and `ℕ ⊨ A`, then `ℕ ⊨ substNumeral F (encodeSentence A)`. -/
theorem realize_substNumeral_of_saysAboutSelf_sound {T : Language.arithmetic.Theory} [ℕ ⊨ T]
    {A : Language.arithmetic.Sentence} {F : Language.arithmetic.BoundedFormula Empty 1}
    (hsays : SaysAboutSelf T A F) (htrue : ℕ ⊨ A) :
    ℕ ⊨ substNumeral F (encodeSentence A) := by
  have hiff := hsays.realize_sentence ℕ
  rw [Sentence.realize_iff] at hiff
  exact hiff.mp htrue

/-! ### 2. Explicit Injective Gödel Coding and Kripke–Visser Naming on `Language.arithmetic[[Unit]]`
-/

/-- Explicit Cantor-pairing Gödel numbering of terms in `Language.arithmetic[[Unit]]` with `k`
bound variables and no free variables, extending `FirstOrder.Arithmetic.encodeTerm` by assigning
tag `5` (`Nat.pair 5 0`) to the self-referential constant symbol `Language.arithmetic.con ()`. -/
@[nolint defsWithUnderscore]
def encodeTermWithConst {k : ℕ} : (Language.arithmetic[[Unit]]).Term (Empty ⊕ Fin k) → ℕ
  | .var (.inl e) => e.elim
  | .var (.inr i) => Nat.pair 0 i.val
  | .func (.inl (.inl .zero)) _ => Nat.pair 1 0
  | .func (.inl (.inl .one)) _ => Nat.pair 2 0
  | .func (.inl (.inl .add)) ts =>
    Nat.pair 3 (Nat.pair (encodeTermWithConst (ts 0)) (encodeTermWithConst (ts 1)))
  | .func (.inl (.inl .mul)) ts =>
    Nat.pair 4 (Nat.pair (encodeTermWithConst (ts 0)) (encodeTermWithConst (ts 1)))
  | .func (.inl (.inr f)) _ => f.elim
  | @Term.func _ _ 0 (.inr ()) _ => Nat.pair 5 0
  | @Term.func _ _ (_ + 1) (.inr f) _ => f.elim

/-- Encoding of a bound variable term `&i` in `Language.arithmetic[[Unit]]`. -/
@[simp, grind =]
theorem encodeTermWithConst_var {k : ℕ} (i : Fin k) :
    encodeTermWithConst
        (Term.var (Sum.inr i) : (Language.arithmetic[[Unit]]).Term (Empty ⊕ Fin k)) =
      Nat.pair 0 i.val := by rfl

/-- Encoding of the zero constant term in `Language.arithmetic[[Unit]]`. -/
@[simp, grind =]
theorem encodeTermWithConst_zero {k : ℕ} :
    encodeTermWithConst
        ((Language.lhomWithConstants Language.arithmetic Unit).onTerm
          (0 : Language.arithmetic.Term (Empty ⊕ Fin k))) = Nat.pair 1 0 := by rfl

/-- Encoding of the unit constant term in `Language.arithmetic[[Unit]]`. -/
@[simp, grind =]
theorem encodeTermWithConst_one {k : ℕ} :
    encodeTermWithConst
        ((Language.lhomWithConstants Language.arithmetic Unit).onTerm
          (1 : Language.arithmetic.Term (Empty ⊕ Fin k))) = Nat.pair 2 0 := by rfl

/-- Encoding of the self-referential constant symbol `Language.arithmetic.con ()`. -/
@[simp, grind =]
theorem encodeTermWithConst_con {k : ℕ} :
    encodeTermWithConst
        (Term.relabel (Empty.elim : Empty → Empty ⊕ Fin k)
          (Constants.term (Language.arithmetic.con ()))) = Nat.pair 5 0 := by rfl

/-- Encoding of an addition term in `Language.arithmetic[[Unit]]`. -/
@[simp, grind =]
theorem encodeTermWithConst_add {k : ℕ}
    (ts : Fin 2 → (Language.arithmetic[[Unit]]).Term (Empty ⊕ Fin k)) :
    encodeTermWithConst (Term.func (Sum.inl (Sum.inl semiringFunc.add)) ts) =
      Nat.pair 3 (Nat.pair (encodeTermWithConst (ts 0)) (encodeTermWithConst (ts 1))) := by rfl

/-- Encoding of a multiplication term in `Language.arithmetic[[Unit]]`. -/
@[simp, grind =]
theorem encodeTermWithConst_mul {k : ℕ}
    (ts : Fin 2 → (Language.arithmetic[[Unit]]).Term (Empty ⊕ Fin k)) :
    encodeTermWithConst (Term.func (Sum.inl (Sum.inl semiringFunc.mul)) ts) =
      Nat.pair 4 (Nat.pair (encodeTermWithConst (ts 0)) (encodeTermWithConst (ts 1))) := by rfl

/-- `encodeTermWithConst` is injective on `(Language.arithmetic[[Unit]]).Term (Empty ⊕ Fin k)` for
every `k`. -/
theorem encodeTermWithConst_injective {k : ℕ} :
    Function.Injective (encodeTermWithConst (k := k)) := by
  intro t₁
  induction t₁ with
  | var x₁ =>
    rcases x₁ with e | i
    · exact e.elim
    · intro t₂ h
      cases t₂ with
      | var x₂ =>
        rcases x₂ with e | j
        · exact e.elim
        · simp only [encodeTermWithConst, Nat.pair_eq_pair, true_and] at h
          exact congrArg (Term.var ∘ Sum.inr) (Fin.ext h)
      | @func n₂ f₂ ts₂ =>
        rcases f₂ with (f₂ | f₂) | f₂
        · cases f₂ <;> simp [encodeTermWithConst] at h
        · exact f₂.elim
        · cases n₂ with
          | zero => cases f₂; simp [encodeTermWithConst] at h
          | succ _ => exact f₂.elim
  | @func n₁ f₁ ts₁ ih =>
    rcases f₁ with (f₁ | f₁) | f₁
    · cases f₁ with
      | zero =>
        intro t₂ h
        cases t₂ with
        | var x₂ =>
          rcases x₂ with e | _
          · exact e.elim
          · simp [encodeTermWithConst] at h
        | @func n₂ f₂ ts₂ =>
          rcases f₂ with (f₂ | f₂) | f₂
          · cases f₂ with
            | zero => exact congrArg _ (funext fun i ↦ i.elim0)
            | one | add | mul => simp [encodeTermWithConst] at h
          · exact f₂.elim
          · cases n₂ with
            | zero => cases f₂; simp [encodeTermWithConst] at h
            | succ _ => exact f₂.elim
      | one =>
        intro t₂ h
        cases t₂ with
        | var x₂ =>
          rcases x₂ with e | _
          · exact e.elim
          · simp [encodeTermWithConst] at h
        | @func n₂ f₂ ts₂ =>
          rcases f₂ with (f₂ | f₂) | f₂
          · cases f₂ with
            | one => exact congrArg _ (funext fun i ↦ i.elim0)
            | zero | add | mul => simp [encodeTermWithConst] at h
          · exact f₂.elim
          · cases n₂ with
            | zero => cases f₂; simp [encodeTermWithConst] at h
            | succ _ => exact f₂.elim
      | add =>
        intro t₂ h
        cases t₂ with
        | var x₂ =>
          rcases x₂ with e | _
          · exact e.elim
          · simp [encodeTermWithConst] at h
        | @func n₂ f₂ ts₂ =>
          rcases f₂ with (f₂ | f₂) | f₂
          · cases f₂ with
            | add =>
              simp only [encodeTermWithConst, Nat.pair_eq_pair, true_and] at h
              exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨ih 0 h.1, ih 1 h.2⟩))
            | zero | one | mul => simp [encodeTermWithConst] at h
          · exact f₂.elim
          · cases n₂ with
            | zero => cases f₂; simp [encodeTermWithConst] at h
            | succ _ => exact f₂.elim
      | mul =>
        intro t₂ h
        cases t₂ with
        | var x₂ =>
          rcases x₂ with e | _
          · exact e.elim
          · simp [encodeTermWithConst] at h
        | @func n₂ f₂ ts₂ =>
          rcases f₂ with (f₂ | f₂) | f₂
          · cases f₂ with
            | mul =>
              simp only [encodeTermWithConst, Nat.pair_eq_pair, true_and] at h
              exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨ih 0 h.1, ih 1 h.2⟩))
            | zero | one | add => simp [encodeTermWithConst] at h
          · exact f₂.elim
          · cases n₂ with
            | zero => cases f₂; simp [encodeTermWithConst] at h
            | succ _ => exact f₂.elim
    · exact f₁.elim
    · cases n₁ with
      | zero =>
        cases f₁
        intro t₂ h
        cases t₂ with
        | var x₂ =>
          rcases x₂ with e | _
          · exact e.elim
          · simp [encodeTermWithConst] at h
        | @func n₂ f₂ ts₂ =>
          rcases f₂ with (f₂ | f₂) | f₂
          · cases f₂ <;> simp [encodeTermWithConst] at h
          · exact f₂.elim
          · cases n₂ with
            | zero => cases f₂; exact congrArg _ (funext fun i ↦ i.elim0)
            | succ _ => exact f₂.elim
      | succ _ => exact f₁.elim

/-- Explicit Cantor-pairing Gödel numbering of bounded formulas in `Language.arithmetic[[Unit]]`
with `k` bound variables and no free variables, extending
`FirstOrder.Arithmetic.encodeBoundedFormula`. -/
@[nolint defsWithUnderscore]
def encodeBoundedFormulaWithConst :
    ∀ {k : ℕ}, (Language.arithmetic[[Unit]]).BoundedFormula Empty k → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (encodeTermWithConst t₁) (encodeTermWithConst t₂))
  | _, .rel (.inl (.inl r)) _ => r.elim
  | _, .rel (.inl (.inr .le)) ts =>
    Nat.pair 2 (Nat.pair (encodeTermWithConst (ts 0)) (encodeTermWithConst (ts 1)))
  | _, .rel (.inr r) _ => r.elim
  | _, .imp φ₁ φ₂ =>
    Nat.pair 3 (Nat.pair (encodeBoundedFormulaWithConst φ₁) (encodeBoundedFormulaWithConst φ₂))
  | _, .all φ => Nat.pair 4 (encodeBoundedFormulaWithConst φ)

/-- Encoding of `⊥` in `Language.arithmetic[[Unit]]`. -/
@[simp, grind =]
theorem encodeBoundedFormulaWithConst_bot {k : ℕ} :
    encodeBoundedFormulaWithConst
        (⊥ : (Language.arithmetic[[Unit]]).BoundedFormula Empty k) = Nat.pair 0 0 := by rfl

/-- Encoding of an equality atom in `Language.arithmetic[[Unit]]`. -/
@[simp, grind =]
theorem encodeBoundedFormulaWithConst_equal {k : ℕ}
    (t₁ t₂ : (Language.arithmetic[[Unit]]).Term (Empty ⊕ Fin k)) :
    encodeBoundedFormulaWithConst (t₁ =' t₂) =
      Nat.pair 1 (Nat.pair (encodeTermWithConst t₁) (encodeTermWithConst t₂)) := by rfl

/-- Encoding of an order atom in `Language.arithmetic[[Unit]]`. -/
@[simp, grind =]
theorem encodeBoundedFormulaWithConst_le {k : ℕ}
    (ts : Fin 2 → (Language.arithmetic[[Unit]]).Term (Empty ⊕ Fin k)) :
    encodeBoundedFormulaWithConst
        (BoundedFormula.rel (Sum.inl (Sum.inr Language.orderRel.le)) ts) =
      Nat.pair 2 (Nat.pair (encodeTermWithConst (ts 0)) (encodeTermWithConst (ts 1))) := by rfl

/-- Encoding of an implication in `Language.arithmetic[[Unit]]`. -/
@[simp, grind =]
theorem encodeBoundedFormulaWithConst_imp {k : ℕ}
    (φ₁ φ₂ : (Language.arithmetic[[Unit]]).BoundedFormula Empty k) :
    encodeBoundedFormulaWithConst (φ₁ ⟹ φ₂) =
      Nat.pair 3 (Nat.pair (encodeBoundedFormulaWithConst φ₁)
        (encodeBoundedFormulaWithConst φ₂)) := by rfl

/-- Encoding of a universal quantification in `Language.arithmetic[[Unit]]`. -/
@[simp, grind =]
theorem encodeBoundedFormulaWithConst_all {k : ℕ}
    (φ : (Language.arithmetic[[Unit]]).BoundedFormula Empty (k + 1)) :
    encodeBoundedFormulaWithConst (∀' φ) = Nat.pair 4 (encodeBoundedFormulaWithConst φ) := by rfl

/-- `encodeBoundedFormulaWithConst` is injective on
`(Language.arithmetic[[Unit]]).BoundedFormula Empty k` for every `k`. -/
theorem encodeBoundedFormulaWithConst_injective {k : ℕ} :
    Function.Injective (encodeBoundedFormulaWithConst (k := k)) := by
  intro φ₁
  induction φ₁ with
  | falsum =>
    intro φ₂ h
    cases φ₂ with
    | falsum => rfl
    | equal | imp | all => simp [encodeBoundedFormulaWithConst] at h
    | rel R₂ _ =>
      rcases R₂ with (r₂ | r₂) | r₂
      · exact r₂.elim
      · cases r₂; simp [encodeBoundedFormulaWithConst] at h
      · exact r₂.elim
  | equal t₁ t₂ =>
    intro φ₂ h
    cases φ₂ with
    | equal s₁ s₂ =>
      simp only [encodeBoundedFormulaWithConst, Nat.pair_eq_pair, true_and] at h
      rw [encodeTermWithConst_injective h.1, encodeTermWithConst_injective h.2]
    | falsum | imp | all => simp [encodeBoundedFormulaWithConst] at h
    | rel R₂ _ =>
      rcases R₂ with (r₂ | r₂) | r₂
      · exact r₂.elim
      · cases r₂; simp [encodeBoundedFormulaWithConst] at h
      · exact r₂.elim
  | rel R₁ ts₁ =>
    rcases R₁ with (r₁ | r₁) | r₁
    · exact r₁.elim
    · cases r₁
      intro φ₂ h
      cases φ₂ with
      | rel R₂ ts₂ =>
        rcases R₂ with (r₂ | r₂) | r₂
        · exact r₂.elim
        · cases r₂
          simp only [encodeBoundedFormulaWithConst, Nat.pair_eq_pair, true_and] at h
          exact congrArg _ (funext (Fin.forall_fin_two.mpr
            ⟨encodeTermWithConst_injective h.1, encodeTermWithConst_injective h.2⟩))
        · exact r₂.elim
      | falsum | equal | imp | all => simp [encodeBoundedFormulaWithConst] at h
    · exact r₁.elim
  | imp φ₁ ψ₁ ih₁ ih₂ =>
    intro φ₂ h
    cases φ₂ with
    | imp φ₂ ψ₂ =>
      simp only [encodeBoundedFormulaWithConst, Nat.pair_eq_pair, true_and] at h
      rw [ih₁ h.1, ih₂ h.2]
    | falsum | equal | all => simp [encodeBoundedFormulaWithConst] at h
    | rel R₂ _ =>
      rcases R₂ with (r₂ | r₂) | r₂
      · exact r₂.elim
      · cases r₂; simp [encodeBoundedFormulaWithConst] at h
      · exact r₂.elim
  | all φ₁ ih =>
    intro φ₂ h
    cases φ₂ with
    | all φ₂ =>
      simp only [encodeBoundedFormulaWithConst, Nat.pair_eq_pair, true_and] at h
      rw [ih h]
    | falsum | equal | imp => simp [encodeBoundedFormulaWithConst] at h
    | rel R₂ _ =>
      rcases R₂ with (r₂ | r₂) | r₂
      · exact r₂.elim
      · cases r₂; simp [encodeBoundedFormulaWithConst] at h
      · exact r₂.elim

/-- Explicit Gödel numbering of sentences in `Language.arithmetic[[Unit]]`. -/
@[nolint defsWithUnderscore]
def encodeSentenceWithConst : (Language.arithmetic[[Unit]]).Sentence → ℕ :=
  encodeBoundedFormulaWithConst

/-- Definitional equation unfolding `encodeSentenceWithConst`. -/
theorem encodeSentenceWithConst_def (σ : (Language.arithmetic[[Unit]]).Sentence) :
    encodeSentenceWithConst σ = encodeBoundedFormulaWithConst σ := by rfl

/-- `encodeSentenceWithConst` is injective on `(Language.arithmetic[[Unit]]).Sentence`. -/
theorem encodeSentenceWithConst_injective : Function.Injective encodeSentenceWithConst :=
  encodeBoundedFormulaWithConst_injective

/-- `encodeBoundedFormulaWithConst` extends `FirstOrder.Arithmetic.encodeBoundedFormula` along
`Language.lhomWithConstants Language.arithmetic Unit`. -/
@[simp, grind =]
theorem encodeBoundedFormulaWithConst_onBoundedFormula {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty k) :
    encodeBoundedFormulaWithConst
        ((Language.lhomWithConstants Language.arithmetic Unit).onBoundedFormula φ) =
      encodeBoundedFormula φ := by
  have hterm : ∀ {m : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin m)),
      encodeTermWithConst ((Language.lhomWithConstants Language.arithmetic Unit).onTerm t) =
        encodeTerm t := by
    intro m t
    induction t with
    | var x =>
      rcases x with e | _
      · exact e.elim
      · rfl
    | func f ts ih =>
      rcases f with f | f
      · cases f with
        | zero | one => rfl
        | add =>
          change Nat.pair 3 (Nat.pair (encodeTermWithConst _) (encodeTermWithConst _)) =
            Nat.pair 3 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))
          rw [ih 0, ih 1]
        | mul =>
          change Nat.pair 4 (Nat.pair (encodeTermWithConst _) (encodeTermWithConst _)) =
            Nat.pair 4 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))
          rw [ih 0, ih 1]
      · exact f.elim
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change Nat.pair 1 (Nat.pair (encodeTermWithConst _) (encodeTermWithConst _)) =
      Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))
    rw [hterm, hterm]
  | rel R ts =>
    rcases R with r | r
    · exact r.elim
    · cases r
      change Nat.pair 2 (Nat.pair (encodeTermWithConst _) (encodeTermWithConst _)) =
        Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))
      rw [Function.comp_apply, Function.comp_apply, hterm, hterm]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [LHom.onBoundedFormula, encodeBoundedFormulaWithConst, encodeBoundedFormula_imp, ih₁,
      ih₂]
  | all φ ih =>
    simp only [LHom.onBoundedFormula, encodeBoundedFormulaWithConst, encodeBoundedFormula_all, ih]

/-- `encodeSentenceWithConst` extends `FirstOrder.Arithmetic.encodeSentence` on lifted
`Language.arithmetic` sentences. -/
@[simp, grind =]
theorem encodeSentenceWithConst_onSentence (σ : Language.arithmetic.Sentence) :
    encodeSentenceWithConst
        ((Language.lhomWithConstants Language.arithmetic Unit).onSentence σ) =
      encodeSentence σ :=
  encodeBoundedFormulaWithConst_onBoundedFormula σ

/-- Closed numeral term in `Language.arithmetic[[Unit]]` lifted from `Language.arithmetic`. -/
@[nolint defsWithUnderscore]
def liftedNumeral (n : ℕ) : (Language.arithmetic[[Unit]]).Term Empty :=
  (Language.lhomWithConstants Language.arithmetic Unit).onTerm (n : Language.arithmetic.Term Empty)

/-- Definitional equation unfolding `liftedNumeral`. -/
theorem liftedNumeral_def (n : ℕ) :
    liftedNumeral n =
      (Language.lhomWithConstants Language.arithmetic Unit).onTerm
        (n : Language.arithmetic.Term Empty) := by rfl

private lemma liftedNumeral_injective : Function.Injective liftedNumeral := by
  intro m n h
  let _ : (Language.constantsOn Unit).Structure ℕ := Language.constantsOn.structure fun _ ↦ 0
  let _ : (Language.arithmetic[[Unit]]).Structure ℕ :=
    Language.arithmetic.withConstantsStructure Unit
  have _ : (Language.lhomWithConstants Language.arithmetic Unit).IsExpansionOn ℕ :=
    Language.withConstants_expansion Language.arithmetic Unit
  have hr := congrArg (Term.realize (Empty.elim : Empty → ℕ)) h
  simpa [liftedNumeral_def, LHom.realize_onTerm] using hr

private lemma liftedNumeral_ne_con (n : ℕ) :
    liftedNumeral n ≠ Constants.term (Language.arithmetic.con ()) := by
  intro h
  let inst1 : (Language.constantsOn Unit).Structure ℕ :=
    Language.constantsOn.structure fun _ ↦ n + 1
  have hr :
      @Term.realize (Language.arithmetic[[Unit]]) ℕ
        (@Language.withConstantsStructure Language.arithmetic ℕ inferInstance Unit inst1) Empty
        Empty.elim (liftedNumeral n) =
      @Term.realize (Language.arithmetic[[Unit]]) ℕ
        (@Language.withConstantsStructure Language.arithmetic ℕ inferInstance Unit inst1) Empty
        Empty.elim (Constants.term (Language.arithmetic.con ())) :=
    congrArg _ h
  let _ : (Language.constantsOn Unit).Structure ℕ := inst1
  let _ : (Language.arithmetic[[Unit]]).Structure ℕ :=
    Language.arithmetic.withConstantsStructure Unit
  have _ : (Language.lhomWithConstants Language.arithmetic Unit).IsExpansionOn ℕ :=
    Language.withConstants_expansion Language.arithmetic Unit
  have hl : Term.realize (Empty.elim : Empty → ℕ) (liftedNumeral n) = n := by
    simp [liftedNumeral_def, LHom.realize_onTerm]
  have hc : Term.realize (Empty.elim : Empty → ℕ)
      (Constants.term (Language.arithmetic.con ())) = n + 1 := by
    rw [Term.realize_constants]; rfl
  rw [hl, hc] at hr
  omega

/-- **Kripke–Visser Syntactic Naming Map**: given a target sentence `A` in
`Language.arithmetic[[Unit]]`, assigns the self-referential constant symbol
`Constants.term (Language.arithmetic.con ())` to `A` itself and the standard numeral
`liftedNumeral (encodeSentenceWithConst σ)` to every sentence `σ ≠ A`. -/
@[nolint defsWithUnderscore]
noncomputable def kripkeVisserName (A : (Language.arithmetic[[Unit]]).Sentence)
    (σ : (Language.arithmetic[[Unit]]).Sentence) : (Language.arithmetic[[Unit]]).Term Empty := by
  classical
  exact if σ = A then Constants.term (Language.arithmetic.con ())
    else liftedNumeral (encodeSentenceWithConst σ)

/-- Definitional characterization of `kripkeVisserName`. -/
theorem kripkeVisserName_eq_ite (A σ : (Language.arithmetic[[Unit]]).Sentence) :
    kripkeVisserName A σ =
      @ite _ (σ = A) (Classical.propDecidable _)
        (Constants.term (Language.arithmetic.con ()))
        (liftedNumeral (encodeSentenceWithConst σ)) := by rfl

/-- At the target sentence `A`, `kripkeVisserName A A` is the constant symbol
`Constants.term (Language.arithmetic.con ())`. -/
@[simp, grind =]
theorem kripkeVisserName_self (A : (Language.arithmetic[[Unit]]).Sentence) :
    kripkeVisserName A A = Constants.term (Language.arithmetic.con ()) := by
  rw [kripkeVisserName_eq_ite]; simp

/-- `kripkeVisserName A` is injective on `(Language.arithmetic[[Unit]]).Sentence`. -/
theorem kripkeVisserName_injective (A : (Language.arithmetic[[Unit]]).Sentence) :
    Function.Injective (kripkeVisserName A) := by
  intro σ₁ σ₂ h
  rw [kripkeVisserName_eq_ite, kripkeVisserName_eq_ite] at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact absurd h.symm (liftedNumeral_ne_con _)
  · exact absurd h (liftedNumeral_ne_con _)
  · exact encodeSentenceWithConst_injective (liftedNumeral_injective h)

/-- **Kripke–Visser Direct Self-Reference Construction**: for every unary formula `F` in
`Language.arithmetic[[Unit]]`, there exist a sentence `A`, an injective syntactic naming map
`name : Sentence → Term Empty` (`kripkeVisserName A`), and a constant-symbol interpretation `inst`
on `ℕ` (`c ↦ encodeSentenceWithConst A`) such that:
1. `SaysAboutSelfDirectly name A F` (`A` is literally `F(name A)`),
2. `name` is injective on all sentences of `Language.arithmetic[[Unit]]`, and
3. in the expanded standard structure `(ℕ, inst)`, `(name σ)` evaluates to the exact Gödel code
   `encodeSentenceWithConst σ` for **every** sentence `σ` of `Language.arithmetic[[Unit]]` (in
   particular `(name A)` evaluates to `encodeSentenceWithConst A`). -/
theorem exists_saysAboutSelfDirectly_withConstants
    (F : (Language.arithmetic[[Unit]]).BoundedFormula Empty 1) :
    let L' := Language.arithmetic[[Unit]]
    ∃ (A : L'.Sentence) (name : L'.Sentence → L'.Term Empty)
      (inst : (Language.constantsOn Unit).Structure ℕ),
      let instL' : L'.Structure ℕ :=
        @Language.withConstantsStructure Language.arithmetic ℕ inferInstance Unit inst
      SaysAboutSelfDirectly name A F ∧
      Function.Injective name ∧
      (∀ σ : L'.Sentence,
        @Term.realize L' ℕ instL' Empty Empty.elim (name σ) = encodeSentenceWithConst σ) := by
  intro L'
  let cTerm : L'.Term Empty := Constants.term (Language.arithmetic.con ())
  let A : L'.Sentence := F.substBound ![Term.relabel Empty.elim cTerm]
  let name : L'.Sentence → L'.Term Empty := kripkeVisserName A
  let instC : (Language.constantsOn Unit).Structure ℕ :=
    Language.constantsOn.structure (fun _ : Unit ↦ encodeSentenceWithConst A)
  refine ⟨A, name, instC, ?_, kripkeVisserName_injective A, fun σ ↦ ?_⟩
  · rw [saysAboutSelfDirectly_iff]
    simp [name, A, cTerm]
  · let _ : (Language.constantsOn Unit).Structure ℕ := instC
    let _ : L'.Structure ℕ := Language.arithmetic.withConstantsStructure Unit
    have _ : (Language.lhomWithConstants Language.arithmetic Unit).IsExpansionOn ℕ :=
      Language.withConstants_expansion Language.arithmetic Unit
    dsimp only [name]
    rw [kripkeVisserName_eq_ite]
    split_ifs with hσ
    · subst hσ
      simp only [Term.realize_constants]
      rfl
    · simp [liftedNumeral_def, LHom.realize_onTerm]

/-! ### 3. Gödelian Sentences of Arithmetically Presented Theories -/

/-- A sentence `G` is a *Gödelian sentence* of an arithmetically presented theory `P`
(`IsGodelianSentence P G`) if `P.theory` entails
`G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G))`. -/
@[nolint defsWithUnderscore]
def IsGodelianSentence (P : ArithTheoryPresentation) (G : Language.arithmetic.Sentence) : Prop :=
  P.theory ⊨ᵇ (G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G)))

/-- Definitional equation unfolding `IsGodelianSentence`. -/
theorem isGodelianSentence_def (P : ArithTheoryPresentation) (G : Language.arithmetic.Sentence) :
    IsGodelianSentence P G =
      (P.theory ⊨ᵇ (G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G)))) := by rfl

/-- Unfolding characterization of `IsGodelianSentence P G` as entailment in `P.theory`. -/
@[simp, grind =]
theorem isGodelianSentence_iff {P : ArithTheoryPresentation} {G : Language.arithmetic.Sentence} :
    IsGodelianSentence P G ↔
      (P.theory ⊨ᵇ (G ⇔ ∼(substNumeral P.provSigma1Formula (encodeSentence G)))) := Iff.rfl

/-- Characterization of `IsGodelianSentence P G` via
`SaysAboutSelf P.theory G (∼P.provSigma1Formula)`. -/
theorem isGodelianSentence_iff_saysAboutSelf {P : ArithTheoryPresentation}
    {G : Language.arithmetic.Sentence} :
    IsGodelianSentence P G ↔ SaysAboutSelf P.theory G (∼P.provSigma1Formula) := by
  rw [isGodelianSentence_iff, saysAboutSelf_iff]
  simp only [Theory.models_sentence_iff]
  refine forall_congr' fun M ↦ ?_
  rw [Sentence.realize_iff, Sentence.realize_not, realize_substNumeral_evalNumeral_iff,
    Sentence.realize_iff, realize_substNumeral_evalNumeral_iff, BoundedFormula.realize_not]

/-- Whenever `peanoTheory ⊆ P.theory`, `IsGodelianSentence P G` is equivalent to the `provFormula`
formulation `P.theory ⊨ᵇ (G ⇔ ∼(substNumeral P.provFormula (encodeSentence G)))`. -/
theorem isGodelianSentence_iff_provFormula {P : ArithTheoryPresentation}
    (hsub : peanoTheory ⊆ P.theory) {G : Language.arithmetic.Sentence} :
    IsGodelianSentence P G ↔
      (P.theory ⊨ᵇ (G ⇔ ∼(substNumeral P.provFormula (encodeSentence G)))) := by
  rw [isGodelianSentence_iff]
  constructor
  · intro h
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    have _ : M ⊨ peanoTheory := (M.is_model).mono hsub
    have hm := h.realize_sentence M
    have heq := (P.peanoTheory_models_provSigma1Formula_iff.realize_sentence M)
    rw [ArithTheoryPresentation.realize_all1_M] at heq
    have heqG := (BoundedFormula.realize_iff).mp (heq (evalNumeral M (encodeSentence G)))
    rw [Sentence.realize_iff, Sentence.realize_not, realize_substNumeral_evalNumeral_iff] at hm ⊢
    exact hm.trans (not_congr heqG)
  · intro h
    refine Theory.models_sentence_iff.mpr fun M ↦ ?_
    have _ : M ⊨ peanoTheory := (M.is_model).mono hsub
    have hm := h.realize_sentence M
    have heq := (P.peanoTheory_models_provSigma1Formula_iff.realize_sentence M)
    rw [ArithTheoryPresentation.realize_all1_M] at heq
    have heqG := (BoundedFormula.realize_iff).mp (heq (evalNumeral M (encodeSentence G)))
    rw [Sentence.realize_iff, Sentence.realize_not, realize_substNumeral_evalNumeral_iff] at hm ⊢
    exact hm.trans (not_congr heqG.symm)

/-- Existence of a syntactic `IsArithPi 1` Gödelian sentence for every `P` whose theory extends
`robinsonQ`. -/
theorem exists_godelianSentence_isArithPi_one (P : ArithTheoryPresentation)
    (hsub : robinsonQ ⊆ P.theory) :
    ∃ G : Language.arithmetic.Sentence, G.IsArithPi 1 ∧ IsGodelianSentence P G := by
  obtain ⟨G, hG, hQ⟩ := exists_robinsonQ_diagonal_fixedPoint_isArithPi (n := 1) (by decide)
    P.isArithPi_one_not_provSigma1Formula
  refine ⟨G, hG, isGodelianSentence_iff_saysAboutSelf.mpr ?_⟩
  exact SaysAboutSelf.mono hsub (saysAboutSelf_iff.mpr hQ)

/-! ### 4. Self-Fulfilling and Self-Falsifying Predicates -/

/-- A unary formula `Δ` is *self-fulfilling* with respect to a theory `T` (`IsSelfFulfilling T Δ`)
if every sentence `ψ` saying in `T` about itself that it is `Δ` indeed satisfies `Δ` in `ℕ`. -/
@[nolint defsWithUnderscore]
def IsSelfFulfilling (T : Language.arithmetic.Theory)
    (Δ : Language.arithmetic.BoundedFormula Empty 1) : Prop :=
  ∀ ψ : Language.arithmetic.Sentence,
    SaysAboutSelf T ψ Δ → (ℕ ⊨ substNumeral Δ (encodeSentence ψ))

/-- Definitional equation unfolding `IsSelfFulfilling`. -/
theorem isSelfFulfilling_def (T : Language.arithmetic.Theory)
    (Δ : Language.arithmetic.BoundedFormula Empty 1) :
    IsSelfFulfilling T Δ =
      (∀ ψ : Language.arithmetic.Sentence,
        SaysAboutSelf T ψ Δ → (ℕ ⊨ substNumeral Δ (encodeSentence ψ))) := by rfl

/-- Unfolding characterization of `IsSelfFulfilling`. -/
@[simp, grind =]
theorem isSelfFulfilling_iff {T : Language.arithmetic.Theory}
    {Δ : Language.arithmetic.BoundedFormula Empty 1} :
    IsSelfFulfilling T Δ ↔
      ∀ ψ : Language.arithmetic.Sentence,
        SaysAboutSelf T ψ Δ → (ℕ ⊨ substNumeral Δ (encodeSentence ψ)) := Iff.rfl

/-- A unary formula `Θ` is *self-falsifying* with respect to a theory `T` (`IsSelfFalsifying T Θ`)
if every sentence `ψ` saying in `T` about itself that it is `Θ` indeed fails `Θ` in `ℕ`. -/
@[nolint defsWithUnderscore]
def IsSelfFalsifying (T : Language.arithmetic.Theory)
    (Θ : Language.arithmetic.BoundedFormula Empty 1) : Prop :=
  ∀ ψ : Language.arithmetic.Sentence,
    SaysAboutSelf T ψ Θ → ¬ (ℕ ⊨ substNumeral Θ (encodeSentence ψ))

/-- Definitional equation unfolding `IsSelfFalsifying`. -/
theorem isSelfFalsifying_def (T : Language.arithmetic.Theory)
    (Θ : Language.arithmetic.BoundedFormula Empty 1) :
    IsSelfFalsifying T Θ =
      (∀ ψ : Language.arithmetic.Sentence,
        SaysAboutSelf T ψ Θ → ¬ (ℕ ⊨ substNumeral Θ (encodeSentence ψ))) := by rfl

/-- Unfolding characterization of `IsSelfFalsifying`. -/
@[simp, grind =]
theorem isSelfFalsifying_iff {T : Language.arithmetic.Theory}
    {Θ : Language.arithmetic.BoundedFormula Empty 1} :
    IsSelfFalsifying T Θ ↔
      ∀ ψ : Language.arithmetic.Sentence,
        SaysAboutSelf T ψ Θ → ¬ (ℕ ⊨ substNumeral Θ (encodeSentence ψ)) := Iff.rfl

end Papers.arxiv_2311_06568
