module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadJavad Vaez, Marjan Kaedi, Mahdi
   Kalbasi, "Random generation of group elements using combinatorial group theory and automata
   theory, along with a hardware example", arXiv:2311.16347 (v1),
   https://arxiv.org/abs/2311.16347v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.List.Lex
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.FinCases

/-!
# Combinatorial Group Theory Words, Equivalence Quotients, and Shortlex Canonical Forms

This module formalizes Section 2.1 of `arXiv:2311.16347v1` (citing Magnus, Karrass, and Solitar),
together with the concrete `S_3` word-equivalence example and the two `S_4` presentation examples
from Section 3:

1. **Unreduced words and group evaluation**: words `List (α × Bool)` over generator symbols
   `(a, true)` and formal inverses `(a, false)`, word length `List.length`, formal inverse
   `FreeGroup.invRev`, juxtaposition `List.append`, evaluation `wordEval` (`FreeGroup.Lift.aux`),
   and compatibility with `invRev` and `append`.
2. **Word equivalence and the quotient group**: the relation `WordEquiv` (`W₁ ~ W₂`) equating words
   with the same group evaluation, its quotient `WordQuotient` equipped with the multiplication
   `{W₁} · {W₂} = {W₁ ++ W₂}`, identity `{[]}`, and inverse `{W⁻¹}`, forming a `Group` isomorphic
   to `G` whenever `φ : α → G` generates `G`.
3. **Shortlex order and standard representative systems**: the generator-inverse order `LetterLt`
   (`a₁ < a₁⁻¹ < a₂ < a₂⁻¹ < ...`), the induced shortlex order `ShortlexLt` on words, strict total
   order and well-foundedness (`shortlexLt_wf`), substring congruence, canonical least
   representatives `IsCanonicalWord`, and positive-word embedding `posWord`.
4. **Symmetric-group examples (`S_3` and `S_4`)**: verification that `ab ~ ca` evaluates to
   `(1,3,2)` in `S_3` and that all `24` words in both Section 3 `S_4` presentations yield distinct
   elements of `Equiv.Perm (Fin 4)`.

## Main declarations

* `Papers.arxiv_2311_16347.wordEval`: group evaluation of unreduced words `List (α × Bool)`.
* `Papers.arxiv_2311_16347.WordEquiv`, `Papers.arxiv_2311_16347.WordQuotient`: equivalence of
  words defining the same group element (`\eqref{eq1}`) and the quotient group (`\eqref{eq2}`).
* `Papers.arxiv_2311_16347.wordQuotientMulEquiv`: isomorphism `WordQuotient φ ≃* G` when
  `Set.range φ` generates `G`.
* `Papers.arxiv_2311_16347.LetterLt`, `Papers.arxiv_2311_16347.ShortlexLt`,
  `Papers.arxiv_2311_16347.IsCanonicalWord`, `Papers.arxiv_2311_16347.exists_canonicalWord`:
  shortlex word ordering and canonical representatives (standard representative system).
* `Papers.arxiv_2311_16347.posWord`: embedding of generator words `List α` into signed words.
* `Papers.arxiv_2311_16347.s3WordEquiv_ab_ca`, `Papers.arxiv_2311_16347.s4FirstList_nodup`,
  `Papers.arxiv_2311_16347.s4SecondList_nodup`: concrete `S_3` and `S_4` word presentations.

## Source correspondence

* `main.tex` (`arXiv:2311.16347v1`):
  - Section 2.1 Definition (`lines 521-536`): `wordEval`, `wordEval_nil`, `wordEval_append`,
    `wordEval_invRev`.
  - `\eqref{eq1}` (`lines 539-541`) and `S_3` example (`line 542`): `WordEquiv`, `s3Map`,
    `s3WordEquiv_ab_ca`.
  - `\eqref{eq2}` and Section 2.1 Theorem (`lines 550-559`): `WordQuotient`,
    `instGroupWordQuotient`, `wordQuotientEval`, `wordQuotientMulEquiv`.
  - Section 2.1 word order & standard representative system (`lines 560-573`): `LetterLt`,
    `ShortlexLt`, `shortlexLt_wf`, `IsCanonicalWord`, `exists_canonicalWord`,
    `unique_canonicalWord`, `posWord`.
  - Section 3 Example (`lines 662-708`): `s4Map`, `s4FirstList`, `s4FirstList_nodup`,
    `s4SecondList`, `s4SecondList_nodup`.

## Formalization Notes

None for the definitions and theorems in this module; the paper works 1-indexed on `{1, ..., n}`
while this formalization uses 0-indexed `Fin n`.
-/

public section

namespace Papers.arxiv_2311_16347

section WordEvaluation

variable {α G : Type*} [Group G]

/-- Evaluation of an unreduced word `W : List (α × Bool)` in a group `G` under a generator
assignment `φ : α → G`, where `(a, true)` denotes `a` and `(a, false)` denotes `a⁻¹`. -/
def wordEval (φ : α → G) (W : List (α × Bool)) : G :=
  FreeGroup.Lift.aux φ W

/-- Definitional unfolding of `wordEval`. -/
theorem wordEval_def (φ : α → G) (W : List (α × Bool)) :
    wordEval φ W = FreeGroup.Lift.aux φ W := by rfl

/-- The empty word evaluates to the group identity. -/
@[simp, grind =]
theorem wordEval_nil (φ : α → G) : wordEval φ [] = 1 := by
  simp [wordEval, FreeGroup.Lift.aux]

/-- Evaluation of a positive letter `(a, true)`. -/
@[grind =]
theorem wordEval_singleton_true (φ : α → G) (a : α) : wordEval φ [(a, true)] = φ a := by
  simp [wordEval, FreeGroup.Lift.aux]

/-- Evaluation of a formal inverse letter `(a, false)`. -/
@[grind =]
theorem wordEval_singleton_false (φ : α → G) (a : α) :
    wordEval φ [(a, false)] = (φ a)⁻¹ := by
  simp [wordEval, FreeGroup.Lift.aux]

/-- Evaluation of a single signed symbol `(a, b)`. -/
@[grind =]
theorem wordEval_singleton (φ : α → G) (p : α × Bool) :
    wordEval φ [p] = cond p.2 (φ p.1) (φ p.1)⁻¹ := by
  simp [wordEval, FreeGroup.Lift.aux]

/-- Cons equation for `wordEval`. -/
@[simp, grind =]
theorem wordEval_cons (φ : α → G) (p : α × Bool) (W : List (α × Bool)) :
    wordEval φ (p :: W) = cond p.2 (φ p.1) (φ p.1)⁻¹ * wordEval φ W := by
  simp [wordEval, FreeGroup.Lift.aux]

/-- Juxtaposed products evaluate to the group product of evaluations. -/
@[simp, grind =]
theorem wordEval_append (φ : α → G) (U V : List (α × Bool)) :
    wordEval φ (U ++ V) = wordEval φ U * wordEval φ V := by
  simp [wordEval, FreeGroup.Lift.aux]

/-- Evaluating the formal inverse `FreeGroup.invRev W` yields `(wordEval φ W)⁻¹`. -/
@[simp, grind =]
theorem wordEval_invRev (φ : α → G) (W : List (α × Bool)) :
    wordEval φ (FreeGroup.invRev W) = (wordEval φ W)⁻¹ := by
  induction W with
  | nil => simp
  | cons p W ih =>
    rw [FreeGroup.invRev_cons, wordEval_append, ih, wordEval_cons, mul_inv_rev]
    cases hp : p.2 <;> simp [FreeGroup.invRev, hp]

/-- Embed a generator word `w : List α` as a positive signed word in `List (α × Bool)`. -/
def posWord {α : Type*} (w : List α) : List (α × Bool) :=
  w.map fun a ↦ (a, true)

/-- Definitional unfolding of `posWord`. -/
theorem posWord_def {α : Type*} (w : List α) :
    posWord w = w.map fun a ↦ (a, true) := by rfl

@[simp, grind =]
theorem posWord_nil {α : Type*} : posWord ([] : List α) = [] := by rfl

@[simp, grind =]
theorem posWord_cons {α : Type*} (a : α) (w : List α) :
    posWord (a :: w) = (a, true) :: posWord w := by rfl

@[simp, grind =]
theorem posWord_append {α : Type*} (u v : List α) :
    posWord (u ++ v) = posWord u ++ posWord v := by
  simp [posWord]

@[simp, grind =]
theorem posWord_length {α : Type*} (w : List α) : (posWord w).length = w.length := by
  simp [posWord]

/-- Evaluating a positive word `posWord w` computes the list product `(w.map φ).prod`. -/
@[simp, grind =]
theorem wordEval_posWord (φ : α → G) (w : List α) :
    wordEval φ (posWord w) = (w.map φ).prod := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

/-- `posWord` is injective. -/
theorem posWord_injective {α : Type*} : Function.Injective (posWord (α := α)) := by
  intro u v huv
  exact List.map_injective_iff.mpr (fun _ _ hab ↦ (Prod.ext_iff.mp hab).1) huv

end WordEvaluation

section WordEquivalence

variable {α G : Type*} [Group G] (φ : α → G)

/-- Word equivalence `W₁ ~ W₂`: two signed words are equivalent iff they evaluate to the same
element of `G` under `φ`. -/
def WordEquiv (W₁ W₂ : List (α × Bool)) : Prop :=
  wordEval φ W₁ = wordEval φ W₂

/-- Definitional unfolding of `WordEquiv`. -/
theorem wordEquiv_def (W₁ W₂ : List (α × Bool)) :
    WordEquiv φ W₁ W₂ = (wordEval φ W₁ = wordEval φ W₂) := by rfl

/-- Characterization of `WordEquiv`. -/
@[simp, grind =]
theorem wordEquiv_iff {W₁ W₂ : List (α × Bool)} :
    WordEquiv φ W₁ W₂ ↔ wordEval φ W₁ = wordEval φ W₂ := by rfl

/-- The setoid on words `List (α × Bool)` induced by `WordEquiv`. -/
@[expose] def wordEquivSetoid : Setoid (List (α × Bool)) :=
  Setoid.ker (wordEval φ)

/-- The quotient `WordQuotient φ` of equivalence classes `{W}` modulo `WordEquiv φ`. -/
@[expose] def WordQuotient : Type _ :=
  Quotient (wordEquivSetoid φ)

/-- Canonical projection sending a word `W` to its equivalence class `{W}`. -/
@[expose] def wordQuotientMk (W : List (α × Bool)) : WordQuotient φ :=
  Quotient.mk (wordEquivSetoid φ) W

@[simp, grind =]
theorem wordQuotientMk_eq_iff {W₁ W₂ : List (α × Bool)} :
    wordQuotientMk φ W₁ = wordQuotientMk φ W₂ ↔ wordEval φ W₁ = wordEval φ W₂ :=
  Quotient.eq

/-- Quotient group structure on `WordQuotient φ` under `{W₁} · {W₂} = {W₁ ++ W₂}`, identity
`{[]}`, and formal inverse `{FreeGroup.invRev W}`. -/
instance instGroupWordQuotient : Group (WordQuotient φ) where
  mul := Quotient.lift₂ (fun W₁ W₂ ↦ wordQuotientMk φ (W₁ ++ W₂)) fun _ _ _ _ h₁ h₂ ↦ by
    have h1 : wordEval φ _ = wordEval φ _ := h₁
    have h2 : wordEval φ _ = wordEval φ _ := h₂
    exact Quotient.sound (show wordEval φ (_ ++ _) = wordEval φ (_ ++ _) by simp [h1, h2])
  one := wordQuotientMk φ []
  inv := Quotient.lift (fun W ↦ wordQuotientMk φ (FreeGroup.invRev W)) fun _ _ h ↦ by
    have heq : wordEval φ _ = wordEval φ _ := h
    exact Quotient.sound (show wordEval φ (FreeGroup.invRev _) = wordEval φ (FreeGroup.invRev _) by
      simp [heq])
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦
    Quotient.sound (show wordEval φ ((_ ++ _) ++ _) = wordEval φ (_ ++ (_ ++ _)) by simp)
  one_mul a := Quotient.inductionOn a fun _ ↦
    Quotient.sound (show wordEval φ ([] ++ _) = wordEval φ _ by simp)
  mul_one a := Quotient.inductionOn a fun _ ↦
    Quotient.sound (show wordEval φ (_ ++ []) = wordEval φ _ by simp)
  inv_mul_cancel a := Quotient.inductionOn a fun _ ↦
    Quotient.sound (show wordEval φ (FreeGroup.invRev _ ++ _) = wordEval φ [] by simp)

@[simp, grind =]
theorem wordQuotientMk_mul (W₁ W₂ : List (α × Bool)) :
    wordQuotientMk φ W₁ * wordQuotientMk φ W₂ = wordQuotientMk φ (W₁ ++ W₂) := by rfl

@[simp, grind =]
theorem wordQuotientMk_one : wordQuotientMk φ [] = 1 := by rfl

@[simp, grind =]
theorem wordQuotientMk_inv (W : List (α × Bool)) :
    (wordQuotientMk φ W)⁻¹ = wordQuotientMk φ (FreeGroup.invRev W) := by rfl

/-- Canonical group homomorphism `WordQuotient φ →* G` induced by `wordEval φ`. -/
def wordQuotientEval : WordQuotient φ →* G where
  toFun := Quotient.lift (wordEval φ) fun _ _ h ↦ h
  map_one' := wordEval_nil φ
  map_mul' a b := Quotient.inductionOn₂ a b fun W₁ W₂ ↦ wordEval_append φ W₁ W₂

@[simp, grind =]
theorem wordQuotientEval_mk (W : List (α × Bool)) :
    wordQuotientEval φ (wordQuotientMk φ W) = wordEval φ W := by rfl

/-- `wordQuotientEval φ` is always injective. -/
theorem wordQuotientEval_injective : Function.Injective (wordQuotientEval φ) := by
  intro a b h
  induction a using Quotient.inductionOn with | _ W₁ =>
  induction b using Quotient.inductionOn with | _ W₂ =>
  exact Quotient.sound h

/-- When `Set.range φ` generates `G`, `wordQuotientEval φ` is surjective. -/
theorem wordQuotientEval_surjective (hgen : Subgroup.closure (Set.range φ) = ⊤) :
    Function.Surjective (wordQuotientEval φ) := by
  intro g
  have hg : g ∈ Subgroup.closure (Set.range φ) := hgen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨wordQuotientMk φ [(a, true)], by simp⟩
  | one => exact ⟨1, map_one _⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨qx, rfl⟩ := ihx
    obtain ⟨qy, rfl⟩ := ihy
    exact ⟨qx * qy, map_mul _ _ _⟩
  | inv x _ ihx =>
    obtain ⟨qx, rfl⟩ := ihx
    exact ⟨qx⁻¹, map_inv _ _⟩

/-- When `Set.range φ` generates `G`, `WordQuotient φ` is isomorphic to `G`. -/
noncomputable def wordQuotientMulEquiv (hgen : Subgroup.closure (Set.range φ) = ⊤) :
    WordQuotient φ ≃* G :=
  MulEquiv.ofBijective (wordQuotientEval φ)
    ⟨wordQuotientEval_injective φ, wordQuotientEval_surjective φ hgen⟩

end WordEquivalence

section ShortlexOrder

variable {α : Type*} [LinearOrder α]

/-- Signed generator order `a₁ < a₁⁻¹ < a₂ < a₂⁻¹ < ...` on `α × Bool`. -/
def LetterLt (x y : α × Bool) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 = true ∧ y.2 = false)

/-- Definitional unfolding of `LetterLt`. -/
theorem letterLt_def (x y : α × Bool) :
    LetterLt x y = (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 = true ∧ y.2 = false)) := by rfl

/-- Characterization of `LetterLt`. -/
@[simp, grind =]
theorem letterLt_iff {x y : α × Bool} :
    LetterLt x y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 = true ∧ y.2 = false) := by rfl

/-- `LetterLt` on positive letters `(a, true)` and `(b, true)` reduces to `a < b`. -/
@[grind =]
theorem letterLt_true_iff (a b : α) : LetterLt (a, true) (b, true) ↔ a < b := by
  simp [letterLt_iff]

/-- Decidability of `LetterLt`. -/
instance instDecidableRelLetterLt : DecidableRel (LetterLt (α := α)) := fun x y ↦
  inferInstanceAs (Decidable (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 = true ∧ y.2 = false)))

/-- `LetterLt` is irreflexive. -/
instance instIsIrreflLetterLt : Std.Irrefl (LetterLt (α := α)) where
  irrefl x h := by
    rcases h with hlt | ⟨_, ht, hf⟩
    · exact lt_irrefl _ hlt
    · simp [ht] at hf

/-- `LetterLt` is asymmetric. -/
instance instIsAsymmLetterLt : Std.Asymm (LetterLt (α := α)) where
  asymm x y hxy hyx := by
    rcases hxy with h1 | ⟨e1, ht1, _⟩ <;> rcases hyx with h2 | ⟨e2, ht2, hf2⟩
    · exact lt_asymm h1 h2
    · exact ne_of_lt h1 e2.symm
    · exact ne_of_lt h2 e1.symm
    · simp [ht1] at hf2

/-- `LetterLt` is transitive. -/
instance instIsTransLetterLt : IsTrans (α × Bool) (LetterLt (α := α)) where
  trans x y z hxy hyz := by
    rcases hxy with h1 | ⟨e1, ht1, hf1⟩ <;> rcases hyz with h2 | ⟨e2, ht2, hf2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · simp [hf1] at ht2

/-- `LetterLt` is trichotomous. -/
instance instTrichotomousLetterLt : Std.Trichotomous (LetterLt (α := α)) where
  trichotomous x y hxy hyx := by
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact False.elim (hxy (Or.inl h))
    · cases hx : x.2 <;> cases hy : y.2
      · exact Prod.ext h (hx.trans hy.symm)
      · exact False.elim (hyx (Or.inr ⟨h.symm, hy, hx⟩))
      · exact False.elim (hxy (Or.inr ⟨h, hx, hy⟩))
      · exact Prod.ext h (hx.trans hy.symm)
    · exact False.elim (hyx (Or.inl h))

/-- Shortlex order `<_w` on unreduced words `List (α × Bool)`: shorter words come first, and
equal-length words are ordered lexicographically by `LetterLt`. -/
def ShortlexLt (W₁ W₂ : List (α × Bool)) : Prop :=
  W₁.length < W₂.length ∨ (W₁.length = W₂.length ∧ List.Lex LetterLt W₁ W₂)

/-- Definitional unfolding of `ShortlexLt`. -/
theorem shortlexLt_def (W₁ W₂ : List (α × Bool)) :
    ShortlexLt W₁ W₂ =
      (W₁.length < W₂.length ∨ (W₁.length = W₂.length ∧ List.Lex LetterLt W₁ W₂)) := by rfl

/-- Characterization of `ShortlexLt`. -/
@[simp, grind =]
theorem shortlexLt_iff {W₁ W₂ : List (α × Bool)} :
    ShortlexLt W₁ W₂ ↔
      W₁.length < W₂.length ∨ (W₁.length = W₂.length ∧ List.Lex LetterLt W₁ W₂) := by rfl

/-- `ShortlexLt` on positive words reduces to length-then-lex order on `List α`. -/
theorem shortlexLt_posWord_iff {u v : List α} :
    ShortlexLt (posWord u) (posWord v) ↔
      u.length < v.length ∨ (u.length = v.length ∧ List.Lex (· < ·) u v) := by
  simp only [shortlexLt_iff, posWord_length]
  suffices h : List.Lex LetterLt (posWord u) (posWord v) ↔ List.Lex (· < ·) u v by rw [h]
  induction u generalizing v with
  | nil =>
    cases v <;> simp [posWord]
  | cons a u ih =>
    cases v with
    | nil => simp [posWord]
    | cons b v =>
      simp only [posWord_cons]
      constructor
      · intro h
        cases h with
        | rel hrel => exact List.Lex.rel ((letterLt_true_iff a b).mp hrel)
        | cons hrest => exact List.Lex.cons ((ih (v := v)).mp hrest)
      · intro h
        cases h with
        | rel hrel => exact List.Lex.rel ((letterLt_true_iff a b).mpr hrel)
        | cons hrest => exact List.Lex.cons ((ih (v := v)).mpr hrest)

/-- Decidability of `ShortlexLt`. -/
instance instDecidableRelShortlexLt : DecidableRel (ShortlexLt (α := α)) := fun W₁ W₂ ↦
  inferInstanceAs (Decidable
    (W₁.length < W₂.length ∨ (W₁.length = W₂.length ∧ List.Lex LetterLt W₁ W₂)))

/-- `ShortlexLt` is irreflexive. -/
theorem shortlexLt_irrefl (W : List (α × Bool)) : ¬ ShortlexLt W W := by
  rintro (hlt | ⟨_, hlex⟩)
  · exact lt_irrefl _ hlt
  · exact Std.Asymm.asymm (r := List.Lex LetterLt) W W hlex hlex

/-- `ShortlexLt` is asymmetric. -/
theorem shortlexLt_asymm {W₁ W₂ : List (α × Bool)} (h₁ : ShortlexLt W₁ W₂) :
    ¬ ShortlexLt W₂ W₁ := by
  intro h₂
  rcases h₁ with hlen₁ | ⟨eq₁, lex₁⟩ <;> rcases h₂ with hlen₂ | ⟨_, lex₂⟩
  · exact lt_asymm hlen₁ hlen₂
  · omega
  · omega
  · exact Std.Asymm.asymm (r := List.Lex LetterLt) W₁ W₂ lex₁ lex₂

private lemma listLex_trans {β : Type*} {r : β → β → Prop} [IsTrans β r] :
    ∀ {W₁ W₂ W₃ : List β}, List.Lex r W₁ W₂ → List.Lex r W₂ W₃ → List.Lex r W₁ W₃
  | [], _ :: _, _ :: _, _, _ => List.Lex.nil
  | _ :: _, _ :: _, _ :: _, List.Lex.rel h₁₂, List.Lex.rel h₂₃ =>
    List.Lex.rel (IsTrans.trans _ _ _ h₁₂ h₂₃)
  | _ :: _, _ :: _, _ :: _, List.Lex.rel h₁₂, List.Lex.cons _ => List.Lex.rel h₁₂
  | _ :: _, _ :: _, _ :: _, List.Lex.cons _, List.Lex.rel h₂₃ => List.Lex.rel h₂₃
  | _ :: _, _ :: _, _ :: _, List.Lex.cons h₁₂, List.Lex.cons h₂₃ =>
    List.Lex.cons (listLex_trans h₁₂ h₂₃)

/-- `ShortlexLt` is transitive. -/
theorem shortlexLt_trans {W₁ W₂ W₃ : List (α × Bool)}
    (h₁₂ : ShortlexLt W₁ W₂) (h₂₃ : ShortlexLt W₂ W₃) : ShortlexLt W₁ W₃ := by
  rcases h₁₂ with hlen₁₂ | ⟨eq₁₂, lex₁₂⟩ <;> rcases h₂₃ with hlen₂₃ | ⟨eq₂₃, lex₂₃⟩
  · exact Or.inl (lt_trans hlen₁₂ hlen₂₃)
  · exact Or.inl (eq₂₃ ▸ hlen₁₂)
  · exact Or.inl (eq₁₂.symm ▸ hlen₂₃)
  · exact Or.inr ⟨eq₁₂.trans eq₂₃, listLex_trans lex₁₂ lex₂₃⟩

/-- `ShortlexLt` is trichotomous. -/
theorem shortlexLt_trichotomous (W₁ W₂ : List (α × Bool)) :
    ShortlexLt W₁ W₂ ∨ W₁ = W₂ ∨ ShortlexLt W₂ W₁ := by
  rcases lt_trichotomy W₁.length W₂.length with hlen | hlen | hlen
  · exact Or.inl (Or.inl hlen)
  · by_cases h12 : List.Lex LetterLt W₁ W₂
    · exact Or.inl (Or.inr ⟨hlen, h12⟩)
    · by_cases h21 : List.Lex LetterLt W₂ W₁
      · exact Or.inr (Or.inr (Or.inr ⟨hlen.symm, h21⟩))
      · exact Or.inr (Or.inl (Std.Trichotomous.trichotomous (r := List.Lex LetterLt) W₁ W₂ h12 h21))
  · exact Or.inr (Or.inr (Or.inl hlen))

private lemma lex_append_right_of_length_eq {β : Type*} {r : β → β → Prop}
    {V W : List β} (hlen : V.length = W.length) (hlex : List.Lex r V W) (B : List β) :
    List.Lex r (V ++ B) (W ++ B) := by
  induction V generalizing W with
  | nil =>
    cases W with
    | nil => cases hlex
    | cons _ _ => simp at hlen
  | cons a V ih =>
    cases W with
    | nil => simp at hlen
    | cons b W =>
      cases hlex with
      | rel hrel => exact List.Lex.rel hrel
      | cons hrest => exact List.Lex.cons (ih (Nat.succ.inj hlen) hrest)

/-- Two-sided concatenation preserves `ShortlexLt`: if `V <_w W`, then `A V B <_w A W B`. -/
theorem shortlexLt_append_congr (A : List (α × Bool)) {V W : List (α × Bool)} (B : List (α × Bool))
    (h : ShortlexLt V W) : ShortlexLt (A ++ V ++ B) (A ++ W ++ B) := by
  rcases h with hlen | ⟨heq, hlex⟩
  · left
    simp only [List.length_append]
    omega
  · right
    refine ⟨by simp only [List.length_append, heq], ?_⟩
    rw [List.append_assoc A V B, List.append_assoc A W B]
    exact List.Lex.append_left LetterLt (lex_append_right_of_length_eq heq hlex B) A

/-- Well-foundedness of `LetterLt` when `[WellFoundedLT α]`. -/
theorem letterLt_wf [WellFoundedLT α] : WellFounded (LetterLt (α := α)) := by
  let f : α × Bool → α ×ₗ Bool := fun p ↦ toLex (p.1, !p.2)
  have hsub : Subrelation (LetterLt (α := α)) (InvImage (· < ·) f) := by
    intro x y h
    rcases h with hlt | ⟨heq, ht, hf⟩
    · exact Prod.Lex.left _ _ hlt
    · rw [InvImage, Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨heq, ?_⟩
      change (!x.2) < (!y.2)
      rw [ht, hf]
      decide
  exact hsub.wf (InvImage.wf f wellFounded_lt)

private lemma acc_lex_of_length_eq {β : Type*} {r : β → β → Prop} (hwf : WellFounded r) :
    ∀ (n : ℕ) (W : List β), W.length = n → Acc (fun U V ↦ U.length = n ∧ List.Lex r U V) W
  | 0, W, hW => by
    have hnil : W = [] := List.length_eq_zero_iff.mp hW
    subst hnil
    refine ⟨[], fun U hU ↦ ?_⟩
    have hUnil : U = [] := List.length_eq_zero_iff.mp hU.1
    subst hUnil
    cases hU.2
  | n + 1, W, hW => by
    cases W with
    | nil => simp at hW
    | cons a W =>
      have hWlen : W.length = n := Nat.succ.inj hW
      have ihHead : ∀ a₀ : β,
          (∀ W₀ : List β, W₀.length = n → Acc (fun U V ↦ U.length = n ∧ List.Lex r U V) W₀) →
          ∀ W₀ : List β, W₀.length = n →
            Acc (fun U V ↦ U.length = n + 1 ∧ List.Lex r U V) (a₀ :: W₀) := by
        intro a₀ ihTail
        induction a₀ using hwf.induction with
        | h a₀ iha =>
          intro W₀ hW₀
          have haccW₀ : Acc (fun U V ↦ U.length = n ∧ List.Lex r U V) W₀ := ihTail W₀ hW₀
          induction haccW₀ with
          | intro W₀ _ ihW₀ =>
            refine ⟨a₀ :: W₀, fun U ⟨hUlen, hUlex⟩ ↦ ?_⟩
            cases U with
            | nil => simp at hUlen
            | cons b U =>
              have hUlen' : U.length = n := Nat.succ.inj hUlen
              cases hUlex with
              | rel hba => exact iha b hba U hUlen'
              | cons hUW => exact ihW₀ U ⟨hUlen', hUW⟩ hUlen'
      exact ihHead a (acc_lex_of_length_eq hwf n) W hWlen

/-- Under `[WellFoundedLT α]`, the shortlex order `ShortlexLt` on `List (α × Bool)` is
well-founded. -/
theorem shortlexLt_wf [WellFoundedLT α] : WellFounded (ShortlexLt (α := α)) := by
  refine ⟨fun W ↦ ?_⟩
  have hacc : ∀ (n : ℕ) (W : List (α × Bool)), W.length = n → Acc (ShortlexLt (α := α)) W := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have hfix := acc_lex_of_length_eq (letterLt_wf (α := α)) n
      intro W hW
      have haccW := hfix W hW
      induction haccW with
      | intro W _ ihW =>
        refine ⟨W, fun V hVW ↦ ?_⟩
        rcases hVW with hlt | ⟨heq, hlex⟩
        · exact ihn V.length (hW ▸ hlt) V rfl
        · exact ihW V ⟨hW ▸ heq, hlex⟩ (hW ▸ heq)
  exact hacc W.length W rfl

end ShortlexOrder

section CanonicalForms

variable {α G : Type*} [Group G] [LinearOrder α]

/-- A word `W : List (α × Bool)` is a canonical form (in the standard representative system) for
`φ : α → G` if no word equivalent to `W` under `φ` is strictly smaller in `ShortlexLt`. -/
def IsCanonicalWord (φ : α → G) (W : List (α × Bool)) : Prop :=
  ∀ V : List (α × Bool), WordEquiv φ W V → ¬ ShortlexLt V W

/-- Definitional unfolding of `IsCanonicalWord`. -/
theorem isCanonicalWord_def (φ : α → G) (W : List (α × Bool)) :
    IsCanonicalWord φ W = ∀ V : List (α × Bool), WordEquiv φ W V → ¬ ShortlexLt V W := by rfl

/-- Equivalent characterization: `W` is canonical iff `W <_w V` for every distinct equivalent
word `V`. -/
theorem isCanonicalWord_iff_lt (φ : α → G) (W : List (α × Bool)) :
    IsCanonicalWord φ W ↔ ∀ V : List (α × Bool), WordEquiv φ W V → V ≠ W → ShortlexLt W V := by
  refine ⟨fun h V hWV hne ↦ ?_, fun h V hWV hVW ↦ ?_⟩
  · rcases shortlexLt_trichotomous V W with hlt | rfl | hgt
    · exact False.elim (h V hWV hlt)
    · exact False.elim (hne rfl)
    · exact hgt
  · have hne : V ≠ W := fun heq ↦ shortlexLt_irrefl W (heq ▸ hVW)
    exact shortlexLt_asymm hVW (h V hWV hne)

/-- Uniqueness of canonical representatives in each `WordEquiv` class. -/
theorem unique_canonicalWord {φ : α → G} {W₁ W₂ : List (α × Bool)}
    (h₁ : IsCanonicalWord φ W₁) (h₂ : IsCanonicalWord φ W₂)
    (heq : WordEquiv φ W₁ W₂) : W₁ = W₂ := by
  rcases shortlexLt_trichotomous W₁ W₂ with hlt | rfl | hgt
  · exact False.elim (h₂ W₁ heq.symm hlt)
  · rfl
  · exact False.elim (h₁ W₂ heq hgt)

/-- Existence of a canonical representative in each `WordEquiv` class when `[WellFoundedLT α]`. -/
theorem exists_canonicalWord [WellFoundedLT α] (φ : α → G) (U : List (α × Bool)) :
    ∃ W : List (α × Bool), WordEquiv φ U W ∧ IsCanonicalWord φ W := by
  let S : Set (List (α × Bool)) := {V | WordEquiv φ U V}
  have hne : S.Nonempty := ⟨U, rfl⟩
  let W := (shortlexLt_wf (α := α)).min S hne
  have hmem : W ∈ S := (shortlexLt_wf (α := α)).min_mem S hne
  refine ⟨W, hmem, fun V hWV hlt ↦ ?_⟩
  have hVS : V ∈ S := Eq.trans hmem hWV
  exact (shortlexLt_wf (α := α)).not_lt_min S hVS hlt

end CanonicalForms

section SymmetricGroupExamples

/-- 0-indexed transposition pairs `(i, j)` with `i < j` in `Fin n`. -/
abbrev TranspIndex (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Mapping a transposition index `⟨(i, j), _⟩` to `Equiv.swap i j : Equiv.Perm (Fin n)`. -/
def transpToPerm {n : ℕ} (p : TranspIndex n) : Equiv.Perm (Fin n) :=
  Equiv.swap p.1.1 p.1.2

@[simp, grind =]
theorem transpToPerm_apply {n : ℕ} (p : TranspIndex n) :
    transpToPerm p = Equiv.swap p.1.1 p.1.2 := by rfl

/-- The `S_3` generator assignment `a ↦ (0,1)`, `b ↦ (0,2)`, `c ↦ (1,2)` (0-indexed). -/
def s3Map : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 0 2
  | 2 => Equiv.swap 1 2

/-- In `S_3`, `ab ~ ca` and both define the 3-cycle `(0,2,1)` (1-indexed `(1,3,2)`). -/
theorem s3WordEquiv_ab_ca :
    WordEquiv s3Map [(0, true), (1, true)] [(2, true), (0, true)] ∧
      wordEval s3Map [(0, true), (1, true)] = c[0, 2, 1] := by
  rw [wordEquiv_iff]
  decide

/-- The `S_4` generator assignment `a ↦ (0,1)`, `b ↦ (0,2)`, `c ↦ (1,2)`, `d ↦ (0,3)`,
`e ↦ (1,3)`, `f ↦ (2,3)` (0-indexed). -/
def s4Map : Fin 6 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 0 2
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 0 3
  | 4 => Equiv.swap 1 3
  | 5 => Equiv.swap 2 3

/-- The 24 words of the first `S_4` transposition presentation (encoding `a..f` as `0..5`). -/
def s4FirstList : List (List (Fin 6)) :=
  [ [], [0], [1], [2], [3], [4], [5],
    [1, 0], [0, 1], [3, 0], [0, 3], [3, 1], [1, 3], [4, 2], [2, 4],
    [0, 5], [1, 4], [3, 2],
    [3, 1, 0], [1, 3, 0], [3, 0, 1], [0, 3, 1], [1, 0, 3], [0, 1, 3] ]

/-- The 24 words of the standard representative system for `S_4` (encoding `a..f` as `0..5`). -/
def s4SecondList : List (List (Fin 6)) :=
  [ [], [0], [1], [2], [3], [4], [5],
    [0, 2], [0, 1], [0, 4], [0, 3], [1, 5], [1, 3], [2, 5], [2, 4],
    [0, 5], [1, 4], [2, 3],
    [0, 2, 5], [0, 2, 4], [0, 1, 4], [0, 1, 5], [0, 2, 3], [0, 1, 3] ]

/-- The 24 permutations of `S_4` ordered as in the explicit cycle enumerations. -/
def s4ExpectedPerms : List (Equiv.Perm (Fin 4)) :=
  [ 1, c[0, 1], c[0, 2], c[1, 2], c[0, 3], c[1, 3], c[2, 3],
    c[0, 1, 2], c[0, 2, 1], c[0, 1, 3], c[0, 3, 1], c[0, 2, 3], c[0, 3, 2], c[1, 2, 3], c[1, 3, 2],
    c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2],
    c[0, 1, 2, 3], c[0, 1, 3, 2], c[0, 2, 1, 3], c[0, 2, 3, 1], c[0, 3, 1, 2], c[0, 3, 2, 1] ]

/-- Both `S_4` word lists have length `24` and evaluate to `24` pairwise distinct permutations in
`Equiv.Perm (Fin 4)`, hence enumerate all of `S_4`. -/
theorem s4FirstList_nodup :
    s4FirstList.length = 24 ∧
      (s4FirstList.map fun w ↦ wordEval s4Map (posWord w)).Nodup := by
  decide

/-- The 24 standard representatives of `S_4` evaluate to all 24 permutations without repetition. -/
theorem s4SecondList_nodup :
    s4SecondList.length = 24 ∧
      (s4SecondList.map fun w ↦ wordEval s4Map (posWord w)).Nodup := by
  decide

/-- Elementwise verification that both `S_4` word lists evaluate to the 24 explicit cycles. -/
theorem s4Lists_eval_eq_expected :
    s4FirstList.map (fun w ↦ wordEval s4Map (posWord w)) = s4ExpectedPerms ∧
      s4SecondList.map (fun w ↦ wordEval s4Map (posWord w)) = s4ExpectedPerms := by
  decide

end SymmetricGroupExamples

end Papers.arxiv_2311_16347
