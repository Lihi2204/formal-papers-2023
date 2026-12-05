module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ian Shillito, Iris van der Giessen,
Rajeev Goré, Rosalie Iemhoff, "A new calculus for intuitionistic Strong Löb logic:
strong termination and cut-elimination, formalised", arXiv:2309.00486 (v1),
https://arxiv.org/abs/2309.00486v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.List.Shortlex
public import Papers.arxiv_2309_00486.SyntaxSemantics

/-!
# Strong Termination of Backward Proof Search in $\mathsf{G4iSLt}$

This module formalizes Section 4 of Shillito, van der Giessen, Goré, and Iemhoff,
*A new calculus for intuitionistic Strong Löb logic: strong termination and cut-elimination,
formalised* (`arXiv:2309.00486v1`), proved under standard Lean axioms:

1. **Shortlex: a well-founded order on `List ℕ` (Section 4.1)**:
   The fixed-length lexicographic order $<_{\mathrm{lex}}^n$ (`ISLFormula.LexOrderN`) on lists of
   natural numbers of length $n$ (Definition 7), its inductive structural characterization
   `ISLFormula.LexSameLength` and equivalence with `List.Lex (· < ·)` on equal-length lists
   (`ISLFormula.lexOrderN_iff_length_and_lex`), well-foundedness of $<_{\mathrm{lex}}^n$
   (`ISLFormula.wellFounded_lexOrderN`), and the shortlex (length-lexicographic) order
   $<_{\mathrm{slex}}$ (`ISLFormula.Shortlex`, Definition 8) together with its equivalence to
   `List.Shortlex (· < ·)` (`ISLFormula.shortlex_iff_listShortlex`), irreflexivity, asymmetry,
   transitivity, and well-foundedness (`ISLFormula.wellFounded_shortlex`).
2. **A `(List ℕ)`-measure $\Theta$ on sequents (Section 4.2)**:
   The maximum Dyckhoff weight `ISLFormula.maxWeight`, weight-occurrence counter
   `ISLFormula.countWeight`, weight histogram `ISLFormula.weightHistogram`, the naive failed
   measure $\Theta_{\mathrm{fail}}(\Gamma \Rightarrow \chi)$ (`ISLFormula.thetaFailMeasure`) that
   increases upwards across $(\mathrm{SLtR})$ on $\Rightarrow \Box p$
   (`ISLFormula.shortlex_thetaFailMeasure_counterexample`), the paper's unboxed-antecedent measure
   $\Theta(\Gamma \Rightarrow \chi)$ (`ISLFormula.thetaMeasure`), the concrete worked examples
   from Section 4.2 (`ISLFormula.shortlex_thetaMeasure_sltR_example`,
   `ISLFormula.thetaMeasure_paper_example`), and permutation invariance
   (`ISLFormula.weightHistogram_eq_of_perm`, `ISLFormula.thetaMeasure_eq_of_perm`).
3. **Upward decrease of $\Theta$ through every rule of $\mathsf{G4iSLt}$ (Section 4.3, Lemma 3)**:
   General histogram shortlex decrease lemmas when a formula is deleted or replaced by formulas of
   strictly smaller Dyckhoff weight, all sixteen premise-to-conclusion shortlex decrease theorems
   for the rules of $\mathsf{G4iSLt}$, the backward proof-search step relation
   `ISLFormula.G4iSLtSearchStep`, Lemma 3 (`ISLFormula.G4iSLtSearchStep.thetaMeasure_shortlex`),
   and strong termination of naive backward proof search in $\mathsf{G4iSLt}$
   (`ISLFormula.wellFounded_g4iSLtSearchStep`).

## Main declarations

* `ISLFormula.LexOrderN`, `ISLFormula.LexSameLength`, `ISLFormula.lexOrderN_iff_length_and_lex`,
  `ISLFormula.wellFounded_lexOrderN`: Definition 7 ($<_{\mathrm{lex}}^n$ on `List ℕ`) and its
  order-theoretic properties and well-foundedness.
* `ISLFormula.Shortlex`, `ISLFormula.shortlex_iff_length_lt_or_lex`,
  `ISLFormula.shortlex_iff_listShortlex`, `ISLFormula.Shortlex.trans`,
  `ISLFormula.Shortlex.irrefl`, `ISLFormula.Shortlex.asymm`, `ISLFormula.wellFounded_shortlex`:
  Definition 8 (shortlex order $<_{\mathrm{slex}}$ on `List ℕ`) and its strict order properties
  and well-foundedness.
* `ISLFormula.maxWeight`, `ISLFormula.countWeight`, `ISLFormula.weightHistogramAux`,
  `ISLFormula.weightHistogram`: Dyckhoff weight histogram construction for formula lists.
* `ISLFormula.thetaFailMeasure`, `ISLFormula.thetaMeasure`: the naive measure
  $\Theta_{\mathrm{fail}}$ and the antecedent-unboxed termination measure $\Theta$ on sequents.
* `ISLFormula.shortlex_thetaFailMeasure_counterexample`,
  `ISLFormula.shortlex_thetaMeasure_sltR_example`,
  `ISLFormula.thetaMeasure_paper_example`: worked examples from Section 4.2.
* `ISLFormula.weightHistogram_eq_of_perm`, `ISLFormula.thetaMeasure_eq_of_perm`: permutation
  invariance of the weight histogram and $\Theta$.
* `ISLFormula.thetaMeasure_shortlex_andL` .. `ISLFormula.thetaMeasure_shortlex_impImpL_right`:
  upward `<_slex`-decrease of $\Theta$ across every rule of $\mathsf{G4iSLt}$.
* `ISLFormula.G4iSLtSearchStep`, `ISLFormula.G4iSLtSearchStep.thetaMeasure_shortlex`,
  `ISLFormula.wellFounded_g4iSLtSearchStep`: Lemma 3 and strong termination of backward proof
  search in $\mathsf{G4iSLt}$.

## Source correspondence

* Section 4.1, Definition 7 (lines 710–714) $\leftrightarrow$ `ISLFormula.LexOrderN`,
  `ISLFormula.LexSameLength`, `ISLFormula.lexOrderN_iff_length_and_lex`,
  `ISLFormula.wellFounded_lexOrderN`.
* Section 4.1, Definition 8 (lines 716–726) $\leftrightarrow$ `ISLFormula.Shortlex`,
  `ISLFormula.shortlex_iff_length_lt_or_lex`, `ISLFormula.Shortlex.trans`,
  `ISLFormula.wellFounded_shortlex`.
* Section 4.2, $\Theta_{\mathrm{fail}}$ and $\Theta$ (lines 736–775) $\leftrightarrow$
  `ISLFormula.maxWeight`, `ISLFormula.countWeight`, `ISLFormula.weightHistogramAux`,
  `ISLFormula.weightHistogram`, `ISLFormula.thetaFailMeasure`, `ISLFormula.thetaMeasure`,
  `ISLFormula.shortlex_thetaFailMeasure_counterexample`,
  `ISLFormula.shortlex_thetaMeasure_sltR_example`, `ISLFormula.thetaMeasure_paper_example`.
* Section 4.3, Lemma 3 `\label{lem:meas-decr-rule}` & Appendix (lines 781–796, 1378–1383)
  $\leftrightarrow$ `ISLFormula.thetaMeasure_shortlex_andL` ..
  `ISLFormula.thetaMeasure_shortlex_impImpL_right`, `ISLFormula.G4iSLtSearchStep`,
  `ISLFormula.G4iSLtSearchStep.thetaMeasure_shortlex`,
  `ISLFormula.wellFounded_g4iSLtSearchStep`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2309_00486

namespace ISLFormula

variable {α : Type u}

/-! ### Section 4.1: Lexicographic Order and Shortlex Order on `List ℕ` -/

/-- Fixed-length lexicographic order $<_{\mathrm{lex}}^n$ on `List ℕ`: for $n \in \mathbb{N}$ and
two lists $l_0, l_1$ of natural numbers of length $n$, $l_0 <_{\mathrm{lex}}^n l_1$ holds if there
is an index $j < n$ such that $l_0[p] = l_1[p]$ for all $p < j$ and $l_0[j] < l_1[j]$. -/
def LexOrderN (n : ℕ) (l₀ l₁ : List ℕ) : Prop :=
  l₀.length = n ∧ l₁.length = n ∧
    ∃ (j : ℕ) (hj₀ : j < l₀.length) (hj₁ : j < l₁.length),
      (∀ (p : ℕ) (hp₀ : p < l₀.length) (hp₁ : p < l₁.length), p < j → l₀[p] = l₁[p]) ∧
      l₀[j] < l₁[j]

theorem lexOrderN_def (n : ℕ) (l₀ l₁ : List ℕ) :
    LexOrderN n l₀ l₁ =
      (l₀.length = n ∧ l₁.length = n ∧
        ∃ (j : ℕ) (hj₀ : j < l₀.length) (hj₁ : j < l₁.length),
          (∀ (p : ℕ) (hp₀ : p < l₀.length) (hp₁ : p < l₁.length), p < j → l₀[p] = l₁[p]) ∧
          l₀[j] < l₁[j]) := rfl

/-- Structural inductive characterization of the lexicographic order on equal-length lists of
natural numbers. -/
inductive LexSameLength : List ℕ → List ℕ → Prop where
  /-- Equal-length lists with strictly ordered heads are ordered lexicographically. -/
  | head {a b : ℕ} {l₀ l₁ : List ℕ} (hab : a < b) (hlen : l₀.length = l₁.length) :
      LexSameLength (a :: l₀) (b :: l₁)
  /-- Equal-length lists with identical heads are ordered lexicographically if their tails are. -/
  | tail (a : ℕ) {l₀ l₁ : List ℕ} (h : LexSameLength l₀ l₁) :
      LexSameLength (a :: l₀) (a :: l₁)

/-- Equal-length lexicographically ordered lists have equal length. -/
theorem LexSameLength.length_eq {l₀ l₁ : List ℕ} (h : LexSameLength l₀ l₁) :
    l₀.length = l₁.length := by
  induction h with
  | head _ hlen => simp [hlen]
  | tail _ _ ih => simp [ih]

/-- `LexSameLength l₀ l₁` holds iff `l₀` and `l₁` have equal length and `List.Lex (· < ·) l₀ l₁`
holds. -/
theorem lexSameLength_iff_length_eq_and_lex {l₀ l₁ : List ℕ} :
    LexSameLength l₀ l₁ ↔ l₀.length = l₁.length ∧ List.Lex (· < ·) l₀ l₁ := by
  constructor
  · intro h
    refine ⟨h.length_eq, ?_⟩
    induction h with
    | head hab _ => exact List.Lex.rel hab
    | tail _ _ ih => exact List.Lex.cons ih
  · rintro ⟨hlen, hlex⟩
    induction hlex with
    | nil => simp at hlen
    | rel hab =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact LexSameLength.head hab hlen
    | cons _ ih =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact LexSameLength.tail _ (ih hlen)

/-- Index-based witnessing in `LexOrderN` agrees with `LexSameLength`. -/
theorem lexOrderN_iff_length_and_lexSameLength {n : ℕ} {l₀ l₁ : List ℕ} :
    LexOrderN n l₀ l₁ ↔ l₀.length = n ∧ LexSameLength l₀ l₁ := by
  constructor
  · rintro ⟨h₀, h₁, j, hj₀, hj₁, hprev, hlt⟩
    refine ⟨h₀, ?_⟩
    have hlen : l₀.length = l₁.length := h₀.trans h₁.symm
    clear h₀ h₁ n
    induction l₀ generalizing l₁ j with
    | nil =>
      simp at hj₀
    | cons a t₀ ih =>
      cases l₁ with
      | nil => simp at hj₁
      | cons b t₁ =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at hlt
          exact LexSameLength.head hlt hlen
        | succ j' =>
          have hab : a = b := by
            have := hprev 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            simpa using this
          subst hab
          apply LexSameLength.tail
          have hj'₀ : j' < t₀.length := Nat.lt_of_succ_lt_succ hj₀
          have hj'₁ : j' < t₁.length := Nat.lt_of_succ_lt_succ hj₁
          refine @ih t₁ j' hj'₀ hj'₁ ?_ ?_ hlen
          · intro p hp₀ hp₁ hpj
            have := hprev (p + 1) (Nat.succ_lt_succ hp₀) (Nat.succ_lt_succ hp₁)
              (Nat.succ_lt_succ hpj)
            simpa using this
          · simpa using hlt
  · rintro ⟨h₀, hlex⟩
    have hlen := hlex.length_eq
    refine ⟨h₀, hlen.symm.trans h₀, ?_⟩
    clear h₀ hlen n
    induction hlex with
    | head hab hlen =>
      refine ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, ?_, by simpa using hab⟩
      intro p _ _ hp
      exact False.elim (Nat.not_lt_zero p hp)
    | tail a htail ih =>
      rcases ih with ⟨j, hj₀, hj₁, hprev, hlt⟩
      refine ⟨j + 1, Nat.succ_lt_succ hj₀, Nat.succ_lt_succ hj₁, ?_, by simpa using hlt⟩
      intro p hp₀ hp₁ hpj
      cases p with
      | zero => rfl
      | succ p' =>
        have hp'₀ : p' < _ := Nat.lt_of_succ_lt_succ hp₀
        have hp'₁ : p' < _ := Nat.lt_of_succ_lt_succ hp₁
        have hp'j : p' < j := Nat.lt_of_succ_lt_succ hpj
        simpa using hprev p' hp'₀ hp'₁ hp'j

/-- `LexOrderN n l₀ l₁` holds if and only if both lists have length $n$ and `List.Lex (· < ·) l₀ l₁`
holds. -/
theorem lexOrderN_iff_length_and_lex {n : ℕ} {l₀ l₁ : List ℕ} :
    LexOrderN n l₀ l₁ ↔ l₀.length = n ∧ l₁.length = n ∧ List.Lex (· < ·) l₀ l₁ := by
  rw [lexOrderN_iff_length_and_lexSameLength, lexSameLength_iff_length_eq_and_lex]
  constructor
  · rintro ⟨h₀, hlen, hlex⟩
    exact ⟨h₀, hlen.symm.trans h₀, hlex⟩
  · rintro ⟨h₀, h₁, hlex⟩
    exact ⟨h₀, h₀.trans h₁.symm, hlex⟩

/-- Transitivity of `LexSameLength`. -/
theorem LexSameLength.trans {l₀ l₁ l₂ : List ℕ}
    (h₀₁ : LexSameLength l₀ l₁) (h₁₂ : LexSameLength l₁ l₂) :
    LexSameLength l₀ l₂ := by
  induction h₀₁ generalizing l₂ with
  | head hab hlen =>
    cases h₁₂ with
    | head hbc hlen' =>
      exact LexSameLength.head (Nat.lt_trans hab hbc) (hlen.trans hlen')
    | tail _ htail =>
      exact LexSameLength.head hab (hlen.trans htail.length_eq)
  | tail a htail ih =>
    cases h₁₂ with
    | head hbc hlen' =>
      exact LexSameLength.head hbc (htail.length_eq.trans hlen')
    | tail _ htail' =>
      exact LexSameLength.tail a (ih htail')

/-- Irreflexivity of `LexSameLength`. -/
theorem LexSameLength.irrefl (l : List ℕ) : ¬ LexSameLength l l := by
  intro h
  induction l with
  | nil => cases h
  | cons a t ih =>
    cases h with
    | head hab _ => exact Nat.lt_irrefl a hab
    | tail _ htail => exact ih htail

/-- Transitivity of $<_{\mathrm{lex}}^n$. -/
theorem LexOrderN.trans {n : ℕ} {l₀ l₁ l₂ : List ℕ}
    (h₀₁ : LexOrderN n l₀ l₁) (h₁₂ : LexOrderN n l₁ l₂) :
    LexOrderN n l₀ l₂ := by
  rw [lexOrderN_iff_length_and_lexSameLength] at h₀₁ h₁₂ ⊢
  exact ⟨h₀₁.1, h₀₁.2.trans h₁₂.2⟩

/-- Irreflexivity of $<_{\mathrm{lex}}^n$. -/
theorem LexOrderN.irrefl {n : ℕ} (l : List ℕ) : ¬ LexOrderN n l l := by
  rw [lexOrderN_iff_length_and_lexSameLength]
  rintro ⟨_, h⟩
  exact LexSameLength.irrefl l h

private theorem acc_lexSameLength : ∀ (n : ℕ) (l : List ℕ), l.length = n → Acc LexSameLength l
  | 0, [], _ => Acc.intro [] (fun _ h ↦ by cases h)
  | n + 1, a :: t, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ht : Acc LexSameLength t := acc_lexSameLength n t hlen
    induction a using Nat.strongRecOn generalizing t with
    | ind a iha =>
      induction ht with
      | intro t _ iht =>
        refine Acc.intro (a :: t) ?_
        intro l' hl'
        cases hl' with
        | head hab hlen' =>
          have ht' : Acc LexSameLength _ := acc_lexSameLength n _ (hlen'.trans hlen)
          exact iha _ hab _ (hlen'.trans hlen) ht'
        | tail _ htail =>
          exact iht _ htail (htail.length_eq.trans hlen)

/-- Well-foundedness of the fixed-length lexicographic order $<_{\mathrm{lex}}^n$ on `List ℕ`. -/
theorem wellFounded_lexOrderN (n : ℕ) : WellFounded (LexOrderN n) := by
  refine ⟨fun l ↦ ?_⟩
  by_cases hlen : l.length = n
  · have hacc : Acc LexSameLength l := acc_lexSameLength n l hlen
    induction hacc with
    | intro l _ ih =>
      refine Acc.intro l (fun l' hl' ↦ ?_)
      rw [lexOrderN_iff_length_and_lexSameLength] at hl'
      exact ih l' hl'.2 hl'.1
  · refine Acc.intro l (fun l' hl' ↦ ?_)
    exact False.elim (hlen hl'.2.1)

/-- The shortlex (length-lexicographic) order $<_{\mathrm{slex}}$ on `List ℕ`: for two lists
$l_0, l_1$ of natural numbers, $l_0 <_{\mathrm{slex}} l_1$ holds whenever either
$\mathrm{length}(l_0) < \mathrm{length}(l_1)$, or $\mathrm{length}(l_0) = \mathrm{length}(l_1)$
and $l_0 <_{\mathrm{lex}}^{\mathrm{length}(l_0)} l_1$. -/
def Shortlex (l₀ l₁ : List ℕ) : Prop :=
  l₀.length < l₁.length ∨ (l₀.length = l₁.length ∧ LexOrderN l₀.length l₀ l₁)

theorem shortlex_def (l₀ l₁ : List ℕ) :
    Shortlex l₀ l₁ =
      (l₀.length < l₁.length ∨ (l₀.length = l₁.length ∧ LexOrderN l₀.length l₀ l₁)) := rfl

/-- Characterization of `Shortlex` in terms of length comparison and `LexSameLength`. -/
theorem shortlex_iff_length_lt_or_lexSameLength {l₀ l₁ : List ℕ} :
    Shortlex l₀ l₁ ↔ l₀.length < l₁.length ∨ LexSameLength l₀ l₁ := by
  rw [Shortlex, lexOrderN_iff_length_and_lexSameLength]
  constructor
  · rintro (hlt | ⟨_, _, hlex⟩)
    · exact Or.inl hlt
    · exact Or.inr hlex
  · rintro (hlt | hlex)
    · exact Or.inl hlt
    · exact Or.inr ⟨hlex.length_eq, rfl, hlex⟩

/-- Characterization of `Shortlex` in terms of length comparison and `List.Lex (· < ·)`. -/
theorem shortlex_iff_length_lt_or_lex {l₀ l₁ : List ℕ} :
    Shortlex l₀ l₁ ↔
      l₀.length < l₁.length ∨ (l₀.length = l₁.length ∧ List.Lex (· < ·) l₀ l₁) := by
  rw [shortlex_iff_length_lt_or_lexSameLength, lexSameLength_iff_length_eq_and_lex]

/-- Equivalence between `ISLFormula.Shortlex` and `List.Shortlex (· < ·)`. -/
theorem shortlex_iff_listShortlex {l₀ l₁ : List ℕ} :
    Shortlex l₀ l₁ ↔ List.Shortlex (· < ·) l₀ l₁ := by
  rw [shortlex_iff_length_lt_or_lex, List.shortlex_def]

/-- Transitivity of the shortlex order $<_{\mathrm{slex}}$. -/
theorem Shortlex.trans {l₀ l₁ l₂ : List ℕ}
    (h₀₁ : Shortlex l₀ l₁) (h₁₂ : Shortlex l₁ l₂) :
    Shortlex l₀ l₂ := by
  rw [shortlex_iff_length_lt_or_lexSameLength] at h₀₁ h₁₂ ⊢
  rcases h₀₁ with hlt₀₁ | hlex₀₁
  · rcases h₁₂ with hlt₁₂ | hlex₁₂
    · exact Or.inl (Nat.lt_trans hlt₀₁ hlt₁₂)
    · exact Or.inl (hlt₀₁.trans_eq hlex₁₂.length_eq)
  · rcases h₁₂ with hlt₁₂ | hlex₁₂
    · exact Or.inl (hlex₀₁.length_eq.trans_lt hlt₁₂)
    · exact Or.inr (hlex₀₁.trans hlex₁₂)

/-- Irreflexivity of the shortlex order $<_{\mathrm{slex}}$. -/
theorem Shortlex.irrefl (l : List ℕ) : ¬ Shortlex l l := by
  rw [shortlex_iff_length_lt_or_lexSameLength]
  rintro (hlt | hlex)
  · exact Nat.lt_irrefl l.length hlt
  · exact LexSameLength.irrefl l hlex

/-- Asymmetry of the shortlex order $<_{\mathrm{slex}}$. -/
theorem Shortlex.asymm {l₀ l₁ : List ℕ} (h : Shortlex l₀ l₁) : ¬ Shortlex l₁ l₀ :=
  fun h' ↦ Shortlex.irrefl l₀ (h.trans h')

/-- Well-foundedness of the shortlex order $<_{\mathrm{slex}}$ on `List ℕ`. -/
theorem wellFounded_shortlex : WellFounded Shortlex := by
  have haux : ∀ (n : ℕ) (l : List ℕ), l.length = n → Acc Shortlex l := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro l hlen
      have hlexAcc : Acc LexSameLength l := acc_lexSameLength n l hlen
      induction hlexAcc with
      | intro l _ ihlex =>
        refine Acc.intro l (fun l' hl' ↦ ?_)
        rw [shortlex_iff_length_lt_or_lexSameLength] at hl'
        rcases hl' with hlt | hlex
        · rw [hlen] at hlt
          exact ihn l'.length hlt l' rfl
        · exact ihlex l' hlex (hlex.length_eq.trans hlen)
  exact ⟨fun l ↦ haux l.length l rfl⟩

/-! ### Section 4.2: The `(List ℕ)`-Measure $\Theta$ on Sequents -/

/-- Maximum Dyckhoff weight of a list of formulas $\Delta$ (or $0$ if $\Delta = []$). -/
def maxWeight (Δ : List (ISLFormula α)) : ℕ :=
  (Δ.map weight).foldr max 0

theorem maxWeight_def (Δ : List (ISLFormula α)) :
    maxWeight Δ = (Δ.map weight).foldr max 0 := rfl

@[simp, grind =]
theorem maxWeight_nil : maxWeight ([] : List (ISLFormula α)) = 0 := rfl

@[simp, grind =]
theorem maxWeight_cons (φ : ISLFormula α) (Δ : List (ISLFormula α)) :
    maxWeight (φ :: Δ) = max φ.weight (maxWeight Δ) := rfl

/-- Number of occurrences in $\Delta$ of formulas with Dyckhoff weight $m$. -/
def countWeight (Δ : List (ISLFormula α)) (m : ℕ) : ℕ :=
  Δ.countP (fun φ ↦ φ.weight == m)

theorem countWeight_def (Δ : List (ISLFormula α)) (m : ℕ) :
    countWeight Δ m = Δ.countP (fun φ ↦ φ.weight == m) := rfl

@[simp, grind =]
theorem countWeight_nil (m : ℕ) : countWeight ([] : List (ISLFormula α)) m = 0 := rfl

@[simp]
theorem countWeight_cons (φ : ISLFormula α) (Δ : List (ISLFormula α)) (m : ℕ) :
    countWeight (φ :: Δ) m = (if φ.weight = m then 1 else 0) + countWeight Δ m := by
  simp only [countWeight, List.countP_cons, beq_iff_eq]
  omega

@[simp]
theorem countWeight_append (Δ₁ Δ₂ : List (ISLFormula α)) (m : ℕ) :
    countWeight (Δ₁ ++ Δ₂) m = countWeight Δ₁ m + countWeight Δ₂ m := by
  simp [countWeight, List.countP_append]

/-- Auxiliary histogram builder collecting
`[countWeight Δ k, countWeight Δ (k - 1), ..., countWeight Δ 1]`. -/
def weightHistogramAux : ℕ → List (ISLFormula α) → List ℕ
  | 0, _ => []
  | k + 1, Δ => countWeight Δ (k + 1) :: weightHistogramAux k Δ

theorem weightHistogramAux_def (k : ℕ) (Δ : List (ISLFormula α)) :
    weightHistogramAux k Δ =
      match k with
      | 0 => []
      | k + 1 => countWeight Δ (k + 1) :: weightHistogramAux k Δ := by
  cases k <;> rfl

@[simp, grind =]
theorem weightHistogramAux_zero (Δ : List (ISLFormula α)) :
    weightHistogramAux 0 Δ = [] := rfl

@[simp, grind =]
theorem weightHistogramAux_succ (k : ℕ) (Δ : List (ISLFormula α)) :
    weightHistogramAux (k + 1) Δ = countWeight Δ (k + 1) :: weightHistogramAux k Δ := rfl

@[simp, grind =]
theorem length_weightHistogramAux (k : ℕ) (Δ : List (ISLFormula α)) :
    (weightHistogramAux k Δ).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp]
theorem getElem_weightHistogramAux (k : ℕ) (Δ : List (ISLFormula α)) (i : ℕ)
    (hi : i < (weightHistogramAux k Δ).length) :
    (weightHistogramAux k Δ)[i] = countWeight Δ (k - i) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' < (weightHistogramAux k Δ).length := by
        simpa using Nat.lt_of_succ_lt_succ hi
      simp [ih i' hi']

/-- The Dyckhoff weight histogram of a list of formulas $\Delta$: a list of length
$\mathrm{maxWeight}(\Delta)$ whose entries from left to right count the occurrences in $\Delta$ of
formulas of weight $n, n - 1, \dots, 1$. -/
def weightHistogram (Δ : List (ISLFormula α)) : List ℕ :=
  weightHistogramAux (maxWeight Δ) Δ

theorem weightHistogram_def (Δ : List (ISLFormula α)) :
    weightHistogram Δ = weightHistogramAux (maxWeight Δ) Δ := rfl

@[simp, grind =]
theorem weightHistogram_nil : weightHistogram ([] : List (ISLFormula α)) = [] := rfl

@[simp, grind =]
theorem length_weightHistogram (Δ : List (ISLFormula α)) :
    (weightHistogram Δ).length = maxWeight Δ :=
  length_weightHistogramAux (maxWeight Δ) Δ

/-- The naive failed measure $\Theta_{\mathrm{fail}}(\Gamma \Rightarrow \chi)$ used for
$\mathsf{GL4ip}$ and $\mathsf{G4ip}$, computed directly on $\chi :: \Gamma$ without unboxing the
antecedent $\Gamma$. -/
def thetaFailMeasure (Γ : List (ISLFormula α)) (χ : ISLFormula α) : List ℕ :=
  weightHistogram (χ :: Γ)

theorem thetaFailMeasure_def (Γ : List (ISLFormula α)) (χ : ISLFormula α) :
    thetaFailMeasure Γ χ = weightHistogram (χ :: Γ) := rfl

/-- The termination measure $\Theta(\Gamma \Rightarrow \chi)$ for $\mathsf{G4iSLt}$, defined as the
Dyckhoff weight histogram of $\chi :: \mathrm{unboxContext}(\Gamma)$. -/
def thetaMeasure (Γ : List (ISLFormula α)) (χ : ISLFormula α) : List ℕ :=
  weightHistogram (χ :: unboxContext Γ)

theorem thetaMeasure_def (Γ : List (ISLFormula α)) (χ : ISLFormula α) :
    thetaMeasure Γ χ = weightHistogram (χ :: unboxContext Γ) := rfl

/-! #### Concrete worked examples -/

/-- $\Theta_{\mathrm{fail}}(\Rightarrow \Box p) = [1, 0]$. -/
@[simp]
theorem thetaFailMeasure_nil_box_var (p : α) :
    thetaFailMeasure [] (.box (.var p)) = [1, 0] := rfl

/-- $\Theta_{\mathrm{fail}}(\Box p \Rightarrow p) = [1, 1]$. -/
@[simp]
theorem thetaFailMeasure_box_var_var (p : α) :
    thetaFailMeasure [.box (.var p)] (.var p) = [1, 1] := rfl

/-- Counterexample showing that $\Theta_{\mathrm{fail}}$ increases upwards across $(\mathrm{SLtR})$:
$$\Theta_{\mathrm{fail}}(\Rightarrow \Box p) <_{\mathrm{slex}}
  \Theta_{\mathrm{fail}}(\Box p \Rightarrow p).$$ -/
theorem shortlex_thetaFailMeasure_counterexample (p : α) :
    Shortlex (thetaFailMeasure [] (.box (.var p)))
      (thetaFailMeasure [.box (.var p)] (.var p)) := by
  rw [thetaFailMeasure_nil_box_var, thetaFailMeasure_box_var_var,
    shortlex_iff_length_lt_or_lexSameLength]
  exact Or.inr (LexSameLength.tail 1 (LexSameLength.head Nat.zero_lt_one rfl))

/-- $\Theta(\Box p \Rightarrow p) = [2]$. -/
@[simp]
theorem thetaMeasure_box_var_var (p : α) :
    thetaMeasure [.box (.var p)] (.var p) = [2] := rfl

/-- $\Theta(\Rightarrow \Box p) = [1, 0]$. -/
@[simp]
theorem thetaMeasure_nil_box_var (p : α) :
    thetaMeasure [] (.box (.var p)) = [1, 0] := rfl

/-- The antecedent-unboxed measure $\Theta$ decreases upwards across $(\mathrm{SLtR})$ on
$\Rightarrow \Box p$:
$\Theta(\Box p \Rightarrow p) = [2] <_{\mathrm{slex}} [1, 0] = \Theta(\Rightarrow \Box p)$. -/
theorem shortlex_thetaMeasure_sltR_example (p : α) :
    Shortlex (thetaMeasure [.box (.var p)] (.var p))
      (thetaMeasure [] (.box (.var p))) := by
  rw [thetaMeasure_box_var_var, thetaMeasure_nil_box_var]
  exact Or.inl (by decide)

/-- Worked example for the antecedent-unboxed measure $\Theta$:
$$\Theta(\Box(p \land q), p \lor q \Rightarrow q \to p) = [1, 2, 0, 0].$$ -/
theorem thetaMeasure_paper_example (p q : α) :
    thetaMeasure [.box (.and (.var p) (.var q)), .or (.var p) (.var q)]
      (.imp (.var q) (.var p)) = [1, 2, 0, 0] := rfl

/-! #### Basic properties and permutation invariance of `maxWeight`, `countWeight`, and $\Theta$ -/

/-- Every formula in $\Delta$ has Dyckhoff weight at most `maxWeight Δ`. -/
theorem weight_le_maxWeight_of_mem {φ : ISLFormula α} {Δ : List (ISLFormula α)} (h : φ ∈ Δ) :
    φ.weight ≤ maxWeight Δ := by
  induction Δ with
  | nil => simp at h
  | cons ψ Δ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- No formula in $\Delta$ has Dyckhoff weight strictly exceeding `maxWeight Δ`. -/
theorem countWeight_eq_zero_of_maxWeight_lt {Δ : List (ISLFormula α)} {m : ℕ}
    (hm : maxWeight Δ < m) : countWeight Δ m = 0 := by
  rw [countWeight, List.countP_eq_zero]
  intro φ hφ
  have hle := weight_le_maxWeight_of_mem hφ
  simp only [beq_iff_eq]; omega

/-- Any weight occurring with positive multiplicity in $\Delta$ is at most `maxWeight Δ`. -/
theorem le_maxWeight_of_countWeight_pos {Δ : List (ISLFormula α)} {m : ℕ}
    (h : 0 < countWeight Δ m) : m ≤ maxWeight Δ := by
  by_contra hlt
  have hzero := countWeight_eq_zero_of_maxWeight_lt (Nat.lt_of_not_ge hlt)
  omega

/-- Every non-empty formula list contains an element attaining `maxWeight Δ`. -/
theorem exists_mem_weight_eq_maxWeight {Δ : List (ISLFormula α)} (hΔ : Δ ≠ []) :
    ∃ φ ∈ Δ, φ.weight = maxWeight Δ := by
  induction Δ with
  | nil => contradiction
  | cons φ Δ ih =>
    cases Δ with
    | nil => exact ⟨φ, List.mem_cons_self, by simp⟩
    | cons ψ Δ' =>
      rw [maxWeight_cons]
      by_cases hle : maxWeight (ψ :: Δ') ≤ φ.weight
      · exact ⟨φ, List.mem_cons_self, (Nat.max_eq_left hle).symm⟩
      · rcases ih (List.cons_ne_nil ψ Δ') with ⟨χ, hχ, hχw⟩
        exact ⟨χ, List.mem_cons_of_mem φ hχ,
          by rw [hχw, Nat.max_eq_right (Nat.le_of_not_le hle)]⟩

/-- For a non-empty list $\Delta$, `maxWeight Δ` occurs with positive multiplicity in $\Delta$. -/
theorem countWeight_maxWeight_pos {Δ : List (ISLFormula α)} (hΔ : Δ ≠ []) :
    0 < countWeight Δ (maxWeight Δ) := by
  rcases exists_mem_weight_eq_maxWeight hΔ with ⟨φ, hφ, hw⟩
  exact List.countP_pos_iff.mpr ⟨φ, hφ, by simp [hw]⟩

/-- Upper bound on `maxWeight Δ` from vanishing of `countWeight Δ` above $n$. -/
theorem maxWeight_le_of_forall_countWeight_eq_zero {Δ : List (ISLFormula α)} {n : ℕ}
    (h : ∀ w, n < w → countWeight Δ w = 0) : maxWeight Δ ≤ n := by
  cases Δ with
  | nil => simp
  | cons φ Δ' =>
    by_contra hlt
    have hpos := countWeight_maxWeight_pos (List.cons_ne_nil φ Δ')
    have hzero := h (maxWeight (φ :: Δ')) (Nat.lt_of_not_ge hlt)
    omega

/-- Permuting a list of formulas preserves `countWeight` at every weight $m$. -/
theorem countWeight_eq_of_perm {Δ₁ Δ₂ : List (ISLFormula α)} (h : Δ₁.Perm Δ₂) (m : ℕ) :
    countWeight Δ₁ m = countWeight Δ₂ m :=
  h.countP_eq _

/-- Lists with identical weight multiplicities have equal `maxWeight`. -/
theorem maxWeight_eq_of_forall_countWeight_eq {Δ₁ Δ₂ : List (ISLFormula α)}
    (h : ∀ m, countWeight Δ₁ m = countWeight Δ₂ m) :
    maxWeight Δ₁ = maxWeight Δ₂ := by
  apply Nat.le_antisymm <;> apply maxWeight_le_of_forall_countWeight_eq_zero <;> intro w hw
  · rw [h w]; exact countWeight_eq_zero_of_maxWeight_lt hw
  · rw [← h w]; exact countWeight_eq_zero_of_maxWeight_lt hw

/-- Lists with identical weight multiplicities have equal auxiliary weight histograms. -/
theorem weightHistogramAux_eq_of_forall_countWeight_eq {Δ₁ Δ₂ : List (ISLFormula α)}
    (h : ∀ m, countWeight Δ₁ m = countWeight Δ₂ m) (k : ℕ) :
    weightHistogramAux k Δ₁ = weightHistogramAux k Δ₂ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [h (k + 1), ih]

/-- Permuting a list of formulas preserves its Dyckhoff weight histogram. -/
theorem weightHistogram_eq_of_perm {Δ₁ Δ₂ : List (ISLFormula α)} (h : Δ₁.Perm Δ₂) :
    weightHistogram Δ₁ = weightHistogram Δ₂ := by
  have hc : ∀ m, countWeight Δ₁ m = countWeight Δ₂ m := countWeight_eq_of_perm h
  simp only [weightHistogram, maxWeight_eq_of_forall_countWeight_eq hc,
    weightHistogramAux_eq_of_forall_countWeight_eq hc]

/-- Permuting the antecedent context $\Gamma$ preserves the termination measure
$\Theta(\Gamma \Rightarrow \chi)$. -/
theorem thetaMeasure_eq_of_perm {Γ₁ Γ₂ : List (ISLFormula α)} (h : Γ₁.Perm Γ₂)
    (χ : ISLFormula α) : thetaMeasure Γ₁ χ = thetaMeasure Γ₂ χ :=
  weightHistogram_eq_of_perm (List.Perm.cons χ (h.map unbox))

/-! ### Section 4.3: Every Rule of $\mathsf{G4iSLt}$ Reduces $\Theta$ Upwards -/

/-- Fundamental shortlex comparison criterion for weight histograms: if $\Delta_1$ and $\Delta_2$
have the same number of occurrences of formulas of every weight $w > m$ and $\Delta_1$ has strictly
fewer occurrences of formulas of weight $m \ge 1$ than $\Delta_2$, then
$\mathrm{weightHistogram}(\Delta_1) <_{\mathrm{slex}} \mathrm{weightHistogram}(\Delta_2)$. -/
theorem shortlex_weightHistogram_of_countWeight_lt {Δ₁ Δ₂ : List (ISLFormula α)} {m : ℕ}
    (hm : 1 ≤ m)
    (hgt : ∀ w, m < w → countWeight Δ₁ w = countWeight Δ₂ w)
    (hlt : countWeight Δ₁ m < countWeight Δ₂ m) :
    Shortlex (weightHistogram Δ₁) (weightHistogram Δ₂) := by
  have hm_le : m ≤ maxWeight Δ₂ := le_maxWeight_of_countWeight_pos (Nat.zero_lt_of_lt hlt)
  have hmax_le : maxWeight Δ₁ ≤ maxWeight Δ₂ := by
    apply maxWeight_le_of_forall_countWeight_eq_zero
    intro w hw
    rw [hgt w (Nat.lt_of_le_of_lt hm_le hw)]
    exact countWeight_eq_zero_of_maxWeight_lt hw
  rcases Nat.lt_or_eq_of_le hmax_le with hmax_lt | hmax_eq
  · exact Or.inl (by simpa [length_weightHistogram] using hmax_lt)
  · apply Or.inr
    have hlen : (weightHistogram Δ₁).length = (weightHistogram Δ₂).length := by simp [hmax_eq]
    have hn₂ : maxWeight Δ₂ = maxWeight Δ₁ := hmax_eq.symm
    have hj : maxWeight Δ₁ - m < maxWeight Δ₁ := by omega
    refine ⟨hlen, rfl, hlen.symm, maxWeight Δ₁ - m, by simp [hj], by simp [hn₂, hj], ?_, ?_⟩
    · intro p hp₀ hp₁ hpj
      simp only [weightHistogram, getElem_weightHistogramAux, hn₂]
      exact hgt (maxWeight Δ₁ - p) (by omega)
    · simp only [weightHistogram, getElem_weightHistogramAux, hn₂]
      have hnm : maxWeight Δ₁ - (maxWeight Δ₁ - m) = m := by omega
      simpa [hnm] using hlt

/-- Deleting a formula from a list strictly decreases the weight histogram in the shortlex order. -/
theorem shortlex_weightHistogram_cons (φ : ISLFormula α) (Δ : List (ISLFormula α)) :
    Shortlex (weightHistogram Δ) (weightHistogram (φ :: Δ)) := by
  refine shortlex_weightHistogram_of_countWeight_lt (one_le_weight φ) (fun w hw ↦ ?_) ?_
  · simp [countWeight_cons, Nat.ne_of_lt hw]
  · simp [countWeight_cons]

/-- Replacing a formula $\varphi$ by a formula $\psi$ of strictly smaller Dyckhoff weight strictly
decreases the weight histogram in the shortlex order. -/
theorem shortlex_weightHistogram_replace_one {ψ φ : ISLFormula α} (h : ψ.weight < φ.weight)
    (Δ : List (ISLFormula α)) :
    Shortlex (weightHistogram (ψ :: Δ)) (weightHistogram (φ :: Δ)) := by
  refine shortlex_weightHistogram_of_countWeight_lt (one_le_weight φ) (fun w hw ↦ ?_) ?_
  · simp [countWeight_cons, Nat.ne_of_lt hw, Nat.ne_of_lt (Nat.lt_trans h hw)]
  · simp [countWeight_cons, Nat.ne_of_lt h]

/-- Replacing a formula $\varphi$ by two formulas $\psi_1, \psi_2$ each of strictly smaller Dyckhoff
weight strictly decreases the weight histogram in the shortlex order. -/
theorem shortlex_weightHistogram_replace_two {ψ₁ ψ₂ φ : ISLFormula α}
    (h₁ : ψ₁.weight < φ.weight) (h₂ : ψ₂.weight < φ.weight) (Δ : List (ISLFormula α)) :
    Shortlex (weightHistogram (ψ₁ :: ψ₂ :: Δ)) (weightHistogram (φ :: Δ)) := by
  refine shortlex_weightHistogram_of_countWeight_lt (one_le_weight φ) (fun w hw ↦ ?_) ?_
  · simp [countWeight_cons, Nat.ne_of_lt hw, Nat.ne_of_lt (Nat.lt_trans h₁ hw),
      Nat.ne_of_lt (Nat.lt_trans h₂ hw)]
  · simp [countWeight_cons, Nat.ne_of_lt h₁, Nat.ne_of_lt h₂]

/-- Replacing a formula $\varphi$ by three formulas $\psi_1, \psi_2, \psi_3$ each of strictly
smaller Dyckhoff weight strictly decreases the weight histogram in the shortlex order. -/
theorem shortlex_weightHistogram_replace_three {ψ₁ ψ₂ ψ₃ φ : ISLFormula α}
    (h₁ : ψ₁.weight < φ.weight) (h₂ : ψ₂.weight < φ.weight) (h₃ : ψ₃.weight < φ.weight)
    (Δ : List (ISLFormula α)) :
    Shortlex (weightHistogram (ψ₁ :: ψ₂ :: ψ₃ :: Δ)) (weightHistogram (φ :: Δ)) := by
  refine shortlex_weightHistogram_of_countWeight_lt (one_le_weight φ) (fun w hw ↦ ?_) ?_
  · simp [countWeight_cons, Nat.ne_of_lt hw, Nat.ne_of_lt (Nat.lt_trans h₁ hw),
      Nat.ne_of_lt (Nat.lt_trans h₂ hw), Nat.ne_of_lt (Nat.lt_trans h₃ hw)]
  · simp [countWeight_cons, Nat.ne_of_lt h₁, Nat.ne_of_lt h₂, Nat.ne_of_lt h₃]

/-- Unboxing a sublist of formulas either leaves the weight histogram unchanged or strictly
decreases it in the shortlex order. -/
theorem weightHistogram_unboxContext_eq_or_shortlex (Δ₀ Γ : List (ISLFormula α)) :
    weightHistogram (Δ₀ ++ unboxContext Γ) = weightHistogram (Δ₀ ++ Γ) ∨
      Shortlex (weightHistogram (Δ₀ ++ unboxContext Γ)) (weightHistogram (Δ₀ ++ Γ)) := by
  induction Γ generalizing Δ₀ with
  | nil => exact Or.inl rfl
  | cons γ Γ ih =>
    simp only [unboxContext_cons]
    have hstep :
        weightHistogram (Δ₀ ++ γ.unbox :: unboxContext Γ) =
          weightHistogram (Δ₀ ++ γ :: unboxContext Γ) ∨
        Shortlex (weightHistogram (Δ₀ ++ γ.unbox :: unboxContext Γ))
          (weightHistogram (Δ₀ ++ γ :: unboxContext Γ)) := by
      by_cases hbox : γ.IsBoxed
      · apply Or.inr
        rw [weightHistogram_eq_of_perm List.perm_middle,
          weightHistogram_eq_of_perm (List.perm_middle (l₁ := Δ₀))]
        exact shortlex_weightHistogram_replace_one (weight_unbox_lt_of_isBoxed hbox) _
      · exact Or.inl (by rw [unbox_of_not_isBoxed hbox])
    have hrec := ih (Δ₀ ++ [γ])
    simp only [List.append_assoc, List.singleton_append] at hrec
    rcases hstep with heq | hsl
    · rwa [heq]
    · exact Or.inr ( hrec.elim (fun heq' ↦ heq' ▸ hsl) (fun hsl' ↦ hsl.trans hsl') )

private theorem perm_cons_middle (x a : ISLFormula α) (l₁ l₂ : List (ISLFormula α)) :
    (x :: (l₁ ++ a :: l₂)).Perm (a :: x :: (l₁ ++ l₂)) :=
  (List.Perm.cons x List.perm_middle).trans (List.Perm.swap a x (l₁ ++ l₂))

private theorem perm_cons_middle₂ (x a b : ISLFormula α) (l₁ l₂ : List (ISLFormula α)) :
    (x :: (l₁ ++ a :: b :: l₂)).Perm (a :: b :: x :: (l₁ ++ l₂)) :=
  (perm_cons_middle x a l₁ (b :: l₂)).trans (List.Perm.cons a (perm_cons_middle x b l₁ l₂))

/-- Rule $(\land\mathrm{L})$ strictly decreases $\Theta$ upwards in the shortlex order. -/
theorem thetaMeasure_shortlex_andL (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α) :
    Shortlex (thetaMeasure (Γ₀ ++ φ :: ψ :: Γ₁) χ)
      (thetaMeasure (Γ₀ ++ .and φ ψ :: Γ₁) χ) := by
  simp only [thetaMeasure, unboxContext_append, unboxContext_cons, unbox_and]
  rw [weightHistogram_eq_of_perm (perm_cons_middle₂ χ φ.unbox ψ.unbox _ _),
    weightHistogram_eq_of_perm (perm_cons_middle χ (.and φ ψ) _ _)]
  refine shortlex_weightHistogram_replace_two ?_ ?_ _
  · have := weight_unbox_le φ; simp; omega
  · have := weight_unbox_le ψ; simp; omega

/-- Rule $(\land\mathrm{R})$ (left premise) strictly decreases $\Theta$ upwards in the shortlex
order. -/
theorem thetaMeasure_shortlex_andR_left (Γ : List (ISLFormula α)) (φ ψ : ISLFormula α) :
    Shortlex (thetaMeasure Γ φ) (thetaMeasure Γ (.and φ ψ)) := by
  apply shortlex_weightHistogram_replace_one; simp; omega

/-- Rule $(\land\mathrm{R})$ (right premise) strictly decreases $\Theta$ upwards in the shortlex
order. -/
theorem thetaMeasure_shortlex_andR_right (Γ : List (ISLFormula α)) (φ ψ : ISLFormula α) :
    Shortlex (thetaMeasure Γ ψ) (thetaMeasure Γ (.and φ ψ)) := by
  apply shortlex_weightHistogram_replace_one; simp; omega

/-- Rule $(\lor\mathrm{L})$ (left premise) strictly decreases $\Theta$ upwards in the shortlex
order. -/
theorem thetaMeasure_shortlex_orL_left (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α) :
    Shortlex (thetaMeasure (Γ₀ ++ φ :: Γ₁) χ)
      (thetaMeasure (Γ₀ ++ .or φ ψ :: Γ₁) χ) := by
  simp only [thetaMeasure, unboxContext_append, unboxContext_cons, unbox_or]
  rw [weightHistogram_eq_of_perm (perm_cons_middle χ φ.unbox _ _),
    weightHistogram_eq_of_perm (perm_cons_middle χ (.or φ ψ) _ _)]
  apply shortlex_weightHistogram_replace_one
  have := weight_unbox_le φ; simp; omega

/-- Rule $(\lor\mathrm{L})$ (right premise) strictly decreases $\Theta$ upwards in the shortlex
order. -/
theorem thetaMeasure_shortlex_orL_right (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α) :
    Shortlex (thetaMeasure (Γ₀ ++ ψ :: Γ₁) χ)
      (thetaMeasure (Γ₀ ++ .or φ ψ :: Γ₁) χ) := by
  simp only [thetaMeasure, unboxContext_append, unboxContext_cons, unbox_or]
  rw [weightHistogram_eq_of_perm (perm_cons_middle χ ψ.unbox _ _),
    weightHistogram_eq_of_perm (perm_cons_middle χ (.or φ ψ) _ _)]
  apply shortlex_weightHistogram_replace_one
  have := weight_unbox_le ψ; simp; omega

/-- Rule $(\lor\mathrm{R}_1)$ strictly decreases $\Theta$ upwards in the shortlex order. -/
theorem thetaMeasure_shortlex_orR1 (Γ : List (ISLFormula α)) (φ₁ φ₂ : ISLFormula α) :
    Shortlex (thetaMeasure Γ φ₁) (thetaMeasure Γ (.or φ₁ φ₂)) := by
  apply shortlex_weightHistogram_replace_one; simp; omega

/-- Rule $(\lor\mathrm{R}_2)$ strictly decreases $\Theta$ upwards in the shortlex order. -/
theorem thetaMeasure_shortlex_orR2 (Γ : List (ISLFormula α)) (φ₁ φ₂ : ISLFormula α) :
    Shortlex (thetaMeasure Γ φ₂) (thetaMeasure Γ (.or φ₁ φ₂)) := by
  apply shortlex_weightHistogram_replace_one; simp; omega

/-- Rule $(p{\to}\mathrm{L})$ strictly decreases $\Theta$ upwards in the shortlex order. -/
theorem thetaMeasure_shortlex_impVarL (Γ₀ Γ₁ : List (ISLFormula α)) (p : α)
    (φ χ : ISLFormula α) :
    Shortlex (thetaMeasure (Γ₀ ++ φ :: Γ₁) χ)
      (thetaMeasure (Γ₀ ++ .imp (.var p) φ :: Γ₁) χ) := by
  simp only [thetaMeasure, unboxContext_append, unboxContext_cons, unbox_imp]
  rw [weightHistogram_eq_of_perm (perm_cons_middle χ φ.unbox _ _),
    weightHistogram_eq_of_perm (perm_cons_middle χ (.imp (.var p) φ) _ _)]
  apply shortlex_weightHistogram_replace_one
  have := weight_unbox_le φ; simp; omega

/-- Rule $({\to}\mathrm{R})$ strictly decreases $\Theta$ upwards in the shortlex order. -/
theorem thetaMeasure_shortlex_impR (Γ : List (ISLFormula α)) (φ ψ : ISLFormula α) :
    Shortlex (thetaMeasure (φ :: Γ) ψ) (thetaMeasure Γ (.imp φ ψ)) := by
  simp only [thetaMeasure, unboxContext_cons]
  refine shortlex_weightHistogram_replace_two ?_ ?_ _
  · simp; omega
  · have := weight_unbox_le φ; simp; omega

/-- Rule $(\Box{\to}\mathrm{L})$ (left premise) strictly decreases $\Theta$ upwards in the shortlex
order. -/
theorem thetaMeasure_shortlex_boxImpL_left (Γ₀ Γ₁ : List (ISLFormula α))
    (φ ψ χ : ISLFormula α) :
    Shortlex (thetaMeasure (.box φ :: (unboxContext Γ₀ ++ ψ :: unboxContext Γ₁)) φ)
      (thetaMeasure (Γ₀ ++ .imp (.box φ) ψ :: Γ₁) χ) := by
  simp only [thetaMeasure, unboxContext_cons, unbox_box, unboxContext_append, unbox_imp]
  have hp₁ :
      (φ :: φ ::
          (unboxContext (unboxContext Γ₀) ++ ψ.unbox :: unboxContext (unboxContext Γ₁))).Perm
        ([φ, φ, ψ.unbox] ++ unboxContext (unboxContext Γ₀ ++ unboxContext Γ₁)) := by
    simp only [unboxContext_append]
    exact List.Perm.cons φ (List.Perm.cons φ List.perm_middle)
  have hp₂ :
      (χ :: (unboxContext Γ₀ ++ .imp (.box φ) ψ :: unboxContext Γ₁)).Perm
        (χ :: .imp (.box φ) ψ :: (unboxContext Γ₀ ++ unboxContext Γ₁)) :=
    List.Perm.cons χ List.perm_middle
  rw [weightHistogram_eq_of_perm hp₁, weightHistogram_eq_of_perm hp₂]
  have hunbox :=
    weightHistogram_unboxContext_eq_or_shortlex [φ, φ, ψ.unbox]
      (unboxContext Γ₀ ++ unboxContext Γ₁)
  have hrep :
      Shortlex
        (weightHistogram ([φ, φ, ψ.unbox] ++ (unboxContext Γ₀ ++ unboxContext Γ₁)))
        (weightHistogram (.imp (.box φ) ψ :: (unboxContext Γ₀ ++ unboxContext Γ₁))) := by
    refine shortlex_weightHistogram_replace_three (by simp; omega) (by simp; omega) ?_ _
    have := weight_unbox_le ψ; simp; omega
  have hrep_del := hrep.trans (shortlex_weightHistogram_cons χ _)
  rcases hunbox with heq | hsl
  · rwa [heq]
  · exact hsl.trans hrep_del

/-- Rule $(\Box{\to}\mathrm{L})$ (right premise) strictly decreases $\Theta$ upwards in the shortlex
order. -/
theorem thetaMeasure_shortlex_boxImpL_right (Γ₀ Γ₁ : List (ISLFormula α))
    (φ ψ χ : ISLFormula α) :
    Shortlex (thetaMeasure (Γ₀ ++ ψ :: Γ₁) χ)
      (thetaMeasure (Γ₀ ++ .imp (.box φ) ψ :: Γ₁) χ) := by
  simp only [thetaMeasure, unboxContext_append, unboxContext_cons, unbox_imp]
  rw [weightHistogram_eq_of_perm (perm_cons_middle χ ψ.unbox _ _),
    weightHistogram_eq_of_perm (perm_cons_middle χ (.imp (.box φ) ψ) _ _)]
  apply shortlex_weightHistogram_replace_one
  have := weight_unbox_le ψ; simp; omega

/-- Rule $(\mathrm{SLtR})$ strictly decreases $\Theta$ upwards in the shortlex order. -/
theorem thetaMeasure_shortlex_sltR (Γ : List (ISLFormula α)) (φ : ISLFormula α) :
    Shortlex (thetaMeasure (.box φ :: unboxContext Γ) φ) (thetaMeasure Γ (.box φ)) := by
  simp only [thetaMeasure, unboxContext_cons, unbox_box]
  have hunbox := weightHistogram_unboxContext_eq_or_shortlex [φ, φ] (unboxContext Γ)
  have hrep :
      Shortlex (weightHistogram ([φ, φ] ++ unboxContext Γ))
        (weightHistogram (.box φ :: unboxContext Γ)) :=
    shortlex_weightHistogram_replace_two (by simp) (by simp) _
  rcases hunbox with heq | hsl
  · simpa using heq.symm ▸ hrep
  · exact hsl.trans hrep

/-- Rule $(\land{\to}\mathrm{L})$ strictly decreases $\Theta$ upwards in the shortlex order. -/
theorem thetaMeasure_shortlex_andImpL (Γ₀ Γ₁ : List (ISLFormula α))
    (φ ψ χ δ : ISLFormula α) :
    Shortlex (thetaMeasure (Γ₀ ++ .imp φ (.imp ψ χ) :: Γ₁) δ)
      (thetaMeasure (Γ₀ ++ .imp (.and φ ψ) χ :: Γ₁) δ) := by
  simp only [thetaMeasure, unboxContext_append, unboxContext_cons, unbox_imp]
  rw [weightHistogram_eq_of_perm (perm_cons_middle δ (.imp φ (.imp ψ χ)) _ _),
    weightHistogram_eq_of_perm (perm_cons_middle δ (.imp (.and φ ψ) χ) _ _)]
  exact shortlex_weightHistogram_replace_one (weight_imp_imp_lt_weight_and_imp φ ψ χ) _

/-- Rule $(\lor{\to}\mathrm{L})$ strictly decreases $\Theta$ upwards in the shortlex order. -/
theorem thetaMeasure_shortlex_orImpL (Γ₀ Γ₁ : List (ISLFormula α))
    (φ ψ χ δ : ISLFormula α) :
    Shortlex (thetaMeasure (Γ₀ ++ .imp φ χ :: .imp ψ χ :: Γ₁) δ)
      (thetaMeasure (Γ₀ ++ .imp (.or φ ψ) χ :: Γ₁) δ) := by
  simp only [thetaMeasure, unboxContext_append, unboxContext_cons, unbox_imp]
  rw [weightHistogram_eq_of_perm (perm_cons_middle₂ δ (.imp φ χ) (.imp ψ χ) _ _),
    weightHistogram_eq_of_perm (perm_cons_middle δ (.imp (.or φ ψ) χ) _ _)]
  refine shortlex_weightHistogram_replace_two ?_ ?_ _
  · have := one_le_weight ψ; simp; omega
  · have := one_le_weight φ; simp; omega

/-- Rule $({\to}{\to}\mathrm{L})$ (left premise) strictly decreases $\Theta$ upwards in the shortlex
order. -/
theorem thetaMeasure_shortlex_impImpL_left (Γ₀ Γ₁ : List (ISLFormula α))
    (φ ψ χ δ : ISLFormula α) :
    Shortlex (thetaMeasure (Γ₀ ++ .imp ψ χ :: Γ₁) (.imp φ ψ))
      (thetaMeasure (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁) δ) := by
  simp only [thetaMeasure, unboxContext_append, unboxContext_cons, unbox_imp]
  have hp₁ :
      (imp φ ψ :: (unboxContext Γ₀ ++ imp ψ χ :: unboxContext Γ₁)).Perm
        (imp φ ψ :: imp ψ χ :: (unboxContext Γ₀ ++ unboxContext Γ₁)) :=
    List.Perm.cons (imp φ ψ) List.perm_middle
  have hp₂ :
      (δ :: (unboxContext Γ₀ ++ imp (imp φ ψ) χ :: unboxContext Γ₁)).Perm
        (δ :: imp (imp φ ψ) χ :: (unboxContext Γ₀ ++ unboxContext Γ₁)) :=
    List.Perm.cons δ List.perm_middle
  rw [weightHistogram_eq_of_perm hp₁, weightHistogram_eq_of_perm hp₂]
  have hrep :
      Shortlex
        (weightHistogram (imp φ ψ :: imp ψ χ :: (unboxContext Γ₀ ++ unboxContext Γ₁)))
        (weightHistogram (imp (imp φ ψ) χ :: (unboxContext Γ₀ ++ unboxContext Γ₁))) := by
    refine shortlex_weightHistogram_replace_two (by simp; omega) ?_ _
    have := one_le_weight φ; simp; omega
  exact hrep.trans (shortlex_weightHistogram_cons δ _)

/-- Rule $({\to}{\to}\mathrm{L})$ (right premise) strictly decreases $\Theta$ upwards in the
shortlex order. -/
theorem thetaMeasure_shortlex_impImpL_right (Γ₀ Γ₁ : List (ISLFormula α))
    (φ ψ χ δ : ISLFormula α) :
    Shortlex (thetaMeasure (Γ₀ ++ χ :: Γ₁) δ)
      (thetaMeasure (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁) δ) := by
  simp only [thetaMeasure, unboxContext_append, unboxContext_cons, unbox_imp]
  rw [weightHistogram_eq_of_perm (perm_cons_middle δ χ.unbox _ _),
    weightHistogram_eq_of_perm (perm_cons_middle δ (.imp (.imp φ ψ) χ) _ _)]
  apply shortlex_weightHistogram_replace_one
  have := weight_unbox_le χ; simp; omega

/-- Single-step backward proof-search relation for $\mathsf{G4iSLt}$:
`G4iSLtSearchStep s₁ s₀` holds whenever sequent `s₁` is a premise of sequent `s₀` in an instance
of one of the inference rules of $\mathsf{G4iSLt}$. -/
inductive G4iSLtSearchStep :
    (List (ISLFormula α) × ISLFormula α) → (List (ISLFormula α) × ISLFormula α) → Prop where
  /-- Upward step for $(\land\mathrm{L})$. -/
  | andL (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α) :
      G4iSLtSearchStep (Γ₀ ++ φ :: ψ :: Γ₁, χ) (Γ₀ ++ .and φ ψ :: Γ₁, χ)
  /-- Upward step to the left premise of $(\land\mathrm{R})$. -/
  | andR_left (Γ : List (ISLFormula α)) (φ ψ : ISLFormula α) :
      G4iSLtSearchStep (Γ, φ) (Γ, .and φ ψ)
  /-- Upward step to the right premise of $(\land\mathrm{R})$. -/
  | andR_right (Γ : List (ISLFormula α)) (φ ψ : ISLFormula α) :
      G4iSLtSearchStep (Γ, ψ) (Γ, .and φ ψ)
  /-- Upward step to the left premise of $(\lor\mathrm{L})$. -/
  | orL_left (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α) :
      G4iSLtSearchStep (Γ₀ ++ φ :: Γ₁, χ) (Γ₀ ++ .or φ ψ :: Γ₁, χ)
  /-- Upward step to the right premise of $(\lor\mathrm{L})$. -/
  | orL_right (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α) :
      G4iSLtSearchStep (Γ₀ ++ ψ :: Γ₁, χ) (Γ₀ ++ .or φ ψ :: Γ₁, χ)
  /-- Upward step for $(\lor\mathrm{R}_1)$. -/
  | orR1 (Γ : List (ISLFormula α)) (φ₁ φ₂ : ISLFormula α) :
      G4iSLtSearchStep (Γ, φ₁) (Γ, .or φ₁ φ₂)
  /-- Upward step for $(\lor\mathrm{R}_2)$. -/
  | orR2 (Γ : List (ISLFormula α)) (φ₁ φ₂ : ISLFormula α) :
      G4iSLtSearchStep (Γ, φ₂) (Γ, .or φ₁ φ₂)
  /-- Upward step for $(p{\to}\mathrm{L})$. -/
  | impVarL (Γ₀ Γ₁ : List (ISLFormula α)) (p : α) (φ χ : ISLFormula α) :
      G4iSLtSearchStep (Γ₀ ++ φ :: Γ₁, χ) (Γ₀ ++ .imp (.var p) φ :: Γ₁, χ)
  /-- Upward step for $({\to}\mathrm{R})$. -/
  | impR (Γ : List (ISLFormula α)) (φ ψ : ISLFormula α) :
      G4iSLtSearchStep (φ :: Γ, ψ) (Γ, .imp φ ψ)
  /-- Upward step to the left premise of $(\Box{\to}\mathrm{L})$. -/
  | boxImpL_left (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α) :
      G4iSLtSearchStep (.box φ :: (unboxContext Γ₀ ++ ψ :: unboxContext Γ₁), φ)
        (Γ₀ ++ .imp (.box φ) ψ :: Γ₁, χ)
  /-- Upward step to the right premise of $(\Box{\to}\mathrm{L})$. -/
  | boxImpL_right (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α) :
      G4iSLtSearchStep (Γ₀ ++ ψ :: Γ₁, χ) (Γ₀ ++ .imp (.box φ) ψ :: Γ₁, χ)
  /-- Upward step for $(\mathrm{SLtR})$. -/
  | sltR (Γ : List (ISLFormula α)) (φ : ISLFormula α) :
      G4iSLtSearchStep (.box φ :: unboxContext Γ, φ) (Γ, .box φ)
  /-- Upward step for $(\land{\to}\mathrm{L})$. -/
  | andImpL (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α) :
      G4iSLtSearchStep (Γ₀ ++ .imp φ (.imp ψ χ) :: Γ₁, δ)
        (Γ₀ ++ .imp (.and φ ψ) χ :: Γ₁, δ)
  /-- Upward step for $(\lor{\to}\mathrm{L})$. -/
  | orImpL (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α) :
      G4iSLtSearchStep (Γ₀ ++ .imp φ χ :: .imp ψ χ :: Γ₁, δ)
        (Γ₀ ++ .imp (.or φ ψ) χ :: Γ₁, δ)
  /-- Upward step to the left premise of $({\to}{\to}\mathrm{L})$. -/
  | impImpL_left (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α) :
      G4iSLtSearchStep (Γ₀ ++ .imp ψ χ :: Γ₁, .imp φ ψ)
        (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁, δ)
  /-- Upward step to the right premise of $({\to}{\to}\mathrm{L})$. -/
  | impImpL_right (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ δ : ISLFormula α) :
      G4iSLtSearchStep (Γ₀ ++ χ :: Γ₁, δ)
        (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁, δ)

/-- Every upward premise-to-conclusion step in $\mathsf{G4iSLt}$ strictly reduces the sequent
measure $\Theta$ in the shortlex order $<_{\mathrm{slex}}$. -/
theorem G4iSLtSearchStep.thetaMeasure_shortlex
    {s₁ s₀ : List (ISLFormula α) × ISLFormula α} (h : G4iSLtSearchStep s₁ s₀) :
    Shortlex (thetaMeasure s₁.1 s₁.2) (thetaMeasure s₀.1 s₀.2) := by
  cases h with
  | andL Γ₀ Γ₁ φ ψ χ => exact thetaMeasure_shortlex_andL Γ₀ Γ₁ φ ψ χ
  | andR_left Γ φ ψ => exact thetaMeasure_shortlex_andR_left Γ φ ψ
  | andR_right Γ φ ψ => exact thetaMeasure_shortlex_andR_right Γ φ ψ
  | orL_left Γ₀ Γ₁ φ ψ χ => exact thetaMeasure_shortlex_orL_left Γ₀ Γ₁ φ ψ χ
  | orL_right Γ₀ Γ₁ φ ψ χ => exact thetaMeasure_shortlex_orL_right Γ₀ Γ₁ φ ψ χ
  | orR1 Γ φ₁ φ₂ => exact thetaMeasure_shortlex_orR1 Γ φ₁ φ₂
  | orR2 Γ φ₁ φ₂ => exact thetaMeasure_shortlex_orR2 Γ φ₁ φ₂
  | impVarL Γ₀ Γ₁ p φ χ => exact thetaMeasure_shortlex_impVarL Γ₀ Γ₁ p φ χ
  | impR Γ φ ψ => exact thetaMeasure_shortlex_impR Γ φ ψ
  | boxImpL_left Γ₀ Γ₁ φ ψ χ => exact thetaMeasure_shortlex_boxImpL_left Γ₀ Γ₁ φ ψ χ
  | boxImpL_right Γ₀ Γ₁ φ ψ χ => exact thetaMeasure_shortlex_boxImpL_right Γ₀ Γ₁ φ ψ χ
  | sltR Γ φ => exact thetaMeasure_shortlex_sltR Γ φ
  | andImpL Γ₀ Γ₁ φ ψ χ δ => exact thetaMeasure_shortlex_andImpL Γ₀ Γ₁ φ ψ χ δ
  | orImpL Γ₀ Γ₁ φ ψ χ δ => exact thetaMeasure_shortlex_orImpL Γ₀ Γ₁ φ ψ χ δ
  | impImpL_left Γ₀ Γ₁ φ ψ χ δ => exact thetaMeasure_shortlex_impImpL_left Γ₀ Γ₁ φ ψ χ δ
  | impImpL_right Γ₀ Γ₁ φ ψ χ δ => exact thetaMeasure_shortlex_impImpL_right Γ₀ Γ₁ φ ψ χ δ

/-- Strong termination of naive backward proof search in $\mathsf{G4iSLt}$: the upward proof-search
step relation `G4iSLtSearchStep` is well-founded. -/
theorem wellFounded_g4iSLtSearchStep : WellFounded (@G4iSLtSearchStep α) :=
  Subrelation.wf (fun h ↦ h.thetaMeasure_shortlex)
    (InvImage.wf (fun s : List (ISLFormula α) × ISLFormula α ↦ thetaMeasure s.1 s.2)
      wellFounded_shortlex)

end ISLFormula

end Papers.arxiv_2309_00486

end
