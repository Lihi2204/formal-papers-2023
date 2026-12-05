module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2308_04747.TernaryRingCore
public import Papers.arxiv_2308_04747.VarietyRewriting

import Mathlib.Algebra.BigOperators.Fin

/-!
# Convergent Term Rewriting Presentation of Ternary Rings

This module formalizes the oriented term rewriting systems and confluence proof for the variety of
ternary rings from Section 3 of Guram Samsonadze and Dali Zangurashvili, *Descent in the dual
category of ternary rings* (`arXiv:2308.04747v1`), under standard Lean axioms:

1. Oriented term rewriting systems `ternSigmaTrs` (six defining rules) and `ternSigmaPrimeTrs`
   (ten completed rules), together with the identification of both induced equational varieties
   with `ternaryRingVariety`.
2. Explicit verification of the four non-joinable critical overlaps of `ternSigmaTrs` and
   non-confluence of `TrsStep ternSigmaTrs` over `ℕ`.
3. Verification of Samsonadze–Zangurashvili conditions `(*)`, `(**)`, and `(***)` and termination
   of `TrsStep ternSigmaPrimeTrs` over arbitrary variable types.
4. Exhaustive local-confluence analysis of `TrsStep ternSigmaPrimeTrs` over `ℕ` and global
   confluence over `ℕ` and arbitrary variable types via Newman's Lemma.

## Main declarations

- `Papers.«arxiv-2308.04747».ternSigmaTrs`, `Papers.«arxiv-2308.04747».ternSigmaPrimeTrs`,
  `Papers.«arxiv-2308.04747».trsVariety_ternSigmaTrs`,
  `Papers.«arxiv-2308.04747».trsVariety_ternSigmaPrimeTrs`:
  six-rule and ten-rule oriented rewriting presentations of `ternaryRingVariety`.
- `Papers.«arxiv-2308.04747».not_joinable_ternSigmaTrs_zeroRquot`,
  `Papers.«arxiv-2308.04747».not_joinable_ternSigmaTrs_rquotZero`,
  `Papers.«arxiv-2308.04747».not_joinable_ternSigmaTrs_oneRquotSelf`,
  `Papers.«arxiv-2308.04747».not_joinable_ternSigmaTrs_rquotOneSelf`,
  `Papers.«arxiv-2308.04747».not_isConfluent_trsStep_ternSigmaTrs`:
  the four non-joinable critical pairs of `ternSigmaTrs`.
- `Papers.«arxiv-2308.04747».satisfiesCondStar_ternSigmaPrimeTrs`,
  `Papers.«arxiv-2308.04747».satisfiesCondDoubleStar_ternaryRingVariety`,
  `Papers.«arxiv-2308.04747».satisfiesCondDoubleStar_trsVariety_ternSigmaPrimeTrs`,
  `Papers.«arxiv-2308.04747».satisfiesCondTripleStar_ternSigmaPrimeTrs`,
  `Papers.«arxiv-2308.04747».isTerminating_trsStep_ternSigmaPrimeTrs`.
- `Papers.«arxiv-2308.04747».isLocallyConfluent_trsStep_ternSigmaPrimeTrs_nat`,
  `Papers.«arxiv-2308.04747».isConfluent_trsStep_ternSigmaPrimeTrs_nat`,
  `Papers.«arxiv-2308.04747».isConfluent_trsStep_ternSigmaPrimeTrs`:
  confluence of `(ternLang, ternSigmaPrimeTrs)`.

## Source correspondence

- `main.tex`, lines 202–224 (equations (3.1)–(3.4), conditions
  `(*)`–`(***)`, and Lemma 3.1): `ternSigmaTrs`, `ternSigmaPrimeTrs`,
  `not_joinable_ternSigmaTrs_zeroRquot`, `not_joinable_ternSigmaTrs_rquotZero`,
  `not_joinable_ternSigmaTrs_oneRquotSelf`, `not_joinable_ternSigmaTrs_rquotOneSelf`,
  `satisfiesCondStar_ternSigmaPrimeTrs`, `satisfiesCondDoubleStar_ternaryRingVariety`,
  `satisfiesCondTripleStar_ternSigmaPrimeTrs`, `isConfluent_trsStep_ternSigmaPrimeTrs_nat`,
  `isConfluent_trsStep_ternSigmaPrimeTrs`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04747

open FirstOrder FirstOrder.Language

universe u

/-! ### Syntactic Term Helpers over `ternLang` -/

section TermHelpers

private def termHeadTag {α : Type*} : ternLang.Term α → ℕ
  | .var _ => 0
  | .func f _ => match f with
    | .zero => 1
    | .one => 2
    | .tern => 3
    | .rquot => 4

private def termTernArgs {α : Type*} (t : ternLang.Term α) :
    ternLang.Term α × ternLang.Term α × ternLang.Term α :=
  match t with
  | .func f ts => match f with
    | .tern => (ts 0, ts 1, ts 2)
    | .rquot => (ts 0, ts 1, ts 2)
    | .zero => (t, t, t)
    | .one => (t, t, t)
  | .var _ => (t, t, t)

/-- Syntactic constant term `(0 : ternLang.Constants).term` coincides with `ternZeroTerm`. -/
@[simp]
theorem const_zero_term_eq {α : Type*} :
    ((0 : ternLang.Constants).term : ternLang.Term α) = ternZeroTerm :=
  congrArg (Term.func (L := ternLang) (α := α) TernFunc.zero) (Subsingleton.elim _ _)

@[simp]
private theorem const_one_term_eq {α : Type*} :
    ((1 : ternLang.Constants).term : ternLang.Term α) = ternOneTerm :=
  congrArg (Term.func (L := ternLang) (α := α) TernFunc.one) (Subsingleton.elim _ _)

@[simp]
private theorem relabel_ternZeroTerm {α β : Type*} (g : α → β) :
    (ternZeroTerm : ternLang.Term α).relabel g = ternZeroTerm :=
  congrArg (Term.func (L := ternLang) (α := β) TernFunc.zero) (Subsingleton.elim _ _)

@[simp]
private theorem relabel_ternOneTerm {α β : Type*} (g : α → β) :
    (ternOneTerm : ternLang.Term α).relabel g = ternOneTerm :=
  congrArg (Term.func (L := ternLang) (α := β) TernFunc.one) (Subsingleton.elim _ _)

@[simp]
private theorem relabel_ternOpTerm {α β : Type*} (g : α → β)
    (t₁ t₂ t₃ : ternLang.Term α) :
    (ternOpTerm t₁ t₂ t₃).relabel g =
      ternOpTerm (t₁.relabel g) (t₂.relabel g) (t₃.relabel g) :=
  congrArg (Term.func (L := ternLang) (α := β) TernFunc.tern)
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

@[simp]
private theorem relabel_rquotOpTerm {α β : Type*} (g : α → β)
    (t₁ t₂ t₃ : ternLang.Term α) :
    (rquotOpTerm t₁ t₂ t₃).relabel g =
      rquotOpTerm (t₁.relabel g) (t₂.relabel g) (t₃.relabel g) :=
  congrArg (Term.func (L := ternLang) (α := β) TernFunc.rquot)
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

/-- Substituting into `ternZeroTerm` yields `ternZeroTerm`. -/
@[simp]
theorem subst_ternZeroTerm {α β : Type*} (σ : α → ternLang.Term β) :
    (ternZeroTerm : ternLang.Term α).subst σ = ternZeroTerm :=
  congrArg (Term.func (L := ternLang) (α := β) TernFunc.zero) (Subsingleton.elim _ _)

@[simp]
private theorem subst_ternOneTerm {α β : Type*} (σ : α → ternLang.Term β) :
    (ternOneTerm : ternLang.Term α).subst σ = ternOneTerm :=
  congrArg (Term.func (L := ternLang) (α := β) TernFunc.one) (Subsingleton.elim _ _)

/-- Substitution distributes over `ternOpTerm`. -/
@[simp]
theorem subst_ternOpTerm {α β : Type*} (σ : α → ternLang.Term β)
    (t₁ t₂ t₃ : ternLang.Term α) :
    (ternOpTerm t₁ t₂ t₃).subst σ =
      ternOpTerm (t₁.subst σ) (t₂.subst σ) (t₃.subst σ) :=
  congrArg (Term.func (L := ternLang) (α := β) TernFunc.tern)
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

@[simp]
private theorem subst_rquotOpTerm {α β : Type*} (σ : α → ternLang.Term β)
    (t₁ t₂ t₃ : ternLang.Term α) :
    (rquotOpTerm t₁ t₂ t₃).subst σ =
      rquotOpTerm (t₁.subst σ) (t₂.subst σ) (t₃.subst σ) :=
  congrArg (Term.func (L := ternLang) (α := β) TernFunc.rquot)
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

@[simp]
private theorem termSize_ternZeroTerm {α : Type*} :
    termSize (ternZeroTerm : ternLang.Term α) = 1 := by
  rw [← const_zero_term_eq, termSize_constants]

@[simp]
private theorem termSize_ternOneTerm {α : Type*} :
    termSize (ternOneTerm : ternLang.Term α) = 1 := by
  rw [← const_one_term_eq, termSize_constants]

@[simp]
private theorem termSize_ternOpTerm {α : Type*} (t₁ t₂ t₃ : ternLang.Term α) :
    termSize (ternOpTerm t₁ t₂ t₃) = 1 + (termSize t₁ + termSize t₂ + termSize t₃) := by
  change 1 + ∑ i : Fin 3, termSize (![t₁, t₂, t₃] i) = _
  simp [Fin.sum_univ_three, Nat.add_assoc]

@[simp]
private theorem termSize_rquotOpTerm {α : Type*} (t₁ t₂ t₃ : ternLang.Term α) :
    termSize (rquotOpTerm t₁ t₂ t₃) = 1 + (termSize t₁ + termSize t₂ + termSize t₃) := by
  change 1 + ∑ i : Fin 3, termSize (![t₁, t₂, t₃] i) = _
  simp [Fin.sum_univ_three, Nat.add_assoc]

@[simp]
private theorem varCount_ternZeroTerm {α : Type*} [DecidableEq α] (x : α) :
    varCount x (ternZeroTerm : ternLang.Term α) = 0 := by
  change ∑ i : Fin 0, varCount x (Fin.elim0 i) = 0
  simp

@[simp]
private theorem varCount_ternOneTerm {α : Type*} [DecidableEq α] (x : α) :
    varCount x (ternOneTerm : ternLang.Term α) = 0 := by
  change ∑ i : Fin 0, varCount x (Fin.elim0 i) = 0
  simp

@[simp]
private theorem varCount_ternOpTerm {α : Type*} [DecidableEq α] (x : α)
    (t₁ t₂ t₃ : ternLang.Term α) :
    varCount x (ternOpTerm t₁ t₂ t₃) = varCount x t₁ + varCount x t₂ + varCount x t₃ := by
  change ∑ i : Fin 3, varCount x (![t₁, t₂, t₃] i) = _
  simp [Fin.sum_univ_three, Nat.add_assoc]

@[simp]
private theorem varCount_rquotOpTerm {α : Type*} [DecidableEq α] (x : α)
    (t₁ t₂ t₃ : ternLang.Term α) :
    varCount x (rquotOpTerm t₁ t₂ t₃) = varCount x t₁ + varCount x t₂ + varCount x t₃ := by
  change ∑ i : Fin 3, varCount x (![t₁, t₂, t₃] i) = _
  simp [Fin.sum_univ_three, Nat.add_assoc]

@[simp]
private theorem varFinset_ternZeroTerm {α : Type*} [DecidableEq α] :
    (ternZeroTerm : ternLang.Term α).varFinset = ∅ := by
  simp [ternZeroTerm_def, Term.varFinset]

@[simp]
private theorem varFinset_ternOneTerm {α : Type*} [DecidableEq α] :
    (ternOneTerm : ternLang.Term α).varFinset = ∅ := by
  simp [ternOneTerm_def, Term.varFinset]

private theorem varFinset_ternOpTerm {α : Type*} [DecidableEq α] (t₁ t₂ t₃ : ternLang.Term α) :
    (ternOpTerm t₁ t₂ t₃).varFinset = t₁.varFinset ∪ t₂.varFinset ∪ t₃.varFinset := by
  ext x
  simp only [ternOpTerm_def, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private theorem varFinset_rquotOpTerm {α : Type*} [DecidableEq α] (t₁ t₂ t₃ : ternLang.Term α) :
    (rquotOpTerm t₁ t₂ t₃).varFinset = t₁.varFinset ∪ t₂.varFinset ∪ t₃.varFinset := by
  ext x
  simp only [rquotOpTerm_def, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

@[simp]
private theorem ternOpTerm_inj {α : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : ternLang.Term α} :
    ternOpTerm a₁ b₁ c₁ = ternOpTerm a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  have h' : (a₁, b₁, c₁) = (a₂, b₂, c₂) := congrArg termTernArgs h
  simpa only [Prod.mk.injEq] using h'

@[simp]
private theorem rquotOpTerm_inj {α : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : ternLang.Term α} :
    rquotOpTerm a₁ b₁ c₁ = rquotOpTerm a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  have h' : (a₁, b₁, c₁) = (a₂, b₂, c₂) := congrArg termTernArgs h
  simpa only [Prod.mk.injEq] using h'

private theorem termHeadTag_var {α : Type*} (x : α) :
    termHeadTag (.var x : ternLang.Term α) = 0 := rfl

private theorem termHeadTag_zero {α : Type*} :
    termHeadTag (ternZeroTerm : ternLang.Term α) = 1 := rfl

private theorem termHeadTag_one {α : Type*} :
    termHeadTag (ternOneTerm : ternLang.Term α) = 2 := rfl

private theorem termHeadTag_tern {α : Type*} (a b c : ternLang.Term α) :
    termHeadTag (ternOpTerm a b c) = 3 := rfl

private theorem termHeadTag_rquot {α : Type*} (a b c : ternLang.Term α) :
    termHeadTag (rquotOpTerm a b c) = 4 := rfl

@[simp]
private theorem ternZeroTerm_ne_ternOneTerm {α : Type*} :
    (ternZeroTerm : ternLang.Term α) ≠ ternOneTerm := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_zero, termHeadTag_one] at this; omega

@[simp]
private theorem ternOneTerm_ne_ternZeroTerm {α : Type*} :
    (ternOneTerm : ternLang.Term α) ≠ ternZeroTerm := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_one, termHeadTag_zero] at this; omega

@[simp]
private theorem ternOpTerm_ne_rquotOpTerm {α : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : ternLang.Term α} :
    ternOpTerm a₁ b₁ c₁ ≠ rquotOpTerm a₂ b₂ c₂ := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_tern, termHeadTag_rquot] at this; omega

@[simp]
private theorem rquotOpTerm_ne_ternOpTerm {α : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : ternLang.Term α} :
    rquotOpTerm a₁ b₁ c₁ ≠ ternOpTerm a₂ b₂ c₂ := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_rquot, termHeadTag_tern] at this; omega

@[simp]
private theorem ternZeroTerm_ne_ternOpTerm {α : Type*} {a b c : ternLang.Term α} :
    ternZeroTerm ≠ ternOpTerm a b c := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_zero, termHeadTag_tern] at this; omega

@[simp]
private theorem ternOpTerm_ne_ternZeroTerm {α : Type*} {a b c : ternLang.Term α} :
    ternOpTerm a b c ≠ ternZeroTerm := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_tern, termHeadTag_zero] at this; omega

@[simp]
private theorem ternZeroTerm_ne_rquotOpTerm {α : Type*} {a b c : ternLang.Term α} :
    ternZeroTerm ≠ rquotOpTerm a b c := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_zero, termHeadTag_rquot] at this; omega

@[simp]
private theorem rquotOpTerm_ne_ternZeroTerm {α : Type*} {a b c : ternLang.Term α} :
    rquotOpTerm a b c ≠ ternZeroTerm := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_rquot, termHeadTag_zero] at this; omega

@[simp]
private theorem ternOneTerm_ne_ternOpTerm {α : Type*} {a b c : ternLang.Term α} :
    ternOneTerm ≠ ternOpTerm a b c := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_one, termHeadTag_tern] at this; omega

@[simp]
private theorem ternOpTerm_ne_ternOneTerm {α : Type*} {a b c : ternLang.Term α} :
    ternOpTerm a b c ≠ ternOneTerm := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_tern, termHeadTag_one] at this; omega

@[simp]
private theorem ternOneTerm_ne_rquotOpTerm {α : Type*} {a b c : ternLang.Term α} :
    ternOneTerm ≠ rquotOpTerm a b c := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_one, termHeadTag_rquot] at this; omega

@[simp]
private theorem rquotOpTerm_ne_ternOneTerm {α : Type*} {a b c : ternLang.Term α} :
    rquotOpTerm a b c ≠ ternOneTerm := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_rquot, termHeadTag_one] at this; omega

@[simp]
private theorem var_ne_ternZeroTerm {α : Type*} {x : α} :
    (Term.var x : ternLang.Term α) ≠ ternZeroTerm := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_var, termHeadTag_zero] at this; omega

@[simp]
private theorem ternZeroTerm_ne_var {α : Type*} {x : α} :
    (ternZeroTerm : ternLang.Term α) ≠ Term.var x := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_zero, termHeadTag_var] at this; omega

@[simp]
private theorem var_ne_ternOneTerm {α : Type*} {x : α} :
    (Term.var x : ternLang.Term α) ≠ ternOneTerm := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_var, termHeadTag_one] at this; omega

@[simp]
private theorem ternOneTerm_ne_var {α : Type*} {x : α} :
    (ternOneTerm : ternLang.Term α) ≠ Term.var x := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_one, termHeadTag_var] at this; omega

@[simp]
private theorem var_ne_ternOpTerm {α : Type*} {x : α} {a b c : ternLang.Term α} :
    Term.var x ≠ ternOpTerm a b c := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_var, termHeadTag_tern] at this; omega

/-- An application of `ternOpTerm` is never equal to a variable term. -/
@[simp]
theorem ternOpTerm_ne_var {α : Type*} {x : α} {a b c : ternLang.Term α} :
    ternOpTerm a b c ≠ Term.var x := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_tern, termHeadTag_var] at this; omega

@[simp]
private theorem var_ne_rquotOpTerm {α : Type*} {x : α} {a b c : ternLang.Term α} :
    Term.var x ≠ rquotOpTerm a b c := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_var, termHeadTag_rquot] at this; omega

@[simp]
private theorem rquotOpTerm_ne_var {α : Type*} {x : α} {a b c : ternLang.Term α} :
    rquotOpTerm a b c ≠ Term.var x := fun h ↦ by
  have := congrArg termHeadTag h
  rw [termHeadTag_rquot, termHeadTag_var] at this; omega

/-- Decomposition of an equality between `ternOpTerm a b c` and `Term.func f ts`. -/
theorem ternOpTerm_eq_func_iff {α : Type*} {a b c : ternLang.Term α}
    {n : ℕ} {f : ternLang.Functions n} {ts : Fin n → ternLang.Term α} :
    ternOpTerm a b c = .func f ts ↔
      3 = n ∧ HEq (TernFunc.tern : ternLang.Functions 3) f ∧
        HEq (![a, b, c] : Fin 3 → ternLang.Term α) ts := by
  change Term.func (L := ternLang) (TernFunc.tern : ternLang.Functions 3) ![a, b, c] =
    Term.func f ts ↔ _
  exact (Term.func.injEq _ _ _ _ _).to_iff

private theorem rquotOpTerm_eq_func_iff {α : Type*} {a b c : ternLang.Term α}
    {n : ℕ} {f : ternLang.Functions n} {ts : Fin n → ternLang.Term α} :
    rquotOpTerm a b c = .func f ts ↔
      3 = n ∧ HEq (TernFunc.rquot : ternLang.Functions 3) f ∧
        HEq (![a, b, c] : Fin 3 → ternLang.Term α) ts := by
  change Term.func (L := ternLang) (TernFunc.rquot : ternLang.Functions 3) ![a, b, c] =
    Term.func f ts ↔ _
  exact (Term.func.injEq _ _ _ _ _).to_iff

private theorem func_tern_eq_ternOpTerm {α : Type*} (ts : Fin 3 → ternLang.Term α) :
    Term.func (L := ternLang) TernFunc.tern ts = ternOpTerm (ts 0) (ts 1) (ts 2) :=
  congrArg (Term.func (L := ternLang) (α := α) TernFunc.tern)
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

private theorem func_rquot_eq_rquotOpTerm {α : Type*} (ts : Fin 3 → ternLang.Term α) :
    Term.func (L := ternLang) TernFunc.rquot ts = rquotOpTerm (ts 0) (ts 1) (ts 2) :=
  congrArg (Term.func (L := ternLang) (α := α) TernFunc.rquot)
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

end TermHelpers

/-! ### Oriented Bi-Ternary Ring TRSs, Non-Joinable Critical Pairs, and Conditions `(*)`–`(***)` -/

/-- `IsVariety` instance for `ternaryRingVariety`. -/
instance instIsVarietyTernaryRingVariety : IsVariety ternaryRingVariety.{u} :=
  ⟨isEquationalVariety_ternaryRingVariety⟩

/-- Six-rule oriented term rewriting system over `ternLang` obtained from `TernSigmaAxiom` prior to
critical-pair completion. -/
def ternSigmaTrs : Set (ternLang.Term ℕ × ternLang.Term ℕ) :=
  Set.range fun ax : TernSigmaAxiom ↦ finRuleToNat ax.toFinEquation.2.1 ax.toFinEquation.2.2

/-- Definitional expansion of `ternSigmaTrs`. -/
theorem ternSigmaTrs_def :
    ternSigmaTrs =
      Set.range fun ax : TernSigmaAxiom ↦
        finRuleToNat ax.toFinEquation.2.1 ax.toFinEquation.2.2 := rfl

/-- Ten-rule completed oriented term rewriting system over `ternLang` adjoining the four derived
right-quotient rules from `TernDerivedAxiom` to `ternSigmaTrs`. -/
def ternSigmaPrimeTrs : Set (ternLang.Term ℕ × ternLang.Term ℕ) :=
  ternSigmaTrs ∪
    Set.range fun ax : TernDerivedAxiom ↦
      finRuleToNat ax.toFinEquation.2.1 ax.toFinEquation.2.2

/-- Definitional expansion of `ternSigmaPrimeTrs`. -/
theorem ternSigmaPrimeTrs_def :
    ternSigmaPrimeTrs =
      ternSigmaTrs ∪
        Set.range fun ax : TernDerivedAxiom ↦
          finRuleToNat ax.toFinEquation.2.1 ax.toFinEquation.2.2 := rfl

/-- Inclusion of `ternSigmaTrs` in `ternSigmaPrimeTrs`. -/
theorem ternSigmaTrs_subset_ternSigmaPrimeTrs : ternSigmaTrs ⊆ ternSigmaPrimeTrs :=
  Set.subset_union_left

private def sigmaRule (ax : TernSigmaAxiom) : ternLang.Term ℕ × ternLang.Term ℕ :=
  match ax with
  | .zeroTern => (ternOpTerm ternZeroTerm (.var 0) (.var 1), .var 1)
  | .ternZero => (ternOpTerm (.var 0) ternZeroTerm (.var 1), .var 1)
  | .oneTernZero => (ternOpTerm ternOneTerm (.var 0) ternZeroTerm, .var 0)
  | .ternOneZero => (ternOpTerm (.var 0) ternOneTerm ternZeroTerm, .var 0)
  | .rquotTern =>
      (rquotOpTerm (.var 0) (.var 1) (ternOpTerm (.var 0) (.var 1) (.var 2)), .var 2)
  | .ternRquot =>
      (ternOpTerm (.var 0) (.var 1) (rquotOpTerm (.var 0) (.var 1) (.var 2)), .var 2)

private def derivedRule (ax : TernDerivedAxiom) : ternLang.Term ℕ × ternLang.Term ℕ :=
  match ax with
  | .zeroRquot => (rquotOpTerm ternZeroTerm (.var 0) (.var 1), .var 1)
  | .rquotZero => (rquotOpTerm (.var 0) ternZeroTerm (.var 1), .var 1)
  | .oneRquotSelf => (rquotOpTerm ternOneTerm (.var 0) (.var 0), ternZeroTerm)
  | .rquotOneSelf => (rquotOpTerm (.var 0) ternOneTerm (.var 0), ternZeroTerm)

private theorem finRuleToNat_sigma_eq (ax : TernSigmaAxiom) :
    finRuleToNat ax.toFinEquation.2.1 ax.toFinEquation.2.2 = sigmaRule ax := by
  cases ax
  · change finRuleToNat (ternOpTerm ternZeroTerm (.var (0 : Fin 2)) (.var 1)) (.var 1) = _
    simp [finRuleToNat_def, sigmaRule, Term.relabel]
  · change finRuleToNat (ternOpTerm (.var (0 : Fin 2)) ternZeroTerm (.var 1)) (.var 1) = _
    simp [finRuleToNat_def, sigmaRule, Term.relabel]
  · change finRuleToNat (ternOpTerm ternOneTerm (.var (0 : Fin 1)) ternZeroTerm) (.var 0) = _
    simp [finRuleToNat_def, sigmaRule, Term.relabel]
  · change finRuleToNat (ternOpTerm (.var (0 : Fin 1)) ternOneTerm ternZeroTerm) (.var 0) = _
    simp [finRuleToNat_def, sigmaRule, Term.relabel]
  · change finRuleToNat
      (rquotOpTerm (.var (0 : Fin 3)) (.var 1) (ternOpTerm (.var 0) (.var 1) (.var 2))) (.var 2) = _
    simp [finRuleToNat_def, sigmaRule, Term.relabel]
  · change finRuleToNat
      (ternOpTerm (.var (0 : Fin 3)) (.var 1) (rquotOpTerm (.var 0) (.var 1) (.var 2))) (.var 2) = _
    simp [finRuleToNat_def, sigmaRule, Term.relabel]

private theorem finRuleToNat_derived_eq (ax : TernDerivedAxiom) :
    finRuleToNat ax.toFinEquation.2.1 ax.toFinEquation.2.2 = derivedRule ax := by
  cases ax
  · change finRuleToNat (rquotOpTerm ternZeroTerm (.var (0 : Fin 2)) (.var 1)) (.var 1) = _
    simp [finRuleToNat_def, derivedRule, Term.relabel]
  · change finRuleToNat (rquotOpTerm (.var (0 : Fin 2)) ternZeroTerm (.var 1)) (.var 1) = _
    simp [finRuleToNat_def, derivedRule, Term.relabel]
  · change finRuleToNat (rquotOpTerm ternOneTerm (.var (0 : Fin 1)) (.var 0)) ternZeroTerm = _
    simp [finRuleToNat_def, derivedRule, Term.relabel]
  · change finRuleToNat (rquotOpTerm (.var (0 : Fin 1)) ternOneTerm (.var 0)) ternZeroTerm = _
    simp [finRuleToNat_def, derivedRule, Term.relabel]

private theorem mem_ternSigmaTrs_iff {lr : ternLang.Term ℕ × ternLang.Term ℕ} :
    lr ∈ ternSigmaTrs ↔ ∃ ax : TernSigmaAxiom, sigmaRule ax = lr := by
  simp only [ternSigmaTrs, Set.mem_range, finRuleToNat_sigma_eq]

private theorem mem_ternSigmaPrimeTrs_iff {lr : ternLang.Term ℕ × ternLang.Term ℕ} :
    lr ∈ ternSigmaPrimeTrs ↔
      (∃ ax : TernSigmaAxiom, sigmaRule ax = lr) ∨
        ∃ ax : TernDerivedAxiom, derivedRule ax = lr := by
  simp only [ternSigmaPrimeTrs, Set.mem_union, mem_ternSigmaTrs_iff, Set.mem_range,
    finRuleToNat_derived_eq]

/-- The variety cut out by `ternSigmaTrs` coincides with `ternaryRingVariety`. -/
theorem trsVariety_ternSigmaTrs :
    trsVariety.{0, u} ternSigmaTrs = ternaryRingVariety.{u} := by
  ext A
  simp only [mem_trsVariety_iff, ternSigmaTrs, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, satisfiesEquation_finRuleToNat_iff, ternaryRingVariety_def,
    mem_modelsFinEquations_iff, ternSigmaEquations_def]

/-- The variety cut out by `ternSigmaPrimeTrs` coincides with `ternaryRingVariety`. -/
theorem trsVariety_ternSigmaPrimeTrs :
    trsVariety.{0, u} ternSigmaPrimeTrs = ternaryRingVariety.{u} := by
  rw [ternaryRingVariety_eq_models_sigmaPrime]
  ext A
  simp only [mem_trsVariety_iff, ternSigmaPrimeTrs, ternSigmaTrs, Set.mem_union, Set.mem_range,
    mem_modelsFinEquations_iff, ternSigmaPrimeEquations_def, ternSigmaEquations_def]
  refine ⟨fun h e he ↦ ?_, fun h lr hlr ↦ ?_⟩
  · rcases he with ⟨ax, rfl⟩ | ⟨ax, rfl⟩
    · exact (satisfiesEquation_finRuleToNat_iff _ _).mp (h _ (Or.inl ⟨ax, rfl⟩))
    · exact (satisfiesEquation_finRuleToNat_iff _ _).mp (h _ (Or.inr ⟨ax, rfl⟩))
  · rcases hlr with ⟨ax, rfl⟩ | ⟨ax, rfl⟩
    · exact (satisfiesEquation_finRuleToNat_iff _ _).mpr (h _ (Or.inl ⟨ax, rfl⟩))
    · exact (satisfiesEquation_finRuleToNat_iff _ _).mpr (h _ (Or.inr ⟨ax, rfl⟩))

/-- `ternSigmaPrimeTrs` satisfies Samsonadze–Zangurashvili condition `(*)`. -/
theorem satisfiesCondStar_ternSigmaPrimeTrs : SatisfiesCondStar ternSigmaPrimeTrs := by
  intro lr hlr
  rcases mem_ternSigmaPrimeTrs_iff.mp hlr with ⟨ax, rfl⟩ | ⟨ax, rfl⟩
  · cases ax <;> refine ⟨fun x ↦ ?_, ?_⟩ <;> simp [sigmaRule] <;> omega
  · cases ax <;> refine ⟨fun x ↦ ?_, ?_⟩ <;> simp [derivedRule]

/-- `ternSigmaTrs` satisfies Samsonadze–Zangurashvili condition `(*)`. -/
theorem satisfiesCondStar_ternSigmaTrs : SatisfiesCondStar ternSigmaTrs :=
  fun lr hlr ↦ satisfiesCondStar_ternSigmaPrimeTrs lr (ternSigmaTrs_subset_ternSigmaPrimeTrs hlr)

/-- `ternaryRingVariety` satisfies Samsonadze–Zangurashvili condition `(**)` on injectivity of
constant interpretations in nontrivial ternary rings. -/
theorem satisfiesCondDoubleStar_ternaryRingVariety :
    SatisfiesCondDoubleStar ternaryRingVariety.{u} := by
  intro _ A hA hnt
  obtain ⟨inst, hstr⟩ := mem_ternaryRingVariety_iff.mp hA
  change Function.Injective (fun c : ternLang.Constants ↦
    @Language.Structure.funMap ternLang A.α A.str 0 c default)
  rw [← hstr]
  exact @constantMap_injective_of_nontrivial A.α inst hnt

/-- `trsVariety ternSigmaPrimeTrs` satisfies Samsonadze–Zangurashvili condition `(**)`. -/
theorem satisfiesCondDoubleStar_trsVariety_ternSigmaPrimeTrs :
    SatisfiesCondDoubleStar (trsVariety.{0, u} ternSigmaPrimeTrs) := by
  rw [trsVariety_ternSigmaPrimeTrs]
  exact satisfiesCondDoubleStar_ternaryRingVariety

private theorem not_nonVar_nonConst_of_var {l' : ternLang.Term ℕ} {v : ℕ}
    (hl' : IsSubterm l' (.var v)) (hnv : ∀ x : ℕ, l' ≠ .var x) : False :=
  hnv v (isSubterm_var_iff.mp hl')

private theorem not_nonVar_nonConst_of_zero {l' : ternLang.Term ℕ}
    (hl' : IsSubterm l' ternZeroTerm) (hnc : ∀ c : ternLang.Constants, l' ≠ c.term) : False := by
  rcases isSubterm_func_iff.mp hl' with rfl | ⟨i, _⟩
  · exact hnc 0 const_zero_term_eq.symm
  · exact Fin.elim0 i

private theorem not_nonVar_nonConst_of_one {l' : ternLang.Term ℕ}
    (hl' : IsSubterm l' ternOneTerm) (hnc : ∀ c : ternLang.Constants, l' ≠ c.term) : False := by
  rcases isSubterm_func_iff.mp hl' with rfl | ⟨i, _⟩
  · exact hnc 1 const_one_term_eq.symm
  · exact Fin.elim0 i

/-- `ternSigmaPrimeTrs` satisfies Samsonadze–Zangurashvili condition `(***)`. -/
theorem satisfiesCondTripleStar_ternSigmaPrimeTrs : SatisfiesCondTripleStar ternSigmaPrimeTrs := by
  intro lr hlr l' hsub hnv hnc
  have handleChild : ∀ {t : ternLang.Term ℕ}, IsSubterm l' t →
      ((∃ v, t = .var v) ∨ t = ternZeroTerm ∨ t = ternOneTerm) → False := by
    rintro t ht (⟨v, rfl⟩ | rfl | rfl)
    · exact not_nonVar_nonConst_of_var ht hnv
    · exact not_nonVar_nonConst_of_zero ht hnc
    · exact not_nonVar_nonConst_of_one ht hnc
  rcases mem_ternSigmaPrimeTrs_iff.mp hlr with ⟨ax, rfl⟩ | ⟨ax, rfl⟩
  · cases ax
    · rcases isSubterm_func_iff.mp hsub with rfl | ⟨i, hi⟩
      · rfl
      · fin_cases i
        · exact False.elim (not_nonVar_nonConst_of_zero hi hnc)
        · exact False.elim (not_nonVar_nonConst_of_var hi hnv)
        · exact False.elim (not_nonVar_nonConst_of_var hi hnv)
    · rcases isSubterm_func_iff.mp hsub with rfl | ⟨i, hi⟩
      · rfl
      · fin_cases i
        · exact False.elim (not_nonVar_nonConst_of_var hi hnv)
        · exact False.elim (not_nonVar_nonConst_of_zero hi hnc)
        · exact False.elim (not_nonVar_nonConst_of_var hi hnv)
    · rcases isSubterm_func_iff.mp hsub with rfl | ⟨i, hi⟩
      · rfl
      · fin_cases i
        · exact False.elim (not_nonVar_nonConst_of_one hi hnc)
        · exact False.elim (not_nonVar_nonConst_of_var hi hnv)
        · exact False.elim (not_nonVar_nonConst_of_zero hi hnc)
    · rcases isSubterm_func_iff.mp hsub with rfl | ⟨i, hi⟩
      · rfl
      · fin_cases i
        · exact False.elim (not_nonVar_nonConst_of_var hi hnv)
        · exact False.elim (not_nonVar_nonConst_of_one hi hnc)
        · exact False.elim (not_nonVar_nonConst_of_zero hi hnc)
    · rcases isSubterm_func_iff.mp hsub with rfl | ⟨i, hi⟩
      · rfl
      · fin_cases i
        · exact False.elim (not_nonVar_nonConst_of_var hi hnv)
        · exact False.elim (not_nonVar_nonConst_of_var hi hnv)
        · rcases isSubterm_func_iff.mp hi with rfl | ⟨j, hj⟩
          · change (ternOpTerm (.var 0) (.var 1) (.var 2)).varFinset =
              (rquotOpTerm (.var 0) (.var 1) (ternOpTerm (.var 0) (.var 1) (.var 2))).varFinset
            rw [varFinset_ternOpTerm, varFinset_rquotOpTerm, varFinset_ternOpTerm]
            ext z; simp [Term.varFinset]
          · fin_cases j <;> exact False.elim (not_nonVar_nonConst_of_var hj hnv)
    · rcases isSubterm_func_iff.mp hsub with rfl | ⟨i, hi⟩
      · rfl
      · fin_cases i
        · exact False.elim (not_nonVar_nonConst_of_var hi hnv)
        · exact False.elim (not_nonVar_nonConst_of_var hi hnv)
        · rcases isSubterm_func_iff.mp hi with rfl | ⟨j, hj⟩
          · change (rquotOpTerm (.var 0) (.var 1) (.var 2)).varFinset =
              (ternOpTerm (.var 0) (.var 1) (rquotOpTerm (.var 0) (.var 1) (.var 2))).varFinset
            rw [varFinset_rquotOpTerm, varFinset_ternOpTerm, varFinset_rquotOpTerm]
            ext z; simp [Term.varFinset]
          · fin_cases j <;> exact False.elim (not_nonVar_nonConst_of_var hj hnv)
  · cases ax <;>
    · rcases isSubterm_func_iff.mp hsub with rfl | ⟨i, hi⟩
      · rfl
      · fin_cases i <;>
          exact False.elim (handleChild hi (by simp))

/-- Strong normalization (termination) of `TrsStep ternSigmaPrimeTrs` over every variable type `α`,
deduced from condition `(*)`. -/
theorem isTerminating_trsStep_ternSigmaPrimeTrs {α : Type*} :
    Relation.IsTerminating (TrsStep ternSigmaPrimeTrs (α := α)) :=
  isTerminating_trsStep satisfiesCondStar_ternSigmaPrimeTrs

section CriticalPairsOfSigma

private theorem isNormalForm_trsStep_of_size_one {R : Set (ternLang.Term ℕ × ternLang.Term ℕ)}
    (hstar : SatisfiesCondStar R) {α : Type*} {t : ternLang.Term α} (hsz : termSize t = 1) :
    Relation.IsNormalForm (TrsStep R) t := by
  intro u hu
  have hlt := termSize_lt_of_trsStep hstar hu
  have hpos := termSize_pos u
  omega

private theorem isNormalForm_ternSigmaTrs_rquot_size_one {a b c : ternLang.Term ℕ}
    (ha : termSize a = 1) (hb : termSize b = 1) (hc : termSize c = 1) :
    Relation.IsNormalForm (TrsStep ternSigmaTrs) (rquotOpTerm a b c) := by
  intro u hu
  generalize heq : rquotOpTerm a b c = t₀ at hu
  cases hu with
  | @root l r hlr σ =>
    obtain ⟨ax, hax⟩ := mem_ternSigmaTrs_iff.mp hlr
    cases ax <;> simp only [sigmaRule, Prod.mk.injEq] at hax <;> rcases hax with ⟨rfl, rfl⟩
    · simp at heq
    · simp at heq
    · simp at heq
    · simp at heq
    · simp only [subst_rquotOpTerm, subst_ternOpTerm, Term.subst, rquotOpTerm_inj] at heq
      have hsz := congrArg termSize heq.2.2
      rw [hc, termSize_ternOpTerm] at hsz
      have := termSize_pos (σ 0); omega
    · simp at heq
  | @cong _ f ts k s' hstep =>
    rw [rquotOpTerm_eq_func_iff] at heq
    rcases heq with ⟨rfl, -, hts⟩
    obtain rfl : ![a, b, c] = ts := eq_of_heq hts
    fin_cases k
    · exact isNormalForm_trsStep_of_size_one satisfiesCondStar_ternSigmaTrs ha s' hstep
    · exact isNormalForm_trsStep_of_size_one satisfiesCondStar_ternSigmaTrs hb s' hstep
    · exact isNormalForm_trsStep_of_size_one satisfiesCondStar_ternSigmaTrs hc s' hstep

private theorem cong_rquot_arg2 {R : Set (ternLang.Term ℕ × ternLang.Term ℕ)} {α : Type*}
    (a b : ternLang.Term α) {c c' : ternLang.Term α} (hc : TrsStep R c c') :
    TrsStep R (rquotOpTerm a b c) (rquotOpTerm a b c') := by
  have hupd : Function.update (![a, b, c] : Fin 3 → ternLang.Term α) 2 c' = ![a, b, c'] := by
    ext i; fin_cases i <;> rfl
  simpa only [rquotOpTerm_def, hupd] using TrsStep.cong TernFunc.rquot ![a, b, c] 2 hc

private theorem root_ternSigmaTrs_rquotTern {α : Type*} (a b c : ternLang.Term α) :
    TrsStep ternSigmaTrs (rquotOpTerm a b (ternOpTerm a b c)) c := by
  let σ : ℕ → ternLang.Term α := fun | 0 => a | 1 => b | _ => c
  have hmem : sigmaRule .rquotTern ∈ ternSigmaTrs := mem_ternSigmaTrs_iff.mpr ⟨.rquotTern, rfl⟩
  simpa [sigmaRule, σ, Term.subst] using TrsStep.root hmem σ

/-- First critical overlap `q(0, x₀, t(0, x₀, x₁))` of `ternSigmaTrs`: steps in one step to both
`x₁` and `q(0, x₀, x₁)`, which are not joinable under `TrsStep ternSigmaTrs`. -/
theorem not_joinable_ternSigmaTrs_zeroRquot :
    TrsStep ternSigmaTrs
      (rquotOpTerm ternZeroTerm (.var 0) (ternOpTerm ternZeroTerm (.var 0) (.var 1))) (.var 1) ∧
    TrsStep ternSigmaTrs
      (rquotOpTerm ternZeroTerm (.var 0) (ternOpTerm ternZeroTerm (.var 0) (.var 1)))
      (rquotOpTerm ternZeroTerm (.var 0) (.var 1)) ∧
    ¬ Relation.Joinable (TrsStep ternSigmaTrs)
      (.var 1 : ternLang.Term ℕ) (rquotOpTerm ternZeroTerm (.var 0) (.var 1)) := by
  refine ⟨root_ternSigmaTrs_rquotTern _ _ _, cong_rquot_arg2 _ _ ?_, fun hj ↦ ?_⟩
  · let σ : ℕ → ternLang.Term ℕ := fun | 0 => .var 0 | _ => .var 1
    have hmem : sigmaRule .zeroTern ∈ ternSigmaTrs := mem_ternSigmaTrs_iff.mpr ⟨.zeroTern, rfl⟩
    simpa [sigmaRule, σ, Term.subst] using TrsStep.root hmem σ
  · have heq := Relation.eq_of_joinable_of_isNormalForm hj
      (isNormalForm_trsStep_of_size_one satisfiesCondStar_ternSigmaTrs rfl)
      (isNormalForm_ternSigmaTrs_rquot_size_one termSize_ternZeroTerm rfl rfl)
    simp at heq

/-- Second critical overlap `q(x₀, 0, t(x₀, 0, x₁))` of `ternSigmaTrs`: steps in one step to both
`x₁` and `q(x₀, 0, x₁)`, which are not joinable under `TrsStep ternSigmaTrs`. -/
theorem not_joinable_ternSigmaTrs_rquotZero :
    TrsStep ternSigmaTrs
      (rquotOpTerm (.var 0) ternZeroTerm (ternOpTerm (.var 0) ternZeroTerm (.var 1))) (.var 1) ∧
    TrsStep ternSigmaTrs
      (rquotOpTerm (.var 0) ternZeroTerm (ternOpTerm (.var 0) ternZeroTerm (.var 1)))
      (rquotOpTerm (.var 0) ternZeroTerm (.var 1)) ∧
    ¬ Relation.Joinable (TrsStep ternSigmaTrs)
      (.var 1 : ternLang.Term ℕ) (rquotOpTerm (.var 0) ternZeroTerm (.var 1)) := by
  refine ⟨root_ternSigmaTrs_rquotTern _ _ _, cong_rquot_arg2 _ _ ?_, fun hj ↦ ?_⟩
  · let σ : ℕ → ternLang.Term ℕ := fun | 0 => .var 0 | _ => .var 1
    have hmem : sigmaRule .ternZero ∈ ternSigmaTrs := mem_ternSigmaTrs_iff.mpr ⟨.ternZero, rfl⟩
    simpa [sigmaRule, σ, Term.subst] using TrsStep.root hmem σ
  · have heq := Relation.eq_of_joinable_of_isNormalForm hj
      (isNormalForm_trsStep_of_size_one satisfiesCondStar_ternSigmaTrs rfl)
      (isNormalForm_ternSigmaTrs_rquot_size_one rfl termSize_ternZeroTerm rfl)
    simp at heq

/-- Third critical overlap `q(1, x₀, t(1, x₀, 0))` of `ternSigmaTrs`: steps in one step to both
`0` and `q(1, x₀, x₀)`, which are not joinable under `TrsStep ternSigmaTrs`. -/
theorem not_joinable_ternSigmaTrs_oneRquotSelf :
    TrsStep ternSigmaTrs
      (rquotOpTerm ternOneTerm (.var 0) (ternOpTerm ternOneTerm (.var 0) ternZeroTerm))
      ternZeroTerm ∧
    TrsStep ternSigmaTrs
      (rquotOpTerm ternOneTerm (.var 0) (ternOpTerm ternOneTerm (.var 0) ternZeroTerm))
      (rquotOpTerm ternOneTerm (.var 0) (.var 0)) ∧
    ¬ Relation.Joinable (TrsStep ternSigmaTrs)
      (ternZeroTerm : ternLang.Term ℕ) (rquotOpTerm ternOneTerm (.var 0) (.var 0)) := by
  refine ⟨root_ternSigmaTrs_rquotTern _ _ _, cong_rquot_arg2 _ _ ?_, fun hj ↦ ?_⟩
  · let σ : ℕ → ternLang.Term ℕ := fun _ ↦ .var 0
    have hmem : sigmaRule .oneTernZero ∈ ternSigmaTrs :=
      mem_ternSigmaTrs_iff.mpr ⟨.oneTernZero, rfl⟩
    simpa [sigmaRule, σ, Term.subst] using TrsStep.root hmem σ
  · have heq := Relation.eq_of_joinable_of_isNormalForm hj
      (isNormalForm_trsStep_of_size_one satisfiesCondStar_ternSigmaTrs termSize_ternZeroTerm)
      (isNormalForm_ternSigmaTrs_rquot_size_one termSize_ternOneTerm rfl rfl)
    simp at heq

/-- Fourth critical overlap `q(x₀, 1, t(x₀, 1, 0))` of `ternSigmaTrs`: steps in one step to both
`0` and `q(x₀, 1, x₀)`, which are not joinable under `TrsStep ternSigmaTrs`. -/
theorem not_joinable_ternSigmaTrs_rquotOneSelf :
    TrsStep ternSigmaTrs
      (rquotOpTerm (.var 0) ternOneTerm (ternOpTerm (.var 0) ternOneTerm ternZeroTerm))
      ternZeroTerm ∧
    TrsStep ternSigmaTrs
      (rquotOpTerm (.var 0) ternOneTerm (ternOpTerm (.var 0) ternOneTerm ternZeroTerm))
      (rquotOpTerm (.var 0) ternOneTerm (.var 0)) ∧
    ¬ Relation.Joinable (TrsStep ternSigmaTrs)
      (ternZeroTerm : ternLang.Term ℕ) (rquotOpTerm (.var 0) ternOneTerm (.var 0)) := by
  refine ⟨root_ternSigmaTrs_rquotTern _ _ _, cong_rquot_arg2 _ _ ?_, fun hj ↦ ?_⟩
  · let σ : ℕ → ternLang.Term ℕ := fun _ ↦ .var 0
    have hmem : sigmaRule .ternOneZero ∈ ternSigmaTrs :=
      mem_ternSigmaTrs_iff.mpr ⟨.ternOneZero, rfl⟩
    simpa [sigmaRule, σ, Term.subst] using TrsStep.root hmem σ
  · have heq := Relation.eq_of_joinable_of_isNormalForm hj
      (isNormalForm_trsStep_of_size_one satisfiesCondStar_ternSigmaTrs termSize_ternZeroTerm)
      (isNormalForm_ternSigmaTrs_rquot_size_one rfl termSize_ternOneTerm rfl)
    simp at heq

/-- Prior to adjoining the four derived right-quotient rules, `TrsStep ternSigmaTrs` over `ℕ` is
not confluent. -/
theorem not_isConfluent_trsStep_ternSigmaTrs :
    ¬ Relation.IsConfluent (TrsStep ternSigmaTrs (α := ℕ)) := by
  intro hconf
  obtain ⟨hs₁, hs₂, hnj⟩ := not_joinable_ternSigmaTrs_zeroRquot
  exact hnj (hconf.isLocallyConfluent _ _ _ hs₁ hs₂)

end CriticalPairsOfSigma

/-! ### Confluence of `(ternLang, ternSigmaPrimeTrs)` -/

section ConfluenceProof

private inductive TernPrimeRoot {α : Type*} : ternLang.Term α → ternLang.Term α → Prop
  | zeroTern (x y : ternLang.Term α) :
      TernPrimeRoot (ternOpTerm ternZeroTerm x y) y
  | ternZero (x y : ternLang.Term α) :
      TernPrimeRoot (ternOpTerm x ternZeroTerm y) y
  | oneTernZero (x : ternLang.Term α) :
      TernPrimeRoot (ternOpTerm ternOneTerm x ternZeroTerm) x
  | ternOneZero (x : ternLang.Term α) :
      TernPrimeRoot (ternOpTerm x ternOneTerm ternZeroTerm) x
  | ternRquot (x y z : ternLang.Term α) :
      TernPrimeRoot (ternOpTerm x y (rquotOpTerm x y z)) z
  | rquotTern (x y z : ternLang.Term α) :
      TernPrimeRoot (rquotOpTerm x y (ternOpTerm x y z)) z
  | zeroRquot (x y : ternLang.Term α) :
      TernPrimeRoot (rquotOpTerm ternZeroTerm x y) y
  | rquotZero (x y : ternLang.Term α) :
      TernPrimeRoot (rquotOpTerm x ternZeroTerm y) y
  | oneRquotSelf (x : ternLang.Term α) :
      TernPrimeRoot (rquotOpTerm ternOneTerm x x) ternZeroTerm
  | rquotOneSelf (x : ternLang.Term α) :
      TernPrimeRoot (rquotOpTerm x ternOneTerm x) ternZeroTerm

private theorem trsStep_of_ternPrimeRoot {α : Type*} {t u : ternLang.Term α}
    (h : TernPrimeRoot t u) : TrsStep ternSigmaPrimeTrs t u := by
  induction h with
  | zeroTern x y =>
    let σ : ℕ → ternLang.Term α := fun | 0 => x | _ => y
    exact by
      simpa [sigmaRule, σ, Term.subst] using
        TrsStep.root (mem_ternSigmaPrimeTrs_iff.mpr (Or.inl ⟨.zeroTern, rfl⟩)) σ
  | ternZero x y =>
    let σ : ℕ → ternLang.Term α := fun | 0 => x | _ => y
    exact by
      simpa [sigmaRule, σ, Term.subst] using
        TrsStep.root (mem_ternSigmaPrimeTrs_iff.mpr (Or.inl ⟨.ternZero, rfl⟩)) σ
  | oneTernZero x =>
    let σ : ℕ → ternLang.Term α := fun _ ↦ x
    exact by
      simpa [sigmaRule, σ, Term.subst] using
        TrsStep.root (mem_ternSigmaPrimeTrs_iff.mpr (Or.inl ⟨.oneTernZero, rfl⟩)) σ
  | ternOneZero x =>
    let σ : ℕ → ternLang.Term α := fun _ ↦ x
    exact by
      simpa [sigmaRule, σ, Term.subst] using
        TrsStep.root (mem_ternSigmaPrimeTrs_iff.mpr (Or.inl ⟨.ternOneZero, rfl⟩)) σ
  | ternRquot x y z =>
    let σ : ℕ → ternLang.Term α := fun | 0 => x | 1 => y | _ => z
    exact by
      simpa [sigmaRule, σ, Term.subst] using
        TrsStep.root (mem_ternSigmaPrimeTrs_iff.mpr (Or.inl ⟨.ternRquot, rfl⟩)) σ
  | rquotTern x y z =>
    let σ : ℕ → ternLang.Term α := fun | 0 => x | 1 => y | _ => z
    exact by
      simpa [sigmaRule, σ, Term.subst] using
        TrsStep.root (mem_ternSigmaPrimeTrs_iff.mpr (Or.inl ⟨.rquotTern, rfl⟩)) σ
  | zeroRquot x y =>
    let σ : ℕ → ternLang.Term α := fun | 0 => x | _ => y
    exact by
      simpa [derivedRule, σ, Term.subst] using
        TrsStep.root (mem_ternSigmaPrimeTrs_iff.mpr (Or.inr ⟨.zeroRquot, rfl⟩)) σ
  | rquotZero x y =>
    let σ : ℕ → ternLang.Term α := fun | 0 => x | _ => y
    exact by
      simpa [derivedRule, σ, Term.subst] using
        TrsStep.root (mem_ternSigmaPrimeTrs_iff.mpr (Or.inr ⟨.rquotZero, rfl⟩)) σ
  | oneRquotSelf x =>
    let σ : ℕ → ternLang.Term α := fun _ ↦ x
    exact by
      simpa [derivedRule, σ, Term.subst] using
        TrsStep.root (mem_ternSigmaPrimeTrs_iff.mpr (Or.inr ⟨.oneRquotSelf, rfl⟩)) σ
  | rquotOneSelf x =>
    let σ : ℕ → ternLang.Term α := fun _ ↦ x
    exact by
      simpa [derivedRule, σ, Term.subst] using
        TrsStep.root (mem_ternSigmaPrimeTrs_iff.mpr (Or.inr ⟨.rquotOneSelf, rfl⟩)) σ

private theorem ternPrimeRoot_of_mem_subst {α : Type*} {l r : ternLang.Term ℕ}
    (hlr : (l, r) ∈ ternSigmaPrimeTrs) (σ : ℕ → ternLang.Term α) :
    TernPrimeRoot (l.subst σ) (r.subst σ) := by
  rcases mem_ternSigmaPrimeTrs_iff.mp hlr with ⟨ax, hax⟩ | ⟨ax, hax⟩
  · cases ax <;> simp only [sigmaRule, Prod.mk.injEq] at hax <;> rcases hax with ⟨rfl, rfl⟩ <;>
      simp only [subst_ternOpTerm, subst_rquotOpTerm, subst_ternZeroTerm, subst_ternOneTerm,
        Term.subst]
    exacts [.zeroTern _ _, .ternZero _ _, .oneTernZero _, .ternOneZero _, .rquotTern _ _ _,
      .ternRquot _ _ _]
  · cases ax <;> simp only [derivedRule, Prod.mk.injEq] at hax <;> rcases hax with ⟨rfl, rfl⟩ <;>
      simp only [subst_rquotOpTerm, subst_ternZeroTerm, subst_ternOneTerm, Term.subst]
    exacts [.zeroRquot _ _, .rquotZero _ _, .oneRquotSelf _, .rquotOneSelf _]

private theorem cong_ternOp_0 {α : Type*} {a a' : ternLang.Term α} (b c : ternLang.Term α)
    (ha : TrsStep ternSigmaPrimeTrs a a') :
    TrsStep ternSigmaPrimeTrs (ternOpTerm a b c) (ternOpTerm a' b c) := by
  have hupd : Function.update (![a, b, c] : Fin 3 → ternLang.Term α) 0 a' = ![a', b, c] := by
    ext i; fin_cases i <;> rfl
  simpa only [ternOpTerm_def, hupd] using TrsStep.cong TernFunc.tern ![a, b, c] 0 ha

private theorem cong_ternOp_1 {α : Type*} (a : ternLang.Term α) {b b' : ternLang.Term α}
    (c : ternLang.Term α) (hb : TrsStep ternSigmaPrimeTrs b b') :
    TrsStep ternSigmaPrimeTrs (ternOpTerm a b c) (ternOpTerm a b' c) := by
  have hupd : Function.update (![a, b, c] : Fin 3 → ternLang.Term α) 1 b' = ![a, b', c] := by
    ext i; fin_cases i <;> rfl
  simpa only [ternOpTerm_def, hupd] using TrsStep.cong TernFunc.tern ![a, b, c] 1 hb

private theorem cong_ternOp_2 {α : Type*} (a b : ternLang.Term α) {c c' : ternLang.Term α}
    (hc : TrsStep ternSigmaPrimeTrs c c') :
    TrsStep ternSigmaPrimeTrs (ternOpTerm a b c) (ternOpTerm a b c') := by
  have hupd : Function.update (![a, b, c] : Fin 3 → ternLang.Term α) 2 c' = ![a, b, c'] := by
    ext i; fin_cases i <;> rfl
  simpa only [ternOpTerm_def, hupd] using TrsStep.cong TernFunc.tern ![a, b, c] 2 hc

private theorem cong_rquotOp_0 {α : Type*} {a a' : ternLang.Term α} (b c : ternLang.Term α)
    (ha : TrsStep ternSigmaPrimeTrs a a') :
    TrsStep ternSigmaPrimeTrs (rquotOpTerm a b c) (rquotOpTerm a' b c) := by
  have hupd : Function.update (![a, b, c] : Fin 3 → ternLang.Term α) 0 a' = ![a', b, c] := by
    ext i; fin_cases i <;> rfl
  simpa only [rquotOpTerm_def, hupd] using TrsStep.cong TernFunc.rquot ![a, b, c] 0 ha

private theorem cong_rquotOp_1 {α : Type*} (a : ternLang.Term α) {b b' : ternLang.Term α}
    (c : ternLang.Term α) (hb : TrsStep ternSigmaPrimeTrs b b') :
    TrsStep ternSigmaPrimeTrs (rquotOpTerm a b c) (rquotOpTerm a b' c) := by
  have hupd : Function.update (![a, b, c] : Fin 3 → ternLang.Term α) 1 b' = ![a, b', c] := by
    ext i; fin_cases i <;> rfl
  simpa only [rquotOpTerm_def, hupd] using TrsStep.cong TernFunc.rquot ![a, b, c] 1 hb

private theorem cong_rquotOp_2 {α : Type*} (a b : ternLang.Term α) {c c' : ternLang.Term α}
    (hc : TrsStep ternSigmaPrimeTrs c c') :
    TrsStep ternSigmaPrimeTrs (rquotOpTerm a b c) (rquotOpTerm a b c') :=
  cong_rquot_arg2 a b hc

private theorem trsStep_decomp {α : Type*} {t u : ternLang.Term α}
    (h : TrsStep ternSigmaPrimeTrs t u) :
    TernPrimeRoot t u ∨
      ∃ (n : ℕ) (f : ternLang.Functions n) (ts : Fin n → ternLang.Term α) (k : Fin n)
        (s' : ternLang.Term α),
        t = .func f ts ∧ u = .func f (Function.update ts k s') ∧
          TrsStep ternSigmaPrimeTrs (ts k) s' := by
  cases h with
  | root hlr σ => exact Or.inl (ternPrimeRoot_of_mem_subst hlr σ)
  | cong f ts k hs => exact Or.inr ⟨_, f, ts, k, _, rfl, rfl, hs⟩

private theorem joinable_root_root {α : Type*} {t u₁ u₂ : ternLang.Term α}
    (h₁ : TernPrimeRoot t u₁) (h₂ : TernPrimeRoot t u₂) :
    Relation.Joinable (TrsStep ternSigmaPrimeTrs) u₁ u₂ := by
  generalize heq : t = t₀ at h₂
  cases h₁ <;> cases h₂ <;>
    try exact False.elim (ternOpTerm_ne_rquotOpTerm heq)
  all_goals
    try exact False.elim (rquotOpTerm_ne_ternOpTerm heq)
  all_goals
    simp only [ternOpTerm_inj, rquotOpTerm_inj] at heq
    rcases heq with ⟨h0, h1, h2⟩
  · subst h1 h2; exact .refl _ _
  · subst h2; exact .refl _ _
  · exfalso; simp at h0
  · subst h0 h2; exact .refl _ _
  · subst h0 h1 h2
    exact ⟨_, .single (trsStep_of_ternPrimeRoot (.zeroRquot _ _)), .refl⟩
  · subst h2; exact .refl _ _
  · subst h2; exact .refl _ _
  · subst h1 h2; exact .refl _ _
  · exfalso; simp at h1
  · subst h0 h1 h2
    exact ⟨_, .single (trsStep_of_ternPrimeRoot (.rquotZero _ _)), .refl⟩
  · exfalso; simp at h0
  · subst h1 h2; exact .refl _ _
  · subst h1; exact .refl _ _
  · subst h0 h1; exact .refl _ _
  · exfalso; simp at h2
  · subst h0 h2; exact .refl _ _
  · exfalso; simp at h1
  · subst h0 h1; exact .refl _ _
  · subst h0; exact .refl _ _
  · exfalso; simp at h2
  · subst h0 h1 h2
    exact ⟨_, .refl, .single (trsStep_of_ternPrimeRoot (.zeroRquot _ _))⟩
  · subst h0 h1 h2
    exact ⟨_, .refl, .single (trsStep_of_ternPrimeRoot (.rquotZero _ _))⟩
  · exfalso; simp at h2
  · exfalso; simp at h2
  · rw [h2.2.2]; exact .refl _ _
  · rw [h2.2.2]; exact .refl _ _
  · subst h0 h1 h2
    exact ⟨_, .refl, .single (trsStep_of_ternPrimeRoot (.zeroTern _ _))⟩
  · subst h0 h1 h2
    exact ⟨_, .refl, .single (trsStep_of_ternPrimeRoot (.ternZero _ _))⟩
  · exfalso
    have hsz := congrArg termSize h2
    rw [← h1, termSize_ternOpTerm] at hsz; omega
  · exfalso
    have hsz := congrArg termSize h2
    rw [← h0, termSize_ternOpTerm] at hsz; omega
  · subst h0 h1 h2
    exact ⟨_, .single (trsStep_of_ternPrimeRoot (.zeroTern _ _)), .refl⟩
  · subst h1 h2; exact .refl _ _
  · subst h2; exact .refl _ _
  · exfalso; simp at h0
  · subst h0 h2; exact .refl _ _
  · subst h0 h1 h2
    exact ⟨_, .single (trsStep_of_ternPrimeRoot (.ternZero _ _)), .refl⟩
  · subst h2; exact .refl _ _
  · subst h2; exact .refl _ _
  · subst h1 h2; exact .refl _ _
  · exfalso; simp at h1
  · exfalso
    have hsz := congrArg termSize h2
    rw [h1, termSize_ternOpTerm] at hsz; omega
  · exfalso; simp at h0
  · subst h1 h2; exact .refl _ _
  · exact .refl _ _
  · exact .refl _ _
  · exfalso
    have hsz := congrArg termSize h2
    rw [h0, termSize_ternOpTerm] at hsz; omega
  · subst h0 h2; exact .refl _ _
  · exfalso; simp at h1
  · exact .refl _ _
  · exact .refl _ _

private theorem no_step_ternZeroTerm {α : Type*} {s : ternLang.Term α}
    (hs : TrsStep ternSigmaPrimeTrs ternZeroTerm s) : False :=
  isNormalForm_trsStep_of_size_one satisfiesCondStar_ternSigmaPrimeTrs termSize_ternZeroTerm s hs

private theorem no_step_ternOneTerm {α : Type*} {s : ternLang.Term α}
    (hs : TrsStep ternSigmaPrimeTrs ternOneTerm s) : False :=
  isNormalForm_trsStep_of_size_one satisfiesCondStar_ternSigmaPrimeTrs termSize_ternOneTerm s hs

private theorem ternOp_cong_cases {α : Type*} {a b c : ternLang.Term α}
    {n : ℕ} {f : ternLang.Functions n} {ts : Fin n → ternLang.Term α} {k : Fin n}
    {s' : ternLang.Term α} (ht : ternOpTerm a b c = .func f ts)
    (hs : TrsStep ternSigmaPrimeTrs (ts k) s') :
    (TrsStep ternSigmaPrimeTrs a s' ∧
        Term.func f (Function.update ts k s') = ternOpTerm s' b c) ∨
      (TrsStep ternSigmaPrimeTrs b s' ∧
        Term.func f (Function.update ts k s') = ternOpTerm a s' c) ∨
      (TrsStep ternSigmaPrimeTrs c s' ∧
        Term.func f (Function.update ts k s') = ternOpTerm a b s') := by
  rw [ternOpTerm_eq_func_iff] at ht
  rcases ht with ⟨rfl, hfn, hts⟩
  obtain rfl : (TernFunc.tern : ternLang.Functions 3) = f := eq_of_heq hfn
  obtain rfl : ![a, b, c] = ts := eq_of_heq hts
  fin_cases k
  · exact Or.inl ⟨hs, congrArg (Term.func (L := ternLang) (α := α) TernFunc.tern)
      (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)⟩
  · exact Or.inr (Or.inl ⟨hs, congrArg (Term.func (L := ternLang) (α := α) TernFunc.tern)
      (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)⟩)
  · exact Or.inr (Or.inr ⟨hs, congrArg (Term.func (L := ternLang) (α := α) TernFunc.tern)
      (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)⟩)

private theorem rquotOp_cong_cases {α : Type*} {a b c : ternLang.Term α}
    {n : ℕ} {f : ternLang.Functions n} {ts : Fin n → ternLang.Term α} {k : Fin n}
    {s' : ternLang.Term α} (ht : rquotOpTerm a b c = .func f ts)
    (hs : TrsStep ternSigmaPrimeTrs (ts k) s') :
    (TrsStep ternSigmaPrimeTrs a s' ∧
        Term.func f (Function.update ts k s') = rquotOpTerm s' b c) ∨
      (TrsStep ternSigmaPrimeTrs b s' ∧
        Term.func f (Function.update ts k s') = rquotOpTerm a s' c) ∨
      (TrsStep ternSigmaPrimeTrs c s' ∧
        Term.func f (Function.update ts k s') = rquotOpTerm a b s') := by
  rw [rquotOpTerm_eq_func_iff] at ht
  rcases ht with ⟨rfl, hfn, hts⟩
  obtain rfl : (TernFunc.rquot : ternLang.Functions 3) = f := eq_of_heq hfn
  obtain rfl : ![a, b, c] = ts := eq_of_heq hts
  fin_cases k
  · exact Or.inl ⟨hs, congrArg (Term.func (L := ternLang) (α := α) TernFunc.rquot)
      (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)⟩
  · exact Or.inr (Or.inl ⟨hs, congrArg (Term.func (L := ternLang) (α := α) TernFunc.rquot)
      (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)⟩)
  · exact Or.inr (Or.inr ⟨hs, congrArg (Term.func (L := ternLang) (α := α) TernFunc.rquot)
      (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)⟩)

private theorem joinable_ternRquot_arg2 {α : Type*} (x y z : ternLang.Term α) {s' : ternLang.Term α}
    (hs : TrsStep ternSigmaPrimeTrs (rquotOpTerm x y z) s') :
    Relation.Joinable (TrsStep ternSigmaPrimeTrs) z (ternOpTerm x y s') := by
  rcases trsStep_decomp hs with hroot | ⟨n, f, ts, k, w', ht, rfl, hw⟩
  · clear hs
    generalize heq : rquotOpTerm x y z = q₀ at hroot
    induction hroot with
    | zeroTern | ternZero | oneTernZero | ternOneZero | ternRquot =>
      simp at heq
    | rquotTern _ _ _ =>
      simp only [rquotOpTerm_inj] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact .refl _ _
    | zeroRquot _ _ =>
      simp only [rquotOpTerm_inj] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨_, .refl, .single (trsStep_of_ternPrimeRoot (.zeroTern _ _))⟩
    | rquotZero _ _ =>
      simp only [rquotOpTerm_inj] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨_, .refl, .single (trsStep_of_ternPrimeRoot (.ternZero _ _))⟩
    | oneRquotSelf _ =>
      simp only [rquotOpTerm_inj] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨_, .refl, .single (trsStep_of_ternPrimeRoot (.oneTernZero _))⟩
    | rquotOneSelf _ =>
      simp only [rquotOpTerm_inj] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨_, .refl, .single (trsStep_of_ternPrimeRoot (.ternOneZero _))⟩
  · rcases rquotOp_cong_cases ht hw with ⟨hx, hupd⟩ | ⟨hy, hupd⟩ | ⟨hz, hupd⟩
    · rw [hupd]
      exact ⟨z, .refl,
        Relation.ReflTransGen.head (cong_ternOp_0 _ _ hx)
          (.single (trsStep_of_ternPrimeRoot (.ternRquot w' y z)))⟩
    · rw [hupd]
      exact ⟨z, .refl,
        Relation.ReflTransGen.head (cong_ternOp_1 _ _ hy)
          (.single (trsStep_of_ternPrimeRoot (.ternRquot x w' z)))⟩
    · rw [hupd]
      exact ⟨w', .single hz, .single (trsStep_of_ternPrimeRoot (.ternRquot x y w'))⟩

private theorem joinable_rquotTern_arg2 {α : Type*} (x y z : ternLang.Term α) {s' : ternLang.Term α}
    (hs : TrsStep ternSigmaPrimeTrs (ternOpTerm x y z) s') :
    Relation.Joinable (TrsStep ternSigmaPrimeTrs) z (rquotOpTerm x y s') := by
  rcases trsStep_decomp hs with hroot | ⟨n, f, ts, k, w', ht, rfl, hw⟩
  · clear hs
    generalize heq : ternOpTerm x y z = t₀ at hroot
    induction hroot with
    | rquotTern | zeroRquot | rquotZero | oneRquotSelf | rquotOneSelf =>
      simp at heq
    | zeroTern _ _ =>
      simp only [ternOpTerm_inj] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨_, .refl, .single (trsStep_of_ternPrimeRoot (.zeroRquot _ _))⟩
    | ternZero _ _ =>
      simp only [ternOpTerm_inj] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨_, .refl, .single (trsStep_of_ternPrimeRoot (.rquotZero _ _))⟩
    | oneTernZero _ =>
      simp only [ternOpTerm_inj] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨ternZeroTerm, .refl, .single (trsStep_of_ternPrimeRoot (.oneRquotSelf _))⟩
    | ternOneZero _ =>
      simp only [ternOpTerm_inj] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨ternZeroTerm, .refl, .single (trsStep_of_ternPrimeRoot (.rquotOneSelf _))⟩
    | ternRquot _ _ _ =>
      simp only [ternOpTerm_inj] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact .refl _ _
  · rcases ternOp_cong_cases ht hw with ⟨hx, hupd⟩ | ⟨hy, hupd⟩ | ⟨hz, hupd⟩
    · rw [hupd]
      exact ⟨z, .refl,
        Relation.ReflTransGen.head (cong_rquotOp_0 _ _ hx)
          (.single (trsStep_of_ternPrimeRoot (.rquotTern w' y z)))⟩
    · rw [hupd]
      exact ⟨z, .refl,
        Relation.ReflTransGen.head (cong_rquotOp_1 _ _ hy)
          (.single (trsStep_of_ternPrimeRoot (.rquotTern x w' z)))⟩
    · rw [hupd]
      exact ⟨w', .single hz, .single (trsStep_of_ternPrimeRoot (.rquotTern x y w'))⟩

private theorem joinable_root_cong {α : Type*} {t u₁ : ternLang.Term α}
    (hroot : TernPrimeRoot t u₁) {n : ℕ} (f : ternLang.Functions n) (ts : Fin n → ternLang.Term α)
    (k : Fin n) {s' : ternLang.Term α} (ht : t = .func f ts)
    (hs : TrsStep ternSigmaPrimeTrs (ts k) s') :
    Relation.Joinable (TrsStep ternSigmaPrimeTrs) u₁ (.func f (Function.update ts k s')) := by
  induction hroot with
  | zeroTern x y =>
    rcases ternOp_cong_cases ht hs with ⟨h0, _⟩ | ⟨_, hupd⟩ | ⟨hy, hupd⟩
    · exact False.elim (no_step_ternZeroTerm h0)
    · rw [hupd]; exact ⟨y, .refl, .single (trsStep_of_ternPrimeRoot (.zeroTern s' y))⟩
    · rw [hupd]; exact ⟨s', .single hy, .single (trsStep_of_ternPrimeRoot (.zeroTern x s'))⟩
  | ternZero x y =>
    rcases ternOp_cong_cases ht hs with ⟨_, hupd⟩ | ⟨h0, _⟩ | ⟨hy, hupd⟩
    · rw [hupd]; exact ⟨y, .refl, .single (trsStep_of_ternPrimeRoot (.ternZero s' y))⟩
    · exact False.elim (no_step_ternZeroTerm h0)
    · rw [hupd]; exact ⟨s', .single hy, .single (trsStep_of_ternPrimeRoot (.ternZero x s'))⟩
  | oneTernZero x =>
    rcases ternOp_cong_cases ht hs with ⟨h1, _⟩ | ⟨hx, hupd⟩ | ⟨h0, _⟩
    · exact False.elim (no_step_ternOneTerm h1)
    · rw [hupd]; exact ⟨s', .single hx, .single (trsStep_of_ternPrimeRoot (.oneTernZero s'))⟩
    · exact False.elim (no_step_ternZeroTerm h0)
  | ternOneZero x =>
    rcases ternOp_cong_cases ht hs with ⟨hx, hupd⟩ | ⟨h1, _⟩ | ⟨h0, _⟩
    · rw [hupd]; exact ⟨s', .single hx, .single (trsStep_of_ternPrimeRoot (.ternOneZero s'))⟩
    · exact False.elim (no_step_ternOneTerm h1)
    · exact False.elim (no_step_ternZeroTerm h0)
  | ternRquot x y z =>
    rcases ternOp_cong_cases ht hs with ⟨hx, hupd⟩ | ⟨hy, hupd⟩ | ⟨hc, hupd⟩
    · rw [hupd]
      exact ⟨z, .refl,
        Relation.ReflTransGen.head (cong_ternOp_2 s' y (cong_rquotOp_0 y z hx))
          (.single (trsStep_of_ternPrimeRoot (.ternRquot s' y z)))⟩
    · rw [hupd]
      exact ⟨z, .refl,
        Relation.ReflTransGen.head (cong_ternOp_2 x s' (cong_rquotOp_1 x z hy))
          (.single (trsStep_of_ternPrimeRoot (.ternRquot x s' z)))⟩
    · rw [hupd]; exact joinable_ternRquot_arg2 x y z hc
  | rquotTern x y z =>
    rcases rquotOp_cong_cases ht hs with ⟨hx, hupd⟩ | ⟨hy, hupd⟩ | ⟨hc, hupd⟩
    · rw [hupd]
      exact ⟨z, .refl,
        Relation.ReflTransGen.head (cong_rquotOp_2 s' y (cong_ternOp_0 y z hx))
          (.single (trsStep_of_ternPrimeRoot (.rquotTern s' y z)))⟩
    · rw [hupd]
      exact ⟨z, .refl,
        Relation.ReflTransGen.head (cong_rquotOp_2 x s' (cong_ternOp_1 x z hy))
          (.single (trsStep_of_ternPrimeRoot (.rquotTern x s' z)))⟩
    · rw [hupd]; exact joinable_rquotTern_arg2 x y z hc
  | zeroRquot x y =>
    rcases rquotOp_cong_cases ht hs with ⟨h0, _⟩ | ⟨_, hupd⟩ | ⟨hy, hupd⟩
    · exact False.elim (no_step_ternZeroTerm h0)
    · rw [hupd]; exact ⟨y, .refl, .single (trsStep_of_ternPrimeRoot (.zeroRquot s' y))⟩
    · rw [hupd]; exact ⟨s', .single hy, .single (trsStep_of_ternPrimeRoot (.zeroRquot x s'))⟩
  | rquotZero x y =>
    rcases rquotOp_cong_cases ht hs with ⟨_, hupd⟩ | ⟨h0, _⟩ | ⟨hy, hupd⟩
    · rw [hupd]; exact ⟨y, .refl, .single (trsStep_of_ternPrimeRoot (.rquotZero s' y))⟩
    · exact False.elim (no_step_ternZeroTerm h0)
    · rw [hupd]; exact ⟨s', .single hy, .single (trsStep_of_ternPrimeRoot (.rquotZero x s'))⟩
  | oneRquotSelf x =>
    rcases rquotOp_cong_cases ht hs with ⟨h1, _⟩ | ⟨hx, hupd⟩ | ⟨hx, hupd⟩
    · exact False.elim (no_step_ternOneTerm h1)
    · rw [hupd]
      exact ⟨ternZeroTerm, .refl,
        Relation.ReflTransGen.head (cong_rquotOp_2 ternOneTerm s' hx)
          (.single (trsStep_of_ternPrimeRoot (.oneRquotSelf s')))⟩
    · rw [hupd]
      exact ⟨ternZeroTerm, .refl,
        Relation.ReflTransGen.head (cong_rquotOp_1 ternOneTerm s' hx)
          (.single (trsStep_of_ternPrimeRoot (.oneRquotSelf s')))⟩
  | rquotOneSelf x =>
    rcases rquotOp_cong_cases ht hs with ⟨hx, hupd⟩ | ⟨h1, _⟩ | ⟨hx, hupd⟩
    · rw [hupd]
      exact ⟨ternZeroTerm, .refl,
        Relation.ReflTransGen.head (cong_rquotOp_2 s' ternOneTerm hx)
          (.single (trsStep_of_ternPrimeRoot (.rquotOneSelf s')))⟩
    · exact False.elim (no_step_ternOneTerm h1)
    · rw [hupd]
      exact ⟨ternZeroTerm, .refl,
        Relation.ReflTransGen.head (cong_rquotOp_0 ternOneTerm s' hx)
          (.single (trsStep_of_ternPrimeRoot (.rquotOneSelf s')))⟩

private theorem joinable_cong_cong {α : Type*} {n : ℕ} (f : ternLang.Functions n)
    (ts : Fin n → ternLang.Term α) {k₁ k₂ : Fin n} {u₁ u₂ : ternLang.Term α}
    (hs₁ : TrsStep ternSigmaPrimeTrs (ts k₁) u₁) (hs₂ : TrsStep ternSigmaPrimeTrs (ts k₂) u₂)
    (hih : ∀ v₁ v₂, TrsStep ternSigmaPrimeTrs (ts k₁) v₁ →
      TrsStep ternSigmaPrimeTrs (ts k₁) v₂ →
      Relation.Joinable (TrsStep ternSigmaPrimeTrs) v₁ v₂) :
    Relation.Joinable (TrsStep ternSigmaPrimeTrs)
      (.func f (Function.update ts k₁ u₁)) (.func f (Function.update ts k₂ u₂)) := by
  by_cases hk : k₁ = k₂
  · subst hk
    obtain ⟨w, hw₁, hw₂⟩ := hih u₁ u₂ hs₁ hs₂
    exact ⟨.func f (Function.update ts k₁ w),
      reflTransGen_func_congr TrsStep.cong f fun j ↦ by
        by_cases hjk : j = k₁
        · subst hjk; simpa using hw₁
        · simp only [Function.update_of_ne hjk]; exact .refl,
      reflTransGen_func_congr TrsStep.cong f fun j ↦ by
        by_cases hjk : j = k₁
        · subst hjk; simpa using hw₂
        · simp only [Function.update_of_ne hjk]; exact .refl⟩
  · refine ⟨.func f (Function.update (Function.update ts k₁ u₁) k₂ u₂), ?_, ?_⟩
    · have h₂' : TrsStep ternSigmaPrimeTrs (Function.update ts k₁ u₁ k₂) u₂ := by
        simpa [Function.update_of_ne (Ne.symm hk)] using hs₂
      exact .single (.cong f (Function.update ts k₁ u₁) k₂ h₂')
    · rw [Function.update_comm hk]
      have h₁' : TrsStep ternSigmaPrimeTrs (Function.update ts k₂ u₂ k₁) u₁ := by
        simpa [Function.update_of_ne hk] using hs₁
      exact .single (.cong f (Function.update ts k₂ u₂) k₁ h₁')

/-- Local confluence of `TrsStep ternSigmaPrimeTrs` over `ℕ`. -/
theorem isLocallyConfluent_trsStep_ternSigmaPrimeTrs_nat :
    Relation.IsLocallyConfluent (TrsStep ternSigmaPrimeTrs (α := ℕ)) := by
  intro t
  induction t with
  | var x =>
    intro u₁ _ h₁ _
    exact False.elim
      (isNormalForm_trsStep_of_size_one satisfiesCondStar_ternSigmaPrimeTrs rfl u₁ h₁)
  | func f ts ih =>
    intro u₁ u₂ h₁ h₂
    rcases trsStep_decomp h₁ with hr₁ | ⟨_, f₁, ts₁, k₁, s₁, ht₁, rfl, hs₁⟩
    · rcases trsStep_decomp h₂ with hr₂ | ⟨_, f₂, ts₂, k₂, s₂, ht₂, rfl, hs₂⟩
      · exact joinable_root_root hr₁ hr₂
      · exact joinable_root_cong hr₁ f₂ ts₂ k₂ ht₂ hs₂
    · rcases trsStep_decomp h₂ with hr₂ | ⟨_, f₂, ts₂, k₂, s₂, ht₂, rfl, hs₂⟩
      · exact (joinable_root_cong hr₂ f₁ ts₁ k₁ ht₁ hs₁).symm
      · simp only [Term.func.injEq] at ht₁ ht₂
        rcases ht₁ with ⟨rfl, rfl, hts₁⟩; obtain rfl : ts = ts₁ := eq_of_heq hts₁
        rcases ht₂ with ⟨rfl, rfl, hts₂⟩; obtain rfl : ts = ts₂ := eq_of_heq hts₂
        exact joinable_cong_cong f ts hs₁ hs₂ (ih k₁)

/-- Global confluence of `TrsStep ternSigmaPrimeTrs` over `ℕ`, obtained by Newman's Lemma from
termination and local confluence. -/
theorem isConfluent_trsStep_ternSigmaPrimeTrs_nat :
    Relation.IsConfluent (TrsStep ternSigmaPrimeTrs (α := ℕ)) :=
  Relation.isConfluent_of_isTerminating_of_isLocallyConfluent
    isTerminating_trsStep_ternSigmaPrimeTrs isLocallyConfluent_trsStep_ternSigmaPrimeTrs_nat

/-- Global confluence of `TrsStep ternSigmaPrimeTrs` over an arbitrary variable type `α`. -/
theorem isConfluent_trsStep_ternSigmaPrimeTrs (α : Type*) :
    Relation.IsConfluent (TrsStep ternSigmaPrimeTrs (α := α)) :=
  isConfluent_trsStep_of_nat isConfluent_trsStep_ternSigmaPrimeTrs_nat
    satisfiesCondStar_ternSigmaPrimeTrs α

/-- The oriented rule `(t(0, x₀, x₁), x₁)` belongs to `ternSigmaPrimeTrs`. -/
theorem zeroTern_mem_ternSigmaPrimeTrs :
    (ternOpTerm ternZeroTerm (.var 0) (.var 1), .var 1) ∈ ternSigmaPrimeTrs :=
  mem_ternSigmaPrimeTrs_iff.mpr (Or.inl ⟨.zeroTern, rfl⟩)

/-- Root reduction step `t(0, x, y) → y` in `TrsStep ternSigmaPrimeTrs`. -/
theorem trsStep_ternSigmaPrimeTrs_zeroTern {α : Type*} (x y : ternLang.Term α) :
    TrsStep ternSigmaPrimeTrs (ternOpTerm ternZeroTerm x y) y :=
  trsStep_of_ternPrimeRoot (.zeroTern x y)

/-- No rule LHS in `ternSigmaPrimeTrs` instantiates under substitution to `ternOpTerm` applied to
three variable terms. -/
theorem not_subst_eq_ternOpTerm_var_of_mem_ternSigmaPrimeTrs {α : Type*} {x y z : α}
    {l r : ternLang.Term ℕ} (hlr : (l, r) ∈ ternSigmaPrimeTrs) (σ : ℕ → ternLang.Term α) :
    l.subst σ ≠ ternOpTerm (.var x) (.var y) (.var z) := by
  intro heq
  have hroot := ternPrimeRoot_of_mem_subst hlr σ
  generalize hq : l.subst σ = s₀, hr : r.subst σ = r₀ at hroot
  rw [heq] at hq
  cases hroot <;> simp at hq

end ConfluenceProof

end Papers.arxiv_2308_04747

