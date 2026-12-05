module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
public import Papers.arxiv_2303_04565.TwoLayeredLogics
public import Papers.arxiv_2303_04565.RationalSimplexWitness

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decision Languages, Prefix-Free Unary Encodings, and Decidability for Two-Layered Logics

This module defines the satisfiability and validity decision languages over `ℕ`-indexed formulas
of $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ and $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$,
constructs prefix-free Polish-order unary bit-string encodings with injectivity and syntactic size
bounds, proves the bounded natural-weight rational simplex witness characterization of
satisfiability, and derives effective `DecidablePred` decision procedures for satisfiability and
validity of both logics under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2303.04565».PrLuk2NatForm`, `Papers.«arxiv-2303.04565».FourLukProbNatForm`,
  `Papers.«arxiv-2303.04565».prLuk2SatLanguage`, `Papers.«arxiv-2303.04565».fourLukProbSatLanguage`,
  `Papers.«arxiv-2303.04565».prLuk2ValidLanguage`,
  `Papers.«arxiv-2303.04565».fourLukProbValidLanguage`: countable formula carriers and decision
  languages.
- `Papers.«arxiv-2303.04565».bdFormTokens`, `Papers.«arxiv-2303.04565».prLuk2Tokens`,
  `Papers.«arxiv-2303.04565».fourLukProbTokens`, `Papers.«arxiv-2303.04565».encodePrLuk2Form`,
  `Papers.«arxiv-2303.04565».encodeFourLukProbForm`,
  `Papers.«arxiv-2303.04565».encodePrLuk2Form_injective`,
  `Papers.«arxiv-2303.04565».encodeFourLukProbForm_injective`,
  `Papers.«arxiv-2303.04565».size_le_length_encodePrLuk2Form`,
  `Papers.«arxiv-2303.04565».size_le_length_encodeFourLukProbForm`: prefix-free Polish-order unary
  bit-string encodings, injectivity, and size bounds.
- `Papers.«arxiv-2303.04565».bdEvalPair`,
  `Papers.«arxiv-2303.04565».prLuk2Satisfiable_iff_exists_bounded_nat_witness`,
  `Papers.«arxiv-2303.04565».decidablePrLuk2Satisfiable`,
  `Papers.«arxiv-2303.04565».decidableFourLukProbSatisfiable`,
  `Papers.«arxiv-2303.04565».decidablePrLuk2Valid`,
  `Papers.«arxiv-2303.04565».decidableFourLukProbValid`: bounded rational witness equivalence and
  decidability of satisfiability and validity.

## Source correspondence

Formalizes the effective syntax encodings and decidability results of Section 5
(`\label{sec:complexity}`, `main.tex` lines 418–492).

-/

@[expose] public section

namespace Papers.arxiv_2303_04565

open Computability

/-! ### Section 1: Countable Formula Carriers and Decision Languages -/

/-- Countable (`ℕ`-indexed) formulas of $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$. -/
abbrev PrLuk2NatForm : Type := PrLuk2Form ℕ

/-- Countable (`ℕ`-indexed) formulas of $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$. -/
abbrev FourLukProbNatForm : Type := FourLukProbForm ℕ

/-- Satisfiability language of $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$. -/
def prLuk2SatLanguage : Set PrLuk2NatForm := {α | PrLuk2Satisfiable α}
lemma prLuk2SatLanguage_def : prLuk2SatLanguage = {α : PrLuk2NatForm | PrLuk2Satisfiable α} := rfl
@[simp, grind =] lemma mem_prLuk2SatLanguage_iff {α : PrLuk2NatForm} :
    α ∈ prLuk2SatLanguage ↔ PrLuk2Satisfiable α := Iff.rfl

/-- Satisfiability language of $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$. -/
def fourLukProbSatLanguage : Set FourLukProbNatForm := {β | FourLukProbSatisfiable β}
lemma fourLukProbSatLanguage_def :
    fourLukProbSatLanguage = {β : FourLukProbNatForm | FourLukProbSatisfiable β} := rfl
@[simp, grind =] lemma mem_fourLukProbSatLanguage_iff {β : FourLukProbNatForm} :
    β ∈ fourLukProbSatLanguage ↔ FourLukProbSatisfiable β := Iff.rfl

/-- Validity language of $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$. -/
def prLuk2ValidLanguage : Set PrLuk2NatForm := {α | PrLuk2Valid α}
lemma prLuk2ValidLanguage_def : prLuk2ValidLanguage = {α : PrLuk2NatForm | PrLuk2Valid α} := rfl
@[simp, grind =] lemma mem_prLuk2ValidLanguage_iff {α : PrLuk2NatForm} :
    α ∈ prLuk2ValidLanguage ↔ PrLuk2Valid α := Iff.rfl

/-- Validity language of $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$. -/
def fourLukProbValidLanguage : Set FourLukProbNatForm := {β | FourLukProbValid β}
lemma fourLukProbValidLanguage_def :
    fourLukProbValidLanguage = {β : FourLukProbNatForm | FourLukProbValid β} := rfl
@[simp, grind =] lemma mem_fourLukProbValidLanguage_iff {β : FourLukProbNatForm} :
    β ∈ fourLukProbValidLanguage ↔ FourLukProbValid β := Iff.rfl

/-! ### Section 2: Prefix-Free Polish-Order Unary Bit-String Encodings -/

/-- Polish-order natural-number token stream for `BDForm ℕ` (`0 p` for `.var p`, `1` for `.neg`,
`2` for `.conj`, `3` for `.disj`). -/
def bdFormTokens : BDForm ℕ → List ℕ
  | .var p => [0, p]
  | .neg φ => 1 :: bdFormTokens φ
  | .conj φ ψ => 2 :: (bdFormTokens φ ++ bdFormTokens ψ)
  | .disj φ ψ => 3 :: (bdFormTokens φ ++ bdFormTokens ψ)

section BDTokenSimp
variable (p : ℕ) (φ ψ : BDForm ℕ)
@[simp, grind =] lemma bdFormTokens_var : bdFormTokens (.var p) = [0, p] := rfl
@[simp, grind =] lemma bdFormTokens_neg : bdFormTokens φ.neg = 1 :: bdFormTokens φ := rfl
@[simp, grind =] lemma bdFormTokens_conj :
    bdFormTokens (φ.conj ψ) = 2 :: (bdFormTokens φ ++ bdFormTokens ψ) := rfl
@[simp, grind =] lemma bdFormTokens_disj :
    bdFormTokens (φ.disj ψ) = 3 :: (bdFormTokens φ ++ bdFormTokens ψ) := rfl
end BDTokenSimp

/-- Polish-order natural-number token stream for `PrLuk2NatForm` (`0` for `.prob`, `1` for `.sim`,
`2` for `.neg`, `3` for `.tri`, `4` for `.imp`). -/
def prLuk2Tokens : PrLuk2NatForm → List ℕ
  | .prob φ => 0 :: bdFormTokens φ
  | .sim α => 1 :: prLuk2Tokens α
  | .neg α => 2 :: prLuk2Tokens α
  | .tri α => 3 :: prLuk2Tokens α
  | .imp α α' => 4 :: (prLuk2Tokens α ++ prLuk2Tokens α')

section PrLuk2TokenSimp
variable (φ : BDForm ℕ) (α α' : PrLuk2NatForm)
@[simp, grind =] lemma prLuk2Tokens_prob : prLuk2Tokens (.prob φ) = 0 :: bdFormTokens φ := rfl
@[simp, grind =] lemma prLuk2Tokens_sim : prLuk2Tokens (.sim α) = 1 :: prLuk2Tokens α := rfl
@[simp, grind =] lemma prLuk2Tokens_neg : prLuk2Tokens (.neg α) = 2 :: prLuk2Tokens α := rfl
@[simp, grind =] lemma prLuk2Tokens_tri : prLuk2Tokens (.tri α) = 3 :: prLuk2Tokens α := rfl
@[simp, grind =] lemma prLuk2Tokens_imp :
    prLuk2Tokens (.imp α α') = 4 :: (prLuk2Tokens α ++ prLuk2Tokens α') := rfl
end PrLuk2TokenSimp

/-- Polish-order natural-number token stream for `FourLukProbNatForm` (`0`..`3` for modal atoms,
`4` for `.sim`, `5` for `.tri`, `6` for `.imp`). -/
def fourLukProbTokens : FourLukProbNatForm → List ℕ
  | .bl φ => 0 :: bdFormTokens φ
  | .db φ => 1 :: bdFormTokens φ
  | .cf φ => 2 :: bdFormTokens φ
  | .uc φ => 3 :: bdFormTokens φ
  | .sim β => 4 :: fourLukProbTokens β
  | .tri β => 5 :: fourLukProbTokens β
  | .imp β β' => 6 :: (fourLukProbTokens β ++ fourLukProbTokens β')

section FourTokenSimp
variable (φ : BDForm ℕ) (β β' : FourLukProbNatForm)
@[simp, grind =] lemma fourLukProbTokens_bl : fourLukProbTokens (.bl φ) = 0 :: bdFormTokens φ := rfl
@[simp, grind =] lemma fourLukProbTokens_db : fourLukProbTokens (.db φ) = 1 :: bdFormTokens φ := rfl
@[simp, grind =] lemma fourLukProbTokens_cf : fourLukProbTokens (.cf φ) = 2 :: bdFormTokens φ := rfl
@[simp, grind =] lemma fourLukProbTokens_uc : fourLukProbTokens (.uc φ) = 3 :: bdFormTokens φ := rfl
@[simp, grind =] lemma fourLukProbTokens_sim :
    fourLukProbTokens (.sim β) = 4 :: fourLukProbTokens β := rfl
@[simp, grind =] lemma fourLukProbTokens_tri :
    fourLukProbTokens (.tri β) = 5 :: fourLukProbTokens β := rfl
@[simp, grind =] lemma fourLukProbTokens_imp :
    fourLukProbTokens (.imp β β') = 6 :: (fourLukProbTokens β ++ fourLukProbTokens β') := rfl
end FourTokenSimp

/-- Prefix-free Polish-order unary bit-string encoding of `PrLuk2NatForm`. -/
def encodePrLuk2Form (α : PrLuk2NatForm) : List Bool :=
  (prLuk2Tokens α).flatMap encodeUnaryNat
lemma encodePrLuk2Form_def (α : PrLuk2NatForm) :
    encodePrLuk2Form α = (prLuk2Tokens α).flatMap encodeUnaryNat := rfl

/-- Prefix-free Polish-order unary bit-string encoding of `FourLukProbNatForm`. -/
def encodeFourLukProbForm (β : FourLukProbNatForm) : List Bool :=
  (fourLukProbTokens β).flatMap encodeUnaryNat
lemma encodeFourLukProbForm_def (β : FourLukProbNatForm) :
    encodeFourLukProbForm β = (fourLukProbTokens β).flatMap encodeUnaryNat := rfl

/-- Prefix-freeness of `bdFormTokens`. -/
theorem bdFormTokens_prefix_free :
    ∀ {φ₁ φ₂ : BDForm ℕ} {r₁ r₂ : List ℕ},
      bdFormTokens φ₁ ++ r₁ = bdFormTokens φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂
  | .var p₁, .var p₂, _, _, h => by
      simp only [bdFormTokens_var, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact ⟨congrArg BDForm.var h.2.1, h.2.2⟩
  | .neg φ₁, .neg φ₂, r₁, r₂, h => by
      simp only [bdFormTokens_neg, List.cons_append, List.cons.injEq] at h
      obtain ⟨hφ, hr⟩ := bdFormTokens_prefix_free h.2
      exact ⟨congrArg BDForm.neg hφ, hr⟩
  | .conj φ₁ ψ₁, .conj φ₂ ψ₂, r₁, r₂, h => by
      simp only [bdFormTokens_conj, List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨hφ, hrest⟩ := bdFormTokens_prefix_free h.2
      obtain ⟨hψ, hr⟩ := bdFormTokens_prefix_free hrest
      exact ⟨congrArg₂ BDForm.conj hφ hψ, hr⟩
  | .disj φ₁ ψ₁, .disj φ₂ ψ₂, r₁, r₂, h => by
      simp only [bdFormTokens_disj, List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨hφ, hrest⟩ := bdFormTokens_prefix_free h.2
      obtain ⟨hψ, hr⟩ := bdFormTokens_prefix_free hrest
      exact ⟨congrArg₂ BDForm.disj hφ hψ, hr⟩
  | .var _, .neg _, _, _, h | .var _, .conj _ _, _, _, h | .var _, .disj _ _, _, _, h
  | .neg _, .var _, _, _, h | .neg _, .conj _ _, _, _, h | .neg _, .disj _ _, _, _, h
  | .conj _ _, .var _, _, _, h | .conj _ _, .neg _, _, _, h | .conj _ _, .disj _ _, _, _, h
  | .disj _ _, .var _, _, _, h | .disj _ _, .neg _, _, _, h | .disj _ _, .conj _ _, _, _, h => by
      simp at h

/-- Prefix-freeness of `prLuk2Tokens`. -/
theorem prLuk2Tokens_prefix_free :
    ∀ {α₁ α₂ : PrLuk2NatForm} {r₁ r₂ : List ℕ},
      prLuk2Tokens α₁ ++ r₁ = prLuk2Tokens α₂ ++ r₂ → α₁ = α₂ ∧ r₁ = r₂
  | .prob φ₁, .prob φ₂, _, _, h => by
      simp only [prLuk2Tokens_prob, List.cons_append, List.cons.injEq] at h
      obtain ⟨hφ, hr⟩ := bdFormTokens_prefix_free h.2
      exact ⟨congrArg PrLuk2Form.prob hφ, hr⟩
  | .sim α₁, .sim α₂, _, _, h => by
      simp only [prLuk2Tokens_sim, List.cons_append, List.cons.injEq] at h
      obtain ⟨hα, hr⟩ := prLuk2Tokens_prefix_free h.2
      exact ⟨congrArg PrLuk2Form.sim hα, hr⟩
  | .neg α₁, .neg α₂, _, _, h => by
      simp only [prLuk2Tokens_neg, List.cons_append, List.cons.injEq] at h
      obtain ⟨hα, hr⟩ := prLuk2Tokens_prefix_free h.2
      exact ⟨congrArg PrLuk2Form.neg hα, hr⟩
  | .tri α₁, .tri α₂, _, _, h => by
      simp only [prLuk2Tokens_tri, List.cons_append, List.cons.injEq] at h
      obtain ⟨hα, hr⟩ := prLuk2Tokens_prefix_free h.2
      exact ⟨congrArg PrLuk2Form.tri hα, hr⟩
  | .imp α₁ β₁, .imp α₂ β₂, _, _, h => by
      simp only [prLuk2Tokens_imp, List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨hα, hrest⟩ := prLuk2Tokens_prefix_free h.2
      obtain ⟨hβ, hr⟩ := prLuk2Tokens_prefix_free hrest
      exact ⟨congrArg₂ PrLuk2Form.imp hα hβ, hr⟩
  | .prob _, .sim _, _, _, h | .prob _, .neg _, _, _, h | .prob _, .tri _, _, _, h
  | .prob _, .imp _ _, _, _, h | .sim _, .prob _, _, _, h | .sim _, .neg _, _, _, h
  | .sim _, .tri _, _, _, h | .sim _, .imp _ _, _, _, h | .neg _, .prob _, _, _, h
  | .neg _, .sim _, _, _, h | .neg _, .tri _, _, _, h | .neg _, .imp _ _, _, _, h
  | .tri _, .prob _, _, _, h | .tri _, .sim _, _, _, h | .tri _, .neg _, _, _, h
  | .tri _, .imp _ _, _, _, h | .imp _ _, .prob _, _, _, h | .imp _ _, .sim _, _, _, h
  | .imp _ _, .neg _, _, _, h | .imp _ _, .tri _, _, _, h => by
      simp at h

/-- Prefix-freeness of `fourLukProbTokens`. -/
theorem fourLukProbTokens_prefix_free :
    ∀ {β₁ β₂ : FourLukProbNatForm} {r₁ r₂ : List ℕ},
      fourLukProbTokens β₁ ++ r₁ = fourLukProbTokens β₂ ++ r₂ → β₁ = β₂ ∧ r₁ = r₂
  | .bl φ₁, .bl φ₂, _, _, h => by
      simp only [fourLukProbTokens_bl, List.cons_append, List.cons.injEq] at h
      obtain ⟨hφ, hr⟩ := bdFormTokens_prefix_free h.2
      exact ⟨congrArg FourLukProbForm.bl hφ, hr⟩
  | .db φ₁, .db φ₂, _, _, h => by
      simp only [fourLukProbTokens_db, List.cons_append, List.cons.injEq] at h
      obtain ⟨hφ, hr⟩ := bdFormTokens_prefix_free h.2
      exact ⟨congrArg FourLukProbForm.db hφ, hr⟩
  | .cf φ₁, .cf φ₂, _, _, h => by
      simp only [fourLukProbTokens_cf, List.cons_append, List.cons.injEq] at h
      obtain ⟨hφ, hr⟩ := bdFormTokens_prefix_free h.2
      exact ⟨congrArg FourLukProbForm.cf hφ, hr⟩
  | .uc φ₁, .uc φ₂, _, _, h => by
      simp only [fourLukProbTokens_uc, List.cons_append, List.cons.injEq] at h
      obtain ⟨hφ, hr⟩ := bdFormTokens_prefix_free h.2
      exact ⟨congrArg FourLukProbForm.uc hφ, hr⟩
  | .sim β₁, .sim β₂, _, _, h => by
      simp only [fourLukProbTokens_sim, List.cons_append, List.cons.injEq] at h
      obtain ⟨hβ, hr⟩ := fourLukProbTokens_prefix_free h.2
      exact ⟨congrArg FourLukProbForm.sim hβ, hr⟩
  | .tri β₁, .tri β₂, _, _, h => by
      simp only [fourLukProbTokens_tri, List.cons_append, List.cons.injEq] at h
      obtain ⟨hβ, hr⟩ := fourLukProbTokens_prefix_free h.2
      exact ⟨congrArg FourLukProbForm.tri hβ, hr⟩
  | .imp α₁ β₁, .imp α₂ β₂, _, _, h => by
      simp only [fourLukProbTokens_imp, List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨hα, hrest⟩ := fourLukProbTokens_prefix_free h.2
      obtain ⟨hβ, hr⟩ := fourLukProbTokens_prefix_free hrest
      exact ⟨congrArg₂ FourLukProbForm.imp hα hβ, hr⟩
  | .bl _, .db _, _, _, h | .bl _, .cf _, _, _, h | .bl _, .uc _, _, _, h
  | .bl _, .sim _, _, _, h | .bl _, .tri _, _, _, h | .bl _, .imp _ _, _, _, h
  | .db _, .bl _, _, _, h | .db _, .cf _, _, _, h | .db _, .uc _, _, _, h
  | .db _, .sim _, _, _, h | .db _, .tri _, _, _, h | .db _, .imp _ _, _, _, h
  | .cf _, .bl _, _, _, h | .cf _, .db _, _, _, h | .cf _, .uc _, _, _, h
  | .cf _, .sim _, _, _, h | .cf _, .tri _, _, _, h | .cf _, .imp _ _, _, _, h
  | .uc _, .bl _, _, _, h | .uc _, .db _, _, _, h | .uc _, .cf _, _, _, h
  | .uc _, .sim _, _, _, h | .uc _, .tri _, _, _, h | .uc _, .imp _ _, _, _, h
  | .sim _, .bl _, _, _, h | .sim _, .db _, _, _, h | .sim _, .cf _, _, _, h
  | .sim _, .uc _, _, _, h | .sim _, .tri _, _, _, h | .sim _, .imp _ _, _, _, h
  | .tri _, .bl _, _, _, h | .tri _, .db _, _, _, h | .tri _, .cf _, _, _, h
  | .tri _, .uc _, _, _, h | .tri _, .sim _, _, _, h | .tri _, .imp _ _, _, _, h
  | .imp _ _, .bl _, _, _, h | .imp _ _, .db _, _, _, h | .imp _ _, .cf _, _, _, h
  | .imp _ _, .uc _, _, _, h | .imp _ _, .sim _, _, _, h | .imp _ _, .tri _, _, _, h => by
      simp at h

private lemma filterMap_false_flatMap_unary (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length := by
  induction ts with
  | nil => simp [unaryUnit_zero]
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append, hrep,
      ih, List.length_cons, unaryUnit_succ]; rfl

/-- Injectivity of `ts ↦ ts.flatMap encodeUnaryNat` on `List ℕ`. -/
theorem flatMap_encodeUnaryNat_injective :
    Function.Injective (fun ts : List ℕ ↦ ts.flatMap encodeUnaryNat) := by
  intro ts₁ ts₂ heq
  have hlen : ts₁.length = ts₂.length := by
    have h := congrArg (fun s ↦ (s.filterMap fun b ↦ if b then none else some ()).length) heq
    rw [filterMap_false_flatMap_unary, filterMap_false_flatMap_unary,
      length_unaryUnit, length_unaryUnit] at h
    exact h
  refine List.ext_getElem hlen fun r hr₁ hr₂ ↦ ?_
  have htok := congrArg (fun s ↦ nthUnaryToken s r) heq
  simp only [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hr₁, List.getElem?_eq_getElem hr₂] at htok
  exact htok

/-- `encodePrLuk2Form` is injective on `PrLuk2NatForm`. -/
theorem encodePrLuk2Form_injective : Function.Injective encodePrLuk2Form := by
  intro α₁ α₂ heq
  have htok : prLuk2Tokens α₁ = prLuk2Tokens α₂ := flatMap_encodeUnaryNat_injective heq
  have h := prLuk2Tokens_prefix_free (r₁ := []) (r₂ := []) (by simpa using htok)
  exact h.1

/-- `encodeFourLukProbForm` is injective on `FourLukProbNatForm`. -/
theorem encodeFourLukProbForm_injective : Function.Injective encodeFourLukProbForm := by
  intro β₁ β₂ heq
  have htok : fourLukProbTokens β₁ = fourLukProbTokens β₂ := flatMap_encodeUnaryNat_injective heq
  have h := fourLukProbTokens_prefix_free (r₁ := []) (r₂ := []) (by simpa using htok)
  exact h.1

private lemma length_le_length_flatMap_encodeUnaryNat (ts : List ℕ) :
    ts.length ≤ (ts.flatMap encodeUnaryNat).length := by
  induction ts with
  | nil => simp
  | cons k ts ih =>
    simp only [List.flatMap_cons, List.length_append, length_encodeUnaryNat, List.length_cons]
    omega

private lemma mem_lt_length_flatMap_encodeUnaryNat {ts : List ℕ} {t : ℕ} (ht : t ∈ ts) :
    t < (ts.flatMap encodeUnaryNat).length := by
  induction ts with
  | nil => cases ht
  | cons k ts ih =>
    simp only [List.flatMap_cons, List.length_append, length_encodeUnaryNat]
    rcases List.mem_cons.mp ht with rfl | ht'
    · omega
    · have := ih ht'; omega

/-- Syntactic size of a `BDForm ℕ` is bounded by the token count of `bdFormTokens`. -/
theorem bdForm_size_le_length_tokens : ∀ φ : BDForm ℕ, φ.size ≤ (bdFormTokens φ).length
  | .var _ => by simp
  | .neg φ => by have := bdForm_size_le_length_tokens φ; simp; omega
  | .conj φ ψ | .disj φ ψ => by
      have := bdForm_size_le_length_tokens φ
      have := bdForm_size_le_length_tokens ψ
      simp; omega

/-- Syntactic size of a `PrLuk2NatForm` is bounded by the token count of `prLuk2Tokens`. -/
theorem prLuk2_size_le_length_tokens : ∀ α : PrLuk2NatForm, α.size ≤ (prLuk2Tokens α).length
  | .prob φ => by have := bdForm_size_le_length_tokens φ; simp; omega
  | .sim α | .neg α | .tri α => by have := prLuk2_size_le_length_tokens α; simp; omega
  | .imp α α' => by
      have := prLuk2_size_le_length_tokens α
      have := prLuk2_size_le_length_tokens α'
      simp; omega

/-- Syntactic size of a `FourLukProbNatForm` is bounded by the token count of
`fourLukProbTokens`. -/
theorem fourLukProb_size_le_length_tokens :
    ∀ β : FourLukProbNatForm, β.size ≤ (fourLukProbTokens β).length
  | .bl φ | .db φ | .cf φ | .uc φ => by
      have := bdForm_size_le_length_tokens φ
      change φ.size + 1 ≤ _; simp; omega
  | .sim β | .tri β => by
      have := fourLukProb_size_le_length_tokens β
      change β.size + 1 ≤ _; simp; omega
  | .imp β β' => by
      have := fourLukProb_size_le_length_tokens β
      have := fourLukProb_size_le_length_tokens β'
      change β.size + β'.size + 1 ≤ _; simp; omega

/-- Syntactic size of `α : PrLuk2NatForm` is at most `(encodePrLuk2Form α).length`. -/
theorem size_le_length_encodePrLuk2Form (α : PrLuk2NatForm) :
    α.size ≤ (encodePrLuk2Form α).length :=
  (prLuk2_size_le_length_tokens α).trans
    (length_le_length_flatMap_encodeUnaryNat (prLuk2Tokens α))

/-- Syntactic size of `β : FourLukProbNatForm` is at most `(encodeFourLukProbForm β).length`. -/
theorem size_le_length_encodeFourLukProbForm (β : FourLukProbNatForm) :
    β.size ≤ (encodeFourLukProbForm β).length :=
  (fourLukProb_size_le_length_tokens β).trans
    (length_le_length_flatMap_encodeUnaryNat (fourLukProbTokens β))

private lemma var_mem_bdFormTokens : ∀ {φ : BDForm ℕ} {p : ℕ}, p ∈ φ.varSet → p ∈ bdFormTokens φ
  | .var q, p, hp => by
      have hq : p = q := hp
      subst hq; simp
  | .neg φ, p, hp => List.mem_cons_of_mem _ (var_mem_bdFormTokens hp)
  | .conj φ ψ, p, hp | .disj φ ψ, p, hp => by
      rcases hp with hp | hp
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (var_mem_bdFormTokens hp))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (var_mem_bdFormTokens hp))

private lemma var_mem_prLuk2Tokens :
    ∀ {α : PrLuk2NatForm} {p : ℕ}, p ∈ α.varSet → p ∈ prLuk2Tokens α
  | .prob φ, p, hp => List.mem_cons_of_mem _ (var_mem_bdFormTokens hp)
  | .sim α, p, hp | .neg α, p, hp | .tri α, p, hp =>
      List.mem_cons_of_mem _ (var_mem_prLuk2Tokens hp)
  | .imp α α', p, hp => by
      rcases hp with hp | hp
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (var_mem_prLuk2Tokens hp))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (var_mem_prLuk2Tokens hp))

/-- Every variable index occurring in `α : PrLuk2NatForm` is strictly less than
`(encodePrLuk2Form α).length`. -/
theorem var_lt_length_encodePrLuk2Form {α : PrLuk2NatForm} {p : ℕ} (hp : p ∈ α.varSet) :
    p < (encodePrLuk2Form α).length :=
  mem_lt_length_flatMap_encodeUnaryNat (var_mem_prLuk2Tokens hp)

/-! ### Section 3: Bounded Rational Witness Equivalence and Decidability -/

/-- Computable Boolean pair evaluation `(SatPos, SatNeg)` of a `BDForm ℕ` on a finite truth-table
state `w : Fin nVars → Bool × Bool`. -/
def bdEvalPair (nVars : ℕ) (w : Fin nVars → Bool × Bool) : BDForm ℕ → Bool × Bool
  | .var p => if hp : p < nVars then w ⟨p, hp⟩ else (false, false)
  | .neg φ => let r := bdEvalPair nVars w φ; (r.2, r.1)
  | .conj φ ψ =>
      let r₁ := bdEvalPair nVars w φ; let r₂ := bdEvalPair nVars w ψ
      (r₁.1 && r₂.1, r₁.2 || r₂.2)
  | .disj φ ψ =>
      let r₁ := bdEvalPair nVars w φ; let r₂ := bdEvalPair nVars w ψ
      (r₁.1 || r₂.1, r₁.2 && r₂.2)

@[simp, grind =] lemma bdEvalPair_var (nVars : ℕ) (w : Fin nVars → Bool × Bool) (p : ℕ) :
    bdEvalPair nVars w (.var p) = if hp : p < nVars then w ⟨p, hp⟩ else (false, false) := rfl
@[simp, grind =] lemma bdEvalPair_neg (nVars : ℕ) (w : Fin nVars → Bool × Bool) (φ : BDForm ℕ) :
    bdEvalPair nVars w φ.neg =
      ((bdEvalPair nVars w φ).2, (bdEvalPair nVars w φ).1) := rfl
@[simp, grind =] lemma bdEvalPair_conj (nVars : ℕ) (w : Fin nVars → Bool × Bool)
    (φ ψ : BDForm ℕ) :
    bdEvalPair nVars w (φ.conj ψ) =
      ((bdEvalPair nVars w φ).1 && (bdEvalPair nVars w ψ).1,
       (bdEvalPair nVars w φ).2 || (bdEvalPair nVars w ψ).2) := rfl
@[simp, grind =] lemma bdEvalPair_disj (nVars : ℕ) (w : Fin nVars → Bool × Bool)
    (φ ψ : BDForm ℕ) :
    bdEvalPair nVars w (φ.disj ψ) =
      ((bdEvalPair nVars w φ).1 || (bdEvalPair nVars w ψ).1,
       (bdEvalPair nVars w φ).2 && (bdEvalPair nVars w ψ).2) := rfl

private def finStateBDModel (nVars : ℕ) : BDModel ℕ (Fin nVars → Bool × Bool) where
  valPos p := if hp : p < nVars then {w | (w ⟨p, hp⟩).1 = true} else ∅
  valNeg p := if hp : p < nVars then {w | (w ⟨p, hp⟩).2 = true} else ∅

private lemma finStateBDModel_satPair (nVars : ℕ) (w : Fin nVars → Bool × Bool) :
    ∀ φ : BDForm ℕ,
      ((finStateBDModel nVars).SatPos w φ ↔ (bdEvalPair nVars w φ).1 = true) ∧
      ((finStateBDModel nVars).SatNeg w φ ↔ (bdEvalPair nVars w φ).2 = true)
  | .var p => by
      dsimp only [finStateBDModel, BDModel.SatPos, BDModel.SatNeg, BDModel.satPair, bdEvalPair]
      by_cases hp : p < nVars <;> simp [hp]
  | .neg φ => (finStateBDModel_satPair nVars w φ).symm
  | .conj φ ψ => by
      obtain ⟨h1p, h1n⟩ := finStateBDModel_satPair nVars w φ
      obtain ⟨h2p, h2n⟩ := finStateBDModel_satPair nVars w ψ
      simp [BDModel.satPos_conj, BDModel.satNeg_conj, bdEvalPair, h1p, h1n, h2p, h2n]
  | .disj φ ψ => by
      obtain ⟨h1p, h1n⟩ := finStateBDModel_satPair nVars w φ
      obtain ⟨h2p, h2n⟩ := finStateBDModel_satPair nVars w ψ
      simp [BDModel.satPos_disj, BDModel.satNeg_disj, bdEvalPair, h1p, h1n, h2p, h2n]

private lemma finStateBDModel_extPos_eq_finCanonical (nVars : ℕ) (φ : BDForm ℕ)
    (hφ : φ.varSet ⊆ (Finset.range nVars : Set ℕ)) :
    let e : (Fin nVars → Bool × Bool) ≃ FinBDState (Finset.range nVars) :=
      { toFun := fun w ⟨p, hp⟩ ↦ w ⟨p, List.mem_range.mp hp⟩
        invFun := fun x i ↦ x ⟨i.1, List.mem_range.mpr i.2⟩
        left_inv := fun _ ↦ funext fun _ ↦ rfl
        right_inv := fun _ ↦ funext fun _ ↦ rfl }
    ∀ w : Fin nVars → Bool × Bool,
      w ∈ (finStateBDModel nVars).extPos φ ↔
        e w ∈ (finCanonicalBDModel (Finset.range nVars) 0).extPos φ := by
  intro e w
  have hcongr := @BDModel.sat_congr_on_varSet ℕ _ _ _ _ (finStateBDModel nVars)
    (finCanonicalBDModel (Finset.range nVars) 0) w (e w) φ
    (fun p hp ↦ by
      have hp' : p ∈ Finset.range nVars := hφ hp
      have hplt : p < nVars := List.mem_range.mp hp'
      simp [finStateBDModel, hplt, e])
    (fun p hp ↦ by
      have hp' : p ∈ Finset.range nVars := hφ hp
      have hplt : p < nVars := List.mem_range.mp hp'
      simp [finStateBDModel, hplt, e])
  exact hcongr.1

private lemma classicalBDProbModel_prob_eq_sum_singleton {V Ω : Type*} [Nonempty Ω]
    [Fintype Ω] (C : ClassicalBDProbModel V Ω) (X : Set Ω) :
    C.prob X = ∑ ω : Ω, (have := Classical.propDecidable; if ω ∈ X then C.prob {ω} else 0) := by
  classical
  have hfin : ∀ (S : Finset Ω), C.prob {ω | ω ∈ S} = ∑ ω ∈ S, C.prob {ω} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hemp : ({ω : Ω | ω ∈ (∅ : Finset Ω)} : Set Ω) = ∅ := by ext; simp
      rw [hemp, C.prob_empty, Finset.sum_empty]
    | @insert a S ha ih =>
      have hunion : ({ω : Ω | ω ∈ insert a S} : Set Ω) = {a} ∪ {ω : Ω | ω ∈ S} := by
        ext ω; simp
      have hdisj : Disjoint ({a} : Set Ω) {ω : Ω | ω ∈ S} := by
        rw [Set.disjoint_singleton_left]; exact ha
      rw [hunion, C.prob_union_disjoint hdisj, ih, Finset.sum_insert ha]
  have hX : X = {ω : Ω | ω ∈ Finset.univ.filter (fun ω ↦ ω ∈ X)} := by ext ω; simp
  rw [hX, hfin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ X <;> simp [hω]

/-- Ordered list of modal atoms appearing in a `PrLuk2Form`. -/
def PrLuk2Form.modalAtomList {V : Type*} : PrLuk2Form V → List (BDForm V)
  | .prob φ => [φ]
  | .sim α | .neg α | .tri α => α.modalAtomList
  | .imp α α' => α.modalAtomList ++ α'.modalAtomList

private lemma PrLuk2Form.length_modalAtomList_le_size {V : Type*} :
    ∀ α : PrLuk2Form V, α.modalAtomList.length ≤ α.size
  | .prob _ => by simp [PrLuk2Form.modalAtomList]
  | .sim α | .neg α | .tri α => by
      have := α.length_modalAtomList_le_size; simp [PrLuk2Form.modalAtomList]; omega
  | .imp α α' => by
      have := α.length_modalAtomList_le_size
      have := α'.length_modalAtomList_le_size
      simp [PrLuk2Form.modalAtomList]; omega

private lemma PrLuk2Form.toLukTri_size_le_size {V : Type*} :
    ∀ α : PrLuk2Form V, α.toLukTri.size ≤ α.size
  | .prob _ => by simp
  | .sim α | .tri α => by have := α.toLukTri_size_le_size; simp; omega
  | .neg α => by
      have := α.toLukTri_size_le_size
      change α.toLukTri.size ≤ α.size + 1; omega
  | .imp α α' => by
      have := α.toLukTri_size_le_size
      have := α'.toLukTri_size_le_size
      simp; omega

private lemma varSet_subset_of_mem_modalAtomList {V : Type*} :
    ∀ (α : PrLuk2Form V) (φ : BDForm V), φ ∈ α.modalAtomList → φ.varSet ⊆ α.varSet
  | .prob _, _, h => by
      simp only [PrLuk2Form.modalAtomList, List.mem_singleton] at h
      subst h; exact Set.Subset.rfl
  | .sim α, φ, h | .neg α, φ, h | .tri α, φ, h =>
      varSet_subset_of_mem_modalAtomList α φ h
  | .imp α α', φ, h => by
      rcases List.mem_append.mp h with h | h
      · exact (varSet_subset_of_mem_modalAtomList α φ h).trans Set.subset_union_left
      · exact (varSet_subset_of_mem_modalAtomList α' φ h).trans Set.subset_union_right

private lemma lukTriForm_eval_congr_on_prLuk2 {V : Type*} (v₁ v₂ : BDForm V → ℝ)
    (α : PrLuk2Form V) (h : ∀ φ ∈ α.modalAtomList, v₁ φ = v₂ φ) :
    α.toLukTri.eval v₁ = α.toLukTri.eval v₂ := by
  induction α with
  | prob φ => exact h φ (by simp [PrLuk2Form.modalAtomList])
  | sim _ ih => exact congrArg lukSim (ih h)
  | neg _ ih => exact ih h
  | tri _ ih => exact congrArg lukTri (ih h)
  | imp α α' ih1 ih2 =>
      have h1 : ∀ φ ∈ α.modalAtomList, v₁ φ = v₂ φ := fun φ hφ ↦
        h φ (List.mem_append_left _ hφ)
      have h2 : ∀ φ ∈ α'.modalAtomList, v₁ φ = v₂ φ := fun φ hφ ↦
        h φ (List.mem_append_right _ hφ)
      exact congrArg₂ lukImp (ih1 h1) (ih2 h2)

/-- Bounded natural-weight rational simplex witness theorem: for any `¬`-free `Φ : PrLuk2NatForm`
with variables `< nVars`, `PrLuk2Satisfiable Φ` is equivalent to the existence of at most
`M = Φ.size + 1` truth-table worlds `ws : Fin M → Fin nVars → Bool × Bool` and natural weights
`wt : Fin M → Fin (Q + 1)` summing to `0 < q ≤ Q = 2 ^ ((M + Φ.toLukTri.size + 1) ^ 2)` such
that `Φ.toLukTri.evalScaledNat q num = q`. -/
theorem prLuk2Satisfiable_iff_exists_bounded_nat_witness (Φ : PrLuk2NatForm)
    (hΦ : Φ.IsNegFree) (nVars : ℕ) (hn : ∀ p ∈ Φ.varSet, p < nVars) :
    let M := Φ.size + 1
    let Q := 2 ^ ((M + Φ.toLukTri.size + 1) ^ 2)
    PrLuk2Satisfiable Φ ↔
      ∃ (ws : Fin M → Fin nVars → Bool × Bool) (wt : Fin M → Fin (Q + 1)),
        let q := ∑ k : Fin M, (wt k : ℕ)
        0 < q ∧ q ≤ Q ∧
        Φ.toLukTri.evalScaledNat q
          (fun φ ↦ ∑ k : Fin M, if (bdEvalPair nVars (ws k) φ).1 then (wt k : ℕ) else 0) = q := by
  intro M Q
  constructor
  · rintro ⟨W, hW, Mmod, hsat⟩
    obtain ⟨C, hCmod, hCspec⟩ :=
      exists_fin_classicalBDProbModel_of_pmProb Mmod.toBDPMProbModel (Finset.range nVars) 0
    let Ω := Fin nVars → Bool × Bool
    let e : Ω ≃ FinBDState (Finset.range nVars) :=
      { toFun := fun w ⟨p, hp⟩ ↦ w ⟨p, List.mem_range.mp hp⟩
        invFun := fun x i ↦ x ⟨i.1, List.mem_range.mpr i.2⟩
        left_inv := fun _ ↦ funext fun _ ↦ rfl
        right_inv := fun _ ↦ funext fun _ ↦ rfl }
    let u : Ω → ℝ := fun w ↦ C.prob {e w}
    have hu_nonneg : ∀ w, 0 ≤ u w := fun w ↦ C.prob_nonneg _
    have hu_sum : ∑ w : Ω, u w = 1 := by
      have huniv := classicalBDProbModel_prob_eq_sum_singleton C Set.univ
      rw [C.prob_univ] at huniv
      have hsum_e : ∑ x : FinBDState (Finset.range nVars), C.prob {x} = ∑ w : Ω, u w :=
        (Fintype.sum_equiv e (fun w ↦ C.prob {e w}) (fun x ↦ C.prob {x}) fun _ ↦ rfl).symm
      simpa [hsum_e] using huniv.symm
    have hprob_eq : ∀ φ : BDForm ℕ, φ.varSet ⊆ Φ.varSet →
        Mmod.mu (Mmod.extPos φ) =
          ∑ w : Ω, u w * (if (bdEvalPair nVars w φ).1 then 1 else 0) := by
      intro φ hφ
      have hφ_range : φ.varSet ⊆ (Finset.range nVars : Set ℕ) := fun p hp ↦
        List.mem_range.mpr (hn p (hφ hp))
      rw [← (hCspec φ hφ_range).1,
        classicalBDProbModel_prob_eq_sum_singleton C (C.extPos φ)]
      rw [← Fintype.sum_equiv e (fun w ↦ C.prob {e w} *
            if (bdEvalPair nVars w φ).1 then 1 else 0)
          (fun x ↦ have := Classical.propDecidable; if x ∈ C.extPos φ then C.prob {x} else 0)
          fun w ↦ ?_]
      have hmem : e w ∈ C.extPos φ ↔ (bdEvalPair nVars w φ).1 = true := by
        rw [hCmod, ← finStateBDModel_extPos_eq_finCanonical nVars φ hφ_range w]
        exact (finStateBDModel_satPair nVars w φ).1
      by_cases hb : (bdEvalPair nVars w φ).1 = true
      · have he : e w ∈ C.extPos φ := hmem.mpr hb
        simp [hb, he]
      · have he : e w ∉ C.extPos φ := fun h ↦ hb (hmem.mp h)
        simp [hb, he]
    let atoms := Φ.modalAtomList
    let a : Fin atoms.length → Ω → ℝ := fun i w ↦
      if (bdEvalPair nVars w atoms[i]).1 then 1 else 0
    obtain ⟨ws₀, w₀, hw₀_nn, hw₀_sum, hw₀_eq⟩ := exists_sparse_simplex_weights hu_nonneg hu_sum a
    have hcard_le : atoms.length + 1 ≤ M := Nat.add_le_add_right Φ.length_modalAtomList_le_size 1
    let ws : Fin M → Ω := fun k ↦
      if hk : (k : ℕ) < atoms.length + 1 then ws₀ ⟨k, hk⟩ else fun _ ↦ (false, false)
    let w : Fin M → ℝ := fun k ↦
      if hk : (k : ℕ) < atoms.length + 1 then w₀ ⟨k, hk⟩ else 0
    let emb : Fin (atoms.length + 1) ↪ Fin M := ⟨Fin.castLE hcard_le, Fin.castLE_injective hcard_le⟩
    let S : Finset (Fin M) := Finset.univ.map emb
    have hmem_S (k : Fin M) : k ∈ S ↔ (k : ℕ) < atoms.length + 1 := by
      simp only [S, Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hk ↦ ⟨⟨k, hk⟩, Fin.ext rfl⟩⟩
    have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
      dsimp only [w]; split_ifs
      · exact hw₀_nn _
      · exact le_rfl
    have hw_sum : ∑ k : Fin M, w k = 1 := by
      calc ∑ k : Fin M, w k
          = ∑ k ∈ S, w k := (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by
              have hnot : ¬ (k : ℕ) < atoms.length + 1 := (hmem_S k).not.mp hkS
              exact dite_eq_right fun h ↦ absurd h hnot).symm
        _ = ∑ t : Fin (atoms.length + 1), w (emb t) := Finset.sum_map _ emb w
        _ = ∑ t : Fin (atoms.length + 1), w₀ t := Finset.sum_congr rfl fun t _ ↦
              (dite_eq_left t.2).trans (congrArg w₀ (Fin.ext rfl))
        _ = 1 := hw₀_sum
    have heval_w : Φ.toLukTri.eval
        (fun φ ↦ ∑ k : Fin M, if (bdEvalPair nVars (ws k) φ).1 then w k else 0) = 1 := by
      rw [Mmod.e1_eq_eval₁, Mmod.toBDPMProbModel.eval₁_eq_toLukTri hΦ] at hsat
      rw [← hsat]
      refine lukTriForm_eval_congr_on_prLuk2 _ _ Φ fun φ hφ ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hφ
      have hsum_eq :
          (∑ k : Fin M, if (bdEvalPair nVars (ws k) atoms[i]).1 then w k else 0) =
            ∑ k : Fin (atoms.length + 1), w₀ k * a ⟨i, hi⟩ (ws₀ k) := by
        calc (∑ k : Fin M, if (bdEvalPair nVars (ws k) atoms[i]).1 then w k else 0)
            = ∑ k ∈ S, (if (bdEvalPair nVars (ws k) atoms[i]).1 then w k else 0) :=
                (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by
                  have hnot : ¬ (k : ℕ) < atoms.length + 1 := (hmem_S k).not.mp hkS
                  have hw0 : w k = 0 := dite_eq_right fun h ↦ absurd h hnot
                  simp [hw0]).symm
          _ = ∑ t : Fin (atoms.length + 1),
                if (bdEvalPair nVars (ws (emb t)) atoms[i]).1 then w (emb t) else 0 :=
                Finset.sum_map _ emb _
          _ = ∑ t : Fin (atoms.length + 1), w₀ t * a ⟨i, hi⟩ (ws₀ t) :=
                Finset.sum_congr rfl fun t _ ↦ by
                  have hw_eq : w (emb t) = w₀ t :=
                    (dite_eq_left t.2).trans (congrArg w₀ (Fin.ext rfl))
                  have hws_eq : ws (emb t) = ws₀ t :=
                    (dite_eq_left t.2).trans (congrArg ws₀ (Fin.ext rfl))
                  rw [hw_eq, hws_eq]
                  simp only [a, Fin.getElem_fin]
                  split_ifs <;> ring
      rw [hsum_eq, hw₀_eq ⟨i, hi⟩]
      exact (hprob_eq atoms[i]
        (varSet_subset_of_mem_modalAtomList Φ atoms[i] (List.getElem_mem hi))).symm
    obtain ⟨q, wtNat, hq_pos, _, hq_pow, hwt_sum, heval_scaled⟩ :=
      exists_bounded_nat_weights_of_lukTri_eval_eq_one
        (fun (φ : BDForm ℕ) (k : Fin M) ↦ (bdEvalPair nVars (ws k) φ).1)
        Φ.toLukTri ⟨w, hw_nn, hw_sum, heval_w⟩
    have hwt_le_Q : ∀ k : Fin M, wtNat k ≤ Q := fun k ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans
        (hwt_sum.le.trans hq_pow)
    refine ⟨ws, fun k ↦ ⟨wtNat k, Nat.lt_succ_of_le (hwt_le_Q k)⟩, ?_⟩
    dsimp only
    rw [hwt_sum]
    exact ⟨hq_pos, hq_pow, heval_scaled⟩
  · rintro ⟨ws, wt, hq_pos, _, heval_scaled⟩
    set q := ∑ k : Fin M, (wt k : ℕ)
    let M_bd : BDModel ℕ (Fin M) :=
      { valPos := fun p ↦ {k : Fin M | if hp : p < nVars then (ws k ⟨p, hp⟩).1 = true else False}
        valNeg := fun p ↦ {k : Fin M | if hp : p < nVars then (ws k ⟨p, hp⟩).2 = true else False} }
    have hsat_bd : ∀ (k : Fin M) (φ : BDForm ℕ),
        (M_bd.SatPos k φ ↔ (bdEvalPair nVars (ws k) φ).1 = true) ∧
        (M_bd.SatNeg k φ ↔ (bdEvalPair nVars (ws k) φ).2 = true) := by
      intro k φ
      induction φ with
      | var p =>
        simp only [BDModel.satPos_var, BDModel.satNeg_var, M_bd, Set.mem_ofPred_eq, bdEvalPair_var]
        by_cases hp : p < nVars <;> simp [hp]
      | neg φ ih => exact ih.symm
      | conj φ ψ ih1 ih2 =>
        simp [BDModel.satPos_conj, BDModel.satNeg_conj, ih1.1, ih1.2, ih2.1, ih2.2]
      | disj φ ψ ih1 ih2 =>
        simp [BDModel.satPos_disj, BDModel.satNeg_disj, ih1.1, ih1.2, ih2.1, ih2.2]
    let wReal : Fin M → ℝ := fun k ↦ ((wt k : ℕ) : ℝ) / (q : ℝ)
    have hq_real_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    have hw_nn : ∀ k, 0 ≤ wReal k := fun k ↦ div_nonneg (Nat.cast_nonneg _) hq_real_pos.le
    have hw_sum : ∑ k : Fin M, wReal k = 1 := by
      simp only [wReal, ← Finset.sum_div]
      have hcast : (∑ k : Fin M, ((wt k : ℕ) : ℝ)) = (q : ℝ) := by
        dsimp only [q]; push_cast; rfl
      rw [hcast, div_self hq_real_pos.ne']
    let C := ClassicalBDProbModel.ofFinWeight M_bd wReal hw_nn hw_sum
    let Mmod := C.toBDPMProbModel.toPrLuk2Model
    refine ⟨Fin M, inferInstance, Mmod, ?_⟩
    rw [BDPMProbModel.toPrLuk2Model_e1, C.toBDPMProbModel.eval₁_eq_toLukTri hΦ]
    let num : BDForm ℕ → ℕ := fun φ ↦
      ∑ k : Fin M, if (bdEvalPair nVars (ws k) φ).1 then (wt k : ℕ) else 0
    have hnum_le : ∀ φ, num φ ≤ q := fun φ ↦
      Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp
    have hprob_eq : ∀ φ : BDForm ℕ,
        C.toBDPMProbModel.mu (C.toBDPMProbModel.extPos φ) = (num φ : ℝ) / (q : ℝ) := by
      intro φ
      classical
      change C.prob (C.extPos φ) = (num φ : ℝ) / (q : ℝ)
      rw [ClassicalBDProbModel.ofFinWeight_prob, Finset.sum_filter]
      dsimp only [num, wReal]
      have hterm : ∀ k : Fin M,
          (if k ∈ C.extPos φ then ((wt k : ℕ) : ℝ) / (q : ℝ) else 0) =
            ((if (bdEvalPair nVars (ws k) φ).1 = true then (wt k : ℕ) else 0 : ℕ) : ℝ) /
              (q : ℝ) := by
        intro k
        have hiff : k ∈ C.extPos φ ↔ (bdEvalPair nVars (ws k) φ).1 = true := (hsat_bd k φ).1
        by_cases h1 : (bdEvalPair nVars (ws k) φ).1 = true
        · have h2 : k ∈ C.extPos φ := hiff.mpr h1
          simp [h1, h2]
        · have h2 : k ∉ C.extPos φ := fun h ↦ h1 (hiff.mp h)
          simp [h1, h2]
      simp_rw [hterm, ← Finset.sum_div]
      congr 1
      push_cast
      rfl
    have hfun : (fun φ ↦ C.toBDPMProbModel.mu (C.toBDPMProbModel.extPos φ)) =
        fun φ ↦ (num φ : ℝ) / (q : ℝ) := funext hprob_eq
    rw [hfun, LukTriForm.eval_div_eq_one_iff_evalScaledNat_eq hq_pos hnum_le Φ.toLukTri]
    exact heval_scaled

/-- Effective decision procedure (`DecidablePred`) for `PrLuk2Satisfiable` on `PrLuk2NatForm`. -/
@[instance_reducible]
def decidablePrLuk2Satisfiable :
    DecidablePred (PrLuk2Satisfiable : PrLuk2NatForm → Prop) := fun α ↦ by
  let Φ := α.posNNF
  let nVars := (encodePrLuk2Form Φ).length
  have hn : ∀ p ∈ Φ.varSet, p < nVars := fun p hp ↦ var_lt_length_encodePrLuk2Form hp
  let hiff : PrLuk2Satisfiable α ↔
      ∃ (ws : Fin (Φ.size + 1) → Fin nVars → Bool × Bool)
        (wt : Fin (Φ.size + 1) →
          Fin (2 ^ (((Φ.size + 1) + Φ.toLukTri.size + 1) ^ 2) + 1)),
        let q := ∑ k : Fin (Φ.size + 1), (wt k : ℕ)
        0 < q ∧ q ≤ 2 ^ (((Φ.size + 1) + Φ.toLukTri.size + 1) ^ 2) ∧
        Φ.toLukTri.evalScaledNat q
          (fun φ ↦ ∑ k : Fin (Φ.size + 1),
            if (bdEvalPair nVars (ws k) φ).1 then (wt k : ℕ) else 0) = q := by
    have hpos : PrLuk2Satisfiable α ↔ PrLuk2Satisfiable Φ :=
      ⟨fun ⟨W, hW, M, h⟩ ↦ ⟨W, hW, M, (M.e1_posNNF α).trans h⟩,
       fun ⟨W, hW, M, h⟩ ↦ ⟨W, hW, M, (M.e1_posNNF α).symm.trans h⟩⟩
    exact hpos.trans
      (prLuk2Satisfiable_iff_exists_bounded_nat_witness Φ
        (PrLuk2Form.isNegFree_posNNF α) nVars hn)
  exact decidable_of_iff _ hiff.symm

/-- Effective decision procedure (`DecidablePred`) for `FourLukProbSatisfiable` on
`FourLukProbNatForm`. -/
@[instance_reducible]
def decidableFourLukProbSatisfiable :
    DecidablePred (FourLukProbSatisfiable : FourLukProbNatForm → Prop) := fun β ↦
  @decidable_of_iff _ _ (fourLukProbSatisfiable_iff_prLuk2Satisfiable β).symm
    (decidablePrLuk2Satisfiable β.toPrLuk2)

/-- Effective decision procedure (`DecidablePred`) for `PrLuk2Valid` on `PrLuk2NatForm`. -/
@[instance_reducible]
def decidablePrLuk2Valid : DecidablePred (PrLuk2Valid : PrLuk2NatForm → Prop) := fun α ↦
  @decidable_of_iff _ _ (prLuk2Valid_iff_not_satisfiable_sim_tri α).symm
    (@instDecidableNot _ (decidablePrLuk2Satisfiable (.sim (.tri α))))

/-- Effective decision procedure (`DecidablePred`) for `FourLukProbValid` on
`FourLukProbNatForm`. -/
@[instance_reducible]
def decidableFourLukProbValid :
    DecidablePred (FourLukProbValid : FourLukProbNatForm → Prop) := fun β ↦
  @decidable_of_iff _ _ (fourLukProbValid_iff_not_satisfiable_sim_tri β).symm
    (@instDecidableNot _ (decidableFourLukProbSatisfiable (.sim (.tri β))))

end Papers.arxiv_2303_04565
