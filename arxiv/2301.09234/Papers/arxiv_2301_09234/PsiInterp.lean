module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.FOInterpretation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# The `Ψ`-Construction on Two-Dimensional FO Interpretations

This module formalizes Lemma `lem:engelfrieteries` and the closing remark of Section 5.2 from
Kiefer–Nguyên–Pradic (`arXiv:2301.09234`): given any two-dimensional first-order interpretation `I`
from `Γ*` to `Ω*`, we construct a two-dimensional FO interpretation `psiInterp I` from
`(Option Γ)*` to `(Ω ⊕ PsiSep)*` whose image is `d`-complete for `I.image` and which preserves
two-sortedness (`IsTwoSorted`).

## Main definitions

* `Papers.arxiv_2301_09234.PsiSep`: the two fresh separator symbols `□` and `◇`.
* `Papers.arxiv_2301_09234.wfRelativize`: relativization `F^relat` of word formulas to
  non-`♣` positions (`main.tex` Section 5.2).
* `Papers.arxiv_2301_09234.wfClubBlock`: the block predicate `P(x, y)` (`main.tex` Section 5.2).
* `Papers.arxiv_2301_09234.psiInterp`: the two-dimensional FO interpretation `Ψ(I)` (sharp
  two-sorted form requiring `I_≤^relat` unconditionally).

## Main results

* `Papers.arxiv_2301_09234.psiInterp_isDComplete`: Lemma `lem:engelfrieteries` (`IsDComplete`
  for every two-dimensional FO interpretation `I`).
* `Papers.arxiv_2301_09234.psiInterp_isTwoSorted`: Remark at the end of Section 5.2 (`Ψ`
  preserves `IsTwoSorted`).
* `Papers.arxiv_2301_09234.eraseRight_psiInterp_eval`: erasing `□` and `◇` recovers
  `I.eval ∘ stripClub`.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO
open scoped FirstOrder

/-! ## Fresh separator alphabet and non-`♣` projection -/

/-- The two fresh separator symbols `□` and `◇` used in Lemma `lem:engelfrieteries`. -/
inductive PsiSep : Type
  | square : PsiSep
  | lozenge : PsiSep
  deriving DecidableEq

instance : Fintype PsiSep where
  elems := {.square, .lozenge}
  complete := fun x => by cases x <;> simp

/-- Remove all `♣` (`none`) symbols from a word over `Option Γ`. -/
def stripClub {Γ : Type*} (w : List (Option Γ)) : List Γ :=
  w.filterMap id

@[simp]
theorem stripClub_nil {Γ : Type*} : stripClub ([] : List (Option Γ)) = [] := by rfl

@[simp]
theorem stripClub_cons_none {Γ : Type*} (w : List (Option Γ)) :
    stripClub (none :: w) = stripClub w := by rfl

@[simp]
theorem stripClub_cons_some {Γ : Type*} (a : Γ) (w : List (Option Γ)) :
    stripClub (some a :: w) = a :: stripClub w := by rfl

@[simp]
theorem stripClub_append {Γ : Type*} (u v : List (Option Γ)) :
    stripClub (u ++ v) = stripClub u ++ stripClub v :=
  List.filterMap_append

@[simp]
theorem stripClub_map_some {Γ : Type*} (u : List Γ) :
    stripClub (u.map some) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

@[simp]
theorem stripClub_replicate_none {Γ : Type*} (k : ℕ) :
    stripClub (List.replicate k (none : Option Γ)) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- Strictly increasing list of non-`♣` positions in `w : List (Option Γ)`. -/
private def nonClubPositions {Γ : Type*} (w : List (Option Γ)) : List (Fin w.length) :=
  (List.finRange w.length).filter fun i => (w[i]).isSome

private theorem nonClubPositions_cons_none {Γ : Type*} (w : List (Option Γ)) :
    nonClubPositions (none :: w) = (nonClubPositions w).map Fin.succ := by
  simp only [nonClubPositions, List.length_cons, List.finRange_succ, List.filter_cons,
    List.filter_map]
  rfl

private theorem nonClubPositions_cons_some {Γ : Type*} (a : Γ) (w : List (Option Γ)) :
    nonClubPositions (some a :: w) = 0 :: (nonClubPositions w).map Fin.succ := by
  simp only [nonClubPositions, List.length_cons, List.finRange_succ, List.filter_cons,
    List.filter_map]
  rfl

private theorem nonClubPositions_length {Γ : Type*} (w : List (Option Γ)) :
    (nonClubPositions w).length = (stripClub w).length := by
  induction w with
  | nil => rfl
  | cons o w ih =>
    cases o with
    | none => simp [nonClubPositions_cons_none, ih]
    | some a => simp [nonClubPositions_cons_some, ih]

/-- Embedding of positions of `stripClub w` into the non-`♣` positions of `w`. -/
def nonClubEmbed {Γ : Type*} (w : List (Option Γ)) (i : Fin (stripClub w).length) :
    Fin w.length :=
  (nonClubPositions w)[i.1]'(by rw [nonClubPositions_length]; exact i.2)

private theorem nonClubPositions_pairwise_lt {Γ : Type*} (w : List (Option Γ)) :
    (nonClubPositions w).Pairwise (· < ·) := by
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

theorem nonClubEmbed_strictMono {Γ : Type*} (w : List (Option Γ)) :
    StrictMono (nonClubEmbed w) := by
  intro i j hij
  exact (List.pairwise_iff_getElem.1 (nonClubPositions_pairwise_lt w)) i.1 j.1
    (by rw [nonClubPositions_length]; exact i.2)
    (by rw [nonClubPositions_length]; exact j.2) hij

theorem nonClubEmbed_lt_iff {Γ : Type*} (w : List (Option Γ))
    (i j : Fin (stripClub w).length) :
    nonClubEmbed w i < nonClubEmbed w j ↔ i < j :=
  (nonClubEmbed_strictMono w).lt_iff_lt

theorem nonClubEmbed_le_iff {Γ : Type*} (w : List (Option Γ))
    (i j : Fin (stripClub w).length) :
    nonClubEmbed w i ≤ nonClubEmbed w j ↔ i ≤ j :=
  (nonClubEmbed_strictMono w).le_iff_le

theorem nonClubEmbed_injective {Γ : Type*} (w : List (Option Γ)) :
    Function.Injective (nonClubEmbed w) :=
  (nonClubEmbed_strictMono w).injective

theorem getElem_nonClubEmbed {Γ : Type*} (w : List (Option Γ))
    (i : Fin (stripClub w).length) :
    w[nonClubEmbed w i] = some (stripClub w)[i] := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons o w ih =>
    cases o with
    | none =>
      simp only [nonClubEmbed, nonClubPositions_cons_none, List.getElem_map]
      exact ih i
    | some a =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [nonClubEmbed, nonClubPositions_cons_some, Fin.val_zero, List.getElem_cons_zero]
        rfl
      · simp only [nonClubEmbed, nonClubPositions_cons_some, Fin.val_succ, List.getElem_cons_succ,
          List.getElem_map]
        exact ih j

theorem nonClubEmbed_ne_none {Γ : Type*} (w : List (Option Γ))
    (i : Fin (stripClub w).length) :
    w[nonClubEmbed w i] ≠ none := by
  rw [getElem_nonClubEmbed]
  exact Option.some_ne_none _

theorem exists_nonClubEmbed_iff {Γ : Type*} (w : List (Option Γ)) (z : Fin w.length) :
    w[z] ≠ none ↔ ∃ i : Fin (stripClub w).length, nonClubEmbed w i = z := by
  constructor
  · intro hne
    have hmem : z ∈ nonClubPositions w := by
      simp only [nonClubPositions, List.mem_filter, List.mem_finRange, true_and]
      exact Option.isSome_iff_ne_none.2 hne
    rcases List.getElem_of_mem hmem with ⟨k, hk, hzk⟩
    exact ⟨⟨k, by rwa [← nonClubPositions_length]⟩, hzk⟩
  · rintro ⟨i, rfl⟩
    exact nonClubEmbed_ne_none w i

/-- Index of the next non-`♣` position strictly after `nonClubEmbed w i` (or `w.length`). -/
private def nextNonClub {Γ : Type*} (w : List (Option Γ)) (i : Fin (stripClub w).length) : ℕ :=
  if h : i.1 + 1 < (stripClub w).length then (nonClubEmbed w ⟨i.1 + 1, h⟩).1 else w.length

private theorem nextNonClub_le_length {Γ : Type*} (w : List (Option Γ))
    (i : Fin (stripClub w).length) :
    nextNonClub w i ≤ w.length := by
  unfold nextNonClub
  split_ifs with h
  · exact Nat.le_of_lt (nonClubEmbed w ⟨i.1 + 1, h⟩).2
  · exact le_rfl

/-- Number of `♣` symbols strictly between `nonClubEmbed w i` and the next non-`♣` symbol. -/
private def clubLen {Γ : Type*} (w : List (Option Γ)) (i : Fin (stripClub w).length) : ℕ :=
  nextNonClub w i - (nonClubEmbed w i).1 - 1

private theorem clubBlock_iff_lt_nextNonClub {Γ : Type*} (w : List (Option Γ))
    (i : Fin (stripClub w).length) (z : Fin w.length) :
    (nonClubEmbed w i ≤ z ∧ ∀ y : Fin w.length, nonClubEmbed w i < y → y ≤ z → w[y] = none) ↔
      (nonClubEmbed w i).1 ≤ z.1 ∧ z.1 < nextNonClub w i := by
  constructor
  · rintro ⟨hle, hall⟩
    refine ⟨hle, ?_⟩
    unfold nextNonClub
    split_ifs with h
    · by_contra hge
      have hlt : nonClubEmbed w i < nonClubEmbed w ⟨i.1 + 1, h⟩ :=
        nonClubEmbed_strictMono w (show i < ⟨i.1 + 1, h⟩ from Nat.lt_succ_self i.1)
      exact nonClubEmbed_ne_none w ⟨i.1 + 1, h⟩
        (hall (nonClubEmbed w ⟨i.1 + 1, h⟩) hlt (Nat.le_of_not_lt hge))
    · exact z.2
  · rintro ⟨hle, hlt⟩
    refine ⟨hle, fun y hy1 hy2 => ?_⟩
    by_contra hne
    rcases (exists_nonClubEmbed_iff w y).1 hne with ⟨j, rfl⟩
    have hij : i < j := (nonClubEmbed_lt_iff w i j).1 hy1
    have hsucc : i.1 + 1 < (stripClub w).length := Nat.lt_of_le_of_lt hij j.2
    have hle_j : nextNonClub w i ≤ (nonClubEmbed w j).1 := by
      simp only [nextNonClub, hsucc, ↓reduceDIte]
      exact (nonClubEmbed_le_iff w ⟨i.1 + 1, hsucc⟩ j).2 hij
    have : (nonClubEmbed w j).1 ≤ z.1 := hy2
    omega

/-! ## Relativization `F^relat` and block predicate `P(x, y)` -/

/-- Lift a term over `wordLanguage Γ` to `wordLanguage (Option Γ)` (no function symbols). -/
def liftOptTerm {Γ β : Type*} :
    (wordLanguage Γ).Term β → (wordLanguage (Option Γ)).Term β
  | .var x => .var x
  | .func f _ => Empty.elim f

@[simp]
theorem termVar_liftOptTerm {Γ β : Type*} (t : (wordLanguage Γ).Term β) :
    termVar (liftOptTerm t) = termVar t := by
  cases t with
  | var x => rfl
  | func f _ => exact Empty.elim f

private theorem wfTermEval_liftOptTerm {Γ α : Type*} {n : ℕ} (w : List (Option Γ))
    (t : (wordLanguage Γ).Term (α ⊕ Fin n))
    (v : α → Fin (stripClub w).length) (xs : Fin n → Fin (stripClub w).length) :
    wfTermEval w (liftOptTerm t) (nonClubEmbed w ∘ v) (nonClubEmbed w ∘ xs) =
      nonClubEmbed w (wfTermEval (stripClub w) t v xs) := by
  cases t with
  | func f _ => exact Empty.elim f
  | var x =>
    cases x with
    | inl a => simp [liftOptTerm]
    | inr i => simp [liftOptTerm]

/-- Relativization `F^relat` (`main.tex` Section 5.2): replace every quantifier `∀ z. φ` over `Γ`
with `∀ z. ¬♣(z) → φ^relat` over `Option Γ`, lifting letter predicates `a(t)` to `(some a)(t)`. -/
def wfRelativize {Γ α : Type*} :
    ∀ {n : ℕ}, (wordLanguage Γ).BoundedFormula α n →
      (wordLanguage (Option Γ)).BoundedFormula α n
  | _, .falsum => ⊥
  | _, .equal t₁ t₂ => wfEq (liftOptTerm t₁) (liftOptTerm t₂)
  | _, .rel .lt ts => wfLt (liftOptTerm (ts 0)) (liftOptTerm (ts 1))
  | _, .rel (.letter a) ts => wfLetter (some a) (liftOptTerm (ts 0))
  | _, .imp φ ψ => wfRelativize φ ⟹ wfRelativize ψ
  | n, .all φ => ∀' (∼ (wfLetter (none : Option Γ) (wfBVar (Fin.last n))) ⟹ wfRelativize φ)

theorem wfEval_wfRelativize {Γ α : Type*} (w : List (Option Γ)) :
    ∀ {n : ℕ} (φ : (wordLanguage Γ).BoundedFormula α n)
      (v : α → Fin (stripClub w).length) (xs : Fin n → Fin (stripClub w).length),
      wfEval w (wfRelativize φ) (nonClubEmbed w ∘ v) (nonClubEmbed w ∘ xs) ↔
        wfEval (stripClub w) φ v xs
  | _, .falsum, _, _ => by simp [wfRelativize]
  | _, .equal t₁ t₂, v, xs => by
    simp only [wfRelativize, wfEval_wfEq, wfEval_equal, wfTermEval_liftOptTerm]
    exact (nonClubEmbed_injective w).eq_iff
  | _, .rel .lt ts, v, xs => by
    unfold wfRelativize
    rw [wfEval_wfLt, wfTermEval_liftOptTerm, wfTermEval_liftOptTerm, nonClubEmbed_lt_iff]
    exact (wfEval_rel_lt (stripClub w) ts v xs).symm
  | _, .rel (.letter a) ts, v, xs => by
    unfold wfRelativize
    rw [wfEval_wfLetter]
    simp only [wfTermEval_liftOptTerm, getElem_nonClubEmbed, Option.some.injEq]
    exact (wfEval_rel_letter (stripClub w) a ts v xs).symm
  | _, .imp φ ψ, v, xs => by
    simp only [wfRelativize, wfEval_imp, wfEval_wfRelativize w φ v xs,
      wfEval_wfRelativize w ψ v xs]
  | n, .all φ, v, xs => by
    simp only [wfRelativize, wfEval_all, wfEval_imp, wfEval_not, wfEval_wfLetter,
      wfTermEval_wfBVar, Fin.snoc_last]
    constructor
    · intro h i
      have hi := h (nonClubEmbed w i) (nonClubEmbed_ne_none w i)
      have hsnoc : Fin.snoc (nonClubEmbed w ∘ xs) (nonClubEmbed w i) =
          nonClubEmbed w ∘ Fin.snoc xs i := by
        funext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [hsnoc, wfEval_wfRelativize] at hi
      exact hi
    · intro h z hne
      rcases (exists_nonClubEmbed_iff w z).1 hne with ⟨i, rfl⟩
      have hsnoc : Fin.snoc (nonClubEmbed w ∘ xs) (nonClubEmbed w i) =
          nonClubEmbed w ∘ Fin.snoc xs i := by
        funext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [hsnoc, wfEval_wfRelativize]
      exact h i

theorem wfSat_wfRelativize {Γ α : Type*} (w : List (Option Γ))
    (φ : (wordLanguage Γ).Formula α) (v : α → Fin (stripClub w).length) :
    wfSat w (wfRelativize φ) (nonClubEmbed w ∘ v) ↔ wfSat (stripClub w) φ v := by
  have h := wfEval_wfRelativize w φ v Fin.elim0
  have h0 : nonClubEmbed w ∘ (Fin.elim0 : Fin 0 → Fin (stripClub w).length) = Fin.elim0 := by
    funext i; exact i.elim0
  rw [h0] at h
  rw [wfSat_iff_wfEval, wfSat_iff_wfEval]
  exact h

theorem HasTwoSorted.wfRelativize {Γ α : Type*} :
    ∀ {n : ℕ} {s : α ⊕ Fin n → Fin 2} {φ : (wordLanguage Γ).BoundedFormula α n},
      HasTwoSorted s φ → HasTwoSorted s (wfRelativize φ)
  | _, _, _, .falsum => .falsum
  | _, _, _, .equal t₁ t₂ h => .wfEq (by simpa using h)
  | _, _, _, .rel_lt ts h => .wfLt (by simpa using h)
  | _, _, _, .rel_letter a _ => .wfLetter (some a) _
  | _, _, _, .imp h₁ h₂ => .imp h₁.wfRelativize h₂.wfRelativize
  | _, _, _, .all c hφ => .all c (.imp (.not (.wfLetter none _)) hφ.wfRelativize)

/-- The block formula `P(x, y)` (`main.tex` Section 5.2): `x ≤ y ∧ ¬♣(x) ∧ ∀ z, x < z ≤ y → ♣(z)`,
expressing that the slice `[x, y]` belongs to `Γ · ♣*`. -/
def wfClubBlock {Γ α : Type*} {n : ℕ}
    (x y : (wordLanguage (Option Γ)).Term (α ⊕ Fin n)) :
    (wordLanguage (Option Γ)).BoundedFormula α n :=
  wfLe x y ⊓ ∼ (wfLetter (none : Option Γ) x) ⊓
    ∀' ((∼ (wfLe (wfBVar (Fin.last n)) (wfLiftB x)) ⊓
          wfLe (wfBVar (Fin.last n)) (wfLiftB y)) ⟹
        wfLetter (none : Option Γ) (wfBVar (Fin.last n)))

/-- Semantic predicate corresponding to `wfClubBlock`: `[a, b]` lies in `Γ · ♣*`. -/
def IsClubBlock {Γ : Type*} (w : List (Option Γ)) (a b : Fin w.length) : Prop :=
  a ≤ b ∧ w[a] ≠ none ∧ ∀ z : Fin w.length, a < z → z ≤ b → w[z] = none

theorem isClubBlock_iff {Γ : Type*} (w : List (Option Γ)) (a b : Fin w.length) :
    IsClubBlock w a b ↔
      a ≤ b ∧ w[a] ≠ none ∧ ∀ z : Fin w.length, a < z → z ≤ b → w[z] = none :=
  Iff.rfl

theorem wfEval_wfClubBlock {Γ α : Type*} {n : ℕ} (w : List (Option Γ))
    (x y : (wordLanguage (Option Γ)).Term (α ⊕ Fin n))
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfClubBlock x y) v xs ↔
      IsClubBlock w (wfTermEval w x v xs) (wfTermEval w y v xs) := by
  simp only [wfClubBlock, isClubBlock_iff, wfEval_inf, wfEval_wfLe, wfEval_not, wfEval_wfLetter,
    wfEval_all, wfEval_imp, wfTermEval_wfBVar, wfTermEval_wfLiftB, Fin.snoc_last, not_le]
  tauto

theorem wfClubBlock_unique {Γ : Type*} {w : List (Option Γ)} {a₁ a₂ b : Fin w.length}
    (h₁ : IsClubBlock w a₁ b) (h₂ : IsClubBlock w a₂ b) : a₁ = a₂ := by
  rw [isClubBlock_iff] at h₁ h₂
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · exact absurd (h₁.2.2 a₂ hlt h₂.1) h₂.2.1
  · exact heq
  · exact absurd (h₂.2.2 a₁ hgt h₁.1) h₁.2.1

theorem HasTwoSorted.wfClubBlock {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {x y : (wordLanguage (Option Γ)).Term (α ⊕ Fin n)}
    (h : s (termVar x) = s (termVar y)) :
    HasTwoSorted s (wfClubBlock x y) := by
  refine .inf (.inf (.wfLe h) (.not (.wfLetter none x))) (.all (s (termVar x)) ?_)
  have hlift : ∀ t : (wordLanguage (Option Γ)).Term (α ⊕ Fin n),
      Sum.elim (s ∘ Sum.inl) (Fin.snoc (s ∘ Sum.inr) (s (termVar x))) (termVar (wfLiftB t)) =
        s (termVar t) := by
    intro t
    rw [termVar_wfLiftB]
    cases termVar t with
    | inl a => rfl
    | inr i => simp
  refine .imp (.inf (.not (.wfLe ?_)) (.wfLe ?_)) (.wfLetter none _)
  · rw [hlift x]; simp
  · rw [hlift y]; simp [h]

/-! ## The `Ψ`-construction (Lemma `lem:engelfrieteries`) -/

/-- Auxiliary substitution of `I.le^relat` at the four bound anchor variables
`x̂₁, x̂₂, ŷ₁, ŷ₂`. -/
def psiAnchorLe {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) :
    (wordLanguage (Option Γ)).BoundedFormula (Fin 2 × Fin 2) 4 :=
  wfSubstFormula
    (fun p : Fin 2 × Fin 2 =>
      match p with
      | (0, 0) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 0
      | (0, 1) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 1
      | (1, 0) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 2
      | (1, 1) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 3)
    (wfRelativize I.le)

/-- Common anchor-matching prefix `P(x̂₁, x₁) ∧ P(x̂₂, x₂) ∧ P(ŷ₁, y₁) ∧ P(ŷ₂, y₂)`
inside `Ψ(I)_≤`. -/
def psiAnchors {Γ : Type*} :
    (wordLanguage (Option Γ)).BoundedFormula (Fin 2 × Fin 2) 4 :=
  wfClubBlock (wfBVar 0) (wfVar (0, 0)) ⊓
  wfClubBlock (wfBVar 1) (wfVar (0, 1)) ⊓
  wfClubBlock (wfBVar 2) (wfVar (1, 0)) ⊓
  wfClubBlock (wfBVar 3) (wfVar (1, 1))

/-- Letter formulas of `Ψ(I)` (`main.tex:1089-1091`). -/
noncomputable def psiLetter {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω) :
    Ω ⊕ PsiSep → (wordLanguage (Option Γ)).Formula (Fin 2)
  | .inl c =>
    ∼ (wfLetter (none : Option Γ) (wfVar 0)) ⊓
    ∼ (wfLetter (none : Option Γ) (wfVar 1)) ⊓
    wfRelativize (I.letter c)
  | .inr .square =>
    wfLetter (none : Option Γ) (wfVar 0) ⊓
    ∼ (wfLetter (none : Option Γ) (wfVar 1)) ⊓
    ∃' (wfClubBlock (wfBVar (α := Fin 2) (n := 1) 0) (wfVar (n := 1) (0 : Fin 2)) ⊓
        wfFinDisj fun c : Ω =>
          wfSubstFormula
            (fun i : Fin 2 => match i with
              | 0 => wfBVar (α := Fin 2) (n := 1) 0
              | 1 => wfVar (n := 1) (1 : Fin 2))
            (wfRelativize (I.letter c)))
  | .inr .lozenge =>
    ∼ (wfLetter (none : Option Γ) (wfVar 0)) ⊓
    wfLetter (none : Option Γ) (wfVar 1) ⊓
    ∃' (wfClubBlock (wfBVar (α := Fin 2) (n := 1) 0) (wfVar (n := 1) (1 : Fin 2)) ⊓
        wfFinDisj fun c : Ω =>
          wfSubstFormula
            (fun i : Fin 2 => match i with
              | 0 => wfVar (n := 1) (0 : Fin 2)
              | 1 => wfBVar (α := Fin 2) (n := 1) 0)
            (wfRelativize (I.letter c)))

/-- The two-dimensional FO interpretation `Ψ(I)` of Lemma `lem:engelfrieteries` (sharp two-sorted
form): `I_≤^relat(x̂₁, x̂₂, ŷ₁, ŷ₂)` is required on both the off-diagonal and diagonal branches so
that `Ψ(I)` rejects non-reflexive inputs cleanly and satisfies `IsDComplete` for every `I`. -/
noncomputable def psiInterp {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω) :
    TwoDimFOInterp (Option Γ) (Ω ⊕ PsiSep) where
  letter := psiLetter I
  le :=
    ∃' ∃' ∃' ∃' (
      psiAnchors ⊓
      psiAnchorLe I ⊓
      (∼ (wfEq (wfBVar 0) (wfBVar 2) ⊓ wfEq (wfBVar 1) (wfBVar 3)) ⊔
        wfLex2 (wfVar (0, 1)) (wfVar (0, 0)) (wfVar (1, 1)) (wfVar (1, 0))))

/-! ## Preservation of two-sortedness (Remark at end of Section 5.2) -/

/-- Remark at end of Section 5.2: the `Ψ`-construction preserves syntactic two-sortedness. -/
theorem psiInterp_isTwoSorted {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (hI : I.IsTwoSorted) : (psiInterp I).IsTwoSorted := by
  rw [TwoDimFOInterp.isTwoSorted_iff] at hI ⊢
  refine ⟨fun c => ?_, ?_⟩
  · cases c with
    | inl c =>
      exact .inf (.inf (.not (.wfLetter none _)) (.not (.wfLetter none _)))
        (hI.1 c).wfRelativize
    | inr s =>
      cases s with
      | square =>
        refine .inf (.inf (.wfLetter none _) (.not (.wfLetter none _))) (.ex 0 ?_)
        refine .inf (.wfClubBlock (by simp [Fin.snoc])) (.wfFinDisj fun c => ?_)
        refine (hI.1 c).wfRelativize.wfSubstFormula _ fun i => ?_
        fin_cases i <;> simp [Fin.snoc]
      | lozenge =>
        refine .inf (.inf (.not (.wfLetter none _)) (.wfLetter none _)) (.ex 1 ?_)
        refine .inf (.wfClubBlock (by simp [Fin.snoc])) (.wfFinDisj fun c => ?_)
        refine (hI.1 c).wfRelativize.wfSubstFormula _ fun i => ?_
        fin_cases i <;> simp [Fin.snoc]
  · refine .ex 0 (.ex 1 (.ex 0 (.ex 1 ?_)))
    refine .inf (.inf ?_ ?_) (.sup (.not (.inf (.wfEq ?_) (.wfEq ?_))) (.wfLex2 ?_ ?_))
    · refine .inf (.inf (.inf (.wfClubBlock ?_) (.wfClubBlock ?_))
        (.wfClubBlock ?_)) (.wfClubBlock ?_)
      · simp [Fin.snoc]
      · simp [Fin.snoc]
      · simp [Fin.snoc]
      · simp [Fin.snoc]
    · refine hI.2.wfRelativize.wfSubstFormula _ fun p => ?_
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [Fin.snoc]
    · simp [Fin.snoc]
    · simp [Fin.snoc]
    · simp
    · simp

/-! ## Semantic unfolding of `psiLetter` and `psiInterp.le` -/

theorem psiLetter_inl_iff {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (w : List (Option Γ)) (c : Ω) (p : Fin w.length × Fin w.length) :
    wfSat w (psiLetter I (.inl c)) (TwoDimFOInterp.pairAssign p) ↔
      ∃ i j : Fin (stripClub w).length,
        p = (nonClubEmbed w i, nonClubEmbed w j) ∧ I.relLetter (stripClub w) c (i, j) := by
  simp only [psiLetter, wfSat_iff_wfEval, wfEval_inf, wfEval_not, wfEval_wfLetter,
    wfTermEval_wfVar, TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, hrel⟩
    rcases (exists_nonClubEmbed_iff w p.1).1 h1 with ⟨i, hi⟩
    rcases (exists_nonClubEmbed_iff w p.2).1 h2 with ⟨j, hj⟩
    refine ⟨i, j, Prod.ext hi.symm hj.symm, ?_⟩
    have hpa : TwoDimFOInterp.pairAssign p = nonClubEmbed w ∘ TwoDimFOInterp.pairAssign (i, j) := by
      funext k; fin_cases k <;> simp [hi, hj]
    rw [← wfSat_iff_wfEval, hpa, wfSat_wfRelativize] at hrel
    exact (I.relLetter_iff _ _ _).2 hrel
  · rintro ⟨i, j, rfl, hrel⟩
    refine ⟨⟨nonClubEmbed_ne_none w i, nonClubEmbed_ne_none w j⟩, ?_⟩
    have hpa : TwoDimFOInterp.pairAssign (nonClubEmbed w i, nonClubEmbed w j) =
        nonClubEmbed w ∘ TwoDimFOInterp.pairAssign (i, j) := by
      funext k; fin_cases k <;> simp
    rw [← wfSat_iff_wfEval, hpa, wfSat_wfRelativize]
    exact (I.relLetter_iff _ _ _).1 hrel

theorem psiLetter_square_iff {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (w : List (Option Γ)) (p : Fin w.length × Fin w.length) :
    wfSat w (psiLetter I (.inr .square)) (TwoDimFOInterp.pairAssign p) ↔
      w[p.1] = none ∧
      ∃ i j : Fin (stripClub w).length,
        IsClubBlock w (nonClubEmbed w i) p.1 ∧ p.2 = nonClubEmbed w j ∧
        (i, j) ∈ I.dom (stripClub w) := by
  simp only [psiLetter, wfSat_iff_wfEval, wfEval_inf, wfEval_not, wfEval_wfLetter, wfEval_ex,
    wfEval_wfClubBlock, wfEval_wfFinDisj, wfEval_wfSubstFormula, wfTermEval_wfVar,
    wfTermEval_wfBVar, TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, a, hblk, c, hc⟩
    have hsnoc : (Fin.snoc (α := fun _ => Fin w.length) Fin.elim0 a) 0 = a := by simp [Fin.snoc]
    rw [hsnoc] at hblk
    rcases (exists_nonClubEmbed_iff w a).1 ((isClubBlock_iff w a p.1).1 hblk).2.1 with ⟨i, rfl⟩
    rcases (exists_nonClubEmbed_iff w p.2).1 h2 with ⟨j, hj⟩
    refine ⟨h1, i, j, hblk, hj.symm, (I.mem_dom_iff _ _).2 ⟨c, ?_⟩⟩
    have hpa : (fun k : Fin 2 =>
        wfTermEval w (match k with
          | 0 => wfBVar (α := Fin 2) (n := 1) 0
          | 1 => wfVar (n := 1) (1 : Fin 2))
          (TwoDimFOInterp.pairAssign p) (Fin.snoc Fin.elim0 (nonClubEmbed w i))) =
        nonClubEmbed w ∘ TwoDimFOInterp.pairAssign (i, j) := by
      funext k; fin_cases k <;> simp [Fin.snoc, hj]
    rw [hpa, ← wfSat_iff_wfEval, wfSat_wfRelativize] at hc
    exact (I.relLetter_iff _ _ _).2 hc
  · rintro ⟨h1, i, j, hblk, hj, hdom⟩
    rcases (I.mem_dom_iff _ _).1 hdom with ⟨c, hc⟩
    refine ⟨⟨h1, by simp only [hj]; exact nonClubEmbed_ne_none w j⟩, nonClubEmbed w i, ?_, c, ?_⟩
    · simpa [Fin.snoc] using hblk
    · have hpa : (fun k : Fin 2 =>
          wfTermEval w (match k with
            | 0 => wfBVar (α := Fin 2) (n := 1) 0
            | 1 => wfVar (n := 1) (1 : Fin 2))
            (TwoDimFOInterp.pairAssign p) (Fin.snoc Fin.elim0 (nonClubEmbed w i))) =
          nonClubEmbed w ∘ TwoDimFOInterp.pairAssign (i, j) := by
        funext k; fin_cases k <;> simp [Fin.snoc, hj]
      rw [hpa, ← wfSat_iff_wfEval, wfSat_wfRelativize]
      exact (I.relLetter_iff _ _ _).1 hc

theorem psiLetter_lozenge_iff {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (w : List (Option Γ)) (p : Fin w.length × Fin w.length) :
    wfSat w (psiLetter I (.inr .lozenge)) (TwoDimFOInterp.pairAssign p) ↔
      w[p.2] = none ∧
      ∃ i j : Fin (stripClub w).length,
        p.1 = nonClubEmbed w i ∧ IsClubBlock w (nonClubEmbed w j) p.2 ∧
        (i, j) ∈ I.dom (stripClub w) := by
  simp only [psiLetter, wfSat_iff_wfEval, wfEval_inf, wfEval_not, wfEval_wfLetter, wfEval_ex,
    wfEval_wfClubBlock, wfEval_wfFinDisj, wfEval_wfSubstFormula, wfTermEval_wfVar,
    wfTermEval_wfBVar, TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, b, hblk, c, hc⟩
    have hsnoc : (Fin.snoc (α := fun _ => Fin w.length) Fin.elim0 b) 0 = b := by simp [Fin.snoc]
    rw [hsnoc] at hblk
    rcases (exists_nonClubEmbed_iff w p.1).1 h1 with ⟨i, hi⟩
    rcases (exists_nonClubEmbed_iff w b).1 ((isClubBlock_iff w b p.2).1 hblk).2.1 with ⟨j, rfl⟩
    refine ⟨h2, i, j, hi.symm, hblk, (I.mem_dom_iff _ _).2 ⟨c, ?_⟩⟩
    have hpa : (fun k : Fin 2 =>
        wfTermEval w (match k with
          | 0 => wfVar (n := 1) (0 : Fin 2)
          | 1 => wfBVar (α := Fin 2) (n := 1) 0)
          (TwoDimFOInterp.pairAssign p) (Fin.snoc Fin.elim0 (nonClubEmbed w j))) =
        nonClubEmbed w ∘ TwoDimFOInterp.pairAssign (i, j) := by
      funext k; fin_cases k <;> simp [Fin.snoc, hi]
    rw [hpa, ← wfSat_iff_wfEval, wfSat_wfRelativize] at hc
    exact (I.relLetter_iff _ _ _).2 hc
  · rintro ⟨h2, i, j, hi, hblk, hdom⟩
    rcases (I.mem_dom_iff _ _).1 hdom with ⟨c, hc⟩
    refine ⟨⟨by simp only [hi]; exact nonClubEmbed_ne_none w i, h2⟩, nonClubEmbed w j, ?_, c, ?_⟩
    · simpa [Fin.snoc] using hblk
    · have hpa : (fun k : Fin 2 =>
          wfTermEval w (match k with
            | 0 => wfVar (n := 1) (0 : Fin 2)
            | 1 => wfBVar (α := Fin 2) (n := 1) 0)
            (TwoDimFOInterp.pairAssign p) (Fin.snoc Fin.elim0 (nonClubEmbed w j))) =
          nonClubEmbed w ∘ TwoDimFOInterp.pairAssign (i, j) := by
        funext k; fin_cases k <;> simp [Fin.snoc, hi]
      rw [hpa, ← wfSat_iff_wfEval, wfSat_wfRelativize]
      exact (I.relLetter_iff _ _ _).1 hc

theorem psiInterp_relLetter_iff {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (w : List (Option Γ)) (s : Ω ⊕ PsiSep) (p : Fin w.length × Fin w.length) :
    (psiInterp I).relLetter w s p ↔ wfSat w (psiLetter I s) (TwoDimFOInterp.pairAssign p) :=
  (psiInterp I).relLetter_iff w s p

theorem wfEval_psiAnchors {Γ : Type*} (w : List (Option Γ))
    (p q : Fin w.length × Fin w.length) (xs : Fin 4 → Fin w.length) :
    wfEval w psiAnchors (TwoDimFOInterp.pairPairAssign p q) xs ↔
      (((IsClubBlock w (xs 0) p.1 ∧ IsClubBlock w (xs 1) p.2) ∧
        IsClubBlock w (xs 2) q.1) ∧ IsClubBlock w (xs 3) q.2) := by
  simp only [psiAnchors, wfEval_inf, wfEval_wfClubBlock, wfTermEval_wfBVar, wfTermEval_wfVar,
    TwoDimFOInterp.pairPairAssign_zero, TwoDimFOInterp.pairPairAssign_one,
    TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one]

theorem wfEval_psiAnchorLe {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (w : List (Option Γ))
    (p q : Fin w.length × Fin w.length) (xs : Fin 4 → Fin w.length) :
    wfEval w (psiAnchorLe I) (TwoDimFOInterp.pairPairAssign p q) xs ↔
      wfSat w (wfRelativize I.le) (TwoDimFOInterp.pairPairAssign (xs 0, xs 1) (xs 2, xs 3)) := by
  simp only [psiAnchorLe, wfEval_wfSubstFormula, wfSat_iff_wfEval]
  have hfun : (fun a : Fin 2 × Fin 2 =>
      wfTermEval w
        (match a with
          | (0, 0) => wfBVar 0
          | (0, 1) => wfBVar 1
          | (1, 0) => wfBVar 2
          | (1, 1) => wfBVar 3)
        (TwoDimFOInterp.pairPairAssign p q) xs) =
      TwoDimFOInterp.pairPairAssign (xs 0, xs 1) (xs 2, xs 3) := by
    funext k
    rcases k with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [TwoDimFOInterp.pairPairAssign_zero, TwoDimFOInterp.pairPairAssign_one,
        TwoDimFOInterp.pairAssign_zero, TwoDimFOInterp.pairAssign_one]
  rw [hfun]

theorem psiRelLe_iff {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (w : List (Option Γ)) (p q : Fin w.length × Fin w.length) :
    (psiInterp I).relLe w p q ↔
      ∃ i₁ i₂ j₁ j₂ : Fin (stripClub w).length,
        IsClubBlock w (nonClubEmbed w i₁) p.1 ∧
        IsClubBlock w (nonClubEmbed w i₂) p.2 ∧
        IsClubBlock w (nonClubEmbed w j₁) q.1 ∧
        IsClubBlock w (nonClubEmbed w j₂) q.2 ∧
        I.relLe (stripClub w) (i₁, i₂) (j₁, j₂) ∧
        ((i₁, i₂) ≠ (j₁, j₂) ∨ p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 ≤ q.1)) := by
  have hs4 : ∀ a b c d : Fin w.length,
      let f : Fin 4 → Fin w.length :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d
      f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
    intro a b c d
    exact ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc]⟩
  rw [TwoDimFOInterp.relLe_iff]
  simp only [psiInterp, psiAnchors, psiAnchorLe, wfSat_iff_wfEval, wfEval_ex, wfEval_inf,
    wfEval_sup, wfEval_not, wfEval_wfClubBlock, wfEval_wfSubstFormula, wfEval_wfEq,
    wfEval_wfLex2, wfTermEval_wfVar, wfTermEval_wfBVar, TwoDimFOInterp.pairPairAssign_zero,
    TwoDimFOInterp.pairPairAssign_one, TwoDimFOInterp.pairAssign_zero,
    TwoDimFOInterp.pairAssign_one]
  constructor
  · rintro ⟨a₁, a₂, b₁, b₂, ⟨⟨⟨⟨⟨ha₁, ha₂⟩, hb₁⟩, hb₂⟩, hle⟩, hbr⟩⟩
    have h4 := hs4 a₁ a₂ b₁ b₂
    dsimp only at h4
    rw [h4.1] at ha₁ hbr
    rw [h4.2.1] at ha₂ hbr
    rw [h4.2.2.1] at hb₁ hbr
    rw [h4.2.2.2] at hb₂ hbr
    rcases (exists_nonClubEmbed_iff w a₁).1 ((isClubBlock_iff w a₁ p.1).1 ha₁).2.1 with ⟨i₁, rfl⟩
    rcases (exists_nonClubEmbed_iff w a₂).1 ((isClubBlock_iff w a₂ p.2).1 ha₂).2.1 with ⟨i₂, rfl⟩
    rcases (exists_nonClubEmbed_iff w b₁).1 ((isClubBlock_iff w b₁ q.1).1 hb₁).2.1 with ⟨j₁, rfl⟩
    rcases (exists_nonClubEmbed_iff w b₂).1 ((isClubBlock_iff w b₂ q.2).1 hb₂).2.1 with ⟨j₂, rfl⟩
    refine ⟨i₁, i₂, j₁, j₂, ha₁, ha₂, hb₁, hb₂, ?_, ?_⟩
    · have hpa : (fun x : Fin 2 × Fin 2 =>
          wfTermEval w (match x with
            | (0, 0) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 0
            | (0, 1) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 1
            | (1, 0) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 2
            | (1, 1) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 3)
            (TwoDimFOInterp.pairPairAssign p q)
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 (nonClubEmbed w i₁))
              (nonClubEmbed w i₂)) (nonClubEmbed w j₁)) (nonClubEmbed w j₂))) =
          nonClubEmbed w ∘ TwoDimFOInterp.pairPairAssign (i₁, i₂) (j₁, j₂) := by
        funext ⟨x, y⟩
        fin_cases x <;> fin_cases y <;> simp [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
      rw [hpa, ← wfSat_iff_wfEval, wfSat_wfRelativize] at hle
      exact (I.relLe_iff _ _ _).2 hle
    · rcases hbr with hne | hlex
      · left; intro heq
        rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩
        exact hne ⟨rfl, rfl⟩
      · right; exact hlex
  · rintro ⟨i₁, i₂, j₁, j₂, ha₁, ha₂, hb₁, hb₂, hle, hbr⟩
    refine ⟨nonClubEmbed w i₁, nonClubEmbed w i₂, nonClubEmbed w j₁, nonClubEmbed w j₂, ?_⟩
    have h4 := hs4 (nonClubEmbed w i₁) (nonClubEmbed w i₂) (nonClubEmbed w j₁)
      (nonClubEmbed w j₂)
    dsimp only at h4
    have hpa : (fun x : Fin 2 × Fin 2 =>
        wfTermEval w (match x with
          | (0, 0) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 0
          | (0, 1) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 1
          | (1, 0) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 2
          | (1, 1) => wfBVar (α := Fin 2 × Fin 2) (n := 4) 3)
          (TwoDimFOInterp.pairPairAssign p q)
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 (nonClubEmbed w i₁))
            (nonClubEmbed w i₂)) (nonClubEmbed w j₁)) (nonClubEmbed w j₂))) =
        nonClubEmbed w ∘ TwoDimFOInterp.pairPairAssign (i₁, i₂) (j₁, j₂) := by
      funext ⟨x, y⟩
      fin_cases x <;> fin_cases y <;> simp [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [h4.1]; exact ha₁
    · rw [h4.2.1]; exact ha₂
    · rw [h4.2.2.1]; exact hb₁
    · rw [h4.2.2.2]; exact hb₂
    · rw [hpa, ← wfSat_iff_wfEval, wfSat_wfRelativize]; exact (I.relLe_iff _ _ _).1 hle
    · rw [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
      rcases hbr with hne | hlex
      · left; rintro ⟨h1, h2⟩
        exact hne (Prod.ext (nonClubEmbed_injective w h1) (nonClubEmbed_injective w h2))
      · right; exact hlex

/-! ## Proof of Lemma `lem:engelfrieteries` (`psiInterp_isDComplete`) -/

private def psiMkSq {Γ Ω : Type*} (w : List (Option Γ)) (i j : Fin (stripClub w).length) :
    List ((Fin w.length × Fin w.length) × (Ω ⊕ PsiSep)) :=
  (List.finRange (clubLen w i)).map fun d =>
    ((⟨(nonClubEmbed w i).1 + 1 + d.1, by
      have := nextNonClub_le_length w i; have := d.2; simp only [clubLen] at this; omega⟩,
      nonClubEmbed w j), .inr .square)

private def psiMkLoz {Γ Ω : Type*} (w : List (Option Γ)) (i j : Fin (stripClub w).length) :
    List ((Fin w.length × Fin w.length) × (Ω ⊕ PsiSep)) :=
  (List.finRange (clubLen w j)).map fun d =>
    ((nonClubEmbed w i,
      ⟨(nonClubEmbed w j).1 + 1 + d.1, by
        have := nextNonClub_le_length w j; have := d.2; simp only [clubLen] at this; omega⟩),
      .inr .lozenge)

private def psiBlock {Γ Ω : Type*} (w : List (Option Γ)) (i j : Fin (stripClub w).length) (c : Ω) :
    List ((Fin w.length × Fin w.length) × (Ω ⊕ PsiSep)) :=
  ((nonClubEmbed w i, nonClubEmbed w j), .inl c) :: (psiMkSq w i j ++ psiMkLoz w i j)

/-- Exact evaluation of `psiInterp I` on any word `w : List (Option Γ)` whose stripped word
`u = stripClub w` has a representation `I.Represents u v`. -/
private theorem psiInterp_represents_of_represents {Γ Ω : Type*} [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) (w : List (Option Γ)) (v : List Ω)
    (e : { p : Fin (stripClub w).length × Fin (stripClub w).length //
      p ∈ I.dom (stripClub w) } ≃ Fin v.length)
    (hlet : ∀ p c, I.relLetter (stripClub w) c p.1 ↔ v[e p] = c)
    (hle : ∀ p q, I.relLe (stripClub w) p.1 q.1 ↔ e p ≤ e q) :
    let orig (r : Fin v.length) := (e.symm r).1
    let ws : Fin (v.length + 1) → List PsiSep := fun idx =>
      if h : idx.1 = 0 then []
      else
        List.replicate (clubLen w (orig ⟨idx.1 - 1, by omega⟩).1) .square ++
        List.replicate (clubLen w (orig ⟨idx.1 - 1, by omega⟩).2) .lozenge
    (psiInterp I).Represents w (interleaveSep v ws) := by
  intro orig ws
  let u := stripClub w
  let block (r : Fin v.length) : List ((Fin w.length × Fin w.length) × (Ω ⊕ PsiSep)) :=
    psiBlock w (orig r).1 (orig r).2 v[r]
  let entries : List ((Fin w.length × Fin w.length) × (Ω ⊕ PsiSep)) :=
    (List.finRange v.length).flatMap block
  have hmap_snd : entries.map Prod.snd = interleaveSep v ws := by
    have hws0 : ws 0 = [] := by simp [ws]
    have hws_succ : ∀ r : Fin v.length,
        ws r.succ = List.replicate (clubLen w (orig r).1) .square ++
          List.replicate (clubLen w (orig r).2) .lozenge := by
      intro r; simp [ws]
    have hblock_snd : ∀ r : Fin v.length,
        (block r).map Prod.snd = .inl v[r] :: (ws r.succ).map Sum.inr := by
      intro r
      simp only [block, psiBlock, psiMkSq, psiMkLoz, List.map_cons, List.map_append, List.map_map,
        Function.comp_def, List.map_const', List.length_finRange, hws_succ r, List.map_replicate]
    have hflat : entries.map Prod.snd =
        (List.finRange v.length).flatMap fun r => .inl v[r] :: (ws r.succ).map Sum.inr := by
      simp only [entries, List.map_flatMap, hblock_snd]
    have hinter : interleaveSep v ws =
        (List.finRange v.length).flatMap fun r => .inl v[r] :: (ws r.succ).map Sum.inr := by
      rw [interleaveSep_eq]
      have hshift : ∀ (l : List (Fin v.length)) (hcons : ∀ k : ℕ, (hk : k < l.length) →
          l[k].1 = k) (hlen : l.length ≤ v.length),
          (l.flatMap fun r => (ws r.castSucc).map Sum.inr ++ [.inl (v[r])]) ++
            (ws ⟨l.length, Nat.lt_succ_of_le hlen⟩).map Sum.inr =
          l.flatMap fun r => .inl (v[r]) :: (ws r.succ).map Sum.inr := by
        intro l
        induction l using List.reverseRecOn with
        | nil => intro _ _; simp [hws0]
        | append_singleton l a ih =>
          intro hcons hlen
          have hlen' : l.length ≤ v.length := by simp at hlen; omega
          have ha_val : a.1 = l.length := by
            have h := hcons l.length (by simp)
            simpa using h
          have hcons' : ∀ k (hk : k < l.length), l[k].1 = k := by
            intro k hk
            have h := hcons k (by simp; omega)
            simpa [List.getElem_append_left hk] using h
          have ha_cast : a.castSucc = ⟨l.length, Nat.lt_succ_of_le hlen'⟩ :=
            Fin.ext (by simp [ha_val])
          have ha_succ : a.succ = ⟨(l ++ [a]).length, Nat.lt_succ_of_le hlen⟩ :=
            Fin.ext (by simp [ha_val])
          simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          rw [← List.append_assoc (l.flatMap _), ha_cast, ih hcons' hlen']
          simp [ha_succ]
      have hfin := hshift (List.finRange v.length) (fun k hk => by simp) (by simp)
      simpa [Fin.last] using hfin
    rw [hflat, hinter]
  have hblock_letter : ∀ r : Fin v.length, ∀ q ∈ block r,
      ∀ s : Ω ⊕ PsiSep, (psiInterp I).relLetter w s q.1 ↔ q.2 = s := by
    intro r q hq s
    have horig_mem : orig r ∈ I.dom u := (e.symm r).2
    have hvr : I.relLetter u v[r] (orig r) := by
      have h := hlet (e.symm r) v[r]
      simpa using h.2 (by simp)
    have huniq_u : ∀ c : Ω, I.relLetter u c (orig r) ↔ v[r] = c := by
      intro c; have h := hlet (e.symm r) c; simpa using h
    rw [TwoDimFOInterp.relLetter_iff]
    dsimp only [psiInterp]
    simp only [block, psiBlock, List.mem_cons, List.mem_append, psiMkSq, psiMkLoz, List.mem_map,
      List.mem_finRange, true_and] at hq
    rcases hq with rfl | ⟨d, rfl⟩ | ⟨d, rfl⟩
    · cases s with
      | inl c =>
        rw [psiLetter_inl_iff]
        constructor
        · rintro ⟨i', j', heq, hc⟩
          have hi := nonClubEmbed_injective w (Prod.ext_iff.1 heq).1
          have hj := nonClubEmbed_injective w (Prod.ext_iff.1 heq).2
          subst hi; subst hj
          exact congrArg Sum.inl ((huniq_u c).1 hc)
        · intro hs; cases hs; exact ⟨(orig r).1, (orig r).2, rfl, hvr⟩
      | inr t =>
        cases t with
        | square =>
          simp only [reduceCtorEq, iff_false]
          rw [psiLetter_square_iff]
          rintro ⟨hnone, _⟩; exact nonClubEmbed_ne_none w (orig r).1 hnone
        | lozenge =>
          simp only [reduceCtorEq, iff_false]
          rw [psiLetter_lozenge_iff]
          rintro ⟨hnone, _⟩; exact nonClubEmbed_ne_none w (orig r).2 hnone
    · let x : Fin w.length := ⟨(nonClubEmbed w (orig r).1).1 + 1 + d.1, by
        have := nextNonClub_le_length w (orig r).1; have := d.2; simp only [clubLen] at this; omega⟩
      have hblk : IsClubBlock w (nonClubEmbed w (orig r).1) x := by
        have hlt : x.1 < nextNonClub w (orig r).1 := by
          have := d.2; simp only [clubLen] at this; dsimp only [x]; omega
        have h := (clubBlock_iff_lt_nextNonClub w (orig r).1 x).2 ⟨by dsimp only [x]; omega, hlt⟩
        exact (isClubBlock_iff _ _ _).2 ⟨h.1, nonClubEmbed_ne_none w (orig r).1, h.2⟩
      have hx_none : w[x] = none :=
        ((isClubBlock_iff _ _ _).1 hblk).2.2 x
          (show (nonClubEmbed w (orig r).1).1 < (nonClubEmbed w (orig r).1).1 + 1 + d.1 by omega)
          le_rfl
      cases s with
      | inl c =>
        simp only [reduceCtorEq, iff_false]
        rw [psiLetter_inl_iff]
        rintro ⟨i', _, heq, _⟩
        have hxi : x = nonClubEmbed w i' := (Prod.ext_iff.1 heq).1
        exact nonClubEmbed_ne_none w i' (by simp only [← hxi]; exact hx_none)
      | inr t =>
        cases t with
        | square =>
          simp only [iff_true]
          rw [psiLetter_square_iff]
          exact ⟨hx_none, (orig r).1, (orig r).2, hblk, rfl, horig_mem⟩
        | lozenge =>
          simp only [Sum.inr.injEq, reduceCtorEq, iff_false]
          rw [psiLetter_lozenge_iff]
          rintro ⟨hnone, _⟩; exact nonClubEmbed_ne_none w (orig r).2 hnone
    · let y : Fin w.length := ⟨(nonClubEmbed w (orig r).2).1 + 1 + d.1, by
        have := nextNonClub_le_length w (orig r).2; have := d.2; simp only [clubLen] at this; omega⟩
      have hblk : IsClubBlock w (nonClubEmbed w (orig r).2) y := by
        have hlt : y.1 < nextNonClub w (orig r).2 := by
          have := d.2; simp only [clubLen] at this; dsimp only [y]; omega
        have h := (clubBlock_iff_lt_nextNonClub w (orig r).2 y).2 ⟨by dsimp only [y]; omega, hlt⟩
        exact (isClubBlock_iff _ _ _).2 ⟨h.1, nonClubEmbed_ne_none w (orig r).2, h.2⟩
      have hy_none : w[y] = none :=
        ((isClubBlock_iff _ _ _).1 hblk).2.2 y
          (show (nonClubEmbed w (orig r).2).1 < (nonClubEmbed w (orig r).2).1 + 1 + d.1 by omega)
          le_rfl
      cases s with
      | inl c =>
        simp only [reduceCtorEq, iff_false]
        rw [psiLetter_inl_iff]
        rintro ⟨_, j', heq, _⟩
        have hyj : y = nonClubEmbed w j' := (Prod.ext_iff.1 heq).2
        exact nonClubEmbed_ne_none w j' (by simp only [← hyj]; exact hy_none)
      | inr t =>
        cases t with
        | square =>
          simp only [Sum.inr.injEq, reduceCtorEq, iff_false]
          rw [psiLetter_square_iff]
          rintro ⟨hnone, _⟩; exact nonClubEmbed_ne_none w (orig r).1 hnone
        | lozenge =>
          simp only [iff_true]
          rw [psiLetter_lozenge_iff]
          exact ⟨hy_none, (orig r).1, (orig r).2, rfl, hblk, horig_mem⟩
  have hcomplete : ∀ p ∈ (psiInterp I).dom w, ∃ q ∈ entries, q.1 = p := by
    intro p hp
    rcases ((psiInterp I).mem_dom_iff w p).1 hp with ⟨s, hs⟩
    rw [TwoDimFOInterp.relLetter_iff] at hs
    dsimp only [psiInterp] at hs
    cases s with
    | inl c =>
      rcases (psiLetter_inl_iff I w c p).1 hs with ⟨i, j, rfl, hc⟩
      let r : Fin v.length := e ⟨(i, j), (I.mem_dom_iff _ _).2 ⟨c, hc⟩⟩
      have horig : orig r = (i, j) := by simp [orig, r]
      refine ⟨((nonClubEmbed w (orig r).1, nonClubEmbed w (orig r).2), .inl v[r]),
        List.mem_flatMap.2 ⟨r, List.mem_finRange r, List.mem_cons_self⟩, by simp [horig]⟩
    | inr t =>
      cases t with
      | square =>
        rcases (psiLetter_square_iff I w p).1 hs with ⟨hp1_none, i, j, hblk, hj, hdom⟩
        let r : Fin v.length := e ⟨(i, j), hdom⟩
        have horig : orig r = (i, j) := by simp [orig, r]
        have hblk' := (isClubBlock_iff _ _ _).1 hblk
        have hlt_next := (clubBlock_iff_lt_nextNonClub w i p.1).1 ⟨hblk'.1, hblk'.2.2⟩
        have hgt : (nonClubEmbed w i).1 < p.1.1 := by
          rcases Nat.eq_or_lt_of_le hlt_next.1 with heq | hlt
          · have hfeq : nonClubEmbed w i = p.1 := Fin.ext heq
            exact absurd (by simp only [hfeq]; exact hp1_none) (nonClubEmbed_ne_none w i)
          · exact hlt
        let d : Fin (clubLen w (orig r).1) :=
          ⟨p.1.1 - (nonClubEmbed w (orig r).1).1 - 1, by simp only [clubLen, horig]; omega⟩
        refine ⟨((⟨(nonClubEmbed w (orig r).1).1 + 1 + d.1, by
          have := nextNonClub_le_length w (orig r).1; have := d.2
          simp only [clubLen] at this; omega⟩, nonClubEmbed w (orig r).2), .inr .square), ?_, ?_⟩
        · refine List.mem_flatMap.2 ⟨r, List.mem_finRange r, ?_⟩
          simp only [block, psiBlock, List.mem_cons, List.mem_append, psiMkSq, List.mem_map,
            List.mem_finRange, true_and]
          exact Or.inr (Or.inl ⟨d, rfl⟩)
        · exact Prod.ext (Fin.ext (by simp only [d, horig]; omega)) (by simp [horig, hj])
      | lozenge =>
        rcases (psiLetter_lozenge_iff I w p).1 hs with ⟨hp2_none, i, j, hi, hblk, hdom⟩
        let r : Fin v.length := e ⟨(i, j), hdom⟩
        have horig : orig r = (i, j) := by simp [orig, r]
        have hblk' := (isClubBlock_iff _ _ _).1 hblk
        have hlt_next := (clubBlock_iff_lt_nextNonClub w j p.2).1 ⟨hblk'.1, hblk'.2.2⟩
        have hgt : (nonClubEmbed w j).1 < p.2.1 := by
          rcases Nat.eq_or_lt_of_le hlt_next.1 with heq | hlt
          · have hfeq : nonClubEmbed w j = p.2 := Fin.ext heq
            exact absurd (by simp only [hfeq]; exact hp2_none) (nonClubEmbed_ne_none w j)
          · exact hlt
        let d : Fin (clubLen w (orig r).2) :=
          ⟨p.2.1 - (nonClubEmbed w (orig r).2).1 - 1, by simp only [clubLen, horig]; omega⟩
        refine ⟨((nonClubEmbed w (orig r).1, ⟨(nonClubEmbed w (orig r).2).1 + 1 + d.1, by
          have := nextNonClub_le_length w (orig r).2; have := d.2
          simp only [clubLen] at this; omega⟩), .inr .lozenge), ?_, ?_⟩
        · refine List.mem_flatMap.2 ⟨r, List.mem_finRange r, ?_⟩
          simp only [block, psiBlock, List.mem_cons, List.mem_append, psiMkLoz, List.mem_map,
            List.mem_finRange, true_and]
          exact Or.inr (Or.inr ⟨d, rfl⟩)
        · exact Prod.ext (by simp [horig, hi]) (Fin.ext (by simp only [d, horig]; omega))
  have hblock_anc : ∀ r : Fin v.length, ∀ q ∈ block r,
      IsClubBlock w (nonClubEmbed w (orig r).1) q.1.1 ∧
      IsClubBlock w (nonClubEmbed w (orig r).2) q.1.2 := by
    intro r q hq
    have hrefl_blk : ∀ k : Fin u.length, IsClubBlock w (nonClubEmbed w k) (nonClubEmbed w k) :=
      fun k => (isClubBlock_iff _ _ _).2
        ⟨le_rfl, nonClubEmbed_ne_none w k, fun z h1 h2 => absurd h1 (not_lt.2 h2)⟩
    simp only [block, psiBlock, List.mem_cons, List.mem_append, psiMkSq, psiMkLoz, List.mem_map,
      List.mem_finRange, true_and] at hq
    rcases hq with rfl | ⟨d, rfl⟩ | ⟨d, rfl⟩
    · exact ⟨hrefl_blk _, hrefl_blk _⟩
    · have h1 := (clubBlock_iff_lt_nextNonClub w (orig r).1
        ⟨(nonClubEmbed w (orig r).1).1 + 1 + d.1, by
          have := nextNonClub_le_length w (orig r).1; have := d.2
          simp only [clubLen] at this; omega⟩).2
        ⟨by dsimp only; omega, by dsimp only; have := d.2; simp only [clubLen] at this; omega⟩
      exact ⟨(isClubBlock_iff _ _ _).2 ⟨h1.1, nonClubEmbed_ne_none w _, h1.2⟩, hrefl_blk _⟩
    · have h2 := (clubBlock_iff_lt_nextNonClub w (orig r).2
        ⟨(nonClubEmbed w (orig r).2).1 + 1 + d.1, by
          have := nextNonClub_le_length w (orig r).2; have := d.2
          simp only [clubLen] at this; omega⟩).2
        ⟨by dsimp only; omega, by dsimp only; have := d.2; simp only [clubLen] at this; omega⟩
      exact ⟨hrefl_blk _, (isClubBlock_iff _ _ _).2 ⟨h2.1, nonClubEmbed_ne_none w _, h2.2⟩⟩
  let strictPsi (p q : Fin w.length × Fin w.length) : Prop :=
    (psiInterp I).relLe w p q ∧ ¬ (psiInterp I).relLe w q p
  have hblock_pw : ∀ r : Fin v.length, (block r).Pairwise (fun a b => strictPsi a.1 b.1) := by
    intro r
    have hrefl_r : I.relLe u (orig r) (orig r) := (hle (e.symm r) (e.symm r)).2 le_rfl
    have hlex_strict : ∀ a b : (Fin w.length × Fin w.length) × (Ω ⊕ PsiSep),
        a ∈ block r → b ∈ block r →
        (a.1.2 < b.1.2 ∨ (a.1.2 = b.1.2 ∧ a.1.1 < b.1.1)) → strictPsi a.1 b.1 := by
      intro a b ha hb hlt
      have ha_anc := hblock_anc r a ha
      have hb_anc := hblock_anc r b hb
      refine ⟨?_, ?_⟩
      · rw [psiRelLe_iff]
        refine ⟨(orig r).1, (orig r).2, (orig r).1, (orig r).2,
          ha_anc.1, ha_anc.2, hb_anc.1, hb_anc.2, hrefl_r, Or.inr ?_⟩
        rcases hlt with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, le_of_lt h2⟩
      · rw [psiRelLe_iff]
        rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, _, hbr⟩
        have hi₁ := nonClubEmbed_injective w (wfClubBlock_unique h1 hb_anc.1)
        have hi₂ := nonClubEmbed_injective w (wfClubBlock_unique h2 hb_anc.2)
        have hj₁ := nonClubEmbed_injective w (wfClubBlock_unique h3 ha_anc.1)
        have hj₂ := nonClubEmbed_injective w (wfClubBlock_unique h4 ha_anc.2)
        subst hi₁; subst hi₂; subst hj₁; subst hj₂
        rcases hbr with hne | h2' | ⟨heq2, h1'⟩
        · exact hne rfl
        · rcases hlt with hlt2 | ⟨heq2, _⟩
          · exact absurd hlt2 (not_lt.2 (le_of_lt h2'))
          · rw [heq2] at h2'; exact lt_irrefl _ h2'
        · rcases hlt with hlt2 | ⟨_, hlt1⟩
          · rw [heq2] at hlt2; exact lt_irrefl _ hlt2
          · exact absurd hlt1 (not_lt.2 h1')
    have hpw_sq : (psiMkSq (Ω := Ω) w (orig r).1 (orig r).2).Pairwise
        (fun a b => strictPsi a.1 b.1) := by
      rw [List.pairwise_iff_getElem]
      intro x y hx hy hxy
      refine hlex_strict _ _
        (by simp [block, psiBlock, List.getElem_mem hx])
        (by simp [block, psiBlock, List.getElem_mem hy]) (Or.inr ?_)
      simp only [psiMkSq, List.getElem_map, List.getElem_finRange]
      refine ⟨trivial, ?_⟩
      change (nonClubEmbed w (orig r).1).1 + 1 + x < (nonClubEmbed w (orig r).1).1 + 1 + y
      omega
    have hpw_loz : (psiMkLoz (Ω := Ω) w (orig r).1 (orig r).2).Pairwise
        (fun a b => strictPsi a.1 b.1) := by
      rw [List.pairwise_iff_getElem]
      intro x y hx hy hxy
      refine hlex_strict _ _
        (by simp [block, psiBlock, List.getElem_mem hx])
        (by simp [block, psiBlock, List.getElem_mem hy]) (Or.inl ?_)
      simp only [psiMkLoz, List.getElem_map, List.getElem_finRange]
      change (nonClubEmbed w (orig r).2).1 + 1 + x < (nonClubEmbed w (orig r).2).1 + 1 + y
      omega
    refine List.pairwise_cons.2 ⟨fun b hb => ?_, List.pairwise_append.2 ⟨hpw_sq, hpw_loz, ?_⟩⟩
    · refine hlex_strict _ _ List.mem_cons_self (List.mem_cons_of_mem _ hb) ?_
      simp only [List.mem_append, psiMkSq, psiMkLoz, List.mem_map, List.mem_finRange,
        true_and] at hb
      rcases hb with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · refine Or.inr ⟨rfl, ?_⟩
        change (nonClubEmbed w (orig r).1).1 < (nonClubEmbed w (orig r).1).1 + 1 + d.1
        omega
      · refine Or.inl ?_
        change (nonClubEmbed w (orig r).2).1 < (nonClubEmbed w (orig r).2).1 + 1 + d.1
        omega
    · intro a ha b hb
      refine hlex_strict _ _ (List.mem_cons_of_mem _ (List.mem_append_left _ ha))
        (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) ?_
      simp only [psiMkSq, psiMkLoz, List.mem_map, List.mem_finRange, true_and] at ha hb
      rcases ha with ⟨_, rfl⟩; rcases hb with ⟨d, rfl⟩
      refine Or.inl ?_
      change (nonClubEmbed w (orig r).2).1 < (nonClubEmbed w (orig r).2).1 + 1 + d.1
      omega
  have hentries_pw : entries.Pairwise (fun a b => strictPsi a.1 b.1) := by
    refine List.pairwise_flatMap.2 ⟨fun r _ => hblock_pw r, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro r₁ r₂ hr₁ hr₂ hrlt a ha b hb
    have ha_anc := hblock_anc (List.finRange v.length)[r₁] a ha
    have hb_anc := hblock_anc (List.finRange v.length)[r₂] b hb
    have hlt_r : (List.finRange v.length)[r₁] < (List.finRange v.length)[r₂] := by
      simpa [Fin.lt_def] using hrlt
    have hne_orig : orig (List.finRange v.length)[r₁] ≠ orig (List.finRange v.length)[r₂] := by
      intro heq
      exact ne_of_lt hlt_r (e.symm.injective (Subtype.ext heq))
    have hle_u : I.relLe u (orig (List.finRange v.length)[r₁])
        (orig (List.finRange v.length)[r₂]) := by
      rw [hle (e.symm _) (e.symm _)]; simp only [Equiv.apply_symm_apply]; exact le_of_lt hlt_r
    have hnot_u : ¬ I.relLe u (orig (List.finRange v.length)[r₂])
        (orig (List.finRange v.length)[r₁]) := by
      rw [hle (e.symm _) (e.symm _)]; simp only [Equiv.apply_symm_apply]; exact not_le.2 hlt_r
    refine ⟨?_, ?_⟩
    · rw [psiRelLe_iff]
      exact ⟨(orig _).1, (orig _).2, (orig _).1, (orig _).2,
        ha_anc.1, ha_anc.2, hb_anc.1, hb_anc.2, hle_u, Or.inl hne_orig⟩
    · rw [psiRelLe_iff]
      rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, hle', _⟩
      have hi₁ := nonClubEmbed_injective w (wfClubBlock_unique h1 hb_anc.1)
      have hi₂ := nonClubEmbed_injective w (wfClubBlock_unique h2 hb_anc.2)
      have hj₁ := nonClubEmbed_injective w (wfClubBlock_unique h3 ha_anc.1)
      have hj₂ := nonClubEmbed_injective w (wfClubBlock_unique h4 ha_anc.2)
      subst hi₁; subst hi₂; subst hj₁; subst hj₂
      exact hnot_u hle'
  have hentry_refl : ∀ idx : Fin entries.length,
      (psiInterp I).relLe w (entries[idx].1) (entries[idx].1) := by
    intro idx
    rcases List.mem_flatMap.1 (List.getElem_mem idx.2) with ⟨r, _, hr⟩
    have hanc := hblock_anc r entries[idx] hr
    rw [psiRelLe_iff]
    exact ⟨(orig r).1, (orig r).2, (orig r).1, (orig r).2, hanc.1, hanc.2, hanc.1, hanc.2,
      (hle (e.symm r) (e.symm r)).2 le_rfl, Or.inr (Or.inr ⟨rfl, le_rfl⟩)⟩
  have hle_entries : ∀ idx₁ idx₂ : Fin entries.length,
      (psiInterp I).relLe w (entries[idx₁].1) (entries[idx₂].1) ↔ idx₁ ≤ idx₂ := by
    intro idx₁ idx₂
    rcases lt_trichotomy idx₁ idx₂ with hlt | rfl | hgt
    · have hst := (List.pairwise_iff_getElem.1 hentries_pw) idx₁.1 idx₂.1 idx₁.2 idx₂.2 hlt
      exact ⟨fun _ => le_of_lt hlt, fun _ => hst.1⟩
    · exact ⟨fun _ => le_rfl, fun _ => hentry_refl idx₁⟩
    · have hst := (List.pairwise_iff_getElem.1 hentries_pw) idx₂.1 idx₁.1 idx₂.2 idx₁.2 hgt
      exact ⟨fun h => absurd h hst.2, fun h => absurd hgt (not_lt.2 h)⟩
  have hfirst_inj : Function.Injective fun idx : Fin entries.length => entries[idx].1 := by
    intro idx₁ idx₂ heq
    change entries[idx₁].1 = entries[idx₂].1 at heq
    have h1 : (psiInterp I).relLe w entries[idx₁].1 entries[idx₂].1 := by
      rw [heq]; exact hentry_refl idx₂
    have h2 : (psiInterp I).relLe w entries[idx₂].1 entries[idx₁].1 := by
      rw [heq]; exact hentry_refl idx₂
    exact le_antisymm ((hle_entries idx₁ idx₂).1 h1) ((hle_entries idx₂ idx₁).1 h2)
  have hentry_dom : ∀ idx : Fin entries.length, entries[idx].1 ∈ (psiInterp I).dom w := by
    intro idx
    rcases List.mem_flatMap.1 (List.getElem_mem idx.2) with ⟨r, _, hr⟩
    exact ((psiInterp I).mem_dom_iff w _).2
      ⟨entries[idx].2, (hblock_letter r entries[idx] hr entries[idx].2).2 rfl⟩
  let toDom (idx : Fin entries.length) : { p // p ∈ (psiInterp I).dom w } :=
    ⟨entries[idx].1, hentry_dom idx⟩
  have hbij : Function.Bijective toDom := by
    refine ⟨fun i j hij => hfirst_inj (congrArg Subtype.val hij), fun p => ?_⟩
    rcases hcomplete p.1 p.2 with ⟨q, hq, hqp⟩
    rcases List.getElem_of_mem hq with ⟨k, hk, hqk⟩
    exact ⟨⟨k, hk⟩, Subtype.ext (by change entries[k].1 = p.1; rw [hqk, hqp])⟩
  let e_entries : { p // p ∈ (psiInterp I).dom w } ≃ Fin entries.length :=
    (Equiv.ofBijective toDom hbij).symm
  have hlen_eq : entries.length = (interleaveSep v ws).length := by
    rw [← hmap_snd, List.length_map]
  let e' : { p // p ∈ (psiInterp I).dom w } ≃ Fin (interleaveSep v ws).length :=
    e_entries.trans (Fin.castOrderIso hlen_eq).toEquiv
  rw [(psiInterp I).represents_iff]
  refine ⟨e', fun p s => ?_, fun p q => ?_⟩
  · let idx := e_entries p
    have hp_eq : entries[idx].1 = p.1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofBijective toDom hbij) p)
    rcases List.mem_flatMap.1 (List.getElem_mem idx.2) with ⟨r, _, hr⟩
    have hlet_idx := hblock_letter r entries[idx] hr s
    rw [hp_eq] at hlet_idx
    have hget : (interleaveSep v ws)[e' p] = entries[idx].2 := by
      have h1 : (entries.map Prod.snd)[idx.1]'(by simp) = entries[idx].2 := by simp
      simp only [e', Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.castOrderIso_apply]
      convert h1 using 1
      · simp [hmap_snd, idx]
    rw [hget]
    exact hlet_idx
  · let idx₁ := e_entries p
    let idx₂ := e_entries q
    have hp_eq : entries[idx₁].1 = p.1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofBijective toDom hbij) p)
    have hq_eq : entries[idx₂].1 = q.1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofBijective toDom hbij) q)
    rw [← hp_eq, ← hq_eq, hle_entries idx₁ idx₂]
    simp [e', idx₁, idx₂]

/-- If `stripClub w` has no representation under `I`, then `w` has no representation under
`psiInterp I`. -/
private theorem psiInterp_not_represents_of_not_represents {Γ Ω : Type*} [Fintype Ω]
    (I : TwoDimFOInterp Γ Ω) (w : List (Option Γ))
    (hnot : ¬ ∃ v, I.Represents (stripClub w) v) :
    ¬ ∃ v', (psiInterp I).Represents w v' := by
  intro hex
  apply hnot
  rw [I.exists_represents_iff]
  rw [(psiInterp I).exists_represents_iff] at hex
  rcases hex with ⟨huniq, hrefl, hantisym, htrans, htot⟩
  let emb (p : Fin (stripClub w).length × Fin (stripClub w).length) :
      Fin w.length × Fin w.length :=
    (nonClubEmbed w p.1, nonClubEmbed w p.2)
  have hrefl_blk : ∀ k : Fin (stripClub w).length,
      IsClubBlock w (nonClubEmbed w k) (nonClubEmbed w k) :=
    fun k => (isClubBlock_iff _ _ _).2
      ⟨le_rfl, nonClubEmbed_ne_none w k, fun z h1 h2 => absurd h1 (not_lt.2 h2)⟩
  have hemb_let : ∀ c p, (psiInterp I).relLetter w (.inl c) (emb p) ↔
      I.relLetter (stripClub w) c p := by
    intro c p
    rw [TwoDimFOInterp.relLetter_iff]
    dsimp only [psiInterp]
    rw [psiLetter_inl_iff]
    constructor
    · rintro ⟨i, j, heq, hc⟩
      have hi := nonClubEmbed_injective w (Prod.ext_iff.1 heq).1
      have hj := nonClubEmbed_injective w (Prod.ext_iff.1 heq).2
      have hpair : p = (i, j) := Prod.ext hi hj
      rwa [hpair]
    · intro hc; exact ⟨p.1, p.2, rfl, hc⟩
  have hemb_dom : ∀ p ∈ I.dom (stripClub w), emb p ∈ (psiInterp I).dom w := by
    intro p hp
    rcases (I.mem_dom_iff _ _).1 hp with ⟨c, hc⟩
    exact ((psiInterp I).mem_dom_iff _ _).2 ⟨.inl c, (hemb_let c p).2 hc⟩
  have hemb_le : ∀ p q, (psiInterp I).relLe w (emb p) (emb q) ↔
      I.relLe (stripClub w) p q := by
    intro p q
    rw [psiRelLe_iff]
    constructor
    · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, hle, _⟩
      have hi₁ := nonClubEmbed_injective w (wfClubBlock_unique h1 (hrefl_blk p.1))
      have hi₂ := nonClubEmbed_injective w (wfClubBlock_unique h2 (hrefl_blk p.2))
      have hj₁ := nonClubEmbed_injective w (wfClubBlock_unique h3 (hrefl_blk q.1))
      have hj₂ := nonClubEmbed_injective w (wfClubBlock_unique h4 (hrefl_blk q.2))
      subst hi₁; subst hi₂; subst hj₁; subst hj₂
      exact hle
    · intro hle
      refine ⟨p.1, p.2, q.1, q.2, hrefl_blk p.1, hrefl_blk p.2, hrefl_blk q.1, hrefl_blk q.2,
        hle, ?_⟩
      by_cases heq : p = q
      · subst heq; exact Or.inr (Or.inr ⟨rfl, le_rfl⟩)
      · exact Or.inl heq
  refine ⟨fun p hp c d hc hd => ?_, fun p hp => ?_, fun p hp q hq h1 h2 => ?_,
    fun p hp q hq r hr h1 h2 => ?_, fun p hp q hq => ?_⟩
  · exact Sum.inl.inj (huniq (emb p) (hemb_dom p hp) (.inl c) (.inl d)
      ((hemb_let c p).2 hc) ((hemb_let d p).2 hd))
  · exact (hemb_le p p).1 (hrefl (emb p) (hemb_dom p hp))
  · have h := hantisym (emb p) (hemb_dom p hp) (emb q) (hemb_dom q hq)
      ((hemb_le p q).2 h1) ((hemb_le q p).2 h2)
    exact Prod.ext (nonClubEmbed_injective w (Prod.ext_iff.1 h).1)
      (nonClubEmbed_injective w (Prod.ext_iff.1 h).2)
  · exact (hemb_le p r).1 (htrans (emb p) (hemb_dom p hp) (emb q) (hemb_dom q hq)
      (emb r) (hemb_dom r hr) ((hemb_le p q).2 h1) ((hemb_le q r).2 h2))
  · rcases htot (emb p) (hemb_dom p hp) (emb q) (hemb_dom q hq) with h | h
    · exact Or.inl ((hemb_le p q).1 h)
    · exact Or.inr ((hemb_le q p).1 h)

/-- Erasing `□` and `◇` from `(psiInterp I).eval w` always recovers `I.eval (stripClub w)`. -/
theorem eraseRight_psiInterp_eval {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (w : List (Option Γ)) :
    eraseRight ((psiInterp I).eval w) = I.eval (stripClub w) := by
  by_cases hex : ∃ v, I.Represents (stripClub w) v
  · rcases hex with ⟨v, hv⟩
    rcases (I.represents_iff _ _).1 hv with ⟨e, hlet, hle⟩
    have hpsi := psiInterp_represents_of_represents I w v e hlet hle
    rw [(psiInterp I).eval_eq_of_represents hpsi, I.eval_eq_of_represents hv,
      eraseRight_interleaveSep]
  · have hpsi := psiInterp_not_represents_of_not_represents I w hex
    rw [(psiInterp I).eval_eq_nil_of_not_represents hpsi,
      I.eval_eq_nil_of_not_represents hex, eraseRight_nil]

/-- Padding `u = u₀ u₁ … u_{n-1}` into `u₀ ♣^1 u₁ ♣^2 … u_{n-1} ♣^n` (`main.tex:1100`). -/
private def padClub {Γ : Type*} (u : List Γ) : List (Option Γ) :=
  (List.finRange u.length).flatMap fun i => some u[i] :: List.replicate (i.1 + 1) none

private theorem stripClub_padClub {Γ : Type*} (u : List Γ) :
    stripClub (padClub u) = u := by
  have hflat : ∀ l : List (Fin u.length),
      stripClub (l.flatMap fun i => some u[i] :: List.replicate (i.1 + 1) none) =
        l.map fun i => u[i] := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons, stripClub_append, stripClub_cons_some,
        stripClub_replicate_none, List.singleton_append, List.map_cons, ih]
  rw [padClub, hflat]
  simp

/-- Closed-form position of the `i`-th non-`♣` letter in `padClub u` (`∑_{k < i} (k + 2)`). -/
private def padPos (i : ℕ) : ℕ :=
  (List.range i).sum + 2 * i

private theorem padPos_succ (i : ℕ) : padPos (i + 1) = padPos i + (i + 2) := by
  simp only [padPos, List.range_succ, List.sum_append, List.sum_singleton]
  omega

private theorem padClubFn_length {Γ : Type*} (n : ℕ) (f : Fin n → Γ) :
    ((List.finRange n).flatMap fun i => some (f i) :: List.replicate (i.1 + 1) none).length =
      padPos n := by
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun i =>
      (some (f i) :: List.replicate (i.1 + 1) none).length) =
      (List.range n).map fun k => k + 2 := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, List.length_cons,
        List.length_replicate, Fin.val_cast]
  rw [hmap]
  have hsum : ∀ m : ℕ, ((List.range m).map fun k => k + 2).sum = padPos m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih, padPos_succ]
  exact hsum n

private theorem padClub_length {Γ : Type*} (u : List Γ) :
    (padClub u).length = padPos u.length :=
  padClubFn_length u.length (fun i => u[i])

private theorem nonClubPositions_append {Γ : Type*} (u₁ u₂ : List (Option Γ)) :
    (nonClubPositions (u₁ ++ u₂)).map Fin.val =
      (nonClubPositions u₁).map Fin.val ++
      ((nonClubPositions u₂).map fun i => u₁.length + i.1) := by
  induction u₁ with
  | nil => simp [nonClubPositions]
  | cons o u₁ ihu =>
    have hmap_add : (nonClubPositions (u₁ ++ u₂)).map (fun x : Fin (u₁ ++ u₂).length => x.1 + 1) =
        ((nonClubPositions (u₁ ++ u₂)).map Fin.val).map (· + 1) := by
      simp [List.map_map, Function.comp_def]
    cases o with
    | none =>
      simp only [List.cons_append, nonClubPositions_cons_none, List.map_map,
        Function.comp_def, Fin.val_succ, List.length_cons]
      rw [hmap_add, ihu, List.map_append, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      dsimp only [Function.comp_def]; omega
    | some a =>
      simp only [List.cons_append, nonClubPositions_cons_some, List.map_cons, Fin.val_zero,
        List.map_map, Function.comp_def, Fin.val_succ, List.length_cons]
      rw [hmap_add, ihu, List.map_append, List.map_map, List.map_map]
      congr 2
      refine List.map_congr_left fun i _ => ?_
      dsimp only [Function.comp_def]; omega

private theorem nonClubPositions_padClub {Γ : Type*} (u : List Γ) :
    (nonClubPositions (padClub u)).map Fin.val = (List.range u.length).map padPos := by
  have haux : ∀ (n : ℕ) (f : Fin n → Γ),
      let w := (List.finRange n).flatMap fun i => some (f i) :: List.replicate (i.1 + 1) none
      (nonClubPositions w).map Fin.val = (List.range n).map padPos := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro f
      let w0 := (List.finRange n).flatMap fun i =>
        some (f i.castSucc) :: List.replicate (i.1 + 1) none
      let blk : List (Option Γ) :=
        some (f (Fin.last n)) :: List.replicate (n + 1) none
      have hw_eq : ((List.finRange (n + 1)).flatMap fun i =>
          some (f i) :: List.replicate (i.1 + 1) none) = w0 ++ blk := by
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
        rfl
      have hw0_len : w0.length = padPos n := padClubFn_length n (fun i => f i.castSucc)
      have hblk_pos : (nonClubPositions blk).map Fin.val = [0] := by
        have hrep : ∀ k : ℕ, nonClubPositions (List.replicate k (none : Option Γ)) = [] := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk => simp [List.replicate_succ, nonClubPositions_cons_none, ihk]
        simp [blk, nonClubPositions_cons_some, hrep]
      dsimp only
      rw [hw_eq, nonClubPositions_append, ih (fun i => f i.castSucc), List.range_succ,
        List.map_append, List.map_singleton]
      congr 1
      have hmap_blk : ((nonClubPositions blk).map fun i => w0.length + i.1) =
          ((nonClubPositions blk).map Fin.val).map (w0.length + ·) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap_blk, hblk_pos, hw0_len]
      simp
  simpa [padClub] using haux u.length (fun i => u[i])

private theorem clubLen_padClub {Γ : Type*} (u : List Γ)
    (i : Fin (stripClub (padClub u)).length) :
    clubLen (padClub u) i = i.1 + 1 := by
  have hlen_strip : (stripClub (padClub u)).length = u.length := by rw [stripClub_padClub]
  have hval : ∀ j : Fin (stripClub (padClub u)).length,
      (nonClubEmbed (padClub u) j).1 = padPos j.1 := by
    intro j
    have h := congrArg (fun l : List ℕ => l[j.1]?) (nonClubPositions_padClub u)
    have hj1 : j.1 < (nonClubPositions (padClub u)).length := by
      rw [nonClubPositions_length]; exact j.2
    have hj2 : j.1 < (List.range u.length).length := by
      rw [List.length_range]; exact hlen_strip ▸ j.2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
      Option.map_some, List.getElem_range, Option.some.injEq] at h
    exact h
  have hnext : nextNonClub (padClub u) i = padPos (i.1 + 1) := by
    unfold nextNonClub
    split_ifs with h
    · exact hval ⟨i.1 + 1, h⟩
    · have hi : i.1 + 1 = u.length := by omega
      rw [padClub_length, hi]
  simp only [clubLen, hnext, hval i, padPos_succ]
  omega

/-- Lemma `lem:engelfrieteries` (`main.tex:1030-1032`): for every two-dimensional FO interpretation
`I` with finite output alphabet `Ω`, `(psiInterp I).image` is `d`-complete for `I.image`. -/
theorem psiInterp_isDComplete {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω) :
    IsDComplete I.image (psiInterp I).image := by
  rw [isDComplete_iff, isDeltaComplete_iff]
  refine ⟨fun v hv => ?_, ?_⟩
  · rcases (I.mem_image_iff v).1 hv with ⟨u, rfl⟩
    by_cases hex : ∃ v, I.Represents u v
    · rcases hex with ⟨v, hv⟩
      rw [I.eval_eq_of_represents hv]
      have hv_w : I.Represents (stripClub (padClub u)) v := by
        rw [stripClub_padClub]; exact hv
      rcases (I.represents_iff (stripClub (padClub u)) v).1 hv_w with ⟨e_w, hlet_w, hle_w⟩
      have hrep := psiInterp_represents_of_represents I (padClub u) v e_w hlet_w hle_w
      let orig (r : Fin v.length) := (e_w.symm r).1
      let ws : Fin (v.length + 1) → List PsiSep := fun idx =>
        if h : idx.1 = 0 then []
        else
          List.replicate (clubLen (padClub u) (orig ⟨idx.1 - 1, by omega⟩).1) .square ++
          List.replicate (clubLen (padClub u) (orig ⟨idx.1 - 1, by omega⟩).2) .lozenge
      refine ⟨ws, fun i j hi0 hilen hj0 hjlen hij => ?_,
        ((psiInterp I).mem_image_iff _).2 ⟨padClub u, (psiInterp I).eval_eq_of_represents hrep⟩⟩
      have hi_ne : i.1 ≠ 0 := Nat.ne_of_gt hi0
      have hj_ne : j.1 ≠ 0 := Nat.ne_of_gt hj0
      let r₁ : Fin v.length := ⟨i.1 - 1, by omega⟩
      let r₂ : Fin v.length := ⟨j.1 - 1, by omega⟩
      have hr_ne : r₁ ≠ r₂ := by
        intro h; apply hij
        exact Fin.ext (by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega)
      intro heq_ws
      have hsq := congrArg (List.count PsiSep.square) heq_ws
      have hloz := congrArg (List.count PsiSep.lozenge) heq_ws
      simp only [ws, hi_ne, hj_ne, ↓reduceDIte, List.count_append, List.count_replicate,
        beq_self_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq, add_zero, zero_add] at hsq hloz
      rw [clubLen_padClub, clubLen_padClub] at hsq hloz
      have hpair_eq : orig r₁ = orig r₂ :=
        Prod.ext (Fin.ext (by dsimp [r₁, r₂]; omega)) (Fin.ext (by dsimp [r₁, r₂]; omega))
      exact hr_ne (e_w.symm.injective (Subtype.ext hpair_eq))
    · rw [I.eval_eq_nil_of_not_represents hex]
      refine ⟨fun _ => [], fun i _ hi0 hilen => by simp at hilen, ?_⟩
      have hnot : ¬ ∃ v', (psiInterp I).Represents (u.map some) v' :=
        psiInterp_not_represents_of_not_represents I (u.map some) (by simpa using hex)
      refine ((psiInterp I).mem_image_iff _).2 ⟨u.map some, ?_⟩
      rw [(psiInterp I).eval_eq_nil_of_not_represents hnot, interleaveSep_eq]
      rfl
  · ext v
    constructor
    · rintro ⟨v', hv', rfl⟩
      rcases ((psiInterp I).mem_image_iff v').1 hv' with ⟨w, rfl⟩
      exact (I.mem_image_iff _).2 ⟨stripClub w, (eraseRight_psiInterp_eval I w).symm⟩
    · intro hv
      rcases (I.mem_image_iff v).1 hv with ⟨u, rfl⟩
      refine ⟨(psiInterp I).eval (u.map some),
        ((psiInterp I).mem_image_iff _).2 ⟨u.map some, rfl⟩, ?_⟩
      rw [eraseRight_psiInterp_eval, stripClub_map_some]

end Papers.arxiv_2301_09234

end
